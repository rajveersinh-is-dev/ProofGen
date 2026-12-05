// Deep SA search for Conjecture 199 on n = 8..11 (non-traceable graphs with small tree(G) - kappa(G))

function hasHamPath(n, adj) {
  const full = (1 << n) - 1;
  const dp = new Int32Array(1 << n);
  for (let i = 0; i < n; i++) dp[1 << i] = 1 << i;
  for (let mask = 1; mask <= full; mask++) {
    let ends = dp[mask];
    if (!ends) continue;
    for (let u = 0; u < n; u++) {
      if (!(ends & (1 << u))) continue;
      let nxt = adj[u] & ~mask;
      while (nxt) {
        const v = Math.clz32(nxt) ^ 31;
        dp[mask | (1 << v)] |= (1 << v);
        nxt &= ~(1 << v);
      }
    }
  }
  return dp[full] !== 0;
}

function isConnectedMask(n, adj, mask) {
  if (mask === 0) return false;
  const start = Math.clz32(mask) ^ 31;
  let vis = 1 << start;
  let q = [start];
  while (q.length) {
    const u = q.pop();
    let nb = adj[u] & mask & ~vis;
    while (nb) {
      const v = Math.clz32(nb) ^ 31;
      vis |= (1 << v);
      q.push(v);
      nb &= ~(1 << v);
    }
  }
  return vis === mask;
}

function vertexConnectivity(n, adj) {
  const full = (1 << n) - 1;
  if (!isConnectedMask(n, adj, full)) return 0;
  let minCut = n - 1;
  for (let S = 1; S < full; S++) {
    const pop = S.toString(2).split('1').length - 1;
    if (pop >= minCut) continue;
    const rem = full ^ S;
    if (rem === 0 || !isConnectedMask(n, adj, rem)) minCut = pop;
  }
  return minCut;
}

function largestInducedTree(n, adj) {
  let best = 1;
  for (let mask = 1; mask < (1 << n); mask++) {
    const k = mask.toString(2).split('1').length - 1;
    if (k <= best) continue;
    if (!isConnectedMask(n, adj, mask)) continue;
    let edges2 = 0;
    for (let u = 0; u < n; u++) {
      if (mask & (1 << u)) edges2 += (adj[u] & mask).toString(2).split('1').length - 1;
    }
    if (edges2 === 2 * (k - 1)) best = k;
  }
  return best;
}

let minGap = 999;
for (let n = 8; n <= 11; n++) {
  for (let restart = 0; restart < 20; restart++) {
    // Start from K_{2, 4} or K_{3, 5} or K_2 v 4K_1 (padded to n)
    const adj = new Int32Array(n);
    const k0 = (restart % 2 === 0) ? 2 : 3;
    const a0 = k0 + 2;
    for (let i = 0; i < k0; i++) {
      for (let j = k0; j < n; j++) {
        adj[i] |= (1 << j); adj[j] |= (1 << i);
      }
    }
    // Group k0..n-1 into a0 components
    for (let i = k0; i < n; i++) {
      for (let j = i + 1; j < n; j++) {
        if ((i - k0) % a0 === (j - k0) % a0) {
          adj[i] |= (1 << j); adj[j] |= (1 << i);
        }
      }
    }
    let curK = vertexConnectivity(n, adj);
    let curT = largestInducedTree(n, adj);
    let curGap = curT - 2 - curK;
    for (let step = 0; step < 1500; step++) {
      const u = Math.floor(Math.random() * n);
      const v = Math.floor(Math.random() * n);
      if (u === v) continue;
      adj[u] ^= (1 << v); adj[v] ^= (1 << u);
      if (!isConnectedMask(n, adj, (1 << n) - 1) || hasHamPath(n, adj)) {
        adj[u] ^= (1 << v); adj[v] ^= (1 << u);
        continue;
      }
      const k = vertexConnectivity(n, adj);
      const t = largestInducedTree(n, adj);
      const gap = t - 2 - k;
      if (gap <= 0) {
        console.log(`COUNTEREXAMPLE! n=${n}, kappa=${k}, tree=${t}, adj=${Array.from(adj)}`);
        process.exit(0);
      }
      if (gap <= curGap || Math.random() < 0.2) {
        curGap = gap; curK = k; curT = t;
        if (gap < minGap) {
          minGap = gap;
          console.log(`n=${n} restart=${restart} step=${step}: minGap=${gap} (kappa=${k}, tree=${t})`);
        }
      } else {
        adj[u] ^= (1 << v); adj[v] ^= (1 << u);
      }
    }
  }
}
console.log(`Done! minGap=${minGap}`);
