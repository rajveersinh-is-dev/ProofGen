// Exhaustive & structured search for WOWII Conjecture 199:
// Connected graph G (n > 1) with tree(G) - 2 <= kappa(G) and NO Hamiltonian path.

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
    if (rem === 0 || !isConnectedMask(n, adj, rem)) {
      minCut = pop;
    }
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
      if (mask & (1 << u)) {
        const nb = adj[u] & mask;
        edges2 += nb.toString(2).split('1').length - 1;
      }
    }
    if (edges2 === 2 * (k - 1)) best = k;
  }
  return best;
}

function addEdge(adj, u, v) {
  adj[u] |= (1 << v);
  adj[v] |= (1 << u);
}

let minGap = 999;
let tested = 0;

function check(name, n, adj) {
  if (!isConnectedMask(n, adj, (1 << n) - 1)) return;
  tested++;
  if (hasHamPath(n, adj)) return;
  const k = vertexConnectivity(n, adj);
  const t = largestInducedTree(n, adj);
  const gap = t - 2 - k;
  if (gap < minGap) {
    minGap = gap;
    console.log(`[${name}] n=${n}, kappa=${k}, tree=${t}, gap=${gap}`);
  }
  if (gap <= 0) {
    console.log(`COUNTEREXAMPLE! [${name}] n=${n}, kappa=${k}, tree=${t}, adj=${Array.from(adj)}`);
  }
}

// 1. Exhaustive all connected graphs for n = 4..7
for (let n = 4; n <= 7; n++) {
  const m = (n * (n - 1)) / 2;
  for (let g = 0; g < (1 << m); g++) {
    const adj = new Int32Array(n);
    let bit = 0;
    for (let i = 0; i < n; i++) {
      for (let j = i + 1; j < n; j++) {
        if ((g >> bit) & 1) addEdge(adj, i, j);
        bit++;
      }
    }
    check(`exh-n${n}`, n, adj);
  }
}

// 2. Dense random graphs around Chvatal-Erdos boundary (kappa = 2,3,4,5) for n = 8..14
for (let n = 8; n <= 14; n++) {
  for (let k = 2; k <= Math.min(5, Math.floor((n - 2) / 2)); k++) {
    // k-cut separating k+2 components: n >= k + (k+2) = 2k+2
    if (n < 2 * k + 2) continue;
    for (let trial = 0; trial < 500; trial++) {
      const adj = new Int32Array(n);
      // Cut set S = 0..k-1
      for (let i = 0; i < k; i++) {
        for (let j = i + 1; j < k; j++) {
          if (Math.random() < 0.7) addEdge(adj, i, j);
        }
      }
      // Partition k..n-1 into k+2 components
      const numComp = k + 2;
      const comp = [];
      for (let i = k; i < n; i++) comp.push((i - k) % numComp);
      for (let i = k; i < n; i++) {
        for (let j = i + 1; j < n; j++) {
          if (comp[i - k] === comp[j - k] && Math.random() < 0.8) addEdge(adj, i, j);
        }
        // Connect i to S
        for (let s = 0; s < k; s++) {
          if (Math.random() < 0.75) addEdge(adj, i, s);
        }
      }
      check(`cut-k${k}-n${n}`, n, adj);
    }
  }
}

console.log(`Done! tested=${tested}, minGap=${minGap}`);
