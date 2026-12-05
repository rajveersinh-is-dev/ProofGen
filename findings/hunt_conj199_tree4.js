// Test extending n=7 (kappa=2, tree=4, alpha=4) graphs to n=8..14 while keeping tree <= 4.
// Also check if ANY 2-connected graph with tree <= 4 has no Hamiltonian path.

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

// Start from n=7 seed [118, 93, 19, 18, 47, 17, 3] and try adding vertices or doing SA minimizing tree while non-ham
let hits = 0, tested = 0;
for (let n = 8; n <= 12; n++) {
  for (let trial = 0; trial < 2000; trial++) {
    // High density random graphs (so tree is small!)
    const p = 0.55 + 0.35 * Math.random();
    const adj = new Int32Array(n);
    for (let i = 0; i < n; i++) {
      for (let j = i + 1; j < n; j++) {
        if (Math.random() < p) { adj[i] |= (1 << j); adj[j] |= (1 << i); }
      }
    }
    if (!isConnectedMask(n, adj, (1 << n) - 1)) continue;
    tested++;
    const t = largestInducedTree(n, adj);
    if (t <= 4) {
      if (!hasHamPath(n, adj)) {
        const k = vertexConnectivity(n, adj);
        if (t - 2 <= k) {
          hits++;
          console.log(`COUNTEREXAMPLE! n=${n}, kappa=${k}, tree=${t}, adj=${Array.from(adj)}`);
        }
      }
    }
  }
}
console.log(`Done: tested=${tested}, hits=${hits}`);
