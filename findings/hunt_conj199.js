// Fast counterexample hunt for WOWII Conjecture 199:
// Connected graph G (n > 1) with tree(G) - 2 <= kappa(G) and NO Hamiltonian path.

function hasHamPath(n, adj) {
  const full = (1 << n) - 1;
  // dp[mask] = bitmask of valid ending vertices for a Hamiltonian path covering `mask`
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
    // Check if induced subgraph on mask is connected and has k - 1 edges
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

// Test random & structured graphs for n = 6..12
let tested = 0, noHam = 0, hits = 0;
for (let n = 6; n <= 12; n++) {
  for (let trial = 0; trial < 2000; trial++) {
    const p = 0.25 + 0.5 * Math.random();
    const adj = new Int32Array(n);
    for (let i = 0; i < n; i++) {
      for (let j = i + 1; j < n; j++) {
        if (Math.random() < p) {
          adj[i] |= (1 << j);
          adj[j] |= (1 << i);
        }
      }
    }
    if (!isConnectedMask(n, adj, (1 << n) - 1)) continue;
    tested++;
    if (hasHamPath(n, adj)) continue;
    noHam++;
    const k = vertexConnectivity(n, adj);
    const t = largestInducedTree(n, adj);
    if (t - 2 <= k) {
      hits++;
      console.log(`COUNTEREXAMPLE! n=${n}, kappa=${k}, tree=${t}, adj=${Array.from(adj)}`);
    }
  }
}
console.log(`Done: tested=${tested}, noHam=${noHam}, hits=${hits}`);
