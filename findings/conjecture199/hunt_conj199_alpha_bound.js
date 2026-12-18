// Test whether there exists ANY connected graph G with:
// tree(G) - 2 <= kappa(G)  AND  alpha(G) >= kappa(G) + 2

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

function alpha(n, adj) {
  let best = 1;
  for (let mask = 1; mask < (1 << n); mask++) {
    const k = mask.toString(2).split('1').length - 1;
    if (k <= best) continue;
    let ok = true;
    for (let u = 0; u < n; u++) {
      if ((mask & (1 << u)) && (adj[u] & mask)) { ok = false; break; }
    }
    if (ok) best = k;
  }
  return best;
}

// Exhaustive n = 4..7
let hits = 0;
for (let n = 4; n <= 7; n++) {
  const m = (n * (n - 1)) / 2;
  for (let g = 0; g < (1 << m); g++) {
    const adj = new Int32Array(n);
    let bit = 0;
    for (let i = 0; i < n; i++) {
      for (let j = i + 1; j < n; j++) {
        if ((g >> bit) & 1) { adj[i] |= (1 << j); adj[j] |= (1 << i); }
        bit++;
      }
    }
    if (!isConnectedMask(n, adj, (1 << n) - 1)) continue;
    const kap = vertexConnectivity(n, adj);
    const t = largestInducedTree(n, adj);
    if (t - 2 <= kap) {
      const al = alpha(n, adj);
      if (al >= kap + 2) {
        hits++;
        console.log(`EXH HIT! n=${n}, kappa=${kap}, tree=${t}, alpha=${al}, adj=${Array.from(adj)}`);
      }
    }
  }
}

// Random + SA for n = 8..11
for (let n = 8; n <= 11; n++) {
  for (let trial = 0; trial < 1000; trial++) {
    const p = 0.3 + 0.5 * Math.random();
    const adj = new Int32Array(n);
    for (let i = 0; i < n; i++) {
      for (let j = i + 1; j < n; j++) {
        if (Math.random() < p) { adj[i] |= (1 << j); adj[j] |= (1 << i); }
      }
    }
    if (!isConnectedMask(n, adj, (1 << n) - 1)) continue;
    const kap = vertexConnectivity(n, adj);
    const t = largestInducedTree(n, adj);
    if (t - 2 <= kap) {
      const al = alpha(n, adj);
      if (al >= kap + 2) {
        hits++;
        console.log(`RAND HIT! n=${n}, kappa=${kap}, tree=${t}, alpha=${al}, adj=${Array.from(adj)}`);
      }
    }
  }
}
console.log(`Done! hits=${hits}`);
