// Test Conjecture 199 on regular graphs (3-regular, 4-regular) and structured non-traceable graphs (n = 10..14)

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

function randomRegular(n, d) {
  for (let attempt = 0; attempt < 50; attempt++) {
    const stubs = [];
    for (let i = 0; i < n; i++) for (let j = 0; j < d; j++) stubs.push(i);
    for (let i = stubs.length - 1; i > 0; i--) {
      const j = Math.floor(Math.random() * (i + 1));
      [stubs[i], stubs[j]] = [stubs[j], stubs[i]];
    }
    const adj = new Int32Array(n);
    let ok = true;
    for (let i = 0; i < stubs.length; i += 2) {
      const u = stubs[i], v = stubs[i + 1];
      if (u === v || (adj[u] & (1 << v))) { ok = false; break; }
      adj[u] |= (1 << v); adj[v] |= (1 << u);
    }
    if (ok) return adj;
  }
  return null;
}

let tested = 0, noHam = 0, minGap = 999;
for (let n of [10, 12, 14]) {
  for (let d of [3, 4]) {
    for (let t = 0; t < 200; t++) {
      const adj = randomRegular(n, d);
      if (!adj || !isConnectedMask(n, adj, (1 << n) - 1)) continue;
      tested++;
      if (hasHamPath(n, adj)) continue;
      noHam++;
      const k = vertexConnectivity(n, adj);
      const tr = largestInducedTree(n, adj);
      const gap = tr - 2 - k;
      if (gap < minGap) {
        minGap = gap;
        console.log(`reg d=${d} n=${n}: kappa=${k}, tree=${tr}, gap=${gap}`);
      }
      if (gap <= 0) console.log(`COUNTEREXAMPLE! adj=${Array.from(adj)}`);
    }
  }
}
console.log(`Done: tested=${tested}, noHam=${noHam}, minGap=${minGap}`);
