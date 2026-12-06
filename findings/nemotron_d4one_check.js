// Identify the 5 residual sets with |D4|==1 and check the w-adjacent-to-z extension.
'use strict';

function popcount(x) {
  x = x - ((x >> 1) & 0x55555555);
  x = (x & 0x33333333) + ((x >> 2) & 0x33333333);
  x = (x + (x >> 4)) & 0x0f0f0f0f;
  return (x * 0x01010101) >> 24;
}
function bitIndex(lb) { return Math.log2(lb); }
function buildCore(N) {
  const n = 12; const adj = new Array(n).fill(0);
  const link = (a, b) => { adj[a] |= 1 << b; adj[b] |= 1 << a; };
  link(9, 0);
  for (let i = 0; i < 8; i++) link(i, i + 1);
  link(8, 9);
  for (const i of N) link(10, i);
  link(11, 10);
  return adj;
}
function isTreeMask(adj, mask, need) {
  let k = 0, edges = 0, first = -1;
  for (let v = 0; v < adj.length; v++) {
    if (mask & (1 << v)) { k++; if (first < 0) first = v; edges += popcount(adj[v] & mask); }
  }
  if (k !== need) return false;
  edges >>= 1;
  if (edges !== need - 1) return false;
  if (need <= 1) return true;
  const n = adj.length; const seen = new Uint8Array(n);
  const q = [first]; seen[first] = 1; let head = 0, seenCount = 1;
  while (head < q.length) {
    const v = q[head++]; let m = adj[v] & mask;
    while (m) { const lb = m & -m; const w = bitIndex(lb); m ^= lb; if (!seen[w]) { seen[w] = 1; seenCount++; q.push(w); } }
  }
  return seenCount === k;
}
function hasTreeOfSize(adj, k) {
  const n = adj.length; if (k <= 0 || k > n) return false;
  const remove = n - k; const chosen = []; let found = false;
  function rec(start) {
    if (found) return;
    if (chosen.length === remove) {
      let mask = (1 << n) - 1; for (const v of chosen) mask &= ~(1 << v);
      if (isTreeMask(adj, mask, k)) found = true; return;
    }
    if (n - start < remove - chosen.length) return;
    for (let v = start; v < n && !found; v++) { chosen.push(v); rec(v + 1); chosen.pop(); }
  }
  rec(0); return found;
}
function maxTreeSize(adj, cap) {
  const n = adj.length; for (let k = Math.min(cap, n); k >= 1; k--) if (hasTreeOfSize(adj, k)) return k; return 0;
}
function bfsDist(adj, src) {
  const n = adj.length; const dist = new Array(n).fill(-1); dist[src] = 0; const q = [src]; let head = 0;
  while (head < q.length) { const v = q[head++]; let m = adj[v];
    while (m) { const lb = m & -m; const w = bitIndex(lb); m ^= lb; if (dist[w] < 0) { dist[w] = dist[v] + 1; q.push(w); } } }
  return dist;
}
function metrics(adj) {
  const n = adj.length; let diam = 0, rad = Infinity; const ecc = new Array(n);
  for (let s = 0; s < n; s++) { const d = bfsDist(adj, s); let mx = 0; for (let v = 0; v < n; v++) if (d[v] > mx) mx = d[v]; ecc[s] = mx; if (mx > diam) diam = mx; if (mx < rad) rad = mx; }
  return { ecc, diam, rad };
}
function setOf(mask, n) { const s = []; for (let i = 0; i < n; i++) if (mask & (1 << i)) s.push(i); return s; }
function addVertex(adj, neighbours) {
  const n = adj.length; const adj2 = adj.map(a => a); adj2.push(0);
  for (const nb of neighbours) { adj2[n] |= 1 << nb; adj2[nb] |= 1 << n; }
  return adj2;
}
function main() {
  const d4one = [];
  for (let mask = 0; mask < (1 << 9); mask++) {
    if (!(mask & (1 << 4))) continue;
    const N = setOf(mask, 9);
    if (N.length < 5) continue;
    const adj = buildCore(N);
    const mx = maxTreeSize(adj, 12);
    if (mx !== 9) continue;
    const distv = bfsDist(adj, 10);
    const D4 = []; for (let s = 0; s < 12; s++) if (distv[s] === 4) D4.push(s);
    if (D4.length === 1) d4one.push({ N, adj, D4 });
  }
  console.log('Residual sets with |D4|==1:', d4one.length);
  for (const { N, adj, D4 } of d4one) {
    const met = metrics(adj);
    console.log('\nN={'+N.join(',')+'} D4={'+D4.join(',')+'} ecc_core(v)='+met.ecc[10]+' rad_core='+met.rad);
    // add w adjacent to z (=vertex 9) only
    const wAdj = addVertex(adj, [9]);
    const metW = metrics(wAdj);
    console.log('  +w adjacent to z(9): ecc(v)='+metW.ecc[10]+' (want 5) rad='+metW.rad+' tree='+maxTreeSize(wAdj,13));
    // ecc(w)=ecc(12), ecc(z)=ecc(9)
    console.log('  ecc(w)=', metW.ecc[12], ' ecc(z)=', metW.ecc[9], ' ecc(x4)=', metW.ecc[4]);
  }
}
main();
