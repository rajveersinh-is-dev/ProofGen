// D4 check: for each residual N (|N|>=5, tree(H_N)=9, rad<=4), compute
// D4 = {core vertices at distance exactly 4 from v}.  For every nonempty
// S subseteq D4, add one external vertex w adjacent exactly to S (among core);
// then d(v,w)=5 so ecc(v)=5 exactly.  Check tree(H_N + w) and rad.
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
  // neighbours: array of existing vertex indices adjacent to the new vertex
  const n = adj.length;
  const adj2 = adj.map(a => a);
  adj2.push(0);
  for (const nb of neighbours) { adj2[n] |= 1 << nb; adj2[nb] |= 1 << n; }
  return adj2;
}

function main() {
  let total = 0, d4Nonempty = 0, allTreeGe10 = 0, counterexamples = [];
  const d4ByN = {};
  for (let mask = 0; mask < (1 << 9); mask++) {
    if (!(mask & (1 << 4))) continue;
    const N = setOf(mask, 9);
    if (N.length < 5) continue; // residual only
    const adj = buildCore(N);
    const mx = maxTreeSize(adj, 12);
    if (mx !== 9) continue; // residual
    const met = metrics(adj);
    if (met.rad > 4) continue; // documented filter: only rad <= 4 residual sets
    const distv = bfsDist(adj, 10); // distances from v
    const D4 = []; for (let s = 0; s < 12; s++) if (distv[s] === 4) D4.push(s);
    d4ByN[N.join(',')] = D4;
    total++;
    if (D4.length) d4Nonempty++;
    // try every nonempty S subseteq D4 as w's neighbours
    let anyTreeLe9 = false;
    for (let sm = 1; sm < (1 << D4.length); sm++) {
      const S = setOf(sm, D4.length).map(j => D4[j]);
      const adj2 = addVertex(adj, S); // w = vertex 12
      const mx2 = maxTreeSize(adj2, 13);
      const met2 = metrics(adj2);
      if (mx2 <= 9) { anyTreeLe9 = true; }
      if (mx2 <= 9 && met2.rad === 5) {
        counterexamples.push({ N, S, tree: mx2, rad: met2.rad, eccv: met2.ecc[10] });
      }
      if (mx2 >= 10) allTreeGe10++;
    }
    if (!D4.length) {
      console.log('N={'+N.join(',')+'}: D4 EMPTY (no core vertex at distance 4 from v)');
    } else if (anyTreeLe9) {
      console.log('N={'+N.join(',')+'}: D4={'+D4.join(',')+'} SOME single-w extension keeps tree<=9');
    }
  }
  console.log('Residual sets checked (rad<=4):', total);
  console.log('Residual sets with D4 nonempty:', d4Nonempty);
  console.log('Counterexamples (single w, tree<=9, rad=5):', counterexamples.length);
  for (const c of counterexamples) console.log('  N={'+c.N.join(',')+'} S={'+c.S.join(',')+'} tree=', c.tree, 'rad=', c.rad, 'ecc(v)=', c.eccv);
  // Summarize D4 sizes
  const sizes = {};
  for (const k of Object.keys(d4ByN)) { const s = d4ByN[k].length; sizes[s] = (sizes[s] || 0) + 1; }
  console.log('D4 size distribution:', JSON.stringify(sizes));
}

main();
