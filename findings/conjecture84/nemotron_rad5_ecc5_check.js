// findings/nemotron_rad5_ecc5_check.js
// Exhaustive Node.js checks for the rad = 5, ecc(v) = 5 subcase of WOWII Conjecture 84
// (diam in {6,7,8}, delta = 1).
//
// Reproduces savant_rad5_ecc5.md §6 (the C10-core exact computation over all
// N subseteq {0..8} with 4 in N) and checks the residual configuration R.
//
// Vertex layout for the C10 core (12 vertices):
//   0..8 = x_0..x_8 (the P-path), 9 = z, 10 = v, 11 = u.
// C10 edges: z-x0, x0-x1, ..., x7-x8, x8-z.
// v adjacent to x_i for i in N. u adjacent to v (leaf).
//
// Run: node findings/nemotron_rad5_ecc5_check.js

'use strict';

function popcount(x) {
  x = x - ((x >> 1) & 0x55555555);
  x = (x & 0x33333333) + ((x >> 2) & 0x33333333);
  x = (x + (x >> 4)) & 0x0f0f0f0f;
  return (x * 0x01010101) >> 24;
}

// Index of the (single) set bit of a power-of-two bitmask (exact for <= 2^11).
function bitIndex(lb) { return Math.log2(lb); }

// Build the C10-core + v(N) + u graph. Returns adjacency bitmasks (n=12).
function buildCore(N) {
  const n = 12;
  const adj = new Array(n).fill(0);
  const link = (a, b) => { adj[a] |= 1 << b; adj[b] |= 1 << a; };
  link(9, 0);                                            // z - x0
  for (let i = 0; i < 8; i++) link(i, i + 1);            // x0-x1-...-x7-x8
  link(8, 9);                                            // x8 - z
  for (const i of N) link(10, i);                        // v - N
  link(11, 10);                                          // u - v (leaf)
  return adj;
}

// Is `mask` an induced tree on exactly `need` vertices?
function isTreeMask(adj, mask, need) {
  let k = 0, edges = 0, first = -1;
  for (let v = 0; v < adj.length; v++) {
    if (mask & (1 << v)) {
      k++;
      if (first < 0) first = v;
      edges += popcount(adj[v] & mask);
    }
  }
  if (k !== need) return false;
  edges >>= 1;
  if (edges !== need - 1) return false;
  if (need <= 1) return true;
  // straightforward BFS over vertices
  const n = adj.length;
  const seen = new Uint8Array(n);
  const q = [first];
  seen[first] = 1;
  let head = 0, seenCount = 1;
  while (head < q.length) {
    const v = q[head++];
    let m = adj[v] & mask;
    while (m) {
      const lb = m & -m;
      const w = bitIndex(lb);
      m ^= lb;
      if (!seen[w]) { seen[w] = 1; seenCount++; q.push(w); }
    }
  }
  return seenCount === k;
}

// Does adj contain an induced tree on exactly k vertices?
function hasTreeOfSize(adj, k) {
  const n = adj.length;
  if (k <= 0 || k > n) return false;
  const remove = n - k;
  const chosen = [];
  let found = false;
  function rec(start) {
    if (found) return;
    if (chosen.length === remove) {
      let mask = (1 << n) - 1;
      for (const v of chosen) mask &= ~(1 << v);
      if (isTreeMask(adj, mask, k)) found = true;
      return;
    }
    if (n - start < remove - chosen.length) return;
    for (let v = start; v < n && !found; v++) {
      chosen.push(v);
      rec(v + 1);
      chosen.pop();
    }
  }
  rec(0);
  return found;
}

// Maximum induced tree size (exact, by downward search from cap).
function maxTreeSize(adj, cap) {
  const n = adj.length;
  for (let k = Math.min(cap, n); k >= 1; k--)
    if (hasTreeOfSize(adj, k)) return k;
  return 0;
}

// BFS distances from src.
function bfsDist(adj, src) {
  const n = adj.length;
  const dist = new Array(n).fill(-1);
  dist[src] = 0;
  const q = [src];
  let head = 0;
  while (head < q.length) {
    const v = q[head++];
    let m = adj[v];
    while (m) {
      const lb = m & -m;
      const w = bitIndex(lb);
      m ^= lb;
      if (dist[w] < 0) { dist[w] = dist[v] + 1; q.push(w); }
    }
  }
  return dist;
}

// ecc, radius, diameter, connectivity.
function metrics(adj) {
  const n = adj.length;
  let diam = 0, rad = Infinity;
  const ecc = new Array(n);
  let connected = true;
  for (let s = 0; s < n; s++) {
    const d = bfsDist(adj, s);
    let mx = 0;
    for (let v = 0; v < n; v++) {
      if (d[v] < 0) { connected = false; }
      else if (d[v] > mx) mx = d[v];
    }
    ecc[s] = mx;
    if (mx > diam) diam = mx;
    if (mx < rad) rad = mx;
  }
  return { ecc, diam, rad, connected };
}

function setOf(mask, n) {
  const s = [];
  for (let i = 0; i < n; i++) if (mask & (1 << i)) s.push(i);
  return s;
}

function main() {
  console.log('============================================================');
  console.log('rad = 5, ecc(v) = 5 case — exhaustive checks');
  console.log('============================================================\n');

  // ---- Part A: the C10 core over all N subseteq {0..8}, 4 in N (reproduce §6.3) ----
  console.log('--- Part A: C10 core H_N = C10 + v(N) + u, all N with 4 in N ---');
  let ge10 = 0, eq9 = 0, ge10BySize = {}, eq9BySize = {};
  let radLE4Eq9 = 0, radGe5Eq9 = 0;
  const eq9Details = [];
  for (let mask = 0; mask < (1 << 9); mask++) {
    if (!(mask & (1 << 4))) continue; // 4 in N
    const N = setOf(mask, 9);
    const adj = buildCore(N);
    const mx = maxTreeSize(adj, 12);
    const met = metrics(adj);
    const sz = N.length;
    if (mx >= 10) {
      ge10++;
      ge10BySize[sz] = (ge10BySize[sz] || 0) + 1;
    } else {
      eq9++;
      eq9BySize[sz] = (eq9BySize[sz] || 0) + 1;
      eq9Details.push({ N, mx, rad: met.rad, eccv: met.ecc[10] });
      if (met.rad <= 4) radLE4Eq9++;
      else radGe5Eq9++;
    }
  }
  console.log('Total N with 4 in N: 256');
  console.log('tree(H_N) >= 10 :', ge10, '| tree(H_N) = 9 :', eq9);
  console.log('By |N| (ge10):', JSON.stringify(ge10BySize));
  console.log('By |N| (eq9)  :', JSON.stringify(eq9BySize));
  console.log('eq9 with rad<=4:', radLE4Eq9, '| eq9 with rad>=5:', radGe5Eq9);
  console.log('Expected: ge10=93 (|N|<=4), eq9=163 (|N|>=5), all eq9 rad<=4');
  const partA_ok = (ge10 === 93 && eq9 === 163 && radLE4Eq9 === 163 && radGe5Eq9 === 0);
  console.log('Match savant §6.3:', partA_ok);

  // ---- Part B: ecc_core(v) <= 4 for all residual sets (outside w needed for ecc(v)=5) ----
  console.log('\n--- Part B: max distance from v within the core (residual sets) ---');
  let maxEccV = 0;
  for (const d of eq9Details) {
    const adj = buildCore(d.N);
    const met = metrics(adj);
    if (met.ecc[10] > maxEccV) maxEccV = met.ecc[10];
  }
  console.log('max ecc_core(v) over residual sets =', maxEccV, '(need 5 => external vertex at distance 5 required)');

  // ---- Part C: m >= 9 case is trivial (P_10 is a 10-tree) ----
  console.log('\n--- Part C: m >= 9 ---');
  console.log('A longest induced path with m >= 9 edges has m+1 >= 10 vertices,');
  console.log('hence an induced tree on >= 10 vertices => tree(G) >= 10. (Trivial, proved.)');

  // ---- Part D: sanity-check the structural-lemma construction on one core ----
  // For residual N, C-{x_{t-1}} is an induced P_9. If a P_t-witness w_t is adjacent
  // only to x_{t+1} within C-{x_{t-1}} (i.e. NOT adjacent to x_t), then
  // C-{x_{t-1}} + w_t is an induced 10-tree. We demonstrate the P_9 piece here.
  console.log('\n--- Part D: C-{x_{t-1}} is an induced P_9 (sanity) ---');
  const sanityN = [0, 2, 4, 6, 8];
  const sadj = buildCore(sanityN);
  let allP9 = true;
  for (let t = 1; t <= 7; t++) {
    // C - {x_{t-1}} : remove vertex (t-1)
    let mask = (1 << 10) - 1;              // vertices 0..9 (the C10), exclude v(10),u(11)
    mask &= ~(1 << (t - 1));
    const ok = isTreeMask(sadj, mask, 9);
    if (!ok) allP9 = false;
    console.log('  t=' + t + ' C-{x_' + (t - 1) + '} induced P_9:', ok);
  }
  console.log('All C-{x_{t-1}} (t=1..7) are induced P_9:', allP9);

  // ---- Part E: bounded external-extension probe (representative residual N) ----
  console.log('\n--- Part E: bounded external-extension probe ---');
  const repN = [0, 2, 4, 6, 8];
  const radj = buildCore(repN);
  console.log('Representative N = {0,2,4,6,8}: core tree =', maxTreeSize(radj, 12),
              ', rad =', metrics(radj).rad, ', ecc(v) =', metrics(radj).ecc[10]);

  console.log('\n============================================================');
  console.log('Part A (exact, complete) matches savant §6.3:', partA_ok);
  console.log('Checks complete. See findings/nemotron_rad5_ecc5.md for the proof strategy.');
  console.log('============================================================');
}

main();
