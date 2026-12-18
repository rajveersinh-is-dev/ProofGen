// Exhaustive test of the generalized Lemma M / Lemma Seg for r = 4, 5, 6.
//
// Setup (generalizing findings/rad4_ecc4_complete_proof.md Section 2):
//   P = x_0 .. x_{2r-2}   induced path on 2r-1 vertices, middle m = x_{r-1}
//   s with d(m, s) = r,  j = d(s, P) = L+1  (2 <= j <= r, so 1 <= L <= r-1)
//   shortest path s = y_0 - y_1 - ... - y_j (= x_{i_0}),  t = y_{j-1}
//   N = N(t) ∩ P  (indices subset of {0..2r-2}),  Q = t - q_1 - ... - q_L (= s)
//   H = P ∪ {t} ∪ Q   (|H| = 2r + L);  G[H] is fully determined by (L, N):
//     P-path edges, t–x_i for i ∈ N, t–q_1, q_a–q_{a+1}.  No other edges
//     (Q is a geodesic segment, Q\{t} has no P-neighbours by Lemma M(b)).
//
// Necessary conditions on (L, N) (generalized Lemma M(b), all proven from
// d(m,s)=r, j <= r and the no-induced-P_{2r} extension argument):
//   (C1) |N| >= 2                                    (M1 applied to P, t)
//   (C2) min N <= r-2 and max N >= r   (i.e. min N < r-1 < max N, straddling)
//   (C3) for i in N: |i-(r-1)| >= r-1-L, i.e. i <= L or i >= 2r-2-L
//        (from r = d(m,s) <= |i-(r-1)| + 1 + L)
//
// Question: does H contain an induced tree on 2r vertices?
// "Surviving pattern" = a valid (L, N) for which NO induced 2r-tree exists in H
// (i.e. the Lemma Seg construction cannot be forced, so Lemma M(b) alone does
// not yield a contradiction and an exceptional configuration must be listed).
//
// Method: brute force.  |H| = 2r + L, so a 2r-vertex subset = H minus exactly
// L vertices.  Enumerate all L-subsets to remove, test the induced subgraph:
// edges == 2r-1 and connected.  For survivors, also compute the exact maximum
// induced tree size in H (search downward from 2r-1).
//
// r = 4 is included as a validation: the proven Lemma Seg says the only
// possible exceptions are E1 {0,1,5,6} (L=1), E2 {1,2,4,5} (L=2),
// E3 {0,1,2,4,5,6} (L=2).

'use strict';

function popcount(x) {
  x = x - ((x >> 1) & 0x55555555);
  x = (x & 0x33333333) + ((x >> 2) & 0x33333333);
  x = (x + (x >> 4)) & 0x0f0f0f0f;
  return (x * 0x01010101) >> 24;
}

// Build adjacency bitmasks for H given (r, L, N).
// Vertices: 0..n-1 = P (n = 2r-1), n = t, n+1..n+L = q_1..q_L.
function buildAdj(r, L, N) {
  const n = 2 * r - 1;
  const size = n + 1 + L; // = 2r + L
  const adj = new Array(size).fill(0);
  const link = (a, b) => { adj[a] |= 1 << b; adj[b] |= 1 << a; };
  for (let i = 0; i + 1 < n; i++) link(i, i + 1);      // P path
  const t = n;
  for (const i of N) link(t, i);                       // t – N
  link(t, n + 1);                                      // t – q_1
  for (let a = 1; a < L; a++) link(n + a, n + a + 1);  // q-chain
  return { adj, size, t };
}

// Is the vertex set `mask` (bitmask over H) an induced tree?
function isTree(adj, mask, need) {
  const verts = [];
  for (let v = 0; (1 << v) <= mask; v++) if (mask & (1 << v)) verts.push(v);
  if (verts.length !== need) return false;
  let edges = 0;
  for (const v of verts) edges += popcount(adj[v] & mask);
  edges >>= 1;
  if (edges !== need - 1) return false;
  // connected check (BFS over bitmask)
  let seen = 1 << verts[0];
  let frontier = seen;
  while (frontier) {
    let next = 0;
    for (let v = 0; (1 << v) <= frontier; v++)
      if (frontier & (1 << v)) next |= adj[v] & mask & ~seen;
    seen |= next;
    frontier = next;
  }
  return seen === mask;
}

// Does H contain an induced tree on `k` vertices?
function hasTreeOfSize(adj, size, k) {
  if (k <= 0 || k > size) return false;
  // enumerate subsets of size k by choosing (size - k) vertices to remove
  const remove = size - k;
  const chosen = [];
  let found = false;
  const rec = (start) => {
    if (found) return;
    if (chosen.length === remove) {
      let full = (1 << size) - 1;
      for (const v of chosen) full &= ~(1 << v);
      if (isTree(adj, full, k)) found = true;
      return;
    }
    for (let v = start; v < size && !found; v++) {
      chosen.push(v);
      rec(v + 1);
      chosen.pop();
    }
  };
  rec(0);
  return found;
}

// Maximum induced tree size in H (0 if none).
function maxTreeSize(adj, size, cap) {
  for (let k = Math.min(cap, size); k >= 1; k--)
    if (hasTreeOfSize(adj, size, k)) return k;
  return 0;
}

// Enumerate valid N for given (r, L) under conditions C1–C3.
function validNs(r, L) {
  const n = 2 * r - 1;
  const out = [];
  for (let mask = 0; mask < (1 << n); mask++) {
    const N = [];
    for (let i = 0; i < n; i++) if (mask & (1 << i)) N.push(i);
    if (N.length < 2) continue;                                   // C1
    if (N[0] > r - 2 || N[N.length - 1] < r) continue;            // C2
    let ok = true;
    for (const i of N) {                                          // C3
      if (!(i <= L || i >= 2 * r - 2 - L)) { ok = false; break; }
    }
    if (ok) out.push(N);
  }
  return out;
}

function run(r) {
  const n = 2 * r - 1;
  console.log(`\n=== r = ${r}: P_${n} middle x_${r - 1}, d(m,s) = ${r}, 2r-tree size = ${2 * r} ===`);
  let total = 0;
  const survivors = [];
  for (let L = 1; L <= r - 1; L++) {
    const ns = validNs(r, L);
    let surv = 0;
    for (const N of ns) {
      total++;
      const { adj, size } = buildAdj(r, L, N);
      if (!hasTreeOfSize(adj, size, 2 * r)) {
        surv++;
        survivors.push({ L, N: N.slice() });
      }
    }
    console.log(`  L = ${L}: ${ns.length} valid patterns, ${surv} surviving (no ${2 * r}-tree)`);
  }
  console.log(`  total valid patterns: ${total}`);
  console.log(`  SURVIVING PATTERNS (${survivors.length}):`);
  for (const s of survivors) {
    const { adj, size } = buildAdj(r, s.L, s.N);
    const mx = maxTreeSize(adj, size, 2 * r - 1);
    console.log(`    L=${s.L}  N={${s.N.join(',')}}  max induced tree size in H = ${mx} (need ${2 * r})`);
  }
  return survivors;
}

const results = {};
for (const r of [4, 5, 6]) results[r] = run(r);

// Cross-check the r = 4 survivors against the proven exception list E1/E2/E3.
const expected4 = [
  'L=1|0,1,5,6',
  'L=2|1,2,4,5',
  'L=2|0,1,2,4,5,6',
];
const got4 = results[4].map(s => `L=${s.L}|${s.N.join(',')}`).sort();
const exp4 = expected4.slice().sort();
console.log('\nValidation (r=4 vs proven Lemma Seg exceptions E1,E2,E3):');
console.log('  expected:', JSON.stringify(exp4));
console.log('  got     :', JSON.stringify(got4));
console.log('  match   :', JSON.stringify(got4) === JSON.stringify(exp4));
