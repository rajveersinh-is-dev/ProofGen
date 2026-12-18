// Finite case checks for WOWII Conjecture 84, rad=5, delta=1, ecc(support)=5.
// Run: node findings/test_rad5_ecc5.js
//
// Part 1: independent re-enumeration of generalized Lemma M + Lemma Seg at r=5
//         (induced P_9, middle x_4, d(m,s)=5, 10-trees inside H).
// Part 2: the "induced C_10 + leaf u + center v" configuration: for every
//         S = N(v) ∩ C_10 compute tree(G_S) exactly, where
//         G_S = C_10  +  vertex v adjacent to S  +  leaf u adjacent to v.
//         Under (A) (tree(G) <= 9) every real graph in the case restricts to
//         G_S on {u,v} ∪ C_10, so tree(G_S) <= 9 lists the residual patterns.

'use strict';

// ---------- generic helpers -------------------------------------------------

// adjacency matrix as array of bitmasks; n <= 16
function isInducedTree(adj, mask) {
  const verts = [];
  for (let i = 0; i < adj.length; i++) if (mask & (1 << i)) verts.push(i);
  const k = verts.length;
  if (k === 0) return false;
  let edges = 0;
  for (let a = 0; a < k; a++)
    for (let b = a + 1; b < k; b++)
      if (adj[verts[a]] & (1 << verts[b])) edges++;
  if (edges !== k - 1) return false;
  // connectivity via BFS from verts[0]
  const seen = new Set([verts[0]]);
  const queue = [verts[0]];
  while (queue.length) {
    const x = queue.pop();
    for (const y of verts)
      if (!seen.has(y) && (adj[x] & (1 << y))) { seen.add(y); queue.push(y); }
  }
  return seen.size === k;
}

// largest induced tree size (brute force over all subsets); n <= 17
function largestInducedTree(adj) {
  const n = adj.length;
  for (let k = n; k >= 1; k--) {
    const comb = new Array(k);
    let found = 0;
    const rec = (start, depth) => {
      if (found) return;
      if (depth === k) {
        let mask = 0;
        for (let i = 0; i < k; i++) mask |= 1 << comb[i];
        if (isInducedTree(adj, mask)) { found = 1; return; }
        return;
      }
      for (let i = start; i <= n - (k - depth); i++) { comb[depth] = i; rec(i + 1, depth + 1); }
    };
    rec(0, 0);
    if (found) return k;
  }
  return 0;
}

// does an induced tree on exactly `target` vertices exist?
function hasInducedTreeOn(adj, target) {
  const n = adj.length;
  const comb = new Array(target);
  let found = false;
  const rec = (start, depth) => {
    if (found) return;
    if (depth === target) {
      let mask = 0;
      for (let i = 0; i < target; i++) mask |= 1 << comb[i];
      if (isInducedTree(adj, mask)) found = true;
      return;
    }
    for (let i = start; i <= n - (target - depth); i++) { comb[depth] = i; rec(i + 1, depth + 1); }
  };
  rec(0, 0);
  return found;
}

// ---------- Part 1: Lemma Seg at r = 5 -------------------------------------

// H has: P = x_0..x_8 (indices 0..8), t = 9, q_1..q_L = 10..10+L-1.
function buildH(L, N) {
  const n = 9 + 1 + L;
  const adj = new Array(n).fill(0);
  const link = (a, b) => { adj[a] |= 1 << b; adj[b] |= 1 << a; };
  for (let i = 0; i < 8; i++) link(i, i + 1);       // P path
  for (const i of N) link(9, i);                    // t to P-neighbours
  let prev = 9;
  for (let a = 1; a <= L; a++) { const q = 9 + a; link(prev, q); prev = q; }
  return adj;
}

function part1() {
  const r = 5, twoR = 10, P = 9; // P vertices 0..2r-2 = 8
  let valid = 0;
  const survivors = [];
  for (let L = 1; L <= r - 1; L++) {
    let vL = 0;
    for (let mask = 0; mask < (1 << P); mask++) {
      const N = [];
      for (let i = 0; i < P; i++) if (mask & (1 << i)) N.push(i);
      // (C1) |N| >= 2
      if (N.length < 2) continue;
      // (C2) min N <= r-2 = 3 and max N >= r = 5  (strictly straddles r-1 = 4)
      const mn = N[0], mx = N[N.length - 1];
      if (!(mn <= r - 2 && mx >= r)) continue;
      // (C3) every i in N: i <= L or i >= 2r-2-L = 8-L
      if (!N.every((i) => i <= L || i >= P - 1 - L)) continue;
      valid++; vL++;
      const adj = buildH(L, N);
      if (!hasInducedTreeOn(adj, twoR)) survivors.push({ L, N: N.join(',') });
    }
    console.log(`  Part1  L=${L}: valid patterns=${vL}`);
  }
  console.log(`  Part1  total valid=${valid}, survivors=${survivors.length}`);
  for (const s of survivors) console.log(`    survivor L=${s.L}  N={${s.N}}`);
  return { valid, survivors };
}

// ---------- Part 2: G_S = C_10 + v(S) + leaf u -----------------------------
// vertices 0..9 = cycle, 10 = v, 11 = u
function buildG_S(S) {
  const adj = new Array(12).fill(0);
  const link = (a, b) => { adj[a] |= 1 << b; adj[b] |= 1 << a; };
  for (let i = 0; i < 10; i++) link(i, (i + 1) % 10);
  for (const i of S) link(10, i);
  link(10, 11);
  return adj;
}

function part2() {
  const bySize = new Map();          // |S| -> {count, closed, residual}
  const residuals = [];
  let total = 0, closed = 0;
  for (let mask = 0; mask < (1 << 10); mask++) {
    const S = [];
    for (let i = 0; i < 10; i++) if (mask & (1 << i)) S.push(i);
    const adj = buildG_S(S);
    const t = hasInducedTreeOn(adj, 10) ? 10 : (hasInducedTreeOn(adj, 9) ? 9 : 0);
    total++;
    const e = bySize.get(S.length) || { count: 0, closed: 0, residual: 0 };
    e.count++;
    if (t >= 10) { e.closed++; closed++; }
    else { e.residual++; residuals.push({ S: S.join(','), k: S.length, tree: t }); }
    bySize.set(S.length, e);
  }
  console.log(`  Part2  subsets S tested=${total}, tree(G_S)>=10: ${closed}, residuals: ${residuals.length}`);
  console.log('  Part2  by |S|:');
  for (const k of [...bySize.keys()].sort((a, b) => a - b)) {
    const e = bySize.get(k);
    console.log(`    |S|=${k}: count=${e.count} closed=${e.closed} residual=${e.residual}`);
  }
  console.log('  Part2  residual S (tree(G_S) <= 9):');
  for (const r of residuals) console.log(`    |S|=${r.k}  S={${r.S}}  tree=${r.tree}`);
  return { total, closed, residuals };
}

// ---------- self-checks -----------------------------------------------------

function selfCheck() {
  // C_10 itself has largest induced tree 9; C_10 + pendant at a cycle vertex
  // has 10 (drop a non-adjacent... drop a vertex != attachment, add pendant).
  const c10 = new Array(10).fill(0);
  const link = (a, b) => { c10[a] |= 1 << b; c10[b] |= 1 << a; };
  for (let i = 0; i < 10; i++) link(i, (i + 1) % 10);
  const t1 = largestInducedTree(c10);
  if (t1 !== 9) throw new Error(`selfCheck: tree(C_10) = ${t1}, expected 9`);
  // S = {0} : tree(G_S) should be 11 (u + v + C_10 - {y} with y != 0)
  const g1 = buildG_S([0]);
  const t2 = largestInducedTree(g1);
  if (t2 !== 11) throw new Error(`selfCheck: tree(G_{0}) = ${t2}, expected 11`);
  // S = {0,1} : tree(G_S) should be 11 as well
  const t3 = largestInducedTree(buildG_S([0, 1]));
  if (t3 !== 11) throw new Error(`selfCheck: tree(G_{0,1}) = ${t3}, expected 11`);
  // S = {} : tree = 9 (only the cycle)
  const t4 = largestInducedTree(buildG_S([]));
  if (t4 !== 9) throw new Error(`selfCheck: tree(G_{}) = ${t4}, expected 9`);
  console.log('  selfCheck OK: tree(C_10)=9, tree(G_{0})=11, tree(G_{0,1})=11, tree(G_{})=9');
}

// ---------- main ------------------------------------------------------------

console.log('=== Part 1: Lemma Seg at r=5 (independent re-enumeration) ===');
const p1 = part1();
const expect = [
  'L=1 0,1,7,8',
  'L=2 1,2,6,7',
  'L=2 0,1,2,6,7,8',
  'L=3 0,1,2,3,5,6,7,8',
].map((s) => { const [L, N] = s.split(' '); return { L: +L.slice(2), N }; });
const got = p1.survivors.map((s) => ({ L: s.L, N: s.N }));
const match = JSON.stringify(got) === JSON.stringify(expect);
console.log(`  Part1  matches mimo_lemma_M_gen.md expected survivors: ${match}`);
if (p1.valid !== 733) throw new Error(`Part1 valid count ${p1.valid} != 733`);
if (!match) throw new Error('Part1 survivor list mismatch');

console.log('=== self-checks ===');
selfCheck();

console.log('=== Part 2: G_S = induced C_10 + center v + leaf u ===');
const p2 = part2();

// summarize which |S| values are fully closed
const openSizes = [...new Set(p2.residuals.map((r) => r.k))].sort((a, b) => a - b);
console.log(`=== summary ===`);
console.log(`residual |S| values: [${openSizes.join(', ')}]`);
console.log(`total residuals: ${p2.residuals.length}`);
