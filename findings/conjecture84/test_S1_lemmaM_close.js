'use strict';
// Exhaustive check of S1Config + Generalized Lemma Seg survivors for r = 5, 6.
// P = 0..2r-2 (induced P_{2r-1}), middle m* = r-1.
// t_k adjacent ONLY to k+1 and k+2 on P.
// Q = {t_{k-1}..t_0}, induced path t_k - t_{k-1} - ... - t_0, no edges to P, t_0 = u has deg 1 (only t_1).
// Arm y_0..y_L (y_0 = s, y_L = t): y_0..y_{L-1} no edges to P; N(y_L) cap P = N.
// Constraint: d(m*, y_0) = r.
// Question: Does H = P union {t_k} union Q union {y_0..y_L} ALWAYS contain an induced 2r-tree?
//
// CLI: --r 5,6 | --max-k <n> | --max-pairs <n> | --self-test
// Exit: 0 clean, 1 when a survivor / self-test failure is found, 2 on usage error.

const ARGS = process.argv.slice(2);
function argValue(name) {
  for (let i = 0; i < ARGS.length; i++) {
    if (ARGS[i] === name) return ARGS[++i];
    if (ARGS[i].startsWith(name + '=')) return ARGS[i].slice(name.length + 1);
  }
  return null;
}
if (ARGS.includes('--help')) {
  console.log('usage: node test_S1_lemmaM_close.js [--r 5,6] [--max-k <n>] [--max-pairs <n>] [--self-test]');
  process.exit(0);
}
let RS = [5, 6];
{
  const v = argValue('--r');
  if (v !== null) RS = v.split(',').map(x => parseInt(x, 10)).filter(x => x > 0);
  if (!RS.length) { console.error('--r needs positive integers'); process.exit(2); }
}
const MAX_K = (() => { const v = argValue('--max-k'); return v === null ? Infinity : Math.max(1, parseInt(v, 10) || 1); })();
const MAX_PAIRS = (() => { const v = argValue('--max-pairs'); return v === null ? Infinity : Math.max(0, parseInt(v, 10) || 0); })();
const SELF_TEST = ARGS.includes('--self-test');
for (const a of ARGS) {
  if (!a.startsWith('--')) continue; // option values are consumed by argValue
  if (a === '--self-test' || a.startsWith('--r') || a.startsWith('--max-k') || a.startsWith('--max-pairs')) continue;
  if (a === '--help') continue;
  console.error('unknown argument: ' + a);
  process.exit(2);
}

function mulberry32(seed) {
  let a = seed >>> 0;
  return function () {
    a |= 0; a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function popcount(x) {
  let c = 0;
  while (x) { x &= x - 1; c++; }
  return c;
}

function hasInducedTree(adj, n, target) {
  // Exact DFS over induced trees: grow by adding a vertex with EXACTLY one
  // neighbour in the current tree; memoise visited masks.
  const memo = new Set();
  function dfs(mask, sz, nbrAll, nbrOne) {
    if (sz === target) return true;
    if (memo.has(mask)) return false;
    memo.add(mask);
    // Candidates: vertices not in mask with exactly 1 neighbor in mask
    let cand = nbrOne & ~mask;
    while (cand) {
      const lb = cand & -cand;
      const v = Math.clz32(lb) ^ 31;
      cand ^= lb;
      const nmask = mask | lb;
      const a = adj[v];
      // new nbrOne: vertices with 0 neighbors in mask that are in a, OR vertices with 1 neighbor in mask NOT in a
      const newNbrOne = (nbrOne & ~a) | (a & ~nbrAll);
      const newNbrAll = nbrAll | a;
      if (dfs(nmask, sz + 1, newNbrAll, newNbrOne)) return true;
    }
    return false;
  }
  for (let v = 0; v < n; v++) {
    const lb = 1 << v;
    if (dfs(lb, 1, adj[v], adj[v])) return true;
  }
  return false;
}

function bruteHasInducedTree(adj, n, target) {
  for (let mask = 1; mask < (1 << n); mask++) {
    if (popcount(mask) !== target) continue;
    let edges = 0;
    for (let v = 0; v < n; v++) if (mask & (1 << v)) edges += popcount(adj[v] & mask);
    edges >>= 1;
    if (edges !== target - 1) continue;
    let comp = mask & -mask, frontier = comp;
    while (frontier) {
      let next = 0, f = frontier;
      while (f) { const lb = f & -f; const v = Math.clz32(lb) ^ 31; f ^= lb; next |= adj[v]; }
      frontier = next & mask & ~comp; comp |= frontier;
    }
    if (comp === mask) return true;
  }
  return false;
}

function bfsDist(adj, n, src, dst) {
  const dist = new Int32Array(n).fill(-1);
  const q = [src];
  dist[src] = 0;
  for (let head = 0; head < q.length; head++) {
    const u = q[head];
    if (u === dst) return dist[u];
    let m = adj[u];
    while (m) {
      const lb = m & -m;
      const v = Math.clz32(lb) ^ 31;
      m ^= lb;
      if (dist[v] === -1) {
        dist[v] = dist[u] + 1;
        q.push(v);
      }
    }
  }
  return -1;
}

// ---------------------------------------------------------------- self-test
function runSelfTest() {
  let failures = 0;
  // Regression for the falsy-0 bug: mask 0 is a valid "first bad" value.
  {
    let firstBad = null;
    for (const mask of [0, 5]) if (firstBad === null) firstBad = mask;
    if (firstBad !== 0) { console.error('[self-test] FAIL firstBad mask-0: got ' + firstBad); failures++; }
    else console.log('[self-test] OK firstBad mask-0: ' + firstBad);
  }
  // hasInducedTree vs brute force on seeded random graphs.
  {
    const rng = mulberry32(0x51F7A3);
    let cases = 0, mismatch = null;
    for (let t = 0; t < 120 && !mismatch; t++) {
      const n = 6 + (t % 3); // 6..8
      const p = [0.25, 0.4, 0.55, 0.7][t % 4];
      const adj = new Int32Array(n);
      for (let u = 0; u < n; u++) for (let v = u + 1; v < n; v++) if (rng() < p) { adj[u] |= (1 << v); adj[v] |= (1 << u); }
      for (let target = 3; target <= 5; target++) {
        const a = hasInducedTree(adj, n, target);
        const b = bruteHasInducedTree(adj, n, target);
        if (a !== b) { mismatch = 'n=' + n + ' target=' + target + ' dfs=' + a + ' brute=' + b; break; }
        cases++;
      }
    }
    if (mismatch) { console.error('[self-test] FAIL hasInducedTree vs brute force: ' + mismatch); failures++; }
    else console.log('[self-test] OK hasInducedTree vs brute force: ' + cases + ' cases');
  }
  if (failures) { console.error('[self-test] FAIL test_S1_lemmaM_close'); return 1; }
  console.log('[self-test] PASS test_S1_lemmaM_close');
  return 0;
}
if (SELF_TEST) process.exit(runSelfTest());

const survivors = {
  5: [
    { L: 1, N: [0, 1, 7, 8] },
    { L: 2, N: [1, 2, 6, 7] },
    { L: 2, N: [0, 1, 2, 6, 7, 8] },
    { L: 3, N: [0, 1, 2, 3, 5, 6, 7, 8] },
  ],
  6: [
    { L: 1, N: [0, 1, 9, 10] },
    { L: 2, N: [1, 2, 8, 9] },
    { L: 2, N: [0, 1, 2, 8, 9, 10] },
    { L: 3, N: [2, 3, 7, 8] },
    { L: 3, N: [0, 1, 2, 3, 7, 8, 9, 10] },
    { L: 4, N: [0, 1, 2, 3, 4, 6, 7, 8, 9, 10] },
  ],
};

let totalValid = 0, totalBad = 0, skippedPairs = 0;
for (const r of RS) {
  if (!survivors[r]) { console.error('no survivor table for r=' + r); process.exit(2); }
  console.log(`\n=== r = ${r} (target = ${2 * r}) ===`);
  const plen = 2 * r - 1;
  const mid = r - 1;
  for (let k = 1; k <= r - 2 && k <= MAX_K; k++) {
    for (const surv of survivors[r]) {
      const L = surv.L;
      const N = surv.N;
      // Vertices:
      // 0..plen-1 : P
      // plen .. plen + k : t_k, t_{k-1}, ..., t_0 (t_0 is at plen + k, leaf!)
      // plen + k + 1 .. plen + k + L + 1 : y_0..y_L
      const tkIdx = plen;
      const armStart = plen + k + 1;
      const n = plen + k + 1 + L + 1;
      const baseAdj = new Int32Array(n);
      const addEdge = (a, b) => { baseAdj[a] |= (1 << b); baseAdj[b] |= (1 << a); };
      for (let i = 0; i < plen - 1; i++) addEdge(i, i + 1);
      addEdge(tkIdx, k + 1);
      addEdge(tkIdx, k + 2);
      for (let j = 0; j < k; j++) addEdge(tkIdx + j, tkIdx + j + 1);
      for (let j = 0; j < L; j++) addEdge(armStart + j, armStart + j + 1);
      for (const p of N) addEdge(armStart + L, p);

      // Possible cross edges between {t_k, t_{k-1}, ..., t_1} (k vertices, excluding t_0 = u!) and {y_0..y_L} (L+1 vertices)
      const pairs = [];
      for (let j = 0; j < k; j++) {
        for (let a = 0; a <= L; a++) {
          pairs.push([tkIdx + j, armStart + a]);
        }
      }
      if (pairs.length > MAX_PAIRS) {
        skippedPairs++;
        console.log(`  k=${k} L=${L} N={${N.join(',')}}: SKIPPED (pairs=${pairs.length} > --max-pairs=${MAX_PAIRS})`);
        continue;
      }
      const totalMasks = 1 << pairs.length;
      let valid = 0;
      let bad = 0;
      let firstBad = null;
      for (let mask = 0; mask < totalMasks; mask++) {
        const adj = baseAdj.slice();
        for (let b = 0; b < pairs.length; b++) {
          if ((mask >> b) & 1) {
            const [u, v] = pairs[b];
            adj[u] |= (1 << v);
            adj[v] |= (1 << u);
          }
        }
        // Check d(mid, y_0) === r
        if (bfsDist(adj, n, mid, armStart) !== r) continue;
        valid++;
        if (!hasInducedTree(adj, n, 2 * r)) {
          bad++;
          if (firstBad === null) firstBad = mask; // mask 0 is valid, so no falsy check here
        }
      }
      totalValid += valid; totalBad += bad;
      console.log(`  k=${k} L=${L} N={${N.join(',')}}: pairs=${pairs.length}, valid(d=${r})=${valid}, no_2r_tree=${bad}, first_bad_mask=${firstBad === null ? 'none' : firstBad}`);
    }
  }
}
console.log(`\n---- summary ---- total valid configurations=${totalValid}, configurations without a 2r-tree=${totalBad}, skipped pair-sets=${skippedPairs}`);
process.exitCode = totalBad > 0 ? 1 : 0;
