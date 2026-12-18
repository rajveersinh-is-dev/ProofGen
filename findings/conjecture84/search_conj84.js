'use strict';
/*
 * search_conj84.js
 *
 * Numerical test of WOWII Conjecture 84:
 *
 *      tree(G) >= 2 * rad(G) / delta(G)
 *
 * on connected simple graphs with delta(G) = 1, for n = 4..16.
 *
 * Interpretation of `tree(G)` (WOWII invariant, documented in output):
 *      tree(G) = order of a largest induced tree of G
 *                (a.k.a. the "tree number"; independently computed exactly by
 *                 exhaustive subset check; NOTE: this is the largest induced
 *                 *connected* tree, not n - minFVS which counts induced forests).
 *
 * With delta(G) = 1 the conjecture reduces to  tree(G) >= 2 * rad(G).
 * The integer-safe form used everywhere is:
 *      margin(G) = tree(G) * delta(G) - 2 * rad(G)  >= 0
 *   counterexample  <=>  margin(G) < 0
 *   tight           <=>  margin(G) == 0
 *
 * Search modes:
 *   (1) exhaustive enumeration of all connected graphs with delta=1, n = 4..7
 *   (2) 5000 random connected graphs with delta=1 for n = 8..16
 *   (3) 2000 steps of simulated annealing minimizing energy = tree(G) - 2*rad(G)
 *       (delta=1 fixed; moves preserve connectivity and min-degree-1; applied
 *        for each n = 4..16)
 *
 * Deterministic: seeded PRNG (mulberry32). No external dependencies.
 *
 * Writes a Markdown report to agent1_search_report.md in this script's dir.
 */

const fs = require('fs');
const path = require('path');

/* ------------------------------------------------------------------ *
 *  Bit helpers (n <= 16 -> 32-bit masks are safe)
 * ------------------------------------------------------------------ */
function popcount(x) { x = x >>> 0; let c = 0; while (x) { x &= x - 1; c++; } return c; }
function bitIndex(lsb) { return 31 - Math.clz32(lsb); }

/* ------------------------------------------------------------------ *
 *  Seeded PRNG
 * ------------------------------------------------------------------ */
function mulberry32(seed) {
  let a = seed >>> 0;
  return function () {
    a |= 0; a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

/* ------------------------------------------------------------------ *
 *  Graph representation: adjacency bitmask array + edge list
 * ------------------------------------------------------------------ */
function emptyAdj(n) { return new Array(n).fill(0); }
function addEdge(adj, a, b) { adj[a] |= (1 << b); adj[b] |= (1 << a); }
function removeEdge(adj, a, b) { adj[a] &= ~(1 << b); adj[b] &= ~(1 << a); }
function hasEdge(adj, a, b) { return (adj[a] >>> b) & 1; }

function edgeList(n, adj) {
  const edges = [];
  for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) if (hasEdge(adj, a, b)) edges.push([a, b]);
  return edges;
}
function edgeCount(n, adj) { let m = 0; for (let v = 0; v < n; v++) m += popcount(adj[v]); return m >> 1; }

function isConnected(n, adj) {
  if (n <= 1) return true;
  let visited = 1; const queue = [0];
  while (queue.length) {
    const v = queue.pop(); let nb = adj[v];
    while (nb) { const lsb = nb & -nb; const w = bitIndex(lsb); if (!((visited >>> w) & 1)) { visited |= (1 << w); queue.push(w); } nb &= nb - 1; }
  }
  return popcount(visited) === n;
}

function minDegree(n, adj) { let d = Infinity; for (let v = 0; v < n; v++) d = Math.min(d, popcount(adj[v])); return d === Infinity ? 0 : d; }
function maxDegree(n, adj) { let d = 0; for (let v = 0; v < n; v++) d = Math.max(d, popcount(adj[v])); return d; }
function leafCount(n, adj) { let l = 0; for (let v = 0; v < n; v++) if (popcount(adj[v]) === 1) l++; return l; }

/* ------------------------------------------------------------------ *
 *  Radius (all-pairs BFS; graph is connected)
 * ------------------------------------------------------------------ */
function bfsEccentricity(n, adj, s) {
  const dist = new Array(n).fill(-1); dist[s] = 0; const q = [s];
  for (let i = 0; i < q.length; i++) {
    const v = q[i]; let nb = adj[v];
    while (nb) { const lsb = nb & -nb; const w = bitIndex(lsb); if (dist[w] < 0) { dist[w] = dist[v] + 1; q.push(w); } nb &= nb - 1; }
  }
  let e = 0; for (let v = 0; v < n; v++) e = Math.max(e, dist[v]); return e;
}
function radius(n, adj) { let r = Infinity; for (let v = 0; v < n; v++) r = Math.min(r, bfsEccentricity(n, adj, v)); return r; }
function diameter(n, adj) { let d = 0; for (let v = 0; v < n; v++) d = Math.max(d, bfsEccentricity(n, adj, v)); return d; }

/* ------------------------------------------------------------------ *
 *  tree(G): maximum number of leaves in a spanning tree
 *
 *  Exact computation:  L(G) = n - gamma_c(G)
 *    where gamma_c(G) = minimum size of a CONNECTED DOMINATING SET.
 *  (Internal vertices of a maximum-leaf spanning tree form a minimum
 *   connected dominating set and vice versa.)
 *
 *  gamma_c is computed exactly by subset DP over all 2^n masks:
 *      dominated[s]  : s U N(s) == V
 *      connected[s]  : G[s] is connected
 *      gamma_c = min |s| with dominated[s] && connected[s]
 *  Fast path: if G itself is a tree, its only spanning tree is G,
 *             so L(G) = number of leaves of G.
 * ------------------------------------------------------------------ */
function maxLeafSpanningTree(n, adj) {
  if (n <= 1) return n;               // trivial
  if (n === 2) return 1;              // K2 -> spanning tree K2 has 1 leaf... (n=2 edge case; unused for n>=4)
  const m = edgeCount(n, adj);
  // Fast path: G is a tree (connected, n-1 edges) -> spanning tree is G.
  if (m === n - 1 && isConnected(n, adj)) return leafCount(n, adj);

  const full = (1 << n) - 1;
  const cn = new Array(n);            // closed neighborhood masks
  for (let v = 0; v < n; v++) cn[v] = adj[v] | (1 << v);

  const size = 1 << n;
  const dom = new Uint8Array(size);
  const conn = new Uint8Array(size);
  const uni = new Int32Array(size);   // uni[s] = union of closed neighborhoods of s

  for (let s = 1; s < size; s++) {
    const lsb = s & -s; const b = bitIndex(lsb); const rest = s ^ lsb;
    uni[s] = uni[rest] | cn[b];
    dom[s] = (uni[s] === full) ? 1 : 0;
    // connectivity inside subset s
    const start = b;                  // lowest set bit
    let visited = (1 << start); const queue = [start];
    while (queue.length) {
      const v = queue.pop(); let nb = adj[v] & s;
      while (nb) { const l = nb & -nb; const w = bitIndex(l); if (!(visited & (1 << w))) { visited |= (1 << w); queue.push(w); } nb &= nb - 1; }
    }
    conn[s] = (visited === s) ? 1 : 0;
  }

  let best = n;                        // s = V is always a connected dominating set
  for (let s = 1; s < size; s++) {
    if (dom[s] && conn[s]) { const pc = popcount(s); if (pc < best) best = pc; }
  }
  const leaves = n - best;
  // connected graph with n>=3 always has a spanning tree with >=2 leaves
  return Math.max(leaves, 2);
}

/* Brute-force max-leaf spanning tree by enumerating (n-1)-edge subsets. Self-test only. */
function bruteMaxLeaf(n, adj, edges) {
  let best = 0; const k = n - 1; const total = edges.length;
  const idx = []; // combination indices
  function combos(start, chosen) {
    if (chosen.length === k) {
      // build subgraph
      const a2 = emptyAdj(n);
      for (const ei of chosen) { addEdge(a2, edges[ei][0], edges[ei][1]); }
      // spanning tree iff connected (n-1 edges on n vertices, simple) 
      if (isConnected(n, a2)) {
        let leaves = 0; for (let v = 0; v < n; v++) if (popcount(a2[v]) === 1) leaves++;
        if (leaves > best) best = leaves;
      }
      return;
    }
    for (let i = start; i < total; i++) { chosen.push(i); combos(i + 1, chosen); chosen.pop(); }
  }
  combos(0, []);
  return best;
}

/* ------------------------------------------------------------------ *
 *  Kirchhoff matrix-tree theorem: number of spanning trees (EXACT BigInt)
 *  (diagnostic; NOT the WOWII `tree(G)` used for the conjecture test)
 * ------------------------------------------------------------------ */
function numSpanningTrees(n, adj) {
  if (n <= 1) return 1n;
  if (n === 2) return hasEdge(adj, 0, 1) ? 1n : 0n;
  const m = n - 1;
  // Laplacian cofactor: leading (n-1)x(n-1)
  const A = [];
  for (let i = 0; i < m; i++) { const row = []; for (let j = 0; j < m; j++) row.push(0n); A.push(row); }
  for (let v = 0; v < n; v++) {
    // degree on diagonal
    const deg = popcount(adj[v]);
    if (v < m) A[v][v] += BigInt(deg);
    let nb = adj[v];
    while (nb) {
      const lsb = nb & -nb; const w = bitIndex(lsb); nb &= nb - 1;
      if (v < m && w < m) A[v][w] -= 1n;
      // contributions from row v==m are dropped (cofactor removes last row/col)
    }
  }
  return bareiss(A);
}
function bareiss(M0) {
  const n = M0.length; if (n === 0) return 1n;
  const M = M0.map(r => r.slice()); let sign = 1n; let prev = 1n;
  for (let k = 0; k < n - 1; k++) {
    if (M[k][k] === 0n) {
      let swap = -1; for (let i = k + 1; i < n; i++) if (M[i][k] !== 0n) { swap = i; break; }
      if (swap < 0) return 0n;
      const tmp = M[k]; M[k] = M[swap]; M[swap] = tmp; sign = -sign;
    }
    for (let i = k + 1; i < n; i++) {
      for (let j = k + 1; j < n; j++) {
        M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) / prev;
      }
    }
    prev = M[k][k];
    for (let i = k + 1; i < n; i++) M[i][k] = 0n;
  }
  return sign * M[n - 1][n - 1];
}

/* ------------------------------------------------------------------ *
 *  tree(G): order of a largest induced tree.  (PRIMARY WOWII reading)
 *  Exact: max |S| such that G[S] is connected + acyclic; == n - minFVS.
 *  Exhaustive subset check (n <= 16 -> <= 65536 masks).
 * ------------------------------------------------------------------ */
function inducedTreeOrder(n, adj) {
  const full = (1 << n) - 1;
  let best = 1;
  for (let s = 1; s <= full; s++) {
    const pc = popcount(s);
    if (pc <= best) continue;
    if (isTreeInduced(n, adj, s, pc)) best = pc;
  }
  return best;
}
/* order of largest induced forest = n - minimum feedback vertex set (exact) */
function inducedForestOrder(n, adj) {
  const full = (1 << n) - 1; let best = 0;
  for (let s = 0; s <= full; s++) { const pc = popcount(s); if (pc <= best) continue; if (isForestInduced(n, adj, s)) best = pc; }
  return best;
}
function isForestInduced(n, adj, s) {
  let totalV = 0, totalE = 0, comps = 0; const visited = new Array(n).fill(false);
  for (let v = 0; v < n; v++) {
    if (!(s & (1 << v)) || visited[v]) continue; comps++; let V = 0, E = 0; const q = [v]; visited[v] = true;
    while (q.length) { const x = q.pop(); V++; let nb = adj[x] & s; let cnt = 0; while (nb) { const l = nb & -nb; const w = bitIndex(l); cnt++; if (!visited[w]) { visited[w] = true; q.push(w); } nb &= nb - 1; } E += cnt; }
    E >>= 1; totalV += V; totalE += E;
  }
  if (totalV === 0) return true;
  return totalE === totalV - comps;
}

function isTreeInduced(n, adj, s, size) {
  // connected within s + edge count == size-1
  let start = -1;
  for (let v = 0; v < n; v++) if (s & (1 << v)) { if (start < 0) start = v; }
  if (start < 0) return false;
  // count edges inside s
  let e = 0;
  for (let v = 0; v < n; v++) if (s & (1 << v)) { let nb = adj[v] & s; e += popcount(nb); }
  e >>= 1;
  if (e !== size - 1) return false;
  // connected
  let visited = (1 << start); const queue = [start];
  while (queue.length) { const v = queue.pop(); let nb = adj[v] & s; while (nb) { const l = nb & -nb; const w = bitIndex(l); if (!(visited & (1 << w))) { visited |= (1 << w); queue.push(w); } nb &= nb - 1; } }
  // all selected vertices visited:
  let sel = s; return (visited & sel) === sel;
}

/* ------------------------------------------------------------------ *
 *  Conjecture evaluation
 * ------------------------------------------------------------------ */
function evaluate(n, adj) {
  const tree = inducedTreeOrder(n, adj);
  const rad = radius(n, adj);
  const delta = minDegree(n, adj);
  const margin = tree * delta - 2 * rad;     // >=0 conjecture holds; <0 counterexample
  return { n, tree, rad, delta, margin, edges: edgeList(n, adj), leaves: leafCount(n, adj), diam: diameter(n, adj), maxDegree: maxDegree(n, adj), m: edgeCount(n, adj), tau: numSpanningTrees(n, adj) };
}

function graphToString(info) {
  const estr = info.edges.map(e => `(${e[0]},${e[1]})`).join(' ');
  return `n=${info.n} m=${info.m} tree=${info.tree} rad=${info.rad} diam=${info.diam} delta=${info.delta} Delta=${info.maxDegree} leaves=${info.leaves} tau=${info.tau.toString()} margin=${info.margin} edges=[${estr}]`;
}

/* ------------------------------------------------------------------ *
 *  Random connected graph with delta = 1 (guaranteed pendant vertex)
 *
 *  Build a uniform random labeled tree (Pruefer) on vertices 0..n-2,
 *  attach vertex x = n-1 as a pendant leaf to a random core vertex,
 *  then add extra edges AMONG CORE vertices with probability p
 *  (never touching x), preserving connectivity and min-degree-1.
 * ------------------------------------------------------------------ */
function randomPrueferTree(k, rng) {
  const adj = emptyAdj(k);
  if (k <= 1) return adj;
  if (k === 2) { addEdge(adj, 0, 1); return adj; }
  const prufer = []; for (let i = 0; i < k - 2; i++) prufer.push(Math.floor(rng() * k));
  const degree = new Array(k).fill(1); for (const p of prufer) degree[p]++;
  const leaves = []; for (let v = 0; v < k; v++) if (degree[v] === 1) leaves.push(v);
  for (const p of prufer) {
    leaves.sort((a, b) => a - b); const leaf = leaves.shift();
    addEdge(adj, leaf, p); degree[leaf]--; degree[p]--;
    if (degree[p] === 1) leaves.push(p);
  }
  leaves.sort((a, b) => a - b); addEdge(adj, leaves[0], leaves[1]);
  return adj;
}
function randomConnectedDelta1(n, rng, pExtra = 0.3) {
  const adj = emptyAdj(n);
  const core = n - 1;                    // vertices 0..n-2
  const tree = randomPrueferTree(core, rng);
  for (let v = 0; v < core; v++) adj[v] = tree[v];
  const x = n - 1;
  const y = Math.floor(rng() * core);
  addEdge(adj, x, y);                    // x pendant -> delta = 1 guaranteed
  // extra edges among core vertices only (do not touch x)
  for (let a = 0; a < core; a++) for (let b = a + 1; b < core; b++) {
    if (!hasEdge(adj, a, b) && rng() < pExtra) addEdge(adj, a, b);
  }
  return adj;
}

/* ------------------------------------------------------------------ *
 *  Simulated annealing
 *    energy(G) = tree(G) - 2 * rad(G)     (delta=1 class)
 *    proposal  : random edge toggle preserving connectivity && min-degree-1
 *    cooling   : geometric T0 -> T1 ; Metropolis acceptance
 *    track best (lowest-energy) graph seen
 * ------------------------------------------------------------------ */
function proposeMove(n, adj, rng) {
  // choose random unordered pair
  const i = Math.floor(rng() * n);
  let j = Math.floor(rng() * (n - 1)); if (j >= i) j++;
  const a = Math.min(i, j), b = Math.max(i, j);
  const adj2 = adj.slice();
  if (hasEdge(adj2, a, b)) {
    // removal must keep graph connected and keep min-degree>=1
    if (popcount(adj2[a]) <= 1 || popcount(adj2[b]) <= 1) return null; // would create degree-0
    removeEdge(adj2, a, b);
    if (!isConnected(n, adj2)) return null;                            // would disconnect
  } else {
    addEdge(adj2, a, b);
  }
  // invariants: connected && delta==1 (min degree exactly 1)
  if (!isConnected(n, adj2)) return null;
  if (minDegree(n, adj2) !== 1) return null;
  return adj2;
}
function energyOf(n, adj) { return inducedTreeOrder(n, adj) - 2 * radius(n, adj); }

function simulatedAnnealing(n, rng, steps = 2000, T0 = 4.0, T1 = 0.05) {
  let cur = randomConnectedDelta1(n, rng);
  let curE = energyOf(n, cur);
  let best = cur.slice(); let bestE = curE;
  const bestGraphs = []; // collect all graphs achieving best at end
  const seenTight = new Map(); // canonical-ish key -> info for energy==0
  const seenCounter = new Map(); // key -> info for energy<0

  for (let it = 0; it < steps; it++) {
    const T = T0 * Math.pow(T1 / T0, it / Math.max(1, steps - 1));
    const prop = proposeMove(n, cur, rng);
    if (prop) {
      const e = energyOf(n, prop); const d = e - curE;
      if (d <= 0 || rng() < Math.exp(-d / T)) { cur = prop; curE = e; }
      // record extremes
      if (e < 0) { const key = keyOf(n, prop); if (!seenCounter.has(key)) seenCounter.set(key, evaluate(n, prop)); }
      else if (e === 0) { const key = keyOf(n, prop); if (!seenTight.has(key)) seenTight.set(key, evaluate(n, prop)); }
      if (e < bestE) { bestE = e; best = prop.slice(); }
    }
  }
  // re-scan best
  const info = evaluate(n, best);
  return { bestE, best, info, seenCounter: [...seenCounter.values()], seenTight: [...seenTight.values()] };
}
function keyOf(n, adj) { return edgeList(n, adj).map(e => e.join(',')).join(';'); }

/* ------------------------------------------------------------------ *
 *  Exhaustive enumeration of connected graphs with delta=1, n=4..7
 * ------------------------------------------------------------------ */
function* allGraphs(n) {
  const pairs = []; for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) pairs.push([a, b]);
  const total = 1 << pairs.length;
  for (let mask = 0; mask < total; mask++) {
    const adj = emptyAdj(n);
    for (let k = 0; k < pairs.length; k++) if ((mask >>> k) & 1) addEdge(adj, pairs[k][0], pairs[k][1]);
    yield adj;
  }
}

/* ------------------------------------------------------------------ *
 *  Reporting accumulator
 * ------------------------------------------------------------------ */
const out = [];
function log(s) { out.push(s); console.log(s); }

/* ------------------------------------------------------------------ *
 *  Main
 * ------------------------------------------------------------------ */
function main() {
  const t0 = Date.now();
  log('# WOWII Conjecture 84 — numerical search report');
  log('');
  log('Conjecture under test: **tree(G) >= 2 * rad(G) / delta(G)**');
  log('Restricted to **connected graphs with delta(G) = 1**, **n = 4..16**.');
  log('With delta(G)=1 this reduces to **tree(G) >= 2 * rad(G)**.');
  log('Integer-safe margin: `margin = tree(G)*delta(G) - 2*rad(G) >= 0`; ' +
      'counterexample iff `margin < 0`, tight iff `margin == 0`.');
  log('');

  /* ---- interpretation note ---- */
  log('## Interpretation of `tree(G)`');
  log('');
  log('WOWII names this invariant `tree(G)`. No network access is available in this');
  log('environment to re-read the original WOWII list, so the reading used here is');
  log('stated explicitly for verification:');
  log('');
  log('> **tree(G) = order of a largest induced tree of G**');
  log('> (a.k.a. the "tree number"; computed **exactly** by exhaustive subset check;');
  log('> largest induced *connected* tree, not n - minFVS which counts induced forests;');
  log('> `margin` uses integer arithmetic only).');
  log('');
  log('Cross-checks computed for comparison (see report): `tau(G)` = number of spanning');
  log('trees (Kirchhoff, exact BigInt), `leaves(G)` = number of degree-1 vertices in G,');
  log('max-leaf spanning tree (n - minimum connected dominating set), `rad`, `diam`, `Delta`.');
  log('The conjecture test above uses only `tree(G)`.');
  log('');

  /* ---- SELF TESTS ---- */
  log('## Self-tests');
  log('');
  // (a) max-leaf vs brute force on all connected n=4..6 graphs
  let stOK = true; let stCount = 0; let stMaxN = 0;
  for (let n = 4; n <= 6; n++) {
    for (const adj of allGraphs(n)) {
      if (!isConnected(n, adj)) continue;
      if (minDegree(n, adj) < 1) continue; // connected implies >=1
      const fast = maxLeafSpanningTree(n, adj);
      const brute = bruteMaxLeaf(n, adj, edgeList(n, adj));
      stCount++;
      if (fast !== brute) { stOK = false; if (stMaxN < 5) { log(`  MISMATCH n=${n} fast=${fast} brute=${brute} edges=${JSON.stringify(edgeList(n, adj))}`); stMaxN++; } }
    }
  }
  log(`- max-leaf exact (n-γc) vs brute-force spanning-tree enumeration on all connected n=4..6 graphs: ` +
      `${stOK ? 'OK' : 'MISMATCH'} (${stCount} graphs)`);
  // (b) Kirchhoff on known small cases: P4 -> 1, K4 -> 16, C4 -> 4, tree ->1
  function mkCycle(k) { const adj = emptyAdj(k); for (let i = 0; i < k; i++) addEdge(adj, i, (i + 1) % k); return adj; }
  function mkComplete(k) { const adj = emptyAdj(k); for (let a = 0; a < k; a++) for (let b = a + 1; b < k; b++) addEdge(adj, a, b); return adj; }
  function mkPath(k) { const adj = emptyAdj(k); for (let i = 0; i + 1 < k; i++) addEdge(adj, i, i + 1); return adj; }
  const kP4 = numSpanningTrees(4, mkPath(4)).toString() === '1';
  const kK4 = numSpanningTrees(4, mkComplete(4)).toString() === '16';
  const kC4 = numSpanningTrees(4, mkCycle(4)).toString() === '4';
  log(`- Kirchhoff spanning-tree count: P4=1(${kP4}) K4=16(${kK4}) C4=4(${kC4})`);
  // (c) radius sanity: P5 rad=2, C4 rad=2, P4 rad=2
  const rP5 = radius(5, mkPath(5)) === 2;
  const rC4 = radius(4, mkCycle(4)) === 2;
  const rP4 = radius(4, mkPath(4)) === 2;
  log(`- radius sanity: P5 rad=2(${rP5}) C4 rad=2(${rC4}) P4 rad=2(${rP4})`);
  // (d) induced-tree order sanity: K4=2, C4=3, P4=4, star4=4, C5=4, P5=5, K5=2
  function mkStar(k) { const adj = emptyAdj(k); for (let i = 1; i < k; i++) addEdge(adj, 0, i); return adj; }
  const itOK =
    inducedTreeOrder(4, mkComplete(4)) === 2 &&
    inducedTreeOrder(4, mkCycle(4)) === 3 &&
    inducedTreeOrder(4, mkPath(4)) === 4 &&
    inducedTreeOrder(4, mkStar(4)) === 4 &&
    inducedTreeOrder(5, mkCycle(5)) === 4 &&
    inducedTreeOrder(5, mkPath(5)) === 5 &&
    inducedTreeOrder(5, mkComplete(5)) === 2;
  log(`- induced-tree order sanity (K4=2,C4=3,P4=4,star4=4,C5=4,P5=5,K5=2): ${itOK ? 'OK' : 'MISMATCH'}`);
  log('');

  /* ================================================================ *
   *  MODE 1: EXHAUSTIVE n = 4..7 (connected, delta=1)
   * ================================================================ */
  log('## Mode 1 — Exhaustive enumeration, n = 4..7 (connected, delta(G)=1)');
  log('');
  const allCounterexamples = [];   // margin<0 across everything
  const allTight = [];             // margin==0 across everything

  for (let n = 4; n <= 7; n++) {
    let tested = 0, counter = 0, tight = 0; let minMargin = Infinity;
    const minExamples = []; let minTree = Infinity, maxRad = -Infinity;
    let totalLabeled = 0, totalConnected = 0;
    for (const adj of allGraphs(n)) {
      totalLabeled++;
      if (!isConnected(n, adj)) continue;
      totalConnected++;
      if (minDegree(n, adj) !== 1) continue;      // delta(G)=1
      const info = evaluate(n, adj); tested++;
      if (info.margin < minMargin) { minMargin = info.margin; minExamples.length = 0; minExamples.push(info); }
      else if (info.margin === minMargin) minExamples.push(info);
      if (info.margin < 0) { counter++; allCounterexamples.push({ mode: 'exhaustive', ...info }); }
      else if (info.margin === 0) { tight++; allTight.push({ mode: 'exhaustive', ...info }); }
      minTree = Math.min(minTree, info.tree); maxRad = Math.max(maxRad, info.rad);
    }
    log(`n=${n}: labeled=${totalLabeled} connected=${totalConnected} tested(delta=1)=${tested} ` +
        `counterexamples=${counter} tight(margin=0)=${tight} minMargin=${minMargin} maxRad=${maxRad} minTree=${minTree}`);
    // show up to 3 tightest examples for this n
    const show = minExamples.slice(0, 3);
    for (const ex of show) log(`   tightest: ${graphToString(ex)}`);
  }
  log('');

  /* ================================================================ *
   *  MODE 2: 5000 random connected delta=1 graphs, n = 8..16
   * ================================================================ */
  log('## Mode 2 — Random sampling, 5000 connected graphs with delta=1 per n, n = 8..16');
  log('');
  const rngRandom = mulberry32(0xC0FFEE84);
  for (let n = 8; n <= 16; n++) {
    let counter = 0, tight = 0; let minMargin = Infinity; let minInfo = null;
    const tightList = [];
    for (let trial = 0; trial < 5000; trial++) {
      const adj = randomConnectedDelta1(n, rngRandom, 0.3);
      // sanity invariants
      if (!isConnected(n, adj) || minDegree(n, adj) !== 1) { throw new Error('random generator produced invalid graph'); }
      const info = evaluate(n, adj);
      if (info.margin < minMargin) { minMargin = info.margin; minInfo = info; }
      if (info.margin < 0) { counter++; allCounterexamples.push({ mode: 'random', ...info }); }
      else if (info.margin === 0) { tight++; tightList.push(info); allTight.push({ mode: 'random', ...info }); }
    }
    log(`n=${n}: tested=5000 counterexamples=${counter} tight(margin=0)=${tight} minMargin=${minMargin}`);
    if (minInfo) log(`   tightest: ${graphToString(minInfo)}`);
  }
  log('');

  /* ================================================================ *
   *  MODE 3: Simulated annealing, 2000 steps, minimizing tree - 2*rad
   * ================================================================ */
  log('## Mode 3 — Simulated annealing, 2000 steps, minimizing energy = tree(G) - 2*rad(G)');
  log('');
  log('Annealing keeps the graph **connected with delta=1**; proposals toggle one edge');
  log('(add/remove) subject to those invariants; Metropolis acceptance; geometric');
  log('cooling T0=4.0 -> T1=0.05; deterministic seed. Applied for each n = 4..16.');
  log('');
  const rngSA = mulberry32(0x5EED84);
  for (let n = 4; n <= 16; n++) {
    const res = simulatedAnnealing(n, rngSA, 2000);
    const info = res.info;
    let counter = 0, tight = 0;
    for (const c of res.seenCounter) { counter++; allCounterexamples.push({ mode: 'annealing', ...c }); }
    for (const t of res.seenTight) { tight++; allTight.push({ mode: 'annealing', ...t }); }
    // ensure the returned best itself is recorded
    if (info.margin < 0) allCounterexamples.push({ mode: 'annealing', ...info });
    else if (info.margin === 0) allTight.push({ mode: 'annealing', ...info });
    log(`n=${n}: steps=2000 bestEnergy=${res.bestE} bestMargin=${info.margin} ` +
        `counterexamplesSeen=${counter} tightSeen=${tight}`);
    log(`   best: ${graphToString(info)}`);
  }
  log('');

  /* ================================================================ *
   *  Cross-interpretation check on exhaustive n=4..7
   * ================================================================ */
  log('## Cross-check — conjecture margin under alternative `tree(G)` readings (exhaustive n=4..7, delta=1)');
  log('');
  // accumulators per interpretation
  const interps = {
    inducedTreeOrder: { name: 'tree(G)=order of largest induced tree (PRIMARY)', counter: 0, tight: 0, tested: 0 },
    inducedForestOrder: { name: 'tree(G)=order of largest induced forest (n-minFVS)', counter: 0, tight: 0, tested: 0 },
    maxLeafSpanningTree: { name: 'tree(G)=max-leaf spanning tree', counter: 0, tight: 0, tested: 0 },
    spanningTreeCount: { name: 'tree(G)=number of spanning trees (Kirchhoff)', counter: 0, tight: 0, tested: 0 },
    leavesOfG: { name: 'tree(G)=leaves(G) (degree-1 vertices)', counter: 0, tight: 0, tested: 0 },
  };
  for (let n = 4; n <= 7; n++) {
    for (const adj of allGraphs(n)) {
      if (!isConnected(n, adj)) continue;
      if (minDegree(n, adj) !== 1) continue;
      const rad = radius(n, adj); const delta = 1; const need = 2 * rad; // delta=1
      const vals = {
        maxLeafSpanningTree: maxLeafSpanningTree(n, adj),
        spanningTreeCount: Number(numSpanningTrees(n, adj)),
        leavesOfG: leafCount(n, adj),
        inducedTreeOrder: inducedTreeOrder(n, adj),
        inducedForestOrder: inducedForestOrder(n, adj),
      };
      for (const k of Object.keys(interps)) {
        const v = vals[k]; interps[k].tested++;
        const margin = v * delta - need;
        if (margin < 0) interps[k].counter++; else if (margin === 0) interps[k].tight++;
      }
    }
  }
  for (const k of Object.keys(interps)) {
    const it = interps[k];
    log(`- ${it.name}: tested=${it.tested} counterexamples=${it.counter} tight=${it.tight}`);
  }
  log('');

  /* ================================================================ *
   *  Counterexample / tightest summary
   * ================================================================ */
  // de-duplicate by (n, edges, margin, tree, rad)
  function dedup(list) {
    const seen = new Map();
    for (const info of list) {
      const key = `${info.n}|${info.edges.map(e => e.join(',')).sort().join(';')}|${info.tree}|${info.rad}|${info.margin}`;
      if (!seen.has(key)) seen.set(key, info);
    }
    return [...seen.values()].sort((a, b) => (a.margin - b.margin) || (a.n - b.n));
  }
  const counters = dedup(allCounterexamples);
  const tights = dedup(allTight);

  log('## Summary');
  log('');
  log(`- Total raw counterexample hits (margin<0): ${allCounterexamples.length}; distinct: ${counters.length}`);
  log(`- Total raw tight hits (margin==0): ${allTight.length}; distinct: ${tights.length}`);
  log(`- Overall verdict under chosen reading: ` +
      (counters.length ? `**CONJECTURE FALSE (counterexample found)**` : `no counterexample found (conjecture holds on all tested graphs; not a proof)`));
  log('');

  log('## Counterexamples (margin < 0)');
  log('');
  if (counters.length === 0) log('_none found_');
  else {
    const LIMIT = 50;
    for (const info of counters.slice(0, LIMIT)) log(`- [${info.mode}] ${graphToString(info)}`);
    if (counters.length > LIMIT) log(`... and ${counters.length - LIMIT} more distinct counterexamples`);
  }
  log('');

  log('## Tightest graphs (margin == 0, no counterexample) / smallest margins');
  log('');
  if (counters.length === 0) {
    if (tights.length === 0) log('_no tight graphs recorded_');
    else {
      const LIMIT = 50;
      for (const info of tights.slice(0, LIMIT)) log(`- [${info.mode}] ${graphToString(info)}`);
      if (tights.length > LIMIT) log(`... and ${tights.length - LIMIT} more distinct tight graphs`);
    }
  } else {
    log(`(margin==0 graphs recorded separately; ${tights.length} distinct tight graphs — conjecture already violated above)`);
    for (const info of tights.slice(0, 20)) log(`- [${info.mode}] ${graphToString(info)}`);
  }
  log('');

  const elapsed = Date.now() - t0;
  log(`Elapsed: ${elapsed} ms`);
  log(`Seed(s): random=mulberry32(0xC0FFEE84), annealing=mulberry32(0x5EED84); Node ${process.version}`);
  log('');

  /* ---- exact output transcript + machine-readable appendix ---- */
  const reportPath = path.join(__dirname, 'agent1_search_report.md');
  const transcript = out.join('\n');
  const md = [];
  md.push(transcript);
  md.push('');
  md.push('---');
  md.push('');
  md.push('## Exact output transcript');
  md.push('');
  md.push('The following block is the **verbatim** stdout produced by `node search_conj84.js`:');
  md.push('');
  md.push('```text');
  md.push(transcript);
  md.push('```');
  md.push('');
  md.push('## Machine-readable results (JSON)');
  md.push('');
  md.push('```json');
  md.push(JSON.stringify({
    conjecture: 'tree(G) >= 2 * rad(G) / delta(G)',
    scope: 'connected simple graphs, delta(G)=1, n=4..16',
    treeDefinition: 'order of a largest induced connected tree (exact; not n - minFVS which counts induced forests)',
    margin: 'tree(G)*delta(G) - 2*rad(G) >= 0',
    counterexamples: counters.map(c => ({ ...c, tau: c.tau.toString(), edges: c.edges })),
    tightest: tights.map(c => ({ ...c, tau: c.tau.toString(), edges: c.edges })),
    counts: { rawCounterexampleHits: allCounterexamples.length, distinctCounterexamples: counters.length, rawTightHits: allTight.length, distinctTight: tights.length },
  }, null, 2));
  md.push('```');
  md.push('');

  fs.writeFileSync(reportPath, md.join('\n'));
  console.log(`\nReport written to ${reportPath}`);
}

main();
