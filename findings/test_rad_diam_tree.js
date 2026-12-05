'use strict';
/*
 * test_rad_diam_tree.js
 *
 * Tests the candidate inequality
 *
 *      tree(G) >= rad(G) + diam(G) - 1
 *
 * where, following ProofGen/Conjecture84.lean,
 *   tree(G) = order of a largest induced tree of G
 *             (maximum |S| such that G[S] is connected and acyclic),
 *   rad(G)  = minimum eccentricity,
 *   diam(G) = maximum eccentricity,
 *   delta(G)= minimum degree.
 *
 * Margin:  M(G) = tree(G) - (rad(G) + diam(G) - 1).
 *   M(G) >= 0  <=> candidate holds for G
 *   M(G)  < 0  <=> counterexample
 *   M(G) == 0  <=> tight
 *
 * Phases:
 *   (1) exhaustive: every labelled connected graph with n <= 7;
 *   (2) delta(G)=1, n=4..16: exhaustive for n<=7 (from phase 1),
 *       structured families + seeded random sampling for n=8..16;
 *   (3) simulated annealing minimising M(G), separately for general
 *       connected graphs and for connected delta(G)=1 graphs, n=4..16.
 *
 * The script is deterministic (seeded mulberry32 RNGs), has no external
 * dependencies, and (in a full run) writes tinsel_rad_diam_tree.md next
 * to this script. Development flags: --selftest-only, --phase1-only.
 */

const fs = require('fs');
const path = require('path');

const REPORT_PATH = path.join(__dirname, 'tinsel_rad_diam_tree.md');
const SEED_PHASE2 = 0xA17D15EA;
const SEED_SA_GENERAL = 0x5A17D15E;
const SEED_SA_DELTA1 = (0x5A17D15E ^ 0x9E3779B9) >>> 0;
const SEED_SELFTEST = 0xDEC0DE42;
const RANDOM_COUNTS = {
  8: 15000, 9: 15000, 10: 12000, 11: 12000, 12: 10000,
  13: 8000, 14: 7000, 15: 6000, 16: 5000,
};

/* ------------------------------------------------------------------ *
 * Precomputed tables (n <= 16 fits comfortably in 32-bit masks)      *
 * ------------------------------------------------------------------ */
const MAXN = 16;
const popcnt = new Uint8Array(65536);
for (let i = 1; i < 65536; i++) popcnt[i] = popcnt[i >> 1] + (i & 1);
const idxPow2 = new Int32Array(65536);
for (let v = 0; v < 16; v++) idxPow2[1 << v] = v;

const BINOM = [];
for (let n = 0; n <= MAXN; n++) {
  BINOM.push(new Array(MAXN + 1).fill(0));
  BINOM[n][0] = 1; BINOM[n][n] = 1;
  for (let k = 1; k < n; k++) BINOM[n][k] = BINOM[n - 1][k - 1] + BINOM[n - 1][k];
}

const eccScratch = new Int32Array(MAXN);
const dpEdgeCount = new Uint16Array(65536); // reused by inducedTreeDP
const maskCache = Object.create(null);

function masksByPopDesc(n) {
  if (maskCache[n]) return maskCache[n];
  const size = 1 << n;
  const masks = new Int32Array(size);
  const pops = new Uint8Array(size);
  const counts = new Array(n + 1).fill(0);
  for (let m = 0; m < size; m++) counts[popcnt[m]]++;
  const cursor = new Array(n + 1).fill(0);
  let offset = 0;
  for (let k = n; k >= 0; k--) { cursor[k] = offset; offset += counts[k]; }
  for (let m = 0; m < size; m++) {
    const p = popcnt[m];
    const pos = cursor[p]++;
    masks[pos] = m;
    pops[pos] = p;
  }
  const entry = { masks, pops };
  maskCache[n] = entry;
  return entry;
}

/* ------------------------------------------------------------------ *
 * Basic graph helpers. Adjacency is an array of neighbour bitmasks.  *
 * ------------------------------------------------------------------ */
function emptyAdj(n) { return new Array(n).fill(0); }
function addEdge(adj, a, b) { adj[a] |= (1 << b); adj[b] |= (1 << a); }
function removeEdge(adj, a, b) { adj[a] &= ~(1 << b); adj[b] &= ~(1 << a); }
function hasEdge(adj, a, b) { return ((adj[a] >>> b) & 1) === 1; }

function edgeList(n, adj) {
  const edges = [];
  for (let a = 0; a < n; a++) {
    let nb = adj[a];
    while (nb) {
      const lsb = nb & -nb;
      const b = idxPow2[lsb];
      if (b > a) edges.push([a, b]);
      nb ^= lsb;
    }
  }
  return edges;
}

function minDegreeAdj(n, adj) {
  let d = Infinity;
  for (let v = 0; v < n; v++) d = Math.min(d, popcnt[adj[v]]);
  return d === Infinity ? 0 : d;
}

function isConnectedAdj(n, adj) {
  if (n <= 1) return true;
  const full = (1 << n) - 1;
  let visited = 1;
  let frontier = 1;
  while (frontier) {
    let next = 0;
    let f = frontier;
    while (f) {
      const lsb = f & -f;
      next |= adj[idxPow2[lsb]];
      f ^= lsb;
    }
    next &= ~visited & full;
    if (!next) break;
    visited |= next;
    frontier = next;
  }
  return visited === full;
}

function isConnectedMask(adj, mask) {
  if (mask === 0) return false;
  const start = mask & -mask;
  let visited = start;
  let frontier = start;
  while (frontier) {
    let next = 0;
    let f = frontier;
    while (f) {
      const lsb = f & -f;
      next |= adj[idxPow2[lsb]];
      f ^= lsb;
    }
    next &= mask & ~visited;
    if (!next) break;
    visited |= next;
    frontier = next;
  }
  return visited === mask;
}

/* ------------------------------------------------------------------ *
 * tree(G): exact largest induced tree order.                         *
 *                                                                    *
 * A lower bound lb <= tree(G) is supplied by the caller              *
 * (lb = diam(G)+1 works because a shortest diametral path is an     *
 * induced tree; a greedy construction can only raise lb). The      *
 * routines search for an induced tree of size > lb and return lb   *
 * if none exists. All sizes are verified against brute force in    *
 * the self-tests.                                                    *
 * ------------------------------------------------------------------ */
function inducedTreeDP(n, adj, lb) {
  const size = 1 << n;
  dpEdgeCount[0] = 0;
  for (let mask = 1; mask < size; mask++) {
    const lsb = mask & -mask;
    const v = idxPow2[lsb];
    const rest = mask ^ lsb;
    dpEdgeCount[mask] = dpEdgeCount[rest] + popcnt[adj[v] & rest];
  }
  const { masks, pops } = masksByPopDesc(n);
  for (let i = 0; i < size; i++) {
    const p = pops[i];
    if (p <= lb) break;
    const mask = masks[i];
    if (dpEdgeCount[mask] === p - 1 && isConnectedMask(adj, mask)) return p;
  }
  return lb;
}

function inducedTreeComb(n, adj, totalEdges, lb) {
  const full = (1 << n) - 1;
  const limit = 1 << n;
  for (let k = n; k > lb; k--) {
    let mask = (1 << k) - 1;
    while (mask < limit) {
      // Edge count of `mask` via its (usually small) complement.
      const comp = full ^ mask;
      let crossing = 0;
      let internal2 = 0;
      let cm = comp;
      while (cm) {
        const lsb = cm & -cm;
        const v = idxPow2[lsb];
        crossing += popcnt[adj[v] & mask];
        internal2 += popcnt[adj[v] & comp];
        cm ^= lsb;
      }
      const eMask = totalEdges - crossing - (internal2 >> 1);
      if (eMask === k - 1 && isConnectedMask(adj, mask)) return k;
      // Gosper's hack: next mask with the same popcount.
      const cBit = mask & -mask;
      const r = mask + cBit;
      if (r === 0) break;
      mask = (((r ^ mask) >>> 2) / cBit) | r;
    }
  }
  return lb;
}

function greedyInducedTreeLB(n, adj, center, periph) {
  const starts = [];
  for (const s of [center, periph, 0, n - 1]) {
    if (!starts.includes(s)) starts.push(s);
  }
  let best = 0;
  for (const start of starts) {
    // BFS order from `start`.
    const order = new Array(n);
    let oi = 0;
    let visited = 1 << start;
    order[oi++] = start;
    for (let qi = 0; qi < oi; qi++) {
      let nb = adj[order[qi]] & ~visited;
      while (nb) {
        const lsb = nb & -nb;
        visited |= lsb;
        order[oi++] = idxPow2[lsb];
        nb ^= lsb;
      }
    }
    // Forward and reverse passes: add v iff it has exactly one
    // neighbour in the current set (preserves being a tree).
    for (let dir = 0; dir < 2; dir++) {
      let set = 1 << start;
      let size = 1;
      for (let t = 0; t < n; t++) {
        const v = dir === 0 ? order[t] : order[n - 1 - t];
        if (!((set >>> v) & 1) && popcnt[adj[v] & set] === 1) {
          set |= (1 << v);
          size++;
        }
      }
      if (size > best) best = size;
    }
  }
  return best;
}

function inducedTreeOrder(n, adj, m, diam, center, periph) {
  if (n <= 1) return 1;
  if (m === n - 1) return n; // connected (caller checked) => G is a tree
  let lb = diam + 1;
  if (lb > n) lb = n;
  if (n > 13) lb = Math.max(lb, greedyInducedTreeLB(n, adj, center, periph));
  if (lb >= n) return n;
  if (n <= 13) return inducedTreeDP(n, adj, lb);
  let combosAbove = 0;
  for (let k = lb + 1; k <= n; k++) combosAbove += BINOM[n][k];
  if (combosAbove > 15000) return inducedTreeDP(n, adj, lb);
  return inducedTreeComb(n, adj, m, lb);
}

function bruteInducedTreeOrder(n, adj) {
  if (n <= 0) return 0;
  const full = 1 << n;
  let best = 1;
  for (let mask = 1; mask < full; mask++) {
    const p = popcnt[mask];
    if (p <= best) continue;
    let e2 = 0;
    let mm = mask;
    while (mm) {
      const lsb = mm & -mm;
      e2 += popcnt[adj[idxPow2[lsb]] & mask];
      mm ^= lsb;
    }
    if ((e2 >> 1) === p - 1 && isConnectedMask(adj, mask)) best = p;
  }
  return best;
}

/* ------------------------------------------------------------------ *
 * Scalar invariants for a (putatively connected) graph.              *
 * Fills `out`, returns false iff the graph is disconnected.          *
 * ------------------------------------------------------------------ */
function computeScalars(n, adj, out) {
  out = out || {};
  const full = (1 << n) - 1;
  let rad = Infinity;
  let diam = 0;
  let center = 0;
  let periph = 0;
  let delta = Infinity;
  let m2 = 0;
  for (let v = 0; v < n; v++) {
    const d = popcnt[adj[v]];
    if (d < delta) delta = d;
    m2 += d;
  }
  for (let s = 0; s < n; s++) {
    let visited = 1 << s;
    let frontier = visited;
    let dist = 0;
    while (visited !== full) {
      let next = 0;
      let f = frontier;
      while (f) {
        const lsb = f & -f;
        next |= adj[idxPow2[lsb]];
        f ^= lsb;
      }
      next &= ~visited;
      if (next === 0) return false; // disconnected
      dist++;
      visited |= next;
      frontier = next;
    }
    eccScratch[s] = dist;
    if (dist < rad) { rad = dist; center = s; }
    if (dist > diam) { diam = dist; periph = s; }
  }
  const m = m2 >> 1;
  out.n = n;
  out.m = m;
  out.delta = n === 0 ? 0 : delta;
  out.rad = rad;
  out.diam = diam;
  out.center = center;
  out.periph = periph;
  out.tree = inducedTreeOrder(n, adj, m, diam, center, periph);
  out.margin = out.tree - rad - diam + 1;
  return true;
}

function makeInfo(n, adj, s) {
  const adjCopy = Array.prototype.slice.call(adj, 0, n);
  return {
    n,
    m: s.m,
    tree: s.tree,
    rad: s.rad,
    diam: s.diam,
    delta: s.delta,
    margin: s.margin,
    edges: edgeList(n, adjCopy),
    adj: adjCopy,
    degrees: adjCopy.map((mask) => popcnt[mask]),
  };
}

function fmtEdges(info) {
  return info.edges.map((e) => `${e[0]}-${e[1]}`).join(' ');
}

function fmtAdjacency(info) {
  const parts = [];
  for (let v = 0; v < info.n; v++) {
    const nbs = [];
    let nb = info.adj[v];
    while (nb) {
      const lsb = nb & -nb;
      nbs.push(idxPow2[lsb]);
      nb ^= lsb;
    }
    parts.push(`${v}:{${nbs.join(',')}}`);
  }
  return parts.join(' ');
}

function fmtInfo(info) {
  if (!info) return 'none';
  return `n=${info.n} m=${info.m} tree=${info.tree} rad=${info.rad} ` +
    `diam=${info.diam} delta=${info.delta} margin=${info.margin} ` +
    `edges=[${fmtEdges(info)}] adjacency=[${fmtAdjacency(info)}]`;
}

/* ------------------------------------------------------------------ *
 * Graph builders                                                     *
 * ------------------------------------------------------------------ */
function graphFromEdges(n, edges) {
  const adj = emptyAdj(n);
  for (const [a, b] of edges) addEdge(adj, a, b);
  return adj;
}
function pathGraph(n) {
  const e = [];
  for (let i = 0; i + 1 < n; i++) e.push([i, i + 1]);
  return graphFromEdges(n, e);
}
function cycleGraph(n) {
  const e = [];
  for (let i = 0; i < n; i++) e.push([i, (i + 1) % n]);
  return graphFromEdges(n, e);
}
function completeGraph(n) {
  const e = [];
  for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) e.push([a, b]);
  return graphFromEdges(n, e);
}
function starGraph(n) {
  const e = [];
  for (let i = 1; i < n; i++) e.push([0, i]);
  return graphFromEdges(n, e);
}
function cyclePlusLeafGraph(n) {
  const e = [];
  for (let i = 0; i < n - 1; i++) e.push([i, (i + 1) % (n - 1)]);
  e.push([n - 1, 0]);
  return graphFromEdges(n, e);
}
function completePlusLeafGraph(n) {
  const adj = completeGraph(n - 1);
  adj.push(0);
  addEdge(adj, n - 1, 0);
  return adj;
}
function tadpoleGraph(n, tail) {
  const cycleLen = n - tail;
  const e = [];
  for (let i = 0; i < cycleLen; i++) e.push([i, (i + 1) % cycleLen]);
  for (let v = cycleLen; v < n; v++) e.push([v - 1, v]);
  return graphFromEdges(n, e);
}
function doubleStarGraph(n, leavesAt0) {
  const e = [[0, 1]];
  let v = 2;
  for (let i = 0; i < leavesAt0; i++) e.push([0, v++]);
  while (v < n) e.push([1, v++]);
  return graphFromEdges(n, e);
}
function broomGraph(n, handleEdges) {
  const e = [];
  for (let i = 0; i < handleEdges; i++) e.push([i, i + 1]);
  for (let v = handleEdges + 1; v < n; v++) e.push([handleEdges, v]);
  return graphFromEdges(n, e);
}
function completeBinaryTreeGraph(n) {
  const e = [];
  for (let v = 1; v < n; v++) e.push([Math.floor((v - 1) / 2), v]);
  return graphFromEdges(n, e);
}
function wheelPlusLeafGraph(n) {
  const e = [];
  const rim = [];
  for (let v = 1; v <= n - 2; v++) rim.push(v);
  for (const v of rim) e.push([0, v]);
  for (let i = 0; i < rim.length; i++) e.push([rim[i], rim[(i + 1) % rim.length]]);
  e.push([n - 1, 0]);
  return graphFromEdges(n, e);
}
function pathPlusChordGraph(n, i, j) {
  const adj = pathGraph(n);
  addEdge(adj, i, j);
  return adj;
}
function cyclePlusLeafPlusChordGraph(n, i, j) {
  const adj = cyclePlusLeafGraph(n);
  addEdge(adj, i, j);
  return adj;
}
function pathPlusTwoShortChordsGraph(n, i, j) {
  const adj = pathGraph(n);
  addEdge(adj, i, i + 2);
  addEdge(adj, j, j + 2);
  return adj;
}

/* ------------------------------------------------------------------ *
 * Seeded RNG and random connected graphs                             *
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

function randomTree(n, rng) {
  const adj = emptyAdj(n);
  if (n <= 1) return adj;
  if (n === 2) { addEdge(adj, 0, 1); return adj; }
  const degree = new Array(n).fill(1);
  const prufer = [];
  for (let i = 0; i < n - 2; i++) {
    const p = Math.floor(rng() * n);
    prufer.push(p);
    degree[p]++;
  }
  for (const p of prufer) {
    let leaf = -1;
    for (let v = 0; v < n; v++) if (degree[v] === 1) { leaf = v; break; }
    addEdge(adj, leaf, p);
    degree[leaf]--;
    degree[p]--;
  }
  const rest = [];
  for (let v = 0; v < n; v++) if (degree[v] === 1) rest.push(v);
  addEdge(adj, rest[0], rest[1]);
  return adj;
}

function randomDelta1Graph(n, rng) {
  if (n <= 2 || rng() < 0.3) return randomTree(n, rng);
  // Random tree on a core of n-1 vertices + one protected pendant
  // vertex, then extra edges among core vertices only. The pendant
  // vertex keeps delta(G)=1 no matter how many core edges are added.
  const core = n - 1;
  const coreAdj = randomTree(core, rng);
  const adj = emptyAdj(n);
  for (let v = 0; v < core; v++) adj[v] = coreAdj[v];
  addEdge(adj, n - 1, Math.floor(rng() * core));
  const pChoices = [0.03, 0.08, 0.18, 0.35];
  const p = pChoices[Math.floor(rng() * pChoices.length)];
  for (let a = 0; a < core; a++) {
    for (let b = a + 1; b < core; b++) {
      if (!hasEdge(adj, a, b) && rng() < p) addEdge(adj, a, b);
    }
  }
  return adj;
}

function randomGeneralGraph(n, rng) {
  const adj = randomTree(n, rng);
  const pChoices = [0, 0.05, 0.15, 0.3];
  const p = pChoices[Math.floor(rng() * pChoices.length)];
  if (p > 0) {
    for (let a = 0; a < n; a++) {
      for (let b = a + 1; b < n; b++) {
        if (!hasEdge(adj, a, b) && rng() < p) addEdge(adj, a, b);
      }
    }
  }
  return adj;
}

/* ------------------------------------------------------------------ *
 * Buckets for aggregate statistics                                   *
 * ------------------------------------------------------------------ */
function makeBucket() {
  return {
    tested: 0, counter: 0, tight: 0,
    minMargin: Infinity, worst: null, worstCount: 0, firstCounter: null,
  };
}

function updateBucket(bucket, n, adj, s) {
  bucket.tested++;
  if (s.margin < bucket.minMargin) {
    bucket.minMargin = s.margin;
    bucket.worst = makeInfo(n, adj, s);
    bucket.worstCount = 1;
  } else if (s.margin === bucket.minMargin) {
    bucket.worstCount++;
  }
  if (s.margin < 0) {
    bucket.counter++;
    if (!bucket.firstCounter) bucket.firstCounter = makeInfo(n, adj, s);
  } else if (s.margin === 0) {
    bucket.tight++;
  }
}

function bucketSummary(b) {
  return {
    tested: b.tested, counterexamples: b.counter, tight: b.tight,
    minMargin: b.minMargin === Infinity ? null : b.minMargin,
    worstCount: b.worstCount,
    worst: b.worst,
    firstCounterexample: b.firstCounter,
  };
}

function bucketSummaryLite(b) {
  return {
    tested: b.tested, counterexamples: b.counter, tight: b.tight,
    minMargin: b.minMargin === Infinity ? null : b.minMargin,
    worstCount: b.worstCount,
  };
}

function fmtMinMargin(b) {
  return b.tested === 0 || b.minMargin === Infinity ? '—' : String(b.minMargin);
}

/* ------------------------------------------------------------------ *
 * Self-tests (must pass before any phase is trusted)                 *
 * ------------------------------------------------------------------ */
let selfTestCount = 0;
function assertCond(cond, msg) {
  selfTestCount++;
  if (!cond) throw new Error(`SELF-TEST FAILURE: ${msg}`);
}

function runSelfTests() {
  const out = {};
  function check(adj, n, expTree, expRad, expDiam, label) {
    assertCond(computeScalars(n, adj, out), `${label}: expected connected`);
    assertCond(out.tree === expTree, `${label}: tree=${out.tree}, expected ${expTree}`);
    assertCond(out.rad === expRad, `${label}: rad=${out.rad}, expected ${expRad}`);
    assertCond(out.diam === expDiam, `${label}: diam=${out.diam}, expected ${expDiam}`);
    assertCond(out.tree === bruteInducedTreeOrder(n, adj), `${label}: fast tree != brute tree`);
  }
  check(pathGraph(4), 4, 4, 2, 3, 'P4');
  check(pathGraph(5), 5, 5, 2, 4, 'P5');
  check(pathGraph(6), 6, 6, 3, 5, 'P6');
  check(pathGraph(7), 7, 7, 3, 6, 'P7');
  check(cycleGraph(4), 4, 3, 2, 2, 'C4');
  check(cycleGraph(5), 5, 4, 2, 2, 'C5');
  check(completeGraph(4), 4, 2, 1, 1, 'K4');
  check(completeGraph(5), 5, 2, 1, 1, 'K5');
  check(starGraph(4), 4, 4, 1, 2, 'K1,3');
  check(pathGraph(3), 3, 3, 1, 2, 'P3');
  check(graphFromEdges(2, [[0, 1]]), 2, 2, 1, 1, 'K2');
  check(emptyAdj(1), 1, 1, 0, 0, 'K1');

  // Analytic path family: tree(P_n)=n, diam=n-1, rad=ceil((n-1)/2),
  // margin = 2 - ceil((n-1)/2).
  for (let n = 1; n <= 16; n++) {
    assertCond(computeScalars(n, pathGraph(n), out), `P${n} connected`);
    const expRad = Math.ceil((n - 1) / 2);
    assertCond(out.tree === n && out.diam === n - 1 && out.rad === expRad,
      `P${n}: tree=${out.tree} diam=${out.diam} rad=${out.rad}, expected n/${n - 1}/${expRad}`);
    assertCond(out.margin === 2 - expRad, `P${n}: margin=${out.margin}, expected ${2 - expRad}`);
  }

  // Gosper enumeration counts.
  for (let n = 1; n <= 16; n++) {
    for (let k = 1; k <= n; k++) {
      let mask = (1 << k) - 1;
      let cnt = 0;
      const limit = 1 << n;
      while (mask < limit) {
        cnt++;
        const cBit = mask & -mask;
        const r = mask + cBit;
        if (r === 0) break;
        mask = (((r ^ mask) >>> 2) / cBit) | r;
      }
      assertCond(cnt === BINOM[n][k], `Gosper C(${n},${k}) counted ${cnt}, expected ${BINOM[n][k]}`);
    }
  }

  // Fast tree vs brute force on every connected graph with n<=6.
  let comparedSmall = 0;
  for (let n = 1; n <= 6; n++) {
    const pairs = [];
    for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) pairs.push([a, b]);
    const total = 1 << pairs.length;
    const adj = emptyAdj(n);
    for (let gm = 0; gm < total; gm++) {
      adj.fill(0);
      for (let k = 0; k < pairs.length; k++) {
        if ((gm >>> k) & 1) addEdge(adj, pairs[k][0], pairs[k][1]);
      }
      if (!computeScalars(n, adj, out)) continue;
      comparedSmall++;
      assertCond(out.tree === bruteInducedTreeOrder(n, adj),
        `n=${n} gm=${gm}: fast tree=${out.tree} != brute`);
    }
  }

  // Fast tree vs brute force on random graphs, n=7..12.
  const rng = mulberry32(SEED_SELFTEST);
  let comparedMid = 0;
  for (let n = 7; n <= 12; n++) {
    for (let t = 0; t < 120; t++) {
      const adj = t % 2 === 0 ? randomDelta1Graph(n, rng) : randomGeneralGraph(n, rng);
      assertCond(computeScalars(n, adj, out), `random n=${n}: expected connected`);
      comparedMid++;
      assertCond(out.tree === bruteInducedTreeOrder(n, adj),
        `random n=${n} t=${t}: fast tree=${out.tree} != brute ${bruteInducedTreeOrder(n, adj)}`);
    }
  }

  // Fast tree (greedy/combination path, n>=14) vs the independent DP
  // scan with the trivial lower bound lb=2.
  let comparedLarge = 0;
  for (let n = 14; n <= 16; n++) {
    for (let t = 0; t < 30; t++) {
      const adj = randomTree(n, rng);
      const p = [0, 0.05, 0.2, 0.5][t % 4];
      if (p > 0) {
        for (let a = 0; a < n; a++) {
          for (let b = a + 1; b < n; b++) {
            if (!hasEdge(adj, a, b) && rng() < p) addEdge(adj, a, b);
          }
        }
      }
      assertCond(computeScalars(n, adj, out), `large n=${n}: expected connected`);
      const dpTree = inducedTreeDP(n, adj, 2);
      comparedLarge++;
      assertCond(out.tree === dpTree,
        `large n=${n} t=${t} p=${p}: fast tree=${out.tree} != DP tree=${dpTree}`);
    }
  }

  console.log(`Self-tests passed (${selfTestCount} assertions; ` +
    `brute-force comparisons: n<=6 exhaustive=${comparedSmall}, ` +
    `n=7..12 random=${comparedMid}, n=14..16 DP=${comparedLarge}).`);
}

/* ------------------------------------------------------------------ *
 * Phase 1: exhaustive over all labelled graphs, n<=7                 *
 * ------------------------------------------------------------------ */
function runPhase1() {
  const stats = {};
  const out = {};
  for (let n = 1; n <= 7; n++) {
    const t0 = Date.now();
    const U = [];
    const V = [];
    for (let a = 0; a < n; a++) {
      for (let b = a + 1; b < n; b++) { U.push(a); V.push(b); }
    }
    const M = U.length;
    const total = 1 << M;
    const adj = emptyAdj(n);
    const st = {
      n, labeled: total, connected: 0,
      all: makeBucket(), delta1: makeBucket(), delta1RadGe2: makeBucket(),
      radBreakdown: [],
      elapsedMs: 0,
    };
    for (let r = 0; r <= n; r++) {
      st.radBreakdown.push({ rad: r, tested: 0, counter: 0, tight: 0, minMargin: null });
    }
    for (let gm = 0; gm < total; gm++) {
      adj.fill(0);
      let bits = gm;
      while (bits) {
        const lsb = bits & -bits;
        const k = 31 - Math.clz32(lsb);
        adj[U[k]] |= (1 << V[k]);
        adj[V[k]] |= (1 << U[k]);
        bits ^= lsb;
      }
      if (!computeScalars(n, adj, out)) continue;
      st.connected++;
      updateBucket(st.all, n, adj, out);
      const isD1 = out.delta === 1;
      if (isD1) {
        updateBucket(st.delta1, n, adj, out);
        if (out.rad >= 2) updateBucket(st.delta1RadGe2, n, adj, out);
      }
      const rb = st.radBreakdown[out.rad];
      if (rb) {
        rb.tested++;
        if (rb.minMargin === null || out.margin < rb.minMargin) rb.minMargin = out.margin;
        if (out.margin < 0) rb.counter++;
        else if (out.margin === 0) rb.tight++;
      }
    }
    st.elapsedMs = Date.now() - t0;
    stats[n] = st;
    console.log(`Phase 1 n=${n}: labelled=${total} connected=${st.connected} ` +
      `counterexamples=${st.all.counter} tight=${st.all.tight} minMargin=${st.all.minMargin} ` +
      `(${st.elapsedMs} ms)`);
  }
  return stats;
}

/* ------------------------------------------------------------------ *
 * Phase 2: delta=1 graphs, n=8..16 (structured + random)             *
 * ------------------------------------------------------------------ */
function* structuredCases(n) {
  yield ['path', pathGraph(n)];
  yield ['star', starGraph(n)];
  yield ['cycle+leaf', cyclePlusLeafGraph(n)];
  yield ['complete+leaf', completePlusLeafGraph(n)];
  for (let tail = 1; tail <= n - 3; tail++) {
    yield [`tadpole(tail=${tail})`, tadpoleGraph(n, tail)];
  }
  for (let a = 1; a <= n - 1; a++) {
    yield [`double-star(leavesAt0=${a - 1})`, doubleStarGraph(n, a - 1)];
  }
  for (let h = 1; h <= n - 2; h++) {
    yield [`broom(handle=${h})`, broomGraph(n, h)];
  }
  yield ['complete-binary-tree', completeBinaryTreeGraph(n)];
  if (n >= 5) yield ['wheel+leaf', wheelPlusLeafGraph(n)];
  for (let i = 0; i < n; i++) {
    for (let j = i + 2; j < n; j++) {
      yield [`path+chord(${i},${j})`, pathPlusChordGraph(n, i, j)];
    }
  }
  if (n >= 5) {
    const cycVerts = n - 1; // cycle vertices 0..n-2 in cyclePlusLeafGraph
    for (let i = 0; i < cycVerts; i++) {
      for (let j = i + 2; j < cycVerts; j++) {
        if (i === 0 && j === cycVerts - 1) continue; // already a cycle edge
        yield [`cycle+leaf+chord(${i},${j})`, cyclePlusLeafPlusChordGraph(n, i, j)];
      }
    }
  }
  for (let i = 0; i + 2 < n; i++) {
    for (let j = i + 1; j + 2 < n; j++) {
      yield [`path+2shortchords(${i},${j})`, pathPlusTwoShortChordsGraph(n, i, j)];
    }
  }
}

function runPhase2() {
  const stats = {};
  const rng = mulberry32(SEED_PHASE2);
  const out = {};
  for (let n = 8; n <= 16; n++) {
    const t0 = Date.now();
    const st = {
      n,
      structured: makeBucket(),
      structuredSkippedNonDelta1: 0,
      families: {},
      random: makeBucket(),
      elapsedMs: 0,
    };

    for (const [family, adj] of structuredCases(n)) {
      if (!computeScalars(n, adj, out)) {
        throw new Error(`structured case ${family} n=${n} is disconnected`);
      }
      if (out.delta !== 1) { st.structuredSkippedNonDelta1++; continue; }
      updateBucket(st.structured, n, adj, out);
      if (!st.families[family]) st.families[family] = makeBucket();
      updateBucket(st.families[family], n, adj, out);
    }

    const trials = RANDOM_COUNTS[n];
    for (let t = 0; t < trials; t++) {
      const adj = randomDelta1Graph(n, rng);
      if (!computeScalars(n, adj, out)) {
        throw new Error(`random delta=1 graph n=${n} t=${t} is disconnected`);
      }
      if (out.delta !== 1) {
        throw new Error(`random delta=1 graph n=${n} t=${t} has delta=${out.delta}`);
      }
      updateBucket(st.random, n, adj, out);
    }

    st.elapsedMs = Date.now() - t0;
    stats[n] = st;
    console.log(`Phase 2 n=${n}: structured tested=${st.structured.tested} ` +
      `counter=${st.structured.counter} minMargin=${st.structured.minMargin}; ` +
      `random tested=${st.random.tested} counter=${st.random.counter} ` +
      `minMargin=${st.random.minMargin} (${st.elapsedMs} ms)`);
  }
  return stats;
}

/* ------------------------------------------------------------------ *
 * Phase 3: simulated annealing minimising the margin                 *
 * ------------------------------------------------------------------ */
function saSteps(n) { return n <= 9 ? 2500 : (n <= 12 ? 5000 : 9000); }
function saRestarts(n) { return n <= 9 ? 3 : (n <= 12 ? 4 : 5); }

function pickPair(n, rng) {
  const a = Math.floor(rng() * n);
  let b = Math.floor(rng() * (n - 1));
  if (b >= a) b++;
  return a < b ? [a, b] : [b, a];
}

function saInitialGraph(n, mode, rng, restart) {
  if (restart === 0) return randomTree(n, rng);
  if (restart === 1) {
    const adj = randomTree(n, rng);
    let protect = -1;
    if (mode === 'delta1') {
      const leaves = [];
      for (let v = 0; v < n; v++) if (popcnt[adj[v]] === 1) leaves.push(v);
      protect = leaves[Math.floor(rng() * leaves.length)];
    }
    for (let a = 0; a < n; a++) {
      for (let b = a + 1; b < n; b++) {
        if (hasEdge(adj, a, b)) continue;
        if (a === protect || b === protect) continue;
        if (rng() < 0.12) addEdge(adj, a, b);
      }
    }
    return adj;
  }
  if (restart === 3) {
    // Caterpillar restart: a random spine path with the remaining
    // vertices attached as leaves to spine vertices. This starts the
    // search at large diameter without seeding an exact path.
    const perm = [];
    for (let v = 0; v < n; v++) perm.push(v);
    for (let i = n - 1; i > 0; i--) {
      const j = Math.floor(rng() * (i + 1));
      const t = perm[i]; perm[i] = perm[j]; perm[j] = t;
    }
    const spineLen = Math.max(2, Math.ceil((2 * n) / 3));
    const adj = emptyAdj(n);
    for (let i = 0; i + 1 < spineLen; i++) addEdge(adj, perm[i], perm[i + 1]);
    for (let i = spineLen; i < n; i++) {
      addEdge(adj, perm[i], perm[Math.floor(rng() * spineLen)]);
    }
    return adj;
  }
  if (mode === 'delta1') return randomDelta1Graph(n, rng);
  const adj = randomTree(n, rng);
  let toAdd = 1 + Math.floor(rng() * n);
  let guard = 0;
  while (toAdd > 0 && guard++ < 1000) {
    const [a, b] = pickPair(n, rng);
    if (!hasEdge(adj, a, b)) { addEdge(adj, a, b); toAdd--; }
  }
  return adj;
}

function saPropose(n, adj, rng, delta1Mode) {
  const adj2 = adj.slice();
  const r = rng();
  if (r < 0.25) {
    const [a, b] = pickPair(n, rng);
    if (hasEdge(adj2, a, b)) removeEdge(adj2, a, b);
    else addEdge(adj2, a, b);
  } else if (r < 0.55) {
    const edges = edgeList(n, adj);
    if (edges.length === 0) return null;
    const e = edges[Math.floor(rng() * edges.length)];
    removeEdge(adj2, e[0], e[1]);
    let added = false;
    for (let t = 0; t < 30 && !added; t++) {
      const [a, b] = pickPair(n, rng);
      if (a === e[0] && b === e[1]) continue;
      if (!hasEdge(adj2, a, b)) { addEdge(adj2, a, b); added = true; }
    }
    if (!added) return null;
  } else {
    const leaves = [];
    for (let v = 0; v < n; v++) if (popcnt[adj[v]] === 1) leaves.push(v);
    if (leaves.length === 0) {
      const [a, b] = pickPair(n, rng);
      if (hasEdge(adj2, a, b)) removeEdge(adj2, a, b);
      else addEdge(adj2, a, b);
    } else {
      const leaf = leaves[Math.floor(rng() * leaves.length)];
      const oldNb = idxPow2[adj[leaf] & -adj[leaf]];
      // Bias relocation towards another leaf: attaching a leaf to a
      // leaf tends to lengthen diametral paths in tree-like graphs.
      const preferLeaf = leaves.length > 1 && rng() < 0.6;
      removeEdge(adj2, leaf, oldNb);
      let added = false;
      for (let t = 0; t < 30 && !added; t++) {
        const w = preferLeaf
          ? leaves[Math.floor(rng() * leaves.length)]
          : Math.floor(rng() * n);
        if (w !== leaf && w !== oldNb) { addEdge(adj2, leaf, w); added = true; }
      }
      if (!added) return null;
    }
  }
  if (!isConnectedAdj(n, adj2)) return null;
  if (delta1Mode && minDegreeAdj(n, adj2) !== 1) return null;
  return adj2;
}

function recordSA(res, n, adj, s) {
  const e = s.margin;
  if (e < res.bestEnergy) {
    res.bestEnergy = e;
    res.bestInfo = makeInfo(n, adj, s);
  }
  if (e < 0) {
    res.negativeEvalHits++;
    res.negativeDistinct.add(adj.slice(0, n).join(','));
  } else if (e === 0) {
    res.tightDistinct.add(adj.slice(0, n).join(','));
  }
}

function runSimulatedAnnealing() {
  const results = { general: {}, delta1: {} };
  const out = {};
  for (const mode of ['general', 'delta1']) {
    const rng = mulberry32(mode === 'general' ? SEED_SA_GENERAL : SEED_SA_DELTA1);
    const delta1Mode = mode === 'delta1';
    for (let n = 4; n <= 16; n++) {
      const t0 = Date.now();
      const steps = saSteps(n);
      const restarts = saRestarts(n);
      const res = {
        mode, n, stepsPerRestart: steps, restarts,
        totalSteps: 0, proposals: 0, evaluated: 0, accepted: 0,
        bestEnergy: Infinity, bestInfo: null,
        negativeEvalHits: 0,
        negativeDistinct: new Set(), tightDistinct: new Set(),
        elapsedMs: 0,
      };
      for (let restart = 0; restart < restarts; restart++) {
        let cur = saInitialGraph(n, mode, rng, restart);
        if (!computeScalars(n, cur, out)) throw new Error(`SA ${mode} n=${n}: initial graph disconnected`);
        if (delta1Mode && out.delta !== 1) throw new Error(`SA delta1 n=${n}: initial delta=${out.delta}`);
        res.evaluated++;
        recordSA(res, n, cur, out);
        let curE = out.margin;
        for (let step = 0; step < steps; step++) {
          res.totalSteps++;
          const T = 2.0 * Math.pow(0.02 / 2.0, steps <= 1 ? 1 : step / (steps - 1));
          const prop = saPropose(n, cur, rng, delta1Mode);
          if (!prop) continue;
          res.proposals++;
          if (!computeScalars(n, prop, out)) throw new Error(`SA ${mode} n=${n}: proposal disconnected`);
          res.evaluated++;
          const e = out.margin;
          recordSA(res, n, prop, out);
          const d = e - curE;
          if (d <= 0 || rng() < Math.exp(-d / T)) {
            cur = prop;
            curE = e;
            res.accepted++;
          }
        }
      }
      res.elapsedMs = Date.now() - t0;
      results[mode][n] = res;
      console.log(`Phase 3 SA ${mode} n=${n}: steps=${res.totalSteps} evaluated=${res.evaluated} ` +
        `bestEnergy=${res.bestEnergy} negativeDistinct=${res.negativeDistinct.size} ` +
        `(${res.elapsedMs} ms)`);
    }
  }
  return results;
}

/* ------------------------------------------------------------------ *
 * Report                                                             *
 * ------------------------------------------------------------------ */
function smallestCounterexample(phase1, which) {
  for (let n = 1; n <= 7; n++) {
    const b = phase1[n][which];
    if (b.counter > 0) return { n, bucket: b, info: b.worst };
  }
  return null;
}

function buildReport(phase1, phase2, saResults, pathChecks, totalMs) {
  const L = [];
  const push = (s) => L.push(s === undefined ? '' : s);

  const outTmp = {};
  const p6adj = pathGraph(6);
  computeScalars(6, p6adj, outTmp);
  const p6Info = makeInfo(6, p6adj, outTmp);

  const smallestAll = smallestCounterexample(phase1, 'all');
  const smallestD1 = smallestCounterexample(phase1, 'delta1');

  push('# Candidate inequality `tree(G) >= rad(G) + diam(G) - 1` — exact test report');
  push('');
  push('Script: `test_rad_diam_tree.js` (this directory), run with `node test_rad_diam_tree.js` ' +
    `on Node ${process.version}. This report was generated by that run ` +
    `(total ${totalMs} ms). The files ` + '`agent1_search_report.md`' + ' and ' +
    '`problems.yaml`' + ' were not read.');
  push('');
  push('## Definitions and margin');
  push('');
  push('- `tree(G)`: maximum order of an induced tree of `G` (a subset `S` with `G[S]` ' +
    'connected and acyclic), matching `largestInducedTreeSize` in ' +
    '`ProofGen/Conjecture84.lean`. Computed exactly (brute-force-validated subset search).');
  push('- `rad(G)`: minimum eccentricity; `diam(G)`: maximum eccentricity; ' +
    '`delta(G)`: minimum degree. All graphs are finite, simple, connected.');
  push('- Margin `M(G) = tree(G) - (rad(G) + diam(G) - 1)`. The candidate holds for `G` ' +
    'iff `M(G) >= 0`; a counterexample is `M(G) < 0`; `M(G) = 0` is tight.');
  push('');
  push('## Headline verdict');
  push('');
  if (smallestAll) {
    push(`**The candidate inequality is FALSE.** The smallest counterexample by number of ` +
      `vertices (then by margin, then first in the exhaustive enumeration) has ` +
      `\`n=${smallestAll.n}\`` + `: ${fmtInfo(smallestAll.info)}`);
    push('');
  }
  push(`The canonical example is the path \`P6\`: ${fmtInfo(p6Info)}`);
  push('');
  push('So `tree(P6)=6 < 7 = rad(P6)+diam(P6)-1`, with margin `-1`. `P6` has ' +
    '`delta(P6)=1` and `rad(P6)=3 >= 2`, so the candidate is false even restricted to ' +
    'the `delta(G)=1`, `rad(G)>=2` class. It therefore cannot be used to imply ' +
    '`tree(G) >= 2*rad(G)` on that class (the premise `rad+1 <= diam` is not at issue: ' +
    '`P6` satisfies it, since `3+1 <= 5`). Note that `P6` itself satisfies ' +
    '`tree(G) >= 2*rad(G)` with equality (`6 >= 6`); the candidate is strictly stronger ' +
    'than that bound and is what fails.');
  push('');
  if (smallestD1) {
    push(`Smallest counterexample with \`delta(G)=1\` (same ordering): ` +
      `${fmtInfo(smallestD1.info)}`);
    push('');
  }
  push('## The path family (analytic pattern, verified by the script for n=1..16)');
  push('');
  push('For a path `P_n`: `tree(P_n)=n`, `diam(P_n)=n-1`, ' +
    '`rad(P_n)=ceil((n-1)/2)`, hence');
  push('');
  push('```');
  push('M(P_n) = n - ceil((n-1)/2) - (n-1) + 1 = 2 - ceil((n-1)/2).');
  push('```');
  push('');
  push('Thus `M(P_n)=0` for `n=5`, `M(P_n)=-1` for `n=6,7`, `M(P_n)=-2` for `n=8,9`, ' +
    'and `M(P_n)` decreases by 1 every two vertices. Every path on at least 6 vertices ' +
    '(all of which have `delta=1`) is a counterexample, with increasingly negative margin.');
  push('');
  push('Path values for `n=4..16` (computed by the same exact code):');
  push('');
  push('| n | tree | rad | diam | margin |');
  push('|---:|---:|---:|---:|---:|');
  for (let n = 4; n <= 16; n++) {
    const p = pathChecks[n];
    push(`| ${n} | ${p.tree} | ${p.rad} | ${p.diam} | ${p.margin} |`);
  }
  push('');
  push('## Self-tests');
  push('');
  push('Passed before the main phases (' + selfTestCount + ' assertions): known values for ' +
    'P3, P4, P5, P6, P7, C4, C5, K4, K5, K1,3, K2, K1; the path formula for n=1..16; Gosper ' +
    'combination counts; fast tree(G) vs brute force on all connected labelled graphs ' +
    'with n<=6 and on random graphs with n=7..12; the greedy/combination exact tree(G) ' +
    'path vs an independent subset-DP scan on random graphs with n=14..16.');
  push('');
  push('## Phase 1 — Exhaustive: all connected labelled graphs, n<=7');
  push('');
  push('Every one of the `2^(n choose 2)` labelled graphs was generated; disconnected ' +
    'graphs were discarded by an exact BFS eccentricity computation. "Worst" = lowest margin.');
  push('');
  push('| n | labelled graphs | connected tested | counterexamples | tight | min margin | counterexamples with delta=1 | min margin (delta=1) | counterexamples with delta=1, rad>=2 | min margin (delta=1, rad>=2) |');
  push('|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|');
  for (let n = 1; n <= 7; n++) {
    const st = phase1[n];
    push(`| ${n} | ${st.labeled} | ${st.connected} | ${st.all.counter} | ${st.all.tight} | ${fmtMinMargin(st.all)} | ${st.delta1.counter} | ${fmtMinMargin(st.delta1)} | ${st.delta1RadGe2.counter} | ${fmtMinMargin(st.delta1RadGe2)} |`);
  }
  push('');
  push('Lowest-margin graph for each `n` (all connected graphs), with the number of ' +
    'labelled graphs attaining that minimum margin in parentheses:');
  push('');
  for (let n = 1; n <= 7; n++) {
    const st = phase1[n];
    push(`- n=${n} (min margin ${st.all.minMargin}, attained by ${st.all.worstCount} labelled graphs): ${fmtInfo(st.all.worst)}`);
  }
  push('');
  push('First counterexample encountered in the enumeration for each `n` with counterexamples:');
  push('');
  for (let n = 1; n <= 7; n++) {
    const st = phase1[n];
    if (st.all.counter > 0) push(`- n=${n}: ${fmtInfo(st.all.firstCounter)}`);
  }
  push('');
  push('Margin by radius (exhaustive, all connected graphs). All radii that occur are ' +
    'listed; radii with `rad<=2` never produce counterexamples (see Interpretation):');
  push('');
  for (let n = 1; n <= 7; n++) {
    const parts = [];
    for (const rb of phase1[n].radBreakdown) {
      if (rb.tested > 0) {
        parts.push(`rad=${rb.rad}: tested=${rb.tested} counter=${rb.counter} tight=${rb.tight} minMargin=${rb.minMargin}`);
      }
    }
    push(`- n=${n}: ${parts.join('; ')}`);
  }
  push('');
  push('Exhaustive conclusion for `n<=7`: the candidate holds for every connected graph ' +
    'with `n<=5`, and fails already at `n=6`. Summing the connected-test column gives ' +
    `${[1, 2, 3, 4, 5, 6, 7].reduce((acc, n) => acc + phase1[n].connected, 0)} connected labelled graphs tested in total.`);
  push('');
  push('## Phase 2 — delta(G)=1 graphs, n=4..16');
  push('');
  push('For `n=4..7` this is the exhaustive `delta=1` subcount from Phase 1. ' +
    'For `n=8..16` exhaustive labelled enumeration is infeasible ' +
    '(`2^120` graphs at `n=16`), so the script tested seeded random ' +
    '`delta=1` graphs (uniform random labelled trees, plus trees with a protected ' +
    'pendant vertex and extra core edges at several densities; seed ' +
    '`0x' + SEED_PHASE2.toString(16) + '`) together with deterministic structured families ' +
    '(paths, stars, cycles+leaf, complete+leaf, tadpoles, double stars, brooms, ' +
    'complete binary trees, wheel+leaf, paths/cycles with chords). Structured ' +
    'instances whose minimum degree is not 1 are skipped and counted separately. ' +
    'Counts below are generated instances, not distinct graphs.');
  push('');
  push('| n | source | tested | counterexamples | tight | min margin |');
  push('|---:|---|---:|---:|---:|---:|');
  for (let n = 4; n <= 7; n++) {
    const b = phase1[n].delta1;
    push(`| ${n} | exhaustive (Phase 1) | ${b.tested} | ${b.counter} | ${b.tight} | ${b.minMargin} |`);
  }
  for (let n = 8; n <= 16; n++) {
    const st = phase2[n];
    push(`| ${n} | structured | ${st.structured.tested} | ${st.structured.counter} | ${st.structured.tight} | ${st.structured.minMargin} |`);
    push(`| ${n} | random | ${st.random.tested} | ${st.random.counter} | ${st.random.tight} | ${st.random.minMargin} |`);
  }
  push('');
  push('Structured instances skipped because `delta(G) != 1` (excluded from the ' +
    '`delta=1` counts above): ' +
    [8, 9, 10, 11, 12, 13, 14, 15, 16].map((n) => `n=${n}: ${phase2[n].structuredSkippedNonDelta1}`).join(', ') + '.');
  push('');
  push('Lowest-margin `delta=1` graph found for each `n` (random and structured pools ' +
    'combined for `n>=8`; ties keep the structured-pool winner):');
  push('');
  for (let n = 4; n <= 16; n++) {
    let info = null;
    let src = '';
    if (n <= 7) { info = phase1[n].delta1.worst; src = 'exhaustive'; }
    else if (phase2[n].structured.minMargin <= phase2[n].random.minMargin) {
      info = phase2[n].structured.worst; src = 'structured';
    } else { info = phase2[n].random.worst; src = 'random'; }
    push(`- n=${n} [${src}]: ${fmtInfo(info)}`);
  }
  push('');

  // Aggregate structured families across n=8..16, pooling parameters
  // (the per-parameter breakdown is in the JSON appendix).
  const familyAgg = {};
  for (let n = 8; n <= 16; n++) {
    for (const [fam, b] of Object.entries(phase2[n].families)) {
      const base = fam.split('(')[0];
      if (!familyAgg[base]) {
        familyAgg[base] = { tested: 0, counter: 0, tight: 0, minMargin: Infinity, worst: null };
      }
      const a = familyAgg[base];
      a.tested += b.tested; a.counter += b.counter; a.tight += b.tight;
      if (b.minMargin < a.minMargin) { a.minMargin = b.minMargin; a.worst = b.worst; }
    }
  }
  push('Structured families aggregated over `n=8..16` by base family ' +
    '(parameters pooled; the per-parameter breakdown is in the JSON appendix):');
  push('');
  push('| family | tested instances | counterexamples | tight | min margin |');
  push('|---|---:|---:|---:|---:|');
  for (const fam of Object.keys(familyAgg).sort()) {
    const a = familyAgg[fam];
    push(`| ${fam} | ${a.tested} | ${a.counter} | ${a.tight} | ${a.minMargin} |`);
  }
  push('');

  push('## Phase 3 — Simulated annealing minimising M(G)=tree(G)-(rad(G)+diam(G)-1)');
  push('');
  push('Annealing proposals mix single-edge toggles, edge swaps (remove one edge, add a ' +
    'non-edge) and leaf relocations (biased towards attaching a leaf to another leaf). ' +
    'A proposal is evaluated only if the invariants ' +
    'hold (connected; additionally `delta(G)=1` in the delta=1 run). Acceptance is ' +
    'Metropolis with geometric cooling `T: 2.0 -> 0.02`; equal-energy moves are ' +
    'accepted. Deterministic seeded RNGs: general ' +
    '`0x' + SEED_SA_GENERAL.toString(16) + '`, delta=1 ' +
    '`0x' + SEED_SA_DELTA1.toString(16) + '`. Restarts per `n`: 3 for `n<=9`, 4 for `10<=n<=12`, 5 for `n>=13` ' +
    '(restart types: random tree, tree+extra edges, denser restart, and for the fourth restart a caterpillar); ' +
    'steps per restart: 2500 (`n<=9`), 5000 (`10<=n<=12`), 9000 (`n>=13`). ' +
    '"negative seen" counts distinct labelled graphs with `M(G)<0` whose energy was ' +
    'evaluated during the run (including restart initial graphs).');
  push('');
  for (const mode of ['general', 'delta1']) {
    push(`### Simulated annealing — ${mode === 'general' ? 'general connected graphs' : 'connected graphs with delta(G)=1'}`);
    push('');
    push('| n | steps (all restarts) | graphs evaluated | counterexamples (distinct) seen | tight (distinct) seen | best energy found |');
    push('|---:|---:|---:|---:|---:|---:|');
    for (let n = 4; n <= 16; n++) {
      const r = saResults[mode][n];
      push(`| ${n} | ${r.totalSteps} | ${r.evaluated} | ${r.negativeDistinct.size} | ${r.tightDistinct.size} | ${r.bestEnergy} |`);
    }
    push('');
    push('Best graph found for each `n`:');
    push('');
    for (let n = 4; n <= 16; n++) {
      const r = saResults[mode][n];
      push(`- n=${n}: ${fmtInfo(r.bestInfo)}`);
    }
    push('');
  }

  push('## Interpretation');
  push('');
  push('- The candidate is false in general, and false already for `delta(G)=1` ' +
    'graphs with `rad(G)>=2` (witness `P6`, and indeed every `P_n` with `n>=6`). ' +
    'Hence the proposed route from the candidate to `tree(G) >= 2*rad(G)` via ' +
    '`rad+1 <= diam` cannot work: its premise is disproved, even though the ' +
    'implication target itself remains consistent with all tested graphs. ' +
    'For instance `tree(P_n)=n >= 2*rad(P_n)` for every `n`, with equality at `n=6`.');
  push('- A useful sanity check on where counterexamples can live: a shortest ' +
    'diametral path is an induced tree, so `tree(G) >= diam(G)+1` always, giving ' +
    '`M(G) >= 2 - rad(G)`. The candidate therefore automatically holds whenever ' +
    '`rad(G) <= 2`. The exhaustive radius breakdown in Phase 1 confirms this: all ' +
    'counterexamples have `rad>=3`, which also forces `n>=6`.');
  push('- The exhaustive phase is a proof for `n<=7` only (labelled enumeration). ' +
    'For `n>=8` the findings are computational evidence from the stated random, ' +
    'structured and annealing searches, not exhaustive proofs. Annealing best ' +
    'energies are best-found values, not certified optima; the path family gives ' +
    'the closed-form margins tabulated above for comparison. Random/structured ' +
    'counts are generated instances (duplicates across instances are not removed), ' +
    'except for the distinct-graph counts reported for annealing.');
  push('');
  push('## Machine-readable summary (JSON)');
  push('');
  push('Graph records in the JSON give edge lists only (the redundant adjacency and ' +
    'degree arrays shown in the prose tables are omitted here).');
  push('');
  push('```json');
  const phase1Json = {};
  for (let n = 1; n <= 7; n++) {
    const st = phase1[n];
    phase1Json[n] = {
      labelled: st.labeled, connected: st.connected,
      all: bucketSummary(st.all),
      delta1: bucketSummary(st.delta1),
      delta1RadGe2: bucketSummary(st.delta1RadGe2),
      radBreakdown: st.radBreakdown.filter((r) => r.tested > 0),
    };
  }
  const phase2Json = {};
  for (let n = 8; n <= 16; n++) {
    const st = phase2[n];
    const families = {};
    for (const [fam, b] of Object.entries(st.families)) families[fam] = bucketSummaryLite(b);
    phase2Json[n] = {
      structured: bucketSummary(st.structured),
      structuredSkippedNonDelta1: st.structuredSkippedNonDelta1,
      random: bucketSummary(st.random),
      families,
    };
  }
  const saJson = {};
  for (const mode of ['general', 'delta1']) {
    saJson[mode] = {};
    for (let n = 4; n <= 16; n++) {
      const r = saResults[mode][n];
      saJson[mode][n] = {
        stepsPerRestart: r.stepsPerRestart, restarts: r.restarts,
        totalSteps: r.totalSteps, proposals: r.proposals,
        evaluated: r.evaluated, accepted: r.accepted,
        bestEnergy: r.bestEnergy, bestInfo: r.bestInfo,
        negativeEvalHits: r.negativeEvalHits,
        negativeDistinct: r.negativeDistinct.size,
        tightDistinct: r.tightDistinct.size,
      };
    }
  }
  const summary = {
    candidate: 'tree(G) >= rad(G) + diam(G) - 1',
    margin: 'M(G) = tree(G) - rad(G) - diam(G) + 1; counterexample iff M(G) < 0',
    treeDefinition: 'order of a largest induced tree (exact)',
    verdict: smallestAll ? 'FALSE' : 'no counterexample found in tested scope',
    smallestCounterexample: smallestAll ? smallestAll.info : null,
    smallestDelta1Counterexample: smallestD1 ? smallestD1.info : null,
    pathP6: p6Info,
    paths: pathChecks,
    phase1ExhaustiveNLe7: phase1Json,
    phase2Delta1N8To16: phase2Json,
    phase3SimulatedAnnealing: saJson,
    seeds: {
      phase2: `0x${SEED_PHASE2.toString(16)}`,
      saGeneral: `0x${SEED_SA_GENERAL.toString(16)}`,
      saDelta1: `0x${SEED_SA_DELTA1.toString(16)}`,
      selfTest: `0x${SEED_SELFTEST.toString(16)}`,
    },
    nodeVersion: process.version,
  };
  // Omit the redundant adjacency/degree arrays of graph records in JSON
  // (the edge lists already determine the graphs); this keeps the
  // appendix readable without losing any graph.
  push(JSON.stringify(summary,
    (key, value) => (key === 'adj' || key === 'degrees' ? undefined : value), 2));
  push('```');
  push('');
  return L.join('\n');
}

/* ------------------------------------------------------------------ *
 * Main                                                               *
 * ------------------------------------------------------------------ */
function main() {
  const args = process.argv.slice(2);
  const t0 = Date.now();
  runSelfTests();
  if (args.includes('--selftest-only')) {
    console.log('Self-test-only mode: no phases run, no report written.');
    return;
  }
  const phase1 = runPhase1();
  if (args.includes('--phase1-only')) {
    console.log('Phase-1-only mode: no report written.');
    console.log(`Elapsed: ${Date.now() - t0} ms`);
    return;
  }
  const phase2 = runPhase2();

  const pathChecks = {};
  {
    const out = {};
    for (let n = 1; n <= 16; n++) {
      const adj = pathGraph(n);
      if (!computeScalars(n, adj, out)) throw new Error(`path check P${n} disconnected`);
      pathChecks[n] = makeInfo(n, adj, out);
    }
  }

  const saResults = runSimulatedAnnealing();
  const md = buildReport(phase1, phase2, saResults, pathChecks, Date.now() - t0);
  fs.writeFileSync(REPORT_PATH, md);
  console.log(`Report written to ${REPORT_PATH}`);
  console.log(`Elapsed: ${Date.now() - t0} ms`);
}

main();
