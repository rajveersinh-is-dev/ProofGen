'use strict';
/*
 * hunt_r5_plus.js
 * Search for counterexamples to:  largestInducedTreeSize(G) >= 2*rad(G)
 * restricted to the r >= 5 "open core":
 *   delta(G)=1, rad(G)>=5, rad(G)+1 <= diam(G) <= 2*rad(G)-3,
 *   every leaf neighbor v has ecc(v) <= 2*rad(G)-3,  11 <= n <= 30.
 *
 * largestInducedTreeSize(G) = max number of vertices in an induced subgraph
 * of G that is a tree.  A counterexample in the core is a graph passing the
 * filters above for which NO induced tree on K=2*rad(G) vertices exists
 * (then the largest induced tree has < K vertices, by leaf-pruning a larger
 * induced tree to a connected induced subtree on exactly K vertices).
 *
 * The capped decision problem "induced tree on >=K vertices?" is solved by
 * an exact include/exclude DFS over connected induced trees: a connected set
 * S is grown by one candidate at a time; a vertex with >=2 neighbours in S
 * can never join (it would create a cycle), a candidate has exactly 1
 * neighbour in S.  Branching include/exclude on one candidate is complete;
 * pruning uses the component of still-allowed vertices containing S.
 * A node/wall budget makes the search inconclusive (never a false "none").
 */
const fs = require('fs');
const path = require('path');

const START_MS = Date.now();

const args = process.argv.slice(2);
let BUDGET_MS = 120000;
let OUT_PATH = null; // nothing is written unless --write or --out <path> is given
let SEED = 1234567;
let SELF_TEST = false;
for (let i = 0; i < args.length; i++) {
  const a = args[i];
  if (a.startsWith('--budget-ms=')) BUDGET_MS = parseInt(a.slice('--budget-ms='.length), 10) || BUDGET_MS;
  else if (a === '--out') OUT_PATH = path.resolve(args[++i] || '');
  else if (a.startsWith('--out=')) OUT_PATH = path.resolve(a.slice('--out='.length));
  else if (a === '--write') OUT_PATH = path.join(__dirname, 'tinsel_r5_hunt.md');
  else if (a.startsWith('--seed=')) SEED = parseInt(a.slice('--seed='.length), 10) || SEED;
  else if (a === '--self-test') SELF_TEST = true;
  else if (a === '--help') { console.log('usage: node hunt_r5_plus.js [--budget-ms=<ms>] [--seed=<n>] [--write] [--out <path>] [--self-test]'); process.exit(0); }
}
if (OUT_PATH === '') { console.error('--out needs a path'); process.exit(2); }

// ---------------- utilities ----------------
const POP8 = new Uint8Array(256);
for (let i = 1; i < 256; i++) POP8[i] = POP8[i >> 1] + (i & 1);
function popcount(x) {
  return POP8[x & 255] + POP8[(x >> 8) & 255] + POP8[(x >> 16) & 255] + POP8[(x >>> 24) & 255];
}
function mulberry32(seed) {
  let a = seed >>> 0;
  return function () {
    a = (a + 0x6D2B79F5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
function hashMasks(n, masks) {
  let h = 0x811c9dc5 >>> 0;
  h = Math.imul(h ^ (n + 0x9e3779b9), 0x01000193) >>> 0;
  for (let i = 0; i < n; i++) {
    h = Math.imul(h ^ (masks[i] >>> 0), 0x01000193) >>> 0;
    h = Math.imul(h ^ ((masks[i] >>> 16) >>> 0), 0x85ebca6b) >>> 0;
  }
  return h >>> 0;
}
function masksFromEdges(n, edges) {
  const masks = new Array(n).fill(0);
  for (const e of edges) {
    const u = e[0], v = e[1];
    if (u === v || u < 0 || v < 0 || u >= n || v >= n) continue;
    masks[u] |= (1 << v);
    masks[v] |= (1 << u);
  }
  return masks;
}
function edgesFromMasks(n, masks) {
  const out = [];
  for (let u = 0; u < n; u++) for (let v = u + 1; v < n; v++) if ((masks[u] >> v) & 1) out.push([u, v]);
  return out;
}
function adjListFromMasks(n, masks) {
  const adj = [];
  for (let u = 0; u < n; u++) {
    const lst = [];
    let m = masks[u];
    while (m) { const lsb = m & -m; lst.push(31 - Math.clz32(lsb)); m ^= lsb; }
    adj.push(lst);
  }
  return adj;
}
function graphKey(n, masks) { return n + '|' + masks.join(','); }
function adjRows(n, masks) {
  const rows = [];
  for (let u = 0; u < n; u++) {
    let s = '';
    for (let v = 0; v < n; v++) s += ((masks[u] >> v) & 1) ? '1' : '0';
    rows.push(s);
  }
  return rows;
}

// ---------------- metrics / core filter ----------------
function computeMetrics(n, masks) {
  const allMask = (1 << n) - 1;
  const deg = new Array(n);
  let delta = Infinity;
  for (let i = 0; i < n; i++) { deg[i] = popcount(masks[i]); if (deg[i] < delta) delta = deg[i]; }
  const ecc = new Array(n).fill(-1);
  let connected = false;
  let rad = null, diam = null, diamPair = [0, 0];
  // BFS from vertex 0 first for connectivity (mask BFS)
  {
    let visited = 0, frontier = 1 << 0;
    while (frontier) {
      visited |= frontier;
      let next = 0, f = frontier;
      while (f) { const lsb = f & -f; const v = 31 - Math.clz32(lsb); f ^= lsb; next |= masks[v]; }
      frontier = next & ~visited & allMask;
    }
    connected = (visited === allMask);
  }
  if (connected) {
    let mn = Infinity, mx = -1;
    for (let src = 0; src < n; src++) {
      let visited = 0, frontier = 1 << src, d = 0, e = -1;
      while (frontier) {
        visited |= frontier;
        if (visited === allMask) { e = d; break; }
        let next = 0, f = frontier;
        while (f) { const lsb = f & -f; const v = 31 - Math.clz32(lsb); f ^= lsb; next |= masks[v]; }
        frontier = next & ~visited & allMask;
        d++;
      }
      ecc[src] = e;
      if (e < mn) mn = e;
      if (e > mx) { mx = e; diamPair = [src, 0]; }
    }
    // diam pair: find a farthest vertex from diamPair[0] by one more BFS
    {
      const src = diamPair[0];
      let visited = 0, frontier = 1 << src, d = 0;
      while (frontier) {
        visited |= frontier;
        let next = 0, f = frontier;
        while (f) { const lsb = f & -f; const v = 31 - Math.clz32(lsb); f ^= lsb; next |= masks[v]; }
        const nf = next & ~visited & allMask;
        if (!nf) { let mm = frontier; while (mm) { const lsb = mm & -mm; diamPair[1] = 31 - Math.clz32(lsb); break; } break; }
        frontier = nf; d++;
      }
      void d;
    }
    rad = mn; diam = mx;
  }
  const leaves = [];
  for (let i = 0; i < n; i++) if (deg[i] === 1) leaves.push(i);
  let leafNeighborMaxEcc = null;
  const leafNeighborViolations = [];
  if (connected && leaves.length) {
    let mx = -1;
    for (const lf of leaves) {
      const lsb = masks[lf] & -masks[lf];
      const nb = 31 - Math.clz32(lsb);
      if (ecc[nb] > mx) mx = ecc[nb];
      leafNeighborViolations.push([lf, nb, ecc[nb]]);
    }
    leafNeighborMaxEcc = mx;
  }
  return { n, deg, delta, ecc, connected, rad, diam, diamPair, leaves, leafNeighborMaxEcc, leafNeighborViolations };
}
function coreCheck(mt) {
  const reasons = [];
  if (!mt.connected) { reasons.push('disconnected'); return { pass: false, reasons }; }
  if (mt.delta !== 1) reasons.push('delta!=1 (delta=' + mt.delta + ')');
  if (mt.rad < 5) reasons.push('rad<5 (rad=' + mt.rad + ')');
  if (!(mt.diam >= mt.rad + 1)) reasons.push('diam<rad+1 (diam=' + mt.diam + ',rad=' + mt.rad + ')');
  if (!(mt.diam <= 2 * mt.rad - 3)) reasons.push('diam>2rad-3 (diam=' + mt.diam + ',rad=' + mt.rad + ')');
  const cap = 2 * mt.rad - 3;
  for (const trip of mt.leafNeighborViolations) {
    if (trip[2] > cap) { reasons.push('leaf-neighbor ecc>2rad-3 (leaf ' + trip[0] + ' nb ' + trip[1] + ' ecc=' + trip[2] + ' cap=' + cap + ')'); break; }
  }
  return { pass: reasons.length === 0, reasons, cap };
}
function corePenalty(mt) {
  if (!mt.connected) return 1000;
  let p = 0;
  if (mt.rad < 5) p += (5 - mt.rad) * 30;
  if (mt.diam < mt.rad + 1) p += (mt.rad + 1 - mt.diam) * 30;
  if (mt.diam > 2 * mt.rad - 3) p += (mt.diam - (2 * mt.rad - 3)) * 30;
  if (mt.delta !== 1) p += Math.abs(mt.delta - 1) * 30;
  const cap = 2 * mt.rad - 3;
  for (const trip of mt.leafNeighborViolations) if (trip[2] > cap) p += (trip[2] - cap) * 15;
  return p;
}

// ---------------- heuristic induced-tree lower bound ----------------
// Randomized greedy growth: maintain connected S; repeatedly add a vertex
// with exactly one neighbour in S (keeps the induced subgraph a tree).
function heuristicLargest(masks, n, trials, seed) {
  const rng = mulberry32(seed);
  const allMask = (1 << n) - 1;
  let best = 0, bestMask = 0;
  const deg = masks.map(m => popcount(m));
  for (let t = 0; t < trials; t++) {
    let start;
    if (t === 0) { start = 0; for (let i = 1; i < n; i++) if (deg[i] > deg[start]) start = i; }
    else if (t === 1) { start = 0; for (let i = 1; i < n; i++) if (deg[i] < deg[start]) start = i; }
    else start = (rng() * n) | 0;
    let S = 1 << start, size = 1;
    const cands = [];
    while (true) {
      cands.length = 0;
      for (let v = 0; v < n; v++) {
        if ((S >> v) & 1) continue;
        if (popcount(masks[v] & S) === 1) cands.push(v);
      }
      if (!cands.length) break;
      let chosen;
      const mode = t % 4;
      if (t >= 4 && rng() < 0.75) {
        chosen = cands[(rng() * cands.length) | 0];
      } else if (mode === 0) { // max external degree
        chosen = cands[0]; let bs = -1;
        for (const v of cands) { const s = popcount(masks[v] & ~S & allMask); if (s > bs) { bs = s; chosen = v; } }
      } else if (mode === 1) { // min external degree
        chosen = cands[0]; let bs = Infinity;
        for (const v of cands) { const s = popcount(masks[v] & ~S & allMask); if (s < bs) { bs = s; chosen = v; } }
      } else if (mode === 2) { // max total degree
        chosen = cands[0]; let bs = -1;
        for (const v of cands) if (deg[v] > bs) { bs = deg[v]; chosen = v; }
      } else { // min total degree
        chosen = cands[0]; let bs = Infinity;
        for (const v of cands) if (deg[v] < bs) { bs = deg[v]; chosen = v; }
      }
      S |= (1 << chosen); size++;
    }
    if (size > best) { best = size; bestMask = S; if (best === n) break; }
  }
  return { best, witnessMask: bestMask };
}

// ---------------- exact capped induced-tree decision ----------------
function findInducedTree(masks, n, K, nodeBudget, opts) {
  opts = opts || {};
  const deadline = opts.deadlineMs || Infinity;
  const candidateMode = opts.candidateMode || 0; // 0 min external, 1 max external
  const adjList = adjListFromMasks(n, masks);
  const deg = masks.map(m => popcount(m));
  const allMask = (1 << n) - 1;
  const rootOrder = [];
  for (let i = 0; i < n; i++) rootOrder.push(i);
  if (opts.order === 1) rootOrder.sort((a, b) => deg[b] - deg[a]);
  else if (opts.order === 2) rootOrder.sort((a, b) => deg[a] - deg[b]);
  else if (opts.order === 3) rootOrder.reverse();
  let nodes = 0, aborted = false, witness = 0;
  function dfs(S, X, size) {
    if (aborted) return false;
    nodes++;
    if (nodes > nodeBudget) { aborted = true; return false; }
    if ((nodes & 32767) === 0 && Date.now() > deadline) { aborted = true; return false; }
    if (size >= K) { witness = S; return true; }
    let forb = 0;
    const cands = [];
    for (let v = 0; v < n; v++) {
      const bit = 1 << v;
      if ((S & bit) || (X & bit)) continue;
      const c = popcount(masks[v] & S);
      if (c >= 2) forb |= bit;
      else if (c === 1) cands.push(v);
    }
    if (!cands.length) return false;
    const allowed = allMask & ~X & ~forb;
    if (popcount(allowed) < K) return false;
    // component of allowed containing S: any feasible completion lies inside it
    let comp = S, frontier = S;
    while (frontier) {
      let next = 0, f = frontier;
      while (f) {
        const lsb = f & -f; const v = 31 - Math.clz32(lsb); f ^= lsb;
        const nbrs = adjList[v];
        for (let i = 0; i < nbrs.length; i++) {
          const bit = 1 << nbrs[i];
          if ((allowed & bit) && !(comp & bit)) next |= bit;
        }
      }
      comp |= next; frontier = next;
    }
    if (popcount(comp) < K) return false;
    // branch candidate: most (mode1) / least (mode0) constraining
    let chosen = cands[0], bestScore = null;
    for (const v of cands) {
      const ext = popcount(masks[v] & allowed & ~(S | (1 << v)));
      const score = candidateMode === 0 ? ext * 100 - deg[v] : -ext * 100 + deg[v];
      if (bestScore === null || score < bestScore) { bestScore = score; chosen = v; }
    }
    if (dfs(S | (1 << chosen), X, size + 1)) return true;
    if (aborted) return false;
    return dfs(S, X | (1 << chosen), size);
  }
  let excludedBefore = 0;
  for (let ri = 0; ri < n; ri++) {
    if (n - ri < K) break;
    const s = rootOrder[ri];
    if (dfs(1 << s, excludedBefore, 1)) return { status: 'found', witnessMask: witness, nodes };
    if (aborted) return { status: 'budget', witnessMask: 0, nodes };
    excludedBefore |= (1 << s);
  }
  return { status: 'none', witnessMask: 0, nodes };
}

// independent brute-force check over all K-subsets (only when C(n,K) small enough)
function combinationCount(n, k, cap) {
  k = Math.min(k, n - k);
  let r = 1;
  for (let i = 1; i <= k; i++) { r = r * (n - k + i) / i; if (r > cap) return r; }
  return r;
}
function bruteForceNoTree(masks, n, K) {
  const idx = [];
  for (let i = 0; i < K; i++) idx.push(i);
  let checked = 0;
  while (true) {
    checked++;
    let S = 0;
    for (const v of idx) S |= (1 << v);
    let edgeSum = 0;
    for (const v of idx) edgeSum += popcount(masks[v] & S);
    if (edgeSum === 2 * (K - 1)) {
      // connected?
      let comp = S & -S, frontier = comp;
      while (frontier) {
        let next = 0, f = frontier;
        while (f) { const lsb = f & -f; const v = 31 - Math.clz32(lsb); f ^= lsb; next |= masks[v]; }
        frontier = next & S & ~comp; comp |= frontier;
      }
      if (comp === S) return { status: 'found', witnessMask: S, checked };
    }
    let i = K - 1;
    while (i >= 0 && idx[i] === n - K + i) i--;
    if (i < 0) break;
    idx[i]++;
    for (let j = i + 1; j < K; j++) idx[j] = idx[j - 1] + 1;
  }
  return { status: 'none', witnessMask: 0, checked };
}
function shortestPathMask(masks, n, src, dst) {
  const adj = adjListFromMasks(n, masks);
  const parent = new Array(n).fill(-2);
  parent[src] = -1;
  const q = [src];
  for (let h = 0; h < q.length; h++) {
    const u = q[h];
    if (u === dst) break;
    for (const w of adj[u]) if (parent[w] === -2) { parent[w] = u; q.push(w); }
  }
  let mask = 0, cur = dst;
  while (cur !== -1 && cur !== undefined && cur !== null) { mask |= (1 << cur); cur = parent[cur]; }
  return mask;
}
function verifyIsTree(masks, n, S) {
  const verts = [];
  for (let v = 0; v < n; v++) if ((S >> v) & 1) verts.push(v);
  if (!verts.length) return false;
  let edgeSum = 0;
  for (const v of verts) edgeSum += popcount(masks[v] & S);
  if (edgeSum !== 2 * (verts.length - 1)) return false;
  let comp = 1 << verts[0], frontier = comp;
  while (frontier) {
    let next = 0, f = frontier;
    while (f) { const lsb = f & -f; const v = 31 - Math.clz32(lsb); f ^= lsb; next |= masks[v]; }
    frontier = next & S & ~comp; comp |= frontier;
  }
  return comp === S;
}

// ---------------- global stats / records ----------------
const START = START_MS;
const structuredDeadline = START + BUDGET_MS * 0.30;
const randomDeadline = START + BUDGET_MS * 0.46;
const saDeadline = START + BUDGET_MS * 0.93;
const hardDeadline = START + BUDGET_MS - 4000;

const checkedCache = new Map(); // key -> record (core graphs only)
const noncoreKeys = new Set();  // keys of graphs already shown non-core (capped)
function hasChecked(key) { return checkedCache.has(key) || noncoreKeys.has(key); }
const records = [];             // core records with exact/heuristic outcome
const saStarts = [];            // {n,masks,label} pool
const saStartKeys = new Set();
const saStartCountByN = new Map();
function maybeAddSaStart(n, masks, label, penalty) {
  if (penalty > 90) return;
  const key = graphKey(n, masks);
  if (saStartKeys.has(key)) return;
  const perN = saStartCountByN.get(n) || 0;
  if (perN >= 14) return;
  saStartKeys.add(key);
  saStartCountByN.set(n, perN + 1);
  saStarts.push({ n, masks: masks.slice(), label });
}
const crossCheck = { attempted: 0, found: 0, noneMismatch: 0, budget: 0 };
let heurRefutedSeq = 0;
let SELFTEST = { cases: 0, mismatches: [] };
let SA_BEST_EVER = { diff: Infinity, n: null, rad: null, LB: null, K: null, key: null };

const counters = {
  structured: { raw: 0, uniquePlanned: 0, processedUnique: 0, cutOff: false },
  random: { attempted: 0 },
  sa: { proposals: 0, accepted: 0, tabuRejected: 0, restarts: 0, exactAttemptedKeys: new Set(), coreSeen: new Set() },
};
const familyRaw = new Map(), familyUnique = new Map();
let foundCounterexample = null; // {record, verification}

function processGraph(n, masks, label, phase, exactNodeBudget, exactWallMs, heurTrials) {
  const key = graphKey(n, masks);
  if (hasChecked(key)) return { duplicate: true, record: checkedCache.get(key) || null };
  const mt = computeMetrics(n, masks);
  const penalty = corePenalty(mt);
  maybeAddSaStart(n, masks, label, penalty);
  const core = coreCheck(mt);
  if (!core.pass) {
    if (noncoreKeys.size < 300000) noncoreKeys.add(key);
    const rec = { status: 'noncore', n, masks: masks.slice(), label, phase, mt };
    return { duplicate: false, record: rec };
  }
  const K = 2 * mt.rad;
  const heur = heuristicLargest(masks, n, heurTrials, hashMasks(n, masks));
  let mEdges = 0;
  for (let i = 0; i < n; i++) mEdges += popcount(masks[i]);
  mEdges /= 2;
  let rec = {
    status: null, n, masks: masks.slice(), label, phase, mt, K, m: mEdges,
    LB: heur.best, LBwitnessMask: heur.witnessMask,
    exactNodes: 0, witnessMask: 0, verifyInfo: null, exactL: null,
  };
  if (heur.best >= K) {
    rec.status = 'refuted-heuristic';
    rec.witnessMask = heur.witnessMask;
    if (!verifyIsTree(masks, n, rec.witnessMask)) { // should never happen; fall through to exact
      rec.status = null;
    } else {
      // Cross-check the exact DFS on a deterministic subset of heuristic refutations.
      heurRefutedSeq++;
      if (heurRefutedSeq % 211 === 1) {
        crossCheck.attempted++;
        const ex = findInducedTree(masks, n, K, Math.min(exactNodeBudget, 500000), { deadlineMs: Date.now() + 2000, order: heurRefutedSeq % 4, candidateMode: heurRefutedSeq % 2 });
        if (ex.status === 'found') crossCheck.found++;
        else if (ex.status === 'none') crossCheck.noneMismatch++; // would indicate a DFS bug; reported verbatim
        else crossCheck.budget++;
      }
    }
  }
  if (!rec.status) {
    const ex = findInducedTree(masks, n, K, exactNodeBudget, { deadlineMs: Date.now() + exactWallMs, order: 0, candidateMode: 0 });
    rec.exactNodes = ex.nodes;
    if (ex.status === 'found') { rec.status = 'refuted-exact'; rec.witnessMask = ex.witnessMask; rec.LB = Math.max(rec.LB, popcount(ex.witnessMask)); }
    else if (ex.status === 'none') { rec.status = 'counterexample-candidate'; }
    else { rec.status = 'inconclusive'; }
  }
  checkedCache.set(key, rec);
  records.push(rec);
  if (rec.status === 'counterexample-candidate') {
    const verification = verifyCounterexample(rec);
    rec.verifyInfo = verification;
    if (verification.outcome === 'refuted') {
      rec.status = 'refuted-verification';
      rec.witnessMask = verification.witnessMask;
    } else if (verification.outcome === 'verified-none') {
      rec.status = 'counterexample-verified';
      rec.exactL = verification.exactL;
    } else {
      rec.status = 'counterexample-candidate';
      rec.exactL = verification.exactL;
    }
    foundCounterexample = { record: rec, verification };
  }
  return { duplicate: false, record: rec };
}

function verifyCounterexample(rec) {
  const { n, masks, K, mt } = rec;
  const info = { outcome: 'candidate-only', exactL: null, secondary: null, brute: null, primaryNodes: rec.exactNodes };
  // Secondary exact DFS: different root order + candidate heuristic, large budget.
  const sec = findInducedTree(masks, n, K, 20000000, { deadlineMs: Date.now() + 60000, order: 1, candidateMode: 1 });
  info.secondary = { status: sec.status, nodes: sec.nodes };
  if (sec.status === 'found') { info.outcome = 'refuted'; info.witnessMask = sec.witnessMask; return info; }
  // Brute force over all K-subsets when feasible (independent algorithm).
  const combos = combinationCount(n, K, 60000000);
  info.bruteCombos = combos;
  if (combos <= 60000000) {
    const bf = bruteForceNoTree(masks, n, K);
    info.brute = { status: bf.status, checked: bf.checked };
    if (bf.status === 'found') { info.outcome = 'refuted'; info.witnessMask = bf.witnessMask; return info; }
  }
  if (sec.status === 'none') info.outcome = 'verified-none';
  // Exact largest induced tree size by binary search on the decision problem.
  // Lower bound: a shortest diametral path is an induced path on diam+1 vertices.
  const pathMask = shortestPathMask(masks, n, mt.diamPair[0], mt.diamPair[1]);
  let lo = popcount(pathMask);
  if (!verifyIsTree(masks, n, pathMask)) lo = Math.min(lo, K - 1);
  let hi = K - 1, loWitness = pathMask;
  while (lo < hi) {
    const mid = Math.ceil((lo + hi + 1) / 2);
    const ex = findInducedTree(masks, n, mid, 20000000, { deadlineMs: Date.now() + 60000, order: 2, candidateMode: 1 });
    if (ex.status === 'found') { lo = mid; loWitness = ex.witnessMask; }
    else if (ex.status === 'none') { hi = mid - 1; }
    else break;
  }
  if (lo >= mt.diam + 1 && hi === lo) info.exactL = lo;
  else if (info.outcome === 'verified-none') info.exactL = lo; // lo feasible, hi==lo unless budget broke search
  info.loWitnessMask = loWitness;
  return info;
}

// ---------------- structured constructions ----------------
function buildGraphItem(list, family, label, n, edges) {
  if (n < 11 || n > 30) return;
  counters.structured.raw++;
  familyRaw.set(family, (familyRaw.get(family) || 0) + 1);
  list.push({ n, masks: masksFromEdges(n, edges), family, label });
}
function attachVariant(list, base, newN, extraEdges, suffix) {
  if (newN < 11 || newN > 30) return;
  const masks = new Array(newN).fill(0);
  for (let i = 0; i < base.n; i++) masks[i] = base.masks[i];
  for (const e of extraEdges) {
    masks[e[0]] |= (1 << e[1]); masks[e[1]] |= (1 << e[0]);
  }
  counters.structured.raw++;
  familyRaw.set('base+leaves/tails', (familyRaw.get('base+leaves/tails') || 0) + 1);
  list.push({ n: newN, masks, family: 'base+leaves/tails', label: base.label + suffix });
}
function generateStructured() {
  const list = [];
  const circSets = [[1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 3, 4], [1, 3, 5], [2, 3], [1, 2, 3, 4], [1, 4, 6], [2, 4]];
  for (let n = 11; n <= 30; n++) {
    // cycle
    let edges = [];
    for (let i = 0; i < n; i++) edges.push([i, (i + 1) % n]);
    buildGraphItem(list, 'cycle', 'cycle C_' + n, n, edges);
    // path (tree sanity family; never a counterexample, filtered by induced-tree=whole)
    edges = [];
    for (let i = 0; i + 1 < n; i++) edges.push([i, i + 1]);
    buildGraphItem(list, 'path', 'path P_' + n, n, edges);
    // circulants
    for (const S of circSets) {
      edges = [];
      for (const s of S) {
        if (s * 2 === n) { for (let i = 0; i < s; i++) edges.push([i, i + s]); }
        else if (s * 2 < n) { for (let i = 0; i < n; i++) { const a = i, b = (i + s) % n; edges.push([Math.min(a, b), Math.max(a, b)]); } }
      }
      buildGraphItem(list, 'circulant', 'circulant C_' + n + '(' + S.join(',') + ')', n, edges);
    }
    // Mobius ladder (even n): cycle + opposite matching
    if (n % 2 === 0) {
      edges = [];
      for (let i = 0; i < n; i++) edges.push([i, (i + 1) % n]);
      for (let i = 0; i < n / 2; i++) edges.push([i, i + n / 2]);
      buildGraphItem(list, 'mobius-ladder', 'mobius-ladder n=' + n, n, edges);
    }
    // wheel
    edges = [];
    for (let i = 0; i < n - 1; i++) edges.push([i, (i + 1) % (n - 1)]);
    for (let i = 0; i < n - 1; i++) edges.push([i, n - 1]);
    buildGraphItem(list, 'wheel', 'wheel W_' + n, n, edges);
  }
  // generalized Petersen GP(p,k), 2p vertices
  for (let p = 6; p <= 15; p++) {
    for (let k = 1; k <= Math.floor((p - 1) / 2); k++) {
      const n = 2 * p, edges = [];
      for (let i = 0; i < p; i++) { edges.push([i, (i + 1) % p]); edges.push([i, i + p]); edges.push([p + i, p + ((i + k) % p)]); }
      buildGraphItem(list, 'gen-petersen', 'GP(' + p + ',' + k + ')', n, edges);
    }
  }
  // grids / ladders P_a x P_b
  for (let a = 2; a <= 6; a++) for (let b = 2; b <= 10; b++) {
    const n = a * b; if (n < 11 || n > 30) continue;
    const edges = [];
    const id = (x, y) => x * b + y;
    for (let x = 0; x < a; x++) for (let y = 0; y < b; y++) {
      if (x + 1 < a) edges.push([id(x, y), id(x + 1, y)]);
      if (y + 1 < b) edges.push([id(x, y), id(x, y + 1)]);
    }
    buildGraphItem(list, 'grid', 'grid P_' + a + 'xP_' + b, n, edges);
  }
  // cycle blowups (independent and clique), uniform-ish cluster sizes
  function blowup(baseKind, m, sizes, clique) {
    const starts = [];
    let tot = 0;
    for (const s of sizes) { starts.push(tot); tot += s; }
    const edges = [];
    const nbhd = (i) => baseKind === 'cycle' ? [(i + 1) % m, (i - 1 + m) % m] : (i + 1 < m ? [i + 1] : []);
    for (let i = 0; i < m; i++) {
      if (clique) for (let u = starts[i]; u < starts[i] + sizes[i]; u++) for (let v = u + 1; v < starts[i] + sizes[i]; v++) edges.push([u, v]);
      for (const j of nbhd(i)) {
        if (j <= i && baseKind === 'cycle') continue;
        for (let u = starts[i]; u < starts[i] + sizes[i]; u++) for (let v = starts[j]; v < starts[j] + sizes[j]; v++) edges.push([Math.min(u, v), Math.max(u, v)]);
      }
    }
    return { n: tot, edges };
  }
  for (let m = 5; m <= 15; m++) {
    for (let t = 1; t <= 4; t++) {
      for (let variant = 0; variant < 3; variant++) {
        const sizes = [];
        let tot = 0;
        for (let i = 0; i < m; i++) {
          let s = t;
          if (variant === 1 && i === 0) s = t + 1;
          if (variant === 2 && i % 2 === 0) s = t + 1;
          sizes.push(s); tot += s;
        }
        if (tot < 11 || tot > 30) continue;
        for (const clique of [false, true]) {
          const g = blowup('cycle', m, sizes, clique);
          buildGraphItem(list, clique ? 'cycle-blowup-clique' : 'cycle-blowup-independent',
            'C_' + m + '[' + (clique ? 'K' : 'I') + '] sizes=' + sizes.join('+'), g.n, g.edges);
        }
      }
    }
    // path blowups for same m
    for (let t = 2; t <= 4; t++) {
      const sizes = new Array(m).fill(t);
      const g = blowup('path', m, sizes, false);
      buildGraphItem(list, 'path-blowup-independent', 'P_' + m + '[I]x' + t, g.n, g.edges);
      const g2 = blowup('path', m, sizes, true);
      buildGraphItem(list, 'path-blowup-clique', 'P_' + m + '[K]x' + t, g2.n, g2.edges);
    }
  }
  // barbells: two cycles / two cliques / cycle+clique joined by a (possibly trivial) path
  function barbell(kindA, a, kindB, b, p) {
    // vertices: A block [0,a), bridge internals [a,a+p), B block [a+p, a+p+b)
    const n = a + p + b, edges = [];
    function block(kind, sz, off) {
      if (kind === 'cycle') for (let i = 0; i < sz; i++) edges.push([off + i, off + ((i + 1) % sz)]);
      else for (let i = 0; i < sz; i++) for (let j = i + 1; j < sz; j++) edges.push([off + i, off + j]);
    }
    block(kindA, a, 0); block(kindB, b, a + p);
    let prev = 0;
    for (let i = 0; i < p; i++) { edges.push([prev, a + i]); prev = a + i; }
    edges.push([prev, a + p]);
    return { n, edges };
  }
  for (const [ka, kb] of [['cycle', 'cycle'], ['clique', 'clique'], ['cycle', 'clique']]) {
    for (let a = 3; a <= 10; a++) for (let b = 3; b <= 10; b++) for (let p = 0; p <= 8; p++) {
      const g = barbell(ka, a, kb, b, p);
      buildGraphItem(list, 'barbell', 'barbell ' + ka + '_' + a + ' - P' + p + ' - ' + kb + '_' + b, g.n, g.edges);
    }
  }
  // theta graphs: hubs 0,1 with three internally disjoint paths (lengths in edges)
  for (let l1 = 1; l1 <= 8; l1++) for (let l2 = 2; l2 <= 9; l2++) for (let l3 = 2; l3 <= 9; l3++) {
    const n = 2 + (l1 - 1) + (l2 - 1) + (l3 - 1);
    if (n < 11 || n > 30) continue;
    const edges = [], lens = [l1, l2, l3];
    let nextV = 2;
    for (const L of lens) {
      let prev = 0;
      for (let i = 1; i < L; i++) { edges.push([prev, nextV]); prev = nextV; nextV++; }
      edges.push([prev, 1]);
    }
    buildGraphItem(list, 'theta', 'theta lengths=' + lens.join(','), n, edges);
  }
  // hypercube induced subgraphs: Q5 prefixes (binary and Gray) and Q4 prefixes
  function hypercubePrefix(d, order) {
    const N = 1 << d, res = [];
    const gray = (i) => i ^ (i >> 1);
    for (let m = 11; m <= Math.min(30, N); m++) {
      const verts = new Set();
      for (let i = 0; i < m; i++) verts.add(order === 'gray' ? gray(i) : i);
      const vertsArr = [...verts].sort((x, y) => x - y);
      const remap = new Map(vertsArr.map((v, i) => [v, i]));
      const edges = [];
      for (const v of vertsArr) for (let b = 0; b < d; b++) {
        const w = v ^ (1 << b);
        if (verts.has(w) && remap.get(v) < remap.get(w)) edges.push([remap.get(v), remap.get(w)]);
      }
      buildGraphItem(list, 'hypercube-induced', 'Q' + d + ' induced prefix(' + order + ',m=' + m + ')', m, edges);
    }
    void res;
  }
  hypercubePrefix(5, 'binary'); hypercubePrefix(5, 'gray'); hypercubePrefix(4, 'binary'); hypercubePrefix(4, 'gray');
  // Q5 minus a few vertices (independent deletions / antipodal deletions)
  for (const del of [[0, 31], [0, 7, 31], [0, 3, 28, 31]]) {
    const keep = [];
    for (let v = 0; v < 32; v++) if (!del.includes(v)) keep.push(v);
    const remap = new Map(keep.map((v, i) => [v, i]));
    const edges = [];
    for (const v of keep) for (let b = 0; b < 5; b++) { const w = v ^ (1 << b); if (remap.has(w) && remap.get(v) < remap.get(w)) edges.push([remap.get(v), remap.get(w)]); }
    buildGraphItem(list, 'hypercube-induced', 'Q5 minus {' + del.join(',') + '}', keep.length, edges);
  }

  // Leaves / tails attached to a diverse subset of bases above (n<=26 so they fit).
  const bases = list.filter(g => g.n <= 26);
  const leafVariants = [];
  for (const base of bases) {
    // path tails at vertex 0 and at a middle vertex
    for (const at of [0, (base.n / 2) | 0]) {
      for (let t = 1; t <= 4; t++) {
        const ex = [];
        let prev = at;
        for (let i = 0; i < t; i++) { ex.push([prev, base.n + i]); prev = base.n + i; }
        leafVariants.push({ base, newN: base.n + t, extra: ex, suffix: ' + tail' + t + '@' + at });
      }
    }
    // several leaves at one vertex
    for (let c = 1; c <= 4; c++) {
      const ex = [];
      for (let i = 0; i < c; i++) ex.push([0, base.n + i]);
      leafVariants.push({ base, newN: base.n + c, extra: ex, suffix: ' + ' + c + ' leaves@0' });
    }
    // leaves at first c vertices
    for (let c = 2; c <= 5; c++) {
      const ex = [];
      for (let i = 0; i < c; i++) ex.push([i, base.n + i]);
      leafVariants.push({ base, newN: base.n + c, extra: ex, suffix: ' + leaves@0..' + (c - 1) });
    }
    // corona-like: leaf at every vertex / every second vertex / first half
    {
      const ex = [];
      for (let i = 0; i < base.n; i++) ex.push([i, base.n + i]);
      leafVariants.push({ base, newN: base.n * 2, extra: ex, suffix: ' + corona(all)' });
      const ex2 = [];
      let idx = 0;
      for (let i = 0; i < base.n; i += 2) { ex2.push([i, base.n + idx]); idx++; }
      leafVariants.push({ base, newN: base.n + idx, extra: ex2, suffix: ' + corona(even)' });
      const ex3 = [];
      const half = Math.ceil(base.n / 2);
      for (let i = 0; i < half; i++) ex3.push([i, base.n + i]);
      leafVariants.push({ base, newN: base.n + half, extra: ex3, suffix: ' + corona(first-half)' });
    }
  }
  // Interleave: base, then its attachments were generated after all bases;
  // emit all bases + variants into one list (variants retain base order).
  const all = list.concat(leafVariants.map(v => ({ __variant: v })));
  const out = [];
  for (const item of all) {
    if (item.__variant) {
      const v = item.__variant;
      if (v.newN >= 11 && v.newN <= 30) {
        counters.structured.raw++;
        familyRaw.set('base+leaves/tails', (familyRaw.get('base+leaves/tails') || 0) + 1);
        const masks = new Array(v.newN).fill(0);
        for (let i = 0; i < v.base.n; i++) masks[i] = v.base.masks[i];
        for (const e of v.extra) { masks[e[0]] |= (1 << e[1]); masks[e[1]] |= (1 << e[0]); }
        out.push({ n: v.newN, masks, family: 'base+leaves/tails', label: v.base.label + v.suffix });
      }
    } else out.push(item);
  }
  return out;
}

// ---------------- random sampling ----------------
function randomGraphMasks(rng) {
  const n = 11 + ((rng() * 20) | 0); // 11..30
  const masks = new Array(n).fill(0);
  const mode = rng();
  if (mode < 0.55) {
    const ps = [0.06, 0.08, 0.10, 0.12, 0.15, 0.18, 0.22, 0.28, 0.35, 0.45];
    const p = ps[(rng() * ps.length) | 0];
    for (let u = 0; u < n; u++) for (let v = u + 1; v < n; v++) if (rng() < p) { masks[u] |= (1 << v); masks[v] |= (1 << u); }
    return { n, masks, label: 'random G(' + n + ',' + p + ')' };
  } else {
    const pairs = [];
    for (let u = 0; u < n; u++) for (let v = u + 1; v < n; v++) pairs.push([u, v]);
    // shuffle first m
    const mTarget = n + ((rng() * (2.2 * n)) | 0);
    for (let i = pairs.length - 1; i > 0; i--) { const j = (rng() * (i + 1)) | 0; const tmp = pairs[i]; pairs[i] = pairs[j]; pairs[j] = tmp; }
    for (let i = 0; i < Math.min(mTarget, pairs.length); i++) { const e = pairs[i]; masks[e[0]] |= (1 << e[1]); masks[e[1]] |= (1 << e[0]); }
    return { n, masks, label: 'random G(n,m) n=' + n + ' m~' + mTarget };
  }
}

// ---------------- SA / tabu search ----------------
function saScore(masks, n) {
  const mt = computeMetrics(n, masks);
  if (!mt.connected) return { obj: 1000, mt, LB: 0, K: null, corePass: false };
  const heur = heuristicLargest(masks, n, 10, hashMasks(n, masks));
  const K = 2 * mt.rad;
  const obj = corePenalty(mt) + (heur.best - K) * 12 - mt.diam * 0.05;
  const corePass = coreCheck(mt).pass;
  return { obj, mt, LB: heur.best, K, corePass };
}
function runSA(rng) {
  if (!saStarts.length) {
    // fallback starts: cycles with a leaf, present for every n
    for (let n = 12; n <= 30; n++) {
      const masks = new Array(n).fill(0);
      for (let i = 0; i < n - 1; i++) { masks[i] |= (1 << ((i + 1) % (n - 1))); masks[(i + 1) % (n - 1)] |= (1 << i); }
      masks[0] |= (1 << (n - 1)); masks[n - 1] |= (1 << 0);
      saStarts.push({ n, masks, label: 'fallback C_' + (n - 1) + '+leaf' });
    }
  }
  const pool = saStarts.slice();
  for (let i = pool.length - 1; i > 0; i--) { const j = (rng() * (i + 1)) | 0; const t = pool[i]; pool[i] = pool[j]; pool[j] = t; }
  let bestOverallMasks = null, bestOverallN = 0, bestOverallObj = Infinity;
  let bestDiffSeen = Infinity, bestCoreSnap = null;
  let restartIdx = 0;
  while (Date.now() < saDeadline && !foundCounterexample) {
    let startItem;
    if (bestOverallMasks && restartIdx % 3 === 2) {
      // perturbed best-so-far restart
      const masks = bestOverallMasks.slice(), n = bestOverallN;
      const flips = 1 + ((rng() * 4) | 0);
      for (let f = 0; f < flips; f++) {
        let u = (rng() * n) | 0, v = (rng() * n) | 0;
        if (u === v) continue; if (u > v) { const t = u; u = v; v = t; }
        masks[u] ^= (1 << v); masks[v] ^= (1 << u);
      }
      startItem = { n, masks, label: 'SA perturbed-best restart' };
    } else {
      const base = pool[restartIdx % pool.length];
      startItem = { n: base.n, masks: base.masks.slice(), label: base.label };
    }
    restartIdx++;
    counters.sa.restarts++;
    const n = startItem.n;
    let masks = startItem.masks;
    let cur = saScore(masks, n);
    counters.sa.proposals++;
    let runBestObj = cur.obj;
    let runBestMasks = masks.slice(), runBestN = n;
    const tabuUntil = new Map();
    const maxIter = 2200;
    let sinceExact = 0;
    for (let iter = 0; iter < maxIter; iter++) {
      if (!foundCounterexample && (iter & 63) === 0 && Date.now() >= saDeadline) break;
      if (foundCounterexample) break;
      // propose move
      const newMasks = masks.slice();
      const movedPairs = [];
      if (rng() < 0.6) {
        let u = (rng() * n) | 0, v = (rng() * n) | 0;
        if (u === v) continue; if (u > v) { const t = u; u = v; v = t; }
        newMasks[u] ^= (1 << v); newMasks[v] ^= (1 << u);
        movedPairs.push(u * 64 + v);
      } else {
        // edge swap: remove one existing edge, add one non-edge
        let eu = -1, ev = -1;
        for (let tries = 0; tries < 30 && eu < 0; tries++) {
          const u = (rng() * n) | 0, v = (rng() * n) | 0;
          if (u !== v && ((masks[u] >> v) & 1)) { eu = Math.min(u, v); ev = Math.max(u, v); }
        }
        let au = -1, av = -1;
        for (let tries = 0; tries < 30 && au < 0; tries++) {
          const u = (rng() * n) | 0, v = (rng() * n) | 0;
          if (u !== v && !((masks[u] >> v) & 1) && !(u === eu && v === ev) && !(u === ev && v === eu)) { au = Math.min(u, v); av = Math.max(u, v); }
        }
        if (eu < 0 || au < 0) continue;
        newMasks[eu] ^= (1 << ev); newMasks[ev] ^= (1 << eu);
        newMasks[au] ^= (1 << av); newMasks[av] ^= (1 << au);
        movedPairs.push(eu * 64 + ev, au * 64 + av);
      }
      counters.sa.proposals++;
      const sc = saScore(newMasks, n);
      const isTabu = movedPairs.some(k => (tabuUntil.get(k) || 0) > iter);
      const aspiration = sc.obj < runBestObj;
      if (isTabu && !aspiration) { counters.sa.tabuRejected++; continue; }
      const temp = Math.max(0.2, 9 * Math.pow(0.2 / 9, iter / maxIter));
      const deltaObj = sc.obj - cur.obj;
      if (deltaObj <= 0 || rng() < Math.exp(-deltaObj / temp)) {
        masks = newMasks; cur = sc;
        counters.sa.accepted++;
        for (const k of movedPairs) tabuUntil.set(k, iter + 9);
        if (sc.obj < runBestObj) { runBestObj = sc.obj; runBestMasks = masks.slice(); runBestN = n; }
        if (sc.obj < bestOverallObj) { bestOverallObj = sc.obj; bestOverallMasks = masks.slice(); bestOverallN = n; }
      }
      // track core candidates along current walk
      if (cur.corePass && cur.K !== null) {
        const key = graphKey(n, masks);
        counters.sa.coreSeen.add(key);
        const diff = cur.LB - cur.K;
        if (diff < SA_BEST_EVER.diff) SA_BEST_EVER = { diff, n, rad: cur.mt.rad, LB: cur.LB, K: cur.K, key };
        if (diff < bestDiffSeen) { bestDiffSeen = diff; bestCoreSnap = { n, masks: masks.slice(), label: 'SA best-diff snapshot' }; }
      }
      sinceExact++;
      if (bestCoreSnap && sinceExact >= 400) {
        const key = graphKey(bestCoreSnap.n, bestCoreSnap.masks);
        if (!counters.sa.exactAttemptedKeys.has(key) && !hasChecked(key)) {
          counters.sa.exactAttemptedKeys.add(key);
          processGraph(bestCoreSnap.n, bestCoreSnap.masks, 'SA snapshot (restart ' + restartIdx + ')', 'sa', 700000, 6000, 200);
        }
        // reset so fresh snapshots keep being attempted (throttled by sinceExact)
        sinceExact = 0; bestDiffSeen = Infinity; bestCoreSnap = null;
        if (foundCounterexample) break;
      }
    }
    // exact-check the run's best core snapshot if any and not attempted
    if (bestCoreSnap && !foundCounterexample) {
      const key = graphKey(bestCoreSnap.n, bestCoreSnap.masks);
      if (!counters.sa.exactAttemptedKeys.has(key) && !hasChecked(key)) {
        counters.sa.exactAttemptedKeys.add(key);
        processGraph(bestCoreSnap.n, bestCoreSnap.masks, 'SA snapshot (restart ' + restartIdx + ')', 'sa', 700000, 6000, 200);
      }
      bestDiffSeen = Infinity; bestCoreSnap = null;
    }
    void runBestMasks; void runBestN;
  }
}

// ---------------- recheck inconclusive ----------------
function recheckInconclusive() {
  const budgets = [3000000, 12000000];
  for (const budget of budgets) {
    if (foundCounterexample) break;
    const pending = records.filter(r => r.status === 'inconclusive');
    pending.sort((a, b) => (a.LB - a.K) - (b.LB - b.K));
    let progress = false;
    for (const rec of pending) {
      if (foundCounterexample || Date.now() >= hardDeadline) break;
      const ex = findInducedTree(rec.masks, rec.n, rec.K, budget, { deadlineMs: Math.min(hardDeadline, Date.now() + 30000), order: 0, candidateMode: 0 });
      rec.exactNodes += ex.nodes;
      rec.recheckBudget = budget;
      if (ex.status === 'found') { rec.status = 'refuted-exact-recheck'; rec.witnessMask = ex.witnessMask; rec.LB = Math.max(rec.LB, popcount(ex.witnessMask)); progress = true; }
      else if (ex.status === 'none') {
        rec.status = 'counterexample-candidate';
        const verification = verifyCounterexample(rec);
        rec.verifyInfo = verification;
        if (verification.outcome === 'refuted') { rec.status = 'refuted-verification'; rec.witnessMask = verification.witnessMask; }
        else if (verification.outcome === 'verified-none') { rec.status = 'counterexample-verified'; rec.exactL = verification.exactL; }
        else rec.exactL = verification.exactL;
        foundCounterexample = { record: rec, verification };
        progress = true;
      }
    }
    if (!progress) break;
    if (records.every(r => r.status !== 'inconclusive')) break;
  }
}

// ---------------- exact DFS self-test (vs brute force over K-subsets) ----------------
function runSelfTest() {
  const rng = mulberry32((SEED ^ 0x51f7a3) >>> 0);
  let cases = 0;
  const mismatches = [];
  function checkCase(masks, n, K, tag, order, cmode) {
    cases++;
    const ex = findInducedTree(masks, n, K, 3000000, { deadlineMs: Date.now() + 20000, order, candidateMode: cmode });
    const bf = bruteForceNoTree(masks, n, K);
    if (ex.status === 'budget') { mismatches.push(tag + ' n=' + n + ' K=' + K + ': exact DFS budget-exceeded'); return; }
    if ((ex.status === 'found') !== (bf.status === 'found')) {
      mismatches.push(tag + ' n=' + n + ' K=' + K + ': exact=' + ex.status + ' brute=' + bf.status);
      return;
    }
    if (ex.status === 'found' && (!verifyIsTree(masks, n, ex.witnessMask) || popcount(ex.witnessMask) < K)) {
      mismatches.push(tag + ' n=' + n + ' K=' + K + ': exact witness failed tree verification');
    }
  }
  // explicit: cycle C_12 has largest induced tree = P_11 (11 vertices)
  {
    const n = 12, edges = [];
    for (let i = 0; i < n; i++) edges.push([i, (i + 1) % n]);
    const masks = masksFromEdges(n, edges);
    for (const K of [10, 11, 12]) checkCase(masks, n, K, 'C12', K % 4, K % 2);
  }
  const ps = [0.15, 0.25, 0.35, 0.5, 0.65];
  for (let t = 0; t < 180; t++) {
    const n = 11 + (t % 4);
    const p = ps[t % ps.length];
    const masks = new Array(n).fill(0);
    for (let u = 0; u < n; u++) for (let v = u + 1; v < n; v++) if (rng() < p) { masks[u] |= (1 << v); masks[v] |= (1 << u); }
    for (const K of [3, 4, 5, 6, 7, 8]) checkCase(masks, n, K, 'random-t' + t + '-p' + p, t % 4, t % 2);
  }
  SELFTEST = { cases, mismatches };
  return SELFTEST;
}

// ---------------- main search ----------------
function main() {
  runSelfTest();
  const rng = mulberry32(SEED);
  // Phase 1: structured
  const items = generateStructured();
  // dedupe preserving order
  const seen = new Set();
  const uniqueItems = [];
  for (const it of items) {
    const key = graphKey(it.n, it.masks);
    if (seen.has(key)) continue;
    seen.add(key);
    uniqueItems.push(it);
    familyUnique.set(it.family, (familyUnique.get(it.family) || 0) + 1);
  }
  counters.structured.uniquePlanned = uniqueItems.length;
  for (const it of uniqueItems) {
    if (foundCounterexample) break;
    if (Date.now() >= structuredDeadline) { counters.structured.cutOff = true; break; }
    counters.structured.processedUnique++;
    processGraph(it.n, it.masks, it.label, 'structured', 500000, 4000, 120);
  }
  // Phase 2: random sampling
  while (!foundCounterexample && Date.now() < randomDeadline) {
    const g = randomGraphMasks(rng);
    counters.random.attempted++;
    processGraph(g.n, g.masks, g.label, 'random', 500000, 4000, 120);
  }
  // Phase 3: SA / tabu
  if (!foundCounterexample) runSA(mulberry32(SEED ^ 0x9e3779b9));
  // Phase 4: recheck inconclusive core graphs with larger budgets
  if (!foundCounterexample) recheckInconclusive();
}

// ---------------- report ----------------
function statusCounts(list) {
  const c = {};
  for (const r of list) c[r.status] = (c[r.status] || 0) + 1;
  return c;
}
function graphBlock(r) {
  const lines = [];
  lines.push('adjacency rows (bit j of row i = edge i-j, j=0..' + (r.n - 1) + ' left-to-right):');
  lines.push('```');
  for (const row of adjRows(r.n, r.masks)) lines.push(row);
  lines.push('```');
  const edges = edgesFromMasks(r.n, r.masks);
  lines.push('edges (' + edges.length + '): ' + edges.map(e => e[0] + '-' + e[1]).join(' '));
  return lines.join('\n');
}
function buildReport() {
  const runtimeMs = Date.now() - START_MS;
  const byPhase = {
    structured: records.filter(r => r.phase === 'structured'),
    random: records.filter(r => r.phase === 'random'),
    sa: records.filter(r => r.phase === 'sa'),
  };
  const allCore = records;
  const countersByStatus = statusCounts(allCore);
  const lines = [];
  lines.push('# WOWII Conjecture 84 — r>=5 open-core counterexample hunt (tinsel_r5_hunt)');
  lines.push('');
  lines.push('- Run finished (UTC): ' + new Date().toISOString());
  lines.push('- Script: `findings/conjecture84/hunt_r5_plus.js`');
  lines.push('- Output: ' + (OUT_PATH ? '`' + OUT_PATH.replace(/\\/g, '/') + '`' : 'not written (pass --write or --out <path>)'));
  lines.push('- Command: `node ' + process.argv.slice(1).map(s => s.replace(/\\/g, '/')).join(' ') + '`');
  lines.push('- Node: ' + process.version + '; seed=' + SEED + '; budget-ms=' + BUDGET_MS + '; actual runtime-ms=' + runtimeMs);
  lines.push('');
  lines.push('## Target');
  lines.push('');
  lines.push('Conjecture: `largestInducedTreeSize(G) >= 2*rad(G)`, where `largestInducedTreeSize(G)` is the maximum number of vertices of an induced subgraph of G that is a tree. A counterexample in this hunt must lie in the open core:');
  lines.push('');
  lines.push('- 11 <= n <= 30;');
  lines.push('- delta(G) = 1;');
  lines.push('- rad(G) >= 5;');
  lines.push('- rad(G)+1 <= diam(G) <= 2*rad(G)-3;');
  lines.push('- every leaf neighbour v satisfies ecc(v) <= 2*rad(G)-3.');
  lines.push('');
  lines.push('For such a graph, with K = 2*rad(G), a counterexample is exactly a core graph with no induced tree on K vertices (any induced tree on >K vertices contains a connected induced subtree on exactly K vertices, by leaf pruning).');
  lines.push('');
  lines.push('## Methods (exact where stated)');
  lines.push('');
  lines.push('- Metrics rad/diam/ecc/delta/leaf-neighbour eccentricities: exact BFS from every vertex (mask BFS).');
  lines.push('- Fast screen: randomized greedy growth of a connected induced tree (each added vertex has exactly one neighbour in the current set, so the induced subgraph stays a tree); 120 trials in structured/random screening, 200 for SA snapshots, 10 per SA proposal (deterministic per graph via a hash seed). A screen witness with >=K vertices is a proof of "not a counterexample" for that graph; verifyIsTree re-checks every heuristic witness.');
  lines.push('- Exact decision: include/exclude DFS for an induced tree on >=K vertices at cap K=2*rad. State (S,X): S = current tree vertices, X = excluded vertices; candidates have exactly one neighbour in S; vertices with >=2 neighbours in S are permanently forbidden; branching on one candidate (include first, then exclude) is complete for connected induced trees containing the seed; seeds are tried in an order with all earlier seeds excluded (every tree has a unique earliest seed). Pruning: popcount of allowed vertices and of the allowed component containing S must be >=K. Node budgets: 500,000 (structured/random, 4 s wall each), 700,000 (SA snapshots, 6 s wall each), then inconclusive core graphs rechecked at 3,000,000 and 12,000,000 nodes (30 s wall each, before the hard deadline). Exceeding a budget is recorded as inconclusive, never as "none".');
  lines.push('- Exact-DFS validation in this run: ' + SELFTEST.cases + ' self-test cases comparing the capped DFS against brute-force enumeration of all K-subsets (explicit C_12 at K=10,11,12 plus 180 seeded random graphs on n=11..14 at K=3..8, rotating seed orders/candidate heuristics); mismatches=' + SELFTEST.mismatches.length + (SELFTEST.mismatches.length ? (' :: ' + SELFTEST.mismatches.slice(0, 5).join(' ; ')) : '') + '. Additionally, every 211th heuristic refutation (first included) was cross-checked with the exact DFS at the same cap K: attempted=' + crossCheck.attempted + ', exact-found=' + crossCheck.found + ', exact-none-mismatch=' + crossCheck.noneMismatch + ', exact-budget=' + crossCheck.budget + '.');
  lines.push('- Structured families: cycles C_n, paths, circulants C_n(S) for 15 jump sets S, Mobius ladders, wheels, generalized Petersen GP(p,k), grids P_a x P_b, cycle/path blowups by independent and clique clusters (C_10/C_12/C_14 and neighbours included via m=5..15), barbells (cycle/cycle, clique/clique, cycle/clique joined by paths), theta graphs, Q4/Q5 induced prefixes (binary and Gray order) and Q5 minus antipodal/independent vertex sets; plus leaves/tails/coronas attached to bases with n<=26 (path tails of length 1..4 at vertex 0 and a middle vertex, 1..4 leaves at one vertex, leaves at prefixes, corona at all/every-second/first-half vertices).');
  lines.push('- Random phase: G(n,p) for p in {0.06,0.08,0.10,0.12,0.15,0.18,0.22,0.28,0.35,0.45} and G(n,m) with m up to ~3.2n, n uniform in 11..30, mulberry32 RNG seeded ' + SEED + '.');
  lines.push('- SA/tabu phase: fixed-n edge flips (60%) and edge swaps (40%), tabu tenure 9 iterations (aspiration by run-best), Metropolis acceptance with temperature decaying 9 -> 0.2 over 2200 iterations per restart, restarts from a pool of near-core structured/random graphs plus perturbations of the best-so-far graph. Objective = 30x core-constraint violations (rad<5, diam outside [rad+1, 2rad-3], delta!=1, leaf-neighbour excess over 2rad-3 at weight 15) + 12 x (heuristicLB - 2rad) - 0.05 x diam; disconnected graphs score 1000. Throttled snapshots of the best (smallest) heuristic difference LB-2rad seen since the last snapshot check (at most one check per 400 proposals, plus one per restart) were sent to the 200-trial rescreen and, if that still found no tree on K vertices, to the exact capped DFS above.');
  lines.push('- Phase deadlines within the budget: structured until 30%, random until 46%, SA until 93%, recheck until budget-4s. Phases stop early only on a verified/candidate counterexample or when their list/pool is exhausted (random/SA fill their time windows).');
  lines.push('');
  lines.push('## Counterexamples');
  lines.push('');
  const ces = allCore.filter(r => r.status.startsWith('counterexample'));
  if (!ces.length) {
    lines.push('**None found.** No graph evaluated in this run was simultaneously (a) in the r>=5 open core and (b) exhaustively shown by the capped DFS to have no induced tree on 2*rad vertices. This is a statement about the graphs and budgets actually used below, not a proof of the conjecture.');
    lines.push('');
  } else {
    for (const r of ces) {
      const mt = r.mt;
      lines.push('### ' + r.status + ' — n=' + r.n + ', label="' + r.label + '" (phase ' + r.phase + ')');
      lines.push('');
      lines.push('- rad=' + mt.rad + ', diam=' + mt.diam + ' (required ' + (mt.rad + 1) + '..' + (2 * mt.rad - 3) + '), delta=' + mt.delta + ', leafNeighborMaxEcc=' + mt.leafNeighborMaxEcc + ' (cap ' + (2 * mt.rad - 3) + '), K=2rad=' + r.K + ', m=' + edgesFromMasks(r.n, r.masks).length);
      lines.push('- heuristicLB=' + r.LB + ', primary exact DFS nodes=' + r.exactNodes + ', exact largest induced tree size L=' + (r.exactL === null ? 'not determined' : r.exactL) + ' (so L-2rad=' + (r.exactL === null ? 'not determined' : (r.exactL - r.K)) + ')');
      if (r.verifyInfo) {
        lines.push('- verification: secondary DFS (degree-descending seed order, max-external candidate heuristic) = ' + JSON.stringify(r.verifyInfo.secondary) + '; brute-force K-subset check = ' + (r.verifyInfo.brute ? JSON.stringify(r.verifyInfo.brute) + ' over C(' + r.n + ',' + r.K + ')=' + r.verifyInfo.bruteCombos + ' subsets' : 'skipped (C(' + r.n + ',' + r.K + ')=' + r.verifyInfo.bruteCombos + ' > 60,000,000)') + '; outcome=' + r.verifyInfo.outcome);
      }
      lines.push('');
      lines.push(graphBlock(r));
      lines.push('');
    }
  }
  lines.push('## Phase counts');
  lines.push('');
  lines.push('| phase | generated/attempted | processed (unique) | core records | heuristic-refuted | exact-refuted (incl. recheck/verification) | inconclusive (final) | counterexamples |');
  lines.push('|---|---|---|---|---|---|---|---|');
  function phaseRow(name, gen, proc, list) {
    const c = statusCounts(list);
    const heur = c['refuted-heuristic'] || 0;
    const exactRef = (c['refuted-exact'] || 0) + (c['refuted-exact-recheck'] || 0) + (c['refuted-verification'] || 0);
    const incon = c['inconclusive'] || 0;
    const ce = list.filter(r => r.status.startsWith('counterexample')).length;
    return '| ' + name + ' | ' + gen + ' | ' + proc + ' | ' + list.length + ' | ' + heur + ' | ' + exactRef + ' | ' + incon + ' | ' + ce + ' |';
  }
  lines.push(phaseRow('structured', counters.structured.raw, counters.structured.processedUnique, byPhase.structured));
  lines.push(phaseRow('random', counters.random.attempted, counters.random.attempted, byPhase.random));
  lines.push(phaseRow('sa (snapshots rescreened/exact-checked)', counters.sa.proposals + ' proposals', counters.sa.coreSeen.size + ' distinct core graphs visited; ' + counters.sa.exactAttemptedKeys.size + ' snapshot checks', byPhase.sa));
  lines.push('');
  lines.push('- Structured raw items generated: ' + counters.structured.raw + '; unique planned: ' + counters.structured.uniquePlanned + '; processed before deadline: ' + counters.structured.processedUnique + '; cutOffByDeadline=' + counters.structured.cutOff + '.');
  lines.push('- Random graphs attempted: ' + counters.random.attempted + '.');
  lines.push('- SA: proposals=' + counters.sa.proposals + ', accepted=' + counters.sa.accepted + ', tabuRejected=' + counters.sa.tabuRejected + ', restarts=' + counters.sa.restarts + ', distinct core graphs visited=' + counters.sa.coreSeen.size + '.');
  if (SA_BEST_EVER.diff === Infinity) {
    lines.push('- SA 10-trial screen minimum LB-2rad: no core graph was visited during SA.');
  } else {
    const bestRec = checkedCache.get(SA_BEST_EVER.key);
    lines.push('- SA 10-trial screen minimum LB-2rad = ' + SA_BEST_EVER.diff + ' (n=' + SA_BEST_EVER.n + ', rad=' + SA_BEST_EVER.rad + ', LB10=' + SA_BEST_EVER.LB + ', K=' + SA_BEST_EVER.K + '); that graph\'s final record status (after 200-trial rescreen and, if needed, exact DFS) = ' + (bestRec ? bestRec.status : 'not retained as a final core record'));
  }
  lines.push('- All core records by final status: ' + JSON.stringify(countersByStatus) + ' (total core records=' + allCore.length + ').');
  lines.push('');
  lines.push('### Structured families (raw / unique retained)');
  lines.push('');
  const fams = [...new Set([...familyRaw.keys(), ...familyUnique.keys()])].sort();
  lines.push('| family | raw | unique |');
  lines.push('|---|---|---|');
  for (const f of fams) lines.push('| ' + f + ' | ' + (familyRaw.get(f) || 0) + ' | ' + (familyUnique.get(f) || 0) + ' |');
  lines.push('');
  lines.push('## Core records by n');
  lines.push('');
  lines.push('| n | core records | heuristic-refuted | exact-refuted | inconclusive | counterexample |');
  lines.push('|---|---|---|---|---|---|');
  for (let n = 11; n <= 30; n++) {
    const list = allCore.filter(r => r.n === n);
    if (!list.length) { lines.push('| ' + n + ' | 0 | 0 | 0 | 0 | 0 |'); continue; }
    const c = statusCounts(list);
    const heur = c['refuted-heuristic'] || 0;
    const exactRef = (c['refuted-exact'] || 0) + (c['refuted-exact-recheck'] || 0) + (c['refuted-verification'] || 0);
    const incon = c['inconclusive'] || 0;
    const ce = list.filter(r => r.status.startsWith('counterexample')).length;
    lines.push('| ' + n + ' | ' + list.length + ' | ' + heur + ' | ' + exactRef + ' | ' + incon + ' | ' + ce + ' |');
  }
  lines.push('');
  lines.push('## Closest core graphs (heuristic lower bound minus 2rad)');
  lines.push('');
  lines.push('The heuristic LB is a lower bound on the largest induced tree size, so LB-2rad < 0 does NOT by itself give a counterexample; only an exhaustive capped DFS with status "none" does. The minimum below is over all core records; exact-refuted records have a verified induced tree on K vertices, i.e. exact L-2rad >= 0 for them.');
  lines.push('');
  if (allCore.length) {
    const sorted = allCore.slice().sort((a, b) => (a.LB - a.K) - (b.LB - b.K));
    lines.push('Minimum heuristic LB-2rad = ' + (sorted[0].LB - sorted[0].K) + ' (n=' + sorted[0].n + ', m=' + sorted[0].m + ', rad=' + sorted[0].mt.rad + ', LB=' + sorted[0].LB + ', status=' + sorted[0].status + ', label="' + sorted[0].label + '").');
    lines.push('');
    lines.push('Ten smallest heuristic LB-2rad core records:');
    lines.push('');
    for (const r of sorted.slice(0, 10)) {
      lines.push('- LB-2rad=' + (r.LB - r.K) + ', n=' + r.n + ', m=' + r.m + ', rad=' + r.mt.rad + ', diam=' + r.mt.diam + ', delta=' + r.mt.delta + ', leafNbMaxEcc=' + r.mt.leafNeighborMaxEcc + ', LB=' + r.LB + ', status=' + r.status + ', exactNodes=' + r.exactNodes + ', label="' + r.label + '"');
    }
    lines.push('');
  } else {
    lines.push('No core records at all were produced.');
    lines.push('');
  }
  lines.push('## Inconclusive core graphs (exact DFS budget exhausted; NOT counterexamples)');
  lines.push('');
  const incon = allCore.filter(r => r.status === 'inconclusive');
  if (!incon.length) {
    lines.push('None.');
  } else {
    lines.push('Count: ' + incon.length + '. Showing ' + Math.min(incon.length, 20) + ' (smallest heuristic LB-2rad first):');
    lines.push('');
    const sorted = incon.slice().sort((a, b) => (a.LB - a.K) - (b.LB - b.K));
    for (const r of sorted.slice(0, 20)) {
      lines.push('### n=' + r.n + ', rad=' + r.mt.rad + ', diam=' + r.mt.diam + ', delta=' + r.mt.delta + ', leafNbMaxEcc=' + r.mt.leafNeighborMaxEcc + ', K=' + r.K + ', LB=' + r.LB + ', exactNodes=' + r.exactNodes + ', label="' + r.label + '"');
      lines.push('');
      lines.push(graphBlock(r));
      lines.push('');
    }
    if (incon.length > 20) lines.push('(' + (incon.length - 20) + ' further inconclusive graphs omitted from this listing; counts above are exact.)');
  }
  lines.push('');
  lines.push('## Limitations');
  lines.push('');
  lines.push('- Structured list is finite and was processed only until its phase deadline if cutOffByDeadline=true; random sampling and SA are stochastic searches over n=11..30, not an enumeration of all graphs.');
  lines.push('- Graphs whose exact capped DFS exhausted a node/wall budget are listed as inconclusive above; they are neither counterexamples nor refuted.');
  lines.push('- Edge counts (m) are given for the closest core records and for every listed inconclusive/counterexample graph (adjacency + edge list); non-core generated graphs are counted, not listed.');
  return lines.join('\n') + '\n';
}

// ---------------- run ----------------
if (SELF_TEST) {
  const st = runSelfTest();
  console.log('[self-test] ' + (st.mismatches.length ? 'FAIL' : 'PASS') + ' hunt_r5_plus: ' + st.cases + ' DFS-vs-brute cases, mismatches=' + st.mismatches.length);
  for (const mm of st.mismatches.slice(0, 5)) console.error('  ' + mm);
  process.exit(st.mismatches.length ? 1 : 0);
}
main();
const report = buildReport();
if (OUT_PATH) {
  fs.mkdirSync(path.dirname(OUT_PATH), { recursive: true });
  fs.writeFileSync(OUT_PATH, report, 'utf8');
}
const finalCounts = statusCounts(records);
console.log('runtime_ms=' + (Date.now() - START_MS));
console.log('structured raw=' + counters.structured.raw + ' uniquePlanned=' + counters.structured.uniquePlanned + ' processed=' + counters.structured.processedUnique + ' cutOff=' + counters.structured.cutOff);
console.log('random attempted=' + counters.random.attempted);
console.log('sa proposals=' + counters.sa.proposals + ' accepted=' + counters.sa.accepted + ' restarts=' + counters.sa.restarts + ' coreSeenDistinct=' + counters.sa.coreSeen.size);
console.log('core records=' + records.length + ' byStatus=' + JSON.stringify(finalCounts));
console.log('counterexample=' + (foundCounterexample ? (foundCounterexample.record.status + ' n=' + foundCounterexample.record.n + ' rad=' + foundCounterexample.record.mt.rad + ' exactL=' + foundCounterexample.record.exactL) : 'none'));
console.log(OUT_PATH ? 'wrote=' + OUT_PATH : 'wrote=nothing (pass --write or --out <path>)');
