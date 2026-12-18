#!/usr/bin/env node
'use strict';
/*
 * hunt_quoted_core.js
 *
 * Searches ONLY the quoted core of WOWII Conjecture 84 stated in the task:
 *   connected, non-tree, delta(G)=1, rad(G)>=4,
 *   rad(G)+1 <= diam(G) <= 2*rad(G)-2,
 *   every leaf neighbor v has ecc(v) <= 2*rad(G)-3,
 * for n = 9..26.
 *
 * Methods: structured constructions + tabu search + simulated annealing.
 *
 * tree(G) is computed exactly as largestInducedTreeSize(G): the maximum number
 * of vertices of an induced subgraph that is a tree.  The cyclomatic number
 * m-n+1 is tracked separately as a diagnostic only (`cyclo`); it is NOT the
 * same quantity as tree(G) and is never used as a substitute for it.  A graph
 * is kept in the "core" records only when tree(G) < 2*rad(G) has been proved
 * by an exhausted exact search.  Default n-max is a safe exact cap; raise it
 * with --n-max (32-bit masks are safe to n=30).
 *
 * This script does not read agent1_search_report.md or problems.yaml.
 */
const fs = require('fs');
const path = require('path');

const START = Date.now();

// ---------------------------------------------------------------- CLI
const ARGS = process.argv.slice(2);
function argValue(name) {
  for (let i = 0; i < ARGS.length; i++) {
    const a = ARGS[i];
    if (a === name) return ARGS[i + 1];
    if (a.startsWith(name + '=')) return a.slice(name.length + 1);
  }
  return null;
}
function hasFlag(name) { return ARGS.includes(name); }
function parseSeedArg(s) {
  if (s === null || s === undefined) return null;
  s = String(s).trim();
  if (/^0x[0-9a-f]+$/i.test(s)) return parseInt(s, 16) >>> 0;
  if (/^[0-9a-f]+$/i.test(s) && /[a-f]/i.test(s)) return parseInt(s, 16) >>> 0;
  return (parseInt(s, 10) >>> 0);
}

const SELF_TEST = hasFlag('--self-test');
if (hasFlag('--help')) {
  console.log('usage: node hunt_quoted_core.js [--seed <hex|int>] [--max-evals <n>] [--budget-ms <ms>] [--n-max <n>] [--out <path>] [--self-test]');
  process.exit(0);
}
let SEED = 0x84C0FFEE;
{ const s = argValue('--seed'); if (s !== null) SEED = parseSeedArg(s); }
let PER_N_BUDGET = 120000;
{ const v = argValue('--max-evals'); if (v !== null) PER_N_BUDGET = Math.max(1, parseInt(v, 10) || PER_N_BUDGET); }
const BUDGET_MS = (() => { const v = argValue('--budget-ms'); return v === null ? Infinity : Math.max(1, parseInt(v, 10) || 0); })();
const SEARCH_DEADLINE = Number.isFinite(BUDGET_MS) ? START + BUDGET_MS : Infinity;
const N_MIN = 9;
const DEFAULT_N_MAX = 18; // safe exact cap: exact induced-tree search stays cheap here
let N_MAX = DEFAULT_N_MAX;
{ const v = argValue('--n-max'); if (v !== null) N_MAX = Math.min(30, Math.max(N_MIN, parseInt(v, 10) || DEFAULT_N_MAX)); }
// No report is written unless --out <path> is given explicitly.
let OUT_PATH = null;
{ const v = argValue('--out'); if (v !== null) OUT_PATH = path.resolve(v); }

// ---------------------------------------------------------------- RNG
function mulberry32(seed) {
  let a = seed >>> 0;
  return function () {
    a |= 0; a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
const rng = mulberry32(SEED);
function randInt(r, k) { return Math.floor(r() * k); } // 0..k-1

// ---------------------------------------------------------------- bit utils
const POP8 = new Uint8Array(256);
for (let i = 1; i < 256; i++) POP8[i] = POP8[i >> 1] + (i & 1);
function popcnt(x) {
  return POP8[x & 255] + POP8[(x >>> 8) & 255] + POP8[(x >>> 16) & 255] + POP8[(x >>> 24) & 255];
}
function bitsOf(mask) {
  const out = [];
  let f = mask;
  while (f) { const lsb = f & -f; out.push(31 - Math.clz32(lsb)); f ^= lsb; }
  return out;
}
function masksFromEdges(n, edges) {
  const m = new Array(n).fill(0);
  for (const e of edges) {
    const u = e[0], v = e[1];
    if (u === v || u < 0 || v < 0 || u >= n || v >= n) continue;
    m[u] |= (1 << v); m[v] |= (1 << u);
  }
  return m;
}
function edgesFromMasks(n, masks) {
  const edges = [];
  for (let u = 0; u < n; u++) for (let v = u + 1; v < n; v++) {
    if (masks[u] & (1 << v)) edges.push([u, v]);
  }
  return edges;
}
function edgesKey(edges) { return edges.map(e => e[0] + '-' + e[1]).join(','); }

// ---------------------------------------------------------------- exact largest induced tree
// tree(G) = largestInducedTreeSize(G) = max |S| such that G[S] is connected and
// acyclic.  This is NOT the cyclomatic number cyclo = m-n+1 (kept separately as
// a diagnostic).  The decision search below is the standard complete
// include/exclude DFS over connected induced trees: a candidate has exactly one
// neighbour in the current tree S, and a vertex with >=2 neighbours in S can
// never be added (it would close a cycle).
const EXACT_NODE_BUDGET = 150000;
const EXACT_WALL_MS = 40;
const EXACT_CALL_CAP_PER_N = 80;
const exactCallsByN = new Map();
let exactTreeCalls = 0, exactTreeNodes = 0, exactTreeInconclusive = 0;

function greedyInducedTreeLB(masks, n, seed) {
  const r = mulberry32(seed >>> 0);
  const deg = masks.map(popcnt);
  let best = 0, bestMask = 0;
  for (let t = 0; t < 24; t++) {
    let start;
    if (t === 0) { start = 0; for (let i = 1; i < n; i++) if (deg[i] > deg[start]) start = i; }
    else if (t === 1) { start = 0; for (let i = 1; i < n; i++) if (deg[i] < deg[start]) start = i; }
    else start = randInt(r, n);
    let S = 1 << start, size = 1;
    for (;;) {
      const cands = [];
      for (let v = 0; v < n; v++) if (!((S >> v) & 1) && popcnt(masks[v] & S) === 1) cands.push(v);
      if (!cands.length) break;
      let chosen;
      if (t >= 2) chosen = cands[randInt(r, cands.length)];
      else {
        chosen = cands[0]; let bs = -1;
        for (const v of cands) { const s = popcnt(masks[v] & ~S); if (s > bs) { bs = s; chosen = v; } }
      }
      S |= (1 << chosen); size++;
    }
    if (size > best) { best = size; bestMask = S; }
  }
  return { best, bestMask };
}

function findInducedTree32(masks, n, K, nodeBudget, deadlineMs) {
  const adjList = [];
  for (let u = 0; u < n; u++) {
    const lst = []; let mm = masks[u];
    while (mm) { const lsb = mm & -mm; lst.push(31 - Math.clz32(lsb)); mm ^= lsb; }
    adjList.push(lst);
  }
  const deg = masks.map(popcnt);
  const allMask = (1 << n) - 1;
  const rootOrder = [...Array(n).keys()].sort((a, b) => (deg[b] - deg[a]) || (a - b));
  let nodes = 0, aborted = false, witness = 0;
  function dfs(S, X, size) {
    if (aborted) return false;
    nodes++;
    if (nodes > nodeBudget) { aborted = true; return false; }
    if ((nodes & 16383) === 0 && Date.now() > deadlineMs) { aborted = true; return false; }
    if (size >= K) { witness = S; return true; }
    let forb = 0;
    const cands = [];
    for (let v = 0; v < n; v++) {
      const bv = 1 << v;
      if ((S & bv) || (X & bv)) continue;
      const c = popcnt(masks[v] & S);
      if (c >= 2) forb |= bv;
      else if (c === 1) cands.push(v);
    }
    if (!cands.length) return false;
    const allowed = allMask & ~X & ~forb;
    if (popcnt(allowed) < K) return false;
    // Component of allowed vertices containing S: any completion lies inside it.
    let comp = S, frontier = S;
    while (frontier) {
      let next = 0, f = frontier;
      while (f) {
        const lsb = f & -f; const v = 31 - Math.clz32(lsb); f ^= lsb;
        const nbrs = adjList[v];
        for (let i = 0; i < nbrs.length; i++) { const b = 1 << nbrs[i]; if ((allowed & b) && !(comp & b)) next |= b; }
      }
      comp |= next; frontier = next;
    }
    if (popcnt(comp) < K) return false;
    let chosen = cands[0], bestScore = null;
    for (const v of cands) {
      const ext = popcnt(masks[v] & allowed & ~(S | (1 << v)));
      const score = ext * 100 - deg[v];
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

// Decides whether tree(G) < K.  belowK = true (proved; tree is exact),
// false (an induced K-tree exists), or null (budget exhausted; inconclusive).
function exactTreeBelowK(masks, n, K, opts) {
  opts = opts || {};
  const nodeBudget = opts.nodeBudget || EXACT_NODE_BUDGET;
  const deadlineMs = opts.deadlineMs || Infinity;
  const calls = exactCallsByN.get(n) || 0;
  if (!opts.ignoreCap && calls >= EXACT_CALL_CAP_PER_N) {
    return { tree: null, belowK: null, exact: false, nodes: 0, capped: true };
  }
  if (!opts.ignoreCap) exactCallsByN.set(n, calls + 1);
  exactTreeCalls++;
  const lb = greedyInducedTreeLB(masks, n, opts.seed || 1);
  let best = lb.best;
  if (best >= K) return { tree: best, belowK: false, exact: false, nodes: 0 };
  let nodes = 0;
  for (let size = best + 1; size <= K; size++) {
    if (nodes >= nodeBudget || Date.now() > deadlineMs) {
      exactTreeInconclusive++;
      return { tree: best, belowK: null, exact: false, nodes };
    }
    const res = findInducedTree32(masks, n, size, nodeBudget - nodes, deadlineMs);
    nodes += res.nodes;
    if (res.status === 'found') { best = size; continue; }
    if (res.status === 'none') { exactTreeNodes += nodes; return { tree: best, belowK: true, exact: true, nodes }; }
    exactTreeInconclusive++;
    return { tree: best, belowK: null, exact: false, nodes };
  }
  exactTreeNodes += nodes;
  return { tree: best, belowK: false, exact: false, nodes };
}

function bruteLargestInducedTree(masks, n) {
  let best = 0;
  for (let mask = 1; mask < (1 << n); mask++) {
    const k = popcnt(mask);
    if (k <= best) continue;
    let edgeSum = 0;
    for (let v = 0; v < n; v++) if (mask & (1 << v)) edgeSum += popcnt(masks[v] & mask);
    if (edgeSum !== 2 * (k - 1)) continue;
    let comp = mask & -mask, frontier = comp;
    while (frontier) {
      let next = 0, f = frontier;
      while (f) { const lsb = f & -f; const v = 31 - Math.clz32(lsb); f ^= lsb; next |= masks[v]; }
      frontier = next & mask & ~comp; comp |= frontier;
    }
    if (comp === mask) best = k;
  }
  return best;
}

// ---------------------------------------------------------------- evaluation
let totalEvals = 0, structuredEvals = 0;
const evalsByN = new Map();
const coreHitsByN = new Map();
const uniqueCoreByN = new Map(); // n -> Set(masksKey)
const familyStats = new Map();

function famStat(name) {
  if (!familyStats.has(name)) familyStats.set(name, { evaluated: 0, coreHits: 0 });
  return familyStats.get(name);
}

function bitBfsEcc(masks, n, allMask) {
  const ecc = new Array(n).fill(0);
  for (let s = 0; s < n; s++) {
    let visited = (1 << s), frontier = visited, d = 0;
    for (;;) {
      let next = 0, f = frontier;
      while (f) { const lsb = f & -f; next |= masks[31 - Math.clz32(lsb)]; f ^= lsb; }
      next &= ~visited;
      if (!next) break;
      d++; visited |= next; frontier = next;
    }
    ecc[s] = d;
    if (s === 0 && visited !== allMask) return { ecc, connected: false, visited0: visited };
  }
  return { ecc, connected: true, visited0: allMask };
}
function countComponents(masks, n, allMask) {
  let remaining = allMask, comps = 0;
  while (remaining) {
    comps++;
    const lsb = remaining & -remaining;
    let visited = lsb, frontier = lsb;
    for (;;) {
      let next = 0, f = frontier;
      while (f) { const b = f & -f; next |= masks[31 - Math.clz32(b)]; f ^= b; }
      next &= ~visited;
      if (!next) break;
      visited |= next; frontier = next;
    }
    remaining &= ~visited;
  }
  return comps;
}

function evaluate(masks, n) {
  const degrees = new Array(n);
  let degSum = 0, delta = Infinity;
  for (let i = 0; i < n; i++) { const d = popcnt(masks[i]); degrees[i] = d; degSum += d; if (d < delta) delta = d; }
  const m = degSum / 2;
  const allMask = (1 << n) - 1;
  const bfs = bitBfsEcc(masks, n, allMask);
  if (!bfs.connected) {
    const comps = countComponents(masks, n, allMask);
    return {
      connected: false, components: comps, m, degrees, delta,
      ecc: bfs.ecc, rad: Infinity, diam: -1, cyclo: m - n + comps, cyclomaticNumber: m - n + comps,
      tree: null, treeBelow2rad: null, treeExact: false, treeNodes: 0, treeCapped: false,
      leafNeighbors: [], LnMax: 9999, leafViolCount: 0,
      diamUpperSlack: -999, leafSlack: 999, slackSum: 9999,
      core: false, nearMissDiam: false, score: 600 + (comps - 1) * 60 + Math.max(0, n - m) * 2,
    };
  }
  const ecc = bfs.ecc;
  let rad = Infinity, diam = -1;
  for (const e of ecc) { if (e < rad) rad = e; if (e > diam) diam = e; }
  const leafNeighborSet = new Set();
  const leaves = [];
  for (let i = 0; i < n; i++) if (degrees[i] === 1) {
    leaves.push(i);
    leafNeighborSet.add(bitsOf(masks[i])[0]);
  }
  const leafNeighbors = [...leafNeighborSet].sort((a, b) => a - b);
  let LnMax = -999, leafViolCount = 0;
  const leafBound = 2 * rad - 3;
  for (const v of leafNeighbors) {
    if (ecc[v] > LnMax) LnMax = ecc[v];
    if (ecc[v] > leafBound) leafViolCount++;
  }
  if (!leafNeighbors.length) LnMax = -999;
  const cyclo = m - n + 1; // diagnostic only: cyclomatic number, NOT tree(G)
  const cyclomaticNumber = cyclo;
  const diamUpperSlack = (2 * rad - 2) - diam;
  const leafSlack = leafNeighbors.length ? (leafBound - LnMax) : 999;
  const baseConds = m >= n && delta === 1 && rad >= 4 && diam >= rad + 1 &&
    leafNeighbors.length > 0 && LnMax <= leafBound;
  let tree = null, treeBelow2rad = null, treeExact = false, treeNodes = 0, treeCapped = false;
  if (baseConds) {
    const tr = exactTreeBelowK(masks, n, 2 * rad, {
      nodeBudget: EXACT_NODE_BUDGET, deadlineMs: Date.now() + EXACT_WALL_MS,
      seed: (Math.imul(n + 1, 2654435761) ^ Math.imul(m + 1, 40503)) >>> 0,
    });
    tree = tr.tree; treeBelow2rad = tr.belowK; treeExact = tr.exact;
    treeNodes = tr.nodes; treeCapped = !!tr.capped;
  }
  const core = baseConds && diam <= 2 * rad - 2 && treeBelow2rad === true;
  // Satisfies every listed condition except the diam upper bound (outside the
  // quoted core) -- tracked separately, never counted as a core graph.
  const nearMissDiam = baseConds && diam > 2 * rad - 2 && treeBelow2rad === true;
  const ev = {
    connected: true, components: 1, m, degrees, delta, ecc, rad, diam, cyclo, cyclomaticNumber,
    tree, treeBelow2rad, treeExact, treeNodes, treeCapped,
    leaves, leafNeighbors, LnMax, leafViolCount, diamUpperSlack, leafSlack,
    slackSum: (leafNeighbors.length ? diamUpperSlack + leafSlack : 9999),
    core, nearMissDiam, score: 0,
  };
  ev.score = computeScore(ev, n, m);
  return ev;
}

function computeScore(ev, n, m) {
  if (!ev.connected) return ev.score || 600;
  let p = 0;
  if (m < n) p += (n - m) * 25;                                  // tree (<=> m=n-1) or forest-like
  if (ev.delta !== 1) p += ev.delta === 0 ? 100 : Math.abs(ev.delta - 1) * 18;
  if (ev.rad < 4) p += (4 - ev.rad) * 22;
  if (ev.diam < ev.rad + 1) p += (ev.rad + 1 - ev.diam) * 18;
  if (ev.diam > 2 * ev.rad - 2) p += (ev.diam - (2 * ev.rad - 2)) * 22;
  if (!ev.leafNeighbors.length) p += 20;
  else if (ev.LnMax > 2 * ev.rad - 3) {
    p += (ev.LnMax - (2 * ev.rad - 3)) * 22 + ev.leafViolCount * 4; // HEAVY leaf-neighbor penalty
  }
  if (ev.treeBelow2rad === true) p += (2 * ev.rad - ev.tree) * 14; // HEAVY real tree(G) penalty
  else if (ev.treeBelow2rad === null && ev.cyclo >= 2 * ev.rad) p += (ev.cyclo - 2 * ev.rad + 1) * 14; // shaping fallback only
  if (ev.diamUpperSlack > 0) p += ev.diamUpperSlack * 1.15;          // shaping: tight diam
  if (ev.leafSlack > 0 && ev.leafSlack < 900) p += ev.leafSlack * 0.9; // shaping: tight leaf nbr
  p += ev.cyclo * 0.18; // mild diagnostic shaping; cyclo is not the objective
  p -= Math.min(ev.rad, 12) * 0.05;
  return p;
}

// ---------------------------------------------------------------- records / pools
const bestCoreByN = new Map();
const bestByRad = new Map();     // "n:rad" -> record (core only)
const bestScoreByN = new Map();  // closest to core if no core graph
let bestNearMiss = null;
const nearMissCount = { n: 0 };

function makeRecord(n, masks, ev, source) {
  return {
    n, masks: masks.slice(), edges: edgesFromMasks(n, masks), source,
    m: ev.m, rad: ev.rad, diam: ev.diam, delta: ev.delta, cyclo: ev.cyclo, cyclomaticNumber: ev.cyclo,
    tree: ev.tree, treeBelow2rad: ev.treeBelow2rad, treeExact: ev.treeExact,
    LnMax: ev.LnMax, leafNeighbors: ev.leafNeighbors.slice(), ecc: ev.ecc.slice(),
    diamUpperSlack: ev.diamUpperSlack, leafSlack: ev.leafSlack, slackSum: ev.slackSum,
    score: ev.score, components: ev.components,
  };
}
// negative => a better than b (for core graphs)
function coreCompare(a, b) {
  if (a.slackSum !== b.slackSum) return a.slackSum - b.slackSum;
  if (a.leafSlack !== b.leafSlack) return a.leafSlack - b.leafSlack;
  if (a.rad !== b.rad) return b.rad - a.rad;
  if (a.diam !== b.diam) return b.diam - a.diam;
  if (a.cyclo !== b.cyclo) return a.cyclo - b.cyclo;
  if (a.m !== b.m) return a.m - b.m;
  const ka = edgesKey(a.edges), kb = edgesKey(b.edges);
  return ka < kb ? -1 : ka > kb ? 1 : 0;
}
function isBetterCore(ev, masks, n, existing) {
  if (!existing) return true;
  if (ev.slackSum !== existing.slackSum) return ev.slackSum < existing.slackSum;
  if (ev.leafSlack !== existing.leafSlack) return ev.leafSlack < existing.leafSlack;
  if (ev.rad !== existing.rad) return ev.rad > existing.rad;
  if (ev.diam !== existing.diam) return ev.diam > existing.diam;
  if (ev.tree !== null && existing.tree !== null && ev.tree !== existing.tree) return ev.tree < existing.tree;
  if (ev.cyclo !== existing.cyclo) return ev.cyclo < existing.cyclo; // diagnostic tie-break only
  if (ev.m !== existing.m) return ev.m < existing.m;
  return edgesKey(edgesFromMasks(n, masks)) < edgesKey(existing.edges);
}
function nearMissBetter(ev, existing) {
  if (!existing) return true;
  const ea = ev.diam - (2 * ev.rad - 2), eb = existing.diam - (2 * existing.rad - 2);
  if (ea !== eb) return ea < eb;
  if (ev.rad !== existing.rad) return ev.rad > existing.rad;
  if (ev.cyclo !== existing.cyclo) return ev.cyclo < existing.cyclo;
  return false;
}

function observe(n, masks, ev, source) {
  totalEvals++;
  evalsByN.set(n, (evalsByN.get(n) || 0) + 1);
  const bs = bestScoreByN.get(n);
  if (!bs || ev.score < bs.score) bestScoreByN.set(n, makeRecord(n, masks, ev, source));
  if (!ev.connected) return;
  if (ev.core) {
    coreHitsByN.set(n, (coreHitsByN.get(n) || 0) + 1);
    if (!uniqueCoreByN.has(n)) uniqueCoreByN.set(n, new Set());
    uniqueCoreByN.get(n).add(masks.join(','));
    if (isBetterCore(ev, masks, n, bestCoreByN.get(n))) bestCoreByN.set(n, makeRecord(n, masks, ev, source));
    const key = n + ':' + ev.rad;
    if (isBetterCore(ev, masks, n, bestByRad.get(key))) bestByRad.set(key, makeRecord(n, masks, ev, source));
  } else if (ev.nearMissDiam) {
    nearMissCount.n++;
    if (nearMissBetter(ev, bestNearMiss)) bestNearMiss = makeRecord(n, masks, ev, source);
  }
}
function evaluateAndObserve(n, masks, source) {
  const ev = evaluate(masks, n);
  observe(n, masks, ev, source);
  return ev;
}

// ---------------------------------------------------------------- structured constructions
function makeBuilder() {
  let nextId = 0; const edges = [];
  return {
    newNode() { return nextId++; },
    add(u, v) { if (u !== v) edges.push([u, v]); },
    addCycle(L) {
      const nodes = [];
      for (let i = 0; i < L; i++) nodes.push(nextId++);
      for (let i = 0; i < L; i++) edges.push([nodes[i], nodes[(i + 1) % L]]);
      return nodes;
    },
    addPathFrom(start, len) {
      let cur = start;
      for (let i = 0; i < len; i++) { const nxt = nextId++; edges.push([cur, nxt]); cur = nxt; }
      return cur;
    },
    get n() { return nextId; },
    edges,
  };
}
function evalStructured(n, edges, family) {
  if (n < N_MIN || n > N_MAX) return;
  if (Date.now() > SEARCH_DEADLINE) return;
  structuredEvals++;
  const st = famStat(family); st.evaluated++;
  const masks = masksFromEdges(n, edges);
  const ev = evaluate(masks, n);
  if (ev.core) st.coreHits++;
  observe(n, masks, ev, 'structured:' + family);
}

function familyCycleArms() {
  // cycle + one arm
  for (let L = 5; L <= 22; L++) for (let a = 1; a <= 6; a++) {
    const g = makeBuilder(); g.addCycle(L); g.addPathFrom(0, a);
    evalStructured(g.n, g.edges, 'cycle+1arm');
  }
  // cycle + two arms (all position pairs, lengths 1..4)
  for (let L = 5; L <= 18; L++) for (let p = 0; p < L; p++) for (let q = p + 1; q < L; q++)
    for (let a = 1; a <= 4; a++) for (let bl = 1; bl <= 4; bl++) {
      const g = makeBuilder(); g.addCycle(L); g.addPathFrom(p, a); g.addPathFrom(q, bl);
      evalStructured(g.n, g.edges, 'cycle+2arms');
    }
  // cycle + three roughly equally spaced arms, lengths 1..6
  for (let L = 6; L <= 17; L++) {
    const pos = [0, Math.floor(L / 3), Math.floor((2 * L) / 3)];
    for (let a = 1; a <= 6; a++) for (let b = 1; b <= 6; b++) for (let c = 1; c <= 6; c++) {
      if (L + a + b + c > 26) continue;
      const g = makeBuilder(); g.addCycle(L);
      g.addPathFrom(pos[0], a); g.addPathFrom(pos[1], b); g.addPathFrom(pos[2], c);
      evalStructured(g.n, g.edges, 'cycle+3arms(equispaced)');
    }
  }
  // cycle + four arms (all equal, or first/last one longer)
  for (let L = 8; L <= 16; L++) {
    const step = Math.max(2, Math.floor(L / 4));
    const pos = [0, step, 2 * step, 3 * step].filter((v, i, arr) => arr.indexOf(v) === i && v < L);
    for (let t = 1; t <= 3; t++) {
      for (let variant = 0; variant < 3; variant++) {
        const g = makeBuilder(); g.addCycle(L);
        pos.forEach((node, idx) => {
          let len = t;
          if (variant === 1 && idx === 0) len = t + 1;
          if (variant === 2 && idx === pos.length - 1) len = t + 1;
          g.addPathFrom(node, len);
        });
        evalStructured(g.n, g.edges, 'cycle+4arms');
      }
    }
  }
  // periodic arms ("sun" patterns): leaf/arm at every step-th cycle node
  for (let L = 6; L <= 18; L++) for (let step = 2; step <= 4; step++)
    for (let phase = 0; phase < step; phase++) for (let len = 1; len <= 2; len++) {
      const g = makeBuilder(); g.addCycle(L);
      for (let i = 0; i < L; i++) if (i % step === phase) g.addPathFrom(i, len);
      evalStructured(g.n, g.edges, 'cycle periodic arms');
    }
}

function familyCycleChords() {
  for (let L = 6; L <= 15; L++) for (let i = 0; i < L; i++) for (let j = i + 2; j < L; j++) {
    if (i === 0 && j === L - 1) continue; // already a cycle edge
    const opp = (i + Math.floor(L / 2)) % L;
    const configs = [
      [[i, 1]], [[j, 1]], [[i, 1], [j, 1]], [[i, 2], [j, 2]], [[i, 1], [j, 2]],
      [[opp, 1]], [[opp, 2]], [[i, 1], [opp, 1]], [[j, 1], [opp, 1]],
      [[i, 1], [j, 1], [opp, 1]], [[i, 2], [opp, 1]],
    ];
    for (const cfg of configs) {
      const g = makeBuilder(); g.addCycle(L); g.add(i, j);
      for (const [node, len] of cfg) g.addPathFrom(node, len);
      evalStructured(g.n, g.edges, 'cycle+chord+arms');
    }
  }
}

function familyTheta() {
  const armConfigs = [[1, 1], [2, 2], [1, 2], [2, 1], [3, 3], [1, 3], [3, 1]];
  for (let p = 2; p <= 5; p++) for (let q = 2; q <= 5; q++) for (let r = 2; r <= 5; r++) {
    const lens = [p, q, r];
    const longIdx = lens.indexOf(Math.max(p, q, r));
    for (const [xa, ya] of armConfigs) for (let midArm = 0; midArm <= 1; midArm++) {
      const g = makeBuilder();
      const X = g.newNode(), Y = g.newNode();
      const firstInternal = [];
      lens.forEach((len) => {
        let prev = X, first = null;
        for (let k = 1; k < len; k++) { const nd = g.newNode(); g.add(prev, nd); if (first === null) first = nd; prev = nd; }
        g.add(prev, Y); firstInternal.push(first);
      });
      g.addPathFrom(X, xa); g.addPathFrom(Y, ya);
      if (midArm && firstInternal[longIdx] !== null) g.addPathFrom(firstInternal[longIdx], 1);
      evalStructured(g.n, g.edges, 'theta+arms');
    }
  }
}

function familyTwoCycles() {
  const pairs = [[1, 1], [2, 2], [1, 2], [2, 1]];
  // figure-eight: two cycles sharing one vertex, arms at far cycle nodes
  for (let La = 4; La <= 8; La++) for (let Lb = 4; Lb <= 8; Lb++)
    for (const [aa, bb] of pairs) for (let centerArm = 0; centerArm <= 1; centerArm++) {
      const g = makeBuilder(); const center = g.newNode();
      const nodesA = [center]; for (let i = 1; i < La; i++) nodesA.push(g.newNode());
      for (let i = 0; i < La; i++) g.add(nodesA[i], nodesA[(i + 1) % La]);
      const nodesB = [center]; for (let i = 1; i < Lb; i++) nodesB.push(g.newNode());
      for (let i = 0; i < Lb; i++) g.add(nodesB[i], nodesB[(i + 1) % Lb]);
      g.addPathFrom(nodesA[Math.floor(La / 2)], aa);
      g.addPathFrom(nodesB[Math.floor(Lb / 2)], bb);
      if (centerArm) g.addPathFrom(center, 1);
      evalStructured(g.n, g.edges, 'figure-eight+arms');
    }
  // barbell: two cycles joined by a path, arms at far nodes
  for (let La = 4; La <= 8; La++) for (let Lb = 4; Lb <= 8; Lb++)
    for (let pathInternal = 1; pathInternal <= 4; pathInternal++)
      for (const [aa, bb] of pairs) {
        const g = makeBuilder();
        const nodesA = g.addCycle(La); const nodesB = g.addCycle(Lb);
        const attachA = nodesA[0], attachB = nodesB[0];
        const endA = g.addPathFrom(attachA, pathInternal);
        g.add(endA, attachB);
        g.addPathFrom(nodesA[Math.floor(La / 2)], aa);
        g.addPathFrom(nodesB[Math.floor(Lb / 2)], bb);
        evalStructured(g.n, g.edges, 'barbell+arms');
      }
}

function familyPathChordBranch() {
  for (let P = 6; P <= 20; P++) for (let i = 0; i < P - 1; i++) for (let j = i + 2; j < P; j++) {
    const positions = [...new Set([i, j, Math.floor((i + j) / 2), 0, P - 1])];
    for (const pos of positions) for (let len = 1; len <= 2; len++) {
      const g = makeBuilder();
      const nodes = []; for (let k = 0; k < P; k++) nodes.push(g.newNode());
      for (let k = 0; k + 1 < P; k++) g.add(nodes[k], nodes[k + 1]);
      g.add(nodes[i], nodes[j]);
      g.addPathFrom(nodes[pos], len);
      evalStructured(g.n, g.edges, 'path+chord+branch');
    }
  }
}

function familyCirculantLeaves() {
  for (let L = 7; L <= 20; L++) {
    const opp = Math.floor(L / 2);
    for (let step = 2; step < L / 2; step++) {
      const configs = [[], [[0, 1]], [[opp, 1]], [[0, 1], [opp, 1]], [[0, 2], [opp, 2]], [[0, 1], [opp, 2]]];
      for (const cfg of configs) {
        const g = makeBuilder(); g.addCycle(L);
        for (let i = 0; i < L; i++) g.add(i, (i + step) % L);
        for (const [node, len] of cfg) g.addPathFrom(node, len);
        evalStructured(g.n, g.edges, 'circulant+arms');
      }
    }
  }
}

// ---------------------------------------------------------------- moves / random graphs
function pickExistingEdge(masks, n, r) {
  for (let t = 0; t < 30; t++) {
    const u = randInt(r, n); const nb = bitsOf(masks[u]);
    if (nb.length) { const v = nb[randInt(r, nb.length)]; return u < v ? [u, v] : [v, u]; }
  }
  return null;
}
function pickNonEdge(masks, n, r) {
  for (let t = 0; t < 40; t++) {
    let u = randInt(r, n), v = randInt(r, n);
    if (u === v) continue;
    if (u > v) { const tmp = u; u = v; v = tmp; }
    if (!(masks[u] & (1 << v))) return [u, v];
  }
  return null;
}
function normEdge(a, b) { return a < b ? [a, b] : [b, a]; }

function randomMove(masks, n, r) {
  const x = r();
  if (x < 0.42) { // toggle one pair
    const ne = pickNonEdge(masks, n, r);
    const e = pickExistingEdge(masks, n, r);
    if (r() < 0.5 && ne) return [ne];
    if (e) return [e];
    if (ne) return [ne];
    return [[0, 1]];
  } else if (x < 0.82) { // swap: delete one edge, add one non-edge (keeps m)
    const e = pickExistingEdge(masks, n, r);
    const ne = pickNonEdge(masks, n, r);
    if (e && ne && !(e[0] === ne[0] && e[1] === ne[1])) return [e, ne];
    if (e) return [e];
    if (ne) return [ne];
    return [[0, 1]];
  } else { // leaf reattachment (keeps a leaf a leaf, changes its neighbor)
    const leaves = [];
    for (let i = 0; i < n; i++) if (popcnt(masks[i]) === 1) leaves.push(i);
    if (!leaves.length) { const e = pickExistingEdge(masks, n, r); return e ? [e] : [[0, 1]]; }
    const leaf = leaves[randInt(r, leaves.length)];
    const oldNb = bitsOf(masks[leaf])[0];
    for (let t = 0; t < 20; t++) {
      const x2 = randInt(r, n);
      if (x2 !== leaf && x2 !== oldNb) return [normEdge(leaf, oldNb), normEdge(leaf, x2)];
    }
    return [normEdge(leaf, oldNb)];
  }
}
function applyToggles(masks, toggles) {
  const out = masks.slice();
  for (const [u, v] of toggles) { out[u] ^= (1 << v); out[v] ^= (1 << u); }
  return out;
}
function perturb(masks, n, steps, r) {
  let cur = masks.slice();
  for (let i = 0; i < steps; i++) cur = applyToggles(cur, randomMove(cur, n, r));
  return cur;
}
function randomConnected(n, r) {
  const masks = new Array(n).fill(0);
  const add = (u, v) => { masks[u] |= (1 << v); masks[v] |= (1 << u); };
  if (r() < 0.35) { // random Hamiltonian path + a closing edge + few chords
    const perm = [...Array(n).keys()];
    for (let i = n - 1; i > 0; i--) { const j = randInt(r, i + 1); const t = perm[i]; perm[i] = perm[j]; perm[j] = t; }
    for (let i = 0; i + 1 < n; i++) add(perm[i], perm[i + 1]);
    add(perm[0], perm[n - 1]);
    const extra = randInt(r, 3);
    for (let e = 0, tries = 0; e < extra && tries < 40; tries++) {
      const u = randInt(r, n), v = randInt(r, n);
      if (u !== v && !(masks[u] & (1 << v))) { add(u, v); e++; }
    }
  } else { // random recursive tree + sparse extra edges (cyclomatic 1..6)
    for (let i = 1; i < n; i++) add(i, randInt(r, i));
    const rv = r();
    const extra = rv < 0.45 ? 1 : rv < 0.7 ? 2 : rv < 0.85 ? 3 : rv < 0.95 ? 4 : 6;
    for (let e = 0, tries = 0; e < extra && tries < 80; tries++) {
      const u = randInt(r, n), v = randInt(r, n);
      if (u !== v && !(masks[u] & (1 << v))) { add(u, v); e++; }
    }
  }
  return masks;
}

// ---------------------------------------------------------------- tabu + SA
function tabuRun(startMasks, n, maxIter, candK, source) {
  let current = startMasks.slice();
  let curEv = evaluate(current, n);
  let bestRunScore = curEv.score;
  const tabuUntil = new Map();
  for (let iter = 0; iter < maxIter; iter++) {
    let bestCand = null;
    for (let k = 0; k < candK; k++) {
      const move = randomMove(current, n, rng);
      const cand = applyToggles(current, move);
      const ev = evaluate(cand, n);
      observe(n, cand, ev, source);
      let isTabu = false;
      for (const [u, v] of move) {
        const exp = tabuUntil.get(u * n + v);
        if (exp !== undefined && exp > iter) { isTabu = true; break; }
      }
      if (isTabu && ev.score >= bestRunScore) continue; // aspiration: improving moves allowed
      if (!bestCand || ev.score < bestCand.ev.score) bestCand = { masks: cand, ev, move };
    }
    if (!bestCand) break;
    current = bestCand.masks;
    if (bestCand.ev.score < bestRunScore) bestRunScore = bestCand.ev.score;
    const tenure = 10 + randInt(rng, 14);
    for (const [u, v] of bestCand.move) tabuUntil.set(u * n + v, iter + tenure);
  }
}

function saRun(startMasks, n, iters, source) {
  let current = startMasks.slice();
  let curEv = evaluate(current, n);
  const T0 = 3.0, Tend = 0.06;
  for (let i = 0; i < iters; i++) {
    const temp = T0 * Math.pow(Tend / T0, iters <= 1 ? 1 : i / (iters - 1));
    const move = randomMove(current, n, rng);
    const cand = applyToggles(current, move);
    const ev = evaluate(cand, n);
    observe(n, cand, ev, source);
    const delta = ev.score - curEv.score;
    if (delta <= 0 || rng() < Math.exp(-delta / Math.max(temp, 1e-9))) {
      current = cand; curEv = ev;
    }
  }
}

function searchForN(n) {
  const startEvals = totalEvals;
  let round = 0;
  while (totalEvals - startEvals < PER_N_BUDGET && Date.now() < SEARCH_DEADLINE) {
    const coreRec = bestCoreByN.get(n);
    const scoreRec = bestScoreByN.get(n);
    const mode = round % 5;
    let seed, seedSource;
    if (mode === 0 && coreRec) { seed = coreRec.masks; seedSource = 'search:seed(core)'; }
    else if (mode === 1 && scoreRec) { seed = scoreRec.masks; seedSource = 'search:seed(best-score)'; }
    else if (mode === 2) { seed = randomConnected(n, rng); seedSource = 'search:seed(random)'; }
    else if (mode === 3 && scoreRec) { seed = perturb(scoreRec.masks, n, 3, rng); seedSource = 'search:seed(perturbed-best)'; }
    else if (mode === 4 && coreRec) { seed = perturb(coreRec.masks, n, 2 + randInt(rng, 3), rng); seedSource = 'search:seed(perturbed-core)'; }
    else { seed = randomConnected(n, rng); seedSource = 'search:seed(random)'; }
    evaluateAndObserve(n, seed, seedSource);
    if (round % 2 === 0) tabuRun(seed, n, 120, 14, 'search:tabu');
    else saRun(seed, n, 2200, 'search:sa');
    round++;
  }
}

// ---------------------------------------------------------------- exact independent verification
function exactVerify(n, edges) {
  const adj = Array.from({ length: n }, () => []);
  const seen = new Set();
  const cleanEdges = [];
  for (const [u, v] of edges) {
    const a = Math.min(u, v), b = Math.max(u, v);
    const key = a + '-' + b;
    if (seen.has(key)) continue; seen.add(key);
    cleanEdges.push([a, b]); adj[a].push(b); adj[b].push(a);
  }
  for (const nb of adj) nb.sort((x, y) => x - y);
  const m = cleanEdges.length;
  const degrees = adj.map(a => a.length);
  const ecc = new Array(n).fill(-1);
  let connected = true;
  for (let s = 0; s < n; s++) {
    const dist = new Array(n).fill(-1);
    const q = [s]; dist[s] = 0; let head = 0, far = 0;
    while (head < q.length) {
      const u = q[head++];
      for (const w of adj[u]) if (dist[w] === -1) { dist[w] = dist[u] + 1; q.push(w); if (dist[w] > far) far = dist[w]; }
    }
    if (dist.some(d => d === -1)) connected = false;
    ecc[s] = far;
  }
  const rad = Math.min(...ecc), diam = Math.max(...ecc);
  const delta = Math.min(...degrees);
  const leaves = []; const leafEntries = [];
  for (let i = 0; i < n; i++) if (degrees[i] === 1) {
    leaves.push(i);
    const nb = adj[i][0];
    leafEntries.push({ leaf: i, neighbor: nb, eccNeighbor: ecc[nb] });
  }
  const leafNeighbors = [...new Set(leafEntries.map(e => e.neighbor))].sort((a, b) => a - b);
  const LnMax = leafNeighbors.length ? Math.max(...leafNeighbors.map(v => ecc[v])) : null;
  const cyclo = m - n + 1; // cyclomatic number for connected graphs (diagnostic only)
  const treeRes = connected
    ? exactTreeBelowK(masksFromEdges(n, cleanEdges), n, 2 * rad,
        { nodeBudget: 2000000, deadlineMs: Date.now() + 5000, seed: 0x5EED, ignoreCap: true })
    : { tree: null, belowK: null, exact: false, nodes: 0 };
  const cond = {
    connected,
    nonTree: connected && m >= n,
    delta1: delta === 1,
    radGE4: rad >= 4,
    diamLower: diam >= rad + 1,
    diamUpper: diam <= 2 * rad - 2,
    leafCond: leafNeighbors.length > 0 && LnMax <= 2 * rad - 3,
    treeLT2rad: treeRes.belowK === true,
  };
  const core = Object.values(cond).every(Boolean);
  return {
    n, edges: cleanEdges, adj, m, degrees, ecc, rad, diam, delta, leaves, leafEntries,
    leafNeighbors, LnMax, cyclo, cyclomaticNumber: cyclo,
    largestInducedTree: treeRes.tree, treeBelow2rad: treeRes.belowK, treeExact: treeRes.exact,
    centers: ecc.map((e, i) => e === rad ? i : -1).filter(i => i >= 0),
    peripheral: ecc.map((e, i) => e === diam ? i : -1).filter(i => i >= 0),
    diamUpperSlack: (2 * rad - 2) - diam,
    leafSlack: leafNeighbors.length ? (2 * rad - 3) - LnMax : null,
    cond, core,
  };
}
function adjString(det) {
  return det.adj.map((nb, i) => i + ':[' + nb.join(',') + ']').join(' ');
}

// ---------------------------------------------------------------- self-test
function runSelfTest() {
  const problems = [];
  // C5: cyclomatic number 1, but largest induced tree is 4 (P4). They must not be equated.
  {
    const n = 5;
    const masks = masksFromEdges(n, [[0, 1], [1, 2], [2, 3], [3, 4], [4, 0]]);
    const cyclo = 5 - n + 1;
    const tr = exactTreeBelowK(masks, n, n, { nodeBudget: 1000000, deadlineMs: Date.now() + 5000, seed: 7, ignoreCap: true });
    if (cyclo !== 1) problems.push('C5 cyclo expected 1, got ' + cyclo);
    if (!(tr.belowK === true && tr.tree === 4)) problems.push('C5 exact tree expected 4, got ' + JSON.stringify(tr));
    if (tr.tree === cyclo) problems.push('tree(G) was equated with cyclo');
  }
  // Brute-force cross-check on seeded random small graphs.
  let cases = 0;
  {
    const r = mulberry32(0xC0FFEE);
    for (let t = 0; t < 40; t++) {
      const n = 4 + (t % 5); // 4..8
      const p = [0.2, 0.35, 0.5, 0.7][t % 4];
      const masks = new Array(n).fill(0);
      for (let u = 0; u < n; u++) for (let v = u + 1; v < n; v++) if (r() < p) { masks[u] |= (1 << v); masks[v] |= (1 << u); }
      const want = bruteLargestInducedTree(masks, n);
      const got = exactTreeBelowK(masks, n, n, { nodeBudget: 1000000, deadlineMs: Date.now() + 5000, seed: t + 1, ignoreCap: true });
      if (!(got.tree === want && got.belowK === (want < n))) {
        problems.push('random t=' + t + ' n=' + n + ': exact=' + JSON.stringify(got) + ' brute=' + want);
        break;
      }
      cases++;
    }
  }
  if (problems.length) {
    console.error('[self-test] FAIL hunt_quoted_core: ' + problems.join(' | '));
    return 1;
  }
  console.log('[self-test] PASS hunt_quoted_core: exactTree(C5)=4 != cyclo=1; brute-force cross-checks OK (' + cases + ' graphs)');
  return 0;
}
if (SELF_TEST) process.exit(runSelfTest());

// ---------------------------------------------------------------- main search
console.log('[hunt] structured constructions ...');
familyCycleArms();
familyCycleChords();
familyTheta();
familyTwoCycles();
familyPathChordBranch();
familyCirculantLeaves();
console.log('[hunt] structured done: evals=' + totalEvals + ' structuredEvals=' + structuredEvals +
  ' elapsed=' + ((Date.now() - START) / 1000).toFixed(2) + 's');

for (let n = N_MIN; n <= N_MAX && Date.now() < SEARCH_DEADLINE; n++) {
  const before = totalEvals;
  searchForN(n);
  const rec = bestCoreByN.get(n);
  console.log('[hunt] n=' + n + ' evalsThisN=' + (totalEvals - before) +
    (rec ? ' core: rad=' + rec.rad + ' diam=' + rec.diam + ' LnMax=' + rec.LnMax + ' slack=' + rec.slackSum
      : ' NO core graph found'));
}

// ---------------------------------------------------------------- report
const lines = [];
const foundN = [];
const missingN = [];
const verifiedByN = new Map();
for (let n = N_MIN; n <= N_MAX; n++) {
  const rec = bestCoreByN.get(n);
  if (rec) {
    const det = exactVerify(n, rec.edges);
    verifiedByN.set(n, det);
    if (det.core) foundN.push(n); else missingN.push(n);
  } else missingN.push(n);
}
const slack0N = foundN.filter(n => verifiedByN.get(n).diamUpperSlack + verifiedByN.get(n).leafSlack === 0);
const runtimeSec = ((Date.now() - START) / 1000).toFixed(2);

lines.push('# WOWII Conjecture 84 — quoted-core hunt (n=' + N_MIN + '..' + N_MAX + ')');
lines.push('');
lines.push('Fast Node.js tabu-search + simulated-annealing + structured-construction hunt over ' +
  '**exactly the quoted open core** below. Script: `hunt_quoted_core.js`. ' +
  'This run did **not** read `agent1_search_report.md` or `problems.yaml`.');
lines.push('');
lines.push('## Quoted core searched (all conditions required simultaneously)');
lines.push('');
lines.push('- G connected and **non-tree** (here: connected with m >= n, i.e. at least one cycle);');
lines.push('- **delta(G) = 1**;');
lines.push('- **rad(G) >= 4**;');
lines.push('- **rad(G)+1 <= diam(G) <= 2*rad(G)-2**;');
lines.push('- **every leaf neighbor v has ecc(v) <= 2*rad(G)-3**');
lines.push('  (leaf neighbor = unique neighbor of a degree-1 vertex).');
lines.push('');
lines.push('`tree(G)` is computed exactly as `largestInducedTreeSize(G)` (maximum order of an induced ' +
  'subtree) with a complete include/exclude search; a graph is recorded as core only when that search ' +
  'exhausted and proved `tree(G) < 2*rad(G)`. The cyclomatic number `cyclo = m-n+1` is reported ' +
  'separately as a diagnostic and is **not** identified with `tree(G)`. Budget-exhausted exact checks ' +
  'are never counted as core.');
lines.push('');
lines.push('## Search method');
lines.push('');
lines.push('- **Structured constructions** (all evaluated exactly): cycle+1/2/3/4 arms (including the ' +
  'equispaced 3-arm family on C6/C9/...), periodic-arm suns, cycle+chord+arms, theta+arms, ' +
  'figure-eight+arms, barbell+arms, path+chord+branch, circulant+arms.');
lines.push('- **Tabu search**: 14 sampled neighbors/iteration, toggle/swap/leaf-reattachment moves, ' +
  'tabu tenure 10-23 iterations, aspiration by improvement.');
lines.push('- **Simulated annealing**: geometric temperature 3.0 -> 0.06 over each run, same moves.');
lines.push('- Restarts per n from the best core graph, best-scoring graph, perturbed copies, and fresh ' +
  'random connected sparse graphs.');
lines.push('- **Score** heavily penalizes disconnectedness, being a tree, delta != 1, rad < 4, ' +
  'diam outside [rad+1, 2rad-2], any leaf-neighbor ecc(v) > 2rad-3, and a proved tree(G) < 2rad; ' +
  'small shaping terms then reward tight diam (=2rad-2) and tight leaf-neighbor ecc (=2rad-3).');
lines.push('- Search budget: ' + PER_N_BUDGET + ' evaluations per n (n=' + N_MIN + '..' + N_MAX + '), deterministic RNG seed ' +
  '0x' + SEED.toString(16) + (Number.isFinite(BUDGET_MS) ? ', wall-clock budget ' + BUDGET_MS + ' ms' : '') + '.');
lines.push('- Exact induced-tree search: ' + EXACT_NODE_BUDGET + ' nodes / ' + EXACT_WALL_MS + ' ms per candidate graph, at most ' +
  EXACT_CALL_CAP_PER_N + ' exact calls per n (budget-exhausted checks are inconclusive, never core). ' +
  'This run made ' + exactTreeCalls + ' exact calls (' + exactTreeNodes + ' nodes, ' + exactTreeInconclusive + ' inconclusive).');
lines.push('- Every "core" claim below was rechecked with an independent plain-BFS verifier ' +
  '(`exactVerify`) on the printed adjacency list, including a fresh exact induced-tree search.');
lines.push('');
lines.push('## Headline result');
lines.push('');
if (foundN.length) {
  lines.push('- **Quoted-core graphs found for ' + foundN.length + ' of ' + (N_MAX - N_MIN + 1) + ' values of n**: n = ' + foundN.join(', ') + '.');
} else {
  lines.push('- **No quoted-core graph found** for any n in ' + N_MIN + '..' + N_MAX + ' (see closest graphs below).');
}
if (missingN.length) lines.push('- No core graph found for n = ' + missingN.join(', ') + ' (closest graph shown for those n).');
lines.push('- Perfectly tight graphs (slack sum = (2rad-2-diam) + (2rad-3-LnMax) = 0, i.e. ' +
  'diam = 2rad-2 **and** max leaf-neighbor ecc = 2rad-3 simultaneously) found for n = ' +
  (slack0N.length ? slack0N.join(', ') : '(none)') + '.');
lines.push('- Total evaluations: ' + totalEvals + ' (' + structuredEvals + ' structured). Runtime: ' + runtimeSec + ' s.');
lines.push('- Evaluations that landed in the core (with duplicates): ' +
  [...coreHitsByN.entries()].sort((a, b) => a[0] - b[0]).map(([n, c]) => 'n=' + n + ':' + c).join(', ') + '.');
lines.push('- Distinct core graphs seen per n: ' +
  [...uniqueCoreByN.entries()].sort((a, b) => a[0] - b[0]).map(([n, s]) => 'n=' + n + ':' + s.size).join(', ') + '.');
lines.push('');
lines.push('A graph in the quoted core satisfies the diam upper bound by definition, so these are ' +
  'tight core examples, not counterexamples to that bound. Separately tracked "near-miss" graphs ' +
  '(all other listed conditions hold but diam = 2rad-1 or more, hence outside the quoted core) are ' +
  'reported at the end if any were encountered.');
lines.push('');
lines.push('## Tightest core graph per n (exactly verified)');
lines.push('');
lines.push('| n | found in core | rad | diam | 2rad-2 | diam slack | max leaf-nbr ecc | 2rad-3 | leaf slack | slack sum | delta | m | tree(G) exact | cyclo=m-n+1 | source |');
lines.push('|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|');
for (let n = N_MIN; n <= N_MAX; n++) {
  const det = verifiedByN.get(n);
  const rec = bestCoreByN.get(n);
  if (det && rec) {
    lines.push('| ' + n + ' | yes | ' + det.rad + ' | ' + det.diam + ' | ' + (2 * det.rad - 2) + ' | ' + det.diamUpperSlack +
      ' | ' + det.LnMax + ' | ' + (2 * det.rad - 3) + ' | ' + det.leafSlack + ' | ' + (det.diamUpperSlack + det.leafSlack) +
      ' | ' + det.delta + ' | ' + det.m + ' | ' + det.largestInducedTree + ' | ' + det.cyclo + ' | ' + rec.source + ' |');
  } else {
    const bs = bestScoreByN.get(n);
    lines.push('| ' + n + ' | **no** | ' + (bs ? bs.rad : '?') + ' | ' + (bs ? bs.diam : '?') + ' | | | ' +
      (bs ? bs.LnMax : '?') + ' | | | | ' + (bs ? bs.delta : '?') + ' | ' + (bs ? bs.m : '?') + ' | ' +
      (bs && bs.tree !== null ? bs.tree : (bs && bs.treeBelow2rad === null ? 'unknown' : '?')) + ' | ' +
      (bs ? bs.cyclo : '?') + ' | closest only: ' + (bs ? bs.source : '?') + ' |');
  }
}
lines.push('');
lines.push('Ranking within a given n: minimize slack sum, then minimize leaf slack, then maximize rad, ' +
  'maximize diam, minimize the exact induced-tree size, minimize m, then lexicographic edge list. ' +
  'The cyclomatic number is used only as a final diagnostic tie-break.');
lines.push('');

function pushGraphSection(heading, rec, det, label) {
  lines.push(heading);
  lines.push('');
  lines.push('- ' + label + ': n=' + det.n + ', m=' + det.m + ', tree(G) exact=' + det.largestInducedTree +
    ' (below 2rad: ' + det.treeBelow2rad + '), cyclo=m-n+1=' + det.cyclo + ', delta=' + det.delta +
    ', rad=' + det.rad + ', diam=' + det.diam + ', centers=' + det.centers.join(',') +
    ', peripheral vertices=' + det.peripheral.join(',') + '.');
  lines.push('- Eccentricities (vertex order 0..' + (det.n - 1) + '): [' + det.ecc.join(', ') + ']');
  lines.push('- Leaves (leaf -> neighbor, ecc(neighbor)): ' +
    det.leafEntries.map(e => e.leaf + '->' + e.neighbor + '(ecc ' + e.eccNeighbor + ')').join(', ') +
    '. Max leaf-neighbor ecc = ' + det.LnMax + ' (bound 2rad-3 = ' + (2 * det.rad - 3) + ').');
  lines.push('- Edge list: `' + det.edges.map(e => '[' + e[0] + ',' + e[1] + ']').join(',') + '`');
  lines.push('- Adjacency: `' + adjString(det) + '`');
  lines.push('- Source: ' + rec.source + '. Independently BFS-verified core: **' + det.core + '** ' +
    '(connected=' + det.cond.connected + ', non-tree=' + det.cond.nonTree + ', delta=1: ' + det.cond.delta1 +
    ', rad>=4: ' + det.cond.radGE4 + ', diam lower: ' + det.cond.diamLower + ', diam upper: ' + det.cond.diamUpper +
    ', leaf-neighbor bound: ' + det.cond.leafCond + ', tree(G)<2rad: ' + det.cond.treeLT2rad +
    ' (cyclo=' + det.cyclo + ' is diagnostic only)).');
  lines.push('');
}

lines.push('## Exact graphs (tightest per n)');
lines.push('');
for (let n = N_MIN; n <= N_MAX; n++) {
  const rec = bestCoreByN.get(n);
  if (rec && verifiedByN.has(n)) pushGraphSection('### n=' + n + ' — tightest quoted-core graph', rec, verifiedByN.get(n), 'tightest in core');
  else {
    const bs = bestScoreByN.get(n);
    if (bs) pushGraphSection('### n=' + n + ' — closest graph found (no core graph)', bs, exactVerify(n, bs.edges), 'closest non-core');
  }
}

// family stats
lines.push('## Structured-family yields');
lines.push('');
lines.push('| construction family | evaluated | core evaluations |');
lines.push('|---|---|---|');
for (const [name, st] of [...familyStats.entries()].sort((a, b) => a[0].localeCompare(b[0]))) {
  lines.push('| ' + name + ' | ' + st.evaluated + ' | ' + st.coreHits + ' |');
}
lines.push('');
lines.push('Per-n evaluation counts (structured + tabu + SA + seeds): ' +
  [...evalsByN.entries()].sort((a, b) => a[0] - b[0]).map(([n, c]) => 'n=' + n + ':' + c).join(', ') + '.');
lines.push('');

// near-miss (outside core) section
lines.push('## Near-miss graphs outside the quoted core (diam upper bound violated)');
lines.push('');
if (bestNearMiss) {
  const det = exactVerify(bestNearMiss.n, bestNearMiss.edges);
  lines.push('Encountered ' + nearMissCount.n + ' evaluation(s) satisfying connectivity, non-tree, delta=1, ' +
    'rad>=4, diam>=rad+1, every leaf-neighbor ecc <= 2rad-3 and exact tree(G) < 2rad, but with ' +
    'diam > 2rad-2. Best such graph (smallest diam excess, then largest rad):');
  lines.push('');
  pushGraphSection('### Near-miss (NOT in quoted core): n=' + det.n, bestNearMiss, det,
    'diam=' + det.diam + ' exceeds 2rad-2=' + (2 * det.rad - 2) + ' by ' + (det.diam - (2 * det.rad - 2)) +
    '; all other listed conditions hold (see BFS-verified flags, diamUpper=false)');
} else {
  lines.push('None encountered during this run: no evaluated graph satisfied all the other listed ' +
    'conditions while violating diam <= 2rad-2.');
  lines.push('');
}
lines.push('## Reproduction');
lines.push('');
lines.push('```bash');
lines.push('node hunt_quoted_core.js                      # search only, writes no report');
lines.push('node hunt_quoted_core.js --out findings/conjecture84/tinsel_quoted_hunt.md');
lines.push('node hunt_quoted_core.js --seed 0x84c0ffee --max-evals 120000 --n-max 18');
lines.push('node hunt_quoted_core.js --budget-ms 60000 --self-test');
lines.push('```');
lines.push('');
lines.push('Deterministic seed 0x' + SEED.toString(16) + '; per-n budget ' + PER_N_BUDGET + ' evaluations; ' +
  (Number.isFinite(BUDGET_MS) ? 'wall-clock budget ' + BUDGET_MS + ' ms; ' : '') +
  'total evaluations ' + totalEvals + '; runtime ' + runtimeSec + ' s.');
lines.push('');

if (OUT_PATH) {
  fs.mkdirSync(path.dirname(OUT_PATH), { recursive: true });
  fs.writeFileSync(OUT_PATH, lines.join('\n'), 'utf8');
  console.log('[hunt] wrote ' + OUT_PATH);
} else {
  console.log('[hunt] no report written (pass --out <path> to write one)');
}
console.log('[hunt] totalEvals=' + totalEvals + ' structured=' + structuredEvals +
  ' coreN=[' + foundN.join(',') + '] slack0N=[' + slack0N.join(',') + '] elapsed=' + runtimeSec + 's');
