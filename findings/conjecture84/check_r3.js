'use strict';

/*
 * check_r3.js
 *
 * Empirical search for connected simple graphs G with
 *   delta(G) = 1   (minimum degree 1; at least one leaf)
 *   rad(G)   = 3   (radius = min_v max_w dist(v,w) = 3)
 *   tree(G) <= 5   (largest induced tree has at most 5 vertices)
 *
 * tree(G) = order of a largest induced subtree (connected + acyclic induced
 * subgraph).  P6-free = no induced path on 6 vertices.  K_{1,4}-free = no
 * induced K_{1,4}.  "2-branch" is interpreted as no induced tree with >=3
 * leaves (induced trees are paths / at most two branch ends); a separate
 * flag `twoBranchVertex` = no induced tree with >=3 vertices of degree >=3.
 *
 * The key question is only whether tree(G) <= 5 is possible, so the hot path
 * checks `hasInducedTreeSize(G,6)` first.  Exact `largestInducedTree` is
 * computed only for candidates that pass tree(G)<=5.  Search is empirical,
 * not a proof of non-existence.  n=10..20.
 */

const fs = require('fs');
const path = require('path');

// ---------------------------------------------------------------------------
// deterministic RNG
// ---------------------------------------------------------------------------
function mulberry32(seed) {
  let a = seed >>> 0;
  return function () {
    a |= 0; a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// ---------------------------------------------------------------------------
// graph
// ---------------------------------------------------------------------------
function makeGraph(n) { const adj = []; for (let i = 0; i < n; i++) adj.push(new Set()); return { n, adj }; }
function addEdge(G, a, b) { if (a === b) return; G.adj[a].add(b); G.adj[b].add(a); }
function minDegree(G) { let d = Infinity; for (let i = 0; i < G.n; i++) d = Math.min(d, G.adj[i].size); return G.n === 0 ? 0 : d; }
function edgeList(G) { const out = []; for (let i = 0; i < G.n; i++) for (const j of G.adj[i]) if (i < j) out.push([i, j]); return out; }

function bfsDistances(G, s) {
  const dist = new Array(G.n).fill(-1); dist[s] = 0; const q = [s];
  for (let h = 0; h < q.length; h++) { const v = q[h]; for (const w of G.adj[v]) if (dist[w] === -1) { dist[w] = dist[v] + 1; q.push(w); } }
  return dist;
}
function isConnected(G) { if (G.n === 0) return true; const d = bfsDistances(G, 0); for (let i = 0; i < G.n; i++) if (d[i] === -1) return false; return true; }
function eccentricities(G) {
  const ecc = [];
  for (let s = 0; s < G.n; s++) { const d = bfsDistances(G, s); let m = 0; for (let i = 0; i < G.n; i++) { if (d[i] === -1) return null; if (d[i] > m) m = d[i]; } ecc.push(m); }
  return ecc;
}
function radius(G) { const e = eccentricities(G); return e === null ? Infinity : Math.min(...e); }
function diameter(G) { const e = eccentricities(G); return e === null ? Infinity : Math.max(...e); }

// ---------------------------------------------------------------------------
// combinations
// ---------------------------------------------------------------------------
function forEachCombination(n, k, cb) {
  if (k < 0 || k > n) return;
  if (k === 0) { cb([]); return; }
  const comb = [];
  (function rec(start) { if (comb.length === k) { cb(comb.slice()); return; } for (let i = start; i <= n - (k - comb.length); i++) { comb.push(i); rec(i + 1); comb.pop(); } })(0);
}

// ---------------------------------------------------------------------------
// induced subgraph
// ---------------------------------------------------------------------------
function inducedInfo(G, S) {
  const m = S.length;
  const innerAdj = S.map(() => []); let edgeCount = 0; const degIn = new Array(m).fill(0);
  for (let a = 0; a < m; a++) for (let b = a + 1; b < m; b++) if (G.adj[S[a]].has(S[b])) { edgeCount++; innerAdj[a].push(b); innerAdj[b].push(a); degIn[a]++; degIn[b]++; }
  let connected = true;
  if (m > 0) { const seen = new Array(m).fill(false); const stack = [0]; seen[0] = true; let count = 1; while (stack.length) { const x = stack.pop(); for (const y of innerAdj[x]) if (!seen[y]) { seen[y] = true; count++; stack.push(y); } } connected = (count === m); }
  return { m, edgeCount, innerAdj, degIn, connected };
}
function isInducedTree(G, S) { const m = S.length; if (m === 1) return true; if (m === 0) return false; const info = inducedInfo(G, S); return info.connected && info.edgeCount === m - 1; }
function hasInducedTreeSize(G, k) { if (k < 1 || k > G.n) return false; if (k === 1) return G.n >= 1; let found = false; forEachCombination(G.n, k, (S) => { if (!found && isInducedTree(G, S)) found = true; }); return found; }
function largestInducedTree(G) { for (let k = G.n; k >= 1; k--) if (hasInducedTreeSize(G, k)) return k; return 0; }

function hasInducedP6(G) {
  if (G.n < 6) return false; let found = false;
  forEachCombination(G.n, 6, (S) => { if (found) return; const info = inducedInfo(G, S); if (!info.connected || info.edgeCount !== 5) return; if (Math.max(...info.degIn) <= 2) found = true; });
  return found;
}
function hasInducedK14(G) {
  for (let c = 0; c < G.n; c++) {
    const nb = [...G.adj[c]]; if (nb.length < 4) continue; let found = false;
    forEachCombination(nb.length, 4, (idxs) => { if (found) return; const leaves = idxs.map(i => nb[i]); let ok = true; for (let a = 0; a < 4 && ok; a++) for (let b = a + 1; b < 4; b++) if (G.adj[leaves[a]].has(leaves[b])) { ok = false; break; } if (ok) found = true; });
    if (found) return true;
  }
  return false;
}
function hasInducedTreeWithThreeLeaves(G) {
  if (G.n < 3) return false; let found = false;
  for (let k = 3; k <= G.n && !found; k++) forEachCombination(G.n, k, (S) => { if (found) return; const info = inducedInfo(G, S); if (!info.connected || info.edgeCount !== k - 1) return; let leaves = 0; for (const d of info.degIn) if (d === 1) leaves++; if (leaves >= 3) found = true; });
  return found;
}
function isTwoBranch(G) { return !hasInducedTreeWithThreeLeaves(G); }
function hasInducedTreeWithThreeBranchVertices(G) {
  if (G.n < 4) return false; let found = false;
  for (let k = 4; k <= G.n && !found; k++) forEachCombination(G.n, k, (S) => { if (found) return; const info = inducedInfo(G, S); if (!info.connected || info.edgeCount !== k - 1) return; let branch = 0; for (const d of info.degIn) if (d >= 3) branch++; if (branch >= 3) found = true; });
  return found;
}
function isTwoBranchVertex(G) { return !hasInducedTreeWithThreeBranchVertices(G); }

// ---------------------------------------------------------------------------
// candidate generation n=10..20
// ---------------------------------------------------------------------------
function randomConnectedCoreWithLeaf(n, p, rng) {
  const core = n - 1; const G = makeGraph(n);
  for (let i = 1; i < core; i++) { const j = Math.floor(rng() * i); addEdge(G, i, j); }
  for (let i = 0; i < core; i++) for (let j = i + 1; j < core; j++) if (rng() < p) addEdge(G, i, j);
  addEdge(G, n - 1, Math.floor(rng() * core));
  return G;
}
function cliquePlusPendantPath(n, pathLen) {
  const core = n - pathLen; if (core < 1) return null; const G = makeGraph(n);
  for (let i = 0; i < core; i++) for (let j = i + 1; j < core; j++) addEdge(G, i, j);
  let prev = 0; for (let t = 0; t < pathLen; t++) { const v = core + t; addEdge(G, prev, v); prev = v; }
  return G;
}
function cycle6LeafChordPadded(n) {
  if (n < 7) return null; const G = makeGraph(n);
  for (let i = 0; i < 6; i++) addEdge(G, i, (i + 1) % 6); addEdge(G, 6, 0); addEdge(G, 2, 5);
  for (let v = 7; v < n; v++) addEdge(G, v, 0); return G;
}
function twoCliquesPathLeaf(n) {
  if (n < 5) return null; const G = makeGraph(n);
  const aSize = Math.floor((n - 1) / 2); const bSize = (n - 1) - aSize; const aStart = 0, bStart = aSize;
  for (let i = 0; i < aSize; i++) for (let j = i + 1; j < aSize; j++) addEdge(G, aStart + i, aStart + j);
  for (let i = 0; i < bSize; i++) for (let j = i + 1; j < bSize; j++) addEdge(G, bStart + i, bStart + j);
  addEdge(G, 0, bStart); addEdge(G, n - 1, 0); return G;
}
function constructiveCandidates(n) { const out = []; for (const len of [1, 2, 3]) { const G = cliquePlusPendantPath(n, len); if (G) out.push(G); } const C = cycle6LeafChordPadded(n); if (C) out.push(C); const T = twoCliquesPathLeaf(n); if (T) out.push(T); return out; }

// ---------------------------------------------------------------------------
// analysis + target
// ---------------------------------------------------------------------------
function analyze(G) {
  return { n: G.n, m: edgeList(G).length, connected: isConnected(G), minDegree: minDegree(G), radius: radius(G), diameter: diameter(G), eccentricities: eccentricities(G), tree: largestInducedTree(G), hasInducedTreeSize6: hasInducedTreeSize(G, 6), p6free: !hasInducedP6(G), k14free: !hasInducedK14(G), twoBranch: isTwoBranch(G), twoBranchVertex: isTwoBranchVertex(G) };
}
function isTarget(G) { return isConnected(G) && minDegree(G) === 1 && radius(G) === 3; }

// ---------------------------------------------------------------------------
// main
// ---------------------------------------------------------------------------
function main() {
  const rng = mulberry32(0xC0FFEE);
  const NS = []; for (let n = 10; n <= 20; n++) NS.push(n);
  const randomPValues = [0.1, 0.15, 0.2, 0.3, 0.45];
  const randomIterationsPerN = 200;

  const results = {
    targetDefinition: 'connected, delta(G)=1, rad(G)=3, tree(G)<=5',
    treeDefinition: 'order of largest induced tree',
    p6freeDefinition: 'no induced P6',
    k14freeDefinition: 'no induced K_{1,4}',
    twoBranchDefinition: 'no induced tree with >=3 leaves; twoBranchVertex = no induced tree with >=3 vertices of degree >=3',
    searchedNS: NS, randomPValues, randomIterationsPerN,
    perN: [], foundAnyTreeLe5: [], foundAnyTreeLe4: [], foundTargetP6freeK14freeTwoBranchTreeLe5: [],
  };

  function consider(G, source, perN) {
    if (!isTarget(G)) return;
    perN.targetsSeen++;
    // hot path: tree(G)<=5 iff no induced tree of size 6
    if (hasInducedTreeSize(G, 6)) { perN.targetsTreeGe6++; return; }
    const a = analyze(G);
    perN.targetsTreeLe5++;
    if (a.tree < perN.minTreeAmongTreeLe5) { perN.minTreeAmongTreeLe5 = a.tree; perN.bestExample = { source, edges: edgeList(G), analysis: a }; }
    const rec = { source, edges: edgeList(G), analysis: a };
    results.foundAnyTreeLe5.push(rec);
    if (a.tree <= 4) results.foundAnyTreeLe4.push(rec);
    if (a.p6free && a.k14free && a.twoBranch && !a.hasInducedTreeSize6) results.foundTargetP6freeK14freeTwoBranchTreeLe5.push(rec);
  }

  for (const n of NS) {
    const perN = { n, targetsSeen: 0, targetsTreeGe6: 0, targetsTreeLe5: 0, constructiveTargetsSeen: 0, minTreeAmongTreeLe5: Infinity, bestExample: null };
    for (const G of constructiveCandidates(n)) { if (!isTarget(G)) continue; perN.constructiveTargetsSeen++; consider(G, `constructive n=${n}`, perN); }
    for (const p of randomPValues) for (let it = 0; it < randomIterationsPerN; it++) { const G = randomConnectedCoreWithLeaf(n, p, rng); consider(G, `random n=${n} p=${p}`, perN); }
    if (!isFinite(perN.minTreeAmongTreeLe5)) perN.minTreeAmongTreeLe5 = null;
    results.perN.push(perN);
  }

  results.summary = {
    totalTargetsSeen: results.perN.reduce((s, p) => s + p.targetsSeen, 0),
    totalTargetsTreeGe6: results.perN.reduce((s, p) => s + p.targetsTreeGe6, 0),
    totalTargetsTreeLe5: results.perN.reduce((s, p) => s + p.targetsTreeLe5, 0),
    numFoundAnyTreeLe5: results.foundAnyTreeLe5.length,
    numFoundAnyTreeLe4: results.foundAnyTreeLe4.length,
    numFoundTargetP6freeK14freeTwoBranchTreeLe5: results.foundTargetP6freeK14freeTwoBranchTreeLe5.length,
  };

  console.log(JSON.stringify(results.summary, null, 2));
  for (const p of results.perN) console.log(`n=${p.n} targetsSeen=${p.targetsSeen} treeGe6=${p.targetsTreeGe6} treeLe5=${p.targetsTreeLe5} constructiveTargets=${p.constructiveTargetsSeen} minTreeAmongTreeLe5=${p.minTreeAmongTreeLe5}`);
  const outPath = path.join(__dirname, 'check_r3_results.json');
  fs.writeFileSync(outPath, JSON.stringify(results, null, 2));
  console.log('wrote ' + outPath);
}

if (require.main === module) main();
module.exports = { makeGraph, addEdge, isConnected, radius, diameter, minDegree, largestInducedTree, hasInducedTreeSize, hasInducedP6, hasInducedK14, isTwoBranch, isTwoBranchVertex, analyze, isTarget, edgeList };
