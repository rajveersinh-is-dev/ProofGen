'use strict';
/*
 * targeted_conj84.js
 *
 * Targeted search for a counterexample to WOWII Conjecture 84 in the
 * delta(G)=1 case, i.e. a finite simple CONNECTED graph G with
 *
 *     minimum degree  delta(G) = 1
 *     tree(G) < 2 * rad(G)
 *
 * where tree(G) = size of a largest INDUCED subtree (induced subgraph that is
 * a tree; Mathlib `IsTree` = connected + acyclic), and rad(G) = radius
 * (minimum over v of eccentricity, graph-metric distance).
 *
 * (Conjecture itself: tree(G) >= 2*rad(G)/delta(G); here delta=1.)
 *
 * Known reduction used by this search (stated in the task and verified below
 * against a brute-force checker): a diametral shortest path is chordless,
 * hence induced, so tree(G) >= diam(G) + 1. Therefore if
 * diam(G) >= 2*rad(G) - 1 the inequality tree(G) >= 2*rad(G) holds
 * AUTOMATICALLY. Any counterexample MUST satisfy
 *
 *     delta(G) = 1,  rad(G) >= 3,  diam(G) <= 2*rad(G) - 2.
 *
 * (rad >= 3 is claimed in the task; we verify separately that rad=1,2 with
 * delta=1 always holds.  We run both a filtered hard-region search AND an
 * unfiltered delta=1 search to be safe.)
 *
 * Search scope requested: n = 7..16 vertices, delta=1, rad>=3,
 * diam <= 2*rad-2, including
 *   - clique blowups + a leaf
 *   - Petersen + a leaf
 *   - hypercube + a leaf
 *   - circulant + a leaf
 * plus simulated annealing minimising  tree(G) - 2*rad(G)
 * with penalty when rad < 3 or delta != 1.
 *
 * No external dependencies.  Deterministic (seeded RNG).
 *
 * IMPORTANT HONESTY NOTE: finding no counterexample here is NOT a proof.
 * The exact invariant tree(G) is NP-hard in general; we compute it exactly
 * (branch & bound, cycle-pruned) but only for n <= 16.  We cross-check the
 * optimised checker against brute force and the BFS metric against known
 * graphs at startup.
 */

// ----------------------------------------------------------------------------
// bit helpers (n <= 16 fits in a 32-bit int bitmask)
// ----------------------------------------------------------------------------
function popcount(x) { let c = 0; while (x) { x &= x - 1; c++; } return c; }

const BIT_INDEX = new Map();
function bitIndex(l) {
  // l is a single set bit
  let i = BIT_INDEX.get(l);
  if (i === undefined) { i = Math.log2(l); BIT_INDEX.set(l, i); }
  return i;
}

// ----------------------------------------------------------------------------
// seeded RNG (mulberry32) for reproducibility
// ----------------------------------------------------------------------------
function mulberry32(seed) {
  let a = seed >>> 0;
  return function () {
    a |= 0; a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// ----------------------------------------------------------------------------
// graph: { n, adj: number[] }  adj[v] = bitmask of neighbours
// ----------------------------------------------------------------------------
function emptyGraph(n) { return { n, adj: new Array(n).fill(0) }; }
function addEdge(g, u, v) { g.adj[u] |= (1 << v); g.adj[v] |= (1 << u); }
function removeEdge(g, u, v) { g.adj[u] &= ~(1 << v); g.adj[v] &= ~(1 << u); }
function hasEdge(g, u, v) { return (g.adj[u] & (1 << v)) !== 0; }
function cloneGraph(g) { return { n: g.n, adj: g.adj.slice() }; }

function degree(g, v) { return popcount(g.adj[v]); }
function minDegree(g) { let m = Infinity; for (let v = 0; v < g.n; v++) m = Math.min(m, degree(g, v)); return m; }

function bfsDistances(adj, n, s) {
  const INF = 1e9;
  const d = new Array(n).fill(INF);
  d[s] = 0;
  const q = [s];
  for (let qi = 0; qi < q.length; qi++) {
    const v = q[qi];
    let a = adj[v];
    while (a) { const l = a & -a; a -= l; const w = bitIndex(l); if (d[w] === INF) { d[w] = d[v] + 1; q.push(w); } }
  }
  return d;
}

function allPairsDist(g) {
  const D = [];
  for (let v = 0; v < g.n; v++) D.push(bfsDistances(g.adj, g.n, v));
  return D;
}

function isConnected(g) {
  if (g.n === 0) return false;
  const d = bfsDistances(g.adj, g.n, 0);
  for (let v = 0; v < g.n; v++) if (d[v] >= 1e9) return false;
  return true;
}

// eccentricity, radius, diameter (graph must be connected; radius/diam Infinity otherwise)
function metricInfo(g) {
  const D = allPairsDist(g);
  let rad = Infinity, diam = 0;
  const ecc = new Array(g.n).fill(0);
  for (let v = 0; v < g.n; v++) {
    let e = 0;
    for (let w = 0; w < g.n; w++) { if (w !== v) e = Math.max(e, D[v][w]); }
    ecc[v] = e;
    rad = Math.min(rad, e);
    diam = Math.max(diam, e);
  }
  return { ecc, rad, diam, D };
}

// ----------------------------------------------------------------------------
// induced-tree test:  k==1 OR (induced edges == k-1 AND connected within S)
// ----------------------------------------------------------------------------
function inducesTree(adj, n, mask) {
  const k = popcount(mask);
  if (k === 0) return false;
  if (k === 1) return true;
  // count induced edges
  let e = 0;
  let m = mask;
  const verts = [];
  while (m) { const l = m & -m; m -= l; const v = bitIndex(l); verts.push(v); e += popcount(adj[v] & mask); }
  e >>= 1;
  if (e !== k - 1) return false;
  // connectivity within mask
  const start = verts[0];
  let seen = (1 << start);
  const stack = [start];
  while (stack.length) {
    const v = stack.pop();
    let a = adj[v] & mask & ~seen;
    while (a) { const l = a & -a; a -= l; const w = bitIndex(l); seen |= (1 << w); stack.push(w); }
  }
  return popcount(seen) === k;
}

// brute-force reference (for self-checking)
function maxInducedTreeBrute(adj, n) {
  const full = (1 << n) - 1;
  let best = 1;
  for (let mask = 1; mask <= full; mask++) {
    const k = popcount(mask);
    if (k > best && inducesTree(adj, n, mask)) best = k;
  }
  return best;
}

// optimised exact maximum induced tree: branch & bound + cycle pruning.
// Partial set `chosen` must always induce an acyclic graph (a cycle among
// already-chosen vertices can never be removed by adding more vertices).
function maxInducedTree(g) {
  const adj = g.adj, n = g.n;
  let bestSize = 1, bestMask = 1; // single vertex always a tree
  function rec(i, chosenMask, chosenCount, inducedEdges) {
    // bound: can we still beat bestSize?
    if (chosenCount + (n - i) <= bestSize) return;
    if (i === n) {
      if (chosenCount > bestSize && inducesTree(adj, n, chosenMask)) { bestSize = chosenCount; bestMask = chosenMask; }
      return;
    }
    const bit = 1 << i;
    // include i iff it does not create a cycle among chosen
    const addEdges = popcount(adj[i] & chosenMask);
    if (inducedEdges + addEdges <= chosenCount) { // after add: edges <= newCount-1
      rec(i + 1, chosenMask | bit, chosenCount + 1, inducedEdges + addEdges);
    }
    // exclude i
    rec(i + 1, chosenMask, chosenCount, inducedEdges);
  }
  rec(0, 0, 0, 0);
  return { size: bestSize, mask: bestMask };
}

// can `mask` (induced tree) be extended by a LEAF (degree-1 vertex) without chords?
// adding a degree-1 vertex whose unique neighbour is in `mask`, if not already in `mask`.
function canExtendWithLeaf(g, mask) {
  const n = g.n;
  for (let u = 0; u < n; u++) {
    if (mask & (1 << u)) continue;
    if (popcount(g.adj[u]) !== 1) continue; // leaf
    const w = bitIndex(g.adj[u]);
    if (mask & (1 << w)) return true;
  }
  return false;
}

// ----------------------------------------------------------------------------
// graph constructions
// ----------------------------------------------------------------------------
function completeGraph(k) { const g = emptyGraph(k); for (let u = 0; u < k; u++) for (let v = u + 1; v < k; v++) addEdge(g, u, v); return g; }
function cycleGraph(k) { const g = emptyGraph(k); if (k < 3) return g; for (let v = 0; v < k; v++) addEdge(g, v, (v + 1) % k); return g; }
function pathGraph(k) { const g = emptyGraph(k); for (let v = 0; v + 1 < k; v++) addEdge(g, v, v + 1); return g; }
function starGraph(k) { const g = emptyGraph(k); for (let v = 1; v < k; v++) addEdge(g, 0, v); return g; }
function completeBipartite(a, b) { const g = emptyGraph(a + b); for (let u = 0; u < a; u++) for (let v = 0; v < b; v++) addEdge(g, u, a + v); return g; }

function petersenGraph() {
  const g = emptyGraph(10);
  for (let i = 0; i < 5; i++) {
    addEdge(g, i, (i + 1) % 5);          // outer 5-cycle
    addEdge(g, 5 + i, 5 + ((i + 2) % 5)); // inner pentagram
    addEdge(g, i, 5 + i);                 // spokes
  }
  return g;
}

function hypercubeGraph(d) {
  const n = 1 << d; const g = emptyGraph(n);
  for (let v = 0; v < n; v++) for (let k = 0; k < d; k++) { const w = v ^ (1 << k); if (v < w) addEdge(g, v, w); }
  return g;
}

function circulantGraph(m, offsets) {
  const g = emptyGraph(m);
  for (let v = 0; v < m; v++) for (const s of offsets) { const w = ((v + s) % m + m) % m; if (v !== w) addEdge(g, v, w); }
  return g;
}

// lexicographic clique blow-up: replace each vertex of base H by a clique of size sizes[i]
function cliqueBlowup(H, sizes) {
  const blocks = []; let total = 0;
  for (let i = 0; i < H.n; i++) { blocks.push({ start: total, size: sizes[i] }); total += sizes[i]; }
  const g = emptyGraph(total);
  // within-clique edges
  for (const b of blocks) for (let u = b.start; u < b.start + b.size; u++) for (let v = u + 1; v < b.start + b.size; v++) addEdge(g, u, v);
  // between-clique edges where base has edge
  for (let i = 0; i < H.n; i++) for (let j = i + 1; j < H.n; j++) {
    if (!hasEdge(H, i, j)) continue;
    const Bi = blocks[i], Bj = blocks[j];
    for (let u = Bi.start; u < Bi.start + Bi.size; u++) for (let v = Bj.start; v < Bj.start + Bj.size; v++) addEdge(g, u, v);
  }
  return g;
}

function addLeaf(g, attach) { const g2 = emptyGraph(g.n + 1); for (let v = 0; v < g.n; v++) g2.adj[v] = g.adj[v]; addEdge(g2, g.n, attach); return g2; }

// ----------------------------------------------------------------------------
// evaluation
// ----------------------------------------------------------------------------
const PENALTY = 1000;

function evaluate(g) {
  const connected = isConnected(g);
  const delta = minDegree(g);
  if (!connected) return { connected: false, delta, rad: Infinity, diam: Infinity, tree: 0, margin: -Infinity, energy: 1e9, inHard: false };
  const { rad, diam } = metricInfo(g);
  const { size: tree, mask } = maxInducedTree(g);
  const margin = tree - 2 * rad;
  const inHard = (delta === 1 && rad >= 3 && diam <= 2 * rad - 2);
  const inScope = (delta === 1 && rad >= 3); // conjecture scope (no diam filter)
  let energy = margin;
  energy += (delta === 1 ? 0 : PENALTY);
  energy += (rad >= 3 ? 0 : PENALTY);
  return { connected: true, delta, rad, diam, tree, mask, margin, energy, inHard, inScope };
}

// ----------------------------------------------------------------------------
// named targeted constructions for n in [7,16]
// ----------------------------------------------------------------------------
function* targetedConstructions(n) {
  // --- clique blowups + leaf : total base*size = n-1, then add a leaf ---
  const baseTarget = n - 1;
  const bases = [];
  for (let k = 1; k <= baseTarget; k++) bases.push({ name: `K${k}`, g: completeGraph(k) });
  for (let k = 3; k <= baseTarget; k++) bases.push({ name: `C${k}`, g: cycleGraph(k) });
  for (let k = 2; k <= baseTarget; k++) bases.push({ name: `P${k}`, g: pathGraph(k) });
  for (let k = 2; k <= baseTarget; k++) bases.push({ name: `star${k}`, g: starGraph(k) });
  for (let a = 1; a <= baseTarget; a++) for (let b = 1; b <= baseTarget; b++) if (a + b <= baseTarget) bases.push({ name: `K${a},${b}`, g: completeBipartite(a, b) });
  bases.push({ name: 'Petersen', g: petersenGraph() });
  for (let d = 1; d <= 4; d++) bases.push({ name: `Q${d}`, g: hypercubeGraph(d) });

  const seen = new Set();
  for (const { name, g: H } of bases) {
    const m = H.n;
    if (m < 1 || baseTarget % m !== 0) continue;
    const s = baseTarget / m;
    if (s < 1) continue;
    const sizes = new Array(m).fill(s);
    const blow = cliqueBlowup(H, sizes);
    if (blow.n + 1 !== n) continue;
    // attach leaf to vertex 0 of first block (and variant: last vertex)
    for (const attach of new Set([0, blow.n - 1])) {
      const g = addLeaf(blow, attach);
      const key = canonicalKey(g);
      if (seen.has(key)) continue; seen.add(key);
      yield { name: `cliqueBlowup(${name},s=${s})+leaf@${attach}`, g };
    }
  }

  // single-vertex blow-up + leaf (replace one vertex by a clique of size s)
  for (const { name, g: H } of bases) {
    for (let s = 2; s <= baseTarget - (H.n - 1); s++) {
      const total = H.n - 1 + s; // = n-1 target
      if (total !== baseTarget) continue;
      const sizes = new Array(H.n).fill(1); sizes[0] = s;
      const blow = cliqueBlowup(H, sizes);
      const g = addLeaf(blow, 0);
      const key = canonicalKey(g);
      if (seen.has(key)) continue; seen.add(key);
      yield { name: `singleBlowup(${name},s=${s})+leaf`, g };
    }
  }

  // --- Petersen + leaf ---
  if (n === 11) {
    const P = petersenGraph();
    for (let attach = 0; attach < 10; attach++) { yield { name: `Petersen+leaf@${attach}`, g: addLeaf(P, attach) }; }
  }

  // --- hypercube + leaf ---
  for (let d = 1; d <= 5; d++) {
    const Q = hypercubeGraph(d);
    if (Q.n + 1 !== n) continue;
    for (const attach of new Set([0, Q.n - 1])) { yield { name: `Q${d}+leaf@${attach}`, g: addLeaf(Q, attach) }; }
  }

  // --- circulant + leaf : circulant on n-1 vertices, then add leaf ---
  const m = n - 1;
  if (m >= 3) {
    const offsetSets = [[1], [1, 2], [1, 2, 3], [1, 3], [2], [1, 2, 3, 4], [1, 2, 4], [1, 4]];
    // also all single-offset circulants C_m(s)
    for (let s = 1; s <= Math.floor((m - 1) / 2); s++) offsetSets.push([s]);
    const seenC = new Set();
    for (const offs of offsetSets) {
      const cleaned = [...new Set(offs.filter(s => s >= 1 && s <= m - 1))];
      if (cleaned.length === 0) continue;
      const key = cleaned.join(',');
      if (seenC.has(key)) continue; seenC.add(key);
      const C = circulantGraph(m, cleaned);
      for (const attach of new Set([0, m - 1])) { yield { name: `circulant(m=${m},[${key}])+leaf@${attach}`, g: addLeaf(C, attach) }; }
    }
  }
}

// cheap canonical key (not isomorphism-invariant; just dedups identical adjacency)
function canonicalKey(g) { return g.n + ':' + g.adj.join(','); }

// ----------------------------------------------------------------------------
// simulated annealing
// ----------------------------------------------------------------------------
function randomConnectedGraph(n, p, rng) {
  const g = emptyGraph(n);
  // random spanning tree to guarantee connected
  for (let v = 1; v < n; v++) { const u = Math.floor(rng() * v); addEdge(g, u, v); }
  // sprinkle extra edges
  for (let u = 0; u < n; u++) for (let v = u + 1; v < n; v++) { if (!hasEdge(g, u, v) && rng() < p) addEdge(g, u, v); }
  return g;
}

function anneal(n, iters, seed, opts = {}) {
  const rng = mulberry32(seed);
  const T0 = opts.T0 ?? 4.0, Tend = opts.Tend ?? 0.02;
  const penalty = opts.penalty ?? PENALTY;
  let g = randomConnectedGraph(n, opts.p ?? 0.35, rng);
  let cur = evaluate(g);
  let bestFilteredMargin = Infinity, bestFilteredGraph = null, bestFilteredInfo = null;
  let bestScopeMargin = Infinity, bestScopeGraph = null, bestScopeInfo = null;
  let counterexample = null;

  const energyOf = (ev) => {
    if (!ev.connected) return 1e9;
    let e = ev.margin;
    e += (ev.delta === 1 ? 0 : penalty);
    e += (ev.rad >= 3 ? 0 : penalty);
    if (opts.diamPenalty) e += (ev.diam <= 2 * ev.rad - 2 ? 0 : penalty); // optional, NOT part of base spec
    return e;
  };
  cur.energy = energyOf(cur);

  function consider(ev, g) {
    if (!ev.connected) return;
    if (ev.inScope && ev.margin < bestScopeMargin) { bestScopeMargin = ev.margin; bestScopeGraph = cloneGraph(g); bestScopeInfo = { ...ev }; }
    if (ev.inHard && ev.margin < bestFilteredMargin) { bestFilteredMargin = ev.margin; bestFilteredGraph = cloneGraph(g); bestFilteredInfo = { ...ev }; }
    if ((ev.inHard || ev.inScope) && ev.margin < 0 && !counterexample) { counterexample = { info: { ...ev }, graph: cloneGraph(g) }; }
  }
  consider(cur, g);

  for (let it = 0; it < iters; it++) {
    const T = T0 * Math.pow(Tend / T0, it / Math.max(1, iters - 1));
    const u = Math.floor(rng() * n);
    let v = Math.floor(rng() * n);
    if (u === v) continue;
    const was = hasEdge(g, u, v);
    if (was) removeEdge(g, u, v); else addEdge(g, u, v);
    if (!isConnected(g)) { if (was) addEdge(g, u, v); else removeEdge(g, u, v); continue; } // revert
    const next = evaluate(g);
    next.energy = energyOf(next);
    const dE = next.energy - cur.energy;
    if (dE <= 0 || rng() < Math.exp(-dE / T)) {
      cur = next;
      consider(cur, g);
    } else {
      if (was) addEdge(g, u, v); else removeEdge(g, u, v); // revert
    }
  }
  return { n, seed, iters, bestFilteredMargin, bestFilteredGraph, bestFilteredInfo, bestScopeMargin, bestScopeGraph, bestScopeInfo, counterexample };
}

// ----------------------------------------------------------------------------
// proof-sketch instrumentation (honest evidence, not a proof)
// ----------------------------------------------------------------------------
// ---- proof-sketch instrumentation ----
// enumerate shortest paths from c to v (length == dist[c][v]), each as array incl c and v; cap count
function shortestPathsFrom(adj, n, D, c, v, cap) {
  const paths = [];
  const target = D[c][v];
  function dfs(x, pathMask, path) {
    if (paths.length >= cap) return;
    if (path.length - 1 === target) { if (x === v) paths.push(path.slice()); return; }
    // extend to neighbours whose dist-to-c is exactly next level
    let a = adj[x];
    const need = path.length; // current distance == path.length-1; next must be `need`
    while (a) { const l = a & -a; a -= l; const w = bitIndex(l); if (D[c][w] === need && !(pathMask & (1 << w))) { dfs(w, pathMask | (1 << w), path.concat([w])); } }
  }
  dfs(c, 1 << c, [c]);
  return paths;
}

// Is there a center c with two internally-disjoint shortest r-paths whose union is an induced tree of size >= 2r?
function twoDisjointBranchesCheck(g, rad, D, centers) {
  const n = g.n, adj = g.adj;
  let hasTwoDisjoint = false, unionTreeAchieves2r = false, maxUnionTree = 0;
  const targetsAll = (c) => { const t = []; for (let v = 0; v < n; v++) if (v !== c && D[c][v] === rad) t.push(v); return t; };
  for (const c of centers) {
    const targets = targetsAll(c);
    // gather shortest paths from c to any target
    let paths = [];
    for (const v of targets) { paths = paths.concat(shortestPathsFrom(adj, n, D, c, v, 2000)); if (paths.length > 4000) break; }
    // pairwise check
    for (let i = 0; i < paths.length; i++) {
      for (let j = i + 1; j < paths.length; j++) {
        const p1 = paths[i], p2 = paths[j];
        // internally disjoint (share only c)?  endpoints MAY coincide.
        const inner1 = p1.slice(1, -1), inner2 = new Set(p2.slice(1, -1));
        let disjoint = true;
        for (const x of inner1) if (inner2.has(x)) { disjoint = false; break; }
        if (!disjoint) continue;
        hasTwoDisjoint = true;
        // union mask
        let mask = 0; for (const x of p1) mask |= (1 << x); for (const x of p2) mask |= (1 << x);
        const size = popcount(mask);
        if (inducesTree(adj, n, mask)) {
          maxUnionTree = Math.max(maxUnionTree, size);
          if (size >= 2 * rad) unionTreeAchieves2r = true;
        }
      }
    }
  }
  return { hasTwoDisjoint, unionTreeAchieves2r, maxUnionTree };
}

function hardRegionStats(graphs) {
  // graphs: array of evaluated {g, ev}
  const stats = {
    count: 0, marginHist: {}, diamEq2rMinus2: 0, diamLess: 0,
    minMargin: Infinity,
    // proof-sketch evidence
    twoDisjointRBranches: 0, unionTreeAchieves2r: 0, maxUnionTreeAtLeast2r: 0,
    // diam == 2r-2 subset: diametral induced path (2r-1) + extra leaf reaching 2r?
    diamCase: 0, diamCasePlusLeafAchieves2r: 0,
  };
  for (const { g, ev } of graphs) {
    stats.count++;
    stats.marginHist[ev.margin] = (stats.marginHist[ev.margin] || 0) + 1;
    stats.minMargin = Math.min(stats.minMargin, ev.margin);
    const r = ev.rad, diam = ev.diam, n = g.n;
    if (diam === 2 * r - 2) stats.diamEq2rMinus2++; else stats.diamLess++;

    const { D } = metricInfo(g);
    const centers = []; for (let v = 0; v < n; v++) if (ev.ecc ? ev.ecc[v] === r : D[v].reduce((m, x) => Math.max(m, x), 0) === r) centers.push(v);
    // recompute centers cleanly
    centers.length = 0; for (let v = 0; v < n; v++) { let e = 0; for (let w = 0; w < n; w++) if (w !== v) e = Math.max(e, D[v][w]); if (e === r) centers.push(v); }

    const chk = twoDisjointBranchesCheck(g, r, D, centers);
    if (chk.hasTwoDisjoint) stats.twoDisjointRBranches++;
    if (chk.unionTreeAchieves2r) stats.unionTreeAchieves2r++;
    if (chk.maxUnionTree >= 2 * r) stats.maxUnionTreeAtLeast2r++;

    if (diam === 2 * r - 2) {
      stats.diamCase++;
      // diametral pair a,b: find induced diametral path; check leaf extension to 2r
      let ok = false;
      // find a diametral pair
      outer:
      for (let a = 0; a < n && !ok; a++) for (let b = 0; b < n; b++) {
        if (D[a][b] !== diam) continue;
        // shortest path a->b induced; reconstruct greedily
        // BFS parent from a
        const parent = new Array(n).fill(-1); const q = [a]; parent[a] = a;
        for (let qi = 0; qi < q.length; qi++) { const x = q[qi]; let adjx = g.adj[x]; while (adjx) { const l = adjx & -adjx; adjx -= l; const w = bitIndex(l); if (parent[w] === -1) { parent[w] = x; q.push(w); } } }
        // reconstruct path a..b
        const path = []; let cur = b; while (cur !== a) { path.push(cur); cur = parent[cur]; } path.push(a); path.reverse();
        let pmask = 0; for (const x of path) pmask |= (1 << x);
        // path size should be diam+1 = 2r-1; check induced
        if (!inducesTree(g.adj, n, pmask)) continue;
        // can we add a leaf u not on path whose neighbour is on path -> 2r?
        for (let u = 0; u < n; u++) {
          if (pmask & (1 << u)) continue;
          if (popcount(g.adj[u]) !== 1) continue;
          const w = bitIndex(g.adj[u]);
          if (pmask & (1 << w)) { ok = true; break outer; }
        }
        // or path itself already has size >=2r (shouldn't in this subcase)
        if (popcount(pmask) >= 2 * r) { ok = true; break outer; }
      }
      if (ok) stats.diamCasePlusLeafAchieves2r++;
    }
  }
  return stats;
}

// ----------------------------------------------------------------------------
// self-tests (honesty: verify checkers against knowns)
// ----------------------------------------------------------------------------
function selfTest() {
  const out = [];
  const rng = mulberry32(12345);

  // 1) optimised maxInducedTree == brute force on random graphs n<=9
  let trials = 200, ok = true;
  for (let t = 0; t < trials; t++) {
    const n = 1 + Math.floor(rng() * 9);
    const g = emptyGraph(n);
    for (let u = 0; u < n; u++) for (let v = u + 1; v < n; v++) if (rng() < 0.5) addEdge(g, u, v);
    const a = maxInducedTree(g).size, b = maxInducedTreeBrute(g.adj, g.n);
    if (a !== b) { ok = false; out.push(`  MISMATCH n=${n} opt=${a} brute=${b} adj=${g.adj.join(',')}`); break; }
  }
  out.push(`[selftest] maxInducedTree vs brute force on ${trials} random graphs (n<=9): ${ok ? 'OK' : 'FAILED'}`);

  // 2) known metrics
  const checks = [
    ['Petersen', petersenGraph(), { rad: 2, diam: 2 }],
    ['Q3', hypercubeGraph(3), { rad: 3, diam: 3 }],
    ['Q4', hypercubeGraph(4), { rad: 4, diam: 4 }],
    ['C5', cycleGraph(5), { rad: 2, diam: 2 }],
    ['C6', cycleGraph(6), { rad: 3, diam: 3 }],
    ['C7', cycleGraph(7), { rad: 3, diam: 3 }],
    ['K5', completeGraph(5), { rad: 1, diam: 1 }],
    ['P6', pathGraph(6), { rad: 3, diam: 5 }],
    ['star5', starGraph(5), { rad: 1, diam: 2 }],
    ['K3,3', completeBipartite(3, 3), { rad: 2, diam: 2 }],
  ];
  for (const [name, g, want] of checks) {
    const { rad, diam } = metricInfo(g);
    const good = rad === want.rad && diam === want.diam && isConnected(g);
    out.push(`[selftest] metric ${name}: rad=${rad} diam=${diam} connected=${isConnected(g)} want rad=${want.rad} diam=${want.diam} ${good ? 'OK' : 'FAILED'}`);
  }

  // 3) tree(G) knowns: induced tree of full graph K_n is 1 vertex +... K_n induced tree max size 2 (any edge); P_n tree=n; C_n tree=n-1
  out.push(`[selftest] tree(K5)=${maxInducedTree(completeGraph(5)).size} (want 2)`);
  out.push(`[selftest] tree(P6)=${maxInducedTree(pathGraph(6)).size} (want 6)`);
  out.push(`[selftest] tree(C6)=${maxInducedTree(cycleGraph(6)).size} (want 5)`);
  {
    const pet = petersenGraph(), q3 = hypercubeGraph(3);
    const tPetOpt = maxInducedTree(pet).size, tPetBrute = maxInducedTreeBrute(pet.adj, pet.n);
    const tQ3Opt = maxInducedTree(q3).size, tQ3Brute = maxInducedTreeBrute(q3.adj, q3.n);
    out.push(`[selftest] tree(Petersen) opt=${tPetOpt} brute=${tPetBrute} ${tPetOpt === tPetBrute ? 'OK' : 'FAILED'}`);
    out.push(`[selftest] tree(Q3) opt=${tQ3Opt} brute=${tQ3Brute} ${tQ3Opt === tQ3Brute ? 'OK' : 'FAILED'}`);
  }

  // 4) automatic-case sanity: diam>=2r-1 => margin>=0 over random connected graphs
  let autoOK = true, autoN = 0;
  for (let t = 0; t < 300; t++) {
    const n = 2 + Math.floor(rng() * 12);
    const g = randomConnectedGraph(n, 0.3, rng);
    const ev = evaluate(g);
    if (ev.diam >= 2 * ev.rad - 1) { autoN++; if (ev.margin < 0) { autoOK = false; break; } }
  }
  out.push(`[selftest] automatic case diam>=2r-1 => tree>=2r on ${autoN} sampled graphs: ${autoOK ? 'OK' : 'FAILED'}`);

  // 5) rad=1,2 with delta=1 always holds (sampled); P4 note for rad=1,2
  let smallRadOK = true, smallN = 0;
  for (let t = 0; t < 300; t++) {
    const n = 2 + Math.floor(rng() * 12);
    const g = randomConnectedGraph(n, 0.3, rng);
    const ev = evaluate(g);
    if (ev.delta === 1 && ev.rad <= 2) { smallN++; if (ev.margin < 0) { smallRadOK = false; break; } }
  }
  out.push(`[selftest] delta=1 & rad<=2 => tree>=2r on ${smallN} sampled graphs: ${smallRadOK ? 'OK' : 'FAILED'}`);

  return out.join('\n');
}

// ----------------------------------------------------------------------------
// main
// ----------------------------------------------------------------------------
function main() {
  const N_MIN = 7, N_MAX = 16;
  const ANNEAL_ITERS = Number(process.env.ANNEAL_ITERS || 4000);
  const ANNEAL_RESTARTS = Number(process.env.ANNEAL_RESTARTS || 6);
  const RANDOM_SAMPLES = Number(process.env.RANDOM_SAMPLES || 4000);

  console.log('=== targeted_conj84.js : WOWII Conjecture 84, delta=1 case ===');
  console.log('Conjecture: connected simple G, delta(G)=1  =>  tree(G) >= 2*rad(G)');
  console.log('tree(G) = max #vertices of an induced subtree; rad = min eccentricity.');
  console.log(`Scope n=${N_MIN}..${N_MAX}; hard region: delta=1, rad>=3, diam<=2*rad-2.\n`);

  console.log('--- self-tests ---');
  console.log(selfTest());
  console.log('');

  // ---------- aggregate stats ----------
  let totalConsidered = 0, totalScope = 0, totalHard = 0;
  let globalMinMargin = Infinity, globalMinInfo = null, globalMinGraph = null;
  let globalMinHardMargin = Infinity, globalMinHardInfo = null, globalMinHardGraph = null;
  let counterexamples = [];
  const hardGraphsForStats = [];

  function record(g, ev, tag) {
    totalConsidered++;
    if (!ev.connected) return;
    if (ev.inScope) {
      totalScope++;
      if (ev.margin < globalMinMargin) { globalMinMargin = ev.margin; globalMinInfo = { ...ev, tag, n: g.n }; globalMinGraph = cloneGraph(g); }
      if (ev.margin < 0) counterexamples.push({ tag, n: g.n, info: { ...ev }, adj: g.adj.slice() });
    }
    if (ev.inHard) {
      totalHard++;
      if (ev.margin < globalMinHardMargin) { globalMinHardMargin = ev.margin; globalMinHardInfo = { ...ev, tag, n: g.n }; globalMinHardGraph = cloneGraph(g); }
      hardGraphsForStats.push({ g: cloneGraph(g), ev: { ...ev } });
    }
  }

  // ---------- (A) targeted constructions ----------
  console.log('--- (A) targeted constructions (clique blowups+leaf, Petersen+leaf, hypercube+leaf, circulant+leaf) ---');
  let conCount = 0, conHard = 0, conScope = 0;
  const conExamples = [];
  for (let n = N_MIN; n <= N_MAX; n++) {
    for (const { name, g } of targetedConstructions(n)) {
      const ev = evaluate(g);
      conCount++;
      record(g, ev, `construction:${name}`);
      if (ev.inScope) conScope++;
      if (ev.inHard) { conHard++; if (conExamples.length < 25) conExamples.push({ name, n, rad: ev.rad, diam: ev.diam, tree: ev.tree, margin: ev.margin }); }
    }
  }
  console.log(`constructions generated: ${conCount}; in scope (delta=1,rad>=3): ${conScope}; in hard region: ${conHard}`);
  console.log('hard-region examples (name,n,rad,diam,tree,margin):');
  for (const e of conExamples) console.log(`  ${e.name} n=${e.n} rad=${e.rad} diam=${e.diam} tree=${e.tree} margin=${e.margin}`);
  console.log('');

  // ---------- (B) random baseline ----------
  console.log(`--- (B) random connected baseline (${RANDOM_SAMPLES} per n, p in {0.15,0.3,0.5,0.7}) ---`);
  {
    const rng = mulberry32(987654321);
    const ps = [0.15, 0.3, 0.5, 0.7];
    let rndScope = 0, rndHard = 0, rndMin = Infinity, rndMinInfo = null;
    for (let n = N_MIN; n <= N_MAX; n++) {
      for (let s = 0; s < RANDOM_SAMPLES; s++) {
        const p = ps[s % ps.length];
        const g = randomConnectedGraph(n, p, rng);
        const ev = evaluate(g);
        record(g, ev, `random:p=${p}`);
        if (ev.inScope) { rndScope++; if (ev.margin < rndMin) { rndMin = ev.margin; rndMinInfo = { n, p, rad: ev.rad, diam: ev.diam, tree: ev.tree, margin: ev.margin }; } }
        if (ev.inHard) rndHard++;
      }
    }
    console.log(`random in scope: ${rndScope}; in hard region: ${rndHard}; min margin (scope)=${rndMin === Infinity ? 'n/a' : rndMin}`);
    if (rndMinInfo) console.log('  argmin:', JSON.stringify(rndMinInfo));
  }
  console.log('');

  // ---------- (C) simulated annealing ----------
  console.log(`--- (C) simulated annealing (minimise tree-2rad + penalty[delta!=1] + penalty[rad<3]; ${ANNEAL_ITERS} iters x ${ANNEAL_RESTARTS} restarts per n) ---`);
  let annealGlobal = { margin: Infinity };
  for (let n = N_MIN; n <= N_MAX; n++) {
    let bestN = Infinity, bestNInfo = null;
    for (let r = 0; r < ANNEAL_RESTARTS; r++) {
      const res = anneal(n, ANNEAL_ITERS, 0xC0FFEE + 1000 * n + r, {});
      // feed annealing-found graphs into global stats
      if (res.bestFilteredGraph) { const ev = evaluate(res.bestFilteredGraph); record(res.bestFilteredGraph, ev, `anneal-hard:n=${n}`); }
      if (res.bestScopeGraph) { const ev = evaluate(res.bestScopeGraph); record(res.bestScopeGraph, ev, `anneal-scope:n=${n}`); }
      if (res.counterexample) counterexamples.push({ tag: `anneal:n=${n}`, n, info: res.counterexample.info, adj: res.counterexample.graph.adj.slice() });
      const m = res.bestFilteredMargin;
      if (m < bestN) { bestN = m; bestNInfo = res.bestFilteredInfo; }
    }
    console.log(`  n=${n}: best hard-region margin=${bestN === Infinity ? 'n/a' : bestN} ` +
      (bestNInfo ? `(rad=${bestNInfo.rad} diam=${bestNInfo.diam} tree=${bestNInfo.tree})` : ''));
    if (bestN < annealGlobal.margin) annealGlobal = { n, margin: bestN, info: bestNInfo };
  }
  console.log(`annealing global best hard-region margin=${annealGlobal.margin === Infinity ? 'n/a' : annealGlobal.margin} at n=${annealGlobal.n}`);
  console.log('');

  // ---------- proof-sketch stats on hard region ----------
  console.log('--- proof-sketch instrumentation on collected hard-region graphs ---');
  const ps = hardRegionStats(hardGraphsForStats);
  console.log(`hard-region graphs collected: ${ps.count}`);
  console.log(`margin histogram (tree-2rad): ${JSON.stringify(ps.marginHist)}`);
  console.log(`min margin: ${ps.minMargin === Infinity ? 'n/a' : ps.minMargin}`);
  console.log(`diam == 2*rad-2 : ${ps.diamEq2rMinus2};  diam < 2*rad-2 : ${ps.diamLess}`);
  console.log(`[proof-sketch] exists center + two internally-disjoint geodesic r-branches: ${ps.twoDisjointRBranches} / ${ps.count}`);
  console.log(`[proof-sketch] ...union of those two branches is an induced tree: ${ps.unionTreeAchieves2r} / ${ps.count} (also size>=2r: ${ps.maxUnionTreeAtLeast2r})`);
  console.log(`[proof-sketch] diam==2r-2 case: ${ps.diamCase}; diametral induced path (2r-1) + extra leaf => 2r: ${ps.diamCasePlusLeafAchieves2r} / ${ps.diamCase}`);
  console.log('');

  // ---------- summary ----------
  console.log('=== SUMMARY ===');
  console.log(`total graphs considered: ${totalConsidered}`);
  console.log(`in conjecture scope (delta=1,rad>=3): ${totalScope}`);
  console.log(`in hard region (also diam<=2rad-2): ${totalHard}`);
  console.log(`GLOBAL min margin over scope: ${globalMinMargin === Infinity ? 'n/a' : globalMinMargin}`);
  if (globalMinInfo) console.log('  argmin:', JSON.stringify({ n: globalMinInfo.n, tag: globalMinInfo.tag, rad: globalMinInfo.rad, diam: globalMinInfo.diam, tree: globalMinInfo.tree, delta: globalMinInfo.delta, margin: globalMinInfo.margin }));
  console.log(`GLOBAL min margin over hard region: ${globalMinHardMargin === Infinity ? 'n/a' : globalMinHardMargin}`);
  if (globalMinHardInfo) console.log('  argmin:', JSON.stringify({ n: globalMinHardInfo.n, tag: globalMinHardInfo.tag, rad: globalMinHardInfo.rad, diam: globalMinHardInfo.diam, tree: globalMinHardInfo.tree, delta: globalMinHardInfo.delta, margin: globalMinHardInfo.margin }));
  console.log(`COUNTEREXAMPLES FOUND (margin<0 in scope): ${counterexamples.length}`);
  for (const c of counterexamples.slice(0, 10)) console.log('  ', JSON.stringify(c));

  // machine-readable dump
  const result = {
    scope: { N_MIN, N_MAX, hardRegion: 'delta=1, rad>=3, diam<=2*rad-2' },
    totalConsidered, totalScope, totalHard,
    globalMinMargin, globalMinInfo, globalMinHardMargin, globalMinHardInfo,
    counterexamples: counterexamples.slice(0, 50),
    constructionStats: { conCount, conScope, conHard, conExamples },
    proofSketchStats: ps,
    globalMinGraph: globalMinGraph ? globalMinGraph.adj.slice() : null,
    globalMinHardGraph: globalMinHardGraph ? globalMinHardGraph.adj.slice() : null,
  };
  return result;
}

const result = main();
// emit machine-readable JSON on a marker line for downstream consumption
console.log('\n===JSON===');
console.log(JSON.stringify(result));
