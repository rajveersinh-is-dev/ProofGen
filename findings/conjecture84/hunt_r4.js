'use strict';
/*
 * WOWII Conjecture 84 — counterexample hunt in the remaining open regime
 *   delta(G)=1, rad(G)>=4, diam(G)<=2*rad(G)-2, 9<=n<=28,
 *   especially rad=4, diam in {4,5,6} (a counterexample needs tree(G)<=7).
 *
 * tree(G) = max |S| : G[S] is a tree (connected + acyclic), i.e. the order
 * of a largest induced subtree.  For delta=1 the conjecture is
 * tree(G) >= 2*rad(G); margin = tree(G)-2*rad(G); counterexample iff <0.
 *
 * Exact decision "has an induced tree on >=K vertices?" is done by
 *   (1) randomised greedy growth of connected induced trees (witnesses), then
 *   (2) a complete include/exclude DFS with cycle pruning (acyclicity is
 *       maintained incrementally with a rollback DSU) and a sound
 *       closed-component connectivity prune.
 * The DFS is cross-checked against brute-force combination enumeration in
 * the self-tests.  No external dependencies; deterministic seeded RNG.
 */
const fs = require('fs');
const path = require('path');

// By default nothing is written: pass --write (local findings report) or
// --out <path>.  --self-test runs only the fast non-mutating self-tests.
const ARGS = process.argv.slice(2);
let OUT = null;
let SELF_TEST = false;
for (let i = 0; i < ARGS.length; i++) {
  const a = ARGS[i];
  if (a === '--self-test') SELF_TEST = true;
  else if (a === '--write') OUT = path.join(__dirname, 'tinsel_r4_hunt.md');
  else if (a === '--out') OUT = path.resolve(ARGS[++i] || '');
  else if (a.startsWith('--out=')) OUT = path.resolve(a.slice('--out='.length));
  else if (a === '--help') { console.log('usage: node hunt_r4.js [--write] [--out <path>] [--self-test]'); process.exit(0); }
  else { console.error('unknown argument: ' + a); process.exit(2); }
}
const SEED = 20261205;
const T_START = Date.now();

// ---------------- RNG / utilities ----------------
function mulberry32(a) {
  return function () {
    a |= 0; a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
let rng = mulberry32(SEED);
function randInt(m) { return Math.floor(rng() * m); }
const POP = new Uint8Array(256);
for (let i = 0; i < 256; i++) POP[i] = i & 1 ? POP[i >> 1] + 1 : POP[i >> 1];
function popcnt(x) { return POP[x & 255] + POP[(x >> 8) & 255] + POP[(x >> 16) & 255] + POP[(x >> 24) & 255]; }
function bitsOf(mask) { const out = []; while (mask) { const l = mask & -mask; out.push(31 - Math.clz32(l)); mask ^= l; } return out; }
function hashAdj(adj) { return adj.length + ':' + adj.join(','); }

// ---------------- Graph basics (adjacency as bitmasks, n<=28) ----------------
function emptyAdj(n) { return new Array(n).fill(0); }
function addEdge(adj, u, v) { adj[u] |= (1 << v); adj[v] |= (1 << u); }
function cloneAdj(adj) { return adj.slice(); }
function edgeCount(adj) { let s = 0; for (const m of adj) s += popcnt(m); return s / 2; }
function graphFromPairs(n, fn) {
  const adj = emptyAdj(n);
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) if (fn(i, j)) addEdge(adj, i, j);
  return adj;
}
function addLeafAdj(coreAdj, attach) {
  const adj = cloneAdj(coreAdj); adj.push(0);
  const leaf = adj.length - 1;
  adj[attach] |= (1 << leaf); adj[leaf] |= (1 << attach);
  return adj;
}
function bfsDist(adj, s) {
  const n = adj.length, dist = new Array(n).fill(-1), q = [s];
  dist[s] = 0;
  for (let h = 0; h < q.length; h++) {
    const v = q[h]; let nb = adj[v];
    while (nb) { const l = nb & -nb, w = 31 - Math.clz32(l); nb ^= l; if (dist[w] < 0) { dist[w] = dist[v] + 1; q.push(w); } }
  }
  return dist;
}
function metrics(adj) {
  const n = adj.length, ecc = new Array(n), deg = new Array(n);
  let delta = Infinity, rad = Infinity, diam = 0, center = 0, peripheral = 0;
  for (let i = 0; i < n; i++) { deg[i] = popcnt(adj[i]); if (deg[i] < delta) delta = deg[i]; }
  for (let s = 0; s < n; s++) {
    const d = bfsDist(adj, s); let mx = 0, ok = true;
    for (let t = 0; t < n; t++) { if (d[t] < 0) { ok = false; break; } if (d[t] > mx) mx = d[t]; }
    ecc[s] = ok ? mx : Infinity;
    if (ok) { if (mx < rad) { rad = mx; center = s; } if (mx > diam) { diam = mx; peripheral = s; } }
  }
  const connected = ecc.every(e => e !== Infinity);
  return { n, connected, delta, rad: connected ? rad : null, diam: connected ? diam : null, ecc, deg, m: edgeCount(adj), center, peripheral };
}
function isInducedTreeMask(adj, mask) {
  const verts = bitsOf(mask), sz = verts.length;
  if (sz <= 1) return sz === 1;
  let e2 = 0; for (const v of verts) e2 += popcnt(adj[v] & mask);
  if (e2 !== 2 * (sz - 1)) return false;
  // connectivity flood inside mask
  let seen = (1 << verts[0]); const stack = [verts[0]];
  while (stack.length) {
    const v = stack.pop(); let nb = adj[v] & mask & ~seen;
    while (nb) { const l = nb & -nb, w = 31 - Math.clz32(l); nb ^= l; seen |= (1 << w); stack.push(w); }
  }
  return seen === mask;
}
// Enumerate k-combinations of {0..n-1}; callback(comboArray) may return true to stop.
function eachCombination(n, k, cb) {
  const combo = [];
  let stopped = false;
  (function rec(start) {
    if (stopped) return;
    if (combo.length === k) { if (cb(combo.slice()) === true) stopped = true; return; }
    for (let i = start; i <= n - (k - combo.length); i++) { combo.push(i); rec(i + 1); combo.pop(); if (stopped) return; }
  })(0);
}
function maskOfVerts(verts) { let m = 0; for (const v of verts) m |= (1 << v); return m; }
function bruteMaxTree(adj) {
  const n = adj.length;
  for (let k = n; k >= 1; k--) {
    let found = 0;
    eachCombination(n, k, (c) => { const mk = maskOfVerts(c); if (isInducedTreeMask(adj, mk)) { found = mk; return true; } return false; });
    if (found) return { tree: k, mask: found };
  }
  return { tree: 0, mask: 0 };
}
function bruteHasAtLeast(adj, K) {
  const n = adj.length;
  for (let k = n; k >= K; k--) {
    let found = 0;
    eachCombination(n, k, (c) => { const mk = maskOfVerts(c); if (isInducedTreeMask(adj, mk)) { found = mk; return true; } return false; });
    if (found) return { found: true, size: k, mask: found };
  }
  return { found: false };
}
function bruteCountTreesSize(adj, K) {
  let cnt = 0;
  eachCombination(adj.length, K, (c) => { if (isInducedTreeMask(adj, maskOfVerts(c))) cnt++; return false; });
  return cnt;
}

// ---------------- Greedy heuristic: grow connected induced trees ----------------
function diametralPathMask(adj, met) {
  if (!met.connected) return 0;
  const n = adj.length, s = met.peripheral;
  const dist = new Array(n).fill(-1), parent = new Array(n).fill(-1), q = [s];
  dist[s] = 0;
  for (let h = 0; h < q.length; h++) {
    const v = q[h]; let nb = adj[v];
    while (nb) { const l = nb & -nb, w = 31 - Math.clz32(l); nb ^= l; if (dist[w] < 0) { dist[w] = dist[v] + 1; parent[w] = v; q.push(w); } }
  }
  let t = s; for (let i = 0; i < n; i++) if (dist[i] > dist[t]) t = i;
  let mask = 0, cur = t;
  while (cur !== -1) { mask |= (1 << cur); cur = parent[cur]; }
  return mask;
}
function greedyBest(adj, met, trials, stopAt) {
  const n = adj.length;
  let best = 0, bestMask = 0;
  const consider = (mask) => { const sz = popcnt(mask); if (sz > best) { best = sz; bestMask = mask; } };
  if (met && met.connected) { const pm = diametralPathMask(adj, met); if (isInducedTreeMask(adj, pm)) consider(pm); }
  if (best >= stopAt) return { best, mask: bestMask };
  let starts;
  if (met && met.connected) {
    starts = [...Array(n).keys()].sort((a, b) => (met.ecc[a] - met.ecc[b]) || (met.deg[b] - met.deg[a]));
  } else starts = [...Array(n).keys()];
  for (let trial = 0; trial < trials; trial++) {
    const start = trial < starts.length ? starts[trial] : randInt(n);
    let mask = (1 << start), size = 1;
    consider(mask);
    while (size < n) {
      const cand = [];
      for (let v = 0; v < n; v++) { if (!(mask & (1 << v)) && popcnt(adj[v] & mask) === 1) cand.push(v); }
      if (!cand.length) break;
      const v = cand[randInt(cand.length)];
      mask |= (1 << v); size++; consider(mask);
      if (best >= stopAt) break;
    }
    if (best >= stopAt) break;
  }
  return { best, mask: bestMask };
}

// ---------------- Exact DFS: induced-tree decision /counting ----------------
// Maintains an induced forest incrementally (cycle-free) with rollback DSU.
// Completeness: include/exclude over a fixed vertex order (BFS-from-centre),
// pruned only by (a) size bound, (b) cycle creation, (c) a component that has
// no neighbour among still-undecided vertices (it can then never connect).
function dfsSearchTree(adj, K, opts = {}) {
  const n = adj.length;
  const mode = opts.mode || 'first';           // 'first' | 'count'
  const cap = opts.cap || Infinity;
  const nodeBudget = opts.nodeBudget || 2000000;
  if (K <= 0) return { found: true, witnessMask: 0, count: 0, exhausted: true, nodes: 0 };
  if (K === 1) return { found: true, witnessMask: 1, count: mode === 'count' ? n : 0, exhausted: mode !== 'count', nodes: 0 };
  if (K > n) return { found: false, witnessMask: 0, count: 0, exhausted: true, nodes: 0 };

  let order;
  if (opts.metrics && opts.metrics.connected) {
    const dc = bfsDist(adj, opts.metrics.center);
    order = [...Array(n).keys()].sort((a, b) => (dc[a] - dc[b]) || (popcnt(adj[b]) - popcnt(adj[a])) || (a - b));
  } else {
    order = [...Array(n).keys()].sort((a, b) => (popcnt(adj[b]) - popcnt(adj[a])) || (a - b));
  }
  const suffixMask = new Array(n + 1).fill(0);
  for (let i = n - 1; i >= 0; i--) suffixMask[i] = suffixMask[i + 1] | (1 << order[i]);

  const parent = new Array(n).fill(-1), compSz = new Array(n).fill(0), active = new Uint8Array(n);
  const stChild = [], stParent = [], stSize = [];
  function find(x) { while (parent[x] !== x) x = parent[x]; return x; }
  let chosenMask = 0, chosenSize = 0, compCount = 0;
  const chosenList = [];
  let nodes = 0, aborted = false, capStopped = false, stopped = false;
  let witnessMask = 0, witnessSize = 0, count = 0;

  function dfs(pos) {
    if (stopped || aborted) return;
    nodes++;
    if (nodes > nodeBudget) { aborted = true; return; }
    if (chosenSize === K) {
      if (compCount === 1) {
        if (mode === 'first') { witnessMask = chosenMask; witnessSize = K; stopped = true; }
        else { count++; if (count >= cap) { witnessMask = chosenMask; witnessSize = K; capStopped = true; stopped = true; } }
      }
      return;
    }
    if (pos >= n) return;
    if (chosenSize + (n - pos) < K) return;
    if (compCount > 1) {
      const rem = suffixMask[pos];
      const roots = [], unions = [];
      for (const v of chosenList) {
        const r = find(v); const idx = roots.indexOf(r);
        if (idx < 0) { roots.push(r); unions.push(adj[v]); } else unions[idx] |= adj[v];
      }
      for (const u of unions) if ((u & rem) === 0) return; // closed component: can never connect
    }
    const v = order[pos];
    const neighMask = adj[v] & chosenMask;
    // include branch (only if it creates no cycle)
    let canInclude = true;
    const neighRoots = [];
    let nm = neighMask;
    while (nm) {
      const l = nm & -nm, u = 31 - Math.clz32(l); nm ^= l;
      const r = find(u);
      if (neighRoots.includes(r)) { canInclude = false; break; }
      neighRoots.push(r);
    }
    if (canInclude) {
      const savedComp = compCount, stackMark = stChild.length;
      active[v] = 1; parent[v] = v; compSz[v] = 1; compCount++;
      chosenMask |= (1 << v); chosenSize++; chosenList.push(v);
      let nm2 = neighMask;
      while (nm2) {
        const l = nm2 & -nm2, u = 31 - Math.clz32(l); nm2 ^= l;
        const rv = find(v), ru = find(u);
        if (rv !== ru) {
          // union by size
          let big = rv, small = ru;
          if (compSz[rv] < compSz[ru]) { big = ru; small = rv; }
          stChild.push(small); stParent.push(big); stSize.push(compSz[big]);
          parent[small] = big; compSz[big] += compSz[small]; compCount--;
        }
      }
      dfs(pos + 1);
      while (stChild.length > stackMark) {
        const child = stChild.pop(), par = stParent.pop(), sz = stSize.pop();
        parent[child] = child; compSz[par] = sz;
      }
      chosenList.pop(); chosenMask &= ~(1 << v); chosenSize--;
      active[v] = 0; parent[v] = -1; compSz[v] = 0; compCount = savedComp;
      if (stopped || aborted) return;
    }
    dfs(pos + 1); // exclude branch
  }
  dfs(0);
  const exhausted = !aborted && !capStopped;
  return {
    found: mode === 'first' ? witnessMask !== 0 : count > 0,
    witnessMask, witnessSize, count, exhausted, nodes,
    aborted, capped: capStopped,
  };
}
function hasAtLeastTree(adj, K, opts = {}) {
  const met = opts.metrics || metrics(adj);
  const dh = opts.heuristicTrials || 0;
  let heurBest = 0, heurMask = 0;
  if (dh > 0 || (met && met.connected)) {
    const g = greedyBest(adj, met, dh, opts.stopAt || K);
    heurBest = g.best; heurMask = g.mask;
    if (heurBest >= K) return { found: true, exhausted: false, witnessMask: heurMask, witnessSize: heurBest, heuristicBest: heurBest, source: 'greedy', nodes: 0 };
  }
  const res = dfsSearchTree(adj, K, { mode: 'first', nodeBudget: opts.dfsBudget || 2000000, metrics: met });
  return { found: res.found, exhausted: res.exhausted, witnessMask: res.witnessMask, witnessSize: res.witnessSize, heuristicBest: Math.max(heurBest, res.found ? K : 0), source: res.found ? 'dfs' : 'none', nodes: res.nodes };
}
function exactMaxTree(adj, opts = {}) {
  const met = opts.metrics || metrics(adj);
  const g = greedyBest(adj, met, opts.greedyTrials || 500, adj.length);
  let LB = g.best, witness = g.mask;
  if (LB >= adj.length) return { exact: true, tree: LB, witnessMask: witness, inconclusiveK: null };
  for (let K = LB + 1; K <= adj.length; K++) {
    const res = dfsSearchTree(adj, K, { mode: 'first', nodeBudget: opts.perKBudget || 1200000, metrics: met });
    if (res.found) { LB = K; witness = res.witnessMask; continue; }
    if (res.exhausted) return { exact: true, tree: LB, witnessMask: witness, inconclusiveK: null };
    return { exact: false, tree: LB, witnessMask: witness, inconclusiveK: K };
  }
  return { exact: true, tree: LB, witnessMask: witness, inconclusiveK: null };
}
function exactTreeBelowK(adj, Kneed, met, perKBudget) {
  for (let K = Kneed - 1; K >= 1; K--) {
    const res = dfsSearchTree(adj, K, { mode: 'first', nodeBudget: perKBudget || 1200000, metrics: met });
    if (res.found) return { exact: true, tree: K, witnessMask: res.witnessMask };
    if (!res.exhausted) return { exact: false, tree: null, witnessMask: 0 };
  }
  return { exact: true, tree: 0, witnessMask: 0 };
}

// ---------------- Graph families ----------------
function cycleAdj(m) { return graphFromPairs(m, (i, j) => j === i + 1 || (i === 0 && j === m - 1)); }
function pathAdj(m) { return graphFromPairs(m, (i, j) => j === i + 1); }
function cliqueAdj(m) { return graphFromPairs(m, () => true); }
function circulantAdj(m, jumps) {
  const js = new Set(jumps.map(j => ((j % m) + m) % m));
  return graphFromPairs(m, (i, j) => { const d = (j - i + m) % m; return js.has(d) || js.has(m - d); });
}
function hypercubeAdj(dim) {
  const n = 1 << dim;
  return graphFromPairs(n, (i, j) => { const x = i ^ j; return x !== 0 && (x & (x - 1)) === 0; });
}
function generalizedPetersen(n, k) {
  const adj = emptyAdj(2 * n);
  for (let i = 0; i < n; i++) {
    addEdge(adj, i, (i + 1) % n);
    addEdge(adj, n + i, n + ((i + k) % n));
    addEdge(adj, i, n + i);
  }
  return adj;
}
function cartesianAdj(adjA, adjB) {
  const nA = adjA.length, nB = adjB.length, n = nA * nB, adj = emptyAdj(n);
  const id = (i, j) => i * nB + j;
  for (let i = 0; i < nA; i++) for (let j = 0; j < nB; j++) {
    for (const i2 of bitsOf(adjA[i])) addEdge(adj, id(i, j), id(i2, j));
    for (const j2 of bitsOf(adjB[j])) addEdge(adj, id(i, j), id(i, j2));
  }
  return adj;
}
function blowupAdj(baseAdj, sizes, modeFn) {
  // lexicographic product: group i has sizes[i] vertices; between-group edges
  // complete bipartite iff base edge; inside group a clique iff modeFn(i)==='clique'.
  const offsets = []; let total = 0;
  for (const s of sizes) { offsets.push(total); total += s; }
  const grp = new Array(total);
  sizes.forEach((s, gi) => { for (let t = 0; t < s; t++) grp[offsets[gi] + t] = gi; });
  return graphFromPairs(total, (x, y) => {
    const gx = grp[x], gy = grp[y];
    if (gx === gy) return modeFn(gx) === 'clique';
    return (baseAdj[gx] & (1 << gy)) !== 0;
  });
}
function completeMultipartiteAdj(parts) {
  const offsets = []; let total = 0;
  for (const s of parts) { offsets.push(total); total += s; }
  const grp = new Array(total);
  parts.forEach((s, gi) => { for (let t = 0; t < s; t++) grp[offsets[gi] + t] = gi; });
  return graphFromPairs(total, (x, y) => grp[x] !== grp[y]);
}
function barbellBridgeAdj(a, b, t) {
  // cliques A (special a0=0), path internals, clique B (special b0 first in B)
  const n = a + t + b, adj = emptyAdj(n);
  const A0 = 0, P0 = a, B0 = a + t;
  for (let i = 0; i < a; i++) for (let j = i + 1; j < a; j++) addEdge(adj, i, j);
  for (let i = 0; i < b; i++) for (let j = i + 1; j < b; j++) addEdge(adj, B0 + i, B0 + j);
  if (t === 0) addEdge(adj, A0, B0);
  else {
    addEdge(adj, A0, P0);
    for (let i = 0; i + 1 < t; i++) addEdge(adj, P0 + i, P0 + i + 1);
    addEdge(adj, P0 + t - 1, B0);
  }
  return adj;
}
function barbellJoinAdj(a, b, t) {
  // cliques A,B each completely joined to the nearer path-internal vertex
  const n = a + t + b, adj = emptyAdj(n);
  const P0 = a, B0 = a + t;
  for (let i = 0; i < a; i++) for (let j = i + 1; j < a; j++) addEdge(adj, i, j);
  for (let i = 0; i < b; i++) for (let j = i + 1; j < b; j++) addEdge(adj, B0 + i, B0 + j);
  if (t === 0) { for (let i = 0; i < a; i++) for (let j = 0; j < b; j++) addEdge(adj, i, B0 + j); }
  else {
    for (let i = 0; i < a; i++) addEdge(adj, i, P0);
    for (let i = 0; i + 1 < t; i++) addEdge(adj, P0 + i, P0 + i + 1);
    for (let j = 0; j < b; j++) addEdge(adj, P0 + t - 1, B0 + j);
  }
  return adj;
}
function cycleBarbellAdj(c1, c2, t) {
  const n = c1 + t + c2, adj = emptyAdj(n);
  const addCycle = (off, m) => { for (let i = 0; i < m; i++) addEdge(adj, off + i, off + ((i + 1) % m)); };
  addCycle(0, c1); addCycle(c1 + t, c2);
  const B0 = c1 + t;
  if (t === 0) addEdge(adj, 0, B0);
  else {
    addEdge(adj, 0, c1);
    for (let i = 0; i + 1 < t; i++) addEdge(adj, c1 + i, c1 + i + 1);
    addEdge(adj, c1 + t - 1, B0);
  }
  return adj;
}
function mixedBarbellAdj(left, right, t) {
  // left/right: {kind:'cycle'|'cliqueBridge'|'cliqueJoin', size}
  // Layout: left block, t path-internal vertices, right block.
  // Connector vertices are the first vertex of each block.
  const Ls = left.size, Rs = right.size, n = Ls + t + Rs, adj = emptyAdj(n);
  const R0 = Ls + t, P0 = Ls;
  const addInternal = (off, spec) => {
    if (spec.kind === 'cycle') for (let i = 0; i < spec.size; i++) addEdge(adj, off + i, off + ((i + 1) % spec.size));
    else for (let i = 0; i < spec.size; i++) for (let j = i + 1; j < spec.size; j++) addEdge(adj, off + i, off + j);
  };
  addInternal(0, left); addInternal(R0, right);
  if (t === 0) {
    if (left.kind === 'cliqueJoin') { for (let i = 0; i < Ls; i++) addEdge(adj, i, R0); }
    else addEdge(adj, 0, R0);
    if (right.kind === 'cliqueJoin') { for (let j = 0; j < Rs; j++) addEdge(adj, 0, R0 + j); }
    else if (left.kind !== 'cliqueJoin') addEdge(adj, 0, R0);
  } else {
    if (left.kind === 'cliqueJoin') { for (let i = 0; i < Ls; i++) addEdge(adj, i, P0); }
    else addEdge(adj, 0, P0);
    for (let i = 0; i + 1 < t; i++) addEdge(adj, P0 + i, P0 + i + 1);
    if (right.kind === 'cliqueJoin') { for (let j = 0; j < Rs; j++) addEdge(adj, P0 + t - 1, R0 + j); }
    else addEdge(adj, P0 + t - 1, R0);
  }
  return adj;
}

// ---------------- Registry / evaluation ----------------
const seenHash = new Set();
const famStats = new Map();       // family -> {generated, duplicates}
const allRecords = [];            // distinct in-regime records
const seedsByN = new Map();       // n -> [adj,...] rad4 seeds
let generatedTotal = 0, duplicateTotal = 0, outOfRegimeTotal = 0;
function famRec(f) { if (!famStats.has(f)) famStats.set(f, { generated: 0, duplicates: 0, outDisconnected: 0, outDelta: 0, outRadLt4: 0, outDiamGt: 0 }); return famStats.get(f); }
function classifyOut(met, n) {
  if (!met.connected) return 'outDisconnected';
  if (met.delta !== 1) return 'outDelta';
  if (met.rad === null || met.rad < 4) return 'outRadLt4';
  if (met.diam > 2 * met.rad - 2) return 'outDiamGt';
  return null;
}
function isRegimeMet(met) {
  return met.connected && met.delta === 1 && met.rad !== null && met.rad >= 4 && met.diam <= 2 * met.rad - 2;
}
function registerGraph(adj, tag, family, opts = {}) {
  generatedTotal++; const fsx = famRec(family); fsx.generated++;
  if (generatedTotal % 1000 === 0) console.log(`  ... generated ${generatedTotal}, in-regime ${allRecords.length}`);
  const key = hashAdj(adj);
  if (seenHash.has(key)) { duplicateTotal++; fsx.duplicates++; return { duplicate: true }; }
  seenHash.add(key);
  const met = metrics(adj);
  if (!(adj.length >= 9 && adj.length <= 28 && isRegimeMet(met))) {
    outOfRegimeTotal++;
    const cls = classifyOut(met, adj.length);
    if (cls) fsx[cls]++;
    return { duplicate: false, inRegime: false, met };
  }
  const Kneed = 2 * met.rad;
  const dec = hasAtLeastTree(adj, Kneed, {
    metrics: met,
    heuristicTrials: opts.heuristicTrials !== undefined ? opts.heuristicTrials : 160,
    stopAt: Kneed + 2,
    dfsBudget: opts.dfsBudget || 2000000,
  });
  const rec = {
    tag, family, adj: cloneAdj(adj), n: adj.length, m: met.m,
    delta: met.delta, rad: met.rad, diam: met.diam, Kneed,
    heuristicBest: dec.heuristicBest,
    decisionFound: dec.found, decisionExhausted: dec.exhausted,
    counterexample: (!dec.found && dec.exhausted),
    inconclusive: (!dec.found && !dec.exhausted),
    marginLB: dec.found ? Math.max(dec.heuristicBest, Kneed) - Kneed : null,
    witnessMask: dec.witnessMask, witnessSize: dec.witnessSize,
    exactTree: null, exactWitnessMask: 0,
  };
  allRecords.push(rec);
  if (met.rad === 4) {
    if (!seedsByN.has(rec.n)) seedsByN.set(rec.n, []);
    const arr = seedsByN.get(rec.n);
    if (arr.length < 3) arr.push(cloneAdj(adj));
  }
  return { record: rec };
}
function registerCore(coreAdj, coreTag, family, attachList) {
  for (const a of [...new Set(attachList)]) {
    if (a < 0 || a >= coreAdj.length) continue;
    const adj = addLeafAdj(coreAdj, a);
    if (adj.length < 9 || adj.length > 28) continue;
    registerGraph(adj, `${coreTag}+leaf@${a}`, family);
  }
}

// ---------------- Self-tests ----------------
function assert(cond, msg) { if (!cond) throw new Error('SELFTEST FAILED: ' + msg); }
function selfTests() {
  const log = [];
  const known = [
    ['K5', cliqueAdj(5), 2], ['K2', cliqueAdj(2), 2], ['K1', cliqueAdj(1), 1],
    ['C4', cycleAdj(4), 3], ['C5', cycleAdj(5), 4], ['C6', cycleAdj(6), 5], ['C8', cycleAdj(8), 7],
    ['P6', pathAdj(6), 6],
    ['star5', graphFromPairs(5, (i) => i === 0), 5],
    ['Petersen=GP(5,2)', generalizedPetersen(5, 2), 7],
    ['Q3', hypercubeAdj(3), 5],
    ['K3,3', completeMultipartiteAdj([3, 3]), 4],
  ];
  for (const [name, adj, want] of known) {
    const b = bruteMaxTree(adj);
    assert(b.tree === want, `${name}: brute=${b.tree} want=${want}`);
    const e = exactMaxTree(adj, { greedyTrials: 200, perKBudget: 500000 });
    assert(e.exact && e.tree === want, `${name}: exactDFS=${e.tree} exact=${e.exact} want=${want}`);
    log.push(`tree(${name})=${b.tree} OK (brute==DFS)`);
  }
  // K12,12 via DFS only (max(a,b)+1 for complete bipartite)
  {
    const adj = completeMultipartiteAdj([12, 12]);
    const e = exactMaxTree(adj, { greedyTrials: 100, perKBudget: 500000 });
    assert(e.exact && e.tree === 13, `K12,12: exact=${e.tree} want=13`);
    log.push('tree(K12,12)=13 OK (DFS, =max part+1)');
  }
  // metrics sanity
  const pet = metrics(generalizedPetersen(5, 2));
  assert(pet.rad === 2 && pet.diam === 2, 'Petersen rad/diam');
  const q4 = metrics(hypercubeAdj(4));
  assert(q4.rad === 4 && q4.diam === 4, 'Q4 rad/diam');
  const c24 = metrics(cycleAdj(24));
  assert(c24.rad === 12 && c24.diam === 12, 'C24 rad/diam');
  log.push('metrics Petersen(2,2) Q4(4,4) C24(12,12) OK');
  // random cross-check DFS vs brute, n<=10
  let cases = 0;
  for (let t = 0; t < 180; t++) {
    const n = 4 + randInt(7); // 4..10
    const p = [0.25, 0.4, 0.55, 0.7][t % 4];
    const adj = graphFromPairs(n, () => rng() < p);
    const b = bruteMaxTree(adj);
    const e = exactMaxTree(adj, { greedyTrials: 80, perKBudget: 500000 });
    assert(e.exact && e.tree === b.tree, `random n=${n} t=${t}: DFS=${e.tree} brute=${b.tree}`);
    for (let K = 2; K <= Math.min(n, b.tree + 1); K++) {
      const bv = bruteHasAtLeast(adj, K).found;
      const res = hasAtLeastTree(adj, K, { heuristicTrials: 0, dfsBudget: 500000 });
      // heuristicTrials=0 still may use diametral path; that is a valid witness path.
      assert(res.found === bv || (!bv && !res.exhausted), `random decision mismatch n=${n} K=${K} dfs=${res.found} brute=${bv}`);
      if (!bv) assert(res.found === false, `random false-positive n=${n} K=${K}`);
    }
    if (t % 3 === 0) {
      const K = 2 + randInt(4);
      const cntB = bruteCountTreesSize(adj, K);
      const cntD = dfsSearchTree(adj, K, { mode: 'count', cap: Infinity, nodeBudget: 1000000 });
      assert(cntD.exhausted && cntD.count === cntB, `count mismatch n=${n} K=${K}: dfs=${cntD.count} brute=${cntB}`);
    }
    cases++;
  }
  log.push(`DFS decision + exact + counting == brute force on ${cases} random graphs n=4..10: OK`);
  return log;
}

// ---------------- Structured generation ----------------
function structuredPhase() {
  console.log('[phase] structured families');
  // cycles C_m + leaf (vertex-transitive: one attachment orbit)
  for (let m = 8; m <= 27; m++) registerCore(cycleAdj(m), `C${m}`, 'cycle+leaf', [0]);

  // hypercubes
  registerCore(hypercubeAdj(4), 'Q4', 'hypercube+leaf', [0]);
  registerCore(hypercubeAdj(3), 'Q3', 'hypercube+leaf', [0]); // rad 3: generated, out of regime
  // square of Q4 (Hamming distance <=2 edges) + leaf
  registerCore(graphFromPairs(16, (i, j) => { const x = i ^ j; return x !== 0 && popcnt(x) <= 2; }), 'Q4^2', 'hypercube+leaf', [0]);
  // cycles with chords: C8/C9 with subsets of chords from vertex 0, and single chords on C8..C12
  for (const [mm, chordPool] of [[8, [2, 3, 4, 5, 6]], [9, [2, 3, 4, 5, 6, 7]]]) {
    const np = chordPool.length;
    for (let sub = 0; sub < (1 << np); sub++) {
      const adj = cycleAdj(mm);
      const chosen = [];
      for (let i = 0; i < np; i++) if (sub & (1 << i)) { addEdge(adj, 0, chordPool[i]); chosen.push(chordPool[i]); }
      registerCore(adj, `C${mm}+chords0[${chosen}]`, 'cycle-chords+leaf', [0, Math.floor(mm / 2)]);
    }
  }
  for (let mm = 8; mm <= 12; mm++) {
    for (const c of [2, 3, Math.floor(mm / 2)]) {
      if (c <= 1 || c >= mm - 1) continue;
      const adj = cycleAdj(mm); addEdge(adj, 0, c);
      registerCore(adj, `C${mm}+chord(0,${c})`, 'cycle-chords+leaf', [0, Math.floor(mm / 2)]);
    }
  }

  // circulants (vertex-transitive)
  const jumpSets = [[1], [2], [3], [4], [5], [1, 2], [1, 3], [2, 3], [1, 4], [2, 4], [3, 4], [1, 5], [2, 5], [3, 5], [1, 6], [2, 6], [1, 2, 3], [1, 2, 4], [1, 3, 4], [1, 3, 5], [2, 3, 4], [1, 2, 5]];
  for (let m = 8; m <= 27; m++) {
    for (const js of jumpSets) {
      if (js.some(j => j >= m)) continue;
      registerCore(circulantAdj(m, js), `Circ(m=${m},[${js}])`, 'circulant+leaf', [0]);
    }
  }

  // blowups of cycles: one / two / all groups
  for (let m = 6; m <= 12; m++) {
    const base = cycleAdj(m);
    for (const mode of ['clique', 'independent']) {
      for (let s = 2; s <= 6; s++) {
        const sizes = new Array(m).fill(1); sizes[0] = s;
        if (sizes.reduce((a, b) => a + b, 0) + 1 > 28) continue;
        const core = blowupAdj(base, sizes, () => mode);
        const opp = Math.floor(m / 2);
        registerCore(core, `blowup1(${mode},C${m},g0=${s})`, 'blowup+leaf', [0, 1, opp]);
      }
      // opposite pair blown
      for (const [sa, sb] of [[2, 2], [3, 2], [2, 3], [4, 2]]) {
        const sizes = new Array(m).fill(1); const opp = Math.floor(m / 2);
        sizes[0] = sa; sizes[opp] = sb;
        if (sizes.reduce((a, b) => a + b, 0) + 1 > 28) continue;
        const core = blowupAdj(base, sizes, () => mode);
        registerCore(core, `blowupOpp(${mode},C${m},${sa},${sb})`, 'blowup+leaf', [0, 1, opp]);
      }
      // adjacent pair blown
      {
        const sizes = new Array(m).fill(1); sizes[0] = 2; sizes[1] = 2;
        const core = blowupAdj(base, sizes, () => mode);
        registerCore(core, `blowupAdjPair(${mode},C${m})`, 'blowup+leaf', [0, 2, Math.floor(m / 2)]);
      }
    }
    // all groups size 2
    for (const mode of ['clique', 'independent']) {
      if (2 * m + 1 > 28 || m < 8) continue;
      const core = blowupAdj(base, new Array(m).fill(2), () => mode);
      registerCore(core, `blowupAll2(${mode},C${m})`, 'blowup+leaf', [0]);
    }
    // every other group size 2
    for (const mode of ['clique', 'independent']) {
      const sizes = Array.from({ length: m }, (_, i) => (i % 2 === 0 ? 2 : 1));
      const core = blowupAdj(base, sizes, () => mode);
      registerCore(core, `blowupAlt(${mode},C${m})`, 'blowup+leaf', [0, 1]);
    }
  }
  // blowups of paths and Q3, one group blown
  for (let m = 7; m <= 12; m++) {
    const base = pathAdj(m);
    for (const mode of ['clique', 'independent']) for (let s = 2; s <= 4; s++) {
      const sizes = new Array(m).fill(1); sizes[0] = s;
      const core = blowupAdj(base, sizes, () => mode);
      registerCore(core, `blowup1(${mode},P${m},g0=${s})`, 'blowup+leaf', [0, s, m - 1 + (s - 1)]);
    }
  }
  for (const mode of ['clique', 'independent']) for (let s = 2; s <= 5; s++) {
    const base = hypercubeAdj(3); const sizes = new Array(8).fill(1); sizes[0] = s;
    const core = blowupAdj(base, sizes, () => mode);
    registerCore(core, `blowup1(${mode},Q3,g0=${s})`, 'blowup+leaf', [0, s, s + 6]);
  }

  // complete multipartite + leaf (mostly rad 2: filtered, counted)
  function partPatterns(partsLeft, maxPart, minPart, cur, sum) {
    if (partsLeft === 0) { if (sum >= 8 && sum <= 27) registerPartPattern(cur.slice()); return; }
    for (let s = minPart; s <= maxPart; s++) { cur.push(s); partPatterns(partsLeft - 1, maxPart, s, cur.slice(), sum + s); cur.pop(); }
  }
  function registerPartPattern(parts) {
    const core = completeMultipartiteAdj(parts);
    const secondStart = parts[0];
    registerCore(core, `Kpart(${parts})`, 'multipartite+leaf', [0, secondStart]);
  }
  for (let pc = 2; pc <= 4; pc++) partPatterns(pc, 9, 1, [], 0);

  // Petersen-like and Cartesian products + leaf
  for (let nn = 5; nn <= 13; nn++) for (let k = 1; k <= Math.floor((nn - 1) / 2); k++) {
    if (2 * nn + 1 > 28) continue;
    registerCore(generalizedPetersen(nn, k), `GP(${nn},${k})`, 'petersen-like+leaf', [0]);
  }
  for (let a = 3; a <= 6; a++) for (let b = 3; b <= 6; b++) {
    if (a * b + 1 > 28) continue;
    registerCore(cartesianAdj(cycleAdj(a), cycleAdj(b)), `C${a}xC${b}(torus)`, 'cartesian+leaf', [0]);
    registerCore(cartesianAdj(pathAdj(a), pathAdj(b)), `P${a}xP${b}(grid)`, 'cartesian+leaf', [0, Math.floor(a / 2) * b + Math.floor(b / 2)]);
    registerCore(cartesianAdj(cycleAdj(a), pathAdj(b)), `C${a}xP${b}`, 'cartesian+leaf', [0]);
  }

  // barbell-like: two cliques joined by a bridge path (bridge / join variants),
  // cycles joined by a path, and lollipops (one side a single vertex)
  for (let a = 1; a <= 6; a++) for (let b = 1; b <= 6; b++) for (let t = 0; t <= 8; t++) {
    const coreN = a + t + b;
    if (coreN < 8 || coreN + 1 > 28) continue;
    const core = barbellBridgeAdj(a, b, t);
    const attaches = [0];
    if (a > 1) attaches.push(1);
    if (t > 0) attaches.push(a + Math.floor((t - 1) / 2));
    attaches.push(a + t); // b0
    if (b > 1) attaches.push(a + t + 1);
    registerCore(core, `barbellBridge(K${a},t=${t},K${b})`, 'barbell+leaf', attaches);
  }
  for (let a = 2; a <= 5; a++) for (let b = 2; b <= 5; b++) for (let t = 1; t <= 7; t++) {
    const coreN = a + t + b;
    if (coreN < 8 || coreN + 1 > 28) continue;
    const core = barbellJoinAdj(a, b, t);
    registerCore(core, `barbellJoin(K${a},t=${t},K${b})`, 'barbell+leaf', [0, a + Math.floor((t - 1) / 2), a + t]);
  }
  for (const c1 of [4, 5, 6, 8]) for (const c2 of [4, 5, 6, 8]) for (let t = 0; t <= 6; t++) {
    const coreN = c1 + t + c2;
    if (coreN < 8 || coreN + 1 > 28) continue;
    const core = cycleBarbellAdj(c1, c2, t);
    registerCore(core, `cycleBarbell(C${c1},t=${t},C${c2})`, 'barbell+leaf', [0, c1 + t]);
  }

  // mixed asymmetric barbells: cycle / bridge-clique / join-clique blocks joined by a path
  const leftKinds = [
    { kind: 'cycle', size: 6 }, { kind: 'cycle', size: 8 },
    { kind: 'cliqueJoin', size: 4 }, { kind: 'cliqueBridge', size: 3 },
  ];
  const rightKinds = [
    { kind: 'cycle', size: 5 }, { kind: 'cycle', size: 6 },
    { kind: 'cliqueBridge', size: 3 }, { kind: 'cliqueJoin', size: 3 },
  ];
  for (const lk of leftKinds) for (const rk of rightKinds) for (let t = 0; t <= 6; t++) {
    const coreN = lk.size + t + rk.size;
    if (coreN < 8 || coreN + 1 > 28) continue;
    const core = mixedBarbellAdj(lk, rk, t);
    const attaches = [0];
    if (lk.size > 1) attaches.push(1);
    if (t > 0) attaches.push(lk.size + Math.floor((t - 1) / 2));
    attaches.push(lk.size + t);
    if (rk.size > 1) attaches.push(lk.size + t + 1);
    registerCore(core, `mixedBarbell(${lk.kind}${lk.size},t=${t},${rk.kind}${rk.size})`, 'barbell+leaf', attaches);
  }

  // seeded random cores + leaf, n=9..28
  console.log('[phase] random cores + leaf');
  const avgDegs = [2, 2.5, 3, 4, 5, 7];
  for (let nFinal = 9; nFinal <= 28; nFinal++) {
    const coreN = nFinal - 1;
    for (let trial = 0; trial < 120; trial++) {
      const d = avgDegs[trial % avgDegs.length];
      const p = Math.min(0.9, d / Math.max(1, coreN - 1));
      const core = graphFromPairs(coreN, () => rng() < p);
      const attach = randInt(coreN);
      const adj = addLeafAdj(core, attach);
      registerGraph(adj, `random(n=${nFinal},d=${d},t=${trial})+leaf@${attach}`, 'random+leaf');
    }
  }
}

// ---------------- Tabu / SA search (initialised on rad=4 graphs) ----------------
const searchCache = new Map();
const suspectPool = new Map(); // hash -> adj (feasible, greedy+DFS-budget failed to find Kneed tree)
function evalForSearch(adj, ctx) {
  const key = hashAdj(adj);
  if (searchCache.has(key)) return searchCache.get(key);
  const met = metrics(adj);
  let penalty = 0;
  if (!met.connected) penalty += 6000;
  else {
    if (met.delta !== 1) penalty += 500 + 2000 * Math.abs(met.delta - 1);
    if (met.rad < 4) penalty += 1500 * (4 - met.rad);
    if (met.rad > 4) penalty += 500 * (met.rad - 4);
    const cap = 2 * met.rad - 2;
    if (met.diam > cap) penalty += 1500 * (met.diam - cap);
  }
  let res;
  if (penalty > 0) {
    res = { energy: 10000 + penalty - met.m * 0.001, met, feasible: false, counterexample: false, inconclusive: false };
    // opportunistically capture a rad>=5 regime counterexample if one is stumbled on
    if (met.connected && met.delta === 1 && met.rad >= 5 && met.diam <= 2 * met.rad - 2) {
      const Kn = 2 * met.rad;
      const g = greedyBest(adj, met, 30, Kn);
      if (g.best < Kn) {
        const d = dfsSearchTree(adj, Kn, { mode: 'first', nodeBudget: 60000, metrics: met });
        if (d.found) res.heuristicBest = Kn;
        else if (d.exhausted) { res.counterexample = true; res.energy = -1000; }
      } else res.heuristicBest = g.best;
    }
  } else {
    // feasible target: rad==4, delta==1, diam<=6
    const Kneed = 8;
    const g = greedyBest(adj, met, ctx.greedyTrials, Kneed + 3);
    let h = g.best;
    if (h < Kneed) {
      const d = dfsSearchTree(adj, Kneed, { mode: 'first', nodeBudget: ctx.dfsBudget, metrics: met });
      if (d.found) h = Kneed;
      else if (d.exhausted) {
        res = { energy: -1000, met, feasible: true, counterexample: true, inconclusive: false, heuristicBest: h };
        searchCache.set(key, res); return res;
      } else {
        res = { energy: 9000, met, feasible: true, counterexample: false, inconclusive: true, heuristicBest: h };
        if (!suspectPool.has(key)) suspectPool.set(key, cloneAdj(adj));
        searchCache.set(key, res); return res;
      }
    }
    const countCap = ctx.countCap || 2000;
    let countProxy = countCap, countExhausted = false;
    if (h <= Kneed + 1) {
      const c = dfsSearchTree(adj, Kneed, { mode: 'count', cap: countCap, nodeBudget: ctx.countBudget, metrics: met });
      countProxy = c.count; countExhausted = c.exhausted;
      if (countExhausted && countProxy === 0) {
        res = { energy: -1000, met, feasible: true, counterexample: true, inconclusive: false, heuristicBest: h, countProxy };
        searchCache.set(key, res); return res;
      }
    }
    const energy = 100 + 20 * (h - Kneed) + 4 * Math.log1p(countProxy) - 0.002 * met.m;
    res = { energy, met, feasible: true, counterexample: false, inconclusive: false, heuristicBest: h, countProxy, countExhausted };
  }
  if (searchCache.size > 60000) searchCache.clear();
  searchCache.set(key, res);
  return res;
}
function toggleClone(adj, u, v) {
  const nb = cloneAdj(adj); nb[u] ^= (1 << v); nb[v] ^= (1 << u); return nb;
}
function makeSeedForN(n, variant, forceQ4) {
  if (forceQ4 && n === 17) return { adj: addLeafAdj(hypercubeAdj(4), 0), tag: 'seedQ4+leaf' };
  const coreN = n - 1;
  // synthetic C8 blowups distributing coreN over 8 groups (rad stays 4)
  for (const mode of (variant === 'sa' ? ['independent', 'clique'] : ['clique', 'independent'])) {
    const sizes = new Array(8).fill(1);
    let extra = coreN - 8; let gi = 0;
    const orderG = [0, 4, 1, 5, 2, 6, 3, 7];
    while (extra > 0) { sizes[orderG[gi % 8]]++; extra--; gi++; }
    const core = blowupAdj(cycleAdj(8), sizes, () => mode);
    const adj = addLeafAdj(core, 0);
    const met = metrics(adj);
    if (isRegimeMet(met) && met.rad === 4) return { adj, tag: `seedC8blowup(${mode},sizes=${sizes})` };
  }
  const pooled = seedsByN.get(n);
  if (pooled && pooled.length) return { adj: cloneAdj(pooled[variant === 'sa' ? pooled.length - 1 : 0]), tag: 'seedStructuredPool' };
  // random rejection (metrics only)
  for (let t = 0; t < 4000; t++) {
    const d = [3, 4, 5, 6][t % 4];
    const core = graphFromPairs(coreN, () => rng() < Math.min(0.9, d / Math.max(1, coreN - 1)));
    const adj = addLeafAdj(core, randInt(coreN));
    const met = metrics(adj);
    if (isRegimeMet(met) && met.rad === 4) return { adj, tag: 'seedRandomRejection' };
  }
  return null;
}
function tabuRun(n, seedAdj, steps, candPerStep, ctx) {
  let cur = cloneAdj(seedAdj), curEv = evalForSearch(cur, ctx);
  let best = curEv.feasible ? { adj: cloneAdj(cur), ev: curEv } : null;
  const tabuUntil = new Map();
  const tenure = Math.max(5, Math.round(Math.sqrt(n * (n - 1) / 2)));
  let evaluations = 0;
  for (let iter = 0; iter < steps; iter++) {
    let candBest = null;
    for (let s = 0; s < candPerStep; s++) {
      let u = randInt(n), v = randInt(n);
      if (u === v) continue;
      if (u > v) [u, v] = [v, u];
      const nb = toggleClone(cur, u, v);
      const ev = evalForSearch(nb, ctx); evaluations++;
      if (ev.counterexample) return { counterexampleAdj: nb, best, evaluations, tag: `tabu:n=${n}` };
      const ekey = u * n + v;
      const isTabu = (tabuUntil.get(ekey) || 0) > iter;
      const aspiration = best && ev.feasible && ev.energy < best.ev.energy;
      if ((!isTabu || aspiration) && (!candBest || ev.energy < candBest.ev.energy)) candBest = { adj: nb, ev, ekey };
    }
    if (!candBest) break;
    cur = candBest.adj; curEv = candBest.ev;
    tabuUntil.set(candBest.ekey, iter + tenure);
    if (curEv.feasible && (!best || curEv.energy < best.ev.energy)) best = { adj: cloneAdj(cur), ev: curEv };
  }
  return { best, evaluations, tag: `tabu:n=${n}` };
}
function saRun(n, seedAdj, steps, ctx) {
  let cur = cloneAdj(seedAdj), curEv = evalForSearch(cur, ctx);
  let best = curEv.feasible ? { adj: cloneAdj(cur), ev: curEv } : null;
  let evaluations = 0;
  const T0 = 25, T1 = 0.05;
  for (let iter = 0; iter < steps; iter++) {
    let u = randInt(n), v = randInt(n);
    if (u === v) { iter--; continue; }
    const nb = toggleClone(cur, u, v);
    const ev = evalForSearch(nb, ctx); evaluations++;
    if (ev.counterexample) return { counterexampleAdj: nb, best, evaluations, tag: `sa:n=${n}` };
    const T = T0 * Math.pow(T1 / T0, steps <= 1 ? 1 : iter / (steps - 1));
    const dE = ev.energy - curEv.energy;
    if (dE <= 0 || rng() < Math.exp(-dE / Math.max(T, 1e-9))) { cur = nb; curEv = ev; }
    if (curEv.feasible && (!best || curEv.energy < best.ev.energy)) best = { adj: cloneAdj(cur), ev: curEv };
  }
  return { best, evaluations, tag: `sa:n=${n}` };
}
function searchPhase() {
  console.log('[phase] tabu/SA initialised on rad=4 graphs');
  const plan = [
    { n: 9, tabuSteps: 250, saSteps: 900 },
    { n: 10, tabuSteps: 250, saSteps: 900 },
    { n: 12, tabuSteps: 250, saSteps: 900 },
    { n: 14, tabuSteps: 230, saSteps: 800 },
    { n: 16, tabuSteps: 200, saSteps: 700 },
    { n: 17, tabuSteps: 200, saSteps: 700 },
    { n: 18, tabuSteps: 180, saSteps: 600 },
    { n: 20, tabuSteps: 140, saSteps: 500 },
    { n: 22, tabuSteps: 100, saSteps: 350 },
    { n: 24, tabuSteps: 100, saSteps: 350 },
  ];
  const ctx = { greedyTrials: 60, dfsBudget: 600000, countBudget: 60000, countCap: 2000 };
  const results = [];
  for (const p of plan) {
    const runs = [
      { mode: 'tabu', forceQ4: false },
      { mode: 'sa', forceQ4: false },
    ];
    if (p.n === 17) runs.push({ mode: 'tabu', forceQ4: true }); // extra run seeded on Q4+leaf
    for (const runSpec of runs) {
      const mode = runSpec.mode;
      const seed = makeSeedForN(p.n, mode, runSpec.forceQ4);
      if (!seed) { results.push({ n: p.n, mode, found: false, evaluations: 0 }); continue; }
      const run = mode === 'tabu'
        ? tabuRun(p.n, seed.adj, p.tabuSteps, 12, ctx)
        : saRun(p.n, seed.adj, p.saSteps, ctx);
      if (run.counterexampleAdj) {
        registerGraph(run.counterexampleAdj, `${mode}-counterexample n=${p.n} seed=${seed.tag}`, mode === 'tabu' ? 'tabuSA' : 'tabuSA');
        results.push({ n: p.n, mode, found: true, evaluations: run.evaluations, counterexample: true });
        continue;
      }
      let bestInfo = null;
      if (run.best) {
        bestInfo = { energy: run.best.ev.energy, heuristicBest: run.best.ev.heuristicBest, countProxy: run.best.ev.countProxy, rad: run.best.ev.met.rad, diam: run.best.ev.met.diam, m: run.best.ev.met.m };
        registerGraph(run.best.adj, `${mode}-best n=${p.n} seed=${seed.tag}`, 'tabuSA');
      }
      results.push({ n: p.n, mode, found: !!run.best, evaluations: run.evaluations, seedTag: seed.tag, ...bestInfo });
      console.log(`  ${mode} n=${p.n}: evals=${run.evaluations} best=${bestInfo ? JSON.stringify(bestInfo) : 'none'} seed=${seed.tag}`);
    }
  }
  // verify suspect pool (feasible graphs where the search-budget DFS was inconclusive)
  if (suspectPool.size) {
    console.log(`[phase] verifying ${suspectPool.size} suspect graphs with full budget`);
    let c = 0;
    for (const adj of suspectPool.values()) {
      if (c >= 60) break;
      registerGraph(adj, 'sa/tabu-suspect', 'tabuSA-suspect');
      c++;
    }
  }
  return results;
}

// ---------------- Exact-tree attempts on tight candidates ----------------
function exactPhase() {
  const primary = allRecords.filter(r => r.counterexample || (r.marginLB !== null && r.marginLB <= 1));
  // supplement: rad=4 graphs of larger diameter first (the prompt's focus cases),
  // even when their heuristic LB margin is 2..4, so diam=6 gets exact answers too.
  const supplement = allRecords
    .filter(r => !r.counterexample && r.rad === 4 && r.marginLB !== null && r.marginLB > 1)
    .sort((a, b) => (b.diam - a.diam) || (a.marginLB - b.marginLB) || (a.n - b.n))
    .slice(0, 80);
  const pool = [...primary, ...supplement.filter(r => !primary.includes(r))];
  pool.sort((a, b) => {
    const ca = a.counterexample ? 0 : 1, cb = b.counterexample ? 0 : 1;
    if (ca !== cb) return ca - cb;
    const ra = a.rad === 4 ? 0 : 1, rb = b.rad === 4 ? 0 : 1;
    if (ra !== rb) return ra - rb;
    const ma = a.counterexample ? -99 : a.marginLB, mb = b.counterexample ? -99 : b.marginLB;
    if (ma !== mb) return ma - mb;
    if (a.rad !== b.rad) return a.rad - b.rad;
    if (a.diam !== b.diam) return b.diam - a.diam;
    return a.n - b.n;
  });
  let attempts = 0, inconclusive = 0;
  const MAXA = 600;
  for (const rec of pool) {
    if (attempts >= MAXA) break;
    attempts++; rec.exactAttempted = true;
    const met = metrics(rec.adj);
    if (rec.counterexample) {
      const e = exactTreeBelowK(rec.adj, rec.Kneed, met, 2500000);
      if (e.exact) { rec.exactTree = e.tree; rec.exactWitnessMask = e.witnessMask; }
      else inconclusive++;
    } else {
      const e = exactMaxTree(rec.adj, { metrics: met, greedyTrials: 800, perKBudget: 2500000 });
      rec.marginLB = Math.max(rec.marginLB, e.tree - rec.Kneed);
      rec.heuristicBest = Math.max(rec.heuristicBest, e.tree);
      if (e.exact) { rec.exactTree = e.tree; rec.exactWitnessMask = e.witnessMask; }
      else { rec.exactAttemptLB = e.tree; inconclusive++; }
    }
  }
  return { attempts, poolSize: pool.length, inconclusive };
}

// ---------------- Reporting ----------------
function fmtAdjList(adj) { return adj.map((mm, i) => `${i}: [${bitsOf(mm).join(', ')}]`).join('\n'); }
function minOrDash(arr, fn) { const vals = arr.map(fn).filter(v => v !== null && v !== undefined); return vals.length ? Math.min(...vals) : '—'; }
function buildReport(selfLog, searchResults, exactInfo) {
  const L = [];
  const recs = allRecords;
  const exactRecs = recs.filter(r => r.exactTree !== null);
  const marginOf = (r) => r.exactTree - r.Kneed;
  const counterexamples = recs.filter(r => r.counterexample);
  const minLBraw = minOrDash(recs, r => r.marginLB);
  const minLB = minLBraw === '—' ? null : minLBraw;
  const minExact = exactRecs.length ? Math.min(...exactRecs.map(marginOf)) : null;
  const tightRad4 = exactRecs.filter(r => r.rad === 4 && marginOf(r) === 0);

  L.push('# WOWII Conjecture 84 — Counterexample Hunt (rad ≥ 4 regime, Tinsel run)');
  L.push('');
  L.push('**Conjecture.** For every finite simple connected graph `G` with `δ(G) > 0`,');
  L.push('`tree(G) ≥ 2·rad(G)/δ(G)`, where `tree(G)` is the order of a largest induced subtree');
  L.push('(`max |S| : G[S]` connected and acyclic), `rad(G)` the radius, `δ(G)` the minimum degree.');
  L.push('');
  L.push('**This hunt.** The remaining open regime `δ(G)=1, rad(G)≥4, diam(G)≤2·rad(G)−2`,');
  L.push('`9≤n≤28`, with emphasis on `rad=4, diam∈{4,5,6}` — there a counterexample needs');
  L.push('**`tree(G)≤7`** (the conjecture needs `tree(G)≥8`). For `δ=1`: `margin = tree(G)−2·rad(G)`;');
  L.push('counterexample iff `margin<0`, tight iff `margin=0` (all integer arithmetic).');
  L.push('');
  L.push(`- Script: \`hunt_r4.js\` (this run) · output: \`${OUT ? OUT.replace(/\\/g, '/') : 'not written (--write/--out not given)'}\` · seed \`${SEED}\` (mulberry32) · elapsed ${((Date.now() - T_START) / 1000).toFixed(1)} s · Node \`${process.version}\``);
  L.push('- `tree(G)` method: randomised greedy connected-induced-tree growth (witnesses) + complete');
  L.push('  include/exclude DFS (incremental acyclicity via rollback DSU; closed-component prune).');
  L.push('  “Exact” below means the DFS exhausted the search for `tree+1`; cross-checked vs brute');
  L.push('  force on small graphs in the self-tests and on reported tight examples with `n≤20`.');
  L.push('- This is numerical search, not a proof of the conjecture.');
  L.push('');
  L.push('## Self-tests');
  L.push('');
  L.push('```text');
  for (const s of selfLog) L.push('[selftest] ' + s);
  L.push('```');
  L.push('');
  L.push('## Headline result');
  L.push('');
  L.push(`- Graphs generated (9≤n≤28, labelled duplicates included): **${generatedTotal}**`);
  L.push(`- Distinct graphs evaluated in the open regime (δ=1, rad≥4, diam≤2rad−2): **${recs.length}**`);
  L.push(`- Out-of-regime / not distinct skipped after generation: ${outOfRegimeTotal} out-of-regime, ${duplicateTotal} labelled duplicates`);
  L.push(`- **Counterexamples found: ${counterexamples.length}**`);
  if (counterexamples.length === 0) L.push(`- **Minimum margin (LB, all regime graphs with a ≥2rad witness): ${minLB}** · **minimum exact margin (among ${exactRecs.length} exactly-computed graphs): ${minExact}**`);
  else L.push(`- Counterexample margins are <0; see adjacency lists below. Exact computations: ${exactRecs.length}, min exact margin ${minExact}`);
  L.push(`- Exact-tree attempts on tightest candidates: ${exactInfo.attempts} of ${exactInfo.poolSize} pool graphs (marginLB≤1, counterexample, or supplementary rad=4), ${exactInfo.inconclusive} inconclusive (DFS node budget)`);
  L.push('');
  L.push('## Counterexamples (margin < 0), exactly verified');
  L.push('');
  if (!counterexamples.length) L.push('_None found in the rad≥4 open regime for 9≤n≤28 in this hunt._');
  for (const r of counterexamples) {
    L.push('');
    L.push(`### counterexample n=${r.n} tree=${r.exactTree} rad=${r.rad} diam=${r.diam} δ=${r.delta} m=${r.m} (${r.tag})`);
    L.push('');
    L.push('```text');
    L.push(fmtAdjList(r.adj));
    L.push('```');
  }
  L.push('');
  L.push('## Rad=4 focus (diam 4/5/6 — a counterexample needs tree≤7)');
  L.push('');
  L.push('| rad | diam | distinct regime graphs | min marginLB | exact graphs | min exact margin | counterexamples |');
  L.push('|---|---|---|---|---|---|---|');
  const byRD = new Map();
  for (const r of recs) {
    const k = r.rad + ',' + r.diam;
    if (!byRD.has(k)) byRD.set(k, []);
    byRD.get(k).push(r);
  }
  for (const k of [...byRD.keys()].sort((a, b) => { const A = a.split(',').map(Number), B = b.split(',').map(Number); return A[0] - B[0] || A[1] - B[1]; })) {
    const arr = byRD.get(k);
    const ex = arr.filter(r => r.exactTree !== null);
    const [rd, dd] = k.split(',');
    L.push(`| ${rd} | ${dd} | ${arr.length} | ${minOrDash(arr, r => r.marginLB)} | ${ex.length} | ${ex.length ? Math.min(...ex.map(marginOf)) : '—'} | ${arr.filter(r => r.counterexample).length} |`);
  }
  L.push('');
  L.push('**Note on rad=4, diam=4 (vacuous for δ=1).** The table has no (4,4) row, and none can exist:');
  L.push('if `l` is a leaf with neighbour `v` and `H=G−l`, then `ecc_G(l)=1+ecc_H(v)` and');
  L.push('`ecc_G(v)=ecc_H(v)`. So `diam(G)=4` forces `ecc_H(v)≤3`, hence `rad(G)≤ecc_G(v)≤3`.');
  L.push('Thus for δ=1, rad=4 implies diam≥5; the live focus cases are diam=5 and diam=6 above.');
  {
    let tDisc = 0, tDelta = 0, tRad = 0, tDiam = 0;
    for (const st of famStats.values()) { tDisc += st.outDisconnected; tDelta += st.outDelta; tRad += st.outRadLt4; tDiam += st.outDiamGt; }
    L.push('');
    L.push(`Out-of-regime generated graphs by first failing condition: disconnected ${tDisc}, δ≠1 ${tDelta}, rad<4 ${tRad}, diam>2rad−2 (already-proven regime) ${tDiam}.`);
  }
  L.push('');
  L.push('## Min margin per n (distinct in-regime graphs)');
  L.push('');
  L.push('| n | regime graphs | min marginLB | exact graphs | min exact margin |');
  L.push('|---|---|---|---|---|');
  for (let n = 9; n <= 28; n++) {
    const arr = recs.filter(r => r.n === n);
    if (!arr.length) { L.push(`| ${n} | 0 | — | 0 | — |`); continue; }
    const ex = arr.filter(r => r.exactTree !== null);
    const lbRaw = minOrDash(arr, r => r.marginLB);
    const lb = lbRaw === '—' ? null : lbRaw;
    L.push(`| ${n} | ${arr.length} | ${lb === null ? '—' : lb} | ${ex.length} | ${ex.length ? Math.min(...ex.map(marginOf)) : '—'} |`);
  }
  L.push('');
  L.push('## By family');
  L.push('');
  L.push('| family | generated | distinct in-regime | min marginLB | exact graphs | min exact margin |');
  L.push('|---|---|---|---|---|---|');
  const families = [...famStats.keys()].sort();
  for (const f of families) {
    const st = famStats.get(f);
    const arr = recs.filter(r => r.family === f);
    const ex = arr.filter(r => r.exactTree !== null);
    const lbRaw = minOrDash(arr, r => r.marginLB);
    const lb = lbRaw === '—' ? null : lbRaw;
    L.push(`| ${f} | ${st.generated} | ${arr.length} | ${lb === null ? '—' : lb} | ${ex.length} | ${ex.length ? Math.min(...ex.map(marginOf)) : '—'} |`);
  }
  L.push('');
  L.push('## Tabu / SA (initialised on rad=4 graphs)');
  L.push('');
  L.push('Moves: single-edge toggles. Energy penalises δ≠1, rad≠4, diam>2rad−2, disconnected;');
  L.push('feasible (rad=4) energy = `100 + 20·(h−8) + 4·ln(1+count8) − 0.002·m`, where `h` is the');
  L.push('greedy induced-tree lower bound and `count8` counts 8-vertex induced trees (capped DFS).');
  L.push('Tabu: best-of-12 sampled toggles, tenure≈√(n choose 2), aspiration. SA: Metropolis, T 25→0.05.');
  L.push('');
  L.push('| n | method | seed | evals | bestE | h | count8proxy | rad | diam | m |');
  L.push('|---|---|---|---|---|---|---|---|---|---|');
  for (const r of searchResults) {
    if (!r.found) { L.push(`| ${r.n} | ${r.mode} | ${r.seedTag || '?'} | ${r.evaluations} | — | — | — | — | — | — |`); continue; }
    L.push(`| ${r.n} | ${r.mode} | ${r.seedTag || '?'} | ${r.evaluations} | ${r.energy !== undefined ? r.energy.toFixed(2) : '—'} | ${r.heuristicBest ?? '—'} | ${r.countProxy ?? '—'} | ${r.rad ?? '—'} | ${r.diam ?? '—'} | ${r.m ?? '—'} |`);
  }
  L.push('');
  L.push('## Tightest rad=4 graphs (exact margin 0 means tree=8, the conjecture bound for rad=4)');
  L.push('');
  if (!tightRad4.length) L.push('_No exactly-computed rad=4 graph with tree=8 in this run (see marginLB table above)._');
  const exemplars = [];
  const exactRad4 = exactRecs.filter(r => r.rad === 4);
  for (const dd of [6, 5, 4]) {
    const cand = exactRad4.filter(r => r.diam === dd).sort((a, b) => (marginOf(a) - marginOf(b)) || (a.n - b.n))[0];
    if (cand) exemplars.push(cand);
  }
  L.push(`Exactly-computed tight (margin 0) rad=4 graphs: **${tightRad4.length}**. Best exact exemplar per diameter follows (independent brute-force recheck when n≤20).`);
  L.push('');
  for (const r of exemplars) {
    let check = 'brute-force skipped (n>20)';
    if (r.n <= 20) { const b = bruteMaxTree(r.adj); check = `brute-force tree=${b.tree} ${b.tree === r.exactTree ? 'OK' : 'MISMATCH'}`; }
    const wit = r.exactWitnessMask ? bitsOf(r.exactWitnessMask) : [];
    L.push(`### n=${r.n} tree=${r.exactTree} margin=${marginOf(r)} rad=${r.rad} diam=${r.diam} δ=${r.delta} m=${r.m} — ${r.tag}`);
    L.push('');
    L.push(`Witness induced tree (${wit.length} vertices): \`[${wit.join(', ')}]\` · recheck: ${check}`);
    L.push('');
    L.push('```text');
    L.push(fmtAdjList(r.adj));
    L.push('```');
    L.push('');
  }
  L.push('## Reproducibility');
  L.push('');
  L.push('```powershell');
  L.push('node hunt_r4.js');
  L.push('```');
  L.push('');
  L.push(`Seed \`${SEED}\`; structured greedy trials 160/graph (stopAt 2rad+2), DFS budget 2,000,000 nodes/graph;`);
  L.push(`exact attempts on tight candidates, 2,500,000 nodes per size level; tabu/SA as tabled above.`);
  L.push(`Elapsed ${((Date.now() - T_START) / 1000).toFixed(1)} s wall. No external dependencies.`);
  L.push('');
  const summary = {
    conjecture: 'tree(G) >= 2*rad(G)/delta(G); delta=1 => tree(G) >= 2*rad(G)',
    treeDefinition: 'order of largest induced subtree (connected+acyclic); greedy witnesses + exact DFS, brute-force cross-checks',
    regime: 'connected, 9<=n<=28, delta=1, rad>=4, diam<=2*rad-2 (focus rad=4, diam 4/5/6, counterex. needs tree<=7)',
    generated: generatedTotal, distinctInRegime: recs.length, outOfRegime: outOfRegimeTotal, duplicates: duplicateTotal,
    minMarginLB: minLB, minExactMargin: minExact, exactGraphs: exactRecs.length,
    counterexamples: counterexamples.map(r => ({ n: r.n, tree: r.exactTree, rad: r.rad, diam: r.diam, delta: r.delta, m: r.m, tag: r.tag, adjacencyList: bitsListOfAdj(r.adj) })),
    rad4ByDiam: [4, 5, 6].map(dd => {
      const arr = recs.filter(r => r.rad === 4 && r.diam === dd);
      const ex = arr.filter(r => r.exactTree !== null);
      return { diam: dd, distinct: arr.length, exactGraphs: ex.length, minExactMargin: ex.length ? Math.min(...ex.map(marginOf)) : null, counterexamples: arr.filter(r => r.counterexample).length };
    }),
    tightRad4Exemplars: exemplars.map(r => ({ n: r.n, tree: r.exactTree, margin: marginOf(r), rad: r.rad, diam: r.diam, delta: r.delta, m: r.m, witness: bitsOf(r.exactWitnessMask || r.witnessMask), tag: r.tag, adjacencyList: bitsListOfAdj(r.adj) })),
  };
  L.push('## Machine-readable summary (JSON)');
  L.push('');
  L.push('```json');
  L.push(JSON.stringify(summary, null, 2));
  L.push('```');
  L.push('');
  return L.join('\n');
}
function bitsListOfAdj(adj) { return adj.map(mm => bitsOf(mm)); }

// ---------------- Main ----------------
(function main() {
  console.log('# WOWII Conjecture 84 rad>=4 hunt');
  const selfLog = selfTests();
  for (const s of selfLog) console.log('[selftest] ' + s);
  if (SELF_TEST) { console.log('[self-test] PASS hunt_r4'); return; }
  structuredPhase();
  const searchResults = searchPhase();
  const exactInfo = exactPhase();
  const report = buildReport(selfLog, searchResults, exactInfo);
  if (OUT) {
    fs.mkdirSync(path.dirname(OUT), { recursive: true });
    fs.writeFileSync(OUT, report, 'utf8');
  } else {
    console.log('[done] report not written (pass --write or --out <path>)');
  }
  const ces = allRecords.filter(r => r.counterexample);
  console.log(`[done] generated=${generatedTotal} distinctInRegime=${allRecords.length} counterexamples=${ces.length} exactGraphs=${allRecords.filter(r => r.exactTree !== null).length} elapsed=${((Date.now() - T_START) / 1000).toFixed(1)}s`);
  if (OUT) console.log(`[done] wrote ${OUT}`);
})();
