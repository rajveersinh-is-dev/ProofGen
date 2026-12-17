#!/usr/bin/env node
'use strict';
/*
 * WOWII Conjecture 84 specialization test.
 *
 * tree(G) := largestInducedTreeSize(G)
 *          = MAXIMUM |S| such that G[S] is connected and acyclic
 *            (an induced subtree), NOT a minimum connected dominating set.
 *
 * Lean statement (general delta):  tree(G) >= 2*rad(G)/delta(G).
 * This script tests the delta(G)=1 case:  tree(G) >= 2*rad(G),
 * restricted (per instructions) to examples with rad(G) >= 4.
 * Examples with rad(G) < 4 are still computed and marked out-of-scope.
 *
 * Method: branch-and-bound search for an induced tree of size >= T=2*rad.
 * The search stops at the first verified witness of size >= T.
 * If it exhausts the search space, no such tree exists (a genuine failure
 * for that graph) and an exact-maximum search is then attempted.
 */

const fs = require('fs');
const path = require('path');

// By default nothing is written: pass --write (local findings report) or
// --out <path>.  --self-test runs a fast non-mutating validation instead.
const ARGS = process.argv.slice(2);
let OUT = null;
let SELF_TEST = false;
for (let i = 0; i < ARGS.length; i++) {
  const a = ARGS[i];
  if (a === '--self-test') SELF_TEST = true;
  else if (a === '--write') OUT = path.join(__dirname, 'tinsel_induced_cages.md');
  else if (a === '--out') OUT = path.resolve(ARGS[++i] || '');
  else if (a.startsWith('--out=')) OUT = path.resolve(a.slice('--out='.length));
  else if (a === '--help') { console.log('usage: node test_induced_cages.js [--write] [--out <path>] [--self-test]'); process.exit(0); }
  else { console.error('unknown argument: ' + a); process.exit(2); }
}

let NODE_LIMIT = 2000000;
const EXACT_NODE_LIMIT = 3000000;
const RANDOM_SAMPLES = 3; // per feasible (n,d)

class SearchTimeout extends Error {
  constructor(nodes) {
    super('search node/time limit exceeded');
    this.nodes = nodes;
  }
}

/* ------------------------------------------------------------------ */
/* Graph utilities (adjacency as sorted arrays)                        */
/* ------------------------------------------------------------------ */

function emptyGraph(n) {
  return { n, adjSets: Array.from({ length: n }, () => new Set()) };
}

function addEdge(g, u, v) {
  if (u === v) return;
  g.adjSets[u].add(v);
  g.adjSets[v].add(u);
}

function finish(g) {
  const adj = g.adjSets.map((s) => [...s].sort((a, b) => a - b));
  const m = adj.reduce((acc, a) => acc + a.length, 0) / 2;
  return { n: g.n, adj, m };
}

function fromAdjSets(n, adjSets) {
  const g = { n, adjSets };
  return finish(g);
}

function cycleGraph(n) {
  const g = emptyGraph(n);
  for (let i = 0; i < n; i++) addEdge(g, i, (i + 1) % n);
  return finish(g);
}

function pathGraph(n) {
  const g = emptyGraph(n);
  for (let i = 0; i + 1 < n; i++) addEdge(g, i, i + 1);
  return finish(g);
}

function completeGraph(n) {
  const g = emptyGraph(n);
  for (let i = 0; i < n; i++)
    for (let j = i + 1; j < n; j++) addEdge(g, i, j);
  return finish(g);
}

function hypercube(d) {
  const n = 1 << d;
  const g = emptyGraph(n);
  for (let v = 0; v < n; v++)
    for (let b = 0; b < d; b++) {
      const w = v ^ (1 << b);
      if (v < w) addEdge(g, v, w);
    }
  return finish(g);
}

/* Cartesian product G □ H: (i,j)-(i',j) if ii' in E(G), and
 * (i,j)-(i,j') if jj' in E(H). Index = i*|H| + j.
 * The "x" in C6xK3, C7xK2, C9xK2, P7xK2, C4xC4 is interpreted this way
 * (the direct/tensor product C4xC4 is disconnected, so Cartesian is the
 * only interpretation under which all listed families are connected). */
function cartesianProduct(A, B) {
  const n = A.n * B.n;
  const g = emptyGraph(n);
  const idx = (i, j) => i * B.n + j;
  for (let i = 0; i < A.n; i++)
    for (let j = 0; j < B.n; j++)
      for (const i2 of A.adj[i]) if (i < i2) addEdge(g, idx(i, j), idx(i2, j));
  for (let i = 0; i < A.n; i++)
    for (let j = 0; j < B.n; j++)
      for (const j2 of B.adj[j]) if (j < j2) addEdge(g, idx(i, j), idx(i, j2));
  return finish(g);
}

/* Generalized Petersen GP(n,k):
 * outer cycle u_0..u_{n-1}, inner edges v_i-v_{i+k}, spokes u_i-v_i. */
function generalizedPetersen(n, k) {
  const g = emptyGraph(2 * n);
  const u = (i) => ((i % n) + n) % n;
  const v = (i) => n + (((i % n) + n) % n);
  for (let i = 0; i < n; i++) {
    addEdge(g, u(i), u(i + 1));
    addEdge(g, v(i), v(i + k));
    addEdge(g, u(i), v(i));
  }
  return finish(g);
}

/* Tutte-Coxeter graph (30 vertices, 45 edges, cubic, girth 8, bipartite):
 * Levi graph between the 15 edges of K6 and its 15 perfect matchings;
 * an edge-vertex is adjacent to a matching-vertex iff the edge lies in
 * the matching (Coxeter's construction, after Sylvester). */
function tutteCoxeter() {
  const pairs = [];
  const pairIndex = new Map();
  for (let a = 0; a < 6; a++)
    for (let b = a + 1; b < 6; b++) {
      pairIndex.set(a * 6 + b, pairs.length);
      pairs.push([a, b]);
    }
  const matchings = [];
  (function rec(remaining, cur) {
    if (remaining.length === 0) {
      matchings.push([...cur]);
      return;
    }
    const a = remaining[0];
    for (let t = 1; t < remaining.length; t++) {
      const b = remaining[t];
      const rest = remaining.filter((x) => x !== a && x !== b);
      cur.push([a, b]);
      rec(rest, cur);
      cur.pop();
    }
  })([0, 1, 2, 3, 4, 5], []);
  if (pairs.length !== 15 || matchings.length !== 15) {
    throw new Error(`Tutte-Coxeter construction failed: pairs=${pairs.length} matchings=${matchings.length}`);
  }
  const g = emptyGraph(30);
  matchings.forEach((matching, mi) => {
    const mv = 15 + mi;
    for (const [a, b] of matching) {
      const ei = pairIndex.get(a * 6 + b);
      addEdge(g, ei, mv);
    }
  });
  return finish(g);
}

/* Attach one pendant leaf to vertex 0 (new vertex index n). */
function addLeaf(G, attach = 0) {
  const adjSets = G.adj.map((a) => new Set(a));
  adjSets.push(new Set([attach]));
  adjSets[attach].add(G.n);
  return fromAdjSets(G.n + 1, adjSets);
}

function bfsDistances(adj, s, allowed = null) {
  const n = adj.length;
  const dist = new Array(n).fill(-1);
  if (allowed && !allowed[s]) return dist;
  dist[s] = 0;
  const q = [s];
  for (let h = 0; h < q.length; h++) {
    const u = q[h];
    for (const w of adj[u]) {
      if (dist[w] !== -1) continue;
      if (allowed && !allowed[w]) continue;
      dist[w] = dist[u] + 1;
      q.push(w);
    }
  }
  return dist;
}

function metrics(G) {
  const { n, adj, m } = G;
  const degrees = adj.map((a) => a.length);
  const delta = Math.min(...degrees);
  const dists = [];
  let radius = Infinity;
  let diameter = 0;
  let connected = true;
  for (let s = 0; s < n; s++) {
    const d = bfsDistances(adj, s);
    dists.push(d);
    if (d.some((x) => x < 0)) connected = false;
    const ecc = Math.max(...d);
    radius = Math.min(radius, ecc);
    diameter = Math.max(diameter, ecc);
  }
  if (!connected) radius = Infinity;
  return { n, m, degrees, delta, radius: connected ? radius : null, diameter, connected, dists };
}

/* Girth by BFS from every vertex (used only to validate Tutte-Coxeter). */
function girth(G) {
  const { n, adj } = G;
  let best = Infinity;
  for (let s = 0; s < n; s++) {
    const dist = new Array(n).fill(-1);
    const parent = new Array(n).fill(-1);
    dist[s] = 0;
    const q = [s];
    for (let h = 0; h < q.length; h++) {
      const u = q[h];
      for (const w of adj[u]) {
        if (dist[w] === -1) {
          dist[w] = dist[u] + 1;
          parent[w] = u;
          q.push(w);
        } else if (parent[u] !== w && parent[w] !== u) {
          best = Math.min(best, dist[u] + dist[w] + 1);
        }
      }
    }
    if (best === 3) break;
  }
  return best;
}

/* Independent verification that S induces a tree in G. */
function verifyInducedTree(G, S) {
  const inS = new Set(S);
  if (S.length === 0) return { ok: false, edges: 0, connected: false };
  let edges = 0;
  for (const u of S) for (const w of G.adj[u]) if (w > u && inS.has(w)) edges++;
  // connectivity inside S
  const seen = new Set([S[0]]);
  const stack = [S[0]];
  while (stack.length) {
    const u = stack.pop();
    for (const w of G.adj[u]) if (inS.has(w) && !seen.has(w)) { seen.add(w); stack.push(w); }
  }
  const connected = seen.size === S.length;
  const ok = connected && edges === S.length - 1;
  return { ok, edges, connected };
}

/* ------------------------------------------------------------------ */
/* Branch-and-bound: search for an induced tree of size >= T.          */
/*                                                                     */
/* Invariants: S is always a connected induced tree. A vertex v not    */
/* in S with >=2 neighbours in S can never be added to a superset of S */
/* (it would close a cycle), so it is forced-forbidden in this branch. */
/* Upper bound: any connected superset of S avoiding forbidden         */
/* vertices lies in S's connected component of G - Forbidden, so its   */
/* size is at most that component's size; prune if < T.                */
/* Branching: pick an eligible frontier vertex v (exactly one         */
/* neighbour in S); branch "include v" then "exclude v". This          */
/* partitions all supersets. Sets are partitioned by their least       */
/* vertex (root r forbids all vertices < r), avoiding duplicates.     */
/* ------------------------------------------------------------------ */

function searchForTreeOfSize(G, T, nodeLimit) {
  const { n, adj } = G;
  let nodes = 0;
  let found = null;
  const t0 = Date.now();

  function dfs(S, forbIn) {
    if (found) return true;
    if (++nodes > nodeLimit) throw new SearchTimeout(nodes);
    if ((nodes & 4095) === 0 && Date.now() - t0 > 60000) throw new SearchTimeout(nodes);
    if (S.length >= T) {
      found = [...S].sort((a, b) => a - b);
      return true;
    }
    const inS = new Array(n).fill(false);
    for (const x of S) inS[x] = true;

    // Effective forbidden set: inherited + vertices blocked by >=2 S-neighbours.
    const forb = new Set(forbIn);
    const nbrCount = new Array(n).fill(0);
    for (const x of S) for (const w of adj[x]) if (!inS[w]) nbrCount[w]++;
    for (let v = 0; v < n; v++) if (!inS[v] && !forb.has(v) && nbrCount[v] >= 2) forb.add(v);

    // Component upper bound.
    const blocked = new Array(n).fill(false);
    forb.forEach((x) => { blocked[x] = true; });
    const dist = bfsDistances(adj, S[0], blocked.map((b) => !b));
    const reachable = dist.filter((d) => d >= 0).length;
    if (reachable < T) return false;

    // Eligible frontier candidates: exactly one neighbour in S.
    const eligible = [];
    for (let v = 0; v < n; v++) {
      if (inS[v] || forb.has(v) || nbrCount[v] !== 1) continue;
      let expansion = 0;
      for (const w of adj[v]) if (!inS[w] && !forb.has(w)) expansion++;
      eligible.push({ v, expansion, deg: adj[v].length });
    }
    if (eligible.length === 0) return false;
    eligible.sort((a, b) => b.expansion - a.expansion || a.deg - b.deg || a.v - b.v);
    const chosen = eligible[0].v;

    // Include branch first (finds witnesses quickly in practice).
    if (dfs([...S, chosen], forb)) return true;
    // Exclude branch.
    const forb2 = new Set(forb);
    forb2.add(chosen);
    return dfs(S, forb2);
  }

  for (let root = 0; root < n && !found; root++) {
    const forb = new Set();
    for (let x = 0; x < root; x++) forb.add(x);
    // Quick component prune for this root.
    const blocked = new Array(n).fill(false);
    forb.forEach((x) => { blocked[x] = true; });
    const dist = bfsDistances(adj, root, blocked.map((b) => !b));
    if (dist.filter((d) => d >= 0).length < T) continue;
    dfs([root], forb);
  }
  return { found, nodes, exhausted: !found };
}

/* Exact maximum induced-tree size (only run if target search fails).
 * Same branching scheme; prune when the component bound cannot beat
 * the incumbent best. */
function searchExactMax(G, nodeLimit) {
  const { n, adj } = G;
  let nodes = 0;
  let best = [0];
  const t0 = Date.now();

  function dfs(S, forbIn) {
    if (++nodes > nodeLimit) throw new SearchTimeout(nodes);
    if ((nodes & 4095) === 0 && Date.now() - t0 > 60000) throw new SearchTimeout(nodes);
    if (S.length > best.length) best = [...S].sort((a, b) => a - b);
    const inS = new Array(n).fill(false);
    for (const x of S) inS[x] = true;
    const forb = new Set(forbIn);
    const nbrCount = new Array(n).fill(0);
    for (const x of S) for (const w of adj[x]) if (!inS[w]) nbrCount[w]++;
    for (let v = 0; v < n; v++) if (!inS[v] && !forb.has(v) && nbrCount[v] >= 2) forb.add(v);
    const blocked = new Array(n).fill(false);
    forb.forEach((x) => { blocked[x] = true; });
    const dist = bfsDistances(adj, S[0], blocked.map((b) => !b));
    const reachable = dist.filter((d) => d >= 0).length;
    if (reachable <= best.length) return;
    const eligible = [];
    for (let v = 0; v < n; v++) {
      if (inS[v] || forb.has(v) || nbrCount[v] !== 1) continue;
      let expansion = 0;
      for (const w of adj[v]) if (!inS[w] && !forb.has(w)) expansion++;
      eligible.push({ v, expansion, deg: adj[v].length });
    }
    if (eligible.length === 0) return;
    eligible.sort((a, b) => b.expansion - a.expansion || a.deg - b.deg || a.v - b.v);
    const chosen = eligible[0].v;
    dfs([...S, chosen], forb);
    const forb2 = new Set(forb);
    forb2.add(chosen);
    dfs(S, forb2);
  }

  for (let root = 0; root < n; root++) {
    const forb = new Set();
    for (let x = 0; x < root; x++) forb.add(x);
    dfs([root], forb);
  }
  return { best, nodes };
}

/* ------------------------------------------------------------------ */
/* Random regular graphs (deterministic seeded PRNG)                   */
/* ------------------------------------------------------------------ */

function mulberry32(seed) {
  let a = seed >>> 0;
  return function () {
    a |= 0; a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function randomRegular(n, d, seed) {
  if ((n * d) % 2 !== 0) throw new Error(`n*d odd: n=${n} d=${d}`);
  const rng = mulberry32(seed);
  for (let attempt = 0; attempt < 200000; attempt++) {
    const stubs = [];
    for (let v = 0; v < n; v++) for (let k = 0; k < d; k++) stubs.push(v);
    for (let i = stubs.length - 1; i > 0; i--) {
      const j = Math.floor(rng() * (i + 1));
      [stubs[i], stubs[j]] = [stubs[j], stubs[i]];
    }
    const g = emptyGraph(n);
    let simple = true;
    const seenEdge = new Set();
    for (let i = 0; i < stubs.length; i += 2) {
      const u = stubs[i], v = stubs[i + 1];
      const key = u < v ? u * n + v : v * n + u;
      if (u === v || seenEdge.has(key)) { simple = false; break; }
      seenEdge.add(key);
      addEdge(g, u, v);
    }
    if (!simple) continue;
    const G = finish(g);
    // Require a connected d-regular base graph.
    const dist = bfsDistances(G.adj, 0);
    if (dist.some((x) => x < 0)) continue;
    if (!G.adj.every((a) => a.length === d)) continue;
    return G;
  }
  throw new Error(`failed to generate connected ${d}-regular graph on n=${n} seed=${seed}`);
}

/* ------------------------------------------------------------------ */
/* Test driver                                                         */
/* ------------------------------------------------------------------ */

function runCase(label, baseGraph) {
  const G = addLeaf(baseGraph, 0);
  const met = metrics(G);
  const T = 2 * met.radius;
  const inScope = met.connected && met.delta === 1 && met.radius >= 4;
  const t0 = performance.now();
  let search;
  let exactMax = null;
  let exactNodes = null;
  let timedOut = false;
  try {
    search = searchForTreeOfSize(G, T, NODE_LIMIT);
  } catch (e) {
    if (e instanceof SearchTimeout) {
      search = { found: null, nodes: e.nodes, exhausted: false };
      timedOut = true;
    } else throw e;
  }
  let verdict;
  let treeSizeResult;
  let witness = search.found;
  if (witness) {
    const ver = verifyInducedTree(G, witness);
    if (!ver.ok || witness.length < T) {
      throw new Error(`INTERNAL ERROR: invalid witness for ${label}: ${JSON.stringify(witness)} edges=${ver.edges}`);
    }
    verdict = inScope ? 'PASS' : 'PASS*';
    treeSizeResult = `>= ${witness.length}`;
  } else if (!timedOut && search.exhausted) {
    verdict = inScope ? 'FAIL' : 'FAIL*';
    // Exhaustive target search proves tree(G) < T; compute exact max.
    try {
      const ex = searchExactMax(G, EXACT_NODE_LIMIT);
      exactMax = ex.best;
      exactNodes = ex.nodes;
      const ver = verifyInducedTree(G, exactMax);
      if (!ver.ok) throw new Error(`INTERNAL ERROR: invalid exact-max witness for ${label}`);
      treeSizeResult = `${exactMax.length} (exact)`;
      witness = exactMax;
    } catch (e) {
      if (e instanceof SearchTimeout) {
        exactNodes = e.nodes;
        treeSizeResult = `< ${T} (exhaustive; exact max not finished)`;
      } else throw e;
    }
  } else {
    verdict = 'UNKNOWN';
    treeSizeResult = 'unknown (search limit)';
  }
  const ms = performance.now() - t0;
  const row = {
    label,
    baseN: baseGraph.n,
    n: G.n,
    m: G.m,
    delta: met.delta,
    radius: met.radius,
    diameter: met.diameter,
    T,
    inScope,
    verdict,
    treeSizeResult,
    witness,
    nodes: search.nodes,
    exactNodes,
    connected: met.connected,
    ms,
  };
  console.log(
    `${label}: n=${G.n} m=${G.m} delta=${met.delta} rad=${met.radius} 2rad=${T} ` +
    `scope=${inScope ? 'yes' : 'no'} verdict=${verdict} tree=${treeSizeResult} ` +
    `witness=${witness ? '[' + witness.join(',') + ']' : 'none'} nodes=${search.nodes} ` +
    (exactNodes !== null ? `exactNodes=${exactNodes} ` : '') +
    `${ms.toFixed(1)}ms`
  );
  return row;
}

function runSelfTest() {
  let failures = 0;
  const tc = tutteCoxeter();
  const tmet = metrics(tc);
  const gi = girth(tc);
  if (!(tc.n === 30 && tc.m === 45 && gi === 8 && tmet.connected && tmet.degrees.every((d) => d === 3))) {
    console.error('[self-test] FAIL Tutte-Coxeter: n=' + tc.n + ' m=' + tc.m + ' girth=' + gi);
    failures++;
  } else {
    console.log('[self-test] OK Tutte-Coxeter n=30 m=45 girth=8 3-regular');
  }
  const saved = NODE_LIMIT;
  NODE_LIMIT = 300000;
  try {
    for (const [label, base] of [['C8', cycleGraph(8)], ['C10', cycleGraph(10)], ['Q4', hypercube(4)]]) {
      const row = runCase(label + '+leaf', base);
      if (!row.verdict.startsWith('PASS')) {
        console.error('[self-test] FAIL ' + label + '+leaf verdict=' + row.verdict);
        failures++;
      } else {
        console.log('[self-test] OK ' + label + '+leaf verdict=' + row.verdict + ' tree=' + row.treeSizeResult);
      }
    }
  } finally {
    NODE_LIMIT = saved;
  }
  if (failures) { console.error('[self-test] FAIL test_induced_cages (' + failures + ' failures)'); return 1; }
  console.log('[self-test] PASS test_induced_cages');
  return 0;
}

function main() {
  const rows = [];

  /* --- Named base graphs ------------------------------------------- */
  const named = [];

  const tc = tutteCoxeter();
  {
    const met = metrics(tc);
    const gi = girth(tc);
    console.log(`[check] Tutte-Coxeter base: n=${tc.n} m=${tc.m} degrees=${[...new Set(met.degrees)]} girth=${gi} rad=${met.radius} diam=${met.diameter} connected=${met.connected}`);
    if (!(tc.n === 30 && tc.m === 45 && gi === 8 && met.connected && met.degrees.every((d) => d === 3))) {
      throw new Error('Tutte-Coxeter validation failed');
    }
  }
  named.push(['Tutte-Coxeter', tc]);
  named.push(['GP(8,3)', generalizedPetersen(8, 3)]);
  named.push(['GP(10,2)', generalizedPetersen(10, 2)]);
  named.push(['GP(10,3)', generalizedPetersen(10, 3)]);
  named.push(['GP(12,5)', generalizedPetersen(12, 5)]);
  named.push(['C6xK3 (Cartesian C6 [] K3)', cartesianProduct(cycleGraph(6), completeGraph(3))]);
  named.push(['C7xK2 (Cartesian C7 [] K2)', cartesianProduct(cycleGraph(7), completeGraph(2))]);
  named.push(['C9xK2 (Cartesian C9 [] K2)', cartesianProduct(cycleGraph(9), completeGraph(2))]);
  named.push(['P7xK2 (Cartesian P7 [] K2)', cartesianProduct(pathGraph(7), completeGraph(2))]);
  named.push(['C4xC4 (Cartesian C4 [] C4)', cartesianProduct(cycleGraph(4), cycleGraph(4))]);
  named.push(['C8', cycleGraph(8)]);
  named.push(['C10', cycleGraph(10)]);
  named.push(['Q4', hypercube(4)]);

  for (const [label, base] of named) {
    const met = metrics(base);
    if (!met.connected) throw new Error(`base graph disconnected: ${label}`);
    rows.push(runCase(`${label}+leaf`, base));
  }

  /* --- Random regular graphs + leaf -------------------------------- */
  for (let n = 12; n <= 24; n++) {
    const degrees = [];
    if (n % 2 === 0) degrees.push(3);
    degrees.push(4);
    for (const d of degrees) {
      for (let s = 0; s < RANDOM_SAMPLES; s++) {
        const seed = (12345 + n * 1000003 + d * 9176 + s * 131) >>> 0;
        const base = randomRegular(n, d, seed);
        rows.push(runCase(`Random ${d}-regular n=${n} sample=${s + 1} seed=${seed}`, base));
      }
    }
  }

  /* --- Markdown report --------------------------------------------- */
  const inScopeRows = rows.filter((r) => r.inScope);
  const fails = rows.filter((r) => r.verdict === 'FAIL');
  const failStars = rows.filter((r) => r.verdict === 'FAIL*');
  const unknowns = rows.filter((r) => r.verdict === 'UNKNOWN');
  const passes = rows.filter((r) => r.verdict === 'PASS');
  const passStars = rows.filter((r) => r.verdict === 'PASS*');

  const L = [];
  L.push('# WOWII Conjecture 84 - induced-tree tests (delta = 1 specialization)');
  L.push('');
  L.push(`Generated by \`test_induced_cages.js\` on ${new Date().toISOString()} (Node ${process.version}).`);
  L.push('');
  L.push('## Definitions');
  L.push('');
  L.push('- `tree(G) = largestInducedTreeSize(G)` = the **maximum** number of vertices of an **induced subtree** of `G`: a set `S` such that the induced subgraph `G[S]` is connected and acyclic. (This is *not* a minimum connected dominating set.)');
  L.push('- Lean Conjecture 84 states `tree(G) >= 2*rad(G)/delta(G)`. Here `delta(G)=1` (a pendant leaf was attached), so the bound tested is **`tree(G) >= 2*rad(G)`**.');
  L.push('- Per the test specification, the in-scope regime is `delta(G)=1` and `rad(G)>=4`. Rows with `rad(G)<4` are computed anyway and marked `*` (out of scope for that regime); they are not claimed as tests of the restricted statement, but the `2*rad` inequality outcome is still reported exactly.');
  L.push('');
  L.push('## Graph constructions (all rows are base graph + one pendant leaf)');
  L.push('');
  L.push('- Leaf: one new vertex (last index, `n_base`) joined only to vertex `0` of the base graph. For the named vertex-transitive bases the attachment point is immaterial; for `P7xK2` vertex `0` is a ladder corner, as documented here.');
  L.push('- Tutte-Coxeter: Levi graph between the 15 edges of `K6` and its 15 perfect matchings (edge-vertex adjacent to matching-vertex iff the edge is in the matching). Script-validated: 30 vertices, 45 edges, 3-regular, girth 8, connected (radius 4, diameter 4 before the leaf).');
  L.push('- `GP(n,k)`: generalized Petersen graph - outer `n`-cycle `u_i`, spokes `u_i-v_i`, inner edges `v_i-v_{i+k mod n}` (2n vertices).');
  L.push('- `x` product families are **Cartesian products** (`C6xK3 = C6 [] K3`, etc.): `(i,j)` adjacent to `(i\',j)` for `ii\'` an edge and to `(i,j\')` for `jj\'` an edge. The direct/tensor reading is not used (e.g. direct `C4xC4` is disconnected, unlike the connected test graphs intended).');
  L.push('- `Q4`: 4-dimensional hypercube (16 vertices, binary strings, Hamming-adjacent). `C8`, `C10`: cycles.');
  L.push(`- Random graphs: seeded connected ${''}3- or 4-regular graphs on n=12..24 vertices (configuration-model stub pairing with rejection of loops/multi-edges/disconnected outcomes), ${RANDOM_SAMPLES} samples per feasible (n,d), ` +
    'deterministic PRNG mulberry32 with `seed = 12345 + 1000003*n + 9176*d + 131*sampleIndex` (sampleIndex 0-based); the exact seed is printed in each row. A leaf is then attached at vertex 0, giving `delta=1`.');
  L.push('');
  L.push('## Algorithm (branch-and-bound, exact for the target bound)');
  L.push('');
  L.push('For target `T = 2*rad(G)` the script searches for an induced tree on at least `T` vertices and **stops at the first witness found** (include-branch first). Sets are partitioned by their least vertex (root `r` forbids all vertices `< r`). Maintains a connected induced tree `S`; a non-`S` vertex with >= 2 neighbours in `S` is forced-excluded in that branch (adding it would close a cycle); the component of `S` in `G - Forbidden` bounds any connected superset size (prune if `< T`); branching picks an eligible frontier vertex (exactly one neighbour in `S`, preferring largest expansion outside `S`, then smallest degree, then smallest index) and tries include, then exclude. Every reported witness is independently re-verified (`G[S]` connected and induced edges `= |S|-1`). If the target search exhausts without a witness, `tree(G) < T` is proven and an exact-maximum branch-and-bound is run to report the exact value. `PASS` therefore means the conjecture bound is *verified* for that graph (witness size shown; the exact maximum is not computed because of the early stop).');
  L.push('');
  L.push('## Summary');
  L.push('');
  L.push(`- Total graphs tested (base + leaf): **${rows.length}** (${named.length} named + ${rows.length - named.length} random).`);
  L.push(`- In-scope (delta=1, rad>=4): **${inScopeRows.length}** graphs - PASS: **${passes.length}**, FAIL: **${fails.length}**, UNKNOWN: **${unknowns.filter((r) => r.inScope).length}**.`);
  L.push(`- Out-of-scope (rad<4, marked *): PASS\\*: **${passStars.length}**, FAIL\\*: **${failStars.length}**.`);
  L.push(`- Counterexamples in scope (tree(G) < 2*rad(G) with delta=1, rad>=4): **${fails.length}**${fails.length ? ' - ' + fails.map((r) => r.label).join('; ') : ''}.`);
  L.push(`- Counterexamples for 2*rad even out of scope: **${failStars.length}**${failStars.length ? ' - ' + failStars.map((r) => r.label).join('; ') : ''}.`);
  L.push(`- Unknown/timeout rows: **${unknowns.length}**${unknowns.length ? ' - ' + unknowns.map((r) => r.label).join('; ') : ''}.`);
  L.push('');
  L.push('## Exact results');
  L.push('');
  L.push('Witness vertices are 0-based indices in the graph *with* the leaf appended last (leaf index = `n-1` in the `n` column). `Tree size` is the verified witness size (`>=`) when the search stopped early, or the exact maximum when the target search was exhausted.');
  L.push('');
  L.push('| # | Graph (+leaf) | n | m | delta | rad | 2*rad | scope rad>=4 | verdict | tree(G) result | witness vertices | B&B nodes | time (ms) |');
  L.push('|---:|---|---:|---:|---:|---:|---:|:---:|---|---:|---|---:|---:|');
  rows.forEach((r, i) => {
    const scope = r.inScope ? 'yes' : 'no';
    const wit = r.witness ? `[${r.witness.join(', ')}]` : 'none';
    L.push(`| ${i + 1} | ${r.label} | ${r.n} | ${r.m} | ${r.delta} | ${r.radius} | ${r.T} | ${scope} | ${r.verdict} | ${r.treeSizeResult} | ${wit} | ${r.nodes}${r.exactNodes !== null ? ' (+' + r.exactNodes + ' exact)' : ''} | ${r.ms.toFixed(1)} |`);
  });
  L.push('');
  L.push('## Reading of verdicts');
  L.push('');
  L.push('- `PASS`: in-scope graph; a verified induced tree of the shown size (>= 2*rad) was found, so `tree(G) >= 2*rad(G)` holds for that graph. Exact maximum not computed (early stop, per specification).');
  L.push('- `FAIL`: in-scope graph; exhaustive branch-and-bound found no induced tree of size >= 2*rad, and the exact maximum is reported - a counterexample to the delta=1 specialization in the rad>=4 regime.');
  L.push('- `PASS*` / `FAIL*`: same computation but `rad(G) < 4`, i.e. outside the restricted regime specified for this test.');
  L.push('- `UNKNOWN`: node/time limit hit before a witness or an exhaustive proof (none expected; would be reported here explicitly).');
  L.push('');
  L.push('All graphs above are connected with delta=1 by construction (base connected, one pendant leaf added).');
  L.push('');

  if (OUT) {
    fs.mkdirSync(path.dirname(OUT), { recursive: true });
    fs.writeFileSync(OUT, L.join('\n'), 'utf8');
    console.log(`\nWrote ${OUT} (${rows.length} rows)`);
  } else {
    console.log('\nReport not written (pass --write or --out <path>).');
  }
  console.log(`In-scope: ${inScopeRows.length}, PASS=${passes.length}, FAIL=${fails.length}, PASS*=${passStars.length}, FAIL*=${failStars.length}, UNKNOWN=${unknowns.length}`);
}

if (SELF_TEST) process.exit(runSelfTest());
main();
