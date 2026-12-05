'use strict';
/*
 * hunt_large_conj84.js  ?  Agent 1 (Large-n Counterexample Hunter)
 *
 * Numerical hunt for a counterexample to WOWII Conjecture 84 in the OPEN regime.
 *
 * Conjecture 84 (E. DeLaVina, Written on the Wall II; cf. ProofGen/Conjecture84.lean):
 *      for every finite simple connected graph G with 0 < delta(G):
 *          tree(G) >= 2 * rad(G) / delta(G)
 * In the open regime studied here
 *      delta(G) = 1   ==>   tree(G) >= 2 * rad(G).
 *
 * WOWII invariant (pinned down in this project, see search_conj84.js /
 * targeted_conj84.js / agent2_proof_strategy.md):
 *      tree(G) = order of a LARGEST INDUCED TREE
 *              = max |S| : G[S] connected AND acyclic  (Mathlib SimpleGraph.IsTree)
 *      NOT n - minFVS (largest induced forest), NOT #spanning-trees, NOT max-leaf.
 *      rad(G)  = radius = min_v eccentricity(v) (graph metric distance), connected.
 *      diam(G) = diameter = max_v eccentricity(v).
 *      delta(G)= minimum degree.
 *
 * Integer-safe test (delta=1):  margin(G) = tree(G) - 2*rad(G) >= 0  conjecture holds
 *      counterexample  <=>  margin(G) < 0
 *      tight           <=>  margin(G) == 0
 *
 * OPEN REGIME (a counterexample must lie here; equivalently diam < 2*rad - 1 is
 * excluded because a diametral induced path already forces tree >= diam+1 >= 2*rad):
 *      connected, simple, n >= 10
 *      delta(G) = 1
 *      rad(G)  >= 3
 *      diam(G) <= 2*rad(G) - 2
 *
 * Search scope:
 *   STRUCTURED DENSE-CORE + LEAF constructions, n = 10..24:
 *      Paley(prime q==1 mod 4 & Paley(9)) + leaf
 *      Kneser KG(m,k) + leaf
 *      Petersen + leaf
 *      hypercube Q_d + leaf
 *      circulant C_m(offsets) + leaf
 *      clique-blowup + leaf
 *      bipartite-with-chords + leaf
 *   LOCAL SEARCH (tabu search with simulated-annealing acceptance; also a pure
 *   simulated-annealing mode), n = 10..22, minimising energy =
 *      margin(G) + PENALTY*[!connected] + PENALTY*[delta!=1] + PENALTY*[rad<3]
 *                       + PENALTY*[diam > 2*rad-2]      (PENALTY=1000)
 *
 * tree(G) computed EXACTLY by a FAST BRANCH-AND-BOUND:
 *   induced tree built incrementally; a vertex is added iff it has EXACTLY ONE
 *   neighbour in the current tree (preserves connectedness + acyclicity);
 *   permanently-excluded vertices (>=2 neighbours already in tree) are pruned;
 *   memoisation on the chosen-set bitmask; bound size+|notInT \ excluded|;
 *   CAPPED mode stops as soon as `cap` is reached (cap used with cap=2*rad to
 *   decide margin<0 vs >=0 cheaply); EXACT mode returns the true order;
 *   fast path: a connected (n-1)-edge graph is itself a tree => tree=n.
 *   Cross-checked at startup against an independent brute-force 2^n enumerator.
 *
 * Everything is integer arithmetic. Deterministic: seeded mulberry32 PRNG.
 * No external dependencies.  n <= 24 (24-bit masks; JS 32-bit bitwise safe).
 *
 * HONESTY: finding no counterexample is NOT a proof. tree(G) is NP-hard in
 * general; we compute it exactly but only for n <= 24 and sampled graphs.
 * ----------------------------------------------------------------------------
 * Writes a full Markdown report to  team_agent1_hunt.md  in this script's dir.
 */

const fs = require('fs');
const path = require('path');

/* ------------------------------------------------------------------ *
 * Bit helpers (n <= 24 -> 32-bit masks safe; use >>>0 for unsigned)
 * ------------------------------------------------------------------ */
function popcount(x) { x = x >>> 0; let c = 0; while (x) { x &= x - 1; c++; } return c; }
function bitIndex(l) { return 31 - Math.clz32(l); }            // l is a single set bit
function bit(v) { return (1 << v) >>> 0; }

/* ------------------------------------------------------------------ *
 * Seeded PRNG (mulberry32) for reproducibility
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
 * Graph: { n, adj }  adj[v] = bitmask of neighbours
 * ------------------------------------------------------------------ */
function emptyGraph(n) { return { n, adj: new Array(n).fill(0) }; }
function addEdge(g, u, v) { if (u === v) return; g.adj[u] |= bit(v); g.adj[v] |= bit(u); }
function removeEdge(g, u, v) { g.adj[u] &= ~bit(v); g.adj[v] &= ~bit(u); }
function hasEdge(g, u, v) { return (g.adj[u] & bit(v)) !== 0; }
function cloneGraph(g) { return { n: g.n, adj: g.adj.slice() }; }
function degree(g, v) { return popcount(g.adj[v]); }
function minDegree(g) { let m = Infinity; for (let v = 0; v < g.n; v++) m = Math.min(m, degree(g, v)); return m === Infinity ? 0 : m; }
function maxDegree(g) { let m = 0; for (let v = 0; v < g.n; v++) m = Math.max(m, degree(g, v)); return m; }
function edgeCount(g) { let m = 0; for (let v = 0; v < g.n; v++) m += degree(g, v); return m >> 1; }
function edgeKey(n, u, v) { return u < v ? u * n + v : v * n + u; }

function edgeList(g) {
  const e = [];
  for (let a = 0; a < g.n; a++) for (let b = a + 1; b < g.n; b++) if (hasEdge(g, a, b)) e.push([a, b]);
  return e;
}
function adjacencyList(g) {
  const L = [];
  for (let v = 0; v < g.n; v++) {
    const nb = [];
    let a = g.adj[v];
    while (a) { const l = a & -a; a -= l; nb.push(bitIndex(l)); }
    nb.sort((x, y) => x - y);
    L.push(nb);
  }
  return L;
}
function canonicalKey(g) { return g.n + ':' + g.adj.join(','); }

/* ------------------------------------------------------------------ *
 * Connectivity + metric invariants (BFS all-pairs)
 * ------------------------------------------------------------------ */
function bfsDistances(adj, n, s) {
  const INF = 1e9; const d = new Array(n).fill(INF); d[s] = 0; const q = [s];
  for (let qi = 0; qi < q.length; qi++) {
    const v = q[qi]; let a = adj[v];
    while (a) { const l = a & -a; a -= l; const w = bitIndex(l); if (d[w] === INF) { d[w] = d[v] + 1; q.push(w); } }
  }
  return d;
}
function isConnected(g) {
  if (g.n === 0) return false;
  const d = bfsDistances(g.adj, g.n, 0);
  for (let v = 0; v < g.n; v++) if (d[v] >= 1e9) return false;
  return true;
}
function metricInfo(g) {
  const D = []; const ecc = new Array(g.n).fill(0);
  let rad = Infinity, diam = 0; const centers = [];
  for (let v = 0; v < g.n; v++) D.push(bfsDistances(g.adj, g.n, v));
  for (let v = 0; v < g.n; v++) {
    let e = 0;
    for (let w = 0; w < g.n; w++) { if (w !== v && D[v][w] < 1e9) e = Math.max(e, D[v][w]); }
    ecc[v] = e; rad = Math.min(rad, e); diam = Math.max(diam, e);
  }
  for (let v = 0; v < g.n; v++) if (ecc[v] === rad) centers.push(v);
  return { ecc, rad, diam, D, centers };
}

/* ------------------------------------------------------------------ *
 * induced-tree test: k==1 OR (induced edges == k-1 AND connected within S)
 * ------------------------------------------------------------------ */
function inducesTree(adj, n, mask, k) {
  if (k <= 0) return false;
  if (k === 1) return true;
  let e = 0; let m = mask >>> 0; let first = -1;
  while (m) { const l = m & -m; m -= l; const v = bitIndex(l); if (first < 0) first = v; e += popcount(adj[v] & mask); }
  e >>= 1;
  if (e !== k - 1) return false;
  // connectivity within mask
  let seen = bit(first); const stack = [first];
  while (stack.length) {
    const v = stack.pop(); let a = adj[v] & mask & ~seen;
    while (a) { const l = a & -a; a -= l; const w = bitIndex(l); seen |= bit(w); stack.push(w); }
  }
  return popcount(seen) === k;
}

/* ------------------------------------------------------------------ *
 * FAST BRANCH-AND-BOUND tree(G)  (exact + capped)
 *
 * Builds an induced tree incrementally. A vertex v not in T can be added
 * iff popcount(adj[v] & T) === 1 (exactly one neighbour in current tree),
 * which preserves connectedness + acyclicity. Vertices not in T with
 * popcount(adj[v] & T) >= 2 can NEVER be in an induced tree extending T
 * and are permanently excluded (bound). Memoises visited chosen-sets.
 * Returns the maximum induced-tree order; if `cap` is finite, stops as
 * soon as `cap` is reached and returns min(exact, cap).
 * ------------------------------------------------------------------ */
function maxInducedTree(g, cap) {
  const adj = g.adj, n = g.n;
  const CAP = (cap === undefined || cap === null) ? Infinity : cap;
  if (n <= 0) return 0;
  if (n === 1) return 1;
  // fast path: connected tree (n-1 edges) is itself an induced tree on n vertices
  if (edgeCount(g) === n - 1 && isConnected(g)) return Math.min(n, CAP);
  const full = (bit(n) - 1) >>> 0;
  let best = 1;
  const visited = new Set();

  // greedy lower bound from each root to seed `best`
  // (cheap; improves pruning)
  function greedyFrom(root) {
    let T = bit(root), size = 1;
    for (;;) {
      // pick any addable vertex; prefer one that does not disqualify others
      let pick = -1; let x = (full ^ T) >>> 0;
      let pickScore = -1;
      while (x) {
        const l = x & -x; x -= l; const v = bitIndex(l);
        if (popcount(adj[v] & T) === 1) {
          // score: fewest other not-in-T vertices it would disqualify
          const score = -popcount(adj[v] & ~T);
          if (pick < 0 || score > pickScore) { pick = v; pickScore = score; }
        }
      }
      if (pick < 0) break;
      T |= bit(pick); size++;
    }
    return size;
  }

  // exact search
  function rec(T, size) {
    if (size > best) { best = size; if (best >= CAP) return; }
    if (visited.has(T)) return;
    visited.add(T);
    const notT = (full ^ T) >>> 0;
    // build addable list + count permanently excluded (>=2 neighbours in T)
    const addable = [];
    let excludedCount = 0;
    let x = notT;
    while (x) {
      const l = x & -x; x -= l; const v = bitIndex(l);
      const pc = popcount(adj[v] & T);
      if (pc === 1) addable.push(v);
      else if (pc >= 2) excludedCount++;
    }
    // bound: size + vertices that could still join (not in T, not permanently excluded)
    // safe: currently-excluded (>=2 neighbours in T) stays excluded; final <= n - excludedCount
    const bound = size + (n - size - excludedCount);
    if (bound <= best) return;
    // order addable: try vertices that disqualify fewest others first
    addable.sort((a, b) => popcount(adj[a] & notT) - popcount(adj[b] & notT));
    for (let i = 0; i < addable.length; i++) {
      const v = addable[i];
      rec(T | bit(v), size + 1);
      if (best >= CAP) return;
    }
  }

  // seed best via greedy from every root, then run exact search from each root
  for (let r = 0; r < n; r++) {
    const g = greedyFrom(r);
    if (g > best) { best = g; if (best >= CAP) return Math.min(best, CAP); }
  }
  for (let r = 0; r < n; r++) {
    rec(bit(r), 1);
    if (best >= CAP) break;
  }
  return Math.min(best, CAP);
}

/* independent brute-force reference (separate implementation; self-test only) */
function maxInducedTreeBrute(adj, n) {
  const full = (bit(n) - 1) >>> 0; let best = 1;
  for (let s = 1; s <= full; s++) { const k = popcount(s); if (k > best && inducesTree(adj, n, s >>> 0, k)) best = k; }
  return best;
}

/* ------------------------------------------------------------------ *
 * Evaluation + open-regime test
 * ------------------------------------------------------------------ */
function evaluate(g, capForTree) {
  const connected = isConnected(g);
  const delta = minDegree(g);
  if (!connected) return { connected: false, delta, rad: Infinity, diam: Infinity, tree: 0, margin: -Infinity, marginCapped: -Infinity, inScope: false, inHard: false, n: g.n, adj: g.adj.slice() };
  const { rad, diam } = metricInfo(g);
  const cap = capForTree === undefined ? Infinity : capForTree;   // Infinity => exact
  const tree = maxInducedTree(g, cap);
  const margin = tree - 2 * rad;                                 // exact only when cap===Infinity
  const inScope = (delta === 1 && rad >= 3);
  const inHard = inScope && (diam <= 2 * rad - 2);
  return { connected, delta, rad, diam, tree, margin, n: g.n, adj: g.adj.slice(), inScope, inHard, maxDegree: maxDegree(g), m: edgeCount(g) };
}

/* FAST evaluation for local search: tree capped at 2*rad. */
const PENALTY = 1000;
function evalFast(g) {
  const connected = isConnected(g);
  const delta = minDegree(g);
  if (!connected) return { connected: false, delta, rad: Infinity, diam: Infinity, treeCapped: 0, marginCapped: -Infinity, violations: 3, energy: PENALTY * 3 + 1e6, feasible: false };
  const { rad, diam } = metricInfo(g);
  const need = 2 * rad;
  const treeCapped = maxInducedTree(g, need);                    // min(tree, 2rad)
  const marginCapped = treeCapped - need;                        // <=0 ; <0 => counterexample
  const vDelta = delta === 1 ? 0 : 1;
  const vRad = rad >= 3 ? 0 : 1;
  const vDiam = diam <= 2 * rad - 2 ? 0 : 1;
  const violations = vDelta + vRad + vDiam;
  const feasible = violations === 0;
  const energy = marginCapped + PENALTY * violations;
  return { connected, delta, rad, diam, treeCapped, marginCapped, violations, energy, feasible };
}

/* ------------------------------------------------------------------ *
 * GRAPH CONSTRUCTIONS  (dense core + leaf)
 * ------------------------------------------------------------------ */
function completeGraph(k) { const g = emptyGraph(k); for (let u = 0; u < k; u++) for (let v = u + 1; v < k; v++) addEdge(g, u, v); return g; }
function cycleGraph(k) { const g = emptyGraph(k); if (k < 3) return g; for (let v = 0; v < k; v++) addEdge(g, v, (v + 1) % k); return g; }
function pathGraph(k) { const g = emptyGraph(k); for (let v = 0; v + 1 < k; v++) addEdge(g, v, v + 1); return g; }
function starGraph(k) { const g = emptyGraph(k); for (let v = 1; v < k; v++) addEdge(g, 0, v); return g; }
function completeBipartite(a, b) { const g = emptyGraph(a + b); for (let u = 0; u < a; u++) for (let v = 0; v < b; v++) addEdge(g, u, a + v); return g; }
function addLeaf(g, attach) { const g2 = emptyGraph(g.n + 1); for (let v = 0; v < g.n; v++) g2.adj[v] = g.adj[v]; addEdge(g2, g.n, attach); return g2; }

function petersenGraph() {
  const g = emptyGraph(10);
  for (let i = 0; i < 5; i++) { addEdge(g, i, (i + 1) % 5); addEdge(g, 5 + i, 5 + ((i + 2) % 5)); addEdge(g, i, 5 + i); }
  return g;
}
function hypercubeGraph(d) { const n = 1 << d; const g = emptyGraph(n); for (let v = 0; v < n; v++) for (let k = 0; k < d; k++) { const w = v ^ (1 << k); if (v < w) addEdge(g, v, w); } return g; }
function circulantGraph(m, offsets) { const g = emptyGraph(m); for (let v = 0; v < m; v++) for (const s of offsets) { const w = ((v + s) % m + m) % m; if (v !== w) addEdge(g, v, w); } return g; }

/* clique blow-up: replace vertex i of H by clique of size sizes[i]; edges between blocks iff H edge */
function cliqueBlowup(H, sizes) {
  const blocks = []; let total = 0;
  for (let i = 0; i < H.n; i++) { blocks.push({ start: total, size: sizes[i] }); total += sizes[i]; }
  const g = emptyGraph(total);
  for (const b of blocks) for (let u = b.start; u < b.start + b.size; u++) for (let v = u + 1; v < b.start + b.size; v++) addEdge(g, u, v);
  for (let i = 0; i < H.n; i++) for (let j = i + 1; j < H.n; j++) {
    if (!hasEdge(H, i, j)) continue;
    const Bi = blocks[i], Bj = blocks[j];
    for (let u = Bi.start; u < Bi.start + Bi.size; u++) for (let v = Bj.start; v < Bj.start + Bj.size; v++) addEdge(g, u, v);
  }
  return g;
}

/* ----------------------- Paley ----------------------- */
function isPrime(x) { if (x < 2) return false; if (x % 2 === 0) return x === 2; for (let d = 3; d * d <= x; d += 2) if (x % d === 0) return false; return true; }
function quadraticResiduesModPrime(q) { const R = new Set(); for (let x = 1; x < q; x++) R.add((x * x) % q); return R; }
/* Paley graph for PRIME q == 1 (mod 4): vertices Z_q; edge i~j iff (i-j) is a nonzero square. */
function paleyPrime(q) {
  if (!isPrime(q) || q % 4 !== 1) return null;
  const R = quadraticResiduesModPrime(q); const g = emptyGraph(q);
  for (let i = 0; i < q; i++) for (let j = i + 1; j < q; j++) { const diff = ((i - j) % q + q) % q; if (R.has(diff)) addEdge(g, i, j); }
  return g;
}
/* Paley(9): GF(9) = GF(3)[x]/(x^2+1); elements a+bx; edge u~v iff u-v in (GF(9)*)^2. */
function paley9() {
  // elements indexed 0..8 as (a + 3*b) representing a + b*x, a,b in GF(3)
  const elems = []; for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) elems.push([a, b]);
  const idx = (a, b) => (((a % 3) + 3) % 3) + 3 * (((b % 3) + 3) % 3);
  const add = (p, r) => idx(p[0] + r[0], p[1] + r[1]);
  const neg = (p) => [(3 - p[0]) % 3, (3 - p[1]) % 3];       // negated ELEMENT pair (not index)
  const mul = (p, r) => { // (a+bx)(c+dx)= ac + (ad+bc)x + bd x^2 ; x^2=-1=2 mod3
    const a = p[0], b = p[1], c = r[0], d = r[1];
    const re = (a * c + 2 * b * d) % 3;                 // ac + bd*x^2 = ac - bd
    const im = (a * d + b * c) % 3;
    return idx((re + 3) % 3, (im + 3) % 3);
  };
  const sub = (p, r) => add(p, neg(r));
  // squares in GF(9)*
  const squares = new Set();
  for (let i = 1; i < 9; i++) squares.add(mul(elems[i], elems[i]));
  const g = emptyGraph(9);
  for (let i = 0; i < 9; i++) for (let j = i + 1; j < 9; j++) { if (squares.has(sub(elems[i], elems[j]))) addEdge(g, i, j); }
  return g;
}

/* ----------------------- Kneser ----------------------- */
function kSubsets(m, k, start, cur, out) {
  if (cur.length === k) { out.push(cur.slice()); return; }
  for (let x = start; x <= m - (k - cur.length); x++) { cur.push(x); kSubsets(m, k, x + 1, cur, out); cur.pop(); }
}
function kneserGraph(m, k) {
  const subs = []; kSubsets(m, k, 0, [], subs);
  const g = emptyGraph(subs.length);
  for (let i = 0; i < subs.length; i++) for (let j = i + 1; j < subs.length; j++) {
    const A = subs[i], B = subs[j]; let disjoint = true;
    for (const x of A) if (B.includes(x)) { disjoint = false; break; }
    if (disjoint) addEdge(g, i, j);
  }
  return g;
}

/* --------------- bipartite-with-chords + leaf --------------- */
function bipartiteWithChords(nCore, pCross, pChord, rng, attachRng) {
  // two parts A=0..a-1, B=a..nCore-1 ; guaranteed connected bipartite skeleton + random chords inside parts
  const a = Math.max(1, Math.floor(nCore / 2)); const b = nCore - a;
  const g = emptyGraph(nCore);
  // connected skeleton: cycle alternating if possible + tree
  // start: connect B_i to A_{i mod a} and A_{(i+1) mod a}
  for (let i = 0; i < b; i++) { addEdge(g, a + i, i % a); if (a > 1) addEdge(g, a + i, (i + 1) % a); }
  // ensure A vertices connected via B skeleton; add spanning edges
  for (let i = 0; i < a; i++) if (degree(g, i) === 0) addEdge(g, i, a + (i % Math.max(1, b)));
  // random cross edges
  for (let u = 0; u < a; u++) for (let v = a; v < nCore; v++) if (!hasEdge(g, u, v) && rng() < pCross) addEdge(g, u, v);
  // random chords inside A and inside B
  for (let u = 0; u < a; u++) for (let v = u + 1; v < a; v++) if (rng() < pChord) addEdge(g, u, v);
  for (let u = a; u < nCore; u++) for (let v = u + 1; v < nCore; v++) if (rng() < pChord) addEdge(g, u, v);
  // connectivity fix: if disconnected, add edges from isolated to vertex 0
  if (!isConnected(g)) { for (let v = 0; v < nCore; v++) if (!isConnected(g)) addEdge(g, v, 0); }
  return g;
}

/* ------------------------------------------------------------------ *
 * Structured dense-core + leaf constructions for total n
 * ------------------------------------------------------------------ */
function* targetedConstructions(n, rng) {
  const baseTarget = n - 1;              // core size; +1 leaf => n
  const seen = new Set();
  function* emit(name, core) {
    if (core.n + 1 !== n) return;
    // attach leaf to a few different core vertices (structure + variants)
    const attaches = new Set([0, core.n - 1, Math.floor(core.n / 2)]);
    for (const attach of attaches) {
      if (attach < 0 || attach >= core.n) continue;
      const g = addLeaf(core, attach);
      const key = canonicalKey(g);
      if (seen.has(key)) continue; seen.add(key);
      yield { name: `${name}+leaf@${attach}`, g };
    }
  }

  /* ---- Paley + leaf ---- */
  for (let q = 5; q <= baseTarget; q++) {
    const P = paleyPrime(q);
    if (P && P.n === baseTarget) yield* emit(`Paley(${q})`, P);
  }
  if (baseTarget === 9) yield* emit('Paley(9)', paley9());
  // Paley + leaf even if core size < baseTarget can't reach n; Paley core size must equal baseTarget. (Paley is dense; leaf adds 1.)
  // also allow Paley core smaller than baseTarget by... no: total must equal n. Paley(q)+leaf => n=q+1.

  /* ---- Kneser + leaf ---- */
  const kneserSeen = new Set();
  for (let m = 3; m <= 12; m++) for (let k = 1; k <= Math.floor((m - 1) / 2); k++) {
    const K = kneserGraph(m, k);
    if (K.n !== baseTarget) continue;
    const key = canonicalKey(K); if (kneserSeen.has(key)) continue; kneserSeen.add(key);
    yield* emit(`Kneser(${m},${k})`, K);
  }

  /* ---- Petersen + leaf ---- */
  if (baseTarget === 10) { const P = petersenGraph(); for (let attach = 0; attach < 10; attach++) { const g = addLeaf(P, attach); const key = canonicalKey(g); if (!seen.has(key)) { seen.add(key); yield { name: `Petersen+leaf@${attach}`, g }; } } }

  /* ---- hypercube + leaf ---- */
  for (let d = 1; d <= 5; d++) { const Q = hypercubeGraph(d); if (Q.n === baseTarget) yield* emit(`Q${d}`, Q); }

  /* ---- circulant + leaf ---- */
  {
    const m = baseTarget;
    if (m >= 3) {
      const offsetSets = [[1], [1, 2], [1, 2, 3], [1, 3], [2], [1, 2, 3, 4], [1, 2, 4], [1, 4]];
      for (let s = 1; s <= Math.floor((m - 1) / 2); s++) offsetSets.push([s]);
      const seenC = new Set();
      for (let offs of offsetSets) {
        const cleaned = [...new Set(offs.filter(s => s >= 1 && s <= m - 1))];
        if (cleaned.length === 0) continue;
        const key = cleaned.join(','); if (seenC.has(key)) continue; seenC.add(key);
        yield* emit(`circulant(m=${m},[${key}])`, circulantGraph(m, cleaned));
      }
    }
  }

  /* ---- clique-blowup + leaf ---- */
  {
    const bases = [];
    for (let k = 1; k <= baseTarget; k++) bases.push({ name: `K${k}`, g: completeGraph(k) });
    for (let k = 3; k <= baseTarget; k++) bases.push({ name: `C${k}`, g: cycleGraph(k) });
    for (let k = 2; k <= baseTarget; k++) bases.push({ name: `P${k}`, g: pathGraph(k) });
    for (let k = 2; k <= baseTarget; k++) bases.push({ name: `star${k}`, g: starGraph(k) });
    for (let a = 1; a <= baseTarget; a++) for (let b = 1; b <= baseTarget; b++) if (a + b <= baseTarget) bases.push({ name: `K${a},${b}`, g: completeBipartite(a, b) });
    bases.push({ name: 'Petersen', g: petersenGraph() });
    for (let d = 1; d <= 4; d++) bases.push({ name: `Q${d}`, g: hypercubeGraph(d) });
    // uniform blowup: total base*size = baseTarget
    for (const { name, g: H } of bases) {
      const m = H.n; if (m < 1 || baseTarget % m !== 0) continue;
      const s = baseTarget / m; if (s < 1) continue;
      const blow = cliqueBlowup(H, new Array(m).fill(s));
      yield* emit(`cliqueBlowup(${name},s=${s})`, blow);
    }
    // single-vertex blowup
    for (const { name, g: H } of bases) {
      for (let s = 2; s <= baseTarget - (H.n - 1); s++) {
        if (H.n - 1 + s !== baseTarget) continue;
        const sizes = new Array(H.n).fill(1); sizes[0] = s;
        yield* emit(`singleBlowup(${name},s=${s})`, cliqueBlowup(H, sizes));
      }
    }
  }

  /* ---- bipartite-with-chords + leaf ---- */
  {
    // deterministic variants + rng variants; core size = baseTarget
    const variants = [
      { pCross: 0.0, pChord: 0.0 }, { pCross: 0.2, pChord: 0.1 }, { pCross: 0.4, pChord: 0.1 },
      { pCross: 0.1, pChord: 0.3 }, { pCross: 0.3, pChord: 0.3 }, { pCross: 0.5, pChord: 0.2 },
    ];
    for (let i = 0; i < variants.length; i++) {
      const v = variants[i];
      const core = bipartiteWithChords(baseTarget, v.pCross, v.pChord, rng, rng);
      // relabel-safe dedup; total n check inside emit
      // name uses index
      if (core.n !== baseTarget) continue;
      const g = addLeaf(core, 0); const key = canonicalKey(g); if (seen.has(key)) continue; seen.add(key);
      // also attach variants
      yield { name: `bipartiteChords(cross=${v.pCross},chord=${v.pChord},i=${i})+leaf@0`, g };
      const g2 = addLeaf(core, core.n - 1); const key2 = canonicalKey(g2); if (!seen.has(key2)) { seen.add(key2); yield { name: `bipartiteChords(cross=${v.pCross},chord=${v.pChord},i=${i})+leaf@${core.n - 1}`, g: g2 }; }
    }
  }
}

/* ------------------------------------------------------------------ *
 * Random connected delta=1 graph (uniform-ish tree + extra core edges; forced pendant leaf)
 * ------------------------------------------------------------------ */
function randomPruferTree(k, rng) {
  const adj = emptyGraph(k); if (k <= 1) return adj; if (k === 2) { addEdge(adj, 0, 1); return adj; }
  const prufer = []; for (let i = 0; i < k - 2; i++) prufer.push(Math.floor(rng() * k));
  const deg = new Array(k).fill(1); for (const p of prufer) deg[p]++;
  const leaves = []; for (let v = 0; v < k; v++) if (deg[v] === 1) leaves.push(v);
  for (const p of prufer) { leaves.sort((a, b) => a - b); const leaf = leaves.shift(); addEdge(adj, leaf, p); deg[leaf]--; deg[p]--; if (deg[p] === 1) leaves.push(p); }
  leaves.sort((a, b) => a - b); addEdge(adj, leaves[0], leaves[1]); return adj;
}
function randomConnectedDelta1(n, rng, pExtra = 0.4) {
  const core = n - 1; const g = emptyGraph(n);
  const tree = randomPruferTree(core, rng);
  for (let v = 0; v < core; v++) g.adj[v] = tree.adj[v];
  const x = n - 1; addEdge(g, x, Math.floor(rng() * core));   // forced pendant leaf -> delta=1
  for (let a = 0; a < core; a++) for (let b = a + 1; b < core; b++) if (!hasEdge(g, a, b) && rng() < pExtra) addEdge(g, a, b);
  return g;
}
function randomConnected(n, p, rng) { const g = emptyGraph(n); for (let v = 1; v < n; v++) { const u = Math.floor(rng() * v); addEdge(g, u, v); } for (let u = 0; u < n; u++) for (let v = u + 1; v < n; v++) if (!hasEdge(g, u, v) && rng() < p) addEdge(g, u, v); return g; }

/* ------------------------------------------------------------------ *
 * Tabu search / simulated annealing on margin
 * ------------------------------------------------------------------ */
function toggleKey(g, key) { const n = g.n; const u = Math.floor(key / n); const v = key % n; if (hasEdge(g, u, v)) removeEdge(g, u, v); else addEdge(g, u, v); }

function tabuSearch(n, rng, opts = {}) {
  const STEPS = opts.steps ?? 3000;
  const TENURE = opts.tenure ?? Math.max(5, Math.floor(Math.sqrt(n)));
  const CAND = opts.candidates ?? 16;
  const T0 = opts.T0 ?? 4.0, T1 = opts.T1 ?? 0.02;
  const seedGraphs = opts.seedGraphs ?? null;
  // start
  let cur;
  if (seedGraphs && seedGraphs.length && rng() < 0.5) cur = cloneGraph(seedGraphs[Math.floor(rng() * seedGraphs.length)]);
  else cur = randomConnectedDelta1(n, rng, opts.p ?? 0.4);
  if (cur.n !== n) cur = randomConnectedDelta1(n, rng, opts.p ?? 0.4);
  let curE = evalFast(cur).energy;
  let bestFeasibleMarginCapped = Infinity, bestFeasible = null;
  let bestAnyMarginCapped = Infinity, bestAny = null;
  const tabu = new Map(); // key -> expiry iteration
  const n2 = n * (n - 1) / 2;

  function consider(g, ev) {
    if (ev.marginCapped < bestAnyMarginCapped) { bestAnyMarginCapped = ev.marginCapped; bestAny = cloneGraph(g); }
    if (ev.feasible) { const exactM = maxInducedTree(g, Infinity) - 2 * ev.rad; if (exactM < bestFeasibleMarginCapped) { bestFeasibleMarginCapped = exactM; bestFeasible = cloneGraph(g); } }
  }
  consider(cur, evalFast(cur));

  for (let it = 0; it < STEPS; it++) {
    const T = T0 * Math.pow(T1 / T0, it / Math.max(1, STEPS - 1));
    let bestCand = null, bestCandE = Infinity, bestCandKey = -1;
    for (let c = 0; c < CAND; c++) {
      // random unordered pair
      const u = Math.floor(rng() * n); let v = Math.floor(rng() * (n - 1)); if (v >= u) v++;
      const a = Math.min(u, v), b = Math.max(u, v); const key = a * n + b;
      const was = hasEdge(cur, a, b);
      // toggle on cur
      if (was) removeEdge(cur, a, b); else addEdge(cur, a, b);
      if (!isConnected(cur)) { if (was) addEdge(cur, a, b); else removeEdge(cur, a, b); continue; }
      const ev = evalFast(cur); const e = ev.energy;
      // revert for candidate evaluation
      if (was) addEdge(cur, a, b); else removeEdge(cur, a, b);
      const expiry = tabu.get(key) || 0;
      const tabuActive = expiry > it;
      // aspiration: allow tabu move if it beats best-ever feasible
      const bestRef = (bestFeasibleMarginCapped === Infinity) ? bestAnyMarginCapped : bestFeasibleMarginCapped;
      const aspiration = e < bestRef - 1e-9;
      if (tabuActive && !aspiration) continue;
      if (e < bestCandE) { bestCandE = e; bestCandKey = key; }
    }
    if (bestCandKey < 0) {
      // no candidate: random kick (connected-preserving)
      for (let tries = 0; tries < 20 && bestCandKey < 0; tries++) {
        const u = Math.floor(rng() * n); let v = Math.floor(rng() * (n - 1)); if (v >= u) v++;
        const a = Math.min(u, v), b = Math.max(u, v); const key = a * n + b; const was = hasEdge(cur, a, b);
        if (was) removeEdge(cur, a, b); else addEdge(cur, a, b);
        if (!isConnected(cur)) { if (was) addEdge(cur, a, b); else removeEdge(cur, a, b); continue; }
        // keep applied
        bestCandKey = key; bestCandE = evalFast(cur).energy; curE = bestCandE; tabu.set(key, it + TENURE); consider(cur, evalFast(cur));
        break;
      }
      continue;
    }
    // acceptance: tabu best candidate; SA-style Metropolis on energy delta
    const dE = bestCandE - curE;
    const accept = dE <= 0 || rng() < Math.exp(-dE / Math.max(1e-9, T));
    if (accept) {
      toggleKey(cur, bestCandKey); curE = bestCandE; tabu.set(bestCandKey, it + TENURE);
      consider(cur, evalFast(cur));
    } else {
      // still allow occasional sideways move to escape; mark tabu
      tabu.set(bestCandKey, it + TENURE);
    }
  }
  return { n, steps: STEPS, bestFeasibleMarginCapped, bestFeasible, bestAnyMarginCapped, bestAny };
}

function simulatedAnnealing(n, rng, opts = {}) {
  const STEPS = opts.steps ?? 3000, T0 = opts.T0 ?? 4.0, T1 = opts.T1 ?? 0.02;
  let cur = randomConnectedDelta1(n, rng, opts.p ?? 0.4); let curE = evalFast(cur).energy;
  let bestFeasibleMarginCapped = Infinity, bestFeasible = null;
  let bestAnyMarginCapped = Infinity, bestAny = null;
  function consider(g, ev) { if (ev.marginCapped < bestAnyMarginCapped) { bestAnyMarginCapped = ev.marginCapped; bestAny = cloneGraph(g); } if (ev.feasible) { const exactM = maxInducedTree(g, Infinity) - 2 * ev.rad; if (exactM < bestFeasibleMarginCapped) { bestFeasibleMarginCapped = exactM; bestFeasible = cloneGraph(g); } } }
  consider(cur, evalFast(cur));
  for (let it = 0; it < STEPS; it++) {
    const T = T0 * Math.pow(T1 / T0, it / Math.max(1, STEPS - 1));
    const u = Math.floor(rng() * n); let v = Math.floor(rng() * (n - 1)); if (v >= u) v++; const a = Math.min(u, v), b = Math.max(u, v); const was = hasEdge(cur, a, b);
    if (was) removeEdge(cur, a, b); else addEdge(cur, a, b);
    if (!isConnected(cur)) { if (was) addEdge(cur, a, b); else removeEdge(cur, a, b); continue; }
    const ev = evalFast(cur); const dE = ev.energy - curE;
    if (dE <= 0 || rng() < Math.exp(-dE / Math.max(1e-9, T))) { curE = ev.energy; consider(cur, ev); }
    else { if (was) addEdge(cur, a, b); else removeEdge(cur, a, b); }
  }
  return { n, steps: STEPS, bestFeasibleMarginCapped, bestFeasible, bestAnyMarginCapped, bestAny };
}

/* ------------------------------------------------------------------ *
 * Independent re-verification of a claimed graph (exact, fresh recompute)
 * ------------------------------------------------------------------ */
function verifyGraph(adj, n) {
  const g = { n, adj: adj.slice() };
  const connected = isConnected(g); const delta = minDegree(g);
  const { rad, diam } = connected ? metricInfo(g) : { rad: Infinity, diam: Infinity };
  // exact tree via B&B AND independent brute force (n<=20) for cross-check
  const treeBnB = maxInducedTree(g, Infinity);
  let treeBrute = null;
  if (n <= 20) treeBrute = maxInducedTreeBrute(g.adj, n);
  const margin = treeBnB - 2 * rad;
  const inRegime = connected && delta === 1 && rad >= 3 && diam <= 2 * rad - 2;
  return {
    n, connected, delta, rad, diam, tree: treeBnB, treeBrute, treeCrosscheckOK: (treeBrute === null || treeBrute === treeBnB),
    margin, counterexample: inRegime && margin < 0, tight: inRegime && margin === 0, inRegime,
    m: edgeCount(g), maxDegree: maxDegree(g),
    adjacencyList: adjacencyList(g), edgeList: edgeList(g),
  };
}

/* ------------------------------------------------------------------ *
 * Reporting accumulator
 * ------------------------------------------------------------------ */
const transcript = [];
function log(s = '') { transcript.push(s); console.log(s); }
function fmtEdges(g) { return edgeList(g).map(e => `(${e[0]},${e[1]})`).join(' '); }
function fmtAdjList(g) { return adjacencyList(g).map((nb, v) => `  ${v}: [${nb.join(', ')}]`).join('\n'); }
function fmtGraphLine(info) {
  return `n=${info.n} m=${info.m ?? info.edgeList?.length ?? '?'} tree=${info.tree} rad=${info.rad} diam=${info.diam} delta=${info.delta} Delta=${info.maxDegree ?? '?'} margin=${info.margin} edges=[${(info.edgeList || []).map(e => e.join(',')).join(';')}]`;
}

/* ------------------------------------------------------------------ *
 * Self-tests (honesty: verify checkers against knowns + brute force)
 * ------------------------------------------------------------------ */
function selfTest() {
  const out = []; const rng = mulberry32(12345);
  // (1) B&B vs independent brute force, random graphs n<=10, + cap-mode check
  let ok = true, okCap = true; const trials = 300;
  for (let t = 0; t < trials; t++) {
    const n = 1 + Math.floor(rng() * 10); const g = emptyGraph(n);
    for (let u = 0; u < n; u++) for (let v = u + 1; v < n; v++) if (rng() < 0.5) addEdge(g, u, v);
    const exact = maxInducedTree(g, Infinity); const brute = maxInducedTreeBrute(g.adj, n);
    if (exact !== brute) { ok = false; out.push(`  MISMATCH exact n=${n} bnb=${exact} brute=${brute} adj=${g.adj.join(',')}`); break; }
    for (const cap of [1, 2, 3, 4, 5, 7, n]) { const c = maxInducedTree(g, cap); if (c !== Math.min(exact, cap)) { okCap = false; out.push(`  CAP MISMATCH n=${n} cap=${cap} got=${c} want=${Math.min(exact, cap)}`); break; } }
  }
  out.push(`[selftest] B&B maxInducedTree(exact) == brute 2^n on ${trials} random n<=10: ${ok ? 'OK' : 'FAILED'}`);
  out.push(`[selftest] B&B maxInducedTree(capped) == min(exact,cap): ${okCap ? 'OK' : 'FAILED'}`);
  // (2) known induced-tree orders
  const checks = [
    ['K5', completeGraph(5), 2], ['K2', completeGraph(2), 2], ['K1', completeGraph(1), 1],
    ['C4', cycleGraph(4), 3], ['C5', cycleGraph(5), 4], ['C6', cycleGraph(6), 5], ['C24', cycleGraph(24), 23],
    ['P6', pathGraph(6), 6], ['P24', pathGraph(24), 24], ['star5', starGraph(5), 5],
    ['Petersen', petersenGraph(), maxInducedTreeBrute(petersenGraph().adj, 10)],
    ['Q3', hypercubeGraph(3), maxInducedTreeBrute(hypercubeGraph(3).adj, 8)],
    ['K3,3', completeBipartite(3, 3), 4], ['K12,12', completeBipartite(12, 12), 13],
  ];
  for (const [name, g, want] of checks) { const got = maxInducedTree(g, Infinity); out.push(`[selftest] tree(${name})=${got} want=${want} ${got === want ? 'OK' : 'FAILED'}`); }
  // (3) known metrics
  const mchecks = [
    ['Petersen', petersenGraph(), 2, 2], ['Q3', hypercubeGraph(3), 3, 3], ['Q4', hypercubeGraph(4), 4, 4],
    ['C5', cycleGraph(5), 2, 2], ['C6', cycleGraph(6), 3, 3], ['C24', cycleGraph(24), 12, 12],
    ['P6', pathGraph(6), 3, 5], ['star5', starGraph(5), 1, 2], ['K5', completeGraph(5), 1, 1], ['K3,3', completeBipartite(3, 3), 2, 2],
  ];
  for (const [name, g, wr, wd] of mchecks) { const { rad, diam } = metricInfo(g); out.push(`[selftest] metric ${name} rad=${rad} diam=${diam} want=${wr}/${wd} ${rad === wr && diam === wd && isConnected(g) ? 'OK' : 'FAILED'}`); }
  // (4) Paley / Kneser sanity
  { const p13 = paleyPrime(13); const { rad, diam } = metricInfo(p13); out.push(`[selftest] Paley(13) n=${p13.n} rad=${rad} diam=${diam} regular-deg=${degree(p13, 0)} ${p13.n === 13 && rad === 2 && diam === 2 ? 'OK' : 'CHECK'}`); }
  { const p9 = paley9(); const { rad, diam } = metricInfo(p9); out.push(`[selftest] Paley(9) n=${p9.n} rad=${rad} diam=${diam} deg=${degree(p9, 0)} ${p9.n === 9 && rad === 2 && diam === 2 && degree(p9, 0) === 4 ? 'OK' : 'CHECK'}`); }
  { const kg = kneserGraph(5, 2); const { rad, diam } = metricInfo(kg); out.push(`[selftest] Kneser(5,2)=Petersen n=${kg.n} rad=${rad} diam=${diam} ${kg.n === 10 && rad === 2 && diam === 2 ? 'OK' : 'CHECK'}`); }
  // (5) automatic case: diam>=2r-1 => margin>=0 ; rad<=2 => margin>=0 (sampled)
  let autoOK = true, autoN = 0, smallOK = true, smallN = 0;
  for (let t = 0; t < 400; t++) {
    const n = 4 + Math.floor(rng() * 16); const g = randomConnected(n, 0.3, rng); const ev = evaluate(g, Infinity);
    if (!ev.connected) continue;
    if (ev.diam >= 2 * ev.rad - 1) { autoN++; if (ev.margin < 0) { autoOK = false; break; } }
    if (ev.delta === 1 && ev.rad <= 2) { smallN++; if (ev.margin < 0) { smallOK = false; break; } }
  }
  out.push(`[selftest] diam>=2r-1 => tree>=2r on ${autoN} sampled: ${autoOK ? 'OK' : 'FAILED'}`);
  out.push(`[selftest] delta=1 & rad<=2 => tree>=2r on ${smallN} sampled: ${smallOK ? 'OK' : 'FAILED'}`);
  return out.join('\n');
}

/* ------------------------------------------------------------------ *
 * MAIN
 * ------------------------------------------------------------------ */
function main() {
  const t0 = Date.now();
  const N_MIN_STRUCT = 10, N_MAX_STRUCT = 24;   // structured constructions
  const N_MIN_SEARCH = 10, N_MAX_SEARCH = 22;   // tabu / annealing
  const STEPS = Number(process.env.STEPS || 3000);
  const RESTARTS = Number(process.env.RESTARTS || 5);
  const TENURE = Number(process.env.TENURE || 0); // 0 => sqrt(n)
  const SEED = Number(process.env.SEED || 0xC0FFEE84);

  log('# WOWII Conjecture 84 ? Agent 1 Large-n Counterexample Hunt');
  log('');
  log('**Conjecture.** For every finite simple **connected** graph `G` with `0 < d(G)`,');
  log('`tree(G) >= 2 * rad(G) / d(G)`. In the open regime `d(G)=1` this reduces to **`tree(G) >= 2*rad(G)`**.');
  log('');
  log('**`tree(G)`** (WOWII invariant, pinned down in this project): **order of a largest induced tree**');
  log('`= max |S| : G[S] connected AND acyclic` (Mathlib `SimpleGraph.IsTree`). Not `n-minFVS`, not #spanning-trees, not max-leaf.');
  log('**`rad(G)`** = radius = `min_v ecc(v)`; **`diam(G)`** = `max_v ecc(v)`; **`d(G)`** = min degree; connected simple graph.');
  log('');
  log('**Integer-safe test.** `margin(G) = tree(G) - 2*rad(G)`. Conjecture holds iff `margin >= 0`.');
  log('**Counterexample** iff `margin < 0`. **Tight** iff `margin == 0`. All integer arithmetic.');
  log('');
  log('**Open regime (counterexample must satisfy; `diam = 2r-1` is excluded because a diametral induced path forces `tree = diam+1 = 2r`):**');
  log('`connected AND n >= 10 AND delta(G)=1 AND rad(G) >= 3 AND diam(G) <= 2*rad(G) - 2`.');
  log('');
  log(`**Scope.** Structured dense-core+leaf constructions n=${N_MIN_STRUCT}..${N_MAX_STRUCT}; tabu/SA n=${N_MIN_SEARCH}..${N_MAX_SEARCH}.`);
  log('');
  log('**tree(G) algorithm.** Fast exact branch-and-bound (see header). Capped mode `cap=2*rad` decides `margin<0` vs `margin=0`;');
  log('exact mode returns true order. Connected `(n-1)`-edge fast path. Memoised. Cross-checked vs independent brute-force `2^n`.');
  log('');
  log('**Local search.** Tabu search (random edge toggle preserving connectivity; tabu list on edge key; tenure `sqrt(n)`;');
  log('aspiration; best-non-tabu candidate sample; simulated-annealing Metropolis acceptance; geometric cooling `T0=4->T1=0.02`),');
  log('energy `= marginCapped + 1000*[!connected] + 1000*[delta!=1] + 1000*[rad<3] + 1000*[diam>2rad-2]`; minimising.');
  log(`Params: STEPS=${STEPS} RESTARTS=${RESTARTS} SEED=${SEED}. Deterministic seeded mulberry32.`);
  log('');

  /* ---- self-tests ---- */
  log('## Self-tests'); log(''); log('```text'); log(selfTest()); log('```'); log('');

  /* ---- global trackers ---- */
  let totalConsidered = 0, totalScope = 0, totalHard = 0;
  let minMargin = Infinity, minMarginInfo = null;             // over regime
  let minMarginStruct = Infinity, minMarginStructInfo = null;
  const tight = new Map();                                    // canonical key -> info (margin==0, regime)
  const counterexamples = [];                                 // margin<0 regime, verified
  const perN = {};                                            // n -> {min, info}
  function noteN(n, info) { if (!perN[n] || info.margin < perN[n].margin) perN[n] = { margin: info.margin, info }; }

  /* cheap regime pre-filter (connectivity + degree + metrics; NO tree computation) */
  function regimeOf(g) {
    if (!isConnected(g)) return null;
    const delta = minDegree(g);
    if (delta !== 1) return { inScope: false, inHard: false, connected: true, delta };
    const { rad, diam } = metricInfo(g);
    const inScope = rad >= 3;
    const inHard = inScope && (diam <= 2 * rad - 2);
    return { inScope, inHard, connected: true, delta, rad, diam };
  }

  function record(g, tag, source, preInfo) {
    // cheap pre-filter first; only run expensive exact tree(G) on open-regime graphs
    const reg = regimeOf(g);
    if (!reg || !reg.connected) return;
    if (reg.inScope) totalScope++;
    if (!reg.inHard) return;
    // re-evaluate EXACTLY for reporting (no cap) to get exact margin
    const info = preInfo || evaluate(g, Infinity);
    info.tag = tag; info.source = source;
    const key = canonicalKey(g);
    const regime = true;                                      // reg.inHard already true
    totalHard++;
    const n = g.n;
    // global min over regime (exact)
    if (info.margin < minMargin) { minMargin = info.margin; minMarginInfo = info; }
    if (source === 'structured' && info.margin < minMarginStruct) { minMarginStruct = info.margin; minMarginStructInfo = info; }
    noteN(n, info);
    if (info.margin < 0) { const v = verifyGraph(g.adj, n); counterexamples.push({ tag, source, n, adjacencyList: v.adjacencyList, edgeList: v.edgeList, verify: v }); }
    else if (info.margin === 0) { if (!tight.has(key)) tight.set(key, info); }
  }

  /* ================= STRUCTURED CONSTRUCTIONS n=10..24 ================= */
  log('## Structured dense-core + leaf constructions, n = 10..24'); log('');
  const conRng = mulberry32(SEED ^ 0xA5A5A5A5);
  let conCount = 0, conScope = 0, conHard = 0;
  const conFamily = {};   // family-prefix -> {count, hard, min}
  const structuredSeeds = []; // regime graphs to seed local search
  for (let n = N_MIN_STRUCT; n <= N_MAX_STRUCT; n++) {
    for (const { name, g } of targetedConstructions(n, conRng)) {
      if (g.n !== n) continue;
      conCount++; totalConsidered++;
      // family key
      const fam = name.replace(/@\d+$/, '').replace(/\(.*/, '').replace(/s=\d+/, '').replace(/m=\d+/, '').replace(/i=\d+/, '').replace(/\d+/g, '');
      conFamily[fam] = conFamily[fam] || { count: 0, hard: 0, scope: 0, min: Infinity, minName: null };
      conFamily[fam].count++;
      // cheap regime pre-filter; expensive exact tree only on open-regime graphs
      const reg = regimeOf(g);
      if (!reg) continue;                                  // disconnected
      if (reg.inScope) { conScope++; conFamily[fam].scope++; }
      if (reg.inHard) { conFamily[fam].hard++; conHard++; }
      if (!reg.inHard) continue;
      const info = evaluate(g, Infinity);            // exact, computed once
      if (info.margin < conFamily[fam].min) { conFamily[fam].min = info.margin; conFamily[fam].minName = `n=${n} ${name} tree=${info.tree} rad=${info.rad} diam=${info.diam}`; }
      record(g, `construction:${name}`, 'structured', info);
      // collect seeds
      if (structuredSeeds.length < 200) structuredSeeds.push(cloneGraph(g));
    }
  }
  log(`constructions generated: **${conCount}**; in conjecture scope (delta=1,rad>=3): **${conScope}**; in open regime (+diam<=2r-2): **${conHard}**`);
  log('');
  log('| construction family | generated | in scope | in regime | min margin (regime) | argmin |');
  log('|---|---|---|---|---|---|');
  for (const fam of Object.keys(conFamily).sort()) {
    const f = conFamily[fam];
    log(`| ${fam || '(other)'} | ${f.count} | ${f.scope} | ${f.hard} | ${f.min === Infinity ? 'n/a' : f.min} | ${f.minName ?? '?'} |`);
  }
  log('');
  log(`structured min margin in regime: **${minMarginStruct === Infinity ? 'n/a' : minMarginStruct}**` + (minMarginStructInfo ? ` at n=${minMarginStructInfo.n} tree=${minMarginStructInfo.tree} rad=${minMarginStructInfo.rad} diam=${minMarginStructInfo.diam} (${minMarginStructInfo.tag})` : ''));
  log('');

  /* ================= LOCAL SEARCH n=10..22 ================= */
  log(`## Local search (tabu + simulated annealing), n = ${N_MIN_SEARCH}..${N_MAX_SEARCH}`); log('');
  log('| n | tabu best feasible margin | tabu n? | SA best feasible margin | tested |');
  log('|---|---|---|---|---|');
  const searchRng = mulberry32(SEED);
  const perSearch = [];
  for (let n = N_MIN_SEARCH; n <= N_MAX_SEARCH; n++) {
    let tabuBest = Infinity, tabuGraph = null, saBest = Infinity, saGraph = null;
    // seeds relevant to this n
    const seeds = structuredSeeds.filter(g => g.n === n);
    for (let r = 0; r < RESTARTS; r++) {
      const rngT = mulberry32((SEED + 1009 * n + 7919 * r) >>> 0);
      const rngA = mulberry32((SEED ^ 0x9E3779B9) + 1009 * n + 7919 * r >>> 0);
      const tres = tabuSearch(n, rngT, { steps: STEPS, tenure: TENURE || Math.max(5, Math.floor(Math.sqrt(n))), seedGraphs: seeds.length ? seeds : null, p: 0.4 });
      const sres = simulatedAnnealing(n, rngA, { steps: STEPS, p: 0.4 });
      // exact re-eval of candidates
      for (const [kind, res] of [['tabu', tres], ['sa', sres]]) {
        const cand = res.bestFeasible || res.bestAny;
        if (!cand) continue;
        const info = evaluate(cand, Infinity);
        totalConsidered++;                                 // candidate evaluated\n        if (!info.inHard) continue;                       // must be in open regime
        if (kind === 'tabu' && info.margin < tabuBest) { tabuBest = info.margin; tabuGraph = cloneGraph(cand); }
        if (kind === 'sa' && info.margin < saBest) { saBest = info.margin; saGraph = cloneGraph(cand); }
        record(cand, `${kind}:n=${n}`, kind, info);
      }
    }
    const tested = RESTARTS * 2;
    perSearch.push({ n, tabuBest, tabuGraph, saBest, saGraph });
    log(`| ${n} | ${tabuBest === Infinity ? 'n/a' : tabuBest} | ${tabuGraph ? 'yes' : '?'} | ${saBest === Infinity ? 'n/a' : saBest} | ${tested} |`);
  }
  log('');

  /* ================= VERDICT ================= */
  // de-dup tight + counterexamples
  const tightList = [...tight.values()].sort((a, b) => (a.n - b.n) || (a.tree - b.tree));
  const verifiedCounter = counterexamples.filter(c => c.verify.counterexample && c.verify.treeCrosscheckOK);

  log('## Result'); log('');
  log(`- total graphs evaluated (all, before regime filter): **${totalConsidered}**`);
  log(`- in conjecture scope (connected AND delta=1 AND rad>=3, structured constructions): **${conScope}**; of which in open regime: **${conHard}**; total in open regime evaluated (incl. local search): **${totalHard}**`);
  log(`- in **open regime** (also diam <= 2rad-2): **${totalHard}**`);
  log(`- **min margin** over open regime: **${minMargin === Infinity ? 'n/a' : minMargin}**` + (minMarginInfo ? `  (n=${minMarginInfo.n} tree=${minMarginInfo.tree} rad=${minMarginInfo.rad} diam=${minMarginInfo.diam} m=${minMarginInfo.m} tag=${minMarginInfo.tag})` : ''));
  log(`- **counterexamples** (margin < 0 in open regime, exactly verified): **${verifiedCounter.length}** (raw hits ${counterexamples.length})`);
  log(`- **tight** graphs (margin == 0 in open regime): **${tightList.length}** distinct (sample listed below)`);
  log('');

  log('### Min margin per n (open regime)'); log('');
  log('| n | min margin | tree | rad | diam | source |'); log('|---|---|---|---|---|---|');
  for (const n of Object.keys(perN).map(Number).sort((a, b) => a - b)) { const p = perN[n]; log(`| ${n} | ${p.margin} | ${p.info.tree} | ${p.info.rad} | ${p.info.diam} | ${p.info.source} |`); }
  // add search-only rows for n without structured hit
  for (const s of perSearch) { if (!perN[s.n] && (s.tabuBest !== Infinity || s.saBest !== Infinity)) { const b = s.tabuBest <= s.saBest ? s.tabuBest : s.saBest; log(`| ${s.n} | ${b} (search) | ? | ? | ? | ${s.tabuBest <= s.saBest ? 'tabu' : 'sa'} |`); } }
  log('');

  /* ---- COUNTEREXAMPLES with adjacency lists ---- */
  log('## Counterexamples (margin < 0), exactly verified'); log('');
  if (verifiedCounter.length === 0) { log('_none found in the open regime for n = 10..24 (structured) and n = 10..22 (local search)._'); }
  else {
    const LIMIT = 50;
    for (const c of verifiedCounter.slice(0, LIMIT)) {
      const v = c.verify;
      log(`### counterexample n=${c.n} margin=${v.margin} tree=${v.tree} rad=${v.rad} diam=${v.diam} d=${v.delta} m=${v.m} (${c.tag})`);
      log('');
      log('regime check: ' + `connected=${v.connected} delta=1:${v.delta === 1} rad>=3:${v.rad >= 3} diam<=2rad-2:${v.diam <= 2 * v.rad - 2} margin<0:${v.margin < 0} treeCrosscheck=${v.treeCrosscheckOK}`);
      log('');
      log('adjacency list (0-indexed; `v: [neighbours]`):'); log('```'); log(v.adjacencyList.map((nb, i) => `${i}: [${nb.join(', ')}]`).join('\n')); log('```');
      log('edge list: `[' + v.edgeList.map(e => `[${e[0]},${e[1]}]`).join(',') + ']`'); log('');
    }
    if (verifiedCounter.length > LIMIT) log(`... and ${verifiedCounter.length - LIMIT} more distinct counterexamples`);
  }
  log('');

  /* ---- TIGHTEST graphs margin==0 ---- */
  log('## Tightest graphs (margin == 0, no violation)'); log('');
  if (verifiedCounter.length === 0) {
    if (tightList.length === 0) log('_no tight graphs recorded_');
    else {
      const LIMIT = 60;
      log('| n | tree | rad | diam | d | m | source |'); log('|---|---|---|---|---|---|---|');
      for (const info of tightList.slice(0, LIMIT)) log(`| ${info.n} | ${info.tree} | ${info.rad} | ${info.diam} | ${info.delta} | ${info.m} | ${info.source}:${info.tag} |`);
      if (tightList.length > LIMIT) log(`\n... and ${tightList.length - LIMIT} more distinct tight graphs`);
      log('');
      // adjacency lists for a few tightest
      log('### Adjacency lists for first tight graphs'); log('');
      for (const info of tightList.slice(0, 8)) {
        const g = { n: info.n, adj: info.adj };
        const v = verifyGraph(g.adj, g.n);
        log(`#### n=${info.n} margin=0 tree=${v.tree} rad=${v.rad} diam=${v.diam} (${info.source}:${info.tag}) treeCrosscheck=${v.treeCrosscheckOK}`); log('```');
        log(v.adjacencyList.map((nb, i) => `${i}: [${nb.join(', ')}]`).join('\n')); log('```');
        log('edge list: `[' + v.edgeList.map(e => `[${e[0]},${e[1]}]`).join(',') + ']`'); log('');
      }
    }
  } else { log(`(conjecture already violated above; ${tightList.length} distinct tight margin==0 graphs also recorded)`); }

  /* ---- explicit independent re-verification of global min + tight ---- */
  log(''); log('## Independent re-verification (fresh exact recompute; B&B + brute-force cross-check n=20)'); log('');
  const toVerify = [];
  if (minMarginInfo) toVerify.push({ label: 'global min-margin', adj: minMarginInfo.adj, n: minMarginInfo.n });
  for (const info of tightList.slice(0, 4)) toVerify.push({ label: 'tight margin==0', adj: info.adj, n: info.n });
  for (const c of verifiedCounter.slice(0, 4)) toVerify.push({ label: 'counterexample', adj: c.verify.adjacencyList ? adjListToMask(c.adjacencyList, c.n) : null, n: c.n, edges: c.edgeList });
  for (const item of toVerify) {
    let adj = item.adj;
    if (!adj && item.edges) { adj = new Array(item.n).fill(0); for (const [a, b] of item.edges) { adj[a] |= bit(b); adj[b] |= bit(a); } }
    if (!adj) continue;
    const v = verifyGraph(adj, item.n);
    log(`- **${item.label}** n=${v.n}: connected=${v.connected} d=${v.delta} rad=${v.rad} diam=${v.diam} tree=${v.tree}` +
        `${v.treeBrute === null ? '' : ` (brute=${v.treeBrute} ${v.treeCrosscheckOK ? 'OK' : 'MISMATCH'})`}` +
        ` margin=${v.margin} regime=${v.inRegime} counterexample=${v.counterexample} tight=${v.tight}`);
  }
  log('');

  /* ---- honesty + reproducibility ---- */
  log('## Honesty / scope'); log('');
  log('- This is **numerical search, not a proof**. Finding no counterexample does not prove Conjecture 84.');
  log('- `tree(G)` is NP-hard in general; computed **exactly** here but only for `n <= 24` and sampled/structured graphs.');
  log('- All integer arithmetic; no `sorry`/axioms; no external dependencies; deterministic seeded RNG.');
  log('- Open regime re-checked independently on every reported graph.');
  log('');
  log('## Reproducibility'); log('');
  log(`- command: \`node hunt_large_conj84.js\``);
  log(`- Node: \`${process.version}\`; seed base \`SEED=${SEED}\`; STEPS=${STEPS}; RESTARTS=${RESTARTS}; TENURE=${TENURE || 'sqrt(n)'}.`);
  log(`- scope: structured n=${N_MIN_STRUCT}..${N_MAX_STRUCT}; local search n=${N_MIN_SEARCH}..${N_MAX_SEARCH}.`);
  log(`- output file: \`team_agent1_hunt.md\`.`);
  const elapsed = Date.now() - t0;
  log(`- elapsed: ${elapsed} ms.`);

  /* ---- machine-readable JSON appendix ---- */
  const json = {
    conjecture: 'tree(G) >= 2*rad(G)/delta(G); open regime delta=1 => tree(G) >= 2*rad(G)',
    treeDefinition: 'order of largest induced tree (connected+acyclic); exact branch-and-bound; capped mode cap=2*rad',
    regime: 'connected simple, n>=10, delta==1, rad>=3, diam<=2*rad-2',
    margin: 'tree(G)-2*rad(G); counterexample iff <0; tight iff ==0',
    scopeStructured: [N_MIN_STRUCT, N_MAX_STRUCT], scopeSearch: [N_MIN_SEARCH, N_MAX_SEARCH],
    params: { STEPS, RESTARTS, SEED, TENURE: TENURE || 'sqrt(n)', PENALTY },
    counts: { totalConsidered, totalScope, totalHard, constructions: conCount, conScope, conHard },
    minMargin, minMarginInfo: minMarginInfo ? slim(minMarginInfo) : null,
    minMarginStructured: minMarginStruct === Infinity ? null : minMarginStruct,
    perN: Object.keys(perN).map(Number).sort((a, b) => a - b).map(n => ({ n, margin: perN[n].margin, tree: perN[n].info.tree, rad: perN[n].info.rad, diam: perN[n].info.diam, source: perN[n].info.source })),
    perSearch: perSearch.map(s => ({ n: s.n, tabuBest: s.tabuBest === Infinity ? null : s.tabuBest, saBest: s.saBest === Infinity ? null : s.saBest })),
    counterexamples: verifiedCounter.map(c => ({ n: c.n, tag: c.tag, source: c.source, adjacencyList: c.adjacencyList, edgeList: c.edgeList, margin: c.verify.margin, tree: c.verify.tree, rad: c.verify.rad, diam: c.verify.diam })),
    tightCount: tightList.length,
    tightSample: tightList.slice(0, 25).map(slim),
    elapsedMs: elapsed,
  };
  function slim(info) { return { n: info.n, margin: info.margin, tree: info.tree, rad: info.rad, diam: info.diam, delta: info.delta, m: info.m, tag: info.tag, source: info.source, adjacencyList: info.adj ? adjacencyList({ n: info.n, adj: info.adj }) : undefined }; }

  /* ---- write outputs ---- */
  const md = [];
  md.push(transcript.join('\n'));
  md.push(''); md.push('---'); md.push('');
  md.push('## Exact output transcript'); md.push('');
  md.push('Verbatim stdout of `node hunt_large_conj84.js`:'); md.push(''); md.push('```text'); md.push(transcript.join('\n')); md.push('```'); md.push('');
  md.push('## Machine-readable results (JSON)'); md.push(''); md.push('```json'); md.push(JSON.stringify(json, null, 2)); md.push('```'); md.push('');

  const outDir = __dirname;
  const outPath = path.join(outDir, 'team_agent1_hunt.md');
  fs.writeFileSync(outPath, md.join('\n'));
  // also write transcript-only and JSON sidecars for convenience
  fs.writeFileSync(path.join(outDir, 'team_agent1_hunt_transcript.txt'), transcript.join('\n'));
  fs.writeFileSync(path.join(outDir, 'team_agent1_hunt.json'), JSON.stringify(json, null, 2));
  console.log(`\nReport written to ${outPath}`);
}

function adjListToMask(list, n) { const adj = new Array(n).fill(0); for (let v = 0; v < n; v++) { for (const w of list[v]) adj[v] |= bit(w); } return adj; }

main();
