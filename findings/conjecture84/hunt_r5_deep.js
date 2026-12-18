'use strict';
/*
 * hunt_r5_deep.js
 *
 * Deep counterexample hunt for WOWII Conjecture 84 (open core).
 *
 * Target: connected simple graphs G with
 *   delta(G) = 1
 *   rad(G) in {5, 6, 7}
 *   diam(G) in {rad(G)+1, rad(G)+2}
 *   every leaf-neighbour v satisfies ecc(v) <= 2*rad(G)-3
 *       (spotlight on leaf-neighbours with ecc(v) == rad(G))
 *   n in 12..34
 *
 * Conjecture: largestInducedTreeSize(G) >= 2*rad(G), where
 * largestInducedTreeSize(G) = max #vertices of an induced subgraph that is a tree.
 * A counterexample = core graph with NO induced tree on K = 2*rad vertices
 * (any induced tree on >K vertices contains a connected induced subtree on
 * exactly K vertices by leaf pruning).
 *
 * Methods (exact where stated):
 *   - Metrics rad/diam/ecc/delta/leaf-neighbour eccentricities: exact BFS
 *     from every vertex (mask BFS).
 *   - Fast screen: randomized greedy growth of a connected induced tree
 *     (each added vertex has exactly one neighbour in the current set, so the
 *     induced subgraph stays a tree). A witness with >=K vertices refutes the
 *     graph; every witness is re-checked with verifyIsTree.
 *   - Exact decision: include/exclude DFS for an induced tree on >=K vertices
 *     at cap K=2*rad. State (S,X): S = current tree vertices, X = excluded
 *     vertices; candidates have exactly one neighbour in S; vertices with >=2
 *     neighbours in S are permanently forbidden; branching include-first then
 *     exclude is complete; seeds tried with all earlier seeds excluded.
 *     Pruning: popcount(allowed) >= K and popcount(allowed component containing
 *     S) >= K. Node/wall budgets; exceeding a budget is "inconclusive", never
 *     "none".
 *   - Self-test: capped DFS vs brute-force K-subset enumeration.
 *   - Verification of a "none" result: second DFS (different order/heuristic,
 *     large budget) + brute force over all K-subsets when C(n,K) is small, +
 *     binary search for exact largest induced tree size.
 *
 * Families: cage-like (girth 4..8: cycles, complete bipartite, Petersen,
 * Heawood, Clebsch, random regular/expanders), products (cartesian/tensor of
 * cycles and paths/grids), blowups (clique and independent, of cycles and
 * complete graphs), each with leaves / tails / corona attachments.
 *
 * Deterministic (seeded mulberry32). BigInt bitmasks (n up to 64, used to 34).
 * Writes findings/conjecture84/nemotron_r5_deep_hunt.md. No external dependencies.
 *
 * HONESTY: finding no counterexample is NOT a proof. tree(G) is NP-hard;
 * computed exactly only for sampled graphs within budgets.
 */

const fs = require('fs');
const path = require('path');

// ================= bit helpers (BigInt bitmasks, safe to n=64) =================
const POP8 = new Uint8Array(256);
for (let i = 1; i < 256; i++) POP8[i] = POP8[i >> 1] + (i & 1);
function bit(v) { return 1n << BigInt(v); }
function allMaskN(n) { return (1n << BigInt(n)) - 1n; }
function bitIndex(lsb) { return Math.log2(Number(lsb)) | 0; } // exact for powers of two well beyond 2^40
function popcount(b) {
  b &= (1n << 64n) - 1n;
  // Full 64-bit count: walk all eight bytes (the old version only read the
  // lowest byte of the high half, so bits 40..63 were silently dropped).
  let c = 0;
  while (b) { c += POP8[Number(b & 255n)]; b >>= 8n; }
  return c;
}
function masksFromEdges(n, edges) {
  const masks = new Array(n).fill(0n);
  for (const e of edges) {
    const u = e[0], v = e[1];
    if (u === v || u < 0 || v < 0 || u >= n || v >= n) continue;
    masks[u] |= bit(v); masks[v] |= bit(u);
  }
  return masks;
}
function edgesFromMasks(n, masks) {
  const out = [];
  for (let u = 0; u < n; u++) {
    let m = masks[u];
    while (m) { const lsb = m & -m; const v = bitIndex(lsb); m ^= lsb; if (v > u) out.push([u, v]); }
  }
  return out;
}
function adjListFromMasks(n, masks) {
  const adj = [];
  for (let u = 0; u < n; u++) {
    const lst = []; let m = masks[u];
    while (m) { const lsb = m & -m; lst.push(bitIndex(lsb)); m ^= lsb; }
    adj.push(lst);
  }
  return adj;
}
function graphKey(n, masks) { return n + '|' + masks.map(String).join(','); }
function adjRows(n, masks) {
  const rows = [];
  for (let u = 0; u < n; u++) { let s = ''; for (let v = 0; v < n; v++) s += ((masks[u] >> BigInt(v)) & 1n) ? '1' : '0'; rows.push(s); }
  return rows;
}

// ================= seeded RNG =================
function mulberry32(seed) {
  let a = seed >>> 0;
  return function () {
    a |= 0; a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (a >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// ================= metrics / core filter (exact BFS) =================
function bfsEcc(masks, n, src, allMask) {
  let visited = bit(src), frontier = bit(src), d = 0;
  while (frontier !== 0n) {
    visited |= frontier;
    if (visited === allMask) return d;
    let next = 0n, f = frontier;
    while (f) { const lsb = f & -f; const v = bitIndex(lsb); f ^= lsb; next |= masks[v]; }
    frontier = next & ~visited & allMask;
    d++;
  }
  return -1;
}
function computeMetrics(n, masks) {
  const allMask = allMaskN(n);
  const deg = new Array(n);
  let delta = Infinity;
  for (let i = 0; i < n; i++) { deg[i] = popcount(masks[i]); if (deg[i] < delta) delta = deg[i]; }
  const ecc = new Array(n).fill(-1);
  let connected = false;
  let rad = null, diam = null, diamPair = [0, 0];
  {
    let visited = bit(0), frontier = bit(0);
    while (frontier) {
      visited |= frontier;
      let next = 0n, f = frontier;
      while (f) { const lsb = f & -f; const v = bitIndex(lsb); f ^= lsb; next |= masks[v]; }
      frontier = next & ~visited & allMask;
    }
    connected = (visited === allMask);
  }
  if (connected) {
    let mn = Infinity, mx = -1;
    for (let src = 0; src < n; src++) {
      ecc[src] = bfsEcc(masks, n, src, allMask);
      if (ecc[src] < mn) mn = ecc[src];
      if (ecc[src] > mx) { mx = ecc[src]; diamPair = [src, 0]; }
    }
    rad = mn; diam = mx;
    {
      const src = diamPair[0];
      let visited = bit(src), frontier = bit(src), d = 0, far = src;
      while (frontier) {
        visited |= frontier;
        let next = 0n, f = frontier;
        while (f) { const lsb = f & -f; const v = bitIndex(lsb); f ^= lsb; next |= masks[v]; }
        const nf = next & ~visited & allMask;
        if (!nf) { far = bitIndex(frontier & -frontier); break; }
        frontier = nf; d++;
      }
      diamPair = [src, far];
    }
  }
  const leaves = [];
  for (let i = 0; i < n; i++) if (deg[i] === 1) leaves.push(i);
  let leafNeighborMaxEcc = null;
  const leafNeighborViolations = [];
  let leafNeighborCentralCount = 0;
  const leafNeighborEccs = [];
  if (connected && leaves.length) {
    let mx = -1;
    for (const lf of leaves) {
      const lsb = masks[lf] & -masks[lf];
      const nb = bitIndex(lsb);
      const e = ecc[nb];
      leafNeighborEccs.push([lf, nb, e]);
      if (e > mx) mx = e;
      if (e === rad) leafNeighborCentralCount++;
    }
    leafNeighborMaxEcc = mx;
  }
  return { n, deg, delta, ecc, connected, rad, diam, diamPair, leaves, leafNeighborMaxEcc,
           leafNeighborViolations, leafNeighborCentralCount, leafNeighborEccs };
}
function coreCheck(mt) {
  const reasons = [];
  if (!mt.connected) { reasons.push('disconnected'); return { pass: false, reasons }; }
  if (mt.delta !== 1) reasons.push('delta!=1');
  if (mt.rad < 5 || mt.rad > 7) reasons.push('rad not in {5,6,7} (rad=' + mt.rad + ')');
  if (!(mt.diam === mt.rad + 1 || mt.diam === mt.rad + 2)) reasons.push('diam not rad+1/rad+2 (diam=' + mt.diam + ',rad=' + mt.rad + ')');
  const cap = 2 * mt.rad - 3;
  for (const trip of mt.leafNeighborEccs) {
    if (trip[2] > cap) { reasons.push('leaf-neighbor ecc>cap (leaf ' + trip[0] + ' nb ' + trip[1] + ' ecc=' + trip[2] + ' cap=' + cap + ')'); break; }
  }
  return { pass: reasons.length === 0, reasons, cap };
}
function corePenalty(mt) {
  if (!mt.connected) return 1000;
  let p = 0;
  if (mt.rad < 5 || mt.rad > 7) p += 100;
  if (!(mt.diam === mt.rad + 1 || mt.diam === mt.rad + 2)) p += 100;
  if (mt.delta !== 1) p += Math.abs(mt.delta - 1) * 100;
  const cap = 2 * mt.rad - 3;
  for (const trip of mt.leafNeighborEccs) if (trip[2] > cap) p += (trip[2] - cap) * 10;
  return p;
}

// ================= heuristic induced-tree lower bound (fast screen) =================
function heuristicLargest(masks, n, trials, seed) {
  const rng = mulberry32(seed);
  const allMask = allMaskN(n);
  let best = 0, bestMask = 0n;
  const deg = masks.map(m => popcount(m));
  for (let t = 0; t < trials; t++) {
    let start;
    if (t === 0) { start = 0; for (let i = 1; i < n; i++) if (deg[i] > deg[start]) start = i; }
    else if (t === 1) { start = 0; for (let i = 1; i < n; i++) if (deg[i] < deg[start]) start = i; }
    else start = (rng() * n) | 0;
    let S = bit(start), size = 1;
    const cands = [];
    while (true) {
      cands.length = 0;
      for (let v = 0; v < n; v++) {
        if ((S >> BigInt(v)) & 1n) continue;
        if (popcount(masks[v] & S) === 1) cands.push(v);
      }
      if (!cands.length) break;
      let chosen;
      const mode = t % 4;
      if (t >= 4 && rng() < 0.75) {
        chosen = cands[(rng() * cands.length) | 0];
      } else if (mode === 0) {
        chosen = cands[0]; let bs = -1;
        for (const v of cands) { const s = popcount(masks[v] & ~S & allMask); if (s > bs) { bs = s; chosen = v; } }
      } else if (mode === 1) {
        chosen = cands[0]; let bs = Infinity;
        for (const v of cands) { const s = popcount(masks[v] & ~S & allMask); if (s < bs) { bs = s; chosen = v; } }
      } else if (mode === 2) {
        chosen = cands[0]; let bs = -1;
        for (const v of cands) if (deg[v] > bs) { bs = deg[v]; chosen = v; }
      } else {
        chosen = cands[0]; let bs = Infinity;
        for (const v of cands) if (deg[v] < bs) { bs = deg[v]; chosen = v; }
      }
      S |= bit(chosen); size++;
    }
    if (size > best) { best = size; bestMask = S; if (best === n) break; }
  }
  return { best, witnessMask: bestMask };
}

// ================= exact capped induced-tree DFS =================
function findInducedTree(masks, n, K, nodeBudget, opts) {
  opts = opts || {};
  const deadline = opts.deadlineMs || Infinity;
  const candidateMode = opts.candidateMode || 0;
  const adjList = adjListFromMasks(n, masks);
  const deg = masks.map(m => popcount(m));
  const allMask = allMaskN(n);
  const rootOrder = [];
  for (let i = 0; i < n; i++) rootOrder.push(i);
  if (opts.order === 1) rootOrder.sort((a, b) => deg[b] - deg[a]);
  else if (opts.order === 2) rootOrder.sort((a, b) => deg[a] - deg[b]);
  else if (opts.order === 3) rootOrder.reverse();
  let nodes = 0, aborted = false, witness = 0n;
  function dfs(S, X, size) {
    if (aborted) return false;
    nodes++;
    if (nodes > nodeBudget) { aborted = true; return false; }
    if ((nodes & 32767) === 0 && Date.now() > deadline) { aborted = true; return false; }
    if (size >= K) { witness = S; return true; }
    let forb = 0n;
    const cands = [];
    for (let v = 0; v < n; v++) {
      const bv = bit(v);
      if ((S & bv) || (X & bv)) continue;
      const c = popcount(masks[v] & S);
      if (c >= 2) forb |= bv;
      else if (c === 1) cands.push(v);
    }
    if (!cands.length) return false;
    const allowed = allMask & ~X & ~forb;
    if (popcount(allowed) < K) return false;
    // allowed component containing S
    let comp = S, frontier = S;
    while (frontier) {
      let next = 0n, f = frontier;
      while (f) {
        const lsb = f & -f; const v = bitIndex(lsb); f ^= lsb;
        const nbrs = adjList[v];
        for (let i = 0; i < nbrs.length; i++) {
          const b = bit(nbrs[i]);
          if ((allowed & b) && !(comp & b)) next |= b;
        }
      }
      comp |= next; frontier = next;
    }
    if (popcount(comp) < K) return false;
    let chosen = cands[0], bestScore = null;
    for (const v of cands) {
      const ext = popcount(masks[v] & allowed & ~(S | bit(v)));
      const score = candidateMode === 0 ? ext * 100 - deg[v] : -ext * 100 + deg[v];
      if (bestScore === null || score < bestScore) { bestScore = score; chosen = v; }
    }
    if (dfs(S | bit(chosen), X, size + 1)) return true;
    if (aborted) return false;
    return dfs(S, X | bit(chosen), size);
  }
  let excludedBefore = 0n;
  for (let ri = 0; ri < n; ri++) {
    if (n - ri < K) break;
    const s = rootOrder[ri];
    if (dfs(bit(s), excludedBefore, 1)) return { status: 'found', witnessMask: witness, nodes };
    if (aborted) return { status: 'budget', witnessMask: 0n, nodes };
    excludedBefore |= bit(s);
  }
  return { status: 'none', witnessMask: 0n, nodes };
}

// ================= independent brute-force over K-subsets (small cases) =================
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
    let S = 0n;
    for (const v of idx) S |= bit(v);
    let edgeSum = 0;
    for (const v of idx) edgeSum += popcount(masks[v] & S);
    if (edgeSum === 2 * (K - 1)) {
      let comp = S & -S, frontier = comp;
      while (frontier) {
        let next = 0n, f = frontier;
        while (f) { const lsb = f & -f; const v = bitIndex(lsb); f ^= lsb; next |= masks[v]; }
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
  return { status: 'none', witnessMask: 0n, checked };
}
function verifyIsTree(masks, n, S) {
  let edgeSum = 0; const verts = [];
  for (let v = 0; v < n; v++) if ((S >> BigInt(v)) & 1n) { verts.push(v); edgeSum += popcount(masks[v] & S); }
  if (!verts.length) return false;
  edgeSum = Number(edgeSum);
  if (edgeSum !== 2 * (verts.length - 1)) return false;
  let comp = S & -S, frontier = comp;
  while (frontier) {
    let next = 0n, f = frontier;
    while (f) { const lsb = f & -f; const v = bitIndex(lsb); f ^= lsb; next |= masks[v]; }
    frontier = next & S & ~comp; comp |= frontier;
  }
  return comp === S;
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
  let mask = 0n, cur = dst;
  while (cur !== -1 && cur !== undefined && cur !== null) { mask |= bit(cur); cur = parent[cur]; }
  return mask;
}

// ================= graph constructions =================
function cycleGraph(k) {
  if (k < 3) return { n: k, masks: new Array(k).fill(0n) };
  const edges = [];
  for (let i = 0; i < k; i++) edges.push([i, (i + 1) % k]);
  return { n: k, masks: masksFromEdges(k, edges) };
}
function pathGraph(k) {
  const edges = [];
  for (let i = 0; i + 1 < k; i++) edges.push([i, i + 1]);
  return { n: k, masks: masksFromEdges(k, edges) };
}
function completeGraph(k) {
  const edges = [];
  for (let u = 0; u < k; u++) for (let v = u + 1; v < k; v++) edges.push([u, v]);
  return { n: k, masks: masksFromEdges(k, edges) };
}
function completeBipartite(a, b) {
  const n = a + b, edges = [];
  for (let u = 0; u < a; u++) for (let v = 0; v < b; v++) edges.push([u, a + v]);
  return { n, masks: masksFromEdges(n, edges) };
}
function petersenGraph() {
  const n = 10, edges = [];
  for (let i = 0; i < 5; i++) {
    edges.push([i, (i + 1) % 5]);
    edges.push([5 + i, 5 + ((i + 2) % 5)]);
    edges.push([i, 5 + i]);
  }
  return { n, masks: masksFromEdges(n, edges) };
}
function heawoodGraph() {
  // Incidence graph of the Fano plane: 14 vertices, cubic, girth 6, the (3,6)-cage.
  const n = 14, edges = [];
  const lines = [[0, 1, 3], [1, 2, 4], [2, 3, 5], [3, 4, 6], [4, 5, 0], [5, 6, 1], [6, 0, 2]];
  for (let li = 0; li < 7; li++) for (const p of lines[li]) edges.push([p, 7 + li]);
  return { n, masks: masksFromEdges(n, edges) };
}
function clebschGraph() {
  // Folded 5-cube: 16 vertices, 5-regular, triangle-free, girth 4.
  // Vertices 0..15 (4-bit); edge if 4-bit labels differ in 1 bit or are 4-bit complements.
  const n = 16, edges = [];
  for (let x = 0; x < n; x++) for (let y = x + 1; y < n; y++) {
    const d = x ^ y;
    if (POP8[d] === 1 || y === (x ^ 15)) edges.push([x, y]);
  }
  return { n, masks: masksFromEdges(n, edges) };
}
function randomRegular(n, d, rng) {
  if ((n * d) % 2 !== 0) return null;
  for (let attempt = 0; attempt < 300; attempt++) {
    const masks = new Array(n).fill(0n);
    const stubs = [];
    for (let v = 0; v < n; v++) for (let k = 0; k < d; k++) stubs.push(v);
    for (let i = stubs.length - 1; i > 0; i--) { const j = (rng() * (i + 1)) | 0; const t = stubs[i]; stubs[i] = stubs[j]; stubs[j] = t; }
    let ok = true;
    for (let i = 0; i < stubs.length; i += 2) {
      const a = stubs[i], b = stubs[i + 1];
      if (a === b || (masks[a] & bit(b))) { ok = false; break; }
      masks[a] |= bit(b); masks[b] |= bit(a);
    }
    if (ok) return { n, masks };
  }
  return null;
}
function cartesianProduct(g1, g2) {
  const n = g1.n * g2.n, edges = [];
  const id = (a, b) => a * g2.n + b;
  for (let i = 0; i < g1.n; i++) for (let j = 0; j < g2.n; j++) {
    let m = g1.masks[i];
    while (m) { const lsb = m & -m; const i2 = bitIndex(lsb); m ^= lsb; if (i2 > i) edges.push([id(i, j), id(i2, j)]); }
    let m2 = g2.masks[j];
    while (m2) { const lsb = m2 & -m2; const j2 = bitIndex(lsb); m2 ^= lsb; if (j2 > j) edges.push([id(i, j), id(i, j2)]); }
  }
  return { n, masks: masksFromEdges(n, edges) };
}
function tensorProduct(g1, g2) {
  // direct/tensor product: (i,j)-(i',j') iff ii' in g1 AND jj' in g2
  const n = g1.n * g2.n, edges = [];
  const id = (a, b) => a * g2.n + b;
  const adj1 = adjListFromMasks(g1.n, g1.masks);
  const adj2 = adjListFromMasks(g2.n, g2.masks);
  for (let i = 0; i < g1.n; i++) for (let j = 0; j < g2.n; j++)
    for (const i2 of adj1[i]) for (const j2 of adj2[j]) {
      const a = id(i, j), b = id(i2, j2);
      if (a < b) edges.push([a, b]);
    }
  return { n, masks: masksFromEdges(n, edges) };
}
function blowup(base, sizes, clique) {
  const m = base.n; const starts = []; let tot = 0;
  for (const s of sizes) { starts.push(tot); tot += s; }
  const n = tot, edges = [];
  for (let i = 0; i < m; i++) {
    if (clique) for (let u = starts[i]; u < starts[i] + sizes[i]; u++) for (let v = u + 1; v < starts[i] + sizes[i]; v++) edges.push([u, v]);
    let mm = base.masks[i];
    while (mm) { const lsb = mm & -mm; const j = bitIndex(lsb); mm ^= lsb; if (j <= i) continue;
      for (let u = starts[i]; u < starts[i] + sizes[i]; u++) for (let v = starts[j]; v < starts[j] + sizes[j]; v++) edges.push([u, v]); }
  }
  return { n, masks: masksFromEdges(n, edges) };
}
function addLeaves(g, attachments) {
  const n = g.n + attachments.length;
  const masks = new Array(n).fill(0n);
  for (let i = 0; i < g.n; i++) masks[i] = g.masks[i];
  let nxt = g.n;
  for (const at of attachments) { masks[at] |= bit(nxt); masks[nxt] = bit(at); nxt++; }
  return { n, masks };
}
function addTail(g, at, len) {
  const n = g.n + len;
  const masks = new Array(n).fill(0n);
  for (let i = 0; i < g.n; i++) masks[i] = g.masks[i];
  let prev = at;
  for (let i = 0; i < len; i++) { const v = g.n + i; masks[prev] |= bit(v); masks[v] = bit(prev); prev = v; }
  return { n, masks };
}

// ================= structured family generation =================
function generateStructured() {
  const list = [];
  function add(n, masks, family, label) {
    if (n < 12 || n > 34) return;
    counters.structured.raw++;
    familyRaw.set(family, (familyRaw.get(family) || 0) + 1);
    list.push({ n, masks: masks.slice(), family, label });
  }

  // --- cycles ---
  for (let n = 12; n <= 34; n++) { const g = cycleGraph(n); add(g.n, g.masks, 'cycle', 'C_' + n); }

  // --- complete bipartite (girth 4) ---
  for (let a = 2; a <= 13; a++) for (let b = a; b <= 13; b++) { const g = completeBipartite(a, b); add(g.n, g.masks, 'complete-bipartite', 'K_' + a + ',' + b); }

  // --- named cages ---
  add(petersenGraph().n, petersenGraph().masks, 'cage-petersen', 'Petersen (3,5)-cage');
  add(heawoodGraph().n, heawoodGraph().masks, 'cage-heawood', 'Heawood (3,6)-cage');
  add(clebschGraph().n, clebschGraph().masks, 'cage-clebsch', 'Clebsch girth-4 5-reg');

  // --- random regular / expander (cage-like proxy) ---
  {
    const rng = mulberry32(777);
    for (let n = 12; n <= 34; n++) {
      for (const d of [2, 3, 4]) {
        if ((n * d) % 2 !== 0) continue;
        for (let rep = 0; rep < 3; rep++) {
          const g = randomRegular(n, d, rng);
          if (g) add(g.n, g.masks, 'expander-random-regular', 'randReg d=' + d + ' n=' + n + ' rep' + rep);
        }
      }
    }
  }

  // --- products ---
  for (let a = 3; a <= 8; a++) for (let b = 3; b <= 8; b++) {
    const g = cartesianProduct(cycleGraph(a), cycleGraph(b));
    add(g.n, g.masks, 'product-cartesian-cycle', 'C_' + a + ' x C_' + b);
  }
  for (let a = 2; a <= 8; a++) for (let b = 2; b <= 10; b++) {
    const g = cartesianProduct(pathGraph(a), pathGraph(b));
    add(g.n, g.masks, 'product-cartesian-path', 'P_' + a + ' x P_' + b);
  }
  for (let a = 3; a <= 6; a++) for (let b = 3; b <= 6; b++) {
    const g = tensorProduct(cycleGraph(a), cycleGraph(b));
    add(g.n, g.masks, 'product-tensor-cycle', 'C_' + a + ' tensor C_' + b);
  }

  // --- blowups ---
  for (let m = 4; m <= 10; m++) for (let t = 1; t <= 4; t++) {
    const sizes = new Array(m).fill(t);
    const g = blowup(cycleGraph(m), sizes, true);
    add(g.n, g.masks, 'blowup-clique-cycle', 'C_' + m + '[K]x' + t);
    const g2 = blowup(cycleGraph(m), sizes, false);
    add(g2.n, g2.masks, 'blowup-independent-cycle', 'C_' + m + '[I]x' + t);
  }
  for (let k = 3; k <= 6; k++) for (let t = 1; t <= 4; t++) {
    const sizes = new Array(k).fill(t);
    const g = blowup(completeGraph(k), sizes, true);
    add(g.n, g.masks, 'blowup-clique-complete', 'K_' + k + '[K]x' + t);
  }

  // --- leaf / tail / corona variants of every structured base ---
  const bases = list.slice();
  const variants = [];
  for (const base of bases) {
    for (let at = 0; at < base.n; at++) {
      const g = addLeaves(base, [at]);
      if (g.n <= 34) variants.push({ g, family: base.family + '+leaf', label: base.label + ' +leaf@' + at });
    }
    for (const at of [0, (base.n / 2) | 0]) for (let len = 1; len <= 4; len++) {
      const g = addTail(base, at, len);
      if (g.n <= 34) variants.push({ g, family: base.family + '+tail', label: base.label + ' +tail' + len + '@' + at });
    }
    {
      const g = addLeaves(base, [...Array(base.n).keys()]);
      if (g.n <= 34) variants.push({ g, family: base.family + '+corona', label: base.label + ' +corona' });
    }
    for (let c = 2; c <= Math.min(5, base.n); c++) {
      const g = addLeaves(base, [...Array(c).keys()]);
      if (g.n <= 34) variants.push({ g, family: base.family + '+leaves', label: base.label + ' +leaves@0..' + (c - 1) });
    }
  }
  for (const v of variants) add(v.g.n, v.g.masks, v.family, v.label);
  return list;
}

// ================= random sampling =================
function randomGraphMasks(rng) {
  const n = 12 + ((rng() * 23) | 0); // 12..34
  const masks = new Array(n).fill(0n);
  const mode = rng();
  if (mode < 0.5) {
    const ps = [0.05, 0.08, 0.10, 0.13, 0.17, 0.22, 0.28, 0.35, 0.42, 0.5];
    const p = ps[(rng() * ps.length) | 0];
    for (let u = 0; u < n; u++) for (let v = u + 1; v < n; v++) if (rng() < p) { masks[u] |= bit(v); masks[v] |= bit(u); }
    return { n, masks, label: 'random G(' + n + ',' + p + ')' };
  } else {
    const pairs = [];
    for (let u = 0; u < n; u++) for (let v = u + 1; v < n; v++) pairs.push([u, v]);
    const mTarget = n + ((rng() * (3 * n)) | 0);
    for (let i = pairs.length - 1; i > 0; i--) { const j = (rng() * (i + 1)) | 0; const t = pairs[i]; pairs[i] = pairs[j]; pairs[j] = t; }
    for (let i = 0; i < Math.min(mTarget, pairs.length); i++) { const e = pairs[i]; masks[e[0]] |= bit(e[1]); masks[e[1]] |= bit(e[0]); }
    return { n, masks, label: 'random G(n,m) n=' + n + ' m~' + mTarget };
  }
}

// ================= global stats / records =================
const START = Date.now();
const checkedCache = new Map();
const noncoreKeys = new Set();
function hasChecked(key) { return checkedCache.has(key) || noncoreKeys.has(key); }
const records = [];
const saStarts = [];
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
let foundCounterexample = null;
const counters = {
  structured: { raw: 0, uniquePlanned: 0, processedUnique: 0, cutOff: false },
  random: { attempted: 0 },
  sa: { proposals: 0, accepted: 0, tabuRejected: 0, restarts: 0, exactAttemptedKeys: new Set(), coreSeen: new Set() },
};
const familyRaw = new Map(), familyUnique = new Map();

function processGraph(n, masks, label, phase, exactNodeBudget, exactWallMs, heurTrials) {
  const key = graphKey(n, masks);
  if (hasChecked(key)) return { duplicate: true, record: checkedCache.get(key) || null };
  const mt = computeMetrics(n, masks);
  const penalty = corePenalty(mt);
  maybeAddSaStart(n, masks, label, penalty);
  const core = coreCheck(mt);
  if (!core.pass) {
    if (noncoreKeys.size < 400000) noncoreKeys.add(key);
    const rec = { status: 'noncore', n, masks: masks.slice(), label, phase, mt };
    return { duplicate: false, record: rec };
  }
  const K = 2 * mt.rad;
  const heur = heuristicLargest(masks, n, heurTrials, hashMasks(n, masks));
  let mEdges = 0;
  for (let i = 0; i < n; i++) mEdges += popcount(masks[i]);
  mEdges = Number(mEdges) / 2;
  let rec = {
    status: null, n, masks: masks.slice(), label, phase, mt, K, m: mEdges,
    LB: heur.best, LBwitnessMask: heur.witnessMask,
    exactNodes: 0, witnessMask: 0n, verifyInfo: null, exactL: null,
  };
  if (heur.best >= K) {
    rec.status = 'refuted-heuristic';
    rec.witnessMask = heur.witnessMask;
    if (!verifyIsTree(masks, n, rec.witnessMask)) { rec.status = null; }
    else {
      heurRefutedSeq++;
      if (heurRefutedSeq % 211 === 1) {
        crossCheck.attempted++;
        const ex = findInducedTree(masks, n, K, Math.min(exactNodeBudget, 500000),
          { deadlineMs: Date.now() + 2000, order: heurRefutedSeq % 4, candidateMode: heurRefutedSeq % 2 });
        if (ex.status === 'found') crossCheck.found++;
        else if (ex.status === 'none') crossCheck.noneMismatch++;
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
    if (verification.outcome === 'refuted') { rec.status = 'refuted-verification'; rec.witnessMask = verification.witnessMask; }
    else if (verification.outcome === 'verified-none') { rec.status = 'counterexample-verified'; rec.exactL = verification.exactL; }
    else { rec.exactL = verification.exactL; }
    foundCounterexample = { record: rec, verification };
  }
  return { duplicate: false, record: rec };
}
function hashMasks(n, masks) {
  let h = 0x811c9dc5 >>> 0;
  h = Math.imul(h ^ (n + 0x9e3779b9), 0x01000193) >>> 0;
  for (let i = 0; i < n; i++) {
    const lo = Number(masks[i] & 0xffffffffn);
    const hi = Number(masks[i] >> 32n);
    h = Math.imul(h ^ lo, 0x01000193) >>> 0;
    h = Math.imul(h ^ hi, 0x85ebca6b) >>> 0;
  }
  return h >>> 0;
}
function verifyCounterexample(rec) {
  const { n, masks, K, mt } = rec;
  const info = { outcome: 'candidate-only', exactL: null, secondary: null, brute: null, primaryNodes: rec.exactNodes };
  const sec = findInducedTree(masks, n, K, 20000000, { deadlineMs: Date.now() + 60000, order: 1, candidateMode: 1 });
  info.secondary = { status: sec.status, nodes: sec.nodes };
  if (sec.status === 'found') { info.outcome = 'refuted'; info.witnessMask = sec.witnessMask; return info; }
  const combos = combinationCount(n, K, 60000000);
  info.bruteCombos = combos;
  if (combos <= 60000000) {
    const bf = bruteForceNoTree(masks, n, K);
    info.brute = { status: bf.status, checked: bf.checked };
    if (bf.status === 'found') { info.outcome = 'refuted'; info.witnessMask = bf.witnessMask; return info; }
  }
  if (sec.status === 'none') info.outcome = 'verified-none';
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
  else if (info.outcome === 'verified-none') info.exactL = lo;
  info.loWitnessMask = loWitness;
  return info;
}

// ================= SA / tabu =================
function saScore(masks, n) {
  const mt = computeMetrics(n, masks);
  const heur = heuristicLargest(masks, n, 10, hashMasks(n, masks));
  const K = mt.rad >= 5 && mt.rad <= 7 ? 2 * mt.rad : null;
  const obj = corePenalty(mt) + (K !== null ? (heur.best - K) * 12 : 0) - (mt.diam || 0) * 0.05;
  const corePass = coreCheck(mt).pass;
  return { obj, mt, LB: heur.best, K, corePass };
}
function runSA(rng, budgetMs) {
  if (!saStarts.length) {
    for (let n = 12; n <= 34; n++) {
      const masks = new Array(n).fill(0n);
      for (let i = 0; i < n - 1; i++) { masks[i] |= bit((i + 1) % (n - 1)); masks[(i + 1) % (n - 1)] |= bit(i); }
      masks[0] |= bit(n - 1); masks[n - 1] |= bit(0);
      saStarts.push({ n, masks, label: 'fallback C_' + (n - 1) + '+leaf' });
    }
  }
  const pool = saStarts.slice();
  for (let i = pool.length - 1; i > 0; i--) { const j = (rng() * (i + 1)) | 0; const t = pool[i]; pool[i] = pool[j]; pool[j] = t; }
  let bestOverallMasks = null, bestOverallN = 0, bestOverallObj = Infinity;
  let bestDiffSeen = Infinity, bestCoreSnap = null;
  let restartIdx = 0;
  const saDeadline = START + 0.93 * budgetMs;
  while (Date.now() < saDeadline && !foundCounterexample) {
    let startItem;
    if (bestOverallMasks && restartIdx % 3 === 2) {
      const masks = bestOverallMasks.slice(), n = bestOverallN;
      const flips = 1 + ((rng() * 4) | 0);
      for (let f = 0; f < flips; f++) {
        let u = (rng() * n) | 0, v = (rng() * n) | 0;
        if (u === v) continue; if (u > v) { const t = u; u = v; v = t; }
        masks[u] ^= bit(v); masks[v] ^= bit(u);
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
      const newMasks = masks.slice();
      const movedPairs = [];
      if (rng() < 0.6) {
        let u = (rng() * n) | 0, v = (rng() * n) | 0;
        if (u === v) continue; if (u > v) { const t = u; u = v; v = t; }
        newMasks[u] ^= bit(v); newMasks[v] ^= bit(u);
        movedPairs.push(u * 64 + v);
      } else {
        let eu = -1, ev = -1;
        for (let tries = 0; tries < 30 && eu < 0; tries++) {
          const u = (rng() * n) | 0, v = (rng() * n) | 0;
          if (u !== v && ((masks[u] >> BigInt(v)) & 1n)) { eu = Math.min(u, v); ev = Math.max(u, v); }
        }
        let au = -1, av = -1;
        for (let tries = 0; tries < 30 && au < 0; tries++) {
          const u = (rng() * n) | 0, v = (rng() * n) | 0;
          if (u !== v && !((masks[u] >> BigInt(v)) & 1n) && !(u === eu && v === ev) && !(u === ev && v === eu)) { au = Math.min(u, v); av = Math.max(u, v); }
        }
        if (eu < 0 || au < 0) continue;
        newMasks[eu] ^= bit(ev); newMasks[ev] ^= bit(eu);
        newMasks[au] ^= bit(av); newMasks[av] ^= bit(au);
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
          processGraph(bestCoreSnap.n, bestCoreSnap.masks, 'SA snapshot (restart ' + restartIdx + ')', 'sa', 1000000, 8000, 200);
        }
        sinceExact = 0; bestDiffSeen = Infinity; bestCoreSnap = null;
        if (foundCounterexample) break;
      }
    }
    if (bestCoreSnap && !foundCounterexample) {
      const key = graphKey(bestCoreSnap.n, bestCoreSnap.masks);
      if (!counters.sa.exactAttemptedKeys.has(key) && !hasChecked(key)) {
        counters.sa.exactAttemptedKeys.add(key);
        processGraph(bestCoreSnap.n, bestCoreSnap.masks, 'SA snapshot (restart ' + restartIdx + ')', 'sa', 1000000, 8000, 200);
      }
      bestDiffSeen = Infinity; bestCoreSnap = null;
    }
    void runBestMasks; void runBestN;
  }
}
let SA_BEST_EVER = { diff: Infinity, n: null, rad: null, LB: null, K: null, key: null };

// ================= recheck inconclusive =================
function recheckInconclusive(hardDeadlineMs) {
  const budgets = [3000000, 12000000];
  for (const budget of budgets) {
    if (foundCounterexample) break;
    const pending = records.filter(r => r.status === 'inconclusive');
    pending.sort((a, b) => (a.LB - a.K) - (b.LB - b.K));
    let progress = false;
    for (const rec of pending) {
      if (foundCounterexample || Date.now() >= hardDeadlineMs - 4000) break;
      const ex = findInducedTree(rec.masks, rec.n, rec.K, budget,
        { deadlineMs: Math.min(hardDeadlineMs - 4000, Date.now() + 30000), order: 0, candidateMode: 0 });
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

// ================= exact DFS self-test vs brute force =================
function runSelfTest() {
  const rng = mulberry32((1234567 ^ 0x51f7a3) >>> 0);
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
  {
    const n = 12, edges = [];
    for (let i = 0; i < n; i++) edges.push([i, (i + 1) % n]);
    const masks = masksFromEdges(n, edges);
    for (const K of [10, 11, 12]) checkCase(masks, n, K, 'C12', K % 4, K % 2);
  }
  const ps = [0.15, 0.25, 0.35, 0.5, 0.65];
  for (let t = 0; t < 180; t++) {
    const n = 12 + (t % 4);
    const p = ps[t % ps.length];
    const masks = new Array(n).fill(0n);
    for (let u = 0; u < n; u++) for (let v = u + 1; v < n; v++) if (rng() < p) { masks[u] |= bit(v); masks[v] |= bit(u); }
    for (const K of [4, 5, 6, 7, 8]) checkCase(masks, n, K, 'random-t' + t + '-p' + p, t % 4, t % 2);
  }
  SELFTEST = { cases, mismatches };
  return SELFTEST;
}

// ================= quick self-test (fast, non-mutating) =================
function popcountReference(b) {
  b &= (1n << 64n) - 1n;
  let c = 0;
  while (b) { c += Number(b & 1n); b >>= 1n; }
  return c;
}
function runQuickSelfTest() {
  let bad = 0;
  const checks = [
    ['popcount(1n<<40n)', popcount(1n << 40n), 1],
    ['popcount((1n<<40n)|1n)', popcount((1n << 40n) | 1n), 2],
    ['popcount((1n<<63n)|(1n<<39n)|1n)', popcount((1n << 63n) | (1n << 39n) | 1n), 3],
    ['popcount(allMaskN(64))', popcount(allMaskN(64)), 64],
  ];
  for (const [name, got, want] of checks) {
    if (got !== want) { console.error('[self-test] FAIL ' + name + '=' + got + ' expected ' + want); bad++; }
    else console.log('[self-test] OK ' + name + '=' + got);
  }
  const rng = mulberry32(0x5EED);
  for (let t = 0; t < 500; t++) {
    let v = 0n;
    for (let k = 0; k < 4; k++) v = (v << 16n) | BigInt((rng() * 65536) | 0);
    v &= allMaskN(64);
    const a = popcount(v), b = popcountReference(v);
    if (a !== b) { console.error('[self-test] FAIL random bigint ' + v + ': popcount=' + a + ' reference=' + b); bad++; break; }
  }
  if (!bad) console.log('[self-test] PASS hunt_r5_deep: 64-bit BigInt popcount covers all bits 0..63');
  return bad ? 1 : 0;
}

// ================= main search =================
function main() {
  const args = process.argv.slice(2);
  let BUDGET_MS = 180000;
  let OUT_PATH = path.join(__dirname, 'nemotron_r5_deep_hunt.md');
  let SEED = 1234567;
  for (const a of args) {
    if (a.startsWith('--budget-ms=')) BUDGET_MS = parseInt(a.slice('--budget-ms='.length), 10) || BUDGET_MS;
    else if (a.startsWith('--out=')) OUT_PATH = a.slice('--out='.length);
    else if (a.startsWith('--seed=')) SEED = parseInt(a.slice('--seed='.length), 10) || SEED;
  }
  if (args.includes('--self-test')) return { selfTest: runQuickSelfTest(), OUT_PATH, BUDGET_MS, SEED, args };
  runSelfTest();
  const rng = mulberry32(SEED);

  const structuredDeadline = START + BUDGET_MS * 0.30;
  const randomDeadline = START + BUDGET_MS * 0.46;
  const hardDeadline = START + BUDGET_MS - 4000;

  // Phase 1: structured
  const items = generateStructured();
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
  if (!foundCounterexample) runSA(mulberry32(SEED ^ 0x9e3779b9), BUDGET_MS);

  // Phase 4: recheck inconclusive
  if (!foundCounterexample) recheckInconclusive(hardDeadline);

  return { OUT_PATH, BUDGET_MS, SEED, args };
}

// ================= report =================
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
function buildReport(ctx) {
  const { OUT_PATH, BUDGET_MS, SEED } = ctx;
  const runtimeMs = Date.now() - START;
  const allCore = records;
  const countersByStatus = statusCounts(allCore);
  const coreByN = new Map(), coreByRad = new Map(), coreByDiam = new Map();
  for (const r of allCore) {
    coreByN.set(r.n, (coreByN.get(r.n) || 0) + 1);
    coreByRad.set(r.mt.rad, (coreByRad.get(r.mt.rad) || 0) + 1);
    coreByDiam.set(r.mt.diam, (coreByDiam.get(r.mt.diam) || 0) + 1);
  }
  const lines = [];
  lines.push('# WOWII Conjecture 84 — deep open-core counterexample hunt (hunt_r5_deep)');
  lines.push('');
  lines.push('- Run finished (UTC): ' + new Date().toISOString());
  lines.push('- Script: `findings/conjecture84/hunt_r5_deep.js`');
  lines.push('- Output: `findings/conjecture84/nemotron_r5_deep_hunt.md`');
  lines.push('- Command: `node findings/conjecture84/hunt_r5_deep.js --budget-ms=' + BUDGET_MS + ' --seed=' + SEED + '`');
  lines.push('- Node: ' + process.version + '; seed=' + SEED + '; budget-ms=' + BUDGET_MS + '; actual runtime-ms=' + runtimeMs);
  lines.push('');
  lines.push('## Target');
  lines.push('');
  lines.push('Conjecture: `largestInducedTreeSize(G) >= 2*rad(G)`, where `largestInducedTreeSize(G)` is the maximum number of vertices of an induced subgraph of G that is a tree. A counterexample in this hunt must lie in the open core:');
  lines.push('');
  lines.push('- connected, simple, finite;');
  lines.push('- 12 <= n <= 34;');
  lines.push('- delta(G) = 1;');
  lines.push('- rad(G) in {5, 6, 7};');
  lines.push('- diam(G) = rad(G)+1 or rad(G)+2;');
  lines.push('- every leaf neighbour v satisfies ecc(v) <= 2*rad(G)-3 (spotlight on ecc(v) = rad(G)).');
  lines.push('');
  lines.push('For such a graph, with K = 2*rad(G), a counterexample is exactly a core graph with no induced tree on K vertices (any induced tree on >K vertices contains a connected induced subtree on exactly K vertices, by leaf pruning).');
  lines.push('');
  lines.push('## Methods (exact where stated)');
  lines.push('');
  lines.push('- Metrics rad/diam/ecc/delta/leaf-neighbour eccentricities: exact BFS from every vertex (mask BFS, BigInt bitmasks safe to n=64, used to n=34).');
  lines.push('- Fast screen: randomized greedy growth of a connected induced tree (each added vertex has exactly one neighbour in the current set, so the induced subgraph stays a tree); 120 trials in structured/random screening, 200 for SA snapshots, 10 per SA proposal (deterministic per graph via a hash seed). A screen witness with >=K vertices refutes the graph; verifyIsTree re-checks every heuristic witness.');
  lines.push('- Exact decision: include/exclude DFS for an induced tree on >=K vertices at cap K=2*rad. State (S,X): S = current tree vertices, X = excluded vertices; candidates have exactly one neighbour in S; vertices with >=2 neighbours in S are permanently forbidden; branching on one candidate (include first, then exclude) is complete for connected induced trees containing the seed; seeds are tried in an order with all earlier seeds excluded (every tree has a unique earliest seed). Pruning: popcount of allowed vertices and of the allowed component containing S must be >=K. Node budgets: 500,000 (structured/random, 4 s wall each), 1,000,000 (SA snapshots, 8 s wall each), then inconclusive core graphs rechecked at 3,000,000 and 12,000,000 nodes (30 s wall each, before the hard deadline). Exceeding a budget is recorded as inconclusive, never as "none".');
  lines.push('- Exact-DFS validation in this run: ' + SELFTEST.cases + ' self-test cases comparing the capped DFS against brute-force enumeration of all K-subsets (explicit C_12 at K=10,11,12 plus seeded random graphs on n=12..15 at K=4..8, rotating seed orders/candidate heuristics); mismatches=' + SELFTEST.mismatches.length + (SELFTEST.mismatches.length ? (' :: ' + SELFTEST.mismatches.slice(0, 5).join(' ; ')) : '') + '. Additionally, every 211th heuristic refutation (first included) was cross-checked with the exact DFS at the same cap K: attempted=' + crossCheck.attempted + ', exact-found=' + crossCheck.found + ', exact-none-mismatch=' + crossCheck.noneMismatch + ', exact-budget=' + crossCheck.budget + '.');
  lines.push('- Structured families: cycles C_n; complete bipartite K_a,b (girth 4); named cages (Petersen (3,5)-cage, Heawood (3,6)-cage, Clebsch girth-4 5-regular); random regular / expander graphs (cage-like proxy, d=2,3,4); cartesian products of cycles and of paths (grids); tensor products of cycles; clique and independent blowups of cycles and complete graphs; each with leaves (single/multiple/prefix), tails (length 1-4 at vertex 0 and a middle vertex), and corona (leaf at every vertex) attachments.');
  lines.push('- Random phase: G(n,p) and G(n,m), n uniform in 12..34, mulberry32 RNG seeded ' + SEED + '.');
  lines.push('- SA/tabu phase: fixed-n edge flips (60%) and edge swaps (40%), tabu tenure 9 iterations (aspiration by run-best), Metropolis acceptance, restarts from a pool of near-core structured graphs plus perturbations of best-so-far. Objective = core-constraint penalties + 12 x (heuristicLB - 2rad) - 0.05 x diam. Throttled snapshots of the best heuristic difference LB-2rad sent to the rescreen and exact capped DFS.');
  lines.push('- Phase deadlines within the budget: structured until 30%, random until 46%, SA until 93%, recheck until budget-4s. Phases stop early only on a verified/candidate counterexample or when their list/pool is exhausted.');
  lines.push('');

  lines.push('## Counterexamples');
  lines.push('');
  const ces = allCore.filter(r => r.status.startsWith('counterexample'));
  if (!ces.length) {
    lines.push('**None found.** No graph evaluated in this run was simultaneously (a) in the open core defined above and (b) exhaustively shown by the capped DFS to have no induced tree on 2*rad vertices. This is a statement about the graphs and budgets actually used, not a proof of the conjecture.');
  } else {
    for (const r of ces) {
      const mt = r.mt;
      lines.push('### ' + r.status + ' — n=' + r.n + ', rad=' + mt.rad + ', diam=' + mt.diam + ', K=' + r.K + ', label="' + r.label + '" (phase ' + r.phase + ')');
      lines.push('');
      lines.push('- delta=' + mt.delta + ', m=' + r.m + ', leafNeighborMaxEcc=' + mt.leafNeighborMaxEcc + ', leafNeighborCentralCount(ecc==rad)=' + mt.leafNeighborCentralCount);
      lines.push('- leaf neighbour (leaf, nb, ecc): ' + mt.leafNeighborEccs.map(t => '(' + t.join(',') + ')').join(' '));
      lines.push('- exact largest induced tree size L=' + r.exactL + ' (margin L-2rad=' + (r.exactL - r.K) + '), exactNodes=' + r.exactNodes);
      lines.push('');
      lines.push(graphBlock(r));
      lines.push('');
    }
  }

  lines.push('## Near-misses');
  lines.push('');
  const tight = allCore.filter(r => r.exactL !== null && r.exactL === r.K - 1 && r.status.startsWith('counterexample-verified')).sort((a, b) => a.n - b.n || a.K - b.K);
  if (tight.length) {
    lines.push('Verified core graphs with exact largest induced tree L = K-1 = 2*rad-1 (one short of a counterexample):');
    for (const r of tight) {
      const mt = r.mt;
      lines.push('- L=' + r.exactL + ' = K-1, n=' + r.n + ', rad=' + mt.rad + ', diam=' + mt.diam + ', K=' + r.K + ', margin=' + (r.exactL - r.K) + ', leafNbCentral(ecc==rad)=' + mt.leafNeighborCentralCount + ', leafNbMaxEcc=' + mt.leafNeighborMaxEcc + ', label="' + r.label + '"');
    }
  } else {
    lines.push('None (no verified exact-L=K-1 core graph).');
  }
  const nearHeur = allCore.filter(r => r.status !== 'counterexample-verified' && r.LB === r.K - 1 && r.exactL === null && r.status !== 'inconclusive').sort((a, b) => a.n - b.n || a.K - b.K);
  if (nearHeur.length) {
    lines.push('');
    lines.push('Core graphs with heuristic lower bound LB = K-1 (one short) but exact largest tree not yet determined (heuristic screen only):');
    for (const r of nearHeur.slice(0, 20)) {
      const mt = r.mt;
      lines.push('- LB=' + r.LB + ' = K-1, n=' + r.n + ', rad=' + mt.rad + ', diam=' + mt.diam + ', K=' + r.K + ', status=' + r.status + ', label="' + r.label + '"');
    }
    if (nearHeur.length > 20) lines.push('  ... and ' + (nearHeur.length - 20) + ' more.');
  }

  lines.push('');
  lines.push('## Phase counts');
  lines.push('');
  lines.push('| phase | generated/attempted | processed (unique) | core records | heuristic-refuted | exact-refuted | inconclusive (final) | counterexamples |');
  lines.push('|---|---|---|---|---|---|---|---|');
  const hr = countersByStatus;
  const coreCount = allCore.length;
  const heurRefuted = (hr['refuted-heuristic'] || 0) + (hr['refuted-exact'] || 0) + (hr['refuted-exact-recheck'] || 0) + (hr['refuted-verification'] || 0);
  const exactRefuted = (hr['refuted-exact'] || 0) + (hr['refuted-exact-recheck'] || 0) + (hr['refuted-verification'] || 0);
  const inconclusive = hr['inconclusive'] || 0;
  const counterexamples = hr['counterexample-verified'] || 0;
  lines.push('| structured | ' + counters.structured.raw + ' | ' + counters.structured.processedUnique + ' | ' + coreCount + ' | ' + heurRefuted + ' | ' + exactRefuted + ' | ' + inconclusive + ' | ' + counterexamples + ' |');
  lines.push('| random | ' + counters.random.attempted + ' | ' + counters.random.attempted + ' | - | - | - | - | - |');
  lines.push('| sa (snapshots) | ' + counters.sa.proposals + ' proposals | ' + counters.sa.coreSeen.size + ' distinct core visited | - | - | - | - | - |');
  lines.push('');
  lines.push('- Structured raw items generated: ' + counters.structured.raw + '; unique planned: ' + counters.structured.uniquePlanned + '; processed: ' + counters.structured.processedUnique + '; cutOffByDeadline=' + counters.structured.cutOff + '.');
  lines.push('- Random graphs attempted: ' + counters.random.attempted + '.');
  lines.push('- SA: proposals=' + counters.sa.proposals + ', accepted=' + counters.sa.accepted + ', tabuRejected=' + counters.sa.tabuRejected + ', restarts=' + counters.sa.restarts + ', distinct core graphs visited=' + counters.sa.coreSeen.size + '.');

  lines.push('');
  lines.push('### Structured families (raw / unique retained)');
  lines.push('');
  lines.push('| family | raw | unique |');
  lines.push('|---|---|---|');
  const famSorted = [...familyRaw.entries()].sort((a, b) => b[1] - a[1]);
  for (const [fam, raw] of famSorted) {
    lines.push('| ' + fam + ' | ' + raw + ' | ' + (familyUnique.get(fam) || 0) + ' |');
  }

  lines.push('');
  lines.push('## Core records by n');
  lines.push('');
  lines.push('| n | core records |');
  lines.push('|---|---|');
  for (let n = 12; n <= 34; n++) {
    const c = coreByN.get(n) || 0;
    if (c) lines.push('| ' + n + ' | ' + c + ' |');
  }

  lines.push('');
  lines.push('## Core records by rad');
  lines.push('');
  lines.push('| rad | core records |');
  lines.push('|---|---|');
  for (const r of [5, 6, 7]) lines.push('| ' + r + ' | ' + (coreByRad.get(r) || 0) + ' |');

  lines.push('');
  lines.push('## Core records by diam');
  lines.push('');
  lines.push('| diam | core records |');
  lines.push('|---|---|');
  for (const [d, c] of [...coreByDiam.entries()].sort((a, b) => a[0] - b[0])) lines.push('| ' + d + ' | ' + c + ' |');

  lines.push('');
  lines.push('## Leaf-neighbour eccentricity spotlight (ecc == rad)');
  lines.push('');
  const centralGraphs = allCore.filter(r => r.mt.leafNeighborCentralCount > 0).sort((a, b) => b.mt.leafNeighborCentralCount - a.mt.leafNeighborCentralCount || a.n - b.n);
  lines.push('Core graphs with at least one leaf-neighbour of ecc == rad (central leaf-neighbour): ' + centralGraphs.length + ' / ' + allCore.length);
  for (const r of centralGraphs.slice(0, 25)) {
    const mt = r.mt;
    lines.push('- n=' + r.n + ', rad=' + mt.rad + ', diam=' + mt.diam + ', leafNbCentral=' + mt.leafNeighborCentralCount + ' of ' + mt.leaves.length + ' leaves, leafNbMaxEcc=' + mt.leafNeighborMaxEcc + ', status=' + r.status + ', label="' + r.label + '"');
  }
  if (centralGraphs.length > 25) lines.push('  ... and ' + (centralGraphs.length - 25) + ' more.');

  lines.push('');
  lines.push('## Closest core graphs (heuristic lower bound minus 2rad)');
  lines.push('');
  lines.push('The heuristic LB is a lower bound on the largest induced tree size, so LB-2rad < 0 does NOT by itself give a counterexample; only an exhaustive capped DFS with status "none" does.');
  const sorted = [...allCore].sort((a, b) => (a.LB - a.K) - (b.LB - b.K) || a.n - b.n);
  lines.push('Ten smallest heuristic LB-2rad core records:');
  let shown = 0;
  for (const r of sorted) {
    if (shown >= 10) break;
    const mt = r.mt;
    lines.push('- LB-2rad=' + (r.LB - r.K) + ', n=' + r.n + ', m=' + r.m + ', rad=' + mt.rad + ', diam=' + mt.diam + ', delta=' + mt.delta + ', leafNbMaxEcc=' + mt.leafNeighborMaxEcc + ', leafNbCentral=' + mt.leafNeighborCentralCount + ', LB=' + r.LB + ', K=' + r.K + ', status=' + r.status + ', exactNodes=' + r.exactNodes + ', label="' + r.label + '"');
    shown++;
  }

  lines.push('');
  lines.push('## Inconclusive core graphs (exact DFS budget exhausted; NOT counterexamples)');
  lines.push('');
  const inc = allCore.filter(r => r.status === 'inconclusive');
  if (!inc.length) { lines.push('None.'); }
  else {
    for (const r of inc) {
      const mt = r.mt;
      lines.push('- n=' + r.n + ', rad=' + mt.rad + ', diam=' + mt.diam + ', K=' + r.K + ', LB=' + r.LB + ', exactNodes=' + r.exactNodes + ', recheckBudget=' + (r.recheckBudget || '-') + ', label="' + r.label + '"');
      lines.push('  ' + graphBlock(r).split('\n').slice(0, 2).join('\n'));
    }
  }

  lines.push('');
  lines.push('## Limitations');
  lines.push('');
  lines.push('- Structured list is finite and was processed only until its phase deadline if cutOffByDeadline=true; random sampling and SA are stochastic searches over n=12..34, not an enumeration of all graphs.');
  lines.push('- Graphs whose exact capped DFS exhausted a node/wall budget are listed as inconclusive above; they are neither counterexamples nor refuted.');
  lines.push('- Edge counts (m) are given for every listed counterexample and near-miss (adjacency + edge list); non-core generated graphs are counted, not listed.');
  lines.push('- n=33 and n=34 require BigInt bitmasks (beyond 32 bits); all bit operations use BigInt throughout.');

  fs.writeFileSync(OUT_PATH, lines.join('\n') + '\n', 'utf8');
  return lines.join('\n') + '\n';
}

// ================= entry =================
const ctx = main();
if (ctx.selfTest !== undefined) process.exit(ctx.selfTest);
const report = buildReport(ctx);
console.log('=== hunt_r5_deep.js : WOWII Conjecture 84 deep open-core hunt ===');
console.log('Target: connected, delta=1, rad in {5,6,7}, diam in {rad+1, rad+2}, leaf-neighbour ecc <= 2rad-3, n in 12..34.');
console.log('Budget-ms=' + ctx.BUDGET_MS + '; seed=' + ctx.SEED + '; runtime-ms=' + (Date.now() - START));
console.log('Core records: ' + records.length);
console.log('Counterexamples (verified): ' + records.filter(r => r.status === 'counterexample-verified').length);
console.log('Report written to: ' + ctx.OUT_PATH);
