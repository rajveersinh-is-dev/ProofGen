'use strict';
/*
 * Test Lemma L (findings/conjecture84/savant_rad4_ecc4.md, section 10) and analogues.
 *
 * Lemma L: connected G, rad(G)=r, c a center (ecc(c)=r).
 *   (A) c lies on an induced path with >= 2r-1 vertices.
 *   (B) c belongs to an induced tree with >= 2r-1 vertices.
 *   (C) if delta(G)=1, for every leaf u with neighbour v (support vertex),
 *       G-u contains an induced tree with >= 2r-1 vertices containing v,
 *       where r = rad(G) (original graph). Tested per leaf pair (u,v):
 *       if v has several leaves, every single-leaf removal is tested.
 *
 * Exactness strategy:
 *  - Path existence: DFS extending an induced path at either end,
 *    memoised on (vertex-set mask, unordered endpoints). Completely
 *    exhausting this DFS proves non-existence. If a node cap is hit,
 *    fall back to exact enumeration of (K-1)-subsets of V\{c}.
 *  - Tree existence: DFS adding "free" vertices (exactly one neighbour
 *    in the current set), memoised on the set mask. Every induced tree
 *    containing c has an ordering (by in-tree distance from c) in which
 *    each new vertex has exactly one neighbour in the earlier set, so
 *    exhausting this DFS proves non-existence. Cap hit -> exact subsets.
 *  - A ">=K" path/tree containing c exists iff one of size exactly K
 *    exists (take a contiguous subpath / prune leaves != c).
 *  - Every recorded counterexample is re-verified at the end with the
 *    independent exact subset enumeration.
 *
 * Scope: all labelled graphs with 2<=n<=7; structured families plus
 * seeded random graphs with 8<=n<=18 and rad in {3,4,5}.
 */
const fs = require('fs');
const path = require('path');

const T_START = Date.now();

// ---------------------------------------------------------------- CLI
// By default nothing is written: pass --write (local findings report) or
// --out <path>.  --self-test runs only the fast non-mutating self-tests.
const ARGS = process.argv.slice(2);
let OUT_PATH = null;
let SELF_TEST = false;
for (let i = 0; i < ARGS.length; i++) {
  const a = ARGS[i];
  if (a === '--self-test') SELF_TEST = true;
  else if (a === '--write') OUT_PATH = path.join(__dirname, 'tinsel_lemma_L.md');
  else if (a === '--out') OUT_PATH = path.resolve(ARGS[++i] || '');
  else if (a.startsWith('--out=')) OUT_PATH = path.resolve(a.slice('--out='.length));
  else if (a === '--help') { console.log('usage: node test_lemma_L.js [--write] [--out <path>] [--self-test]'); process.exit(0); }
  else { console.error('unknown argument: ' + a); process.exit(2); }
}
if (OUT_PATH === '') { console.error('--out needs a path'); process.exit(2); }

// ---------------------------------------------------------------- utilities
function mulberry32(seed) {
  let a = seed >>> 0;
  return function () {
    a |= 0; a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
function popcnt(x) { let c = 0; while (x) { x &= x - 1; c++; } return c; }
function bitIdx(lowbit) { return 31 - Math.clz32(lowbit); }
function fmt(x) { return x.toLocaleString('en-US'); }
function assert(cond, msg) { if (!cond) throw new Error('ASSERT FAILED: ' + msg); }

function buildAdj(n, edges) {
  const adj = new Array(n).fill(0);
  for (const e of edges) { adj[e[0]] |= (1 << e[1]); adj[e[1]] |= (1 << e[0]); }
  return adj;
}
function edgesOf(adj) {
  const out = [];
  for (let a = 0; a < adj.length; a++)
    for (let b = a + 1; b < adj.length; b++)
      if ((adj[a] >> b) & 1) out.push([a, b]);
  return out;
}
function adjKey(adj) { return adj.length + ':' + adj.join(','); }
function adjListText(adj) {
  const lines = [];
  for (let v = 0; v < adj.length; v++) {
    const nb = [];
    for (let u = 0; u < adj.length; u++) if ((adj[v] >> u) & 1) nb.push(u);
    lines.push(v + ': [' + nb.join(', ') + ']');
  }
  return lines.join('\n');
}

function eccAll(adj, n, forbidden = -1) {
  const full = (1 << n) - 1;
  const allowed = forbidden >= 0 ? (full ^ (1 << forbidden)) : full;
  const ecc = new Array(n).fill(null);
  for (let s = 0; s < n; s++) {
    if (!((allowed >> s) & 1)) continue;
    let seen = (1 << s), frontier = seen, d = 0, ok = true;
    while (seen !== allowed) {
      let next = 0, f = frontier;
      while (f) { const lb = f & -f; next |= adj[bitIdx(lb)]; f ^= lb; }
      next &= allowed & ~seen;
      if (!next) { ok = false; break; }
      d++; seen |= next; frontier = next;
    }
    ecc[s] = ok ? d : Infinity;
  }
  return ecc;
}
function graphInfo(adj, n, forbidden = -1) {
  const full = (1 << n) - 1;
  const allowed = forbidden >= 0 ? (full ^ (1 << forbidden)) : full;
  const ecc = eccAll(adj, n, forbidden);
  let rad = Infinity, diam = 0, delta = Infinity, connected = true;
  const centers = [];
  for (let v = 0; v < n; v++) {
    if (!((allowed >> v) & 1)) continue;
    if (!Number.isFinite(ecc[v])) connected = false;
    if (ecc[v] < rad) rad = ecc[v];
    if (Number.isFinite(ecc[v]) && ecc[v] > diam) diam = ecc[v];
    const deg = popcnt(adj[v] & allowed);
    if (deg < delta) delta = deg;
  }
  for (let v = 0; v < n; v++) if (ecc[v] === rad) centers.push(v);
  return { ecc, rad, diam: connected ? diam : Infinity, delta, centers, connected };
}
function distFrom(adj, n, s, forbidden = -1) {
  const full = (1 << n) - 1;
  const allowed = forbidden >= 0 ? (full ^ (1 << forbidden)) : full;
  const dist = new Array(n).fill(-1);
  if (!((allowed >> s) & 1)) return dist;
  dist[s] = 0;
  const q = [s]; let head = 0; let seen = (1 << s);
  while (head < q.length) {
    const cur = q[head++];
    let nb = adj[cur] & allowed & ~seen;
    while (nb) {
      const lb = nb & -nb; const v = bitIdx(lb); nb ^= lb;
      dist[v] = dist[cur] + 1; seen |= (1 << v); q.push(v);
    }
  }
  return dist;
}

// ------------------------------------------------- induced subgraph checks
function connectedMaskSet(adj, mask) {
  let seen = mask & -mask;
  for (;;) {
    let expanded = seen, m = seen;
    while (m) { const lb = m & -m; expanded |= adj[bitIdx(lb)]; m ^= lb; }
    expanded &= mask;
    if (expanded === seen) return expanded === mask;
    seen = expanded;
  }
}
function inducedEdgeCount(adj, verts) {
  let edges = 0; const deg = new Array(verts.length).fill(0);
  for (let i = 0; i < verts.length; i++)
    for (let j = i + 1; j < verts.length; j++)
      if ((adj[verts[i]] >> verts[j]) & 1) { edges++; deg[i]++; deg[j]++; }
  return { edges, deg };
}
function isPathSet(adj, verts) {
  const K = verts.length;
  if (K <= 1) return true;
  let mask = 0; for (const v of verts) mask |= (1 << v);
  const { edges, deg } = inducedEdgeCount(adj, verts);
  if (edges !== K - 1) return false;
  for (const d of deg) if (d > 2) return false;
  return connectedMaskSet(adj, mask);
}
function isTreeSet(adj, verts) {
  const K = verts.length;
  if (K <= 1) return true;
  let mask = 0; for (const v of verts) mask |= (1 << v);
  const { edges } = inducedEdgeCount(adj, verts);
  if (edges !== K - 1) return false;
  return connectedMaskSet(adj, mask);
}
function existsExact(adj, n, c, K, kind, forbidden = -1) {
  if (K <= 1) return c !== forbidden;
  const universe = [];
  for (let v = 0; v < n; v++) if (v !== c && v !== forbidden) universe.push(v);
  if (K - 1 > universe.length) return false;
  const chosen = new Array(K - 1);
  let found = false;
  (function rec(pos, start) {
    if (found) return;
    if (pos === K - 1) {
      const verts = [c, ...chosen];
      found = kind === 'path' ? isPathSet(adj, verts) : isTreeSet(adj, verts);
      return;
    }
    for (let i = start; i <= universe.length - (K - 1 - pos); i++) {
      chosen[pos] = universe[i];
      rec(pos + 1, i + 1);
      if (found) return;
    }
  })(0, 0);
  return found;
}

// ------------------------------------------------------------ DFS searches
function pathSearch(adj, n, c, K, cap = 60000, forbidden = -1) {
  const full = (1 << n) - 1;
  const allowed = forbidden >= 0 ? (full ^ (1 << forbidden)) : full;
  if (K <= 1) return { found: true, exhausted: true, nodes: 0 };
  if (K > popcnt(allowed)) return { found: false, exhausted: true, nodes: 0 };
  const dist = distFrom(adj, n, c, forbidden);
  const dead = new Set();
  let nodes = 0, aborted = false;
  function dfs(mask, endA, endB, size) {
    if (size >= K) return true;
    const lo = Math.min(endA, endB), hi = Math.max(endA, endB);
    const key = mask * 324 + lo * 18 + hi;
    if (dead.has(key)) return false;
    nodes++; if (nodes > cap) { aborted = true; return false; }
    const ends = endA === endB ? [endA] : [endA, endB];
    const moves = [];
    for (const end of ends) {
      let cand = adj[end] & allowed & ~mask;
      while (cand) {
        const lb = cand & -cand; const v = bitIdx(lb); cand ^= lb;
        if ((adj[v] & mask) === (1 << end)) moves.push([v, end]);
      }
    }
    moves.sort((x, y) => (dist[y[0]] - dist[x[0]]) || (popcnt(adj[y[0]]) - popcnt(adj[x[0]])));
    for (const mv of moves) {
      const v = mv[0], end = mv[1];
      const nmask = mask | (1 << v);
      const hit = end === endA ? dfs(nmask, v, endB, size + 1) : dfs(nmask, endA, v, size + 1);
      if (hit) return true;
      if (aborted) return false;
    }
    dead.add(key);
    return false;
  }
  const found = dfs(1 << c, c, c, 1);
  return { found: found && !aborted, exhausted: !aborted && !found, aborted, nodes };
}

function treeSearch(adj, n, c, K, cap = 60000, forbidden = -1) {
  const full = (1 << n) - 1;
  const allowed = forbidden >= 0 ? (full ^ (1 << forbidden)) : full;
  if (K <= 1) return { found: true, exhausted: true, nodes: 0 };
  if (K > popcnt(allowed)) return { found: false, exhausted: true, nodes: 0 };
  const dist = distFrom(adj, n, c, forbidden);
  const dead = new Set();
  let nodes = 0, aborted = false;
  function dfs(mask, size) {
    if (size >= K) return true;
    if (dead.has(mask)) return false;
    nodes++; if (nodes > cap) { aborted = true; return false; }
    const cand = [];
    let rest = allowed & ~mask;
    while (rest) {
      const lb = rest & -rest; const v = bitIdx(lb); rest ^= lb;
      if (popcnt(adj[v] & mask) === 1) cand.push(v);
    }
    cand.sort((x, y) => (dist[y] - dist[x]) || (popcnt(adj[y] & allowed) - popcnt(adj[x] & allowed)));
    for (const v of cand) {
      if (dfs(mask | (1 << v), size + 1)) return true;
      if (aborted) return false;
    }
    dead.add(mask);
    return false;
  }
  const found = dfs(1 << c, 1);
  return { found: found && !aborted, exhausted: !aborted && !found, aborted, nodes };
}

function decideTree(adj, n, c, K, forbidden = -1) {
  if (K <= 1) return { pass: true, method: 'singleton' };
  if (K > n - (forbidden >= 0 ? 1 : 0)) return { pass: false, method: 'size-exceeds-available' };
  const ts = treeSearch(adj, n, c, K, 60000, forbidden);
  if (ts.found) return { pass: true, method: 'treeDFS' };
  if (ts.exhausted) return { pass: false, method: 'treeDFS-exhaustive' };
  return { pass: existsExact(adj, n, c, K, 'tree', forbidden), method: 'exact-subsets' };
}

function decideAB(adj, n, info, c) {
  const K = 2 * info.rad - 1;
  if (K <= 1) return { K, A: true, B: true, aMethod: 'singleton', bMethod: 'singleton' };
  const ps = pathSearch(adj, n, c, K, 60000, -1);
  let A, aMethod;
  if (ps.found) { A = true; aMethod = 'pathDFS'; }
  else if (ps.exhausted) { A = false; aMethod = 'pathDFS-exhaustive'; }
  else { A = existsExact(adj, n, c, K, 'path', -1); aMethod = 'exact-subsets'; }
  let B, bMethod;
  if (A) { B = true; bMethod = 'path-witness'; }
  else {
    const t = decideTree(adj, n, c, K, -1);
    B = t.pass; bMethod = t.method;
  }
  return { K, A, B, aMethod, bMethod };
}

// ------------------------------------------------------------------ stats
const buckets = new Map();
function bucket(key) {
  if (!buckets.has(key)) buckets.set(key, { graphs: 0, centers: 0, aPass: 0, aFail: 0, bPass: 0, bFail: 0, cPairs: 0, cPass: 0, cFail: 0 });
  return buckets.get(key);
}
function sumBuckets(pred) {
  const s = { graphs: 0, centers: 0, aPass: 0, aFail: 0, bPass: 0, bFail: 0, cPairs: 0, cPass: 0, cFail: 0 };
  for (const [k, b] of buckets) if (pred(k)) for (const f of Object.keys(s)) s[f] += b[f];
  return s;
}
const counterexamples = { A: [], B: [], C: [] };
// Keep a few exhaustive examples and (up to 15) larger-pool examples per question,
// so that pool counterexamples are not crowded out by labelled exhaustive copies.
const CE_CAPS = { exh: 3, pool: 15, other: 15 };
let cAltStats = { tested: 0, pass: 0, fail: 0 };
// Failure signatures (counted for EVERY failing instance, not only stored examples):
// scope; n; rad; diam; delta; sorted degree sequence; sorted eccentricities; distinguished degree.
const failureSigs = { A: new Map(), B: new Map(), C: new Map() };
function addSig(kind, key) { failureSigs[kind].set(key, (failureSigs[kind].get(key) || 0) + 1); }
function sortedDegEcc(adj, n, info) {
  const degs = []; for (let v = 0; v < n; v++) degs.push(popcnt(adj[v]));
  degs.sort((a, b) => a - b);
  const eccs = info.ecc.filter(x => x !== null).slice().sort((a, b) => a - b);
  return { degs, eccs };
}

function recordCE(kind, data) {
  const cap = CE_CAPS[data.scope] || 15;
  const already = counterexamples[kind].filter(d => d.scope === data.scope).length;
  if (already < cap) counterexamples[kind].push(data);
}
function processGraph(adj, n, source, bKey) {
  const info = graphInfo(adj, n, -1);
  if (!info.connected || !Number.isFinite(info.rad)) return null;
  const b = bucket(bKey);
  b.graphs++;
  const K = 2 * info.rad - 1;
  const scope = bKey.startsWith('pool:') ? 'pool' : (bKey.startsWith('exh:') ? 'exh' : 'other');
  for (const c of info.centers) {
    b.centers++;
    const r = decideAB(adj, n, info, c);
    if (r.A) b.aPass++; else {
      b.aFail++;
      const se = sortedDegEcc(adj, n, info);
      addSig('A', [scope, 'n=' + n, 'rad=' + info.rad, 'diam=' + info.diam, 'delta=' + info.delta, 'degs=[' + se.degs.join(',') + ']', 'eccs=[' + se.eccs.join(',') + ']', 'deg(c)=' + popcnt(adj[c])].join('; '));
      recordCE('A', { adj: adj.slice(), n, rad: info.rad, diam: info.diam, delta: info.delta, K: r.K, center: c, ecc: info.ecc.slice(), source, scope });
    }
    if (r.B) b.bPass++; else {
      b.bFail++;
      const se = sortedDegEcc(adj, n, info);
      addSig('B', [scope, 'n=' + n, 'rad=' + info.rad, 'diam=' + info.diam, 'delta=' + info.delta, 'degs=[' + se.degs.join(',') + ']', 'eccs=[' + se.eccs.join(',') + ']', 'deg(c)=' + popcnt(adj[c])].join('; '));
      recordCE('B', { adj: adj.slice(), n, rad: info.rad, diam: info.diam, delta: info.delta, K: r.K, center: c, ecc: info.ecc.slice(), source, scope });
    }
  }
  if (info.delta === 1) {
    for (let u = 0; u < n; u++) {
      if (popcnt(adj[u]) !== 1) continue;
      const v = bitIdx(adj[u] & -adj[u]);
      const cres = decideTree(adj, n, v, K, u);
      b.cPairs++;
      if (cres.pass) b.cPass++; else {
        b.cFail++;
        const infoP = graphInfo(adj, n, u);
        const Kp = 2 * infoP.rad - 1;
        let altPass;
        if (Kp === K) altPass = false;
        else if (Kp <= 1) altPass = true;
        else altPass = decideTree(adj, n, v, Kp, u).pass;
        cAltStats.tested++; if (altPass) cAltStats.pass++; else cAltStats.fail++;
        const se = sortedDegEcc(adj, n, info);
        addSig('C', [scope, 'n=' + n, 'rad=' + info.rad, 'diam=' + info.diam, 'delta=' + info.delta, 'K=' + K, 'degs=[' + se.degs.join(',') + ']', 'eccs=[' + se.eccs.join(',') + ']', 'deg(v)=' + popcnt(adj[v]), 'rad(G-u)=' + infoP.rad].join('; '));
        recordCE('C', { adj: adj.slice(), n, rad: info.rad, diam: info.diam, delta: info.delta, K, leaf: u, support: v, source, radPrime: infoP.rad, Kprime: Kp, altPass, scope });
      }
    }
  }
  return info;
}

// --------------------------------------------------------------- self-tests
function runSelfTests() {
  // Certain small cases.
  for (const [n, expectRad] of [[4, 2], [6, 3], [8, 4]]) {
    const edges = []; for (let i = 0; i < n; i++) edges.push([i, (i + 1) % n]);
    const adj = buildAdj(n, edges); const info = graphInfo(adj, n);
    assert(info.rad === expectRad, 'C' + n + ' rad');
    for (const c of info.centers) { const r = decideAB(adj, n, info, c); assert(r.A && r.B, 'C' + n + ' centre ' + c + ' A/B'); }
  }
  { // C8 + pendant at 0, leaf 8. rad=4, centre 0.
    const edges = []; for (let i = 0; i < 8; i++) edges.push([i, (i + 1) % 8]); edges.push([0, 8]);
    const adj = buildAdj(9, edges); const info = graphInfo(adj, 9);
    assert(info.rad === 4 && info.ecc[0] === 4 && info.delta === 1, 'C8+pendant params');
    const r = decideAB(adj, 9, info, 0); assert(r.A && r.B, 'C8+pendant centre A/B');
    assert(decideTree(adj, 9, 0, 7, 8).pass, 'C8+pendant C');
  }
  { // star and paths
    const adj = buildAdj(6, [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5]]);
    const info = graphInfo(adj, 6); assert(info.rad === 1, 'star rad');
    const r = decideAB(adj, 6, info, 0); assert(r.A && r.B, 'star A/B');
    const adj7 = buildAdj(7, [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]]);
    const info7 = graphInfo(adj7, 7); assert(info7.rad === 3, 'P7 rad');
    const r7 = decideAB(adj7, 7, info7, 3); assert(r7.A && r7.B, 'P7 A/B');
  }
  // Cross-check DFS searches against exact subset enumeration on random small graphs.
  const rng = mulberry32(1234567);
  let comparisons = 0;
  for (let t = 0; t < 400; t++) {
    const n = 8;
    const kind = t % 3;
    let adj;
    if (kind === 0) { const e = []; for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) if (rng() < 0.35) e.push([a, b]); adj = buildAdj(n, e); }
    else if (kind === 1) { const e = randomTreeEdges(n, rng); for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) if (rng() < 0.12) e.push([a, b]); adj = buildAdj(n, e); }
    else { adj = randomCoreAdj(n, rng, 'layered', 0); }
    const info = graphInfo(adj, n);
    if (!info.connected) continue;
    for (const c of info.centers) {
      const K = 2 * info.rad - 1;
      if (K <= 1) continue;
      const ps = pathSearch(adj, n, c, K, 1000000000, -1);
      assert(!ps.aborted, 'selftest pathSearch aborted');
      assert(ps.found === existsExact(adj, n, c, K, 'path', -1), 'path DFS/subset mismatch t=' + t + ' c=' + c);
      const ts = treeSearch(adj, n, c, K, 1000000000, -1);
      assert(!ts.aborted, 'selftest treeSearch aborted');
      assert(ts.found === existsExact(adj, n, c, K, 'tree', -1), 'tree DFS/subset mismatch t=' + t + ' c=' + c);
      comparisons += 2;
    }
    if (info.delta === 1) {
      const K = 2 * info.rad - 1;
      for (let u = 0; u < n; u++) if (popcnt(adj[u]) === 1) {
        const v = bitIdx(adj[u] & -adj[u]);
        const ts = treeSearch(adj, n, v, K, 1000000000, u);
        assert(!ts.aborted, 'selftest C treeSearch aborted');
        assert(ts.found === existsExact(adj, n, v, K, 'tree', u), 'C tree DFS/subset mismatch t=' + t);
        comparisons++;
      }
    }
  }
  return comparisons;
}

// ------------------------------------------------------------ random graphs
function randomTreeEdges(n, rng) {
  if (n === 1) return [];
  if (n === 2) return [[0, 1]];
  const seq = []; for (let i = 0; i < n - 2; i++) seq.push(Math.floor(rng() * n));
  const deg = new Array(n).fill(1); for (const s of seq) deg[s]++;
  const leaves = []; for (let i = 0; i < n; i++) if (deg[i] === 1) leaves.push(i);
  const edges = [];
  function takeLeaf() { let idx = 0; while (deg[leaves[idx]] !== 1) idx++; return leaves.splice(idx, 1)[0]; }
  for (const s of seq) { const leaf = takeLeaf(); edges.push([leaf, s]); deg[leaf]--; deg[s]--; if (deg[s] === 1) leaves.push(s); }
  const a = takeLeaf(); const b = takeLeaf(); edges.push([a, b]);
  return edges;
}
function randomCoreAdj(n, rng, kind, p) {
  const adj = new Array(n).fill(0);
  const add = (a, b) => { if (a !== b) { adj[a] |= (1 << b); adj[b] |= (1 << a); } };
  if (kind === 'gnp') {
    for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) if (rng() < p) add(a, b);
  } else if (kind === 'treeplus') {
    for (const e of randomTreeEdges(n, rng)) add(e[0], e[1]);
    for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) if (!((adj[a] >> b) & 1) && rng() < p) add(a, b);
  } else if (kind === 'ringlattice') {
    for (let i = 0; i < n; i++) {
      add(i, (i + 1) % n);
      if (rng() < 0.5) add(i, (i + 2) % n);
      if (rng() < 0.25) add(i, (i + 3) % n);
    }
    for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) if (rng() < 0.03) add(a, b);
  } else if (kind === 'layered') {
    const layers = []; let rem = n;
    while (rem > 0) { const s = Math.min(rem, 1 + Math.floor(rng() * 3)); layers.push(s); rem -= s; }
    const verts = []; let start = 0;
    for (const s of layers) { const L = []; for (let i = 0; i < s; i++) L.push(start++); verts.push(L); }
    for (let li = 1; li < verts.length; li++) add(verts[li - 1][0], verts[li][0]);
    for (let i = 0; i < n - 1; i++) if (rng() < 0.2) add(i, i + 1);
    for (let li = 0; li < verts.length; li++) {
      for (const a of verts[li]) {
        for (const b of verts[li]) if (a < b && rng() < 0.12) add(a, b);
        if (li + 1 < verts.length) for (const b of verts[li + 1]) if (rng() < 0.55) add(a, b);
        if (li + 2 < verts.length) for (const b of verts[li + 2]) if (rng() < 0.04) add(a, b);
      }
    }
  }
  return adj;
}
function randomAdjWithLeaf(n, rng) {
  const core = randomCoreAdj(n - 1, rng, rng() < 0.5 ? 'treeplus' : 'gnp', rng() < 0.5 ? 0.08 : 0.22);
  const adj = core.concat([0]);
  const v = Math.floor(rng() * (n - 1));
  adj[v] |= (1 << (n - 1)); adj[n - 1] |= (1 << v);
  return adj;
}

// ---------------------------------------------------------- structured graphs
function structuredGraphs() {
  const out = [];
  const push = (family, label, adj) => out.push({ family, label, n: adj.length, adj });
  const fromEdges = (n, edges) => buildAdj(n, edges);
  function cycleEdges(m, off = 0) { const e = []; for (let i = 0; i < m; i++) e.push([off + i, off + ((i + 1) % m)]); return e; }

  for (let n = 8; n <= 18; n++) {
    push('cycle', 'C' + n, fromEdges(n, cycleEdges(n)));
    { const e = []; for (let i = 0; i < n - 1; i++) e.push([i, i + 1]); push('path', 'P' + n, fromEdges(n, e)); }
    for (let k = 2; k <= Math.floor(n / 2); k++) {
      const e = cycleEdges(n); e.push([0, k]); push('cycle+chord', 'C' + n + '+(0,' + k + ')', fromEdges(n, e));
      const e2 = cycleEdges(n); e2.push([0, k]); e2.push([1, (k + 1) % n]); push('cycle+2chords', 'C' + n + '+(0,' + k + '),(1,' + (k + 1) % n + ')', fromEdges(n, e2));
    }
    for (const jumps of [[1, 2], [1, 3], [2, 3]]) {
      if (jumps.some(j => j >= n / 2 && jumps.length > 1 && j === n / 2)) { /* allowed, still simple */ }
      const e = [];
      for (let i = 0; i < n; i++) for (const j of jumps) { const b = (i + j) % n; if (i < b || (jumps.includes(1) && j === 1)) e.push([i, b]); }
      // dedup undirected edges via buildAdj (duplicate adds are idempotent)
      push('circulant', 'C' + n + '(' + jumps.join(',') + ')', fromEdges(n, e));
    }
    if (n % 2 === 0) { const e = cycleEdges(n); for (let i = 0; i < n / 2; i++) e.push([i, i + n / 2]); push('mobius-ladder', 'M' + n, fromEdges(n, e)); }
    { // wheel
      const e = cycleEdges(n - 1); for (let i = 0; i < n - 1; i++) e.push([i, n - 1]); push('wheel', 'W' + n, fromEdges(n, e));
    }
    for (const a of [1, 2, 3]) { // complete bipartite K_{a,n-a}
      const e = []; for (let i = 0; i < a; i++) for (let j = a; j < n; j++) e.push([i, j]);
      push('complete-bipartite', 'K' + a + ',' + (n - a), fromEdges(n, e));
    }
    // grids and tori for factorisations
    for (let a = 2; a <= 5; a++) {
      if (n % a) continue; const b = n / a; if (b < a) continue;
      const idx = (x, y) => x * b + y;
      const e = []; for (let x = 0; x < a; x++) for (let y = 0; y < b; y++) { if (x + 1 < a) e.push([idx(x, y), idx(x + 1, y)]); if (y + 1 < b) e.push([idx(x, y), idx(x, y + 1)]); }
      push('grid', a + 'x' + b + ' grid', fromEdges(n, e));
      if (a >= 3 && b >= 3) { const e2 = e.slice(); for (let x = 0; x < a; x++) e2.push([idx(x, 0), idx(x, b - 1)]); for (let y = 0; y < b; y++) e2.push([idx(0, y), idx(a - 1, y)]); push('torus', a + 'x' + b + ' torus', fromEdges(n, e2)); }
    }
    // C_{n-1} + pendant at 0; C_{n-2} + two pendants (same / adjacent / opposite)
    { const e = cycleEdges(n - 1); e.push([0, n - 1]); push('cycle+pendant', 'C' + (n - 1) + '+pendant@0', fromEdges(n, e)); }
    for (const mode of ['same', 'adjacent', 'opposite']) {
      const m = n - 2; const e = cycleEdges(m);
      if (mode === 'same') { e.push([0, m]); e.push([0, m + 1]); }
      else if (mode === 'adjacent') { e.push([0, m]); e.push([1, m + 1]); }
      else { e.push([0, m]); e.push([Math.floor(m / 2), m + 1]); }
      push('cycle+2pendants', 'C' + m + '+2pendants-' + mode, fromEdges(n, e));
    }
    // spiders: centre 0, legs as equal as possible, leg counts 3..6; plus one-long-leg variant
    const spider = (legLens) => {
      const e = []; let nxt = 1;
      for (const L of legLens) { let prev = 0; for (let i = 0; i < L; i++) { e.push([prev, nxt]); prev = nxt; nxt++; } }
      return fromEdges(n, e);
    };
    for (const legs of [3, 4, 5, 6]) {
      const base = Math.floor((n - 1) / legs), rem2 = (n - 1) % legs;
      if (base < 1) continue;
      const lens = Array.from({ length: legs }, (_, i) => base + (i < rem2 ? 1 : 0));
      push('spider', 'spider legs=' + lens.join('+'), spider(lens));
      const lens2 = lens.slice(); lens2[0] += 2; lens2[lens2.length - 1] -= 2;
      if (lens2[lens2.length - 1] >= 1) push('spider', 'spider legs=' + lens2.join('+'), spider(lens2));
    }
    { // balanced binary tree (breadth order)
      const e = []; for (let i = 1; i < n; i++) e.push([Math.floor((i - 1) / 2), i]);
      push('binary-tree', 'balanced binary tree n=' + n, fromEdges(n, e));
    }
    { // caterpillar: spine of ceil(n/2), remaining leaves spread along it
      const spine = Math.ceil(n / 2); const e = []; for (let i = 0; i < spine - 1; i++) e.push([i, i + 1]);
      let nxt = spine; let s = 0;
      while (nxt < n) { e.push([s % spine, nxt]); s++; nxt++; }
      push('caterpillar', 'caterpillar spine=' + spine + ' n=' + n, fromEdges(n, e));
    }
    { // double star: hubs 0-1, leaves split
      const e = [[0, 1]]; const rest = n - 2;
      for (let i = 0; i < rest; i++) e.push([i < Math.ceil(rest / 2) ? 0 : 1, 2 + i]);
      push('double-star', 'double star n=' + n + ' split=' + Math.ceil(rest / 2) + '/' + Math.floor(rest / 2), fromEdges(n, e));
    }
    // barbells: two cliques joined by a (possibly trivial) path
    for (const pair of [[2, 2], [3, 3], [3, 2], [4, 3]]) {
      const a = pair[0], bsz = pair[1]; const p = n - a - bsz; if (p < 0) continue;
      const e = [];
      for (let i = 0; i < a; i++) for (let j = i + 1; j < a; j++) e.push([i, j]);
      const offB = a + p;
      for (let i = 0; i < bsz; i++) for (let j = i + 1; j < bsz; j++) e.push([offB + i, offB + j]);
      if (p === 0) e.push([a - 1, offB]);
      else { e.push([a - 1, a]); for (let i = 0; i < p - 1; i++) e.push([a + i, a + i + 1]); e.push([a + p - 1, offB]); }
      push('barbell-cliques', 'K' + a + '-path(' + p + ')-K' + bsz + ' n=' + n, fromEdges(n, e));
      // lollipop: K_a with a path tail covering the rest
      const e2 = []; for (let i = 0; i < a; i++) for (let j = i + 1; j < a; j++) e2.push([i, j]);
      e2.push([a - 1, a]); for (let i = a; i < n - 1; i++) e2.push([i, i + 1]);
      push('lollipop', 'K' + a + '+path n=' + n, fromEdges(n, e2));
    }
    // two cycles joined by bridge/path
    for (const pair of [[3, 3], [4, 3], [4, 4]]) {
      const a = pair[0], bsz = pair[1]; const p = n - a - bsz; if (p < 0) continue;
      const e = cycleEdges(a, 0).concat(cycleEdges(bsz, a + p));
      const offB = a + p;
      if (p === 0) e.push([0, offB]); else { e.push([0, a]); for (let i = 0; i < p - 1; i++) e.push([a + i, a + i + 1]); e.push([a + p - 1, offB]); }
      push('two-cycles-path', 'C' + a + '-path(' + p + ')-C' + bsz + ' n=' + n, fromEdges(n, e));
    }
    // theta graphs: hubs 0,1 with three internally disjoint paths (edge-lengths)
    {
      const internal = n - 2;
      const combos = [[2, 3, internal - 1], [3, 3, internal - 2], [Math.max(2, Math.floor(internal / 3)), Math.max(2, Math.floor(internal / 3)), 0]];
      combos[2][2] = internal - combos[2][0] - combos[2][1] + 2; // third edge-length so internal vertices add up
      for (const lens of combos) {
        if (lens.some(x => x < 1)) continue;
        const totInternal = lens.reduce((s, x) => s + (x - 1), 0);
        if (totInternal !== internal) continue;
        const e = []; let nxt = 2;
        for (const L of lens) { let prev = 0; for (let i = 0; i < L - 1; i++) { e.push([prev, nxt]); prev = nxt; nxt++; } e.push([prev, 1]); }
        push('theta', 'theta path-edge-lengths=' + lens.join('+') + ' n=' + n, fromEdges(n, e));
      }
    }
    // blow-ups of C4, C5, C6: parts as equal as possible, independent or clique parts
    for (const m of [4, 5, 6]) {
      if (n < m) continue;
      const sizes = Array.from({ length: m }, () => Math.floor(n / m));
      let rem = n - sizes.reduce((s, x) => s + x, 0);
      for (let i = 0; rem > 0; i = (i + 1) % m) { sizes[i]++; rem--; }
      if (sizes.some(x => x < 1)) continue;
      const part = []; let start = 0;
      for (const s of sizes) { const P = []; for (let i = 0; i < s; i++) P.push(start++); part.push(P); }
      for (const cliqueParts of [false, true]) {
        const e = [];
        for (let pi = 0; pi < m; pi++) {
          const pn = (pi + 1) % m;
          for (const a of part[pi]) for (const b of part[pn]) e.push([a, b]);
          if (cliqueParts) for (let i = 0; i < part[pi].length; i++) for (let j = i + 1; j < part[pi].length; j++) e.push([part[pi][i], part[pi][j]]);
        }
        push('cycle-blowup', 'C' + m + '-blowup sizes=' + sizes.join('+') + (cliqueParts ? ' clique-parts' : ' indep-parts') + ' n=' + n, fromEdges(n, e));
      }
    }
  }
  // coronas C_m (x) K1 and P_m (x) K1, total 2m in [8,18]
  for (let m = 4; m <= 9; m++) {
    const n = 2 * m;
    { const e = cycleEdges(m); for (let i = 0; i < m; i++) e.push([i, m + i]); push('corona', 'C' + m + ' corona K1', fromEdges(n, e)); }
    { const e = []; for (let i = 0; i < m - 1; i++) e.push([i, i + 1]); for (let i = 0; i < m; i++) e.push([i, m + i]); push('corona', 'P' + m + ' corona K1', fromEdges(n, e)); }
  }
  // hypercubes Q3, Q4
  for (const d of [3, 4]) {
    const n = 1 << d; const e = [];
    for (let v = 0; v < n; v++) for (let b = 0; b < d; b++) { const u = v ^ (1 << b); if (v < u) e.push([v, u]); }
    push('hypercube', 'Q' + d, fromEdges(n, e));
  }
  // generalised Petersen GP(m,k), total 2m in [8,18]
  for (let m = 4; m <= 9; m++) {
    const n = 2 * m;
    for (let k = 1; k <= Math.floor((m - 1) / 2); k++) {
      const e = cycleEdges(m);
      for (let i = 0; i < m; i++) e.push([i, m + i]); // spokes
      for (let i = 0; i < m; i++) e.push([m + i, m + ((i + k) % m)]);
      push('gen-petersen', 'GP(' + m + ',' + k + ')', fromEdges(n, e));
    }
  }
  // complete graphs and stars (rad 1; filtered out of the n=8..18 pool, kept for completeness of generation log)
  for (let n = 8; n <= 18; n++) {
    const e = []; for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) e.push([a, b]);
    push('complete', 'K' + n, fromEdges(n, e));
    const e2 = []; for (let i = 1; i < n; i++) e2.push([0, i]);
    push('star', 'K1,' + (n - 1), fromEdges(n, e2));
  }
  return out;
}

// --------------------------------------------------------------------- main
function runExhaustive() {
  for (let n = 2; n <= 7; n++) {
    const pairs = [];
    for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) pairs.push([a, b]);
    const total = 1 << pairs.length;
    const adj = new Array(n).fill(0);
    const t0 = Date.now();
    const key = 'exh:n=' + n;
    bucket(key);
    for (let mask = 0; mask < total; mask++) {
      adj.fill(0);
      for (let i = 0; i < pairs.length; i++) if ((mask >> i) & 1) { const a = pairs[i][0], b = pairs[i][1]; adj[a] |= (1 << b); adj[b] |= (1 << a); }
      processGraph(adj, n, 'exhaustive labelled n=' + n + ' edgeMask=' + mask, key);
      if (n === 7 && mask > 0 && mask % 500000 === 0) console.log('  exhaustive n=7 edgeMask ' + fmt(mask) + '/' + fmt(total) + ' (' + ((Date.now() - T_START) / 1000).toFixed(1) + 's)');
    }
    const b = bucket(key);
    console.log('exhaustive n=' + n + ': connected=' + fmt(b.graphs) + ' centres=' + fmt(b.centers) + ' A fail=' + b.aFail + ' B fail=' + b.bFail + ' C fail=' + b.cFail + ' (' + ((Date.now() - t0) / 1000).toFixed(1) + 's)');
  }
}

function runStructuredAndRandom() {
  const seen = new Set();
  const familyAccepted = new Map(); const familyGenerated = new Map();
  let structuredGenerated = 0, structuredAccepted = 0, structuredSkippedRad = 0, duplicateLabelled = 0;

  for (const g of structuredGraphs()) {
    structuredGenerated++;
    familyGenerated.set(g.family, (familyGenerated.get(g.family) || 0) + 1);
    const info = graphInfo(g.adj, g.n);
    if (!info.connected || info.rad < 3 || info.rad > 5) { structuredSkippedRad++; continue; }
    const key = adjKey(g.adj);
    if (seen.has(key)) { duplicateLabelled++; continue; }
    seen.add(key);
    structuredAccepted++;
    familyAccepted.set(g.family, (familyAccepted.get(g.family) || 0) + 1);
    processGraph(g.adj, g.n, 'structured ' + g.family + ' ' + g.label, 'pool:n=' + g.n + ',r=' + info.rad);
  }
  console.log('structured: generated=' + structuredGenerated + ' accepted(rad 3..5)=' + structuredAccepted + ' skipped(rad/other)=' + structuredSkippedRad + ' duplicates=' + duplicateLabelled);

  // Seeded random generation with per-(n,rad) quotas.
  const rng = mulberry32(20261205);
  let randomAttempts = 0, randomAccepted = 0;
  const kindCycle = ['gnp', 'treeplus', 'treeplus', 'layered', 'ringlattice', 'leaf', 'gnp', 'treeplus', 'leaf', 'layered'];
  for (let n = 8; n <= 18; n++) {
    const quota = { 3: 26, 4: 26, 5: n >= 10 ? 18 : 0 };
    const got = { 3: 0, 4: 0, 5: 0 };
    let ki = 0;
    const maxAttempts = 12000;
    while (randomAttempts < 1000000000) {
      if (got[3] >= quota[3] && got[4] >= quota[4] && got[5] >= quota[5]) break;
      if (maxAttempts > 0 && ki >= maxAttempts) break;
      const kind = kindCycle[ki % kindCycle.length]; ki++;
      randomAttempts++;
      let adj;
      if (kind === 'leaf') adj = randomAdjWithLeaf(n, rng);
      else if (kind === 'gnp') adj = randomCoreAdj(n, rng, 'gnp', [0.12, 0.18, 0.25, 0.35, 0.5][Math.floor(rng() * 5)]);
      else if (kind === 'treeplus') adj = randomCoreAdj(n, rng, 'treeplus', [0.04, 0.1, 0.2, 0.32][Math.floor(rng() * 4)]);
      else adj = randomCoreAdj(n, rng, kind, 0);
      const info = graphInfo(adj, n);
      if (!info.connected || info.rad < 3 || info.rad > 5) continue;
      if (got[info.rad] >= quota[info.rad]) continue;
      const key = adjKey(adj);
      if (seen.has(key)) { duplicateLabelled++; continue; }
      seen.add(key);
      got[info.rad]++; randomAccepted++;
      processGraph(adj, n, 'random n=' + n + ' kind=' + kind + ' attempt#' + ki + ' rad=' + info.rad, 'pool:n=' + n + ',r=' + info.rad);
    }
    console.log('random n=' + n + ': accepted by rad 3/4/5 = ' + got[3] + '/' + got[4] + '/' + got[5] + ' (attempts for this n=' + ki + ')');
  }
  return { structuredGenerated, structuredAccepted, structuredSkippedRad, duplicateLabelled, randomAttempts, randomAccepted, familyAccepted, familyGenerated };
}

function verifyCounterexamples() {
  for (const ce of counterexamples.A) {
    const info = graphInfo(ce.adj, ce.n);
    assert(info.connected && info.ecc[ce.center] === info.rad, 'CE-A centre check');
    assert(ce.rad === info.rad && ce.K === 2 * info.rad - 1, 'CE-A K check');
    assert(!existsExact(ce.adj, ce.n, ce.center, ce.K, 'path', -1), 'CE-A re-verification failed (path found!)');
  }
  for (const ce of counterexamples.B) {
    const info = graphInfo(ce.adj, ce.n);
    assert(info.connected && info.ecc[ce.center] === info.rad, 'CE-B centre check');
    assert(!existsExact(ce.adj, ce.n, ce.center, ce.K, 'tree', -1), 'CE-B re-verification failed (tree found!)');
  }
  for (const ce of counterexamples.C) {
    const info = graphInfo(ce.adj, ce.n);
    assert(info.delta === 1 && popcnt(ce.adj[ce.leaf]) === 1, 'CE-C leaf check');
    assert(bitIdx(ce.adj[ce.leaf] & -ce.adj[ce.leaf]) === ce.support, 'CE-C support check');
    assert(!existsExact(ce.adj, ce.n, ce.support, ce.K, 'tree', ce.leaf), 'CE-C re-verification failed (tree found!)');
  }
  return true;
}

// ------------------------------------------------------------------- report
function pf(pass, fail) { return fmt(pass) + ' / ' + fmt(fail); }
function writeReport(genStats, outPath) {
  const exhTot = sumBuckets(k => k.startsWith('exh:'));
  const poolTot = sumBuckets(k => k.startsWith('pool:'));
  const secs = ((Date.now() - T_START) / 1000).toFixed(1);
  const L = [];
  L.push('# Lemma L and its induced-tree analogues — exact computational test');
  L.push('');
  L.push('Source statement (§10 of `findings/conjecture84/savant_rad4_ecc4.md`):');
  L.push('');
  L.push('> **Lemma L.** Let $G$ be connected with $\\operatorname{rad}(G)=r$ and $c$ a center. Then $G$ contains an induced path on $2r-1$ vertices containing $c$.');
  L.push('');
  L.push('Questions tested here, with $K = 2r-1$ (vertices, not edges) and centers $c$ meaning $\\operatorname{ecc}(c)=\\operatorname{rad}(G)$:');
  L.push('');
  L.push('- **(A) Path:** does every center $c$ lie on an induced path with $\\ge K$ vertices?');
  L.push('- **(B) Tree:** does every center $c$ belong to an induced tree with $\\ge K$ vertices? (B is implied by A for the same center, via the path witness.)');
  L.push('- **(C) Leaf-deleted tree:** for $\\delta(G)=1$, for every leaf $u$ with neighbour (support) $v$, does $G-u$ contain an induced tree with $\\ge K$ vertices containing $v$, where $K=2\\operatorname{rad}(G)-1$ uses the radius of the *original* $G$? Tested per leaf pair $(u,v)$ — if $v$ has several leaves, each single-leaf deletion is tested separately.');
  L.push('');
  L.push('Script: `findings/conjecture84/test_lemma_L.js` (Node.js ' + process.version + ', total runtime ' + secs + ' s). This report was generated by that script from its own counters.');
  L.push('');
  L.push('## Bottom line');
  L.push('');
  const verdict = (fail) => fail === 0 ? '**no counterexample found**' : '**' + fmt(fail) + ' counterexample centre/pair instance(s) found — see §Counterexamples**';
  L.push('| Question | Exhaustive $2\\le n\\le7$ (all labelled graphs) | Structured + random $8\\le n\\le18$, rad $\\in\\{3,4,5\\}$ |');
  L.push('|---|---|---|');
  L.push('| (A) induced path $\\ge 2r-1$ through every center | ' + pf(exhTot.aPass, exhTot.aFail) + ' pass/fail over ' + fmt(exhTot.centers) + ' centers — ' + verdict(exhTot.aFail <= poolTot.aFail && exhTot.aFail === 0 ? 0 : exhTot.aFail) + ' | ' + pf(poolTot.aPass, poolTot.aFail) + ' pass/fail over ' + fmt(poolTot.centers) + ' centers — ' + verdict(poolTot.aFail) + ' |');
  L.push('| (B) induced tree $\\ge 2r-1$ containing every center | ' + pf(exhTot.bPass, exhTot.bFail) + ' pass/fail — ' + verdict(exhTot.bFail) + ' | ' + pf(poolTot.bPass, poolTot.bFail) + ' pass/fail — ' + verdict(poolTot.bFail) + ' |');
  L.push('| (C) induced tree $\\ge 2r-1$ containing support $v$ in $G-u$ (per leaf pair) | ' + pf(exhTot.cPass, exhTot.cFail) + ' pass/fail over ' + fmt(exhTot.cPairs) + ' leaf pairs — ' + verdict(exhTot.cFail) + ' | ' + pf(poolTot.cPass, poolTot.cFail) + ' pass/fail over ' + fmt(poolTot.cPairs) + ' leaf pairs — ' + verdict(poolTot.cFail) + ' |');
  L.push('');
  L.push('These are exact verdicts on the tested finite scope (see Methods). "No counterexample found" is not a proof for all graphs.');
  L.push('');
  L.push('## 1. Exhaustive scope: all labelled graphs, $2 \\le n \\le 7$');
  L.push('');
  L.push('Every graph on the labelled vertex set $\\{0,\\dots,n-1\\}$ was enumerated ($2^{\\binom n2}$ edge subsets), so every isomorphism type is covered (with multiplicity). Disconnected graphs were skipped; every center of every connected graph was tested for (A) and (B), and every leaf pair for (C) when $\\delta(G)=1$.');
  L.push('');
  L.push('| n | labelled graphs examined | connected | centers tested | (A) pass/fail | (B) pass/fail | (C) leaf pairs pass/fail |');
  L.push('|---|---|---|---|---|---|---|');
  for (let n = 2; n <= 7; n++) {
    const b = bucket('exh:n=' + n);
    const totalGraphs = Math.pow(2, (n * (n - 1)) / 2);
    L.push('| ' + n + ' | ' + fmt(totalGraphs) + ' | ' + fmt(b.graphs) + ' | ' + fmt(b.centers) + ' | ' + pf(b.aPass, b.aFail) + ' | ' + pf(b.bPass, b.bFail) + ' | ' + pf(b.cPass, b.cFail) + ' (of ' + fmt(b.cPairs) + ') |');
  }
  L.push('| **total** | **' + fmt([2, 3, 4, 5, 6, 7].reduce((s, n) => s + Math.pow(2, (n * (n - 1)) / 2), 0)) + '** | **' + fmt(exhTot.graphs) + '** | **' + fmt(exhTot.centers) + '** | **' + pf(exhTot.aPass, exhTot.aFail) + '** | **' + pf(exhTot.bPass, exhTot.bFail) + '** | **' + pf(exhTot.cPass, exhTot.cFail) + '** |');
  L.push('');
  L.push('## 2. Structured + random scope: $8 \\le n \\le 18$, rad $\\in\\{3,4,5\\}$');
  L.push('');
  L.push('Structured families generated: ' + fmt(genStats.structuredGenerated) + ' graphs; ' + fmt(genStats.structuredAccepted) + ' accepted after filtering to connected with rad $\\in\\{3,4,5\\}$ (' + fmt(genStats.structuredSkippedRad) + ' skipped by the filter, ' + fmt(genStats.duplicateLabelled) + ' exact labelled duplicates dropped across the whole pool). Families: cycles, paths, cycles with chords, circulants $C_n(1,2), C_n(1,3), C_n(2,3)$, Möbius ladders, wheels, complete bipartite $K_{a,n-a}$ ($a=1,2,3$), grids and tori, $C_{n-1}$+pendant, $C_{n-2}$+two pendants (same/adjacent/opposite), spiders (3–6 legs, two length patterns each), balanced binary trees, caterpillars, double stars, clique–path–clique barbells, lollipops $K_a$+path, two cycles joined by a path, theta graphs, blow-ups of $C_4,C_5,C_6$ (independent and clique parts), coronas $C_m\\odot K_1$ and $P_m\\odot K_1$ ($8\\le2m\\le18$), hypercubes $Q_3,Q_4$, generalised Petersen $GP(m,k)$ ($8\\le2m\\le18$), complete graphs and stars (rad 1, filtered out).');
  L.push('');
  L.push('Accepted structured graphs by family:');
  L.push('');
  const famEntries = [...genStats.familyAccepted.entries()].sort((a, b) => a[0].localeCompare(b[0]));
  L.push(famEntries.map(([f, c]) => '- `' + f + '`: ' + fmt(c)).join('\n') || '- (none)');
  L.push('');
  L.push('Random graphs (seeded PRNG, mulberry32 seed 20261205): kinds cycled were $G(n,p)$ with $p\\in\\{0.12,0.18,0.25,0.35,0.5\\}$, random Prüfer trees plus extra edges ($p\\in\\{0.04,0.1,0.2,0.32\\}$), ring lattices (cycle + random $\u00b12,\u00b13$ chords), layered graphs (consecutive-layer edges with probability 0.55, within-layer 0.12, skip-layer 0.04, plus a connecting chain), and leaf-attached graphs (connected core on $n-1$ vertices plus one pendant leaf, guaranteeing $\\delta=1$ for question (C)). Quotas per $n$: up to 26 graphs with rad 3, 26 with rad 4, and (for $n\\ge10$) 18 with rad 5; at most 12000 attempts per $n$. Random attempts in total: ' + fmt(genStats.randomAttempts) + '; accepted: ' + fmt(genStats.randomAccepted) + '.');
  L.push('');
  L.push('| n | rad | graphs | centers | (A) pass/fail | (B) pass/fail | (C) leaf pairs pass/fail |');
  L.push('|---|---|---|---|---|---|---|');
  for (let n = 8; n <= 18; n++) {
    for (const r of [3, 4, 5]) {
      const b = bucket('pool:n=' + n + ',r=' + r);
      L.push('| ' + n + ' | ' + r + ' | ' + fmt(b.graphs) + ' | ' + fmt(b.centers) + ' | ' + pf(b.aPass, b.aFail) + ' | ' + pf(b.bPass, b.bFail) + ' | ' + pf(b.cPass, b.cFail) + ' |');
    }
  }
  L.push('| **total** | **3–5** | **' + fmt(poolTot.graphs) + '** | **' + fmt(poolTot.centers) + '** | **' + pf(poolTot.aPass, poolTot.aFail) + '** | **' + pf(poolTot.bPass, poolTot.bFail) + '** | **' + pf(poolTot.cPass, poolTot.cFail) + '** |');
  L.push('');
  L.push('## 3. Counterexamples');
  L.push('');
  const ceSection = (letter, title, blurb) => {
    L.push('### (' + letter + ') ' + title);
    L.push('');
    L.push(blurb);
    L.push('');
    const list = counterexamples[letter];
    const totFail = letter === 'A' ? exhTot.aFail + poolTot.aFail : letter === 'B' ? exhTot.bFail + poolTot.bFail : exhTot.cFail + poolTot.cFail;
    const totExhFail = letter === 'A' ? exhTot.aFail : letter === 'B' ? exhTot.bFail : exhTot.cFail;
    const totPoolFail = letter === 'A' ? poolTot.aFail : letter === 'B' ? poolTot.bFail : poolTot.cFail;
    if (totFail === 0) { L.push('**None.** Every tested instance passed (exact decision, §4).'); L.push(''); return; }
    L.push('Total failing instances: **' + fmt(totFail) + '** (' + fmt(totExhFail) + ' exhaustive $n\\le7$, ' + fmt(totPoolFail) + ' in the $8\\le n\\le18$ pool). Failure signatures over *all* failing instances (scope; $n$; rad; diam; $\\delta$; sorted degrees; sorted eccentricities; distinguished degree):');
    L.push('');
    const sigEntries = [...failureSigs[letter].entries()].sort((a, b) => b[1] - a[1] || a[0].localeCompare(b[0]));
    for (const [sig, cnt] of sigEntries) L.push('- ' + fmt(cnt) + ' x [' + (sig.startsWith('exh') ? 'exhaustive n<=7; ' : 'pool 8<=n<=18; ') + sig.replace(/^(exh|pool|other); /, '') + ']');
    L.push('');
    L.push('Stored examples below (adjacency lists; each was re-verified with exact subset enumeration after the search): first ' + list.filter(d => d.scope === 'exh').length + ' exhaustive and first ' + list.filter(d => d.scope === 'pool').length + ' pool instances, in search order.');
    L.push('');
    const formatExample = (ce, label) => {
      L.push('#### ' + label + ' (source: ' + ce.source + ')');
      L.push('');
      if (letter === 'C') {
        L.push('- $n=' + ce.n + '$, rad$(G)=' + ce.rad + '$, diam$=' + ce.diam + '$, $\\delta=' + ce.delta + '$, $K=2r-1=' + ce.K + '$; leaf $u=' + ce.leaf + '$, support $v=' + ce.support + '$; no induced tree on $\\ge K$ vertices containing $v$ exists in $G-u$. (Supplementary: rad$(G-u)=' + ce.radPrime + '$, $K\'=' + ce.Kprime + '$, alternative-interpretation pass = ' + ce.altPass + '.)');
      } else {
        L.push('- $n=' + ce.n + '$, rad$=' + ce.rad + '$, diam$=' + ce.diam + '$, $\\delta=' + ce.delta + '$, $K=2r-1=' + ce.K + '$; failing center $c=' + ce.center + '$ (ecc $=' + ce.ecc[ce.center] + '$). Eccentricities: [' + ce.ecc.join(', ') + '].');
      }
      L.push('- Adjacency:');
      L.push('');
      L.push('```text');
      L.push(adjListText(ce.adj));
      L.push('```');
      L.push('');
    };
    const exhList = list.filter(d => d.scope === 'exh');
    const poolList = list.filter(d => d.scope === 'pool');
    if (exhList.length) {
      L.push('**Exhaustive examples:**');
      L.push('');
      exhList.forEach((ce, i) => formatExample(ce, letter + '-exh-' + (i + 1)));
    }
    if (poolList.length) {
      L.push('**Pool ($8\\le n\\le18$, rad $\\in\\{3,4,5\\}$) examples:**');
      L.push('');
      poolList.forEach((ce, i) => formatExample(ce, letter + '-pool-' + (i + 1)));
    }
  };
  ceSection('A', 'Induced path through a center — counterexamples', 'A failure is a center $c$ (ecc $=\\operatorname{rad}$) with no induced path on $\\ge 2r-1$ vertices containing $c$.');
  ceSection('B', 'Induced tree containing a center — counterexamples', 'A failure is a center $c$ with no induced tree on $\\ge 2r-1$ vertices containing $c$. (Every (A)-failure was additionally tested for (B) with the tree search; a (B) pass after an (A) failure means the tree genuinely branches beyond any single induced path through $c$.)');
  ceSection('C', 'Induced tree in $G-u$ containing a support vertex — counterexamples', 'A failure is a leaf pair $(u,v)$ such that $G-u$ has no induced tree on $\\ge 2\\operatorname{rad}(G)-1$ vertices containing $v$.');
  L.push('## 4. Methods and exactness');
  L.push('');
  L.push('- **Reduction to exact size $K$.** "Induced path/tree on $\\ge K$ vertices containing $c$" is equivalent to "on exactly $K$ vertices containing $c$": prune leaves $\\ne c$ from a larger induced tree, or take a contiguous subpath of length $K$ containing $c$ from a larger induced path.');
  L.push('- **(A) search.** Backtracking extension of an induced path at either end (a new vertex must be adjacent to the chosen end and to no other vertex of the current path), memoised on (vertex-set mask, unordered endpoint pair) — the future of the search depends only on these. Exhaustion of this search is a proof of non-existence; a node cap of 60000 falls back to exact enumeration of all $(K-1)$-subsets of $V\\setminus\\{c\\}$ (at most $\\binom{17}{8}=24310$ subsets at $n=18$), testing each induced subgraph for being a path (edges $=K-1$, max degree $\\le2$, connected). Either way the verdict is exact; there were no inconclusive instances.');
  L.push('- **(B)/(C) search.** Backtracking addition of "free" vertices (exactly one neighbour in the current set), memoised on the set mask. Every induced tree containing $c$ can be ordered by in-tree distance from $c$ so each new vertex has exactly one neighbour in the earlier set, hence exhaustion proves non-existence. Node cap 60000, then the same exact subset enumeration with a tree test (edges $=K-1$ and connected). For (C) the forbidden vertex $u$ is excluded throughout.');
  L.push('- **Implication used.** An induced path is an induced tree, so an (A) pass settles (B) for that center with a path witness; the branching tree search was run exactly on the centers where (A) failed.');
  L.push('- **Self-tests (run before the main search, abort on failure).** Certain cases ($C_{2r}$ for $r=2,3,4$; $C_8$+pendant from the source note — rad 4, centre 0 passes (A), (B) and (C) for its leaf; star; $P_7$) plus ' + fmt(globalComparisons) + ' comparisons on random $n=8$ graphs of the path DFS, tree DFS and (C) DFS against independent exact subset enumeration — all matched.');
  L.push('- **Counterexample verification.** Every recorded counterexample was re-checked after the search by exact subset enumeration (and, for (A)/(B), that the vertex really is a center, resp. for (C) that $u$ really is a leaf with neighbour $v$).');
  L.push('- **Exhaustive $n=7$ cost.** All $2^{21}=2097152$ labelled graphs were iterated; connected ones and all their centers/pairs were decided exactly as above.');
  L.push('');
  L.push('## 5. Notes on question (C)');
  L.push('');
  L.push('- Primary reading (used for the headline (C) counts): $K=2\\operatorname{rad}(G)-1$ with $r$ from the original $G$, tree searched in $G-u$.');
  L.push('- Alternative reading: $K\'=2\\operatorname{rad}(G-u)-1$. Distances inside $G-u$ equal those in $G$ (a leaf is never on a shortest path between other vertices), and eccentricities can only drop when $u$ is removed as a target, so rad$(G-u)\\le$ rad$(G)$ and a primary pass implies an alternative pass by leaf-pruning. The alternative was therefore evaluated exactly on the primary failures: ' + fmt(cAltStats.tested) + ' primary failure(s) classified — ' + fmt(cAltStats.pass) + ' pass / ' + fmt(cAltStats.fail) + ' fail under the alternative reading (per-failure values are in §3 when present).');
  L.push('- If (B) holds for $v$ in $G$ via a tree not using $u$, then (C) holds for that pair; (C) failures can only occur when every large induced tree through $v$ in $G$ needs $u$ (or (B) itself fails at $v$ in $G-u$ terms).');
  L.push('');
  L.push('## 6. Relation to the source note');
  L.push('');
  L.push('Lemma L was stated in §10 of `findings/conjecture84/savant_rad4_ecc4.md` as a clean sufficient route to the rad$=4$, $\\delta=1$ subcase (an induced $P_7$ through a support-center $v$, plus its leaf, gives an induced 8-tree). The present test covers that statement for all $r$ in the tested scope, not only $r=4$: the exhaustive range includes rad 3 at $n=7$, and the $8\\le n\\le18$ pool includes rad 4 and rad 5 instances. Question (C) is the leaf-deleted analogue that would yield the "$+1$" step directly: a (C) pass gives an induced tree on $2r-1$ vertices containing $v$ in $G-u$, and re-attaching the leaf $u$ (whose only neighbour is $v$) gives an induced tree on $2r$ vertices in $G$.');
  L.push('');
  if (!outPath) { console.log('report not written (pass --write or --out <path>)'); return; }
  fs.mkdirSync(path.dirname(outPath), { recursive: true });
  fs.writeFileSync(outPath, L.join('\n') + '\n', 'utf8');
}

let globalComparisons = 0;
function main() {
  if (SELF_TEST) {
    console.log('self-tests...');
    globalComparisons = runSelfTests();
    console.log('self-tests passed (' + fmt(globalComparisons) + ' DFS-vs-subset comparisons)');
    console.log('[self-test] PASS test_lemma_L');
    return;
  }
  console.log('self-tests...');
  globalComparisons = runSelfTests();
  console.log('self-tests passed (' + fmt(globalComparisons) + ' DFS-vs-subset comparisons)');
  console.log('exhaustive n=2..7 ...');
  runExhaustive();
  console.log('structured + random n=8..18, rad 3..5 ...');
  const genStats = runStructuredAndRandom();
  console.log('verifying counterexamples with exact subsets...');
  verifyCounterexamples();
  writeReport(genStats, OUT_PATH);
  const exhTot = sumBuckets(k => k.startsWith('exh:'));
  const poolTot = sumBuckets(k => k.startsWith('pool:'));
  console.log('DONE in ' + ((Date.now() - T_START) / 1000).toFixed(1) + 's');
  console.log('exhaustive: graphs=' + fmt(exhTot.graphs) + ' centers=' + fmt(exhTot.centers) + ' A ' + exhTot.aPass + '/' + exhTot.aFail + ' B ' + exhTot.bPass + '/' + exhTot.bFail + ' C ' + exhTot.cPass + '/' + exhTot.cFail);
  console.log('pool:       graphs=' + fmt(poolTot.graphs) + ' centers=' + fmt(poolTot.centers) + ' A ' + poolTot.aPass + '/' + poolTot.aFail + ' B ' + poolTot.bPass + '/' + poolTot.bFail + ' C ' + poolTot.cPass + '/' + poolTot.cFail);
  if (OUT_PATH) console.log('report: ' + OUT_PATH);
}
main();
