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
 * tree(G) operationalization (the task text supplied in this conversation does
 * not define tree(G)): tree(G) := m-n+1 for a connected graph, i.e. the
 * cyclomatic number / minimum number of edges whose deletion yields a tree.
 * Graphs with tree(G) >= 2*rad(G) are heavily penalized and are excluded from
 * the "core" records below.  Every reported graph includes its full adjacency
 * list plus m and m-n+1, so the run can be rechecked under any other intended
 * definition of tree(G).
 *
 * This script does not read agent1_search_report.md or problems.yaml.
 */
const fs = require('fs');
const path = require('path');

const START = Date.now();
const OUT_PATH = process.argv[2] && !process.argv[2].startsWith('--')
  ? path.resolve(process.argv[2])
  : path.join(__dirname, 'tinsel_quoted_hunt.md');

let PER_N_BUDGET = 120000;
for (const a of process.argv.slice(2)) {
  const mm = a.match(/^--budget=(\d+)$/);
  if (mm) PER_N_BUDGET = parseInt(mm[1], 10);
}
const N_MIN = 9, N_MAX = 26;
const SEED = 0x84C0FFEE;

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
      ecc: bfs.ecc, rad: Infinity, diam: -1, cyclo: m - n + comps,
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
  const cyclo = m - n + 1;
  const diamUpperSlack = (2 * rad - 2) - diam;
  const leafSlack = leafNeighbors.length ? (leafBound - LnMax) : 999;
  const core = m >= n && delta === 1 && rad >= 4 && diam >= rad + 1 &&
    diam <= 2 * rad - 2 && leafNeighbors.length > 0 && LnMax <= leafBound && cyclo < 2 * rad;
  // Satisfies every listed condition except the diam upper bound (outside the
  // quoted core) -- tracked separately, never counted as a core graph.
  const nearMissDiam = m >= n && delta === 1 && rad >= 4 && diam >= rad + 1 &&
    diam > 2 * rad - 2 && leafNeighbors.length > 0 && LnMax <= leafBound && cyclo < 2 * rad;
  const ev = {
    connected: true, components: 1, m, degrees, delta, ecc, rad, diam, cyclo,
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
  if (ev.cyclo >= 2 * ev.rad) p += (ev.cyclo - 2 * ev.rad + 1) * 14; // HEAVY tree(G) penalty
  if (ev.diamUpperSlack > 0) p += ev.diamUpperSlack * 1.15;          // shaping: tight diam
  if (ev.leafSlack > 0 && ev.leafSlack < 900) p += ev.leafSlack * 0.9; // shaping: tight leaf nbr
  p += ev.cyclo * 0.18;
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
    m: ev.m, rad: ev.rad, diam: ev.diam, delta: ev.delta, cyclo: ev.cyclo,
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
  if (ev.cyclo !== existing.cyclo) return ev.cyclo < existing.cyclo;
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
  while (totalEvals - startEvals < PER_N_BUDGET) {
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
  const cyclo = m - n + 1; // cyclomatic number for connected graphs (all reported core graphs are connected)
  const cond = {
    connected,
    nonTree: connected && m >= n,
    delta1: delta === 1,
    radGE4: rad >= 4,
    diamLower: diam >= rad + 1,
    diamUpper: diam <= 2 * rad - 2,
    leafCond: leafNeighbors.length > 0 && LnMax <= 2 * rad - 3,
    cycloLT2rad: cyclo < 2 * rad,
  };
  const core = Object.values(cond).every(Boolean);
  return {
    n, edges: cleanEdges, adj, m, degrees, ecc, rad, diam, delta, leaves, leafEntries,
    leafNeighbors, LnMax, cyclo, centers: ecc.map((e, i) => e === rad ? i : -1).filter(i => i >= 0),
    peripheral: ecc.map((e, i) => e === diam ? i : -1).filter(i => i >= 0),
    diamUpperSlack: (2 * rad - 2) - diam,
    leafSlack: leafNeighbors.length ? (2 * rad - 3) - LnMax : null,
    cond, core,
  };
}
function adjString(det) {
  return det.adj.map((nb, i) => i + ':[' + nb.join(',') + ']').join(' ');
}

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

for (let n = N_MIN; n <= N_MAX; n++) {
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

lines.push('# WOWII Conjecture 84 — quoted-core hunt (n=9..26)');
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
lines.push('`tree(G)` is not defined in the task text available here, so it is operationalized as the ' +
  '**cyclomatic number m-n+1** (minimum edges to delete to obtain a tree). Any graph with ' +
  '`tree(G) >= 2*rad(G)` (under this definition) was heavily penalized and excluded from core records. ' +
  'Every graph below is given by its full edge/adjacency list together with m and m-n+1, so a different ' +
  'intended definition of `tree(G)` can be recomputed directly from the exact graphs.');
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
  'diam outside [rad+1, 2rad-2], any leaf-neighbor ecc(v) > 2rad-3, and cyclomatic tree(G) >= 2rad; ' +
  'small shaping terms then reward tight diam (=2rad-2) and tight leaf-neighbor ecc (=2rad-3).');
lines.push('- Search budget: ' + PER_N_BUDGET + ' evaluations per n (n=9..26), deterministic RNG seed ' +
  '0x' + SEED.toString(16) + '.');
lines.push('- Every "core" claim below was rechecked with an independent plain-BFS verifier ' +
  '(`exactVerify`) on the printed adjacency list.');
lines.push('');
lines.push('## Headline result');
lines.push('');
if (foundN.length) {
  lines.push('- **Quoted-core graphs found for ' + foundN.length + ' of 18 values of n**: n = ' + foundN.join(', ') + '.');
} else {
  lines.push('- **No quoted-core graph found** for any n in 9..26 (see closest graphs below).');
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
lines.push('| n | found in core | rad | diam | 2rad-2 | diam slack | max leaf-nbr ecc | 2rad-3 | leaf slack | slack sum | delta | m | tree(G)=m-n+1 | source |');
lines.push('|---|---|---|---|---|---|---|---|---|---|---|---|---|---|');
for (let n = N_MIN; n <= N_MAX; n++) {
  const det = verifiedByN.get(n);
  const rec = bestCoreByN.get(n);
  if (det && rec) {
    lines.push('| ' + n + ' | yes | ' + det.rad + ' | ' + det.diam + ' | ' + (2 * det.rad - 2) + ' | ' + det.diamUpperSlack +
      ' | ' + det.LnMax + ' | ' + (2 * det.rad - 3) + ' | ' + det.leafSlack + ' | ' + (det.diamUpperSlack + det.leafSlack) +
      ' | ' + det.delta + ' | ' + det.m + ' | ' + det.cyclo + ' | ' + rec.source + ' |');
  } else {
    const bs = bestScoreByN.get(n);
    lines.push('| ' + n + ' | **no** | ' + (bs ? bs.rad : '?') + ' | ' + (bs ? bs.diam : '?') + ' | | | ' +
      (bs ? bs.LnMax : '?') + ' | | | | ' + (bs ? bs.delta : '?') + ' | ' + (bs ? bs.m : '?') + ' | ' + (bs ? bs.cyclo : '?') +
      ' | closest only: ' + (bs ? bs.source : '?') + ' |');
  }
}
lines.push('');
lines.push('Ranking within a given n: minimize slack sum, then minimize leaf slack, then maximize rad, ' +
  'maximize diam, minimize cyclomatic number, minimize m, then lexicographic edge list.');
lines.push('');

function pushGraphSection(heading, rec, det, label) {
  lines.push(heading);
  lines.push('');
  lines.push('- ' + label + ': n=' + det.n + ', m=' + det.m + ', tree(G)=m-n+1=' + det.cyclo + ', delta=' + det.delta +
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
    ', leaf-neighbor bound: ' + det.cond.leafCond + ', tree(G)<2rad: ' + det.cond.cycloLT2rad + ').');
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
    'rad>=4, diam>=rad+1, every leaf-neighbor ecc <= 2rad-3 and cyclomatic tree(G) < 2rad, but with ' +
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
lines.push('node hunt_quoted_core.js   # writes tinsel_quoted_hunt.md next to the script');
lines.push('```');
lines.push('');
lines.push('Deterministic seed 0x' + SEED.toString(16) + '; per-n budget ' + PER_N_BUDGET + ' evaluations; ' +
  'total evaluations ' + totalEvals + '; runtime ' + runtimeSec + ' s.');
lines.push('');

fs.writeFileSync(OUT_PATH, lines.join('\n'), 'utf8');
console.log('[hunt] wrote ' + OUT_PATH);
console.log('[hunt] totalEvals=' + totalEvals + ' structured=' + structuredEvals +
  ' coreN=[' + foundN.join(',') + '] slack0N=[' + slack0N.join(',') + '] elapsed=' + runtimeSec + 's');
