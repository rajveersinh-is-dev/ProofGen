'use strict';
// Targeted SA + structured search for Conjecture 199:
// Minimize (tree(G) - kappa(G)) over connected graphs with NO Hamiltonian path.
// Exit code: 2 if at least one counterexample (gap <= 0) was found, else 0.

// ---------------------------------------------------------------- RNG / CLI
function mulberry32(seed) {
  let a = seed >>> 0;
  return function () {
    a |= 0; a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
const ARGS = process.argv.slice(2);
function argValue(name) {
  for (let i = 0; i < ARGS.length; i++) {
    if (ARGS[i] === name) return ARGS[++i];
    if (ARGS[i].startsWith(name + '=')) return ARGS[i].slice(name.length + 1);
  }
  return null;
}
if (ARGS.includes('--help')) {
  console.log('usage: node hunt_conj199_targeted.js [--seed <n>] [--n-max <n>] [--restarts <n>] [--steps <n>]');
  process.exit(0);
}
const SEED = parseInt(argValue('--seed') || '12345', 10) >>> 0;
const N_MAX = Math.max(7, parseInt(argValue('--n-max') || '13', 10) || 13);
const RESTARTS = Math.max(1, parseInt(argValue('--restarts') || '30', 10) || 30);
const STEPS = Math.max(1, parseInt(argValue('--steps') || '300', 10) || 300);
const rng = mulberry32(SEED);

function hasHamPath(n, adj) {
  const full = (1 << n) - 1;
  const dp = new Int32Array(1 << n);
  for (let i = 0; i < n; i++) dp[1 << i] = 1 << i;
  for (let mask = 1; mask <= full; mask++) {
    let ends = dp[mask];
    if (!ends) continue;
    for (let u = 0; u < n; u++) {
      if (!(ends & (1 << u))) continue;
      let nxt = adj[u] & ~mask;
      while (nxt) {
        const v = Math.clz32(nxt) ^ 31;
        dp[mask | (1 << v)] |= (1 << v);
        nxt &= ~(1 << v);
      }
    }
  }
  return dp[full] !== 0;
}

function isConnectedMask(n, adj, mask) {
  if (mask === 0) return false;
  const start = Math.clz32(mask) ^ 31;
  let vis = 1 << start;
  let q = [start];
  while (q.length) {
    const u = q.pop();
    let nb = adj[u] & mask & ~vis;
    while (nb) {
      const v = Math.clz32(nb) ^ 31;
      vis |= (1 << v);
      q.push(v);
      nb &= ~(1 << v);
    }
  }
  return vis === mask;
}

function vertexConnectivity(n, adj) {
  const full = (1 << n) - 1;
  if (!isConnectedMask(n, adj, full)) return 0;
  let minCut = n - 1;
  for (let S = 1; S < full; S++) {
    const pop = S.toString(2).split('1').length - 1;
    if (pop >= minCut) continue;
    const rem = full ^ S;
    if (rem === 0 || !isConnectedMask(n, adj, rem)) {
      minCut = pop;
    }
  }
  return minCut;
}

function largestInducedTree(n, adj) {
  let best = 1;
  for (let mask = 1; mask < (1 << n); mask++) {
    const k = mask.toString(2).split('1').length - 1;
    if (k <= best) continue;
    if (!isConnectedMask(n, adj, mask)) continue;
    let edges2 = 0;
    for (let u = 0; u < n; u++) {
      if (mask & (1 << u)) {
        const nb = adj[u] & mask;
        edges2 += nb.toString(2).split('1').length - 1;
      }
    }
    if (edges2 === 2 * (k - 1)) best = k;
  }
  return best;
}

// ---------------------------------------------------------------- search
const counterexamples = [];
let bestGap = 999;
for (let n = 7; n <= N_MAX; n++) {
  for (let restart = 0; restart < RESTARTS; restart++) {
    // Start with K_2 v (4 cliques or isolated vertices) or random sparse non-ham
    const adj = new Int32Array(n);
    // Cut set {0,1} connected to rest, rest split into 4 components
    for (let i = 0; i < 2; i++) {
      for (let j = i + 1; j < n; j++) {
        adj[i] |= (1 << j); adj[j] |= (1 << i);
      }
    }
    const comp = [];
    for (let i = 2; i < n; i++) comp.push(i % 4);
    for (let i = 2; i < n; i++) {
      for (let j = i + 1; j < n; j++) {
        if (comp[i - 2] === comp[j - 2]) {
          adj[i] |= (1 << j); adj[j] |= (1 << i);
        }
      }
    }
    let curK = vertexConnectivity(n, adj);
    let curT = largestInducedTree(n, adj);
    let curGap = curT - 2 - curK;
    if (curGap < bestGap) {
      bestGap = curGap;
      console.log(`n=${n} init gap=${curGap} (tree=${curT}, kappa=${curK})`);
    }
    for (let step = 0; step < STEPS; step++) {
      const u = Math.floor(rng() * n);
      const v = Math.floor(rng() * n);
      if (u === v) continue;
      // toggle edge (u, v)
      adj[u] ^= (1 << v); adj[v] ^= (1 << u);
      if (!isConnectedMask(n, adj, (1 << n) - 1) || hasHamPath(n, adj)) {
        adj[u] ^= (1 << v); adj[v] ^= (1 << u);
        continue;
      }
      const k = vertexConnectivity(n, adj);
      const t = largestInducedTree(n, adj);
      const gap = t - 2 - k;
      if (gap <= 0) {
        counterexamples.push({ n, tree: t, kappa: k, adj: Array.from(adj) });
        console.log(`COUNTEREXAMPLE! n=${n}, tree=${t}, kappa=${k}, gap=${gap}, adj=${Array.from(adj)}`);
        bestGap = Math.min(bestGap, gap);
        curGap = gap; curK = k; curT = t;
        continue;
      }
      if (gap <= curGap || rng() < 0.15) {
        curGap = gap; curK = k; curT = t;
        if (gap < bestGap) {
          bestGap = gap;
          console.log(`n=${n} step=${step} bestGap=${gap} (tree=${t}, kappa=${k})`);
        }
      } else {
        adj[u] ^= (1 << v); adj[v] ^= (1 << u);
      }
    }
    void curK; void curT;
  }
}
console.log('---- summary ----');
console.log(`n range: 7..${N_MAX}; restarts/run=${RESTARTS}; steps/restart=${STEPS}; seed=${SEED}`);
console.log(`counterexamples found: ${counterexamples.length}`);
for (const ce of counterexamples) console.log(`  n=${ce.n} tree=${ce.tree} kappa=${ce.kappa} adj=[${ce.adj.join(',')}]`);
console.log(`Minimum (tree - 2 - kappa) over all non-traceable graphs found = ${bestGap}`);
process.exitCode = counterexamples.length ? 2 : 0;
