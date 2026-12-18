'use strict';
// Search for connected graphs with tree(G) <= alpha(G) and kappa(G) >= alpha(G) - 2
// (necessary condition for any counterexample to Conjecture 199 via Chvatal-Erdos).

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
function fisherYates(arr, rng) {
  for (let i = arr.length - 1; i > 0; i--) {
    const j = Math.floor(rng() * (i + 1));
    const t = arr[i]; arr[i] = arr[j]; arr[j] = t;
  }
  return arr;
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
  console.log('usage: node hunt_conj199_alpha.js [--seed <n>] [--trials <n>] [--k-max <n>] [--m-max <n>]');
  process.exit(0);
}
const SEED = parseInt(argValue('--seed') || '12345', 10) >>> 0;
const TRIALS = Math.max(1, parseInt(argValue('--trials') || '300', 10) || 300);
const K_MAX = Math.max(2, parseInt(argValue('--k-max') || '4', 10) || 4);
const M_MAX = Math.max(3, parseInt(argValue('--m-max') || '8', 10) || 8);
const rng = mulberry32(SEED);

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
    if (rem === 0 || !isConnectedMask(n, adj, rem)) minCut = pop;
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
      if (mask & (1 << u)) edges2 += (adj[u] & mask).toString(2).split('1').length - 1;
    }
    if (edges2 === 2 * (k - 1)) best = k;
  }
  return best;
}

function alpha(n, adj) {
  let best = 1;
  for (let mask = 1; mask < (1 << n); mask++) {
    const k = mask.toString(2).split('1').length - 1;
    if (k <= best) continue;
    let ok = true;
    for (let u = 0; u < n; u++) {
      if ((mask & (1 << u)) && (adj[u] & mask)) { ok = false; break; }
    }
    if (ok) best = k;
  }
  return best;
}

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

// Test bipartite/split-like graphs: K_m (with some edges) + independent set I_a
// where each vertex in I_a has >= k neighbors in K_m, and kappa = k, a >= k + 2.
let minGap = 999;
let alphaLeTree = 0;
for (let k = 2; k <= K_MAX; k++) {
  for (let m = k + 1; m <= M_MAX; m++) {
    const a = k + 2;
    const n = m + a;
    if (n > 13) continue;
    for (let trial = 0; trial < TRIALS; trial++) {
      const adj = new Int32Array(n);
      // Random dense graph on 0..m-1
      const pS = 0.5 + 0.5 * rng();
      for (let i = 0; i < m; i++) {
        for (let j = i + 1; j < m; j++) {
          if (rng() < pS) { adj[i] |= (1 << j); adj[j] |= (1 << i); }
        }
      }
      // Connect each x in m..n-1 to k..k+1 vertices of 0..m-1
      for (let x = m; x < n; x++) {
        const deg = k + (rng() < 0.2 ? 1 : 0);
        const perm = fisherYates(Array.from({ length: m }, (_, idx) => idx), rng);
        for (let r = 0; r < deg; r++) {
          const u = perm[r];
          adj[x] |= (1 << u); adj[u] |= (1 << x);
        }
      }
      if (!isConnectedMask(n, adj, (1 << n) - 1)) continue;
      const kap = vertexConnectivity(n, adj);
      const t = largestInducedTree(n, adj);
      const al = alpha(n, adj);
      if (t <= al) alphaLeTree++;
      if (!hasHamPath(n, adj)) {
        const gap = t - 2 - kap;
        if (gap < minGap) {
          minGap = gap;
          console.log(`k=${k} m=${m} a=${a}: kappa=${kap}, tree=${t}, alpha=${al}, gap=${gap}`);
        }
      }
    }
  }
}
console.log(`Done: alphaLeTree=${alphaLeTree}, minGap=${minGap} (seed=${SEED})`);
