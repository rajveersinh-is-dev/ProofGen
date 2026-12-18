'use strict';
// Extend the documented n=7 seed graph [118, 93, 19, 18, 47, 17, 3]
// (kappa=2, tree=4, alpha=4) to n=8..N_MAX with seeded vertex additions and
// local search, keeping tree <= 4 when possible.
// Also check whether ANY 2-connected graph with tree <= 4 has no Hamiltonian path.
// Deterministic: all randomness comes from mulberry32(--seed).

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
  console.log('usage: node hunt_conj199_tree4.js [--seed <n>] [--n-max <n>] [--trials <n>] [--steps <n>]');
  process.exit(0);
}
const SEED = parseInt(argValue('--seed') || '12345', 10) >>> 0;
const N_MAX = Math.max(8, Math.min(14, parseInt(argValue('--n-max') || '14', 10) || 14));
const TRIALS = Math.max(1, parseInt(argValue('--trials') || '20', 10) || 20);
const STEPS = Math.max(1, parseInt(argValue('--steps') || '80', 10) || 80);
const rng = mulberry32(SEED);

// Documented seed graph on n=7 (adjacency bitmasks).
const SEED_GRAPH7 = Object.freeze([118, 93, 19, 18, 47, 17, 3]);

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

// ---------------------------------------------------------------- search
let hits = 0, tested = 0;
let base = Int32Array.from(SEED_GRAPH7);
{
  const tree0 = largestInducedTree(7, base);
  const k0 = vertexConnectivity(7, base);
  console.log(`seed n=7 adj=[${Array.from(base).join(',')}] tree=${tree0} kappa=${k0}`);
}
for (let n = 8; n <= N_MAX; n++) {
  let bestForN = null, bestTreeForN = Infinity, bestKappaForN = -1;
  for (let trial = 0; trial < TRIALS; trial++) {
    // Seeded vertex addition: copy the best graph on n-1 vertices, add vertex n-1.
    const adj = new Int32Array(n);
    for (let i = 0; i < n - 1; i++) adj[i] = base[i];
    const pAdd = 0.35 + 0.55 * rng();
    for (let i = 0; i < n - 1; i++) {
      if (rng() < pAdd) { adj[n - 1] |= (1 << i); adj[i] |= (1 << (n - 1)); }
    }
    if (adj[n - 1] === 0) {
      const i = Math.floor(rng() * (n - 1));
      adj[n - 1] |= (1 << i); adj[i] |= (1 << (n - 1));
    }
    if (!isConnectedMask(n, adj, (1 << n) - 1)) continue;
    tested++;
    let tree = largestInducedTree(n, adj);
    // Local search: toggle edges, keep connected moves that do not increase tree.
    for (let step = 0; step < STEPS; step++) {
      let u = Math.floor(rng() * n), v = Math.floor(rng() * n);
      if (u === v) continue;
      if (u > v) { const t = u; u = v; v = t; }
      adj[u] ^= (1 << v); adj[v] ^= (1 << u);
      if (!isConnectedMask(n, adj, (1 << n) - 1)) {
        adj[u] ^= (1 << v); adj[v] ^= (1 << u);
        continue;
      }
      const t2 = largestInducedTree(n, adj);
      if (t2 <= tree || rng() < 0.03) tree = t2;
      else { adj[u] ^= (1 << v); adj[v] ^= (1 << u); }
      if (tree <= 4) break;
    }
    let k = -1;
    if (tree <= bestTreeForN) {
      k = vertexConnectivity(n, adj);
      if (tree < bestTreeForN || k > bestKappaForN) {
        bestTreeForN = tree; bestKappaForN = k; bestForN = Int32Array.from(adj);
      }
    }
    if (tree <= 4 && !hasHamPath(n, adj)) {
      if (k < 0) k = vertexConnectivity(n, adj);
      if (tree - 2 <= k) {
        hits++;
        console.log(`COUNTEREXAMPLE! n=${n}, kappa=${k}, tree=${tree}, adj=${Array.from(adj)}`);
      }
    }
  }
  if (bestForN) base = bestForN;
  console.log(`n=${n}: best tree=${bestTreeForN === Infinity ? 'n/a' : bestTreeForN}, kappa=${bestKappaForN}`);
}
console.log(`---- summary ----`);
console.log(`seed=${SEED}; n-max=${N_MAX}; trials=${TRIALS}; steps=${STEPS}`);
console.log(`Done: tested=${tested}, hits=${hits}`);
