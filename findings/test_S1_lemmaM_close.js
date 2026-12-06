// Exhaustive check of S1Config + Generalized Lemma Seg survivors for r = 5, 6.
// P = 0..2r-2 (induced P_{2r-1}), middle m* = r-1.
// t_k adjacent ONLY to k+1 and k+2 on P.
// Q = {t_{k-1}..t_0}, induced path t_k - t_{k-1} - ... - t_0, no edges to P, t_0 = u has deg 1 (only t_1).
// Arm y_0..y_L (y_0 = s, y_L = t): y_0..y_{L-1} no edges to P; N(y_L) cap P = N.
// Constraint: d(m*, y_0) = r.
// Question: Does H = P union {t_k} union Q union {y_0..y_L} ALWAYS contain an induced 2r-tree?

function popcount(x) {
  let c = 0;
  while (x) { x &= x - 1; c++; }
  return c;
}

function hasInducedTree(adj, n, target) {
  // Exact DFS over subsets of size `target` (or <= target? No, induced tree of size target).
  // Use incremental tree-building DFS: start from each vertex v, grow induced tree!
  // Wait: growing an induced tree by adding a vertex adjacent to >=1 vertex in T?
  // Careful: any connected induced subgraph of size `target` with `target - 1` edges IS an induced tree,
  // and any induced tree can be built by repeatedly adding a leaf (a vertex with EXACTLY 1 neighbor in current T)!
  // To avoid duplicates, canonicalize or just memoize visited masks!
  const memo = new Set();
  function dfs(mask, sz, nbrAll, nbrOne) {
    if (sz === target) return true;
    if (memo.has(mask)) return false;
    memo.add(mask);
    // Candidates: vertices not in mask with exactly 1 neighbor in mask
    let cand = nbrOne & ~mask;
    while (cand) {
      const lb = cand & -cand;
      const v = Math.clz32(lb) ^ 31;
      cand ^= lb;
      const nmask = mask | lb;
      const a = adj[v];
      // new nbrOne: vertices with 0 neighbors in mask that are in a, OR vertices with 1 neighbor in mask NOT in a
      const newNbrOne = (nbrOne & ~a) | (a & ~nbrAll);
      const newNbrAll = nbrAll | a;
      if (dfs(nmask, sz + 1, newNbrAll, newNbrOne)) return true;
    }
    return false;
  }
  for (let v = 0; v < n; v++) {
    const lb = 1 << v;
    if (dfs(lb, 1, adj[v], adj[v])) return true;
  }
  return false;
}

function bfsDist(adj, n, src, dst) {
  const dist = new Int32Array(n).fill(-1);
  const q = [src];
  dist[src] = 0;
  for (let head = 0; head < q.length; head++) {
    const u = q[head];
    if (u === dst) return dist[u];
    let m = adj[u];
    while (m) {
      const lb = m & -m;
      const v = Math.clz32(lb) ^ 31;
      m ^= lb;
      if (dist[v] === -1) {
        dist[v] = dist[u] + 1;
        q.push(v);
      }
    }
  }
  return -1;
}

const survivors = {
  5: [
    { L: 1, N: [0, 1, 7, 8] },
    { L: 2, N: [1, 2, 6, 7] },
    { L: 2, N: [0, 1, 2, 6, 7, 8] },
    { L: 3, N: [0, 1, 2, 3, 5, 6, 7, 8] },
  ],
  6: [
    { L: 1, N: [0, 1, 9, 10] },
    { L: 2, N: [1, 2, 8, 9] },
    { L: 2, N: [0, 1, 2, 8, 9, 10] },
    { L: 3, N: [2, 3, 7, 8] },
    { L: 3, N: [0, 1, 2, 3, 7, 8, 9, 10] },
    { L: 4, N: [0, 1, 2, 3, 4, 6, 7, 8, 9, 10] },
  ],
};

for (const r of [5, 6]) {
  console.log(`\n=== r = ${r} (target = ${2 * r}) ===`);
  const plen = 2 * r - 1;
  const mid = r - 1;
  for (let k = 1; k <= r - 2; k++) {
    for (const surv of survivors[r]) {
      const L = surv.L;
      const N = surv.N;
      // Vertices:
      // 0..plen-1 : P
      // plen .. plen + k : t_k, t_{k-1}, ..., t_0 (t_0 is at plen + k, leaf!)
      // plen + k + 1 .. plen + k + L + 1 : y_0..y_L
      const tkIdx = plen;
      const armStart = plen + k + 1;
      const n = plen + k + 1 + L + 1;
      const baseAdj = new Int32Array(n);
      const addEdge = (a, b) => { baseAdj[a] |= (1 << b); baseAdj[b] |= (1 << a); };
      for (let i = 0; i < plen - 1; i++) addEdge(i, i + 1);
      addEdge(tkIdx, k + 1);
      addEdge(tkIdx, k + 2);
      for (let j = 0; j < k; j++) addEdge(tkIdx + j, tkIdx + j + 1);
      for (let j = 0; j < L; j++) addEdge(armStart + j, armStart + j + 1);
      for (const p of N) addEdge(armStart + L, p);

      // Possible cross edges between {t_k, t_{k-1}, ..., t_1} (k vertices, excluding t_0 = u!) and {y_0..y_L} (L+1 vertices)
      const pairs = [];
      for (let j = 0; j < k; j++) {
        for (let a = 0; a <= L; a++) {
          pairs.push([tkIdx + j, armStart + a]);
        }
      }
      const totalMasks = 1 << pairs.length;
      let valid = 0;
      let bad = 0;
      let firstBad = null;
      for (let mask = 0; mask < totalMasks; mask++) {
        const adj = baseAdj.slice();
        for (let b = 0; b < pairs.length; b++) {
          if ((mask >> b) & 1) {
            const [u, v] = pairs[b];
            adj[u] |= (1 << v);
            adj[v] |= (1 << u);
          }
        }
        // Check d(mid, y_0) === r
        if (bfsDist(adj, n, mid, armStart) !== r) continue;
        valid++;
        if (!hasInducedTree(adj, n, 2 * r)) {
          bad++;
          if (!firstBad) firstBad = mask;
        }
      }
      console.log(`  k=${k} L=${L} N={${N.join(',')}}: pairs=${pairs.length}, valid(d=${r})=${valid}, no_2r_tree=${bad}`);
    }
  }
}
