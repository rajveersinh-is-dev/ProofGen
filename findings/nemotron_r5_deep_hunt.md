# WOWII Conjecture 84 — deep open-core counterexample hunt (hunt_r5_deep)

- Run finished (UTC): 2026-12-06T06:26:07.100Z
- Script: `findings/hunt_r5_deep.js`
- Output: `findings/nemotron_r5_deep_hunt.md`
- Command: `node findings/hunt_r5_deep.js --budget-ms=300000 --seed=1234567`
- Node: v26.14.0; seed=1234567; budget-ms=300000; actual runtime-ms=279008

## Target

Conjecture: `largestInducedTreeSize(G) >= 2*rad(G)`, where `largestInducedTreeSize(G)` is the maximum number of vertices of an induced subgraph of G that is a tree. A counterexample in this hunt must lie in the open core:

- connected, simple, finite;
- 12 <= n <= 34;
- delta(G) = 1;
- rad(G) in {5, 6, 7};
- diam(G) = rad(G)+1 or rad(G)+2;
- every leaf neighbour v satisfies ecc(v) <= 2*rad(G)-3 (spotlight on ecc(v) = rad(G)).

For such a graph, with K = 2*rad(G), a counterexample is exactly a core graph with no induced tree on K vertices (any induced tree on >K vertices contains a connected induced subtree on exactly K vertices, by leaf pruning).

## Methods (exact where stated)

- Metrics rad/diam/ecc/delta/leaf-neighbour eccentricities: exact BFS from every vertex (mask BFS, BigInt bitmasks safe to n=64, used to n=34).
- Fast screen: randomized greedy growth of a connected induced tree (each added vertex has exactly one neighbour in the current set, so the induced subgraph stays a tree); 120 trials in structured/random screening, 200 for SA snapshots, 10 per SA proposal (deterministic per graph via a hash seed). A screen witness with >=K vertices refutes the graph; verifyIsTree re-checks every heuristic witness.
- Exact decision: include/exclude DFS for an induced tree on >=K vertices at cap K=2*rad. State (S,X): S = current tree vertices, X = excluded vertices; candidates have exactly one neighbour in S; vertices with >=2 neighbours in S are permanently forbidden; branching on one candidate (include first, then exclude) is complete for connected induced trees containing the seed; seeds are tried in an order with all earlier seeds excluded (every tree has a unique earliest seed). Pruning: popcount of allowed vertices and of the allowed component containing S must be >=K. Node budgets: 500,000 (structured/random, 4 s wall each), 1,000,000 (SA snapshots, 8 s wall each), then inconclusive core graphs rechecked at 3,000,000 and 12,000,000 nodes (30 s wall each, before the hard deadline). Exceeding a budget is recorded as inconclusive, never as "none".
- Exact-DFS validation in this run: 903 self-test cases comparing the capped DFS against brute-force enumeration of all K-subsets (explicit C_12 at K=10,11,12 plus seeded random graphs on n=12..15 at K=4..8, rotating seed orders/candidate heuristics); mismatches=0. Additionally, every 211th heuristic refutation (first included) was cross-checked with the exact DFS at the same cap K: attempted=10, exact-found=10, exact-none-mismatch=0, exact-budget=0.
- Structured families: cycles C_n; complete bipartite K_a,b (girth 4); named cages (Petersen (3,5)-cage, Heawood (3,6)-cage, Clebsch girth-4 5-regular); random regular / expander graphs (cage-like proxy, d=2,3,4); cartesian products of cycles and of paths (grids); tensor products of cycles; clique and independent blowups of cycles and complete graphs; each with leaves (single/multiple/prefix), tails (length 1-4 at vertex 0 and a middle vertex), and corona (leaf at every vertex) attachments.
- Random phase: G(n,p) and G(n,m), n uniform in 12..34, mulberry32 RNG seeded 1234567.
- SA/tabu phase: fixed-n edge flips (60%) and edge swaps (40%), tabu tenure 9 iterations (aspiration by run-best), Metropolis acceptance, restarts from a pool of near-core structured graphs plus perturbations of best-so-far. Objective = core-constraint penalties + 12 x (heuristicLB - 2rad) - 0.05 x diam. Throttled snapshots of the best heuristic difference LB-2rad sent to the rescreen and exact capped DFS.
- Phase deadlines within the budget: structured until 30%, random until 46%, SA until 93%, recheck until budget-4s. Phases stop early only on a verified/candidate counterexample or when their list/pool is exhausted.

## Counterexamples

**None found.** No graph evaluated in this run was simultaneously (a) in the open core defined above and (b) exhaustively shown by the capped DFS to have no induced tree on 2*rad vertices. This is a statement about the graphs and budgets actually used, not a proof of the conjecture.
## Near-misses

None (no verified exact-L=K-1 core graph).

## Phase counts

| phase | generated/attempted | processed (unique) | core records | heuristic-refuted | exact-refuted | inconclusive (final) | counterexamples |
|---|---|---|---|---|---|---|---|
| structured | 12026 | 11264 | 2104 | 2104 | 0 | 0 | 0 |
| random | 3293665 | 3293665 | - | - | - | - | - |
| sa (snapshots) | 413099 proposals | 5802 distinct core visited | - | - | - | - | - |

- Structured raw items generated: 12026; unique planned: 11264; processed: 11264; cutOffByDeadline=false.
- Random graphs attempted: 3293665.
- SA: proposals=413099, accepted=224779, tabuRejected=14284, restarts=194, distinct core graphs visited=5802.

### Structured families (raw / unique retained)

| family | raw | unique |
|---|---|---|
| expander-random-regular+leaf | 3696 | 3696 |
| expander-random-regular+tail | 1236 | 906 |
| complete-bipartite+leaf | 1000 | 1000 |
| product-cartesian-path+leaf | 668 | 668 |
| expander-random-regular+leaves | 588 | 588 |
| cycle+leaf | 495 | 495 |
| product-cartesian-cycle+leaf | 489 | 489 |
| complete-bipartite+tail | 464 | 348 |
| blowup-clique-cycle+leaf | 347 | 347 |
| blowup-independent-cycle+leaf | 347 | 347 |
| product-tensor-cycle+leaf | 279 | 279 |
| product-cartesian-path+tail | 248 | 184 |
| complete-bipartite+leaves | 232 | 232 |
| expander-random-regular | 174 | 174 |
| product-cartesian-cycle+tail | 168 | 124 |
| cycle+tail | 164 | 120 |
| blowup-clique-cycle+tail | 132 | 98 |
| blowup-independent-cycle+tail | 132 | 98 |
| blowup-clique-complete+leaf | 129 | 105 |
| product-cartesian-path+leaves | 119 | 119 |
| product-tensor-cycle+tail | 112 | 84 |
| product-cartesian-cycle+leaves | 80 | 80 |
| cycle+leaves | 78 | 78 |
| blowup-clique-cycle+leaves | 64 | 64 |
| blowup-independent-cycle+leaves | 64 | 64 |
| blowup-clique-complete+tail | 64 | 36 |
| complete-bipartite | 58 | 58 |
| product-tensor-cycle+leaves | 54 | 54 |
| expander-random-regular+corona | 45 | 45 |
| complete-bipartite+corona | 33 | 33 |
| product-cartesian-path | 32 | 32 |
| blowup-clique-complete+leaves | 32 | 24 |
| cycle | 23 | 23 |
| product-cartesian-cycle | 22 | 22 |
| blowup-clique-cycle | 17 | 17 |
| blowup-independent-cycle | 17 | 17 |
| cage-clebsch+leaf | 16 | 16 |
| product-tensor-cycle | 14 | 14 |
| cage-heawood+leaf | 14 | 14 |
| product-cartesian-path+corona | 11 | 11 |
| blowup-clique-complete | 8 | 6 |
| cage-heawood+tail | 8 | 6 |
| cage-clebsch+tail | 8 | 6 |
| cycle+corona | 6 | 6 |
| blowup-clique-cycle+corona | 6 | 6 |
| blowup-independent-cycle+corona | 6 | 6 |
| product-cartesian-cycle+corona | 5 | 5 |
| product-tensor-cycle+corona | 5 | 5 |
| blowup-clique-complete+corona | 5 | 3 |
| cage-heawood+leaves | 4 | 4 |
| cage-clebsch+leaves | 4 | 4 |
| cage-heawood | 1 | 1 |
| cage-clebsch | 1 | 1 |
| cage-heawood+corona | 1 | 1 |
| cage-clebsch+corona | 1 | 1 |

## Core records by n

| n | core records |
|---|---|
| 12 | 9 |
| 13 | 57 |
| 14 | 87 |
| 15 | 91 |
| 16 | 106 |
| 17 | 63 |
| 18 | 53 |
| 19 | 63 |
| 20 | 59 |
| 21 | 128 |
| 22 | 67 |
| 23 | 36 |
| 24 | 48 |
| 25 | 139 |
| 26 | 49 |
| 27 | 53 |
| 28 | 42 |
| 29 | 128 |
| 30 | 62 |
| 31 | 339 |
| 32 | 93 |
| 33 | 247 |
| 34 | 85 |

## Core records by rad

| rad | core records |
|---|---|
| 5 | 1733 |
| 6 | 210 |
| 7 | 161 |

## Core records by diam

| diam | core records |
|---|---|
| 6 | 881 |
| 7 | 1016 |
| 8 | 183 |
| 9 | 24 |

## Leaf-neighbour eccentricity spotlight (ecc == rad)

Core graphs with at least one leaf-neighbour of ecc == rad (central leaf-neighbour): 1775 / 2104
- n=32, rad=5, diam=6, leafNbCentral=16 of 16 leaves, leafNbMaxEcc=5, status=refuted-heuristic, label="C_4 x C_4 +corona"
- n=32, rad=5, diam=6, leafNbCentral=16 of 16 leaves, leafNbMaxEcc=5, status=refuted-heuristic, label="C_8[K]x2 +corona"
- n=32, rad=5, diam=6, leafNbCentral=16 of 16 leaves, leafNbMaxEcc=5, status=refuted-heuristic, label="C_8[I]x2 +corona"
- n=26, rad=7, diam=8, leafNbCentral=13 of 13 leaves, leafNbMaxEcc=7, status=refuted-heuristic, label="C_13 +corona"
- n=26, rad=7, diam=8, leafNbCentral=13 of 13 leaves, leafNbMaxEcc=7, status=refuted-heuristic, label="randReg d=2 n=13 rep0 +corona"
- n=26, rad=7, diam=8, leafNbCentral=13 of 13 leaves, leafNbMaxEcc=7, status=refuted-heuristic, label="SA snapshot (restart 76)"
- n=24, rad=7, diam=8, leafNbCentral=12 of 12 leaves, leafNbMaxEcc=7, status=refuted-heuristic, label="C_12 +corona"
- n=24, rad=7, diam=8, leafNbCentral=12 of 12 leaves, leafNbMaxEcc=7, status=refuted-heuristic, label="randReg d=2 n=12 rep0 +corona"
- n=24, rad=7, diam=8, leafNbCentral=12 of 12 leaves, leafNbMaxEcc=7, status=refuted-heuristic, label="randReg d=2 n=12 rep2 +corona"
- n=30, rad=5, diam=6, leafNbCentral=8 of 8 leaves, leafNbMaxEcc=5, status=refuted-heuristic, label="random G(30,0.1)"
- n=34, rad=5, diam=6, leafNbCentral=8 of 8 leaves, leafNbMaxEcc=5, status=refuted-heuristic, label="random G(n,m) n=34 m~47"
- n=26, rad=5, diam=7, leafNbCentral=7 of 9 leaves, leafNbMaxEcc=6, status=refuted-heuristic, label="random G(26,0.08)"
- n=29, rad=5, diam=6, leafNbCentral=7 of 7 leaves, leafNbMaxEcc=5, status=refuted-heuristic, label="random G(n,m) n=29 m~38"
- n=31, rad=6, diam=8, leafNbCentral=7 of 8 leaves, leafNbMaxEcc=7, status=refuted-heuristic, label="random G(31,0.1)"
- n=31, rad=5, diam=6, leafNbCentral=7 of 7 leaves, leafNbMaxEcc=5, status=refuted-heuristic, label="random G(n,m) n=31 m~40"
- n=33, rad=5, diam=7, leafNbCentral=7 of 9 leaves, leafNbMaxEcc=6, status=refuted-heuristic, label="random G(33,0.08)"
- n=18, rad=6, diam=7, leafNbCentral=6 of 6 leaves, leafNbMaxEcc=6, status=refuted-heuristic, label="random G(18,0.13)"
- n=25, rad=5, diam=6, leafNbCentral=6 of 6 leaves, leafNbMaxEcc=5, status=refuted-heuristic, label="random G(n,m) n=25 m~31"
- n=28, rad=5, diam=6, leafNbCentral=6 of 6 leaves, leafNbMaxEcc=5, status=refuted-heuristic, label="random G(28,0.1)"
- n=28, rad=5, diam=7, leafNbCentral=6 of 10 leaves, leafNbMaxEcc=6, status=refuted-heuristic, label="random G(28,0.08)"
- n=30, rad=5, diam=7, leafNbCentral=6 of 9 leaves, leafNbMaxEcc=6, status=refuted-heuristic, label="random G(30,0.08)"
- n=31, rad=5, diam=7, leafNbCentral=6 of 10 leaves, leafNbMaxEcc=6, status=refuted-heuristic, label="random G(n,m) n=31 m~38"
- n=33, rad=5, diam=7, leafNbCentral=6 of 11 leaves, leafNbMaxEcc=6, status=refuted-heuristic, label="random G(33,0.08)"
- n=33, rad=5, diam=6, leafNbCentral=6 of 6 leaves, leafNbMaxEcc=5, status=refuted-heuristic, label="random G(n,m) n=33 m~48"
- n=33, rad=5, diam=7, leafNbCentral=6 of 11 leaves, leafNbMaxEcc=6, status=refuted-heuristic, label="random G(n,m) n=33 m~43"
  ... and 1750 more.

## Closest core graphs (heuristic lower bound minus 2rad)

The heuristic LB is a lower bound on the largest induced tree size, so LB-2rad < 0 does NOT by itself give a counterexample; only an exhaustive capped DFS with status "none" does.
Ten smallest heuristic LB-2rad core records:
- LB-2rad=0, n=12, m=14, rad=5, diam=6, delta=1, leafNbMaxEcc=5, leafNbCentral=1, LB=10, K=10, status=refuted-heuristic, exactNodes=0, label="SA snapshot (restart 106)"
- LB-2rad=0, n=12, m=14, rad=5, diam=6, delta=1, leafNbMaxEcc=5, leafNbCentral=1, LB=10, K=10, status=refuted-heuristic, exactNodes=0, label="SA snapshot (restart 106)"
- LB-2rad=0, n=12, m=14, rad=5, diam=6, delta=1, leafNbMaxEcc=5, leafNbCentral=1, LB=10, K=10, status=refuted-heuristic, exactNodes=0, label="SA snapshot (restart 106)"
- LB-2rad=0, n=12, m=14, rad=5, diam=6, delta=1, leafNbMaxEcc=5, leafNbCentral=1, LB=10, K=10, status=refuted-heuristic, exactNodes=0, label="SA snapshot (restart 106)"
- LB-2rad=0, n=12, m=14, rad=5, diam=6, delta=1, leafNbMaxEcc=5, leafNbCentral=1, LB=10, K=10, status=refuted-heuristic, exactNodes=0, label="SA snapshot (restart 106)"
- LB-2rad=0, n=13, m=13, rad=6, diam=7, delta=1, leafNbMaxEcc=6, leafNbCentral=1, LB=12, K=12, status=refuted-heuristic, exactNodes=0, label="C_12 +leaf@0"
- LB-2rad=0, n=13, m=13, rad=6, diam=7, delta=1, leafNbMaxEcc=6, leafNbCentral=1, LB=12, K=12, status=refuted-heuristic, exactNodes=0, label="C_12 +leaf@1"
- LB-2rad=0, n=13, m=13, rad=6, diam=7, delta=1, leafNbMaxEcc=6, leafNbCentral=1, LB=12, K=12, status=refuted-heuristic, exactNodes=0, label="C_12 +leaf@2"
- LB-2rad=0, n=13, m=13, rad=6, diam=7, delta=1, leafNbMaxEcc=6, leafNbCentral=1, LB=12, K=12, status=refuted-heuristic, exactNodes=0, label="C_12 +leaf@3"
- LB-2rad=0, n=13, m=13, rad=6, diam=7, delta=1, leafNbMaxEcc=6, leafNbCentral=1, LB=12, K=12, status=refuted-heuristic, exactNodes=0, label="C_12 +leaf@4"

## Inconclusive core graphs (exact DFS budget exhausted; NOT counterexamples)

None.

## Limitations

- Structured list is finite and was processed only until its phase deadline if cutOffByDeadline=true; random sampling and SA are stochastic searches over n=12..34, not an enumeration of all graphs.
- Graphs whose exact capped DFS exhausted a node/wall budget are listed as inconclusive above; they are neither counterexamples nor refuted.
- Edge counts (m) are given for every listed counterexample and near-miss (adjacency + edge list); non-core generated graphs are counted, not listed.
- n=33 and n=34 require BigInt bitmasks (beyond 32 bits); all bit operations use BigInt throughout.
