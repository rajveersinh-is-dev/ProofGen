# WOWII Conjecture 84 — r>=5 open-core counterexample hunt (tinsel_r5_hunt)

- Run finished (UTC): 2026-12-05T17:50:11.772Z
- Script: `C:/Users/davea/.gemini/antigravity/brain/2c1a6e4e-49f1-41c8-bde9-bd299dc1fd4e/scratch/hunt_r5_plus.js`
- Output: `C:/Users/davea/.gemini/antigravity/brain/2c1a6e4e-49f1-41c8-bde9-bd299dc1fd4e/scratch/tinsel_r5_hunt.md`
- Command: `node C:/Users/davea/.gemini/antigravity/brain/2c1a6e4e-49f1-41c8-bde9-bd299dc1fd4e/scratch/hunt_r5_plus.js --budget-ms=120000`
- Node: v26.14.0; seed=1234567; budget-ms=120000; actual runtime-ms=111603

## Target

Conjecture: `largestInducedTreeSize(G) >= 2*rad(G)`, where `largestInducedTreeSize(G)` is the maximum number of vertices of an induced subgraph of G that is a tree. A counterexample in this hunt must lie in the open core:

- 11 <= n <= 30;
- delta(G) = 1;
- rad(G) >= 5;
- rad(G)+1 <= diam(G) <= 2*rad(G)-3;
- every leaf neighbour v satisfies ecc(v) <= 2*rad(G)-3.

For such a graph, with K = 2*rad(G), a counterexample is exactly a core graph with no induced tree on K vertices (any induced tree on >K vertices contains a connected induced subtree on exactly K vertices, by leaf pruning).

## Methods (exact where stated)

- Metrics rad/diam/ecc/delta/leaf-neighbour eccentricities: exact BFS from every vertex (mask BFS).
- Fast screen: randomized greedy growth of a connected induced tree (each added vertex has exactly one neighbour in the current set, so the induced subgraph stays a tree); 120 trials in structured/random screening, 200 for SA snapshots, 10 per SA proposal (deterministic per graph via a hash seed). A screen witness with >=K vertices is a proof of "not a counterexample" for that graph; verifyIsTree re-checks every heuristic witness.
- Exact decision: include/exclude DFS for an induced tree on >=K vertices at cap K=2*rad. State (S,X): S = current tree vertices, X = excluded vertices; candidates have exactly one neighbour in S; vertices with >=2 neighbours in S are permanently forbidden; branching on one candidate (include first, then exclude) is complete for connected induced trees containing the seed; seeds are tried in an order with all earlier seeds excluded (every tree has a unique earliest seed). Pruning: popcount of allowed vertices and of the allowed component containing S must be >=K. Node budgets: 500,000 (structured/random, 4 s wall each), 700,000 (SA snapshots, 6 s wall each), then inconclusive core graphs rechecked at 3,000,000 and 12,000,000 nodes (30 s wall each, before the hard deadline). Exceeding a budget is recorded as inconclusive, never as "none".
- Exact-DFS validation in this run: 1083 self-test cases comparing the capped DFS against brute-force enumeration of all K-subsets (explicit C_12 at K=10,11,12 plus 180 seeded random graphs on n=11..14 at K=3..8, rotating seed orders/candidate heuristics); mismatches=0. Additionally, every 211th heuristic refutation (first included) was cross-checked with the exact DFS at the same cap K: attempted=49, exact-found=49, exact-none-mismatch=0, exact-budget=0.
- Structured families: cycles C_n, paths, circulants C_n(S) for 15 jump sets S, Mobius ladders, wheels, generalized Petersen GP(p,k), grids P_a x P_b, cycle/path blowups by independent and clique clusters (C_10/C_12/C_14 and neighbours included via m=5..15), barbells (cycle/cycle, clique/clique, cycle/clique joined by paths), theta graphs, Q4/Q5 induced prefixes (binary and Gray order) and Q5 minus antipodal/independent vertex sets; plus leaves/tails/coronas attached to bases with n<=26 (path tails of length 1..4 at vertex 0 and a middle vertex, 1..4 leaves at one vertex, leaves at prefixes, corona at all/every-second/first-half vertices).
- Random phase: G(n,p) for p in {0.06,0.08,0.10,0.12,0.15,0.18,0.22,0.28,0.35,0.45} and G(n,m) with m up to ~3.2n, n uniform in 11..30, mulberry32 RNG seeded 1234567.
- SA/tabu phase: fixed-n edge flips (60%) and edge swaps (40%), tabu tenure 9 iterations (aspiration by run-best), Metropolis acceptance with temperature decaying 9 -> 0.2 over 2200 iterations per restart, restarts from a pool of near-core structured/random graphs plus perturbations of the best-so-far graph. Objective = 30x core-constraint violations (rad<5, diam outside [rad+1, 2rad-3], delta!=1, leaf-neighbour excess over 2rad-3 at weight 15) + 12 x (heuristicLB - 2rad) - 0.05 x diam; disconnected graphs score 1000. Throttled snapshots of the best (smallest) heuristic difference LB-2rad seen since the last snapshot check (at most one check per 400 proposals, plus one per restart) were sent to the 200-trial rescreen and, if that still found no tree on K vertices, to the exact capped DFS above.
- Phase deadlines within the budget: structured until 30%, random until 46%, SA until 93%, recheck until budget-4s. Phases stop early only on a verified/candidate counterexample or when their list/pool is exhausted (random/SA fill their time windows).

## Counterexamples

**None found.** No graph evaluated in this run was simultaneously (a) in the r>=5 open core and (b) exhaustively shown by the capped DFS to have no induced tree on 2*rad vertices. This is a statement about the graphs and budgets actually used below, not a proof of the conjecture.

## Phase counts

| phase | generated/attempted | processed (unique) | core records | heuristic-refuted | exact-refuted (incl. recheck/verification) | inconclusive (final) | counterexamples |
|---|---|---|---|---|---|---|---|
| structured | 48791 | 43316 | 5792 | 5792 | 0 | 0 | 0 |
| random | 7047168 | 7047168 | 1760 | 1760 | 0 | 0 | 0 |
| sa (snapshots rescreened/exact-checked) | 2524939 proposals | 57601 distinct core graphs visited; 2743 snapshot checks | 2743 | 2743 | 0 | 0 | 0 |

- Structured raw items generated: 48791; unique planned: 43316; processed before deadline: 43316; cutOffByDeadline=false.
- Random graphs attempted: 7047168.
- SA: proposals=2524939, accepted=171293, tabuRejected=18076, restarts=1187, distinct core graphs visited=57601.
- SA 10-trial screen minimum LB-2rad = -4 (n=18, rad=5, LB10=6, K=10); that graph's final record status (after 200-trial rescreen and, if needed, exact DFS) = refuted-heuristic
- All core records by final status: {"refuted-heuristic":10295} (total core records=10295).

### Structured families (raw / unique retained)

| family | raw | unique |
|---|---|---|
| barbell | 1623 | 1509 |
| base+leaves/tails | 46065 | 40750 |
| circulant | 300 | 278 |
| cycle | 20 | 20 |
| cycle-blowup-clique | 71 | 66 |
| cycle-blowup-independent | 71 | 66 |
| gen-petersen | 45 | 45 |
| grid | 25 | 25 |
| hypercube-induced | 55 | 42 |
| mobius-ladder | 10 | 9 |
| path | 20 | 20 |
| path-blowup-clique | 19 | 19 |
| path-blowup-independent | 19 | 19 |
| theta | 428 | 428 |
| wheel | 20 | 20 |

## Core records by n

| n | core records | heuristic-refuted | exact-refuted | inconclusive | counterexample |
|---|---|---|---|---|---|
| 11 | 32 | 32 | 0 | 0 | 0 |
| 12 | 70 | 70 | 0 | 0 | 0 |
| 13 | 167 | 167 | 0 | 0 | 0 |
| 14 | 301 | 301 | 0 | 0 | 0 |
| 15 | 409 | 409 | 0 | 0 | 0 |
| 16 | 542 | 542 | 0 | 0 | 0 |
| 17 | 660 | 660 | 0 | 0 | 0 |
| 18 | 946 | 946 | 0 | 0 | 0 |
| 19 | 724 | 724 | 0 | 0 | 0 |
| 20 | 729 | 729 | 0 | 0 | 0 |
| 21 | 802 | 802 | 0 | 0 | 0 |
| 22 | 655 | 655 | 0 | 0 | 0 |
| 23 | 694 | 694 | 0 | 0 | 0 |
| 24 | 740 | 740 | 0 | 0 | 0 |
| 25 | 494 | 494 | 0 | 0 | 0 |
| 26 | 585 | 585 | 0 | 0 | 0 |
| 27 | 468 | 468 | 0 | 0 | 0 |
| 28 | 426 | 426 | 0 | 0 | 0 |
| 29 | 377 | 377 | 0 | 0 | 0 |
| 30 | 474 | 474 | 0 | 0 | 0 |

## Closest core graphs (heuristic lower bound minus 2rad)

The heuristic LB is a lower bound on the largest induced tree size, so LB-2rad < 0 does NOT by itself give a counterexample; only an exhaustive capped DFS with status "none" does. The minimum below is over all core records; exact-refuted records have a verified induced tree on K vertices, i.e. exact L-2rad >= 0 for them.

Minimum heuristic LB-2rad = 0 (n=13, m=13, rad=6, LB=12, status=refuted-heuristic, label="cycle C_12 + tail1@0").

Ten smallest heuristic LB-2rad core records:

- LB-2rad=0, n=13, m=13, rad=6, diam=7, delta=1, leafNbMaxEcc=6, LB=12, status=refuted-heuristic, exactNodes=0, label="cycle C_12 + tail1@0"
- LB-2rad=0, n=13, m=13, rad=6, diam=7, delta=1, leafNbMaxEcc=6, LB=12, status=refuted-heuristic, exactNodes=0, label="cycle C_12 + tail1@6"
- LB-2rad=0, n=15, m=15, rad=7, diam=8, delta=1, leafNbMaxEcc=7, LB=14, status=refuted-heuristic, exactNodes=0, label="cycle C_14 + tail1@0"
- LB-2rad=0, n=15, m=15, rad=7, diam=8, delta=1, leafNbMaxEcc=7, LB=14, status=refuted-heuristic, exactNodes=0, label="cycle C_14 + tail1@7"
- LB-2rad=0, n=17, m=17, rad=8, diam=9, delta=1, leafNbMaxEcc=8, LB=16, status=refuted-heuristic, exactNodes=0, label="cycle C_16 + tail1@0"
- LB-2rad=0, n=17, m=17, rad=8, diam=9, delta=1, leafNbMaxEcc=8, LB=16, status=refuted-heuristic, exactNodes=0, label="cycle C_16 + tail1@8"
- LB-2rad=0, n=19, m=19, rad=9, diam=10, delta=1, leafNbMaxEcc=9, LB=18, status=refuted-heuristic, exactNodes=0, label="cycle C_18 + tail1@0"
- LB-2rad=0, n=19, m=19, rad=9, diam=10, delta=1, leafNbMaxEcc=9, LB=18, status=refuted-heuristic, exactNodes=0, label="cycle C_18 + tail1@9"
- LB-2rad=0, n=21, m=21, rad=10, diam=11, delta=1, leafNbMaxEcc=10, LB=20, status=refuted-heuristic, exactNodes=0, label="cycle C_20 + tail1@0"
- LB-2rad=0, n=21, m=21, rad=10, diam=11, delta=1, leafNbMaxEcc=10, LB=20, status=refuted-heuristic, exactNodes=0, label="cycle C_20 + tail1@10"

## Inconclusive core graphs (exact DFS budget exhausted; NOT counterexamples)

None.

## Limitations

- Structured list is finite and was processed only until its phase deadline if cutOffByDeadline=true; random sampling and SA are stochastic searches over n=11..30, not an enumeration of all graphs.
- Graphs whose exact capped DFS exhausted a node/wall budget are listed as inconclusive above; they are neither counterexamples nor refuted.
- Edge counts (m) are given for the closest core records and for every listed inconclusive/counterexample graph (adjacency + edge list); non-core generated graphs are counted, not listed.
