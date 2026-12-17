# WOWII Conjecture 84 — quoted-core hunt (n=9..26)

> [!WARNING]
> **AUDIT NOTE (superseded / definition mismatch):** All 18 reported "quoted-core" graphs are unicyclic artifacts: `tree(G)` was operationalized here as the cyclomatic number `m − n + 1`, which equals `1` for every graph reported. For each of these graphs the true invariant (largest induced tree) satisfies `tree(G) ≥ 2·rad(G)` (the `n = 9` graph is tight with `tree(G) = 8 = 2·rad(G)`, and the rest satisfy `tree(G) > 2·rad(G)`), so none is a counterexample to Conjecture 84. The `tree(G)=m−n+1` column must not be read as `largestInducedTreeSize`. The historical log is preserved unchanged below.

Fast Node.js tabu-search + simulated-annealing + structured-construction hunt over **exactly the quoted open core** below. Script: `hunt_quoted_core.js`. This run did **not** read `agent1_search_report.md` or `problems.yaml`.

## Quoted core searched (all conditions required simultaneously)

- G connected and **non-tree** (here: connected with m >= n, i.e. at least one cycle);
- **delta(G) = 1**;
- **rad(G) >= 4**;
- **rad(G)+1 <= diam(G) <= 2*rad(G)-2**;
- **every leaf neighbor v has ecc(v) <= 2*rad(G)-3**
  (leaf neighbor = unique neighbor of a degree-1 vertex).

`tree(G)` is not defined in the task text available here, so it is operationalized as the **cyclomatic number m-n+1** (minimum edges to delete to obtain a tree). Any graph with `tree(G) >= 2*rad(G)` (under this definition) was heavily penalized and excluded from core records. Every graph below is given by its full edge/adjacency list together with m and m-n+1, so a different intended definition of `tree(G)` can be recomputed directly from the exact graphs.

## Search method

- **Structured constructions** (all evaluated exactly): cycle+1/2/3/4 arms (including the equispaced 3-arm family on C6/C9/...), periodic-arm suns, cycle+chord+arms, theta+arms, figure-eight+arms, barbell+arms, path+chord+branch, circulant+arms.
- **Tabu search**: 14 sampled neighbors/iteration, toggle/swap/leaf-reattachment moves, tabu tenure 10-23 iterations, aspiration by improvement.
- **Simulated annealing**: geometric temperature 3.0 -> 0.06 over each run, same moves.
- Restarts per n from the best core graph, best-scoring graph, perturbed copies, and fresh random connected sparse graphs.
- **Score** heavily penalizes disconnectedness, being a tree, delta != 1, rad < 4, diam outside [rad+1, 2rad-2], any leaf-neighbor ecc(v) > 2rad-3, and cyclomatic tree(G) >= 2rad; small shaping terms then reward tight diam (=2rad-2) and tight leaf-neighbor ecc (=2rad-3).
- Search budget: 120000 evaluations per n (n=9..26), deterministic RNG seed 0x84c0ffee.
- Every "core" claim below was rechecked with an independent plain-BFS verifier (`exactVerify`) on the printed adjacency list.

## Headline result

- **Quoted-core graphs found for 18 of 18 values of n**: n = 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26.
- Perfectly tight graphs (slack sum = (2rad-2-diam) + (2rad-3-LnMax) = 0, i.e. diam = 2rad-2 **and** max leaf-neighbor ecc = 2rad-3 simultaneously) found for n = 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26.
- Total evaluations: 2209909 (34886 structured). Runtime: 4.89 s.
- Evaluations that landed in the core (with duplicates): n=9:13282, n=10:19266, n=11:16571, n=12:19594, n=13:24939, n=14:30692, n=15:36284, n=16:43087, n=17:48683, n=18:49858, n=19:50725, n=20:49749, n=21:50146, n=22:49606, n=23:47714, n=24:48104, n=25:47316, n=26:48013.
- Distinct core graphs seen per n: n=9:2360, n=10:11429, n=11:14845, n=12:18524, n=13:24018, n=14:29799, n=15:35445, n=16:42180, n=17:47750, n=18:49092, n=19:49991, n=20:49054, n=21:49533, n=22:49064, n=23:47170, n=24:47621, n=25:46866, n=26:47585.

A graph in the quoted core satisfies the diam upper bound by definition, so these are tight core examples, not counterexamples to that bound. Separately tracked "near-miss" graphs (all other listed conditions hold but diam = 2rad-1 or more, hence outside the quoted core) are reported at the end if any were encountered.

## Tightest core graph per n (exactly verified)

| n | found in core | rad | diam | 2rad-2 | diam slack | max leaf-nbr ecc | 2rad-3 | leaf slack | slack sum | delta | m | tree(G)=m-n+1 | source |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 9 | yes | 4 | 5 | 6 | 1 | 4 | 5 | 1 | 2 | 1 | 9 | 1 | search:tabu |
| 10 | yes | 4 | 6 | 6 | 0 | 5 | 5 | 0 | 0 | 1 | 10 | 1 | search:tabu |
| 11 | yes | 4 | 6 | 6 | 0 | 5 | 5 | 0 | 0 | 1 | 11 | 1 | search:tabu |
| 12 | yes | 4 | 6 | 6 | 0 | 5 | 5 | 0 | 0 | 1 | 12 | 1 | search:tabu |
| 13 | yes | 5 | 8 | 8 | 0 | 7 | 7 | 0 | 0 | 1 | 13 | 1 | search:tabu |
| 14 | yes | 5 | 8 | 8 | 0 | 7 | 7 | 0 | 0 | 1 | 14 | 1 | search:tabu |
| 15 | yes | 5 | 8 | 8 | 0 | 7 | 7 | 0 | 0 | 1 | 15 | 1 | search:tabu |
| 16 | yes | 6 | 10 | 10 | 0 | 9 | 9 | 0 | 0 | 1 | 16 | 1 | structured:cycle+2arms |
| 17 | yes | 6 | 10 | 10 | 0 | 9 | 9 | 0 | 0 | 1 | 17 | 1 | structured:cycle+2arms |
| 18 | yes | 6 | 10 | 10 | 0 | 9 | 9 | 0 | 0 | 1 | 18 | 1 | search:tabu |
| 19 | yes | 7 | 12 | 12 | 0 | 11 | 11 | 0 | 0 | 1 | 19 | 1 | search:sa |
| 20 | yes | 7 | 12 | 12 | 0 | 11 | 11 | 0 | 0 | 1 | 20 | 1 | search:sa |
| 21 | yes | 7 | 12 | 12 | 0 | 11 | 11 | 0 | 0 | 1 | 21 | 1 | search:tabu |
| 22 | yes | 8 | 14 | 14 | 0 | 13 | 13 | 0 | 0 | 1 | 22 | 1 | structured:cycle+2arms |
| 23 | yes | 8 | 14 | 14 | 0 | 13 | 13 | 0 | 0 | 1 | 23 | 1 | search:tabu |
| 24 | yes | 8 | 14 | 14 | 0 | 13 | 13 | 0 | 0 | 1 | 24 | 1 | search:tabu |
| 25 | yes | 9 | 16 | 16 | 0 | 15 | 15 | 0 | 0 | 1 | 25 | 1 | search:tabu |
| 26 | yes | 9 | 16 | 16 | 0 | 15 | 15 | 0 | 0 | 1 | 26 | 1 | search:tabu |

Ranking within a given n: minimize slack sum, then minimize leaf slack, then maximize rad, maximize diam, minimize cyclomatic number, minimize m, then lexicographic edge list.

## Exact graphs (tightest per n)

### n=9 — tightest quoted-core graph

- tightest in core: n=9, m=9, tree(G)=m-n+1=1, delta=1, rad=4, diam=5, centers=0,1,2,4,6,7,8, peripheral vertices=3,5.
- Eccentricities (vertex order 0..8): [4, 4, 4, 5, 4, 5, 4, 4, 4]
- Leaves (leaf -> neighbor, ecc(neighbor)): 3->0(ecc 4). Max leaf-neighbor ecc = 4 (bound 2rad-3 = 5).
- Edge list: `[0,1],[0,2],[0,3],[1,6],[2,7],[4,5],[4,6],[5,8],[7,8]`
- Adjacency: `0:[1,2,3] 1:[0,6] 2:[0,7] 3:[0] 4:[5,6] 5:[4,8] 6:[1,4] 7:[2,8] 8:[5,7]`
- Source: search:tabu. Independently BFS-verified core: **true** (connected=true, non-tree=true, delta=1: true, rad>=4: true, diam lower: true, diam upper: true, leaf-neighbor bound: true, tree(G)<2rad: true).

### n=10 — tightest quoted-core graph

- tightest in core: n=10, m=10, tree(G)=m-n+1=1, delta=1, rad=4, diam=6, centers=0,1,3,5,7, peripheral vertices=4,6.
- Eccentricities (vertex order 0..9): [4, 4, 5, 4, 6, 4, 6, 4, 5, 5]
- Leaves (leaf -> neighbor, ecc(neighbor)): 6->2(ecc 5). Max leaf-neighbor ecc = 5 (bound 2rad-3 = 5).
- Edge list: `[0,1],[0,2],[0,3],[1,5],[2,6],[3,7],[4,8],[4,9],[5,9],[7,8]`
- Adjacency: `0:[1,2,3] 1:[0,5] 2:[0,6] 3:[0,7] 4:[8,9] 5:[1,9] 6:[2] 7:[3,8] 8:[4,7] 9:[4,5]`
- Source: search:tabu. Independently BFS-verified core: **true** (connected=true, non-tree=true, delta=1: true, rad>=4: true, diam lower: true, diam upper: true, leaf-neighbor bound: true, tree(G)<2rad: true).

### n=11 — tightest quoted-core graph

- tightest in core: n=11, m=11, tree(G)=m-n+1=1, delta=1, rad=4, diam=6, centers=0,1,3,5,10, peripheral vertices=7,9.
- Eccentricities (vertex order 0..10): [4, 4, 5, 4, 5, 4, 5, 6, 5, 6, 4]
- Leaves (leaf -> neighbor, ecc(neighbor)): 4->1(ecc 4), 9->2(ecc 5). Max leaf-neighbor ecc = 5 (bound 2rad-3 = 5).
- Edge list: `[0,1],[0,10],[1,2],[1,3],[1,4],[2,9],[3,5],[5,6],[6,7],[7,8],[8,10]`
- Adjacency: `0:[1,10] 1:[0,2,3,4] 2:[1,9] 3:[1,5] 4:[1] 5:[3,6] 6:[5,7] 7:[6,8] 8:[7,10] 9:[2] 10:[0,8]`
- Source: search:tabu. Independently BFS-verified core: **true** (connected=true, non-tree=true, delta=1: true, rad>=4: true, diam lower: true, diam upper: true, leaf-neighbor bound: true, tree(G)<2rad: true).

### n=12 — tightest quoted-core graph

- tightest in core: n=12, m=12, tree(G)=m-n+1=1, delta=1, rad=4, diam=6, centers=1,3,5,11, peripheral vertices=8,10.
- Eccentricities (vertex order 0..11): [5, 4, 5, 4, 5, 4, 5, 5, 6, 5, 6, 4]
- Leaves (leaf -> neighbor, ecc(neighbor)): 2->11(ecc 4), 7->1(ecc 4), 8->6(ecc 5), 10->0(ecc 5). Max leaf-neighbor ecc = 5 (bound 2rad-3 = 5).
- Edge list: `[0,1],[0,10],[0,11],[1,3],[1,7],[2,11],[3,4],[4,6],[5,9],[5,11],[6,8],[6,9]`
- Adjacency: `0:[1,10,11] 1:[0,3,7] 2:[11] 3:[1,4] 4:[3,6] 5:[9,11] 6:[4,8,9] 7:[1] 8:[6] 9:[5,6] 10:[0] 11:[0,2,5]`
- Source: search:tabu. Independently BFS-verified core: **true** (connected=true, non-tree=true, delta=1: true, rad>=4: true, diam lower: true, diam upper: true, leaf-neighbor bound: true, tree(G)<2rad: true).

### n=13 — tightest quoted-core graph

- tightest in core: n=13, m=13, tree(G)=m-n+1=1, delta=1, rad=5, diam=8, centers=0,1,2,3,10, peripheral vertices=6,7.
- Eccentricities (vertex order 0..12): [5, 5, 5, 5, 6, 7, 8, 8, 7, 6, 5, 6, 7]
- Leaves (leaf -> neighbor, ecc(neighbor)): 7->8(ecc 7). Max leaf-neighbor ecc = 7 (bound 2rad-3 = 7).
- Edge list: `[0,1],[0,10],[1,2],[1,9],[2,3],[3,4],[4,5],[5,6],[6,12],[7,8],[8,9],[10,11],[11,12]`
- Adjacency: `0:[1,10] 1:[0,2,9] 2:[1,3] 3:[2,4] 4:[3,5] 5:[4,6] 6:[5,12] 7:[8] 8:[7,9] 9:[1,8] 10:[0,11] 11:[10,12] 12:[6,11]`
- Source: search:tabu. Independently BFS-verified core: **true** (connected=true, non-tree=true, delta=1: true, rad>=4: true, diam lower: true, diam upper: true, leaf-neighbor bound: true, tree(G)<2rad: true).

### n=14 — tightest quoted-core graph

- tightest in core: n=14, m=14, tree(G)=m-n+1=1, delta=1, rad=5, diam=8, centers=2,3,4,9,13, peripheral vertices=7,11.
- Eccentricities (vertex order 0..13): [7, 6, 5, 5, 5, 6, 6, 8, 7, 5, 6, 8, 7, 5]
- Leaves (leaf -> neighbor, ecc(neighbor)): 7->8(ecc 7), 11->0(ecc 7), 12->1(ecc 6). Max leaf-neighbor ecc = 7 (bound 2rad-3 = 7).
- Edge list: `[0,1],[0,10],[0,11],[1,2],[1,12],[2,3],[3,4],[4,5],[5,6],[5,8],[6,13],[7,8],[9,10],[9,13]`
- Adjacency: `0:[1,10,11] 1:[0,2,12] 2:[1,3] 3:[2,4] 4:[3,5] 5:[4,6,8] 6:[5,13] 7:[8] 8:[5,7] 9:[10,13] 10:[0,9] 11:[0] 12:[1] 13:[6,9]`
- Source: search:tabu. Independently BFS-verified core: **true** (connected=true, non-tree=true, delta=1: true, rad>=4: true, diam lower: true, diam upper: true, leaf-neighbor bound: true, tree(G)<2rad: true).

### n=15 — tightest quoted-core graph

- tightest in core: n=15, m=15, tree(G)=m-n+1=1, delta=1, rad=5, diam=8, centers=3,4,8,9, peripheral vertices=11,12,13.
- Eccentricities (vertex order 0..14): [7, 7, 6, 5, 5, 6, 6, 7, 5, 5, 6, 8, 8, 8, 6]
- Leaves (leaf -> neighbor, ecc(neighbor)): 11->0(ecc 7), 12->1(ecc 7), 13->7(ecc 7). Max leaf-neighbor ecc = 7 (bound 2rad-3 = 7).
- Edge list: `[0,1],[0,10],[0,11],[1,2],[1,12],[2,3],[3,4],[4,5],[5,6],[6,7],[6,14],[7,13],[8,9],[8,14],[9,10]`
- Adjacency: `0:[1,10,11] 1:[0,2,12] 2:[1,3] 3:[2,4] 4:[3,5] 5:[4,6] 6:[5,7,14] 7:[6,13] 8:[9,14] 9:[8,10] 10:[0,9] 11:[0] 12:[1] 13:[7] 14:[6,8]`
- Source: search:tabu. Independently BFS-verified core: **true** (connected=true, non-tree=true, delta=1: true, rad>=4: true, diam lower: true, diam upper: true, leaf-neighbor bound: true, tree(G)<2rad: true).

### n=16 — tightest quoted-core graph

- tightest in core: n=16, m=16, tree(G)=m-n+1=1, delta=1, rad=6, diam=10, centers=3,4,5,7,8,9, peripheral vertices=12,15.
- Eccentricities (vertex order 0..15): [9, 8, 7, 6, 6, 6, 7, 6, 6, 6, 7, 8, 10, 8, 9, 10]
- Leaves (leaf -> neighbor, ecc(neighbor)): 12->0(ecc 9), 15->14(ecc 9). Max leaf-neighbor ecc = 9 (bound 2rad-3 = 9).
- Edge list: `[0,1],[0,11],[0,12],[1,2],[2,3],[3,4],[4,5],[5,6],[6,7],[6,13],[7,8],[8,9],[9,10],[10,11],[13,14],[14,15]`
- Adjacency: `0:[1,11,12] 1:[0,2] 2:[1,3] 3:[2,4] 4:[3,5] 5:[4,6] 6:[5,7,13] 7:[6,8] 8:[7,9] 9:[8,10] 10:[9,11] 11:[0,10] 12:[0] 13:[6,14] 14:[13,15] 15:[14]`
- Source: structured:cycle+2arms. Independently BFS-verified core: **true** (connected=true, non-tree=true, delta=1: true, rad>=4: true, diam lower: true, diam upper: true, leaf-neighbor bound: true, tree(G)<2rad: true).

### n=17 — tightest quoted-core graph

- tightest in core: n=17, m=17, tree(G)=m-n+1=1, delta=1, rad=6, diam=10, centers=0,1,2,3,11, peripheral vertices=7,16.
- Eccentricities (vertex order 0..16): [6, 6, 6, 6, 7, 8, 9, 10, 9, 8, 7, 6, 7, 7, 8, 9, 10]
- Leaves (leaf -> neighbor, ecc(neighbor)): 12->0(ecc 6), 16->15(ecc 9). Max leaf-neighbor ecc = 9 (bound 2rad-3 = 9).
- Edge list: `[0,1],[0,11],[0,12],[1,2],[1,13],[2,3],[3,4],[4,5],[5,6],[6,7],[7,8],[8,9],[9,10],[10,11],[13,14],[14,15],[15,16]`
- Adjacency: `0:[1,11,12] 1:[0,2,13] 2:[1,3] 3:[2,4] 4:[3,5] 5:[4,6] 6:[5,7] 7:[6,8] 8:[7,9] 9:[8,10] 10:[9,11] 11:[0,10] 12:[0] 13:[1,14] 14:[13,15] 15:[14,16] 16:[15]`
- Source: structured:cycle+2arms. Independently BFS-verified core: **true** (connected=true, non-tree=true, delta=1: true, rad>=4: true, diam lower: true, diam upper: true, leaf-neighbor bound: true, tree(G)<2rad: true).

### n=18 — tightest quoted-core graph

- tightest in core: n=18, m=18, tree(G)=m-n+1=1, delta=1, rad=6, diam=10, centers=5,6,7,8,9, peripheral vertices=2,13.
- Eccentricities (vertex order 0..17): [8, 9, 10, 8, 7, 6, 6, 6, 6, 6, 7, 9, 9, 10, 7, 8, 9, 7]
- Leaves (leaf -> neighbor, ecc(neighbor)): 2->16(ecc 9), 11->0(ecc 8), 13->12(ecc 9), 17->6(ecc 6). Max leaf-neighbor ecc = 9 (bound 2rad-3 = 9).
- Edge list: `[0,1],[0,10],[0,11],[1,12],[2,16],[3,4],[3,12],[4,5],[5,6],[6,7],[6,17],[7,8],[7,14],[8,9],[9,10],[12,13],[14,15],[15,16]`
- Adjacency: `0:[1,10,11] 1:[0,12] 2:[16] 3:[4,12] 4:[3,5] 5:[4,6] 6:[5,7,17] 7:[6,8,14] 8:[7,9] 9:[8,10] 10:[0,9] 11:[0] 12:[1,3,13] 13:[12] 14:[7,15] 15:[14,16] 16:[2,15] 17:[6]`
- Source: search:tabu. Independently BFS-verified core: **true** (connected=true, non-tree=true, delta=1: true, rad>=4: true, diam lower: true, diam upper: true, leaf-neighbor bound: true, tree(G)<2rad: true).

### n=19 — tightest quoted-core graph

- tightest in core: n=19, m=19, tree(G)=m-n+1=1, delta=1, rad=7, diam=12, centers=3,4,5,9,10,11, peripheral vertices=17,18.
- Eccentricities (vertex order 0..18): [10, 9, 8, 7, 7, 7, 8, 9, 8, 7, 7, 7, 8, 9, 11, 10, 11, 12, 12]
- Leaves (leaf -> neighbor, ecc(neighbor)): 17->16(ecc 11), 18->14(ecc 11). Max leaf-neighbor ecc = 11 (bound 2rad-3 = 11).
- Edge list: `[0,1],[0,13],[0,14],[1,2],[2,3],[3,4],[4,5],[5,6],[6,7],[7,8],[7,15],[8,9],[9,10],[10,11],[11,12],[12,13],[14,18],[15,16],[16,17]`
- Adjacency: `0:[1,13,14] 1:[0,2] 2:[1,3] 3:[2,4] 4:[3,5] 5:[4,6] 6:[5,7] 7:[6,8,15] 8:[7,9] 9:[8,10] 10:[9,11] 11:[10,12] 12:[11,13] 13:[0,12] 14:[0,18] 15:[7,16] 16:[15,17] 17:[16] 18:[14]`
- Source: search:sa. Independently BFS-verified core: **true** (connected=true, non-tree=true, delta=1: true, rad>=4: true, diam lower: true, diam upper: true, leaf-neighbor bound: true, tree(G)<2rad: true).

### n=20 — tightest quoted-core graph

- tightest in core: n=20, m=20, tree(G)=m-n+1=1, delta=1, rad=7, diam=12, centers=0,1,2,12,13, peripheral vertices=7,18.
- Eccentricities (vertex order 0..19): [7, 7, 7, 8, 9, 10, 11, 12, 11, 10, 9, 8, 7, 7, 8, 9, 10, 11, 12, 8]
- Leaves (leaf -> neighbor, ecc(neighbor)): 18->17(ecc 11), 19->1(ecc 7). Max leaf-neighbor ecc = 11 (bound 2rad-3 = 11).
- Edge list: `[0,1],[0,13],[0,14],[1,2],[1,19],[2,3],[3,4],[4,5],[5,6],[6,7],[7,8],[8,9],[9,10],[10,11],[11,12],[12,13],[14,15],[15,16],[16,17],[17,18]`
- Adjacency: `0:[1,13,14] 1:[0,2,19] 2:[1,3] 3:[2,4] 4:[3,5] 5:[4,6] 6:[5,7] 7:[6,8] 8:[7,9] 9:[8,10] 10:[9,11] 11:[10,12] 12:[11,13] 13:[0,12] 14:[0,15] 15:[14,16] 16:[15,17] 17:[16,18] 18:[17] 19:[1]`
- Source: search:sa. Independently BFS-verified core: **true** (connected=true, non-tree=true, delta=1: true, rad>=4: true, diam lower: true, diam upper: true, leaf-neighbor bound: true, tree(G)<2rad: true).

### n=21 — tightest quoted-core graph

- tightest in core: n=21, m=21, tree(G)=m-n+1=1, delta=1, rad=7, diam=12, centers=5,6,7,8,9, peripheral vertices=15,20.
- Eccentricities (vertex order 0..20): [9, 10, 10, 9, 8, 7, 7, 7, 7, 7, 8, 10, 11, 11, 11, 12, 8, 9, 10, 11, 12]
- Leaves (leaf -> neighbor, ecc(neighbor)): 12->11(ecc 10), 13->1(ecc 10), 15->14(ecc 11), 20->19(ecc 11). Max leaf-neighbor ecc = 11 (bound 2rad-3 = 11).
- Edge list: `[0,1],[0,10],[0,11],[1,2],[1,13],[2,3],[2,14],[3,4],[4,5],[5,6],[6,7],[7,8],[7,16],[8,9],[9,10],[11,12],[14,15],[16,17],[17,18],[18,19],[19,20]`
- Adjacency: `0:[1,10,11] 1:[0,2,13] 2:[1,3,14] 3:[2,4] 4:[3,5] 5:[4,6] 6:[5,7] 7:[6,8,16] 8:[7,9] 9:[8,10] 10:[0,9] 11:[0,12] 12:[11] 13:[1] 14:[2,15] 15:[14] 16:[7,17] 17:[16,18] 18:[17,19] 19:[18,20] 20:[19]`
- Source: search:tabu. Independently BFS-verified core: **true** (connected=true, non-tree=true, delta=1: true, rad>=4: true, diam lower: true, diam upper: true, leaf-neighbor bound: true, tree(G)<2rad: true).

### n=22 — tightest quoted-core graph

- tightest in core: n=22, m=22, tree(G)=m-n+1=1, delta=1, rad=8, diam=14, centers=4,5,6,10,11,12, peripheral vertices=17,21.
- Eccentricities (vertex order 0..21): [12, 11, 10, 9, 8, 8, 8, 9, 10, 9, 8, 8, 8, 9, 10, 11, 13, 14, 11, 12, 13, 14]
- Leaves (leaf -> neighbor, ecc(neighbor)): 17->16(ecc 13), 21->20(ecc 13). Max leaf-neighbor ecc = 13 (bound 2rad-3 = 13).
- Edge list: `[0,1],[0,15],[0,16],[1,2],[2,3],[3,4],[4,5],[5,6],[6,7],[7,8],[8,9],[8,18],[9,10],[10,11],[11,12],[12,13],[13,14],[14,15],[16,17],[18,19],[19,20],[20,21]`
- Adjacency: `0:[1,15,16] 1:[0,2] 2:[1,3] 3:[2,4] 4:[3,5] 5:[4,6] 6:[5,7] 7:[6,8] 8:[7,9,18] 9:[8,10] 10:[9,11] 11:[10,12] 12:[11,13] 13:[12,14] 14:[13,15] 15:[0,14] 16:[0,17] 17:[16] 18:[8,19] 19:[18,20] 20:[19,21] 21:[20]`
- Source: structured:cycle+2arms. Independently BFS-verified core: **true** (connected=true, non-tree=true, delta=1: true, rad>=4: true, diam lower: true, diam upper: true, leaf-neighbor bound: true, tree(G)<2rad: true).

### n=23 — tightest quoted-core graph

- tightest in core: n=23, m=23, tree(G)=m-n+1=1, delta=1, rad=8, diam=14, centers=2,3,4,12, peripheral vertices=21,22.
- Eccentricities (vertex order 0..22): [10, 9, 8, 8, 8, 9, 10, 11, 12, 11, 10, 9, 8, 9, 10, 11, 11, 12, 13, 12, 13, 14, 14]
- Leaves (leaf -> neighbor, ecc(neighbor)): 21->20(ecc 13), 22->18(ecc 13). Max leaf-neighbor ecc = 13 (bound 2rad-3 = 13).
- Edge list: `[0,1],[0,15],[0,16],[1,2],[2,3],[3,4],[4,5],[5,6],[6,7],[7,8],[7,19],[8,9],[9,10],[10,11],[11,12],[12,13],[13,14],[14,15],[16,17],[17,18],[18,22],[19,20],[20,21]`
- Adjacency: `0:[1,15,16] 1:[0,2] 2:[1,3] 3:[2,4] 4:[3,5] 5:[4,6] 6:[5,7] 7:[6,8,19] 8:[7,9] 9:[8,10] 10:[9,11] 11:[10,12] 12:[11,13] 13:[12,14] 14:[13,15] 15:[0,14] 16:[0,17] 17:[16,18] 18:[17,22] 19:[7,20] 20:[19,21] 21:[20] 22:[18]`
- Source: search:tabu. Independently BFS-verified core: **true** (connected=true, non-tree=true, delta=1: true, rad>=4: true, diam lower: true, diam upper: true, leaf-neighbor bound: true, tree(G)<2rad: true).

### n=24 — tightest quoted-core graph

- tightest in core: n=24, m=24, tree(G)=m-n+1=1, delta=1, rad=8, diam=14, centers=1,2,3,4,11,12, peripheral vertices=13,17.
- Eccentricities (vertex order 0..23): [9, 8, 8, 8, 8, 9, 10, 13, 12, 11, 10, 8, 8, 14, 9, 10, 10, 14, 9, 12, 13, 12, 11, 11]
- Leaves (leaf -> neighbor, ecc(neighbor)): 13->7(ecc 13), 16->0(ecc 9), 17->20(ecc 13), 18->4(ecc 8). Max leaf-neighbor ecc = 13 (bound 2rad-3 = 13).
- Edge list: `[0,1],[0,10],[0,11],[0,16],[1,2],[2,3],[3,14],[4,5],[4,12],[4,18],[5,6],[6,22],[7,8],[7,13],[8,9],[9,10],[11,12],[14,15],[15,23],[17,20],[19,20],[19,23],[20,21],[21,22]`
- Adjacency: `0:[1,10,11,16] 1:[0,2] 2:[1,3] 3:[2,14] 4:[5,12,18] 5:[4,6] 6:[5,22] 7:[8,13] 8:[7,9] 9:[8,10] 10:[0,9] 11:[0,12] 12:[4,11] 13:[7] 14:[3,15] 15:[14,23] 16:[0] 17:[20] 18:[4] 19:[20,23] 20:[17,19,21] 21:[20,22] 22:[6,21] 23:[15,19]`
- Source: search:tabu. Independently BFS-verified core: **true** (connected=true, non-tree=true, delta=1: true, rad>=4: true, diam lower: true, diam upper: true, leaf-neighbor bound: true, tree(G)<2rad: true).

### n=25 — tightest quoted-core graph

- tightest in core: n=25, m=25, tree(G)=m-n+1=1, delta=1, rad=9, diam=16, centers=3,4,5,13,14,15, peripheral vertices=23,24.
- Eccentricities (vertex order 0..24): [12, 11, 10, 9, 9, 9, 10, 11, 12, 13, 12, 11, 10, 9, 9, 9, 10, 11, 13, 14, 15, 14, 15, 16, 16]
- Leaves (leaf -> neighbor, ecc(neighbor)): 23->22(ecc 15), 24->20(ecc 15). Max leaf-neighbor ecc = 15 (bound 2rad-3 = 15).
- Edge list: `[0,1],[0,17],[0,18],[1,2],[2,3],[3,4],[4,5],[5,6],[6,7],[7,8],[8,9],[9,10],[9,21],[10,11],[11,12],[12,13],[13,14],[14,15],[15,16],[16,17],[18,19],[19,20],[20,24],[21,22],[22,23]`
- Adjacency: `0:[1,17,18] 1:[0,2] 2:[1,3] 3:[2,4] 4:[3,5] 5:[4,6] 6:[5,7] 7:[6,8] 8:[7,9] 9:[8,10,21] 10:[9,11] 11:[10,12] 12:[11,13] 13:[12,14] 14:[13,15] 15:[14,16] 16:[15,17] 17:[0,16] 18:[0,19] 19:[18,20] 20:[19,24] 21:[9,22] 22:[21,23] 23:[22] 24:[20]`
- Source: search:tabu. Independently BFS-verified core: **true** (connected=true, non-tree=true, delta=1: true, rad>=4: true, diam lower: true, diam upper: true, leaf-neighbor bound: true, tree(G)<2rad: true).

### n=26 — tightest quoted-core graph

- tightest in core: n=26, m=26, tree(G)=m-n+1=1, delta=1, rad=9, diam=16, centers=2,3,4,14, peripheral vertices=24,25.
- Eccentricities (vertex order 0..25): [11, 10, 9, 9, 9, 10, 11, 12, 13, 14, 13, 12, 11, 10, 9, 10, 11, 12, 12, 13, 14, 15, 14, 15, 16, 16]
- Leaves (leaf -> neighbor, ecc(neighbor)): 24->23(ecc 15), 25->21(ecc 15). Max leaf-neighbor ecc = 15 (bound 2rad-3 = 15).
- Edge list: `[0,1],[0,17],[0,18],[1,2],[2,3],[3,4],[4,5],[5,6],[6,7],[7,8],[8,9],[8,22],[9,10],[10,11],[11,12],[12,13],[13,14],[14,15],[15,16],[16,17],[18,19],[19,20],[20,21],[21,25],[22,23],[23,24]`
- Adjacency: `0:[1,17,18] 1:[0,2] 2:[1,3] 3:[2,4] 4:[3,5] 5:[4,6] 6:[5,7] 7:[6,8] 8:[7,9,22] 9:[8,10] 10:[9,11] 11:[10,12] 12:[11,13] 13:[12,14] 14:[13,15] 15:[14,16] 16:[15,17] 17:[0,16] 18:[0,19] 19:[18,20] 20:[19,21] 21:[20,25] 22:[8,23] 23:[22,24] 24:[23] 25:[21]`
- Source: search:tabu. Independently BFS-verified core: **true** (connected=true, non-tree=true, delta=1: true, rad>=4: true, diam lower: true, diam upper: true, leaf-neighbor bound: true, tree(G)<2rad: true).

## Structured-family yields

| construction family | evaluated | core evaluations |
|---|---|---|
| barbell+arms | 400 | 0 |
| circulant+arms | 412 | 0 |
| cycle periodic arms | 201 | 170 |
| cycle+1arm | 99 | 67 |
| cycle+2arms | 15299 | 12099 |
| cycle+3arms(equispaced) | 2142 | 865 |
| cycle+4arms | 73 | 65 |
| cycle+chord+arms | 4680 | 3343 |
| figure-eight+arms | 200 | 0 |
| path+chord+branch | 10491 | 1339 |
| theta+arms | 889 | 92 |

Per-n evaluation counts (structured + tabu + SA + seeds): n=9:122027, n=10:121535, n=11:123143, n=12:121879, n=13:123125, n=14:122298, n=15:124487, n=16:123067, n=17:125101, n=18:123732, n=19:123710, n=20:123734, n=21:123956, n=22:123090, n=23:121955, n=24:121422, n=25:120982, n=26:120666.

## Near-miss graphs outside the quoted core (diam upper bound violated)

Encountered 1732 evaluation(s) satisfying connectivity, non-tree, delta=1, rad>=4, diam>=rad+1, every leaf-neighbor ecc <= 2rad-3 and cyclomatic tree(G) < 2rad, but with diam > 2rad-2. Best such graph (smallest diam excess, then largest rad):

### Near-miss (NOT in quoted core): n=24

- diam=13 exceeds 2rad-2=12 by 1; all other listed conditions hold (see BFS-verified flags, diamUpper=false): n=24, m=25, tree(G)=m-n+1=2, delta=1, rad=7, diam=13, centers=3,14, peripheral vertices=6,7,8,22.
- Eccentricities (vertex order 0..23): [10, 9, 8, 7, 11, 12, 13, 13, 13, 12, 11, 11, 10, 12, 7, 8, 11, 12, 11, 10, 11, 12, 13, 9]
- Leaves (leaf -> neighbor, ecc(neighbor)): 11->0(ecc 10), 16->19(ecc 10), 17->10(ecc 11), 18->19(ecc 10). Max leaf-neighbor ecc = 11 (bound 2rad-3 = 11).
- Edge list: `[0,1],[0,10],[0,11],[1,2],[2,3],[3,14],[4,5],[4,12],[5,6],[6,22],[7,8],[7,13],[8,9],[9,10],[10,13],[10,17],[12,23],[14,15],[15,23],[16,19],[18,19],[19,20],[19,23],[20,21],[21,22]`
- Adjacency: `0:[1,10,11] 1:[0,2] 2:[1,3] 3:[2,14] 4:[5,12] 5:[4,6] 6:[5,22] 7:[8,13] 8:[7,9] 9:[8,10] 10:[0,9,13,17] 11:[0] 12:[4,23] 13:[7,10] 14:[3,15] 15:[14,23] 16:[19] 17:[10] 18:[19] 19:[16,18,20,23] 20:[19,21] 21:[20,22] 22:[6,21] 23:[12,15,19]`
- Source: search:tabu. Independently BFS-verified core: **false** (connected=true, non-tree=true, delta=1: true, rad>=4: true, diam lower: true, diam upper: false, leaf-neighbor bound: true, tree(G)<2rad: true).

## Reproduction

```bash
node hunt_quoted_core.js   # writes tinsel_quoted_hunt.md next to the script
```

Deterministic seed 0x84c0ffee; per-n budget 120000 evaluations; total evaluations 2209909; runtime 4.89 s.
