# WOWII Conjecture 84 ? Agent 1 Large-n Counterexample Hunt

**Conjecture.** For every finite simple **connected** graph `G` with `0 < d(G)`,
`tree(G) >= 2 * rad(G) / d(G)`. In the open regime `d(G)=1` this reduces to **`tree(G) >= 2*rad(G)`**.

**`tree(G)`** (WOWII invariant, pinned down in this project): **order of a largest induced tree**
`= max |S| : G[S] connected AND acyclic` (Mathlib `SimpleGraph.IsTree`). Not `n-minFVS`, not #spanning-trees, not max-leaf.
**`rad(G)`** = radius = `min_v ecc(v)`; **`diam(G)`** = `max_v ecc(v)`; **`d(G)`** = min degree; connected simple graph.

**Integer-safe test.** `margin(G) = tree(G) - 2*rad(G)`. Conjecture holds iff `margin >= 0`.
**Counterexample** iff `margin < 0`. **Tight** iff `margin == 0`. All integer arithmetic.

**Open regime (counterexample must satisfy; `diam = 2r-1` is excluded because a diametral induced path forces `tree = diam+1 = 2r`):**
`connected AND n >= 10 AND delta(G)=1 AND rad(G) >= 3 AND diam(G) <= 2*rad(G) - 2`.

**Scope.** Structured dense-core+leaf constructions n=10..24; tabu/SA n=10..22.

**tree(G) algorithm.** Fast exact branch-and-bound (see header). Capped mode `cap=2*rad` decides `margin<0` vs `margin=0`;
exact mode returns true order. Connected `(n-1)`-edge fast path. Memoised. Cross-checked vs independent brute-force `2^n`.

**Local search.** Tabu search (random edge toggle preserving connectivity; tabu list on edge key; tenure `sqrt(n)`;
aspiration; best-non-tabu candidate sample; simulated-annealing Metropolis acceptance; geometric cooling `T0=4->T1=0.02`),
energy `= marginCapped + 1000*[!connected] + 1000*[delta!=1] + 1000*[rad<3] + 1000*[diam>2rad-2]`; minimising.
Params: STEPS=3000 RESTARTS=5 SEED=3237998212. Deterministic seeded mulberry32.

## Self-tests

```text
[selftest] B&B maxInducedTree(exact) == brute 2^n on 300 random n<=10: OK
[selftest] B&B maxInducedTree(capped) == min(exact,cap): OK
[selftest] tree(K5)=2 want=2 OK
[selftest] tree(K2)=2 want=2 OK
[selftest] tree(K1)=1 want=1 OK
[selftest] tree(C4)=3 want=3 OK
[selftest] tree(C5)=4 want=4 OK
[selftest] tree(C6)=5 want=5 OK
[selftest] tree(C24)=23 want=23 OK
[selftest] tree(P6)=6 want=6 OK
[selftest] tree(P24)=24 want=24 OK
[selftest] tree(star5)=5 want=5 OK
[selftest] tree(Petersen)=7 want=7 OK
[selftest] tree(Q3)=5 want=5 OK
[selftest] tree(K3,3)=4 want=4 OK
[selftest] tree(K12,12)=13 want=13 OK
[selftest] metric Petersen rad=2 diam=2 want=2/2 OK
[selftest] metric Q3 rad=3 diam=3 want=3/3 OK
[selftest] metric Q4 rad=4 diam=4 want=4/4 OK
[selftest] metric C5 rad=2 diam=2 want=2/2 OK
[selftest] metric C6 rad=3 diam=3 want=3/3 OK
[selftest] metric C24 rad=12 diam=12 want=12/12 OK
[selftest] metric P6 rad=3 diam=5 want=3/5 OK
[selftest] metric star5 rad=1 diam=2 want=1/2 OK
[selftest] metric K5 rad=1 diam=1 want=1/1 OK
[selftest] metric K3,3 rad=2 diam=2 want=2/2 OK
[selftest] Paley(13) n=13 rad=2 diam=2 regular-deg=6 OK
[selftest] Paley(9) n=9 rad=2 diam=2 deg=4 OK
[selftest] Kneser(5,2)=Petersen n=10 rad=2 diam=2 OK
[selftest] diam>=2r-1 => tree>=2r on 354 sampled: OK
[selftest] delta=1 & rad<=2 => tree>=2r on 102 sampled: OK
```

## Structured dense-core + leaf constructions, n = 10..24

constructions generated: **8320**; in conjecture scope (delta=1,rad>=3): **1590**; in open regime (+diam<=2r-2): **1016**

| construction family | generated | in scope | in regime | min margin (regime) | argmin |
|---|---|---|---|---|---|
| Kneser | 21 | 0 | 0 | n/a | ? |
| Paley | 9 | 0 | 0 | n/a | ? |
| Petersen+leaf | 10 | 0 | 0 | n/a | ? |
| Q+leaf | 3 | 3 | 3 | 2 | n=17 Q4+leaf@0 tree=10 rad=4 diam=5 |
| bipartiteChords | 180 | 57 | 53 | 0 | n=11 bipartiteChords(cross=0,chord=0,i=0)+leaf@0 tree=10 rad=5 diam=6 |
| circulant | 594 | 417 | 417 | 0 | n=11 circulant(m=10,[1])+leaf@0 tree=10 rad=5 diam=6 |
| cliqueBlowup | 1128 | 102 | 27 | 0 | n=13 cliqueBlowup(C6,s=2)+leaf@0 tree=6 rad=3 diam=4 |
| singleBlowup | 6375 | 1011 | 516 | 0 | n=10 singleBlowup(C6,s=4)+leaf@0 tree=6 rad=3 diam=4 |

structured min margin in regime: **0** at n=10 tree=6 rad=3 diam=4 (construction:singleBlowup(C6,s=4)+leaf@0)

## Local search (tabu + simulated annealing), n = 10..22

| n | tabu best feasible margin | tabu n? | SA best feasible margin | tested |
|---|---|---|---|---|
| 10 | 0 | yes | 0 | 10 |
| 11 | 0 | yes | 0 | 10 |
| 12 | 0 | yes | 1 | 10 |
| 13 | 0 | yes | 2 | 10 |
| 14 | 0 | yes | 2 | 10 |
| 15 | 0 | yes | 4 | 10 |
| 16 | 2 | yes | 4 | 10 |
| 17 | 2 | yes | 3 | 10 |
| 18 | 3 | yes | 5 | 10 |
| 19 | 5 | yes | 5 | 10 |
| 20 | 5 | yes | 5 | 10 |
| 21 | 3 | yes | 3 | 10 |
| 22 | 5 | yes | 6 | 10 |

## Result

- total graphs evaluated (all, before regime filter): **8450**
- in conjecture scope (connected AND delta=1 AND rad>=3, structured constructions): **1590**; of which in open regime: **1016**; total in open regime evaluated (incl. local search): **1067**
- in **open regime** (also diam <= 2rad-2): **1067**
- **min margin** over open regime: **0**  (n=10 tree=6 rad=3 diam=4 m=19 tag=construction:singleBlowup(C6,s=4)+leaf@0)
- **counterexamples** (margin < 0 in open regime, exactly verified): **0** (raw hits 0)
- **tight** graphs (margin == 0 in open regime): **396** distinct (sample listed below)

### Min margin per n (open regime)

| n | min margin | tree | rad | diam | source |
|---|---|---|---|---|---|
| 10 | 0 | 6 | 3 | 4 | structured |
| 11 | 0 | 10 | 5 | 6 | structured |
| 12 | 0 | 6 | 3 | 4 | structured |
| 13 | 0 | 12 | 6 | 7 | structured |
| 14 | 0 | 6 | 3 | 4 | structured |
| 15 | 0 | 14 | 7 | 8 | structured |
| 16 | 0 | 6 | 3 | 4 | structured |
| 17 | 0 | 16 | 8 | 9 | structured |
| 18 | 0 | 6 | 3 | 4 | structured |
| 19 | 0 | 18 | 9 | 10 | structured |
| 20 | 0 | 6 | 3 | 4 | structured |
| 21 | 0 | 20 | 10 | 11 | structured |
| 22 | 0 | 6 | 3 | 4 | structured |
| 23 | 0 | 22 | 11 | 12 | structured |
| 24 | 0 | 6 | 3 | 4 | structured |

## Counterexamples (margin < 0), exactly verified

_none found in the open regime for n = 10..24 (structured) and n = 10..22 (local search)._

## Tightest graphs (margin == 0, no violation)

| n | tree | rad | diam | d | m | source |
|---|---|---|---|---|---|---|
| 10 | 6 | 3 | 4 | 1 | 19 | structured:construction:singleBlowup(C6,s=4)+leaf@0 |
| 10 | 6 | 3 | 4 | 1 | 19 | structured:construction:singleBlowup(C6,s=4)+leaf@8 |
| 10 | 6 | 3 | 4 | 1 | 19 | structured:construction:singleBlowup(C6,s=4)+leaf@4 |
| 10 | 6 | 3 | 4 | 1 | 17 | structured:construction:singleBlowup(Q3,s=2)+leaf@0 |
| 10 | 6 | 3 | 4 | 1 | 17 | structured:construction:singleBlowup(Q3,s=2)+leaf@8 |
| 10 | 6 | 3 | 4 | 1 | 17 | structured:construction:singleBlowup(Q3,s=2)+leaf@4 |
| 10 | 6 | 3 | 4 | 1 | 17 | tabu:tabu:n=10 |
| 10 | 6 | 3 | 4 | 1 | 18 | sa:sa:n=10 |
| 10 | 6 | 3 | 4 | 1 | 18 | tabu:tabu:n=10 |
| 10 | 6 | 3 | 4 | 1 | 18 | sa:sa:n=10 |
| 10 | 6 | 3 | 4 | 1 | 16 | tabu:tabu:n=10 |
| 10 | 6 | 3 | 4 | 1 | 19 | sa:sa:n=10 |
| 10 | 6 | 3 | 4 | 1 | 17 | tabu:tabu:n=10 |
| 10 | 6 | 3 | 4 | 1 | 16 | sa:sa:n=10 |
| 10 | 6 | 3 | 4 | 1 | 15 | tabu:tabu:n=10 |
| 10 | 6 | 3 | 4 | 1 | 17 | sa:sa:n=10 |
| 10 | 8 | 4 | 5 | 1 | 12 | structured:construction:singleBlowup(C8,s=2)+leaf@0 |
| 10 | 8 | 4 | 5 | 1 | 12 | structured:construction:singleBlowup(C8,s=2)+leaf@8 |
| 10 | 8 | 4 | 5 | 1 | 12 | structured:construction:singleBlowup(C8,s=2)+leaf@4 |
| 11 | 6 | 3 | 4 | 1 | 21 | structured:construction:circulant(m=10,[1,3])+leaf@0 |
| 11 | 6 | 3 | 4 | 1 | 21 | structured:construction:circulant(m=10,[1,3])+leaf@9 |
| 11 | 6 | 3 | 4 | 1 | 21 | structured:construction:circulant(m=10,[1,3])+leaf@5 |
| 11 | 6 | 3 | 4 | 1 | 25 | structured:construction:singleBlowup(C6,s=5)+leaf@0 |
| 11 | 6 | 3 | 4 | 1 | 25 | structured:construction:singleBlowup(C6,s=5)+leaf@9 |
| 11 | 6 | 3 | 4 | 1 | 25 | structured:construction:singleBlowup(C6,s=5)+leaf@5 |
| 11 | 6 | 3 | 4 | 1 | 22 | structured:construction:singleBlowup(Q3,s=3)+leaf@0 |
| 11 | 6 | 3 | 4 | 1 | 22 | structured:construction:singleBlowup(Q3,s=3)+leaf@9 |
| 11 | 6 | 3 | 4 | 1 | 22 | structured:construction:singleBlowup(Q3,s=3)+leaf@5 |
| 11 | 6 | 3 | 4 | 1 | 16 | tabu:tabu:n=11 |
| 11 | 6 | 3 | 4 | 1 | 21 | tabu:tabu:n=11 |
| 11 | 6 | 3 | 4 | 1 | 17 | sa:sa:n=11 |
| 11 | 8 | 4 | 5 | 1 | 16 | structured:construction:singleBlowup(C8,s=3)+leaf@0 |
| 11 | 8 | 4 | 5 | 1 | 16 | structured:construction:singleBlowup(C8,s=3)+leaf@9 |
| 11 | 8 | 4 | 5 | 1 | 16 | structured:construction:singleBlowup(C8,s=3)+leaf@5 |
| 11 | 10 | 5 | 6 | 1 | 11 | structured:construction:circulant(m=10,[1])+leaf@0 |
| 11 | 10 | 5 | 6 | 1 | 11 | structured:construction:circulant(m=10,[1])+leaf@9 |
| 11 | 10 | 5 | 6 | 1 | 11 | structured:construction:circulant(m=10,[1])+leaf@5 |
| 11 | 10 | 5 | 6 | 1 | 11 | structured:construction:circulant(m=10,[3])+leaf@0 |
| 11 | 10 | 5 | 6 | 1 | 11 | structured:construction:circulant(m=10,[3])+leaf@9 |
| 11 | 10 | 5 | 6 | 1 | 11 | structured:construction:circulant(m=10,[3])+leaf@5 |
| 11 | 10 | 5 | 6 | 1 | 11 | structured:construction:bipartiteChords(cross=0,chord=0,i=0)+leaf@0 |
| 11 | 10 | 5 | 6 | 1 | 11 | structured:construction:bipartiteChords(cross=0,chord=0,i=0)+leaf@9 |
| 12 | 6 | 3 | 4 | 1 | 32 | structured:construction:singleBlowup(C6,s=6)+leaf@0 |
| 12 | 6 | 3 | 4 | 1 | 32 | structured:construction:singleBlowup(C6,s=6)+leaf@10 |
| 12 | 6 | 3 | 4 | 1 | 32 | structured:construction:singleBlowup(C6,s=6)+leaf@5 |
| 12 | 6 | 3 | 4 | 1 | 28 | structured:construction:singleBlowup(Q3,s=4)+leaf@0 |
| 12 | 6 | 3 | 4 | 1 | 28 | structured:construction:singleBlowup(Q3,s=4)+leaf@10 |
| 12 | 6 | 3 | 4 | 1 | 28 | structured:construction:singleBlowup(Q3,s=4)+leaf@5 |
| 12 | 8 | 4 | 5 | 1 | 21 | structured:construction:singleBlowup(C8,s=4)+leaf@0 |
| 12 | 8 | 4 | 5 | 1 | 21 | structured:construction:singleBlowup(C8,s=4)+leaf@10 |
| 12 | 8 | 4 | 5 | 1 | 21 | structured:construction:singleBlowup(C8,s=4)+leaf@5 |
| 12 | 10 | 5 | 6 | 1 | 14 | structured:construction:singleBlowup(C10,s=2)+leaf@0 |
| 12 | 10 | 5 | 6 | 1 | 14 | structured:construction:singleBlowup(C10,s=2)+leaf@10 |
| 12 | 10 | 5 | 6 | 1 | 14 | structured:construction:singleBlowup(C10,s=2)+leaf@5 |
| 13 | 6 | 3 | 4 | 1 | 31 | structured:construction:cliqueBlowup(C6,s=2)+leaf@0 |
| 13 | 6 | 3 | 4 | 1 | 31 | structured:construction:cliqueBlowup(C6,s=2)+leaf@11 |
| 13 | 6 | 3 | 4 | 1 | 31 | structured:construction:cliqueBlowup(C6,s=2)+leaf@6 |
| 13 | 6 | 3 | 4 | 1 | 40 | structured:construction:singleBlowup(C6,s=7)+leaf@0 |
| 13 | 6 | 3 | 4 | 1 | 40 | structured:construction:singleBlowup(C6,s=7)+leaf@11 |
| 13 | 6 | 3 | 4 | 1 | 40 | structured:construction:singleBlowup(C6,s=7)+leaf@6 |

... and 336 more distinct tight graphs

### Adjacency lists for first tight graphs

#### n=10 margin=0 tree=6 rad=3 diam=4 (structured:construction:singleBlowup(C6,s=4)+leaf@0) treeCrosscheck=true
```
0: [1, 2, 3, 4, 8, 9]
1: [0, 2, 3, 4, 8]
2: [0, 1, 3, 4, 8]
3: [0, 1, 2, 4, 8]
4: [0, 1, 2, 3, 5]
5: [4, 6]
6: [5, 7]
7: [6, 8]
8: [0, 1, 2, 3, 7]
9: [0]
```
edge list: `[[0,1],[0,2],[0,3],[0,4],[0,8],[0,9],[1,2],[1,3],[1,4],[1,8],[2,3],[2,4],[2,8],[3,4],[3,8],[4,5],[5,6],[6,7],[7,8]]`

#### n=10 margin=0 tree=6 rad=3 diam=4 (structured:construction:singleBlowup(C6,s=4)+leaf@8) treeCrosscheck=true
```
0: [1, 2, 3, 4, 8]
1: [0, 2, 3, 4, 8]
2: [0, 1, 3, 4, 8]
3: [0, 1, 2, 4, 8]
4: [0, 1, 2, 3, 5]
5: [4, 6]
6: [5, 7]
7: [6, 8]
8: [0, 1, 2, 3, 7, 9]
9: [8]
```
edge list: `[[0,1],[0,2],[0,3],[0,4],[0,8],[1,2],[1,3],[1,4],[1,8],[2,3],[2,4],[2,8],[3,4],[3,8],[4,5],[5,6],[6,7],[7,8],[8,9]]`

#### n=10 margin=0 tree=6 rad=3 diam=4 (structured:construction:singleBlowup(C6,s=4)+leaf@4) treeCrosscheck=true
```
0: [1, 2, 3, 4, 8]
1: [0, 2, 3, 4, 8]
2: [0, 1, 3, 4, 8]
3: [0, 1, 2, 4, 8]
4: [0, 1, 2, 3, 5, 9]
5: [4, 6]
6: [5, 7]
7: [6, 8]
8: [0, 1, 2, 3, 7]
9: [4]
```
edge list: `[[0,1],[0,2],[0,3],[0,4],[0,8],[1,2],[1,3],[1,4],[1,8],[2,3],[2,4],[2,8],[3,4],[3,8],[4,5],[4,9],[5,6],[6,7],[7,8]]`

#### n=10 margin=0 tree=6 rad=3 diam=4 (structured:construction:singleBlowup(Q3,s=2)+leaf@0) treeCrosscheck=true
```
0: [1, 2, 3, 5, 9]
1: [0, 2, 3, 5]
2: [0, 1, 4, 6]
3: [0, 1, 4, 7]
4: [2, 3, 8]
5: [0, 1, 6, 7]
6: [2, 5, 8]
7: [3, 5, 8]
8: [4, 6, 7]
9: [0]
```
edge list: `[[0,1],[0,2],[0,3],[0,5],[0,9],[1,2],[1,3],[1,5],[2,4],[2,6],[3,4],[3,7],[4,8],[5,6],[5,7],[6,8],[7,8]]`

#### n=10 margin=0 tree=6 rad=3 diam=4 (structured:construction:singleBlowup(Q3,s=2)+leaf@8) treeCrosscheck=true
```
0: [1, 2, 3, 5]
1: [0, 2, 3, 5]
2: [0, 1, 4, 6]
3: [0, 1, 4, 7]
4: [2, 3, 8]
5: [0, 1, 6, 7]
6: [2, 5, 8]
7: [3, 5, 8]
8: [4, 6, 7, 9]
9: [8]
```
edge list: `[[0,1],[0,2],[0,3],[0,5],[1,2],[1,3],[1,5],[2,4],[2,6],[3,4],[3,7],[4,8],[5,6],[5,7],[6,8],[7,8],[8,9]]`

#### n=10 margin=0 tree=6 rad=3 diam=4 (structured:construction:singleBlowup(Q3,s=2)+leaf@4) treeCrosscheck=true
```
0: [1, 2, 3, 5]
1: [0, 2, 3, 5]
2: [0, 1, 4, 6]
3: [0, 1, 4, 7]
4: [2, 3, 8, 9]
5: [0, 1, 6, 7]
6: [2, 5, 8]
7: [3, 5, 8]
8: [4, 6, 7]
9: [4]
```
edge list: `[[0,1],[0,2],[0,3],[0,5],[1,2],[1,3],[1,5],[2,4],[2,6],[3,4],[3,7],[4,8],[4,9],[5,6],[5,7],[6,8],[7,8]]`

#### n=10 margin=0 tree=6 rad=3 diam=4 (tabu:tabu:n=10) treeCrosscheck=true
```
0: [3, 4, 5, 8]
1: [4, 5, 8, 9]
2: [6, 8, 9]
3: [0]
4: [0, 1, 5, 7]
5: [0, 1, 4, 7]
6: [2, 8, 9]
7: [4, 5, 9]
8: [0, 1, 2, 6]
9: [1, 2, 6, 7]
```
edge list: `[[0,3],[0,4],[0,5],[0,8],[1,4],[1,5],[1,8],[1,9],[2,6],[2,8],[2,9],[4,5],[4,7],[5,7],[6,8],[6,9],[7,9]]`

#### n=10 margin=0 tree=6 rad=3 diam=4 (sa:sa:n=10) treeCrosscheck=true
```
0: [1, 4, 5]
1: [0]
2: [4, 7, 8, 9]
3: [6, 7, 9]
4: [0, 2, 5, 8]
5: [0, 4, 7]
6: [3, 7, 8, 9]
7: [2, 3, 5, 6, 8]
8: [2, 4, 6, 7, 9]
9: [2, 3, 6, 8]
```
edge list: `[[0,1],[0,4],[0,5],[2,4],[2,7],[2,8],[2,9],[3,6],[3,7],[3,9],[4,5],[4,8],[5,7],[6,7],[6,8],[6,9],[7,8],[8,9]]`


## Independent re-verification (fresh exact recompute; B&B + brute-force cross-check n=20)

- **global min-margin** n=10: connected=true d=1 rad=3 diam=4 tree=6 (brute=6 OK) margin=0 regime=true counterexample=false tight=true
- **tight margin==0** n=10: connected=true d=1 rad=3 diam=4 tree=6 (brute=6 OK) margin=0 regime=true counterexample=false tight=true
- **tight margin==0** n=10: connected=true d=1 rad=3 diam=4 tree=6 (brute=6 OK) margin=0 regime=true counterexample=false tight=true
- **tight margin==0** n=10: connected=true d=1 rad=3 diam=4 tree=6 (brute=6 OK) margin=0 regime=true counterexample=false tight=true
- **tight margin==0** n=10: connected=true d=1 rad=3 diam=4 tree=6 (brute=6 OK) margin=0 regime=true counterexample=false tight=true

## Honesty / scope

- This is **numerical search, not a proof**. Finding no counterexample does not prove Conjecture 84.
- `tree(G)` is NP-hard in general; computed **exactly** here but only for `n <= 24` and sampled/structured graphs.
- All integer arithmetic; no `sorry`/axioms; no external dependencies; deterministic seeded RNG.
- Open regime re-checked independently on every reported graph.

## Reproducibility

- command: `node hunt_large_conj84.js`
- Node: `v26.14.0`; seed base `SEED=3237998212`; STEPS=3000; RESTARTS=5; TENURE=sqrt(n).
- scope: structured n=10..24; local search n=10..22.
- output file: `team_agent1_hunt.md`.
- elapsed: 97057 ms.

---

## Exact output transcript

Verbatim stdout of `node hunt_large_conj84.js`:

```text
# WOWII Conjecture 84 ? Agent 1 Large-n Counterexample Hunt

**Conjecture.** For every finite simple **connected** graph `G` with `0 < d(G)`,
`tree(G) >= 2 * rad(G) / d(G)`. In the open regime `d(G)=1` this reduces to **`tree(G) >= 2*rad(G)`**.

**`tree(G)`** (WOWII invariant, pinned down in this project): **order of a largest induced tree**
`= max |S| : G[S] connected AND acyclic` (Mathlib `SimpleGraph.IsTree`). Not `n-minFVS`, not #spanning-trees, not max-leaf.
**`rad(G)`** = radius = `min_v ecc(v)`; **`diam(G)`** = `max_v ecc(v)`; **`d(G)`** = min degree; connected simple graph.

**Integer-safe test.** `margin(G) = tree(G) - 2*rad(G)`. Conjecture holds iff `margin >= 0`.
**Counterexample** iff `margin < 0`. **Tight** iff `margin == 0`. All integer arithmetic.

**Open regime (counterexample must satisfy; `diam = 2r-1` is excluded because a diametral induced path forces `tree = diam+1 = 2r`):**
`connected AND n >= 10 AND delta(G)=1 AND rad(G) >= 3 AND diam(G) <= 2*rad(G) - 2`.

**Scope.** Structured dense-core+leaf constructions n=10..24; tabu/SA n=10..22.

**tree(G) algorithm.** Fast exact branch-and-bound (see header). Capped mode `cap=2*rad` decides `margin<0` vs `margin=0`;
exact mode returns true order. Connected `(n-1)`-edge fast path. Memoised. Cross-checked vs independent brute-force `2^n`.

**Local search.** Tabu search (random edge toggle preserving connectivity; tabu list on edge key; tenure `sqrt(n)`;
aspiration; best-non-tabu candidate sample; simulated-annealing Metropolis acceptance; geometric cooling `T0=4->T1=0.02`),
energy `= marginCapped + 1000*[!connected] + 1000*[delta!=1] + 1000*[rad<3] + 1000*[diam>2rad-2]`; minimising.
Params: STEPS=3000 RESTARTS=5 SEED=3237998212. Deterministic seeded mulberry32.

## Self-tests

```text
[selftest] B&B maxInducedTree(exact) == brute 2^n on 300 random n<=10: OK
[selftest] B&B maxInducedTree(capped) == min(exact,cap): OK
[selftest] tree(K5)=2 want=2 OK
[selftest] tree(K2)=2 want=2 OK
[selftest] tree(K1)=1 want=1 OK
[selftest] tree(C4)=3 want=3 OK
[selftest] tree(C5)=4 want=4 OK
[selftest] tree(C6)=5 want=5 OK
[selftest] tree(C24)=23 want=23 OK
[selftest] tree(P6)=6 want=6 OK
[selftest] tree(P24)=24 want=24 OK
[selftest] tree(star5)=5 want=5 OK
[selftest] tree(Petersen)=7 want=7 OK
[selftest] tree(Q3)=5 want=5 OK
[selftest] tree(K3,3)=4 want=4 OK
[selftest] tree(K12,12)=13 want=13 OK
[selftest] metric Petersen rad=2 diam=2 want=2/2 OK
[selftest] metric Q3 rad=3 diam=3 want=3/3 OK
[selftest] metric Q4 rad=4 diam=4 want=4/4 OK
[selftest] metric C5 rad=2 diam=2 want=2/2 OK
[selftest] metric C6 rad=3 diam=3 want=3/3 OK
[selftest] metric C24 rad=12 diam=12 want=12/12 OK
[selftest] metric P6 rad=3 diam=5 want=3/5 OK
[selftest] metric star5 rad=1 diam=2 want=1/2 OK
[selftest] metric K5 rad=1 diam=1 want=1/1 OK
[selftest] metric K3,3 rad=2 diam=2 want=2/2 OK
[selftest] Paley(13) n=13 rad=2 diam=2 regular-deg=6 OK
[selftest] Paley(9) n=9 rad=2 diam=2 deg=4 OK
[selftest] Kneser(5,2)=Petersen n=10 rad=2 diam=2 OK
[selftest] diam>=2r-1 => tree>=2r on 354 sampled: OK
[selftest] delta=1 & rad<=2 => tree>=2r on 102 sampled: OK
```

## Structured dense-core + leaf constructions, n = 10..24

constructions generated: **8320**; in conjecture scope (delta=1,rad>=3): **1590**; in open regime (+diam<=2r-2): **1016**

| construction family | generated | in scope | in regime | min margin (regime) | argmin |
|---|---|---|---|---|---|
| Kneser | 21 | 0 | 0 | n/a | ? |
| Paley | 9 | 0 | 0 | n/a | ? |
| Petersen+leaf | 10 | 0 | 0 | n/a | ? |
| Q+leaf | 3 | 3 | 3 | 2 | n=17 Q4+leaf@0 tree=10 rad=4 diam=5 |
| bipartiteChords | 180 | 57 | 53 | 0 | n=11 bipartiteChords(cross=0,chord=0,i=0)+leaf@0 tree=10 rad=5 diam=6 |
| circulant | 594 | 417 | 417 | 0 | n=11 circulant(m=10,[1])+leaf@0 tree=10 rad=5 diam=6 |
| cliqueBlowup | 1128 | 102 | 27 | 0 | n=13 cliqueBlowup(C6,s=2)+leaf@0 tree=6 rad=3 diam=4 |
| singleBlowup | 6375 | 1011 | 516 | 0 | n=10 singleBlowup(C6,s=4)+leaf@0 tree=6 rad=3 diam=4 |

structured min margin in regime: **0** at n=10 tree=6 rad=3 diam=4 (construction:singleBlowup(C6,s=4)+leaf@0)

## Local search (tabu + simulated annealing), n = 10..22

| n | tabu best feasible margin | tabu n? | SA best feasible margin | tested |
|---|---|---|---|---|
| 10 | 0 | yes | 0 | 10 |
| 11 | 0 | yes | 0 | 10 |
| 12 | 0 | yes | 1 | 10 |
| 13 | 0 | yes | 2 | 10 |
| 14 | 0 | yes | 2 | 10 |
| 15 | 0 | yes | 4 | 10 |
| 16 | 2 | yes | 4 | 10 |
| 17 | 2 | yes | 3 | 10 |
| 18 | 3 | yes | 5 | 10 |
| 19 | 5 | yes | 5 | 10 |
| 20 | 5 | yes | 5 | 10 |
| 21 | 3 | yes | 3 | 10 |
| 22 | 5 | yes | 6 | 10 |

## Result

- total graphs evaluated (all, before regime filter): **8450**
- in conjecture scope (connected AND delta=1 AND rad>=3, structured constructions): **1590**; of which in open regime: **1016**; total in open regime evaluated (incl. local search): **1067**
- in **open regime** (also diam <= 2rad-2): **1067**
- **min margin** over open regime: **0**  (n=10 tree=6 rad=3 diam=4 m=19 tag=construction:singleBlowup(C6,s=4)+leaf@0)
- **counterexamples** (margin < 0 in open regime, exactly verified): **0** (raw hits 0)
- **tight** graphs (margin == 0 in open regime): **396** distinct (sample listed below)

### Min margin per n (open regime)

| n | min margin | tree | rad | diam | source |
|---|---|---|---|---|---|
| 10 | 0 | 6 | 3 | 4 | structured |
| 11 | 0 | 10 | 5 | 6 | structured |
| 12 | 0 | 6 | 3 | 4 | structured |
| 13 | 0 | 12 | 6 | 7 | structured |
| 14 | 0 | 6 | 3 | 4 | structured |
| 15 | 0 | 14 | 7 | 8 | structured |
| 16 | 0 | 6 | 3 | 4 | structured |
| 17 | 0 | 16 | 8 | 9 | structured |
| 18 | 0 | 6 | 3 | 4 | structured |
| 19 | 0 | 18 | 9 | 10 | structured |
| 20 | 0 | 6 | 3 | 4 | structured |
| 21 | 0 | 20 | 10 | 11 | structured |
| 22 | 0 | 6 | 3 | 4 | structured |
| 23 | 0 | 22 | 11 | 12 | structured |
| 24 | 0 | 6 | 3 | 4 | structured |

## Counterexamples (margin < 0), exactly verified

_none found in the open regime for n = 10..24 (structured) and n = 10..22 (local search)._

## Tightest graphs (margin == 0, no violation)

| n | tree | rad | diam | d | m | source |
|---|---|---|---|---|---|---|
| 10 | 6 | 3 | 4 | 1 | 19 | structured:construction:singleBlowup(C6,s=4)+leaf@0 |
| 10 | 6 | 3 | 4 | 1 | 19 | structured:construction:singleBlowup(C6,s=4)+leaf@8 |
| 10 | 6 | 3 | 4 | 1 | 19 | structured:construction:singleBlowup(C6,s=4)+leaf@4 |
| 10 | 6 | 3 | 4 | 1 | 17 | structured:construction:singleBlowup(Q3,s=2)+leaf@0 |
| 10 | 6 | 3 | 4 | 1 | 17 | structured:construction:singleBlowup(Q3,s=2)+leaf@8 |
| 10 | 6 | 3 | 4 | 1 | 17 | structured:construction:singleBlowup(Q3,s=2)+leaf@4 |
| 10 | 6 | 3 | 4 | 1 | 17 | tabu:tabu:n=10 |
| 10 | 6 | 3 | 4 | 1 | 18 | sa:sa:n=10 |
| 10 | 6 | 3 | 4 | 1 | 18 | tabu:tabu:n=10 |
| 10 | 6 | 3 | 4 | 1 | 18 | sa:sa:n=10 |
| 10 | 6 | 3 | 4 | 1 | 16 | tabu:tabu:n=10 |
| 10 | 6 | 3 | 4 | 1 | 19 | sa:sa:n=10 |
| 10 | 6 | 3 | 4 | 1 | 17 | tabu:tabu:n=10 |
| 10 | 6 | 3 | 4 | 1 | 16 | sa:sa:n=10 |
| 10 | 6 | 3 | 4 | 1 | 15 | tabu:tabu:n=10 |
| 10 | 6 | 3 | 4 | 1 | 17 | sa:sa:n=10 |
| 10 | 8 | 4 | 5 | 1 | 12 | structured:construction:singleBlowup(C8,s=2)+leaf@0 |
| 10 | 8 | 4 | 5 | 1 | 12 | structured:construction:singleBlowup(C8,s=2)+leaf@8 |
| 10 | 8 | 4 | 5 | 1 | 12 | structured:construction:singleBlowup(C8,s=2)+leaf@4 |
| 11 | 6 | 3 | 4 | 1 | 21 | structured:construction:circulant(m=10,[1,3])+leaf@0 |
| 11 | 6 | 3 | 4 | 1 | 21 | structured:construction:circulant(m=10,[1,3])+leaf@9 |
| 11 | 6 | 3 | 4 | 1 | 21 | structured:construction:circulant(m=10,[1,3])+leaf@5 |
| 11 | 6 | 3 | 4 | 1 | 25 | structured:construction:singleBlowup(C6,s=5)+leaf@0 |
| 11 | 6 | 3 | 4 | 1 | 25 | structured:construction:singleBlowup(C6,s=5)+leaf@9 |
| 11 | 6 | 3 | 4 | 1 | 25 | structured:construction:singleBlowup(C6,s=5)+leaf@5 |
| 11 | 6 | 3 | 4 | 1 | 22 | structured:construction:singleBlowup(Q3,s=3)+leaf@0 |
| 11 | 6 | 3 | 4 | 1 | 22 | structured:construction:singleBlowup(Q3,s=3)+leaf@9 |
| 11 | 6 | 3 | 4 | 1 | 22 | structured:construction:singleBlowup(Q3,s=3)+leaf@5 |
| 11 | 6 | 3 | 4 | 1 | 16 | tabu:tabu:n=11 |
| 11 | 6 | 3 | 4 | 1 | 21 | tabu:tabu:n=11 |
| 11 | 6 | 3 | 4 | 1 | 17 | sa:sa:n=11 |
| 11 | 8 | 4 | 5 | 1 | 16 | structured:construction:singleBlowup(C8,s=3)+leaf@0 |
| 11 | 8 | 4 | 5 | 1 | 16 | structured:construction:singleBlowup(C8,s=3)+leaf@9 |
| 11 | 8 | 4 | 5 | 1 | 16 | structured:construction:singleBlowup(C8,s=3)+leaf@5 |
| 11 | 10 | 5 | 6 | 1 | 11 | structured:construction:circulant(m=10,[1])+leaf@0 |
| 11 | 10 | 5 | 6 | 1 | 11 | structured:construction:circulant(m=10,[1])+leaf@9 |
| 11 | 10 | 5 | 6 | 1 | 11 | structured:construction:circulant(m=10,[1])+leaf@5 |
| 11 | 10 | 5 | 6 | 1 | 11 | structured:construction:circulant(m=10,[3])+leaf@0 |
| 11 | 10 | 5 | 6 | 1 | 11 | structured:construction:circulant(m=10,[3])+leaf@9 |
| 11 | 10 | 5 | 6 | 1 | 11 | structured:construction:circulant(m=10,[3])+leaf@5 |
| 11 | 10 | 5 | 6 | 1 | 11 | structured:construction:bipartiteChords(cross=0,chord=0,i=0)+leaf@0 |
| 11 | 10 | 5 | 6 | 1 | 11 | structured:construction:bipartiteChords(cross=0,chord=0,i=0)+leaf@9 |
| 12 | 6 | 3 | 4 | 1 | 32 | structured:construction:singleBlowup(C6,s=6)+leaf@0 |
| 12 | 6 | 3 | 4 | 1 | 32 | structured:construction:singleBlowup(C6,s=6)+leaf@10 |
| 12 | 6 | 3 | 4 | 1 | 32 | structured:construction:singleBlowup(C6,s=6)+leaf@5 |
| 12 | 6 | 3 | 4 | 1 | 28 | structured:construction:singleBlowup(Q3,s=4)+leaf@0 |
| 12 | 6 | 3 | 4 | 1 | 28 | structured:construction:singleBlowup(Q3,s=4)+leaf@10 |
| 12 | 6 | 3 | 4 | 1 | 28 | structured:construction:singleBlowup(Q3,s=4)+leaf@5 |
| 12 | 8 | 4 | 5 | 1 | 21 | structured:construction:singleBlowup(C8,s=4)+leaf@0 |
| 12 | 8 | 4 | 5 | 1 | 21 | structured:construction:singleBlowup(C8,s=4)+leaf@10 |
| 12 | 8 | 4 | 5 | 1 | 21 | structured:construction:singleBlowup(C8,s=4)+leaf@5 |
| 12 | 10 | 5 | 6 | 1 | 14 | structured:construction:singleBlowup(C10,s=2)+leaf@0 |
| 12 | 10 | 5 | 6 | 1 | 14 | structured:construction:singleBlowup(C10,s=2)+leaf@10 |
| 12 | 10 | 5 | 6 | 1 | 14 | structured:construction:singleBlowup(C10,s=2)+leaf@5 |
| 13 | 6 | 3 | 4 | 1 | 31 | structured:construction:cliqueBlowup(C6,s=2)+leaf@0 |
| 13 | 6 | 3 | 4 | 1 | 31 | structured:construction:cliqueBlowup(C6,s=2)+leaf@11 |
| 13 | 6 | 3 | 4 | 1 | 31 | structured:construction:cliqueBlowup(C6,s=2)+leaf@6 |
| 13 | 6 | 3 | 4 | 1 | 40 | structured:construction:singleBlowup(C6,s=7)+leaf@0 |
| 13 | 6 | 3 | 4 | 1 | 40 | structured:construction:singleBlowup(C6,s=7)+leaf@11 |
| 13 | 6 | 3 | 4 | 1 | 40 | structured:construction:singleBlowup(C6,s=7)+leaf@6 |

... and 336 more distinct tight graphs

### Adjacency lists for first tight graphs

#### n=10 margin=0 tree=6 rad=3 diam=4 (structured:construction:singleBlowup(C6,s=4)+leaf@0) treeCrosscheck=true
```
0: [1, 2, 3, 4, 8, 9]
1: [0, 2, 3, 4, 8]
2: [0, 1, 3, 4, 8]
3: [0, 1, 2, 4, 8]
4: [0, 1, 2, 3, 5]
5: [4, 6]
6: [5, 7]
7: [6, 8]
8: [0, 1, 2, 3, 7]
9: [0]
```
edge list: `[[0,1],[0,2],[0,3],[0,4],[0,8],[0,9],[1,2],[1,3],[1,4],[1,8],[2,3],[2,4],[2,8],[3,4],[3,8],[4,5],[5,6],[6,7],[7,8]]`

#### n=10 margin=0 tree=6 rad=3 diam=4 (structured:construction:singleBlowup(C6,s=4)+leaf@8) treeCrosscheck=true
```
0: [1, 2, 3, 4, 8]
1: [0, 2, 3, 4, 8]
2: [0, 1, 3, 4, 8]
3: [0, 1, 2, 4, 8]
4: [0, 1, 2, 3, 5]
5: [4, 6]
6: [5, 7]
7: [6, 8]
8: [0, 1, 2, 3, 7, 9]
9: [8]
```
edge list: `[[0,1],[0,2],[0,3],[0,4],[0,8],[1,2],[1,3],[1,4],[1,8],[2,3],[2,4],[2,8],[3,4],[3,8],[4,5],[5,6],[6,7],[7,8],[8,9]]`

#### n=10 margin=0 tree=6 rad=3 diam=4 (structured:construction:singleBlowup(C6,s=4)+leaf@4) treeCrosscheck=true
```
0: [1, 2, 3, 4, 8]
1: [0, 2, 3, 4, 8]
2: [0, 1, 3, 4, 8]
3: [0, 1, 2, 4, 8]
4: [0, 1, 2, 3, 5, 9]
5: [4, 6]
6: [5, 7]
7: [6, 8]
8: [0, 1, 2, 3, 7]
9: [4]
```
edge list: `[[0,1],[0,2],[0,3],[0,4],[0,8],[1,2],[1,3],[1,4],[1,8],[2,3],[2,4],[2,8],[3,4],[3,8],[4,5],[4,9],[5,6],[6,7],[7,8]]`

#### n=10 margin=0 tree=6 rad=3 diam=4 (structured:construction:singleBlowup(Q3,s=2)+leaf@0) treeCrosscheck=true
```
0: [1, 2, 3, 5, 9]
1: [0, 2, 3, 5]
2: [0, 1, 4, 6]
3: [0, 1, 4, 7]
4: [2, 3, 8]
5: [0, 1, 6, 7]
6: [2, 5, 8]
7: [3, 5, 8]
8: [4, 6, 7]
9: [0]
```
edge list: `[[0,1],[0,2],[0,3],[0,5],[0,9],[1,2],[1,3],[1,5],[2,4],[2,6],[3,4],[3,7],[4,8],[5,6],[5,7],[6,8],[7,8]]`

#### n=10 margin=0 tree=6 rad=3 diam=4 (structured:construction:singleBlowup(Q3,s=2)+leaf@8) treeCrosscheck=true
```
0: [1, 2, 3, 5]
1: [0, 2, 3, 5]
2: [0, 1, 4, 6]
3: [0, 1, 4, 7]
4: [2, 3, 8]
5: [0, 1, 6, 7]
6: [2, 5, 8]
7: [3, 5, 8]
8: [4, 6, 7, 9]
9: [8]
```
edge list: `[[0,1],[0,2],[0,3],[0,5],[1,2],[1,3],[1,5],[2,4],[2,6],[3,4],[3,7],[4,8],[5,6],[5,7],[6,8],[7,8],[8,9]]`

#### n=10 margin=0 tree=6 rad=3 diam=4 (structured:construction:singleBlowup(Q3,s=2)+leaf@4) treeCrosscheck=true
```
0: [1, 2, 3, 5]
1: [0, 2, 3, 5]
2: [0, 1, 4, 6]
3: [0, 1, 4, 7]
4: [2, 3, 8, 9]
5: [0, 1, 6, 7]
6: [2, 5, 8]
7: [3, 5, 8]
8: [4, 6, 7]
9: [4]
```
edge list: `[[0,1],[0,2],[0,3],[0,5],[1,2],[1,3],[1,5],[2,4],[2,6],[3,4],[3,7],[4,8],[4,9],[5,6],[5,7],[6,8],[7,8]]`

#### n=10 margin=0 tree=6 rad=3 diam=4 (tabu:tabu:n=10) treeCrosscheck=true
```
0: [3, 4, 5, 8]
1: [4, 5, 8, 9]
2: [6, 8, 9]
3: [0]
4: [0, 1, 5, 7]
5: [0, 1, 4, 7]
6: [2, 8, 9]
7: [4, 5, 9]
8: [0, 1, 2, 6]
9: [1, 2, 6, 7]
```
edge list: `[[0,3],[0,4],[0,5],[0,8],[1,4],[1,5],[1,8],[1,9],[2,6],[2,8],[2,9],[4,5],[4,7],[5,7],[6,8],[6,9],[7,9]]`

#### n=10 margin=0 tree=6 rad=3 diam=4 (sa:sa:n=10) treeCrosscheck=true
```
0: [1, 4, 5]
1: [0]
2: [4, 7, 8, 9]
3: [6, 7, 9]
4: [0, 2, 5, 8]
5: [0, 4, 7]
6: [3, 7, 8, 9]
7: [2, 3, 5, 6, 8]
8: [2, 4, 6, 7, 9]
9: [2, 3, 6, 8]
```
edge list: `[[0,1],[0,4],[0,5],[2,4],[2,7],[2,8],[2,9],[3,6],[3,7],[3,9],[4,5],[4,8],[5,7],[6,7],[6,8],[6,9],[7,8],[8,9]]`


## Independent re-verification (fresh exact recompute; B&B + brute-force cross-check n=20)

- **global min-margin** n=10: connected=true d=1 rad=3 diam=4 tree=6 (brute=6 OK) margin=0 regime=true counterexample=false tight=true
- **tight margin==0** n=10: connected=true d=1 rad=3 diam=4 tree=6 (brute=6 OK) margin=0 regime=true counterexample=false tight=true
- **tight margin==0** n=10: connected=true d=1 rad=3 diam=4 tree=6 (brute=6 OK) margin=0 regime=true counterexample=false tight=true
- **tight margin==0** n=10: connected=true d=1 rad=3 diam=4 tree=6 (brute=6 OK) margin=0 regime=true counterexample=false tight=true
- **tight margin==0** n=10: connected=true d=1 rad=3 diam=4 tree=6 (brute=6 OK) margin=0 regime=true counterexample=false tight=true

## Honesty / scope

- This is **numerical search, not a proof**. Finding no counterexample does not prove Conjecture 84.
- `tree(G)` is NP-hard in general; computed **exactly** here but only for `n <= 24` and sampled/structured graphs.
- All integer arithmetic; no `sorry`/axioms; no external dependencies; deterministic seeded RNG.
- Open regime re-checked independently on every reported graph.

## Reproducibility

- command: `node hunt_large_conj84.js`
- Node: `v26.14.0`; seed base `SEED=3237998212`; STEPS=3000; RESTARTS=5; TENURE=sqrt(n).
- scope: structured n=10..24; local search n=10..22.
- output file: `team_agent1_hunt.md`.
- elapsed: 97057 ms.
```

## Machine-readable results (JSON)

```json
{
  "conjecture": "tree(G) >= 2*rad(G)/delta(G); open regime delta=1 => tree(G) >= 2*rad(G)",
  "treeDefinition": "order of largest induced tree (connected+acyclic); exact branch-and-bound; capped mode cap=2*rad",
  "regime": "connected simple, n>=10, delta==1, rad>=3, diam<=2*rad-2",
  "margin": "tree(G)-2*rad(G); counterexample iff <0; tight iff ==0",
  "scopeStructured": [
    10,
    24
  ],
  "scopeSearch": [
    10,
    22
  ],
  "params": {
    "STEPS": 3000,
    "RESTARTS": 5,
    "SEED": 3237998212,
    "TENURE": "sqrt(n)",
    "PENALTY": 1000
  },
  "counts": {
    "totalConsidered": 8450,
    "totalScope": 1067,
    "totalHard": 1067,
    "constructions": 8320,
    "conScope": 1590,
    "conHard": 1016
  },
  "minMargin": 0,
  "minMarginInfo": {
    "n": 10,
    "margin": 0,
    "tree": 6,
    "rad": 3,
    "diam": 4,
    "delta": 1,
    "m": 19,
    "tag": "construction:singleBlowup(C6,s=4)+leaf@0",
    "source": "structured",
    "adjacencyList": [
      [
        1,
        2,
        3,
        4,
        8,
        9
      ],
      [
        0,
        2,
        3,
        4,
        8
      ],
      [
        0,
        1,
        3,
        4,
        8
      ],
      [
        0,
        1,
        2,
        4,
        8
      ],
      [
        0,
        1,
        2,
        3,
        5
      ],
      [
        4,
        6
      ],
      [
        5,
        7
      ],
      [
        6,
        8
      ],
      [
        0,
        1,
        2,
        3,
        7
      ],
      [
        0
      ]
    ]
  },
  "minMarginStructured": 0,
  "perN": [
    {
      "n": 10,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "source": "structured"
    },
    {
      "n": 11,
      "margin": 0,
      "tree": 10,
      "rad": 5,
      "diam": 6,
      "source": "structured"
    },
    {
      "n": 12,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "source": "structured"
    },
    {
      "n": 13,
      "margin": 0,
      "tree": 12,
      "rad": 6,
      "diam": 7,
      "source": "structured"
    },
    {
      "n": 14,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "source": "structured"
    },
    {
      "n": 15,
      "margin": 0,
      "tree": 14,
      "rad": 7,
      "diam": 8,
      "source": "structured"
    },
    {
      "n": 16,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "source": "structured"
    },
    {
      "n": 17,
      "margin": 0,
      "tree": 16,
      "rad": 8,
      "diam": 9,
      "source": "structured"
    },
    {
      "n": 18,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "source": "structured"
    },
    {
      "n": 19,
      "margin": 0,
      "tree": 18,
      "rad": 9,
      "diam": 10,
      "source": "structured"
    },
    {
      "n": 20,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "source": "structured"
    },
    {
      "n": 21,
      "margin": 0,
      "tree": 20,
      "rad": 10,
      "diam": 11,
      "source": "structured"
    },
    {
      "n": 22,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "source": "structured"
    },
    {
      "n": 23,
      "margin": 0,
      "tree": 22,
      "rad": 11,
      "diam": 12,
      "source": "structured"
    },
    {
      "n": 24,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "source": "structured"
    }
  ],
  "perSearch": [
    {
      "n": 10,
      "tabuBest": 0,
      "saBest": 0
    },
    {
      "n": 11,
      "tabuBest": 0,
      "saBest": 0
    },
    {
      "n": 12,
      "tabuBest": 0,
      "saBest": 1
    },
    {
      "n": 13,
      "tabuBest": 0,
      "saBest": 2
    },
    {
      "n": 14,
      "tabuBest": 0,
      "saBest": 2
    },
    {
      "n": 15,
      "tabuBest": 0,
      "saBest": 4
    },
    {
      "n": 16,
      "tabuBest": 2,
      "saBest": 4
    },
    {
      "n": 17,
      "tabuBest": 2,
      "saBest": 3
    },
    {
      "n": 18,
      "tabuBest": 3,
      "saBest": 5
    },
    {
      "n": 19,
      "tabuBest": 5,
      "saBest": 5
    },
    {
      "n": 20,
      "tabuBest": 5,
      "saBest": 5
    },
    {
      "n": 21,
      "tabuBest": 3,
      "saBest": 3
    },
    {
      "n": 22,
      "tabuBest": 5,
      "saBest": 6
    }
  ],
  "counterexamples": [],
  "tightCount": 396,
  "tightSample": [
    {
      "n": 10,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 19,
      "tag": "construction:singleBlowup(C6,s=4)+leaf@0",
      "source": "structured",
      "adjacencyList": [
        [
          1,
          2,
          3,
          4,
          8,
          9
        ],
        [
          0,
          2,
          3,
          4,
          8
        ],
        [
          0,
          1,
          3,
          4,
          8
        ],
        [
          0,
          1,
          2,
          4,
          8
        ],
        [
          0,
          1,
          2,
          3,
          5
        ],
        [
          4,
          6
        ],
        [
          5,
          7
        ],
        [
          6,
          8
        ],
        [
          0,
          1,
          2,
          3,
          7
        ],
        [
          0
        ]
      ]
    },
    {
      "n": 10,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 19,
      "tag": "construction:singleBlowup(C6,s=4)+leaf@8",
      "source": "structured",
      "adjacencyList": [
        [
          1,
          2,
          3,
          4,
          8
        ],
        [
          0,
          2,
          3,
          4,
          8
        ],
        [
          0,
          1,
          3,
          4,
          8
        ],
        [
          0,
          1,
          2,
          4,
          8
        ],
        [
          0,
          1,
          2,
          3,
          5
        ],
        [
          4,
          6
        ],
        [
          5,
          7
        ],
        [
          6,
          8
        ],
        [
          0,
          1,
          2,
          3,
          7,
          9
        ],
        [
          8
        ]
      ]
    },
    {
      "n": 10,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 19,
      "tag": "construction:singleBlowup(C6,s=4)+leaf@4",
      "source": "structured",
      "adjacencyList": [
        [
          1,
          2,
          3,
          4,
          8
        ],
        [
          0,
          2,
          3,
          4,
          8
        ],
        [
          0,
          1,
          3,
          4,
          8
        ],
        [
          0,
          1,
          2,
          4,
          8
        ],
        [
          0,
          1,
          2,
          3,
          5,
          9
        ],
        [
          4,
          6
        ],
        [
          5,
          7
        ],
        [
          6,
          8
        ],
        [
          0,
          1,
          2,
          3,
          7
        ],
        [
          4
        ]
      ]
    },
    {
      "n": 10,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 17,
      "tag": "construction:singleBlowup(Q3,s=2)+leaf@0",
      "source": "structured",
      "adjacencyList": [
        [
          1,
          2,
          3,
          5,
          9
        ],
        [
          0,
          2,
          3,
          5
        ],
        [
          0,
          1,
          4,
          6
        ],
        [
          0,
          1,
          4,
          7
        ],
        [
          2,
          3,
          8
        ],
        [
          0,
          1,
          6,
          7
        ],
        [
          2,
          5,
          8
        ],
        [
          3,
          5,
          8
        ],
        [
          4,
          6,
          7
        ],
        [
          0
        ]
      ]
    },
    {
      "n": 10,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 17,
      "tag": "construction:singleBlowup(Q3,s=2)+leaf@8",
      "source": "structured",
      "adjacencyList": [
        [
          1,
          2,
          3,
          5
        ],
        [
          0,
          2,
          3,
          5
        ],
        [
          0,
          1,
          4,
          6
        ],
        [
          0,
          1,
          4,
          7
        ],
        [
          2,
          3,
          8
        ],
        [
          0,
          1,
          6,
          7
        ],
        [
          2,
          5,
          8
        ],
        [
          3,
          5,
          8
        ],
        [
          4,
          6,
          7,
          9
        ],
        [
          8
        ]
      ]
    },
    {
      "n": 10,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 17,
      "tag": "construction:singleBlowup(Q3,s=2)+leaf@4",
      "source": "structured",
      "adjacencyList": [
        [
          1,
          2,
          3,
          5
        ],
        [
          0,
          2,
          3,
          5
        ],
        [
          0,
          1,
          4,
          6
        ],
        [
          0,
          1,
          4,
          7
        ],
        [
          2,
          3,
          8,
          9
        ],
        [
          0,
          1,
          6,
          7
        ],
        [
          2,
          5,
          8
        ],
        [
          3,
          5,
          8
        ],
        [
          4,
          6,
          7
        ],
        [
          4
        ]
      ]
    },
    {
      "n": 10,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 17,
      "tag": "tabu:n=10",
      "source": "tabu",
      "adjacencyList": [
        [
          3,
          4,
          5,
          8
        ],
        [
          4,
          5,
          8,
          9
        ],
        [
          6,
          8,
          9
        ],
        [
          0
        ],
        [
          0,
          1,
          5,
          7
        ],
        [
          0,
          1,
          4,
          7
        ],
        [
          2,
          8,
          9
        ],
        [
          4,
          5,
          9
        ],
        [
          0,
          1,
          2,
          6
        ],
        [
          1,
          2,
          6,
          7
        ]
      ]
    },
    {
      "n": 10,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 18,
      "tag": "sa:n=10",
      "source": "sa",
      "adjacencyList": [
        [
          1,
          4,
          5
        ],
        [
          0
        ],
        [
          4,
          7,
          8,
          9
        ],
        [
          6,
          7,
          9
        ],
        [
          0,
          2,
          5,
          8
        ],
        [
          0,
          4,
          7
        ],
        [
          3,
          7,
          8,
          9
        ],
        [
          2,
          3,
          5,
          6,
          8
        ],
        [
          2,
          4,
          6,
          7,
          9
        ],
        [
          2,
          3,
          6,
          8
        ]
      ]
    },
    {
      "n": 10,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 18,
      "tag": "tabu:n=10",
      "source": "tabu",
      "adjacencyList": [
        [
          1,
          6,
          7,
          9
        ],
        [
          0,
          3,
          6,
          8,
          9
        ],
        [
          5
        ],
        [
          1,
          4,
          6,
          8
        ],
        [
          3,
          5,
          8
        ],
        [
          2,
          4,
          7
        ],
        [
          0,
          1,
          3,
          8,
          9
        ],
        [
          0,
          5,
          9
        ],
        [
          1,
          3,
          4,
          6
        ],
        [
          0,
          1,
          6,
          7
        ]
      ]
    },
    {
      "n": 10,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 18,
      "tag": "sa:n=10",
      "source": "sa",
      "adjacencyList": [
        [
          3,
          8,
          9
        ],
        [
          2
        ],
        [
          1,
          6,
          7
        ],
        [
          0,
          4,
          5,
          7,
          8
        ],
        [
          3,
          5,
          8,
          9
        ],
        [
          3,
          4,
          6,
          8,
          9
        ],
        [
          2,
          5,
          7
        ],
        [
          2,
          3,
          6,
          8
        ],
        [
          0,
          3,
          4,
          5,
          7
        ],
        [
          0,
          4,
          5
        ]
      ]
    },
    {
      "n": 10,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 16,
      "tag": "tabu:n=10",
      "source": "tabu",
      "adjacencyList": [
        [
          7
        ],
        [
          8,
          9
        ],
        [
          3
        ],
        [
          2,
          4,
          7,
          8,
          9
        ],
        [
          3,
          7,
          8,
          9
        ],
        [
          6
        ],
        [
          5,
          7,
          8,
          9
        ],
        [
          0,
          3,
          4,
          6
        ],
        [
          1,
          3,
          4,
          6,
          9
        ],
        [
          1,
          3,
          4,
          6,
          8
        ]
      ]
    },
    {
      "n": 10,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 19,
      "tag": "sa:n=10",
      "source": "sa",
      "adjacencyList": [
        [
          3,
          4,
          6,
          7,
          9
        ],
        [
          2,
          3,
          5
        ],
        [
          1
        ],
        [
          0,
          1,
          6,
          7
        ],
        [
          0,
          6,
          7,
          8,
          9
        ],
        [
          1,
          8
        ],
        [
          0,
          3,
          4,
          7,
          9
        ],
        [
          0,
          3,
          4,
          6,
          9
        ],
        [
          4,
          5,
          9
        ],
        [
          0,
          4,
          6,
          7,
          8
        ]
      ]
    },
    {
      "n": 10,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 17,
      "tag": "tabu:n=10",
      "source": "tabu",
      "adjacencyList": [
        [
          2,
          4,
          7,
          8
        ],
        [
          4,
          6,
          7
        ],
        [
          0,
          3,
          4,
          8,
          9
        ],
        [
          2
        ],
        [
          0,
          1,
          2,
          8,
          9
        ],
        [
          6,
          7
        ],
        [
          1,
          5
        ],
        [
          0,
          1,
          5,
          9
        ],
        [
          0,
          2,
          4,
          9
        ],
        [
          2,
          4,
          7,
          8
        ]
      ]
    },
    {
      "n": 10,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 16,
      "tag": "sa:n=10",
      "source": "sa",
      "adjacencyList": [
        [
          1,
          4,
          8
        ],
        [
          0,
          2,
          5,
          6,
          7
        ],
        [
          1,
          4,
          6
        ],
        [
          9
        ],
        [
          0,
          2,
          6,
          7,
          9
        ],
        [
          1,
          8
        ],
        [
          1,
          2,
          4
        ],
        [
          1,
          4,
          8
        ],
        [
          0,
          5,
          7,
          9
        ],
        [
          3,
          4,
          8
        ]
      ]
    },
    {
      "n": 10,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 15,
      "tag": "tabu:n=10",
      "source": "tabu",
      "adjacencyList": [
        [
          1,
          6,
          7
        ],
        [
          0,
          2,
          3,
          6,
          9
        ],
        [
          1,
          3,
          5,
          6,
          9
        ],
        [
          1,
          2,
          8
        ],
        [
          5
        ],
        [
          2,
          4,
          6
        ],
        [
          0,
          1,
          2,
          5,
          9
        ],
        [
          0
        ],
        [
          3
        ],
        [
          1,
          2,
          6
        ]
      ]
    },
    {
      "n": 10,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 17,
      "tag": "sa:n=10",
      "source": "sa",
      "adjacencyList": [
        [
          1,
          3,
          4,
          5
        ],
        [
          0,
          3,
          4,
          5
        ],
        [
          4,
          5,
          6,
          9
        ],
        [
          0,
          1,
          7,
          8
        ],
        [
          0,
          1,
          2,
          6,
          8
        ],
        [
          0,
          1,
          2,
          6,
          7
        ],
        [
          2,
          4,
          5
        ],
        [
          3,
          5
        ],
        [
          3,
          4
        ],
        [
          2
        ]
      ]
    },
    {
      "n": 10,
      "margin": 0,
      "tree": 8,
      "rad": 4,
      "diam": 5,
      "delta": 1,
      "m": 12,
      "tag": "construction:singleBlowup(C8,s=2)+leaf@0",
      "source": "structured",
      "adjacencyList": [
        [
          1,
          2,
          8,
          9
        ],
        [
          0,
          2,
          8
        ],
        [
          0,
          1,
          3
        ],
        [
          2,
          4
        ],
        [
          3,
          5
        ],
        [
          4,
          6
        ],
        [
          5,
          7
        ],
        [
          6,
          8
        ],
        [
          0,
          1,
          7
        ],
        [
          0
        ]
      ]
    },
    {
      "n": 10,
      "margin": 0,
      "tree": 8,
      "rad": 4,
      "diam": 5,
      "delta": 1,
      "m": 12,
      "tag": "construction:singleBlowup(C8,s=2)+leaf@8",
      "source": "structured",
      "adjacencyList": [
        [
          1,
          2,
          8
        ],
        [
          0,
          2,
          8
        ],
        [
          0,
          1,
          3
        ],
        [
          2,
          4
        ],
        [
          3,
          5
        ],
        [
          4,
          6
        ],
        [
          5,
          7
        ],
        [
          6,
          8
        ],
        [
          0,
          1,
          7,
          9
        ],
        [
          8
        ]
      ]
    },
    {
      "n": 10,
      "margin": 0,
      "tree": 8,
      "rad": 4,
      "diam": 5,
      "delta": 1,
      "m": 12,
      "tag": "construction:singleBlowup(C8,s=2)+leaf@4",
      "source": "structured",
      "adjacencyList": [
        [
          1,
          2,
          8
        ],
        [
          0,
          2,
          8
        ],
        [
          0,
          1,
          3
        ],
        [
          2,
          4
        ],
        [
          3,
          5,
          9
        ],
        [
          4,
          6
        ],
        [
          5,
          7
        ],
        [
          6,
          8
        ],
        [
          0,
          1,
          7
        ],
        [
          4
        ]
      ]
    },
    {
      "n": 11,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 21,
      "tag": "construction:circulant(m=10,[1,3])+leaf@0",
      "source": "structured",
      "adjacencyList": [
        [
          1,
          3,
          7,
          9,
          10
        ],
        [
          0,
          2,
          4,
          8
        ],
        [
          1,
          3,
          5,
          9
        ],
        [
          0,
          2,
          4,
          6
        ],
        [
          1,
          3,
          5,
          7
        ],
        [
          2,
          4,
          6,
          8
        ],
        [
          3,
          5,
          7,
          9
        ],
        [
          0,
          4,
          6,
          8
        ],
        [
          1,
          5,
          7,
          9
        ],
        [
          0,
          2,
          6,
          8
        ],
        [
          0
        ]
      ]
    },
    {
      "n": 11,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 21,
      "tag": "construction:circulant(m=10,[1,3])+leaf@9",
      "source": "structured",
      "adjacencyList": [
        [
          1,
          3,
          7,
          9
        ],
        [
          0,
          2,
          4,
          8
        ],
        [
          1,
          3,
          5,
          9
        ],
        [
          0,
          2,
          4,
          6
        ],
        [
          1,
          3,
          5,
          7
        ],
        [
          2,
          4,
          6,
          8
        ],
        [
          3,
          5,
          7,
          9
        ],
        [
          0,
          4,
          6,
          8
        ],
        [
          1,
          5,
          7,
          9
        ],
        [
          0,
          2,
          6,
          8,
          10
        ],
        [
          9
        ]
      ]
    },
    {
      "n": 11,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 21,
      "tag": "construction:circulant(m=10,[1,3])+leaf@5",
      "source": "structured",
      "adjacencyList": [
        [
          1,
          3,
          7,
          9
        ],
        [
          0,
          2,
          4,
          8
        ],
        [
          1,
          3,
          5,
          9
        ],
        [
          0,
          2,
          4,
          6
        ],
        [
          1,
          3,
          5,
          7
        ],
        [
          2,
          4,
          6,
          8,
          10
        ],
        [
          3,
          5,
          7,
          9
        ],
        [
          0,
          4,
          6,
          8
        ],
        [
          1,
          5,
          7,
          9
        ],
        [
          0,
          2,
          6,
          8
        ],
        [
          5
        ]
      ]
    },
    {
      "n": 11,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 25,
      "tag": "construction:singleBlowup(C6,s=5)+leaf@0",
      "source": "structured",
      "adjacencyList": [
        [
          1,
          2,
          3,
          4,
          5,
          9,
          10
        ],
        [
          0,
          2,
          3,
          4,
          5,
          9
        ],
        [
          0,
          1,
          3,
          4,
          5,
          9
        ],
        [
          0,
          1,
          2,
          4,
          5,
          9
        ],
        [
          0,
          1,
          2,
          3,
          5,
          9
        ],
        [
          0,
          1,
          2,
          3,
          4,
          6
        ],
        [
          5,
          7
        ],
        [
          6,
          8
        ],
        [
          7,
          9
        ],
        [
          0,
          1,
          2,
          3,
          4,
          8
        ],
        [
          0
        ]
      ]
    },
    {
      "n": 11,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 25,
      "tag": "construction:singleBlowup(C6,s=5)+leaf@9",
      "source": "structured",
      "adjacencyList": [
        [
          1,
          2,
          3,
          4,
          5,
          9
        ],
        [
          0,
          2,
          3,
          4,
          5,
          9
        ],
        [
          0,
          1,
          3,
          4,
          5,
          9
        ],
        [
          0,
          1,
          2,
          4,
          5,
          9
        ],
        [
          0,
          1,
          2,
          3,
          5,
          9
        ],
        [
          0,
          1,
          2,
          3,
          4,
          6
        ],
        [
          5,
          7
        ],
        [
          6,
          8
        ],
        [
          7,
          9
        ],
        [
          0,
          1,
          2,
          3,
          4,
          8,
          10
        ],
        [
          9
        ]
      ]
    },
    {
      "n": 11,
      "margin": 0,
      "tree": 6,
      "rad": 3,
      "diam": 4,
      "delta": 1,
      "m": 25,
      "tag": "construction:singleBlowup(C6,s=5)+leaf@5",
      "source": "structured",
      "adjacencyList": [
        [
          1,
          2,
          3,
          4,
          5,
          9
        ],
        [
          0,
          2,
          3,
          4,
          5,
          9
        ],
        [
          0,
          1,
          3,
          4,
          5,
          9
        ],
        [
          0,
          1,
          2,
          4,
          5,
          9
        ],
        [
          0,
          1,
          2,
          3,
          5,
          9
        ],
        [
          0,
          1,
          2,
          3,
          4,
          6,
          10
        ],
        [
          5,
          7
        ],
        [
          6,
          8
        ],
        [
          7,
          9
        ],
        [
          0,
          1,
          2,
          3,
          4,
          8
        ],
        [
          5
        ]
      ]
    }
  ],
  "elapsedMs": 97057
}
```
