# WOWII Conjecture 84 — Counterexample Hunt (rad ≥ 4 regime, Tinsel run)

**Conjecture.** For every finite simple connected graph `G` with `δ(G) > 0`,
`tree(G) ≥ 2·rad(G)/δ(G)`, where `tree(G)` is the order of a largest induced subtree
(`max |S| : G[S]` connected and acyclic), `rad(G)` the radius, `δ(G)` the minimum degree.

**This hunt.** The remaining open regime `δ(G)=1, rad(G)≥4, diam(G)≤2·rad(G)−2`,
`9≤n≤28`, with emphasis on `rad=4, diam∈{4,5,6}` — there a counterexample needs
**`tree(G)≤7`** (the conjecture needs `tree(G)≥8`). For `δ=1`: `margin = tree(G)−2·rad(G)`;
counterexample iff `margin<0`, tight iff `margin=0` (all integer arithmetic).

- Script: `hunt_r4.js` (this run) · output: `tinsel_r4_hunt.md` · seed `20261205` (mulberry32) · elapsed 0.9 s · Node `v26.14.0`
- `tree(G)` method: randomised greedy connected-induced-tree growth (witnesses) + complete
  include/exclude DFS (incremental acyclicity via rollback DSU; closed-component prune).
  “Exact” below means the DFS exhausted the search for `tree+1`; cross-checked vs brute
  force on small graphs in the self-tests and on reported tight examples with `n≤20`.
- This is numerical search, not a proof of the conjecture.

## Self-tests

```text
[selftest] tree(K5)=2 OK (brute==DFS)
[selftest] tree(K2)=2 OK (brute==DFS)
[selftest] tree(K1)=1 OK (brute==DFS)
[selftest] tree(C4)=3 OK (brute==DFS)
[selftest] tree(C5)=4 OK (brute==DFS)
[selftest] tree(C6)=5 OK (brute==DFS)
[selftest] tree(C8)=7 OK (brute==DFS)
[selftest] tree(P6)=6 OK (brute==DFS)
[selftest] tree(star5)=5 OK (brute==DFS)
[selftest] tree(Petersen=GP(5,2))=7 OK (brute==DFS)
[selftest] tree(Q3)=5 OK (brute==DFS)
[selftest] tree(K3,3)=4 OK (brute==DFS)
[selftest] tree(K12,12)=13 OK (DFS, =max part+1)
[selftest] metrics Petersen(2,2) Q4(4,4) C24(12,12) OK
[selftest] DFS decision + exact + counting == brute force on 180 random graphs n=4..10: OK
```

## Headline result

- Graphs generated (9≤n≤28, labelled duplicates included): **7327**
- Distinct graphs evaluated in the open regime (δ=1, rad≥4, diam≤2rad−2): **623**
- Out-of-regime / not distinct skipped after generation: 6398 out-of-regime, 306 labelled duplicates
- **Counterexamples found: 0**
- **Minimum margin (LB, all regime graphs with a ≥2rad witness): 0** · **minimum exact margin (among 363 exactly-computed graphs): 0**
- Exact-tree attempts on tightest candidates: 363 of 363 pool graphs (marginLB≤1, counterexample, or supplementary rad=4), 0 inconclusive (DFS node budget)

## Counterexamples (margin < 0), exactly verified

_None found in the rad≥4 open regime for 9≤n≤28 in this hunt._

## Rad=4 focus (diam 4/5/6 — a counterexample needs tree≤7)

| rad | diam | distinct regime graphs | min marginLB | exact graphs | min exact margin | counterexamples |
|---|---|---|---|---|---|---|
| 4 | 5 | 268 | 0 | 139 | 0 | 0 |
| 4 | 6 | 43 | 1 | 43 | 1 | 0 |
| 5 | 6 | 174 | 0 | 84 | 0 | 0 |
| 5 | 7 | 1 | 2 | 0 | — | 0 |
| 5 | 8 | 3 | 2 | 0 | — | 0 |
| 6 | 7 | 81 | 0 | 49 | 0 | 0 |
| 7 | 8 | 11 | 0 | 6 | 0 | 0 |
| 8 | 9 | 8 | 0 | 8 | 0 | 0 |
| 9 | 10 | 7 | 0 | 7 | 0 | 0 |
| 10 | 11 | 6 | 0 | 6 | 0 | 0 |
| 11 | 12 | 8 | 0 | 8 | 0 | 0 |
| 12 | 13 | 6 | 0 | 6 | 0 | 0 |
| 13 | 14 | 7 | 0 | 7 | 0 | 0 |

**Note on rad=4, diam=4 (vacuous for δ=1).** The table has no (4,4) row, and none can exist:
if `l` is a leaf with neighbour `v` and `H=G−l`, then `ecc_G(l)=1+ecc_H(v)` and
`ecc_G(v)=ecc_H(v)`. So `diam(G)=4` forces `ecc_H(v)≤3`, hence `rad(G)≤ecc_G(v)≤3`.
Thus for δ=1, rad=4 implies diam≥5; the live focus cases are diam=5 and diam=6 above.

Out-of-regime generated graphs by first failing condition: disconnected 918, δ≠1 0, rad<4 3903, diam>2rad−2 (already-proven regime) 1577.

## Min margin per n (distinct in-regime graphs)

| n | regime graphs | min marginLB | exact graphs | min exact margin |
|---|---|---|---|---|
| 9 | 3 | 0 | 3 | 0 |
| 10 | 15 | 0 | 15 | 0 |
| 11 | 30 | 0 | 30 | 0 |
| 12 | 61 | 0 | 61 | 0 |
| 13 | 68 | 0 | 50 | 0 |
| 14 | 68 | 0 | 41 | 0 |
| 15 | 63 | 0 | 39 | 0 |
| 16 | 49 | 0 | 25 | 0 |
| 17 | 37 | 0 | 17 | 0 |
| 18 | 23 | 0 | 15 | 0 |
| 19 | 20 | 0 | 9 | 0 |
| 20 | 14 | 0 | 8 | 0 |
| 21 | 23 | 0 | 7 | 0 |
| 22 | 15 | 0 | 5 | 0 |
| 23 | 20 | 0 | 6 | 0 |
| 24 | 16 | 0 | 6 | 0 |
| 25 | 31 | 0 | 8 | 0 |
| 26 | 17 | 1 | 4 | 1 |
| 27 | 27 | 0 | 7 | 0 |
| 28 | 23 | 1 | 7 | 1 |

## By family

| family | generated | distinct in-regime | min marginLB | exact graphs | min exact margin |
|---|---|---|---|---|---|
| barbell+leaf | 2307 | 10 | 1 | 10 | 1 |
| blowup+leaf | 584 | 330 | 0 | 225 | 0 |
| cartesian+leaf | 52 | 16 | 2 | 4 | 3 |
| circulant+leaf | 440 | 154 | 0 | 48 | 0 |
| cycle+leaf | 20 | 20 | 0 | 20 | 0 |
| cycle-chords+leaf | 222 | 18 | 0 | 14 | 0 |
| hypercube+leaf | 3 | 1 | 2 | 0 | — |
| multipartite+leaf | 1244 | 0 | — | 0 | — |
| petersen-like+leaf | 34 | 27 | 1 | 3 | 1 |
| random+leaf | 2400 | 31 | 2 | 29 | 2 |
| tabuSA | 21 | 16 | 0 | 10 | 0 |

## Tabu / SA (initialised on rad=4 graphs)

Moves: single-edge toggles. Energy penalises δ≠1, rad≠4, diam>2rad−2, disconnected;
feasible (rad=4) energy = `100 + 20·(h−8) + 4·ln(1+count8) − 0.002·m`, where `h` is the
greedy induced-tree lower bound and `count8` counts 8-vertex induced trees (capped DFS).
Tabu: best-of-12 sampled toggles, tenure≈√(n choose 2), aspiration. SA: Metropolis, T 25→0.05.

| n | method | seed | evals | bestE | h | count8proxy | rad | diam | m |
|---|---|---|---|---|---|---|---|---|---|
| 9 | tabu | seedC8blowup(clique,sizes=1,1,1,1,1,1,1,1) | 2676 | 108.30 | 8 | 7 | 4 | 5 | 9 |
| 9 | sa | seedC8blowup(independent,sizes=1,1,1,1,1,1,1,1) | 900 | 108.30 | 8 | 7 | 4 | 5 | 9 |
| 10 | tabu | seedC8blowup(clique,sizes=2,1,1,1,1,1,1,1) | 2703 | 108.29 | 8 | 7 | 4 | 5 | 12 |
| 10 | sa | seedC8blowup(independent,sizes=2,1,1,1,1,1,1,1) | 900 | 110.53 | 8 | 13 | 4 | 5 | 12 |
| 12 | tabu | seedC8blowup(clique,sizes=2,2,1,1,2,1,1,1) | 2747 | 112.84 | 8 | 24 | 4 | 5 | 19 |
| 12 | sa | seedC8blowup(independent,sizes=2,2,1,1,2,1,1,1) | 900 | 134.30 | 9 | 35 | 4 | 5 | 17 |
| 14 | tabu | seedC8blowup(clique,sizes=2,2,2,1,2,2,1,1) | 2541 | 117.52 | 8 | 80 | 4 | 5 | 27 |
| 14 | sa | seedC8blowup(independent,sizes=2,2,2,1,2,2,1,1) | 800 | 131.29 | 9 | 16 | 4 | 5 | 21 |
| 16 | tabu | seedC8blowup(clique,sizes=2,2,2,2,2,2,2,1) | 2249 | 122.12 | 8 | 256 | 4 | 5 | 36 |
| 16 | sa | seedC8blowup(independent,sizes=2,2,2,2,2,2,2,1) | 700 | 170.34 | 10 | 2000 | 4 | 5 | 31 |
| 17 | tabu | seedC8blowup(clique,sizes=2,2,2,2,2,2,2,2) | 2246 | 124.35 | 8 | 448 | 4 | 5 | 41 |
| 17 | sa | seedC8blowup(independent,sizes=2,2,2,2,2,2,2,2) | 700 | 170.34 | 10 | 2000 | 4 | 5 | 34 |
| 17 | tabu | seedQ4+leaf | 2255 | 170.34 | 10 | 2000 | 4 | 5 | 33 |
| 18 | tabu | seedC8blowup(clique,sizes=3,2,2,2,2,2,2,2) | 2032 | 124.33 | 8 | 448 | 4 | 5 | 47 |
| 18 | sa | seedC8blowup(independent,sizes=3,2,2,2,2,2,2,2) | 600 | 190.32 | 11 | 2000 | 4 | 5 | 44 |
| 20 | tabu | seedC8blowup(clique,sizes=3,3,2,2,3,2,2,2) | 1592 | 127.15 | 8 | 912 | 4 | 5 | 60 |
| 20 | sa | seedC8blowup(independent,sizes=3,3,2,2,3,2,2,2) | 500 | 190.30 | 11 | 2000 | 4 | 5 | 53 |
| 22 | tabu | seedC8blowup(clique,sizes=3,3,3,2,3,3,2,2) | 1131 | 129.92 | 8 | 1836 | 4 | 5 | 74 |
| 22 | sa | seedC8blowup(independent,sizes=3,3,3,2,3,3,2,2) | 350 | 190.27 | 11 | 2000 | 4 | 5 | 66 |
| 24 | tabu | seedC8blowup(clique,sizes=3,3,3,3,3,3,3,2) | 1151 | 130.23 | 8 | 2000 | 4 | 5 | 89 |
| 24 | sa | seedC8blowup(independent,sizes=3,3,3,3,3,3,3,2) | 350 | 190.27 | 11 | 2000 | 4 | 5 | 67 |

## Tightest rad=4 graphs (exact margin 0 means tree=8, the conjecture bound for rad=4)

Exactly-computed tight (margin 0) rad=4 graphs: **44**. Best exact exemplar per diameter follows (independent brute-force recheck when n≤20).

### n=12 tree=9 margin=1 rad=4 diam=6 δ=1 m=15 — mixedBarbell(cycle8,t=0,cliqueJoin3)+leaf@8

Witness induced tree (9 vertices): `[0, 1, 2, 3, 5, 6, 7, 8, 11]` · recheck: brute-force tree=9 OK

```text
0: [1, 7, 8, 9, 10]
1: [0, 2]
2: [1, 3]
3: [2, 4]
4: [3, 5]
5: [4, 6]
6: [5, 7]
7: [0, 6]
8: [0, 9, 10, 11]
9: [0, 8, 10]
10: [0, 8, 9]
11: [8]
```

### n=9 tree=8 margin=0 rad=4 diam=5 δ=1 m=9 — C8+leaf@0

Witness induced tree (8 vertices): `[0, 1, 2, 4, 5, 6, 7, 8]` · recheck: brute-force tree=8 OK

```text
0: [1, 7, 8]
1: [0, 2]
2: [1, 3]
3: [2, 4]
4: [3, 5]
5: [4, 6]
6: [5, 7]
7: [0, 6]
8: [0]
```

## Reproducibility

```powershell
node hunt_r4.js
```

Seed `20261205`; structured greedy trials 160/graph (stopAt 2rad+2), DFS budget 2,000,000 nodes/graph;
exact attempts on tight candidates, 2,500,000 nodes per size level; tabu/SA as tabled above.
Elapsed 0.9 s wall. No external dependencies.

## Machine-readable summary (JSON)

```json
{
  "conjecture": "tree(G) >= 2*rad(G)/delta(G); delta=1 => tree(G) >= 2*rad(G)",
  "treeDefinition": "order of largest induced subtree (connected+acyclic); greedy witnesses + exact DFS, brute-force cross-checks",
  "regime": "connected, 9<=n<=28, delta=1, rad>=4, diam<=2*rad-2 (focus rad=4, diam 4/5/6, counterex. needs tree<=7)",
  "generated": 7327,
  "distinctInRegime": 623,
  "outOfRegime": 6398,
  "duplicates": 306,
  "minMarginLB": 0,
  "minExactMargin": 0,
  "exactGraphs": 363,
  "counterexamples": [],
  "rad4ByDiam": [
    {
      "diam": 4,
      "distinct": 0,
      "exactGraphs": 0,
      "minExactMargin": null,
      "counterexamples": 0
    },
    {
      "diam": 5,
      "distinct": 268,
      "exactGraphs": 139,
      "minExactMargin": 0,
      "counterexamples": 0
    },
    {
      "diam": 6,
      "distinct": 43,
      "exactGraphs": 43,
      "minExactMargin": 1,
      "counterexamples": 0
    }
  ],
  "tightRad4Exemplars": [
    {
      "n": 12,
      "tree": 9,
      "margin": 1,
      "rad": 4,
      "diam": 6,
      "delta": 1,
      "m": 15,
      "witness": [
        0,
        1,
        2,
        3,
        5,
        6,
        7,
        8,
        11
      ],
      "tag": "mixedBarbell(cycle8,t=0,cliqueJoin3)+leaf@8",
      "adjacencyList": [
        [
          1,
          7,
          8,
          9,
          10
        ],
        [
          0,
          2
        ],
        [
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
          0,
          6
        ],
        [
          0,
          9,
          10,
          11
        ],
        [
          0,
          8,
          10
        ],
        [
          0,
          8,
          9
        ],
        [
          8
        ]
      ]
    },
    {
      "n": 9,
      "tree": 8,
      "margin": 0,
      "rad": 4,
      "diam": 5,
      "delta": 1,
      "m": 9,
      "witness": [
        0,
        1,
        2,
        4,
        5,
        6,
        7,
        8
      ],
      "tag": "C8+leaf@0",
      "adjacencyList": [
        [
          1,
          7,
          8
        ],
        [
          0,
          2
        ],
        [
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
          0,
          6
        ],
        [
          0
        ]
      ]
    }
  ]
}
```
