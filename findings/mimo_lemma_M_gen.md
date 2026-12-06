# Exhaustive test of generalized Lemma M + Lemma Seg for r = 5 and r = 6

Script: `findings/test_lemma_M_gen.js` (run with `node findings/test_lemma_M_gen.js`).
Reference: `findings/rad4_ecc4_complete_proof.md` §2 (Lemma M + Lemma Seg) and
`ProofGen/Conjecture84Rad4Ecc4LemmaM.lean`.

## 1. Setup (generalization of §2)

Fix a parameter `r` (the §2 note is the case `r = 4`):

* `P = x_0 x_1 … x_{2r-2}` — an induced path on `2r - 1` vertices,
  middle `m = x_{r-1}`;
* a vertex `s` with `d(m, s) = r` (so `s ∉ P`);
* `j = d(s, P) = L + 1` with `2 ≤ j ≤ r`, hence `1 ≤ L ≤ r - 1`
  (§2 uses `L = j - 1 ∈ {1,2,3}` for `r = 4`);
* a shortest path `s = y_0 – y_1 – … – y_j`, `t = y_{j-1}`;
  `Q = t – q_1 – … – q_L` is the sub-path from `t` to `s` (so `Q` has
  `L` edges, `q_L = s`);
* `N = N(t) ∩ P ⊆ {0, …, 2r-2}` (indices in `P`);
* `H = P ∪ {t} ∪ Q`, so `|H| = 2r + L`.

`G[H]` is **fully determined** by `(L, N)`: the `P`-path edges, the edges
`t–x_i` for `i ∈ N`, `t–q_1`, and `q_a–q_{a+1}`.  There are no other edges
(`Q` is a segment of a geodesic, hence induced; `Q \ {t}` has no
`P`-neighbours by Lemma M(b)).

A **2r-tree** is an induced tree on `2r` vertices (`8` for `r = 4`,
`10` for `r = 5`, `12` for `r = 6`).  A pattern `(L, N)` **survives** if
`G[H]` contains no induced `2r`-tree — i.e. Lemma Seg's construction
yields no contradiction and an exceptional configuration must be listed.

## 2. Necessary conditions used in the enumeration

All are generalized from the (proven) Lemma M(b) of §2:

* **(C1)** `|N| ≥ 2` — (M1) applied to `P` and `t` (which is adjacent to
  `P`, so it has neither `0` nor `1` neighbours in `P`).
* **(C2)** `min N ≤ r-2` and `max N ≥ r` (i.e. `min N < r-1 < max N`,
  the middle is strictly straddled) — from the extremal-extension
  argument: no induced `P_{2r}` gives `j ≤ max N` and `j ≤ 2r-2-min N`,
  and `d(m,s) = r ≤ (r-1-max N) + j ≤ r-1` if `max N ≤ r-1` (contradiction),
  symmetrically for `min N`.
* **(C3)** for every `i ∈ N`: `|i - (r-1)| ≥ r-1-L`, equivalently
  `i ≤ L` or `i ≥ 2r-2-L` — from `r = d(m,s) ≤ d(m,x_i) + 1 + d(t,s)
  = |i-(r-1)| + 1 + L`.
  For `r = 4` this is exactly the §2 restriction
  `L=1 ⇒ N ⊆ {0,1,5,6}` and `L=2 ⇒ 3 ∉ N`; for `L = r-1` it is void.

For `r = 4` these reproduce §2 verbatim; for `r = 5, 6` they add the
new `L = 3` (and `L = 4`) restrictions, e.g. `r=5, L=3 ⇒ 4 ∉ N` and
`r=6, L=4 ⇒ 5 ∉ N`.

## 3. Method

For each `r ∈ {4,5,6}`, each `L = 1 … r-1`, and every `N ⊆ {0..2r-2}`
satisfying (C1)–(C3):

1. build the adjacency-bitmask graph `G[H]` (`|H| = 2r + L ≤ 17`);
2. enumerate **all** subsets of `H` of size `2r` (equivalently: all
   `L`-element sets of deleted vertices) and test each for being an
   induced tree (`#edges = 2r-1` and connected);
3. if none exists, record a survivor and compute the exact maximum
   induced-tree size of `H` by searching downward from `2r-1`.

The search is exhaustive — no sampling, no heuristics.

## 4. Validation at r = 4 (must reproduce the proven §2 exceptions)

| L | valid patterns | survivors |
|---|---|---|
| 1 | 9 | 1 |
| 2 | 49 | 2 |
| 3 | 98 | 0 |
| **total** | **156** | **3** |

Survivors:

```
L=1  N={0,1,5,6}            max induced tree in H = 7   (= E1)
L=2  N={1,2,4,5}            max induced tree in H = 7   (= E2)
L=2  N={0,1,2,4,5,6}        max induced tree in H = 7   (= E3)
```

This matches the proven exception list of Lemma Seg **exactly**
(`E1, E2, E3`; no more, no fewer), so the enumeration method is
validated against the formalized statement in
`Conjecture84Rad4Ecc4LemmaM.lean` (`isValidN`'s three exception clauses,
where the Lean `L : Fin 3 = j-2` corresponds to `L = j-1` here).

## 5. Results: r = 5 (induced P_9, middle x_4, d(m,s) = 5, 10-trees)

| L | valid patterns | survivors |
|---|---|---|
| 1 | 9 | 1 |
| 2 | 49 | 2 |
| 3 | 225 | 1 |
| 4 | 450 | 0 |
| **total** | **733** | **4** |

**All surviving patterns (exact):**

```
L=1  N={0,1,7,8}                 max induced tree in H = 9  (need 10)
L=2  N={1,2,6,7}                 max induced tree in H = 9  (need 10)
L=2  N={0,1,2,6,7,8}             max induced tree in H = 9  (need 10)
L=3  N={0,1,2,3,5,6,7,8}         max induced tree in H = 9  (need 10)
```

Every other one of the 733 valid `(L, N)` patterns yields an induced
10-tree inside `H`.

## 6. Results: r = 6 (induced P_11, middle x_5, d(m,s) = 6, 12-trees)

| L | valid patterns | survivors |
|---|---|---|
| 1 | 9 | 1 |
| 2 | 49 | 2 |
| 3 | 225 | 2 |
| 4 | 961 | 1 |
| 5 | 1922 | 0 |
| **total** | **3166** | **6** |

**All surviving patterns (exact):**

```
L=1  N={0,1,9,10}                     max induced tree in H = 11  (need 12)
L=2  N={1,2,8,9}                      max induced tree in H = 11  (need 12)
L=2  N={0,1,2,8,9,10}                 max induced tree in H = 11  (need 12)
L=3  N={2,3,7,8}                      max induced tree in H = 11  (need 12)
L=3  N={0,1,2,3,7,8,9,10}             max induced tree in H = 11  (need 12)
L=4  N={0,1,2,3,4,6,7,8,9,10}         max induced tree in H = 11  (need 12)
```

Every other one of the 3166 valid `(L, N)` patterns yields an induced
12-tree inside `H`.

## 7. Analysis

**Shape of the survivors.** Write `A_L = {0,…,L} ∪ {2r-2-L,…,2r-2}`
(the full set allowed by (C3)).  Then:

* For every `L ≤ r-2` the *full wing set* `N = A_L` survives, in all
  three runs (`r=4: A_1, A_2`; `r=5: A_1, A_2, A_3`; `r=6: A_1..A_4`),
  with `|A_L| = 2L+2` (so `k = 4, 6, 8, 10` as `L` grows).
* Additionally a few **near-full `k = 4` patterns** survive:
  `{1,2,2r-4,2r-3}` at `L = 2` for every `r = 4,5,6`, and
  `{2,3,2r-4,2r-3}` at `L = 3` for `r = 6`.
  (For `r = 5, L = 3` the analogous candidates `{2,3,5,6}` and
  `{2,3,6,7}` are **not** survivors — see below.)
* **No pattern survives at `L = r-1`** (there (C3) is void and `N` may be
  all of `P`): `r=4, L=3`; `r=5, L=4`; `r=6, L=5` all have 0 survivors.
* All survivors have maximum induced-tree size *exactly* `2r-1`: `H` is
  always one vertex short of a contradiction.

**Survivors are not the same as segment-construction failures.**
The §2 "odd/even maximal segments" construction needs a segment sum
`Σ ≥ 2r-1-L`.  It fails for strictly more patterns than survive: e.g.
`r = 5, L = 3, N = {2,3,5,6}` (odd sum `i_4-m+1 = 5`, even sum
`n-i_1-m = 5`, both `< 6`) — yet `H` *does* contain a 10-tree, obtained
by **dropping** the neighbours `3` and `5` from the tree's `P`-part:

```
U = {x_0,x_1,x_2} ∪ {x_6,x_7,x_8}   (each run holds exactly one t-neighbour: 2 and 6)
tree = U ∪ {t} ∪ Q   →  6 + 1 + 3 = 10 vertices, 4+2+3 = 9 edges, connected.
```

In general a tree in `H` is `Q ∪ {t} ∪ U` where every maximal run of `U`
in `P` contains **exactly one** vertex of `N ∩ U` (otherwise a cycle
`t–…–t` or a disconnected run appears); the exhaustive search covers all
such choices, including constructions the §2 segment argument misses.
Conversely, for the surviving patterns every admissible `U` is too small:
the maximum is `|U| = 2r-2-L`, giving tree size `2r-1` — matching the
computed maxima in §5–§6.

**Consequence for the generalization.**  Lemma Seg does **not** extend
unchanged: for `r = 5` there are 4 exceptional configurations and for
`r = 6` there are 6 (instead of the 3 at `r = 4`).  Any formalization of
the `r = 5, 6` cases must either list exactly the patterns above as
exceptions (each with `H`'s largest induced tree only `2r-1`) or use
additional global structure of `G` beyond `H` to close them.

## 8. Reproduction

```
node findings/test_lemma_M_gen.js
```

Output includes, for each `r` and `L`, the number of valid patterns and
survivors, every surviving `N` with its exact maximum induced-tree size,
and an automated comparison of the `r = 4` survivors against
`E1 = {0,1,5,6}` (L=1), `E2 = {1,2,4,5}` (L=2), `E3 = {0,1,2,4,5,6}`
(L=2) — `match: true`.
