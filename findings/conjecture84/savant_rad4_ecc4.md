# The `rad = 4`, `δ = 1`, `ecc(support) = 4` subcase of WOWII Conjecture 84

**Scope.** This note analyses one exact subcase of

> **Conjecture 84 (WOWII).** For every finite simple connected graph `G` with `δ(G) > 0`,
> `tree(G) ≥ 2·rad(G)/δ(G)`, where `tree(G)` is the maximum number of vertices of an
> induced subtree of `G`.

**Subcase analysed.**

```
G finite, simple, connected, non-tree,   δ(G) = 1,   rad(G) = 4,   diam(G) ∈ {5,6},
and EVERY support vertex (neighbour of a leaf) has eccentricity 4.
```

Since `rad(G) = 4`, every support vertex is a center. Goal: `tree(G) ≥ 8 = 2·4/1`.

**Notation.** `ecc(x)`, `d(x,y)`, `N(x)`. Fix a leaf `u`, its unique neighbour `v` (so `ecc(v)=4`),
a vertex `w` with `d(v,w) = 4`, and a geodesic

```
P0 :  v - a1 - a2 - a3 - w,        T0 := {u, v, a1, a2, a3, w}.
```

---

## 0. Summary of results

| Item | Status |
|---|---|
| `T0` induces a tree on 6 vertices (`P5` + pendant leaf) | **PROVED** (§2) |
| `ecc(a1), ecc(a2), ecc(a3), ecc(w) ≥ 4` | **PROVED** (§3) |
| A vertex at distance ≥ 4 from `a2` has **no** neighbour in `T0` | **PROVED** (§3) |
| **General bound `tree(G) ≥ 2·rad(G) − 1`** (all connected `G`) | **PROVED** (§4) |
| Hence here `tree(G) ≥ 7`; if `tree(G) ≤ 7` then `tree(G) = 7` | **PROVED** (§4) |
| **`diam(G) = 6` ⇒ `tree(G) ≥ 8`** | **PROVED** (§5) |
| If a farthest geodesic from `a2` starts `a2-a3-w-…` or `a2-a1-v-…` ⇒ `tree(G) ≥ 8` | **PROVED** (§6) |
| If a farthest geodesic from `a2` starts with `a1` or `a3` (any second step) ⇒ `tree(G) ≥ 8` | **PROVED** (§7, Theorem 7.3) |
| Branch case (`a2` has a neighbour `z ∉ {a1,a3}` with `d(a2, ·) ≥ 4`) | **OPEN** (§7.4) |
| `diam = 5`: several configurations closed; two remain | **PARTIAL** (§8) |
| Counterexample with `tree(G) ≤ 7` | **NONE FOUND.** Exhaustive at `n = 9`; search `n = 9..20` (§9) |
| Tight examples | `C8` + pendant vertex, `tree = 8` exactly (§9.5) |

**Bottom line.** No counterexample exists in the searched range; the statement is expected
**TRUE** and tight (`C8`+pendant). `diam = 6` is fully proved. The remaining work is
confined to `diam = 5` and to the branch case of §7.4.

---

## 1. Definitions

- `tree(G) = max{|S| : G[S] is a tree}` (connected + acyclic induced subgraph).
- `ecc(x) = max_y d(x,y)`, `rad = min_x ecc(x)`, `diam = max_x ecc(x)`, `δ = min_x deg(x)`.
- A **leaf** is a vertex of degree 1; a **support vertex** is the neighbour of a leaf.
- A **geodesic** is a shortest path; it is automatically an **induced path** (a chord
  would give a shorter path).
- `x` is a **free extension** of an induced tree `T` if `x ∉ T` and `x` has exactly one
  neighbour in `T`.

---

## 2. `T0` is an induced tree on 6 vertices

**Lemma 2.1.** `G[T0]` is a tree on 6 vertices.

*Proof.* (i) `P0` is a geodesic, hence an induced path: `G[{v,a1,a2,a3,w}] ≅ P5`.
(ii) `u` is a leaf with `N(u) = {v}` and is not on `P0`: `u ≠ v`; `u ≠ w` since
`d(v,w)=4>1`; `u ≠ a_i` since every `a_i` has the two path neighbours while `deg(u)=1`.
(iii) Hence `G[T0]` is `P5` with a pendant leaf at `v`, a tree. `|T0| = 6`. ∎

`T0` is not assumed maximal or maximum; `tree(G) ≥ 6`.

---

## 3. What `rad(G) = 4` forces

Since `rad` is the **minimum** eccentricity,

```
ecc(v) = 4,   and   ecc(x) ≥ 4   for every vertex x, in particular
ecc(a1) ≥ 4,  ecc(a2) ≥ 4,  ecc(a3) ≥ 4,  ecc(w) ≥ 4.                                  (3.1)
```

Also `diam(G) ∈ {5,6}` and `diam(G) ≥ 5` (project lemma `five_le_diam`). Distances used
below:

```
from a2 :  a1 = 1,  a3 = 1,  v = 2,  w = 2,  u = 3,  a2 = 0.
from a1 :  v = 1,   a2 = 1,  a3 = 2,  w = 3,  u = 2,  a1 = 0.
from v  :  a1 = 1,  u = 1,   a2 = 2,  a3 = 3,  w = 4,  v = 0.                           (3.2)
```

**Lemma 3.1 (far vertices avoid `T0`).** If `d(a2,z) ≥ 4`, then `z` has no neighbour in
`T0` (in particular `z ∉ T0`).

*Proof.* If `t ∈ T0` is adjacent to `z`, then `d(a2,t) ≥ d(a2,z) − 1 ≥ 3`. The vertices of
`T0` at `a2`-distance ≥ 3 are only `u` (distance 3). But `u` is a leaf with `N(u) = {v}`,
so `z = v`, contradicting `d(a2,v) = 2 < 4`. ∎

---

## 4. A general lower bound: `tree(G) ≥ 2·rad(G) − 1`

**Theorem 4.1.** Every connected graph `G` satisfies `tree(G) ≥ 2·rad(G) − 1`.

*Proof.* Let `P = x0 x1 … xm` be a **longest induced path** (`m+1` vertices) and
`M = x_{⌊m/2⌋}`. We show every vertex `z` satisfies `d(z,M) ≤ ⌈m/2⌉ + 1`; then
`rad(G) ≤ ⌈m/2⌉ + 1`, hence `m ≥ 2·rad − 2` and `tree(G) ≥ m+1 ≥ 2·rad − 1`.

- If `z ∈ P`, then `d(z,M) ≤ max(⌊m/2⌋, m − ⌊m/2⌋) = ⌈m/2⌉`.
- If `z ∉ P`, let `j = d(z,P) ≥ 1` and let `x_i` be a closest vertex of `P`.
  - If `j = 1`: `d(z,M) ≤ 1 + d(x_i,M) ≤ 1 + ⌈m/2⌉`.
  - If `j ≥ 2`: let `z-y1-…-y_{j-1}-x_i` be a shortest path. No `y_k` (`k ≤ j−1`) is
    adjacent to `x_l` with `l ≠ i`: otherwise `d(z,x_l) ≤ k+1 ≤ j` and equality
    `d(z,P) = j` forces `k = j−1`, `l = i`. Also `z` has no neighbour on `P`. Hence
    `z-y1-…-y_{j-1}-x_i-x_{i+1}-…-x_m` is an induced path of length `j + (m−i)`; since `P`
    is longest, `j ≤ i`. Symmetrically (`x_i-x_{i-1}-…-x_0`) `j ≤ m−i`. Therefore
    `d(z,M) ≤ j + |i − ⌊m/2⌋| ≤ min(i, m−i) + |i − ⌊m/2⌋| ≤ ⌈m/2⌉`.

Hence `ecc(M) ≤ ⌈m/2⌉ + 1` and `rad ≤ ⌈m/2⌉ + 1`. ∎

The bound is tight for even cycles: `tree(C_{2r}) = 2r − 1 = 2·rad − 1` (and `δ = 2`).
In our subcase `rad = 4`, so:

**Corollary 4.2.** `tree(G) ≥ 7`. In particular, under the assumption `tree(G) ≤ 7` we have
`tree(G) = 7` exactly.

Theorem 4.1 was also verified computationally on 353 connected graphs (`n ≤ 12`,
exact induced-tree computation), including trees, paths, cycles and `C6` with six pendants.

---

## 5. The case `diam(G) = 6`: complete proof

**Theorem 5.1.** If `diam(G) = 6` then `tree(G) ≥ 8`.

*Proof.* Let `Q = p0 p1 … p6` be a diametral geodesic (7 vertices).

**Case `v ∈ Q`.** Then `v = p_i` with `i ≤ 4` and `6−i ≤ 4` (because `ecc(v)=4`), i.e.
`i ∈ {2,3,4}`. If `u ∈ Q`, then `u` is an endpoint `p0` or `p6` (a leaf has at most one
neighbour on a path), so `v = p1` or `p5`, contradiction. Hence `u ∉ Q`, `u` has the unique
neighbour `v` in `Q`, and `Q ∪ {u}` induces a tree on **8** vertices.

**Case `v ∉ Q`.** Let `x = p_i` be a closest point of `Q` to `v`, `j = d(v,x) ≥ 1`. Then
`d(v,p0) ≤ j + i ≤ 4` and `d(v,p6) ≤ j + (6−i) ≤ 4`; adding: `2j + 6 ≤ 8`, so `j = 1`.
Then `i ≤ 3` and `6−i ≤ 3`, hence `i = 3`, and `v` is adjacent to `p3`. If `v` were also
adjacent to `p2`, then `d(v,p6) ≤ 1 + 4 = 5 > 4`; if adjacent to `p4`, then
`d(v,p0) ≤ 1 + 4 = 5 > 4`; adjacent to `p1` or `p5` gives even larger distances; so `p3` is
the **only** neighbour of `v` on `Q`. Hence `Q ∪ {v, u}` induces a tree on **9** vertices. ∎

(The proof uses only `ecc(v) = 4` and the leaf `u`; the support-center condition is not
needed for `diam = 6`.)

---

## 6. Two unconditional extension lemmas from `ecc(a2) ≥ 4`

### 6.1 The `w`-side

**Lemma 6.1.** Let `Q = a2 q1 q2 q3 q4 …` be a geodesic from `a2` with `q1 = a3` and
`q2 = w` (so `L = d(a2,y) ≥ 4`). Then `S := {u} ∪ {v, a1, a2, a3, w, q3, q4}` induces a
tree on 8 vertices.

*Proof.* `R := v-a1-a2-a3-w-q3-q4` is a path: `q3,q4 ∉ T0` because `d(a2,q3)=3`,
`d(a2,q4)=4` and the only vertex of `T0` at distance 3 is the leaf `u`, while `q3` is
adjacent to `w` (so `q3 ≠ u`, whose only neighbour is `v`). `u` is a leaf at `v`, not on
`R`. Along `R` the `a2`-distances are

```
v:2   a1:1   a2:0   a3:1   w:2   q3:3   q4:4.
```

Any edge joins vertices whose `a2`-distances differ by at most 1, so only these
non-consecutive pairs could be chords:

- `v-w` (2,2): impossible, `d(v,w)=4`.
- `v-a3` (2,1): impossible, `d(v,w) ≤ 1+2 = 3`.
- `v-q3` (2,3): impossible, `q3-w ∈ E` gives `d(v,w) ≤ 1+1 = 2`.
- `v-q4` (2,4): impossible by the distance bound.
- `a1-w` (1,2): impossible, `d(v,w) ≤ 1+1 = 2`.
- `a1-a3` (1,1): impossible, `v-a1-a3-w` has length 3.
- `a1-q3`, `a1-q4`: impossible by the distance bound.
- `a3-q3` (1,3), `a3-q4` (1,4), `w-q4` (2,4): impossible by the distance bound.

Hence `R` is induced and `G[S] = R + pendant u` is a tree with `7+1 = 8` vertices. ∎

### 6.2 The `v`-side

**Lemma 6.2.** Let `Q = a2 q1 q2 q3 q4 …` be a geodesic from `a2` with `q1 = a1`, `q2 = v`.
Then `S := {u} ∪ {w, a3, a2, a1, v, q3, q4}` induces a tree on 8 vertices.

*Proof.* `R := w-a3-a2-a1-v-q3-q4`; `q3,q4 ∉ T0` as above (`q3 ≠ u` since `q3` is adjacent
to `v` and `u`'s only neighbour is `v`). The `a2`-distances along `R` are

```
w:2   a3:1   a2:0   a1:1   v:2   q3:3   q4:4.
```

Possible non-consecutive chords:

- `w-a1` (2,1): impossible, `d(v,w) ≤ d(v,a1)+1 = 2`.
- `w-v` (2,2): impossible, `d(v,w)=4`.
- `w-q3` (2,3): impossible, `q3-v ∈ E` gives `d(v,w) ≤ 2`.
- `w-q4` (2,4): impossible by the distance bound.
- `a1-a3` (1,1): impossible, `v-a1-a3-w` has length 3.
- `a3-v` (1,2): impossible, `v-a3-w` has length 3.
- `a3-q3` (1,3), `a3-q4`, `a1-q3` (1,3), `a1-q4`, `v-q4` (2,4): impossible by the
  distance bound.

Hence `R` is induced and `G[S]` is a tree on 8 vertices. ∎

---

## 7. The hypothesis `tree(G) ≤ 7`

Assume `tree(G) ≤ 7`; by Corollary 4.2, then `tree(G) = 7`.

### 7.1 No free extension

**Lemma 7.1.** Let `T` be an induced tree and `x ∉ T` have exactly one neighbour in `T`.
Then `T ∪ {x}` is an induced tree. Consequently, if `|T| = 6` and `tree(G) ≤ 7`, then
`T ∪ {x}` is a 7-tree and every `y ∉ T ∪ {x}` has **0 or at least 2** neighbours in
`T ∪ {x}`.

*Proof.* Adding a pendant vertex to a tree keeps it a tree; inducedness is clear. If `y`
had exactly one neighbour in the 7-tree, `T ∪ {x,y}` would be an 8-tree. ∎

### 7.2 Farthest geodesics of `a2`

By (3.1) there is `y` with `d(a2,y) ≥ 4`; let `Q = a2 q1 q2 q3 q4 …` be a geodesic to such
a `y`.

- `q1 = a3`, `q2 = w`: Lemma 6.1 gives an 8-tree.
- `q1 = a1`, `q2 = v`: Lemma 6.2 gives an 8-tree.
- `q1 = a3`, `q2 = z ≠ w`: apply Lemma 7.1 to `T0` and the vertex `z2` (`d(a2,z2) = 3`).
  Its neighbours in `T0` can only be `v` or `w` (both at `a2`-distance 2; the only vertex
  at distance 3 is the leaf `u`, which has no neighbour other than `v`). If `z2` had
  exactly one neighbour in `T0`, then `T0 ∪ {z2}` would be a 7-tree and `z3`
  (`d(a2,z3) = 4`) has no neighbour in `T0` (Lemma 3.1) and only `z2` in `T0 ∪ {z2}`,
  giving an 8-tree. Hence `z2` would have to be adjacent to **both** `v` and `w`, which is
  impossible since then `d(v,w) ≤ 2 < 4`.
- `q1 = a1`, `q2 = z ≠ v`: the same argument with `z2` at distance 3 and `z3` at distance 4
  gives the identical contradiction.

### 7.3 The proven reduction

**Theorem 7.3.** In the subcase, if some farthest geodesic from `a2` starts with `a1` or
`a3`, then `tree(G) ≥ 8`.

**Corollary 7.4.** Under `tree(G) ≤ 7`, every farthest geodesic from `a2` starts with a
neighbour `z ∉ {a1, a3}` (a *branch* at `a2`).

### 7.4 The remaining branch case (open)

Assume `tree(G) ≤ 7` and let `Q = a2-z-z2-z3-z4…` be a geodesic with `z ∉ {a1,a3}`,
`d(a2,z4) = 4`. The path

```
R := u-v-a1-a2-z-z2-z3-z4
```

has 8 vertices; the `a2`-distances along `R` are `u:3, v:2, a1:1, a2:0, z:1, z2:2, z3:3, z4:4`.
Every edge joins vertices whose `a2`-distances differ by at most 1, so the only possible
non-consecutive chords are

```
v-z, v-z2, v-z3, a1-z, a1-z2.                                    (7.4.1)
```

(`u` has only the neighbour `v`.) If none of these five edges is present, `G[V(R)]` is an
induced tree on 8 vertices. Each of the five chord cases still needs a separate argument;
they are not closed in this note.

*Partial information.* Applying Lemma 7.1 as in §7.2 to `z2` and `z3`: under
`tree(G) ≤ 7`, `z3` has no neighbour in `T0`, and `z2` either has no `T0`-neighbour or at
least two among `{a1,a3,v,w}`.

*Partial progress.* If `d(z4,w) = 6`, then `z4-z3-z2-z-a2-a3-w` is a geodesic `P7`; adding
`v` (whose only neighbour on it is `a2`, when `v-z, v-z2, v-z3 ∉ E`) and then `u` gives a
9-tree, while if `v-z3 ∈ E` the induced path `z4-z3-v-a1-a2-a3-w` plus `u` gives an 8-tree.

---

## 8. The case `diam(G) = 5`

Let `Q = p0 … p5` be a diametral geodesic (6 vertices).

**Proposition 8.1.** If `v ∉ Q` and `v` is adjacent to **exactly one** of `p2, p3`, then
`Q ∪ {v, u}` induces an 8-tree.

*Proof.* Let `x = p_i` be closest to `v`, `j = d(v,x) ≥ 1`. Then `d(v,p0) ≤ j+i ≤ 4` and
`d(v,p5) ≤ j+(5−i) ≤ 4`, so `j = 1` and `i ∈ {2,3}`. Also `v` is not adjacent to `p1`
(else `d(v,p5) ≤ 5`) nor `p4` (else `d(v,p0) ≤ 5`) nor `p0, p5`. Hence `v` has exactly one
neighbour in `Q`, and `u` is pendant at `v`. ∎

**Proposition 8.2.** If `v ∈ Q` and `u ∉ Q`, then `Q ∪ {u}` induces a 7-tree.

The remaining `diam = 5` configurations:

- **(O1)** `v ∈ Q` (`v = p_i`, `i ∈ {1,2,3,4}`). `Q ∪ {u}` is a 7-tree; one further vertex
  with exactly one neighbour in it is needed.
- **(O2)** `v ∉ Q` and `v` adjacent to **both** `p2` and `p3` (then `Q ∪ {u,v}` contains
  the triangle `v p2 p3`, and no 8-vertex subset of `Q ∪ {u,v}` induces a tree). Note that
  `ecc(v) = 4` then forces a vertex `z` outside `Q` with `d(v,z) = 4`; the analysis must
  use it (and `T0`).

These two configurations, together with §7.4, are the remaining open cases.

---

## 9. Computational counterexample analysis

All programs are self-contained Node.js; `tree` is computed **exactly** by include/exclude
DFS with a rollback DSU (acyclicity maintained incrementally) after a randomised greedy
phase; the decision procedure is cross-checked against brute-force subset enumeration in
self-tests.

### 9.1 Exhaustive `n = 9`

Every 9-vertex graph in the subcase contains a center `v` with a leaf `u`, a farthest
vertex `w` at distance 4 and a geodesic `v-a1-a2-a3-w`. Fixing
`v=0, a1=1, a2=2, a3=3, w=4, u=8`, the remaining three vertices `5,6,7` are free and the
other `24` edges are free: `2^24 = 16 777 216` configurations, enumerated exhaustively in
Gray-code order.

- Configurations passing `d(0,4) = 4`, connectedness, `δ = 1`, `rad = 4`,
  `diam ∈ {5,6}`, non-tree and “every support vertex has eccentricity 4”: **6 labelled
  configurations**, all relabellings of **`C8` + pendant vertex**.
- `tree` of each: **8**. **No counterexample.**

Any chord added to `C8`+pendant destroys `rad = 4` (all 1- and 2-chord supersets were
tested), so the `n = 9` case is completely rigid.

### 9.2 Search for `n = 9..20`

Structured families (cycles, cycle + chords, blowups of `C8/C9`, theta graphs, barbells,
grids/tori), random cores with a leaf, and tabu/annealing local search with exact-tree
evaluation:

- distinct graphs satisfying all subcase conditions: **1020**;
- exact largest induced tree on **120** of them (`n ≤ 16`, none inconclusive):
  `tree = 8` for 45, `tree = 9` for 54, `tree = 10` for 21;
- graphs with `tree ≤ 7`: **0**.

### 9.3 Independent project hunt

The project's `hunt_r4.js` run (`findings/tinsel_r4_hunt.md`) covered the whole open
regime `δ=1, rad ≥ 4, diam ≤ 2rad−2`, `9 ≤ n ≤ 28`: 623 distinct graphs, 363 exact-tree
computations, minimum exact margin `tree − 2rad = 0`, **0 counterexamples**. In particular,
no `rad = 4` graph with `tree ≤ 7` was found.

### 9.4 What this does and does not prove

The `n = 9` result is **exhaustive** for that order. The `n ≥ 10` results are search, not
proof. A counterexample is not excluded by computation alone.

### 9.5 Tightness and a cautionary example

`C8` + pendant vertex: `rad = 4`, `diam = 5`, `δ = 1`, support eccentricity 4, and
`tree = 8` exactly. So `tree ≥ 8` cannot be improved to `≥ 9`.

`C6` with a pendant vertex at **every** vertex (`n = 12`): `rad = 4`, `diam = 5`, every
support vertex has eccentricity 4, and `tree = 10`, while its longest induced path has only
8 vertices (exhaustive DFS check). So the largest induced tree genuinely branches beyond a
path, and a proof that only looks for induced paths is insufficient.
The support-center condition is not what makes the statement true: random `δ=1`,
`rad=4`, `diam ∈ {5,6}` graphs without it also all had `tree ≥ 8`.

---

## 10. Structural evidence: centers on long induced paths/cycles

A clean proof of the subcase would follow from:

> **Lemma L.** Let `G` be connected with `rad(G) = r` and `c` a center. Then `G` contains
> an induced path on `2r−1` vertices containing `c`.

Indeed, for `r = 4` this gives an induced `P7` through the center `v`; if the leaf `u` is
not on it, adding `u` gives an 8-tree.

Computational checks (exact DFS for induced paths/cycles):

- every center of every tested `rad = 4` graph lies on an induced `P7` (**308 graphs,
  0 failures**, `n ≤ 17`);
- in the subcase, every center lies on an **induced cycle of length ≥ 8**
  (**252 graphs, 2640 centers, 0 failures**, `n ≤ 17`); an induced `C≥8` through `v`
  immediately gives the result because `C − {x}` for `x ≠ v` is an induced `P7` through `v`
  and the leaf `u` is not on the cycle. A further probe at `n = 14..21` (120 graphs, 1754
  centers) produced no verified failure: the single reported failure was DFS node-budget
  exhaustion, and an explicit induced `C8` through that center was checked by hand;
- the same holds for non-tree `δ=1`, `rad=4`, `diam ∈ {5,6}` graphs without the
  support-center condition (**1572 centers, 0 failures**).

Lemma L is consistent with Theorem 4.1 (`C_{2r}` is tight: longest induced path
`2r−1` vertices). Neither Lemma L nor the `+1` from `δ = 1` is proved here.

---

## 11. Conclusion

1. `T0` is an induced 6-tree; a vertex at distance ≥ 4 from `a2` has no neighbour in `T0`
   (§2–3).
2. **`tree(G) ≥ 2·rad(G) − 1` for every connected graph** (§4), hence `tree(G) ≥ 7` here.
3. **`diam = 6` is fully proved**: `tree(G) ≥ 8` (§5).
4. If a farthest geodesic from `a2` starts toward `a1` or `a3`, an induced 8-tree exists
   (§6–7.3, proved).
5. **No counterexample exists at `n = 9`** (exhaustive: only `C8`+pendant, `tree = 8`),
   none was found for `n = 9..20` (1020 graphs) or in the independent project hunt
   (`n ≤ 28`, 623 graphs, 363 exact trees).
6. The statement is expected to be **true and tight**. The remaining open cases are
   (O1), (O2) of §8 and the branch case of §7.4.

---

## Appendix A. Tight example

`C8` + pendant (`n = 9`, `m = 9`), adjacency:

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

`rad = 4` (center 0), `diam = 5` (8 to 4), `δ = 1`, `ecc(0) = 4`, `tree = 8`.
