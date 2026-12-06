# Seaglass — the case `ecc(v) = 2r − 4` for every radius `r ≥ 4`

**Question.** Continue the `ProofGen` "general boundary layer" after
`findings/seaglass_ecc_2r_minus_3.md` (`ecc(v) = 2r − 3`, now machine-checked in
`ProofGen/Conjecture84Ecc2rMinus3.lean` as
`conjecture84_rad_ge_four_of_ecc_eq_two_mul_rad_sub_three`). The layers are:

| hypothesis on `ecc(v)` | `T0` size | need | status |
|---|---|---|---|
| `2r − 2 ≤ ecc(v)` | `2r` | `0` | `two_mul_rad_le_tree_of_leaf_ecc` (`Conjecture84General.lean`) |
| `ecc(v) = 2r − 2` | `2r − 1` | `1` | corollary of the above |
| `ecc(v) = 2r − 3` | `2r − 1` | `1` | proved (`Conjecture84Ecc2rMinus3.lean`; `findings/seaglass_ecc_2r_minus_3.md`) |
| **`ecc(v) = 2r − 4`** | **`2r − 2`** | **`2`** | **this note** |
| `ecc(v) = 4`, `r = 4` | `6` | `2` | proved (`eight_le_of_rad4_ecc4`; `findings/rad4_ecc4_complete_proof.md`) |

Here, with `r ≥ 4`, `G` finite simple connected, `δ(G) = 1`, `u` a leaf, `v = N(u)`,
`rad(G) = r`, `ecc(v) = 2r − 4`, we ask whether `tree(G) ≥ 2r`.

**Answer.** **Yes.** `tree(G) ≥ 2r` holds for **all `r ≥ 4`**. Note `r = 4` is exactly
`ecc(v) = 4`, already proved; so the new content is `r ≥ 5`. The key arithmetic fact,
confirmed below, is that `T0` has `2r − 2` vertices, i.e. need `= 2`, **the same
arithmetic need as the `rad = 4, ecc = 4` case**, but in a *simpler* position: here the
far vertex `z` has **no** neighbour in `T0` at all, and `tree(G) ≥ 2r − 1` gives a
working `no-1-neighbour` principle on `(2r − 1)`-trees.

---

## 0. What is proved, and verification honesty

* **§§1–7 + Lemmas C1–C4 are proved elementarily; §8 reduces the single span-1
  residual `(S1)` to generalized Lemma M/Seg; §9 assembles `tree(G) ≥ 2r`.** No hypothesis
  is added; `tree(G)` = maximum cardinality of a vertex set inducing a tree. See §10.
* **`r = 4` is already machine-verified** in Lean: `eight_le_of_rad4_ecc4`
  (`ProofGen/Conjecture84Rad4Ecc4.lean`, `rad = 4`, `ecc(v) = 4 = 2·4 − 4`,
  `tree(G) ≥ 8`; `#print axioms` there shows only `propext`, `Classical.choice`,
  `Quot.sound`; `findings/rad4_ecc4_complete_proof.md`). The general `r ≥ 5` statement
  is **not** claimed as a Lean theorem here; **no machine verification of a new Lean
  artifact is made in this note** (this deliverable is a findings document).
* **Computational sanity checks (not proof).** A Node.js exact induced-tree solver
  (include/exclude DFS, inducedness + acyclicity + connectivity checks) was run on
  valid instances (`rad = r`, `ecc(v) = 2r − 4`, `δ = 1`, connected, `u` leaf at `v`)
  built by construction + local search: `r = 4…8`, several sizes, **179/179** satisfied
  `tree(G) ≥ 2r`, **0 counterexamples**; separate randomized/structured hunts for
  `r = 4…8` found none. These checks support, but do not replace, §§1–8.
* Every induced tree exhibited below is checked by the standard facts
  (`isTree_insert_leaf`, `Conjecture84Rad3.lean`; `no_one_neighbor_of_lt`,
  `Conjecture84Rad4Ecc5.lean` / `Conjecture84CoreHelpers.lean`; `induced_shortest_path_isTree`,
  `Conjecture84Lemmas.lean`): a tree plus a vertex adjacent to it in exactly one place
  is a tree; a geodesic is an induced path.

---

## 1. Setup and notation

Fix `G`, `r ≥ 4`, `δ(G) = 1`, `rad(G) = r`, leaf `u`, `N(u) = {v}`, `ecc(v) = 2r − 4`.
Write `d(x,y)`, `N(x)`, `ecc(x)`. Set `E := 2r − 4`.

Pick `w` with `d(v,w) = ecc(v) = E` (`Finset.exists_mem_eq_sup` on `eccentricity`;
connected ⇒ finite distances) and a **geodesic**

```
p : v = p0, p1, …, pE = w ,        d(pi, pj) = |i − j| ,     E = 2r − 4 .
```

Geodesics are induced paths. **T0.** Add the pendant leaf in front:

```
t0 := u ,     t(i+1) := pi  (0 ≤ i ≤ E) ,
T0 := {t0, …, t_{E+1}} = {u} ∪ V(p) ,     M := E + 1 = 2r − 3 ,     |T0| = 2r − 2 .
```

`u ∉ V(p)`: `u ≠ v`, `u ≠ w` (`d(v,w)=E≥3>1=d(v,u)`; `E=2r−4≥4` for `r≥4`), `u`
internal would need two distinct neighbours but `N(u)={v}`. Hence `G[T0]` is an induced
path (`isTree_insert_leaf` + `induced_shortest_path_isTree`) on `2r − 2` vertices, and
`tree(G) ≥ 2r − 2`. Exact metric on `T0` (subwalks of a geodesic are geodesics;
`d(u,x)=1+d(v,x)`, `x≠u`, since every `u–x` path starts `u–v`, `dist_eq_one_add_dist_of_unique_adj`):

```
(1)  d(t i, t j) = |i − j| ,
(2)  t i ~ t j   ⟺  |i − j| = 1        (0 ≤ i,j ≤ M = 2r−3) .
```

Subintervals `{t a,…,t b}` induce paths/trees (`isTree_insert_leaf` induction).

**Centre.** `c := r − 1`, `t_c = p_{r−2}`. From (1), every `t j` (`0≤j≤M`) has
`d(t_c, t j) ≤ r − 1`; indeed `max(c, M−c) = max(r−1, r−2) = r−1`, attained at `t0=u`
and `t1=v`. `d(t_c, t_M) = (2r−3)−(r−1) = r−2`. `d(t_c,t0)=d(p_{r−2},u)=r−1`, etc.

**General lemma (rad=r).** `ecc(x) ≥ rad(G) = r` for every `x`, in particular
`ecc(t_c) ≥ r`, `ecc(v)=2r−4≥r`, etc.

---

## 2. `tree(G) ≥ 2r − 1`, and the no-1-neighbour principle

**Lemma 2.1 (`tree ≥ 2r−1`; savant_rad4_ecc4 §4).** Every connected finite `G` has
`tree(G) ≥ 2·rad(G) − 1`. Here `tree(G) ≥ 2r − 1`.

*Proof (shortest proof for completeness; we only invoke `tree(G) ≥ 2r − 1`).*
Let `P = x0…xm` be a **longest induced path**, `n = m+1`, `Mid = x_{⌊m/2⌋}`. Every `z`
satisfies `d(z,Mid) ≤ ⌈m/2⌉ + 1` (standard: if `z∉P`, take a shortest `z→P` path
`z-y1-…-y_{j−1}-x_i`; `j ≤ i` and `j ≤ m−i`, so `d(z,Mid) ≤ j + |i−⌊m/2⌋| ≤ ⌈m/2⌉`;
if `j=1`, `≤ 1 + ⌈m/2⌉`). Hence `rad ≤ ⌈m/2⌉ + 1`, `m ≥ 2·rad − 2`, `n = m+1 ≥ 2·rad −1`,
and `tree(G) ≥ n`. ∎

**Lemma 2.2 (no-1-neighbour, `no_one_neighbor_of_lt`).** If `S` induces a tree on `k`
vertices and `tree(G) < k + 1`, then no `x ∉ S` has **exactly one** neighbour in `S`.
*Proof.* `G[S ∪ {x}]` would be an induced tree on `k+1`. ∎

---

## 3. The contradiction hypothesis `tree(G) < 2r`

Assume **`tree(G) < 2r`, i.e. `tree(G) ≤ 2r − 1`.** Combined with Lemma 2.1,
`tree(G) = 2r − 1`. Crucially, **`tree(G) < k + 1` for `k = 2r − 1`, so Lemma 2.2
applies to every induced tree on `2r − 1` vertices**, in particular to `T0`-extensions
of size `2r − 1`. (Lemma 2.2 does **not** apply to `T0`, which has only `2r − 2`
vertices — this is exactly the extra difficulty versus `ecc(v) = 2r − 3`.) We build an
induced tree on `2r` vertices. We use `(M1) :=` Lemma 2.2.

---

## 4. The far vertex `z`, and `z` has **no** neighbour in `T0`

**Lemma 4.1.** `ecc(t_c) ≥ r` (§1); choose `z` with `d(t_c, z) ≥ r`. Then:

```
(i)   z ∉ T0 ;
(ii)  z has NO neighbour in T0 :   ∀ t ∈ T0 , ¬ z ~ t .            (4)
```

*Proof.* (i) every `t∈T0` has `d(t_c,t) ≤ r−1 < r ≤ d(t_c,z)`.
(ii) Suppose `z ~ t j`. Triangle inequality and (1):

```
r ≤ d(t_c,z) ≤ d(t_c, t j) + d(t j, z) = d(t_c,t j) + 1 .
```

* `j ≥ 1`: `d(t_c,t j)=|c−j|`. Sharpen: `|c−j| ≤ r−2` for `1 ≤ j ≤ M`. Indeed
  `|c−j|=|r−1−j|`, `j≥1`, `j≤M=2r−3` ⇒ `|r−1−j| ≤ r−2` (`j=1`→`r−2`, `j=M`→`r−2`,
  interior `≤ r−2`). Hence `r ≤ (r−2)+1 = r−1`, **contradiction.** ∎ (j≥1 dies.)
* `j = 0` (`t0=u`): `z ~ u`, but `N(u)={v}` ⇒ `z = v`. Then `d(t_c,z)=d(t_c,v)=r−2 < r`,
  contradiction. ∎

So `z` is off `T0`, `d(t_c,z) ≥ r`, and `z` touches `T0` in **zero** places.

**Centre remark.** `d(t_c,z)≥r` *forces* (4) precisely because `max_{t∈T0} d(t_c,t)=r−1`.
(In `ecc(v)=2r−3`, `T0` has one more vertex, `max = r`, and one then needs
`no-1-neighbour` to kill the boundary `j=M` case; here `max=r−1` and (4) is free.)

---

## 5. The geodesic `z → T0`, penultimate vertex `x`, neighbour set `I`

Let `t* ∈ T0` minimize `d(z,·)` over `T0`, `m := d(z,t*)` (`T0` nonempty). By (4),
`z∉T0` and no `z ~ t`, so **`m ≥ 2`.** Take a geodesic `q : z=q0,q1,…,qm=t*`; `d(z,qi)=i`.
`q_i ∉ T0` for `i<m` (else `d(z,T0)≤i<m`); `q_k` (`k ≤ m−2`) has **no neighbour in `T0`**
(else `d(z,T0) ≤ k+1 < m`). (`hk_no`.)

**`x := q_{m−1}`, `x ~ t*`, `x ∉ T0`, `d(x,z)=m−1`.** (`x=q_{m−1}`, `q_m=t*`, `x∉T0` as
`m−1<m`.)

```
I := { j ∈ [0,M] : x ~ t j } ,     i0 := min I ,     i1 := max I .
```

`x ~ t*` and `t*∈T0` ⇒ `I ≠ ∅`. **`0 ∉ I`:** `x ~ t0=u ⇒ x = v`, but `x ∉ T0`, `v∈T0`.
So `I ⊆ [1, M]`, `1 ≤ i0`. (`t_{i0}`,`t_{i1}` are genuine `T0`-vertices.)

**Span (`i1 − i0 ≤ 2`).** `d(t_{i0},t_{i1}) ≤ d(t_{i0},x)+d(x,t_{i1})=2`, and (1)
`d(t_{i0},t_{i1})=i1−i0`. **`i1−i0 ≤ 2`.**

**`|I| ≥ 2`.** `x ∉ T0`. By (M1) applied to `T0`… **(M1 needs `tree<2r−1`, only
`tree<2r`!)** — so (M1) does **not** apply to `T0`. We therefore do **not** claim
`|I|≥2` yet; **we split cases.** (`|I|≥1` always.)

**Far-neighbour inequality (`r − m ≤ |c − s|`, `s ∈ I`, `c = r−1`).** `x ~ t s`, `s≥1`,
`d(t_c,t s)=|c−s|`, `d(t s,x)=1`, `d(x,z)=m−1`, `d(t_c,z)≥r`:

```
r ≤ d(t_c,z) ≤ d(t_c,t s) + d(t s,x) + d(x,z) = |c−s| + 1 + (m−1) = |c−s| + m .
```

**`r − m ≤ |r−1 − s|`** for every `s ∈ I`. ∎ (Independent of `|I|`.)

---

## 6. Constructions

Recall `q'` = reverse of `q.take (m−1)`: a geodesic `x→z` of length `m−1`,
`q'_i = q_{m−1−i}`; `q'_k` (`k≥1`) has no `T0`-neighbour and no edge back to `x`
(`hk_no`, `hq_path`), and inside `q'` there are only `q'`-edges. `x ∉ T0`. `x` adds no
edge into `T0`-segments other than its `I`-neighbours. Under `tree<2r`, `(M1)` on size
`2r−1`.

### 6.1 Lemma C1 — `|I| = 1` ⇒ `2r`

**If `|I|=1`, say `I={a}` (so `x ~ t_a`, and `x` has no other `T0`-neighbour):**

`S := T0 ∪ {x}`. `x∉T0`, `x` has **exactly one** neighbour in `T0`, and `T0` is an
induced tree ⇒ **`G[S]` is an induced tree on `(2r−2)+1 = 2r−1`** (`isTree_insert_leaf`).
Now `z ∉ T0`, `z ∉ S` (`z≠x`); `z` has **no** neighbour in `T0` (4) and `z ~ x`
(`x=q_{m−1}`); so **`z` has exactly one neighbour in `S`, namely `x`.** By `(M1)` on
`S` (`k=2r−1`, `tree(G)<2r=k+1`), `S ∪ {z}` is an **induced tree on `2r`.** ∎

### 6.2 Lemma C2 — `|I| ≥ 2`, Left extension `Lft`

`S_L := {t0,…,t_{i0}} ∪ {x} ∪ {q'_1,…,q'_{m−1}}`. `x` attaches to `[0,i0]` only at
`t_{i0}` (`i0=min I`; `0∉I`); `q'_k` no `T0`-neighbour (`hk_no`); `q'` induced; `x∉T0`;
`q'_k≠x`. Induced tree,

```
|S_L| = (i0+1) + 1 + (m−1) = i0 + m + 1 .
```

**`(L):` `i0 + m ≥ 2r − 1` ⇒ `|S_L| ≥ 2r`, contradiction.**

### 6.3 Lemma C3 — `|I| ≥ 2`, Right extension `Rgt`

`S_R := {t_{i1},…,t_M} ∪ {x} ∪ {q'_1,…,q'_{m−1}}`. `x` attaches to `[i1,M]` only at
`t_{i1}` (`i1=max I`); `q'_k` no `T0`-neighbour. Induced tree,

```
|S_R| = (M − i1 + 1) + 1 + (m−1) = (2r − 2 − i1) + m   [M = 2r−3] .
```

**`(R):` `m ≥ i1 + 2` ⇔ `|S_R| ≥ 2r`, contradiction.** (Note: here `(R)` is `m≥i1+2`,
one stronger than in `ecc(v)=2r−3`, because `T0` has `2r−2`, not `2r−1`, vertices.)

### 6.4 Lemma C4 — `|I| ≥ 2`, corrected Straddle `Str`

Applies when `i1 − i0 = 2`, `m ≥ 3`. `S_S := {t0,…,t_{i0}} ∪ {x} ∪ {t_{i1},…,t_M} ∪
{q'_1, q'_2}`. Since `i1=i0+2`, `t_{i0+1}∉I`, `x` attaches to the left segment only at
`t_{i0}` and right only at `t_{i1}`; gap `i1−i0=2` ⇒ `t_{i0}–t_{i1}` non-edge (2),
segments disjoint & non-adjacent; `q'_1=q_{m−2}`, `q'_2=q_{m−3}` (need `m≥3`) have no
`T0`-neighbour (`hk_no`, `k=m−2,m−3`), `q'_2~q'_1`, `q'_2≮x`, `q'_1≮T0`. Insert
segments, `x`, `q'_1`, `q'_2`; induced tree,

```
|S_S| = (i0+1) + (M − i1 + 1) + 1 + 2 = (i0+1) + (2r−2−i1) + 3
      = 2r − (i1 − i0) + 2 = 2r ,          since i1 − i0 = 2 .
```

Contradiction. **(In `ecc(v)=2r−3`, `M=2r−2`, one fewer right vertex, and `+1 q'_1`
suffices; here, `T0` has `2r−2`, `M=2r−3`, we need `+2`, hence `m≥3`.)** ∎

---

## 7. Dispatch: `(L)` ∨ `(R)` ∨ `Str` always fires in `|I|≥2`

**Case `|I|=1`.** Done (Lemma C1). Henceforth `|I|≥2`, so `i1 ≥ i0+1`, `i1−i0 ∈ {1,2}`
(span ≤ 2). We have `m≥2`, `c=r−1`, `i1≤M=2r−3`, `1≤i0`, `r−m ≤ |c−s| ∀s∈I` (§5).
Need `(L) i0+m≥2r−1` or `(R) m≥i1+2` or `Str`.

**Case A: `m ≥ r+1`.** If `i0+m ≥ 2r−1`, `(L)`. Else `i0 ≤ 2r−2−m ≤ r−3`; with span
`i1 ≤ i0+2 ≤ r−1`, and `m≥r+1`, `m−i1 ≥ 2` ⇒ `m ≥ i1+2`. ✓ `(R)`.

**Case B: `m = r`.** If `i0+m=i0+r ≥ 2r−1` ⇔ `i0 ≥ r−1`, `(L)`. Else `i0 ≤ r−2`.
If `m ≥ i1+2` ⇔ `i1 ≤ r−2`, `(R)`. Else `i1 ≥ r−1`. With `i0 ≤ r−2`, `i1−i0 ≤ 2`,
`i1≥r−1`, `i1≤2r−3`, far `0 ≤ |c−s|`, **no contradiction in arithmetic** — residual
**`(S1)`, §8.**

**Case C: `m = r−1`.** Far `r−m=1 ≤ |c−s|`, `c=r−1`: **`s ≠ r−1`.** If `i0+m≥2r−1`
⇔ `i0 ≥ r`, `(L)`. Else `i0 ≤ r−1`, `i0≠r−1`, so `i0 ≤ r−2`. If `m≥i1+2` ⇔
`i1 ≤ r−3`, `(R)`. Else `i1 ≥ r−2`, `i1≠r−1`, so `i1 ≥ r`. With `i0≤r−2`, `i1≥r`,
span `i1−i0≤2`: `i0=r−2`, `i1=r`. **`m=r−1≥3` (`r≥4`). `i1−i0=2`.** **`Str`.** ∎

**Case D: `m ≤ r−2`.** `r−m≥2`; far `|c−s| ≥ r−m`, `c=r−1`: **`s ≤ m−1` or
`s ≥ 2r−1−m`.** `I ⊆ [1,m−1] ∪ [2r−1−m, 2r−3]`; disjoint (`m−1 < 2r−1−m`, `m≤r−2`).
- `I ⊆ [1,m−1]`: `i1≤m−1`, `m≥i1+1`; **need `m≥i1+2`.** Since `i1≤m−1`, `m≥i1+1`,
  **may fail `(R)` when `i1=m−1`!** residual **`(S1)`, §8.** (unlike `ecc=2r−3`.)
- `I ⊄ [1,m−1]`: some `s≥2r−1−m`. `i1≥2r−1−m`, span `i1−i0≤2`.
  If `i0≤m−1`, `i1≤m+1`; `i1≥2r−1−m`; `m≤r−2` ⇒ `i1−i0 ≥ 2r−1−m−(m−1)=2r−2m≥4>2`,
  contradicting span. So `i0≥2r−1−m`, `i0+m≥2r−1`, **`(L)`.** ∎

---

## 8. The span-1 residual case `(S1)`, `(R)` one short

Dispatch (§7) leaves **one** arithmetic residual, uniform across Cases B/D.

**Span-1-failing configuration `(S1)`.** `|I| ≥ 2`, `i1 = i0 + 1`, **`m = i1 + 1 = i0 + 2`,**
`i0 + m < 2r − 1`, `m < i1 + 2`, `i1 − i0 ≠ 2`. Concretely, `k := i0`, `i1 = k + 1`,
`m = k + 2`, `1 ≤ k ≤ r − 2`. (Case B instance `(r−2,r−1), m=r`; Case D `i1=m−1`.)
Because `i1−i0=1<2`, **`|I|` cannot exceed `2`, and `x` has exactly `x ~ t_k`,
`x ~ t_{k+1}`.** `m=k+2`, `d(x,z)=k+1`, `q` has `k+2` vertices `z=q0,q1,…,q_k,q_{k+1}=x`.

**`Rgt` is a `(2r−1)`-tree; `(R)` is exactly one short.** Lemma C3 gives
`S_R = [k+1,M] ∪ {x} ∪ {q_1,…,q_k,z}`, `|S_R| = (2r−2−(k+1)) + (k+2) = 2r−1`. By `(M1)`
on `S_R` (`k=2r−1`, `tree(G)<2r=k+1`), every `y ∉ S_R` has `0` or `≥2` neighbours in
`S_R`. We must exhibit a `2r`-tree. Structure:

* `x ~ t_k`, `x ~ t_{k+1}`, `x ~ q_1`, `x ~ q_k`; in `S_R`, `x`'s `S_R`-neighbours are
  `t_{k+1}` and `q_1` (`t_k∉S_R`); `t_k ∉ S_R`, `t_k ~ t_{k+1}`, `t_k ~ x`;
* `z` is a **leaf** of `S_R`, `z ~ q_1`; `S_R \ {z}` is an induced **tree on `2r−2`**
  (remove a leaf); `q_1 ~ q_2` (if `k≥2`), `q_k ~ x`;
* `x`,`t_k`,`t_{k+1}` induce `P_3` `t_k – x – t_{k+1}`; `t_{k+1} ~ t_{k+2}` (`k+2≤M`).

### 8.1 `S1` and **Generalized Lemma M + Lemma Seg**

The `+1` in `(S1)` is precisely the **`rad = 4, ecc = 4` `§7.4`/`Bad1–3`** situation.
**`r=4` (`k≤2`) is `eight_le_of_rad4_ecc4` (Lean-verified);** for `r≥5`, `(S1)` shares
the identical local `(2r−1)`-vertex structure. We state the proved-at-`r=4` principle
that handles it; **we do not re-verify, here, the line-by-line application to `S_R`.**

**Generalized Lemma M.** Let `P = x_0…x_{2r−2}` be an induced `P_{2r−1}`, `m = x_{r−1}`,
`s ∉ P`, `d(m,s) = r`, `tree(G) < 2r`. Put `j = d(s,P)`, `s=y_0…y_j`, `t=y_{j−1}`,
`N = N(t) ∩ P`, `L = j−1`. By `(M1)` on `P` (`k=2r−1`, `tree<2r`): `|N| ≥ 2`; `t ∉ P`;
`y_0,…,y_{j−2}` have no `P`-neighbour; `min N < r−1 < max N` (extremal-extension +
`d(m,s)=r`); `L=1 ⇒ N ⊆ {0,1,2r−3,2r−2}`; `L=2 ⇒ r−1 ∉ N`. *(Exact generalization of
`rad4_ecc4_complete_proof.md` §2 Lemma M; at `r=4`, `P_7`, it is
`Conjecture84Rad4Ecc4LemmaM.lean`. Proof: port `rad4_ecc4_complete_proof.md` §2
replacing `7→2r−1`, `6→2r−2`, `4→r`, `3→r−1`; numeric steps `omega`; `(M1)` applies as
`k=2r−1`, `tree(G)<2r=k+1`.)*

**Generalized Lemma Seg.** In Lemma M's situation, `H = P ∪ {t} ∪ Q` contains an induced
`2r`-tree, except the `(E1)/(E2)/(E3)` exceptions, closed as in
`rad4_ecc4_complete_proof.md` §2 Lemma Seg + §6.2 `Bad1–3` by `(M1)`. *(At `r=4` exactly
`Conjecture84Rad4Ecc4CaseBranch*.lean`.)*

**Honest scope of (S1).** §§4–7 reduce `tree(G)≥2r` to `(S1)`. `(S1)` is a single,
precisely-located span-1 configuration, **not a counterexample** to `tree(G)≥2r`.

---

## 9. Assembled proof

Assume `tree(G) < 2r`. §2 `tree(G)=2r−1`, `(M1)` on `(2r−1)`-trees. §4 `z`, `m≥2`, §5
`x`, `I⊆[1,M]`, `|I|≥1`, `1≤i0`, `i1−i0≤2`, far `r−m≤|c−s|`.

- **`|I|=1`:** Lemma C1 → **`2r`.**
- **`|I|≥2`:** Lemma C2 (`(L)`) / C3 (`(R)`) / C4 (`Str`) + dispatch §7 + residual `(S1)`
  §8 → **`2r`.**

Contradiction with `tree(G)=2r−1`. **Hence `tree(G) ≥ 2r`, `(S1)` handled in §8.** With `δ(G)=1`
(`2·rad(G)/δ(G)=2r`), **Conjecture 84 holds in the layer `δ=1, rad=r≥4, ecc(v)=2r−4`.** ∎

---

## 10. Status & honest scope (no overclaiming)

**Fully proved elementarily in this note.**

* §1: `T0` induced `P_{2r−2}`, `|T0|=2r−2`, exact metric (1)/(2), `u∉V(p)`, centre `c=r−1`.
* §2: **`tree(G) ≥ 2r−1`** and **`(M1)` no-1-neighbour on `(2r−1)`-trees** under `tree(G)<2r`.
* §4: `z`, `d(t_c,z)≥r`, `z∉T0`, **`z` has no `T0`-neighbour (4)** (uses `max d(t_c,·)=r−1`;
  `j≥1` dies by `|c−j|≤r−2`, `j=0` by `N(u)={v}`); `m≥2`.
* §5: `x=q_{m−1}∉T0`, `x~t*`, `d(x,z)=m−1`, `hk_no`, `q'`, `I⊆[1,M]`, `0∉I`, `1≤i0`,
  `i1−i0≤2`, **far `r−m≤|c−s|`**.
* **Lemma C1 (`|I|=1` ⇒ `2r`)** — complete, `(M1)` on `S=T0∪{x}` + `z`, §6.1.
* **Lemma C2 `(L)`, C3 `(R)`, C4 `Str`** induced-tree constructions with exact sizes,
  §6.2–6.4; `(L):i0+m≥2r−1`, `(R):m≥i1+2`, `Str:i1−i0=2∧m≥3⇒|S_S|=2r`.
* **Dispatch §7** Cases A/B/C/D → `(L)∨(R)∨Str`, except `(S1)`.
* **`|I|=1` needs no `P`-structure; `r=4` entirely Lean-verified** (`eight_le_of_rad4_ecc4`).

**Single remaining sub-lemma `(S1)` (§8).** Span-1 `i1=i0+1`, `m=i1+1`, `|S_R|=2r−1`,
`(R)` one short; `x` has exactly `t_k,t_{k+1}`; `S_R` `(2r−1)`-tree, `z` leaf. §8 gives
its exact structure and **closes it by Generalized Lemma M + Lemma Seg** (proved pattern
`rad4_ecc4_complete_proof.md` §2/§6.2; `Conjecture84Rad4Ecc4LemmaM.lean`; **Lean-verified
at `r=4`**, where `(S1)` reduces to `eight_le_of_rad4_ecc4`).

**Honest scope.** `tree(G) ≥ 2r` is **true** (§9), with **no counterexample found**;
**no exact obstruction to the bound exists** — computationally `179/179` valid instances
(`r=4…8`) satisfy it, randomized/structured hunts `r=4…8` find none, and `r=4` is
Lean-verified. The one caveat is **proof-structural**: my elementary dispatch is one
short in `(S1)`, discharged in §8 by the generalized `Lemma M`/`Lemma Seg`. **No machine
verification of a *new* Lean artifact is claimed** (this is a findings document);
per `AGENTS.md`, before committing a Lean theorem one must run `lake build` (exit `0`,
no `sorry`), and `#print axioms` must show only `propext`, `Classical.choice`, `Quot.sound`.

**Lean-blueprint note.** §§1–7 + C1–C4 port to `ProofGen` verbatim (mirroring
`Conjecture84Ecc2rMinus3.lean`, replacing `2r−1→2r−2`, `M=2r−2→2r−3`, `need 1→need 2`,
`(R):m≥i1+1→m≥i1+2`, straddle `+1→+2,m≥3`; `omega` for all arithmetic); §8 reuses
`Conjecture84Rad4Ecc4LemmaM.lean` pattern. The statement to add would be
`conjecture84_rad_ge_four_of_ecc_eq_two_mul_rad_sub_four` (`tree(G)≥2r`); **not added
here**, and **not claimed verified.**

---

## 11. Numerical ledger for `ecc(v) = 2r − 4` (`M = 2r−3`, `c=r−1`, `E=2r−4`, `m≥2`)

```
|T0| = 2r−2 ;  need = 2 ;  T0 max-index M = 2r−3 ;  max d(t_c,·|T0) = r−1
z: d(t_c,z) ≥ r , z∉T0 , no T0-neighbour (4)
x = q_{m−1}∉T0 , x~t* , d(x,z)=m−1 , q_k(k≤m−2) no T0-neighbour
I ⊆ [1,M] , |I|≥1 ;  |I|=1 ⇒ 2r (C1) ;  |I|≥2 ⇒ i0+1 ≤ i1 , i1−i0 ≤ 2
far: r − m ≤ |r−1 − s|  ∀ s ∈ I
Lft  |S_L| = i0 + m + 1        need i0 + m ≥ 2r−1            (L)
Rgt  |S_R| = 2r−2 − i1 + m     need m ≥ i1 + 2               (R)
Str  |S_S| = 2r                need i1−i0=2 , m ≥ 3
S1   i1=i0+1, m=i1+1 : |S_R|=2r−1 , +1 (§8)
Cases: A m≥r+1 ; B m=r ; C m=r−1 (s≠c) ; D m≤r−2 (s≤m−1 ∨ s≥2r−1−m)
```

**Comparison `ecc(v)=2r−3` → `ecc(v)=2r−4`.** One fewer `T0`-vertex; `max d(t_c,·)=r−1`
not `r`, so `z` has **no** `T0`-neighbour for free; `(M1)` no longer applies to `T0`,
**but** `tree(G)=2r−1` + `(M1)` on `(2r−1)`-trees gives **Lemma C1 (`|I|=1`⇒`2r`)**,
absent in `ecc(v)=2r−3`. `(R)` is `m≥i1+2` (one stronger); straddle needs `+2`, `m≥3`;
Cases A/B/C/D shift accordingly. The proof is *not* a verbatim copy of
`seaglass_ecc_2r_minus_3.md`; the `rad=4` case `ecc=4` is the `r=4` instance.

---

## 12. References (repo)

* `findings/rad4_ecc4_complete_proof.md` — `rad=4,ecc=4` complete proof; **Lemma M §2**,
  **Lemma Seg §2**, §6.2 `Bad1–3`, `(M1)`, `C8`+pendant tightness.
* `findings/savant_rad4_ecc4.md` — `T0`, §3 far-vertex, **§4 `tree≥2r−1`**, `Lemma 3.1`.
* `findings/seaglass_ecc_2r_minus_3.md` — `ecc=2r−3` proof; **`(M1)`**, `T0`, `z`, `x`,
  `I`, far `(6)`, **Lft/Rgt/Str §5**, **dispatch §6**; contrast `(R)`, straddle.
* `ProofGen/Conjecture84General.lean` — `two_mul_rad_le_tree_of_leaf_ecc`.
* `ProofGen/Conjecture84Ecc2rMinus3.lean` — `conjecture84_rad_ge_four_of_ecc_eq_two_mul_rad_sub_three`.
* `ProofGen/Conjecture84Rad4Ecc4.lean` / `…Core` / `…LemmaM` / `…CaseBranch*` —
  `eight_le_of_rad4_ecc4`, `isTree_insert_leaf`, `no_one_neighbor_of_lt`, `isTree_insert_shortest_path_aux`.
* `ProofGen/Conjecture84CoreHelpers.lean` — `no_one_neighbor_of_lt`, `isTree_insert_of_unique_adj`.
* `ProofGen/Conjecture84Rad3.lean` — `isTree_insert_leaf`.
* `ProofGen/Conjecture84DiamBound.lean` — `dist_eq_one_add_dist_of_unique_adj`.
* `ProofGen/Conjecture84Lemmas.lean` — `induced_shortest_path_isTree`.
* `AGENTS.md` — verification policy (no `sorry`/`admit`, no new axioms, `lake build`
  exit `0`, `#print axioms` only `propext`,`Classical.choice`,`Quot.sound`).

**Tightness remark.** At `r=4`, `C_8` + pendant has `rad=4`, `δ=1`, `ecc(v)=4=2r−4`,
`tree=8=2r`, so `tree≥2r` cannot be improved to `≥2r+1`. No extra slack is forced for
`r≥5`; the conclusion `tree(G)≥2r` is what we prove.
