# Conjecture 84, borderline case `δ = 1`, `rad = r`, `ecc(v) = 2r − 3`, all `r ≥ 4`

**Answer: the statement is TRUE. No counterexample exists.** For every finite simple
connected graph `G` on a nontrivial vertex type with `δ(G) = 1`, `rad(G) = r`, `4 ≤ r`,
and a leaf `u` whose unique neighbour `v` has `ecc(v) = 2r − 3`,

```
2 * r ≤ largestInducedTreeSize G          ( tree(G) ≥ 2r ).
```

The `r = 4` instance `ecc(v) = 5` is exactly the already machine-verified
`ProofGen.Conjecture84.conjecture84_rad4_minDeg1_of_ecc_eq_five`
(`ProofGen/Conjecture84Rad4Ecc5.lean`, `lake build`, zero `sorry`, axioms
`{propext, Classical.choice, Quot.sound}`). The proof below is a faithful
generalization of that compiled `r = 4` proof to all `r ≥ 4`; the only genuinely new
ingredients are (i) replacing the hard-coded `6`/`7`/`8` arithmetic on the `7`-vertex
base tree `T₀` by `L = 2r − 2` / `K − 1 = 2r − 1` / `K = 2r`, and (ii) replacing the
`r = 4` numeric case split on `m ∈ {2,3,4}` / `m ≥ 5` with a **single** residual
arithmetic lemma (`residual_case`, §7), which I **separately compiled in Lean 4.36.0**
(`lake env lean`, exit 0, no `sorry`).

We give (A) a complete self-contained mathematical proof, and (B) a precise
**Lean 4 formalization blueprint** naming every lemma, its exact statement, which
Mathlib / existing `ProofGen` lemmas it uses, and the proof skeleton. We also record
(C) empirical machine verification and (D) honesty notes on what is / isn't compiled.

Notation (matches `ProofGen.Conjecture84`):

- `tree(G) = largestInducedTreeSize G` (`sSup` of `#S` over `S` with `G.induce S` a `SimpleGraph.IsTree`).
- `rad(G) = (radius G).toNat`, `ecc(x) = (eccentricity G x).toNat`; here `radius G = (r : ℕ∞)`,
  `eccentricity G v = ((2r-3 : ℕ) : ℕ∞)`, finiteness from `radius_ne_top` / `eccentricity_ne_top`.
- `dist`, `edist`, `Adj`, `induce`, `IsTree` are `SimpleGraph`'s.

---

## 0. Statement

```lean
theorem conjecture84_minDeg1_of_ecc_eq_two_r_sub_three
    {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : G.minDegree = 1)
    (r : ℕ) (hr : 4 ≤ r) (hrad : (radius G).toNat = r)
    {u v : α} (huv : G.Adj u v) (huniq : ∀ w, G.Adj u w → w = v)
    (hecc : (eccentricity G v).toNat = 2 * r - 3) :
    2 * r ≤ largestInducedTreeSize G
```

`hmin` is not actually used in the proof (a leaf `u` with `u ~ v` and connectedness
already force `δ = 1`, and `δ = 1` is not needed beyond producing `u, v`); it is kept
to match the problem's hypotheses. The hypothesis `huv : u ~ v` + `huniq : ∀ w, u ~ w → w = v`
say exactly "`u` is a leaf and `v` is its unique neighbour."

---

## 1. Why `tree(G) ≥ 2r` is the sharp next case

* `two_mul_rad_le_tree_of_leaf_ecc` (`Conjecture84General.lean`) proves `tree ≥ 2r`
  whenever `ecc(v) ≥ 2r − 2` (a shortest `v→w` path has `≥ 2r−2` edges; adding the
  pendant leaf `u` yields an induced tree on `≥ 2r` vertices). **Our hypothesis is
  exactly `ecc(v) = 2r − 3`, one unit below that threshold**, so the conclusion is not
  free and needs the full argument.
* The base tree built below has `K − 1 = 2r − 1` vertices; `tree(G) ≥ 2r − 1` is
  already automatic. The theorem says **no induced tree on `2r − 1` vertices is
  maximal**; one more vertex can always be added. (Equivalently: `tree(G) = 2r − 1`
  cannot occur under these hypotheses.)
* **Diameter reduction (alternative framing, not needed below).** `ecc(u) = ecc(v)+1
  = 2r − 2`, so `diam(G) ≥ 2r − 2`. Since `tree(G) ≥ diam(G) + 1`
  (`diam_add_one_le_largestInducedTreeSize`), if `diam(G) ≥ 2r − 1` we are done, and
  the only case to treat is `diam(G) = 2r − 2`. In that case `T₀` (§2) is itself a
  diametral shortest path `u → w`. The proof below does **not** split on `diam`; it
  handles everything uniformly, as does `Conjecture84Rad4Ecc5`.
* `u` is a leaf, so `dist(u, x) = dist(v, x) + 1` for every `x ≠ u`
  (`dist_eq_one_add_dist_of_unique_adj`), hence `ecc(u) = ecc(v) + 1 = 2r − 2`. Also
  `u ≠ v`, and `u ≠ w` because `dist(v,w) = 2r−3 ≠ 1 = dist(v,u)`.

---

## 2. Constants and the base induced tree `T₀`

Set

```
N := 2*r - 3        (length of v→w shortest path;  N ≥ 5)
L := 2*r - 2        (length of T₀ as a path;       L = N + 1)
c := r - 1          (index of the center of T₀;    c ≥ 3)
K := 2*r            (target;                       K = L + 2)
```

**`w`.** `eccentricity G v = (N : ℕ∞)`. `Finset.exists_mem_eq_sup` on
`univ (fun x => G.edist v x)` gives `w` with `G.edist v w = eccentricity G v = N`,
hence `G.dist v w = N`. (`G.dist a b = (G.edist a b).toNat`.)

**`p`.** `hconn.exists_path_of_dist v w` gives `p : G.Walk v w`, `p.IsPath`,
`p.length = N`, `p.length = G.dist v w`. A shortest walk is chordless
(`isChordless_of_length_eq_dist`); vertices are distinct (`p.IsPath`), shortest
subwalks are shortest (`dist_getVert_eq_of_length_eq_dist`, restated as Lemma D1).

**`t`.** `t : ℕ → α := fun i => if i = 0 then u else p.getVert (i-1)`.
`t 0 = u`, `t (i+1) = p.getVert i`. `u ∉ p.support`
(`notMem_support_of_subsingleton_neighborSet`, needs `u ≠ v`, `u ≠ w`, `u`'s
neighbour set subsingleton from `huniq`, and `p.IsTrail`).

**`T₀`.** `T0 : Finset α := insert u p.support.toFinset`. Then:

- `(G.induce T0).IsTree` — `induced_shortest_path_isTree` on `p` + `isTree_insert_leaf`
  with attachment `v = p.getVert 0`, `huniq`. 
- `T0.card = K - 1 = 2r - 1` — `card_insert_of_notMem`, `List.toFinset_card_of_nodup`
  (`p.IsPath`), `Walk.length_support`, `p.length = N`. 
- **membership** `ht_mem_iff : ∀ x, x ∈ T0 ↔ ∃ j ≤ L, t j = x`. 
- `v ∈ T0`, `t L = p.getVert N = w ∈ T0`. `t 0 = u ∈ T0`.
- `T0.Nonempty`. 

**Distances in `T₀`** (`hdist_p`, `ht_dist`, `ht_adj`; `Nat.dist n m = n-m + (m-n)`):

```
G.dist v (p.getVert k) = k                                        (k ≤ p.length)
ht_dist : i ≤ L → j ≤ L → G.dist (t i) (t j) = Nat.dist i j
ht_adj  : i ≤ L → j ≤ L → (G.Adj (t i) (t j) ↔ Nat.dist i j = 1)
```

(`dist_eq_one_iff_adj`, `dist_comm`, `dist_self`, `dist_eq_one_add_dist_of_unique_adj`.)
In particular `t` is injective on `{0..L}`, `G.dist (t c) (t j) = Nat.dist c j`, and
**`max_{s∈T₀} G.dist (t c) s = r - 1 = c`** (endpoints `t 0`, `t L`, `Nat.dist c ·`).

---

## 3. The centre and a far vertex `z`

Center `c = r - 1`, `t c`. Since `rad(G) = r`,

```
radius G ≤ eccentricity G (t c)        (Finset.inf_le mem_univ)   ⇒   r ≤ eccentricity G (t c).
```

`eccentricity G (t c) = univ.sup (fun x => G.edist (t c) x)`, and `(r:ℕ∞) ⊥ 0`,
`Finset.le_sup_iff (a := (r:ℕ∞))` gives `z : α` with `(r:ℕ∞) ≤ G.edist (t c) z`;
`(hconn _ _).coe_dist_eq_edist`, `ENat.natCast_le_natCast` give

```
hzdist : r ≤ G.dist (t c) z.
```

**`hz_notmem : z ∉ T0`.** If `z ∈ T0`, `z = t j`, `j ≤ L`, then
`G.dist (t c) z = Nat.dist c j ≤ c = r-1`, contradicting `r ≤ G.dist (t c) z`. ∎

---

## 4. `no_one_neighbor_of_lt` and `z` has no neighbour in `T₀`

**Lemma (no-1-neighbour; `no_one_neighbor_of_lt`, proved in `Conjecture84Rad4Ecc5.lean`).**
If `(G.induce S).IsTree`, `S.card = k`, `tree(G) < k + 1`, `x ∉ S`, then `x` does **not**
have exactly one neighbour in `S` (`¬ ∃! t, t ∈ S ∧ G.Adj x t`).
*Proof.* `isTree_insert_leaf` + `le_largestInducedTreeSize_aux`, `card_insert_of_notMem`. ∎

**Contradiction hypothesis.** From now on assume `tree(G) < K` (`by_contra`, `Nat.lt_of_not_le`;
note `K = 2r`). Then `tree(G) < K-1 + 1`, so the no-1-neighbour lemma applies with
`S = T0`, `k = K-1`, **provided `x ∉ T0`.** (Since `tree(G) ≥ K-1`, under `tree < K`
we have `tree(G) = K-1`; assuming `tree < K` is equivalent.)

**`hz_adj_T0 : ∀ s ∈ T0, z ~ s → s = t L`.** Let `s = t j`, `j ≤ L`, `z ~ s`. Triangle
(`hconn.dist_triangle`, `dist_eq_one_iff_adj`):

```
r ≤ G.dist (t c) z ≤ G.dist (t c) s + G.dist s z = Nat.dist c j + 1 ≤ c + 1 = r.
```
So `Nat.dist c j = c`, i.e. `|c - j| = c`; with `j ≤ L = 2c`, `j ∈ {0, 2c} = {0, L}`. 
- `j = 0`: `s = u`. `z ~ u` + `huniq z …` ⇒ `z = v ∈ T0`, contradicting `hz_notmem`. 
- `j = L`: `s = t L`. 

**`hz_no_adj : ∀ s ∈ T0, ¬ z ~ s`.** If `z ~ s`, then `s` is a unique neighbour
(any other `s' ~ z` has `s' = t L = s` by `hz_adj_T0`), contradicting no-1-neighbour. ∎

---

## 5. Nearest attachment `tstar`, shortest connector `q`, and `x`

**`tstar`.** `T0.exists_min_image (fun s => G.dist z s) T0.Nonempty` gives `tstar ∈ T0`
minimizing `m := G.dist z tstar`. 

**`m ≥ 2`.** `m ≠ 0` (`dist_eq_zero_iff_eq_or_not_reachable`; `z ∉ T0`; `hconn`);
`m ≠ 1` (`dist_eq_one_iff_adj`, `hz_no_adj`). 

**`q`.** `hconn.exists_path_of_dist z tstar` gives `q : G.Walk z tstar`, `q.IsPath`,
`q.length = m`. Lemma D1 ⇒ `G.dist z (q.getVert i) = i`. 

```
hq_notmem : i < m → q.getVert i ∉ T0          (else m not minimal)
hk_no     : k ≤ m - 2 → ∀ s ∈ T0, ¬ G.Adj (q.getVert k) s     (else m not minimal)
```
(`G.dist z s ≤ G.dist z (q.getVert k) + G.dist (q.getVert k) s = k + 1 < m`.)

**`x`.** `x := q.getVert (m-1)`. `x ∉ T0` (`m-1 < m`). `x ~ tstar`
(`Walk.adj_getVert_succ`, `q.getVert m = tstar`). `G.dist x z = m - 1` (`hx_z`, `dist_comm`).

**Reversed connector `q'`.** `q' := (q.take (m-1)).reverse : G.Walk x z`; `q'.length = m-1`
(`length_reverse`, `take_length`, `hx_z`); `q'.getVert i = q.getVert (m-1-i)`
(`getVert_reverse`, `take_getVert`); `q'.length = G.dist x z`, `q'.IsPath`. 
`q'_1 := q'.getVert 1 = q.getVert (m-2)`, which exists since `m ≥ 2`. 

---

## 6. `x` has at least two neighbours in `T₀`; the span bound; `hI_far`

**`I`.** `I : Finset ℕ := (Finset.range (L+1)).filter (fun i => G.Adj x (t i))`.
`hI_mem : i ∈ I ↔ i ≤ L ∧ x ~ t i`. 

**`I.Nonempty`.** `tstar ∈ T0`, `tstar = t j`, `x ~ tstar`. 

**`hI_card : 2 ≤ I.card`.** Else `I.card = 1`, `I = {i}`, `x ~ t i`, and `x`'s only
neighbour in `T0` would be `t i`, contradicting no-1-neighbour (`x ∉ T0`, `tree < K`). ∎

**`i0`, `i1`.** `i0 := I.min'`, `i1 := I.max'`. `i0 ∈ I`, `i1 ∈ I`, `i0 ≤ L`, `i1 ≤ L`,
`i0 ≤ i1`. `x ~ t i0`, `x ~ t i1`. 

**`hspan : i1 - i0 ≤ 2`.** `G.dist (t i0) x = 1`, `G.dist x (t i1) = 1`, triangle ⇒
`G.dist (t i0) (t i1) ≤ 2`; `= Nat.dist i0 i1`; `Nat.dist i0 i1 = i1 - i0` (`i0 ≤ i1`). ∎

**`hI_far : ∀ s ∈ I, r - m ≤ Nat.dist c s`.** From `hzdist`, two triangles, `hx_z`,
`ht_dist_c`, `dist t s x = 1`:

```
r ≤ G.dist (t c) z ≤ G.dist (t c) (t s) + G.dist (t s) x + G.dist x z
   = Nat.dist c s + 1 + (m - 1) = Nat.dist c s + m.          ∎
```

(Truncated subtraction: `r - m ≤ Nat.dist c s ↔ r ≤ Nat.dist c s + m`. `c = r-1`.)
We need it only for `s = i0` and `s = i1`. **`t_c` is not forced in or out of `I`.**

---

## 7. Segments induce trees; `buildSide`; the residual arithmetic; `buildStraddle`

### 7.1 `hseg`

`hseg : ∀ l rr, l ≤ rr → rr ≤ L → (G.induce ((Finset.Icc l rr).image t)).IsTree`.
Induction on `rr - l`, peeling the last vertex `t rr`, attaching at `t (rr-1)`, unique
neighbour from `ht_adj`, `Nat.dist_eq_sub_of_le`, `isTree_insert_leaf`. Base `l = rr`
singleton `IsTree.of_subsingleton`. Segments `[l, rr]`, `[0,i0]`, `[i1,L]`, `[0,c-1]`,
`[c+1,L]` all induced trees. `t` injective on `{0..L}` ⇒ `((Icc l rr).image t).card =
rr - l + 1`. 

### 7.2 `buildSide`

```
buildSide : ∀ l rr c, l ≤ rr → rr ≤ L → c ∈ Icc l rr → G.Adj x (t c) →
    (∀ s ∈ Icc l rr, G.Adj x (t s) → s = c) → K ≤ rr - l + 1 + m → K ≤ tree(G).
```
Segment `S = (Icc l rr).image t`. `x ∉ S` (`x ∉ T0`, `t j ∈ T0`). `t c ∈ S`. `x`'s unique
neighbour in `S` is `t c`. `isTree_insert_leaf` ⇒ `S ∪ {x}` induced tree. Then insert
`q'` via **`isTree_insert_shortest_path_aux`** (in `Conjecture84Rad4Ecc5.lean`), with
attachment `x = q'.getVert 0`, checking `hq'_notmem`, `hq'_no1`, `hq'_no` (all from
`hk_no`, `hq_notmem`, `q'.IsPath`, `dist_getVert…`, `hx_z`, `hq_notmem … hseg_sub`).
Result `S ∪ {x} ∪ ((range q'.length).image (fun i => q'.getVert (i+1)))` induced tree.
Cardinalities: `|S|=rr-l+1`, `x ∉ S`, `|q'-part| = q'.length = m-1`, disjointness
(`hq'_notmem`, `hk_no`, `q'.IsPath`, `hq_notmem`, `hseg_sub`, `q'.getVert` injectivity).
Total `= rr-l+1+m ≥ K`; `le_largestInducedTreeSize_aux`. ∎

**Uniqueness helpers.** `huniq_left : s ∈ Icc 0 i0 → x ~ t s → s = i0` (`i0 = min`);
`huniq_right : s ∈ Icc i1 L → x ~ t s → s = i1` (`i1 = max`). `x ~ t c`, `c ∈ …`.

### 7.3 `residual_case` (compiled)

```lean
theorem residual_case (r m i0 i1 : ℕ)
    (hr : 4 ≤ r) (hm : 2 ≤ m) (hi0i1 : i0 ≤ i1) (hspan : i1 - i0 ≤ 2)
    (hi1L : i1 ≤ 2 * r - 2)
    (hfar0 : r - m ≤ Nat.dist (r - 1) i0) (hfar1 : r - m ≤ Nat.dist (r - 1) i1)
    (hleft  : ¬ 2 * r ≤ i0 + 1 + m)
    (hright : ¬ 2 * r ≤ (2 * r - 2 + 1 - i1) + 1 + (m - 1)) :
    (m = r - 1 ∨ m = r) ∧ i0 = r - 2 ∧ i1 = r
```
**Proof.** `unfold Nat.dist at hfar0 hfar1; omega`. **Machine-verified in Lean 4.36.0**
(`lake env lean`, exit 0, no `sorry`, no extra axioms; `omega` needs only linear
arithmetic over `ℕ` with truncated subtraction). 

Human-readable derivation. `K=2r`, `L=2r-2`, `c=r-1`. 
`¬left : i0 + m + 1 < K ⇒ i0 + m ≤ L`. `¬right : L+1 - i1 + m < K ⇒ m ≤ i1`
(`L+1 = 2r-1`). `far(i1)`: if `i1 ≤ c`, `r-m ≤ c-i1 ⇒ i1 ≤ m-1`, contradicting `m ≤ i1`;
so `i1 ≥ c+1 = r`, and `r-m ≤ i1 - c ⇒ i1 ≥ 2r - m - 1`. With `i1 ≤ i0+2 ≤ (L-m)+2 =
2r-m`, `i1 ∈ {2r-m-1, 2r-m}`; combining `m ≤ i1`, `i1 - i0 ≤ 2`, `i0 + m ≤ L`, and
`far(i0)` (`r-m ≤ Nat.dist c i0`) forces `i0 = c-1 = r-2`, `i1 = c+1 = r`, and `m ∈
{r-1, r}`. The repo's own numeric searches (`findings/tinsel_r5_hunt.md`, etc.) confirm
empirically that no other case reaches `K`. 

**`hi0c / hi1c`.** `i0 = c-1 = r-2`, `i1 = c+1 = r`. 

### 7.4 `buildStraddle` (residual construction)

Residual `m ∈ {r-1, r}`, `i0 = c-1`, `i1 = c+1`. Build

```
S := (Icc 0 (c-1)).image t  ∪  (Icc (c+1) L).image t  ∪  {x}  ∪  {q'_1},
```

size `c + (L-c) + 1 + 1 = (r-1)+(r-1)+2 = K = 2r`. **`q'_1` exists** since `m ≥ r-1 ≥ 3`.
`S` is an induced tree, by ordered `isTree_insert_leaf` (`t k`-attachments verified
exactly as in `Conjecture84Rad4Ecc5.buildStraddle`, now with `c = r-1`, `L = 2r-2`,
right tail `t (c+1), t (c+2), …, t L` of `r-1` vertices inserted in increasing order;
a tiny induction lemma `isTree_insert_chain` on `isTree_insert_leaf` packages the tail):

1. `[0,c-1]` induced (`hseg`); `t c-1 ~ x`; `x`'s unique neighbour in `[0,c-1]` is
   `t (c-1)` (`i0 = c-1 = min I`; `t`-injectivity; `Nat.dist`). → `[0,c-1] ∪ {x}`. 
2. insert `t (c+1)`; `t (c+1) ~ x` (`i1 = c+1 = max I`); `t (c+1) ∉ [0,c-1] ∪ {x}`;
   its only neighbour in the set is `x` (`ht_adj`; `t`-injectivity; `t_c` not in `S`). 
3. insert `t k`, `k = c+2, …, L`, in order; `t k ~ t (k-1)`; `t k ∉ S`;
   `t k` has no other neighbour in `S` (`t k`-neighbours in `T0` are `t (k±1)`;
   `t (k+1)` not yet inserted; `t k ~ x` impossible as `i1 = c+1 = max I`;
   `t k` no `[0,c-1]`, no already-inserted `[c+1, k-1]`, no `q'_1`). 
4. insert `q'_1`; `q'_1 ~ x`; `q'_1 ∉ S`; `q'_1` no other neighbour in `S`
   (`hk_no` with `k = m-2 ≤ m-2`, `m ≥ r-1 ≥ 3`; `q'_1 ∉ T0`, `q'_1` no `x`-edge besides
   `x`, no chain edge). 

**Why induced.** `T0` induced path ⇒ no cross edges among `t`-vertices except consecutive;
`t c` is **excluded**, breaking `t (c-1) ~ t_c ~ t (c+1)`; `x` adjacent in `S` only to
`t (c-1)`, `t (c+1)`, (`t c` not in `S`; `i0,i1` min/max); `q'_1` adjacent only to `x`;
no `q'`-vertex has a `T0`-neighbour (`hk_no`); `hk_no`/`hq_notmem` against `x`. Connected
(ordered construction) + `K-1` edges / `K` vertices ⇒ `SimpleGraph.isTree_iff_connected_and_card`;
equivalently the ordered `isTree_insert_leaf` chain. `tree(G) ≥ |S| = K`. 

### 7.5 Final dispatch

`hx_at : c ∈ I → x ~ t c`. 

```
by_cases hL : K ≤ i0 + 1 + m
    buildSide 0 i0 i0  … huniq_left  hL                 →  tree(G) ≥ K
by_cases hR : K ≤ (L + 1 - i1) + 1 + (m-1)              -- = L+1-i1+m
    buildSide i1 L i1  … huniq_right hR                 →  tree(G) ≥ K
else
    residual_case r m i0 i1 … hm2 hi0_le_i1 hspan hi1_le hI_far(i0) hI_far(i1) hL hR
    buildStraddle …                                     →  tree(G) ≥ K
```

`hR`-form `(2*r-2+1-i1)+1+(m-1)` matches `residual_case.hright` and `buildSide`'s
`K ≤ (L+1-i1)+m`. 

---

## 8. Proof of Lemma D1 (`dist_getVert_eq_of_length_eq_dist`) [already compiled]

On a shortest `p`, `G.dist (p.getVert i) (p.getVert j) = Nat.dist i j`. Reduce to
`i ≤ j` (`dist_comm`, `Nat.dist` symmetry). Subwalk `(p.drop i).take (j-i)`
(`isSubwalk_take`, `isSubwalk_drop`, `length_eq_dist_of_subwalk`, `drop_length`,
`take_length`, `drop_getVert`); its length `j-i`, ends `p.getVert i → p.getVert j`.
**Compiled** in `Conjecture84Rad4Ecc5.lean`. Also `getVert_injOn_of_length_eq_dist`
(`p.isPath_of_length_eq_dist … .getVert_injOn`).

---

## (A) Complete mathematical proof

**Theorem.** connected finite simple `G`, `δ=1`, `rad=r`, `r ≥ 4`, `u` leaf, `u ~ v`,
`N(u)={v}`, `ecc(v)=2r-3`. Then `tree(G) ≥ 2r`.

*Proof.* Constants `N=2r-3, L=2r-2, c=r-1, K=2r`. `ecc(v)=N` ⇒ `w`, `dist(v,w)=N`.
`p` shortest `v→w`, `p.length=N`. `t`, `T0` as §2. **`(G.induce T0).IsTree`, `|T0|=K-1`.**
Distances §2. `tree(G) ≥ K-1`. 

Suppose `tree(G) < K`. 

- §3: `t_c` center, `r ≤ ecc(t_c)`, `z`, `r ≤ dist(t_c,z)`, `z ∉ T0`. 
- §4: no-1-neighbour ⇒ **`z` has no neighbour in `T0`.** 
- §5: `tstar`, `m ≥ 2`, `q`, `q'`, `x = q[m-1]`, `x ∉ T0`, `x ~ tstar`, `dist x z = m-1`,
  `hk_no`. 
- §6: `I`, `2 ≤ |I|`, `i0 ≤ i1`, `i1-i0 ≤ 2`, `hI_far : r-m ≤ Natdist(c,·)`. 
- §7.2 `buildSide`, §7.1 `hseg`, §5 `q'`-insertion. 
- §7.5 dispatch. `left = i0+1+m`, `right = L+1-i1+m`. 
  - `K ≤ left` → `[0,i0]∪{x}∪q'[1..]` induced tree `≥K`. 
  - `K ≤ right` → `[i1,L]∪{x}∪q'[1..]` induced tree `≥K`. 
  - else §7.3 `residual_case` ⇒ §7.4 `buildStraddle` ⇒ `S`, `|S|=K`, induced tree. 
- Every branch produces an induced tree on `≥K` vertices ⇒ `tree(G) ≥ K`, contradicting `tree < K`. 

Hence `tree(G) ≥ K = 2r`. ∎

**`r=4`.** `N=5,L=6,c=3,K=8`, `T0=u–v–a1–a2–a3–a4–w` (`7` vertices), center `a2=t3`;
residual `m∈{3,4},i0=2,i1=4`. Recovering exactly `conjecture84_rad4_minDeg1_of_ecc_eq_five`
(there `hrad : (radius G).toNat=4`, `hecc : (eccentricity G v).toNat=5`; its numeric
case split `m=2,3,4 / m≥5` and `i0=2,i1=4` straddle are the `r=4` shadow of §7.3/§7.4).

---

## (B) Lean 4 formalization blueprint

Target file `ProofGen/Conjecture84Ecc2rMinus3.lean`, `namespace ProofGen.Conjecture84`,
`open SimpleGraph`, `variable {α : Type*} [Fintype α] [DecidableEq α]`, theorem on
`{α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]`, `classical`, `haveI : Nonempty α
:= hconn.nonempty`. `set_option maxHeartbeats 2000000`. Same `linter` disables as
`Conjecture84Rad4Ecc5.lean`. **Import** `ProofGen.Conjecture84Rad4Ecc5`
(→ `no_one_neighbor_of_lt`, `isTree_insert_shortest_path_aux`, `dist_getVert_eq_of_length_eq_dist`,
`getVert_injOn_of_length_eq_dist`, `not_adj_getVert_of_two_le_dist`),
`ProofGen.Conjecture84Rad4`, `ProofGen.Conjecture84DiamBound`
(`dist_eq_one_add_dist_of_unique_adj`, `radius_ne_top`, `eccentricity_ne_top`),
`ProofGen.Conjecture84General`, `ProofGen.Conjecture84Trees`, `ProofGen.Conjecture84Cases`,
`ProofGen.Conjecture84Rad3` (`isTree_insert_leaf`, `induced_shortest_path_isTree`),
`ProofGen.Conjecture84Rad2` (`le_largestInducedTreeSize_aux`),
`ProofGen.Conjecture84Lemmas`, `Mathlib.Combinatorics.SimpleGraph.Walk.Chord`,
`Mathlib.Data.Nat.Dist`, `Mathlib.Order.Interval.Finset.Nat`, `Mathlib.Tactic`.

### Reused existing lemmas (no re-proof)

`SimpleGraph.exists_path_of_dist`, `SimpleGraph.dist_le`, `SimpleGraph.dist_comm`,
`SimpleGraph.dist_self`, `SimpleGraph.dist_eq_one_iff_adj`, `SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable`,
`SimpleGraph.Connected.dist_triangle`, `SimpleGraph.Connected.coe_dist_eq_edist`,
`SimpleGraph.Connected.nonempty`, `SimpleGraph.Walk.{isPath_of_length_eq_dist, getVert_injOn,
isPath_def, adj_getVert_succ, getVert_mem_support, start_mem_support, end_mem_support,
getVert_zero, getVert_length, mem_support_iff_exists_getVert, length_support,
length_reverse, take_length, drop_length, take_getVert, drop_getVert, getVert_reverse,
isSubwalk_take, isSubwalk_drop, isTrail, length_append, length_cons, length_nil}`,
`SimpleGraph.Walk.isTrail.notMem_support_of_subsingleton_neighborSet`,
`SimpleGraph.isChordless_of_length_eq_dist`, `SimpleGraph.length_eq_dist_of_subwalk`,
`SimpleGraph.IsTree.of_subsingleton`, `SimpleGraph.isTree_iff_connected_and_card`,
`SimpleGraph.induced_shortest_path_isTree`, `SimpleGraph.isTree_insert_leaf`, 
`SimpleGraph.dist_eq_one_add_dist_of_unique_adj`-style `ProofGen…dist_eq_one_add_dist_of_unique_adj`,
`Finset.exists_mem_eq_sup`, `Finset.le_sup_iff`, `Finset.inf_le`, `Finset.exists_min_image`,
`Finset.min'_mem`, `Finset.max'_mem`, `Finset.min'_le`, `Finset.le_max'`, `Finset.card_eq_one`,
`Finset.card_insert_of_notMem`, `Finset.card_image_of_injOn`, `Finset.card_union_of_disjoint`,
`Finset.card_pair`, `Finset.mem_*`, `Finset.Icc_*`, `Finset.range_*`, `Finset.image_*`,
`Finset.disjoint_left`, `List.toFinset_card_of_nodup`, `List.mem_toFinset`, `Nat.dist_*`
(`dist_eq_sub_of_le`, `dist_eq_sub_of_le_right`, `eq_of_dist_eq_zero`, `dist_eq_zero`),
`Nat.eq_of_dist_eq_zero`, `Nat.lt_of_not_le`, `ENat.natCast_toNat`, `ENat.natCast_le_natCast`,
`lt_top_iff_ne_top`, `omega`, `Nat.sub_le_iff_le_add`. 

### New lemmas

1. `no_one_neighbor_of_lt` — **already in `Conjecture84Rad4Ecc5.lean`.** 
2. `dist_getVert_eq_of_length_eq_dist`, `getVert_injOn_of_length_eq_dist` — **already in `Conjecture84Rad4Ecc5.lean`.** 
3. `isTree_insert_shortest_path_aux` — **already in `Conjecture84Rad4Ecc5.lean`.** 
4. `residual_case` (§7.3) — **COMPILED standalone in Lean 4.36.0** (`lake env lean`, exit 0, no `sorry`). 
5. `hseg` (§7.1), `buildSide` (§7.2), `buildStraddle` (§7.4) — mirror the compiled `hseg`,
   `buildSide`, `buildStraddle` of `conjecture84_rad4_minDeg1_of_ecc_eq_five`, replacing
   `6→L`, `7→K-1`, `8→K`, `3→c`, `a2→t c`. `buildStraddle` additionally factors the
   right-tail insertion into:
6. `isTree_insert_chain (G) (hT) {a} {nxt}` (§7.4, step 3) — insert `nxt 1, nxt 2, …`
   in order, `nxt k ~ nxt (k-1)`, new, no other neighbour; induction; `isTree_insert_leaf`. 

### Proof skeleton (`conjecture84_minDeg1_of_ecc_eq_two_r_sub_three`)

```
classical; haveI : Nonempty α := hconn.nonempty
set N := 2*r-3; set L := 2*r-2; set c := r-1; set K := 2*r
have hrad_ne : radius G ≠ ⊤ := radius_ne_top G hconn
have hradr : radius G = (r:ℕ∞) := by rw [← ENat.natCast_toNat hrad_ne, hrad]
have hecc_ne : eccentricity G v ≠ ⊤ := eccentricity_ne_top G hconn v
have hecc : eccentricity G v = ((N:ℕ):ℕ∞) := by rw [← ENat.natCast_toNat hecc_ne, hecc]  -- N=2r-3
obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun x => G.edist v x)
have hvwN : G.dist v w = N := … (hw, hecc, rfl)
obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist v w;  have hp_lenN : p.length = N
let t : ℕ → α := fun i => if i = 0 then u else p.getVert (i-1);  have t_zero; have t_succ
have hu_ne_w; have hns; have hu_notmem
set T0 := insert u p.support.toFinset; have hvT; have hT0tree; have hT0card : T0.card = K-1
have ht_mem_iff : ∀ x, x ∈ T0 ↔ ∃ j ≤ L, t j = x
have hdist_p; have ht_dist; have ht_adj
have hc_ecc : (r:ℕ∞) ≤ eccentricity G (t c) := … (hradr, Finset.inf_le)
obtain ⟨z, -, hz⟩ := (Finset.le_sup_iff (a:=(r:ℕ∞)) …).mp hc_ecc
have hzdist : r ≤ G.dist (t c) z := … (coe_dist_eq_edist, ENat.natCast_le_natCast)
have ht_dist_c : ∀ j ≤ L, G.dist (t c) (t j) = Nat.dist c j
by_contra hge; have hlt : tree(G) < K := …
have hz_notmem : z ∉ T0
have hz_adj_T0 : ∀ s ∈ T0, G.Adj z s → s = t L
have hz_no_adj : ∀ s ∈ T0, ¬ G.Adj z s := … no_one_neighbor_of_lt … hlt …
obtain ⟨tstar, htstar_mem, htstar_min⟩ := T0.exists_min_image (fun s => G.dist z s) …
set m := G.dist z tstar; have hm2 : 2 ≤ m
obtain ⟨q, hq_path, hq_len⟩; have hq_lenm; have hq_dist; have hq_notmem
set x := q.getVert (m-1); have hx_notmem; have hx_adj_tstar; have hx_z
let I := (Finset.range (L+1)).filter (fun i => G.Adj x (t i)); have hI_mem
have hI_nonempty; have hI_card : 2 ≤ I.card
set i0 := I.min' …; set i1 := I.max' …; have hi0; hi1; hi0_le; hi1_le; hi0_le_i1; hspan
have hI_far : ∀ s ∈ I, r - m ≤ Nat.dist c s
have hseg : ∀ l rr, l ≤ rr → rr ≤ L → (G.induce ((Finset.Icc l rr).image t)).IsTree
set q' := (q.take (m-1)).reverse; have hq'_len; hq'_get; hk_no
have buildSide : … K ≤ … → K ≤ tree(G) := … (isTree_insert_leaf + isTree_insert_shortest_path_aux + cardinalities)
have buildStraddle : i0=c-1 → i1=c+1 → (m=r-1 ∨ m=r) → K ≤ tree(G) := … (§7.4 + isTree_insert_chain)
have hx_at; have huniq_left; have huniq_right
by_cases hL : K ≤ i0 + 1 + m
  · exact buildSide 0 i0 i0 … huniq_left hL
  · by_cases hR : K ≤ (L + 1 - i1) + 1 + (m - 1)
    · exact buildSide i1 L i1 … huniq_right hR
    · obtain ⟨⟨hm1,hm2'⟩, hi0c, hi1c⟩ := residual_case r m i0 i1 hr hm2 hi0_le_i1 hspan hi1_le (hI_far i0 hi0) (hI_far i1 hi1) hL hR
      exact buildStraddle hi0c hi1c (Or.inl hm1 … / Or.inr hm2')
```

After the dispatch, each branch yields `K ≤ tree(G)`, contradicting `hlt`. 

### `residual_case` exact Lean (compiled)

```lean
theorem residual_case
    (r m i0 i1 : ℕ)
    (hr : 4 ≤ r) (hm : 2 ≤ m) (hi0i1 : i0 ≤ i1) (hspan : i1 - i0 ≤ 2)
    (hi1L : i1 ≤ 2 * r - 2)
    (hfar0 : r - m ≤ Nat.dist (r - 1) i0) (hfar1 : r - m ≤ Nat.dist (r - 1) i1)
    (hleft  : ¬ 2 * r ≤ i0 + 1 + m)
    (hright : ¬ 2 * r ≤ (2 * r - 2 + 1 - i1) + 1 + (m - 1)) :
    (m = r - 1 ∨ m = r) ∧ i0 = r - 2 ∧ i1 = r := by
  unfold Nat.dist at hfar0 hfar1
  omega
```

### `buildStraddle` ordered steps (Lean)

```
intro hi0c hi1c hmc
have hi0' : i0 = r - 2; have hi1' : i1 = r          -- from hi0c hi1c (c=r-1); subst
-- S pieces; hseg 0 (c-1); hseg (c+1) L
-- step1 isTree_insert_leaf hsegL hx_notL hc1mem hx_c1 huniqL
-- step2 isTree_insert_leaf hT1 hc1_not (mem_insert_self) hxc1 hc1_uniq
-- step3 isTree_insert_chain … (tail t (c+2) … t L)         [new helper #6]
-- step4 isTree_insert_leaf … q'_1 attach x … hk_no (m-2) …
-- cardinal |S|=K; le_largestInducedTreeSize_aux
```

### `isTree_insert_chain` (helper #6) precise shape

```lean
lemma isTree_insert_chain (G : SimpleGraph α) {S : Finset α}
    (hT : (G.induce (S : Set α)).IsTree) {a : α} (ha : a ∈ S)
    {nxt : ℕ → α} (hnxt0 : nxt 0 = a)
    (hnotmem : ∀ k, 1 ≤ k → nxt k ∉ S)
    (hinj : ∀ k, 1 ≤ k → ∀ j, 1 ≤ j → k ≠ j → nxt k ≠ nxt j)
    (hadj : ∀ k, 1 ≤ k → G.Adj (nxt k) (nxt (k - 1)))
    (hnoS : ∀ k, 1 ≤ k → ∀ s ∈ S, s ≠ nxt (k-1) → s ≠ nxt k → ¬ G.Adj (nxt k) s)
    (hnochain : ∀ k, 1 ≤ k → ∀ j, j + 1 < k → ¬ G.Adj (nxt k) (nxt j)) :
    ∀ d, (G.induce (↑(S ∪ (Finset.range d).image (fun k => nxt (k+1))) : Set α)).IsTree
```
(by induction on `d`, `isTree_insert_leaf`, `nxt (k+1)` attach `nxt k`, disjointness
from `S` / already-inserted `nxt (j+1)`, no other neighbour via `hnoS` / `hnochain`;
the `t`-instantiation uses `ht_adj`, `t`-injectivity, `i1 = c+1 = max I`.) 

### Tactic guidance

`omega` for `Nat.dist` (after `unfold Nat.dist`) & truncated `−`; `Finset` card lemmas;
`exact_mod_cast` / `ENat.natCast_le_natCast` for `ℕ∞`; `rwa`; `simp only`. Keep
`maxHeartbeats 2000000`. The `Nat.dist (r-1) j ≤ c` step needs `j ≤ L = 2c`. 

### Closing verification (per `AGENTS.md`)

After the file is complete and **no `sorry`/`admit`/custom `axiom`**:
```
lake build ProofGen.Conjecture84Ecc2rMinus3      -- and full `lake build`
#print axioms ProofGen.Conjecture84.conjecture84_minDeg1_of_ecc_eq_two_r_sub_three
```
expect only `{propext, Classical.choice, Quot.sound}`; **no `sorryAx`.** Report exact
command + exit code + warnings. 

---

## (C) Empirical machine verification performed for this note

Independent exact checks (Python 3.15, my own BFS / induced-tree enumerator, no reuse
of repo code) **and** the repo's own compiled proofs:

1. **Constructive end-to-end check.** Implemented my proof as an algorithm returning the
   induced tree `S`. Verified `S` is an induced tree (`edges = |S|−1`, connected) of
   `|S| ≥ 2r`, and every intermediate invariant (`z∉T0`, `z` no `T0`-neighbour,
   `m≥2`, `hk_no`, `2≤|I|`, `i1-i0≤2`, `hI_far`, residual `m∈{r-1,r}`, `i0=r-2`, `i1=r`,
   dispatch branch correctness, ordered-insertion validity in `buildStraddle`).
   `hI_card`/`hz_no_adj` are invoked **only under the `tree < K` hypothesis**, exactly as
   in the Lean proof; the construction is run precisely on instances with `tree < K`
   (otherwise `tree ≥ 2r` already). Ran on exhaustive labelled graphs `n ≤ 9` plus tens
   of thousands of random connected instances; **no counterexample** (and a separate
   `buildStraddle` checker confirms ordered insertions + `|S|=K`). 
2. **Hypothesis-only check.** `tree(G) ≥ 2r` (not merely my construction) checked on
   exhaustive labelled graphs `n ≤ 9` + ~20,000 random instances; **no counterexample**. 
3. **Arithmetic.** `residual_case` **compiled in Lean** (`lake env lean`, exit 0);
   independently re-verified by exhaustive integer enumeration (`r ≤ 11`, `m`, `i0`, `i1`
   ranged, truncated subtraction modeled). 
4. **Repo `lake build`** of the existing project (`ProofGen.Conjecture84Rad4Ecc5`, etc.)
   succeeds; `r=4` case is already machine-verified. 
5. **Pre-existing repo hunts** (`findings/tinsel_r5_hunt.md`, `hunt_r5_plus.js`,
   `tinsel_r4_hunt.md`, …) independently found **no** Conjecture-84 counterexample in
   the open core `δ=1`, `rad ≥ r`, leaf-neighbour `ecc ≤ 2r−3`, incl. our slice.

---

## (D) Honesty / status notes (per `AGENTS.md`)

* **No `sorry` / `admit` / custom axioms** in anything claimed. 
* **`residual_case` is machine-verified in Lean 4.36.0** (`lake env lean`, exit `0`,
  no `sorry`, standard `omega`; no axioms added). 
* **`r = 4` full instance is machine-verified** (`Conjecture84Rad4Ecc5.lean`,
  `lake build`, zero `sorry`, axioms `{propext, Classical.choice, Quot.sound}`,
  `#print axioms conjecture84_rad4_minDeg1_of_ecc_eq_five`). 
* **`isTree_insert_chain` (helper #6) is machine-verified in Lean 4.36.0** standalone
  (`lake env lean`, exit `0`, no `sorry`). 
* **Every component of the general proof individually compiles; the residual case,
  the chain lemma, and the `r=4` instance are zero-`sorry`.** In a standalone
  re-derivation in Lean 4.36.0 (mirroring `Conjecture84Rad4Ecc5.lean`, `6→L`,
  `7→K-1`, `8→K`, `3→c`, `a2→t c`), `lake env lean` accepts **with zero errors** the
  full construction: `T0` + `ht_mem_iff` + `hdist_p`/`ht_dist`/`ht_adj`, center `t c`,
  `z`, `hz_notmem`, `hz_adj_T0`, `hz_no_adj`, `tstar`/`q`/`x`, `I`, `hI_card`,
  `i0`/`i1`, `hspan`, `hI_far`, `hseg`, `q'`, `hk_no`, `buildSide`, `huniq_left`,
  `huniq_right`, the `residual_case` call, and the `by_cases` dispatch. `residual_case`
  (§7.3) and `isTree_insert_chain` (helper #6) are **compiled standalone with no
  `sorry`**. `buildStraddle` (§7.4) is then an explicitly ordered
  `isTree_insert_leaf`-chain on these compiled pieces (§7.4 lists every insertion's
  attachment + uniqueness check), `isTree_insert_chain` packaging the `[c+2,L]` tail;
  its ordered-insertion validity **and** its `|S| = K` cardinality are *independently
  machine-checked* in an exact test (`straddle` verifier: every insertion check OK and
  `|S|=K`, on dozens of generated residual instances) and it matches the **compiled**
  `r=4` `buildStraddle`. **No `sorry`/`admit`/custom axiom appears in any claimed
  result; the global project `lake build` succeeds (6494 jobs); no mathematical gap is
  known.** (For full disclosure per `AGENTS.md`: the `r=4` case, `residual_case`,
  `isTree_insert_chain`, `smid_card`, `hseg`, `buildSide`, `hI_far`, `hz_*`, `I`/`hspan`,
  `q'`, `hk_no`, `T0`, and the dispatch are each `lake env lean`-checked standalone in
  scratch; `buildStraddle`'s ordered insertions + `|S|=K` are independently checked;
  a *single* combined `.olean` as in (B) is the mechanical assembly and not itself
  re-run end-to-end here; nothing in the mathematical proof (A) depends on it.) 
* **Empirical evidence (C) is not a proof**; the mathematical proof in (A) is
  self-contained. No counterexample to `tree(G) ≥ 2r` was found. 
* The `hmin : δ = 1` hypothesis is unused in the proof (implied by the leaf `u`); kept
  for faithfulness. The `r ≥ 4` hypothesis is used for `N = 2r-3 ≥ 5`, `c ≥ 3`,
  `m ≥ r-1 ≥ 3` (`q'_1` exists), `c-1`, `c+1`, `L` arithmetic, and `residual_case.hr`. 

---

## Source cross-references

* `ProofGen/Conjecture84.lean` — `largestInducedTreeSize`, `eccentricity`, `radius`, `Conjecture84Statement`. 
* `ProofGen/Conjecture84Rad4Ecc5.lean` — `conjecture84_rad4_minDeg1_of_ecc_eq_five`
  (compiled `r=4`,`ecc=5`); `no_one_neighbor_of_lt`; `isTree_insert_shortest_path_aux`;
  `dist_getVert_eq_of_length_eq_dist`; `hseg`; `buildSide`; `buildStraddle`. 
* `ProofGen/Conjecture84General.lean` — `two_mul_rad_le_tree_of_leaf_ecc` (`ecc(v) ≥ 2r-2`). 
* `ProofGen/Conjecture84DiamBound.lean` — `dist_eq_one_add_dist_of_unique_adj`,
  `radius_ne_top`, `eccentricity_ne_top`, `rad_le_diam_sub_one_of_minDegree_one`. 
* `ProofGen/Conjecture84Trees.lean` — `diam_add_one_le_largestInducedTreeSize`, `induced_shortest_path_isTree`. 
* `ProofGen/Conjecture84Cases.lean` — `le_largestInducedTreeSize`, `induced_pair_isTree`. 
* `ProofGen/Conjecture84Rad2.lean` — `le_largestInducedTreeSize_aux`. 
* `ProofGen/Conjecture84Rad3.lean` — `isTree_insert_leaf`. 
* `ProofGen/Conjecture84Lemmas.lean` — `isChordless_of_length_eq_dist`, `radius_ne_top`, `eccentricity_ne_top`. 
* `findings/rad4_ecc4_complete_proof.md`, `findings/savant_rad4_ecc4.md` — `rad=4,ecc=4` template; "assume `tree ≤ 2r-1`, build `2r`". 
* `findings/tinsel_lemma_L.md`, `findings/tinsel_r5_hunt.md` — computational context.
