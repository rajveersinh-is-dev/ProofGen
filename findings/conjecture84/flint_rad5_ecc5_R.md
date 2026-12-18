# Residual R at `rad = 5`, `ecc(v) = 5` — closing attempt via the external vertex and the three-consecutive witnesses

**Author.** flint (this session's analysis note)
**Sources.** `findings/nemotron_rad5_ecc5.md` (reduction + Theorem 3), `findings/savant_rad5_ecc5.md` (§6.5, §7), `findings/tinsel_rad5_general.md` (§3, §5, §7), `findings/rad4_ecc4_complete_proof.md` (the `r = 4` completion), `findings/mimo_lemma_M_gen.md`, `findings/nemotron_rad5_ecc5_check.js`, `findings/nemotron_d4_check.js`, `findings/nemotron_d4one_check.js`
**Status of this note.** Closing attempt for the single remaining residual configuration R of the
`rad = 5`, `δ = 1`, `ecc(v) = 5` subcase of WOWII Conjecture 84. **Not a proof.** No Lean claim is made.

---

## 1. The residual R, restated (with the sharp `|N| ≥ 5`)

Under the standing assumptions

```
G finite, simple, connected, δ(G) = 1, rad(G) = 5, u leaf with N(u) = {v},
ecc(v) = 5, diam(G) ∈ {6, 7, 8},   tree(G) ≤ 9        (assumed for contradiction)
```

the nemotron reduction (`nemotron_rad5_ecc5.md` §2, §4) isolates **one** configuration that is not
otherwise settled:

> **Residual R.**
> 1. `P = x_0 x_1 … x_8` is a longest induced path (`m = 8`; no induced `P_10`).
> 2. `z` is the **unique** vertex with `d(z, x_4) = 5`; necessarily `z ~ x_0` and `z ~ x_8`
>    (Lemma 5.1 + Lemma 5.2: a single-`P`-neighbour witness would give an induced `P_10`).
>    Hence `C := G[{z, x_0, …, x_8}]` is an induced `C_10`.
> 3. `v ∉ P` (and `u ∉ P`); by Lemma 5.5 the closest point of `P` to `v` is `x_4`, so
>    `x_4 ∈ N := N_P(v)`. Lemma 6.3 settles `|N| = 2` (⇒ `C − {x_s} + v` is a 10-tree), so
>    `|N| ≥ 3`; the **exact** enumeration of the core `H_N = C_10 + v(N) + u` over all `N ∋ 4`
>    (`nemotron_rad5_ecc5_check.js`, Part A) shows that `tree(H_N) ≥ 10` **iff** `|N| ≤ 4`,
>    and that for all **163** sets with `|N| ≥ 5`, `tree(H_N) = 9` and `rad(H_N) ≤ 4`.
>    Therefore, in R: **`|N| ≥ 5`**.
> 4. `u` is a leaf, `N(u) = {v}`.
> 5. `ecc(v) = 5` and `rad(G) = 5`.

The last condition is the one that forces the **external** structure: Part B of the enumeration gives
`max ecc_core(v) = 4` over the residual cores, so the vertex (or vertices) witnessing `ecc(v) = 5`
lie **outside** the `C_10`-core; the canonical such vertex is the far end `β` of a length-5 geodesic
`v = a_0, a_1, a_2, a_3, a_4, β` (`T_0 = {u, v, a_1, a_2, a_3, a_4, β}` an induced path on 7 vertices).

The task's focus: **close R** by using the external vertex at distance 5 from `v` **and** the
three-consecutive witnesses `w_t`.

---

## 2. The new three-consecutive lemma (nemotron, Theorem 3) — restated

Under R and `tree(G) ≤ 9`:

> **Three-consecutive lemma.** For each `t ∈ {1, …, 7}`, the shifted longest path
> `P_t := C − {x_t}` (an induced path on 9 vertices — a `C_10` minus one vertex, hence `m = 8`
> and therefore longest) admits a witness `w_t` with `d(w_t, m_t) = 5`, where `m_t` is its middle
> vertex, and necessarily
>
> ```
> w_t ~ x_{t-1},  x_t,  x_{t+1}.
> ```
>
> **Proof sketch.** `P_t` is longest, so under `tree ≤ 9` its witness `w_t` has **two** `P_t`-neighbours
> (one would give `P_t + w_t` = induced `P_10` → an induced 10-tree, done). Lemma 5.1 applied to `P_t`
> puts those two neighbours among the ends `x_{t-1}` and `x_{t+1}`. Then the set
> `S_t := (C − {x_{t-1}}) ∪ {w_t}` would be an induced tree on 10 vertices unless `w_t ~ x_t`;
> since we are in the residual, `w_t ~ x_t` must hold. ∎

**Consequence (ladder).** Under R ∧ `tree ≤ 9`, for all `t = 1…7`:

```
w_1 ~ x_0, x_1, x_2        w_4 ~ x_3, x_4, x_5        w_7 ~ x_6, x_7, x_8
w_2 ~ x_1, x_2, x_3        w_5 ~ x_4, x_5, x_6
w_3 ~ x_2, x_3, x_4        w_6 ~ x_5, x_6, x_7
```

This is a genuine rigidity: every shifted longest path `P_t` is "closed" only by a witness adjacent
to a consecutive triple of the cycle.

---

## 3. Closing attempt: external vertex at `d(v, ·) = 5` + the ladder

### 3.1 The spare arm (the external vertex at distance 5 from `v`)

Let `β` (the far end, savant: `w`) satisfy `d(v, β) = 5` with geodesic
`v = a_0, a_1, a_2, a_3, a_4, β`. Then `T_0 := {u, v, a_1, a_2, a_3, a_4, β}` is an induced path on 7
vertices (`diam + 1`-type argument, savant §2 / agent2c Lemma 5), and `v ~ x_4` because `x_4 ∈ N`.

The candidate 10-trees built from this spare arm:

- **(Arm + core tail, type I.)** For `j ∈ N` with `j ≤ 6`:
  `S_j := T_0 ∪ {x_j, x_{j+1}, x_{j+2}}` has 10 vertices and the shape of a tree (the arm path
  `u−v−a_1−a_2−a_3−a_4−β` plus the core tail `v−x_j−x_{j+1}−x_{j+2}`). It is an **induced** tree iff
  `j ∈ N` and no chord exists.
- **(Arm + shifted path, type II.)** With `P_5 = x_4 x_3 x_2 x_1 x_0 z x_8 x_7 x_6` (ends `x_4`, `x_6`;
  `m = x_0`; `w_5 ~ x_4, x_5, x_6`) and the arm attached at the end `x_4`: sub-paths such as
  `β, a_4, a_3, a_2, a_1, v, x_4, x_3, x_2, x_1` give induced paths on 10 vertices **iff** chord-free.

### 3.2 Chord analysis — where the arm splice can fail

For `S_j` the **only** possible chords are arm–core chords involving `a_1` or `a_2`:

```
d(a_i, x_k) ≥ |d(v, x_k) − d(v, a_i)| = |1 − i|,
```

so `a_i ~ x_k` (a chord) is possible only for `i ≤ 2`. For `i ≥ 3` the chord is forced absent. Also
`β ~ x_k` is impossible since `d(β, x_k) ≥ d(β, v) − d(v, x_k) = 4 > 1`. Core–core chords are absent
(the `C_10` is induced), and `u` is a leaf.

Hence:

> **Finiteness observation.** The arm-based 10-tree candidates fail only through a **finite**
> chord pattern: `a_1 ~ x_k` or `a_2 ~ x_k` for `k ∈ {j, j+1, j+2}` (type I) or `k` in the chosen tail
> (type II). Since `|N| ≥ 5` and `4 ∈ N`, `N ∩ {0,…,6}` has at least three elements, so there are at
> least three candidate attachment points `j`.

### 3.3 What a successful closing would look like

A closing proof of R would show: for the shifted paths `P_t` and witnesses `w_t` forced by the ladder,
the spare arm `T_0` can be spliced into a segment tree of `P_t ∪ {t} ∪ Q` (the Lemma M/Seg situation)
to reach `2r = 10` vertices — the direct analogue, at `r = 5`, of the final steps of the `r = 4`
completion (`rad4_ecc4_complete_proof.md` §§4–6, where the Bad patterns were closed by shifted paths
such as `P_z = w − a_3 − a_2 − z − z_2 − z_3 − z_4` and priority constructions).

---

## 4. Where the attempt stands and the exact minimal obstruction

The closing route "external vertex at `d(v,·) = 5` + three-consecutive witnesses `w_t`" has now been
made precise at three levels:

1. **Core level.** `C_10 + v(N) + u` has `tree = 9`, `rad ≤ 4` for every residual `N` with `|N| ≥ 5`.
   Radius 5 must come from outside; the arm end `β` is exactly such an outside vertex at distance 5
   from `v`.

2. **Ladder level.** The three-consecutive lemma forces `w_t ~ x_{t-1}, x_t, x_{t+1}` for all `t`, i.e. it
   forces every shifted longest path `P_t` to be "cycle-closed" by its witness.

3. **Spare level.** To convert `tree = 9` into a 10-tree one must splice the spare arm (external
   vertex at distance 5 from `v`) into a segment tree of a shifted path — the through-vertex / spare-arm
   move that closed the `r = 4` Bad patterns and that the **Isometric Deficit Lemma** (`tinsel_rad5_general.md`
   §7) states, unproved, for the diametral/isometric version.

**The exact minimal obstruction** identified by this attempt:

> **Missing lemma (r = 5 form; the minimal statement to close residual R).** Under residual R and
> `tree(G) ≤ 9`, for the shifted longest path `P_t = C − {x_t}` whose witness `w_t` (ladder, `j = 1`)
> attaches to the ends `x_{t-1}, x_{t+1}`, **either** an induced tree on `2r = 10` vertices is obtained
> by splicing the spare arm `T_0` (external vertex at distance 5 from `v`) into a segment tree of
> `P_t ∪ {w_t}` at a window disjoint from the witness window, **or** the spare-arm/through-vertex
> configuration is genuinely exceptional.

Equivalently (restricted forms previously isolated): prove the **restricted through-vertex invariant**
(C′): for the leaf pair `(u, v)`, `G − u` contains an induced tree on `2r − 1 = 9` vertices containing
`v` — then `+u` gives the 10-tree immediately. This is the statement that would close R in one line,
and it is *not* proved anywhere.

The specific sub-obstruction in the current attempt: the spare arm `T_0` attaches at `v`, which is
adjacent to `≥5` vertices of the cycle (`|N| ≥ 5`, `x_4 ∈ N`); the "window" where the spare may attach
is therefore not freely choosable, and the disjointness/shortness conditions of the Isometric Deficit
Lemma must be checked against the actual ladder witnesses. The `r = 4` proof closed the Bad patterns by
forcing the spare to sit at `m`-distances `≤ 3` with forced absences; the same forcing has not yet been
carried out at `r = 5` for the ladder-generated configurations.

---

## 5. Conclusion of the attempt

- **Closed so far:** all of R except the final "spare + ladder → 10-tree" forcing. The enumeration and
  the ladder are now fully exploited up to the last step.
- **Not closed:** residual R. The attempt to close it via the external vertex at distance 5 from `v`
  and the three-consecutive witnesses `w_t` reduces the goal to a sharp finite/substantive lemma (the
  spare-arm / through-vertex forcing), which is precisely the missing lemma of `nemotron_rad5_ecc5.md §7`
  and `tinsel_rad5_general.md §7`.

**Verdict.** The single remaining residual configuration R is *structurally* narrowed to the
ladder-plus-spare situation; the missing step is the through-vertex/spare-arm lemma (r = 5 form) that
would exhibit an induced 10-tree in `G − u` containing `v` (⇒ `tree(G) ≥ 10`). Until that lemma is
proved, R stands as the last open door of the `rad = 5`, `ecc(v) = 5` subcase of WOWII Conjecture 84.
