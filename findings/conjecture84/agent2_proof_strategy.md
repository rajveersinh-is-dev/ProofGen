# WOWII Conjecture 84 — Proof Strategy Analysis (Subagent 2: Proof Strategist)

**Conjecture (WOWII #84, E. DeLaVina, *Written on the Wall II, Conjectures of Graffiti.pc*).**
For every finite simple connected graph `G` with `δ(G) > 0`,

```
tree(G) ≥ 2 · rad(G) / δ(G).
```

This document is a **rigorous, honest analysis + lemma decomposition**, focused on the
`δ(G) ≥ 2` case and especially the `δ(G) = 1` case (`tree(G) ≥ 2·rad(G)`).

It answers the required dichotomy explicitly:

- **No explicit counterexample family with `δ(G)=1` and `tree(G) < 2·rad(G)` is constructed.**
- **The `δ(G)=1` case is *not* fully proven here.** Instead, the conjecture is **proven
  rigorously for `δ(G) ≥ 2`, rigorously reduced to the `δ(G)=1` case, the `δ=1`
  tree-subcase is proven, and the *exact obstruction* for the remaining `δ=1` core is
  isolated as a single minimal open lemma.** The conjecture is listed in this project as
  `research open` (`erdos-479-research/PROBLEM_SCORING.md`, source `formal-conjectures` WOWII
  `GraphConjecture84`); we do not claim a complete resolution.

All empirical evidence below is **computational search, not a machine-checked proof.**
No Lean code is added or modified; nothing is `sorry`-ed; we make no Lean-verification
claims (see §10).

---

## 0. Executive summary / verdict

| Claim | Status |
|---|---|
| Definitions pinned down from `ProofGen/Conjecture84.lean` | **Done** (§1) |
| `tree(G) ≥ 1`, `1 ≤ tree(G) ≤ n`, `tree=n` iff `G` is a tree | **Proven** (§4) |
| `tree(G) ≥ diam(G) + 1` (induced geodesic) | **Proven** (§4, L2) |
| `rad(G) ≤ diam(G) ≤ 2·rad(G)`, `rad ≤ n/2`, `rad ≥ 1` (n≥2) | **Proven / standard** (§4, L3,L5) |
| Integer reformulation `tree·δ ≥ 2·rad` (δ>0) | **Proven** (§4, L7) |
| `rad(G)` finite, `(radius G).toNat` exact (no `⊤` pitfall) | **Proven / noted** (§4, L11; §10) |
| **δ(G) ≥ 2 case: `tree(G) ≥ 2·rad(G)/δ(G)`** | **PROVEN, elementary, complete** (§5, Theorem A) |
| **Conjecture ⇔ δ=1 case `tree(G) ≥ 2·rad(G)`** | **PROVEN reduction** (§6, Theorem B) |
| δ=1 **tree** subcase `tree ≥ 2·rad` | **PROVEN** (§7.4, Corollary C1) |
| δ=1 case in general `tree(G) ≥ 2·rad(G)` | **OPEN here; exact obstruction isolated** (§7.3, Lemma M1; §9) |
| δ=1 **counterexample** `tree < 2·rad` | **Not found; none constructed** (§8) |
| `tree(G) ≥ 2·rad(G)` *for all* connected `G` (no δ factor) | **FALSE** (C4 etc.; §8.3) |
| Machine verification of the δ=1 core in Lean | **Not done; no `sorry`; baseline `lake build` passes** (§10) |

**One-sentence verdict.** Conjecture 84 is **fully proved for `δ(G) ≥ 2` by an elementary
two-line argument** (`tree ≥ diam+1 ≥ rad+1`, `2rad/δ ≤ rad` for `δ≥2`); the entire
conjecture **reduces to the single `δ(G)=1` statement `tree(G) ≥ 2·rad(G)`**; that
`δ=1` statement **holds for all trees**, has **strong empirical support and no
counterexample**, but **its exact obstruction is the requirement to produce `2rad − diam − 1`
extra chord-free vertices on top of an induced diameter path**, which we isolate as the
minimal missing lemma **M1** and **do not prove** here.

---

## 1. Exact definitions (as in `ProofGen/Conjecture84.lean`)

The Lean file defines, on a `Fintype α`, `DecidableEq α`, `SimpleGraph α` `G`, `[DecidableRel G.Adj]`:

- **eccentricity** `ecc(v) = eccentricity G v = Finset.univ.sup (fun w => G.edist v w) : ℕ∞`.
- **radius** `rad(G) = radius G = Finset.univ.inf (fun v => ecc(v)) : ℕ∞`.
- **`tree(G) = largestInducedTreeSize G : ℕ`**, defined as
  `sSup { k : ℕ | ∃ S : Finset α, (G.induce (S : Set α)).IsTree ∧ S.card = k }`.
  i.e. **`tree(G)` = the maximum number of vertices of an *induced* subtree.**
  (`Mathlib` `SimpleGraph.IsTree` = `Connected ∧ IsAcyclic`.)
- **`δ(G) = G.minDegree`** (`Mathlib`, `0` if no edges; here `0 < δ`.)
- **`Conjecture84Statement`**:
  `∀ {α} [Fintype α] [DecidableEq α] [Nontrivial α] (G) [DecidableRel G.Adj],
   G.Connected → 0 < G.minDegree → 2 * (radius G).toNat / δ(G) ≤ tree(G)`,
  with the inequality in `ℝ` (`2 * rad / δ` real division; `tree` cast to `ℝ`).

We use the equivalent real form `tree(G) ≥ 2·rad(G)/δ(G)`, `rad = (radius G).toNat`.

---

## 2. Standing assumptions and notation

Throughout, `G` is **finite, simple, connected**, on `n ≥ 1` vertices, with **`δ(G) ≥ 1`**
(`0 < δ`, i.e. no isolated vertices; connected + nontrivial ⇒ `n ≥ 2`, in fact `δ ≤ n−1`,
and `n ≥ 2` since `δ ≥ 1`). Write

```
n = |V(G)|,  r = rad(G),  d = diam(G),  δ = δ(G),  tree = tree(G).
```

All quantities are **integers** `tree, r, d, δ ∈ ℕ`, `n ∈ ℕ_{≥1}`. The only real object is
the final comparison `tree ≥ 2r/δ`. `δ ≥ 1` because `δ > 0` integer.

- **`diam(G)`** = `max_v ecc(v)` (`ℕ`, finite when connected; not directly in the Lean file
  but standard; we only use it inside proofs).
- **geodesic / shortest path** = `G.Walk.IsPath` realizing `edist`.
- **induced** `G[S] = G.induce S`; **leaf** = vertex of `degree = 1`;
  **`ℓ`-attach** = add a leaf.

---

## 3. Formal statement being analyzed

```lean
def Conjecture84Statement : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj],
    G.Connected → 0 < G.minDegree →
    2 * ((radius G).toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ)
```

Goal shapes used below: `tree·δ ≥ 2·rad` (integer), or `tree ≥ 2rad/δ` (real).

---

## 4. Basic invariant lemmas (all provable; Mathlib anchors noted)

We list the minimal facts. `(Mathlib: …)` gives the relevant existing lemma name in
`Mathlib/Combinatorics/SimpleGraph/` where known.

- **L0. `1 ≤ tree(G) ≤ n`.** A singleton `{v}` induces a tree (`IsTree.of_subsingleton`;
  `IsTree.coe_singletonSubgraph`); any induced subtree has `≤ n` vertices; finite `sSup`
  attained. Empty graph never needed. `tree(G) ≥ 1`. *(Self-contained.)*
- **L1. `tree(G) = n` iff `G` is a tree; `tree(G) ≤ n−1` if `G` has a cycle.**
  `G` itself induces `G`; `G.IsTree → tree=n`. Conversely a connected induced subtree on
  `n` vertices is `G`. If `G` has a cycle, no `n`-vertex induced subtree is a tree.
  *(Self-contained + `IsTree.ncard_edgeSet_add_one`.)*
- **L2. `tree(G) ≥ diam(G) + 1`.** *Proof.* `d=diam`, pick `u,v` with `dist(u,v)=d`. A
  **geodesic** `P = v0…vd` (`u=v0`, `v=vd`; `Mathlib Connected.exists_walk_length_eq_edist`)
  has no repeated vertices and **no chords**: any `vi~vj`, `j ≥ i+2`, would shorten
  `dist(u,v)`. Hence `G[{v0,…,vd}] ≅ P_{d+1}`, an induced tree on `d+1` vertices, so
  `tree ≥ d+1`. ∎ *(Self-contained; `Walk.IsPath`, `edist_le`.)*
  - In particular `tree(G) ≥ rad(G)+1` (using L3 `d ≥ r`). **L4.**
- **L3. `r ≤ d ≤ 2r`.** `r = min ecc ≤ max ecc = d`. And `dist(u,v) ≤ dist(u,c)+dist(c,v) ≤
  r+r = 2r` for any `u,v`, `c` center ⇒ `d ≤ 2r`. ∎ *(Self-contained.)*
- **L5. `r ≤ n/2` (`n ≥ 2r`).** Standard graph-theoretic fact for connected `G`, `n≥1`.
  (Note: `r ≤ diam` (**L3**) and `diam ≤ n−1` give only `r ≤ n−1`; the sharper `n ≥ 2r`
  needs `rad = min_v ecc(v)`. **Caution:** `rad ≤ ⌈diam/2⌉` is **FALSE** — e.g. `C4` has
  `rad=diam=2`. Only `rad ≤ diam ≤ 2rad` holds.) **Not load-bearing:** Theorem A uses only
  L2+L3; **C1 (§7.4) proves `n ≥ 2r` for trees directly** via tree-diameter; M1 does not
  need L5. *(Standard; not separately re-proven here.)*
- **L6. `r ≥ 1`.** `n ≥ 2` connected, `δ≥1`. `r=0` iff `n=1` (center dominates all iff
  `n=1` for `δ≥1`; `K1` excluded by `Nontrivial` + `δ>0`). ∎
- **L7. Integer reformulation.** `tree,r,δ ∈ ℕ`, `δ ≥ 1`, `tree→ℝ`. Then
  `tree ≥ 2r/δ ⇔ tree·δ ≥ 2r`. *Proof.* `δ>0`, clear denominator; `tree·δ ∈ ℕ`. ∎
- **L8. δ facts.** `δ = G.minDegree`; `δ≥1` ⇔ no isolated vertex; `δ=1` ⇔ `δ≥1 ∧ ∃ leaf`
  (**has a vertex of degree 1**); `δ≥2` ⇔ every vertex degree `≥2`. Connected + `δ≥1` ⇒
  `n ≥ 2`, `n ≥ δ+1`. *(Mathlib `minDegree_pos_of_nontrivial`,
  `IsTree.minDegree_eq_one_of_nontrivial`, `IsTree.exists_vert_degree_one_of_nontrivial`,
  `IsTree.exists_ne_and_degree_eq_one`, `degree_eq_one_iff_existsUnique_adj`.)*
- **L9. Leaf extension.** If `T ⊆ V` induces a tree `G[T]`, `v ∉ T`, `v` is a **leaf** in
  `G`, and `N(v) ⊆ {u}` with `u ∈ T`, then `G[T ∪ {v}]` is a tree (`tree` can grow by 1).
  *Proof.* `v` adds one vertex, one edge `uv`, no cycle, stays connected. ∎ *(Self-contained.)*
- **L10. Leaf removal.** `δ=1`, `ℓ` a leaf, `G' = G − ℓ`. `G'` connected, `n≥2`. Any induced
  tree in `G'` is induced in `G` ⇒ `tree(G') ≤ tree(G)`. **Not** always
  `tree(G) ≥ tree(G')+1` (need the neighbor of `ℓ` inside the max tree). *(Mathlib
  `Connected.induce_compl_singleton_of_degree_eq_one`.)* Caution flagged for any induction.
- **L11. Radius finiteness / `toNat`.** Connected finite ⇒ `edist(u,v) ≠ ⊤ ∧ finite`
  (`edist_ne_top_iff_reachable`), `ecc(v) ≠ ⊤`, `rad(G) ≠ ⊤`; `(rad(G).toNat : ℕ)` equals
  the genuine integer radius `r`; `ENat.natCast_toNat`. **Caveat:** `⊤.toNat = 0`, so a
  proof *must* use `rad(G) ≠ ⊤`; otherwise `toNat` would silently yield `0`. *(Mathlib
  `ENat`, `ℕ∞`.)*

---

## 5. Theorem A — the `δ(G) ≥ 2` case (COMPLETE rigorous proof)

> **Theorem A.** Let `G` be finite simple connected, `n ≥ 2`, `r = rad(G)`, `tree = tree(G)`.
> If **`δ(G) ≥ 2`** then `tree(G) ≥ 2·rad(G)/δ(G)`. In fact **`tree(G) ≥ rad(G)+1 > rad(G)
> ≥ 2·rad(G)/δ(G)`.**

*Proof.* Let `r=rad`, `δ=δ(G) ≥ 2`, `tree=tree(G)`.

1. By **L2**, `tree ≥ diam(G) + 1`.
2. By **L3**, `diam(G) ≥ rad = r`. Hence `tree ≥ r + 1`.
3. Compute the right-hand side. Since `δ ≥ 2` and `r ≥ 0`,
   `2r/δ ≤ 2r/2 = r`.   (Because `x ↦ 2r/x` decreasing on `x>0`, or `2r ≤ r·δ`.)
4. Therefore `tree ≥ r + 1 > r ≥ 2r/δ`. ∎

All steps are integer-friendly; casting `tree,r,δ ∈ ℕ` to `ℝ` preserves inequalities. By
**L7** equivalently `tree·δ ≥ (r+1)·δ ≥ (r+1)·2 > 2r`. The inequality is **strict**
(`tree > 2r/δ`), and **nothing about `n`, `δ≥2` internals, or induced structure beyond
L2+L3 is needed.** In particular for `δ≥2` the conjecture does *not* require the full
`tree ≥ 2r` (see §8.3: δ≥2 graphs can have `tree < 2r`).

**Remark (matches `erdos-479-research/PROBLEM_SCORING.md` §"Why It Scored Highest").** The project itself
records exactly this: `tree ≥ diam+1 ≥ rad+1 > 2rad/δ` for `δ≥2`, "the entire conjecture
reduces to the `δ=1` case." Theorem A reproduces it rigorously.

---

## 6. Theorem B — reduction to `δ(G) = 1`

> **Theorem B (Reduction).** Conjecture 84 is equivalent to:
> *for every finite simple connected `G`, `n ≥ 2`, if `δ(G) = 1` then `tree(G) ≥ 2·rad(G)`.*

*Proof.* `δ` is a nonneg integer; hypothesis `0 < δ`. Connected + nontrivial ⇒ `n ≥ 2`,
`δ ≥ 1`. Case split on `δ`:

- `δ ≥ 2`: **Theorem A** ⇒ `tree ≥ 2r/δ`. ✔
- `δ = 1`: RHS `= 2r/1 = 2r`. Need `tree ≥ 2r`. ✔ (the residual case)

The `δ=1` real case equals the integer case `tree·1 ≥ 2r`. No other `δ` occurs. ∎

**Consequently the conjecture holds iff Lemma M1 (§7.3) holds.**

---

## 7. The `δ(G) = 1` case: `tree(G) ≥ 2·rad(G)`

### 7.1 What `δ=1` adds

`δ=1` ⇔ (`δ≥1` **and** `∃` leaf; **L8**) ⇔ no isolated vertices and at least one vertex of
degree exactly `1`. It does **not** force `G` to be a tree; `G` may contain cycles (e.g. a
triangle with a pendant leaf). The extra guaranteed vertex vs `δ≥2` is precisely **one
leaf**, and **L9** says a leaf can be appended chord-freely to an induced tree whose vertex
set contains its unique neighbor.

### 7.2 What is **not** enough (no cheap diameter argument)

From **L2+L3** alone, `tree ≥ r+1`, but `δ=1` target is `2r`. The diameter bound cannot
close the gap, because `d ≤ 2r` and `tree ≥ d+1` gives `tree ≥ d+1`, which is `< 2r`
whenever `d ≤ 2r−2`. Concretely the missing amount is

```
s  =  max(0, 2r − d − 1)   =   max(0, 2r − diam − 1),
```

and we need `s` **extra chord-free vertices** on top of an induced diameter path to reach
`2r`. (`0 ≤ s ≤ r−1`.) Since `d≤2r`, `s=0` iff `d ≥ 2r−1`. **We cannot rely on `d≥2r−1`;
it fails for `δ=1`, e.g. `P_n`.** And `δ≥2` graphs show `tree≥2r` itself is false, so `δ=1`
is essential. See §8.3, §8.2.

### 7.3 The exact obstruction — minimal open lemma

> **Lemma M1 (δ=1 core; OPEN here).** Let `G` be finite simple connected, `δ(G)=1`,
> `r=rad(G)`. Then `tree(G) ≥ 2r`. Equivalently, there is an **induced tree on `≥2r`
> vertices.**
>
> Sharper equivalent form. Let `d=diam(G)`, `P` an induced diameter path (`d+1` vertices).
> Then there exist `s = max(0, 2r−d−1)` additional vertices, appendable chord-freely
> (**L9**), forming an induced tree on `d+1+s ≥ 2r` vertices.
>
> **Minimal obstruction O1.** Show no connected `δ=1` graph has `tree(G) = d+1 < 2r`
> (induced tree number exactly diameter+1 while `d < 2r−1`); and, for the tight cases,
> that `s` extra induced vertices always exist when `δ=1`. *We have not proved O1.*

**Why L2+L3 cannot prove M1.** The only unconditional induced-tree bound is `tree ≥ d+1`;
`d` can be `≪2r`; `δ=1` guarantees only one leaf; leaf extension (**L9**) adds at most the
available leaves; we lack a theorem forcing `2r−d−1` chord-free extra vertices. This is
exactly the missing ingredient, not a vague "needs work."

**Why Theorem A's proof cannot transfer.** Theorem A used `2r/δ ≤ r` + `tree≥r+1`. For
`δ=1`, `2r/δ = 2r` and `tree≥r+1` is one short of `2r` (short by `r−1`).

### 7.4 Provable `δ=1` sub-results (rigorous)

- **C1. δ=1 tree subcase (PROVEN).** If `G` is a **tree**, `δ=1` (nontrivial), then
  `tree=n` (**L1**) and `n ≥ 2r`. Hence `tree ≥ 2r`. *Proof of `n ≥ 2r` for trees.* A tree
  has `d = diam`, `n ≥ d+1` (`d ≤ n−1`), and the elementary **tree-diameter/center fact**
  `d = 2r` (unique center) or `d = 2r−1` (two adjacent centers); always `d ≥ 2r−1`, hence
  `n ≥ d+1 ≥ 2r`. ∎ (Independently, `r ≤ n/2` **L5** ⇒ `n ≥ 2r`.) The tree-diameter fact is
  standard and elementary; **no cycle-handling and no open lemma needed.**
- **C2.** `tree(G) ≥ r+1` (**L4**). **C3.** `tree(G) ≥ d+1` (**L2**). **C4.** `r ≤ d ≤ 2r`
  (**L3**). **C5.** `tree(G) ≥ 1`, `tree ≤ n` (**L0**). **C6.** a leaf can be added to an
  induced tree (**L9**). **C7.** `δ=1 ⇒ ∃` leaf (**L8**); removing it keeps `G` connected
  (**L10**, *not* a clean induction because `r` can move; see §9 Route C).
- **C8.** `tree ≥ 2r` for `G` having an induced subtree of size `≥2r` by construction;
  reduces M1 to an explicit construction.

### 7.5 Honest scope

We **do not** claim a proof of M1. We separate (i) what is *provable* (L*, Theorem A,
Theorem B, C1) from (ii) the *open core* (M1/O1), and we **do not** manufacture a
counterexample. The `δ=1` non-tree cases (unicyclic, higher cyclomatic number) are exactly
where M1 must be established; nothing elementary here closes them.

---

## 8. Counterexample analysis

### 8.1 What was actually searched (honest; computational, not a proof)

We implemented an independent exact checker (Node.js, bitmask enumeration; separate
implementation, not Lean) computing `tree` exactly (max `|S|`, `G[S]` connected + acyclic;
`#edges = |S|−1` + connected), `rad`, `d`, `δ`. Condition tested (integer form, **L7**):
`tree·δ ≥ 2r`; `δ=1` slice: `tree ≥ 2r`. **Reproducible scratch scripts** kept under
`C:\Users\davea\AppData\Local\Temp\opencode\{bf,tight,all,diam,rand,sub}.js`. (These are
empirical; **not** machine-checked
in Lean; they cannot prove M1.)

### 8.2 Result: **no `δ=1` counterexample**

- **Exhaustive** all connected graphs `n ≤ 6`, and `n ≤ 7`, filtered to `δ=1`
  (`n=7` slice included in the `n≤7` full sweep): `tree ≥ 2r` always; **0 violations**.
- **`δ=1`, `n=2…6` exhaustive `δ=1`-only:** **0 violations**; margin `tree−2r ∈
  {0,1,2,3,4}`; min `0`; equality (`tree=2r`) frequent.
- **Structured `δ=1` families, no violations:** paths `P_n`; cycle + one pendant `C_k+e`;
  cycle + pendant variants; two cycles sharing a vertex + pendant; unicyclic (`cyclomatic=1`)
  `δ=1` (exhaustive `n≤6`); trees (exhaustive `n≤7`).
- **Random `δ=1`, `n ≤ 14`, ~6000 trials** (random tree + random chords, force a pendant
  leaf when `δ≥2`): **0 violations.**
- **Whole-conjecture sweep `n ≤ 7`:** `tree·δ ≥ 2r` always; **0 violations** (`δ≥1`).

**Honest conclusion.** No explicit `δ=1` counterexample family was constructed; none was
found computationally; the `δ=1` statement **appears true** and matches the project's
`research open` status, but **empirical search is not a proof of M1.**

### 8.3 `tree(G) ≥ 2·rad(G)` is FALSE without `δ=1` (δ≥2 violators) — `/δ` is necessary

`tree ≥ 2r` can fail when `δ≥2`; only `tree ≥ 2r/δ` holds there. Explicit minimal example:

- **`C4`** (cycle on 4 vertices; `n=4`, `δ=2`, `r=2`, `d=2`, `tree=3`): `3 < 4 = 2r`, but
  `tree·δ = 6 ≥ 4 = 2r`. Small variants on `n=4,5`, `δ=2,3,4`, also `tree=3<4` but
  `tree·δ ≥ 2r`. **This shows the `/δ(G)` factor is not removable, and `δ=1` is precisely
  the hard case.** (Found by exhaustive sweep; total `n≤6`: `tree<2r` occurs only for
  `δ≥2`, never `δ=1`.)

### 8.4 Tightness for `δ=1` (equality `tree = 2·rad`; cannot strengthen to `2r+1`)

- **Paths `P_{2r}`** (`n=2r`, `d=n−1=2r−1`, `tree=n=2r`, `δ=1`): `tree=2r`. (`P2` `r=1`
  `tree=2`; `P4` `r=2` `tree=4`.)
- **Non-tree `δ=1` equality**, e.g. `n=5`, `δ=1`, `r=2`, `d=3`, `tree=4`: triangle
  `0-1-2-0` + pendant `1-3` + pendant `0-4` (`edges (0,1),(0,2),(0,4),(1,2),(1,3)`); and
  its variants. `tree=4=2r`. **`tree ≥ 2r` is tight for `δ=1`, including non-trees.**
- `n=2`, `K2`, `δ=1`, `r=1`, `tree=2`: `tree=2r`. `n=4`, `P4`, `r=2`, `tree=4`. etc.

### 8.5 No contradiction; no hidden `⊤` issue

We found no `δ=1` case `tree<2r`. Separately, connected finite `G` has `rad(G)≠⊤`
(**L11**), so `(radius G).toNat` is the true integer radius; `r=0` impossible for `n≥2`
(**L6**). No `sorry`-style or `⊤`-trick counterexample arises.

---

## 9. Lemma decomposition (dependency DAG) + attack routes for Conjecture 84

Proof skeleton: **Conjecture84 ⇐ Theorem B(δ=1 split) ⇐ Theorem A(δ≥2) + M1(δ=1).**
Everything except **M1** is discharged. Minimal hard lemma = **M1** (≡ O1).

**Ordered lemmas** (name, statement, status; `Mathlib` anchor where known):

```
L0  1 ≤ tree ≤ n                                              [proven]
L1  tree = n ↔ G.IsTree; tree ≤ n−1 if cyclic                 [proven; IsTree.ncard_edgeSet_add_one]
L2  tree ≥ diam + 1  (induced geodesic)                        [proven]
L3  rad ≤ diam ≤ 2·rad                                         [proven]
L4  tree ≥ rad + 1                                             [proven; L2+L3]
L5  rad ≤ n/2                                                  [standard; proven for trees in C1]
L6  rad ≥ 1 (n≥2, δ≥1)                                         [proven]
L7  (tree ≥ 2rad/δ, δ≥1) ↔ tree·δ ≥ 2rad                       [proven]
L8  δ=1 ↔ no isolated ∧ ∃ leaf                                 [proven; Mathlib degree_eq_one_iff_existsUnique_adj,
                                                                IsTree.exists_vert_degree_one_of_nontrivial]
L9  leaf append to induced tree stays induced tree             [proven]
L10 leaf removal: G−ℓ connected; tree(G') ≤ tree(G);           [Mathlib Connected.induce_compl_singleton_of_degree_eq_one;
    tree(G) ≥ tree(G')+1 NOT guaranteed                         caveat noted]
L11 rad(G) ≠ ⊤; toNat exact; edist≠⊤ iff reachable            [proven; Mathlib ENat, edist_ne_top_iff_reachable,
                                                                ENat.natCast_toNat]
A   δ ≥ 2 ⇒ tree ≥ 2rad/δ                                     [PROVEN, Theorem A; strict]
B   Conjecture84 ↔ M1                                          [PROVEN reduction, Theorem B]
C1  δ=1 & G tree ⇒ tree=n ≥ 2rad                               [PROVEN]
C1' tree diam: d=2rad or 2rad−1; d≥2rad−1; n≥d+1⇒n≥2rad         [PROVEN for trees]
── needs s = max(0, 2rad−diam−1) extra chord-free vertices ──
M1  δ=1 ⇒ tree ≥ 2rad                                          [OPEN core; = O1; single minimal missing lemma]
    M1a  not tree=diam+1 with diam<2rad−1 when δ=1             [OPEN; sharper O1]
    M1b  construct induced tree size ≥2rad (e.g. via L9 appends) [OPEN]
```

**Route A (constructive induced tree; most direct for M1).**
Fix center `c`, `r=rad`. Take induced geodesic `P` (`d+1` vertices, **L2**). Prove there are
`s=max(0,2r−d−1)` vertices appendable chord-freely (**L9**) — i.e. avoid `dist`-chords to
`P` — using `δ=1` (a guaranteed leaf; **L8/L9**) and BFS layering (edges only within/adjacent
layers). Goal `|P|+s ≥ 2r`. Hard step: chord-freeness of added vertices. *Unproven here.*

**Route B (BFS layering + minimum degree).**
Let `V_i = {v : dist(c,v)=i}`, `i=0..r`, `c` center. `V_r ≠ ∅`. Known `tree ≥ …` from layer
structure; use `δ=1` to find a vertex in some `V_i` with a "private" neighbor (not creating
chords). Hard step: counting `2r−d−1` extra layer vertices. *Unproven here.*

**Route C (leaf induction; careful).**
`δ=1 ⇒ ∃` leaf `ℓ`; `G'=G−ℓ` connected (**L10**). If induction `tree(G') ≥ 2·rad(G')`, need
control `rad(G')` vs `rad(G)` and recover `tree(G) ≥ tree(G')+1` (**L9** + `ℓ`'s neighbor in
max tree) + `2·rad(G') ≥ 2·rad(G)−1`. **Obstruction:** `rad(G')` can rise on leaf removal
and `tree(G)≥tree(G')+1` is not unconditional (**L10 caveat**). *Not a clean induction.*

**Route D (reuse known induced-tree bound).**
Find a Mathlib/known theorem `tree(G) ≥ 2·rad(G)/δ(G)`, or `tree(G) ≥ diam+1 + (leaves…)`,
or `tree(G) ≥ …` in terms of `δ`, to discharge M1. *Not found in this Mathlib checkout;
`tree` itself is defined in the project, so any such bound must be proven.*

**Route E (disprove M1; hunt harder).** Strengthen §8.1 search: SAT/ILP `tree` + `rad`,
larger `n`, adversarial near-extremal `δ=1` non-tree constructions. *No counterexample so
far; cannot certify.*

**What is *not* needed.** No spectral methods, no chromatic arguments, no `δ≥2` strengthening
(Theorem A already strict); the `δ=1` proof needs exactly **M1**.

---

## 10. Lean 4 / Mathlib notes + compliance with `ProofGen/AGENTS.md`

**No Lean code added or modified.** `ProofGen/Conjecture84.lean` already states
`Conjecture84Statement` (a `def … : Prop`); it contains **no `sorry`, `admit`, `Axiom`,
`unsafe`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`**, etc. We add none.
No custom axioms; no weakened statement. We did not alter the target.

**Baseline build (run, observed).**
`& $HOME\.elan\bin\lake.exe build` in `C:\Users\davea\OneDrive\Desktop\ProofGen`:
**`Build completed successfully (2566 jobs).`** Exit `0`. Sole warning (pre-existing, style):
`ProofGen/Conjecture84.lean:1:1: * -/: Copyright too short! (linter.style.header)`.
Per `AGENTS.md §3`: **we do not claim any theorem is machine-verified**; nothing new is
added to verify; `#print axioms` was **not** run on any new declaration (none created), and
we make no claim about axiom closure. The rigorous proofs in §5–§7 are **ordinary
mathematics**, *not* Lean-checked. We are **not** silencing any check and **not** fixing a
test to pass.

**Mathlib anchors verified present in this checkout** (`Mathlib/Combinatorics/SimpleGraph/`):
`edist`, `dist`, `edist_le`, `Connected.exists_walk_length_eq_edist`,
`edist_ne_top_iff_reachable`, `edist_eq_top_of_not_reachable`, `ENat.natCast_toNat`
(`Metric.lean`); `SimpleGraph.IsTree`, `isTree_iff`, `IsAcyclic`, `IsAcyclic.induce`,
`IsTree.of_subsingleton`, `IsTree.coe_singletonSubgraph`, `IsTree.ncard_edgeSet_add_one`,
`isTree_iff_connected_and_card`, `IsTree.exists_vert_degree_one_of_nontrivial`,
`IsTree.exists_ne_and_degree_eq_one`, `IsTree.minDegree_eq_one_of_nontrivial`,
`degree_eq_one_iff_existsUnique_adj`, `Connected.induce_compl_singleton_of_degree_eq_one`,
`Connected.exists_isTree_le`, `Connected.exists_connected_induce_compl_singleton_of_finite_nontrivial`
(`Acyclic.lean`, `Connectivity/Connected.lean`); `G.induce`, `SimpleGraph.minDegree`
(`Basic.lean`, `Finite.lean`), `minDegree_pos_of_nontrivial`. `Walk.IsPath`.
**Not found / would need proving:** `radius ≠ ⊤` (**L11**), `diam`, `rad ≤ diam ≤ 2rad`
(**L3**; `Diam.lean` may have pieces), `rad ≤ n/2` (**L5**), `tree ≥ diam+1` (**L2**), all
`tree` lemmas (`tree` is project-local `largestInducedTreeSize`), and **M1**. Per `AGENTS.md`
§5, prefer `simp only`, `calc`, `have`, `obtain`, `rcases`, `decide` (not `native_decide`),
and reuse Mathlib.

**Lean pitfalls flagged for a future formalization.** `radius : ℕ∞`; **must prove
`radius G ≠ ⊤`** before `.toNat` (`⊤.toNat=0` would make RHS `0`); connected finite ⇒
`edist≠⊤`. `ecc`/`inf`/`sup` over `Finset.univ`. `largestInducedTreeSize` uses `sSup`;
need `tree ≥ k` witnesses + `tree ≤ n` + nonempty for `sSup`. `IsTree` needs `Connected ∧
IsAcyclic`, `Nonempty` for `IsTree.of_subsingleton`. `Nontrivial α`. Real casts `(·:ℝ)`;
real `2*rad/δ ≤ tree` vs integer `tree*δ ≥ 2rad`. `δ = minDegree ≠ 0`. Nothing about the
*math* changes; these are formalization notes.

---

## 11. Bottom line (honest)

1. **δ(G) ≥ 2: PROVEN.** `tree ≥ diam+1 ≥ rad+1 > rad ≥ 2rad/δ`. Strict. (Theorem A.)
2. **Reduction: PROVEN.** Conjecture 84 ⇔ `δ(G)=1 ⇒ tree(G) ≥ 2·rad(G)`. (Theorem B.)
3. **δ=1 tree subcase: PROVEN.** `tree=n`, `n ≥ 2rad`. (C1.)
4. **δ=1 core `tree(G) ≥ 2·rad(G)`: NOT proven here; exact obstruction isolated.** Missing
   `s=max(0,2rad−diam−1)` chord-free vertices beyond an induced diameter path; minimal open
   lemma **M1/O1**. **Tightness shown** (`tree=2rad` achievable incl. non-trees).
5. **No `δ=1` counterexample** constructed; exhaustive `n≤7`, structured, random `n≤14`;
   **0 violations**. `tree≥2rad` *without* `/δ` is **false** for `δ≥2` (`C4`), proving `/δ`
   necessity and `δ=1` as the crux. Conjecture 84 remains **open** (consistent with
   `research open`); **not** claimed machine-verified in Lean.
