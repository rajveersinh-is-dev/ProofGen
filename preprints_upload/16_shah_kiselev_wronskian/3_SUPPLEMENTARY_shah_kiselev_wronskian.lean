/-
# Shah–Kiselev Wronskian-constant resolution: DP / exterior-algebra core

This file formalizes the core of the Shah–Kiselev resolution of
Conjecture 8.6 (arXiv:2611.39941v2), following the exterior-algebra /
subset-DP route (Proof 1 of the paper, Appendix C), represented concretely
with coefficient functions `Finset ℤ → R` instead of Mathlib's
`ExteriorAlgebra`.

## Scope (precise)

* `fF` is the subset dynamic-programming recursion of Lemma C.5 in DP form:
  `fF F ∅ = 1` and for `S ≠ ∅`,
  `fF F S = F (∑ x ∈ S, x) * ∑ v ∈ S, (-1)^#{t ∈ S : t > v} * fF F (S.erase v)`.
  The equivalent list-permutation form (Lemma C.5 as a sum over
  permutations of `S.toList`) is **not** included; the DP form is what the
  window theorem and the final assembly below use.
* `wedge1 v ω` is the coefficient function of `ω ∧ e_v`;
  `wedgeAll V ω = ∑ v ∈ V, wedge1 v ω` is `ω ∧ (∑ v ∈ V, e_v)`.
* `omegaFn k` / `etaFn k` are the paper's `ωₙ, ηₙ` with the index shift
  `n = k + 1` (so `omegaFn 0 = ω₁ = 1 + e₀`, `etaFn 0 = η₁ = 0`, and the
  ambient window is `Vset k = Icc (-k) k`).  Lemma C.6 (support outside the
  window, subset-sum ranges, values at `∅` and at the top window, and the
  identity `(omegaFn k) ∧ 1_k = (omegaFn k - 1) + etaFn k`) is proved.
* The **window theorem** (the paper's Corollary C.7 / Proposition C.8 in DP
  form) is proved: if `F a = 0` for `a < 0` and `F a = c` for
  `0 ≤ a ≤ n - 1`, then `fF F (Icc (-(n-1)) (n-1)) = c^(2n-1)`.
* Wilson-type Lemmas C.10 and C.11 are proved for the falling product
  `fallingZ m p = ∏ i ∈ range p, (m - i)` and
  `Wfact p = ∏ k ∈ range (2p), k!`.
* The final assembly (Theorem C.2 form, `v_p(c_p) = p - 1` with the unit
  part `≡ (-1)^(p(p+1)/2) [MOD p]`) is proved **conditional on an explicit
  named hypothesis** `hmono`: Shah–Kiselev's monomial identity (their
  Claim 5.4) rewritten in DP notation,
  `c n * Wfact n = (-1)^(n-1) * fF (Gfun n) (V n)`.
  The two transport lemmas behind that rewriting (the walk bijection
  Lemma C.4 and the permutation form of Lemma C.5) are **not** formalized
  here, and `c n` (defined in the paper by differential operators) is not
  redefined; it enters only through `hmono`.  This hypothesis is stated
  explicitly in `valuation_eq_of_monomial_identity`, never hidden.

Every declaration below is proved completely from Mathlib foundations.
-/

import Mathlib

namespace ProofGen.ShahKiselev

open Finset

/-! ## 1. The subset DP `fF` -/

/-- Fuel-bounded auxiliary for `fF`: recursion on the fuel `n`, used with
`n = S.card` in `fF`.  (Fuel is used instead of well-founded recursion on
`S.card` so that the unfolding equations are the structural ones.) -/
def fFaux {R : Type*} [CommRing R] (F : ℤ → R) : ℕ → Finset ℤ → R
  | 0, S => if S = ∅ then 1 else 0
  | n + 1, S => if S = ∅ then 1
      else F (∑ x ∈ S, x) *
        ∑ v ∈ S, (-1 : R) ^ (S.filter (fun t => v < t)).card * fFaux F n (S.erase v)

/-- Subset DP of Lemma C.5 (DP form): `fF F ∅ = 1`, and for nonempty `S`,
`fF F S = F (∑ x ∈ S, x) * ∑ v ∈ S, (-1)^#{t ∈ S : t > v} * fF F (S.erase v)`. -/
def fF {R : Type*} [CommRing R] (F : ℤ → R) (S : Finset ℤ) : R :=
  fFaux F S.card S

lemma fF_empty {R : Type*} [CommRing R] (F : ℤ → R) : fF F ∅ = 1 := by
  simp [fF, fFaux]

lemma fF_of_nonempty {R : Type*} [CommRing R] {F : ℤ → R} {S : Finset ℤ} (hS : S ≠ ∅) :
    fF F S = F (∑ x ∈ S, x) *
      ∑ v ∈ S, (-1 : R) ^ (S.filter (fun t => v < t)).card * fF F (S.erase v) := by
  have hcard : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by omega⟩
  have h1 : fF F S = F (∑ x ∈ S, x) *
      ∑ v ∈ S, (-1 : R) ^ (S.filter (fun t => v < t)).card * fFaux F n (S.erase v) := by
    show fFaux F S.card S = _
    rw [hn]
    simp [fFaux, hS]
  rw [h1]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  congr 1
  show fFaux F n (S.erase v) = fF F (S.erase v)
  rw [fF, Finset.card_erase_of_mem hv, hn]
  simp

/-- If `F` vanishes on negative arguments and the subset sum is negative,
then `fF F S = 0` (the factor `F (∑ x ∈ S, x)` is zero). -/
lemma fF_of_sum_neg {R : Type*} [CommRing R] {F : ℤ → R}
    (hF : ∀ a < 0, F a = 0) (S : Finset ℤ) (hS : S.Nonempty)
    (hsum : ∑ x ∈ S, x < 0) : fF F S = 0 := by
  rw [fF_of_nonempty (Finset.nonempty_iff_ne_empty.mp hS), hF _ hsum, zero_mul]

/-! ## 2. Exterior operators on coefficient functions -/

/-- Coefficient function of `ω ∧ e_v`: at `S` it is
`(-1)^#{t ∈ S.erase v : t > v} * ω (S.erase v)` if `v ∈ S`, else `0`.
(The sign matches `e_{S.erase v} ∧ e_v = (-1)^#{t > v} e_S`.) -/
def wedge1 {R : Type*} [CommRing R] (v : ℤ) (ω : Finset ℤ → R) : Finset ℤ → R :=
  fun S => if v ∈ S then
    (-1 : R) ^ ((S.erase v).filter (fun t => v < t)).card * ω (S.erase v)
    else 0

/-- `ω ∧ (∑ v ∈ V, e_v)` as a finite sum of coefficient functions. -/
def wedgeAll {R : Type*} [CommRing R] (V : Finset ℤ) (ω : Finset ℤ → R) :
    Finset ℤ → R :=
  ∑ v ∈ V, wedge1 v ω

/-- The exterior-algebra unit `1 = e_∅` as a coefficient function
(not the constant-`1` Pi function). -/
def oneExt {R : Type*} [CommRing R] : Finset ℤ → R :=
  fun S => if S = ∅ then 1 else 0

lemma wedge1_apply {R : Type*} [CommRing R] (v : ℤ) (ω : Finset ℤ → R) (S : Finset ℤ) :
    wedge1 v ω S = if v ∈ S then
      (-1 : R) ^ ((S.erase v).filter (fun t => v < t)).card * ω (S.erase v)
      else 0 := rfl

lemma wedgeAll_apply {R : Type*} [CommRing R] (V : Finset ℤ) (ω : Finset ℤ → R)
    (S : Finset ℤ) :
    wedgeAll V ω S = ∑ v ∈ V, wedge1 v ω S := by
  simp [wedgeAll, Finset.sum_apply]

lemma wedge1_eq_zero_of_not_mem {R : Type*} [CommRing R] {v : ℤ} {ω : Finset ℤ → R}
    {S : Finset ℤ} (h : v ∉ S) : wedge1 v ω S = 0 := by
  simp [wedge1, h]

lemma wedge1_eq_zero_of_apply_eq_zero {R : Type*} [CommRing R] {v : ℤ}
    {ω : Finset ℤ → R} {S : Finset ℤ} (h : ω (S.erase v) = 0) :
    wedge1 v ω S = 0 := by
  by_cases hv : v ∈ S <;> simp [wedge1, hv, h]

/-- From `wedge1 v ω S ≠ 0` deduce `v ∈ S` and `ω (S.erase v) ≠ 0`. -/
lemma mem_of_wedge1_ne_zero {R : Type*} [CommRing R] {v : ℤ} {ω : Finset ℤ → R}
    {S : Finset ℤ} (h : wedge1 v ω S ≠ 0) : v ∈ S ∧ ω (S.erase v) ≠ 0 := by
  by_cases hv : v ∈ S
  · refine ⟨hv, fun hω => h ?_⟩
    simp [wedge1, hv, hω]
  · exact absurd (wedge1_eq_zero_of_not_mem hv) h

/-- `wedge1 v` kills `wedge1 v` (as `e_v ∧ e_v = 0`). -/
lemma wedge1_self {R : Type*} [CommRing R] (v : ℤ) (ω : Finset ℤ → R) :
    wedge1 v (wedge1 v ω) = 0 := by
  funext S
  by_cases hv : v ∈ S
  · simp [wedge1, hv]
  · simp [wedge1, hv]

lemma wedge1_add {R : Type*} [CommRing R] (v : ℤ) (ω₁ ω₂ : Finset ℤ → R) :
    wedge1 v (ω₁ + ω₂) = wedge1 v ω₁ + wedge1 v ω₂ := by
  funext S
  by_cases hv : v ∈ S <;> simp [wedge1, hv, mul_add]

lemma wedge1_sub {R : Type*} [CommRing R] (v : ℤ) (ω₁ ω₂ : Finset ℤ → R) :
    wedge1 v (ω₁ - ω₂) = wedge1 v ω₁ - wedge1 v ω₂ := by
  funext S
  by_cases hv : v ∈ S <;> simp [wedge1, hv, mul_sub]

lemma wedge1_zero {R : Type*} [CommRing R] (v : ℤ) :
    wedge1 v (0 : Finset ℤ → R) = 0 := by
  funext S
  by_cases hv : v ∈ S <;> simp [wedge1, hv]

lemma wedge1_neg {R : Type*} [CommRing R] (v : ℤ) (ω : Finset ℤ → R) :
    wedge1 v (-ω) = -wedge1 v ω := by
  funext S
  by_cases hv : v ∈ S <;> simp [wedge1, hv, mul_neg]

/-- `wedge1 v` distributes over finite sums of coefficient functions. -/
lemma wedge1_sum {R : Type*} [CommRing R] (v : ℤ) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Finset ℤ → R) :
    wedge1 v (∑ i ∈ s, f i) = ∑ i ∈ s, wedge1 v (f i) := by
  induction s using Finset.induction with
  | empty => simp [wedge1_zero]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, wedge1_add, ih]

lemma wedgeAll_add {R : Type*} [CommRing R] (V : Finset ℤ) (ω₁ ω₂ : Finset ℤ → R) :
    wedgeAll V (ω₁ + ω₂) = wedgeAll V ω₁ + wedgeAll V ω₂ := by
  simp only [wedgeAll, wedge1_add, Finset.sum_add_distrib]

lemma wedgeAll_sub {R : Type*} [CommRing R] (V : Finset ℤ) (ω₁ ω₂ : Finset ℤ → R) :
    wedgeAll V (ω₁ - ω₂) = wedgeAll V ω₁ - wedgeAll V ω₂ := by
  simp only [wedgeAll, wedge1_sub, Finset.sum_sub_distrib]

lemma wedgeAll_zero {R : Type*} [CommRing R] (V : Finset ℤ) :
    wedgeAll V (0 : Finset ℤ → R) = 0 := by
  simp [wedgeAll, wedge1_zero]

/-- The sign exponents in `fF` (filter over `S`) and in `wedge1`
(filter over `S.erase v`) have the same card, since `v` is not `> v`. -/
lemma filter_card_erase {v : ℤ} (S : Finset ℤ) :
    ((S.erase v).filter (fun t => v < t)).card = (S.filter (fun t => v < t)).card := by
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨-, ht⟩, hvt⟩
    exact ⟨ht, hvt⟩
  · rintro ⟨ht, hvt⟩
    exact ⟨⟨fun h => by rw [h] at hvt; exact lt_irrefl v hvt, ht⟩, hvt⟩

/-- Card of the `> u` filter over `S.erase u` in terms of the filter over
the double-erased set: the extra element `v` contributes `1` iff `u < v`. -/
lemma card_filter_erase_eq {S : Finset ℤ} {u v : ℤ} (hv : v ∈ S.erase u) :
    ((S.erase u).filter (fun t => u < t)).card =
      (((S.erase u).erase v).filter (fun t => u < t)).card + (if u < v then 1 else 0) := by
  have hins : insert v ((S.erase u).erase v) = S.erase u := Finset.insert_erase hv
  have hvT : v ∉ (S.erase u).erase v := Finset.notMem_erase v _
  conv_lhs => rw [← hins]
  by_cases h : u < v
  · simp only [Finset.filter_insert, h, ite_true]
    rw [Finset.card_insert_of_notMem
      (show v ∉ ((S.erase u).erase v).filter (fun t => u < t) from
        fun hm => hvT (Finset.mem_filter.mp hm).1)]
  · simp only [Finset.filter_insert, h, ite_false, add_zero]

/-- Anticommutation of distinct wedge operators:
`wedge1 u (wedge1 v ω) = - wedge1 v (wedge1 u ω)` for `u ≠ v`.
The two total sign exponents differ by exactly `1`: writing
`a = #{t ∈ S∖{u,v} : t > u}` and `b = #{t ∈ S∖{u,v} : t > v}`, the
exponents are `a + b + [u < v]` and `a + b + [v < u]`. -/
lemma wedge1_comm {R : Type*} [CommRing R] {u v : ℤ} (h : u ≠ v) (ω : Finset ℤ → R) :
    wedge1 u (wedge1 v ω) = -wedge1 v (wedge1 u ω) := by
  funext S
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · -- both memberships: compare sign exponents
      have hv_erase_u : v ∈ S.erase u := Finset.mem_erase.mpr ⟨Ne.symm h, hv⟩
      have hu_erase_v : u ∈ S.erase v := Finset.mem_erase.mpr ⟨h, hu⟩
      have hcardu := card_filter_erase_eq hv_erase_u
      have hcardv := card_filter_erase_eq hu_erase_v
      rw [Finset.erase_right_comm] at hcardv
      simp only [wedge1_apply, hu, hv, hv_erase_u, hu_erase_v, ite_true,
        Finset.erase_right_comm, Pi.neg_apply]
      rw [hcardu, hcardv]
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have hnot : ¬v < u := by omega
        simp [hlt, hnot, pow_succ]
        ring
      · have hnot : ¬u < v := by omega
        simp [hgt, hnot, pow_succ]
        ring
    · simp [wedge1, hu, hv]
  · by_cases hv : v ∈ S
    · simp [wedge1, hu, hv]
    · simp [wedge1, hu, hv]

/-- Anticommutation for all pairs (including `u = v`, where both sides are `0`). -/
lemma wedge1_comm_general {R : Type*} [CommRing R] (u v : ℤ) (ω : Finset ℤ → R) :
    wedge1 u (wedge1 v ω) = -wedge1 v (wedge1 u ω) := by
  by_cases h : u = v
  · subst h
    simp [wedge1_self]
  · exact wedge1_comm h ω

/-- `wedgeAll V` anticommutes with every `wedge1 u`. -/
lemma wedgeAll_wedge1_comm {R : Type*} [CommRing R] (V : Finset ℤ) (u : ℤ)
    (ω : Finset ℤ → R) :
    wedgeAll V (wedge1 u ω) = -wedge1 u (wedgeAll V ω) := by
  calc wedgeAll V (wedge1 u ω) = ∑ v ∈ V, wedge1 v (wedge1 u ω) := rfl
    _ = ∑ v ∈ V, -wedge1 u (wedge1 v ω) :=
        Finset.sum_congr rfl (fun v _ => wedge1_comm_general v u ω)
    _ = -∑ v ∈ V, wedge1 u (wedge1 v ω) :=
        Finset.sum_neg_distrib (f := fun v => wedge1 u (wedge1 v ω))
    _ = -wedge1 u (wedgeAll V ω) := by simp [wedgeAll, wedge1_sum]

/-- `wedgeAll V ∘ wedgeAll V = 0`: the double sum over `V ×ˢ V` cancels in
pairs by anticommutation (with diagonal terms zero by `wedge1_self`),
via `Finset.sum_involution` for the swap involution.  This holds in any
commutative ring, including characteristic `2`, because cancellation is
genuinely pairwise. -/
lemma wedgeAll_wedgeAll {R : Type*} [CommRing R] (V : Finset ℤ) (ω : Finset ℤ → R) :
    wedgeAll V (wedgeAll V ω) = 0 := by
  have hsum : wedgeAll V (wedgeAll V ω) =
      ∑ p ∈ V ×ˢ V, wedge1 p.1 (wedge1 p.2 ω) := by
    simp only [wedgeAll, wedge1_sum]
    exact (Finset.sum_product' V V (fun x y => wedge1 x (wedge1 y ω))).symm
  rw [hsum]
  apply Finset.sum_involution (fun p _ => Prod.swap p)
  · intro p _
    show wedge1 p.1 (wedge1 p.2 ω) + wedge1 p.2 (wedge1 p.1 ω) = 0
    by_cases h : p.1 = p.2
    · rw [h]
      simp [wedge1_self]
    · rw [wedge1_comm_general p.2 p.1 ω]
      exact add_neg_cancel _
  · intro p _ hp hswap
    have h12 : p.1 = p.2 := (congrArg Prod.fst hswap).symm
    rw [h12] at hp
    exact hp (wedge1_self p.2 ω)
  · intro p hp
    simp [Finset.mem_product] at hp ⊢
    exact ⟨hp.2, hp.1⟩
  · intro p _
    rfl

/-! ## 3. The window `Vset k` and the `ωₙ, ηₙ` recursion

Index convention: Lean `omegaFn k` is the paper's `ω_{k+1}` (so
`omegaFn 0 = ω₁ = 1 + e₀`), the window is `Vset k = Icc (-k) k`
(paper `V_{k+1}`), and the step `k → k+1` adjoins `±(k+1)`. -/

/-- The window `V_{k+1} = {-(k), …, k}` in the paper's notation. -/
def Vset (k : ℕ) : Finset ℤ := Finset.Icc (-(k : ℤ)) (k : ℤ)

lemma mem_Vset {k : ℕ} {x : ℤ} : x ∈ Vset k ↔ -(k : ℤ) ≤ x ∧ x ≤ (k : ℤ) :=
  Finset.mem_Icc

lemma card_Vset (k : ℕ) : (Vset k).card = 2 * k + 1 := by
  unfold Vset
  rw [Int.card_Icc]
  have h : (k : ℤ) + 1 - -(k : ℤ) = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, Int.toNat_natCast]

lemma Vset_succ_eq (k : ℕ) :
    Vset (k + 1) = insert ((k : ℤ) + 1) (insert (-((k : ℤ) + 1)) (Vset k)) := by
  ext x
  simp only [Vset, Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
  omega

lemma succ_notMem_Vset (k : ℕ) : ((k : ℤ) + 1) ∉ Vset k := by
  simp only [mem_Vset, not_and]
  intro _
  omega

lemma negSucc_notMem_Vset (k : ℕ) : (-((k : ℤ) + 1)) ∉ Vset k := by
  simp only [mem_Vset, not_and]
  intro h
  omega

/-- `1_{k+1}` as an operator is `1_k` plus the two new generators. -/
lemma wedgeAll_Vset_succ {R : Type*} [CommRing R] (k : ℕ) (ω : Finset ℤ → R) :
    wedgeAll (Vset (k + 1)) ω =
      wedgeAll (Vset k) ω + wedge1 ((k : ℤ) + 1) ω + wedge1 (-((k : ℤ) + 1)) ω := by
  have h1 : ((k : ℤ) + 1) ∉ insert (-((k : ℤ) + 1)) (Vset k) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨by omega, succ_notMem_Vset k⟩
  have h2 : (-((k : ℤ) + 1)) ∉ Vset k := negSucc_notMem_Vset k
  simp only [wedgeAll, Vset_succ_eq, Finset.sum_insert h1, Finset.sum_insert h2]
  abel

/-- Simultaneous recursion for the pair `(ωₙ, ηₙ)` (paper indices `n = k+1`):
`ω₁ = 1 + e₀`, `η₁ = 0`, and the step adjoins `±(k+1)` by
`ω' = ω + ω ∧ e_{k+1} ∧ e_{-(k+1)} + (1 - η) ∧ e_{k+1}`,
`η' = η + ω ∧ e_{-(k+1)}`. -/
def omegaEtaPair {R : Type*} [CommRing R] : ℕ → (Finset ℤ → R) × (Finset ℤ → R)
  | 0 => (fun S => if S = ∅ then 1 else if S = {0} then 1 else 0, 0)
  | k + 1 =>
      let p := omegaEtaPair k
      (p.1 + wedge1 (-((k : ℤ) + 1)) (wedge1 ((k : ℤ) + 1) p.1)
        + wedge1 ((k : ℤ) + 1) (oneExt - p.2),
       p.2 + wedge1 (-((k : ℤ) + 1)) p.1)

/-- The paper's `ω_{k+1}` as a coefficient function. -/
def omegaFn {R : Type*} [CommRing R] (k : ℕ) : Finset ℤ → R :=
  (omegaEtaPair k).1

/-- The paper's `η_{k+1}` as a coefficient function. -/
def etaFn {R : Type*} [CommRing R] (k : ℕ) : Finset ℤ → R :=
  (omegaEtaPair k).2

lemma omegaFn_zero_apply {R : Type*} [CommRing R] (S : Finset ℤ) :
    omegaFn (R := R) 0 S = if S = ∅ then 1 else if S = {0} then 1 else 0 := rfl

lemma etaFn_zero {R : Type*} [CommRing R] : etaFn (R := R) 0 = 0 := rfl

lemma omegaFn_succ {R : Type*} [CommRing R] (k : ℕ) :
    omegaFn (R := R) (k + 1) = omegaFn k
      + wedge1 (-((k : ℤ) + 1)) (wedge1 ((k : ℤ) + 1) (omegaFn k))
      + wedge1 ((k : ℤ) + 1) (oneExt - etaFn k) := by
  simp [omegaFn, etaFn, omegaEtaPair]

lemma etaFn_succ {R : Type*} [CommRing R] (k : ℕ) :
    etaFn (R := R) (k + 1) = etaFn k + wedge1 (-((k : ℤ) + 1)) (omegaFn k) := by
  simp [omegaFn, etaFn, omegaEtaPair]

lemma sum_erase_add_of_mem {S : Finset ℤ} {v : ℤ} (hv : v ∈ S) :
    (∑ x ∈ S.erase v, x) + v = ∑ x ∈ S, x :=
  Finset.sum_erase_add S id hv

/-! ## 4. Lemma C.6 for `omegaFn`/`etaFn` -/

lemma Vset_mono {k l : ℕ} (h : k ≤ l) : Vset k ⊆ Vset l := by
  intro x hx
  rw [mem_Vset] at hx ⊢
  have hk : (k : ℤ) ≤ (l : ℤ) := by exact_mod_cast h
  omega

lemma succ_mem_Vset_succ (k : ℕ) : ((k : ℤ) + 1) ∈ Vset (k + 1) := by
  rw [mem_Vset]
  push_cast
  have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  omega

lemma negSucc_mem_Vset_succ (k : ℕ) : (-((k : ℤ) + 1)) ∈ Vset (k + 1) := by
  rw [mem_Vset]
  push_cast
  have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  omega

/-- Lemma C.6(0) (support inside the window): if `S` contains an element
outside `Vset k`, both `omegaFn k` and `etaFn k` vanish at `S`. -/
lemma omegaFn_etaFn_eq_zero_of_exists_notMem_aux {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (S : Finset ℤ), (∃ v ∈ S, v ∉ Vset k) →
      omegaFn (R := R) k S = 0 ∧ etaFn (R := R) k S = 0 := by
  intro k
  induction k with
  | zero =>
    intro S hS
    obtain ⟨v, hvS, hvV⟩ := hS
    have hv0 : v ≠ 0 := by
      intro hv
      subst hv
      simp [Vset] at hvV
    have hSne : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨v, hvS⟩
    have hSne2 : S ≠ {0} := by
      intro hSeq
      apply hv0
      have : v ∈ ({0} : Finset ℤ) := hSeq ▸ hvS
      simpa using this
    constructor
    · rw [omegaFn_zero_apply]
      simp [hSne, hSne2]
    · simp [etaFn_zero]
  | succ k ih =>
    intro S hS
    obtain ⟨v, hvS, hvV⟩ := hS
    have hvk : v ∉ Vset k := fun h => hvV (Vset_mono (Nat.le_succ k) h)
    have hvne_a : v ≠ ((k : ℤ) + 1) := fun h =>
      hvV (h ▸ succ_mem_Vset_succ k)
    have hvne_na : v ≠ -((k : ℤ) + 1) := fun h =>
      hvV (h ▸ negSucc_mem_Vset_succ k)
    have hmem_erase_a : ∀ {T : Finset ℤ} {w : ℤ}, T = S.erase w → w ≠ v →
        omegaFn (R := R) k T = 0 ∧ etaFn (R := R) k T = 0 := by
      intro T w hT hw
      apply ih
      exact ⟨v, by rw [hT]; exact Finset.mem_erase.mpr ⟨Ne.symm hw, hvS⟩, hvk⟩
    have h1 : omegaFn (R := R) k S = 0 := (ih S ⟨v, hvS, hvk⟩).1
    have h1eta : etaFn (R := R) k S = 0 := (ih S ⟨v, hvS, hvk⟩).2
    have hdouble : omegaFn (R := R) k ((S.erase (-((k : ℤ) + 1))).erase ((k : ℤ) + 1)) = 0 :=
      (ih _ ⟨v, Finset.mem_erase.mpr ⟨hvne_a, Finset.mem_erase.mpr ⟨hvne_na, hvS⟩⟩, hvk⟩).1
    have hmid : wedge1 (-((k : ℤ) + 1)) (wedge1 ((k : ℤ) + 1) (omegaFn (R := R) k)) S = 0 := by
      apply wedge1_eq_zero_of_apply_eq_zero
      apply wedge1_eq_zero_of_apply_eq_zero
      exact hdouble
    have hT : (S.erase ((k : ℤ) + 1)) ≠ ∅ := by
      apply Finset.nonempty_iff_ne_empty.mp
      exact ⟨v, Finset.mem_erase.mpr ⟨hvne_a, hvS⟩⟩
    have hthird : wedge1 ((k : ℤ) + 1) (oneExt - etaFn (R := R) k) S = 0 := by
      apply wedge1_eq_zero_of_apply_eq_zero
      have he := (hmem_erase_a rfl (Ne.symm hvne_a)).2
      simp [Pi.sub_apply, oneExt, hT, he]
    have heta_mid : wedge1 (-((k : ℤ) + 1)) (omegaFn (R := R) k) S = 0 := by
      apply wedge1_eq_zero_of_apply_eq_zero
      exact (hmem_erase_a rfl (Ne.symm hvne_na)).1
    constructor
    · rw [omegaFn_succ]
      simp only [Pi.add_apply, h1, hmid, hthird, add_zero]
    · rw [etaFn_succ]
      simp only [Pi.add_apply, h1eta, heta_mid, add_zero]

lemma omegaFn_etaFn_eq_zero_of_exists_notMem {R : Type*} [CommRing R] (k : ℕ)
    (S : Finset ℤ) (hS : ∃ v ∈ S, v ∉ Vset k) :
    omegaFn (R := R) k S = 0 ∧ etaFn (R := R) k S = 0 :=
  omegaFn_etaFn_eq_zero_of_exists_notMem_aux k S hS

/-- Lemma C.6(2) (subset-sum ranges): `omegaFn k S ≠ 0` implies
`0 ≤ ∑ x ∈ S, x ≤ k`, and `etaFn k S ≠ 0` implies `-k ≤ ∑ x ∈ S, x ≤ -1`. -/
lemma omegaFn_etaFn_sum_bounds_aux {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (S : Finset ℤ),
      (omegaFn (R := R) k S ≠ 0 → 0 ≤ ∑ x ∈ S, x ∧ ∑ x ∈ S, x ≤ (k : ℤ)) ∧
      (etaFn (R := R) k S ≠ 0 → -(k : ℤ) ≤ ∑ x ∈ S, x ∧ ∑ x ∈ S, x ≤ -1) := by
  intro k
  induction k with
  | zero =>
    intro S
    constructor
    · intro h
      by_cases hS : S = ∅
      · subst hS
        simp
      · by_cases hS2 : S = {0}
        · subst hS2
          simp
        · rw [omegaFn_zero_apply] at h
          simp [hS, hS2] at h
    · intro h
      simp [etaFn_zero] at h
  | succ k ih =>
    intro S
    constructor
    · intro h
      rw [omegaFn_succ] at h
      simp only [Pi.add_apply] at h
      by_cases h1 : omegaFn (R := R) k S = 0
      · by_cases h2 : wedge1 (-((k : ℤ) + 1)) (wedge1 ((k : ℤ) + 1) (omegaFn (R := R) k)) S = 0
        · have h3 : wedge1 ((k : ℤ) + 1) (oneExt - etaFn (R := R) k) S ≠ 0 := by
            intro hz
            apply h
            rw [h1, h2, hz]
            simp
          obtain ⟨haS, hT⟩ := mem_of_wedge1_ne_zero h3
          have hsumS : ∑ x ∈ S, x = (∑ x ∈ S.erase ((k : ℤ) + 1), x) + ((k : ℤ) + 1) :=
            (sum_erase_add_of_mem haS).symm
          rw [hsumS]
          push_cast
          by_cases hη : etaFn (R := R) k (S.erase ((k : ℤ) + 1)) = 0
          · have h1ext : oneExt (R := R) (S.erase ((k : ℤ) + 1)) ≠ 0 := by
              intro hz
              apply hT
              simp [Pi.sub_apply, hz, hη]
            have hTempty : S.erase ((k : ℤ) + 1) = ∅ := by
              by_contra hne
              exact h1ext (by simp [oneExt, hne])
            have hsum0 : ∑ x ∈ S.erase ((k : ℤ) + 1), x = 0 := by
              rw [hTempty]
              simp
            omega
          · obtain ⟨hlo, hhi⟩ := (ih (S.erase ((k : ℤ) + 1))).2 hη
            omega
        · obtain ⟨hwaS, hmid⟩ := mem_of_wedge1_ne_zero h2
          obtain ⟨haT, hωT⟩ := mem_of_wedge1_ne_zero hmid
          obtain ⟨hlo, hhi⟩ := (ih _).1 hωT
          have heq1 := sum_erase_add_of_mem haT
          have heq2 := sum_erase_add_of_mem hwaS
          push_cast
          omega
      · obtain ⟨hlo, hhi⟩ := (ih S).1 h1
        push_cast
        omega
    · intro h
      rw [etaFn_succ] at h
      simp only [Pi.add_apply] at h
      by_cases h1 : etaFn (R := R) k S = 0
      · have h2 : wedge1 (-((k : ℤ) + 1)) (omegaFn (R := R) k) S ≠ 0 := by
          intro hz
          apply h
          rw [h1, hz]
          simp
        obtain ⟨hwS, hωT⟩ := mem_of_wedge1_ne_zero h2
        obtain ⟨hlo, hhi⟩ := (ih _).1 hωT
        have heq := sum_erase_add_of_mem hwS
        push_cast
        omega
      · obtain ⟨hlo, hhi⟩ := (ih S).2 h1
        push_cast
        omega

lemma omegaFn_sum_bounds {R : Type*} [CommRing R] (k : ℕ) (S : Finset ℤ)
    (h : omegaFn (R := R) k S ≠ 0) :
    0 ≤ ∑ x ∈ S, x ∧ ∑ x ∈ S, x ≤ (k : ℤ) :=
  (omegaFn_etaFn_sum_bounds_aux k S).1 h

lemma etaFn_sum_bounds {R : Type*} [CommRing R] (k : ℕ) (S : Finset ℤ)
    (h : etaFn (R := R) k S ≠ 0) :
    -(k : ℤ) ≤ ∑ x ∈ S, x ∧ ∑ x ∈ S, x ≤ -1 :=
  (omegaFn_etaFn_sum_bounds_aux k S).2 h

/-- The supports of `omegaFn k` and `etaFn k` are disjoint (their subset-sum
ranges `[0, k]` and `[-k, -1]` are disjoint). -/
lemma etaFn_eq_zero_of_omegaFn_ne_zero {R : Type*} [CommRing R] (k : ℕ) (S : Finset ℤ)
    (h : omegaFn (R := R) k S ≠ 0) : etaFn (R := R) k S = 0 := by
  by_contra hη
  have hω := omegaFn_sum_bounds k S h
  have hηb := etaFn_sum_bounds k S hη
  omega

lemma omegaFn_empty {R : Type*} [CommRing R] : ∀ k : ℕ, omegaFn (R := R) k ∅ = 1 := by
  intro k
  induction k with
  | zero => simp [omegaFn_zero_apply]
  | succ k ih =>
    rw [omegaFn_succ]
    simp [Pi.add_apply, ih, wedge1]

lemma etaFn_empty {R : Type*} [CommRing R] : ∀ k : ℕ, etaFn (R := R) k ∅ = 0 := by
  intro k
  induction k with
  | zero => simp [etaFn_zero]
  | succ k ih =>
    rw [etaFn_succ]
    simp [Pi.add_apply, ih, wedge1]

lemma Vset_zero : Vset 0 = {0} := by
  ext x
  simp only [Vset, Finset.mem_Icc, Finset.mem_singleton, Nat.cast_zero, neg_zero]
  omega

/-- Lemma C.6(3) (top value): `omegaFn k (Vset k) = 1`.  In the step, only
the `ω ∧ e_{k+1} ∧ e_{-(k+1)}` term contributes at the top window; its sign
is `(-1)^(2k+2) = 1` (the `e_{-(k+1)}` filter counts all `2k+2` remaining
elements, the `e_{k+1}` filter is empty), and the doubly-erased window is
`Vset k`. -/
lemma omegaFn_top {R : Type*} [CommRing R] : ∀ k : ℕ, omegaFn (R := R) k (Vset k) = 1 := by
  intro k
  induction k with
  | zero =>
    rw [Vset_zero, omegaFn_zero_apply]
    simp
  | succ k ih =>
    have hmem_a : ((k : ℤ) + 1) ∈ Vset (k + 1) := succ_mem_Vset_succ k
    have hmem_na : (-((k : ℤ) + 1)) ∈ Vset (k + 1) := negSucc_mem_Vset_succ k
    have h1 : omegaFn (R := R) k (Vset (k + 1)) = 0 :=
      (omegaFn_etaFn_eq_zero_of_exists_notMem k _
        ⟨((k : ℤ) + 1), hmem_a, succ_notMem_Vset k⟩).1
    have hdouble : ((Vset (k + 1)).erase (-((k : ℤ) + 1))).erase ((k : ℤ) + 1) = Vset k := by
      ext t
      simp only [Finset.mem_erase, mem_Vset, Nat.cast_add, Nat.cast_one]
      omega
    have hinner_val : wedge1 ((k : ℤ) + 1) (omegaFn (R := R) k)
        ((Vset (k + 1)).erase (-((k : ℤ) + 1))) = omegaFn (R := R) k (Vset k) := by
      rw [wedge1_apply]
      have ha_mem : ((k : ℤ) + 1) ∈ (Vset (k + 1)).erase (-((k : ℤ) + 1)) := by
        apply Finset.mem_erase.mpr
        refine ⟨?_, hmem_a⟩
        have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
        omega
      simp only [ha_mem, ite_true]
      rw [hdouble]
      have hf1 : (Vset k).filter (fun t => ((k : ℤ) + 1) < t) = ∅ := by
        apply Finset.filter_false_of_mem
        intro t ht hlt
        rw [mem_Vset] at ht
        omega
      rw [hf1]
      simp
    have hmid : wedge1 (-((k : ℤ) + 1)) (wedge1 ((k : ℤ) + 1) (omegaFn (R := R) k))
        (Vset (k + 1)) = 1 := by
      rw [wedge1_apply]
      simp only [hmem_na, ite_true]
      rw [hinner_val]
      have hfilter2 : ((Vset (k + 1)).erase (-((k : ℤ) + 1))).filter
            (fun t => -((k : ℤ) + 1) < t) = (Vset (k + 1)).erase (-((k : ℤ) + 1)) := by
        apply Finset.filter_true_of_mem
        intro t ht
        have ht1 : t ≠ -((k : ℤ) + 1) := (Finset.mem_erase.mp ht).1
        have ht2 := (Finset.mem_erase.mp ht).2
        rw [mem_Vset] at ht2
        push_cast at ht2
        omega
      have hexp : (((Vset (k + 1)).erase (-((k : ℤ) + 1))).filter
            (fun t => -((k : ℤ) + 1) < t)).card = 2 * (k + 1) := by
        rw [hfilter2, Finset.card_erase_of_mem hmem_na, card_Vset]
        omega
      rw [hexp, Even.neg_one_pow ⟨k + 1, by ring⟩, one_mul, ih]
    have hthird : wedge1 ((k : ℤ) + 1) (oneExt - etaFn (R := R) k) (Vset (k + 1)) = 0 := by
      apply wedge1_eq_zero_of_apply_eq_zero
      have hmem : (-((k : ℤ) + 1)) ∈ (Vset (k + 1)).erase ((k : ℤ) + 1) := by
        apply Finset.mem_erase.mpr
        refine ⟨?_, hmem_na⟩
        have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
        omega
      have hTne : (Vset (k + 1)).erase ((k : ℤ) + 1) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp ⟨-((k : ℤ) + 1), hmem⟩
      have heta0 : etaFn (R := R) k ((Vset (k + 1)).erase ((k : ℤ) + 1)) = 0 :=
        (omegaFn_etaFn_eq_zero_of_exists_notMem k _
          ⟨-((k : ℤ) + 1), hmem, negSucc_notMem_Vset k⟩).2
      simp [Pi.sub_apply, oneExt, hTne, heta0]
    rw [omegaFn_succ]
    simp only [Pi.add_apply, h1, hmid, hthird, add_zero, zero_add]

/-- Lemma C.6(1): `(omegaFn k) ∧ 1_k = (omegaFn k - 1) + etaFn k`, i.e.
`wedgeAll (Vset k) (omegaFn k) = omegaFn k - oneExt + etaFn k`.
The step expands `W_{k+1} ω_{k+1}` with `W_{k+1} = W_k + L_{k+1} + L_{-(k+1)}`,
uses anticommutation to move `W_k` past the new generators, `W_k² = 0`
applied to the induction hypothesis to get the companion identity for
`etaFn k`, and nilpotence `L_{±(k+1)}² = 0`. -/
lemma wedgeAll_omegaFn {R : Type*} [CommRing R] :
    ∀ k : ℕ, wedgeAll (Vset k) (omegaFn (R := R) k) =
      omegaFn (R := R) k - oneExt + etaFn (R := R) k := by
  intro k
  induction k with
  | zero =>
    funext S
    rw [wedgeAll_apply, Vset_zero]
    simp only [Finset.sum_singleton, Pi.add_apply, Pi.sub_apply, etaFn_zero, Pi.zero_apply,
      add_zero]
    by_cases h0 : (0 : ℤ) ∈ S
    · by_cases hSeq : S = {0}
      · subst hSeq
        simp [wedge1_apply, omegaFn_zero_apply, oneExt]
      · have hSne : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨0, h0⟩
        have herase_ne : S.erase (0 : ℤ) ≠ ∅ := by
          intro hz
          apply hSeq
          ext x
          constructor
          · intro hx
            simp only [Finset.mem_singleton]
            by_contra hx0
            have hx' : x ∈ S.erase (0 : ℤ) := Finset.mem_erase.mpr ⟨hx0, hx⟩
            rw [hz] at hx'
            simp at hx'
          · intro hx
            simp only [Finset.mem_singleton] at hx
            subst hx
            exact h0
        have herase_ne2 : S.erase (0 : ℤ) ≠ {0} := by
          intro hz
          have hmem : (0 : ℤ) ∈ S.erase (0 : ℤ) := by
            rw [hz]
            simp
          simp at hmem
        have e1 : omegaFn (R := R) 0 S = 0 := by
          rw [omegaFn_zero_apply]
          simp [hSne, hSeq]
        have e2 : oneExt (R := R) S = 0 := by simp [oneExt, hSne]
        have e3 : omegaFn (R := R) 0 (S.erase (0 : ℤ)) = 0 := by
          rw [omegaFn_zero_apply]
          simp [herase_ne, herase_ne2]
        simp [wedge1_apply, h0, e1, e2, e3]
    · have hL : wedge1 (0 : ℤ) (omegaFn (R := R) 0) S = 0 :=
        wedge1_eq_zero_of_not_mem h0
      by_cases hSeq : S = ∅
      · subst hSeq
        simp [wedge1, omegaFn_zero_apply, oneExt]
      · have hSne2 : S ≠ {0} := by
          intro heq
          apply h0
          rw [heq]
          simp
        have e1 : omegaFn (R := R) 0 S = 0 := by
          rw [omegaFn_zero_apply]
          simp [hSeq, hSne2]
        have e2 : oneExt (R := R) S = 0 := by simp [oneExt, hSeq]
        rw [hL, e1, e2]
        simp
  | succ k ih =>
    have hWη : wedgeAll (Vset k) (etaFn (R := R) k) =
        wedgeAll (Vset k) oneExt - wedgeAll (Vset k) (omegaFn (R := R) k) := by
      have h := congrArg (wedgeAll (Vset k)) ih
      simp only [wedgeAll_wedgeAll, wedgeAll_add, wedgeAll_sub] at h
      linear_combination -h
    have hz1 : wedge1 ((k : ℤ) + 1)
        (wedge1 (-((k : ℤ) + 1)) (wedge1 ((k : ℤ) + 1) (omegaFn (R := R) k))) = 0 := by
      rw [wedge1_comm_general, wedge1_self, wedge1_zero, neg_zero]
    have hWcomm2 : ∀ X : Finset ℤ → R,
        wedgeAll (Vset k) (wedge1 (-((k : ℤ) + 1)) (wedge1 ((k : ℤ) + 1) X)) =
          wedge1 (-((k : ℤ) + 1)) (wedge1 ((k : ℤ) + 1) (wedgeAll (Vset k) X)) := by
      intro X
      rw [wedgeAll_wedge1_comm, wedgeAll_wedge1_comm, wedge1_neg, neg_neg]
    rw [wedgeAll_Vset_succ, omegaFn_succ, etaFn_succ]
    simp only [wedgeAll_add, wedgeAll_sub, wedge1_add, wedge1_sub]
    simp only [hz1, wedge1_self]
    simp only [hWcomm2, wedgeAll_wedge1_comm]
    rw [hWη, ih]
    simp only [wedge1_add, wedge1_sub]
    abel

/-! ## 5. The window theorem (DP form)

Pointwise identity: for `F` vanishing on negatives and constant `= c` on
`[0, k]`, every subset `S ⊆ Vset k` satisfies
`fF F S = c^(S.card) * omegaFn k S` (the subset hypothesis is essential:
`summing over `S` versus over `Vset k` can disagree outside the window).
The induction step expands `fF` once, rewrites the inner sum as
`c^(r-1) * (wedgeAll (Vset k) (omegaFn k)) S` (terms with `v ∉ S` vanish,
so summing over `S ⊆ Vset k` or over `Vset k` agrees), applies Lemma C.6(1) to get
`omegaFn k S + etaFn k S` (the `oneExt` term vanishes at nonempty `S`),
and then separates the disjoint-support cases: if `omegaFn k S ≠ 0` then
`∑ S ∈ [0, k]`, `etaFn k S = 0` and `F (∑ S) = c`; if only `etaFn k S ≠ 0`
then `∑ S < 0` and `F (∑ S) = 0`. -/

lemma wedgeAll_apply_eq_sum {R : Type*} [CommRing R] (V : Finset ℤ)
    (ω : Finset ℤ → R) (S : Finset ℤ) (hSV : S ⊆ V) :
    wedgeAll V ω S = ∑ v ∈ S, wedge1 v ω S := by
  rw [wedgeAll_apply]
  symm
  apply Finset.sum_subset hSV
  intro v _ hvS
  exact wedge1_eq_zero_of_not_mem hvS

lemma window_pointwise_aux {R : Type*} [CommRing R] (k : ℕ) (F : ℤ → R) (c : R)
    (hneg : ∀ a < 0, F a = 0) (hwin : ∀ a, 0 ≤ a → a ≤ (k : ℤ) → F a = c) :
    ∀ S : Finset ℤ, S ⊆ Vset k → fF F S = c ^ S.card * omegaFn (R := R) k S := by
  have key : ∀ r : ℕ, ∀ S : Finset ℤ, S.card = r → S ⊆ Vset k →
      fF F S = c ^ S.card * omegaFn (R := R) k S := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ihr =>
      intro S hcard hSsub
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · subst hr0
        have hS : S = ∅ := Finset.card_eq_zero.mp hcard
        subst hS
        simp [fF_empty, omegaFn_empty]
      · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hrpos)
        have hSne : S ≠ ∅ := by
          intro hz
          subst hz
          simp at hcard
        have herase_card : ∀ v ∈ S, (S.erase v).card = r' := by
          intro v hv
          rw [Finset.card_erase_of_mem hv, hcard]
          simp
        have hsum : (∑ v ∈ S, (-1 : R) ^ (S.filter (fun t => v < t)).card *
              fF F (S.erase v)) =
            c ^ r' * (omegaFn (R := R) k S + etaFn (R := R) k S) := by
          have hterm : ∀ v ∈ S, (-1 : R) ^ (S.filter (fun t => v < t)).card *
                fF F (S.erase v) = c ^ r' * wedge1 v (omegaFn (R := R) k) S := by
            intro v hv
            rw [wedge1_apply]
            simp only [hv, ite_true]
            rw [ihr r' (by omega) (S.erase v) (herase_card v hv)
              ((Finset.erase_subset v S).trans hSsub), herase_card v hv,
              ← filter_card_erase (S := S) (v := v)]
            ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
            ← wedgeAll_apply_eq_sum (Vset k) (omegaFn (R := R) k) S hSsub, wedgeAll_omegaFn k]
          simp only [Pi.add_apply, Pi.sub_apply]
          have h1ext : oneExt (R := R) S = 0 := by simp [oneExt, hSne]
          rw [h1ext]
          simp only [sub_zero]
        rw [fF_of_nonempty hSne, hsum, hcard, pow_succ]
        by_cases hω : omegaFn (R := R) k S = 0
        · by_cases hη : etaFn (R := R) k S = 0
          · simp [hω, hη]
          · have hsumneg : ∑ x ∈ S, x < 0 := by
              have hb := (etaFn_sum_bounds k S hη).2
              omega
            rw [hneg _ hsumneg]
            simp [hω]
        · have hη : etaFn (R := R) k S = 0 :=
            etaFn_eq_zero_of_omegaFn_ne_zero k S hω
          obtain ⟨hlo, hhi⟩ := omegaFn_sum_bounds k S hω
          rw [hwin _ hlo hhi, hη]
          simp only [add_zero]
          ring
  intro S hSsub
  exact key S.card S rfl hSsub

/-- Window theorem, `Vset k` form: `fF F (Vset k) = c^(2k+1)`. -/
lemma fF_window_Vset {R : Type*} [CommRing R] (k : ℕ) (F : ℤ → R) (c : R)
    (hneg : ∀ a < 0, F a = 0) (hwin : ∀ a, 0 ≤ a → a ≤ (k : ℤ) → F a = c) :
    fF F (Vset k) = c ^ (2 * k + 1) := by
  rw [window_pointwise_aux k F c hneg hwin (Vset k) (Finset.Subset.refl _),
    omegaFn_top k, card_Vset, mul_one]

/-- Window theorem in the paper's `n` indexing (`n = k + 1`, window
`Icc (-(n-1)) (n-1)` of card `2n - 1`): if `F a = 0` for `a < 0` and
`F a = c` for `0 ≤ a ≤ n - 1`, then `fF F (Icc (-(n-1)) (n-1)) = c^(2n-1)`. -/
lemma window_invariant {R : Type*} [CommRing R] (F : ℤ → R) (c : R) (n : ℕ)
    (hn : 1 ≤ n) (hneg : ∀ a < 0, F a = 0)
    (hwin : ∀ a, 0 ≤ a → a ≤ (n : ℤ) - 1 → F a = c) :
    fF F (Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)) = c ^ (2 * n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hIcc : Finset.Icc (-((((k + 1 : ℕ) : ℤ)) - 1)) ((((k + 1 : ℕ) : ℤ)) - 1) = Vset k := by
    ext x
    simp only [Finset.mem_Icc, mem_Vset]
    push_cast
    omega
  rw [hIcc, fF_window_Vset k F c hneg (by
    intro a ha1 ha2
    apply hwin a ha1
    push_cast
    omega)]
  congr 1

/-! ## 6. Wilson-type lemmas C.10 and C.11 -/

/-- Falling product `m (m-1) … (m-p+1)` over integers. -/
def fallingZ (m : ℤ) (p : ℕ) : ℤ :=
  ∏ i ∈ Finset.range p, (m - (i : ℤ))

lemma prod_range_cast_factorial {α : Type*} [CommSemiring α] (n : ℕ) :
    (∏ i ∈ Finset.range n, ((i : α) + 1)) = ((Nat.factorial n : ℕ) : α) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

/-- Among any `p` consecutive integers one is divisible by `p`, so
`(p : ℤ) ∣ fallingZ m p` for every `m`. -/
lemma dvd_fallingZ {p : ℕ} (hp : 0 < p) (m : ℤ) : (p : ℤ) ∣ fallingZ m p := by
  have hPne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  set r := m % (p : ℤ) with hrdef
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hPne
  have hrlt : r < (p : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  set rN := r.toNat with hrNdef
  have hrcast : ((rN : ℤ)) = r := Int.toNat_of_nonneg hr0
  have hrNlt : rN < p := by
    have h : ((rN : ℤ)) < (p : ℤ) := hrcast ▸ hrlt
    exact_mod_cast h
  have hfactor : (p : ℤ) ∣ (m - (rN : ℤ)) := by
    have hm : m - ((rN : ℤ)) = (p : ℤ) * (m / (p : ℤ)) := by
      rw [hrcast, hrdef]
      have h := Int.mul_ediv_add_emod m (p : ℤ)
      omega
    exact ⟨m / (p : ℤ), by rw [hm]⟩
  unfold fallingZ
  exact dvd_trans hfactor
    (Finset.dvd_prod_of_mem (fun i : ℕ => m - (i : ℤ)) (Finset.mem_range.mpr hrNlt))

/-- Lemma C.10: for prime `p` and `p ≤ m < p²`, the falling product
`fallingZ m p` has `p`-adic valuation exactly `1`, and
`fallingZ m p / p ≡ -(m / p) [MOD p]`.  (Stated as: `fallingZ m p = p * t`
with `t ≡ -(m/p) [ZMOD p]` and `p ∤ t`.) -/
lemma fallingZ_prime_exists {p : ℕ} (hp : p.Prime) {m : ℤ}
    (hm1 : (p : ℤ) ≤ m) (hm2 : m < (p : ℤ) ^ 2) :
    ∃ t : ℤ, fallingZ m p = (p : ℤ) * t ∧ t ≡ -(m / (p : ℤ)) [ZMOD (p : ℤ)] ∧
      ¬ (p : ℤ) ∣ t := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.pos.ne'⟩
  have hp0 : 0 < p := hp.pos
  have hPpos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp0
  have hPne : (p : ℤ) ≠ 0 := ne_of_gt hPpos
  set q := m / (p : ℤ) with hqdef
  set r := m % (p : ℤ) with hrdef
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hPne
  have hrlt : r < (p : ℤ) := Int.emod_lt_of_pos _ hPpos
  have hm_eq : m = (p : ℤ) * q + r := by
    rw [hqdef, hrdef]
    exact (Int.mul_ediv_add_emod m (p : ℤ)).symm
  have hq1 : 1 ≤ q := by
    have h := (Int.le_ediv_iff_mul_le hPpos).mpr (show 1 * (p : ℤ) ≤ m by simpa using hm1)
    exact h
  have hqlt : q < (p : ℤ) := by
    have h := (Int.ediv_lt_iff_lt_mul hPpos).mpr (show m < (p : ℤ) * (p : ℤ) by
      rwa [pow_two] at hm2)
    exact h
  set rN := r.toNat with hrNdef
  have hrcast : ((rN : ℤ)) = r := Int.toNat_of_nonneg hr0
  have hrNlt : rN < p := by
    have h : ((rN : ℤ)) < (p : ℤ) := hrcast ▸ hrlt
    exact_mod_cast h
  have hmem : rN ∈ Finset.range p := Finset.mem_range.mpr hrNlt
  have hothers_cast :
      ((∏ i ∈ (Finset.range p).erase rN, (m - (i : ℤ)) : ℤ) : ZMod p) = -1 := by
    rw [Int.cast_prod]
    have hmcast : ((m : ℤ) : ZMod p) = (rN : ZMod p) := by
      rw [hm_eq]
      push_cast
      simp [← hrcast]
    have hfactor : ∀ i ∈ (Finset.range p).erase rN,
        ((m - (i : ℤ) : ℤ) : ZMod p) = (rN : ZMod p) - (i : ZMod p) := by
      intro i _
      push_cast
      rw [hmcast]
    rw [Finset.prod_congr rfl hfactor]
    have hprod : (∏ i ∈ (Finset.range p).erase rN, ((rN : ZMod p) - (i : ZMod p))) =
        ∏ b ∈ Finset.Ico 1 p, (b : ZMod p) := by
      apply Finset.prod_bij (s := (Finset.range p).erase rN) (t := Finset.Ico 1 p)
        (f := fun i : ℕ => (rN : ZMod p) - (i : ZMod p)) (g := fun b : ℕ => (b : ZMod p))
        (fun i _ => ((rN : ZMod p) - (i : ZMod p)).val)
      · intro i hi
        rw [Finset.mem_erase, Finset.mem_range] at hi
        obtain ⟨hine, hilt⟩ := hi
        rw [Finset.mem_Ico]
        have hne : ((rN : ZMod p) - (i : ZMod p)) ≠ 0 := by
          rw [sub_ne_zero]
          intro heq
          apply hine
          have hv := congrArg ZMod.val heq
          simp only [ZMod.val_cast_of_lt hrNlt, ZMod.val_cast_of_lt hilt] at hv
          exact hv.symm
        have hvalne : ((rN : ZMod p) - (i : ZMod p)).val ≠ 0 := by
          intro hv
          apply hne
          have hc := congrArg (fun n : ℕ => (n : ZMod p)) hv
          simp only [Nat.cast_zero, ZMod.natCast_zmod_val] at hc
          exact hc
        exact ⟨Nat.one_le_iff_ne_zero.mpr hvalne, ZMod.val_lt _⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        rw [Finset.mem_erase, Finset.mem_range] at hi₁ hi₂
        have helem := ZMod.val_injective p heq
        have hicast : (i₁ : ZMod p) = (i₂ : ZMod p) := by
          have h2 : (i₁ : ZMod p) = (rN : ZMod p) - ((rN : ZMod p) - (i₁ : ZMod p)) := by
            abel
          rw [h2, helem]
          abel
        have hv := congrArg ZMod.val hicast
        simp only [ZMod.val_cast_of_lt hi₁.2, ZMod.val_cast_of_lt hi₂.2] at hv
        exact hv
      · intro b hb
        rw [Finset.mem_Ico] at hb
        refine ⟨((rN : ZMod p) - (b : ZMod p)).val, ?_, ?_⟩
        · rw [Finset.mem_erase, Finset.mem_range]
          constructor
          · intro heq
            have hc := congrArg (fun n : ℕ => (n : ZMod p)) heq
            simp only [ZMod.natCast_zmod_val] at hc
            have hb0 : (b : ZMod p) ≠ 0 := by
              intro hz
              have hv := congrArg ZMod.val hz
              simp only [ZMod.val_cast_of_lt hb.2, ZMod.val_zero] at hv
              omega
            exact hb0 (by linear_combination -hc)
          · exact ZMod.val_lt _
        · have hc : (((rN : ZMod p) - (b : ZMod p)).val : ZMod p) =
              (rN : ZMod p) - (b : ZMod p) := ZMod.natCast_zmod_val _
          rw [hc]
          have hsub : (rN : ZMod p) - ((rN : ZMod p) - (b : ZMod p)) = (b : ZMod p) := by
            abel
          rw [hsub, ZMod.val_cast_of_lt hb.2]
      · intro i _
        rw [ZMod.natCast_zmod_val]
    rw [hprod, ZMod.prod_Ico_one_prime]
  have htcast : ((q * (∏ i ∈ (Finset.range p).erase rN, (m - (i : ℤ))) : ℤ) : ZMod p) =
      -((q : ℤ) : ZMod p) := by
    rw [Int.cast_mul, hothers_cast]
    simp
  refine ⟨q * (∏ i ∈ (Finset.range p).erase rN, (m - (i : ℤ))), ?_, ?_, ?_⟩
  · unfold fallingZ
    rw [← Finset.mul_prod_erase (Finset.range p) (fun i => m - (i : ℤ)) hmem]
    have hmr : m - ((rN : ℤ)) = (p : ℤ) * q := by
      rw [hrcast]
      omega
    rw [hmr]
    ring
  · apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    rw [htcast]
    simp only [Int.cast_neg]
  · intro hdvd
    have hcast0 : ((q * (∏ i ∈ (Finset.range p).erase rN, (m - (i : ℤ))) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    rw [htcast] at hcast0
    have hqcast0 : ((q : ℤ) : ZMod p) = 0 := neg_eq_zero.mp hcast0
    have hdvdq : (p : ℤ) ∣ q := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hqcast0
    have hqpos : 0 < q := hq1
    have hle : (p : ℤ) ≤ q := Int.le_of_dvd hqpos hdvdq
    omega

/-- `W_p = ∏_{k < 2p} k!` over integers. -/
def Wfact (p : ℕ) : ℤ :=
  ∏ k ∈ Finset.range (2 * p), ((Nat.factorial k : ℕ) : ℤ)

lemma sum_range_add_one_eq (p : ℕ) :
    ∑ k ∈ Finset.range p, (k + 1) = p * (p + 1) / 2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih,
      show (p + 1) * (p + 2) = p * (p + 1) + 2 * (p + 1) by ring,
      Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

lemma factorial_add_mul {p : ℕ} (hp : 0 < p) (j : ℕ) :
    ((Nat.factorial (p + j) : ℕ) : ℤ) = (p : ℤ) *
      (((Nat.factorial (p - 1) : ℕ) : ℤ) *
        ∏ i ∈ Finset.range j, ((p : ℤ) + ((i : ℤ) + 1))) := by
  induction j with
  | zero =>
    simp only [Nat.add_zero, Finset.range_zero, Finset.prod_empty, mul_one]
    have hnat : Nat.factorial p = p * Nat.factorial (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp]
      rw [Nat.factorial_succ, Nat.sub_add_cancel hp]
    exact_mod_cast hnat
  | succ j ih =>
    have e : p + (j + 1) = (p + j) + 1 := by omega
    rw [e, Nat.factorial_succ, Finset.prod_range_succ]
    push_cast
    rw [ih]
    ring

/-- Lemma C.11: `W_p = p^p * w` with
`w ≡ (-1)^p * (-1)^(p(p+1)/2) [MOD p]` (stated as a `ZMod p` cast
equality), and `p ∤ w`. -/
lemma Wfact_prime_exists {p : ℕ} (hp : p.Prime) :
    ∃ w : ℤ, Wfact p = (p : ℤ) ^ p * w ∧
      ((w : ℤ) : ZMod p) = (-1) ^ p * (-1) ^ (p * (p + 1) / 2) ∧ ¬ (p : ℤ) ∣ w := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.pos.ne'⟩
  have hp0 : 0 < p := hp.pos
  have hcastA : ∀ j : ℕ,
      ((((Nat.factorial (p - 1) : ℕ) : ℤ) *
        ∏ i ∈ Finset.range j, ((p : ℤ) + ((i : ℤ) + 1)) : ℤ) : ZMod p) =
        (-1) * ((Nat.factorial j : ℕ) : ZMod p) := by
    intro j
    push_cast
    simp only [ZMod.natCast_self, zero_add]
    rw [prod_range_cast_factorial, ZMod.wilsons_lemma]
  have hpair : ∀ k ∈ Finset.range p,
      ((Nat.factorial k : ℕ) : ZMod p) * ((Nat.factorial (p - 1 - k) : ℕ) : ZMod p) =
        (-1) ^ (p - k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    set m := p - 1 - k with hmdef
    have hkm : k + m = p - 1 := by omega
    have hfactNat : Nat.factorial (p - 1) =
        Nat.factorial k * ∏ i ∈ Finset.range m, (k + 1 + i) := by
      calc Nat.factorial (p - 1) = Nat.factorial (k + m) := by rw [hkm]
        _ = ∏ i ∈ Finset.range (k + m), (i + 1) := by
            simp
        _ = (∏ i ∈ Finset.range k, (i + 1)) *
            (∏ i ∈ Finset.range m, ((k + i) + 1)) := Finset.prod_range_add _ _ _
        _ = Nat.factorial k * ∏ i ∈ Finset.range m, (k + 1 + i) := by
            have hkfact : (∏ i ∈ Finset.range k, (i + 1)) = Nat.factorial k := by
              simp
            rw [hkfact]
            congr 1
            apply Finset.prod_congr rfl
            intro i _
            omega
    have hfactZ : ((Nat.factorial (p - 1) : ℕ) : ZMod p) =
        ((Nat.factorial k : ℕ) : ZMod p) *
          (∏ i ∈ Finset.range m, (((k + 1 + i : ℕ)) : ZMod p)) := by
      rw [hfactNat, Nat.cast_mul, Nat.cast_prod]
    have hprodneg : (∏ i ∈ Finset.range m, (((k + 1 + i : ℕ)) : ZMod p)) =
        (-1) ^ m * ((Nat.factorial m : ℕ) : ZMod p) := by
      have hfac : ∀ i ∈ Finset.range m,
          (((k + 1 + i : ℕ)) : ZMod p) = -(((m - i : ℕ)) : ZMod p) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hsum : (k + 1 + i) + (m - i) = p := by omega
        have hz : ((((k + 1 + i) + (m - i) : ℕ)) : ZMod p) = 0 := by
          rw [hsum]
          exact ZMod.natCast_self p
        rw [Nat.cast_add] at hz
        exact eq_neg_of_add_eq_zero_left hz
      rw [Finset.prod_congr rfl hfac, Finset.prod_neg, Finset.card_range]
      congr 1
      have hrefl : (∏ i ∈ Finset.range m, (((m - i : ℕ)) : ZMod p)) =
          ∏ i ∈ Finset.range m, (((i : ℕ) : ZMod p) + 1) := by
        rw [← Finset.prod_range_reflect (fun j : ℕ => ((j : ZMod p) + 1)) m]
        apply Finset.prod_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        have e : (m - 1 - i) + 1 = m - i := by omega
        rw [← e, Nat.cast_add, Nat.cast_one]
      rw [hrefl, prod_range_cast_factorial]
    have hWilson := ZMod.wilsons_lemma p
    rw [hfactZ, hprodneg] at hWilson
    have hsqneg : ((-1 : ZMod p) ^ m) * ((-1 : ZMod p) ^ m) = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨m, rfl⟩
    have hkey : ((Nat.factorial k : ℕ) : ZMod p) * ((Nat.factorial m : ℕ) : ZMod p) =
        -((-1 : ZMod p) ^ m) := by
      have h2 := congrArg (fun x : ZMod p => x * ((-1 : ZMod p) ^ m)) hWilson
      have hrearr : ((Nat.factorial k : ℕ) : ZMod p) *
            (((-1 : ZMod p) ^ m) * ((Nat.factorial m : ℕ) : ZMod p)) *
            ((-1 : ZMod p) ^ m) =
          (((Nat.factorial k : ℕ) : ZMod p) * ((Nat.factorial m : ℕ) : ZMod p)) *
            (((-1 : ZMod p) ^ m) * ((-1 : ZMod p) ^ m)) := by ring
      rw [hrearr, hsqneg, mul_one] at h2
      calc ((Nat.factorial k : ℕ) : ZMod p) * ((Nat.factorial m : ℕ) : ZMod p)
          = -1 * ((-1 : ZMod p) ^ m) := h2
        _ = -((-1 : ZMod p) ^ m) := by ring
    have hpk : p - k = m + 1 := by omega
    rw [hpk, pow_succ, hkey]
    ring
  have hsq : ((∏ k ∈ Finset.range p, ((Nat.factorial k : ℕ) : ZMod p))) ^ 2 =
      (-1) ^ (p * (p + 1) / 2) := by
    have hsumid : ∑ k ∈ Finset.range p, (p - k) = p * (p + 1) / 2 := by
      have hrefl : ∑ k ∈ Finset.range p, (p - k) = ∑ k ∈ Finset.range p, (k + 1) := by
        rw [← Finset.sum_range_reflect (fun j : ℕ => j + 1) p]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        omega
      rw [hrefl, sum_range_add_one_eq]
    calc ((∏ k ∈ Finset.range p, ((Nat.factorial k : ℕ) : ZMod p))) ^ 2
        = (∏ k ∈ Finset.range p, ((Nat.factorial k : ℕ) : ZMod p)) *
            (∏ k ∈ Finset.range p, ((Nat.factorial (p - 1 - k) : ℕ) : ZMod p)) := by
          rw [pow_two, Finset.prod_range_reflect (fun k : ℕ => ((Nat.factorial k : ℕ) : ZMod p)) p]
      _ = ∏ k ∈ Finset.range p,
            (((Nat.factorial k : ℕ) : ZMod p) *
              ((Nat.factorial (p - 1 - k) : ℕ) : ZMod p)) :=
          (Finset.prod_mul_distrib).symm
      _ = ∏ k ∈ Finset.range p, (-1) ^ (p - k) := Finset.prod_congr rfl hpair
      _ = (-1) ^ (∑ k ∈ Finset.range p, (p - k)) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = (-1) ^ (p * (p + 1) / 2) := by rw [hsumid]
  refine ⟨(∏ k ∈ Finset.range p, ((Nat.factorial k : ℕ) : ℤ)) *
      (∏ j ∈ Finset.range p, (((Nat.factorial (p - 1) : ℕ) : ℤ) *
        ∏ i ∈ Finset.range j, ((p : ℤ) + ((i : ℤ) + 1)))), ?_, ?_, ?_⟩
  · unfold Wfact
    have hsplit : (∏ k ∈ Finset.range (2 * p), ((Nat.factorial k : ℕ) : ℤ)) =
        (∏ k ∈ Finset.range p, ((Nat.factorial k : ℕ) : ℤ)) *
          (∏ j ∈ Finset.range p, ((Nat.factorial (p + j) : ℕ) : ℤ)) := by
      have h2p : 2 * p = p + p := by ring
      rw [h2p, Finset.prod_range_add]
    rw [hsplit]
    have hprodA : (∏ j ∈ Finset.range p, ((Nat.factorial (p + j) : ℕ) : ℤ)) =
        (p : ℤ) ^ p * (∏ j ∈ Finset.range p, (((Nat.factorial (p - 1) : ℕ) : ℤ) *
          ∏ i ∈ Finset.range j, ((p : ℤ) + ((i : ℤ) + 1)))) := by
      rw [Finset.prod_congr rfl (fun j _ => factorial_add_mul hp0 j),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hprodA]
    ring
  · have hwcast : (((∏ k ∈ Finset.range p, ((Nat.factorial k : ℕ) : ℤ)) *
        (∏ j ∈ Finset.range p, (((Nat.factorial (p - 1) : ℕ) : ℤ) *
          ∏ i ∈ Finset.range j, ((p : ℤ) + ((i : ℤ) + 1)))) : ℤ) : ZMod p) =
        (-1) ^ p * ((∏ k ∈ Finset.range p, ((Nat.factorial k : ℕ) : ZMod p))) ^ 2 := by
      rw [Int.cast_mul, Int.cast_prod, Int.cast_prod,
        Finset.prod_congr rfl (fun j hj => hcastA j),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      simp only [Int.cast_natCast]
      ring
    rw [hwcast, hsq]
  · intro hdvd
    have hcast0 : (((∏ k ∈ Finset.range p, ((Nat.factorial k : ℕ) : ℤ)) *
        (∏ j ∈ Finset.range p, (((Nat.factorial (p - 1) : ℕ) : ℤ) *
          ∏ i ∈ Finset.range j, ((p : ℤ) + ((i : ℤ) + 1)))) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    have hwcast : (((∏ k ∈ Finset.range p, ((Nat.factorial k : ℕ) : ℤ)) *
        (∏ j ∈ Finset.range p, (((Nat.factorial (p - 1) : ℕ) : ℤ) *
          ∏ i ∈ Finset.range j, ((p : ℤ) + ((i : ℤ) + 1)))) : ℤ) : ZMod p) =
        (-1) ^ p * ((∏ k ∈ Finset.range p, ((Nat.factorial k : ℕ) : ZMod p))) ^ 2 := by
      rw [Int.cast_mul, Int.cast_prod, Int.cast_prod,
        Finset.prod_congr rfl (fun j hj => hcastA j),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      simp only [Int.cast_natCast]
      ring
    rw [hwcast, hsq] at hcast0
    exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) hcast0

/-! ## 7. Final assembly

Scaling/negation lemmas for `fF`, a crude subset-sum bound, congruence of
`fF` values in `ZMod p` under pointwise congruence of the input function,
and the resulting computation `fF (Hfun p) (Vset (p-1)) ≡ -1 [MOD p]`. -/

lemma fF_scaling_aux {R : Type*} [CommRing R] (d : R) (F G : ℤ → R)
    (hG : ∀ a, G a = d * F a) :
    ∀ r : ℕ, ∀ S : Finset ℤ, S.card = r → fF G S = d ^ S.card * fF F S := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ihr =>
    intro S hcard
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · subst hr0
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      simp [fF_empty]
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hrpos)
      have hSne : S ≠ ∅ := by
        intro hz
        subst hz
        simp at hcard
      have herase_card : ∀ v ∈ S, (S.erase v).card = r' := by
        intro v hv
        rw [Finset.card_erase_of_mem hv, hcard]
        simp
      have hsum : (∑ v ∈ S, (-1 : R) ^ (S.filter (fun t => v < t)).card *
            fF G (S.erase v)) =
          d ^ r' * ∑ v ∈ S, (-1 : R) ^ (S.filter (fun t => v < t)).card *
            fF F (S.erase v) := by
        calc (∑ v ∈ S, (-1 : R) ^ (S.filter (fun t => v < t)).card * fF G (S.erase v))
            = ∑ v ∈ S, d ^ r' * ((-1 : R) ^ (S.filter (fun t => v < t)).card *
                fF F (S.erase v)) := by
              apply Finset.sum_congr rfl
              intro v hv
              rw [ihr r' (by omega) (S.erase v) (herase_card v hv), herase_card v hv]
              ring
          _ = d ^ r' * ∑ v ∈ S, (-1 : R) ^ (S.filter (fun t => v < t)).card *
                fF F (S.erase v) := (Finset.mul_sum _ _ _).symm
      rw [fF_of_nonempty hSne, fF_of_nonempty hSne, hG, hcard, pow_succ, hsum]
      ring

lemma fF_scaling {R : Type*} [CommRing R] (d : R) (F G : ℤ → R)
    (hG : ∀ a, G a = d * F a) (S : Finset ℤ) :
    fF G S = d ^ S.card * fF F S :=
  fF_scaling_aux d F G hG S.card S rfl

/-- Negating the input function negates `fF` once per level:
`fF (-F) S = (-1)^(S.card) * fF F S`. -/
lemma fF_neg {R : Type*} [CommRing R] (F : ℤ → R) (S : Finset ℤ) :
    fF (fun a => -F a) S = (-1 : R) ^ S.card * fF F S :=
  fF_scaling (-1) F (fun a => -F a) (fun a => by simp) S

/-- Crude bound: a subset of `Vset k` has sum at most `k²`
(the positive part has at most `k` terms, each at most `k`). -/
lemma sum_le_sq_of_subset_Vset {k : ℕ} {T : Finset ℤ} (hT : T ⊆ Vset k) :
    ∑ x ∈ T, x ≤ (k : ℤ) ^ 2 := by
  have hsplit : (∑ x ∈ T.filter (fun x => 0 < x), x) +
        (∑ x ∈ T.filter (fun x => ¬0 < x), x) = ∑ x ∈ T, x :=
    Finset.sum_filter_add_sum_filter_not T _ id
  have hnonpos : ∑ x ∈ T.filter (fun x => ¬0 < x), x ≤ 0 := by
    apply Finset.sum_nonpos
    intro x hx
    have hx2 : ¬0 < x := (Finset.mem_filter.mp hx).2
    omega
  have hcardP : (T.filter (fun x => 0 < x)).card ≤ k := by
    have hsub : T.filter (fun x => 0 < x) ⊆ Finset.Icc 1 (k : ℤ) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_Icc]
      exact ⟨by omega, (mem_Vset.mp (hT hx.1)).2⟩
    calc (T.filter (fun x => 0 < x)).card ≤ (Finset.Icc 1 (k : ℤ)).card :=
          Finset.card_le_card hsub
      _ = k := by
          rw [Int.card_Icc]
          simp
  have hPle : ∑ x ∈ T.filter (fun x => 0 < x), x ≤ (k : ℤ) * (k : ℤ) := by
    calc ∑ x ∈ T.filter (fun x => 0 < x), x
        ≤ ∑ _x ∈ T.filter (fun x => 0 < x), (k : ℤ) := by
          apply Finset.sum_le_sum
          intro x hx
          exact (mem_Vset.mp (hT (Finset.mem_filter.mp hx).1)).2
      _ = ((T.filter (fun x => 0 < x)).card : ℤ) * (k : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℤ) * (k : ℤ) := by
          apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg k)
          exact_mod_cast hcardP
  rw [← hsplit, pow_two]
  omega

/-- Congruence of DP values: if `F₁ ≡ F₂ [MOD p]` at every subset sum of
`S ⊆ Vset k`, then `fF F₁ S ≡ fF F₂ S [MOD p]` (stated as a `ZMod p`
cast equality). -/
lemma fF_cast_congr_aux {p : ℕ} (F₁ F₂ : ℤ → ℤ) (k : ℕ) :
    ∀ r : ℕ, ∀ S : Finset ℤ, S.card = r → S ⊆ Vset k →
      (∀ T ⊆ S, ((F₁ (∑ x ∈ T, x) : ℤ) : ZMod p) = ((F₂ (∑ x ∈ T, x) : ℤ) : ZMod p)) →
      ((fF F₁ S : ℤ) : ZMod p) = ((fF F₂ S : ℤ) : ZMod p) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ihr =>
    intro S hcard hSsub hcong
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · subst hr0
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      simp [fF_empty]
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hrpos)
      have hSne : S ≠ ∅ := by
        intro hz
        subst hz
        simp at hcard
      have herase_card : ∀ v ∈ S, (S.erase v).card = r' := by
        intro v hv
        rw [Finset.card_erase_of_mem hv, hcard]
        simp
      rw [fF_of_nonempty hSne, fF_of_nonempty hSne]
      push_cast
      rw [hcong S (Finset.Subset.refl S)]
      congr 1
      apply Finset.sum_congr rfl
      intro v hv
      rw [ihr r' (by omega) (S.erase v) (herase_card v hv)
        ((Finset.erase_subset v S).trans hSsub)
        (fun T hT => hcong T (hT.trans (Finset.erase_subset v S)))]

lemma fF_cast_congr {p : ℕ} (F₁ F₂ : ℤ → ℤ) (k : ℕ) (S : Finset ℤ) (hSsub : S ⊆ Vset k)
    (hcong : ∀ T ⊆ S, ((F₁ (∑ x ∈ T, x) : ℤ) : ZMod p) =
      ((F₂ (∑ x ∈ T, x) : ℤ) : ZMod p)) :
    ((fF F₁ S : ℤ) : ZMod p) = ((fF F₂ S : ℤ) : ZMod p) :=
  fF_cast_congr_aux F₁ F₂ k S.card S rfl hSsub hcong

/-- The DP input in Shah–Kiselev's monomial identity (after the walk
bijection): `Gfun p a = fallingZ (p + a) p` for `a ≥ 0`, else `0`. -/
def Gfun (p : ℕ) (a : ℤ) : ℤ :=
  if a < 0 then 0 else fallingZ ((p : ℤ) + a) p

/-- `Hfun p a = fallingZ (p + a) p / p` for `a ≥ 0` (exact division), else `0`;
so `Gfun p = p * Hfun p` pointwise. -/
def Hfun (p : ℕ) (a : ℤ) : ℤ :=
  if a < 0 then 0 else fallingZ ((p : ℤ) + a) p / (p : ℤ)

/-- The window function `1 + ⌊a/p⌋` for `a ≥ 0`, else `0`. -/
def Fhat (p : ℕ) (a : ℤ) : ℤ :=
  if a < 0 then 0 else 1 + a / (p : ℤ)

lemma Gfun_eq_mul_Hfun {p : ℕ} (hp : 0 < p) (a : ℤ) :
    Gfun p a = (p : ℤ) * Hfun p a := by
  by_cases ha : a < 0
  · simp [Gfun, Hfun, ha]
  · have hdvd := dvd_fallingZ hp ((p : ℤ) + a)
    simp only [Gfun, Hfun, ha, ite_false]
    exact (Int.mul_ediv_cancel' hdvd).symm

lemma Hfun_modEq {p : ℕ} (hp : p.Prime) {a : ℤ} (ha0 : 0 ≤ a)
    (ha_le : a ≤ ((p : ℤ) - 1) ^ 2) :
    Hfun p a ≡ -(Fhat p a) [ZMOD (p : ℤ)] := by
  have hp0 : 0 < p := hp.pos
  have hPpos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp0
  have hPne : (p : ℤ) ≠ 0 := ne_of_gt hPpos
  have hm1 : (p : ℤ) ≤ (p : ℤ) + a := by omega
  have hm2 : (p : ℤ) + a < (p : ℤ) ^ 2 := by
    have hsq : ((p : ℤ) - 1) ^ 2 = (p : ℤ) ^ 2 - 2 * (p : ℤ) + 1 := by ring
    rw [hsq] at ha_le
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    omega
  obtain ⟨t, htfact, htmod, -⟩ := fallingZ_prime_exists hp hm1 hm2
  have hna : ¬a < 0 := by omega
  have hH : Hfun p a = t := by
    simp only [Hfun, hna, ite_false]
    rw [htfact]
    exact Int.mul_ediv_cancel_left t hPne
  have hdiv : ((p : ℤ) + a) / (p : ℤ) = 1 + a / (p : ℤ) := by
    have e : (p : ℤ) + a = a + 1 * (p : ℤ) := by ring
    rw [e, Int.add_mul_ediv_right a 1 hPne, add_comm]
  have hFhat : Fhat p a = 1 + a / (p : ℤ) := by simp [Fhat, hna]
  rw [hH, hFhat, ← hdiv]
  exact htmod

/-- `fF (Hfun p) (Vset (p-1)) ≡ -1 [MOD p]`: by DP congruence
`Hfun p ≡ -Fhat p` on all subset sums (negative sums are `0 = 0`; nonnegative
sums are `≤ (p-1)²`, where Lemma C.10 applies), negation scaling, and the
window theorem for `Fhat p` with `c = 1` (note `(2p-1)` is odd). -/
lemma fF_Hfun_cast {p : ℕ} (hp : p.Prime) :
    ((fF (Hfun p) (Vset (p - 1)) : ℤ) : ZMod p) = -1 := by
  have hp0 : 0 < p := hp.pos
  have hcast : (((p - 1 : ℕ) : ℤ)) = (p : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]
    simp
  have hcast_eq : ((fF (Hfun p) (Vset (p - 1)) : ℤ) : ZMod p) =
      ((fF (fun a => -Fhat p a) (Vset (p - 1)) : ℤ) : ZMod p) := by
    refine fF_cast_congr _ _ _ _ (Finset.Subset.refl _) ?_
    intro T hT
    by_cases hneg : (∑ x ∈ T, x) < 0
    · simp [Hfun, Fhat, hneg]
    · have ha0 : 0 ≤ ∑ x ∈ T, x := by omega
      have hale : ∑ x ∈ T, x ≤ ((p : ℤ) - 1) ^ 2 := by
        have hb := sum_le_sq_of_subset_Vset hT
        rwa [hcast] at hb
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (Hfun_modEq hp ha0 hale)
  have hwinF : fF (Fhat p) (Vset (p - 1)) = 1 := by
    have h := fF_window_Vset (p - 1) (Fhat p) 1
      (fun a ha => by simp [Fhat, ha])
      (by
        intro a ha0 hale
        rw [hcast] at hale
        have hlt : a < (p : ℤ) := by omega
        have hdiv : a / (p : ℤ) = 0 := Int.ediv_eq_zero_of_lt ha0 hlt
        have hna : ¬a < 0 := by omega
        simp [Fhat, hna, hdiv])
    simpa using h
  rw [hcast_eq, fF_neg, hwinF, card_Vset]
  push_cast
  rw [Odd.neg_one_pow ⟨p - 1, rfl⟩]
  simp

/-- **Theorem C.2 form (conditional on the monomial identity).**

Assume Shah–Kiselev's monomial identity (their Claim 5.4) in DP form:
for all `n`, `c n * Wfact n = (-1)^(n-1) * fF (Gfun n) (Vset (n-1))`.
(The walk bijection Lemma C.4 and the permutation form of Lemma C.5
behind this rewriting are not formalized here; `c` is not redefined.)
Then for every prime `p`, `v_p (c p) = p - 1` in the form
`p^(p-1) ∣ c p`, `p ∤ c p / p^(p-1)`, and the unit part satisfies
`c p / p^(p-1) ≡ (-1)^(p(p+1)/2) [MOD p]`. -/
lemma valuation_eq_of_monomial_identity {p : ℕ} (hp : p.Prime) {c : ℕ → ℤ}
    (hmono : ∀ n : ℕ, c n * Wfact n =
      (-1 : ℤ) ^ (n - 1) * fF (Gfun n) (Vset (n - 1))) :
    (p : ℤ) ^ (p - 1) ∣ c p ∧ ¬ (p : ℤ) ∣ (c p / (p : ℤ) ^ (p - 1)) ∧
      (c p / (p : ℤ) ^ (p - 1)) ≡ (-1 : ℤ) ^ (p * (p + 1) / 2) [ZMOD (p : ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.pos.ne'⟩
  have hp0 : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hPpos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp0
  have hPne : (p : ℤ) ≠ 0 := ne_of_gt hPpos
  obtain ⟨w0, hWfact, hwcast, hwndvd⟩ := Wfact_prime_exists hp
  have hfFG : fF (Gfun p) (Vset (p - 1)) =
      (p : ℤ) ^ (2 * (p - 1) + 1) * fF (Hfun p) (Vset (p - 1)) := by
    rw [fF_scaling (p : ℤ) (Hfun p) (Gfun p) (fun a => Gfun_eq_mul_Hfun hp0 a), card_Vset]
  have heq : c p * w0 =
      (-1 : ℤ) ^ (p - 1) * (p : ℤ) ^ (p - 1) * fF (Hfun p) (Vset (p - 1)) := by
    have hpow : (p : ℤ) ^ (2 * (p - 1) + 1) = (p : ℤ) ^ p * (p : ℤ) ^ (p - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have heq2 : (p : ℤ) ^ p * (c p * w0) =
        (p : ℤ) ^ p * ((-1 : ℤ) ^ (p - 1) * (p : ℤ) ^ (p - 1) *
          fF (Hfun p) (Vset (p - 1))) := by
      calc (p : ℤ) ^ p * (c p * w0) = c p * ((p : ℤ) ^ p * w0) := by ring
        _ = c p * Wfact p := by rw [hWfact]
        _ = (-1 : ℤ) ^ (p - 1) * fF (Gfun p) (Vset (p - 1)) := hmono p
        _ = (p : ℤ) ^ p * ((-1 : ℤ) ^ (p - 1) * (p : ℤ) ^ (p - 1) *
              fF (Hfun p) (Vset (p - 1))) := by
            rw [hfFG, hpow]
            ring
    exact mul_left_cancel₀ (pow_ne_zero p hPne) heq2
  have hdvd_w : (p : ℤ) ^ (p - 1) ∣ c p * w0 := by
    rw [heq]
    exact ⟨(-1 : ℤ) ^ (p - 1) * fF (Hfun p) (Vset (p - 1)), by ring⟩
  have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime ((p : ℤ) ^ (p - 1)) w0 :=
    ((hprimeZ.coprime_iff_not_dvd).mpr hwndvd).pow_left
  have hdvd : (p : ℤ) ^ (p - 1) ∣ c p := hcop.dvd_of_dvd_mul_right hdvd_w
  set S := c p / (p : ℤ) ^ (p - 1) with hSdef
  have hc_eq : c p = (p : ℤ) ^ (p - 1) * S := (Int.mul_ediv_cancel' hdvd).symm
  have hSw : S * w0 = (-1 : ℤ) ^ (p - 1) * fF (Hfun p) (Vset (p - 1)) := by
    have heq2 : (p : ℤ) ^ (p - 1) * (S * w0) =
        (p : ℤ) ^ (p - 1) * ((-1 : ℤ) ^ (p - 1) * fF (Hfun p) (Vset (p - 1))) := by
      calc (p : ℤ) ^ (p - 1) * (S * w0) = ((p : ℤ) ^ (p - 1) * S) * w0 := by ring
        _ = c p * w0 := by rw [hc_eq]
        _ = (-1 : ℤ) ^ (p - 1) * (p : ℤ) ^ (p - 1) * fF (Hfun p) (Vset (p - 1)) := heq
        _ = (p : ℤ) ^ (p - 1) * ((-1 : ℤ) ^ (p - 1) * fF (Hfun p) (Vset (p - 1))) := by ring
    exact mul_left_cancel₀ (pow_ne_zero _ hPne) heq2
  have hfHcast := fF_Hfun_cast hp
  have hcast_eq : ((S : ℤ) : ZMod p) * ((w0 : ℤ) : ZMod p) = (-1 : ZMod p) ^ p := by
    have hc := congrArg (fun x : ℤ => ((x : ℤ) : ZMod p)) hSw
    push_cast at hc
    rw [hfHcast] at hc
    calc ((S : ℤ) : ZMod p) * ((w0 : ℤ) : ZMod p) = (-1 : ZMod p) ^ (p - 1) * (-1) := hc
      _ = (-1 : ZMod p) ^ p := by
          rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ p by omega)]
  rw [hwcast] at hcast_eq
  have hAA : ((-1 : ZMod p) ^ p) * ((-1 : ZMod p) ^ p) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨p, rfl⟩
  have hBB : ((-1 : ZMod p) ^ (p * (p + 1) / 2)) *
      ((-1 : ZMod p) ^ (p * (p + 1) / 2)) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨p * (p + 1) / 2, rfl⟩
  have hSB : ((S : ℤ) : ZMod p) * ((-1 : ZMod p) ^ (p * (p + 1) / 2)) = 1 := by
    have hc2 := congrArg (fun x : ZMod p => x * ((-1 : ZMod p) ^ p)) hcast_eq
    calc ((S : ℤ) : ZMod p) * ((-1 : ZMod p) ^ (p * (p + 1) / 2))
        = (((S : ℤ) : ZMod p) * (((-1 : ZMod p) ^ p) * ((-1) ^ (p * (p + 1) / 2)))) *
            ((-1 : ZMod p) ^ p) := by
          rw [show (((S : ℤ) : ZMod p) * (((-1 : ZMod p) ^ p) * ((-1) ^ (p * (p + 1) / 2)))) *
                ((-1 : ZMod p) ^ p) =
              (((S : ℤ) : ZMod p) * ((-1) ^ (p * (p + 1) / 2))) *
                (((-1 : ZMod p) ^ p) * ((-1 : ZMod p) ^ p)) by ring, hAA, mul_one]
      _ = ((-1 : ZMod p) ^ p) * ((-1 : ZMod p) ^ p) := hc2
      _ = 1 := hAA
  have hScast : ((S : ℤ) : ZMod p) = (-1 : ZMod p) ^ (p * (p + 1) / 2) := by
    have hc3 := congrArg (fun x : ZMod p => x * ((-1 : ZMod p) ^ (p * (p + 1) / 2))) hSB
    calc ((S : ℤ) : ZMod p)
        = (((S : ℤ) : ZMod p) * ((-1) ^ (p * (p + 1) / 2))) *
            ((-1 : ZMod p) ^ (p * (p + 1) / 2)) := by
          rw [show (((S : ℤ) : ZMod p) * ((-1) ^ (p * (p + 1) / 2))) *
                ((-1 : ZMod p) ^ (p * (p + 1) / 2)) =
              ((S : ℤ) : ZMod p) *
                (((-1 : ZMod p) ^ (p * (p + 1) / 2)) * ((-1) ^ (p * (p + 1) / 2))) by ring,
            hBB, mul_one]
      _ = 1 * ((-1 : ZMod p) ^ (p * (p + 1) / 2)) := hc3
      _ = (-1 : ZMod p) ^ (p * (p + 1) / 2) := one_mul _
  refine ⟨hdvd, ?_, ?_⟩
  · intro hdvdS
    have h0 : ((S : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvdS
    rw [hScast] at h0
    exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h0
  · apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    push_cast
    exact hScast

end ProofGen.ShahKiselev
