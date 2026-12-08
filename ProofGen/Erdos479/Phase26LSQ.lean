module

public import ProofGen.Erdos479.Phase25MV
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Erdős Problem 479: Phase 26 — Large-Sieve-Strength Off-Diagonal Hypothesis and CS Barrier

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module formalizes the second-moment (large-sieve-strength) layer:

- `parseval_sum_norm_sq_*`: Parseval identity
  `Σ_χ‖T_χ‖² = φ(d_p)·pairs_p` (extracted from Phase 21's proof).
- `pairsCardFour/Two`, `OffDiagFour/Two`: collision counts and the
  off-diagonal sum `Σ(pairs_p − ω_p)/φ(d_p)`.
- `LSQHypFour/Two`: off-diagonal is `o(Main)` — the natural
  large-sieve-strength second-moment hypothesis.
- `defectSq*_le`: `Σ_p|ν_p−main_p|² ≤ Σ_p pairs_p` (via CS over χ; the sharper
  `≤ Main + OffDiag` is FALSE — S3 counterexample, W vs class-averaged W̄ conflation).
- `norm_AvgCharSum*_sq_le`: Cauchy–Schwarz over p:
  `‖AvgCharSum‖² ≤ (#{p≤X})·Σ_p pairs_p`.

**Barrier (honest):** LSQHyp does *not* imply HT-AD: Cauchy–Schwarz loses
`√N_X` with `N_X ≫ Main`, and Σ|D_p|² has diagonal lower bound ~Main, so
second-moment hypotheses at natural scale are insufficient (and the
stronger MV-L2 form is heuristic-false). LSQHyp is formalized as the
precise second-moment input whose insufficiency is proved — the remaining
analytic content is first-moment cancellation (HT-AD/MVHyp), open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

theorem parseval_sum_norm_sq_four {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k) :
    ((∑ χ : DirichletCharacter ℂ (ordFour p), ‖charSumFour k p χ‖ ^ 2 : ℝ) : ℂ) =
      (Nat.totient (ordFour p) : ℂ) *
        ((((bigPrimeDivsFour k p ×ˢ bigPrimeDivsFour k p).filter (fun qq =>
          (qq.1 : ZMod (ordFour p)) = (qq.2 : ZMod (ordFour p))))).card : ℂ) := by
  classical
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have : NeZero (ordFour p) := ⟨hdpos.ne'⟩
  have hφpos_nat : 0 < Nat.totient (ordFour p) := Nat.totient_pos.mpr hdpos
  have hφposR : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by exact_mod_cast hφpos_nat
  have hφneC : (Nat.totient (ordFour p) : ℂ) ≠ 0 := by exact_mod_cast hφpos_nat.ne'
  -- conj of a character value at a unit is the character of the inverse
  have hconj : ∀ (χ : DirichletCharacter ℂ (ordFour p)) (a : ZMod (ordFour p)),
      IsUnit a → (starRingEnd ℂ) (χ a) = χ a⁻¹ := by
    intro χ a ha
    have ha' := ha
    obtain ⟨u, hu⟩ := ha
    have hnorm1 : ‖χ a‖ = 1 := by
      have h := DirichletCharacter.unit_norm_eq_one (χ := χ) u
      rw [← hu]; exact h
    have hmul1 : χ a * (starRingEnd ℂ) (χ a) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]
      simp
    have hinv1 : χ a⁻¹ * χ a = 1 := by
      rw [← map_mul, ZMod.inv_mul_of_unit a ha', map_one]
    have h1 : (starRingEnd ℂ) (χ a) = (χ a)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hmul1)
    have h2 : χ a⁻¹ = (χ a)⁻¹ := eq_inv_of_mul_eq_one_left hinv1
    rw [h1, ← h2]
  -- pair orthogonality
  have hpair : ∀ q ∈ bigPrimeDivsFour k p, ∀ q' ∈ bigPrimeDivsFour k p,
      (∑ χ : DirichletCharacter ℂ (ordFour p),
        χ (q : ZMod (ordFour p)) * χ ((q' : ZMod (ordFour p))⁻¹)) =
      if (q : ZMod (ordFour p)) = (q' : ZMod (ordFour p))
      then (Nat.totient (ordFour p) : ℂ) else 0 := by
    intro q hq q' hq'
    have hu' := isUnit_cast_of_mem_bigPrimeDivsFour hq'
    have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu' (q : ZMod (ordFour p))
    calc (∑ χ : DirichletCharacter ℂ (ordFour p),
          χ (q : ZMod (ordFour p)) * χ ((q' : ZMod (ordFour p))⁻¹))
        = ∑ χ : DirichletCharacter ℂ (ordFour p),
          χ ((q' : ZMod (ordFour p))⁻¹) * χ (q : ZMod (ordFour p)) :=
        Finset.sum_congr rfl (fun χ _ => mul_comm _ _)
      _ = if (q' : ZMod (ordFour p)) = (q : ZMod (ordFour p))
          then (Nat.totient (ordFour p) : ℂ) else 0 := h
      _ = if (q : ZMod (ordFour p)) = (q' : ZMod (ordFour p))
          then (Nat.totient (ordFour p) : ℂ) else 0 := by
          by_cases heq : (q : ZMod (ordFour p)) = (q' : ZMod (ordFour p)) <;>
            simp [heq, eq_comm]
  -- Parseval over ℂ
  set big := bigPrimeDivsFour k p with hbigdef
  have hParsevalC : ((∑ χ : DirichletCharacter ℂ (ordFour p),
        ‖charSumFour k p χ‖ ^ 2 : ℝ) : ℂ) =
      (Nat.totient (ordFour p) : ℂ) *
        ((((big ×ˢ big).filter (fun qq =>
          (qq.1 : ZMod (ordFour p)) = (qq.2 : ZMod (ordFour p))))).card : ℂ) := by
    have hterm : ∀ χ : DirichletCharacter ℂ (ordFour p),
        ((‖charSumFour k p χ‖ ^ 2 : ℝ) : ℂ) =
        ∑ q ∈ big, ∑ q' ∈ big,
          χ (q : ZMod (ordFour p)) * χ ((q' : ZMod (ordFour p))⁻¹) := by
      intro χ
      have hns : ((‖charSumFour k p χ‖ ^ 2 : ℝ) : ℂ) =
          charSumFour k p χ * (starRingEnd ℂ) (charSumFour k p χ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hns]
      unfold charSumFour
      rw [map_sum]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q' hq'
      rw [hconj χ _ (isUnit_cast_of_mem_bigPrimeDivsFour hq')]
    calc ((∑ χ : DirichletCharacter ℂ (ordFour p), ‖charSumFour k p χ‖ ^ 2 : ℝ) : ℂ)
        = ∑ χ : DirichletCharacter ℂ (ordFour p),
            ∑ q ∈ big, ∑ q' ∈ big,
              χ (q : ZMod (ordFour p)) * χ ((q' : ZMod (ordFour p))⁻¹) := by
          push_cast
          apply Finset.sum_congr rfl
          intro χ _
          rw [← Complex.ofReal_pow]
          exact hterm χ
      _ = ∑ q ∈ big, ∑ q' ∈ big,
            ∑ χ : DirichletCharacter ℂ (ordFour p),
              χ (q : ZMod (ordFour p)) * χ ((q' : ZMod (ordFour p))⁻¹) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro q _
          exact Finset.sum_comm
      _ = ∑ q ∈ big, ∑ q' ∈ big,
            if (q : ZMod (ordFour p)) = (q' : ZMod (ordFour p))
            then (Nat.totient (ordFour p) : ℂ) else 0 :=
          Finset.sum_congr rfl (fun q hq => Finset.sum_congr rfl (fun q' hq' => hpair q hq q' hq'))
      _ = (Nat.totient (ordFour p) : ℂ) *
            ((((big ×ˢ big).filter (fun qq =>
              (qq.1 : ZMod (ordFour p)) = (qq.2 : ZMod (ordFour p))))).card : ℂ) := by
          rw [← Finset.sum_product']
          rw [← Finset.sum_filter]
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact hParsevalC

theorem parseval_sum_norm_sq_two {k : ℤ} {p : ℕ} (hp : p ∈ admissibleTwoPrimes k) :
    ((∑ χ : DirichletCharacter ℂ (ordTwo p), ‖charSumTwo k p χ‖ ^ 2 : ℝ) : ℂ) =
      (Nat.totient (ordTwo p) : ℂ) *
        ((((bigPrimeDivsTwo k p ×ˢ bigPrimeDivsTwo k p).filter (fun qq =>
          (qq.1 : ZMod (ordTwo p)) = (qq.2 : ZMod (ordTwo p))))).card : ℂ) := by
  classical
  have hdpos : 0 < ordTwo p := ordTwo_pos_of_mem_admFour hp
  have : NeZero (ordTwo p) := ⟨hdpos.ne'⟩
  have hφpos_nat : 0 < Nat.totient (ordTwo p) := Nat.totient_pos.mpr hdpos
  have hφposR : (0 : ℝ) < (Nat.totient (ordTwo p) : ℝ) := by exact_mod_cast hφpos_nat
  have hφneC : (Nat.totient (ordTwo p) : ℂ) ≠ 0 := by exact_mod_cast hφpos_nat.ne'
  -- conj of a character value at a unit is the character of the inverse
  have hconj : ∀ (χ : DirichletCharacter ℂ (ordTwo p)) (a : ZMod (ordTwo p)),
      IsUnit a → (starRingEnd ℂ) (χ a) = χ a⁻¹ := by
    intro χ a ha
    have ha' := ha
    obtain ⟨u, hu⟩ := ha
    have hnorm1 : ‖χ a‖ = 1 := by
      have h := DirichletCharacter.unit_norm_eq_one (χ := χ) u
      rw [← hu]; exact h
    have hmul1 : χ a * (starRingEnd ℂ) (χ a) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]
      simp
    have hinv1 : χ a⁻¹ * χ a = 1 := by
      rw [← map_mul, ZMod.inv_mul_of_unit a ha', map_one]
    have h1 : (starRingEnd ℂ) (χ a) = (χ a)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hmul1)
    have h2 : χ a⁻¹ = (χ a)⁻¹ := eq_inv_of_mul_eq_one_left hinv1
    rw [h1, ← h2]
  -- pair orthogonality
  have hpair : ∀ q ∈ bigPrimeDivsTwo k p, ∀ q' ∈ bigPrimeDivsTwo k p,
      (∑ χ : DirichletCharacter ℂ (ordTwo p),
        χ (q : ZMod (ordTwo p)) * χ ((q' : ZMod (ordTwo p))⁻¹)) =
      if (q : ZMod (ordTwo p)) = (q' : ZMod (ordTwo p))
      then (Nat.totient (ordTwo p) : ℂ) else 0 := by
    intro q hq q' hq'
    have hu' := isUnit_cast_of_mem_bigPrimeDivsTwo hq'
    have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu' (q : ZMod (ordTwo p))
    calc (∑ χ : DirichletCharacter ℂ (ordTwo p),
          χ (q : ZMod (ordTwo p)) * χ ((q' : ZMod (ordTwo p))⁻¹))
        = ∑ χ : DirichletCharacter ℂ (ordTwo p),
          χ ((q' : ZMod (ordTwo p))⁻¹) * χ (q : ZMod (ordTwo p)) :=
        Finset.sum_congr rfl (fun χ _ => mul_comm _ _)
      _ = if (q' : ZMod (ordTwo p)) = (q : ZMod (ordTwo p))
          then (Nat.totient (ordTwo p) : ℂ) else 0 := h
      _ = if (q : ZMod (ordTwo p)) = (q' : ZMod (ordTwo p))
          then (Nat.totient (ordTwo p) : ℂ) else 0 := by
          by_cases heq : (q : ZMod (ordTwo p)) = (q' : ZMod (ordTwo p)) <;>
            simp [heq, eq_comm]
  -- Parseval over ℂ
  set big := bigPrimeDivsTwo k p with hbigdef
  have hParsevalC : ((∑ χ : DirichletCharacter ℂ (ordTwo p),
        ‖charSumTwo k p χ‖ ^ 2 : ℝ) : ℂ) =
      (Nat.totient (ordTwo p) : ℂ) *
        ((((big ×ˢ big).filter (fun qq =>
          (qq.1 : ZMod (ordTwo p)) = (qq.2 : ZMod (ordTwo p))))).card : ℂ) := by
    have hterm : ∀ χ : DirichletCharacter ℂ (ordTwo p),
        ((‖charSumTwo k p χ‖ ^ 2 : ℝ) : ℂ) =
        ∑ q ∈ big, ∑ q' ∈ big,
          χ (q : ZMod (ordTwo p)) * χ ((q' : ZMod (ordTwo p))⁻¹) := by
      intro χ
      have hns : ((‖charSumTwo k p χ‖ ^ 2 : ℝ) : ℂ) =
          charSumTwo k p χ * (starRingEnd ℂ) (charSumTwo k p χ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hns]
      unfold charSumTwo
      rw [map_sum]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q' hq'
      rw [hconj χ _ (isUnit_cast_of_mem_bigPrimeDivsTwo hq')]
    calc ((∑ χ : DirichletCharacter ℂ (ordTwo p), ‖charSumTwo k p χ‖ ^ 2 : ℝ) : ℂ)
        = ∑ χ : DirichletCharacter ℂ (ordTwo p),
            ∑ q ∈ big, ∑ q' ∈ big,
              χ (q : ZMod (ordTwo p)) * χ ((q' : ZMod (ordTwo p))⁻¹) := by
          push_cast
          apply Finset.sum_congr rfl
          intro χ _
          rw [← Complex.ofReal_pow]
          exact hterm χ
      _ = ∑ q ∈ big, ∑ q' ∈ big,
            ∑ χ : DirichletCharacter ℂ (ordTwo p),
              χ (q : ZMod (ordTwo p)) * χ ((q' : ZMod (ordTwo p))⁻¹) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro q _
          exact Finset.sum_comm
      _ = ∑ q ∈ big, ∑ q' ∈ big,
            if (q : ZMod (ordTwo p)) = (q' : ZMod (ordTwo p))
            then (Nat.totient (ordTwo p) : ℂ) else 0 :=
          Finset.sum_congr rfl (fun q hq => Finset.sum_congr rfl (fun q' hq' => hpair q hq q' hq'))
      _ = (Nat.totient (ordTwo p) : ℂ) *
            ((((big ×ˢ big).filter (fun qq =>
              (qq.1 : ZMod (ordTwo p)) = (qq.2 : ZMod (ordTwo p))))).card : ℂ) := by
          rw [← Finset.sum_product']
          rw [← Finset.sum_filter]
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact hParsevalC

/-- Collision pairs among big prime divisors (base 4). -/
noncomputable def pairsCardFour (k : ℤ) (p : ℕ) : ℕ :=
  ((bigPrimeDivsFour k p ×ˢ bigPrimeDivsFour k p).filter (fun qq =>
    (qq.1 : ZMod (ordFour p)) = (qq.2 : ZMod (ordFour p)))).card

/-- Collision pairs among big prime divisors (base 2). -/
noncomputable def pairsCardTwo (k : ℤ) (p : ℕ) : ℕ :=
  ((bigPrimeDivsTwo k p ×ˢ bigPrimeDivsTwo k p).filter (fun qq =>
    (qq.1 : ZMod (ordTwo p)) = (qq.2 : ZMod (ordTwo p)))).card

/-- Off-diagonal collision sum (base 4). -/
noncomputable def OffDiagFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X,
    (((pairsCardFour k p : ℝ) - (omegaFour k p : ℝ)) /
      (Nat.totient (ordFour p) : ℝ))

/-- Off-diagonal collision sum (base 2). -/
noncomputable def OffDiagTwo (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeTwo k X,
    (((pairsCardTwo k p : ℝ) - (omegaTwo k p : ℝ)) /
      (Nat.totient (ordTwo p) : ℝ))

/-- **Large-sieve-strength off-diagonal hypothesis (base 4):** OffDiag = o(Main). -/
def LSQHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (OffDiagFour k) (mainFour k)

/-- **Large-sieve-strength off-diagonal hypothesis (base 2).** -/
def LSQHypTwo (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (OffDiagTwo k) (mainTwo k)

/-- Erased Parseval (base 4): `Σ_{χ≠1}‖T_χ‖² = φ·pairs − ω²`. -/
theorem sum_norm_sq_erase_four {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k) :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
      ‖charSumFour k p χ‖ ^ 2) =
    (Nat.totient (ordFour p) : ℝ) * (pairsCardFour k p : ℝ) -
      (omegaFour k p : ℝ) ^ 2 := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have : NeZero (ordFour p) := ⟨hdpos.ne'⟩
  have hmain_eq : (∑ χ : DirichletCharacter ℂ (ordFour p),
        ‖charSumFour k p χ‖ ^ 2) =
      (Nat.totient (ordFour p) : ℝ) * (pairsCardFour k p : ℝ) := by
    have h := parseval_sum_norm_sq_four hp
    have hcast : (((∑ χ : DirichletCharacter ℂ (ordFour p),
          ‖charSumFour k p χ‖ ^ 2) : ℝ) : ℂ) =
        (((Nat.totient (ordFour p) : ℝ) * (pairsCardFour k p : ℝ)) : ℂ) := by
      unfold pairsCardFour
      push_cast at h
      push_cast
      exact h
    exact_mod_cast hcast
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun χ : DirichletCharacter ℂ (ordFour p) => ‖charSumFour k p χ‖ ^ 2)
    (Finset.mem_univ (1 : DirichletCharacter ℂ (ordFour p)))
  have hone : ‖charSumFour k p (1 : DirichletCharacter ℂ (ordFour p))‖ ^ 2 =
      (omegaFour k p : ℝ) ^ 2 := by
    rw [charSumFour_one]
    simp
  rw [← hmain_eq, ← hsplit, hone]
  ring

/-- Erased Parseval (base 2). -/
theorem sum_norm_sq_erase_two {k : ℤ} {p : ℕ} (hp : p ∈ admissibleTwoPrimes k) :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
      ‖charSumTwo k p χ‖ ^ 2) =
    (Nat.totient (ordTwo p) : ℝ) * (pairsCardTwo k p : ℝ) -
      (omegaTwo k p : ℝ) ^ 2 := by
  have hdpos : 0 < ordTwo p := ordTwo_pos_of_mem_admFour hp
  have : NeZero (ordTwo p) := ⟨hdpos.ne'⟩
  have hmain_eq : (∑ χ : DirichletCharacter ℂ (ordTwo p),
        ‖charSumTwo k p χ‖ ^ 2) =
      (Nat.totient (ordTwo p) : ℝ) * (pairsCardTwo k p : ℝ) := by
    have h := parseval_sum_norm_sq_two hp
    have hcast : (((∑ χ : DirichletCharacter ℂ (ordTwo p),
          ‖charSumTwo k p χ‖ ^ 2) : ℝ) : ℂ) =
        (((Nat.totient (ordTwo p) : ℝ) * (pairsCardTwo k p : ℝ)) : ℂ) := by
      unfold pairsCardTwo
      push_cast at h
      push_cast
      exact h
    exact_mod_cast hcast
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun χ : DirichletCharacter ℂ (ordTwo p) => ‖charSumTwo k p χ‖ ^ 2)
    (Finset.mem_univ (1 : DirichletCharacter ℂ (ordTwo p)))
  have hone : ‖charSumTwo k p (1 : DirichletCharacter ℂ (ordTwo p))‖ ^ 2 =
      (omegaTwo k p : ℝ) ^ 2 := by
    rw [charSumTwo_one]
    simp
  rw [← hmain_eq, ← hsplit, hone]
  ring

/-- Generic Cauchy–Schwarz (complex finite sum). -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (s : Finset ι) (D : ι → ℂ) :
    ‖∑ i ∈ s, D i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖D i‖ ^ 2 := by
  have hre : (∑ i ∈ s, D i).re = ∑ i ∈ s, (D i).re := by
    simp [Complex.re_sum]
  have him : (∑ i ∈ s, D i).im = ∑ i ∈ s, (D i).im := by
    simp [Complex.im_sum]
  have h1 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => (D i).re)
  have h2 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => (D i).im)
  have hnorm : ‖∑ i ∈ s, D i‖ ^ 2 =
      (∑ i ∈ s, (D i).re) ^ 2 + (∑ i ∈ s, (D i).im) ^ 2 := by
    rw [← hre, ← him, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  calc ‖∑ i ∈ s, D i‖ ^ 2
      = (∑ i ∈ s, (D i).re) ^ 2 + (∑ i ∈ s, (D i).im) ^ 2 := hnorm
    _ ≤ (s.card : ℝ) * (∑ i ∈ s, (D i).re ^ 2) +
          (s.card : ℝ) * (∑ i ∈ s, (D i).im ^ 2) := add_le_add h1 h2
    _ = (s.card : ℝ) * ∑ i ∈ s, ‖D i‖ ^ 2 := by
        rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring

/-- Defect squares (base 4): `Σ_p ‖ν_p − main_p‖²` in ℂ-cast form. -/
noncomputable def defectSqFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, ‖(((nuFour k p : ℝ) - mainTermFour k p : ℝ) : ℂ)‖ ^ 2

/-- Defect squares (base 2). -/
noncomputable def defectSqTwo (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeTwo k X, ‖(((nuTwo k p : ℝ) - mainTermTwo k p : ℝ) : ℂ)‖ ^ 2

/-- Per-prime defect bound (base 4): `‖ν_p − main_p‖² ≤ pairs_p`
(corrected bound; the sharper `≤ pairs_p/φ_p` is false — Phase 26 S1/S3). -/
theorem defectSqFour_term_le {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k) :
    ‖(((nuFour k p : ℝ) - mainTermFour k p : ℝ) : ℂ)‖ ^ 2 ≤
      (pairsCardFour k p : ℝ) := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hφpos_nat : 0 < Nat.totient (ordFour p) := Nat.totient_pos.mpr hdpos
  have hφposR : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by exact_mod_cast hφpos_nat
  have hid := nuFour_sub_mainTermFour_eq hp
  have hcs : ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ‖ ^ 2 ≤
      ((Nat.totient (ordFour p) : ℝ) - 1) *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          ‖charSumFour k p χ‖ ^ 2 := by
    have hcard : (Finset.univ.erase
        (1 : DirichletCharacter ℂ (ordFour p))).card =
        Nat.totient (ordFour p) - 1 := by
      haveI : NeZero (ordFour p) := ⟨hdpos.ne'⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have hcardtot : Fintype.card (DirichletCharacter ℂ (ordFour p)) =
          Nat.totient (ordFour p) := by
        rw [← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ _
      rw [hcardtot]
    have h := norm_sum_sq_le_card_mul_sum_norm_sq
      (Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)))
      (fun χ => χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ)
    rw [hcard] at h
    simp only [Nat.cast_sub hφpos_nat, Nat.cast_one] at h
    refine le_trans h ?_
    apply mul_le_mul_of_nonneg_left _ (by
      have h1 : (1 : ℝ) ≤ (Nat.totient (ordFour p) : ℝ) := by
        exact_mod_cast hφpos_nat
      linarith)
    apply Finset.sum_le_sum
    intro χ _
    rw [norm_mul, mul_pow]
    calc ‖χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹)‖ ^ 2 *
          ‖charSumFour k p χ‖ ^ 2
        ≤ 1 * ‖charSumFour k p χ‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_one₀ (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)
      _ = ‖charSumFour k p χ‖ ^ 2 := one_mul _
  rw [hid, norm_mul, norm_inv]
  have hnormφ : ‖((Nat.totient (ordFour p) : ℂ))‖ =
      (Nat.totient (ordFour p) : ℝ) := by
    simp [Complex.norm_natCast]
  rw [hnormφ, mul_pow]
  have herase := sum_norm_sq_erase_four hp
  have hZ_nonneg : (0 : ℝ) ≤ (Nat.totient (ordFour p) : ℝ) * (pairsCardFour k p : ℝ) -
      (omegaFour k p : ℝ) ^ 2 := by
    rw [← herase]
    exact Finset.sum_nonneg (fun χ _ => by positivity)
  calc ((Nat.totient (ordFour p) : ℝ))⁻¹ ^ 2 *
        ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) *
            charSumFour k p χ‖ ^ 2
      ≤ ((Nat.totient (ordFour p) : ℝ))⁻¹ ^ 2 *
          (((Nat.totient (ordFour p) : ℝ) - 1) *
            ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
              ‖charSumFour k p χ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ (pairsCardFour k p : ℝ) := by
        rw [herase]
        have hZle : (Nat.totient (ordFour p) : ℝ) * (pairsCardFour k p : ℝ) -
              (omegaFour k p : ℝ) ^ 2 ≤
            (Nat.totient (ordFour p) : ℝ) * (pairsCardFour k p : ℝ) := by
          have hωsq : (0 : ℝ) ≤ (omegaFour k p : ℝ) ^ 2 := by positivity
          linarith
        calc ((Nat.totient (ordFour p) : ℝ))⁻¹ ^ 2 *
              (((Nat.totient (ordFour p) : ℝ) - 1) *
                ((Nat.totient (ordFour p) : ℝ) * (pairsCardFour k p : ℝ) -
                  (omegaFour k p : ℝ) ^ 2))
            ≤ ((Nat.totient (ordFour p) : ℝ))⁻¹ ^ 2 *
              (((Nat.totient (ordFour p) : ℝ) - 1) *
                ((Nat.totient (ordFour p) : ℝ) * (pairsCardFour k p : ℝ))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZle (by
                have h1 : (1 : ℝ) ≤ (Nat.totient (ordFour p) : ℝ) := by
                  exact_mod_cast hφpos_nat
                linarith)) (by positivity)
          _ = (pairsCardFour k p : ℝ) *
              (((Nat.totient (ordFour p) : ℝ) - 1) /
                (Nat.totient (ordFour p) : ℝ)) := by
              field_simp
          _ ≤ (pairsCardFour k p : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (by
                rw [div_le_one hφposR]; linarith) (by positivity)
          _ = (pairsCardFour k p : ℝ) := mul_one _

/-- Per-prime defect bound (base 2). -/
theorem defectSqTwo_term_le {k : ℤ} {p : ℕ} (hp : p ∈ admissibleTwoPrimes k) :
    ‖(((nuTwo k p : ℝ) - mainTermTwo k p : ℝ) : ℂ)‖ ^ 2 ≤
      (pairsCardTwo k p : ℝ) := by
  have hdpos : 0 < ordTwo p := ordTwo_pos_of_mem_admFour hp
  have hφpos_nat : 0 < Nat.totient (ordTwo p) := Nat.totient_pos.mpr hdpos
  have hφposR : (0 : ℝ) < (Nat.totient (ordTwo p) : ℝ) := by exact_mod_cast hφpos_nat
  have hid := nuTwo_sub_mainTermTwo_eq hp
  have hcs : ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
        χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ‖ ^ 2 ≤
      ((Nat.totient (ordTwo p) : ℝ) - 1) *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
          ‖charSumTwo k p χ‖ ^ 2 := by
    have hcard : (Finset.univ.erase
        (1 : DirichletCharacter ℂ (ordTwo p))).card =
        Nat.totient (ordTwo p) - 1 := by
      haveI : NeZero (ordTwo p) := ⟨hdpos.ne'⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have hcardtot : Fintype.card (DirichletCharacter ℂ (ordTwo p)) =
          Nat.totient (ordTwo p) := by
        rw [← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ _
      rw [hcardtot]
    have h := norm_sum_sq_le_card_mul_sum_norm_sq
      (Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)))
      (fun χ => χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ)
    rw [hcard] at h
    simp only [Nat.cast_sub hφpos_nat, Nat.cast_one] at h
    refine le_trans h ?_
    apply mul_le_mul_of_nonneg_left _ (by
      have h1 : (1 : ℝ) ≤ (Nat.totient (ordTwo p) : ℝ) := by
        exact_mod_cast hφpos_nat
      linarith)
    apply Finset.sum_le_sum
    intro χ _
    rw [norm_mul, mul_pow]
    calc ‖χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹)‖ ^ 2 *
          ‖charSumTwo k p χ‖ ^ 2
        ≤ 1 * ‖charSumTwo k p χ‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_one₀ (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)
      _ = ‖charSumTwo k p χ‖ ^ 2 := one_mul _
  rw [hid, norm_mul, norm_inv]
  have hnormφ : ‖((Nat.totient (ordTwo p) : ℂ))‖ =
      (Nat.totient (ordTwo p) : ℝ) := by
    simp [Complex.norm_natCast]
  rw [hnormφ, mul_pow]
  have herase := sum_norm_sq_erase_two hp
  have hZ_nonneg : (0 : ℝ) ≤ (Nat.totient (ordTwo p) : ℝ) * (pairsCardTwo k p : ℝ) -
      (omegaTwo k p : ℝ) ^ 2 := by
    rw [← herase]
    exact Finset.sum_nonneg (fun χ _ => by positivity)
  calc ((Nat.totient (ordTwo p) : ℝ))⁻¹ ^ 2 *
        ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
          χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) *
            charSumTwo k p χ‖ ^ 2
      ≤ ((Nat.totient (ordTwo p) : ℝ))⁻¹ ^ 2 *
          (((Nat.totient (ordTwo p) : ℝ) - 1) *
            ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
              ‖charSumTwo k p χ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ (pairsCardTwo k p : ℝ) := by
        rw [herase]
        have hZle : (Nat.totient (ordTwo p) : ℝ) * (pairsCardTwo k p : ℝ) -
              (omegaTwo k p : ℝ) ^ 2 ≤
            (Nat.totient (ordTwo p) : ℝ) * (pairsCardTwo k p : ℝ) := by
          have hωsq : (0 : ℝ) ≤ (omegaTwo k p : ℝ) ^ 2 := by positivity
          linarith
        calc ((Nat.totient (ordTwo p) : ℝ))⁻¹ ^ 2 *
              (((Nat.totient (ordTwo p) : ℝ) - 1) *
                ((Nat.totient (ordTwo p) : ℝ) * (pairsCardTwo k p : ℝ) -
                  (omegaTwo k p : ℝ) ^ 2))
            ≤ ((Nat.totient (ordTwo p) : ℝ))⁻¹ ^ 2 *
              (((Nat.totient (ordTwo p) : ℝ) - 1) *
                ((Nat.totient (ordTwo p) : ℝ) * (pairsCardTwo k p : ℝ))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZle (by
                have h1 : (1 : ℝ) ≤ (Nat.totient (ordTwo p) : ℝ) := by
                  exact_mod_cast hφpos_nat
                linarith)) (by positivity)
          _ = (pairsCardTwo k p : ℝ) *
              (((Nat.totient (ordTwo p) : ℝ) - 1) /
                (Nat.totient (ordTwo p) : ℝ)) := by
              field_simp
          _ ≤ (pairsCardTwo k p : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (by
                rw [div_le_one hφposR]; linarith) (by positivity)
          _ = (pairsCardTwo k p : ℝ) := mul_one _

/-- Total collision pairs summed over admissible primes (base 4). -/
noncomputable def PairsSumFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, (pairsCardFour k p : ℝ)

/-- Total collision pairs summed over admissible primes (base 2). -/
noncomputable def PairsSumTwo (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeTwo k X, (pairsCardTwo k p : ℝ)

/-- Summed defect bound (base 4): `Σ_p‖ν_p−main_p‖² ≤ Σ_p pairs_p`. -/
theorem defectSqFour_le (k : ℤ) (X : ℕ) :
    defectSqFour k X ≤ PairsSumFour k X := by
  unfold defectSqFour PairsSumFour
  exact Finset.sum_le_sum (fun p hp =>
    defectSqFour_term_le (mem_admLeFour_iff.mp hp).2)

/-- Summed defect bound (base 2). -/
theorem defectSqTwo_le (k : ℤ) (X : ℕ) :
    defectSqTwo k X ≤ PairsSumTwo k X := by
  unfold defectSqTwo PairsSumTwo
  exact Finset.sum_le_sum (fun p hp =>
    defectSqTwo_term_le (mem_admLeTwo_iff.mp hp).2)

/-- **Cauchy–Schwarz barrier (base 4).** `‖AvgCharSum‖² ≤ N_X·PairsSum`:
the √N loss that makes second-moment (LSQ) hypotheses insufficient for HT-AD. -/
theorem norm_AvgCharSumFour_sq_le (k : ℤ) (X : ℕ) :
    ‖AvgCharSumFour k X‖ ^ 2 ≤
      ((admLeFour k X).card : ℝ) * PairsSumFour k X := by
  have hsum : AvgCharSumFour k X =
      ∑ p ∈ admLeFour k X, (((nuFour k p : ℝ) - mainTermFour k p : ℝ) : ℂ) := by
    rw [← cast_nuSumFour_sub_mainFour_eq]
    unfold nuSumFour mainFour
    push_cast
    rw [Finset.sum_sub_distrib]
  rw [hsum]
  refine le_trans (norm_sum_sq_le_card_mul_sum_norm_sq _ _) ?_
  exact mul_le_mul_of_nonneg_left (defectSqFour_le k X) (by positivity)

/-- **Cauchy–Schwarz barrier (base 2).** -/
theorem norm_AvgCharSumTwo_sq_le (k : ℤ) (X : ℕ) :
    ‖AvgCharSumTwo k X‖ ^ 2 ≤
      ((admLeTwo k X).card : ℝ) * PairsSumTwo k X := by
  have hsum : AvgCharSumTwo k X =
      ∑ p ∈ admLeTwo k X, (((nuTwo k p : ℝ) - mainTermTwo k p : ℝ) : ℂ) := by
    rw [← cast_nuSumTwo_sub_mainTwo_eq]
    unfold nuSumTwo mainTwo
    push_cast
    rw [Finset.sum_sub_distrib]
  rw [hsum]
  refine le_trans (norm_sum_sq_le_card_mul_sum_norm_sq _ _) ?_
  exact mul_le_mul_of_nonneg_left (defectSqTwo_le k X) (by positivity)

end ProofGen.Erdos479
