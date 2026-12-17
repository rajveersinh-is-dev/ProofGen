module

public import ProofGen.Erdos479.Phase34TopChar

/-!
# Erdős Problem 479: Phase 35 — t_p=1 Top Regime and UTCHyp1

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Top dyadic block in the `t_p = 1` regime (`ordFour p = (p−1)/2`):

- `filter_top_eq_t1Four`: the top filter `{¬ord ≤ X/4}` equals the
  t_p=1 filter `{2·ord = p−1 ∧ X < 4·ord}` on admLe primes (proved from
  `ordFour_eq_half_of_gt` + size; nat-division edges by omega).
- `TopT1CharSumFour`: character sum over the t_p=1 filter.
- `TopCharSumFour_eq_TopT1`: identity with Phase 34's TopCharSumFour.
- `UTCHyp1Four`: UTCHyp in t_p=1 form; `UTCHypFour_of_UTCHyp1`.
- `norm_topMovingSumFour_sq_le`: CS bound over top filter
  `‖top‖² ≤ #{top} · Σ_{top} pairs_p` (quantifies the √N loss in the
  top regime; Phase 32 S1: overshoot ≍X/(log X)^{3/2}).
- Complete UTCHyp1 chains both tracks (base-2 filter via `X < 4·ordTwo`).

UTCHyp1 remains **open** (Phase 34 S1: uniform Chebotarev blocked at
every θ; Phase 35 S1: t_p=1 regime has injective moduli, no averaging).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **Filter characterization (base 4):** top filter = t_p=1 filter. -/
theorem filter_top_eq_t1Four (k : ℤ) (X : ℕ) :
    (admLeFour k X).filter (fun p => ¬ ordFour p ≤ X / 4) =
      (admLeFour k X).filter (fun p => 2 * ordFour p = p - 1 ∧ X < 4 * ordFour p) := by
  apply Finset.filter_congr
  intro p hp
  have hpAdm := (mem_admLeFour_iff.mp hp).2
  have hpX : p ≤ X := (mem_admLeFour_iff.mp hp).1
  constructor
  · intro h
    have hgt : X / 4 < ordFour p := by omega
    exact ⟨ordFour_eq_half_of_gt hpAdm hpX hgt, by omega⟩
  · intro h
    omega

/-- Top character sum over the t_p=1 filter (base 4). -/
noncomputable def TopT1CharSumFour (k : ℤ) (X : ℕ) : ℂ :=
  ∑ p ∈ (admLeFour k X).filter (fun p => 2 * ordFour p = p - 1 ∧ X < 4 * ordFour p),
    (Nat.totient (ordFour p) : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ

/-- Top character sum over the top filter (base 2, via `X < 4·ordTwo`). -/
noncomputable def TopT1CharSumTwo (k : ℤ) (X : ℕ) : ℂ :=
  ∑ p ∈ (admLeTwo k X).filter (fun p => X < 4 * ordTwo p),
    (Nat.totient (ordTwo p) : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
        χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ

/-- **TopCharSum = TopT1CharSum (base 4)** by filter equality. -/
theorem TopCharSumFour_eq_TopT1 (k : ℤ) (X : ℕ) :
    TopCharSumFour k X = TopT1CharSumFour k X := by
  unfold TopCharSumFour TopT1CharSumFour
  rw [filter_top_eq_t1Four]

/-- **TopCharSum = TopT1CharSum (base 2)** by filter congruence (ω per element). -/
theorem TopCharSumTwo_eq_TopT1 (k : ℤ) (X : ℕ) :
    TopCharSumTwo k X = TopT1CharSumTwo k X := by
  unfold TopCharSumTwo TopT1CharSumTwo
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, by omega⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, by omega⟩

/-- **UTCHyp1 (base 4):** t_p=1-filtered top character sum is o(Main). -/
def UTCHyp1Four (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (TopT1CharSumFour k)
    (fun X => ((mainFour k X : ℝ) : ℂ))

/-- **UTCHyp1 (base 2).** -/
def UTCHyp1Two (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (TopT1CharSumTwo k)
    (fun X => ((mainTwo k X : ℝ) : ℂ))

/-- UTCHyp1 ⟹ UTCHyp (base 4) by filter identity. -/
theorem UTCHypFour_of_UTCHyp1Four {k : ℤ} (h : UTCHyp1Four k) :
    UTCHypFour k := by
  have hfun : TopCharSumFour k = TopT1CharSumFour k :=
    funext (TopCharSumFour_eq_TopT1 k)
  unfold UTCHypFour UTCHyp1Four at *
  rwa [hfun]

/-- UTCHyp1 ⟹ UTCHyp (base 2). -/
theorem UTCHypTwo_of_UTCHyp1Two {k : ℤ} (h : UTCHyp1Two k) :
    UTCHypTwo k := by
  have hfun : TopCharSumTwo k = TopT1CharSumTwo k :=
    funext (TopCharSumTwo_eq_TopT1 k)
  unfold UTCHypTwo UTCHyp1Two at *
  rwa [hfun]

/-- **CS bound over top filter (base 4):**
`‖topMoving‖² ≤ #{top} · Σ_{top} pairs_p`. -/
theorem norm_topMovingSumFour_sq_le (k : ℤ) (X : ℕ) :
    ‖topMovingSumFour k X‖ ^ 2 ≤
      (((admLeFour k X).filter (fun p => ¬ ordFour p ≤ X / 4)).card : ℝ) *
        ∑ p ∈ (admLeFour k X).filter (fun p => ¬ ordFour p ≤ X / 4),
          (pairsCardFour k p : ℝ) := by
  unfold topMovingSumFour
  have hCS := sq_sum_le_card_mul_sum_sq
    (s := (admLeFour k X).filter (fun p => ¬ ordFour p ≤ X / 4))
    (f := fun p => ((nuFour k p : ℝ) - mainTermFour k p))
  rw [Real.norm_eq_abs, sq_abs]
  refine le_trans hCS ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro p hp
  have hpAdm := (mem_admLeFour_iff.mp (Finset.mem_filter.mp hp).1).2
  have h := defectSqFour_term_le hpAdm
  rw [Complex.norm_real] at h
  calc ((nuFour k p : ℝ) - mainTermFour k p) ^ 2
      = |(nuFour k p : ℝ) - mainTermFour k p| ^ 2 := by rw [sq_abs]
    _ ≤ (pairsCardFour k p : ℝ) := h

/-- **CS bound over top filter (base 2).** -/
theorem norm_topMovingSumTwo_sq_le (k : ℤ) (X : ℕ) :
    ‖topMovingSumTwo k X‖ ^ 2 ≤
      (((admLeTwo k X).filter (fun p => ¬ ordTwo p ≤ X / 4)).card : ℝ) *
        ∑ p ∈ (admLeTwo k X).filter (fun p => ¬ ordTwo p ≤ X / 4),
          (pairsCardTwo k p : ℝ) := by
  unfold topMovingSumTwo
  have hCS := sq_sum_le_card_mul_sum_sq
    (s := (admLeTwo k X).filter (fun p => ¬ ordTwo p ≤ X / 4))
    (f := fun p => ((nuTwo k p : ℝ) - mainTermTwo k p))
  rw [Real.norm_eq_abs, sq_abs]
  refine le_trans hCS ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro p hp
  have hpAdm := (mem_admLeTwo_iff.mp (Finset.mem_filter.mp hp).1).2
  have h := defectSqTwo_term_le hpAdm
  rw [Complex.norm_real] at h
  calc ((nuTwo k p : ℝ) - mainTermTwo k p) ^ 2
      = |(nuTwo k p : ℝ) - mainTermTwo k p| ^ 2 := by rw [sq_abs]
    _ ≤ (pairsCardTwo k p : ℝ) := h

/-- **Complete UTCHyp1 chain (base 4, even k).** -/
theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_UTCHyp1Four
    {k : ℤ} (hk_even : Even k) (hk : k ≠ 0)
    (habc : AbcConjecture)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop)
    (hu : UTCHyp1Four k) (hsmall : SmallMovingBoundHypFour k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_UTCHypFour
    hk_even hk habc hS (UTCHypFour_of_UTCHyp1Four hu) hsmall

/-- **Complete UTCHyp1 chain (base 2).** -/
theorem solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_UTCHyp1Two
    {k : ℤ} (hk1 : k ≠ 1) {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p)
    (hS : Filter.Tendsto (sumInvPrimeTwo k) Filter.atTop Filter.atTop)
    (hu : UTCHyp1Two k) (hsmall : SmallMovingBoundHypTwo k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_UTCHypTwo
    hk1 hω hS (UTCHypTwo_of_UTCHyp1Two hu) hsmall

/-- **UTCHyp1 ⟺ UTCHyp (base 4)** — filter equality calibration. -/
theorem UTCHyp1Four_iff_UTCHypFour {k : ℤ} :
    UTCHyp1Four k ↔ UTCHypFour k := by
  have hfun : TopT1CharSumFour k = TopCharSumFour k :=
    funext fun X => (TopCharSumFour_eq_TopT1 k X).symm
  unfold UTCHyp1Four UTCHypFour
  rw [hfun]

/-- **UTCHyp1 ⟺ UTCHyp (base 2).** -/
theorem UTCHyp1Two_iff_UTCHypTwo {k : ℤ} :
    UTCHyp1Two k ↔ UTCHypTwo k := by
  have hfun : TopT1CharSumTwo k = TopCharSumTwo k :=
    funext fun X => (TopCharSumTwo_eq_TopT1 k X).symm
  unfold UTCHyp1Two UTCHypTwo
  rw [hfun]

end ProofGen.Erdos479
