module

public import ProofGen.Erdos479.Phase31Dyadic
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Erdős Problem 479: Phase 32 — Top Dyadic Block (Moving Threshold X/4)

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Moving-threshold split at `ord_p ≍ X/4` (Phase 31 top-block attack):

- `smallMovingSumFour/Two`: defect sum over `ordFour p ≤ X/4`.
- `topMovingSumFour/Two`: defect sum over the complementary top block.
- Split identity (filter_add_filter_not at each X).
- `smallMovingSum*_sq_le`: Cauchy–Schwarz bound
  `‖small‖² ≤ (#{ord≤X/4}) · Σ_{ord≤X/4} pairs_p`.
- `SmallMovingBoundHyp*`: `(card · PairsSum_small) = o(Main²)` —
  **heuristically false** by a factor ≍X/log X (Phase 32 audits);
  formalized as the exact CS-route requirement, labeled.
- `TopBlockHyp*`: top-block defect is `o(Main)` — the remaining
  singleton-fibre regime (e_q>X), blocked per Phase 29 S1.
- `HTAD*_of_top_small`: TopBlockHyp + SmallMovingBoundHyp ⟹ HT-AD.

No input is proved; the top block is the e_q>X singleton regime where
q-side averaging does not exist (Phase 29/32 audits).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- Small-moving defect sum (base 4): ord ≤ X/4. -/
noncomputable def smallMovingSumFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ (admLeFour k X).filter (fun p => ordFour p ≤ X / 4),
    ((nuFour k p : ℝ) - mainTermFour k p)

/-- Top-moving defect sum (base 4): ord > X/4. -/
noncomputable def topMovingSumFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ (admLeFour k X).filter (fun p => ¬ ordFour p ≤ X / 4),
    ((nuFour k p : ℝ) - mainTermFour k p)

/-- Small-moving defect sum (base 2). -/
noncomputable def smallMovingSumTwo (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ (admLeTwo k X).filter (fun p => ordTwo p ≤ X / 4),
    ((nuTwo k p : ℝ) - mainTermTwo k p)

/-- Top-moving defect sum (base 2). -/
noncomputable def topMovingSumTwo (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ (admLeTwo k X).filter (fun p => ¬ ordTwo p ≤ X / 4),
    ((nuTwo k p : ℝ) - mainTermTwo k p)

/-- **Moving split identity (base 4).** -/
theorem small_add_topMovingFour (k : ℤ) (X : ℕ) :
    smallMovingSumFour k X + topMovingSumFour k X =
      nuSumFour k X - mainFour k X := by
  unfold smallMovingSumFour topMovingSumFour nuSumFour mainFour
  rw [← Finset.sum_sub_distrib, Finset.sum_filter_add_sum_filter_not]

/-- **Moving split identity (base 2).** -/
theorem small_add_topMovingTwo (k : ℤ) (X : ℕ) :
    smallMovingSumTwo k X + topMovingSumTwo k X =
      nuSumTwo k X - mainTwo k X := by
  unfold smallMovingSumTwo topMovingSumTwo nuSumTwo mainTwo
  rw [← Finset.sum_sub_distrib, Finset.sum_filter_add_sum_filter_not]

/-- Small-block pairs sum (base 4). -/
noncomputable def PairsSumSmallFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ (admLeFour k X).filter (fun p => ordFour p ≤ X / 4),
    (pairsCardFour k p : ℝ)

/-- Small-block pairs sum (base 2). -/
noncomputable def PairsSumSmallTwo (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ (admLeTwo k X).filter (fun p => ordTwo p ≤ X / 4),
    (pairsCardTwo k p : ℝ)

/-- **CS bound for small-moving sum (base 4).**
`‖small‖² ≤ (#{ord≤X/4}) · Σ_{ord≤X/4} pairs_p`. -/
theorem smallMovingSumFour_sq_le (k : ℤ) (X : ℕ) :
    ‖smallMovingSumFour k X‖ ^ 2 ≤
      (((admLeFour k X).filter (fun p => ordFour p ≤ X / 4)).card : ℝ) *
        PairsSumSmallFour k X := by
  unfold smallMovingSumFour PairsSumSmallFour
  have hCS := sq_sum_le_card_mul_sum_sq (s := (admLeFour k X).filter (fun p => ordFour p ≤ X / 4))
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

/-- **CS bound for small-moving sum (base 2).** -/
theorem smallMovingSumTwo_sq_le (k : ℤ) (X : ℕ) :
    ‖smallMovingSumTwo k X‖ ^ 2 ≤
      (((admLeTwo k X).filter (fun p => ordTwo p ≤ X / 4)).card : ℝ) *
        PairsSumSmallTwo k X := by
  unfold smallMovingSumTwo PairsSumSmallTwo
  have hCS := sq_sum_le_card_mul_sum_sq (s := (admLeTwo k X).filter (fun p => ordTwo p ≤ X / 4))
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

/-- **Small-moving CS-route hypothesis (base 4)** — heuristically false
(Phase 32 audits: overshoot ≍X/log X); formalized as exact requirement. -/
def SmallMovingBoundHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop
    (fun X => (((admLeFour k X).filter (fun p => ordFour p ≤ X / 4)).card : ℝ) *
      PairsSumSmallFour k X)
    (fun X => (mainFour k X) ^ 2)

/-- **Small-moving CS-route hypothesis (base 2).** -/
def SmallMovingBoundHypTwo (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop
    (fun X => (((admLeTwo k X).filter (fun p => ordTwo p ≤ X / 4)).card : ℝ) *
      PairsSumSmallTwo k X)
    (fun X => (mainTwo k X) ^ 2)

/-- SmallMovingBoundHyp ⟹ small-moving sum is o(Main) (base 4), via sqrt. -/
theorem smallMovingSumFour_isLittleO_of_bound {k : ℤ}
    (h : SmallMovingBoundHypFour k) :
    Asymptotics.IsLittleO Filter.atTop (smallMovingSumFour k) (mainFour k) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [h.bound (show (0 : ℝ) < c ^ 2 by positivity)] with X hX
  have hCS := smallMovingSumFour_sq_le k X
  have hle : ‖smallMovingSumFour k X‖ ≤ c * mainFour k X := by
    have hsqrt : ‖smallMovingSumFour k X‖ ≤
        Real.sqrt ((((admLeFour k X).filter (fun p => ordFour p ≤ X / 4)).card : ℝ) *
          PairsSumSmallFour k X) :=
      (Real.le_sqrt (norm_nonneg _) (by
        refine mul_nonneg (by positivity) ?_
        unfold PairsSumSmallFour
        exact Finset.sum_nonneg (fun p _ => by positivity))).mpr hCS
    refine le_trans hsqrt ?_
    rw [Real.sqrt_le_left (mul_nonneg hc.le mainFour_nonneg)]
    have hCP : ‖(((admLeFour k X).filter (fun p => ordFour p ≤ X / 4)).card : ℝ) *
        PairsSumSmallFour k X‖ =
        (((admLeFour k X).filter (fun p => ordFour p ≤ X / 4)).card : ℝ) *
          PairsSumSmallFour k X :=
      Real.norm_of_nonneg (mul_nonneg (by positivity) (by
        unfold PairsSumSmallFour
        exact Finset.sum_nonneg (fun p _ => by positivity)))
    rw [hCP] at hX
    refine le_trans hX ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact le_of_eq (by ring)
  simp only [Real.norm_eq_abs, abs_of_nonneg mainFour_nonneg] at hle ⊢
  exact hle

/-- SmallMovingBoundHyp ⟹ small-moving sum is o(Main) (base 2). -/
theorem smallMovingSumTwo_isLittleO_of_bound {k : ℤ}
    (h : SmallMovingBoundHypTwo k) :
    Asymptotics.IsLittleO Filter.atTop (smallMovingSumTwo k) (mainTwo k) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [h.bound (show (0 : ℝ) < c ^ 2 by positivity)] with X hX
  have hCS := smallMovingSumTwo_sq_le k X
  have hle : ‖smallMovingSumTwo k X‖ ≤ c * mainTwo k X := by
    have hsqrt : ‖smallMovingSumTwo k X‖ ≤
        Real.sqrt ((((admLeTwo k X).filter (fun p => ordTwo p ≤ X / 4)).card : ℝ) *
          PairsSumSmallTwo k X) :=
      (Real.le_sqrt (norm_nonneg _) (by
        refine mul_nonneg (by positivity) ?_
        unfold PairsSumSmallTwo
        exact Finset.sum_nonneg (fun p _ => by positivity))).mpr hCS
    refine le_trans hsqrt ?_
    rw [Real.sqrt_le_left (mul_nonneg hc.le mainTwo_nonneg)]
    have hCP : ‖(((admLeTwo k X).filter (fun p => ordTwo p ≤ X / 4)).card : ℝ) *
        PairsSumSmallTwo k X‖ =
        (((admLeTwo k X).filter (fun p => ordTwo p ≤ X / 4)).card : ℝ) *
          PairsSumSmallTwo k X :=
      Real.norm_of_nonneg (mul_nonneg (by positivity) (by
        unfold PairsSumSmallTwo
        exact Finset.sum_nonneg (fun p _ => by positivity)))
    rw [hCP] at hX
    refine le_trans hX ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact le_of_eq (by ring)
  simp only [Real.norm_eq_abs, abs_of_nonneg mainTwo_nonneg] at hle ⊢
  exact hle

/-- **Top-block hypothesis (base 4):** top-moving defect sum is o(Main). -/
def TopBlockHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (topMovingSumFour k) (mainFour k)

/-- **Top-block hypothesis (base 2).** -/
def TopBlockHypTwo (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (topMovingSumTwo k) (mainTwo k)

/-- **HT-AD from top-block + small-moving bound (base 4).** -/
theorem HTADFour_of_top_small {k : ℤ}
    (htop : TopBlockHypFour k) (hsmall : SmallMovingBoundHypFour k) :
    HTADFour k := by
  have hadd := (smallMovingSumFour_isLittleO_of_bound hsmall).add htop
  unfold HTADFour
  have hfun : (fun X => nuSumFour k X - mainFour k X) =
      (fun X => smallMovingSumFour k X + topMovingSumFour k X) := by
    funext X
    rw [small_add_topMovingFour]
  rw [hfun]
  exact hadd

/-- **HT-AD from top-block + small-moving bound (base 2).** -/
theorem HTADTwo_of_top_small {k : ℤ}
    (htop : TopBlockHypTwo k) (hsmall : SmallMovingBoundHypTwo k) :
    HTADTwo k := by
  have hadd := (smallMovingSumTwo_isLittleO_of_bound hsmall).add htop
  unfold HTADTwo
  have hfun : (fun X => nuSumTwo k X - mainTwo k X) =
      (fun X => smallMovingSumTwo k X + topMovingSumTwo k X) := by
    funext X
    rw [small_add_topMovingTwo]
  rw [hfun]
  exact hadd

/-- **Complete top-block chain (base 4, even k).** -/
theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_TopBlockHypFour
    {k : ℤ} (hk_even : Even k) (hk : k ≠ 0)
    (habc : AbcConjecture)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop)
    (htop : TopBlockHypFour k) (hsmall : SmallMovingBoundHypFour k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_HTADFour
    hk_even hk habc hS (HTADFour_of_top_small htop hsmall)

/-- **Complete top-block chain (base 2).** -/
theorem solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_TopBlockHypTwo
    {k : ℤ} (hk1 : k ≠ 1) {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p)
    (hS : Filter.Tendsto (sumInvPrimeTwo k) Filter.atTop Filter.atTop)
    (htop : TopBlockHypTwo k) (hsmall : SmallMovingBoundHypTwo k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_HTADTwo
    hk1 hω hS (HTADTwo_of_top_small htop hsmall)

end ProofGen.Erdos479
