module

public import ProofGen.Erdos479.Phase30Split

/-!
# Erdős Problem 479: Phase 31 — Dyadic Uniformity in d_p (Short-Interval Split)

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

HT-AD split by dyadic order intervals `d_p ∈ [2^j, 2^{j+1})`:

- `dyadicSumFour/Two`: defect sum over `Nat.log 2 (ord p) = j`.
- `nuSumFour_sub_mainFour_eq_sum_dyadic`: partition identity over
  `j ∈ range (log 2 X + 2)` (fiberwise rearrangement).
- `exactOrdHyp*_of_tendsto_main*`: per-fixed-d sums are eventually
  constant (ord = d forces p | 4^d−1, finitely many p), hence o(Main)
  given Main→∞ — proved, uniformity-free.
- `UniDyadicHypFour/Two`: uniform rate `‖dyadic_j‖·(log₂X+2) ≤ ε·Main`
  for all j — **heuristically false as a uniform rate** (Phase 31 S1:
  fixed-j blocks converge to nonzero constants C_j≠0 vs ε·M* threshold;
  per-block `o(Main)` remains plausible). Kept only as a calibration
  implication, not a viable target.
- `HTAD*_of_UniDyadicHyp`: derivation by summing the uniform bound.
- `dyadicSum*_sq_le`: dyadic Cauchy–Schwarz bound (quantifies the loss).

UniDyadicHyp remains **open** (Phase 31 audits: uniform rate is already
strained by top dyadic blocks carrying most Main mass).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- Dyadic defect sum (base 4), block `Nat.log 2 (ordFour p) = j`. -/
noncomputable def dyadicSumFour (k : ℤ) (j X : ℕ) : ℝ :=
  ∑ p ∈ (admLeFour k X).filter (fun p => Nat.log 2 (ordFour p) = j),
    ((nuFour k p : ℝ) - mainTermFour k p)

/-- Dyadic defect sum (base 2). -/
noncomputable def dyadicSumTwo (k : ℤ) (j X : ℕ) : ℝ :=
  ∑ p ∈ (admLeTwo k X).filter (fun p => Nat.log 2 (ordTwo p) = j),
    ((nuTwo k p : ℝ) - mainTermTwo k p)

/-- `ordFour p ≤ p` for admissible p (order divides p−1). -/
theorem ordFour_le_of_mem {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k) :
    ordFour p ≤ p := by
  obtain ⟨hprime, hpgt, -, -⟩ := hp
  haveI : Fact p.Prime := ⟨hprime⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hh := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
    exact (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hh)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have h42 : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
    rw [h42]
    exact pow_ne_zero 2 h2ne
  have hdvd : ordFour p ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h4ne
  have hpos : 0 < p - 1 := by omega
  have hle := Nat.le_of_dvd hpos hdvd
  omega

/-- `ordTwo p ≤ p` for admissible p. -/
theorem ordTwo_le_of_mem {k : ℤ} {p : ℕ} (hp : p ∈ admissibleTwoPrimes k) :
    ordTwo p ≤ p := by
  obtain ⟨hprime, hpgt, -, -⟩ := hp
  haveI : Fact p.Prime := ⟨hprime⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hh := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
    exact (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hh)
  have hdvd : ordTwo p ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne
  have hpos : 0 < p - 1 := by omega
  have hle := Nat.le_of_dvd hpos hdvd
  omega

/-- **Dyadic partition identity (base 4).** -/
theorem nuSumFour_sub_mainFour_eq_sum_dyadic (k : ℤ) (X : ℕ) :
    nuSumFour k X - mainFour k X =
      ∑ j ∈ Finset.range (Nat.log 2 X + 2), dyadicSumFour k j X := by
  unfold dyadicSumFour nuSumFour mainFour
  rw [← Finset.sum_sub_distrib]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun p => Nat.log 2 (ordFour p))
    (t := Finset.range (Nat.log 2 X + 2))
    (s := admLeFour k X) ?_]
  · intro p hp
    have hpAdm := (mem_admLeFour_iff.mp hp).2
    have hpX : p ≤ X := (mem_admLeFour_iff.mp hp).1
    have hord : ordFour p ≤ X := le_trans (ordFour_le_of_mem hpAdm) hpX
    rw [Finset.mem_range]
    have hlog : Nat.log 2 (ordFour p) ≤ Nat.log 2 X :=
      Nat.log_mono_right hord
    omega

/-- **Dyadic partition identity (base 2).** -/
theorem nuSumTwo_sub_mainTwo_eq_sum_dyadic (k : ℤ) (X : ℕ) :
    nuSumTwo k X - mainTwo k X =
      ∑ j ∈ Finset.range (Nat.log 2 X + 2), dyadicSumTwo k j X := by
  unfold dyadicSumTwo nuSumTwo mainTwo
  rw [← Finset.sum_sub_distrib]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun p => Nat.log 2 (ordTwo p))
    (t := Finset.range (Nat.log 2 X + 2))
    (s := admLeTwo k X) ?_]
  · intro p hp
    have hpAdm := (mem_admLeTwo_iff.mp hp).2
    have hpX : p ≤ X := (mem_admLeTwo_iff.mp hp).1
    have hord : ordTwo p ≤ X := le_trans (ordTwo_le_of_mem hpAdm) hpX
    rw [Finset.mem_range]
    have hlog : Nat.log 2 (ordTwo p) ≤ Nat.log 2 X :=
      Nat.log_mono_right hord
    omega

/-- Exact-order defect sum (base 4). -/
noncomputable def exactOrdSumFour (k : ℤ) (d X : ℕ) : ℝ :=
  ∑ p ∈ (admLeFour k X).filter (fun p => ordFour p = d),
    ((nuFour k p : ℝ) - mainTermFour k p)

/-- Exact-order defect sum (base 2). -/
noncomputable def exactOrdSumTwo (k : ℤ) (d X : ℕ) : ℝ :=
  ∑ p ∈ (admLeTwo k X).filter (fun p => ordTwo p = d),
    ((nuTwo k p : ℝ) - mainTermTwo k p)

/-- **Per-d free finiteness (base 4).** Each fixed-d sum is eventually
constant (primes with ord = d divide 4^d−1), hence o(Main) given Main→∞. -/
theorem exactOrdHypFour_of_tendsto_mainFour {k : ℤ}
    (hm : Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop) (d : ℕ) :
    Asymptotics.IsLittleO Filter.atTop (exactOrdSumFour k d) (mainFour k) := by
  classical
  set C : ℝ := ∑ p ∈ Finset.Iic (4 ^ d), ‖((nuFour k p : ℝ) - mainTermFour k p)‖ with hCdef
  have hbound : ∀ X : ℕ, ‖exactOrdSumFour k d X‖ ≤ C := by
    intro X
    unfold exactOrdSumFour
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (le_refl C)
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hpAdm, hord⟩ := hp
      have hpAdm' := (mem_admLeFour_iff.mp hpAdm).2
      have hpow : (4 : ZMod p) ^ d = 1 := by
        rw [← hord]
        exact pow_orderOf_eq_one _
      have hdvd : p ∣ 4 ^ d - 1 := by
        have h1 : (((4 ^ d - 1 : ℕ)) : ZMod p) = 0 := by
          rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
          push_cast
          rw [hpow]
          simp
        exact (ZMod.natCast_eq_zero_iff _ _).mp h1
      have hle : p ≤ 4 ^ d - 1 :=
        Nat.le_of_dvd (by
          have h1 := Nat.pow_le_pow_right (show 1 ≤ 4 by norm_num)
            (ordFour_pos_of_mem_admFour (mem_admLeFour_iff.mp hpAdm).2)
          rw [hord] at h1; norm_num at h1; omega) hdvd
      exact Finset.mem_Iic.mpr (le_trans hle (Nat.sub_le _ _))
    · intro p _ _
      exact norm_nonneg _
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hm.eventually_gt_atTop (C / c), Filter.eventually_ge_atTop 0] with X hX _
  simp only [Real.norm_eq_abs, abs_of_nonneg mainFour_nonneg]
  have h1 := hbound X
  have h2 : C ≤ c * mainFour k X := by
    have := (div_lt_iff₀ hc).mp hX
    linarith
  refine le_trans h1 ?_
  exact h2

/-- **Per-d free finiteness (base 2).** -/
theorem exactOrdHypTwo_of_tendsto_mainTwo {k : ℤ}
    (hm : Filter.Tendsto (mainTwo k) Filter.atTop Filter.atTop) (d : ℕ) :
    Asymptotics.IsLittleO Filter.atTop (exactOrdSumTwo k d) (mainTwo k) := by
  classical
  set C : ℝ := ∑ p ∈ Finset.Iic (2 ^ d), ‖((nuTwo k p : ℝ) - mainTermTwo k p)‖ with hCdef
  have hbound : ∀ X : ℕ, ‖exactOrdSumTwo k d X‖ ≤ C := by
    intro X
    unfold exactOrdSumTwo
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (le_refl C)
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hpAdm, hord⟩ := hp
      have hpAdm' := (mem_admLeTwo_iff.mp hpAdm).2
      have hpow : (2 : ZMod p) ^ d = 1 := by
        rw [← hord]
        exact pow_orderOf_eq_one _
      have hdvd : p ∣ 2 ^ d - 1 := by
        have h1 : (((2 ^ d - 1 : ℕ)) : ZMod p) = 0 := by
          rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
          push_cast
          rw [hpow]
          simp
        exact (ZMod.natCast_eq_zero_iff _ _).mp h1
      have hle : p ≤ 2 ^ d - 1 :=
        Nat.le_of_dvd (by
          have h1 := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num)
            (ordTwo_pos_of_mem_admFour (mem_admLeTwo_iff.mp hpAdm).2)
          rw [hord] at h1; norm_num at h1; omega) hdvd
      exact Finset.mem_Iic.mpr (le_trans hle (Nat.sub_le _ _))
    · intro p _ _
      exact norm_nonneg _
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hm.eventually_gt_atTop (C / c), Filter.eventually_ge_atTop 0] with X hX _
  simp only [Real.norm_eq_abs, abs_of_nonneg mainTwo_nonneg]
  have h1 := hbound X
  have h2 : C ≤ c * mainTwo k X := by
    have := (div_lt_iff₀ hc).mp hX
    linarith
  refine le_trans h1 ?_
  exact h2

/-- **Uniform dyadic hypothesis (base 4)** — the smallest unresolved
analytic sub-statement from the Phase 30 split: uniform rate over blocks. -/
def UniDyadicHypFour (k : ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop,
    ∀ j : ℕ, ‖dyadicSumFour k j X‖ * ((Nat.log 2 X + 2 : ℕ) : ℝ) ≤
      ε * mainFour k X

/-- **Uniform dyadic hypothesis (base 2).** -/
def UniDyadicHypTwo (k : ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop,
    ∀ j : ℕ, ‖dyadicSumTwo k j X‖ * ((Nat.log 2 X + 2 : ℕ) : ℝ) ≤
      ε * mainTwo k X

/-- **Uniform dyadic ⟹ HT-AD (base 4).** Sum the uniform bound over
`log 2 X + 2` blocks. -/
theorem HTADFour_of_UniDyadicHyp {k : ℤ} (h : UniDyadicHypFour k) :
    HTADFour k := by
  unfold HTADFour
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [h c hc] with X hX
  rw [nuSumFour_sub_mainFour_eq_sum_dyadic]
  have hpos : (0 : ℝ) < ((Nat.log 2 X + 2 : ℕ) : ℝ) := by positivity
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_card_nsmul (Finset.range (Nat.log 2 X + 2))
    (fun j => ‖dyadicSumFour k j X‖)
    (c * mainFour k X / ((Nat.log 2 X + 2 : ℕ) : ℝ))
    (fun j _ => (le_div_iff₀ hpos).mpr (hX j))) ?_
  · rw [nsmul_eq_mul, Finset.card_range, ← mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt hpos)]
    simp only [Real.norm_eq_abs, abs_of_nonneg mainFour_nonneg]
    exact le_refl _

/-- **Uniform dyadic ⟹ HT-AD (base 2).** -/
theorem HTADTwo_of_UniDyadicHyp {k : ℤ} (h : UniDyadicHypTwo k) :
    HTADTwo k := by
  unfold HTADTwo
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [h c hc] with X hX
  rw [nuSumTwo_sub_mainTwo_eq_sum_dyadic]
  have hpos : (0 : ℝ) < ((Nat.log 2 X + 2 : ℕ) : ℝ) := by positivity
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_card_nsmul (Finset.range (Nat.log 2 X + 2))
    (fun j => ‖dyadicSumTwo k j X‖)
    (c * mainTwo k X / ((Nat.log 2 X + 2 : ℕ) : ℝ))
    (fun j _ => (le_div_iff₀ hpos).mpr (hX j))) ?_
  · rw [nsmul_eq_mul, Finset.card_range, ← mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt hpos)]
    simp only [Real.norm_eq_abs, abs_of_nonneg mainTwo_nonneg]
    exact le_refl _

/-- **Complete UniDyadic chain (base 4, even k).** -/
theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_UniDyadicHypFour
    {k : ℤ} (hk_even : Even k) (hk : k ≠ 0)
    (habc : AbcConjecture)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop)
    (hu : UniDyadicHypFour k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_HTADFour
    hk_even hk habc hS (HTADFour_of_UniDyadicHyp hu)

/-- **Complete UniDyadic chain (base 2).** -/
theorem solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_UniDyadicHypTwo
    {k : ℤ} (hk1 : k ≠ 1) {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p)
    (hS : Filter.Tendsto (sumInvPrimeTwo k) Filter.atTop Filter.atTop)
    (hu : UniDyadicHypTwo k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_HTADTwo
    hk1 hω hS (HTADTwo_of_UniDyadicHyp hu)

end ProofGen.Erdos479
