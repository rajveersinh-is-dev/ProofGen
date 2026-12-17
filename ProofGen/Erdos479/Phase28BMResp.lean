module

public import ProofGen.Erdos479.Phase27BM

/-!
# Erdős Problem 479: Phase 28 — Periodic-Coefficient Bilinear Hypothesis (BMRespHyp)

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Phase 27 S3 showed uniform-over-arbitrary-β BMHyp is heuristically false
(adversarial per-q phases give envelope ≍2·Main), and recommended the
restricted class of **fixed-modulus periodic coefficients**
`β(q) = f(q mod M)`. This module formalizes that class:

- `BMRespHypFour k M`: for every `f : ZMod M → ℂ` bounded by 1, the
  bilinear double sum with `β(q) = f(q mod M)` is `o(Main)`.
- `BMRespHypFour_of_BMHypFour`: hierarchy (BMHyp ⟹ BMRespHyp).
- `HTADFour_of_BMRespHypFour`: specialization at `f ≡ 1` (β≡1 exactly;
  no admissibility needed for the identity, junk-φ cases harmless).
- Complete BMResp chains in both tracks.

**Honest labeling (corrected per Phase 28 S2 audit):** BMRespHyp(M) is
strictly stronger than HT-AD exactly when `φ(M) > 1` (i.e. M ≥ 3): at
M=1 it collapses to HT-AD (proved below), and at M=2 it also collapses
to HT-AD (support primes q are odd, so f is constant on support;
audit-compiled). At M=0 it is exactly BMHyp (proved below). It is
weaker than BMHyp for M ≥ 1. Plausibility is conditional on Main→∞ plus
vanishing of the gcd(d_p,M)>1 bias terms, and is (k,M)-dependent:
generic (k,M) plausibly true, Kummer-dependent (k,M) heuristic-false
(Phase 28 S1 audit, exact bias formula). It remains **open**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **Periodic-coefficient bilinear hypothesis (base 4).** For fixed modulus
`M`, all bounded coefficient systems factoring through `ZMod M`. -/
def BMRespHypFour (k : ℤ) (M : ℕ) : Prop :=
  ∀ f : ZMod M → ℂ, (∀ r, ‖f r‖ ≤ 1) →
    Asymptotics.IsLittleO Filter.atTop (bmSumFour (fun q => f (q : ZMod M)) k)
      (fun X => ((mainFour k X : ℝ) : ℂ))

/-- **Periodic-coefficient bilinear hypothesis (base 2).** -/
def BMRespHypTwo (k : ℤ) (M : ℕ) : Prop :=
  ∀ f : ZMod M → ℂ, (∀ r, ‖f r‖ ≤ 1) →
    Asymptotics.IsLittleO Filter.atTop (bmSumTwo (fun q => f (q : ZMod M)) k)
      (fun X => ((mainTwo k X : ℝ) : ℂ))

/-- Hierarchy (base 4): uniform BMHyp ⟹ periodic BMRespHyp. -/
theorem BMRespHypFour_of_BMHypFour {k : ℤ} (h : BMHypFour k) (M : ℕ) :
    BMRespHypFour k M := by
  intro f hf
  exact h (fun q => f (q : ZMod M)) (fun q => hf _)

/-- Hierarchy (base 2). -/
theorem BMRespHypTwo_of_BMHypTwo {k : ℤ} (h : BMHypTwo k) (M : ℕ) :
    BMRespHypTwo k M := by
  intro f hf
  exact h (fun q => f (q : ZMod M)) (fun q => hf _)

/-- **BMRespHyp ⟹ HT-AD (base 4)** by specialization at `f ≡ 1`. -/
theorem HTADFour_of_BMRespHypFour {k : ℤ} {M : ℕ} (h : BMRespHypFour k M) :
    HTADFour k := by
  have h1 : Asymptotics.IsLittleO Filter.atTop (bmSumFour (fun _ => (1 : ℂ)) k)
      (fun X => ((mainFour k X : ℝ) : ℂ)) :=
    h (fun _ => 1) (fun r => by simp)
  unfold HTADFour
  rw [Asymptotics.isLittleO_iff] at h1 ⊢
  intro c hc
  filter_upwards [h1 hc] with X hX
  rw [bmSumFour_one, Complex.norm_real, Complex.norm_real] at hX
  exact hX

/-- **BMRespHyp ⟹ HT-AD (base 2).** -/
theorem HTADTwo_of_BMRespHypTwo {k : ℤ} {M : ℕ} (h : BMRespHypTwo k M) :
    HTADTwo k := by
  have h1 : Asymptotics.IsLittleO Filter.atTop (bmSumTwo (fun _ => (1 : ℂ)) k)
      (fun X => ((mainTwo k X : ℝ) : ℂ)) :=
    h (fun _ => 1) (fun r => by simp)
  unfold HTADTwo
  rw [Asymptotics.isLittleO_iff] at h1 ⊢
  intro c hc
  filter_upwards [h1 hc] with X hX
  rw [bmSumTwo_one, Complex.norm_real, Complex.norm_real] at hX
  exact hX

/-- **Complete BMResp chain (base 4, even k).** -/
theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_BMRespHypFour
    {k : ℤ} (hk_even : Even k) (hk : k ≠ 0) (M : ℕ)
    (habc : AbcConjecture)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop)
    (hbm : BMRespHypFour k M) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_HTADFour
    hk_even hk habc hS (HTADFour_of_BMRespHypFour hbm)

/-- **Complete BMResp chain (base 2).** -/
theorem solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_BMRespHypTwo
    {k : ℤ} (hk1 : k ≠ 1) {B₀ : ℕ} (M : ℕ)
    (hω : ∀ p > B₀, p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p)
    (hS : Filter.Tendsto (sumInvPrimeTwo k) Filter.atTop Filter.atTop)
    (hbm : BMRespHypTwo k M) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_HTADTwo
    hk1 hω hS (HTADTwo_of_BMRespHypTwo hbm)

/-- Constant-coefficient scaling (base 4): `bmSum` at constant `c` is `c` times `bmSum` at 1. -/
theorem bmSumFour_const_mul (c : ℂ) (k : ℤ) (X : ℕ) :
    bmSumFour (fun _ => c) k X = c * bmSumFour (fun _ => 1) k X := by
  unfold bmSumFour
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp [mul_assoc]

/-- Constant-coefficient scaling (base 2). -/
theorem bmSumTwo_const_mul (c : ℂ) (k : ℤ) (X : ℕ) :
    bmSumTwo (fun _ => c) k X = c * bmSumTwo (fun _ => 1) k X := by
  unfold bmSumTwo
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp [mul_assoc]

/-- **Calibration (base 4): `BMRespHypFour k 1 ↔ HTADFour k`.** -/
theorem BMRespHypFour_one_iff {k : ℤ} :
    BMRespHypFour k 1 ↔ HTADFour k := by
  constructor
  · intro h
    exact HTADFour_of_BMRespHypFour h
  · intro h f hf
    have hC : Asymptotics.IsLittleO Filter.atTop (bmSumFour (fun _ => (1 : ℂ)) k)
        (fun X => ((mainFour k X : ℝ) : ℂ)) := by
      unfold HTADFour at h
      rw [Asymptotics.isLittleO_iff] at h ⊢
      intro c hc
      filter_upwards [h hc] with X hX
      rw [bmSumFour_one, Complex.norm_real, Complex.norm_real]
      exact hX
    have hβ : (fun q : ℕ => f (q : ZMod 1)) = fun _ => f 0 := by
      funext q
      congr 1
      exact Subsingleton.elim _ _
    rw [hβ]
    have hfun : bmSumFour (fun _ => f 0) k =
        fun X => f 0 * bmSumFour (fun _ => 1) k X :=
      funext fun X => bmSumFour_const_mul (f 0) k X
    rw [hfun]
    exact hC.const_smul_left (f 0)

/-- **Calibration (base 2): `BMRespHypTwo k 1 ↔ HTADTwo k`.** -/
theorem BMRespHypTwo_one_iff {k : ℤ} :
    BMRespHypTwo k 1 ↔ HTADTwo k := by
  constructor
  · intro h
    exact HTADTwo_of_BMRespHypTwo h
  · intro h f hf
    have hC : Asymptotics.IsLittleO Filter.atTop (bmSumTwo (fun _ => (1 : ℂ)) k)
        (fun X => ((mainTwo k X : ℝ) : ℂ)) := by
      unfold HTADTwo at h
      rw [Asymptotics.isLittleO_iff] at h ⊢
      intro c hc
      filter_upwards [h hc] with X hX
      rw [bmSumTwo_one, Complex.norm_real, Complex.norm_real]
      exact hX
    have hβ : (fun q : ℕ => f (q : ZMod 1)) = fun _ => f 0 := by
      funext q
      congr 1
      exact Subsingleton.elim _ _
    rw [hβ]
    have hfun : bmSumTwo (fun _ => f 0) k =
        fun X => f 0 * bmSumTwo (fun _ => 1) k X :=
      funext fun X => bmSumTwo_const_mul (f 0) k X
    rw [hfun]
    exact hC.const_smul_left (f 0)

/-- **Calibration (base 4): `BMRespHypFour k 0 ↔ BMHypFour k`** (M=0 is the uniform hypothesis). -/
theorem BMRespHypFour_zero_iff {k : ℤ} :
    BMRespHypFour k 0 ↔ BMHypFour k := by
  constructor
  · intro h β hβ
    have h1 := h (fun z : ZMod 0 => β (ZMod.val z)) (fun r => by
      have := hβ (ZMod.val r)
      simpa using this)
    have hfun : (fun q : ℕ => (fun z : ZMod 0 => β (ZMod.val z)) (q : ZMod 0)) = β := by
      funext q
      simp
    rwa [hfun] at h1
  · intro h
    exact BMRespHypFour_of_BMHypFour h 0

/-- **Calibration (base 2): `BMRespHypTwo k 0 ↔ BMHypTwo k`.** -/
theorem BMRespHypTwo_zero_iff {k : ℤ} :
    BMRespHypTwo k 0 ↔ BMHypTwo k := by
  constructor
  · intro h β hβ
    have h1 := h (fun z : ZMod 0 => β (ZMod.val z)) (fun r => by
      have := hβ (ZMod.val r)
      simpa using this)
    have hfun : (fun q : ℕ => (fun z : ZMod 0 => β (ZMod.val z)) (q : ZMod 0)) = β := by
      funext q
      simp
    rwa [hfun] at h1
  · intro h
    exact BMRespHypTwo_of_BMHypTwo h 0

end ProofGen.Erdos479
