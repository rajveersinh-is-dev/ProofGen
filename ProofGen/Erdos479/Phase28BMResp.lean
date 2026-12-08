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

**Honest labeling:** BMRespHyp(M) is strictly stronger than HT-AD for
M>1 (it is HT-AD in every residue class mod M simultaneously), weaker
than BMHyp. Plausibility is conditional on Main→∞ plus vanishing of the
gcd(d_p,M)>1 bias terms (Phase 28 audits). At M=1 it collapses to HT-AD.
It remains **open**.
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

end ProofGen.Erdos479
