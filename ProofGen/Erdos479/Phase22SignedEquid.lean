module

public import ProofGen.Erdos479.Phase21ErrorBridge

/-!
# Erdős Problem 479: Phase 22 — Signed Equidistribution Hypothesis and Chains

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Phase 21 showed the literal `err ≤ main/2` clause of `HDPrimeHalf` is
heuristically false (Parseval: `err_p ≥ √(main_p − main_p²)`), and proved
the signed bypass `νSum → ∞ ⟹ infinite`. This module names the signed
equidistribution input precisely and derives νSum divergence from
main-term divergence:

- `SignedEquidHypFour k`: eventually `νSum ≥ (1/2)·main` (base 4).
- `tendsto_nuSumFour_of_tendsto_mainFour_of_signed`: main divergence +
  signed hypothesis ⟹ νSum divergence.
- `solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_signedEquidFour`:
  abc + `Σ_{P_k} 1/p = ∞` + signed hypothesis ⟹ infinite (even `k ≠ 0`).
- Base-2 analogues (with eventual `ω₂ ≥ 1` explicit, and the base-2 signed
  supply `solutionSet_infinite_of_tendsto_nuSumTwo`).

The signed hypothesis itself is **open** (Chebotarev-strength equidistribution
in varying moduli; GRH alone has the wrong shape). Nothing here proves it.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- **Signed equidistribution hypothesis (base 4).** Eventually the hit sum
is at least half the main term. This replaces the (heuristically false)
`err ≤ main/2` clause. -/
def SignedEquidHypFour (k : ℤ) : Prop :=
  ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (1 / 2) * mainFour k X ≤ nuSumFour k X

/-- Main divergence + signed hypothesis ⟹ hit-sum divergence (base 4). -/
theorem tendsto_nuSumFour_of_tendsto_mainFour_of_signed {k : ℤ}
    (hm : Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop)
    (hs : SignedEquidHypFour k) :
    Filter.Tendsto (nuSumFour k) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop] at hm ⊢
  intro b
  obtain ⟨X₀, hX₀⟩ := hs
  filter_upwards [hm (2 * b), Filter.eventually_ge_atTop X₀] with X hXmain hXX₀
  have h1 := hX₀ X hXX₀
  linarith

/-- **Complete signed chain (base 4, even k).** abc + reciprocal-prime
divergence + signed equidistribution ⟹ `(solutionSet k).Infinite`. -/
theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_signedEquidFour
    {k : ℤ} (hk_even : Even k) (hk : k ≠ 0)
    (habc : AbcConjecture)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop)
    (hs : SignedEquidHypFour k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_tendsto_nuSumFour hk_even hk
    (tendsto_nuSumFour_of_tendsto_mainFour_of_signed
      (tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour hk habc hS) hs)

/-- **Signed unbounded hits (base 2).** -/
theorem nuSumTwo_tendsto_unbounded {k : ℤ}
    (h : Filter.Tendsto (nuSumTwo k) Filter.atTop Filter.atTop) :
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p ∈ admissibleTwoPrimes k ∧ 0 < nuTwo k p := by
  intro B
  by_contra hcon
  push Not at hcon
  have hzero : ∀ p > B, p ∈ admissibleTwoPrimes k → nuTwo k p = 0 := by
    intro p hpB hpAdm
    have hle : nuTwo k p ≤ 0 := hcon p hpB hpAdm
    omega
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    (h.eventually_gt_atTop (nuSumTwo k B))
  have hconst := nuSumTwo_eq_of_forall_zero_gt hzero (max X B) (le_max_right X B)
  have hgt := hX (max X B) (le_max_left X B)
  rw [hconst] at hgt
  exact lt_irrefl _ hgt

/-- **Signed supply bridge (base 2).** -/
theorem reciprocalTwoPrimeSupply_of_tendsto_nuSumTwo {k : ℤ}
    (h : Filter.Tendsto (nuSumTwo k) Filter.atTop Filter.atTop) :
    ReciprocalTwoPrimeSupply k := by
  intro B
  obtain ⟨p, hBp, hpAdm, hnu⟩ := nuSumTwo_tendsto_unbounded h B
  obtain ⟨q, hqprime, hpq, hqdvd, hqmod⟩ := exists_prime_of_zero_lt_nuTwo hpAdm hnu
  obtain ⟨ha_lt, ha_eq⟩ := discLogTwo_spec hpAdm
  obtain ⟨hp, hp2, -, -⟩ := hpAdm
  exact ⟨p, q, discLogTwo k p, hBp, hpq, hp, hqprime, hp2, ha_lt, ha_eq, hqdvd, hqmod⟩

/-- **Signed chain (base 2).** νSum divergence ⟹ `(solutionSet k).Infinite`
for `k ≠ 1`, with no error hypothesis. -/
theorem solutionSet_infinite_of_tendsto_nuSumTwo {k : ℤ} (hk1 : k ≠ 1)
    (h : Filter.Tendsto (nuSumTwo k) Filter.atTop Filter.atTop) :
    (solutionSet k).Infinite :=
  reciprocalTwoPrimeSupply_implies_solutionSet_infinite hk1
    (reciprocalTwoPrimeSupply_of_tendsto_nuSumTwo h)

/-- **Signed equidistribution hypothesis (base 2).** -/
def SignedEquidHypTwo (k : ℤ) : Prop :=
  ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (1 / 2) * mainTwo k X ≤ nuSumTwo k X

/-- Main divergence + signed hypothesis ⟹ hit-sum divergence (base 2). -/
theorem tendsto_nuSumTwo_of_tendsto_mainTwo_of_signed {k : ℤ}
    (hm : Filter.Tendsto (mainTwo k) Filter.atTop Filter.atTop)
    (hs : SignedEquidHypTwo k) :
    Filter.Tendsto (nuSumTwo k) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop] at hm ⊢
  intro b
  obtain ⟨X₀, hX₀⟩ := hs
  filter_upwards [hm (2 * b), Filter.eventually_ge_atTop X₀] with X hXmain hXX₀
  have h1 := hX₀ X hXX₀
  linarith

/-- **Complete signed chain (base 2).** Eventual `ω₂ ≥ 1` + reciprocal-prime
divergence + signed equidistribution ⟹ `(solutionSet k).Infinite` (`k ≠ 1`).
All three inputs are open; abc cannot supply the first at base 2. -/
theorem solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_signedEquidTwo
    {k : ℤ} (hk1 : k ≠ 1) {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p)
    (hS : Filter.Tendsto (sumInvPrimeTwo k) Filter.atTop Filter.atTop)
    (hs : SignedEquidHypTwo k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_tendsto_nuSumTwo hk1
    (tendsto_nuSumTwo_of_tendsto_mainTwo_of_signed
      (tendsto_mainTwo_of_eventually_omegaTwo_pos_of_tendsto_sumInvTotient hω
        (tendsto_sumInvTotientTwo_of_tendsto_sumInvPrimeTwo hS)) hs)

end ProofGen.Erdos479
