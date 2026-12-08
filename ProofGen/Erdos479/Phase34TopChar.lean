module

public import ProofGen.Erdos479.Phase32TopBlock

/-!
# Erdős Problem 479: Phase 34 — Top-Block Character Sums and UTCHyp

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Direct attack on the top dyadic block (`ord_p > X/4`, the singleton-fibre
regime of Phase 29):

- `ordFour_eq_half_of_gt`: top-block primes satisfy `2·ordFour p = p−1`
  exactly (t_p=1; half-bound + size).
- `TopCharSumFour`: character-sum form of the top-moving sum.
- `cast_topMovingSumFour_eq`: cast identity via per-prime orthogonality
  (`nuFour_sub_mainTermFour_eq`) summed over the top filter.
- `UTCHypFour`: uniform top Chebotarev hypothesis in character form
  (`TopCharSumFour = o(Main)`), formally equivalent to TopBlockHyp.
- `TopBlockHypFour_of_UTCHypFour` + complete chains (via Phase 32).

**Honest status (Phase 34 audits):** UTCHyp is heuristic-false as a uniform
rate at fixed-j level (Phase 31 S1) and its top-block form is blocked by
singleton fibres (Phase 29/32); it is formalized as the exact analytic
sub-statement, not as a viable proof route. Per-block o(Main) (not uniform
rate) remains the plausible form.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **Top-block characterization (base 4).** If `ordFour p > X/4` and `p ≤ X`
then `2 * ordFour p = p − 1` (t_p = 1 exactly). -/
theorem ordFour_eq_half_of_gt {k : ℤ} {p X : ℕ} (hp : p ∈ admissibleFourPrimes k)
    (hpX : p ≤ X) (h : X / 4 < ordFour p) :
    2 * ordFour p = p - 1 := by
  have hordpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  obtain ⟨hprime, hpgt, -, -⟩ := hp
  have hdvd : ordFour p ∣ (p - 1) / 2 :=
    orderOf_four_dvd_half hprime (by omega)
  obtain ⟨t, ht⟩ := hdvd
  have ht1 : 1 ≤ t := by
    by_contra ht0
    push Not at ht0
    interval_cases t
    simp at ht
    omega
  have ht2 : t < 2 := by
    by_contra ht2
    push Not at ht2
    have h2 : 2 * ordFour p ≤ ordFour p * t := by
      calc 2 * ordFour p = ordFour p * 2 := by ring
        _ ≤ ordFour p * t := Nat.mul_le_mul_left _ ht2
    omega
  have ht_eq : t = 1 := by omega
  subst ht_eq
  have hpodd : Odd p := hprime.odd_of_ne_two (by omega)
  obtain ⟨s, hs⟩ := hpodd
  simp at ht
  omega

/-- **Top-block characterization (base 2).** If `ordTwo p > X/2`... in fact
the analogous statement with threshold X/2: `2 * ordTwo p = p − 1` when
`X/2 < ordTwo p ≤ X` is false in general (ordTwo can be p−1); the correct
moving split for base 2 uses threshold X/4 with t_p ≤ 2. We state the
useful consequence: ordTwo p ≤ p − 1 always (Fermat), so top-block
primes (ordTwo > X/4, p ≤ X) have (p−1)/ordTwo p ∈ {1,2,3}. -/
theorem ordTwo_le_sub_one_of_mem {k : ℤ} {p : ℕ} (hp : p ∈ admissibleTwoPrimes k) :
    ordTwo p ≤ p - 1 := by
  obtain ⟨hprime, hpgt, -, -⟩ := hp
  haveI : Fact p.Prime := ⟨hprime⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hh := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
    exact (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hh)
  have hdvd : ordTwo p ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne
  exact Nat.le_of_dvd (by omega) hdvd

/-- Top character sum (base 4). -/
noncomputable def TopCharSumFour (k : ℤ) (X : ℕ) : ℂ :=
  ∑ p ∈ (admLeFour k X).filter (fun p => ¬ ordFour p ≤ X / 4),
    (Nat.totient (ordFour p) : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ

/-- Top character sum (base 2). -/
noncomputable def TopCharSumTwo (k : ℤ) (X : ℕ) : ℂ :=
  ∑ p ∈ (admLeTwo k X).filter (fun p => ¬ ordTwo p ≤ X / 4),
    (Nat.totient (ordTwo p) : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
        χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ

/-- **Cast identity (base 4):** cast of top-moving sum = TopCharSum. -/
theorem cast_topMovingSumFour_eq (k : ℤ) (X : ℕ) :
    (((topMovingSumFour k X : ℝ)) : ℂ) = TopCharSumFour k X := by
  unfold topMovingSumFour TopCharSumFour
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro p hp
  exact nuFour_sub_mainTermFour_eq (mem_admLeFour_iff.mp (Finset.mem_filter.mp hp).1).2

/-- **Cast identity (base 2).** -/
theorem cast_topMovingSumTwo_eq (k : ℤ) (X : ℕ) :
    (((topMovingSumTwo k X : ℝ)) : ℂ) = TopCharSumTwo k X := by
  unfold topMovingSumTwo TopCharSumTwo
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro p hp
  exact nuTwo_sub_mainTermTwo_eq (mem_admLeTwo_iff.mp (Finset.mem_filter.mp hp).1).2

/-- **Uniform top Chebotarev hypothesis (base 4)** in character form. -/
def UTCHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (TopCharSumFour k)
    (fun X => ((mainFour k X : ℝ) : ℂ))

/-- **Uniform top Chebotarev hypothesis (base 2).** -/
def UTCHypTwo (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (TopCharSumTwo k)
    (fun X => ((mainTwo k X : ℝ) : ℂ))

/-- UTCHyp ⟹ TopBlockHyp (base 4) by cast-norm transfer. -/
theorem TopBlockHypFour_of_UTCHypFour {k : ℤ} (h : UTCHypFour k) :
    TopBlockHypFour k := by
  unfold UTCHypFour at h
  unfold TopBlockHypFour
  rw [Asymptotics.isLittleO_iff] at h ⊢
  intro c hc
  filter_upwards [h hc] with X hX
  rw [← cast_topMovingSumFour_eq, Complex.norm_real, Complex.norm_real] at hX
  exact hX

/-- UTCHyp ⟹ TopBlockHyp (base 2). -/
theorem TopBlockHypTwo_of_UTCHypTwo {k : ℤ} (h : UTCHypTwo k) :
    TopBlockHypTwo k := by
  unfold UTCHypTwo at h
  unfold TopBlockHypTwo
  rw [Asymptotics.isLittleO_iff] at h ⊢
  intro c hc
  filter_upwards [h hc] with X hX
  rw [← cast_topMovingSumTwo_eq, Complex.norm_real, Complex.norm_real] at hX
  exact hX

/-- **Complete UTC chain (base 4, even k).** -/
theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_UTCHypFour
    {k : ℤ} (hk_even : Even k) (hk : k ≠ 0)
    (habc : AbcConjecture)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop)
    (hu : UTCHypFour k) (hsmall : SmallMovingBoundHypFour k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_TopBlockHypFour
    hk_even hk habc hS (TopBlockHypFour_of_UTCHypFour hu) hsmall

/-- **Complete UTC chain (base 2).** -/
theorem solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_UTCHypTwo
    {k : ℤ} (hk1 : k ≠ 1) {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p)
    (hS : Filter.Tendsto (sumInvPrimeTwo k) Filter.atTop Filter.atTop)
    (hu : UTCHypTwo k) (hsmall : SmallMovingBoundHypTwo k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_TopBlockHypTwo
    hk1 hω hS (TopBlockHypTwo_of_UTCHypTwo hu) hsmall

end ProofGen.Erdos479
