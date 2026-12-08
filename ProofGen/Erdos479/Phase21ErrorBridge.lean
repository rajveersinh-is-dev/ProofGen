module

public import ProofGen.Erdos479.Phase20AbcBridge

/-!
# Erdős Problem 479: Phase 21 — Error Clause Barrier and Complete Conditional Chain

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

1. **Per-prime barrier.** `errFour_le_totient_mul_mainTermFour`: per prime,
   `err ≤ (φ(d_p) − 1) · main` is the best bound from `|T_χ| ≤ ω` alone, and it
   is essentially sharp (ω = 1 concentrated in one class gives ratio φ−1).
   Hence the `err ≤ main/2` clause of `HDPrimeHalf` is genuinely *averaged*
   over `p ≤ X`; no per-prime argument can supply it.

2. **Complete conditional chains.** For even `k ≠ 0`: abc
   (`AbcConjecture`) + divergence of `Σ_{p∈P_k} 1/p` + `err = o(main)`
   ⟹ `(solutionSet k).Infinite`. Base-2 analogue with the eventual
   `ω₂ ≥ 1` input kept explicit (abc cannot supply it there, Phase 20).

All three analytic inputs (abc, reciprocal-prime divergence, error
little-o/equidistribution) remain **open hypotheses**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open UniqueFactorizationMonoid

/-- **Per-prime error barrier (base 4).** `errFour k p ≤ (φ(d_p) − 1) · mainTermFour k p`:
the trivial character bound `|T_χ| ≤ ω(p)` summed over the `φ(d_p) − 1`
nontrivial characters. The ratio `φ − 1` is attained at ω = 1 concentrated
in a single residue class, so no per-prime half bound exists. -/
theorem errFour_le_totient_mul_mainTermFour {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    errFour k p ≤ ((Nat.totient (ordFour p) : ℝ) - 1) * mainTermFour k p := by
  classical
  have hordpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have : NeZero (ordFour p) := ⟨hordpos.ne'⟩
  have hφpos_nat : 0 < Nat.totient (ordFour p) :=
    Nat.totient_pos.mpr (ordFour_pos_of_mem_admFour hp)
  have hφposR : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by exact_mod_cast hφpos_nat
  have hcard : Fintype.card (DirichletCharacter ℂ (ordFour p)) =
      Nat.totient (ordFour p) := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ _
  have hT_le : ∀ χ : DirichletCharacter ℂ (ordFour p),
      ‖charSumFour k p χ‖ ≤ (omegaFour k p : ℝ) := by
    intro χ
    unfold charSumFour omegaFour
    calc ‖∑ q ∈ bigPrimeDivsFour k p, χ (q : ZMod (ordFour p))‖
        ≤ ∑ q ∈ bigPrimeDivsFour k p, ‖χ (q : ZMod (ordFour p))‖ := norm_sum_le _ _
      _ ≤ ∑ _q ∈ bigPrimeDivsFour k p, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro q _
          exact DirichletCharacter.norm_le_one χ _
      _ = ((bigPrimeDivsFour k p).card : ℝ) := by simp
  have hsum_le : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        ‖charSumFour k p χ‖) ≤
      ((Nat.totient (ordFour p) : ℝ) - 1) * (omegaFour k p : ℝ) := by
    calc (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          ‖charSumFour k p χ‖)
        ≤ ∑ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
            (omegaFour k p : ℝ) := Finset.sum_le_sum (fun χ _ => hT_le χ)
      _ = ((Nat.totient (ordFour p) : ℝ) - 1) * (omegaFour k p : ℝ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, hcard]
          simp [Nat.cast_sub hφpos_nat]
  unfold errFour mainTermFour
  have h1 : (Nat.totient (ordFour p) : ℝ)⁻¹ *
        (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          ‖charSumFour k p χ‖) ≤
      (Nat.totient (ordFour p) : ℝ)⁻¹ *
        (((Nat.totient (ordFour p) : ℝ) - 1) * (omegaFour k p : ℝ)) :=
    mul_le_mul_of_nonneg_left hsum_le (by positivity)
  refine le_trans h1 ?_
  have heq : (Nat.totient (ordFour p) : ℝ)⁻¹ *
        (((Nat.totient (ordFour p) : ℝ) - 1) * (omegaFour k p : ℝ)) =
      ((Nat.totient (ordFour p) : ℝ) - 1) *
        ((omegaFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ)) := by
    rw [div_eq_mul_inv]; ring
  exact le_of_eq heq

/-- **Complete conditional chain (base 4, even k).** abc + divergence of
`Σ_{p∈P_k} 1/p` + error little-o (`errSumFour = o(mainFour)`) ⟹
`(solutionSet k).Infinite`. All three inputs are open hypotheses. -/
theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_isLittleO_errFour
    {k : ℤ} (hk_even : Even k) (hk : k ≠ 0)
    (habc : AbcConjecture)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop)
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumFour k) (mainFour k)) :
    (solutionSet k).Infinite := by
  have hmain : Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop :=
    tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour hk habc hS
  have herrhalf := eventually_errSumFour_le_half_of_isLittleO herr
  exact hdPrimeHalf_solutionSet_infinite hk_even hk ⟨hmain, herrhalf⟩

/-- **Complete conditional chain (base 2).** Eventual `ω₂ ≥ 1` (not supplied
by abc at base 2, Phase 20) + divergence of `Σ_{p∈P_k} 1/p` + error little-o
⟹ `(solutionSet k).Infinite` for `k ≠ 1`. All inputs open. -/
theorem solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_isLittleO_errTwo
    {k : ℤ} (hk1 : k ≠ 1) {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p)
    (hS : Filter.Tendsto (sumInvPrimeTwo k) Filter.atTop Filter.atTop)
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumTwo k) (mainTwo k)) :
    (solutionSet k).Infinite := by
  have hmain : Filter.Tendsto (mainTwo k) Filter.atTop Filter.atTop :=
    tendsto_mainTwo_of_eventually_omegaTwo_pos_of_tendsto_sumInvTotient hω
      (tendsto_sumInvTotientTwo_of_tendsto_sumInvPrimeTwo hS)
  have herrhalf := eventually_errSumTwo_le_half_of_isLittleO herr
  exact hdPrimeHalfTwo_solutionSet_infinite hk1 ⟨hmain, herrhalf⟩

end ProofGen.Erdos479
