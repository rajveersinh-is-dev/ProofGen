module

public import ProofGen.Erdos479.Phase24AvgChar
public import ProofGen.Erdos479.TrackFAnalyticDynamics
public import ProofGen.Erdos479.Phase9DirectSeed

/-!
# Erdős Problem 479: Phase 25 — Mean-Value (Double-Sum) Form of AvgCharHyp

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

HT-AD/AvgCharHyp is first-moment averaged character cancellation.
Expanding `T_p(χ) = Σ_q χ(q)` gives the double-sum form over pairs
`(p, q)` with `q | 4^p − k`:

- `AvgCharDoubleSumFour`: `Σ_p Σ_q φ(d_p)⁻¹ Σ_{χ≠1} χ(a_p⁻¹)χ(q)`.
- `MVHypFour`: this double sum is `o(Main)`.
- `AvgCharSumFour_eq_double`: per-prime finite-sum rearrangement
  (`Finset.mul_sum`/`sum_comm`) identifying the two forms.
- `MVHypFour_iff_AvgCharHypFour`: MVHyp ⟺ AvgCharHyp (hence ⟺ HT-AD).

**Honest labeling (Phase 25 S2/S3):** the derivation is a finite-sum
rearrangement; MVHyp retains all analytic difficulty of HT-AD — it is
the same first-moment cancellation stated over the product index set.
Standard mean-value theorems (large sieve, Bombieri–Vinogradov) do not
apply: moduli d_p vary with p, coefficients are supported on
`q | 4^p − k` (p-dependent), and the needed moment is signed first
moment, not second. MVHyp remains **open**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- The double-sum form of the averaged character sum (base 4). -/
noncomputable def AvgCharDoubleSumFour (k : ℤ) (X : ℕ) : ℂ :=
  ∑ p ∈ admLeFour k X, ∑ q ∈ bigPrimeDivsFour k p,
    (Nat.totient (ordFour p) : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * χ (q : ZMod (ordFour p))

/-- The double-sum form of the averaged character sum (base 2). -/
noncomputable def AvgCharDoubleSumTwo (k : ℤ) (X : ℕ) : ℂ :=
  ∑ p ∈ admLeTwo k X, ∑ q ∈ bigPrimeDivsTwo k p,
    (Nat.totient (ordTwo p) : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
        χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * χ (q : ZMod (ordTwo p))

/-- **Mean-value hypothesis (base 4).** The double sum is little-o of Main. -/
def MVHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (AvgCharDoubleSumFour k)
    (fun X => ((mainFour k X : ℝ) : ℂ))

/-- **Mean-value hypothesis (base 2).** -/
def MVHypTwo (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (AvgCharDoubleSumTwo k)
    (fun X => ((mainTwo k X : ℝ) : ℂ))

/-- Per-prime rearrangement (base 4): expanding `T_p(χ)` and swapping sums. -/
theorem avgCharSumFour_per_prime (k : ℤ) (p : ℕ) :
    (Nat.totient (ordFour p) : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * charSumFour k p χ =
    ∑ q ∈ bigPrimeDivsFour k p, (Nat.totient (ordFour p) : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) * χ (q : ZMod (ordFour p)) := by
  unfold charSumFour
  calc (Nat.totient (ordFour p) : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) *
            ∑ q ∈ bigPrimeDivsFour k p, χ (q : ZMod (ordFour p))
      = ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          (Nat.totient (ordFour p) : ℂ)⁻¹ *
            (χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) *
              ∑ q ∈ bigPrimeDivsFour k p, χ (q : ZMod (ordFour p))) :=
        Finset.mul_sum _ _ _
    _ = ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
          ∑ q ∈ bigPrimeDivsFour k p, (Nat.totient (ordFour p) : ℂ)⁻¹ *
            (χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) *
              χ (q : ZMod (ordFour p))) := by
        apply Finset.sum_congr rfl
        intro χ _
        rw [Finset.mul_sum, Finset.mul_sum]
    _ = ∑ q ∈ bigPrimeDivsFour k p,
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
            (Nat.totient (ordFour p) : ℂ)⁻¹ *
              (χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) *
                χ (q : ZMod (ordFour p))) :=
        Finset.sum_comm
    _ = ∑ q ∈ bigPrimeDivsFour k p, (Nat.totient (ordFour p) : ℂ)⁻¹ *
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
            χ (((discLogFour k p : ℕ) : ZMod (ordFour p))⁻¹) *
              χ (q : ZMod (ordFour p)) := by
        apply Finset.sum_congr rfl
        intro q _
        exact (Finset.mul_sum _ _ _).symm

/-- Per-prime rearrangement (base 2). -/
theorem avgCharSumTwo_per_prime (k : ℤ) (p : ℕ) :
    (Nat.totient (ordTwo p) : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
        χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ =
    ∑ q ∈ bigPrimeDivsTwo k p, (Nat.totient (ordTwo p) : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
        χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * χ (q : ZMod (ordTwo p)) := by
  unfold charSumTwo
  calc (Nat.totient (ordTwo p) : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
          χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) *
            ∑ q ∈ bigPrimeDivsTwo k p, χ (q : ZMod (ordTwo p))
      = ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
          (Nat.totient (ordTwo p) : ℂ)⁻¹ *
            (χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) *
              ∑ q ∈ bigPrimeDivsTwo k p, χ (q : ZMod (ordTwo p))) :=
        Finset.mul_sum _ _ _
    _ = ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
          ∑ q ∈ bigPrimeDivsTwo k p, (Nat.totient (ordTwo p) : ℂ)⁻¹ *
            (χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) *
              χ (q : ZMod (ordTwo p))) := by
        apply Finset.sum_congr rfl
        intro χ _
        rw [Finset.mul_sum, Finset.mul_sum]
    _ = ∑ q ∈ bigPrimeDivsTwo k p,
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
            (Nat.totient (ordTwo p) : ℂ)⁻¹ *
              (χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) *
                χ (q : ZMod (ordTwo p))) :=
        Finset.sum_comm
    _ = ∑ q ∈ bigPrimeDivsTwo k p, (Nat.totient (ordTwo p) : ℂ)⁻¹ *
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
            χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) *
              χ (q : ZMod (ordTwo p)) := by
        apply Finset.sum_congr rfl
        intro q _
        exact (Finset.mul_sum _ _ _).symm

/-- Summed rearrangement (base 4): AvgCharSum = double sum. -/
theorem AvgCharSumFour_eq_double (k : ℤ) (X : ℕ) :
    AvgCharSumFour k X = AvgCharDoubleSumFour k X := by
  unfold AvgCharSumFour AvgCharDoubleSumFour
  exact Finset.sum_congr rfl (fun p _ => avgCharSumFour_per_prime k p)

/-- Summed rearrangement (base 2). -/
theorem AvgCharSumTwo_eq_double (k : ℤ) (X : ℕ) :
    AvgCharSumTwo k X = AvgCharDoubleSumTwo k X := by
  unfold AvgCharSumTwo AvgCharDoubleSumTwo
  exact Finset.sum_congr rfl (fun p _ => avgCharSumTwo_per_prime k p)

/-- **MVHyp ⟺ AvgCharHyp (base 4)** — finite rearrangement only. -/
theorem MVHypFour_iff_AvgCharHypFour (k : ℤ) :
    MVHypFour k ↔ AvgCharHypFour k := by
  unfold MVHypFour AvgCharHypFour
  have hfun : AvgCharSumFour k = AvgCharDoubleSumFour k :=
    funext (AvgCharSumFour_eq_double k)
  rw [hfun]

/-- **MVHyp ⟺ AvgCharHyp (base 2).** -/
theorem MVHypTwo_iff_AvgCharHypTwo (k : ℤ) :
    MVHypTwo k ↔ AvgCharHypTwo k := by
  unfold MVHypTwo AvgCharHypTwo
  have hfun : AvgCharSumTwo k = AvgCharDoubleSumTwo k :=
    funext (AvgCharSumTwo_eq_double k)
  rw [hfun]

/-- **Complete MV chain (base 4, even k).** abc + `Σ_{P_k}1/p=∞` + MVHyp
⟹ infinite. (MVHyp retains all analytic difficulty — see module doc.) -/
theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_MVHypFour
    {k : ℤ} (hk_even : Even k) (hk : k ≠ 0)
    (habc : AbcConjecture)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop)
    (hmv : MVHypFour k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_AvgCharHypFour
    hk_even hk habc hS ((MVHypFour_iff_AvgCharHypFour k).mp hmv)

/-- **Complete MV chain (base 2).** -/
theorem solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_MVHypTwo
    {k : ℤ} (hk1 : k ≠ 1) {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p)
    (hS : Filter.Tendsto (sumInvPrimeTwo k) Filter.atTop Filter.atTop)
    (hmv : MVHypTwo k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_AvgCharHypTwo
    hk1 hω hS ((MVHypTwo_iff_AvgCharHypTwo k).mp hmv)

/-- **Explicit witness (k=27):** `174934013 = 11213·15601 ∈ A 27`, the unique
certified reciprocal-pair seed for k=27 in box p≤10⁶, q≤10⁷ (Phase 25 S1
census, independently recertified). Already formalized in Phase 9 as
`gap_twenty_seven_second_witness`; this is an alias for census completeness. -/
theorem mem_A_27_174934013 : 174934013 ∈ A 27 :=
  gap_twenty_seven_second_witness.2.1

end ProofGen.Erdos479
