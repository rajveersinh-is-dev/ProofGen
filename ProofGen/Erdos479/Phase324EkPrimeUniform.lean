module

public import ProofGen.Erdos479.Phase302ExceptionEmpty
public import ProofGen.Erdos479.Phase97ExplicitConductor
public import Mathlib.Data.Nat.MaxPrimeFac

/-!
# Erdős Problem 479: Phase 324 — the `Ek'` exception conjunct without the BV restriction

Phase 291 bounded the `Mk` exceptional split count
`#(split(Mk ℓ k) ∩ Ek' ℓ k)` by `(4 + ω(k)) · X / (ℓ² log X)` only on the
bounded range `ℓ ≤ levelCut172 X`, and Phase 302 showed the intersection is
*empty* when `maxPrimeFac k.natAbs < ℓ`.

This phase discharges the `Ek'` exception conjunct **uniformly in `ℓ`**
(no bounded-range restriction): for `k ≠ 0`, `X ≥ 3` and a prime `3 ≤ ℓ`,

`#(split(Mk ℓ k) ∩ Ek' ℓ k) ≤ (2 + ω(k)) · (maxPrimeFac k.natAbs)² · X / (ℓ² log X)`

where `ω(k) = k.natAbs.primeFactors.card`. The argument splits on
`ℓ ≤ maxPrimeFac k.natAbs`:

* if yes, `#(split ∩ Ek') ≤ #Ek' ≤ 2 + ω(k)` (`Ek'_subset`,
  `card_Ek'_le`) while the scale factor
  `(maxPrimeFac k.natAbs)² · X / (ℓ² log X)` is `≥ 1`, because
  `ℓ² ≤ (maxPrimeFac k.natAbs)²` and `log X ≤ X`;
* if no, the intersection is empty (Phase 302), so the left side is `0`.

The AP and Kummer terms of the per-level deviation remain open, and **no
infinitude of `A(k)` follows** from this bound. Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-- **The `Ek'` exception conjunct, uniformly in `ℓ` (Phase 324).**  For
`k ≠ 0`, `X ≥ 3` and a prime `3 ≤ ℓ`, the `Mk` exceptional split count is at
most `(2 + ω(k)) · (maxPrimeFac k.natAbs)² · X / (ℓ² log X)`, with no
bounded-range restriction on `ℓ`. -/
theorem card_splitPrimesLe_inter_Ek'_le_all {k : ℤ} (hk : k ≠ 0) :
    ∀ X : ℕ, 3 ≤ X → ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      ((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ) ≤
        (((2 + k.natAbs.primeFactors.card) * (Nat.maxPrimeFac k.natAbs) ^ 2 : ℕ) : ℝ)
          * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) := by
  intro X hX ℓ hℓ h3
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.pos
  have hden : (0 : ℝ) < (ℓ : ℝ) ^ 2 * Real.log (X : ℝ) :=
    mul_pos (pow_pos hℓpos 2) hlogpos
  by_cases h : ℓ ≤ Nat.maxPrimeFac k.natAbs
  · -- Bounded-scale case: `#(split ∩ Ek') ≤ #Ek' ≤ 2 + ω(k)`, and the
    -- scale factor is `≥ 1`.
    have hcard_nat : (splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card ≤
        2 + k.natAbs.primeFactors.card :=
      le_trans
        (Finset.card_le_card
          (Finset.inter_subset_right :
            splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k ⊆ Ek' ℓ k))
        (card_Ek'_le hℓ hk)
    have hcard : ((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ) ≤
        ((2 + k.natAbs.primeFactors.card : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    -- Scale: `1 ≤ L² X / (ℓ² log X)` with `L = maxPrimeFac k.natAbs`.
    have hLge : (ℓ : ℝ) ≤ (Nat.maxPrimeFac k.natAbs : ℝ) := by exact_mod_cast h
    have hlogX : Real.log (X : ℝ) ≤ (X : ℝ) := by
      have hsub := Real.log_le_sub_one_of_pos hXpos
      linarith
    have hsq : (ℓ : ℝ) ^ 2 ≤ (Nat.maxPrimeFac k.natAbs : ℝ) ^ 2 :=
      pow_le_pow_left₀ hℓpos.le hLge 2
    have hkey : (ℓ : ℝ) ^ 2 * Real.log (X : ℝ) ≤
        (Nat.maxPrimeFac k.natAbs : ℝ) ^ 2 * (X : ℝ) :=
      mul_le_mul hsq hlogX hlogpos.le (by positivity)
    have hscale : (1 : ℝ) ≤
        (Nat.maxPrimeFac k.natAbs : ℝ) ^ 2 * (X : ℝ) /
          ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) :=
      (le_div_iff₀ hden).mpr (by simpa using hkey)
    have hC : (0 : ℝ) ≤ ((2 + k.natAbs.primeFactors.card : ℕ) : ℝ) := by positivity
    calc ((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)
        ≤ ((2 + k.natAbs.primeFactors.card : ℕ) : ℝ) := hcard
      _ = ((2 + k.natAbs.primeFactors.card : ℕ) : ℝ) * 1 := by ring
      _ ≤ ((2 + k.natAbs.primeFactors.card : ℕ) : ℝ) *
            ((Nat.maxPrimeFac k.natAbs : ℝ) ^ 2 * (X : ℝ) /
              ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_left hscale hC
      _ = (((2 + k.natAbs.primeFactors.card) * (Nat.maxPrimeFac k.natAbs) ^ 2 : ℕ) : ℝ)
            * (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) := by
          push_cast
          ring
  · -- Empty case: `maxPrimeFac k.natAbs < ℓ`, so the intersection is empty.
    have hlt : Nat.maxPrimeFac k.natAbs < ℓ := Nat.lt_of_not_le h
    rw [card_splitPrimesLe_inter_Ek'_eq_zero_of_maxPrimeFac_lt hℓ h3 hk hlt X]
    have hnum : (0 : ℝ) ≤
        (((2 + k.natAbs.primeFactors.card) * (Nat.maxPrimeFac k.natAbs) ^ 2 : ℕ) : ℝ)
          * (X : ℝ) := by positivity
    exact div_nonneg hnum hden.le

end ProofGen.Erdos479
