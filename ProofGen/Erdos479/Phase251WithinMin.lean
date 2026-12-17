module

public import ProofGen.Erdos479.Phase237TwistNormalForm
public import ProofGen.Erdos479.Phase237TwistMinFour
public import ProofGen.Erdos479.Phase249OrbitCheap

/-!
# Erdős Problem 479: Phase 251 — the within part's own twist minimum and its excess normal form

## What this file does

`Phase237TwistMinFour` proved the exact twist-class minimum of the whole
`a = 4` statistic over `μ_ℓ`: `isLeast_twistClassFour237` says the minimum of
`chiSqMuL226` over all admissible per-prime unit twists is
`orbitWeightedFour237 + withinRemainderFour237`.  This file separates the two
halves of that minimum for the *within* part alone
(`research/wave9/WALL_WITHIN.md` items W1 and W2):

* `isLeast_twistClassWithinFour251`: the exact minimum of the within part over
  the same twist class is `withinRemainderFour237` (`IsLeast`).  The balanced
  twist `twistUFour237` attains it
  (`withinOrbit_twist_eq_remainderFour237`), and every admissible twist is at
  least that large because `orbit + withinRemainder ≤ χ²(twist)` and the orbit
  part is twist-invariant.
* `withinFourLogFive237_iff_withinExcess251`: `WithinFourLogFive237` is exactly
  the statement that the *canonical excess* `withinExcessFour251 =
  withinOrbit − withinRemainder` over the balanced twist bound is at the
  `(log X)^5` scale.  The defect half is automatic
  (`withinRemainderFourLogFive237`, `∑_ℓ withinRemainderFour237 ≪ X√X/(log X)^5`),
  so the only open content of `WithinFourLogFive237` is the excess.

## Status

`WithinFourLogFive237` (equivalently `WithinExcessLogFive251`, and
`OrbitFourLogFive237`) remains an **open, named** hypothesis; no bound on the
canonical excess is proved here.  The minimum is unconditional finite algebra.
Erdős 479 remains **OPEN**: no infinitude of any `A(k)` is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

set_option linter.style.haveILetI false

set_option linter.unusedVariables false

/-! ## 1. The twist class of the within part and its exact minimum -/

/-- **The within values on the twist class of the `a = 4` statistic:** all
admissible per-prime unit twists `p ↦ u p` (coprime to `2ℓ`) of
`powResidueVal169`, read through the centred squares inside the order classes
of `μ_ℓ` (the first summand of `chiSqMuL226_twist_eq_within_add_orbit237`). -/
noncomputable def twistClassWithinFour251 (X ℓ : ℕ) (k : ℤ) : Set ℝ :=
  { y | ∃ u : ℕ → ℕ, (∀ p, Nat.Coprime (u p) (2 * ℓ)) ∧
      y = ∑ d ∈ ℓ.divisors,
        ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
          (residueCount221 (twistZ220 powResidueVal169 (fun p _ _ => u p))
              X ℓ (4 : ℤ) (E4' ℓ k) v -
            (∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
              residueCount221 (twistZ220 powResidueVal169 (fun p _ _ => u p))
                X ℓ (4 : ℤ) (E4' ℓ k) v) /
              (Nat.totient d : ℝ)) ^ 2 }

/-- **The exact twist-class minimum of the within part alone** (`IsLeast`):
`withinRemainderFour237` is attained on `twistClassWithinFour251`
(by the balanced twist `twistUFour237`, `withinOrbit_twist_eq_remainderFour237`)
and is a lower bound for every admissible twist: orbit + withinRemainder ≤ χ²
(`orbit_add_withinRemainder_le_chiSqMuL226_twist237`), χ² = within + orbit
(`chiSqMuL226_twist_eq_within_add_orbit237`) and the orbit part is
twist-invariant (`orbitWeighted_twist_eq237`), so subtracting the common orbit
gives withinRemainder ≤ within. -/
theorem isLeast_twistClassWithinFour251 {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) :
    IsLeast (twistClassWithinFour251 X ℓ k) (withinRemainderFour237 X ℓ k) := by
  constructor
  · -- attainment: the balanced twist has within part exactly the integer remainder
    have hℓ : 0 < ℓ := hℓp.pos
    have hz : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k), (powResidueVal169 p ℓ (4 : ℤ)) ^ ℓ = 1 :=
      fun p hp => powResidueVal169_four_pow_ell223 hℓp hp
    exact ⟨twistUFour237 hℓ hz, coprime_twistUFour237 hℓ hz,
      (withinOrbit_twist_eq_remainderFour237 (X := X) (k := k) hℓ hz).symm⟩
  · -- lower bound: every admissible twist has within part at least the remainder
    rintro y ⟨u, hu, rfl⟩
    have hℓ : 0 < ℓ := hℓp.pos
    have hsplit :=
      chiSqMuL226_twist_eq_within_add_orbit237 (X := X) (ℓ := ℓ) (k := k) (u := u) hℓ
    rw [orbitWeighted_twist_eq237 (X := X) hℓp k hu] at hsplit
    have hlow :=
      orbit_add_withinRemainder_le_chiSqMuL226_twist237 (X := X) (ℓ := ℓ) hℓp k hu
    linarith

/-! ## 2. The within-only normal form: the canonical excess over the balanced twist -/

/-- **The part of the canonical within aggregate that a twist can remove:**
the canonical within value minus its twist-class minimum
(`isLeast_twistClassWithinFour251`). -/
noncomputable def withinExcessFour251 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  withinOrbitFour237 X ℓ k - withinRemainderFour237 X ℓ k

/-- The integer remainder is nonnegative (a sum of nonnegative class defects;
the defects are natural casts divided by natural casts). -/
theorem withinRemainderFour237_nonneg (X ℓ : ℕ) (k : ℤ) :
    0 ≤ withinRemainderFour237 X ℓ k := by
  unfold withinRemainderFour237
  exact Finset.sum_nonneg fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **The canonical within aggregate is the remainder plus the excess**
(definitional bookkeeping). -/
theorem withinOrbitFour237_eq_remainder_add_excess (X ℓ : ℕ) (k : ℤ) :
    withinOrbitFour237 X ℓ k =
      withinRemainderFour237 X ℓ k + withinExcessFour251 X ℓ k := by
  unfold withinExcessFour251
  ring

/-- **The excess is nonnegative**: the remainder is a lower bound for the within
aggregate (`withinRemainderFour237_le_withinOrbitFour237`).  At `ℓ = 0` both
sides are empty sums, so the statement holds without a positivity hypothesis. -/
theorem withinExcessFour251_nonneg (X ℓ : ℕ) (k : ℤ) :
    0 ≤ withinExcessFour251 X ℓ k := by
  rcases ℓ with _ | ℓ
  · unfold withinExcessFour251 withinOrbitFour237 withinRemainderFour237
    rw [Nat.divisors_zero]
    simp
  · exact sub_nonneg.mpr
      (withinRemainderFour237_le_withinOrbitFour237 (X := X) (k := k) (Nat.succ_pos ℓ))

/-- **The within-only normal form at the `(log X)^5` scale:** the canonical
excess of the within aggregate over its twist minimum is `O(X√X/(log X)^5)`. -/
def WithinExcessLogFive251 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, withinExcessFour251 X ℓ k) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

/-- **The within-only normal form:** `WithinFourLogFive237` holds iff the
canonical excess over the balanced twist bound is at the `(log X)^5` scale.

Forward: the excess is nonnegative and at most the within aggregate, so its sum
is at most the summed within bound.  Backward: `within = remainder + excess`
per level, the defect sum is automatic at the master scale
(`withinRemainderFourLogFive237`, constant `1/2`), and the two bounds add. -/
theorem withinFourLogFive237_iff_withinExcess251 {k : ℤ} :
    WithinFourLogFive237 k ↔ WithinExcessLogFive251 k := by
  constructor
  · rintro ⟨C, hC, X₀, hb⟩
    refine ⟨C, hC, X₀, fun X hX => ?_⟩
    have hle : (∑ ℓ ∈ levelRange169 X, withinExcessFour251 X ℓ k) ≤
        ∑ ℓ ∈ levelRange169 X, withinOrbitFour237 X ℓ k := by
      apply Finset.sum_le_sum
      intro ℓ _
      calc withinExcessFour251 X ℓ k
          = withinOrbitFour237 X ℓ k - withinRemainderFour237 X ℓ k := rfl
        _ ≤ withinOrbitFour237 X ℓ k := by
            linarith [withinRemainderFour237_nonneg X ℓ k]
    exact hle.trans (hb X hX)
  · rintro ⟨C₁, hC₁, X₀₁, hb₁⟩
    obtain ⟨C₂, hC₂, X₀₂, hb₂⟩ := withinRemainderFourLogFive237 k
    refine ⟨C₁ + C₂, by linarith, max X₀₁ X₀₂, fun X hX => ?_⟩
    have hX₁ : X₀₁ ≤ X := (le_max_left _ _).trans hX
    have hX₂ : X₀₂ ≤ X := (le_max_right _ _).trans hX
    have h₁ := hb₁ X hX₁
    have h₂ := hb₂ X hX₂
    have hsplit : (∑ ℓ ∈ levelRange169 X, withinOrbitFour237 X ℓ k) =
        (∑ ℓ ∈ levelRange169 X, withinRemainderFour237 X ℓ k) +
          ∑ ℓ ∈ levelRange169 X, withinExcessFour251 X ℓ k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ℓ _ => withinOrbitFour237_eq_remainder_add_excess X ℓ k
    rw [hsplit]
    calc (∑ ℓ ∈ levelRange169 X, withinRemainderFour237 X ℓ k) +
          ∑ ℓ ∈ levelRange169 X, withinExcessFour251 X ℓ k
        ≤ C₂ * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 +
          C₁ * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 :=
        add_le_add h₂ h₁
      _ = (C₁ + C₂) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by ring

end ProofGen.Erdos479
