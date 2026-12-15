module

public import ProofGen.Erdos479.Phase230WeakFour
public import ProofGen.Erdos479.Phase237OrbitWithin
public import ProofGen.Erdos479.Phase237ChoiceFree

/-!
# Erdős Problem 479: Phase 237 (sub-file) — exact orbit/within split of `FourChiSqLogFive230`

## What this file does

`Phase237OrbitWithin` proved the per-level exact decomposition of the repaired
`a = 4` Pearson statistic over `μ_ℓ`,

```
chiRepFour225 X ℓ k = withinOrbitFour237 X ℓ k + orbitWeightedFour237 X ℓ k,
```

into the centred squares *inside* each unit orbit (order class) and the orbit
aggregate of the class counts against the uniform expectation.  This file
sums that identity over the level range `levelRange169 X` and splits the
Phase 230 hypothesis

```
FourChiSqLogFive230 k :  ∑_ℓ chiRepFour225 X ℓ k ≤ C·X√X/(log X)^5  eventually
```

into its two exact halves (`DISC_G_kummer.md` §5 ranked target 5):

* `WithinFourLogFive237 k`: `∑_ℓ withinOrbitFour237 X ℓ k ≤ C·X√X/(log X)^5`
  eventually (new, named here);
* `OrbitFourLogFive237 k`: the same bound for the orbit aggregate
  (`Phase237OrbitWithin.lean:488`, already named).

The headline is the exact equivalence

```
FourChiSqLogFive230 k ↔ OrbitFourLogFive237 k ∧ WithinFourLogFive237 k.
```

## Direction bookkeeping (correction to the memo's plan sketch)

The memo's plan says the two nonnegativities (`withinOrbitFour237_nonneg`,
`orbitWeightedFour237_nonneg`) are used for the *reverse* direction.  It is the
*forward* direction that needs them: from a bound on the sum
`∑(within + orbit)` one recovers a bound on each summand only because both
summand sums are nonnegative.  The reverse direction is plain addition of the
two bounds, and it does **not** preserve a single constant: the combined
constant is `C_orbit + C_within` (positive since both are).  The forward
direction keeps the constant of `FourChiSqLogFive230` unchanged.

## Consequences

* `fourChiSqLogFive230_iff_orbitFour_and_withinFour237` (the headline);
* `withinFourLogFive237_of_fourChiSqLogFive230`,
  `withinFourLogFive237_of_fourRepChiSq225`: the within half is a consequence
  of `FourChiSqLogFive230` and hence of `FourRepChiSq225`; the orbit half from
  `FourChiSqLogFive230` is the existing `orbitFourLogFive237_of_fourChiSqLogFive230`
  (`Phase237OrbitImplies.lean:131`, not duplicated here);
* `fourRepChiSq225CF_of_orbitK237_and_fourChiSqLogFive230`: the orbit half
  together with the `a = k` orbit aggregate is the choice-free
  `FourRepChiSq225CF` (`Phase237ChoiceFree.lean:425`);
* `weakFour230_of_orbitFour_and_withinFour`: the split pair implies
  `WeakFour230` through `FourChiSqLogFive230` (`Phase230WeakFour.lean:145`);
* `fourChiSqLogFive230_of_fourRepChiSq225CF_and_withinFour`: conversely the
  choice-free pair plus the within half gives `FourChiSqLogFive230`.

## Honesty notes

`WithinFourLogFive237`, `OrbitFourLogFive237`, `FourChiSqLogFive230`,
`FourRepChiSq225`, `FourRepChiSq225CF`, `WeakFour230` are **open, named**
hypotheses; only equivalences and implications between them are proved here.
Erdős 479 remains **OPEN**: no infinitude of any `A(k)` is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. The exact per-level split, summed over the level range -/

/-- **Exact sum identity (Phase 237):** the summed repaired `a = 4` statistic
is the sum of its within-orbit and orbit parts,
`∑_ℓ chiRepFour225 = ∑_ℓ withinOrbitFour237 + ∑_ℓ orbitWeightedFour237`,
by the per-level decomposition
`chiRepFour225_eq_withinOrbitFour_add_orbitWeightedFour237` and
`Finset.sum_add_distrib`. -/
theorem sum_chiRepFour225_eq_within_add_orbit237 (X : ℕ) (k : ℤ) :
    (∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) =
      (∑ ℓ ∈ levelRange169 X, withinOrbitFour237 X ℓ k) +
        ∑ ℓ ∈ levelRange169 X, orbitWeightedFour237 X ℓ k := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ℓ hℓ =>
    chiRepFour225_eq_withinOrbitFour_add_orbitWeightedFour237
      (mem_levelRange169.mp hℓ).2.2.1 k X

/-- **The summed within part is at most the summed statistic:** per level
`withinOrbitFour ≤ chiRepFour` from the exact decomposition and
`orbitWeightedFour237_nonneg`.  (The orbit analogue is
`sum_orbitWeightedFour237_le_sum_chiRepFour225`, `Phase237OrbitImplies.lean:116`.) -/
theorem sum_withinOrbitFour237_le_sum_chiRepFour225 (X : ℕ) (k : ℤ) :
    (∑ ℓ ∈ levelRange169 X, withinOrbitFour237 X ℓ k) ≤
      ∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k := by
  apply Finset.sum_le_sum
  intro ℓ hℓ
  obtain ⟨-, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
  rw [chiRepFour225_eq_withinOrbitFour_add_orbitWeightedFour237 hℓp k X]
  linarith [orbitWeightedFour237_nonneg X ℓ k]

/-! ## 2. The within-orbit half at the `(log X)^5` scale -/

/-- **Within-orbit `a = 4` aggregate at the `(log X)^5` scale (Phase 237;
open/named):** the summed within-orbit part of `chiRepFour225` over the level
range is `O(X√X/(log X)^5)`.  This is the exact residual of
`FourChiSqLogFive230` once the orbit part `OrbitFourLogFive237` is fixed
(the headline equivalence below). -/
def WithinFourLogFive237 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, withinOrbitFour237 X ℓ k) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

/-- Summed within-orbit aggregate is nonnegative (a sum of nonnegative
per-level aggregates). -/
theorem sum_withinOrbitFour237_nonneg (X : ℕ) (k : ℤ) :
    (0 : ℝ) ≤ ∑ ℓ ∈ levelRange169 X, withinOrbitFour237 X ℓ k :=
  Finset.sum_nonneg fun ℓ _ => withinOrbitFour237_nonneg X ℓ k

/-- **`FourChiSqLogFive230 → WithinFourLogFive237` (Phase 237):** the summed
χ² bound dominates the within part
(`sum_withinOrbitFour237_le_sum_chiRepFour225`), same constant and threshold. -/
theorem withinFourLogFive237_of_fourChiSqLogFive230 {k : ℤ}
    (h : FourChiSqLogFive230 k) : WithinFourLogFive237 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  exact ⟨C, hC, X₀, fun X hX =>
    (sum_withinOrbitFour237_le_sum_chiRepFour225 X k).trans (hb X hX)⟩

/-- **`FourRepChiSq225 → WithinFourLogFive237` (Phase 237):** through
`FourChiSqLogFive230_of_fourRepChiSq225` (monotonicity in the log power). -/
theorem withinFourLogFive237_of_fourRepChiSq225 {k : ℤ}
    (h : FourRepChiSq225 k) : WithinFourLogFive237 k :=
  withinFourLogFive237_of_fourChiSqLogFive230 (FourChiSqLogFive230_of_fourRepChiSq225 h)

/-! ## 3. Reassembly: the exact iff -/

/-- **The two halves reassemble into `FourChiSqLogFive230`:** the summed
within and orbit bounds add up (constant `C_orbit + C_within`, threshold
`max X₀_orbit X₀_within`) using the exact sum identity. -/
theorem fourChiSqLogFive230_of_orbitFour_and_withinFour {k : ℤ}
    (ho : OrbitFourLogFive237 k) (hw : WithinFourLogFive237 k) :
    FourChiSqLogFive230 k := by
  obtain ⟨C₁, hC₁, X₀₁, hb₁⟩ := ho
  obtain ⟨C₂, hC₂, X₀₂, hb₂⟩ := hw
  refine ⟨C₁ + C₂, by linarith, max X₀₁ X₀₂, fun X hX => ?_⟩
  have hX₁ : X₀₁ ≤ X := (le_max_left _ _).trans hX
  have hX₂ : X₀₂ ≤ X := (le_max_right _ _).trans hX
  have h₁ := hb₁ X hX₁
  have h₂ := hb₂ X hX₂
  rw [sum_chiRepFour225_eq_within_add_orbit237]
  calc (∑ ℓ ∈ levelRange169 X, withinOrbitFour237 X ℓ k) +
        (∑ ℓ ∈ levelRange169 X, orbitWeightedFour237 X ℓ k)
      ≤ C₂ * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 +
        C₁ * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 :=
        add_le_add h₂ h₁
    _ = (C₁ + C₂) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
        ring

/-- **Exact orbit/within split of `FourChiSqLogFive230` (Phase 237; the
memo's ranked target 5):** the summed `a = 4` χ² bound at the `(log X)^5`
scale holds iff both its orbit aggregate and its within-orbit aggregate are
bounded at that scale.  Forward: nonnegativity of the two parts splits the
bound (same constant).  Reverse: the two bounds add (constant
`C_orbit + C_within`). -/
theorem fourChiSqLogFive230_iff_orbitFour_and_withinFour237 (k : ℤ) :
    FourChiSqLogFive230 k ↔ OrbitFourLogFive237 k ∧ WithinFourLogFive237 k :=
  ⟨fun h => ⟨orbitFourLogFive237_of_fourChiSqLogFive230 h,
      withinFourLogFive237_of_fourChiSqLogFive230 h⟩,
    fun h => fourChiSqLogFive230_of_orbitFour_and_withinFour h.1 h.2⟩

/-! ## 4. Consequences -/

/-- **The orbit half plus the `a = k` orbit aggregate is the choice-free
form:** `OrbitKLogFive237 k → FourChiSqLogFive230 k → FourRepChiSq225CF k`
(`FourRepChiSq225CF = OrbitKLogFive237 ∧ OrbitFourLogFive237`,
`Phase237ChoiceFree.lean:425`). -/
theorem fourRepChiSq225CF_of_orbitK237_and_fourChiSqLogFive230 {k : ℤ}
    (hK : OrbitKLogFive237 k) (h4 : FourChiSqLogFive230 k) : FourRepChiSq225CF k :=
  (fourRepChiSq225CF_iff_orbitPair237 k).mpr
    ⟨hK, orbitFourLogFive237_of_fourChiSqLogFive230 h4⟩

/-- **The choice-free form plus the within half gives `FourChiSqLogFive230`:**
projecting the orbit half of `FourRepChiSq225CF` and reassembling with
`WithinFourLogFive237`. -/
theorem fourChiSqLogFive230_of_fourRepChiSq225CF_and_withinFour {k : ℤ}
    (hCF : FourRepChiSq225CF k) (hw : WithinFourLogFive237 k) :
    FourChiSqLogFive230 k :=
  fourChiSqLogFive230_of_orbitFour_and_withinFour hCF.2 hw

/-- **The split pair implies `WeakFour230`:** through `FourChiSqLogFive230`
and the Cauchy–Schwarz weakening `WeakFour230_of_fourChiSqLogFive230`
(`Phase230WeakFour.lean:199`). -/
theorem weakFour230_of_orbitFour_and_withinFour {k : ℤ}
    (ho : OrbitFourLogFive237 k) (hw : WithinFourLogFive237 k) :
    WeakFour230 k :=
  WeakFour230_of_fourChiSqLogFive230 (fourChiSqLogFive230_of_orbitFour_and_withinFour ho hw)

end ProofGen.Erdos479
