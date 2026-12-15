module

public import ProofGen.Erdos479.Phase237OrbitWithin
public import ProofGen.Erdos479.Phase230WeakFour
public import ProofGen.Erdos479.Phase229WeakKummer

/-!
# Erdős Problem 479: Phase 237 (sub-file) — the orbit-only route is implied by the χ² route

## What this file does

`Phase237OrbitWithin` split the Kummer Pearson statistic into an inside-orbit part and an
orbit-count part,

```
χ² = withinOrbit + orbitWeighted,        chiRepFour = withinOrbitFour + orbitWeightedFour,
```

and named the orbit-only terminal hypotheses `OrbitKLogFive237`, `OrbitFourLogFive237`
(the summed orbit parts are `O(X√X/(log X)^5)`) together with

```
OrbitKLogFive237 k ∧ OrbitFourLogFive237 k → KummerSignedRemainder220 k   (k ≠ 0).
```

This file proves the directions that identify the orbit route as *weaker* than the
χ²-type routes already named in the tree.

* `sum_orbitWeighted237_le_sum_chiSq221`,
  `sum_orbitWeightedFour237_le_sum_chiRepFour225`: summed per-level comparisons
  `orbitWeighted ≤ χ²`, `orbitWeightedFour ≤ chiRepFour`.  Per level they are the exact
  decomposition plus nonnegativity of the within part (the same per-level content as
  `orbitWeighted237_le_chiSq221`, Phase237TwistNormalForm:236, inlined here so that this
  file depends only on tracked modules).
* `orbitFourLogFive237_of_fourChiSqLogFive230`: `FourChiSqLogFive230 k →
  OrbitFourLogFive237 k` (Phase230WeakFour's summed `a = 4` χ² at the `(log X)^5`
  scale).  No `k ≠ 0` is needed on this side: `(powResidueVal169 p ℓ 4)^(2ℓ) = 1` on
  `M4` AP primes holds for every `k` (`powResidueVal169_pow_four221`), so the theorem
  is stated in its strongest hypothesis-free-in-`k` form.
* `orbitKLogFive237_of_summedChiSqLogFive237`: a summed `a = k` χ² bound at the
  `(log X)^5` scale implies `OrbitKLogFive237 k` (`k ≠ 0`, needed for
  `(powResidueVal169 p ℓ k)^(2ℓ) = 1` on the `Mk` AP finset via
  `powResidueVal169_pow_mk221`).
* `orbitKLogFive237_of_summedChiSqK229`: in particular the old `X·log X`-scale
  `SummedChiSqK229` input (Phase229WeakKummer) suffices, since
  `X·log X ≤ X√X/(log X)^5` eventually (`scale228_le_logFive237`, from
  `(log X)^6 ≤ √X`).
* `orbitKLogFive237_of_weakK229`: hence `WeakK229 k → OrbitKLogFive237 k`.
* `orbitPair237_of_chiSqInputs`, `kummerSignedRemainder220_of_chiSqInputs237` and
  `kummerSignedRemainder220_of_mixedWeak229_viaOrbit237`: the old χ² inputs
  (`SummedChiSqK229 k` resp. `MixedWeak229 k`, together with `FourChiSqLogFive230 k`)
  imply `KummerSignedRemainder220 k` through the orbit package
  (`kummerSignedRemainder220_of_orbit`).

## Honesty notes

`OrbitKLogFive237`, `OrbitFourLogFive237`, `FourChiSqLogFive230`, `SummedChiSqK229`,
`WeakK229`, `MixedWeak229` and `KummerSignedRemainder220` are all **open, named**
hypotheses; only implications between them are proved here.  Erdős 479 remains
**OPEN**: no infinitude of any `A(k)` is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. The scale comparison `X·log X ≤ X√X/(log X)⁵` -/

/-- **Scale comparison (Phase 237):** `scale228 X = X·log X` is dominated by
`X√X/(log X)^5` eventually.  From `(log X)^6 ≤ √X` (`eventually_log_pow_le_sqrt172`
at `n = 6`, `ε' = 1`) and `1 ≤ log X`: `log X ≤ √X/(log X)^5` after multiplying by
`(log X)^5 > 0`. -/
theorem scale228_le_logFive237 :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, scale228 X ≤
      (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
  obtain ⟨X₂, hX₂⟩ := eventually_log_pow_le_sqrt172 (n := 6) (by norm_num)
    (ε' := 1) (by norm_num)
  refine ⟨max X₂ 3, fun X hX => ?_⟩
  have hX₂X : X₂ ≤ X := (le_max_left _ _).trans hX
  obtain ⟨hlog1, h6⟩ := hX₂ X hX₂X
  have h6' : (Real.log (X : ℝ)) ^ 6 ≤ Real.sqrt (X : ℝ) := by simpa using h6
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  unfold scale228
  rw [show (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 =
      (X : ℝ) * (Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) by ring]
  have hlog : Real.log (X : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
    rw [le_div_iff₀ (pow_pos hLpos 5)]
    calc Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ 5 = (Real.log (X : ℝ)) ^ 6 := by ring
      _ ≤ Real.sqrt (X : ℝ) := h6'
  exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg X)

/-! ## 2. Summed per-level comparisons `orbit ≤ χ²` -/

/-- **The summed `a = k` orbit part is at most the summed `a = k` χ²**
(`k ≠ 0`): per level `ℓ ∈ levelRange169 X`, `orbitWeighted237 ≤ chiSq221` from the
exact decomposition `chiSq221_eq_withinOrbit_add_orbitWeighted237` and
`withinOrbit237_nonneg`; the root-of-unity hypothesis is
`powResidueVal169_pow_mk221`. -/
theorem sum_orbitWeighted237_le_sum_chiSq221 {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    (∑ ℓ ∈ levelRange169 X, orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      ∑ ℓ ∈ levelRange169 X, chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) := by
  apply Finset.sum_le_sum
  intro ℓ hℓ
  obtain ⟨-, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
  have hℓ0 : 0 < ℓ := by
    have := hℓp.two_le
    omega
  rw [chiSq221_eq_withinOrbit_add_orbitWeighted237 hℓ0
    (fun p hp => powResidueVal169_pow_mk221 hℓp hk hp)]
  linarith [withinOrbit237_nonneg powResidueVal169 X ℓ k (Ek' ℓ k)]

/-- **The summed `a = 4` orbit part is at most the summed repaired `a = 4` χ²**:
per level `orbitWeightedFour237 ≤ chiRepFour225` from the exact decomposition
`chiRepFour225_eq_withinOrbitFour_add_orbitWeightedFour237` and
`withinOrbitFour237_nonneg`. -/
theorem sum_orbitWeightedFour237_le_sum_chiRepFour225 (X : ℕ) (k : ℤ) :
    (∑ ℓ ∈ levelRange169 X, orbitWeightedFour237 X ℓ k) ≤
      ∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k := by
  apply Finset.sum_le_sum
  intro ℓ hℓ
  obtain ⟨-, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
  rw [chiRepFour225_eq_withinOrbitFour_add_orbitWeightedFour237 hℓp k X]
  linarith [withinOrbitFour237_nonneg X ℓ k]

/-! ## 3. `OrbitFourLogFive237` from `FourChiSqLogFive230` -/

/-- **`FourChiSqLogFive230 k → OrbitFourLogFive237 k` (Phase 237):** the summed
`a = 4` χ² bound at the `(log X)^5` scale dominates the summed orbit part
(`sum_orbitWeightedFour237_le_sum_chiRepFour225`), same constant and threshold.
No `k ≠ 0` is needed (the `a = 4` root-of-unity condition holds for every `k`). -/
theorem orbitFourLogFive237_of_fourChiSqLogFive230 {k : ℤ}
    (h : FourChiSqLogFive230 k) : OrbitFourLogFive237 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  exact ⟨C, hC, X₀, fun X hX =>
    (sum_orbitWeightedFour237_le_sum_chiRepFour225 X k).trans (hb X hX)⟩

/-! ## 4. `OrbitKLogFive237` from summed `a = k` χ² bounds -/

/-- **Summed `a = k` χ² at the `(log X)^5` scale → `OrbitKLogFive237 k`**
(`k ≠ 0`): `sum_orbitWeighted237_le_sum_chiSq221` under the hypothesis, same
constant and threshold. -/
theorem orbitKLogFive237_of_summedChiSqLogFive237 {k : ℤ} (hk : k ≠ 0)
    (h : ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ levelRange169 X, chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
        C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) :
    OrbitKLogFive237 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  exact ⟨C, hC, X₀, fun X hX =>
    (sum_orbitWeighted237_le_sum_chiSq221 hk X).trans (hb X hX)⟩

/-- **`SummedChiSqK229 k → OrbitKLogFive237 k` (`k ≠ 0`):** the old summed χ² input
at the `X·log X` scale suffices at the larger `X√X/(log X)^5` orbit scale
(`scale228_le_logFive237`), same constant `C`, threshold `max X₀ X₁`. -/
theorem orbitKLogFive237_of_summedChiSqK229 {k : ℤ} (hk : k ≠ 0)
    (h : SummedChiSqK229 k) : OrbitKLogFive237 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  obtain ⟨X₁, hX₁⟩ := scale228_le_logFive237
  refine ⟨C, hC, max X₀ X₁, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX₁X : X₁ ≤ X := (le_max_right _ _).trans hX
  calc (∑ ℓ ∈ levelRange169 X, orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k))
      ≤ ∑ ℓ ∈ levelRange169 X, chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) :=
        sum_orbitWeighted237_le_sum_chiSq221 hk X
    _ ≤ C * scale228 X := hb X hX₀
    _ ≤ C * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5) :=
        mul_le_mul_of_nonneg_left (hX₁ X hX₁X) hC.le
    _ = C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by ring

/-- **`WeakK229 k → OrbitKLogFive237 k` (`k ≠ 0`):** through
`SummedChiSqK229_of_weakK229` and `orbitKLogFive237_of_summedChiSqK229`. -/
theorem orbitKLogFive237_of_weakK229 {k : ℤ} (hk : k ≠ 0)
    (h : WeakK229 k) : OrbitKLogFive237 k :=
  orbitKLogFive237_of_summedChiSqK229 hk (SummedChiSqK229_of_weakK229 hk h)

/-! ## 5. Capstones: old χ² inputs imply `KummerSignedRemainder220` through the orbit package -/

/-- **The orbit pair from χ²-type inputs (Phase 237):** `SummedChiSqK229 k` gives the
`a = k` orbit aggregate and `FourChiSqLogFive230 k` the `a = 4` one (`k ≠ 0`). -/
theorem orbitPair237_of_chiSqInputs {k : ℤ} (hk : k ≠ 0)
    (hK : SummedChiSqK229 k) (h4 : FourChiSqLogFive230 k) :
    OrbitKLogFive237 k ∧ OrbitFourLogFive237 k :=
  ⟨orbitKLogFive237_of_summedChiSqK229 hk hK,
    orbitFourLogFive237_of_fourChiSqLogFive230 h4⟩

/-- **Old χ² inputs → `KummerSignedRemainder220` through the orbit package
(Phase 237):** `SummedChiSqK229 k` and `FourChiSqLogFive230 k` imply
`KummerSignedRemainder220 k` (`k ≠ 0`) via `orbitPair237_of_chiSqInputs` and
`kummerSignedRemainder220_of_orbit`. -/
theorem kummerSignedRemainder220_of_chiSqInputs237 {k : ℤ} (hk : k ≠ 0)
    (hK : SummedChiSqK229 k) (h4 : FourChiSqLogFive230 k) :
    KummerSignedRemainder220 k :=
  kummerSignedRemainder220_of_orbit hk (orbitPair237_of_chiSqInputs hk hK h4)

/-- **`MixedWeak229 k → KummerSignedRemainder220 k` through the orbit package
(Phase 237; re-derivation of an existing conclusion by a new route):**
`WeakK229 k → SummedChiSqK229 k` (`k ≠ 0`) and
`FourRepChiSq225 k → FourChiSqLogFive230 k`, then
`kummerSignedRemainder220_of_chiSqInputs237`. -/
theorem kummerSignedRemainder220_of_mixedWeak229_viaOrbit237 {k : ℤ} (hk : k ≠ 0)
    (h : MixedWeak229 k) : KummerSignedRemainder220 k :=
  kummerSignedRemainder220_of_chiSqInputs237 hk
    (SummedChiSqK229_of_weakK229 hk h.1)
    (FourChiSqLogFive230_of_fourRepChiSq225 h.2)

end ProofGen.Erdos479

