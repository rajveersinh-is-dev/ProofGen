module

public import ProofGen.Erdos479.Phase211TDependentZones
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Erdős Problem 479: Phase 213 — exact per-zone cancellation bookkeeping on `[1/2, 1] × [3/4, 1]`

Phase 211 proved the exact weighted identity (FTC applied to `W·A`, with
`w(x) = x^{-σ-1}`, `W(x) = x^{-σ}`,
`A(x) = Ashift211 σ t x = (σ·sin θ - t·cos θ + t)/t`, `θ = t·log x`, and
bracket `B(x) = σ·cos θ + t·sin θ`):

`∫_{x₁}^{x₂} w·B dx = W(x₂)A(x₂) - W(x₁)A(x₁) + σ·∫_{x₁}^{x₂} w·A dx`

(`weighted_integral_eq211`). This file sums that exact identity over the
contiguous period zones `[zoneLo211 t j, zoneLo211 t (j+1)]` — so the
boundary terms telescope — and extracts the honest lower bound the exact
bookkeeping delivers, instead of the uniform per-zone brackets of
Phase 211 Section 4.

## Sign correction to the brief

The brief writes the telescoped identity with `- σ·∫ w·A`. With `A` the
shifted antiderivative of Phase 211 the FTC sign is unambiguously `+`:
`(W·A)' = w·B - σ·w·A`, hence `∫ w·B = [W·A] + σ·∫ w·A`. We prove the
identity as it is true (`telescoped_identity213`, `+ σ` term); the
lower-bound bookkeeping below uses the proved sign.

## What is proved

* **Telescoping (Section 1).** The zone boundary terms sum telescopically
  (`sum_zone_boundary_telescope213`), the zone integrals sum to the full
  integral (`sum_zone_integrals213`), and combining them gives
  `telescoped_identity213_zones`; the arbitrary-endpoint form is
  `telescoped_identity213`.
* **Exact lower bound (Section 2).** With `|A| ≤ 4` (Phase 211), the
  boundary term at `X` is `≥ -4·X^{-σ}` (the term at `1` vanishes exactly,
  `A(1) = 0`), and `σ·∫₁^X w·A ≥ -4σ·∫₁^X w = -4(1 - X^{-σ})`. The two
  `X^{-σ}` contributions cancel exactly, giving the uniform bound
  `∫₁^X w·B ≥ -4` for every `X ≥ 1` — in particular the brief's crude
  `≥ -(8 + 4σ)` (finite form `zone_exact_lower_finite213`, improper form
  `zone_exact_lower213` in Section 3). This is **negative**: the exact
  bookkeeping, closed with absolute bounds on `A`, certifies no positivity.
* **Pair/gap decomposition (Section 4).** The pair-part of `Re η` is the
  integral of `w·B` over the pair intervals `[2k+1, 2k+2]` (Phase 208's
  integral form, linked here by `re_etaPair_eq213`), *not* over the full
  line. Over `[1, 2K+1]` the exact algebraic decomposition
  `pairSum = (full + alternating)/2` holds (`pair_decomp213`), where
  `alternating = Σₖ (pairₖ - gapₖ)` is the unit-block alternating sum
  (the gaps `[2k+2, 2k+3]` enter with a minus sign). Bounding the
  alternating sum by absolute values loses all sign information:
  `|alternating| ≤ 3` (`alt_bound213`), so the certified pair lower bound
  is `(1/2)(-4) + (1/2)(-3) = -7/2 < 0`
  (`exact_bookkeeping_negative213`, stated at `t = 3/4`).

## Honest conclusion

The exact telescoping identity is proved, but every route that closes it
with absolute-value bounds (`|A| ≤ 4`, `|B| ≤ 3/2` on unit blocks) yields a
**negative** certified lower bound (`-7/2` at `t = 3/4`). This does not
assert that `Re η(s)` is negative — numerically it is `≈ 0.6` on this
strip (Phase 211, Section 4). A positive certificate needs the true signs
of the block integrals (in particular of `σ·∫ w·A` over zones, where the
shifted antiderivative has definite sign on most of each period), not
absolute bounds. No positive `c` on `[3/4, 1]` is claimed here.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

noncomputable section

/-! ## 0. Notation and integrability helpers -/

/-- Boundary function `W(x)·A(x) = x^{-σ}·Ashift211 σ t x` whose zone
differences telescope. -/
def WA213 (σ t x : ℝ) : ℝ := x ^ (-σ) * Ashift211 σ t x

/-- `WA213` vanishes at `x = 1` (the shifted antiderivative vanishes at
`θ = 0`). -/
theorem WA213_one {σ t : ℝ} (ht : t ≠ 0) : WA213 σ t 1 = 0 := by
  rw [WA213, Ashift211_one ht, mul_zero]

/-- The weighted bracket integrand is interval integrable on `[a, b]`
for `0 < a ≤ b` (continuity from Phase 211). -/
theorem intervalIntegrable_wB213 {σ t a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => x ^ (-σ - 1) *
      (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)))
      volume a b :=
  ((continuousOn_rpow211 ha).mul (continuousOn_bracket211 (σ := σ) (t := t) ha)).intervalIntegrable_of_Icc hab

/-- The weighted antiderivative integrand is interval integrable on
`[a, b]` for `0 < a ≤ b`. -/
theorem intervalIntegrable_wA213 {σ t a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => x ^ (-σ - 1) * Ashift211 σ t x) volume a b :=
  ((continuousOn_rpow211 ha).mul (continuousOn_Ashift211 (σ := σ) (t := t) ha)).intervalIntegrable_of_Icc hab

/-- The weight `x^{-σ-1}` is interval integrable on `[a, b]` for
`0 < a ≤ b`. -/
theorem intervalIntegrable_w213 {σ a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => x ^ (-σ - 1)) volume a b :=
  (continuousOn_rpow211 ha).intervalIntegrable_of_Icc hab

/-! ## 1. Telescoping over the contiguous period zones -/

/-- Zone left endpoints at natural indices are `≥ 1` (for `t > 0`):
`zoneLo211 t N = exp(2πN/t) ≥ exp 0 = 1`. -/
theorem zoneLo_nat_ge_one213 {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (1 : ℝ) ≤ zoneLo211 t (N : ℤ) := by
  rw [zoneLo211, ← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  apply div_nonneg _ ht.le
  positivity

/-- **Zone integrals sum to the full integral:** for any integrand
interval-integrable on every `[a, b]` with `0 < a ≤ b`, the sum of the
integrals over the first `N` period zones `j = 0, …, N-1` equals the
integral over `[1, zoneLo211 t N]` (the zones are contiguous and
`zoneLo211 t 0 = 1`). -/
theorem sum_zone_integrals213 {f : ℝ → ℝ}
    (hf : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable f volume a b)
    {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      ∫ x in zoneLo211 t (j : ℤ)..zoneLo211 t ((j : ℤ) + 1), f x) =
      ∫ x in (1 : ℝ)..zoneLo211 t (N : ℤ), f x := by
  induction N with
  | zero => simp [zoneLo211]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hcast : (((N + 1 : ℕ)) : ℤ) = (N : ℤ) + 1 := by push_cast; ring
      rw [hcast]
      have h1 : (1 : ℝ) ≤ zoneLo211 t (N : ℤ) := zoneLo_nat_ge_one213 ht N
      exact intervalIntegral.integral_add_adjacent_intervals
        (hf 1 _ zero_lt_one h1)
        (hf _ _ (zoneLo211_pos t (N : ℤ)) (zoneLo211_lt_zoneLo_succ ht (N : ℤ)).le)

/-- **Boundary terms telescope:** the sum over the first `N` zones of
the Phase 211 per-zone boundary terms
`A(zoneLo j)·(W(zoneLo (j+1)) - W(zoneLo j))` collapses to the single
difference `WA(zoneLo N) - WA(1)`, using `A(zoneLo (j+1)) = A(zoneLo j)`
(`Ashift211_zoneLo_succ`). -/
theorem sum_zone_boundary_telescope213 {σ t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ j ∈ Finset.range N, Ashift211 σ t (zoneLo211 t (j : ℤ)) *
      ((zoneLo211 t ((j : ℤ) + 1)) ^ (-σ) - (zoneLo211 t (j : ℤ)) ^ (-σ))) =
      WA213 σ t (zoneLo211 t (N : ℤ)) - WA213 σ t 1 := by
  have hterm : ∀ j : ℕ, Ashift211 σ t (zoneLo211 t (j : ℤ)) *
        ((zoneLo211 t ((j : ℤ) + 1)) ^ (-σ) - (zoneLo211 t (j : ℤ)) ^ (-σ)) =
      WA213 σ t (zoneLo211 t ((j : ℤ) + 1)) - WA213 σ t (zoneLo211 t (j : ℤ)) := by
    intro j
    rw [WA213, WA213, Ashift211_zoneLo_succ ht (j : ℤ)]
    ring
  induction N with
  | zero =>
      simp [WA213_one ht.ne', zoneLo211]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, hterm N]
      have hcast : (((N + 1 : ℕ)) : ℤ) = (N : ℤ) + 1 := by push_cast; ring
      rw [hcast]
      ring

/-- **Telescoped identity over the first `N` zones:** summing Phase 211's
exact per-zone formula (`zone_integral_eq211`) over `j = 0, …, N-1`, the
boundary terms telescope to `WA(zoneLo N) - WA(1)`. -/
theorem telescoped_identity213_zones {σ t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∫ x in (1 : ℝ)..zoneLo211 t (N : ℤ), x ^ (-σ - 1) *
        (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x))) =
      WA213 σ t (zoneLo211 t (N : ℤ)) - WA213 σ t 1 +
        σ * (∫ x in (1 : ℝ)..zoneLo211 t (N : ℤ),
          x ^ (-σ - 1) * Ashift211 σ t x) := by
  have hwB : ∀ a b : ℝ, 0 < a → a ≤ b →
      IntervalIntegrable (fun x : ℝ => x ^ (-σ - 1) *
        (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)))
        volume a b :=
    fun a b ha hab => intervalIntegrable_wB213 ha hab
  have hwA : ∀ a b : ℝ, 0 < a → a ≤ b →
      IntervalIntegrable (fun x : ℝ => x ^ (-σ - 1) * Ashift211 σ t x) volume a b :=
    fun a b ha hab => intervalIntegrable_wA213 ha hab
  calc (∫ x in (1 : ℝ)..zoneLo211 t (N : ℤ), x ^ (-σ - 1) *
          (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)))
      = ∑ j ∈ Finset.range N, ∫ x in zoneLo211 t (j : ℤ)..zoneLo211 t ((j : ℤ) + 1),
          x ^ (-σ - 1) * (σ * Real.cos (t * Real.log x) +
            t * Real.sin (t * Real.log x)) :=
        (sum_zone_integrals213 hwB ht N).symm
    _ = ∑ j ∈ Finset.range N, (Ashift211 σ t (zoneLo211 t (j : ℤ)) *
          ((zoneLo211 t ((j : ℤ) + 1)) ^ (-σ) - (zoneLo211 t (j : ℤ)) ^ (-σ)) +
          σ * (∫ x in zoneLo211 t (j : ℤ)..zoneLo211 t ((j : ℤ) + 1),
            x ^ (-σ - 1) * Ashift211 σ t x)) := by
        apply Finset.sum_congr rfl
        intro j _
        exact zone_integral_eq211 ht (j : ℤ)
    _ = (∑ j ∈ Finset.range N, Ashift211 σ t (zoneLo211 t (j : ℤ)) *
          ((zoneLo211 t ((j : ℤ) + 1)) ^ (-σ) - (zoneLo211 t (j : ℤ)) ^ (-σ))) +
          σ * (∑ j ∈ Finset.range N, ∫ x in zoneLo211 t (j : ℤ)..zoneLo211 t ((j : ℤ) + 1),
            x ^ (-σ - 1) * Ashift211 σ t x) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (WA213 σ t (zoneLo211 t (N : ℤ)) - WA213 σ t 1) +
          σ * (∫ x in (1 : ℝ)..zoneLo211 t (N : ℤ),
            x ^ (-σ - 1) * Ashift211 σ t x) := by
        rw [sum_zone_boundary_telescope213 ht N, sum_zone_integrals213 hwA ht N]
    _ = WA213 σ t (zoneLo211 t (N : ℤ)) - WA213 σ t 1 +
          σ * (∫ x in (1 : ℝ)..zoneLo211 t (N : ℤ),
            x ^ (-σ - 1) * Ashift211 σ t x) := by ring

/-- **Telescoped identity (arbitrary endpoint `X ≥ 1`):**
`∫₁^X w·B = W(X)A(X) - W(1)A(1) + σ·∫₁^X w·A`, with `W(x) = x^{-σ}` and
`A = Ashift211`. This is Phase 211's `weighted_integral_eq211` read as
the telescoped sum over zones (cf. `telescoped_identity213_zones`); the
`+ σ` sign is the FTC sign (see the module docstring). -/
theorem telescoped_identity213 {σ t X : ℝ} (ht : 0 < t) (hX : (1 : ℝ) ≤ X) :
    (∫ x in (1 : ℝ)..X, x ^ (-σ - 1) *
        (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x))) =
      X ^ (-σ) * Ashift211 σ t X - (1 : ℝ) ^ (-σ) * Ashift211 σ t 1 +
        σ * (∫ x in (1 : ℝ)..X, x ^ (-σ - 1) * Ashift211 σ t x) :=
  weighted_integral_eq211 ht zero_lt_one hX

/-! ## 2. The exact lower bound on finite intervals -/

/-- `|σ·cos θ + t·sin θ| ≤ 3/2` for `|σ| ≤ 1`, `|t| ≤ 1`, from Phase 211's
amplitude bound `√(σ²+t²) ≤ √2 ≤ 3/2`. -/
theorem bracket_abs_le213 {σ t θ : ℝ} (hσ : |σ| ≤ 1) (ht : |t| ≤ 1) :
    |σ * Real.cos θ + t * Real.sin θ| ≤ 3 / 2 := by
  have hσ2 : σ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    have h := abs_le.mp hσ
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - σ by linarith)
      (show (0 : ℝ) ≤ 1 + σ by linarith)]
  have ht2 : t ^ 2 ≤ (1 : ℝ) ^ 2 := by
    have h := abs_le.mp ht
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - t by linarith)
      (show (0 : ℝ) ≤ 1 + t by linarith)]
  have hsqrt : Real.sqrt (σ ^ 2 + t ^ 2) ≤ 3 / 2 :=
    (Real.sqrt_le_sqrt (by linarith [hσ2, ht2])).trans sqrt_two_le211
  exact (bracket_abs_le_sqrt211 (σ := σ) (t := t) (θ := θ)).trans hsqrt

/-- Mass of the weight on `[1, X]`: `∫₁^X x^{-σ-1} dx = (1 - X^{-σ})/σ`
for `σ > 0`, `X ≥ 1`. -/
theorem integral_w_eq213 {σ X : ℝ} (hσ : 0 < σ) (hX : (1 : ℝ) ≤ X) :
    (∫ x in (1 : ℝ)..X, x ^ (-σ - 1)) = (1 - X ^ (-σ)) / σ := by
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hmem : (0 : ℝ) ∉ Set.uIcc 1 X := by
    rw [Set.uIcc_of_le hX]
    intro h
    linarith [h.1]
  have hr : (-σ - 1 : ℝ) ≠ -1 := by
    intro h
    have hσz : σ = 0 := by linarith [h]
    linarith [hσ, hσz.le]
  rw [integral_rpow (Or.inr ⟨hr, hmem⟩)]
  have e : -σ - 1 + 1 = -σ := by ring
  rw [e]
  simp only [Real.one_rpow]
  field_simp
  ring

/-- `σ·∫₁^X w = 1 - X^{-σ}` for `σ > 0`, `X ≥ 1`. -/
theorem sigma_mul_integral_w213 {σ X : ℝ} (hσ : 0 < σ) (hX : (1 : ℝ) ≤ X) :
    σ * (∫ x in (1 : ℝ)..X, x ^ (-σ - 1)) = 1 - X ^ (-σ) := by
  rw [integral_w_eq213 hσ hX]
  field_simp

/-- Lower bound on the antiderivative integral: since `A ≥ -4` on the
strip and `w ≥ 0`, `∫₁^X w·A ≥ -4·∫₁^X w`. -/
theorem integral_wA_ge213 {σ t X : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) (hσ2 : σ ≤ 1)
    (ht1 : (3 / 4 : ℝ) ≤ t) (ht2 : t ≤ 1) (hX : (1 : ℝ) ≤ X) :
    -4 * (∫ x in (1 : ℝ)..X, x ^ (-σ - 1)) ≤
      ∫ x in (1 : ℝ)..X, x ^ (-σ - 1) * Ashift211 σ t x := by
  have hσabs : |σ| ≤ 1 := abs_le.mpr ⟨by linarith, hσ2⟩
  have hmono := intervalIntegral.integral_mono_on hX
    ((intervalIntegrable_w213 (σ := σ) zero_lt_one hX).const_mul (-4))
    (intervalIntegrable_wA213 zero_lt_one hX)
    (f := fun x : ℝ => (-4) * x ^ (-σ - 1))
    (g := fun x : ℝ => x ^ (-σ - 1) * Ashift211 σ t x)
    (fun x hx => by
      have hxpos : (0 : ℝ) < x := by linarith [hx.1]
      have hw : (0 : ℝ) ≤ x ^ (-σ - 1) := Real.rpow_nonneg hxpos.le _
      have hAge : (-4 : ℝ) ≤ Ashift211 σ t x :=
        (abs_le.mp (abs_Ashift211_le hσabs ht1 ht2)).1
      calc (-4) * x ^ (-σ - 1) = x ^ (-σ - 1) * (-4) := by ring
        _ ≤ x ^ (-σ - 1) * Ashift211 σ t x := mul_le_mul_of_nonneg_left hAge hw)
  rwa [intervalIntegral.integral_const_mul] at hmono

/-- **Uniform finite lower bound (exact bookkeeping):** on
`σ ∈ [1/2, 1]`, `t ∈ [3/4, 1]`, for every `X ≥ 1`,
`∫₁^X w·B ≥ -4`. The boundary contribution `-4·X^{-σ}` and the
antiderivative contribution `-4(1 - X^{-σ})` cancel exactly; the
constant `-4` is **negative**, so the exact identity closed with
`|A| ≤ 4` certifies no positivity. -/
theorem integral_wB_ge_neg_four213 {σ t X : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 1) (ht1 : (3 / 4 : ℝ) ≤ t) (ht2 : t ≤ 1) (hX : (1 : ℝ) ≤ X) :
    (-4 : ℝ) ≤ ∫ x in (1 : ℝ)..X, x ^ (-σ - 1) *
      (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hσpos : (0 : ℝ) < σ := by linarith
  have hσabs : |σ| ≤ 1 := abs_le.mpr ⟨by linarith, hσ2⟩
  rw [telescoped_identity213 ht0 hX, Ashift211_one ht0.ne']
  simp only [mul_zero, sub_zero]
  have hbd : -(4 * X ^ (-σ)) ≤ X ^ (-σ) * Ashift211 σ t X := by
    have hAge : (-4 : ℝ) ≤ Ashift211 σ t X :=
      (abs_le.mp (abs_Ashift211_le hσabs ht1 ht2)).1
    have hWnn : (0 : ℝ) ≤ X ^ (-σ) :=
      Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ X) _
    have h := mul_le_mul_of_nonneg_left hAge hWnn
    have e : X ^ (-σ) * (-4 : ℝ) = -(4 * X ^ (-σ)) := by ring
    rwa [e] at h
  have hwA := integral_wA_ge213 hσ1 hσ2 ht1 ht2 hX
  have hσwA : -4 * (1 - X ^ (-σ)) ≤
      σ * (∫ x in (1 : ℝ)..X, x ^ (-σ - 1) * Ashift211 σ t x) := by
    have h1 : σ * (-4 * (∫ x in (1 : ℝ)..X, x ^ (-σ - 1))) ≤
        σ * (∫ x in (1 : ℝ)..X, x ^ (-σ - 1) * Ashift211 σ t x) :=
      mul_le_mul_of_nonneg_left hwA hσpos.le
    have e : σ * (-4 * (∫ x in (1 : ℝ)..X, x ^ (-σ - 1))) =
        -4 * (σ * (∫ x in (1 : ℝ)..X, x ^ (-σ - 1))) := by ring
    rw [e, sigma_mul_integral_w213 hσpos hX] at h1
    exact h1
  linarith [hbd, hσwA]

/-- **Finite form of the brief's requested bound:** on the strip,
`∫₁^X w·B ≥ -(8 + 4σ)` for every `X ≥ 1` (weaker than the sharp
uniform `-4` above, since `8 + 4σ ≥ 4`). -/
theorem zone_exact_lower_finite213 {σ t X : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 1) (ht1 : (3 / 4 : ℝ) ≤ t) (ht2 : t ≤ 1) (hX : (1 : ℝ) ≤ X) :
    -(8 + 4 * σ) ≤ ∫ x in (1 : ℝ)..X, x ^ (-σ - 1) *
      (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)) := by
  have h := integral_wB_ge_neg_four213 hσ1 hσ2 ht1 ht2 hX
  linarith [h, hσ1]

/-! ## 3. The improper integral over `[1, ∞)` -/

/-- The weighted bracket integrand is integrable on `Ioi 1` for
`σ ∈ [1/2, 1]`, `t ∈ [3/4, 1]`, by domination by `(3/2)·x^{-σ-1}`
(`integrableOn_Ioi_rpow_of_lt`, since `-σ-1 < -1`). -/
theorem integrableOn_wB_Ioi213 {σ t : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) (hσ2 : σ ≤ 1)
    (ht1 : (3 / 4 : ℝ) ≤ t) (ht2 : t ≤ 1) :
    IntegrableOn (fun x : ℝ => x ^ (-σ - 1) *
      (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)))
      (Set.Ioi 1) volume := by
  have hσpos : (0 : ℝ) < σ := by linarith
  have hσabs : |σ| ≤ 1 := abs_le.mpr ⟨by linarith, hσ2⟩
  have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith, ht2⟩
  have hlogcont : ContinuousOn (fun x : ℝ => Real.log x) (Set.Ioi 1) :=
    Real.continuousOn_log.mono (fun x hx => by
      have hx1 : (1 : ℝ) < x := hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ne_of_gt (by linarith))
  have hθcont : ContinuousOn (fun x : ℝ => t * Real.log x) (Set.Ioi 1) :=
    continuousOn_const.mul hlogcont
  have hsincont : ContinuousOn (fun x : ℝ => Real.sin (t * Real.log x)) (Set.Ioi 1) := by
    simpa [Function.comp_def] using Real.continuous_sin.comp_continuousOn hθcont
  have hcoscont : ContinuousOn (fun x : ℝ => Real.cos (t * Real.log x)) (Set.Ioi 1) := by
    simpa [Function.comp_def] using Real.continuous_cos.comp_continuousOn hθcont
  have hBcont : ContinuousOn (fun x : ℝ => σ * Real.cos (t * Real.log x) +
      t * Real.sin (t * Real.log x)) (Set.Ioi 1) :=
    (continuousOn_const.mul hcoscont).add (continuousOn_const.mul hsincont)
  have hwcont : ContinuousOn (fun x : ℝ => x ^ (-σ - 1)) (Set.Ioi 1) :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (by
      have hx1 : (1 : ℝ) < x := hx
      simp only [id_eq]
      exact ne_of_gt (by linarith)))
  have hfcont := hwcont.mul hBcont
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x ^ (-σ - 1) *
      (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)))
      (volume.restrict (Set.Ioi 1)) :=
    hfcont.aestronglyMeasurable measurableSet_Ioi
  have hwInt : IntegrableOn (fun x : ℝ => x ^ (-σ - 1)) (Set.Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (a := -σ - 1) (c := 1) (by linarith) zero_lt_one
  have hdomInt := hwInt.const_mul (3 / 2 : ℝ)
  refine hdomInt.mono' hmeas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : (1 : ℝ) < x := hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hw : (0 : ℝ) ≤ x ^ (-σ - 1) := Real.rpow_nonneg hxpos.le _
  have hb : |σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)| ≤ 3 / 2 :=
    bracket_abs_le213 hσabs htabs
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  calc x ^ (-σ - 1) * |σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)|
      ≤ x ^ (-σ - 1) * (3 / 2) := mul_le_mul_of_nonneg_left hb hw
    _ = (3 / 2) * x ^ (-σ - 1) := by ring

/-- **Improper uniform bound:** `∫₁^∞ w·B ≥ -4` on the strip, as the
limit of the finite bounds `integral_wB_ge_neg_four213`
(`intervalIntegral_tendsto_integral_Ioi`). -/
theorem integral_wB_Ioi_ge_neg_four213 {σ t : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 1) (ht1 : (3 / 4 : ℝ) ≤ t) (ht2 : t ≤ 1) :
    (-4 : ℝ) ≤ ∫ x in Set.Ioi (1 : ℝ), x ^ (-σ - 1) *
      (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)) := by
  have hint := integrableOn_wB_Ioi213 hσ1 hσ2 ht1 ht2
  have htend := intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ)) hint Filter.tendsto_id
  refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
  exact integral_wB_ge_neg_four213 hσ1 hσ2 ht1 ht2 hX

/-- **Exact lower bound for the full-line integral (brief's form):**
`∫₁^∞ w·B ≥ -(8 + 4σ)` on `σ ∈ [1/2, 1]`, `t ∈ [3/4, 1]` — in fact
`≥ -4 ≥ -(8 + 4σ)`. At `σ ∈ [1/2, 1]` this is `≥ -12`: **negative**. The
exact telescoping identity closed with `|A| ≤ 4` therefore certifies no
positivity for the full-line integral. -/
theorem zone_exact_lower213 {σ t : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) (hσ2 : σ ≤ 1)
    (ht1 : (3 / 4 : ℝ) ≤ t) (ht2 : t ≤ 1) :
    -(8 + 4 * σ) ≤ ∫ x in Set.Ioi (1 : ℝ), x ^ (-σ - 1) *
      (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)) := by
  have h := integral_wB_Ioi_ge_neg_four213 hσ1 hσ2 ht1 ht2
  linarith [h, hσ1]

/-! ## 4. Pair/gap decomposition and the honest negative certificate

The pair-part of `Re η` is the integral of `w·B` over the pair intervals
`[2k+1, 2k+2]` (Phase 208's integral form), with the gaps `[2k+2, 2k+3]`
excluded. Over `[1, 2K+1]` there is the exact algebraic decomposition
`pairSum = (full + alternating)/2`, `alternating = Σₖ (pairₖ - gapₖ)`.
Closing the alternating sum with absolute values gives `|alternating| ≤ 3`,
hence the certified pair lower bound `(1/2)(-4) + (1/2)(-3) = -7/2 < 0`:
the exact bookkeeping still certifies no positivity. -/

/-- Pair-block integral `∫_{2k+1}^{2k+2} w·B`. -/
def pairBlock213 (σ t : ℝ) (k : ℕ) : ℝ :=
  ∫ x in (((2 * k + 1 : ℕ)) : ℝ)..(((2 * k + 2 : ℕ)) : ℝ), x ^ (-σ - 1) *
    (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x))

/-- Gap-block integral `∫_{2k+2}^{2k+3} w·B` (the excluded intervals). -/
def gapBlock213 (σ t : ℝ) (k : ℕ) : ℝ :=
  ∫ x in (((2 * k + 2 : ℕ)) : ℝ)..(((2 * k + 3 : ℕ)) : ℝ), x ^ (-σ - 1) *
    (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x))

/-- Sum of the first `K` pair-block integrals: the finite pair-part of
`∫ w·B` over the union of pair intervals. -/
def pairSum213 (σ t : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, pairBlock213 σ t k

/-- Alternating unit-block sum `Σₖ (pairₖ - gapₖ)`: grouping the full
integral over `[1, 2K+1]` into unit blocks, this is the integral of
`w·B` against the alternating step `(-1)^{⌊x⌋+1}` (with the sign
convention `+1` on pair blocks, `-1` on gaps). -/
def altSum213 (σ t : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, (pairBlock213 σ t k - gapBlock213 σ t k)

/-- **Full = pairs + gaps (finite):** the integral of any integrand
interval-integrable on every `[a, b]` with `0 < a ≤ b` over `[1, 2K+1]`
splits as the sum of pair- and gap-block integrals. -/
theorem sum_pair_gap_eq213 {f : ℝ → ℝ}
    (hf : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable f volume a b) (K : ℕ) :
    (∑ k ∈ Finset.range K, ((∫ x in (((2 * k + 1 : ℕ)) : ℝ)..(((2 * k + 2 : ℕ)) : ℝ), f x) +
      (∫ x in (((2 * k + 2 : ℕ)) : ℝ)..(((2 * k + 3 : ℕ)) : ℝ), f x))) =
      ∫ x in (1 : ℝ)..(((2 * K + 1 : ℕ)) : ℝ), f x := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      have e3 : (((2 * (K + 1) + 1 : ℕ)) : ℝ) = (((2 * K + 3 : ℕ)) : ℝ) := by
        push_cast
        ring
      rw [e3]
      have hsplit1 : (∫ x in (1 : ℝ)..(((2 * K + 1 : ℕ)) : ℝ), f x) +
            (∫ x in (((2 * K + 1 : ℕ)) : ℝ)..(((2 * K + 3 : ℕ)) : ℝ), f x) =
          ∫ x in (1 : ℝ)..(((2 * K + 3 : ℕ)) : ℝ), f x :=
        intervalIntegral.integral_add_adjacent_intervals
          (hf 1 _ zero_lt_one (by exact_mod_cast (by omega : 1 ≤ 2 * K + 1)))
          (hf _ _ (by exact_mod_cast (by omega : 0 < 2 * K + 1))
            (by exact_mod_cast (by omega : 2 * K + 1 ≤ 2 * K + 3)))
      have hsplit2 : (∫ x in (((2 * K + 1 : ℕ)) : ℝ)..(((2 * K + 2 : ℕ)) : ℝ), f x) +
            (∫ x in (((2 * K + 2 : ℕ)) : ℝ)..(((2 * K + 3 : ℕ)) : ℝ), f x) =
          ∫ x in (((2 * K + 1 : ℕ)) : ℝ)..(((2 * K + 3 : ℕ)) : ℝ), f x :=
        intervalIntegral.integral_add_adjacent_intervals
          (hf _ _ (by exact_mod_cast (by omega : 0 < 2 * K + 1))
            (by exact_mod_cast (by omega : 2 * K + 1 ≤ 2 * K + 2)))
          (hf _ _ (by exact_mod_cast (by omega : 0 < 2 * K + 2))
            (by exact_mod_cast (by omega : 2 * K + 2 ≤ 2 * K + 3)))
      linarith [hsplit1, hsplit2]

/-- **Exact pair decomposition:** `pairSum = (full + alternating)/2`
over `[1, 2K+1]`, i.e. the pair-integral is the full-line integral minus
the gap integrals, rewritten via the alternating step:
`pairSum = (1/2)(∫₁^{2K+1} w·B) + (1/2)(Σₖ (pairₖ - gapₖ))`. -/
theorem pair_decomp213 {σ t : ℝ} (K : ℕ) :
    pairSum213 σ t K =
      ((∫ x in (1 : ℝ)..(((2 * K + 1 : ℕ)) : ℝ), x ^ (-σ - 1) *
        (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x))) +
        altSum213 σ t K) / 2 := by
  have hwB : ∀ a b : ℝ, 0 < a → a ≤ b →
      IntervalIntegrable (fun x : ℝ => x ^ (-σ - 1) *
        (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)))
        volume a b :=
    fun a b ha hab => intervalIntegrable_wB213 ha hab
  have hfull := sum_pair_gap_eq213 hwB K
  have h2 : 2 * pairSum213 σ t K =
      (∫ x in (1 : ℝ)..(((2 * K + 1 : ℕ)) : ℝ), x ^ (-σ - 1) *
        (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x))) +
        altSum213 σ t K := by
    rw [← hfull]
    simp only [pairSum213, altSum213, pairBlock213, gapBlock213]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  linarith [h2]

/-- **Block bound by absolute values:** on the strip, any block integral
of `w·B` over `[a, b]` (`0 < a ≤ b`) satisfies
`|∫_a^b w·B| ≤ (3/2)·∫_a^b w`, since `|B| ≤ 3/2` (`bracket_abs_le213`). -/
theorem abs_block_le213 {σ t a b : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) (hσ2 : σ ≤ 1)
    (ht1 : (3 / 4 : ℝ) ≤ t) (ht2 : t ≤ 1) (ha : 0 < a) (hab : a ≤ b) :
    |∫ x in a..b, x ^ (-σ - 1) *
      (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x))| ≤
      (3 / 2) * (∫ x in a..b, x ^ (-σ - 1)) := by
  have hσabs : |σ| ≤ 1 := abs_le.mpr ⟨by linarith, hσ2⟩
  have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith, ht2⟩
  calc |∫ x in a..b, x ^ (-σ - 1) *
          (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x))|
      = ‖∫ x in a..b, x ^ (-σ - 1) *
          (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x))‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in a..b, ‖x ^ (-σ - 1) *
          (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ x in a..b, (3 / 2) * x ^ (-σ - 1) := by
        apply intervalIntegral.integral_mono_on hab
          ((intervalIntegrable_wB213 ha hab).norm)
          ((intervalIntegrable_w213 ha hab).const_mul (3 / 2))
        intro x hx
        have hxpos : (0 : ℝ) < x := lt_of_lt_of_le ha hx.1
        have hw : (0 : ℝ) ≤ x ^ (-σ - 1) := Real.rpow_nonneg hxpos.le _
        have hb : |σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)| ≤ 3 / 2 :=
          bracket_abs_le213 hσabs htabs
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
        calc x ^ (-σ - 1) *
              |σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)|
            ≤ x ^ (-σ - 1) * (3 / 2) := mul_le_mul_of_nonneg_left hb hw
          _ = (3 / 2) * x ^ (-σ - 1) := by ring
    _ = (3 / 2) * (∫ x in a..b, x ^ (-σ - 1)) :=
        intervalIntegral.integral_const_mul _ _

/-- **Alternating-sum bound (absolute values):** on the strip,
`|Σₖ (pairₖ - gapₖ)| ≤ 3` for every `K`. The proof bounds each block by
`(3/2)` times its weight mass and telescopes the masses over
`[1, 2K+1]` (`∫₁^{2K+1} w ≤ 1/σ ≤ 2`); it uses no sign information, which
is exactly where the true value is lost. -/
theorem altSum_abs_le213 {σ t : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) (hσ2 : σ ≤ 1)
    (ht1 : (3 / 4 : ℝ) ≤ t) (ht2 : t ≤ 1) (K : ℕ) :
    |altSum213 σ t K| ≤ 3 := by
  have hσpos : (0 : ℝ) < σ := by linarith
  have hw : ∀ a b : ℝ, 0 < a → a ≤ b →
      IntervalIntegrable (fun x : ℝ => x ^ (-σ - 1)) volume a b :=
    fun a b ha hab => intervalIntegrable_w213 ha hab
  have hmass_full : (∫ x in (1 : ℝ)..(((2 * K + 1 : ℕ)) : ℝ), x ^ (-σ - 1)) ≤ 2 := by
    rw [integral_w_eq213 hσpos (by exact_mod_cast (by omega : 1 ≤ 2 * K + 1))]
    have hWnn : (0 : ℝ) ≤ (((2 * K + 1 : ℕ)) : ℝ) ^ (-σ) :=
      Real.rpow_nonneg (by positivity) _
    have h1σ : (1 : ℝ) / σ ≤ 2 := by
      rw [div_le_iff₀ hσpos]
      linarith [hσ1]
    have hle : (1 - (((2 * K + 1 : ℕ)) : ℝ) ^ (-σ)) / σ ≤ 1 / σ := by
      have hle1 : (1 - (((2 * K + 1 : ℕ)) : ℝ) ^ (-σ)) ≤ 1 := by linarith [hWnn]
      have h := mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr hσpos.le)
      simpa only [div_eq_mul_inv, one_mul] using h
    linarith [hle, h1σ]
  calc |altSum213 σ t K|
      ≤ ∑ k ∈ Finset.range K, |pairBlock213 σ t k - gapBlock213 σ t k| := by
        simp only [altSum213]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range K, (|pairBlock213 σ t k| + |gapBlock213 σ t k|) :=
        Finset.sum_le_sum (fun k _ => abs_sub _ _)
    _ ≤ ∑ k ∈ Finset.range K, ((3 / 2) *
          (∫ x in (((2 * k + 1 : ℕ)) : ℝ)..(((2 * k + 2 : ℕ)) : ℝ), x ^ (-σ - 1)) +
          (3 / 2) *
          (∫ x in (((2 * k + 2 : ℕ)) : ℝ)..(((2 * k + 3 : ℕ)) : ℝ), x ^ (-σ - 1))) := by
        apply Finset.sum_le_sum
        intro k _
        have hp := abs_block_le213 hσ1 hσ2 ht1 ht2
          (a := (((2 * k + 1 : ℕ)) : ℝ)) (b := (((2 * k + 2 : ℕ)) : ℝ))
          (by exact_mod_cast (by omega : 0 < 2 * k + 1))
          (by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2))
        have hg := abs_block_le213 hσ1 hσ2 ht1 ht2
          (a := (((2 * k + 2 : ℕ)) : ℝ)) (b := (((2 * k + 3 : ℕ)) : ℝ))
          (by exact_mod_cast (by omega : 0 < 2 * k + 2))
          (by exact_mod_cast (by omega : 2 * k + 2 ≤ 2 * k + 3))
        exact add_le_add hp hg
    _ = (3 / 2) * (∫ x in (1 : ℝ)..(((2 * K + 1 : ℕ)) : ℝ), x ^ (-σ - 1)) := by
        rw [← sum_pair_gap_eq213 hw K, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
    _ ≤ (3 / 2) * 2 := mul_le_mul_of_nonneg_left hmass_full (by norm_num)
    _ = 3 := by norm_num

/-- **Finite pair-part lower bound:** on the strip, the pair-integral
over the first `K` pair intervals is `≥ -7/2`, from
`pairSum = (full + alternating)/2` with `full ≥ -4` (Section 2) and
`|alternating| ≤ 3` (`altSum_abs_le213`). The constant is negative. -/
theorem pairSum_ge213 {σ t : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) (hσ2 : σ ≤ 1)
    (ht1 : (3 / 4 : ℝ) ≤ t) (ht2 : t ≤ 1) (K : ℕ) :
    (-7 / 2 : ℝ) ≤ pairSum213 σ t K := by
  rw [pair_decomp213 K]
  have hfull := integral_wB_ge_neg_four213 hσ1 hσ2 ht1 ht2
    (X := (((2 * K + 1 : ℕ)) : ℝ)) (by exact_mod_cast (by omega : 1 ≤ 2 * K + 1))
  have halt := altSum_abs_le213 hσ1 hσ2 ht1 ht2 K
  have haltlo := (abs_le.mp halt).1
  linarith [hfull, haltlo]

/-- **Real part of a pair term as a pair-block integral:**
`Re (etaPair203 s k) = ∫_{2k+1}^{2k+2} w·B` for `s = σ + it`, from
Phase 208's `etaPair_eq_s_mul_integral208` and `mul_cpow_re208`. Thus
the finite pair-part of `Re η(s)` is exactly `pairSum213`. -/
theorem re_etaPair_eq213 {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    (etaPair203 s k).re =
      ∫ x in (((2 * k + 1 : ℕ)) : ℝ)..(((2 * k + 2 : ℕ)) : ℝ), x ^ (-s.re - 1) *
        (s.re * Real.cos (s.im * Real.log x) + s.im * Real.sin (s.im * Real.log x)) := by
  set a : ℝ := (((2 * k + 1 : ℕ)) : ℝ) with ha_def
  set b : ℝ := (((2 * k + 2 : ℕ)) : ℝ) with hb_def
  have ha1 : (1 : ℝ) ≤ a := by
    rw [ha_def]
    exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
  have hab : a ≤ b := by
    rw [ha_def, hb_def]
    exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
  have hb_eq : b = a + 1 := by
    rw [ha_def, hb_def]
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ)) ^ (-s - 1)) (Set.Icc a b) := by
    have h := continuousOn_cpow208 (s := s) (a := a) (by linarith [ha1])
    rw [hb_eq]
    exact h
  have hInt : IntervalIntegrable (fun x : ℝ => ((x : ℂ)) ^ (-s - 1)) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hIntSF : IntervalIntegrable (fun x : ℝ => s * ((x : ℂ)) ^ (-s - 1)) volume a b :=
    (hcont.const_mul s).intervalIntegrable_of_Icc hab
  have hform := etaPair_eq_s_mul_integral208 s hs k
  have hre_eq : (etaPair203 s k).re =
      ∫ x in a..b, (s * ((x : ℂ)) ^ (-s - 1)).re := by
    calc (etaPair203 s k).re
        = (s * ∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).re := by
          rw [hform]
      _ = (∫ x in a..b, s * ((x : ℂ)) ^ (-s - 1)).re := by
          rw [intervalIntegral.integral_const_mul]
      _ = ∫ x in a..b, (s * ((x : ℂ)) ^ (-s - 1)).re := by
          simpa using (intervalIntegral.intervalIntegral_re hIntSF).symm
  rw [hre_eq]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le hab] at hx
  have hxpos : (0 : ℝ) < x := by linarith [hx.1, ha1]
  exact mul_cpow_re208 hxpos s

/-- The finite pair-part of `Re η(s)` is the pair-block sum:
`Σ_{k<K} Re (etaPair203 s k) = pairSum213 s.re s.im K`. -/
theorem sum_re_etaPair_eq_pairSum213 {s : ℂ} (hs : 0 < s.re) (K : ℕ) :
    (∑ k ∈ Finset.range K, (etaPair203 s k).re) = pairSum213 s.re s.im K := by
  simp only [pairSum213, pairBlock213]
  exact Finset.sum_congr rfl (fun k _ => re_etaPair_eq213 hs k)

/-- **Tier A honest negativity (at `t = 3/4`):** the certified lower
bound delivered by the exact telescoping bookkeeping — full-line bound
`-4`, alternating-block bound `3`, combined as `(full + alternating)/2`
— is `-7/2`, which is **negative**: `(-7/2 : ℝ) < 0`, and every finite
pair-part satisfies `Σ_{k<K} Re (etaPair203 ⟨σ, 3/4⟩ k) ≥ -7/2` for
`σ ∈ [1/2, 1]`. This records that the method (exact identity closed with
absolute bounds) cannot certify positivity on `[3/4, 1]`; it does not
assert that `Re η` is small (numerically `Re η ≈ 0.6` there). -/
theorem exact_bookkeeping_negative213 {σ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 1) :
    (-7 / 2 : ℝ) < 0 ∧ ∀ K : ℕ, (-7 / 2 : ℝ) ≤
      ∑ k ∈ Finset.range K, (etaPair203 (⟨σ, 3 / 4⟩ : ℂ) k).re := by
  refine ⟨by norm_num, fun K => ?_⟩
  have hspos : (0 : ℝ) < (⟨σ, 3 / 4⟩ : ℂ).re := by
    have h : (0 : ℝ) < σ := by linarith
    exact h
  rw [sum_re_etaPair_eq_pairSum213 hspos K]
  exact pairSum_ge213 hσ1 hσ2 le_rfl (by norm_num) K

end

end ProofGen.Erdos479
