module

public import ProofGen.Erdos479.Phase208PairTaylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Erdős Problem 479: Phase 209 — the wider-`t` part of `[1/2, 9/16]`

Phase 208 certifies `‖η(s)‖ ≥ 1/100` on `[1/2, 9/16] × [-1/8, 1/8]` by a
uniform bracket bound: for `|t| ≤ 1/8` and `x ≤ 1024` the angle
`θ = t·log x` satisfies `|θ| ≤ 5/4`, the term `t·sin θ` is nonnegative, and
`cos θ ≥ 7/32`, so `σ·cos θ + t·sin θ ≥ 7/64` on the whole range.

For `|t| ≤ 1` that argument breaks: `θ` ranges up to `log 1024 ≈ 6.93`, the
cosine is negative on part of the range, and `t·sin θ` changes sign past
`π`. Numerically `Re η(s)` is nevertheless `≈ 0.60` throughout
`[1/2, 9/16] × [-1, 1]` (minimum of `|η|` on a grid is at `s = 1/2`), because
the early pairs dominate; but the *uniform* bracket bound is false, and
with it the Phase 208 certificate.

This file therefore proceeds by zones in `x` (equivalently in the pair
index `k`), with zone-specific bracket lower bounds proved from the
polynomial bounds `sin θ ≥ θ - θ³/6` and `cos θ ≥ 1 - θ²/2` together with
the reflection identities at `π` (`sin θ = sin (π - θ)`,
`cos θ = -cos (π - θ)`) and `157/50 < π < 63/20`:

* `x ≤ 8` (`k < 4`): bracket `≥ 1/6` even for `|t| ≤ 1`
  (`bracket_ge209_wide`), and `≥ 1/3` for `|t| ≤ 1/2`;
* `9 ≤ x ≤ 64`: bracket `≥ -1/5` for `|t| ≤ 1/2`;
* `65 ≤ x ≤ 128`: bracket `≥ -2/5`;
* `129 ≤ x ≤ 256`: bracket `≥ -1/2`;
* `257 ≤ x ≤ 1024`: bracket `≥ -4/5` (Cauchy–Schwarz bound `|σ cos θ +
  t sin θ| ≤ ‖s‖ ≤ 4/5`, valid for every `θ`).

The pair weights `w_k = ((2k+1)^{-σ} - (2k+2)^{-σ})/σ =
∫_{2k+1}^{2k+2} x^{-σ-1} dx` are bounded below on the first zone by the
two-half-endpoint integral bound combined with `x^{-σ-1} ≥ (7/8)·x^{-3/2}`
(for `x ≤ 8`, `σ ≤ 9/16`), and above on the later zones by
`w_k ≤ (2k+1)^{-3/2}` (Phase 208's upper secant bound). The odd sums of
`(2k+1)^{-3/2}` over each zone telescope by the two-step secant bound
`a^{-3/2} ≤ (a-2)^{-1/2} - a^{-1/2}`.

## Certified statement (Tier B)

`eta_lower_half_box209`: for `1/2 ≤ σ ≤ 9/16` and `|t| ≤ 1/2`,
`‖η(s)‖ ≥ 1/100`. The arithmetic is
`Re η ≥ (1/3)·(7/16)·S - 11/200 - 1/42 - 5/352 - 17/600 - 1/20 ≥ 1/100`,
where `S ≥ 1.383` is the explicit rational lower bound for the sum of the
eight numbers `(a ± 1/2)^{-3/2}`, `(a+1)^{-3/2}` (`a = 1, 3, 5, 7`), and
`1/20` is the tail at `K = 512` (`‖s‖ ≤ 4/5`, `1024^{-σ} ≤ 1/32`,
`1/σ ≤ 2`).

Tier A (`|t| ≤ 1` with `c ≥ 1/200`) is **not** claimed: the zone bracket
bounds above use `|t| ≤ 1/2` essentially (through `θ ≤ (1/2)·log x`), and
for `|t|` near `1` the bracket is as low as `-1.146` already at `x ≈ 64`,
which destroys the zone arithmetic. What is proved for `|t| ≤ 1` is the
analytic bracket bound on the dominant first zone (`bracket_ge209_wide`,
`1/6 ≤ σ cos(t log x) + t sin(t log x)` for `1 ≤ x ≤ 8`) and the resulting
per-pair real-part bound for `k < 4` (`re_etaPair_ge209_wide`), i.e. the
Tier C constants.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

noncomputable section

/-! ## 1. Elementary bounds: `log 2`, `π`, norm, and the Cauchy bracket bound -/

/-- `log 2 ≤ 7/10`, from Mathlib's decimal bound `log_two_lt_d9`. -/
theorem log_two_le209 : Real.log 2 ≤ 7 / 10 := by
  have h := Real.log_two_lt_d9.le
  norm_num at h ⊢
  linarith [h]

/-- `log (2^n) ≤ (7/10)·n` for natural `n`. -/
theorem log_pow_two_le209 (n : ℕ) : Real.log ((2 : ℝ) ^ n) ≤ 7 / 10 * n := by
  rw [Real.log_pow]
  have h := mul_le_mul_of_nonneg_left log_two_le209 (Nat.cast_nonneg (α := ℝ) n)
  linarith [h]

/-- `log x ≤ 21/10` for `0 < x ≤ 8`. -/
theorem log_le_eight209 {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 8) :
    Real.log x ≤ 21 / 10 := by
  refine (Real.log_le_log hx0 hx).trans ?_
  have h := log_pow_two_le209 3
  norm_num at h ⊢
  linarith [h]

/-- `log x ≤ 21/5` for `0 < x ≤ 64`. -/
theorem log_le_sixtyfour209 {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 64) :
    Real.log x ≤ 21 / 5 := by
  refine (Real.log_le_log hx0 hx).trans ?_
  have h := log_pow_two_le209 6
  norm_num at h ⊢
  linarith [h]

/-- `log x ≤ 49/10` for `0 < x ≤ 128`. -/
theorem log_le_128209 {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 128) :
    Real.log x ≤ 49 / 10 := by
  refine (Real.log_le_log hx0 hx).trans ?_
  have h := log_pow_two_le209 7
  norm_num at h ⊢
  linarith [h]

/-- `log x ≤ 28/5` for `0 < x ≤ 256`. -/
theorem log_le_256209 {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 256) :
    Real.log x ≤ 28 / 5 := by
  refine (Real.log_le_log hx0 hx).trans ?_
  have h := log_pow_two_le209 8
  norm_num at h ⊢
  linarith [h]

/-- Lower bound `157/50 < π` (i.e. `3.14 < π`). -/
theorem pi_gt209 : (157 / 50 : ℝ) < Real.pi := by
  have h := Real.pi_gt_d2
  norm_num at h ⊢
  linarith [h]

/-- Upper bound `π < 63/20` (i.e. `π < 3.15`). -/
theorem pi_lt209 : Real.pi < 63 / 20 := by
  have h := Real.pi_lt_d2
  norm_num at h ⊢
  linarith [h]

/-- `‖s‖ ≤ 4/5` on `[1/2, 9/16] × [-1/2, 1/2]`. -/
theorem norm_le209W {s : ℂ} (hσ1 : (0 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 9 / 16)
    (ht : |s.im| ≤ 1 / 2) :
    ‖s‖ ≤ 4 / 5 := by
  have hre2 : s.re ^ 2 ≤ (9 / 16) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 9 / 16 - s.re by linarith)
      (show (0 : ℝ) ≤ 9 / 16 + s.re by linarith)]
  have him2 : s.im ^ 2 ≤ (1 / 2) ^ 2 := by
    have h := abs_le.mp ht
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - s.im by linarith)
      (show (0 : ℝ) ≤ 1 / 2 + s.im by linarith)]
  have hsq : ‖s‖ ^ 2 ≤ (4 / 5) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg s]

/-- **Cauchy bracket bound:** `|σ·cos θ + t·sin θ| ≤ 4/5` when
`|σ| ≤ 9/16` and `|t| ≤ 1/2`, since
`(σ cos θ + t sin θ)² + (σ sin θ - t cos θ)² = σ² + t² ≤ 145/256 ≤ (4/5)²`. -/
theorem bracket_abs_le209 {σ t θ : ℝ} (hσ : |σ| ≤ 9 / 16) (ht : |t| ≤ 1 / 2) :
    |σ * Real.cos θ + t * Real.sin θ| ≤ 4 / 5 := by
  have hσ2 : σ ^ 2 ≤ (9 / 16) ^ 2 := by
    have h := abs_le.mp hσ
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 9 / 16 - σ by linarith)
      (show (0 : ℝ) ≤ 9 / 16 + σ by linarith)]
  have ht2 : t ^ 2 ≤ (1 / 2) ^ 2 := by
    have h := abs_le.mp ht
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - t by linarith)
      (show (0 : ℝ) ≤ 1 / 2 + t by linarith)]
  have e : (σ * Real.cos θ + t * Real.sin θ) ^ 2 +
        (σ * Real.sin θ - t * Real.cos θ) ^ 2 =
      (σ ^ 2 + t ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
  rw [Real.cos_sq_add_sin_sq, mul_one] at e
  have hle : (σ * Real.cos θ + t * Real.sin θ) ^ 2 ≤ (4 / 5) ^ 2 := by
    nlinarith [sq_nonneg (σ * Real.sin θ - t * Real.cos θ), e, hσ2, ht2]
  exact abs_le_of_sq_le_sq hle (by norm_num)

/-! ## 2. Trigonometric bounds on intervals

All bounds below are proved from `sin θ ≥ θ - θ³/6`
(`Real.sin_ge_sub_cube`), `cos θ ≥ 1 - θ²/2`
(`Real.one_sub_sq_div_two_le_cos`), the reflection identities at `π`, and
`Real.cos_le_one_sub_mul_cos_sq`. The polynomial `θ - θ³/6` is increasing
on `[0, 7/5]` (its derivative `1 - θ²/2` is nonnegative there, since
`θ² ≤ 49/25 < 2`), and the interval bounds are obtained by factoring out
the left endpoint. -/

/-- `sin θ ≥ 5/6` on `[1, 3/2]`, since `θ - θ³/6 - 5/6 =
-(θ-1)(θ²+θ-5)/6 ≥ 0` there. -/
theorem sin_ge209_a {θ : ℝ} (h1 : (1 : ℝ) ≤ θ) (h2 : θ ≤ 3 / 2) :
    (5 / 6 : ℝ) ≤ Real.sin θ := by
  have hpoly : (5 / 6 : ℝ) ≤ θ - θ ^ 3 / 6 := by
    have hprod : (θ - 1) * (θ ^ 2 + θ - 5) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
      have hθθ : θ * (3 / 2 - θ) ≥ 0 :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [hθθ]
    nlinarith [hprod]
  exact hpoly.trans (Real.sin_ge_sub_cube (by linarith))

/-- `sin θ ≥ 4/5` on `[3/2, 9/5]`, since with `u = θ - 3/2 ∈ [0, 3/10]`,
`θ - θ³/6 - 4/5 = 11/80 - u/8 - 3u²/4 - u³/6 ≥ 0`. -/
theorem sin_ge209_b {θ : ℝ} (h1 : (3 / 2 : ℝ) ≤ θ) (h2 : θ ≤ 9 / 5) :
    (4 / 5 : ℝ) ≤ Real.sin θ := by
  have hu0 : (0 : ℝ) ≤ θ - 3 / 2 := by linarith
  have hu1 : (θ - 3 / 2) ≤ 3 / 10 := by linarith
  have hpoly : (4 / 5 : ℝ) ≤ θ - θ ^ 3 / 6 := by
    nlinarith [mul_nonneg hu0 (show (0 : ℝ) ≤ 3 / 10 - (θ - 3 / 2) by linarith),
      mul_nonneg (sq_nonneg (θ - 3 / 2)) (show (0 : ℝ) ≤ 3 / 10 - (θ - 3 / 2) by linarith),
      sq_nonneg (θ - 3 / 2), hu0, hu1]
  exact hpoly.trans (Real.sin_ge_sub_cube (by linarith))

/-- `sin θ ≥ 14/25` on `[3/5, 21/20]`: the polynomial `θ - θ³/6` is
increasing there (`θ² ≤ 2`) and equals `3/5 - (3/5)³/6 = 0.564` at `3/5`. -/
theorem sin_ge209_mid {θ : ℝ} (h1 : (3 / 5 : ℝ) ≤ θ) (h2 : θ ≤ 21 / 20) :
    (14 / 25 : ℝ) ≤ Real.sin θ := by
  have hpoly : (14 / 25 : ℝ) ≤ θ - θ ^ 3 / 6 := by
    have hfac : (0 : ℝ) ≤ 1 - (θ ^ 2 + (3 / 5) * θ + (3 / 5) ^ 2) / 6 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ θ + 3 / 5 by linarith)
        (show (0 : ℝ) ≤ 21 / 20 - θ by linarith), h1, h2]
    have hprod : (0 : ℝ) ≤ (θ - 3 / 5) *
        (1 - (θ ^ 2 + (3 / 5) * θ + (3 / 5) ^ 2) / 6) :=
      mul_nonneg (by linarith) hfac
    nlinarith [hprod]
  exact hpoly.trans (Real.sin_ge_sub_cube (by linarith))

/-- Polynomial bound used after reflection at `π`: for
`26/25 ≤ u ≤ 27/20`, `u - u³/6 ≥ 3/4` (increasing, value `0.8525` at the
left endpoint). -/
theorem poly_ge209_c {u : ℝ} (h1 : (26 / 25 : ℝ) ≤ u) (h2 : u ≤ 27 / 20) :
    (3 / 4 : ℝ) ≤ u - u ^ 3 / 6 := by
  have hfac : (0 : ℝ) ≤ 1 - (u ^ 2 + (26 / 25) * u + (26 / 25) ^ 2) / 6 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ u + 26 / 25 by linarith)
      (show (0 : ℝ) ≤ 27 / 20 - u by linarith), h1, h2]
  have hprod : (0 : ℝ) ≤ (u - 26 / 25) *
      (1 - (u ^ 2 + (26 / 25) * u + (26 / 25) ^ 2) / 6) :=
    mul_nonneg (by linarith) hfac
  nlinarith [hprod]

/-- Polynomial bound used after reflection at `π`: for `69/100 ≤ u ≤ 21/20`,
`u - u³/6 ≥ 1/2` (increasing, value `≈0.635` at the left endpoint). -/
theorem poly_ge209_d {u : ℝ} (h1 : (69 / 100 : ℝ) ≤ u) (h2 : u ≤ 21 / 20) :
    (1 / 2 : ℝ) ≤ u - u ^ 3 / 6 := by
  have hfac : (0 : ℝ) ≤ 1 - (u ^ 2 + (69 / 100) * u + (69 / 100) ^ 2) / 6 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ u + 69 / 100 by linarith)
      (show (0 : ℝ) ≤ 21 / 20 - u by linarith), h1, h2]
  have hprod : (0 : ℝ) ≤ (u - 69 / 100) *
      (1 - (u ^ 2 + (69 / 100) * u + (69 / 100) ^ 2) / 6) :=
    mul_nonneg (by linarith) hfac
  nlinarith [hprod]

/-- Polynomial bound used after reflection at `π`: for `17/50 ≤ u ≤ 7/10`,
`u - u³/6 ≥ 3/20` (increasing, value `≈0.333` at the left endpoint). -/
theorem poly_ge209_e {u : ℝ} (h1 : (17 / 50 : ℝ) ≤ u) (h2 : u ≤ 7 / 10) :
    (3 / 20 : ℝ) ≤ u - u ^ 3 / 6 := by
  have hfac : (0 : ℝ) ≤ 1 - (u ^ 2 + (17 / 50) * u + (17 / 50) ^ 2) / 6 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ u + 17 / 50 by linarith)
      (show (0 : ℝ) ≤ 7 / 10 - u by linarith), h1, h2]
  have hprod : (0 : ℝ) ≤ (u - 17 / 50) *
      (1 - (u ^ 2 + (17 / 50) * u + (17 / 50) ^ 2) / 6) :=
    mul_nonneg (by linarith) hfac
  nlinarith [hprod]

/-- `sin θ ≥ 3/4` on `[9/5, 21/10]`, by reflection `sin θ = sin (π - θ)`
with `π - θ ∈ [26/25, 27/20]`. -/
theorem sin_ge209_c {θ : ℝ} (h1 : (9 / 5 : ℝ) ≤ θ) (h2 : θ ≤ 21 / 10) :
    (3 / 4 : ℝ) ≤ Real.sin θ := by
  have hu1 : (26 / 25 : ℝ) ≤ Real.pi - θ := by
    have h := pi_gt209
    linarith
  have hu2 : Real.pi - θ ≤ 27 / 20 := by
    have h := pi_lt209
    linarith
  have hsin : Real.sin (Real.pi - θ) = Real.sin θ := Real.sin_pi_sub θ
  rw [← hsin]
  exact (poly_ge209_c hu1 hu2).trans (Real.sin_ge_sub_cube (by linarith))

/-- `sin θ ≥ 1/2` on `[21/10, 49/20]`, by reflection with
`π - θ ∈ [69/100, 21/20]`. -/
theorem sin_ge209_d {θ : ℝ} (h1 : (21 / 10 : ℝ) ≤ θ) (h2 : θ ≤ 49 / 20) :
    (1 / 2 : ℝ) ≤ Real.sin θ := by
  have hu1 : (69 / 100 : ℝ) ≤ Real.pi - θ := by
    have h := pi_gt209
    linarith
  have hu2 : Real.pi - θ ≤ 21 / 20 := by
    have h := pi_lt209
    linarith
  have hsin : Real.sin (Real.pi - θ) = Real.sin θ := Real.sin_pi_sub θ
  rw [← hsin]
  exact (poly_ge209_d hu1 hu2).trans (Real.sin_ge_sub_cube (by linarith))

/-- `sin θ ≥ 3/20` on `[49/20, 14/5]`, by reflection with
`π - θ ∈ [17/50, 7/10]`. -/
theorem sin_ge209_e {θ : ℝ} (h1 : (49 / 20 : ℝ) ≤ θ) (h2 : θ ≤ 14 / 5) :
    (3 / 20 : ℝ) ≤ Real.sin θ := by
  have hu1 : (17 / 50 : ℝ) ≤ Real.pi - θ := by
    have h := pi_gt209
    linarith
  have hu2 : Real.pi - θ ≤ 7 / 10 := by
    have h := pi_lt209
    linarith
  have hsin : Real.sin (Real.pi - θ) = Real.sin θ := Real.sin_pi_sub θ
  rw [← hsin]
  exact (poly_ge209_e hu1 hu2).trans (Real.sin_ge_sub_cube (by linarith))

/-- `cos θ ≥ -17/20` on `[9/5, 21/10]`, by reflection
`cos θ = -cos (π - θ)`, `π - θ ∈ [26/25, 27/20]`, and
`cos u ≤ 1 - (2/π²)·u² ≤ 1 - (1/5)·(26/25)² ≤ 17/20`. -/
theorem cos_ge209_c {θ : ℝ} (h1 : (9 / 5 : ℝ) ≤ θ) (h2 : θ ≤ 21 / 10) :
    (-17 / 20 : ℝ) ≤ Real.cos θ := by
  set u : ℝ := Real.pi - θ with hu_def
  have hu1 : (26 / 25 : ℝ) ≤ u := by
    have h := pi_gt209
    rw [hu_def]
    linarith
  have hu2 : u ≤ 27 / 20 := by
    have h := pi_lt209
    rw [hu_def]
    linarith
  have huπ : |u| ≤ Real.pi := by
    rw [abs_of_nonneg (by linarith [hu1])]
    have h := pi_gt209
    linarith [hu2]
  have hcosu := Real.cos_le_one_sub_mul_cos_sq huπ
  have hπ2 : Real.pi ^ 2 ≤ 10 := by
    have h := pi_lt209
    have hpos : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
    nlinarith [mul_nonneg hpos (show (0 : ℝ) ≤ 63 / 20 - Real.pi by linarith [h]),
      Real.pi_pos]
  have h2pi : (1 / 5 : ℝ) ≤ 2 / Real.pi ^ 2 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < Real.pi ^ 2)]
    nlinarith [hπ2]
  have hu2sq : (26 / 25 : ℝ) ^ 2 ≤ u ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hu1 2
  have hprod : (1 / 5 : ℝ) * (26 / 25) ^ 2 ≤ (2 / Real.pi ^ 2) * u ^ 2 :=
    mul_le_mul h2pi hu2sq (by norm_num) (by positivity)
  have hcosθ : Real.cos θ = -Real.cos u := by
    rw [hu_def, Real.cos_pi_sub, neg_neg]
  rw [hcosθ]
  nlinarith [hcosu, hprod]

/-! ## 3. Bracket lower bounds by zones

Write `θ = t·L` with `L = log x ≥ 0` and `t ≥ 0` (the bracket
`σ·cos θ + t·sin θ` is even in `t`, so the case `t < 0` reduces to this).
On an interval `a ≤ θ ≤ b` with `a > 0`, the constraint `θ = t·L` and
`L ≤ Lmax` give `t ≥ a / Lmax`; combined with a lower bound for `sin θ`
on the interval and an upper bound for `|cos θ|` this gives a lower bound
for the bracket, parametric in `Lmax`. The zone lemmas then only need the
case split on `θ` and exact rational arithmetic. -/

/-- From `a ≤ t·L`, `0 ≤ L ≤ Lmax`, `0 < Lmax` and `0 ≤ t`: `a/Lmax ≤ t`. -/
theorem t_ge_of209 {t L Lmax a : ℝ} (ht : 0 ≤ t) (hL : L ≤ Lmax)
    (hLmax : 0 < Lmax) (ha : a ≤ t * L) : a / Lmax ≤ t := by
  rw [div_le_iff₀ hLmax]
  exact ha.trans (mul_le_mul_of_nonneg_left hL ht)

/-- **Small-angle bracket bound:** if `0 ≤ t·L ≤ 1` then
`1/4 ≤ σ·cos(t·L) + t·sin(t·L)`, since `cos θ ≥ 1/2` and `t·sin θ ≥ 0`. -/
theorem bracket_ge209_small {σ t L : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (ht : 0 ≤ t) (hL : 0 ≤ L) (hθ : t * L ≤ 1) :
    (1 / 4 : ℝ) ≤ σ * Real.cos (t * L) + t * Real.sin (t * L) := by
  have hθ0 : (0 : ℝ) ≤ t * L := mul_nonneg ht hL
  have hθ2 : (t * L) ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ hθ0 hθ 2).trans_eq (by norm_num)
  have hcos : (1 / 2 : ℝ) ≤ Real.cos (t * L) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := t * L)
    linarith [h, hθ2]
  have hσcos : (1 / 4 : ℝ) ≤ σ * Real.cos (t * L) := by
    have h := mul_le_mul hσ1 hcos (by norm_num) (by linarith)
    norm_num at h ⊢
    linarith [h]
  have hsin0 : (0 : ℝ) ≤ t * Real.sin (t * L) := by
    apply mul_nonneg ht
    apply Real.sin_nonneg_of_nonneg_of_le_pi hθ0
    have hπ := pi_gt209
    linarith [hθ, hπ]
  linarith [hσcos, hsin0]

/-- **Bracket bound on `θ ∈ [1, 3/2]`:** `cos θ ≥ -1/8`, `sin θ ≥ 5/6`,
`t ≥ 1/Lmax`. -/
theorem bracket_ge209_B1 {σ t L Lmax : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 9 / 16) (ht : 0 ≤ t) (_hL0 : 0 ≤ L) (hL : L ≤ Lmax)
    (hLmax : 0 < Lmax) (hθ1 : (1 : ℝ) ≤ t * L) (hθ2 : t * L ≤ 3 / 2) :
    -(9 / 128 : ℝ) + (1 / Lmax) * (5 / 6) ≤
      σ * Real.cos (t * L) + t * Real.sin (t * L) := by
  have hθ0 : (0 : ℝ) ≤ t * L := by linarith
  have hcos : (-1 / 8 : ℝ) ≤ Real.cos (t * L) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := t * L)
    have hθ2' : (t * L) ^ 2 ≤ (3 / 2) ^ 2 := pow_le_pow_left₀ hθ0 hθ2 2
    nlinarith [h, hθ2']
  have hσcos : -(9 / 128 : ℝ) ≤ σ * Real.cos (t * L) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ σ by linarith)
      (show (0 : ℝ) ≤ Real.cos (t * L) + 1 / 8 by linarith),
      mul_nonneg (show (0 : ℝ) ≤ 9 / 16 - σ by linarith) (show (0 : ℝ) ≤ 1 / 8 by norm_num)]
  have hsin : (5 / 6 : ℝ) ≤ Real.sin (t * L) := sin_ge209_a hθ1 hθ2
  have htbound : (1 : ℝ) / Lmax ≤ t := t_ge_of209 ht hL hLmax hθ1
  have htsin : (1 / Lmax) * (5 / 6) ≤ t * Real.sin (t * L) :=
    mul_le_mul htbound hsin (by norm_num) ht
  linarith [hσcos, htsin]

/-- **Bracket bound on `θ ∈ [3/2, 9/5]`:** `cos θ ≥ -31/50`,
`sin θ ≥ 4/5`, `t ≥ (3/2)/Lmax`. -/
theorem bracket_ge209_B2 {σ t L Lmax : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 9 / 16) (ht : 0 ≤ t) (_hL0 : 0 ≤ L) (hL : L ≤ Lmax)
    (hLmax : 0 < Lmax) (hθ1 : (3 / 2 : ℝ) ≤ t * L) (hθ2 : t * L ≤ 9 / 5) :
    -(279 / 800 : ℝ) + ((3 / 2) / Lmax) * (4 / 5) ≤
      σ * Real.cos (t * L) + t * Real.sin (t * L) := by
  have hθ0 : (0 : ℝ) ≤ t * L := by linarith
  have hcos : (-31 / 50 : ℝ) ≤ Real.cos (t * L) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := t * L)
    have hθ2' : (t * L) ^ 2 ≤ (9 / 5) ^ 2 := pow_le_pow_left₀ hθ0 hθ2 2
    nlinarith [h, hθ2']
  have hσcos : -(279 / 800 : ℝ) ≤ σ * Real.cos (t * L) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ σ by linarith)
      (show (0 : ℝ) ≤ Real.cos (t * L) + 31 / 50 by linarith),
      mul_nonneg (show (0 : ℝ) ≤ 9 / 16 - σ by linarith) (show (0 : ℝ) ≤ 31 / 50 by norm_num)]
  have hsin : (4 / 5 : ℝ) ≤ Real.sin (t * L) := sin_ge209_b hθ1 hθ2
  have htbound : (3 / 2 : ℝ) / Lmax ≤ t := t_ge_of209 ht hL hLmax hθ1
  have htsin : ((3 / 2) / Lmax) * (4 / 5) ≤ t * Real.sin (t * L) :=
    mul_le_mul htbound hsin (by norm_num) ht
  linarith [hσcos, htsin]

/-- **Bracket bound on `θ ∈ [9/5, 21/10]`:** `cos θ ≥ -17/20`,
`sin θ ≥ 3/4`, `t ≥ (9/5)/Lmax`. -/
theorem bracket_ge209_B3 {σ t L Lmax : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 9 / 16) (ht : 0 ≤ t) (_hL0 : 0 ≤ L) (hL : L ≤ Lmax)
    (hLmax : 0 < Lmax) (hθ1 : (9 / 5 : ℝ) ≤ t * L) (hθ2 : t * L ≤ 21 / 10) :
    -(153 / 320 : ℝ) + ((9 / 5) / Lmax) * (3 / 4) ≤
      σ * Real.cos (t * L) + t * Real.sin (t * L) := by
  have hcos : (-17 / 20 : ℝ) ≤ Real.cos (t * L) := cos_ge209_c hθ1 hθ2
  have hσcos : -(153 / 320 : ℝ) ≤ σ * Real.cos (t * L) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ σ by linarith)
      (show (0 : ℝ) ≤ Real.cos (t * L) + 17 / 20 by linarith),
      mul_nonneg (show (0 : ℝ) ≤ 9 / 16 - σ by linarith) (show (0 : ℝ) ≤ 17 / 20 by norm_num)]
  have hsin : (3 / 4 : ℝ) ≤ Real.sin (t * L) := sin_ge209_c hθ1 hθ2
  have htbound : (9 / 5 : ℝ) / Lmax ≤ t := t_ge_of209 ht hL hLmax hθ1
  have htsin : ((9 / 5) / Lmax) * (3 / 4) ≤ t * Real.sin (t * L) :=
    mul_le_mul htbound hsin (by norm_num) ht
  linarith [hσcos, htsin]

/-- **Bracket bound on `θ ∈ [21/10, 49/20]`:** `cos θ ≥ -1`,
`sin θ ≥ 1/2`, `t ≥ (21/10)/Lmax`. -/
theorem bracket_ge209_B4 {σ t L Lmax : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 9 / 16) (ht : 0 ≤ t) (_hL0 : 0 ≤ L) (hL : L ≤ Lmax)
    (hLmax : 0 < Lmax) (hθ1 : (21 / 10 : ℝ) ≤ t * L) (hθ2 : t * L ≤ 49 / 20) :
    -(9 / 16 : ℝ) + ((21 / 10) / Lmax) * (1 / 2) ≤
      σ * Real.cos (t * L) + t * Real.sin (t * L) := by
  have hcos : (-1 : ℝ) ≤ Real.cos (t * L) := Real.neg_one_le_cos _
  have hσcos : -(9 / 16 : ℝ) ≤ σ * Real.cos (t * L) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ σ by linarith)
      (show (0 : ℝ) ≤ Real.cos (t * L) + 1 by linarith),
      mul_nonneg (show (0 : ℝ) ≤ 9 / 16 - σ by linarith) (show (0 : ℝ) ≤ (1 : ℝ) by norm_num)]
  have hsin : (1 / 2 : ℝ) ≤ Real.sin (t * L) := sin_ge209_d hθ1 hθ2
  have htbound : (21 / 10 : ℝ) / Lmax ≤ t := t_ge_of209 ht hL hLmax hθ1
  have htsin : ((21 / 10) / Lmax) * (1 / 2) ≤ t * Real.sin (t * L) :=
    mul_le_mul htbound hsin (by norm_num) ht
  linarith [hσcos, htsin]

/-- **Bracket bound on `θ ∈ [49/20, 14/5]`:** `cos θ ≥ -1`,
`sin θ ≥ 3/20`, `t ≥ (49/20)/Lmax`. -/
theorem bracket_ge209_B5 {σ t L Lmax : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 9 / 16) (ht : 0 ≤ t) (_hL0 : 0 ≤ L) (hL : L ≤ Lmax)
    (hLmax : 0 < Lmax) (hθ1 : (49 / 20 : ℝ) ≤ t * L) (hθ2 : t * L ≤ 14 / 5) :
    -(9 / 16 : ℝ) + ((49 / 20) / Lmax) * (3 / 20) ≤
      σ * Real.cos (t * L) + t * Real.sin (t * L) := by
  have hcos : (-1 : ℝ) ≤ Real.cos (t * L) := Real.neg_one_le_cos _
  have hσcos : -(9 / 16 : ℝ) ≤ σ * Real.cos (t * L) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ σ by linarith)
      (show (0 : ℝ) ≤ Real.cos (t * L) + 1 by linarith),
      mul_nonneg (show (0 : ℝ) ≤ 9 / 16 - σ by linarith) (show (0 : ℝ) ≤ (1 : ℝ) by norm_num)]
  have hsin : (3 / 20 : ℝ) ≤ Real.sin (t * L) := sin_ge209_e hθ1 hθ2
  have htbound : (49 / 20 : ℝ) / Lmax ≤ t := t_ge_of209 ht hL hLmax hθ1
  have htsin : ((49 / 20) / Lmax) * (3 / 20) ≤ t * Real.sin (t * L) :=
    mul_le_mul htbound hsin (by norm_num) ht
  linarith [hσcos, htsin]

/-- The bracket is even in `t`: replacing `t` by `-t` does not change it. -/
theorem bracket_even209 {σ t L : ℝ} :
    σ * Real.cos ((-t) * L) + (-t) * Real.sin ((-t) * L) =
      σ * Real.cos (t * L) + t * Real.sin (t * L) := by
  rw [show (-t) * L = -(t * L) by ring, Real.cos_neg, Real.sin_neg]
  ring

/-- **Zone 1 bracket bound (`t ≥ 0`):** for `1/2 ≤ σ ≤ 9/16`,
`0 ≤ t ≤ 1/2` and `1 ≤ x ≤ 8`, `σ·cos(t·log x) + t·sin(t·log x) ≥ 1/3`.
Here `θ = t·log x ≤ 21/20`; for `θ ≤ 3/5` use `cos θ ≥ 41/50`, and for
`θ ≥ 3/5` use `sin θ ≥ 14/25` with `t ≥ (3/5)/(21/10) = 2/7`. -/
theorem bracket_ge209_zone1_nonneg {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (_hσ2 : σ ≤ 9 / 16) (ht0 : 0 ≤ t) (htT : t ≤ 1 / 2) (hx1 : (1 : ℝ) ≤ x)
    (hx2 : x ≤ 8) :
    (1 / 3 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hL : Real.log x ≤ 21 / 10 := log_le_eight209 hx0 hx2
  have hθ0 : (0 : ℝ) ≤ t * Real.log x := mul_nonneg ht0 hL0
  have hθmax : t * Real.log x ≤ 21 / 20 := by
    have h := mul_le_mul htT hL hL0 (by norm_num)
    norm_num at h ⊢
    linarith [h]
  rcases le_or_gt (t * Real.log x) (3 / 5) with hθsmall | hθlarge
  · have hcos : (41 / 50 : ℝ) ≤ Real.cos (t * Real.log x) := by
      have h := Real.one_sub_sq_div_two_le_cos (x := t * Real.log x)
      have hθ2' : (t * Real.log x) ^ 2 ≤ (3 / 5) ^ 2 :=
        pow_le_pow_left₀ hθ0 hθsmall 2
      nlinarith [h, hθ2']
    have hσcos : (41 / 100 : ℝ) ≤ σ * Real.cos (t * Real.log x) := by
      have h := mul_le_mul hσ1 hcos (by norm_num) (by linarith)
      norm_num at h ⊢
      linarith [h]
    have hsin0 : (0 : ℝ) ≤ t * Real.sin (t * Real.log x) := by
      apply mul_nonneg ht0
      apply Real.sin_nonneg_of_nonneg_of_le_pi hθ0
      have hπ := pi_gt209
      linarith [hθsmall, hπ]
    linarith [hσcos, hsin0]
  · have hsin : (14 / 25 : ℝ) ≤ Real.sin (t * Real.log x) :=
      sin_ge209_mid hθlarge.le hθmax
    have htbound : (2 / 7 : ℝ) ≤ t := by
      have h := t_ge_of209 ht0 hL (by norm_num) hθlarge.le
      norm_num at h ⊢
      linarith [h]
    have htsin : (4 / 25 : ℝ) ≤ t * Real.sin (t * Real.log x) := by
      have h := mul_le_mul htbound hsin (by norm_num) ht0
      norm_num at h ⊢
      linarith [h]
    have hcos : (359 / 800 : ℝ) ≤ Real.cos (t * Real.log x) := by
      have h := Real.one_sub_sq_div_two_le_cos (x := t * Real.log x)
      have hθ2' : (t * Real.log x) ^ 2 ≤ (21 / 20) ^ 2 :=
        pow_le_pow_left₀ hθ0 hθmax 2
      nlinarith [h, hθ2']
    have hσcos : (359 / 1600 : ℝ) ≤ σ * Real.cos (t * Real.log x) := by
      have h := mul_le_mul hσ1 hcos (by norm_num) (by linarith)
      norm_num at h ⊢
      linarith [h]
    norm_num at hσcos htsin ⊢
    linarith [hσcos, htsin]

/-- **Zone 2 bracket bound (`t ≥ 0`):** for `0 ≤ t ≤ 1/2` and `x ≤ 64`,
the bracket is `≥ -1/5` (`θ ≤ 21/10`, cases B1–B3 with `Lmax = 21/5`). -/
theorem bracket_ge209_zone2_nonneg {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 9 / 16) (ht0 : 0 ≤ t) (htT : t ≤ 1 / 2) (hx1 : (1 : ℝ) ≤ x)
    (hx2 : x ≤ 64) :
    (-1 / 5 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hL : Real.log x ≤ 21 / 5 := log_le_sixtyfour209 hx0 hx2
  have hθmax : t * Real.log x ≤ 21 / 10 := by
    have h := mul_le_mul htT hL hL0 (by norm_num)
    norm_num at h ⊢
    linarith [h]
  rcases le_or_gt (t * Real.log x) 1 with hθ | hθ
  · have h := bracket_ge209_small hσ1 ht0 hL0 hθ
    linarith [h]
  · rcases le_or_gt (t * Real.log x) (3 / 2) with hθ2 | hθ2
    · have hB := bracket_ge209_B1 hσ1 hσ2 ht0 hL0 hL (by norm_num) hθ.le hθ2
      have hnum : (-1 / 5 : ℝ) ≤ -(9 / 128) + (1 / (21 / 5 : ℝ)) * (5 / 6) := by
        norm_num
      linarith [hB, hnum]
    · rcases le_or_gt (t * Real.log x) (9 / 5) with hθ3 | hθ3
      · have hB := bracket_ge209_B2 hσ1 hσ2 ht0 hL0 hL (by norm_num) hθ2.le hθ3
        have hnum : (-1 / 5 : ℝ) ≤
            -(279 / 800 : ℝ) + ((3 / 2) / (21 / 5 : ℝ)) * (4 / 5) := by norm_num
        linarith [hB, hnum]
      · have hB := bracket_ge209_B3 hσ1 hσ2 ht0 hL0 hL (by norm_num) hθ3.le hθmax
        have hnum : (-1 / 5 : ℝ) ≤
            -(153 / 320 : ℝ) + ((9 / 5) / (21 / 5 : ℝ)) * (3 / 4) := by norm_num
        linarith [hB, hnum]

/-- **Zone 3a bracket bound (`t ≥ 0`):** for `0 ≤ t ≤ 1/2` and `x ≤ 128`,
the bracket is `≥ -2/5` (`θ ≤ 49/20`, cases B1–B4 with `Lmax = 49/10`). -/
theorem bracket_ge209_zone3a_nonneg {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 9 / 16) (ht0 : 0 ≤ t) (htT : t ≤ 1 / 2) (hx1 : (1 : ℝ) ≤ x)
    (hx2 : x ≤ 128) :
    (-2 / 5 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hL : Real.log x ≤ 49 / 10 := log_le_128209 hx0 hx2
  have hθmax : t * Real.log x ≤ 49 / 20 := by
    have h := mul_le_mul htT hL hL0 (by norm_num)
    norm_num at h ⊢
    linarith [h]
  rcases le_or_gt (t * Real.log x) 1 with hθ | hθ
  · have h := bracket_ge209_small hσ1 ht0 hL0 hθ
    linarith [h]
  · rcases le_or_gt (t * Real.log x) (3 / 2) with hθ2 | hθ2
    · have hB := bracket_ge209_B1 hσ1 hσ2 ht0 hL0 hL (by norm_num) hθ.le hθ2
      have hnum : (-2 / 5 : ℝ) ≤ -(9 / 128) + (1 / (49 / 10 : ℝ)) * (5 / 6) := by
        norm_num
      linarith [hB, hnum]
    · rcases le_or_gt (t * Real.log x) (9 / 5) with hθ3 | hθ3
      · have hB := bracket_ge209_B2 hσ1 hσ2 ht0 hL0 hL (by norm_num) hθ2.le hθ3
        have hnum : (-2 / 5 : ℝ) ≤
            -(279 / 800 : ℝ) + ((3 / 2) / (49 / 10 : ℝ)) * (4 / 5) := by norm_num
        linarith [hB, hnum]
      · rcases le_or_gt (t * Real.log x) (21 / 10) with hθ4 | hθ4
        · have hB := bracket_ge209_B3 hσ1 hσ2 ht0 hL0 hL (by norm_num) hθ3.le hθ4
          have hnum : (-2 / 5 : ℝ) ≤
              -(153 / 320 : ℝ) + ((9 / 5) / (49 / 10 : ℝ)) * (3 / 4) := by norm_num
          linarith [hB, hnum]
        · have hB := bracket_ge209_B4 hσ1 hσ2 ht0 hL0 hL (by norm_num) hθ4.le hθmax
          have hnum : (-2 / 5 : ℝ) ≤
              -(9 / 16 : ℝ) + ((21 / 10) / (49 / 10 : ℝ)) * (1 / 2) := by norm_num
          linarith [hB, hnum]

/-- **Zone 3b1 bracket bound (`t ≥ 0`):** for `0 ≤ t ≤ 1/2` and `x ≤ 256`,
the bracket is `≥ -1/2` (`θ ≤ 14/5`, cases B1–B5 with `Lmax = 28/5`). -/
theorem bracket_ge209_zone3b1_nonneg {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 9 / 16) (ht0 : 0 ≤ t) (htT : t ≤ 1 / 2) (hx1 : (1 : ℝ) ≤ x)
    (hx2 : x ≤ 256) :
    (-1 / 2 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hL : Real.log x ≤ 28 / 5 := log_le_256209 hx0 hx2
  have hθmax : t * Real.log x ≤ 14 / 5 := by
    have h := mul_le_mul htT hL hL0 (by norm_num)
    norm_num at h ⊢
    linarith [h]
  rcases le_or_gt (t * Real.log x) 1 with hθ | hθ
  · have h := bracket_ge209_small hσ1 ht0 hL0 hθ
    linarith [h]
  · rcases le_or_gt (t * Real.log x) (3 / 2) with hθ2 | hθ2
    · have hB := bracket_ge209_B1 hσ1 hσ2 ht0 hL0 hL (by norm_num) hθ.le hθ2
      have hnum : (-1 / 2 : ℝ) ≤ -(9 / 128) + (1 / (28 / 5 : ℝ)) * (5 / 6) := by
        norm_num
      linarith [hB, hnum]
    · rcases le_or_gt (t * Real.log x) (9 / 5) with hθ3 | hθ3
      · have hB := bracket_ge209_B2 hσ1 hσ2 ht0 hL0 hL (by norm_num) hθ2.le hθ3
        have hnum : (-1 / 2 : ℝ) ≤
            -(279 / 800 : ℝ) + ((3 / 2) / (28 / 5 : ℝ)) * (4 / 5) := by norm_num
        linarith [hB, hnum]
      · rcases le_or_gt (t * Real.log x) (21 / 10) with hθ4 | hθ4
        · have hB := bracket_ge209_B3 hσ1 hσ2 ht0 hL0 hL (by norm_num) hθ3.le hθ4
          have hnum : (-1 / 2 : ℝ) ≤
              -(153 / 320 : ℝ) + ((9 / 5) / (28 / 5 : ℝ)) * (3 / 4) := by norm_num
          linarith [hB, hnum]
        · rcases le_or_gt (t * Real.log x) (49 / 20) with hθ5 | hθ5
          · have hB := bracket_ge209_B4 hσ1 hσ2 ht0 hL0 hL (by norm_num) hθ4.le hθ5
            have hnum : (-1 / 2 : ℝ) ≤
                -(9 / 16 : ℝ) + ((21 / 10) / (28 / 5 : ℝ)) * (1 / 2) := by norm_num
            linarith [hB, hnum]
          · have hB := bracket_ge209_B5 hσ1 hσ2 ht0 hL0 hL (by norm_num) hθ5.le hθmax
            have hnum : (-1 / 2 : ℝ) ≤
                -(9 / 16 : ℝ) + ((49 / 20) / (28 / 5 : ℝ)) * (3 / 20) := by norm_num
            linarith [hB, hnum]

/-- **Wide bracket bound (`t ≥ 0`, Tier C):** for `0 ≤ t ≤ 1` and
`1 ≤ x ≤ 8`, the bracket is `≥ 4/25` (`θ ≤ 21/10`, cases B1–B3 with
`Lmax = 21/10`; the worst case is `θ ∈ [9/5, 21/10]`, giving
`-153/320 + 9/14 = 369/2240 ≥ 4/25`). -/
theorem bracket_ge209_wide_nonneg {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 9 / 16) (ht0 : 0 ≤ t) (htT : t ≤ 1) (hx1 : (1 : ℝ) ≤ x)
    (hx2 : x ≤ 8) :
    (4 / 25 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hL : Real.log x ≤ 21 / 10 := log_le_eight209 hx0 hx2
  have hθmax : t * Real.log x ≤ 21 / 10 := by
    have h := mul_le_mul htT hL hL0 (by norm_num)
    norm_num at h ⊢
    linarith [h]
  rcases le_or_gt (t * Real.log x) 1 with hθ | hθ
  · have h := bracket_ge209_small hσ1 ht0 hL0 hθ
    linarith [h]
  · rcases le_or_gt (t * Real.log x) (3 / 2) with hθ2 | hθ2
    · have hB := bracket_ge209_B1 hσ1 hσ2 ht0 hL0 hL (by norm_num) hθ.le hθ2
      have hnum : (4 / 25 : ℝ) ≤ -(9 / 128) + (1 / (21 / 10 : ℝ)) * (5 / 6) := by
        norm_num
      linarith [hB, hnum]
    · rcases le_or_gt (t * Real.log x) (9 / 5) with hθ3 | hθ3
      · have hB := bracket_ge209_B2 hσ1 hσ2 ht0 hL0 hL (by norm_num) hθ2.le hθ3
        have hnum : (4 / 25 : ℝ) ≤
            -(279 / 800 : ℝ) + ((3 / 2) / (21 / 10 : ℝ)) * (4 / 5) := by norm_num
        linarith [hB, hnum]
      · have hB := bracket_ge209_B3 hσ1 hσ2 ht0 hL0 hL (by norm_num) hθ3.le hθmax
        have hnum : (4 / 25 : ℝ) ≤
            -(153 / 320 : ℝ) + ((9 / 5) / (21 / 10 : ℝ)) * (3 / 4) := by norm_num
        linarith [hB, hnum]

/-- **Zone 1 bracket bound (`|t| ≤ 1/2`):** `σ·cos(t·log x) + t·sin(t·log x)
≥ 1/3` for `1 ≤ x ≤ 8`, by evenness in `t`. -/
theorem bracket_ge209_zone1 {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 9 / 16) (ht : |t| ≤ 1 / 2) (hx1 : (1 : ℝ) ≤ x) (hx2 : x ≤ 8) :
    (1 / 3 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  rcases le_total 0 t with ht0 | ht0
  · exact bracket_ge209_zone1_nonneg hσ1 hσ2 ht0 (abs_le.mp ht).2 hx1 hx2
  · rw [← bracket_even209 (σ := σ) (t := t) (L := Real.log x)]
    exact bracket_ge209_zone1_nonneg hσ1 hσ2 (by linarith) (by linarith [abs_le.mp ht]) hx1 hx2

/-- **Zone 2 bracket bound (`|t| ≤ 1/2`):** bracket `≥ -1/5` for `x ≤ 64`. -/
theorem bracket_ge209_zone2 {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 9 / 16) (ht : |t| ≤ 1 / 2) (hx1 : (1 : ℝ) ≤ x) (hx2 : x ≤ 64) :
    (-1 / 5 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  rcases le_total 0 t with ht0 | ht0
  · exact bracket_ge209_zone2_nonneg hσ1 hσ2 ht0 (abs_le.mp ht).2 hx1 hx2
  · rw [← bracket_even209 (σ := σ) (t := t) (L := Real.log x)]
    exact bracket_ge209_zone2_nonneg hσ1 hσ2 (by linarith) (by linarith [abs_le.mp ht]) hx1 hx2

/-- **Zone 3a bracket bound (`|t| ≤ 1/2`):** bracket `≥ -2/5` for `x ≤ 128`. -/
theorem bracket_ge209_zone3a {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 9 / 16) (ht : |t| ≤ 1 / 2) (hx1 : (1 : ℝ) ≤ x) (hx2 : x ≤ 128) :
    (-2 / 5 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  rcases le_total 0 t with ht0 | ht0
  · exact bracket_ge209_zone3a_nonneg hσ1 hσ2 ht0 (abs_le.mp ht).2 hx1 hx2
  · rw [← bracket_even209 (σ := σ) (t := t) (L := Real.log x)]
    exact bracket_ge209_zone3a_nonneg hσ1 hσ2 (by linarith) (by linarith [abs_le.mp ht]) hx1 hx2

/-- **Zone 3b1 bracket bound (`|t| ≤ 1/2`):** bracket `≥ -1/2` for `x ≤ 256`. -/
theorem bracket_ge209_zone3b1 {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 9 / 16) (ht : |t| ≤ 1 / 2) (hx1 : (1 : ℝ) ≤ x) (hx2 : x ≤ 256) :
    (-1 / 2 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  rcases le_total 0 t with ht0 | ht0
  · exact bracket_ge209_zone3b1_nonneg hσ1 hσ2 ht0 (abs_le.mp ht).2 hx1 hx2
  · rw [← bracket_even209 (σ := σ) (t := t) (L := Real.log x)]
    exact bracket_ge209_zone3b1_nonneg hσ1 hσ2 (by linarith) (by linarith [abs_le.mp ht]) hx1 hx2

/-- **Wide bracket bound (`|t| ≤ 1`, Tier C):** for `1 ≤ x ≤ 8`,
`σ·cos(t·log x) + t·sin(t·log x) ≥ 4/25`, by evenness in `t`. -/
theorem bracket_ge209_wide {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 9 / 16) (ht : |t| ≤ 1) (hx1 : (1 : ℝ) ≤ x) (hx2 : x ≤ 8) :
    (4 / 25 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  rcases le_total 0 t with ht0 | ht0
  · exact bracket_ge209_wide_nonneg hσ1 hσ2 ht0 (abs_le.mp ht).2 hx1 hx2
  · rw [← bracket_even209 (σ := σ) (t := t) (L := Real.log x)]
    exact bracket_ge209_wide_nonneg hσ1 hσ2 (by linarith) (by linarith [abs_le.mp ht]) hx1 hx2

/-! ## 4. Per-pair real-part bound with a general bracket constant, and pair weights

This section generalises Phase 208's `re_etaPair_ge208`: the constant
`7/64` is replaced by an arbitrary `c` assumed to lower-bound the bracket
on the pair interval. Since `Re (etaPair s k) = ∫_{2k+1}^{2k+2}
x^{-σ-1}·(bracket) dx` and `∫ x^{-σ-1} = ((2k+1)^{-σ} - (2k+2)^{-σ})/σ`,
the bound follows by integral monotonicity. -/

/-- **General per-pair real-part bound:** if the bracket
`σ·cos(t·log x) + t·sin(t·log x)` is `≥ c` on `[2k+1, 2k+2]`, then
`Re (etaPair s k) ≥ c·((2k+1)^{-σ} - (2k+2)^{-σ})/σ`. -/
theorem re_etaPair_ge209W {s : ℂ} (hspos : 0 < s.re) {k : ℕ} {c : ℝ}
    (hc : ∀ x : ℝ, (((2 * k + 1 : ℕ)) : ℝ) ≤ x → x ≤ (((2 * k + 2 : ℕ)) : ℝ) →
      c ≤ s.re * Real.cos (s.im * Real.log x) + s.im * Real.sin (s.im * Real.log x)) :
    c * ((((2 * k + 1 : ℕ)) : ℝ) ^ (-s.re) -
        (((2 * k + 2 : ℕ)) : ℝ) ^ (-s.re)) / s.re ≤ (etaPair203 s k).re := by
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
  have hform := etaPair_eq_s_mul_integral208 s hspos k
  have hre_eq : (etaPair203 s k).re =
      ∫ x in a..b, (s * ((x : ℂ)) ^ (-s - 1)).re := by
    calc (etaPair203 s k).re
        = (s * ∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).re := by
          rw [hform]
      _ = (∫ x in a..b, s * ((x : ℂ)) ^ (-s - 1)).re := by
          rw [intervalIntegral.integral_const_mul]
      _ = ∫ x in a..b, (s * ((x : ℂ)) ^ (-s - 1)).re := by
          simpa using (intervalIntegral.intervalIntegral_re hIntSF).symm
  have hIntReSF : IntervalIntegrable (fun x : ℝ => (s * ((x : ℂ)) ^ (-s - 1)).re)
      volume a b :=
    (Complex.continuous_re.comp_continuousOn (hcont.const_mul s)).intervalIntegrable_of_Icc hab
  have hmem209 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    intro h
    linarith [h.1, ha1]
  have hIntBound : IntervalIntegrable (fun x : ℝ => c * x ^ (-s.re - 1))
      volume a b :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr hmem209)).const_mul _
  have hpt : ∀ x ∈ Set.Icc a b,
      c * x ^ (-s.re - 1) ≤ (s * ((x : ℂ)) ^ (-s - 1)).re := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1, ha1]
    rw [mul_cpow_re208 hxpos s]
    have hbracket := hc x hx.1 hx.2
    have hnn : (0 : ℝ) ≤ x ^ (-s.re - 1) := Real.rpow_nonneg hxpos.le _
    calc c * x ^ (-s.re - 1)
        ≤ (s.re * Real.cos (s.im * Real.log x) +
            s.im * Real.sin (s.im * Real.log x)) * x ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right hbracket hnn
      _ = x ^ (-s.re - 1) * (s.re * Real.cos (s.im * Real.log x) +
            s.im * Real.sin (s.im * Real.log x)) := by ring
  have hIntMono := intervalIntegral.integral_mono_on hab hIntBound hIntReSF hpt
  have hIntVal : (∫ x in a..b, c * x ^ (-s.re - 1)) =
      c * (a ^ (-s.re) - b ^ (-s.re)) / s.re := by
    rw [intervalIntegral.integral_const_mul, hb_eq,
      integral_rpow_eq208 hspos (a := a) (by linarith [ha1])]
    ring
  rw [hre_eq]
  exact hIntVal.ge.trans hIntMono

/-- **Tier C per-pair bound (`|t| ≤ 1`, `k < 4`):**
`Re (etaPair s k) ≥ (4/25)·((2k+1)^{-σ} - (2k+2)^{-σ})/σ`, from
`bracket_ge209_wide` on `[2k+1, 2k+2] ⊆ [1, 8]`. -/
theorem re_etaPair_ge209_wide {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re)
    (hσ2 : s.re ≤ 9 / 16) (ht : |s.im| ≤ 1) {k : ℕ} (hk : k < 4) :
    (4 / 25 : ℝ) * ((((2 * k + 1 : ℕ)) : ℝ) ^ (-s.re) -
        (((2 * k + 2 : ℕ)) : ℝ) ^ (-s.re)) / s.re ≤ (etaPair203 s k).re := by
  apply re_etaPair_ge209W (by linarith)
  intro x hx1 hx2
  apply bracket_ge209_wide hσ1 hσ2 ht _ _
  · exact (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1) :
      (1 : ℝ) ≤ (((2 * k + 1 : ℕ)) : ℝ)).trans hx1
  · have h2 : x ≤ (8 : ℝ) := by
      refine hx2.trans ?_
      have h3 : (((2 * k + 2 : ℕ)) : ℝ) ≤ (8 : ℝ) := by
        exact_mod_cast (by omega : 2 * k + 2 ≤ 8)
      exact h3
    exact h2

/-- The pair weight `w_k = ((2k+1)^{-σ} - (2k+2)^{-σ}) / σ =
∫_{2k+1}^{2k+2} x^{-σ-1} dx`. -/
def pairWeight209 (σ : ℝ) (k : ℕ) : ℝ :=
  ((((2 * k + 1 : ℕ)) : ℝ) ^ (-σ) - (((2 * k + 2 : ℕ)) : ℝ) ^ (-σ)) / σ

/-- The pair weight is the integral of `x^{-σ-1}` over the pair interval. -/
theorem pairWeight209_eq_integral {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    pairWeight209 σ k =
      ∫ x in (((2 * k + 1 : ℕ)) : ℝ)..(((2 * k + 1 : ℕ)) : ℝ) + 1, x ^ (-σ - 1) := by
  unfold pairWeight209
  rw [integral_rpow_eq208 hσ (a := (((2 * k + 1 : ℕ)) : ℝ))
    (by exact_mod_cast (by omega : 0 < 2 * k + 1))]
  have hb : (((2 * k + 2 : ℕ)) : ℝ) = (((2 * k + 1 : ℕ)) : ℝ) + 1 := by
    push_cast
    ring
  rw [hb]

/-- The pair weight is nonnegative. -/
theorem pairWeight209_nonneg {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    (0 : ℝ) ≤ pairWeight209 σ k := by
  unfold pairWeight209
  apply div_nonneg _ hσ.le
  have hle : (((2 * k + 2 : ℕ)) : ℝ) ^ (-σ) ≤ (((2 * k + 1 : ℕ)) : ℝ) ^ (-σ) := by
    apply rpow_le_rpow_of_nonpos205 (by exact_mod_cast (by omega : 0 < 2 * k + 1))
    · exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
    · linarith
  linarith [hle]

/-- **Upper bound for the pair weight:** for `σ ≥ 1/2`,
`w_k ≤ (2k+1)^{-3/2}`, by Phase 208's upper secant bound
`a^{-σ} - (a+1)^{-σ} ≤ σ·a^{-σ-1}` and `a^{-σ-1} ≤ a^{-3/2}`. -/
theorem pairWeight209_le {σ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) (k : ℕ) :
    pairWeight209 σ k ≤ (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hσ : (0 : ℝ) < σ := by linarith
  set a : ℝ := (((2 * k + 1 : ℕ)) : ℝ) with ha_def
  have ha1 : (1 : ℝ) ≤ a := by
    rw [ha_def]
    exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
  have hb : (((2 * k + 2 : ℕ)) : ℝ) = a + 1 := by
    rw [ha_def]
    push_cast
    ring
  have hupper : a ^ (-σ) - (a + 1) ^ (-σ) ≤ σ * a ^ (-σ - 1) :=
    rpow_diff_upper208 hσ (by linarith [ha1])
  have hle : a ^ (-σ - 1) ≤ a ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)
  unfold pairWeight209
  rw [hb, ← ha_def]
  rw [div_le_iff₀ hσ]
  have h2 : σ * a ^ (-σ - 1) ≤ σ * a ^ (-(3 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hle hσ.le
  linarith [hupper, h2]

/-- **Factor lemma:** for `1 ≤ x ≤ 8` and `σ ≤ 9/16`,
`(7/8)·x^{-3/2} ≤ x^{-σ-1}`, because `x^{-σ-1} ≥ x^{-25/16} =
x^{-3/2}·x^{-1/16}` and `x^{-1/16} ≥ 7/8` (i.e. `x^{1/16} ≤ 8/7`, since
`8 ≤ (8/7)^{16}`). -/
theorem rpow209_factor {σ x : ℝ} (hσ2 : σ ≤ 9 / 16) (hx1 : (1 : ℝ) ≤ x)
    (hx8 : x ≤ 8) :
    (7 / 8 : ℝ) * x ^ (-(3 / 2 : ℝ)) ≤ x ^ (-σ - 1) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have h1 : x ^ (-(25 / 16 : ℝ)) ≤ x ^ (-σ - 1) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hsplit : x ^ (-(25 / 16 : ℝ)) = x ^ (-(3 / 2 : ℝ)) * x ^ (-(1 / 16 : ℝ)) := by
    rw [← Real.rpow_add hx0]
    congr 1
    norm_num
  have h16 : x ^ ((16 : ℝ)⁻¹) ≤ 8 / 7 := by
    rw [Real.rpow_inv_le_iff_of_pos hx0.le (by norm_num) (by norm_num)]
    have e : ((8 / 7 : ℝ)) ^ (16 : ℝ) = (8 / 7) ^ 16 := by
      rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e]
    have h8 : (8 : ℝ) ≤ (8 / 7) ^ 16 := by norm_num
    linarith [hx8, h8]
  have hinv16 : (7 / 8 : ℝ) ≤ x ^ (-(1 / 16 : ℝ)) := by
    have hpos16 : (0 : ℝ) < x ^ ((16 : ℝ)⁻¹) := by positivity
    have h2 : ((8 / 7 : ℝ))⁻¹ ≤ (x ^ ((16 : ℝ)⁻¹))⁻¹ :=
      (inv_le_inv₀ (show (0 : ℝ) < 8 / 7 by norm_num) hpos16).mpr h16
    have e1 : (-(1 / 16 : ℝ)) = -((16 : ℝ)⁻¹) := by norm_num
    have e2 : ((8 / 7 : ℝ))⁻¹ = 7 / 8 := by norm_num
    rw [e2] at h2
    rw [e1, Real.rpow_neg hx0.le]
    exact h2
  calc (7 / 8 : ℝ) * x ^ (-(3 / 2 : ℝ))
      = x ^ (-(3 / 2 : ℝ)) * (7 / 8) := by ring
    _ ≤ x ^ (-(3 / 2 : ℝ)) * x ^ (-(1 / 16 : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv16 (Real.rpow_nonneg hx0.le _)
    _ = x ^ (-(25 / 16 : ℝ)) := hsplit.symm
    _ ≤ x ^ (-σ - 1) := h1

/-- **Lower bound for the pair weight on the first zone** (`k < 4`, so
`a = 2k+1 ≤ 7`): splitting the integral at the midpoint,
`w_k ≥ (1/2)·[f(a+1/2) + f(a+1)] ≥ (7/16)·[(a+1/2)^{-3/2} + (a+1)^{-3/2}]`
by `rpow209_factor`. -/
theorem pairWeight209_ge_half {σ : ℝ} (hσ2 : σ ≤ 9 / 16) (hσpos : 0 < σ)
    {k : ℕ} (hk : k < 4) :
    (7 / 16 : ℝ) * ((((2 * k + 1 : ℕ)) : ℝ) + 1 / 2) ^ (-(3 / 2 : ℝ)) +
        (7 / 16) * ((((2 * k + 1 : ℕ)) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤
      pairWeight209 σ k := by
  set a : ℝ := (((2 * k + 1 : ℕ)) : ℝ) with ha_def
  have ha1 : (1 : ℝ) ≤ a := by
    rw [ha_def]
    exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
  have ha7 : a ≤ 7 := by
    rw [ha_def]
    exact_mod_cast (by omega : 2 * k + 1 ≤ 7)
  set m : ℝ := a + 1 / 2 with hm_def
  have hmem1 : (0 : ℝ) ∉ Set.uIcc a m := by
    rw [Set.uIcc_of_le (by rw [hm_def]; linarith)]
    intro h
    linarith [h.1, ha1]
  have hmem2 : (0 : ℝ) ∉ Set.uIcc m (a + 1) := by
    rw [Set.uIcc_of_le (by rw [hm_def]; linarith)]
    intro h
    linarith [h.1, ha1]
  have hint1 : IntervalIntegrable (fun x : ℝ => x ^ (-σ - 1)) volume a m :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hmem1)
  have hint2 : IntervalIntegrable (fun x : ℝ => x ^ (-σ - 1)) volume m (a + 1) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hmem2)
  have hIntVal : pairWeight209 σ k =
      (∫ x in a..m, x ^ (-σ - 1)) + (∫ x in m..(a + 1), x ^ (-σ - 1)) := by
    calc pairWeight209 σ k = ∫ x in a..(a + 1), x ^ (-σ - 1) := by
          rw [pairWeight209_eq_integral hσpos k, ← ha_def]
      _ = (∫ x in a..m, x ^ (-σ - 1)) + (∫ x in m..(a + 1), x ^ (-σ - 1)) :=
          (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hhalf1 : (1 / 2 : ℝ) * m ^ (-σ - 1) ≤ ∫ x in a..m, x ^ (-σ - 1) := by
    have hmono : ∫ _x in a..m, m ^ (-σ - 1) ≤ ∫ x in a..m, x ^ (-σ - 1) := by
      apply intervalIntegral.integral_mono_on (by rw [hm_def]; linarith)
        intervalIntegrable_const hint1
      intro x hx
      have hx0 : (0 : ℝ) < x := by linarith [hx.1, ha1]
      exact rpow_le_rpow_of_nonpos205 hx0 hx.2 (by linarith [hσpos])
    have hconst : ∫ _x in a..m, m ^ (-σ - 1) = (1 / 2) * m ^ (-σ - 1) := by
      rw [intervalIntegral.integral_const, hm_def]
      simp only [smul_eq_mul]
      ring
    rw [hconst] at hmono
    exact hmono
  have hhalf2 : (1 / 2 : ℝ) * (a + 1) ^ (-σ - 1) ≤ ∫ x in m..(a + 1), x ^ (-σ - 1) := by
    have hmono : ∫ _x in m..(a + 1), (a + 1) ^ (-σ - 1) ≤
        ∫ x in m..(a + 1), x ^ (-σ - 1) := by
      apply intervalIntegral.integral_mono_on (by rw [hm_def]; linarith)
        intervalIntegrable_const hint2
      intro x hx
      have hx0 : (0 : ℝ) < x := by
        rw [hm_def] at hx
        linarith [hx.1, ha1]
      exact rpow_le_rpow_of_nonpos205 hx0 hx.2 (by linarith [hσpos])
    have hconst : ∫ _x in m..(a + 1), (a + 1) ^ (-σ - 1) =
        (1 / 2) * (a + 1) ^ (-σ - 1) := by
      rw [intervalIntegral.integral_const, hm_def]
      simp only [smul_eq_mul]
      ring
    rw [hconst] at hmono
    exact hmono
  have hf1 : (7 / 8 : ℝ) * m ^ (-(3 / 2 : ℝ)) ≤ m ^ (-σ - 1) := by
    apply rpow209_factor hσ2 _ _
    · rw [hm_def]; linarith [ha1]
    · rw [hm_def]; linarith [ha7]
  have hf2 : (7 / 8 : ℝ) * (a + 1) ^ (-(3 / 2 : ℝ)) ≤ (a + 1) ^ (-σ - 1) :=
    rpow209_factor hσ2 (by linarith [ha1]) (by linarith [ha7])
  have hg1 : (7 / 16 : ℝ) * m ^ (-(3 / 2 : ℝ)) ≤ ∫ x in a..m, x ^ (-σ - 1) := by
    linarith [hhalf1, hf1]
  have hg2 : (7 / 16 : ℝ) * (a + 1) ^ (-(3 / 2 : ℝ)) ≤
      ∫ x in m..(a + 1), x ^ (-σ - 1) := by
    linarith [hhalf2, hf2]
  rw [hIntVal]
  linarith [hg1, hg2]

/-- `1/(x·U) ≤ x^{-3/2}` when `√x ≤ U`: since `x^{-3/2} = (x·√x)⁻¹`. -/
theorem inv_rpow32_ge209 {x U : ℝ} (hx : 0 < x) (hU : 0 < U)
    (h : Real.sqrt x ≤ U) :
    1 / (x * U) ≤ x ^ (-(3 / 2 : ℝ)) := by
  have e : x ^ (-(3 / 2 : ℝ)) = (x * Real.sqrt x)⁻¹ := by
    rw [Real.rpow_neg hx.le]
    congr 1
    have h1 : x ^ (3 / 2 : ℝ) = x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hx]
      congr 1
      norm_num
    rw [h1, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [e, one_div]
  exact inv_le_inv₀ (mul_pos hx hU) (mul_pos hx (Real.sqrt_pos.mpr hx)) |>.mpr
    (mul_le_mul_of_nonneg_left h hx.le)

theorem rpow32_32_ge209 : (27 / 50 : ℝ) ≤ (3 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h := inv_rpow32_ge209 (x := 3 / 2) (U := 123 / 100) (by norm_num) (by norm_num)
    ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
  norm_num at h ⊢
  linarith [h]

theorem rpow32_72_ge209 : (3 / 20 : ℝ) ≤ (7 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h := inv_rpow32_ge209 (x := 7 / 2) (U := 189 / 100) (by norm_num) (by norm_num)
    ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
  norm_num at h ⊢
  linarith [h]

theorem rpow32_112_ge209 : (1 / 13 : ℝ) ≤ (11 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h := inv_rpow32_ge209 (x := 11 / 2) (U := 47 / 20) (by norm_num) (by norm_num)
    ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
  norm_num at h ⊢
  linarith [h]

theorem rpow32_152_ge209 : (1 / 21 : ℝ) ≤ (15 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h := inv_rpow32_ge209 (x := 15 / 2) (U := 14 / 5) (by norm_num) (by norm_num)
    ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
  norm_num at h ⊢
  linarith [h]

theorem rpow32_2_ge209 : (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h := inv_rpow32_ge209 (x := 2) (U := 3 / 2) (by norm_num) (by norm_num)
    ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
  norm_num at h ⊢
  linarith [h]

theorem rpow32_4_ge209 : (1 / 8 : ℝ) ≤ (4 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h := inv_rpow32_ge209 (x := 4) (U := 2) (by norm_num) (by norm_num)
    ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
  norm_num at h ⊢

theorem rpow32_6_ge209 : (1 / 15 : ℝ) ≤ (6 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h := inv_rpow32_ge209 (x := 6) (U := 5 / 2) (by norm_num) (by norm_num)
    ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
  norm_num at h ⊢
  linarith [h]

theorem rpow32_8_ge209 : (1 / 23 : ℝ) ≤ (8 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h := inv_rpow32_ge209 (x := 8) (U := 23 / 8) (by norm_num) (by norm_num)
    ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
  norm_num at h ⊢
  linarith [h]

/-- **Zone 1 weight sum lower bound:** for `1/2 ≤ σ ≤ 9/16`,
`(7/16)·S ≤ Σ_{k<4} w_k` where
`S = (27/50 + 1/3) + (3/20 + 1/8) + (1/13 + 1/15) + (1/21 + 1/23)`. -/
theorem sum_pairWeight_zone1_ge209 {σ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 9 / 16) :
    (7 / 16 : ℝ) * ((27 / 50 + 1 / 3) + (3 / 20 + 1 / 8) +
      (1 / 13 + 1 / 15) + (1 / 21 + 1 / 23)) ≤
      ∑ k ∈ Finset.range 4, pairWeight209 σ k := by
  have hσpos : (0 : ℝ) < σ := by linarith
  have hk0 := pairWeight209_ge_half hσ2 hσpos (k := 0) (by norm_num)
  have hk1 := pairWeight209_ge_half hσ2 hσpos (k := 1) (by norm_num)
  have hk2 := pairWeight209_ge_half hσ2 hσpos (k := 2) (by norm_num)
  have hk3 := pairWeight209_ge_half hσ2 hσpos (k := 3) (by norm_num)
  norm_num at hk0 hk1 hk2 hk3
  have hsum : ∑ k ∈ Finset.range 4, pairWeight209 σ k =
      pairWeight209 σ 0 + pairWeight209 σ 1 + pairWeight209 σ 2 + pairWeight209 σ 3 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum]
  linarith [hk0, hk1, hk2, hk3, rpow32_32_ge209, rpow32_72_ge209, rpow32_112_ge209,
    rpow32_152_ge209, rpow32_2_ge209, rpow32_4_ge209, rpow32_6_ge209, rpow32_8_ge209]

/-! ## 5. Odd telescoping sums of `a^{-3/2}`

The two-step secant bound `a^{-3/2} ≤ (a-2)^{-1/2} - a^{-1/2}` (`a ≥ 2`),
from Phase 205's `rpow_secant205` at `σ = 1/2` applied at `a-2` and
`a-1`, telescopes over odd `a`. This bounds the zone sums of pair weights
(via `pairWeight209_le`) by explicit differences of `a^{-1/2}` terms,
which are then bounded by rationals through `√a` comparisons. -/

/-- Two-step secant bound: `a^{-3/2} ≤ (a-2)^{-1/2} - a^{-1/2}` for `a ≥ 3`. -/
theorem rpow32_le209 {a : ℝ} (ha : (3 : ℝ) ≤ a) :
    a ^ (-(3 / 2 : ℝ)) ≤ (a - 2) ^ (-(1 / 2 : ℝ)) - a ^ (-(1 / 2 : ℝ)) := by
  have h1 := rpow_secant205 (σ := (1 / 2 : ℝ)) (a := a - 2) (by norm_num) (by linarith)
  have h2 := rpow_secant205 (σ := (1 / 2 : ℝ)) (a := a - 1) (by norm_num) (by linarith)
  have e1 : a - 2 + 1 = a - 1 := by ring
  have e2 : a - 1 + 1 = a := by ring
  have ee : (-(1 / 2 : ℝ) - 1) = -(3 / 2) := by norm_num
  rw [e1, ee] at h1
  rw [e2, ee] at h2
  have hle : a ^ (-(3 / 2 : ℝ)) ≤ (a - 1) ^ (-(3 / 2 : ℝ)) :=
    rpow_le_rpow_of_nonpos205 (by linarith) (by linarith) (by norm_num)
  linarith [h1, h2, hle]

/-- Telescoping odd sum: `Σ_{j<n} (A+2j)^{-3/2} ≤
(A-2)^{-1/2} - (A+2n-2)^{-1/2}` for `A ≥ 3`, by induction on `n`. -/
theorem sum_odd_rpow32_le209 (n : ℕ) {A : ℝ} (hA : (3 : ℝ) ≤ A) :
    ∑ j ∈ Finset.range n, (A + 2 * (j : ℝ)) ^ (-(3 / 2 : ℝ)) ≤
      (A - 2) ^ (-(1 / 2 : ℝ)) - (A + 2 * (n : ℝ) - 2) ^ (-(1 / 2 : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have hterm := rpow32_le209 (a := A + 2 * (n : ℝ)) (by
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith)
      have e : A + 2 * ((n + 1 : ℕ) : ℝ) - 2 = A + 2 * (n : ℝ) := by
        push_cast
        ring
      rw [e]
      linarith [ih, hterm]

/-- `x^{-1/2} ≤ 1/r` when `r² ≤ x`. -/
theorem inv_sqrt_le209 {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (h : r ^ 2 ≤ x) :
    x ^ (-(1 / 2 : ℝ)) ≤ 1 / r := by
  have hsqrt : r ≤ Real.sqrt x := (Real.le_sqrt hr.le hx.le).mpr h
  rw [show (-(1 / 2 : ℝ)) = -(1 / 2) by ring, Real.rpow_neg hx.le,
    ← Real.sqrt_eq_rpow, one_div]
  exact (inv_le_inv₀ (Real.sqrt_pos.mpr hx) hr).mpr hsqrt

/-- `1/r ≤ x^{-1/2}` when `x ≤ r²`. -/
theorem sqrt_inv_ge209 {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (h : x ≤ r ^ 2) :
    1 / r ≤ x ^ (-(1 / 2 : ℝ)) := by
  have hsqrt : Real.sqrt x ≤ r := (Real.sqrt_le_iff).mpr ⟨hr.le, h⟩
  rw [show (-(1 / 2 : ℝ)) = -(1 / 2) by ring, Real.rpow_neg hx.le,
    ← Real.sqrt_eq_rpow, one_div]
  exact (inv_le_inv₀ hr (Real.sqrt_pos.mpr hx)).mpr hsqrt

theorem rpow_neg_half_7_le209 : (7 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 / 5 := by
  have h := inv_sqrt_le209 (x := 7) (r := 5 / 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_63_ge209 : (1 / 8 : ℝ) ≤ (63 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h := sqrt_inv_ge209 (x := 63) (r := 8) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_63_le209 : (63 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 7 := by
  have h := inv_sqrt_le209 (x := 63) (r := 7) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_127_ge209 : (1 / 12 : ℝ) ≤ (127 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h := sqrt_inv_ge209 (x := 127) (r := 12) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_127_le209 : (127 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 11 := by
  have h := inv_sqrt_le209 (x := 127) (r := 11) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_255_ge209 : (1 / 16 : ℝ) ≤ (255 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h := sqrt_inv_ge209 (x := 255) (r := 16) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_255_le209 : (255 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 15 := by
  have h := inv_sqrt_le209 (x := 255) (r := 15) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

theorem rpow_neg_half_1023_ge209 : (1 / 32 : ℝ) ≤ (1023 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h := sqrt_inv_ge209 (x := 1023) (r := 32) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h]

/-- **Generic zone weight bound:** `Σ_{j<n} w_{k0+j} ≤
(2k0-1)^{-1/2} - (2k0+2n-1)^{-1/2}` (with the cast forms
`((2k0+1)-2)^{-1/2} - ((2k0+1)+2n-2)^{-1/2}`), for `k0 ≥ 1`. -/
theorem sum_pairWeight_zone_le209 {σ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) (n k0 : ℕ)
    (hk0 : 1 ≤ k0) :
    ∑ j ∈ Finset.range n, pairWeight209 σ (k0 + j) ≤
      ((((2 * k0 + 1 : ℕ)) : ℝ) - 2) ^ (-(1 / 2 : ℝ)) -
        ((((2 * k0 + 1 : ℕ)) : ℝ) + 2 * (n : ℝ) - 2) ^ (-(1 / 2 : ℝ)) := by
  have hA : (3 : ℝ) ≤ (((2 * k0 + 1 : ℕ)) : ℝ) := by
    exact_mod_cast (by omega : 3 ≤ 2 * k0 + 1)
  calc ∑ j ∈ Finset.range n, pairWeight209 σ (k0 + j)
      ≤ ∑ j ∈ Finset.range n,
          ((((2 * k0 + 1 : ℕ)) : ℝ) + 2 * (j : ℝ)) ^ (-(3 / 2 : ℝ)) := by
        apply Finset.sum_le_sum
        intro j _
        have h := pairWeight209_le hσ1 (k0 + j)
        have e : (((2 * (k0 + j) + 1 : ℕ)) : ℝ) =
            (((2 * k0 + 1 : ℕ)) : ℝ) + 2 * (j : ℝ) := by
          push_cast
          ring
        rw [e] at h
        exact h
    _ ≤ ((((2 * k0 + 1 : ℕ)) : ℝ) - 2) ^ (-(1 / 2 : ℝ)) -
          ((((2 * k0 + 1 : ℕ)) : ℝ) + 2 * (n : ℝ) - 2) ^ (-(1 / 2 : ℝ)) :=
        sum_odd_rpow32_le209 n hA

/-- Zone 2 weight sum (`k = 4..31`): `≤ 11/40`. -/
theorem sum_pairWeight_zone2_le209 {σ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) :
    ∑ j ∈ Finset.range 28, pairWeight209 σ (4 + j) ≤ 11 / 40 := by
  have h := sum_pairWeight_zone_le209 hσ1 28 4 (by norm_num)
  norm_num at h
  linarith [h, rpow_neg_half_7_le209, rpow_neg_half_63_ge209]

/-- Zone 3a weight sum (`k = 32..63`): `≤ 5/84`. -/
theorem sum_pairWeight_zone3a_le209 {σ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) :
    ∑ j ∈ Finset.range 32, pairWeight209 σ (32 + j) ≤ 5 / 84 := by
  have h := sum_pairWeight_zone_le209 hσ1 32 32 (by norm_num)
  norm_num at h
  linarith [h, rpow_neg_half_63_le209, rpow_neg_half_127_ge209]

/-- Zone 3b1 weight sum (`k = 64..127`): `≤ 5/176`. -/
theorem sum_pairWeight_zone3b1_le209 {σ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) :
    ∑ j ∈ Finset.range 64, pairWeight209 σ (64 + j) ≤ 5 / 176 := by
  have h := sum_pairWeight_zone_le209 hσ1 64 64 (by norm_num)
  norm_num at h
  linarith [h, rpow_neg_half_127_le209, rpow_neg_half_255_ge209]

/-- Zone 3b2 weight sum (`k = 128..511`): `≤ 17/480`. -/
theorem sum_pairWeight_zone3b2_le209 {σ : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) :
    ∑ j ∈ Finset.range 384, pairWeight209 σ (128 + j) ≤ 17 / 480 := by
  have h := sum_pairWeight_zone_le209 hσ1 384 128 (by norm_num)
  norm_num at h
  linarith [h, rpow_neg_half_255_le209, rpow_neg_half_1023_ge209]

/-! ## 6. Assembly: `‖η(s)‖ ≥ 1/100` on `[1/2, 9/16] × [-1/2, 1/2]`

The partial sum at `K = 512` is split into the five zones
`k < 4`, `4 ≤ k < 32`, `32 ≤ k < 64`, `64 ≤ k < 128`, `128 ≤ k < 512`.
On each zone the bracket bound (`1/3`, `-1/5`, `-2/5`, `-1/2`, `-4/5`)
times the pair weight lower-bounds `Re (etaPair s k)`; the weight sums
are bounded in Sections 4–5, and the tail at `K = 512` is at most `1/20`.
Altogether
`Re η(s) ≥ (1/3)(7/16)S - 11/200 - 1/42 - 5/352 - 17/600 - 1/20 ≥ 1/100`
with `S = (27/50 + 1/3) + (3/20 + 1/8) + (1/13 + 1/15) + (1/21 + 1/23)`. -/

/-- **Per-pair bound from a bracket bound:** if the bracket is `≥ b` on
the pair interval then `b · pairWeight209 σ k ≤ Re (etaPair s k)`. -/
theorem re_etaPair_ge209_of_bracket {s : ℂ} (hspos : 0 < s.re) {k : ℕ} {b : ℝ}
    (hb : ∀ x : ℝ, (((2 * k + 1 : ℕ)) : ℝ) ≤ x → x ≤ (((2 * k + 2 : ℕ)) : ℝ) →
      b ≤ s.re * Real.cos (s.im * Real.log x) +
        s.im * Real.sin (s.im * Real.log x)) :
    b * pairWeight209 s.re k ≤ (etaPair203 s k).re := by
  have h := re_etaPair_ge209W hspos hb
  have e : b * pairWeight209 s.re k =
      b * ((((2 * k + 1 : ℕ)) : ℝ) ^ (-s.re) -
        (((2 * k + 2 : ℕ)) : ℝ) ^ (-s.re)) / s.re := by
    unfold pairWeight209
    ring
  rw [e]
  exact h

/-- Tail at `K = 512` on `[1/2, 9/16] × [-1/2, 1/2]`: at most `1/20`. -/
theorem tail_le209_512W {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 9 / 16)
    (ht : |s.im| ≤ 1 / 2) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 512, etaPair203 s k‖ ≤ (1 / 20 : ℝ) := by
  have hspos : (0 : ℝ) < s.re := by linarith
  have htail := norm_dirichletEta_tail_le205 s hσ1 (K := 512) (by norm_num)
  rw [show (2 * (512 : ℕ) : ℝ) = 1024 by norm_num] at htail
  refine htail.trans ?_
  have hpow : (1024 : ℝ) ^ (-s.re) ≤ 1 / 32 := by
    have h1 : (1024 : ℝ) ^ (-s.re) ≤ (1024 : ℝ) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (1024 : ℝ) ^ (-(1 / 2) : ℝ) = 1 / 32 := by
      rw [show (-(1 / 2) : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow, show (1024 : ℝ) = 32 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    exact h1.trans_eq h2
  have hinv : 1 / s.re ≤ 2 := by
    rw [div_le_iff₀ hspos]
    linarith
  have hnorm := norm_le209W hspos.le hσ2 ht
  calc ‖s‖ * (1024 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((1024 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ (4 / 5) * ((1 / 32) * 2) :=
        mul_le_mul hnorm
          (mul_le_mul hpow hinv (by positivity) (by norm_num))
          (by positivity) (by norm_num)
    _ = 1 / 20 := by norm_num

/-- **Tier B certified box:** for every complex `s` with
`1/2 ≤ Re s ≤ 9/16` and `|Im s| ≤ 1/2`, `‖η(s)‖ ≥ 1/100`. The proof is
the zone argument of Sections 3–5 at `K = 512` (see the section header
for the arithmetic). -/
theorem eta_lower_half_box209 :
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 9 / 16 → |s.im| ≤ (1 / 2 : ℝ) →
      (1 / 100 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht
  have hspos : (0 : ℝ) < s.re := by linarith
  -- Zone 1: k < 4, bracket ≥ 1/3.
  have hZ1 : (1 / 3 : ℝ) * (∑ k ∈ Finset.range 4, pairWeight209 s.re k) ≤
      ∑ k ∈ Finset.range 4, (etaPair203 s k).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk4 : k < 4 := Finset.mem_range.mp hk
    apply re_etaPair_ge209_of_bracket hspos
    intro x hx1 hx2
    apply bracket_ge209_zone1 hσ1 hσ2 ht _ _
    · exact (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1) :
        (1 : ℝ) ≤ (((2 * k + 1 : ℕ)) : ℝ)).trans hx1
    · refine hx2.trans ?_
      exact_mod_cast (by omega : 2 * k + 2 ≤ 8)
  -- Zone 2: k = 4 + j, j < 28, bracket ≥ -1/5.
  have hZ2 : (-1 / 5 : ℝ) * (∑ j ∈ Finset.range 28, pairWeight209 s.re (4 + j)) ≤
      ∑ j ∈ Finset.range 28, (etaPair203 s (4 + j)).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj28 : j < 28 := Finset.mem_range.mp hj
    apply re_etaPair_ge209_of_bracket hspos
    intro x hx1 hx2
    apply bracket_ge209_zone2 hσ1 hσ2 ht _ _
    · exact (by exact_mod_cast (by omega : 1 ≤ 2 * (4 + j) + 1) :
        (1 : ℝ) ≤ (((2 * (4 + j) + 1 : ℕ)) : ℝ)).trans hx1
    · refine hx2.trans ?_
      exact_mod_cast (by omega : 2 * (4 + j) + 2 ≤ 64)
  -- Zone 3a: k = 32 + j, j < 32, bracket ≥ -2/5.
  have hZ3a : (-2 / 5 : ℝ) * (∑ j ∈ Finset.range 32, pairWeight209 s.re (32 + j)) ≤
      ∑ j ∈ Finset.range 32, (etaPair203 s (32 + j)).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj32 : j < 32 := Finset.mem_range.mp hj
    apply re_etaPair_ge209_of_bracket hspos
    intro x hx1 hx2
    apply bracket_ge209_zone3a hσ1 hσ2 ht _ _
    · exact (by exact_mod_cast (by omega : 1 ≤ 2 * (32 + j) + 1) :
        (1 : ℝ) ≤ (((2 * (32 + j) + 1 : ℕ)) : ℝ)).trans hx1
    · refine hx2.trans ?_
      exact_mod_cast (by omega : 2 * (32 + j) + 2 ≤ 128)
  -- Zone 3b1: k = 64 + j, j < 64, bracket ≥ -1/2.
  have hZ3b1 : (-1 / 2 : ℝ) * (∑ j ∈ Finset.range 64, pairWeight209 s.re (64 + j)) ≤
      ∑ j ∈ Finset.range 64, (etaPair203 s (64 + j)).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj64 : j < 64 := Finset.mem_range.mp hj
    apply re_etaPair_ge209_of_bracket hspos
    intro x hx1 hx2
    apply bracket_ge209_zone3b1 hσ1 hσ2 ht _ _
    · exact (by exact_mod_cast (by omega : 1 ≤ 2 * (64 + j) + 1) :
        (1 : ℝ) ≤ (((2 * (64 + j) + 1 : ℕ)) : ℝ)).trans hx1
    · refine hx2.trans ?_
      exact_mod_cast (by omega : 2 * (64 + j) + 2 ≤ 256)
  -- Zone 3b2: k = 128 + j, j < 384, bracket ≥ -4/5 by Cauchy.
  have hσabs : |s.re| ≤ 9 / 16 := abs_le.mpr ⟨by linarith, hσ2⟩
  have hZ3b2 : (-4 / 5 : ℝ) * (∑ j ∈ Finset.range 384, pairWeight209 s.re (128 + j)) ≤
      ∑ j ∈ Finset.range 384, (etaPair203 s (128 + j)).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    apply re_etaPair_ge209_of_bracket hspos
    intro x hx1 hx2
    have h := bracket_abs_le209 (σ := s.re) (t := s.im) (θ := s.im * Real.log x)
      hσabs ht
    have h' := (abs_le.mp h).1
    linarith [h']
  -- Numeric zone bounds.
  have hZ1num : (1 / 3 : ℝ) * ((7 / 16) * ((27 / 50 + 1 / 3) + (3 / 20 + 1 / 8) +
        (1 / 13 + 1 / 15) + (1 / 21 + 1 / 23))) ≤
      ∑ k ∈ Finset.range 4, (etaPair203 s k).re :=
    (mul_le_mul_of_nonneg_left (sum_pairWeight_zone1_ge209 hσ1 hσ2)
      (by norm_num)).trans hZ1
  have hZ2num : (-1 / 5 : ℝ) * (11 / 40) ≤
      ∑ j ∈ Finset.range 28, (etaPair203 s (4 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight_zone2_le209 hσ1)
      (by norm_num)).trans hZ2
  have hZ3anum : (-2 / 5 : ℝ) * (5 / 84) ≤
      ∑ j ∈ Finset.range 32, (etaPair203 s (32 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight_zone3a_le209 hσ1)
      (by norm_num)).trans hZ3a
  have hZ3b1num : (-1 / 2 : ℝ) * (5 / 176) ≤
      ∑ j ∈ Finset.range 64, (etaPair203 s (64 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight_zone3b1_le209 hσ1)
      (by norm_num)).trans hZ3b1
  have hZ3b2num : (-4 / 5 : ℝ) * (17 / 480) ≤
      ∑ j ∈ Finset.range 384, (etaPair203 s (128 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight_zone3b2_le209 hσ1)
      (by norm_num)).trans hZ3b2
  -- Split the 512-term partial sum into zones (binary splitting, always
  -- applied to the summand function itself).
  have e512 : (∑ k ∈ Finset.range 512, (etaPair203 s k).re) =
      (∑ k ∈ Finset.range 128, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 384, (etaPair203 s (128 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 128 384
    norm_num at h
    exact h
  have e128 : (∑ k ∈ Finset.range 128, (etaPair203 s k).re) =
      (∑ k ∈ Finset.range 64, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 64, (etaPair203 s (64 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 64 64
    norm_num at h
    exact h
  have e64 : (∑ k ∈ Finset.range 64, (etaPair203 s k).re) =
      (∑ k ∈ Finset.range 32, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 32, (etaPair203 s (32 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 32 32
    norm_num at h
    exact h
  have e32 : (∑ k ∈ Finset.range 32, (etaPair203 s k).re) =
      (∑ k ∈ Finset.range 4, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 28, (etaPair203 s (4 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 4 28
    norm_num at h
    exact h
  have hpart : (1 / 3 : ℝ) * ((7 / 16) * ((27 / 50 + 1 / 3) + (3 / 20 + 1 / 8) +
        (1 / 13 + 1 / 15) + (1 / 21 + 1 / 23))) +
      (-1 / 5) * (11 / 40) + (-2 / 5) * (5 / 84) + (-1 / 2) * (5 / 176) +
      (-4 / 5) * (17 / 480) ≤
      ∑ k ∈ Finset.range 512, (etaPair203 s k).re := by
    rw [e512, e128, e64, e32]
    linarith [hZ1num, hZ2num, hZ3anum, hZ3b1num, hZ3b2num]
  -- Add the tail.
  have htail := tail_le209_512W hσ1 hσ2 ht
  have hre : (dirichletEta s).re =
      (∑ k ∈ Finset.range 512, etaPair203 s k).re +
        (dirichletEta s - ∑ k ∈ Finset.range 512, etaPair203 s k).re := by
    rw [← Complex.add_re]
    ring
  have htail_re : -(1 / 20 : ℝ) ≤
      (dirichletEta s - ∑ k ∈ Finset.range 512, etaPair203 s k).re := by
    have h := Complex.abs_re_le_norm (dirichletEta s - ∑ k ∈ Finset.range 512, etaPair203 s k)
    have h2 := abs_le.mp (h.trans htail)
    exact h2.1
  have hnorm_re : (1 / 100 : ℝ) ≤ (dirichletEta s).re := by
    rw [hre, re_sum206]
    linarith [hpart, htail_re]
  calc (1 / 100 : ℝ) ≤ (dirichletEta s).re := hnorm_re
    _ ≤ |(dirichletEta s).re| := le_abs_self _
    _ ≤ ‖dirichletEta s‖ := Complex.abs_re_le_norm _

end

end ProofGen.Erdos479
