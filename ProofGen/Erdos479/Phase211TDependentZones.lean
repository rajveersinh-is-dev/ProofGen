module

public import ProofGen.Erdos479.Phase210ZoneBrackets
public import ProofGen.Erdos479.Phase208PairTaylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Erdős Problem 479: Phase 211 — `t`-dependent period zones on `[1/2, 1] × [3/4, 1]`

Phase 210 certifies `‖η(s)‖ ≥ 1/100` on `[1/2, 1] × {1/2 ≤ |t| ≤ 3/4}` and
records (its Section 7) that for `|t| ≥ 3/4` a proof needs zones in `x`
adapted to the period `e^{2π/t}` of `θ = t·log x`, i.e. genuinely
`t`-dependent zone boundaries. This file builds that infrastructure and
runs the honest arithmetic for the **uniform-bracket scheme** on
`3/4 ≤ |t| ≤ 1`. The outcome is Tier B + Tier C, not Tier A:

* **Tier C (infrastructure, Sections 1–3).** `zoneIndex211 t x =
  ⌊t·log x / (2π)⌋`, the multiplicative zones
  `[exp(2πj/t), exp(2π(j+1)/t)]` (ratio `e^{2π/t}`), the sharp amplitude
  bound `-√(σ²+t²) ≤ σ·cos θ + t·sin θ ≤ √(σ²+t²)` **with attainment** in
  every period zone, and the exact integration-by-parts formula for the
  weighted zone integral (with one correction to the phase brief, below).
* **Tier B (honest obstruction, Sections 4–5).** The coarse uniform-bracket
  scheme — zone 1 (`x ≤ 8`) bracket `≥ 1/10`, every later zone bracket
  `≥ -3/2` (amplitude `√2 ≤ 3/2`), Phase 210's telescoping weight sums,
  tail `3/64` at `K = 2048` — has net
  `zoneNet211 = (1/10)(533/840) - (3/2)·(zone weight sum) - 3/64 ≈ -0.547 < 0`.
  So that scheme **cannot** certify positivity on `[3/4, 1]`; we prove
  `eta_lower_half_strip211` with exactly this (negative) constant, i.e.
  the assembly is carried out and its net is honestly negative. No
  positive `c` on `[3/4, 1]` is claimed. (Numerically `Re η(s)` is in fact
  `≈ 0.6` there; the obstruction is to the coarse scheme, whose bracket
  bound discards all cancellation inside a zone — the exact per-zone
  formula of Section 3 is the tool a sharper `t`-dependent argument must
  use, in particular that the shifted antiderivative below vanishes at
  every period endpoint `θ = 2πj`.)

## Correction to the brief's antiderivative claim

The brief states `d/dx [σ·sin θ/t - t·cos θ/t] = σ·cos θ + t·sin θ` for
`θ = t·log x`. As a derivative **in `x`** this is off by a factor `1/x`:
the chain rule gives `d/dx[(σ·sin θ - t·cos θ)/t] = (σ·cos θ + t·sin θ)/x`
(Section 3, `hasDerivAt_A211`). The correct weighted identity, with
`w(x) = x^{-σ-1}`, `W(x) = x^{-σ}` and the shifted antiderivative
`A(x) = (σ·sin θ - t·cos θ + t)/t`, is therefore proved below in the form

`∫_{x₁}^{x₂} w(x)·B(x) dx = W(x₂)A(x₂) - W(x₁)A(x₁) + σ·∫_{x₁}^{x₂} w(x)·A(x) dx`

(`weighted_integral_eq211`), obtained by FTC applied to `W·A`. Over a full
period zone `A` takes the same value at both ends, and
`|A| ≤ (σ + t + t)/t ≤ 4` on the strip, giving
`|∫_zone w·B| ≤ 8·(x₁^{-σ} - x₂^{-σ})` (`abs_zone_integral_le211`).

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

noncomputable section

/-! ## 1. `t`-dependent period zones in `x` -/

/-- Zone index of `x` for frequency `t`: `⌊t·log x / (2π)⌋`, so `θ = t·log x`
advances by exactly `2π` across each zone. -/
def zoneIndex211 (t x : ℝ) : ℤ := ⌊t * Real.log x / (2 * Real.pi)⌋

/-- Left endpoint of period zone `j` for frequency `t`: `exp(2πj/t)`. -/
def zoneLo211 (t : ℝ) (j : ℤ) : ℝ := Real.exp (2 * Real.pi * j / t)

/-- Zone endpoints are positive. -/
theorem zoneLo211_pos (t : ℝ) (j : ℤ) : 0 < zoneLo211 t j :=
  Real.exp_pos _

/-- `log (zoneLo211 t j) = 2πj/t` for `t ≠ 0`. -/
theorem log_zoneLo211 {t : ℝ} (_ht : t ≠ 0) (j : ℤ) :
    Real.log (zoneLo211 t j) = 2 * Real.pi * j / t := by
  rw [zoneLo211, Real.log_exp]

/-- `t·log (zoneLo211 t j) = 2πj` for `t > 0`. -/
theorem t_mul_log_zoneLo211 {t : ℝ} (ht : 0 < t) (j : ℤ) :
    t * Real.log (zoneLo211 t j) = 2 * Real.pi * j := by
  rw [log_zoneLo211 ht.ne']
  field_simp

/-- Zones increase with `j` (for `t > 0`). -/
theorem zoneLo211_lt_zoneLo_succ {t : ℝ} (ht : 0 < t) (j : ℤ) :
    zoneLo211 t j < zoneLo211 t (j + 1) := by
  rw [zoneLo211, zoneLo211, Real.exp_lt_exp]
  apply (div_lt_div_iff_of_pos_right ht).mpr
  have hπ := Real.pi_pos
  push_cast
  linarith

/-- Multiplicative width of a zone: `zoneLo (j+1) / zoneLo j = e^{2π/t}`. -/
theorem zoneLo211_ratio {t : ℝ} (ht : t ≠ 0) (j : ℤ) :
    zoneLo211 t (j + 1) / zoneLo211 t j = Real.exp (2 * Real.pi / t) := by
  rw [zoneLo211, zoneLo211, ← Real.exp_sub]
  congr 1
  push_cast
  field_simp
  ring

/-- **Zone membership characterization:** `x` lies in its own index zone. -/
theorem zoneIndex211_spec {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    zoneLo211 t (zoneIndex211 t x) ≤ x ∧
      x < zoneLo211 t (zoneIndex211 t x + 1) := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by
    have := Real.pi_pos
    linarith
  have h1 : ((zoneIndex211 t x : ℤ) : ℝ) ≤ t * Real.log x / (2 * Real.pi) :=
    Int.floor_le _
  have h2 : t * Real.log x / (2 * Real.pi) < ((zoneIndex211 t x : ℤ) : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hθ1 : 2 * Real.pi * ((zoneIndex211 t x : ℤ) : ℝ) ≤ t * Real.log x := by
    have h := (le_div_iff₀ hπ).mp h1
    linarith [h]
  have hθ2 : t * Real.log x < 2 * Real.pi * (((zoneIndex211 t x + 1 : ℤ)) : ℝ) := by
    have h := (div_lt_iff₀ hπ).mp h2
    push_cast at h ⊢
    linarith [h]
  have hlog1 : 2 * Real.pi * ((zoneIndex211 t x : ℤ) : ℝ) / t ≤ Real.log x := by
    rw [div_le_iff₀ ht]
    have e : t * Real.log x = Real.log x * t := by ring
    linarith [hθ1, e.le]
  have hlog2 : Real.log x < 2 * Real.pi * (((zoneIndex211 t x + 1 : ℤ)) : ℝ) / t := by
    rw [lt_div_iff₀ ht]
    have e : t * Real.log x = Real.log x * t := by ring
    linarith [hθ2, e.le]
  constructor
  · have h := Real.exp_le_exp.mpr hlog1
    rwa [Real.exp_log hx] at h
  · have h := Real.exp_lt_exp.mpr hlog2
    rwa [Real.exp_log hx] at h

/-- **Converse:** `x ∈ [zoneLo j, zoneLo (j+1))` forces `zoneIndex211 t x = j`. -/
theorem zoneIndex211_eq_of_mem {t x : ℝ} {j : ℤ} (ht : 0 < t) (hx : 0 < x)
    (h1 : zoneLo211 t j ≤ x) (h2 : x < zoneLo211 t (j + 1)) :
    zoneIndex211 t x = j := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by
    have := Real.pi_pos
    linarith
  have hlog1 : 2 * Real.pi * (j : ℝ) / t ≤ Real.log x := by
    have h := Real.log_le_log (zoneLo211_pos t j) h1
    rw [log_zoneLo211 ht.ne'] at h
    exact h
  have hlog2 : Real.log x < 2 * Real.pi * (((j + 1 : ℤ)) : ℝ) / t := by
    have h := Real.log_lt_log hx h2
    rw [log_zoneLo211 ht.ne'] at h
    exact h
  have e1 : t * (2 * Real.pi * (j : ℝ) / t) = 2 * Real.pi * (j : ℝ) := by
    field_simp
  have e2 : t * (2 * Real.pi * (((j + 1 : ℤ)) : ℝ) / t) =
      2 * Real.pi * (((j + 1 : ℤ)) : ℝ) := by
    field_simp
  have hθ1 : 2 * Real.pi * (j : ℝ) ≤ t * Real.log x := by
    have h := mul_le_mul_of_nonneg_left hlog1 ht.le
    rw [e1] at h
    exact h
  have hθ2 : t * Real.log x < 2 * Real.pi * (((j + 1 : ℤ)) : ℝ) := by
    have h := mul_lt_mul_of_pos_left hlog2 ht
    rw [e2] at h
    exact h
  rw [zoneIndex211, Int.floor_eq_iff]
  constructor
  · exact (le_div_iff₀ hπ).mpr (by linarith [hθ1])
  · have hcast : (((j + 1 : ℤ)) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hθ2
    exact (div_lt_iff₀ hπ).mpr (by linarith [hθ2])

/-- **θ-range on a zone:** `x ∈ [zoneLo j, zoneLo (j+1))` (for `t > 0`) gives
`2πj ≤ t·log x < 2π(j+1)`. -/
theorem theta_mem_zone211 {t x : ℝ} {j : ℤ} (ht : 0 < t) (hx : 0 < x)
    (h1 : zoneLo211 t j ≤ x) (h2 : x < zoneLo211 t (j + 1)) :
    2 * Real.pi * (j : ℝ) ≤ t * Real.log x ∧
      t * Real.log x < 2 * Real.pi * (((j + 1 : ℤ)) : ℝ) := by
  have hlog1 : 2 * Real.pi * (j : ℝ) / t ≤ Real.log x := by
    have h := Real.log_le_log (zoneLo211_pos t j) h1
    rwa [log_zoneLo211 ht.ne'] at h
  have hlog2 : Real.log x < 2 * Real.pi * (((j + 1 : ℤ)) : ℝ) / t := by
    have h := Real.log_lt_log hx h2
    rwa [log_zoneLo211 ht.ne'] at h
  have e1 : t * (2 * Real.pi * (j : ℝ) / t) = 2 * Real.pi * (j : ℝ) := by
    field_simp
  have e2 : t * (2 * Real.pi * (((j + 1 : ℤ)) : ℝ) / t) =
      2 * Real.pi * (((j + 1 : ℤ)) : ℝ) := by
    field_simp
  constructor
  · have h := mul_le_mul_of_nonneg_left hlog1 ht.le
    rwa [e1] at h
  · have h := mul_lt_mul_of_pos_left hlog2 ht
    rwa [e2] at h

/-! ## 2. Amplitude bound, with attainment in every period zone -/

/-- Square identity: `B(θ)² + B⊥(θ)² = σ² + t²` where `B⊥` is the
phase-shifted bracket `σ·sin θ - t·cos θ`. -/
theorem bracket_sq_add211 {σ t θ : ℝ} :
    (σ * Real.cos θ + t * Real.sin θ) ^ 2 +
        (σ * Real.sin θ - t * Real.cos θ) ^ 2 = σ ^ 2 + t ^ 2 := by
  have e : (σ * Real.cos θ + t * Real.sin θ) ^ 2 +
        (σ * Real.sin θ - t * Real.cos θ) ^ 2 =
      (σ ^ 2 + t ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
  rw [e, Real.cos_sq_add_sin_sq, mul_one]

/-- **Amplitude bound:** `|σ·cos θ + t·sin θ| ≤ √(σ² + t²)` for all `θ`
(Cauchy–Schwarz, via the square identity). -/
theorem bracket_abs_le_sqrt211 {σ t θ : ℝ} :
    |σ * Real.cos θ + t * Real.sin θ| ≤ Real.sqrt (σ ^ 2 + t ^ 2) := by
  have hle : (σ * Real.cos θ + t * Real.sin θ) ^ 2 ≤
      (Real.sqrt (σ ^ 2 + t ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg σ) (sq_nonneg t))]
    nlinarith [sq_nonneg (σ * Real.sin θ - t * Real.cos θ), bracket_sq_add211 (σ := σ) (t := t) (θ := θ)]
  exact abs_le_of_sq_le_sq hle (Real.sqrt_nonneg _)

/-- Per-zone bracket lower bound: on any period zone (indeed for every `x`)
the bracket is at least `-√(σ² + t²)`. -/
theorem bracket_ge211_zone {σ t x : ℝ} {j : ℤ} (_ht : 0 < t)
    (_h1 : zoneLo211 t j ≤ x) (_h2 : x ≤ zoneLo211 t (j + 1)) :
    -Real.sqrt (σ ^ 2 + t ^ 2) ≤
      σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have h := bracket_abs_le_sqrt211 (σ := σ) (t := t) (θ := t * Real.log x)
  have h' := (abs_le.mp h).1
  linarith [h']

/-- There is an angle `φ ∈ [0, π]` with `cos φ = σ/R`, `sin φ = t/R`,
`R = √(σ² + t²)`, for `σ, t ≥ 0`, `R > 0`. -/
theorem exists_cos_eq_sin_eq211 {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (hR : 0 < σ ^ 2 + t ^ 2) :
    ∃ φ : ℝ, Real.cos φ = σ / Real.sqrt (σ ^ 2 + t ^ 2) ∧
      Real.sin φ = t / Real.sqrt (σ ^ 2 + t ^ 2) ∧ 0 ≤ φ ∧ φ ≤ Real.pi := by
  set R := Real.sqrt (σ ^ 2 + t ^ 2) with hR_def
  have hRpos : 0 < R := Real.sqrt_pos.mpr hR
  have hR2 : R ^ 2 = σ ^ 2 + t ^ 2 := Real.sq_sqrt hR.le
  have hσle : σ ≤ R := by
    rw [Real.le_sqrt hσ (add_nonneg (sq_nonneg σ) (sq_nonneg t))]
    nlinarith [sq_nonneg t]
  have hσR1 : σ / R ≤ 1 := by
    rw [div_le_one hRpos]
    exact hσle
  have hσRge : (-1 : ℝ) ≤ σ / R := by
    have h : (0 : ℝ) ≤ σ / R := div_nonneg hσ hRpos.le
    linarith
  refine ⟨Real.arccos (σ / R), Real.cos_arccos hσRge hσR1, ?_,
    Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  rw [Real.sin_arccos]
  have hsum : (σ / R) ^ 2 + (t / R) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hR2]
    exact div_self (pow_ne_zero 2 hRpos.ne')
  have e : (1 : ℝ) - (σ / R) ^ 2 = (t / R) ^ 2 := by linarith [hsum]
  rw [e, Real.sqrt_sq_eq_abs, abs_of_nonneg (div_nonneg ht hRpos.le)]

/-- At the angle of `exists_cos_eq_sin_eq211` the bracket attains `+R`. -/
theorem bracket_eq_sqrt211_of_cos_sin {σ t φ : ℝ}
    (hR : 0 < σ ^ 2 + t ^ 2)
    (hc : Real.cos φ = σ / Real.sqrt (σ ^ 2 + t ^ 2))
    (hs : Real.sin φ = t / Real.sqrt (σ ^ 2 + t ^ 2)) :
    σ * Real.cos φ + t * Real.sin φ = Real.sqrt (σ ^ 2 + t ^ 2) := by
  set R := Real.sqrt (σ ^ 2 + t ^ 2) with hR_def
  have hRpos : 0 < R := Real.sqrt_pos.mpr hR
  have hR2 : R ^ 2 = σ ^ 2 + t ^ 2 := Real.sq_sqrt hR.le
  rw [hc, hs]
  have e : σ * (σ / R) + t * (t / R) = (σ ^ 2 + t ^ 2) / R := by
    field_simp
  rw [e, ← hR2]
  field_simp

/-- Shifted by `π`, the bracket attains `-R`: the amplitude bound is sharp. -/
theorem bracket_eq_neg_sqrt211_of_cos_sin {σ t φ : ℝ}
    (hR : 0 < σ ^ 2 + t ^ 2)
    (hc : Real.cos φ = σ / Real.sqrt (σ ^ 2 + t ^ 2))
    (hs : Real.sin φ = t / Real.sqrt (σ ^ 2 + t ^ 2)) :
    σ * Real.cos (φ + Real.pi) + t * Real.sin (φ + Real.pi) =
      -Real.sqrt (σ ^ 2 + t ^ 2) := by
  rw [Real.cos_add_pi, Real.sin_add_pi]
  have h := bracket_eq_sqrt211_of_cos_sin hR hc hs
  linarith [h]

/-- **Sharpness in θ (global):** some `θ` attains `-√(σ² + t²)`. -/
theorem exists_bracket_eq_neg_sqrt211 {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (hR : 0 < σ ^ 2 + t ^ 2) :
    ∃ θ : ℝ, σ * Real.cos θ + t * Real.sin θ = -Real.sqrt (σ ^ 2 + t ^ 2) := by
  obtain ⟨φ, hc, hs, -, -⟩ := exists_cos_eq_sin_eq211 hσ ht hR
  exact ⟨φ + Real.pi, bracket_eq_neg_sqrt211_of_cos_sin hR hc hs⟩

/-- **Sharpness in every period zone:** for `t > 0`, `σ ≥ 0` and every zone
index `j`, some `x` in zone `j` attains the bracket minimum `-√(σ² + t²)`.
Hence no uniform per-zone bracket bound better than `-√(σ² + t²)` exists. -/
theorem exists_mem_zone_bracket_eq_neg_sqrt211 {σ t : ℝ} (hσ : 0 ≤ σ)
    (ht : 0 < t) (j : ℤ) :
    ∃ x : ℝ, zoneLo211 t j ≤ x ∧ x ≤ zoneLo211 t (j + 1) ∧
      σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) =
        -Real.sqrt (σ ^ 2 + t ^ 2) := by
  have hR : 0 < σ ^ 2 + t ^ 2 := by
    have h : (0 : ℝ) < t ^ 2 := sq_pos_of_pos ht
    linarith [sq_nonneg σ]
  obtain ⟨φ, hc, hs, hφ0, hφπ⟩ := exists_cos_eq_sin_eq211 hσ ht.le hR
  have hπ := Real.pi_pos
  set x := Real.exp ((2 * Real.pi * (j : ℝ) + (φ + Real.pi)) / t) with hx_def
  have hlogx : Real.log x = (2 * Real.pi * (j : ℝ) + (φ + Real.pi)) / t := by
    rw [hx_def, Real.log_exp]
  have hθ : t * Real.log x = (φ + Real.pi) + (j : ℝ) * (2 * Real.pi) := by
    rw [hlogx]
    field_simp
    ring
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [hx_def, zoneLo211, Real.exp_le_exp]
    apply (div_le_div_iff_of_pos_right ht).mpr
    linarith [hφ0, hπ]
  · rw [hx_def, zoneLo211, Real.exp_le_exp]
    apply (div_le_div_iff_of_pos_right ht).mpr
    push_cast
    linarith [hφπ, hπ]
  · rw [hθ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact bracket_eq_neg_sqrt211_of_cos_sin hR hc hs

/-! ## 3. Antiderivative and the exact weighted zone integral -/

/-- Unshifted antiderivative (in θ) of the bracket:
`A(x) = (σ·sin θ - t·cos θ)/t`, `θ = t·log x`. Its derivative **in `x`** is
`(σ·cos θ + t·sin θ)/x` (see `hasDerivAt_A211`). -/
def A211 (σ t x : ℝ) : ℝ :=
  (σ * Real.sin (t * Real.log x) - t * Real.cos (t * Real.log x)) / t

/-- Shifted antiderivative `A(x) + 1 = (σ·sin θ - t·cos θ + t)/t` (for
`t ≠ 0`). The shift makes `A` vanish at every period endpoint `θ = 2πj`. -/
def Ashift211 (σ t x : ℝ) : ℝ := A211 σ t x + 1

/-- Shifted form: `Ashift211 σ t x = (σ·sin θ - t·cos θ + t)/t`. -/
theorem Ashift211_eq {σ t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    Ashift211 σ t x =
      (σ * Real.sin (t * Real.log x) - t * Real.cos (t * Real.log x) + t) / t := by
  rw [Ashift211, A211]
  field_simp

/-- **Derivative in `x`:** `A'(x) = (σ·cos θ + t·sin θ)/x` for `x > 0`.
(Note the `1/x` from `d/dx log x`; this is the corrected chain-rule factor.) -/
theorem hasDerivAt_A211 {σ t x : ℝ} (ht : t ≠ 0) (hx : 0 < x) :
    HasDerivAt (A211 σ t)
      ((σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)) / x) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
  have hθ : HasDerivAt (fun y : ℝ => t * Real.log y) (t * x⁻¹) x :=
    hlog.const_mul t
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (t * Real.log y))
      (Real.cos (t * Real.log x) * (t * x⁻¹)) x := by
    have h := (Real.hasDerivAt_sin (t * Real.log x)).comp x hθ
    simpa [Function.comp_def] using h
  have hcos : HasDerivAt (fun y : ℝ => Real.cos (t * Real.log y))
      (-Real.sin (t * Real.log x) * (t * x⁻¹)) x := by
    have h := (Real.hasDerivAt_cos (t * Real.log x)).comp x hθ
    simpa [Function.comp_def] using h
  have hnum := (hsin.const_mul σ).sub (hcos.const_mul t)
  have hdiv := hnum.div_const t
  have hA : A211 σ t =
      fun y : ℝ => (σ * Real.sin (t * Real.log y) -
        t * Real.cos (t * Real.log y)) / t := rfl
  rw [hA]
  convert hdiv using 1
  field_simp
  ring

/-- Derivative of the shifted antiderivative is the same. -/
theorem hasDerivAt_Ashift211 {σ t x : ℝ} (ht : t ≠ 0) (hx : 0 < x) :
    HasDerivAt (Ashift211 σ t)
      ((σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)) / x) x :=
  (hasDerivAt_A211 ht hx).add_const 1

/-- **Crude bound `|A| ≤ 4` on the strip:** for `|σ| ≤ 1`, `3/4 ≤ t ≤ 1`,
`|Ashift211 σ t x| ≤ (σ + t + t)/t ≤ 4` (triangle inequality only). -/
theorem abs_Ashift211_le {σ t x : ℝ} (hσ : |σ| ≤ 1) (ht1 : (3 / 4 : ℝ) ≤ t)
    (ht2 : t ≤ 1) :
    |Ashift211 σ t x| ≤ 4 := by
  have ht0 : (0 : ℝ) < t := by linarith
  rw [Ashift211_eq ht0.ne']
  have ht1' : |t| ≤ 1 := by
    rw [abs_of_nonneg ht0.le]
    exact ht2
  have h1 : |σ * Real.sin (t * Real.log x)| ≤ 1 := by
    rw [abs_mul]
    calc |σ| * |Real.sin (t * Real.log x)| ≤ 1 * 1 :=
          mul_le_mul hσ (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have h2 : |t * Real.cos (t * Real.log x)| ≤ 1 := by
    rw [abs_mul]
    calc |t| * |Real.cos (t * Real.log x)| ≤ 1 * 1 :=
          mul_le_mul ht1' (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hnum : |σ * Real.sin (t * Real.log x) - t * Real.cos (t * Real.log x) + t| ≤ 3 := by
    have ha : |σ * Real.sin (t * Real.log x) - t * Real.cos (t * Real.log x) + t| ≤
        |σ * Real.sin (t * Real.log x) - t * Real.cos (t * Real.log x)| + |t| :=
      abs_add_le _ _
    have hb : |σ * Real.sin (t * Real.log x) - t * Real.cos (t * Real.log x)| ≤
        |σ * Real.sin (t * Real.log x)| + |t * Real.cos (t * Real.log x)| := by
      have h := abs_add_le (σ * Real.sin (t * Real.log x)) (-(t * Real.cos (t * Real.log x)))
      rw [abs_neg] at h
      rw [sub_eq_add_neg]
      exact h
    linarith [ha, hb, h1, h2, ht1']
  rw [abs_div, abs_of_nonneg ht0.le]
  rw [div_le_iff₀ ht0]
  linarith [hnum, ht1]

/-- `Ashift211` vanishes at `x = 1` (i.e. `θ = 0`). -/
theorem Ashift211_one {σ t : ℝ} (ht : t ≠ 0) : Ashift211 σ t 1 = 0 := by
  rw [Ashift211_eq ht]
  simp

/-- `Ashift211` vanishes at the left edge of zone 0. -/
theorem Ashift211_zoneLo_zero {σ t : ℝ} (ht : t ≠ 0) :
    Ashift211 σ t (zoneLo211 t 0) = 0 := by
  have e : zoneLo211 t 0 = 1 := by simp [zoneLo211]
  rw [e]
  exact Ashift211_one ht

/-- Periodicity over one zone: shifted antiderivative agrees at consecutive
zone endpoints. -/
theorem Ashift211_zoneLo_succ {σ t : ℝ} (ht : 0 < t) (j : ℤ) :
    Ashift211 σ t (zoneLo211 t (j + 1)) = Ashift211 σ t (zoneLo211 t j) := by
  have e1 : t * Real.log (zoneLo211 t (j + 1)) =
      t * Real.log (zoneLo211 t j) + 2 * Real.pi := by
    rw [t_mul_log_zoneLo211 ht (j + 1), t_mul_log_zoneLo211 ht j]
    push_cast
    ring
  simp only [Ashift211_eq ht.ne']
  rw [e1, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- `log` is continuous on `[x₁, x₂]` when `0 < x₁`. -/
theorem continuousOn_log211 {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) :
    ContinuousOn (fun x : ℝ => Real.log x) (Set.Icc x₁ x₂) :=
  Real.continuousOn_log.mono (fun x hx => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ne_of_gt (lt_of_lt_of_le hx₁ hx.1))

/-- The bracket `σ·cos(t·log x) + t·sin(t·log x)` is continuous on `[x₁, x₂]`
when `0 < x₁`. -/
theorem continuousOn_bracket211 {σ t x₁ x₂ : ℝ} (hx₁ : 0 < x₁) :
    ContinuousOn (fun x : ℝ => σ * Real.cos (t * Real.log x) +
      t * Real.sin (t * Real.log x)) (Set.Icc x₁ x₂) := by
  have hθ : ContinuousOn (fun x : ℝ => t * Real.log x) (Set.Icc x₁ x₂) :=
    continuousOn_const.mul (continuousOn_log211 hx₁)
  have hsin : ContinuousOn (fun x : ℝ => Real.sin (t * Real.log x)) (Set.Icc x₁ x₂) := by
    simpa [Function.comp_def] using Real.continuous_sin.comp_continuousOn hθ
  have hcos : ContinuousOn (fun x : ℝ => Real.cos (t * Real.log x)) (Set.Icc x₁ x₂) := by
    simpa [Function.comp_def] using Real.continuous_cos.comp_continuousOn hθ
  exact (continuousOn_const.mul hcos).add (continuousOn_const.mul hsin)

/-- The shifted antiderivative is continuous on `[x₁, x₂]` when `0 < x₁`. -/
theorem continuousOn_Ashift211 {σ t x₁ x₂ : ℝ} (hx₁ : 0 < x₁) :
    ContinuousOn (fun x : ℝ => Ashift211 σ t x) (Set.Icc x₁ x₂) := by
  have hθ : ContinuousOn (fun x : ℝ => t * Real.log x) (Set.Icc x₁ x₂) :=
    continuousOn_const.mul (continuousOn_log211 hx₁)
  have hsin : ContinuousOn (fun x : ℝ => Real.sin (t * Real.log x)) (Set.Icc x₁ x₂) := by
    simpa [Function.comp_def] using Real.continuous_sin.comp_continuousOn hθ
  have hcos : ContinuousOn (fun x : ℝ => Real.cos (t * Real.log x)) (Set.Icc x₁ x₂) := by
    simpa [Function.comp_def] using Real.continuous_cos.comp_continuousOn hθ
  unfold Ashift211 A211
  exact (((continuousOn_const.mul hsin).sub (continuousOn_const.mul hcos)).div_const t).add
    continuousOn_const

/-- Real powers `x ↦ x^p` are continuous on `[x₁, x₂]` when `0 < x₁`. -/
theorem continuousOn_rpow211 {p x₁ x₂ : ℝ} (hx₁ : 0 < x₁) :
    ContinuousOn (fun x : ℝ => x ^ p) (Set.Icc x₁ x₂) :=
  continuousOn_id.rpow_const (fun _x hx =>
    Or.inl (ne_of_gt (lt_of_lt_of_le hx₁ hx.1)))

/-- **Exact weighted integral (integration by parts):** with
`w(x) = x^{-σ-1}`, `W(x) = x^{-σ}` and `A = Ashift211`,
`∫_{x₁}^{x₂} w·B = W(x₂)A(x₂) - W(x₁)A(x₁) + σ·∫_{x₁}^{x₂} w·A`,
by FTC applied to `W·A` (whose derivative is `w·B - σ·w·A`). -/
theorem weighted_integral_eq211 {σ t x₁ x₂ : ℝ} (ht : 0 < t) (hx₁ : 0 < x₁)
    (hle : x₁ ≤ x₂) :
    (∫ x in x₁..x₂, x ^ (-σ - 1) * (σ * Real.cos (t * Real.log x) +
        t * Real.sin (t * Real.log x))) =
      (x₂ ^ (-σ) * Ashift211 σ t x₂ - x₁ ^ (-σ) * Ashift211 σ t x₁) +
      σ * (∫ x in x₁..x₂, x ^ (-σ - 1) * Ashift211 σ t x) := by
  have hcont_w : ContinuousOn (fun x : ℝ => x ^ (-σ - 1)) (Set.Icc x₁ x₂) :=
    continuousOn_rpow211 hx₁
  have hcont_B : ContinuousOn (fun x : ℝ => σ * Real.cos (t * Real.log x) +
      t * Real.sin (t * Real.log x)) (Set.Icc x₁ x₂) :=
    continuousOn_bracket211 (σ := σ) (t := t) hx₁
  have hcont_A : ContinuousOn (fun x : ℝ => Ashift211 σ t x) (Set.Icc x₁ x₂) :=
    continuousOn_Ashift211 (σ := σ) (t := t) hx₁
  have hint_wB : IntervalIntegrable (fun x : ℝ => x ^ (-σ - 1) *
      (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)))
      volume x₁ x₂ :=
    (hcont_w.mul hcont_B).intervalIntegrable_of_Icc hle
  have hint_wA : IntervalIntegrable (fun x : ℝ => x ^ (-σ - 1) * Ashift211 σ t x)
      volume x₁ x₂ :=
    (hcont_w.mul hcont_A).intervalIntegrable_of_Icc hle
  have hint_D : IntervalIntegrable (fun x : ℝ => x ^ (-σ - 1) *
        (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)) -
        σ * (x ^ (-σ - 1) * Ashift211 σ t x)) volume x₁ x₂ :=
    hint_wB.sub (hint_wA.const_mul σ)
  have hderiv : ∀ x ∈ Set.uIcc x₁ x₂,
      HasDerivAt (fun y : ℝ => y ^ (-σ) * Ashift211 σ t y)
        (x ^ (-σ - 1) * (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)) -
          σ * (x ^ (-σ - 1) * Ashift211 σ t x)) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hxpos : 0 < x := lt_of_lt_of_le hx₁ hx.1
    have hx0 : x ≠ 0 := hxpos.ne'
    have hW : HasDerivAt (fun y : ℝ => y ^ (-σ)) ((-σ) * x ^ (-σ - 1)) x := by
      have h := Real.hasDerivAt_rpow_const (Or.inl hx0) (x := x) (p := -σ)
      exact h
    have hA := hasDerivAt_Ashift211 (σ := σ) (t := t) ht.ne' hxpos
    have hprod := hW.mul hA
    convert hprod using 1
    have hr : x ^ (-σ - 1) = x ^ (-σ) / x := by
      have e : (-σ - 1 : ℝ) = (-σ) - 1 := by ring
      rw [e]
      exact Real.rpow_sub_one hx0 (-σ)
    have e : x ^ (-σ) * ((σ * Real.cos (t * Real.log x) +
          t * Real.sin (t * Real.log x)) / x) =
        x ^ (-σ - 1) * (σ * Real.cos (t * Real.log x) +
          t * Real.sin (t * Real.log x)) := by
      rw [hr]
      ring
    rw [e]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_D
  have hsub : (∫ x in x₁..x₂, x ^ (-σ - 1) *
        (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x)) -
        σ * (x ^ (-σ - 1) * Ashift211 σ t x)) =
      (∫ x in x₁..x₂, x ^ (-σ - 1) * (σ * Real.cos (t * Real.log x) +
        t * Real.sin (t * Real.log x))) -
        σ * (∫ x in x₁..x₂, x ^ (-σ - 1) * Ashift211 σ t x) := by
    rw [intervalIntegral.integral_sub hint_wB (hint_wA.const_mul σ),
      intervalIntegral.integral_const_mul]
  linarith [hFTC, hsub]

/-- **Exact per-zone net:** over a full period zone the boundary values of
`A` coincide, so the weighted bracket integral is the boundary term
`A(x₁)·(W(x₂) - W(x₁))` plus `σ·∫_zone w·A`. -/
theorem zone_integral_eq211 {σ t : ℝ} (ht : 0 < t) (j : ℤ) :
    (∫ x in zoneLo211 t j..zoneLo211 t (j + 1), x ^ (-σ - 1) *
        (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x))) =
      Ashift211 σ t (zoneLo211 t j) *
        ((zoneLo211 t (j + 1)) ^ (-σ) - (zoneLo211 t j) ^ (-σ)) +
        σ * (∫ x in zoneLo211 t j..zoneLo211 t (j + 1),
          x ^ (-σ - 1) * Ashift211 σ t x) := by
  rw [weighted_integral_eq211 ht (zoneLo211_pos t j)
    (zoneLo211_lt_zoneLo_succ ht j).le, Ashift211_zoneLo_succ ht j]
  ring

/-- **Zone 0 net:** the boundary term vanishes (`A = 0` at `θ = 0`), so the
first period zone contributes exactly `σ·∫ w·A`. -/
theorem zone0_integral_eq211 {σ t : ℝ} (ht : 0 < t) :
    (∫ x in zoneLo211 t 0..zoneLo211 t (0 + 1), x ^ (-σ - 1) *
        (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x))) =
      σ * (∫ x in zoneLo211 t 0..zoneLo211 t (0 + 1),
        x ^ (-σ - 1) * Ashift211 σ t x) := by
  rw [zone_integral_eq211 ht 0, Ashift211_zoneLo_zero ht.ne']
  simp

/-- **Per-zone weighted bound:** on the strip `σ ∈ [1/2, 1]`, `t ∈ [3/4, 1]`,
`|∫_zone w·B| ≤ 8·(x₁^{-σ} - x₂^{-σ})`, from the exact formula and `|A| ≤ 4`. -/
theorem abs_zone_integral_le211 {σ t : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ) (hσ2 : σ ≤ 1)
    (ht1 : (3 / 4 : ℝ) ≤ t) (ht2 : t ≤ 1) (j : ℤ) :
    |∫ x in zoneLo211 t j..zoneLo211 t (j + 1), x ^ (-σ - 1) *
        (σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x))| ≤
      8 * ((zoneLo211 t j) ^ (-σ) - (zoneLo211 t (j + 1)) ^ (-σ)) := by
  have ht : (0 : ℝ) < t := by linarith
  have hσ : (0 : ℝ) < σ := by linarith
  have hσabs : |σ| ≤ 1 := abs_le.mpr ⟨by linarith, hσ2⟩
  set a := zoneLo211 t j with ha_def
  set b := zoneLo211 t (j + 1) with hb_def
  have ha : 0 < a := zoneLo211_pos t j
  have hab : a ≤ b := (zoneLo211_lt_zoneLo_succ ht j).le
  have hmem : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    intro h
    linarith [ha, h.1]
  have hmass : (∫ x in a..b, x ^ (-σ - 1)) = (a ^ (-σ) - b ^ (-σ)) / σ := by
    have hr : (-σ - 1 : ℝ) ≠ -1 := by
      intro h
      have : σ = 0 := by linarith [h]
      linarith [hσ, this.le]
    rw [integral_rpow (Or.inr ⟨hr, hmem⟩)]
    have e : -σ - 1 + 1 = -σ := by ring
    rw [e]
    field_simp
    ring
  have hWmono : b ^ (-σ) ≤ a ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos ha hab (neg_nonpos.mpr hσ.le)
  have hΔnn : (0 : ℝ) ≤ a ^ (-σ) - b ^ (-σ) := by linarith [hWmono]
  have hcont_w : ContinuousOn (fun x : ℝ => x ^ (-σ - 1)) (Set.Icc a b) :=
    continuousOn_rpow211 ha
  have hcont_A : ContinuousOn (fun x : ℝ => Ashift211 σ t x) (Set.Icc a b) :=
    continuousOn_Ashift211 ha
  have hint_abs : IntervalIntegrable (fun x : ℝ => ‖x ^ (-σ - 1) * Ashift211 σ t x‖)
      volume a b :=
    ((hcont_w.mul hcont_A).norm).intervalIntegrable_of_Icc hab
  have hint_4w : IntervalIntegrable (fun x : ℝ => 4 * x ^ (-σ - 1)) volume a b :=
    (hcont_w.const_mul 4).intervalIntegrable_of_Icc hab
  have hAint_abs : |∫ x in a..b, x ^ (-σ - 1) * Ashift211 σ t x| ≤
      4 * ((a ^ (-σ) - b ^ (-σ)) / σ) := by
    calc |∫ x in a..b, x ^ (-σ - 1) * Ashift211 σ t x|
        = ‖∫ x in a..b, x ^ (-σ - 1) * Ashift211 σ t x‖ := by
          rw [Real.norm_eq_abs]
      _ ≤ ∫ x in a..b, ‖x ^ (-σ - 1) * Ashift211 σ t x‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ x in a..b, 4 * x ^ (-σ - 1) := by
          apply intervalIntegral.integral_mono_on hab hint_abs hint_4w
          intro x hx
          have hxpos : (0 : ℝ) < x := lt_of_lt_of_le ha hx.1
          have hw : (0 : ℝ) ≤ x ^ (-σ - 1) :=
            Real.rpow_nonneg hxpos.le _
          have hA4 : |Ashift211 σ t x| ≤ 4 := abs_Ashift211_le hσabs ht1 ht2
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
          have h := mul_le_mul_of_nonneg_left hA4 hw
          linarith [h]
      _ = 4 * ((a ^ (-σ) - b ^ (-σ)) / σ) := by
          rw [intervalIntegral.integral_const_mul, hmass]
  have hbdry : |Ashift211 σ t a * (b ^ (-σ) - a ^ (-σ))| ≤
      4 * (a ^ (-σ) - b ^ (-σ)) := by
    have hA4 : |Ashift211 σ t a| ≤ 4 := abs_Ashift211_le hσabs ht1 ht2
    rw [abs_mul, abs_of_nonpos (by linarith [hWmono] : b ^ (-σ) - a ^ (-σ) ≤ 0)]
    have e : -(b ^ (-σ) - a ^ (-σ)) = a ^ (-σ) - b ^ (-σ) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hA4 hΔnn
  rw [zone_integral_eq211 ht j]
  calc |Ashift211 σ t a * (b ^ (-σ) - a ^ (-σ)) +
          σ * (∫ x in a..b, x ^ (-σ - 1) * Ashift211 σ t x)|
      ≤ |Ashift211 σ t a * (b ^ (-σ) - a ^ (-σ))| +
          |σ * (∫ x in a..b, x ^ (-σ - 1) * Ashift211 σ t x)| := abs_add_le _ _
    _ ≤ 4 * (a ^ (-σ) - b ^ (-σ)) + σ * (4 * ((a ^ (-σ) - b ^ (-σ)) / σ)) := by
        apply add_le_add hbdry
        rw [abs_mul, abs_of_nonneg hσ.le]
        exact mul_le_mul_of_nonneg_left hAint_abs hσ.le
    _ = 8 * (a ^ (-σ) - b ^ (-σ)) := by
        field_simp
        ring

/-! ## 4. The coarse uniform-bracket scheme on `[3/4, 1]`: honest negative net

The scheme is Phase 210's assembly with the following replacements, all
valid for `3/4 ≤ |t| ≤ 1`:

* zone 1 (`x ≤ 8`): bracket `≥ 1/10` (`bracket_ge211_zone1`; for
  `θ ≤ π/2` even `≥ 1/2`, and for `θ ∈ (π/2, 21/10]` use
  `cos θ ≥ -13/25`, `sin θ ≥ 21/25`);
* every later zone: bracket `≥ -3/2`, from the amplitude bound
  `√(σ² + t²) ≤ √2 ≤ 3/2` (`bracket_ge211_far`) — this is sharp in every
  period zone by Section 2, so no uniform improvement exists;
* Phase 210's zone weight sums (`533/840` below on zone 1;
  `5/39, 61/756, …` above on zones 2–10) and a `3/64` tail at `K = 2048`.

Its net `zoneNet211 ≈ -0.547` is **negative**: the coarse uniform-bracket
method cannot certify positivity on `[3/4, 1]`. This is an obstruction to
that scheme only, not a statement about `η(s)` (whose real part is
numerically `≈ 0.6` there); a sharper argument must exploit the exact
per-zone formula of Section 3 instead of bounding the bracket uniformly
on each zone. -/

/-- `√2 ≤ 3/2`. -/
theorem sqrt_two_le211 : Real.sqrt 2 ≤ 3 / 2 := by
  calc Real.sqrt 2 ≤ Real.sqrt (9 / 4) := Real.sqrt_le_sqrt (by norm_num)
    _ = 3 / 2 := by
        rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Far-zone bracket bound on `[3/4, 1]`:** bracket `≥ -3/2` for
`|σ| ≤ 1`, `|t| ≤ 1`, from `√(σ²+t²) ≤ √2 ≤ 3/2`. -/
theorem bracket_ge211_far {σ t θ : ℝ} (hσ : |σ| ≤ 1) (ht : |t| ≤ 1) :
    (-3 / 2 : ℝ) ≤ σ * Real.cos θ + t * Real.sin θ := by
  have hσ2 : σ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    have h := abs_le.mp hσ
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - σ by linarith)
      (show (0 : ℝ) ≤ 1 + σ by linarith)]
  have ht2 : t ^ 2 ≤ (1 : ℝ) ^ 2 := by
    have h := abs_le.mp ht
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - t by linarith)
      (show (0 : ℝ) ≤ 1 + t by linarith)]
  have hsqrt : Real.sqrt (σ ^ 2 + t ^ 2) ≤ 3 / 2 := by
    calc Real.sqrt (σ ^ 2 + t ^ 2) ≤ Real.sqrt 2 :=
          Real.sqrt_le_sqrt (by linarith [hσ2, ht2])
      _ ≤ 3 / 2 := sqrt_two_le211
  have h := bracket_abs_le_sqrt211 (σ := σ) (t := t) (θ := θ)
  have h' := (abs_le.mp h).1
  linarith [h', hsqrt]

/-- **Zone 1 bracket bound (`t ≥ 0`):** for `1/2 ≤ σ ≤ 1`, `3/4 ≤ t ≤ 1`
and `1 ≤ x ≤ 8`, `σ·cos(t·log x) + t·sin(t·log x) ≥ 1/10`. -/
theorem bracket_ge211_zone1_nonneg {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 1) (ht1 : (3 / 4 : ℝ) ≤ t) (ht2 : t ≤ 1) (hx1 : (1 : ℝ) ≤ x)
    (hx2 : x ≤ 8) :
    (1 / 10 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hL : Real.log x ≤ 5199 / 2500 := log_le_eight210 hx0 hx2
  have hθ0 : (0 : ℝ) ≤ t * Real.log x := mul_nonneg (by linarith) hL0
  have hθle : t * Real.log x ≤ 21 / 10 := by
    have hmul : t * Real.log x ≤ 1 * (5199 / 2500) :=
      mul_le_mul ht2 hL hL0 (by norm_num)
    norm_num at hmul ⊢
    linarith [hmul]
  have hπ := pi_gt209
  rcases le_or_gt (t * Real.log x) (Real.pi / 2) with hhalf | hhalf
  · have hcos : (0 : ℝ) ≤ Real.cos (t * Real.log x) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · have hπ' := Real.pi_pos
        linarith [hθ0, hπ']
      · exact hhalf
    have hsin : (0 : ℝ) ≤ Real.sin (t * Real.log x) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi hθ0
      have hπ' := Real.pi_pos
      linarith [hhalf, hπ']
    have hσcos : (1 / 2 : ℝ) * Real.cos (t * Real.log x) ≤
        σ * Real.cos (t * Real.log x) :=
      mul_le_mul_of_nonneg_right hσ1 hcos
    have htsin : (1 / 2 : ℝ) * Real.sin (t * Real.log x) ≤
        t * Real.sin (t * Real.log x) :=
      mul_le_mul_of_nonneg_right (by linarith) hsin
    have hsum := one_le_cos_add_sin210 hcos hsin
    linarith [hσcos, htsin, hsum]
  · have hc : (-13 / 25 : ℝ) ≤ Real.cos (t * Real.log x) :=
      cos210_2110.trans (cos_ge210_of_le hθ0 (by linarith [hπ]) hθle)
    have hs : (21 / 25 : ℝ) ≤ Real.sin (t * Real.log x) := by
      have h := sin_ge210_of_mem (a := 3 / 2) (b := 21 / 10) (by norm_num)
        (by linarith [hπ]) (by linarith [hhalf, hπ]) hθle
      exact (le_min (by linarith [sin210_32]) sin210_2110).trans h
    have hσcos : (-13 / 25 : ℝ) ≤ σ * Real.cos (t * Real.log x) := by
      by_cases hcos0 : (0 : ℝ) ≤ Real.cos (t * Real.log x)
      · have hnn : (0 : ℝ) ≤ σ * Real.cos (t * Real.log x) :=
          mul_nonneg (by linarith) hcos0
        linarith [hnn]
      · have hcosneg : Real.cos (t * Real.log x) ≤ 0 := by linarith [hcos0]
        have hnp : (1 - σ) * Real.cos (t * Real.log x) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hcosneg
        linarith [hnp, hc]
    have htsin : (63 / 100 : ℝ) ≤ t * Real.sin (t * Real.log x) := by
      have h := mul_le_mul ht1 hs (by norm_num) (by linarith)
      norm_num at h ⊢
      linarith [h]
    linarith [hσcos, htsin]

/-- **Zone 1 bracket bound (`3/4 ≤ |t| ≤ 1`):** bracket `≥ 1/10` for
`1 ≤ x ≤ 8`, by evenness in `t`. -/
theorem bracket_ge211_zone1 {σ t x : ℝ} (hσ1 : (1 / 2 : ℝ) ≤ σ)
    (hσ2 : σ ≤ 1) (ht1 : (3 / 4 : ℝ) ≤ |t|) (ht2 : |t| ≤ 1)
    (hx1 : (1 : ℝ) ≤ x) (hx2 : x ≤ 8) :
    (1 / 10 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  rcases le_total 0 t with ht0 | ht0
  · have ht1' : (3 / 4 : ℝ) ≤ t := by rwa [abs_of_nonneg ht0] at ht1
    exact bracket_ge211_zone1_nonneg hσ1 hσ2 ht1' (abs_le.mp ht2).2 hx1 hx2
  · rw [← bracket_even209 (σ := σ) (t := t) (L := Real.log x)]
    have h1 : (3 / 4 : ℝ) ≤ -t := by rwa [abs_of_nonpos ht0] at ht1
    have h2 : -t ≤ 1 := by
      have h := abs_le.mp ht2
      linarith [h.1]
    exact bracket_ge211_zone1_nonneg hσ1 hσ2 h1 h2 hx1 hx2

/-- `‖s‖ ≤ 3/2` on `[1/2, 1] × [-1, 1]`. -/
theorem norm_le211 {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 1)
    (ht : |s.im| ≤ 1) :
    ‖s‖ ≤ 3 / 2 := by
  have hre2 : s.re ^ 2 ≤ (1 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - s.re by linarith)
      (show (0 : ℝ) ≤ 1 + s.re by linarith)]
  have him2 : s.im ^ 2 ≤ (1 : ℝ) ^ 2 := by
    have h := abs_le.mp ht
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - s.im by linarith)
      (show (0 : ℝ) ≤ 1 + s.im by linarith)]
  have hsq : ‖s‖ ^ 2 ≤ (3 / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg s]

/-- Tail at `K = 2048` on `[1/2, 1] × [-1, 1]`: at most `3/64`. -/
theorem tail_le211_2048 {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 1)
    (ht : |s.im| ≤ 1) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 2048, etaPair203 s k‖ ≤ (3 / 64 : ℝ) := by
  have hspos : (0 : ℝ) < s.re := by linarith
  have htail := norm_dirichletEta_tail_le205 s hσ1 (K := 2048) (by norm_num)
  rw [show (2 * (2048 : ℕ) : ℝ) = 4096 by norm_num] at htail
  refine htail.trans ?_
  have hpow : (4096 : ℝ) ^ (-s.re) ≤ 1 / 64 := by
    have h1 : (4096 : ℝ) ^ (-s.re) ≤ (4096 : ℝ) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (4096 : ℝ) ^ (-(1 / 2) : ℝ) = 1 / 64 := by
      rw [show (-(1 / 2) : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow, show (4096 : ℝ) = 64 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    exact h1.trans_eq h2
  have hinv : 1 / s.re ≤ 2 := by
    rw [div_le_iff₀ hspos]
    linarith
  have hnorm := norm_le211 hσ1 hσ2 ht
  calc ‖s‖ * (4096 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((4096 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ (3 / 2) * ((1 / 64) * 2) :=
        mul_le_mul hnorm
          (mul_le_mul hpow hinv (by positivity) (by norm_num))
          (by positivity) (by norm_num)
    _ = 3 / 64 := by norm_num

/-- **Net of the coarse uniform-bracket scheme** on `[3/4, 1]` at
`K = 2048`: zone-1 positive contribution `(1/10)·(533/840)`, zones 2–10
at the uniform amplitude bound `-3/2` times their Phase 210 weight-sum
upper bounds, minus the `3/64` tail. -/
def zoneNet211 : ℝ :=
  (1 / 10) * (533 / 840) + (-3 / 2) * (5 / 39) + (-3 / 2) * (61 / 756) +
    (-3 / 2) * (725 / 13197) + (-3 / 2) * (103 / 2686) + (-3 / 2) * (71 / 2704) +
    (-3 / 2) * (403 / 21692) + (-3 / 2) * (47 / 3616) + (-3 / 2) * (534 / 57739) +
    (-3 / 2) * (47 / 7232) - 3 / 64

/-- **Tier B obstruction:** the weighted net of the coarse uniform-bracket
scheme over `3/4 ≤ |t| ≤ 1` (with `1/2 ≤ σ ≤ 1`) is `< 0` (`≈ -0.547`), so
that scheme cannot certify positivity of `‖η(s)‖` on this strip. This is
pure certified arithmetic about `zoneNet211`; it does not assert that
`η(s)` is small (it is not — see Section 4 header). -/
theorem zone_net_negative211 : zoneNet211 < 0 := by
  rw [zoneNet211]
  norm_num

/-! ## 5. Assembly with the (negative) scheme net -/

/-- **Strip bound with the scheme's net constant (Tier B, negative):** for
`1/2 ≤ σ ≤ 1` and `3/4 ≤ |t| ≤ 1`, `zoneNet211 ≤ ‖η(s)‖`. The proof is
Phase 210's assembly at `K = 2048` with zone-1 bracket `≥ 1/10` and every
later bracket `≥ -3/2`; since `zoneNet211 < 0` (`zone_net_negative211`),
this certifies no positivity — it records exactly what the coarse
uniform-bracket method delivers on `[3/4, 1]`. No positive `c` is claimed. -/
theorem eta_lower_half_strip211 :
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → (3 / 4 : ℝ) ≤ |s.im| →
      |s.im| ≤ (1 : ℝ) → zoneNet211 ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht1 ht2
  have hspos : (0 : ℝ) < s.re := by linarith
  have hσabs : |s.re| ≤ 1 := abs_le.mpr ⟨by linarith, hσ2⟩
  -- Zone 1: k < 4, bracket ≥ 1/10.
  have hZ1 : (1 / 10 : ℝ) * (∑ k ∈ Finset.range 4, pairWeight209 s.re k) ≤
      ∑ k ∈ Finset.range 4, (etaPair203 s k).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk4 : k < 4 := Finset.mem_range.mp hk
    apply re_etaPair_ge209_of_bracket hspos
    intro x hx1 hx2
    apply bracket_ge211_zone1 hσ1 hσ2 ht1 ht2 _ _
    · exact (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1) :
        (1 : ℝ) ≤ (((2 * k + 1 : ℕ)) : ℝ)).trans hx1
    · refine hx2.trans ?_
      exact_mod_cast (by omega : 2 * k + 2 ≤ 8)
  -- Every later zone: bracket ≥ -3/2 (uniform amplitude bound).
  have hfar : ∀ (a m : ℕ), (-3 / 2 : ℝ) *
        (∑ j ∈ Finset.range m, pairWeight209 s.re (a + j)) ≤
      ∑ j ∈ Finset.range m, (etaPair203 s (a + j)).re := by
    intro a m
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply re_etaPair_ge209_of_bracket hspos
    intro x _ _
    exact bracket_ge211_far hσabs ht2
  -- Numeric zone bounds.
  have hZ1num : (1 / 10 : ℝ) * (533 / 840) ≤
      ∑ k ∈ Finset.range 4, (etaPair203 s k).re :=
    (mul_le_mul_of_nonneg_left (sum_pairWeight210_zone1_ge hspos hσ2)
      (by norm_num)).trans hZ1
  have hZ2num : (-3 / 2 : ℝ) * (5 / 39) ≤
      ∑ j ∈ Finset.range 4, (etaPair203 s (4 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight210_zone2_le hσ1)
      (by norm_num)).trans (hfar 4 4)
  have hZ3num : (-3 / 2 : ℝ) * (61 / 756) ≤
      ∑ j ∈ Finset.range 8, (etaPair203 s (8 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight210_zone3_le hσ1)
      (by norm_num)).trans (hfar 8 8)
  have hZ4num : (-3 / 2 : ℝ) * (725 / 13197) ≤
      ∑ j ∈ Finset.range 16, (etaPair203 s (16 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight210_zone4_le hσ1)
      (by norm_num)).trans (hfar 16 16)
  have hZ5num : (-3 / 2 : ℝ) * (103 / 2686) ≤
      ∑ j ∈ Finset.range 32, (etaPair203 s (32 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight210_zone5_le hσ1)
      (by norm_num)).trans (hfar 32 32)
  have hZ6num : (-3 / 2 : ℝ) * (71 / 2704) ≤
      ∑ j ∈ Finset.range 64, (etaPair203 s (64 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight210_zone6_le hσ1)
      (by norm_num)).trans (hfar 64 64)
  have hZ7num : (-3 / 2 : ℝ) * (403 / 21692) ≤
      ∑ j ∈ Finset.range 128, (etaPair203 s (128 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight210_zone7_le hσ1)
      (by norm_num)).trans (hfar 128 128)
  have hZ8num : (-3 / 2 : ℝ) * (47 / 3616) ≤
      ∑ j ∈ Finset.range 256, (etaPair203 s (256 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight210_zone8_le hσ1)
      (by norm_num)).trans (hfar 256 256)
  have hZ9num : (-3 / 2 : ℝ) * (534 / 57739) ≤
      ∑ j ∈ Finset.range 512, (etaPair203 s (512 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight210_zone9_le hσ1)
      (by norm_num)).trans (hfar 512 512)
  have hZ10num : (-3 / 2 : ℝ) * (47 / 7232) ≤
      ∑ j ∈ Finset.range 1024, (etaPair203 s (1024 + j)).re :=
    (mul_le_mul_of_nonpos_left (sum_pairWeight210_zone10_le hσ1)
      (by norm_num)).trans (hfar 1024 1024)
  -- Split the 2048-term partial sum into zones (binary splitting).
  have e2048 : (∑ k ∈ Finset.range 2048, (etaPair203 s k).re) =
      (∑ k ∈ Finset.range 1024, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 1024, (etaPair203 s (1024 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 1024 1024
    norm_num at h
    exact h
  have e1024 : (∑ k ∈ Finset.range 1024, (etaPair203 s k).re) =
      (∑ k ∈ Finset.range 512, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 512, (etaPair203 s (512 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 512 512
    norm_num at h
    exact h
  have e512 : (∑ k ∈ Finset.range 512, (etaPair203 s k).re) =
      (∑ k ∈ Finset.range 256, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 256, (etaPair203 s (256 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 256 256
    norm_num at h
    exact h
  have e256 : (∑ k ∈ Finset.range 256, (etaPair203 s k).re) =
      (∑ k ∈ Finset.range 128, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 128, (etaPair203 s (128 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 128 128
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
      (∑ k ∈ Finset.range 16, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 16, (etaPair203 s (16 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 16 16
    norm_num at h
    exact h
  have e16 : (∑ k ∈ Finset.range 16, (etaPair203 s k).re) =
      (∑ k ∈ Finset.range 8, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 8, (etaPair203 s (8 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 8 8
    norm_num at h
    exact h
  have e8 : (∑ k ∈ Finset.range 8, (etaPair203 s k).re) =
      (∑ k ∈ Finset.range 4, (etaPair203 s k).re) +
        ∑ j ∈ Finset.range 4, (etaPair203 s (4 + j)).re := by
    have h := Finset.sum_range_add (fun k => (etaPair203 s k).re) 4 4
    norm_num at h
    exact h
  have hpart : (1 / 10 : ℝ) * (533 / 840) + (-3 / 2) * (5 / 39) +
        (-3 / 2) * (61 / 756) + (-3 / 2) * (725 / 13197) +
        (-3 / 2) * (103 / 2686) + (-3 / 2) * (71 / 2704) +
        (-3 / 2) * (403 / 21692) + (-3 / 2) * (47 / 3616) +
        (-3 / 2) * (534 / 57739) + (-3 / 2) * (47 / 7232) ≤
      ∑ k ∈ Finset.range 2048, (etaPair203 s k).re := by
    rw [e2048, e1024, e512, e256, e128, e64, e32, e16, e8]
    linarith [hZ1num, hZ2num, hZ3num, hZ4num, hZ5num, hZ6num, hZ7num, hZ8num,
      hZ9num, hZ10num]
  -- Add the tail.
  have htail := tail_le211_2048 hσ1 hσ2 ht2
  have hre : (dirichletEta s).re =
      (∑ k ∈ Finset.range 2048, etaPair203 s k).re +
        (dirichletEta s - ∑ k ∈ Finset.range 2048, etaPair203 s k).re := by
    have hadd : (∑ k ∈ Finset.range 2048, etaPair203 s k) +
        (dirichletEta s - ∑ k ∈ Finset.range 2048, etaPair203 s k) =
        dirichletEta s := by abel
    rw [← Complex.add_re, hadd]
  have htail_re : -(3 / 64 : ℝ) ≤
      (dirichletEta s - ∑ k ∈ Finset.range 2048, etaPair203 s k).re := by
    have h := Complex.abs_re_le_norm (dirichletEta s - ∑ k ∈ Finset.range 2048, etaPair203 s k)
    have h2 := abs_le.mp (h.trans htail)
    exact h2.1
  have hnorm_re : zoneNet211 ≤ (dirichletEta s).re := by
    rw [hre, re_sum206, zoneNet211]
    linarith [hpart, htail_re]
  calc zoneNet211 ≤ (dirichletEta s).re := hnorm_re
    _ ≤ |(dirichletEta s).re| := le_abs_self _
    _ ≤ ‖dirichletEta s‖ := Complex.abs_re_le_norm _

end

end ProofGen.Erdos479
