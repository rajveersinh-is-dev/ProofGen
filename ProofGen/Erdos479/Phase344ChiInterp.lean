module

public import ProofGen.Erdos479.Phase343ChiOneValue
public import ProofGen.Erdos479.Phase158SharpWidth
public import ProofGen.Erdos479.Phase232StripL

/-!
# Erdős Problem 479: Phase 344 — three-lines interpolation for `L(s, χ₃)`

**Scope (read first).** This file proves one *interpolation value bound*:

`∃ C > 0, ∀ z, 0 ≤ Re z → Re z ≤ 1 → 2 ≤ |Im z| →`
`‖L(z, χ₃)‖ ≤ C·(|Im z|+2)^{(1-Re z)/2}·(4+log(|Im z|+2))`

for `χ₃ = chi3Dir226`, the quadratic character mod `3`. It is the `L(χ₃)`
analogue of `exists_norm_riemannZeta_le_rpow_interp01_v2`
(`Phase158SharpWidth.lean:398`), with the same polynomial exponent
`θ(σ) = (1-σ)/2` and a single logarithmic factor.

It does **not** prove `ChiNarrowStripLower251`, does not prove a zero-free
region for `L(χ₃)`, and gives **no** infinitude statement. Erdős 479 remains
**OPEN**.

**Route.**
* `Re = 1` boundary: `exists_norm_LFunction_chi3_one_le_log` (Phase 343),
  exponent `0` with one log factor.
* `Re = 0` boundary: functional equation (`XiChi231_eq231`,
  `XiChi231_one_sub231`, Phase 231) at `Re s = 0`, the `Re = 1` value bound
  at `1-s`, and the **exact** gamma-factor ratio
  `‖Γ(1+iy)‖/‖Γ(1/2+iy)‖ ≤ √(|y|+2)` (proved here from Euler's reflection
  formula), giving exponent `1/2` with one log factor.
* Hadamard three-lines on the strip `[0,1]` (Mathlib
  `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`)
  applied to `z ↦ L(z)·exp((z-z₀)²)`, exactly as in Phase 158, yields
  exponent `(1-σ)/2` at `Re z = σ`.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Metric
open scoped Topology

noncomputable section

/-! ## 1. The exact gamma-factor ratio on the line `Re v = 1/2`

For `y : ℝ` we prove
`‖Γ(1+iy)‖² = π|y|/sinh(π|y|)` and `‖Γ(1/2+iy)‖² = π/cosh(πy)`
(Euler reflection), hence `‖Γ(1+iy)‖/‖Γ(1/2+iy)‖ ≤ √(|y|+2)`. -/

/-- `|sinh x| = sinh |x|`. -/
theorem abs_sinh_eq_sinh_abs (x : ℝ) : |Real.sinh x| = Real.sinh |x| := by
  rcases lt_or_ge x 0 with h | h
  · rw [show |x| = -x from abs_of_neg h, Real.sinh_neg,
      abs_of_neg (Real.sinh_neg_iff.mpr h)]
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]

/-- `‖sin (π v)‖ = cosh (π y)` for `v = 1/2 + iy`. -/
theorem norm_sin_pi_half_add_I (y : ℝ) :
    ‖Complex.sin (Real.pi * ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))‖
      = Real.cosh (Real.pi * y) := by
  have harg : Real.pi * ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)
      = (Real.pi / 2 : ℂ) + ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
    one_mul, zero_mul, add_zero, Complex.cos_mul_I]
  have hcast : Complex.cosh (((Real.pi * y : ℝ)) : ℂ) = ((Real.cosh (Real.pi * y) : ℝ) : ℂ) := by
    simp [Complex.cosh]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.cosh_pos _).le]

/-- `‖sin (π s)‖ = |sinh (π y)|` for `s = iy`. -/
theorem norm_sin_pi_I_mul (y : ℝ) :
    ‖Complex.sin (Real.pi * ((y : ℂ) * Complex.I))‖
      = |Real.sinh (Real.pi * y)| := by
  have harg : Real.pi * ((y : ℂ) * Complex.I) = ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.sin_mul_I]
  have hcast : Complex.sinh (((Real.pi * y : ℝ)) : ℂ)
      = ((Real.sinh (Real.pi * y) : ℝ) : ℂ) := by
    simp [Complex.sinh]
  rw [hcast, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]

/-- `‖Γ(1/2 + iy)‖² = π / cosh (π y)` (Euler reflection at `1/2 + iy`). -/
theorem norm_Gamma_half_add_I_sq (y : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2
      = Real.pi / Real.cosh (Real.pi * y) := by
  set v : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I with hvdef
  have hvconj : (1 - v) = (starRingEnd ℂ) v := by
    rw [hvdef]
    rw [show (1 : ℂ) - (1 / 2 + (y : ℂ) * Complex.I)
        = ((1 / 2 : ℝ) : ℂ) - ((y : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [show (1 / 2 : ℂ) + (y : ℂ) * Complex.I
        = ((1 / 2 : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hrefl := Complex.Gamma_mul_Gamma_one_sub v
  have hΓconj : Complex.Gamma (1 - v) = (starRingEnd ℂ) (Complex.Gamma v) := by
    rw [hvconj, Complex.Gamma_conj]
  have hnorm : ‖Complex.Gamma v‖ * ‖Complex.Gamma v‖
      = Real.pi / Real.cosh (Real.pi * y) := by
    have h := congrArg norm hrefl
    simp only [norm_mul, hΓconj, Complex.norm_conj, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h
    rw [norm_sin_pi_half_add_I] at h
    exact h
  rw [← hnorm, pow_two]

/-- `‖Γ(iy)‖²·|y|·|sinh(πy)| = π` for `y ≠ 0` (Euler reflection at `iy`). -/
theorem norm_Gamma_I_mul_sq_mul {y : ℝ} (hy : y ≠ 0) :
    ‖Complex.Gamma ((y : ℂ) * Complex.I)‖ ^ 2 * |y|
      * |Real.sinh (Real.pi * y)| = Real.pi := by
  set s : ℂ := (y : ℂ) * Complex.I with hsdef
  have hsne : s ≠ 0 := by
    rw [hsdef, mul_ne_zero_iff]
    exact ⟨Complex.ofReal_ne_zero.mpr hy, Complex.I_ne_zero⟩
  have hneg : -s = (starRingEnd ℂ) s := by
    rw [hsdef]; simp
  have hΓ1 : Complex.Gamma (1 - s) = (-s) * Complex.Gamma (-s) := by
    have h := Complex.Gamma_add_one (-s) (neg_ne_zero.mpr hsne)
    rwa [show (-s) + 1 = 1 - s by ring] at h
  have hΓconj : Complex.Gamma (-s) = (starRingEnd ℂ) (Complex.Gamma s) := by
    rw [hneg, Complex.Gamma_conj]
  have hΓ1norm : ‖Complex.Gamma (1 - s)‖ = |y| * ‖Complex.Gamma s‖ := by
    rw [hΓ1, hΓconj, norm_mul, Complex.norm_conj, norm_neg, hsdef, norm_mul,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hrefl := Complex.Gamma_mul_Gamma_one_sub s
  have h := congrArg norm hrefl
  simp only [norm_mul, hΓ1norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos] at h
  rw [norm_sin_pi_I_mul] at h
  -- h : ‖Γ s‖ * (|y| * ‖Γ s‖) = π / |sinh (π y)|
  have hsin : (0 : ℝ) < |Real.sinh (Real.pi * y)| := by
    rw [abs_pos]
    exact Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hy)
  have hmul := congrArg (fun z : ℝ => z * |Real.sinh (Real.pi * y)|) h
  rw [div_mul_cancel₀ _ hsin.ne'] at hmul
  calc ‖Complex.Gamma s‖ ^ 2 * |y| * |Real.sinh (Real.pi * y)|
      = (‖Complex.Gamma s‖ * (|y| * ‖Complex.Gamma s‖))
        * |Real.sinh (Real.pi * y)| := by ring
    _ = Real.pi := hmul

/-- `‖Γ(1 + iy)‖² = π|y|/sinh(π|y|)` for `y ≠ 0`, from `Γ(1+w) = wΓ(w)`
and the reflection value of `‖Γ(iy)‖²`. -/
theorem norm_Gamma_one_add_I_sq {y : ℝ} (hy : y ≠ 0) :
    ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ ^ 2
      = Real.pi * |y| / Real.sinh (Real.pi * |y|) := by
  have hΓ1 : Complex.Gamma (1 + (y : ℂ) * Complex.I)
      = ((y : ℂ) * Complex.I) * Complex.Gamma ((y : ℂ) * Complex.I) := by
    have h := Complex.Gamma_add_one ((y : ℂ) * Complex.I)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hy) Complex.I_ne_zero)
    rwa [show ((y : ℂ) * Complex.I) + 1 = 1 + (y : ℂ) * Complex.I by ring] at h
  have hsin : ‖Complex.Gamma ((y : ℂ) * Complex.I)‖ ^ 2 * |y|
      * Real.sinh (Real.pi * |y|) = Real.pi := by
    have h := norm_Gamma_I_mul_sq_mul hy
    rwa [abs_sinh_eq_sinh_abs, abs_mul, abs_of_pos Real.pi_pos] at h
  have hsinhpos : (0 : ℝ) < Real.sinh (Real.pi * |y|) :=
    Real.sinh_pos_iff.mpr (by positivity)
  have hkey : ‖Complex.Gamma ((y : ℂ) * Complex.I)‖ ^ 2 * |y|
      = Real.pi / Real.sinh (Real.pi * |y|) := by
    rw [eq_div_iff hsinhpos.ne']
    simpa [mul_assoc] using hsin
  rw [hΓ1, norm_mul, mul_pow, Complex.norm_mul, Complex.norm_real, Complex.norm_I,
    mul_one, Real.norm_eq_abs]
  calc |y| ^ 2 * ‖Complex.Gamma ((y : ℂ) * Complex.I)‖ ^ 2
      = |y| * (‖Complex.Gamma ((y : ℂ) * Complex.I)‖ ^ 2 * |y|) := by ring
    _ = |y| * (Real.pi / Real.sinh (Real.pi * |y|)) := by rw [hkey]
    _ = Real.pi * |y| / Real.sinh (Real.pi * |y|) := by ring

/-- **Gamma ratio on `Re = 0`:** `‖Γ(1+iy)‖/‖Γ(1/2+iy)‖ ≤ √(|y|+2)`. -/
theorem norm_Gamma_one_add_I_div_half_add_I_le (y : ℝ) :
    ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖
        / ‖Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ Real.sqrt (|y| + 2) := by
  have hBpos : 0 < ‖Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp))
  rcases eq_or_ne y 0 with rfl | hy
  · -- y = 0: the ratio is `1/√π ≤ √2`.
    have hA : ‖Complex.Gamma (1 + ((0 : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      rw [show Complex.Gamma (1 + ((0 : ℝ) : ℂ) * Complex.I)
          = Complex.Gamma (1 : ℂ) by push_cast; ring]
      rw [Complex.Gamma_one, norm_one]
    have hB : ‖Complex.Gamma ((1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)‖
        = Real.sqrt Real.pi := by
      rw [show (1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le, Real.Gamma_one_half_eq]
    rw [hA, hB, abs_zero, zero_add]
    have hsp : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
    nlinarith [Real.sqrt_nonneg Real.pi, Real.sqrt_nonneg 2, Real.pi_gt_three, hsp, h2]
  · have hsq : (‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖
          / ‖Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖) ^ 2 ≤ |y| + 2 := by
      rw [div_pow, norm_Gamma_half_add_I_sq, norm_Gamma_one_add_I_sq hy]
      have hx : (0 : ℝ) < Real.pi * |y| := by positivity
      have hsinhpos : (0 : ℝ) < Real.sinh (Real.pi * |y|) :=
        Real.sinh_pos_iff.mpr hx
      have hcoshpos : (0 : ℝ) < Real.cosh (Real.pi * |y|) := Real.cosh_pos _
      have hcosheq : Real.cosh (Real.pi * y) = Real.cosh (Real.pi * |y|) := by
        rw [← Real.cosh_abs]
        congr 1
        rw [abs_mul, abs_of_pos Real.pi_pos]
      rw [hcosheq]
      have hcoth : Real.cosh (Real.pi * |y|)
          ≤ Real.sinh (Real.pi * |y|) * (1 + 1 / (Real.pi * |y|)) := by
        have hexp : Real.cosh (Real.pi * |y|) - Real.sinh (Real.pi * |y|)
            = Real.exp (-(Real.pi * |y|)) := Real.cosh_sub_sinh _
        have hexp1 : Real.exp (-(Real.pi * |y|)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          linarith
        have hself : Real.pi * |y| ≤ Real.sinh (Real.pi * |y|) :=
          Real.self_le_sinh_iff.mpr hx.le
        have hone : (1 : ℝ) ≤ Real.sinh (Real.pi * |y|) / (Real.pi * |y|) := by
          rw [le_div_iff₀ hx]
          simpa [one_mul] using hself
        have hle1 : (1 : ℝ) ≤ Real.sinh (Real.pi * |y|) * (1 / (Real.pi * |y|)) := by
          rw [← div_eq_mul_one_div]
          exact hone
        nlinarith [hexp, hexp1, hle1]
      have hcoth2 : Real.cosh (Real.pi * |y|) / Real.sinh (Real.pi * |y|)
          ≤ 1 + 1 / (Real.pi * |y|) := by
        rw [div_le_iff₀ hsinhpos]
        calc Real.cosh (Real.pi * |y|)
            ≤ Real.sinh (Real.pi * |y|) * (1 + 1 / (Real.pi * |y|)) := hcoth
          _ = (1 + 1 / (Real.pi * |y|)) * Real.sinh (Real.pi * |y|) := by ring
      have hL : Real.pi * |y| / Real.sinh (Real.pi * |y|)
            / (Real.pi / Real.cosh (Real.pi * |y|))
          = |y| * (Real.cosh (Real.pi * |y|) / Real.sinh (Real.pi * |y|)) := by
        field_simp
      rw [hL]
      calc |y| * (Real.cosh (Real.pi * |y|) / Real.sinh (Real.pi * |y|))
          ≤ |y| * (1 + 1 / (Real.pi * |y|)) :=
            mul_le_mul_of_nonneg_left hcoth2 (abs_nonneg _)
        _ = |y| + 1 / Real.pi := by
            field_simp
        _ ≤ |y| + 2 := by
            have h1 : 1 / Real.pi ≤ 1 := by
              rw [div_le_one Real.pi_pos]
              linarith [Real.pi_gt_three]
            linarith
    calc ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖
          / ‖Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖
        = Real.sqrt ((‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖
          / ‖Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (|y| + 2) := Real.sqrt_le_sqrt hsq

/-! ## 2. The boundary at `Re = 0` for `L(·, χ₃)`

From the functional equation at `Re s = 0`, the `Re = 1` value bound at
`1-s`, and the exact gamma ratio above (`exponent 1/2`). -/

/-- **`Re = 0` boundary:** there is `A0 > 0` with
`‖L(it, χ₃)‖ ≤ A0·(|t|+2)^{1/2}·(4+log(|t|+2))` for `|t| ≥ 2`. -/
theorem exists_norm_LFunction_chi3_zero_le_interp232 :
    ∃ A0 : ℝ, 0 < A0 ∧ ∀ t : ℝ, 2 ≤ |t| →
      ‖DirichletCharacter.LFunction chi3Dir226 ((t : ℂ) * Complex.I)‖
        ≤ A0 * ((|t| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|t| + 2))) := by
  obtain ⟨C1, hC1pos, hC1⟩ := exists_norm_LFunction_chi3_one_le_log
  refine ⟨Real.sqrt 3 * C1 * Real.pi ^ (-(1 / 2 : ℝ)), by positivity, fun t ht => ?_⟩
  have ht1 : 1 ≤ |t| := by linarith [ht]
  set s : ℂ := (t : ℂ) * Complex.I with hsdef
  have hre : s.re = 0 := by simp [hsdef]
  have him : s.im = t := by simp [hsdef]
  have hΓ1 : Complex.Gammaℝ (s + 1) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re, hre]; norm_num)
  have hΓ2 : Complex.Gammaℝ (2 - s) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.sub_re, hre]; norm_num)
  have hΓ2' : Complex.Gammaℝ ((1 - s) + 1) ≠ 0 := by
    rw [show (1 - s) + 1 = 2 - s by ring]; exact hΓ2
  have h1 := XiChi231_eq231 (s := s) hΓ1
  have h2 := XiChi231_eq231 (s := 1 - s) hΓ2'
  rw [XiChi231_one_sub231 s] at h2
  rw [show (1 - s) + 1 = 2 - s by ring] at h2
  have heq : (3 : ℂ) ^ (s / 2) * DirichletCharacter.LFunction chi3Dir226 s
        * Complex.Gammaℝ (s + 1)
      = (3 : ℂ) ^ ((1 - s) / 2) * DirichletCharacter.LFunction chi3Dir226 (1 - s)
        * Complex.Gammaℝ (2 - s) := h1.symm.trans h2
  have hnormeq : ‖(3 : ℂ) ^ (s / 2)‖
        * ‖DirichletCharacter.LFunction chi3Dir226 s‖ * ‖Complex.Gammaℝ (s + 1)‖
      = ‖(3 : ℂ) ^ ((1 - s) / 2)‖
        * ‖DirichletCharacter.LFunction chi3Dir226 (1 - s)‖
        * ‖Complex.Gammaℝ (2 - s)‖ := by
    have h := congrArg norm heq
    simpa [norm_mul] using h
  have h3norm1 : ‖(3 : ℂ) ^ (s / 2)‖ = 1 := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    have h0 : (s / 2).re = 0 := by rw [Complex.div_re]; simp [hre]
    rw [h0, Real.rpow_zero]
  have h3norm2 : ‖(3 : ℂ) ^ ((1 - s) / 2)‖ = Real.sqrt 3 := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    have h0 : ((1 - s) / 2).re = 1 / 2 := by rw [Complex.div_re]; simp [hre]
    rw [h0, Real.sqrt_eq_rpow]
  have hL1s : ‖DirichletCharacter.LFunction chi3Dir226 (1 - s)‖
      ≤ C1 * Real.log (|t| + 2) := by
    have harg : 1 - s = (1 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
      rw [hsdef]; push_cast; ring
    have h := hC1 (-t) (by rwa [abs_neg])
    rw [harg]
    simpa [abs_neg] using h
  -- The gamma-factor ratio at `Re s = 0`.
  have hnum : ‖Complex.Gammaℝ (2 - s)‖
      = Real.pi ^ (-1 : ℝ) * ‖Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)‖ := by
    rw [Complex.Gammaℝ_def, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have hre2 : (-(2 - s) / 2).re = -1 := by
      rw [show (-(2 - s) / 2) = -((2 - s) / 2) by ring, Complex.neg_re, Complex.div_re]
      simp [hre]
    have harg2 : (2 - s) / 2 = 1 - (t : ℂ) * Complex.I / 2 := by
      rw [hsdef]; push_cast; ring
    rw [hre2, harg2]
  have hden : ‖Complex.Gammaℝ (s + 1)‖
      = Real.pi ^ (-(1 / 2) : ℝ)
        * ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I / 2)‖ := by
    rw [Complex.Gammaℝ_def, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have hre1 : (-(s + 1) / 2).re = -(1 / 2) := by
      rw [show (-(s + 1) / 2) = -((s + 1) / 2) by ring, Complex.neg_re, Complex.div_re]
      simp [hre]
    have harg1 : (s + 1) / 2 = (1 / 2 : ℂ) + (t : ℂ) * Complex.I / 2 := by
      rw [hsdef]; push_cast; ring
    rw [hre1, harg1]
  have hΓYpos : 0 < ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I / 2)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp))
  have hΓratio : ‖Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)‖
        / ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I / 2)‖
      ≤ Real.sqrt (|t| + 2) := by
    have hconj : ‖Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)‖
        = ‖Complex.Gamma (1 + (t : ℂ) * Complex.I / 2)‖ := by
      rw [show 1 - (t : ℂ) * Complex.I / 2
          = (starRingEnd ℂ) (1 + (t : ℂ) * Complex.I / 2) by
        simp only [map_add, map_mul, map_div₀, map_one, map_ofNat,
          Complex.conj_ofReal, Complex.conj_I]
        ring]
      rw [Complex.Gamma_conj, Complex.norm_conj]
    rw [hconj]
    rw [show (1 : ℂ) + (t : ℂ) * Complex.I / 2
        = 1 + ((t / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [show (1 / 2 : ℂ) + (t : ℂ) * Complex.I / 2
        = (1 / 2 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    refine (norm_Gamma_one_add_I_div_half_add_I_le (t / 2)).trans ?_
    apply Real.sqrt_le_sqrt
    rw [abs_div]
    push_cast
    linarith [abs_nonneg t]
  have hratio : ‖Complex.Gammaℝ (2 - s)‖ / ‖Complex.Gammaℝ (s + 1)‖
      ≤ Real.pi ^ (-(1 / 2) : ℝ) * Real.sqrt (|t| + 2) := by
    rw [hnum, hden]
    have hπpos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hYne : ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I / 2)‖ ≠ 0 :=
      hΓYpos.ne'
    have hsplit : Real.pi ^ (-1 : ℝ) * ‖Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)‖
          / (Real.pi ^ (-(1 / 2) : ℝ)
            * ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I / 2)‖)
        = Real.pi ^ (-(1 / 2) : ℝ)
          * (‖Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)‖
            / ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I / 2)‖) := by
      rw [mul_div_mul_comm]
      rw [show Real.pi ^ (-1 : ℝ) / Real.pi ^ (-(1 / 2) : ℝ)
          = Real.pi ^ (-(1 / 2) : ℝ) by
        rw [← Real.rpow_sub Real.pi_pos]; norm_num]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hΓratio (Real.rpow_nonneg Real.pi_pos.le _)
  have hΓpos : 0 < ‖Complex.Gammaℝ (s + 1)‖ := norm_pos_iff.mpr hΓ1
  have hsol : ‖DirichletCharacter.LFunction chi3Dir226 s‖
      = Real.sqrt 3 * ‖DirichletCharacter.LFunction chi3Dir226 (1 - s)‖
        * ‖Complex.Gammaℝ (2 - s)‖ / ‖Complex.Gammaℝ (s + 1)‖ := by
    rw [h3norm1, h3norm2] at hnormeq
    rw [one_mul] at hnormeq
    rw [eq_div_iff hΓpos.ne']
    exact hnormeq
  have hlog4 : Real.log (|t| + 2) ≤ 4 + Real.log (|t| + 2) := by linarith
  calc ‖DirichletCharacter.LFunction chi3Dir226 ((t : ℂ) * Complex.I)‖
      = ‖DirichletCharacter.LFunction chi3Dir226 s‖ := by rw [hsdef]
    _ = Real.sqrt 3 * ‖DirichletCharacter.LFunction chi3Dir226 (1 - s)‖
        * ‖Complex.Gammaℝ (2 - s)‖ / ‖Complex.Gammaℝ (s + 1)‖ := hsol
    _ ≤ Real.sqrt 3 * (C1 * Real.log (|t| + 2))
        * (Real.pi ^ (-(1 / 2) : ℝ) * Real.sqrt (|t| + 2)) := by
        have hstep : ‖Complex.Gammaℝ (2 - s)‖ / ‖Complex.Gammaℝ (s + 1)‖
            ≤ Real.pi ^ (-(1 / 2) : ℝ) * Real.sqrt (|t| + 2) := hratio
        have hmain2 : ‖DirichletCharacter.LFunction chi3Dir226 (1 - s)‖
              * (‖Complex.Gammaℝ (2 - s)‖ / ‖Complex.Gammaℝ (s + 1)‖)
            ≤ (C1 * Real.log (|t| + 2))
              * (Real.pi ^ (-(1 / 2) : ℝ) * Real.sqrt (|t| + 2)) :=
          mul_le_mul hL1s hstep (div_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg hC1pos.le (Real.log_nonneg (by linarith [abs_nonneg t])))
        calc Real.sqrt 3 * ‖DirichletCharacter.LFunction chi3Dir226 (1 - s)‖
              * ‖Complex.Gammaℝ (2 - s)‖ / ‖Complex.Gammaℝ (s + 1)‖
            = Real.sqrt 3 * (‖DirichletCharacter.LFunction chi3Dir226 (1 - s)‖
              * (‖Complex.Gammaℝ (2 - s)‖ / ‖Complex.Gammaℝ (s + 1)‖)) := by ring
          _ ≤ Real.sqrt 3 * ((C1 * Real.log (|t| + 2))
              * (Real.pi ^ (-(1 / 2) : ℝ) * Real.sqrt (|t| + 2))) :=
              mul_le_mul_of_nonneg_left hmain2 (by positivity)
          _ = Real.sqrt 3 * (C1 * Real.log (|t| + 2))
              * (Real.pi ^ (-(1 / 2) : ℝ) * Real.sqrt (|t| + 2)) := by ring
    _ ≤ (Real.sqrt 3 * C1 * Real.pi ^ (-(1 / 2) : ℝ))
        * ((|t| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|t| + 2))) := by
        have hppos : (0 : ℝ) ≤ (|t| + 2) ^ ((1 : ℝ) / 2) :=
          Real.rpow_nonneg (by linarith [abs_nonneg t]) _
        have hmain : Real.log (|t| + 2) * (|t| + 2) ^ ((1 : ℝ) / 2)
            ≤ (|t| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|t| + 2)) := by
          rw [mul_comm (Real.log _)]
          exact mul_le_mul_of_nonneg_left hlog4 hppos
        have hcoef : (0 : ℝ) ≤ Real.sqrt 3 * C1 * Real.pi ^ (-(1 / 2) : ℝ) := by
          positivity
        calc Real.sqrt 3 * (C1 * Real.log (|t| + 2))
              * (Real.pi ^ (-(1 / 2) : ℝ) * Real.sqrt (|t| + 2))
            = (Real.sqrt 3 * C1 * Real.pi ^ (-(1 / 2) : ℝ))
              * (Real.log (|t| + 2) * Real.sqrt (|t| + 2)) := by ring
          _ = (Real.sqrt 3 * C1 * Real.pi ^ (-(1 / 2) : ℝ))
              * (Real.log (|t| + 2) * (|t| + 2) ^ ((1 : ℝ) / 2)) := by
              have hsqrtP : Real.sqrt (|t| + 2) = (|t| + 2) ^ ((1 : ℝ) / 2) :=
                Real.sqrt_eq_rpow _
              rw [hsqrtP]
          _ ≤ (Real.sqrt 3 * C1 * Real.pi ^ (-(1 / 2) : ℝ))
              * ((|t| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|t| + 2))) :=
              mul_le_mul_of_nonneg_left hmain hcoef

/-! ## 3. An a priori polynomial bound on the strip `[0,1]`

This is the `BddAbove` input of Hadamard three-lines: on `[1/2,1]` the strip
bound `norm_LFunction_chi3_le_strip232` applies directly; on `[0,1/2]` the
functional equation expresses `L(z)` through `L(1-z)` (strip bound) and the
gamma-factor ratio, which is polynomial by the crude Γ bounds of Phases
152/185. The Gaussian damping in §4 then makes the interpolated function
bounded on the closed strip. -/

/-- Compactness bound on the rectangle `0 ≤ Re z ≤ 1`, `|Im z| ≤ 4`. -/
theorem exists_norm_LFunction_chi3_le_of_mem_rectangle344 :
    ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → |z.im| ≤ 4 →
      ‖DirichletCharacter.LFunction chi3Dir226 z‖ ≤ M := by
  set R : Set ℂ := (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) + Complex.I * ((p.2 : ℝ) : ℂ))
    '' (Set.Icc 0 1 ×ˢ Set.Icc (-4) 4) with hRdef
  have hcont : Continuous (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)
      + Complex.I * ((p.2 : ℝ) : ℂ)) := by fun_prop
  have hK : IsCompact R := (isCompact_Icc.prod isCompact_Icc).image hcont
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    chi3Dir226_differentiable_LFunction.continuous.continuousOn
  refine ⟨M, fun z h1 h2 him => hM z ?_⟩
  have hz_eq : z = ((z.re : ℝ) : ℂ) + Complex.I * ((z.im : ℝ) : ℂ) := by
    have h := Complex.re_add_im z
    rw [mul_comm (((z.im : ℝ)) : ℂ) Complex.I] at h
    exact h.symm
  rw [hRdef]
  exact ⟨(z.re, z.im), ⟨⟨h1, h2⟩, ⟨(abs_le.mp him).1, (abs_le.mp him).2⟩⟩, hz_eq.symm⟩

/-- **A priori polynomial bound on `[0,1]` for `L(·, χ₃)`:** there is `A > 0`
with `‖L(z, χ₃)‖ ≤ A·(|Im z|+2)⁷·(4+log(|Im z|+2))` for `0 ≤ Re z ≤ 1`. -/
theorem exists_norm_LFunction_chi3_le_strip01_344 :
    ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      ‖DirichletCharacter.LFunction chi3Dir226 z‖
        ≤ A * ((|z.im| + 2) ^ 7 * (4 + Real.log (|z.im| + 2))) := by
  obtain ⟨M, hM⟩ := exists_norm_LFunction_chi3_le_of_mem_rectangle344
  obtain ⟨cv, hcvpos, hcv⟩ := exists_norm_Gamma_ge_rpow_exp
  set K : ℝ := 3 * Real.sqrt 3 * (4 * Real.exp 3) * Real.pi ^ ((3 : ℝ) / 4) / cv
    with hKdef
  set A : ℝ := max (max M 1) (max 3 K) with hAdef
  have hA1 : (1 : ℝ) ≤ A := le_trans (le_max_right M 1) (le_max_left _ _)
  have hA3 : (3 : ℝ) ≤ A := le_trans (le_max_left 3 K) (le_max_right _ _)
  have hAK : K ≤ A := le_trans (le_max_right 3 K) (le_max_right _ _)
  have hAM : M ≤ A := le_trans (le_max_left M 1) (le_max_left _ _)
  have hApos : (0 : ℝ) < A := lt_of_lt_of_le one_pos hA1
  refine ⟨A, hApos, fun z h1 h2 => ?_⟩
  set P : ℝ := |z.im| + 2 with hPdef
  have hP1 : (1 : ℝ) ≤ P := by rw [hPdef]; linarith [abs_nonneg z.im]
  have hP2 : (2 : ℝ) ≤ P := by rw [hPdef]; linarith [abs_nonneg z.im]
  have hPpos : (0 : ℝ) < P := by linarith
  have hLnn : (0 : ℝ) ≤ 4 + Real.log P := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ P by linarith)
    linarith
  have hfact : (1 : ℝ) ≤ P ^ 7 * (4 + Real.log P) := by
    have h1' : (1 : ℝ) ≤ P ^ 7 := one_le_pow₀ hP1
    have h4 : (1 : ℝ) ≤ 4 + Real.log P := by
      have := Real.log_nonneg hP1
      linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ P ^ 7 * (4 + Real.log P) :=
          mul_le_mul h1' h4 (by norm_num) (by positivity)
  by_cases ht4 : |z.im| ≤ 4
  · calc ‖DirichletCharacter.LFunction chi3Dir226 z‖ ≤ M := hM z h1 h2 ht4
      _ ≤ A := hAM
      _ = A * 1 := (mul_one A).symm
      _ ≤ A * (P ^ 7 * (4 + Real.log P)) := mul_le_mul_of_nonneg_left hfact hApos.le
  · push_neg at ht4
    by_cases hhalf : z.re ≤ 1 / 2
    ·
      have hΓ1 : Complex.Gammaℝ (z + 1) ≠ 0 :=
        Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith [h1])
      have hΓ2 : Complex.Gammaℝ (2 - z) ≠ 0 :=
        Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith [h2])
      have hΓ2' : Complex.Gammaℝ ((1 - z) + 1) ≠ 0 := by
        rw [show (1 - z) + 1 = 2 - z by ring]; exact hΓ2
      have hX1 := XiChi231_eq231 (s := z) hΓ1
      have hX2 := XiChi231_eq231 (s := 1 - z) hΓ2'
      rw [XiChi231_one_sub231 z] at hX2
      rw [show (1 - z) + 1 = 2 - z by ring] at hX2
      have heq : (3 : ℂ) ^ (z / 2) * DirichletCharacter.LFunction chi3Dir226 z
            * Complex.Gammaℝ (z + 1)
          = (3 : ℂ) ^ ((1 - z) / 2) * DirichletCharacter.LFunction chi3Dir226 (1 - z)
            * Complex.Gammaℝ (2 - z) := hX1.symm.trans hX2
      have hnormeq := congrArg norm heq
      simp only [norm_mul] at hnormeq
      have h3n1 : (1 : ℝ) ≤ ‖(3 : ℂ) ^ (z / 2)‖ := by
        rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
        refine Real.one_le_rpow (by norm_num) ?_
        rw [Complex.div_re]
        simp
        linarith [h1]
      have h3n2 : ‖(3 : ℂ) ^ ((1 - z) / 2)‖ ≤ Real.sqrt 3 := by
        rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Real.sqrt_eq_rpow]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [Complex.div_re]
        simp
        linarith [h1]
      have hL1z : ‖DirichletCharacter.LFunction chi3Dir226 (1 - z)‖ ≤ 3 * (|z.im| + 2) := by
        have h := norm_LFunction_chi3_le_strip232 (s := 1 - z)
          (by rw [Complex.sub_re]; simp; linarith [hhalf])
          (by rw [Complex.sub_re]; simp; linarith)
        rwa [show (1 - z).im = -z.im by simp, abs_neg] at h
      have hΓpos : 0 < ‖Complex.Gammaℝ (z + 1)‖ := norm_pos_iff.mpr hΓ1
      have hbound : ‖DirichletCharacter.LFunction chi3Dir226 z‖
          ≤ Real.sqrt 3 * ‖DirichletCharacter.LFunction chi3Dir226 (1 - z)‖
            * (‖Complex.Gammaℝ (2 - z)‖ / ‖Complex.Gammaℝ (z + 1)‖) := by
        have hstep : ‖DirichletCharacter.LFunction chi3Dir226 z‖
              * ‖Complex.Gammaℝ (z + 1)‖
            ≤ ‖(3 : ℂ) ^ ((1 - z) / 2)‖
              * ‖DirichletCharacter.LFunction chi3Dir226 (1 - z)‖
              * ‖Complex.Gammaℝ (2 - z)‖ := by
          calc ‖DirichletCharacter.LFunction chi3Dir226 z‖ * ‖Complex.Gammaℝ (z + 1)‖
              ≤ (‖(3 : ℂ) ^ (z / 2)‖
                  * ‖DirichletCharacter.LFunction chi3Dir226 z‖)
                * ‖Complex.Gammaℝ (z + 1)‖ := by
                have hmul := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h3n1
                    (norm_nonneg (DirichletCharacter.LFunction chi3Dir226 z)))
                  (norm_nonneg (Complex.Gammaℝ (z + 1)))
                simpa using hmul
            _ = ‖(3 : ℂ) ^ (z / 2)‖ * ‖DirichletCharacter.LFunction chi3Dir226 z‖
                * ‖Complex.Gammaℝ (z + 1)‖ := by ring
            _ = ‖(3 : ℂ) ^ ((1 - z) / 2)‖
                * ‖DirichletCharacter.LFunction chi3Dir226 (1 - z)‖
                * ‖Complex.Gammaℝ (2 - z)‖ := hnormeq
        have hdiv : ‖DirichletCharacter.LFunction chi3Dir226 z‖
            ≤ (‖(3 : ℂ) ^ ((1 - z) / 2)‖
                * ‖DirichletCharacter.LFunction chi3Dir226 (1 - z)‖
                * ‖Complex.Gammaℝ (2 - z)‖) / ‖Complex.Gammaℝ (z + 1)‖ := by
          rw [le_div_iff₀ hΓpos]
          exact hstep
        refine hdiv.trans ?_
        calc ‖(3 : ℂ) ^ ((1 - z) / 2)‖
              * ‖DirichletCharacter.LFunction chi3Dir226 (1 - z)‖
              * ‖Complex.Gammaℝ (2 - z)‖ / ‖Complex.Gammaℝ (z + 1)‖
            = ‖(3 : ℂ) ^ ((1 - z) / 2)‖
              * (‖DirichletCharacter.LFunction chi3Dir226 (1 - z)‖
                * (‖Complex.Gammaℝ (2 - z)‖ / ‖Complex.Gammaℝ (z + 1)‖)) := by ring
          _ ≤ Real.sqrt 3
              * (‖DirichletCharacter.LFunction chi3Dir226 (1 - z)‖
                * (‖Complex.Gammaℝ (2 - z)‖ / ‖Complex.Gammaℝ (z + 1)‖)) := by
              gcongr
          _ = Real.sqrt 3 * ‖DirichletCharacter.LFunction chi3Dir226 (1 - z)‖
              * (‖Complex.Gammaℝ (2 - z)‖ / ‖Complex.Gammaℝ (z + 1)‖) := by ring
      -- Gamma ratio on `0 ≤ Re z ≤ 1/2`.
      set y : ℝ := |z.im| / 2 with hydef
      have hy2 : (2 : ℝ) ≤ y := by rw [hydef]; linarith [ht4]
      have hy1 : (1 : ℝ) ≤ y := by linarith
      set P2 : ℝ := y + 2 with hP2def
      have hP2ge : (2 : ℝ) ≤ P2 := by rw [hP2def]; linarith
      have hP2pos : (0 : ℝ) < P2 := by linarith
      have hP2le : P2 ≤ |z.im| + 2 := by rw [hP2def, hydef]; linarith [abs_nonneg z.im]
      have hre2 : ((2 - z) / 2).re = 1 - z.re / 2 := by
        simp [Complex.sub_re]
        ring
      have him2 : ((2 - z) / 2).im = -z.im / 2 := by
        simp [Complex.sub_im]
      have hnumΓ : ‖Complex.Gamma ((2 - z) / 2)‖
          ≤ (4 * Real.exp 3) * P2 ^ 4 * Real.exp (-(Real.pi / 2) * y) := by
        have h := norm_Gamma_le_sharp_decay (s := (2 - z) / 2)
          (by rw [hre2]; linarith [h2])
          (by rw [hre2]; linarith [h1])
        rwa [him2, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num,
          show |z.im| / 2 = y from hydef.symm, ← hP2def] at h
      have hnum : ‖Complex.Gammaℝ (2 - z)‖
          ≤ (4 * Real.exp 3) * P2 ^ 4 * Real.exp (-(Real.pi / 2) * y) := by
        have hnorm : ‖Complex.Gammaℝ (2 - z)‖
            = ‖(Real.pi : ℂ) ^ (-(2 - z) / 2)‖ * ‖Complex.Gamma ((2 - z) / 2)‖ := by
          rw [Complex.Gammaℝ_def, norm_mul]
        rw [hnorm]
        refine (mul_le_mul_of_nonneg_left hnumΓ (norm_nonneg _)).trans ?_
        have hπ : ‖(Real.pi : ℂ) ^ (-(2 - z) / 2)‖ ≤ 1 := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
          refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) ?_
          rw [show (-(2 - z) / 2).re = -(2 - z.re) / 2 by simp]
          linarith [h1]
        calc ‖(Real.pi : ℂ) ^ (-(2 - z) / 2)‖
              * ((4 * Real.exp 3) * P2 ^ 4 * Real.exp (-(Real.pi / 2) * y))
            ≤ 1 * ((4 * Real.exp 3) * P2 ^ 4 * Real.exp (-(Real.pi / 2) * y)) :=
              mul_le_mul_of_nonneg_right hπ (by positivity)
          _ = (4 * Real.exp 3) * P2 ^ 4 * Real.exp (-(Real.pi / 2) * y) := one_mul _
      have hre1 : ((z + 1) / 2).re = (z.re + 1) / 2 := by
        simp [Complex.add_re]
      have him1 : ((z + 1) / 2).im = z.im / 2 := by
        simp [Complex.add_im]
      have hdenΓ : cv * P2 ^ ((z.re - 1) / 2) * Real.exp (-(Real.pi / 2) * y)
          ≤ ‖Complex.Gamma ((z + 1) / 2)‖ := by
        have h := hcv ((z + 1) / 2)
          (by rw [hre1]; linarith [h1])
          (by rw [hre1]; linarith [h2])
          (by rw [him1, abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith [ht4])
        have hexp : (z.re + 1) / 2 - 1 = (z.re - 1) / 2 := by ring
        rwa [him1, abs_div, show |(2 : ℝ)| = 2 by norm_num,
          show |z.im| / 2 = y from hydef.symm, ← hP2def, hre1, hexp] at h
      have hP2half : P2 ^ (-(1 / 2) : ℝ) ≤ P2 ^ ((z.re - 1) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ P2) (by linarith [h1])
      have hden : Real.pi ^ (-(3 / 4) : ℝ) * cv * P2 ^ (-(1 / 2) : ℝ)
            * Real.exp (-(Real.pi / 2) * y)
          ≤ ‖Complex.Gammaℝ (z + 1)‖ := by
        have hπle : Real.pi ^ (-(3 / 4) : ℝ) ≤ Real.pi ^ (-((z.re + 1) / 2)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) ?_
          linarith [hhalf]
        have hfull : Real.pi ^ (-((z.re + 1) / 2))
              * (cv * P2 ^ ((z.re - 1) / 2) * Real.exp (-(Real.pi / 2) * y))
            ≤ ‖Complex.Gammaℝ (z + 1)‖ := by
          have hnorm : ‖Complex.Gammaℝ (z + 1)‖
              = ‖(Real.pi : ℂ) ^ (-(z + 1) / 2)‖
                * ‖Complex.Gamma ((z + 1) / 2)‖ := by
            rw [Complex.Gammaℝ_def, norm_mul]
          rw [hnorm]
          have hre : ‖(Real.pi : ℂ) ^ (-(z + 1) / 2)‖
              = Real.pi ^ (-((z.re + 1) / 2)) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
            congr 1
            rw [show (-(z + 1) / 2) = -((z + 1) / 2) by ring, Complex.neg_re,
              show ((z + 1) / 2).re = (z.re + 1) / 2 by simp]
          rw [hre]
          exact mul_le_mul_of_nonneg_left hdenΓ (Real.rpow_nonneg Real.pi_pos.le _)
        have hcoef : Real.pi ^ (-(3 / 4) : ℝ) * cv * P2 ^ (-(1 / 2) : ℝ)
            ≤ Real.pi ^ (-((z.re + 1) / 2)) * (cv * P2 ^ ((z.re - 1) / 2)) := by
          calc Real.pi ^ (-(3 / 4) : ℝ) * cv * P2 ^ (-(1 / 2) : ℝ)
              = Real.pi ^ (-(3 / 4) : ℝ) * (cv * P2 ^ (-(1 / 2) : ℝ)) := by ring
            _ ≤ Real.pi ^ (-((z.re + 1) / 2))
                * (cv * P2 ^ ((z.re - 1) / 2)) := by
                refine mul_le_mul hπle ?_ (by positivity) (Real.rpow_nonneg Real.pi_pos.le _)
                exact mul_le_mul_of_nonneg_left hP2half hcvpos.le
        calc Real.pi ^ (-(3 / 4) : ℝ) * cv * P2 ^ (-(1 / 2) : ℝ)
              * Real.exp (-(Real.pi / 2) * y)
            = (Real.pi ^ (-(3 / 4) : ℝ) * cv * P2 ^ (-(1 / 2) : ℝ))
              * Real.exp (-(Real.pi / 2) * y) := by ring
          _ ≤ (Real.pi ^ (-((z.re + 1) / 2)) * (cv * P2 ^ ((z.re - 1) / 2)))
              * Real.exp (-(Real.pi / 2) * y) :=
              mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
          _ = Real.pi ^ (-((z.re + 1) / 2))
              * (cv * P2 ^ ((z.re - 1) / 2) * Real.exp (-(Real.pi / 2) * y)) := by ring
          _ ≤ ‖Complex.Gammaℝ (z + 1)‖ := hfull
      have hDpos : (0 : ℝ) < Real.pi ^ (-(3 / 4) : ℝ) * cv * P2 ^ (-(1 / 2) : ℝ)
          * Real.exp (-(Real.pi / 2) * y) := by positivity
      have hP2key : P2 ^ ((9 : ℝ) / 2) * P2 ^ (-(1 / 2) : ℝ) = P2 ^ 4 := by
        rw [← Real.rpow_add hP2pos]
        norm_num
      have hratio : ‖Complex.Gammaℝ (2 - z)‖ / ‖Complex.Gammaℝ (z + 1)‖
          ≤ (4 * Real.exp 3) * Real.pi ^ ((3 : ℝ) / 4) / cv
            * (|z.im| + 2) ^ ((9 : ℝ) / 2) := by
        have hmain : ‖Complex.Gammaℝ (2 - z)‖ / ‖Complex.Gammaℝ (z + 1)‖
            ≤ ((4 * Real.exp 3) * P2 ^ 4 * Real.exp (-(Real.pi / 2) * y))
              / (Real.pi ^ (-(3 / 4) : ℝ) * cv * P2 ^ (-(1 / 2) : ℝ)
                * Real.exp (-(Real.pi / 2) * y)) :=
          div_le_div₀ (by positivity) hnum hDpos hden
        have hstep : ((4 * Real.exp 3) * P2 ^ 4 * Real.exp (-(Real.pi / 2) * y))
              / (Real.pi ^ (-(3 / 4) : ℝ) * cv * P2 ^ (-(1 / 2) : ℝ)
                * Real.exp (-(Real.pi / 2) * y))
            ≤ (4 * Real.exp 3) * Real.pi ^ ((3 : ℝ) / 4) / cv * P2 ^ ((9 : ℝ) / 2) := by
          rw [div_le_iff₀ hDpos]
          have hA1eq : (4 * Real.exp 3) * P2 ^ 4 * Real.exp (-(Real.pi / 2) * y)
              = ((4 * Real.exp 3) * Real.pi ^ ((3 : ℝ) / 4) / cv * P2 ^ ((9 : ℝ) / 2))
                * (Real.pi ^ (-(3 / 4) : ℝ) * cv * P2 ^ (-(1 / 2) : ℝ)
                  * Real.exp (-(Real.pi / 2) * y)) := by
            rw [show P2 ^ 4 = P2 ^ ((9 : ℝ) / 2) * P2 ^ (-(1 / 2) : ℝ) from hP2key.symm]
            have hπne : Real.pi ≠ 0 := Real.pi_ne_zero
            have hcvne : cv ≠ 0 := hcvpos.ne'
            have hπinv : Real.pi ^ (-(3 / 4) : ℝ) = (Real.pi ^ ((3 : ℝ) / 4))⁻¹ := by
              rw [← Real.rpow_neg Real.pi_pos.le]
            rw [hπinv]
            field_simp
          rw [hA1eq]
        refine (hmain.trans hstep).trans ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow (by positivity) hP2le (by norm_num)
      -- Assemble.
      have hKbound : ‖DirichletCharacter.LFunction chi3Dir226 z‖
          ≤ K * (|z.im| + 2) ^ ((11 : ℝ) / 2) := by
        have h2' : (0 : ℝ) ≤ ‖Complex.Gammaℝ (2 - z)‖ / ‖Complex.Gammaℝ (z + 1)‖ :=
          div_nonneg (norm_nonneg _) (norm_nonneg _)
        have hstep1 : ‖DirichletCharacter.LFunction chi3Dir226 (1 - z)‖
              * (‖Complex.Gammaℝ (2 - z)‖ / ‖Complex.Gammaℝ (z + 1)‖)
            ≤ (3 * (|z.im| + 2))
              * ((4 * Real.exp 3) * Real.pi ^ ((3 : ℝ) / 4) / cv
                * (|z.im| + 2) ^ ((9 : ℝ) / 2)) :=
          mul_le_mul hL1z hratio h2' (by positivity)
        calc ‖DirichletCharacter.LFunction chi3Dir226 z‖
            ≤ Real.sqrt 3 * ‖DirichletCharacter.LFunction chi3Dir226 (1 - z)‖
              * (‖Complex.Gammaℝ (2 - z)‖ / ‖Complex.Gammaℝ (z + 1)‖) := hbound
          _ = Real.sqrt 3 * (‖DirichletCharacter.LFunction chi3Dir226 (1 - z)‖
                * (‖Complex.Gammaℝ (2 - z)‖ / ‖Complex.Gammaℝ (z + 1)‖)) := by ring
          _ ≤ Real.sqrt 3 * ((3 * (|z.im| + 2))
              * ((4 * Real.exp 3) * Real.pi ^ ((3 : ℝ) / 4) / cv
                * (|z.im| + 2) ^ ((9 : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left hstep1 (by positivity)
          _ = K * (|z.im| + 2) ^ ((11 : ℝ) / 2) := by
              rw [hKdef]
              have hP11 : (|z.im| + 2) ^ ((11 : ℝ) / 2)
                  = (|z.im| + 2) * (|z.im| + 2) ^ ((9 : ℝ) / 2) := by
                have hsplit : ((11 : ℝ) / 2) = (1 : ℝ) + (9 : ℝ) / 2 := by norm_num
                rw [hsplit, Real.rpow_add (by linarith : (0 : ℝ) < |z.im| + 2), Real.rpow_one]
              rw [hP11]
              ring
      refine hKbound.trans ?_
      have hpow : (|z.im| + 2) ^ ((11 : ℝ) / 2) ≤ (|z.im| + 2) ^ 7 := by
        have hx1 : (1 : ℝ) ≤ |z.im| + 2 := by linarith [abs_nonneg z.im]
        have h711 : ((11 : ℝ) / 2) ≤ (7 : ℝ) := by norm_num
        calc (|z.im| + 2) ^ ((11 : ℝ) / 2) ≤ (|z.im| + 2) ^ (7 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx1 h711
          _ = (|z.im| + 2) ^ 7 := by
              rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h4log : (1 : ℝ) ≤ 4 + Real.log P := by
        have := Real.log_nonneg hP1
        linarith
      calc K * (|z.im| + 2) ^ ((11 : ℝ) / 2)
          ≤ K * (|z.im| + 2) ^ 7 := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ K * ((|z.im| + 2) ^ 7 * (4 + Real.log P)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact le_mul_of_one_le_right (by positivity) (by linarith [h4log])
        _ = K * ((|z.im| + 2) ^ 7 * (4 + Real.log (|z.im| + 2))) := by rw [hPdef]
        _ ≤ A * ((|z.im| + 2) ^ 7 * (4 + Real.log (|z.im| + 2))) :=
            mul_le_mul_of_nonneg_right hAK (by positivity)
    ·
      -- Direct strip bound when 1/2 ≤ Re z.
      have hz12 : (1 : ℝ) / 2 ≤ z.re := le_of_not_ge hhalf
      have hLz := norm_LFunction_chi3_le_strip232 (s := z) hz12 (by linarith : z.re ≤ 2)
      calc ‖DirichletCharacter.LFunction chi3Dir226 z‖
          ≤ 3 * (|z.im| + 2) := hLz
        _ = 3 * P := by rw [hPdef]
        _ ≤ A * P := mul_le_mul_of_nonneg_right hA3 hPpos.le
        _ ≤ A * (P ^ 7 * (4 + Real.log P)) := by
            apply mul_le_mul_of_nonneg_left _ hApos.le
            calc P = P * 1 := (mul_one P).symm
              _ ≤ P ^ 7 * (4 + Real.log P) := by
                  apply mul_le_mul _ _ (by norm_num) (by positivity)
                  · calc P = P * 1 := (mul_one P).symm
                      _ ≤ P * P ^ 6 := by
                          exact mul_le_mul_of_nonneg_left (one_le_pow₀ hP1) (by linarith)
                      _ = P ^ 7 := by ring
                  · have := Real.log_nonneg hP1; linarith
        _ = A * ((|z.im| + 2) ^ 7 * (4 + Real.log (|z.im| + 2))) := by rw [hPdef]

/-! ## 4. Hadamard three-lines: the interpolated value bound

With the boundary exponents `1/2` at `Re = 0` and `0` at `Re = 1`, Mathlib's
Hadamard three-lines theorem applied to `g(z) = L(z, χ₃)·exp((z-z₀)²)` gives
exponent `(1-σ)/2` at `Re z = σ`, with a single logarithmic factor. Since
`L(·, χ₃)` is entire, no `|z-1|` division (unlike the `ζ` case) is needed. -/

/-- **Interpolated `L(·, χ₃)` bound on `[0,1]`:** there is `C > 0` with
`‖L(z, χ₃)‖ ≤ C·(|Im z|+2)^{(1-Re z)/2}·(4+log(|Im z|+2))` for
`0 ≤ Re z ≤ 1`, `2 ≤ |Im z|`. -/
theorem exists_norm_LFunction_chi3_le_rpow_interp232 :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → 2 ≤ |z.im| →
      ‖DirichletCharacter.LFunction chi3Dir226 z‖ ≤
        C * (|z.im| + 2) ^ ((1 - z.re) / 2) * (4 + Real.log (|z.im| + 2)) := by
  obtain ⟨A0, hA0pos, hA0⟩ := exists_norm_LFunction_chi3_zero_le_interp232
  obtain ⟨C1, hC1pos, hC1⟩ := exists_norm_LFunction_chi3_one_le_log
  obtain ⟨M, hM⟩ := exists_norm_LFunction_chi3_le_of_mem_rectangle344
  obtain ⟨A, hApos, hA⟩ := exists_norm_LFunction_chi3_le_strip01_344
  refine ⟨max (max A0 M * Real.exp 1 * 8) (max C1 M * Real.exp 1 * 2),
    by positivity, fun z0 hz01 hz02 _ht => ?_⟩
  set P0 : ℝ := |z0.im| + 2 with hP0def
  set L0 : ℝ := 4 + Real.log P0 with hL0def
  have hP0pos : (0 : ℝ) < P0 := by rw [hP0def]; linarith [abs_nonneg z0.im]
  have hP0nn : (0 : ℝ) ≤ P0 := hP0pos.le
  have hL0pos : (0 : ℝ) < L0 := by
    rw [hL0def]
    have h := Real.log_nonneg (show (1 : ℝ) ≤ P0 by rw [hP0def]; linarith [abs_nonneg z0.im])
    linarith
  have hL0nn : (0 : ℝ) ≤ L0 := hL0pos.le
  have hAbpos : (0 : ℝ) < max A0 M := lt_of_lt_of_le hA0pos (le_max_left _ _)
  have hBbpos : (0 : ℝ) < max C1 M := lt_of_lt_of_le hC1pos (le_max_left _ _)
  set g : ℂ → ℂ := fun z => DirichletCharacter.LFunction chi3Dir226 z
    * Complex.exp ((z - z0) ^ 2) with hgdef
  have hgnorm : ∀ z : ℂ, ‖g z‖ = ‖DirichletCharacter.LFunction chi3Dir226 z‖
      * Real.exp ((z.re - z0.re) ^ 2 - (z.im - z0.im) ^ 2) := by
    intro z
    show ‖DirichletCharacter.LFunction chi3Dir226 z * Complex.exp ((z - z0) ^ 2)‖ = _
    rw [norm_mul, norm_exp_sq_sub]
  have hgD : DiffContOnCl ℂ g (Complex.HadamardThreeLines.verticalStrip 0 1) := by
    apply Differentiable.diffContOnCl
    exact chi3Dir226_differentiable_LFunction.mul (Complex.differentiable_exp.comp
      ((differentiable_id.sub_const z0).pow 2))
  have hzmem : z0 ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := ⟨hz01, hz02⟩
  -- A priori bound `BddAbove` from the strip estimate (exponent `7`).
  set Bnd : ℝ := A * Real.exp 1 * 10321920 * (P0 ^ 7 * L0) with hBnddef
  have hB : BddAbove ((norm ∘ g) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨Bnd, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage,
      Set.mem_Icc] at hz
    have hσdiff : (z.re - z0.re) ^ 2 ≤ 1 := sq_sub_le_one hz.1 hz.2 hz01 hz02
    have hGz : ‖DirichletCharacter.LFunction chi3Dir226 z‖
        ≤ A * (((|z.im| + 2) ^ 7) * (4 + Real.log (|z.im| + 2))) := hA z hz.1 hz.2
    have hpoly := pow_add_two_mul_four_add_log_mul_exp_neg_sq_le (t := z.im) (t₀ := z0.im) 7
    have hpoly' : ((|z.im| + 2) ^ 7) * (4 + Real.log (|z.im| + 2))
        * Real.exp (-(z.im - z0.im) ^ 2) ≤ 10321920 * (P0 ^ 7 * L0) := by
      have h := hpoly
      norm_num [Nat.factorial] at h
      simpa [hP0def, hL0def] using h
    have hLnnz : (0 : ℝ) ≤ 4 + Real.log (|z.im| + 2) := by
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ |z.im| + 2 by linarith [abs_nonneg z.im])
      linarith
    show ‖g z‖ ≤ Bnd
    rw [hgnorm]
    calc ‖DirichletCharacter.LFunction chi3Dir226 z‖
          * Real.exp ((z.re - z0.re) ^ 2 - (z.im - z0.im) ^ 2)
        ≤ (A * (((|z.im| + 2) ^ 7) * (4 + Real.log (|z.im| + 2))))
          * Real.exp (1 - (z.im - z0.im) ^ 2) :=
          mul_le_mul hGz (Real.exp_le_exp.mpr (by linarith [hσdiff]))
            (Real.exp_pos _).le
            (mul_nonneg hApos.le (mul_nonneg (by positivity) hLnnz))
      _ = (A * Real.exp 1)
          * (((|z.im| + 2) ^ 7) * (4 + Real.log (|z.im| + 2))
            * Real.exp (-(z.im - z0.im) ^ 2)) := by
          rw [show (1 : ℝ) - (z.im - z0.im) ^ 2
              = 1 + (-(z.im - z0.im) ^ 2) by ring, Real.exp_add]
          ring
      _ ≤ (A * Real.exp 1) * (10321920 * (P0 ^ 7 * L0)) :=
          mul_le_mul_of_nonneg_left hpoly'
            (mul_nonneg hApos.le (Real.exp_pos _).le)
      _ = Bnd := by rw [hBnddef]; ring
  -- Boundary `Re = 0`, exponent `1/2` (kept exact through the Gaussian absorption).
  set aB : ℝ := (max A0 M * Real.exp 1 * 8) * (P0 ^ ((1 : ℝ) / 2) * L0) with haBdef
  have ha : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖g z‖ ≤ aB := by
    intro z hz
    have hzre : z.re = 0 := by simpa using hz
    have hz_eq : z = (z.im : ℂ) * Complex.I := by
      have h := Complex.re_add_im z
      rw [hzre] at h
      simpa using h.symm
    have hXnn : (0 : ℝ) ≤ (|z.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z.im| + 2)) :=
      mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg z.im]) _)
        (by have := Real.log_nonneg (show (1 : ℝ) ≤ |z.im| + 2 by linarith [abs_nonneg z.im])
            linarith)
    have hLz : ‖DirichletCharacter.LFunction chi3Dir226 z‖
        ≤ max A0 M * ((|z.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z.im| + 2))) := by
      have hLz_eq : ‖DirichletCharacter.LFunction chi3Dir226 z‖
          = ‖DirichletCharacter.LFunction chi3Dir226 ((z.im : ℂ) * Complex.I)‖ :=
        congrArg (fun w : ℂ => ‖DirichletCharacter.LFunction chi3Dir226 w‖) hz_eq
      by_cases h2 : 2 ≤ |z.im|
      · have h := hA0 z.im h2
        rw [hLz_eq]
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hXnn)
      · have hle : |z.im| ≤ 4 := by
          have : |z.im| < 2 := lt_of_not_ge h2
          linarith
        have hm := hM z (by rw [hzre]) (by rw [hzre]; norm_num) hle
        have hPL1 : (1 : ℝ)
            ≤ (|z.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z.im| + 2)) := by
          have hP1 : (1 : ℝ) ≤ |z.im| + 2 := by linarith [abs_nonneg z.im]
          have h1 : (1 : ℝ) ≤ (|z.im| + 2) ^ ((1 : ℝ) / 2) :=
            Real.one_le_rpow hP1 (by norm_num)
          have h2' : (1 : ℝ) ≤ 4 + Real.log (|z.im| + 2) := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ |z.im| + 2 by linarith [abs_nonneg z.im])
            linarith
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ _ := mul_le_mul h1 h2' (by norm_num) (by positivity)
        calc ‖DirichletCharacter.LFunction chi3Dir226 z‖ ≤ M := hm
          _ ≤ max A0 M := le_max_right _ _
          _ = max A0 M * 1 := (mul_one _).symm
          _ ≤ max A0 M
              * ((|z.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z.im| + 2))) :=
              mul_le_mul_of_nonneg_left hPL1 (by positivity)
    -- Gaussian absorption preserving the `1/2` exponent.
    have hpoly0 : (|z.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z.im| + 2))
        * Real.exp (-(z.im - z0.im) ^ 2) ≤ 8 * (P0 ^ ((1 : ℝ) / 2) * L0) := by
      set y : ℝ := z.im - z0.im with hydef
      have hP0nn' : (0 : ℝ) ≤ |z0.im| + 2 := by linarith [abs_nonneg z0.im]
      have h1y : (1 + |y|) ^ ((1 : ℝ) / 2) ≤ 1 + |y| := by
        calc (1 + |y|) ^ ((1 : ℝ) / 2) ≤ (1 + |y|) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (by norm_num)
          _ = 1 + |y| := Real.rpow_one _
      have hPpow : (|z.im| + 2) ^ ((1 : ℝ) / 2)
          ≤ (|z0.im| + 2) ^ ((1 : ℝ) / 2) * (1 + |y|) := by
        calc (|z.im| + 2) ^ ((1 : ℝ) / 2)
            ≤ ((|z0.im| + 2) * (1 + |y|)) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (by linarith [abs_nonneg z.im])
                (by rw [hydef]; exact abs_add_two_le_mul) (by norm_num)
          _ = (|z0.im| + 2) ^ ((1 : ℝ) / 2) * (1 + |y|) ^ ((1 : ℝ) / 2) :=
              Real.mul_rpow hP0nn' (by positivity)
          _ ≤ (|z0.im| + 2) ^ ((1 : ℝ) / 2) * (1 + |y|) :=
              mul_le_mul_of_nonneg_left h1y (Real.rpow_nonneg hP0nn' _)
      have hlog := four_add_log_le_mul (t := z.im) (t₀ := z0.im)
      rw [show |z.im - z0.im| = |y| by rw [hydef]] at hlog
      have hprod : (|z.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z.im| + 2))
          ≤ ((|z0.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z0.im| + 2)))
            * (1 + |y|) ^ 2 := by
        calc (|z.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z.im| + 2))
            ≤ (((|z0.im| + 2) ^ ((1 : ℝ) / 2)) * (1 + |y|))
              * ((4 + Real.log (|z0.im| + 2)) * (1 + |y|)) :=
              mul_le_mul hPpow hlog
                (by have := Real.log_nonneg
                      (show (1 : ℝ) ≤ |z.im| + 2 by linarith [abs_nonneg z.im]); linarith)
                (by positivity)
          _ = ((|z0.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z0.im| + 2)))
              * (1 + |y|) ^ 2 := by ring
      have hexpeq : Real.exp (-(z.im - z0.im) ^ 2) = Real.exp (-y ^ 2) := by rw [hydef]
      rw [hexpeq]
      calc (|z.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z.im| + 2)) * Real.exp (-y ^ 2)
          ≤ (((|z0.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z0.im| + 2)))
              * (1 + |y|) ^ 2) * Real.exp (-y ^ 2) :=
              mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
        _ = ((|z0.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z0.im| + 2)))
              * ((1 + |y|) ^ 2 * Real.exp (-y ^ 2)) := by ring
        _ ≤ ((|z0.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z0.im| + 2)))
              * (2 ^ 2 * ((Nat.factorial 2 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (one_add_abs_pow_mul_exp_neg_sq_le 2 y)
                (by positivity)
        _ = 8 * (P0 ^ ((1 : ℝ) / 2) * L0) := by
              rw [← hP0def, ← hL0def]
              have h8 : (2 : ℝ) ^ 2 * ((Nat.factorial 2 : ℕ) : ℝ) = 8 := by norm_num
              rw [h8]
              exact mul_comm _ _
    have hexp : Real.exp ((z.re - z0.re) ^ 2 - (z.im - z0.im) ^ 2)
        ≤ Real.exp 1 * Real.exp (-(z.im - z0.im) ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : (z.re - z0.re) ^ 2 ≤ 1 := by
        rw [hzre]; nlinarith [hz01, hz02]
      linarith
    rw [hgnorm]
    calc ‖DirichletCharacter.LFunction chi3Dir226 z‖
          * Real.exp ((z.re - z0.re) ^ 2 - (z.im - z0.im) ^ 2)
        ≤ (max A0 M * ((|z.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z.im| + 2))))
          * (Real.exp 1 * Real.exp (-(z.im - z0.im) ^ 2)) :=
          mul_le_mul hLz hexp (Real.exp_pos _).le (mul_nonneg hAbpos.le hXnn)
      _ = max A0 M * Real.exp 1
          * ((|z.im| + 2) ^ ((1 : ℝ) / 2) * (4 + Real.log (|z.im| + 2))
            * Real.exp (-(z.im - z0.im) ^ 2)) := by ring
      _ ≤ max A0 M * Real.exp 1 * (8 * (P0 ^ ((1 : ℝ) / 2) * L0)) :=
          mul_le_mul_of_nonneg_left hpoly0 (by positivity)
      _ = aB := by rw [haBdef]; ring
  -- Boundary `Re = 1`, exponent `0`.
  set bB : ℝ := (max C1 M * Real.exp 1 * 2) * L0 with hbBdef
  have hb : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖g z‖ ≤ bB := by
    intro z hz
    have hzre : z.re = 1 := by simpa using hz
    have hz_eq : z = (1 : ℂ) + (z.im : ℂ) * Complex.I := by
      have h := Complex.re_add_im z
      rw [hzre] at h
      simpa using h.symm
    have hLz : ‖DirichletCharacter.LFunction chi3Dir226 z‖
        ≤ max C1 M * (4 + Real.log (|z.im| + 2)) := by
      have hLz_eq : ‖DirichletCharacter.LFunction chi3Dir226 z‖
          = ‖DirichletCharacter.LFunction chi3Dir226 ((1 : ℂ) + (z.im : ℂ) * Complex.I)‖ :=
        congrArg (fun w : ℂ => ‖DirichletCharacter.LFunction chi3Dir226 w‖) hz_eq
      by_cases h1 : 1 ≤ |z.im|
      · have h := hC1 z.im h1
        rw [hLz_eq]
        have hlognn : (0 : ℝ) ≤ Real.log (|z.im| + 2) := Real.log_nonneg (by linarith [h1])
        exact h.trans (mul_le_mul (le_max_left _ _) (by linarith) hlognn (by positivity))
      · have hle : |z.im| ≤ 4 := by
          have : |z.im| < 1 := lt_of_not_ge h1
          linarith
        have hm := hM z (by rw [hzre]; norm_num) (by rw [hzre]) hle
        have hL1 : (1 : ℝ) ≤ 4 + Real.log (|z.im| + 2) := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ |z.im| + 2 by linarith [abs_nonneg z.im])
          linarith
        calc ‖DirichletCharacter.LFunction chi3Dir226 z‖ ≤ M := hm
          _ ≤ max C1 M := le_max_right _ _
          _ = max C1 M * 1 := (mul_one _).symm
          _ ≤ max C1 M * (4 + Real.log (|z.im| + 2)) :=
              mul_le_mul_of_nonneg_left hL1 (by positivity)
    have hpoly1 : (4 + Real.log (|z.im| + 2)) * Real.exp (-(z.im - z0.im) ^ 2) ≤ 2 * L0 := by
      have h := pow_add_two_mul_four_add_log_mul_exp_neg_sq_le (t := z.im) (t₀ := z0.im) 0
      have hL0eq : (4 + Real.log (|z0.im| + 2)) = L0 := by rw [hL0def, hP0def]
      simp only [pow_zero, one_mul, Nat.factorial, Nat.cast_one, mul_one, Nat.cast_ofNat,
        pow_one] at h
      rw [show (2 : ℝ) ^ (0 + 1) = 2 by norm_num] at h
      rwa [hL0eq] at h
    have hexp : Real.exp ((z.re - z0.re) ^ 2 - (z.im - z0.im) ^ 2)
        ≤ Real.exp 1 * Real.exp (-(z.im - z0.im) ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : (z.re - z0.re) ^ 2 ≤ 1 := by
        rw [hzre]; nlinarith [hz01, hz02]
      linarith
    rw [hgnorm]
    calc ‖DirichletCharacter.LFunction chi3Dir226 z‖
          * Real.exp ((z.re - z0.re) ^ 2 - (z.im - z0.im) ^ 2)
        ≤ (max C1 M * (4 + Real.log (|z.im| + 2)))
          * (Real.exp 1 * Real.exp (-(z.im - z0.im) ^ 2)) :=
          mul_le_mul hLz hexp (Real.exp_pos _).le (mul_nonneg hBbpos.le (by
            have := Real.log_nonneg
              (show (1 : ℝ) ≤ |z.im| + 2 by linarith [abs_nonneg z.im]); linarith))
      _ = max C1 M * Real.exp 1
          * ((4 + Real.log (|z.im| + 2)) * Real.exp (-(z.im - z0.im) ^ 2)) := by ring
      _ ≤ max C1 M * Real.exp 1 * (2 * L0) :=
          mul_le_mul_of_nonneg_left hpoly1 (by positivity)
      _ = bB := by rw [hbBdef]; ring
  have hHad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := g) (z := z0) (a := aB) (b := bB) (l := 0) (u := 1)
    (by norm_num) hzmem hgD hB ha hb
  have hg0 : g z0 = DirichletCharacter.LFunction chi3Dir226 z0 := by simp [hgdef]
  rw [hg0] at hHad
  have e1 : (1 : ℝ) - (z0.re - 0) / (1 - 0) = 1 - z0.re := by ring
  have e2 : (z0.re - 0) / (1 - 0) = z0.re := by ring
  rw [e1, e2] at hHad
  -- Combine the two boundary exponents into `(1-σ)/2`.
  set C0 : ℝ := max A0 M * Real.exp 1 * 8 with hC0def
  set C1' : ℝ := max C1 M * Real.exp 1 * 2 with hC1'def
  have hC0pos : (0 : ℝ) < C0 := by rw [hC0def]; positivity
  have hC1'pos : (0 : ℝ) < C1' := by rw [hC1'def]; positivity
  have hcoeff : C0 ^ (1 - z0.re) * C1' ^ z0.re ≤ max C0 C1' := by
    have hCpos : (0 : ℝ) < max C0 C1' := lt_of_lt_of_le hC0pos (le_max_left _ _)
    calc C0 ^ (1 - z0.re) * C1' ^ z0.re
        ≤ (max C0 C1') ^ (1 - z0.re) * (max C0 C1') ^ z0.re :=
          mul_le_mul
            (Real.rpow_le_rpow hC0pos.le (le_max_left _ _) (by linarith))
            (Real.rpow_le_rpow hC1'pos.le (le_max_right _ _) (by linarith))
            (Real.rpow_nonneg hC1'pos.le _)
            (Real.rpow_nonneg (le_trans hC0pos.le (le_max_left _ _)) _)
      _ = max C0 C1' := by
          rw [← Real.rpow_add hCpos, show (1 - z0.re) + z0.re = (1 : ℝ) by ring,
            Real.rpow_one]
  have haBp : aB ^ (1 - z0.re) = C0 ^ (1 - z0.re)
      * (P0 ^ ((1 : ℝ) / 2)) ^ (1 - z0.re) * L0 ^ (1 - z0.re) := by
    rw [haBdef, hC0def]
    rw [Real.mul_rpow (by positivity) (mul_nonneg (Real.rpow_nonneg hP0nn _) hL0nn),
      Real.mul_rpow (Real.rpow_nonneg hP0nn _) hL0nn]
    ring
  have hbBp : bB ^ z0.re = C1' ^ z0.re * L0 ^ z0.re := by
    rw [hbBdef, hC1'def, Real.mul_rpow (by positivity) hL0nn]
  have hPcomb : (P0 ^ ((1 : ℝ) / 2)) ^ (1 - z0.re) = P0 ^ ((1 - z0.re) / 2) := by
    rw [← Real.rpow_mul hP0nn]; push_cast; ring_nf
  have hLcomb : L0 ^ (1 - z0.re) * L0 ^ z0.re = L0 := by
    rw [← Real.rpow_add hL0pos, show (1 - z0.re) + z0.re = (1 : ℝ) by ring, Real.rpow_one]
  have hmain : aB ^ (1 - z0.re) * bB ^ z0.re
      ≤ max C0 C1' * P0 ^ ((1 - z0.re) / 2) * L0 := by
    rw [haBp, hbBp, hPcomb]
    have hreassoc : C0 ^ (1 - z0.re) * P0 ^ ((1 - z0.re) / 2) * L0 ^ (1 - z0.re)
          * (C1' ^ z0.re * L0 ^ z0.re)
        = C0 ^ (1 - z0.re) * C1' ^ z0.re
          * (P0 ^ ((1 - z0.re) / 2) * (L0 ^ (1 - z0.re) * L0 ^ z0.re)) := by ring
    rw [hreassoc, hLcomb]
    calc (C0 ^ (1 - z0.re) * C1' ^ z0.re) * (P0 ^ ((1 - z0.re) / 2) * L0)
        ≤ max C0 C1' * (P0 ^ ((1 - z0.re) / 2) * L0) :=
          mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (Real.rpow_nonneg hP0nn _) hL0nn)
      _ = max C0 C1' * P0 ^ ((1 - z0.re) / 2) * L0 := by ring
  exact hHad.trans hmain

end

end ProofGen.Erdos479