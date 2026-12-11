module

public import ProofGen.Erdos479.Phase162SmallIm
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Erdős Problem 479: Phase 163 — truncated Perron attempt for `μ`

**Exact statement under attack** (`PerronHyp157`, Phase157:536–542):
`∀ (N : ℕ) (T : ℝ), 3 ≤ N → 2 ≤ T →
‖(mertensReal N : ℂ) - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
∫ y in (-T)..T, perronIntegrand157 (N : ℝ)
  (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
  ≤ Cp * (N : ℝ) * (1 + Real.log (N : ℝ)) / T`,
where `perronIntegrand157 x s = (x : ℂ) ^ s * s⁻¹ * invZeta s`.

**Truth check (edge case `n = N`, `T → ∞`).** The Dirichlet-series
expansion of the integral is `∑' n, μ(n) · K_T(N/n)` with
`K_T(y) = (2π)⁻¹ ∫_{-T}^{T} y^{c+it}/(c+it) dt`. For `y = 1`
(i.e. `n = N`, which occurs since `N` is a natural number),
`K_T(1) = arctan(T/c)/π → 1/2`, not `1`. Hence as `T → ∞` at fixed
`N` with `μ(N) ≠ 0` (e.g. `N = 3`) the integral tends to
`M(N) − μ(N)/2`, while the stated error `Cp·N·(1+log N)/T → 0`.
**`PerronHyp157 Cp` is therefore false for every `Cp`** (proved in
this file, `not_perronHyp157`). The correct truncated-Perron
statement has main term `M(N) − μ(N)/2` (proved here as
`perron_corrected163`); with that correction the Phase 162 rate
machinery still closes (the extra `1/2` is absorbed for large `N`
at the balance height). No unconditional claim for the false
hypothesis is made.

**Mathlib inventory (re-verified this phase).**
* No Perron formula / explicit formula (Phase 157 finding stands).
* Dirichlet series for `1/ζ`: Mathlib
  `LSeries_one_mul_Lseries_moebius`, `ArithmeticFunction.LSeriesSummable_moebius_iff`
  (`NumberTheory/LSeries/Dirichlet.lean:69,322`), packaged in
  Phase 149 as `LSeries_muC`.
* Rectangle Cauchy–Goursat: `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`
  (used for the `y < 1`, resp. entire `(y^s−1)/s`, rectangles).
* No Dirichlet-integral `∫ sin x/x` evaluation; the `1/s` rectangle
  boundary value `2πi` is proved directly below by explicit
  arctan/log antiderivatives on the four edges.
* Integration by parts / FTC: `intervalIntegral.integral_eq_sub_of_hasDerivAt`.
* Integral–tsum interchange: `MeasureTheory.integral_tsum_of_summable_integral_norm`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology

/-- For positive real `y`, the complex power is an exponential. -/
theorem ofReal_cpow_exp163 {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ((y : ℂ)) ^ s = Complex.exp (s * (Real.log y : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    Complex.ofReal_log hy.le, mul_comm]

/-- Norm of a positive-real complex power. -/
theorem norm_ofReal_cpow163 {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ‖((y : ℂ)) ^ s‖ = y ^ s.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hy s

/-- The truncated-Perron kernel `K_T(y)` at height `c`:
`(2π)⁻¹ ∫_{-T}^{T} y^{c+it}/(c+it) dt`. -/
noncomputable def kernel163 (y c T : ℝ) : ℂ :=
  (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
    ∫ t in (-T)..T, ((y : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
      (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹

/-- Split form of `(c+it)⁻¹` into real and imaginary parts. -/
theorem inv_add_mul_I_eq163 {c t : ℝ} (hc : c ≠ 0) :
    (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹
      = ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ)
        - Complex.I * ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < c ^ 2 + t ^ 2 := by
    have h1 : (0 : ℝ) < c ^ 2 := sq_pos_of_ne_zero hc
    have h2 : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
    linarith
  have hne : ((c ^ 2 + t ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  symm
  apply eq_inv_of_mul_eq_one_left
  push_cast
  have hne2 : ((c : ℂ)) ^ 2 + ((t : ℂ)) ^ 2 ≠ 0 := by
    have h := hne
    push_cast at h
    exact h
  field_simp [hne2]
  apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> ring

/-- Real derivative of `arctan (t/c)`. -/
theorem hasDerivAt_arctan_div163 {c t : ℝ} (hc : c ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.arctan (u / c)) (c / (c ^ 2 + t ^ 2)) t := by
  have h := (Real.hasDerivAt_arctan (t / c)).comp t ((hasDerivAt_id t).div_const c)
  have h2 : HasDerivAt (fun u : ℝ => Real.arctan (u / c))
      ((1 / (1 + (t / c) ^ 2)) * (1 / c)) t := by
    simpa [Function.comp_def] using h
  convert h2 using 1
  field_simp [hc]

/-- Real derivative of `(1/2) log (c²+t²)`. -/
theorem hasDerivAt_half_log_sq_add163 {c t : ℝ} (hc : c ≠ 0) :
    HasDerivAt (fun u : ℝ => (1 / 2) * Real.log (c ^ 2 + u ^ 2))
      (t / (c ^ 2 + t ^ 2)) t := by
  have hpos : (0 : ℝ) < c ^ 2 + t ^ 2 := by
    have h1 : (0 : ℝ) < c ^ 2 := sq_pos_of_ne_zero hc
    have h2 : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
    linarith
  have hinner : HasDerivAt (fun u : ℝ => c ^ 2 + u ^ 2) (2 * t) t := by
    have h := (hasDerivAt_pow 2 t).const_add (c ^ 2)
    convert h using 1 <;> simp
  have hlog := hinner.log hpos.ne'
  have h := hlog.const_mul (1 / 2 : ℝ)
  convert h using 1
  field_simp [hpos.ne']

/-- Antiderivative on the vertical line `Re = c` for `1/(c+it)`. -/
theorem hasDerivAt_antiderivVertical163 {c t : ℝ} (hc : c ≠ 0) :
    HasDerivAt (fun u : ℝ => ((Real.arctan (u / c) : ℝ) : ℂ)
        - Complex.I * (((1 / 2) * Real.log (c ^ 2 + u ^ 2) : ℝ) : ℂ))
      (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹ t := by
  have h := (hasDerivAt_arctan_div163 (c := c) (t := t) hc).ofReal_comp.sub
    ((hasDerivAt_half_log_sq_add163 (c := c) (t := t) hc).ofReal_comp.const_mul
      Complex.I)
  rw [inv_add_mul_I_eq163 hc] at *
  exact h

/-- `∫_{-T}^{T} dt/(c+it) = 2 arctan(T/c)` (real). -/
theorem integral_inv_add_mul_I163 {c T : ℝ} (hc : 0 < c) :
    (∫ t in (-T)..T, (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      = ((2 * Real.arctan (T / c) : ℝ) : ℂ) := by
  have hden : ∀ t : ℝ, c ^ 2 + t ^ 2 ≠ 0 := by
    intro t
    have h1 : (0 : ℝ) < c ^ 2 := sq_pos_of_ne_zero hc.ne'
    have h2 : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
    positivity
  have hcont : Continuous (fun t : ℝ => ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ)
      - Complex.I * ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ)) := by
    apply Continuous.sub
    · exact Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) hden)
    · apply Continuous.const_mul
      exact Complex.continuous_ofReal.comp
        (continuous_id.div (by fun_prop) hden)
  have hint : IntervalIntegrable
      (fun t : ℝ => ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ)
        - Complex.I * ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ)) MeasureTheory.volume (-T) T :=
    hcont.intervalIntegrable _ _
  have heq : (∫ t in (-T)..T, (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      = ∫ t in (-T)..T, (((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ)
        - Complex.I * ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [inv_add_mul_I_eq163 hc.ne']
  have hderiv : ∀ t ∈ Set.uIcc (-T) T,
      HasDerivAt (fun u : ℝ => ((Real.arctan (u / c) : ℝ) : ℂ)
        - Complex.I * (((1 / 2) * Real.log (c ^ 2 + u ^ 2) : ℝ) : ℂ))
        (((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ)
          - Complex.I * ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ)) t := by
    intro t _
    rw [← inv_add_mul_I_eq163 (t := t) hc.ne']
    exact hasDerivAt_antiderivVertical163 hc.ne'
  have hFTC2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hlogeq : Real.log (c ^ 2 + T ^ 2) = Real.log (c ^ 2 + (-T) ^ 2) := by
    rw [neg_sq]
  have harctan : Real.arctan (-T / c) = -Real.arctan (T / c) := by
    rw [neg_div, Real.arctan_neg]
  rw [heq, hFTC2, harctan, hlogeq]
  push_cast
  ring

/-- The kernel at `y = 1`: `K_T(1) = arctan(T/c)/π`. -/
theorem kernel163_one {c T : ℝ} (hc : 0 < c) :
    kernel163 1 c T = ((Real.arctan (T / c) / Real.pi : ℝ) : ℂ) := by
  rw [kernel163]
  have heq : (∫ t in (-T)..T, ((1 : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
        (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      = ∫ t in (-T)..T, (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹ := by
    apply intervalIntegral.integral_congr
    intro t _
    simp
  have h1 : (((1 : ℝ) : ℂ)) = 1 := by simp
  rw [h1, heq, integral_inv_add_mul_I163 hc]
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  push_cast
  field_simp

/-- `|K_T(1) − 1/2| ≤ c/(πT)`: the jump term differs from `1/2` by
`arctan(c/T)/π ≤ (c/T)/π`. -/
theorem norm_kernel163_one_sub_half {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ‖kernel163 1 c T - (1 / 2 : ℂ)‖ ≤ c / (Real.pi * T) := by
  rw [kernel163_one hc]
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hTc : (0 : ℝ) < T / c := div_pos hT hc
  have harctan : Real.arctan (T / c) = Real.pi / 2 - Real.arctan (c / T) := by
    have h := Real.arctan_inv_of_pos hTc
    rw [inv_div] at h
    linarith [h]
  have heq : ((Real.arctan (T / c) / Real.pi : ℝ) : ℂ) - (1 / 2 : ℂ)
      = -(((Real.arctan (c / T) / Real.pi : ℝ)) : ℂ) := by
    rw [harctan]
    push_cast
    field_simp
    ring
  rw [heq, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have hnonneg : (0 : ℝ) ≤ Real.arctan (c / T) / Real.pi := by
    apply div_nonneg _ hπ.le
    exact Real.arctan_nonneg.mpr (div_nonneg hc.le hT.le)
  rw [abs_of_nonneg hnonneg]
  have hle : Real.arctan (c / T) ≤ c / T :=
    Real.arctan_le_self (div_nonneg hc.le hT.le)
  calc Real.arctan (c / T) / Real.pi ≤ (c / T) / Real.pi :=
        div_le_div_of_nonneg_right hle hπ.le
    _ = c / (Real.pi * T) := by rw [div_div, mul_comm]

/-- `K_T(1) ≤ 1/2` (in fact `< 1/2`, using `arctan < π/2`). -/
theorem kernel163_one_le_half {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ‖kernel163 1 c T‖ ≤ 1 / 2 := by
  rw [kernel163_one hc, Complex.norm_real, Real.norm_eq_abs]
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hnonneg : (0 : ℝ) ≤ Real.arctan (T / c) / Real.pi :=
    div_nonneg (Real.arctan_nonneg.mpr (div_nonneg hT.le hc.le)) hπ.le
  rw [abs_of_nonneg hnonneg]
  have hlt : Real.arctan (T / c) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  rw [div_le_iff₀ hπ]
  linarith [hlt]

/-- Norm of a kernel integrand at a point `s`. -/
theorem norm_kernel_integrand163 {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ‖((y : ℂ)) ^ s * s⁻¹‖ = y ^ s.re / ‖s‖ := by
  simp only [norm_mul, norm_inv, norm_ofReal_cpow163 hy, div_eq_mul_inv]

/-- Continuity of the kernel integrand along a path avoiding `0`. -/
theorem continuous_kernel_integrand_path163 {y : ℝ} (hy : 0 < y) {p : ℝ → ℂ}
    (hp : Continuous p) (hp0 : ∀ u, p u ≠ 0) :
    Continuous (fun u => ((y : ℂ)) ^ (p u) * (p u)⁻¹) := by
  have heq : (fun u => ((y : ℂ)) ^ (p u) * (p u)⁻¹)
      = (fun u => Complex.exp (p u * (Real.log y : ℂ)) * (p u)⁻¹) := by
    funext u
    rw [ofReal_cpow_exp163 hy]
  rw [heq]
  exact (Complex.continuous_exp.comp (hp.mul continuous_const)).mul
    (hp.inv₀ hp0)

/-- `∫_a^b y^σ dσ = (y^b − y^a)/log y` for `y > 0`, `log y ≠ 0`. -/
theorem integral_rpow_exp163 {y a b : ℝ} (hy : 0 < y) (hL : Real.log y ≠ 0) :
    (∫ σ in a..b, y ^ σ) = (y ^ b - y ^ a) / Real.log y := by
  have hderiv : ∀ σ ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ => Real.exp (u * Real.log y) / Real.log y) (y ^ σ) σ := by
    intro σ _
    have h1 : HasDerivAt (fun u : ℝ => u * Real.log y) (Real.log y) σ := by
      simpa using (hasDerivAt_id σ).mul_const (Real.log y)
    have h2 := ((Real.hasDerivAt_exp (σ * Real.log y)).comp σ h1).div_const
      (Real.log y)
    have h2' : HasDerivAt (fun u : ℝ => Real.exp (u * Real.log y) / Real.log y)
        ((Real.exp (σ * Real.log y) * Real.log y) / Real.log y) σ := by
      simpa [Function.comp_def] using h2
    convert h2' using 1
    rw [Real.rpow_def_of_pos hy, mul_comm (Real.log y) σ]
    field_simp [hL]
  have hint : IntervalIntegrable (fun σ : ℝ => y ^ σ) MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable
    have heq : (fun σ : ℝ => y ^ σ)
        = (fun σ : ℝ => Real.exp (Real.log y * σ)) := by
      funext σ
      rw [Real.rpow_def_of_pos hy]
    rw [heq]
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hFTC, Real.rpow_def_of_pos hy b, Real.rpow_def_of_pos hy a,
    mul_comm (Real.log y) b, mul_comm (Real.log y) a]
  rw [sub_div]

/-- Integral of `y^σ` over `[a,b]`, `y < 1`, is at most `y^a/|log y|`. -/
theorem integral_rpow_le_of_lt_one163 {y a b : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hab : a ≤ b) :
    (∫ σ in a..b, y ^ σ) ≤ y ^ a / |Real.log y| := by
  have hL : Real.log y < 0 := Real.log_neg hy0 hy1
  rw [integral_rpow_exp163 hy0 hL.ne, abs_of_neg hL]
  have hba : y ^ b ≤ y ^ a :=
    Real.rpow_le_rpow_of_exponent_ge hy0 hy1.le hab
  have heq : (y ^ b - y ^ a) / Real.log y = (y ^ a - y ^ b) / (-Real.log y) := by
    rw [div_neg, ← neg_div, neg_sub]
  rw [heq]
  exact div_le_div_of_nonneg_right
    (sub_le_self _ (Real.rpow_nonneg hy0.le _))
    (by linarith [hL] : (0 : ℝ) ≤ -Real.log y)

/-- Integral of `y^σ` over `[a,b]`, `y > 1`, is at most `y^b/log y`. -/
theorem integral_rpow_le_of_one_lt163 {y a b : ℝ} (hy0 : 0 < y) (hy1 : 1 < y)
    (_hab : a ≤ b) :
    (∫ σ in a..b, y ^ σ) ≤ y ^ b / Real.log y := by
  have hL : (0 : ℝ) < Real.log y := Real.log_pos hy1
  rw [integral_rpow_exp163 hy0 hL.ne']
  have hle : y ^ b - y ^ a ≤ y ^ b :=
    sub_le_self _ (Real.rpow_nonneg hy0.le _)
  exact div_le_div_of_nonneg_right hle hL.le

/-- Horizontal segment bound: `‖∫_a^b y^{σ+it₀}/(σ+it₀) dσ‖ ≤ (∫_a^b y^σ)/|t₀|`. -/
theorem norm_integral_horizontal163 {y a b t0 : ℝ} (hy : 0 < y) (ht0 : t0 ≠ 0)
    (hab : a ≤ b) :
    ‖∫ σ in a..b, ((y : ℂ)) ^ ((σ : ℂ) + (t0 : ℂ) * Complex.I) *
        (((σ : ℂ) + (t0 : ℂ) * Complex.I))⁻¹‖
      ≤ (∫ σ in a..b, y ^ σ) / |t0| := by
  have hs0 : ∀ σ : ℝ, ((σ : ℂ) + (t0 : ℂ) * Complex.I) ≠ 0 := by
    intro σ hσ
    have him := congrArg Complex.im hσ
    simp at him
    exact ht0 him
  have hcont : Continuous (fun σ : ℝ => ((y : ℂ)) ^ ((σ : ℂ) + (t0 : ℂ) * Complex.I) *
      (((σ : ℂ) + (t0 : ℂ) * Complex.I))⁻¹) :=
    continuous_kernel_integrand_path163 hy (by fun_prop) hs0
  have hint : IntervalIntegrable (fun σ : ℝ => ((y : ℂ)) ^ ((σ : ℂ) + (t0 : ℂ) * Complex.I) *
      (((σ : ℂ) + (t0 : ℂ) * Complex.I))⁻¹) MeasureTheory.volume a b :=
    hcont.intervalIntegrable _ _
  have hint_norm : IntervalIntegrable
      (fun σ : ℝ => ‖((y : ℂ)) ^ ((σ : ℂ) + (t0 : ℂ) * Complex.I) *
        (((σ : ℂ) + (t0 : ℂ) * Complex.I))⁻¹‖) MeasureTheory.volume a b :=
    (hcont.norm).intervalIntegrable _ _
  have hint_rpow : IntervalIntegrable (fun σ : ℝ => y ^ σ / |t0|)
      MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable
    have heq : (fun σ : ℝ => y ^ σ / |t0|)
        = (fun σ : ℝ => Real.exp (Real.log y * σ) / |t0|) := by
      funext σ
      rw [Real.rpow_def_of_pos hy]
    rw [heq]
    fun_prop
  calc ‖∫ σ in a..b, ((y : ℂ)) ^ ((σ : ℂ) + (t0 : ℂ) * Complex.I) *
          (((σ : ℂ) + (t0 : ℂ) * Complex.I))⁻¹‖
      ≤ ∫ σ in a..b, ‖((y : ℂ)) ^ ((σ : ℂ) + (t0 : ℂ) * Complex.I) *
          (((σ : ℂ) + (t0 : ℂ) * Complex.I))⁻¹‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ σ in a..b, y ^ σ / |t0| := by
        apply intervalIntegral.integral_mono_on hab hint_norm hint_rpow
        intro σ _
        rw [norm_kernel_integrand163 hy]
        have hre : (((σ : ℂ) + (t0 : ℂ) * Complex.I)).re = σ := by simp
        have himnorm : |t0| ≤ ‖((σ : ℂ) + (t0 : ℂ) * Complex.I)‖ := by
          have h := Complex.abs_im_le_norm (((σ : ℂ) + (t0 : ℂ) * Complex.I))
          simpa using h
        rw [hre]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le _)
          (abs_pos.mpr ht0) himnorm
    _ = (∫ σ in a..b, y ^ σ) / |t0| := intervalIntegral.integral_div _ _

/-- Vertical segment bound at `Re = A`. -/
theorem norm_integral_vertical163 {y A T : ℝ} (hy : 0 < y) (hA : 0 < A)
    (hT : 0 ≤ T) :
    ‖∫ t in (-T)..T, ((y : ℂ)) ^ ((A : ℂ) + (t : ℂ) * Complex.I) *
        (((A : ℂ) + (t : ℂ) * Complex.I))⁻¹‖
      ≤ (2 * T) * (y ^ A / A) := by
  have hpt : ∀ t ∈ Set.uIoc (-T) T,
      ‖((y : ℂ)) ^ ((A : ℂ) + (t : ℂ) * Complex.I) *
        (((A : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤ y ^ A / A := by
    intro t _
    rw [norm_kernel_integrand163 hy]
    have hre : (((A : ℂ) + (t : ℂ) * Complex.I)).re = A := by simp
    have hnorm : A ≤ ‖((A : ℂ) + (t : ℂ) * Complex.I)‖ := by
      have h := Complex.abs_re_le_norm (((A : ℂ) + (t : ℂ) * Complex.I))
      rwa [hre, abs_of_pos hA] at h
    rw [hre]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le _) hA hnorm
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  refine h.trans_eq ?_
  rw [show T - -T = 2 * T by ring, abs_of_nonneg (by linarith)]
  ring

/-- `u·e^{−u} ≤ 1` for `u ≥ 0`. -/
theorem mul_exp_neg_le_one163 {u : ℝ} (_hu : 0 ≤ u) : u * Real.exp (-u) ≤ 1 := by
  have h1 : u ≤ Real.exp u := by
    have h := Real.add_one_le_exp u
    linarith [h]
  calc u * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- Right vertical edge bound for `0 < y < 1` at `Re = T+c`. -/
theorem norm_integral_vertical_right163 {y c T : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    ‖∫ t in (-T)..T, ((y : ℂ)) ^ (((T + c : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        ((((T + c : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹‖
      ≤ 2 * (y ^ c / (T * |Real.log y|)) := by
  have hLneg : Real.log y < 0 := Real.log_neg hy0 hy1
  have hLpos : (0 : ℝ) < T * |Real.log y| :=
    mul_pos hT (abs_pos.mpr hLneg.ne)
  have hA : (0 : ℝ) < T + c := by linarith [hT, hc]
  have hvert := norm_integral_vertical163 hy0 hA hT.le (A := T + c) (T := T)
  refine hvert.trans ?_
  have hyT : y ^ T = Real.exp (-(T * |Real.log y|)) := by
    rw [Real.rpow_def_of_pos hy0]
    congr 1
    rw [abs_of_neg hLneg]
    ring
  have hu : (T * |Real.log y|) * y ^ T ≤ 1 := by
    rw [hyT]
    exact mul_exp_neg_le_one163 (mul_nonneg hT.le (abs_nonneg _))
  have hycnn : (0 : ℝ) ≤ y ^ c := Real.rpow_nonneg hy0.le _
  have hmul := mul_le_mul_of_nonneg_left hu
    (show (0 : ℝ) ≤ 2 * y ^ c * T by positivity)
  have hle2 : 2 * y ^ c * T ≤ 2 * y ^ c * (T + c) :=
    mul_le_mul_of_nonneg_left (by linarith [hc.le]) (by positivity)
  rw [Real.rpow_add hy0 T c, ← mul_div_assoc,
    ← mul_div_assoc (2 : ℝ) (y ^ c) (T * |Real.log y|),
    div_le_div_iff₀ hA hLpos]
  nlinarith [hmul, hle2]

/-- **Kernel bound for `y < 1`:** closing the contour to the right
over the rectangle `[c, T+c] × [−T, T]` (the pole at `0` is outside)
gives `‖K_T(y)‖ ≤ y^c/(T·|log y|)`. -/
theorem norm_kernel163_of_lt_one {y c T : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    ‖kernel163 y c T‖ ≤ y ^ c / (T * |Real.log y|) := by
  set z : ℂ := (c : ℂ) + ((-T : ℝ) : ℂ) * Complex.I with hzdef
  set w : ℂ := ((T + c : ℝ) : ℂ) + (T : ℂ) * Complex.I with hwdef
  have hzre : z.re = c := by simp [hzdef]
  have hwre : w.re = T + c := by simp [hwdef]
  have hzim : z.im = -T := by simp [hzdef]
  have hwim : w.im = T := by simp [hwdef]
  have hdiff : DifferentiableOn ℂ (fun s : ℂ => ((y : ℂ)) ^ s * s⁻¹)
      (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    intro s hs
    have hs' : c ≤ s.re ∧ s.re ≤ T + c ∧ |s.im| ≤ T := by
      have hmem := Complex.mem_reProdIm.mp hs
      rw [hzre, hwre, Set.uIcc_of_le (by linarith [hT.le, hc.le] : c ≤ T + c),
        hzim, hwim, Set.uIcc_of_le (by linarith [hT.le] : -T ≤ T)] at hmem
      obtain ⟨hre, him⟩ := hmem
      exact ⟨hre.1, hre.2, abs_le.mpr ⟨him.1, him.2⟩⟩
    have hs0 : s ≠ 0 := by
      intro h
      rw [h] at hs'
      simp at hs'
      linarith [hs'.1, hc]
    exact ((differentiableAt_id.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne'))).mul
      (differentiableAt_id.inv hs0)).differentiableWithinAt
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (fun s : ℂ => ((y : ℂ)) ^ s * s⁻¹) z w hdiff
  simp only [hzre, hwre, hzim, hwim, smul_eq_mul] at hrect
  -- Bounds for the three non-left edges.
  have hunitnn : (0 : ℝ) ≤ y ^ c / (T * |Real.log y|) := by positivity
  have hbott : ‖∫ σ in c..(T + c), ((y : ℂ)) ^ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) *
        (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))⁻¹‖
      ≤ y ^ c / (T * |Real.log y|) := by
    have h1 := norm_integral_horizontal163 hy0 (neg_ne_zero.mpr hT.ne')
      (show c ≤ T + c by linarith [hT.le, hc.le]) (t0 := -T) (a := c) (b := T + c)
    refine h1.trans ?_
    rw [abs_neg, abs_of_pos hT]
    calc (∫ σ in c..(T + c), y ^ σ) / T
        ≤ (y ^ c / |Real.log y|) / T :=
          div_le_div_of_nonneg_right
            (integral_rpow_le_of_lt_one163 hy0 hy1 (by linarith [hT.le, hc.le])) hT.le
      _ = y ^ c / (T * |Real.log y|) := by rw [div_div, mul_comm]
  have htop : ‖∫ σ in c..(T + c), ((y : ℂ)) ^ ((σ : ℂ) + (T : ℂ) * Complex.I) *
        (((σ : ℂ) + (T : ℂ) * Complex.I))⁻¹‖
      ≤ y ^ c / (T * |Real.log y|) := by
    have h1 := norm_integral_horizontal163 hy0 hT.ne'
      (show c ≤ T + c by linarith [hT.le, hc.le]) (t0 := T) (a := c) (b := T + c)
    refine h1.trans ?_
    rw [abs_of_pos hT]
    calc (∫ σ in c..(T + c), y ^ σ) / T
        ≤ (y ^ c / |Real.log y|) / T :=
          div_le_div_of_nonneg_right
            (integral_rpow_le_of_lt_one163 hy0 hy1 (by linarith [hT.le, hc.le])) hT.le
      _ = y ^ c / (T * |Real.log y|) := by rw [div_div, mul_comm]
  have hright := norm_integral_vertical_right163 hy0 hy1 hc hT
  -- The left edge is the kernel integral.
  have hleft_eq : Complex.I * (∫ t in (-T)..T,
        ((y : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
          (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      = (∫ σ in c..(T + c), ((y : ℂ)) ^ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) *
          (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))⁻¹)
        - (∫ σ in c..(T + c), ((y : ℂ)) ^ ((σ : ℂ) + (T : ℂ) * Complex.I) *
          (((σ : ℂ) + (T : ℂ) * Complex.I))⁻¹)
        + Complex.I * (∫ t in (-T)..T,
          ((y : ℂ)) ^ (((T + c : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ((((T + c : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
    linear_combination -hrect
  have hleftnorm : ‖∫ t in (-T)..T,
        ((y : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
          (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹‖
      ≤ (y ^ c / (T * |Real.log y|)) + (y ^ c / (T * |Real.log y|))
        + 2 * (y ^ c / (T * |Real.log y|)) := by
    have htri : ‖Complex.I * (∫ t in (-T)..T,
          ((y : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
            (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)‖
        ≤ ‖∫ σ in c..(T + c), ((y : ℂ)) ^ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) *
            (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))⁻¹‖
          + ‖∫ σ in c..(T + c), ((y : ℂ)) ^ ((σ : ℂ) + (T : ℂ) * Complex.I) *
            (((σ : ℂ) + (T : ℂ) * Complex.I))⁻¹‖
          + ‖∫ t in (-T)..T,
            ((y : ℂ)) ^ (((T + c : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              ((((T + c : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ := by
      rw [hleft_eq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      exact add_le_add (norm_sub_le _ _) le_rfl
    rw [norm_mul, Complex.norm_I, one_mul] at htri
    refine htri.trans ?_
    exact add_le_add (add_le_add hbott htop) hright
  rw [kernel163]
  have hknorm : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ)‖ = (2 * Real.pi)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  rw [norm_mul, hknorm]
  calc (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T,
          ((y : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
            (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹‖
      ≤ (2 * Real.pi)⁻¹ * ((y ^ c / (T * |Real.log y|)) + (y ^ c / (T * |Real.log y|))
          + 2 * (y ^ c / (T * |Real.log y|))) :=
        mul_le_mul_of_nonneg_left hleftnorm (by positivity)
    _ = (4 / (2 * Real.pi)) * (y ^ c / (T * |Real.log y|)) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ 1 * (y ^ c / (T * |Real.log y|)) := by
        apply mul_le_mul_of_nonneg_right _ hunitnn
        rw [div_le_one (by positivity : (0 : ℝ) < 2 * Real.pi)]
        linarith [Real.pi_gt_three]
    _ = y ^ c / (T * |Real.log y|) := one_mul _

/-- Generic split form of `(a+bi)⁻¹`. -/
theorem inv_add_mul_I_general163 {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    (((a : ℂ) + (b : ℂ) * Complex.I))⁻¹
      = ((a / (a ^ 2 + b ^ 2) : ℝ) : ℂ)
        - Complex.I * ((b / (a ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have hne : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  symm
  apply eq_inv_of_mul_eq_one_left
  push_cast
  have hne2 : ((a : ℂ)) ^ 2 + ((b : ℂ)) ^ 2 ≠ 0 := by
    have hh := hne
    push_cast at hh
    exact hh
  field_simp [hne2]
  apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> ring

/-- Real derivative of `(1/2) log (u²+t₀²)`. -/
theorem hasDerivAt_half_log_add_sq163 {t0 u : ℝ} (ht0 : t0 ≠ 0) :
    HasDerivAt (fun v : ℝ => (1 / 2) * Real.log (v ^ 2 + t0 ^ 2))
      (u / (u ^ 2 + t0 ^ 2)) u := by
  have hpos : (0 : ℝ) < u ^ 2 + t0 ^ 2 := by
    have h1 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
    have h2 : (0 : ℝ) < t0 ^ 2 := sq_pos_of_ne_zero ht0
    linarith
  have hinner : HasDerivAt (fun v : ℝ => v ^ 2 + t0 ^ 2) (2 * u) u := by
    have hh := (hasDerivAt_pow 2 u).add_const (t0 ^ 2)
    convert hh using 1 <;> simp
  have hlog := hinner.log hpos.ne'
  have hh := hlog.const_mul (1 / 2 : ℝ)
  convert hh using 1
  field_simp [hpos.ne']

/-- Horizontal antiderivative integral of `1/(σ+iT)` (any signed `T ≠ 0`). -/
theorem integral_inv_horizontal163 {a b T : ℝ} (hT : T ≠ 0) :
    (∫ σ in a..b, (((σ : ℂ) + (T : ℂ) * Complex.I))⁻¹)
      = (((1 / 2) * Real.log (b ^ 2 + T ^ 2) : ℝ) : ℂ)
          - Complex.I * ((Real.arctan (b / T) : ℝ) : ℂ)
        - ((((1 / 2) * Real.log (a ^ 2 + T ^ 2) : ℝ) : ℂ)
          - Complex.I * ((Real.arctan (a / T) : ℝ) : ℂ)) := by
  have hden : ∀ σ : ℝ, σ ^ 2 + T ^ 2 ≠ 0 := by
    intro σ
    have h1 : (0 : ℝ) ≤ σ ^ 2 := sq_nonneg σ
    have h2 : (0 : ℝ) < T ^ 2 := sq_pos_of_ne_zero hT
    positivity
  have hderiv : ∀ σ ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ => (((1 / 2) * Real.log (u ^ 2 + T ^ 2) : ℝ) : ℂ)
          - Complex.I * ((Real.arctan (u / T) : ℝ) : ℂ))
        (((σ / (σ ^ 2 + T ^ 2) : ℝ) : ℂ)
          - Complex.I * ((T / (σ ^ 2 + T ^ 2) : ℝ) : ℂ)) σ := by
    intro σ _
    have hlogc := (hasDerivAt_half_log_add_sq163 (t0 := T) (u := σ) hT).ofReal_comp
    have harct : HasDerivAt (fun u : ℝ => Real.arctan (u / T))
        (T / (σ ^ 2 + T ^ 2)) σ := by
      have hh := hasDerivAt_arctan_div163 (c := T) (t := σ) hT
      rwa [add_comm (T ^ 2) (σ ^ 2)] at hh
    exact hlogc.sub (harct.ofReal_comp.const_mul Complex.I)
  have hint : IntervalIntegrable (fun σ : ℝ =>
        (((σ / (σ ^ 2 + T ^ 2) : ℝ) : ℂ)
          - Complex.I * ((T / (σ ^ 2 + T ^ 2) : ℝ) : ℂ)))
      MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable
    apply Continuous.sub
    · exact Complex.continuous_ofReal.comp
        (continuous_id.div (by fun_prop) hden)
    · apply Continuous.const_mul
      exact Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) hden)
  have heq : (∫ σ in a..b, (((σ : ℂ) + (T : ℂ) * Complex.I))⁻¹)
      = ∫ σ in a..b, ((((σ / (σ ^ 2 + T ^ 2) : ℝ) : ℂ)
          - Complex.I * ((T / (σ ^ 2 + T ^ 2) : ℝ) : ℂ))) := by
    apply intervalIntegral.integral_congr
    intro σ _
    dsimp only
    rw [inv_add_mul_I_general163 (hden σ)]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [heq, hFTC]

/-- Vertical antiderivative integral of `1/(a+it)` for any `a ≠ 0`. -/
theorem integral_inv_vertical_general163 {a T : ℝ} (ha : a ≠ 0) :
    (∫ t in (-T)..T, (((a : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      = ((2 * Real.arctan (T / a) : ℝ) : ℂ) := by
  have hden : ∀ t : ℝ, a ^ 2 + t ^ 2 ≠ 0 := by
    intro t
    have h1 : (0 : ℝ) < a ^ 2 := sq_pos_of_ne_zero ha
    have h2 : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
    positivity
  have hderiv : ∀ t ∈ Set.uIcc (-T) T,
      HasDerivAt (fun u : ℝ => ((Real.arctan (u / a) : ℝ) : ℂ)
          - Complex.I * (((1 / 2) * Real.log (a ^ 2 + u ^ 2) : ℝ) : ℂ))
        (((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ)
          - Complex.I * ((t / (a ^ 2 + t ^ 2) : ℝ) : ℂ)) t := by
    intro t _
    have harct := (hasDerivAt_arctan_div163 (c := a) (t := t) ha).ofReal_comp
    have hlogc := (hasDerivAt_half_log_sq_add163 (c := a) (t := t) ha).ofReal_comp
    exact harct.sub (hlogc.const_mul Complex.I)
  have hint : IntervalIntegrable (fun t : ℝ =>
        (((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ)
          - Complex.I * ((t / (a ^ 2 + t ^ 2) : ℝ) : ℂ)))
      MeasureTheory.volume (-T) T := by
    apply Continuous.intervalIntegrable
    apply Continuous.sub
    · exact Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) hden)
    · apply Continuous.const_mul
      exact Complex.continuous_ofReal.comp
        (continuous_id.div (by fun_prop) hden)
  have heq : (∫ t in (-T)..T, (((a : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      = ∫ t in (-T)..T, ((((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ)
          - Complex.I * ((t / (a ^ 2 + t ^ 2) : ℝ) : ℂ))) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    exact inv_add_mul_I_eq163 ha
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hlogeq : Real.log (a ^ 2 + T ^ 2) = Real.log (a ^ 2 + (-T) ^ 2) := by
    rw [neg_sq]
  have harctan : Real.arctan (-T / a) = -Real.arctan (T / a) := by
    rw [neg_div, Real.arctan_neg]
  rw [heq, hFTC, harctan, hlogeq]
  push_cast
  ring

/-- **Rectangle boundary integral of `1/s`:** over
`[−c,c] × [−T,T]` it equals `2πi`, by explicit arctan/log
antiderivatives on the four edges. -/
theorem boundary_inv_rect163 {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    (∫ σ in (-c)..c, (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))⁻¹)
      - (∫ σ in (-c)..c, (((σ : ℂ) + (T : ℂ) * Complex.I))⁻¹)
      + Complex.I * (∫ t in (-T)..T, (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      - Complex.I * (∫ t in (-T)..T, ((((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
  have hbot : (∫ σ in (-c)..c, (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))⁻¹)
      = Complex.I * ((2 * Real.arctan (c / T) : ℝ) : ℂ) := by
    have h := integral_inv_horizontal163 (a := -c) (b := c) (T := -T)
      (neg_ne_zero.mpr hT.ne')
    have hlogeq : (-c) ^ 2 + (-T) ^ 2 = c ^ 2 + T ^ 2 := by ring
    have harc1 : Real.arctan (c / -T) = -Real.arctan (c / T) := by
      rw [div_neg, Real.arctan_neg]
    have harc2 : Real.arctan ((-c) / -T) = Real.arctan (c / T) := by
      rw [neg_div_neg_eq]
    rw [h]
    have hlogeq2 : c ^ 2 + (-T) ^ 2 = c ^ 2 + T ^ 2 := by ring
    simp only [hlogeq, hlogeq2, harc1, harc2]
    push_cast
    ring
  have htop : (∫ σ in (-c)..c, (((σ : ℂ) + (T : ℂ) * Complex.I))⁻¹)
      = -Complex.I * ((2 * Real.arctan (c / T) : ℝ) : ℂ) := by
    have h := integral_inv_horizontal163 (a := -c) (b := c) (T := T) hT.ne'
    have hlogeq : (-c) ^ 2 + T ^ 2 = c ^ 2 + T ^ 2 := by ring
    have harc2 : Real.arctan ((-c) / T) = -Real.arctan (c / T) := by
      rw [neg_div, Real.arctan_neg]
    rw [h]
    simp only [hlogeq, harc2]
    push_cast
    ring
  have hright : (∫ t in (-T)..T, (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      = ((2 * Real.arctan (T / c) : ℝ) : ℂ) :=
    integral_inv_vertical_general163 hc.ne'
  have hleft : (∫ t in (-T)..T, ((((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      = -((2 * Real.arctan (T / c) : ℝ) : ℂ) := by
    have h := integral_inv_vertical_general163 (a := -c) (T := T)
      (neg_ne_zero.mpr hc.ne')
    have harc : Real.arctan (T / -c) = -Real.arctan (T / c) := by
      rw [div_neg, Real.arctan_neg]
    rw [h, harc]
    push_cast
    ring
  have harctan_sum : Real.arctan (c / T) + Real.arctan (T / c) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (show (0 : ℝ) < c / T by positivity)
    rw [inv_div] at h
    linarith [h]
  rw [hbot, htop, hright, hleft]
  push_cast
  have hcast : ((Real.arctan (c / T) : ℝ) : ℂ) + ((Real.arctan (T / c) : ℝ) : ℂ)
      = ((Real.pi : ℝ) : ℂ) / 2 := by
    have hh := congrArg (fun r : ℝ => (r : ℂ)) harctan_sum
    push_cast at hh
    exact hh
  linear_combination 4 * Complex.I * hcast

/-- `dslope` of `y^s` at `0` away from `0` is `(y^s−1)/s`. -/
theorem dslope_cpow163 {y : ℝ} {s : ℂ} (hs : s ≠ 0) :
    dslope (fun u : ℂ => ((y : ℂ)) ^ u) 0 s = (((y : ℂ)) ^ s - 1) / s := by
  simp [dslope_of_ne _ hs, slope_def_field]

/-- `s ↦ (y^s−1)/s` (extended by `log y` at `0`) is entire. -/
theorem differentiable_dslope_cpow163 {y : ℝ} (hy : 0 < y) :
    Differentiable ℂ (dslope (fun u : ℂ => ((y : ℂ)) ^ u) 0) := by
  have hf : Differentiable ℂ (fun u : ℂ => ((y : ℂ)) ^ u) :=
    fun u => differentiableAt_id.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
  have h := (Complex.differentiableOn_dslope (s := Set.univ) (c := (0 : ℂ))
    univ_mem).mpr hf.differentiableOn
  intro u
  exact h.differentiableAt univ_mem

/-- On a path avoiding `0`, the kernel integrand splits as
`(y^s−1)/s + 1/s`. -/
theorem integral_kernel_eq_add163 {y : ℝ} (hy : 0 < y) {p : ℝ → ℂ} {a b : ℝ}
    (hp : Continuous p) (hp0 : ∀ u, p u ≠ 0) :
    (∫ u in a..b, ((y : ℂ)) ^ (p u) * (p u)⁻¹)
      = (∫ u in a..b, dslope (fun s : ℂ => ((y : ℂ)) ^ s) 0 (p u))
        + (∫ u in a..b, (p u)⁻¹) := by
  have hgcont : Continuous
      (fun u => dslope (fun s : ℂ => ((y : ℂ)) ^ s) 0 (p u)) :=
    (differentiable_dslope_cpow163 hy).continuous.comp hp
  have hintg : IntervalIntegrable
      (fun u => dslope (fun s : ℂ => ((y : ℂ)) ^ s) 0 (p u))
      MeasureTheory.volume a b := hgcont.intervalIntegrable _ _
  have hinti : IntervalIntegrable (fun u => (p u)⁻¹) MeasureTheory.volume a b :=
    (hp.inv₀ hp0).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add hintg hinti]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [dslope_cpow163 (hp0 u), div_eq_mul_inv]
  ring

/-- **Rectangle boundary for `y^s/s` over `[−c,c]×[−T,T]`:** equals
`2πi` (pole at `0` inside), via the entire `(y^s−1)/s` rectangle
plus the direct `1/s` boundary computation. -/
theorem boundary_kernel_rect163 {y c T : ℝ} (hy : 0 < y) (hc : 0 < c)
    (hT : 0 < T) :
    (∫ σ in (-c)..c, ((y : ℂ)) ^ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) *
        (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))⁻¹)
      - (∫ σ in (-c)..c, ((y : ℂ)) ^ ((σ : ℂ) + (T : ℂ) * Complex.I) *
        (((σ : ℂ) + (T : ℂ) * Complex.I))⁻¹)
      + Complex.I * (∫ t in (-T)..T, ((y : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
        (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      - Complex.I * (∫ t in (-T)..T,
        ((y : ℂ)) ^ (((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
  set z : ℂ := ((-c : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I with hzdef
  set w : ℂ := (c : ℂ) + (T : ℂ) * Complex.I with hwdef
  have hzre : z.re = -c := by simp [hzdef]
  have hwre : w.re = c := by simp [hwdef]
  have hzim : z.im = -T := by simp [hzdef]
  have hwim : w.im = T := by simp [hwdef]
  have hgrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (dslope (fun s : ℂ => ((y : ℂ)) ^ s) 0) z w
    ((differentiable_dslope_cpow163 hy).differentiableOn)
  simp only [hzre, hwre, hzim, hwim, smul_eq_mul] at hgrect
  have hbot_eq := integral_kernel_eq_add163 hy
    (p := fun σ : ℝ => ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) (a := -c) (b := c)
    (by fun_prop) (by
      intro σ hσ
      have him := congrArg Complex.im hσ
      simp at him
      exact hT.ne' him)
  have htop_eq := integral_kernel_eq_add163 hy
    (p := fun σ : ℝ => ((σ : ℂ) + (T : ℂ) * Complex.I)) (a := -c) (b := c)
    (by fun_prop) (by
      intro σ hσ
      have him := congrArg Complex.im hσ
      simp at him
      exact hT.ne' him)
  have hright_eq := integral_kernel_eq_add163 hy
    (p := fun t : ℝ => ((c : ℂ) + (t : ℂ) * Complex.I)) (a := -T) (b := T)
    (by fun_prop) (by
      intro t ht
      have hre := congrArg Complex.re ht
      simp at hre
      exact hc.ne' hre)
  have hleft_eq := integral_kernel_eq_add163 hy
    (p := fun t : ℝ => (((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I)) (a := -T) (b := T)
    (by fun_prop) (by
      intro t ht
      have hre := congrArg Complex.re ht
      simp at hre
      exact hc.ne' hre)
  have hBinv := boundary_inv_rect163 hc hT
  linear_combination hgrect + hBinv + hbot_eq - htop_eq
    + Complex.I * hright_eq - Complex.I * hleft_eq

/-- Left vertical edge at `−c` is minus the kernel integral for `1/y`. -/
theorem integral_kernel_left_eq_neg163 {y c T : ℝ} (hy : 0 < y) :
    (∫ t in (-T)..T, ((y : ℂ)) ^ (((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        ((((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      = -(∫ t in (-T)..T, (((y⁻¹ : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
        (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
  have hinvpos : (0 : ℝ) < y⁻¹ := inv_pos.mpr hy
  have heqfun : ∀ t : ℝ,
      ((y : ℂ)) ^ (((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) *
          ((((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I))⁻¹
        = -((((y⁻¹ : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
          (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
    intro t
    have hpath : (((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)
        = -(((c : ℂ) + (t : ℂ) * Complex.I)) := by
      push_cast
      ring
    have hpow : ((y : ℂ)) ^ (((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)
        = (((y⁻¹ : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) := by
      rw [ofReal_cpow_exp163 hy, ofReal_cpow_exp163 hinvpos, hpath,
        Real.log_inv]
      congr 1
      push_cast
      ring
    rw [hpow, hpath, inv_neg]
    ring
  have hcomp := intervalIntegral.integral_comp_neg
    (f := fun t : ℝ => ((y : ℂ)) ^ (((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      ((((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹) (a := -T) (b := T)
  calc (∫ t in (-T)..T, ((y : ℂ)) ^ (((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((((-c : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      = ∫ t in (-T)..T, ((y : ℂ)) ^ (((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) *
          ((((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I))⁻¹ := by
        simpa using hcomp.symm
    _ = ∫ t in (-T)..T, -((((y⁻¹ : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
          (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
        apply intervalIntegral.integral_congr
        intro t _
        dsimp only
        exact heqfun t
    _ = -(∫ t in (-T)..T, (((y⁻¹ : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
          (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) :=
        intervalIntegral.integral_neg

/-- **Kernel bound for `y > 1`:** `‖K_T(y) − 1‖ ≤ 2·y^c/(T·log y)`,
from `K_T(y) + K_T(1/y) ≈ 1` (rectangle with pole) and the `y < 1`
bound for `1/y`. -/
theorem norm_kernel163_sub_one_of_gt {y c T : ℝ} (hy1 : 1 < y) (hc : 0 < c)
    (hT : 0 < T) :
    ‖kernel163 y c T - 1‖ ≤ 2 * (y ^ c / (T * Real.log y)) := by
  have hy0 : (0 : ℝ) < y := zero_lt_one.trans hy1
  have hlogpos : (0 : ℝ) < Real.log y := Real.log_pos hy1
  have hBf := boundary_kernel_rect163 hy0 hc hT
  rw [integral_kernel_left_eq_neg163 hy0] at hBf
  have hRy_eq : (∫ t in (-T)..T, ((y : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
          (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)
        - ((2 * Real.pi : ℝ) : ℂ)
      = Complex.I * ((∫ σ in (-c)..c,
            ((y : ℂ)) ^ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) *
              (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))⁻¹)
          - (∫ σ in (-c)..c, ((y : ℂ)) ^ ((σ : ℂ) + (T : ℂ) * Complex.I) *
              (((σ : ℂ) + (T : ℂ) * Complex.I))⁻¹))
        - (∫ t in (-T)..T, (((y⁻¹ : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
          (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
    have h1 : Complex.I * (∫ t in (-T)..T,
            ((y : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
              (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)
          + Complex.I * (∫ t in (-T)..T,
            (((y⁻¹ : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
              (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)
        = ((2 * Real.pi : ℝ) : ℂ) * Complex.I
          - ((∫ σ in (-c)..c,
              ((y : ℂ)) ^ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) *
                (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))⁻¹)
            - (∫ σ in (-c)..c, ((y : ℂ)) ^ ((σ : ℂ) + (T : ℂ) * Complex.I) *
                (((σ : ℂ) + (T : ℂ) * Complex.I))⁻¹)) := by
      linear_combination hBf
    have h2 : (∫ t in (-T)..T, ((y : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
            (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)
          + (∫ t in (-T)..T,
            (((y⁻¹ : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
              (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)
        = ((2 * Real.pi : ℝ) : ℂ)
          + Complex.I * ((∫ σ in (-c)..c,
              ((y : ℂ)) ^ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) *
                (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))⁻¹)
            - (∫ σ in (-c)..c, ((y : ℂ)) ^ ((σ : ℂ) + (T : ℂ) * Complex.I) *
                (((σ : ℂ) + (T : ℂ) * Complex.I))⁻¹)) := by
      calc (∫ t in (-T)..T, ((y : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
              (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)
            + (∫ t in (-T)..T,
              (((y⁻¹ : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
                (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)
          = -Complex.I * (Complex.I * (∫ t in (-T)..T,
                ((y : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
                  (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)
              + Complex.I * (∫ t in (-T)..T,
                (((y⁻¹ : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
                  (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)) := by
            simp [mul_add, ← mul_assoc]
        _ = -Complex.I * (((2 * Real.pi : ℝ) : ℂ) * Complex.I
              - ((∫ σ in (-c)..c,
                  ((y : ℂ)) ^ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) *
                    (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))⁻¹)
                - (∫ σ in (-c)..c, ((y : ℂ)) ^ ((σ : ℂ) + (T : ℂ) * Complex.I) *
                    (((σ : ℂ) + (T : ℂ) * Complex.I))⁻¹))) := by
            rw [h1]
        _ = ((2 * Real.pi : ℝ) : ℂ)
            + Complex.I * ((∫ σ in (-c)..c,
                ((y : ℂ)) ^ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) *
                  (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))⁻¹)
              - (∫ σ in (-c)..c, ((y : ℂ)) ^ ((σ : ℂ) + (T : ℂ) * Complex.I) *
                  (((σ : ℂ) + (T : ℂ) * Complex.I))⁻¹)) := by
            simp [mul_sub, ← mul_assoc]
            ring_nf
            simp [pow_two]
    linear_combination h2
  have hknorm : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ)‖ = (2 * Real.pi)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  have hk_eq : kernel163 y c T - 1
      = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        ((∫ t in (-T)..T, ((y : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
            (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) - ((2 * Real.pi : ℝ) : ℂ)) := by
    have hcc : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (((2 * Real.pi : ℝ)) : ℂ) = 1 := by
      push_cast
      exact inv_mul_cancel₀ (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
    rw [kernel163, mul_sub, hcc]
  -- Bounds for the three terms on the right.
  have hunitnn : (0 : ℝ) ≤ y ^ c / (T * Real.log y) := by positivity
  have hbott : ‖∫ σ in (-c)..c, ((y : ℂ)) ^ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) *
        (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))⁻¹‖
      ≤ y ^ c / (T * Real.log y) := by
    have h1 := norm_integral_horizontal163 hy0 (neg_ne_zero.mpr hT.ne')
      (show (-c) ≤ c by linarith [hc.le]) (t0 := -T) (a := -c) (b := c)
    refine h1.trans ?_
    rw [abs_neg, abs_of_pos hT]
    calc (∫ σ in (-c)..c, y ^ σ) / T
        ≤ (y ^ c / Real.log y) / T :=
          div_le_div_of_nonneg_right
            (integral_rpow_le_of_one_lt163 hy0 hy1 (by linarith [hc.le])) hT.le
      _ = y ^ c / (T * Real.log y) := by rw [div_div, mul_comm]
  have htop : ‖∫ σ in (-c)..c, ((y : ℂ)) ^ ((σ : ℂ) + (T : ℂ) * Complex.I) *
        (((σ : ℂ) + (T : ℂ) * Complex.I))⁻¹‖
      ≤ y ^ c / (T * Real.log y) := by
    have h1 := norm_integral_horizontal163 hy0 hT.ne'
      (show (-c) ≤ c by linarith [hc.le]) (t0 := T) (a := -c) (b := c)
    refine h1.trans ?_
    rw [abs_of_pos hT]
    calc (∫ σ in (-c)..c, y ^ σ) / T
        ≤ (y ^ c / Real.log y) / T :=
          div_le_div_of_nonneg_right
            (integral_rpow_le_of_one_lt163 hy0 hy1 (by linarith [hc.le])) hT.le
      _ = y ^ c / (T * Real.log y) := by rw [div_div, mul_comm]
  have hR1eq : ‖∫ t in (-T)..T, (((y⁻¹ : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
          (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹‖
      = (2 * Real.pi) * ‖kernel163 y⁻¹ c T‖ := by
    rw [kernel163, norm_mul, hknorm, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_mul]
  have hR1 : ‖∫ t in (-T)..T, (((y⁻¹ : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
          (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹‖
      ≤ (2 * Real.pi) * (y ^ c / (T * Real.log y)) := by
    rw [hR1eq]
    have hinvlt : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy1
    have hkle := norm_kernel163_of_lt_one (inv_pos.mpr hy0) hinvlt hc hT
    have hyc1 : (1 : ℝ) ≤ y ^ c := Real.one_le_rpow hy1.le hc.le
    have hinvle : (y⁻¹) ^ c ≤ y ^ c := by
      rw [Real.inv_rpow hy0.le]
      exact (inv_le_one_of_one_le₀ hyc1).trans hyc1
    have hlogeq : |Real.log y⁻¹| = Real.log y := by
      rw [Real.log_inv, abs_neg, abs_of_pos hlogpos]
    have hfrac : (y⁻¹) ^ c / (T * |Real.log y⁻¹|) ≤ y ^ c / (T * Real.log y) := by
      rw [hlogeq]
      exact div_le_div_of_nonneg_right hinvle (by positivity)
    calc (2 * Real.pi) * ‖kernel163 y⁻¹ c T‖
        ≤ (2 * Real.pi) * ((y⁻¹) ^ c / (T * |Real.log y⁻¹|)) :=
          mul_le_mul_of_nonneg_left hkle (by positivity)
      _ ≤ (2 * Real.pi) * (y ^ c / (T * Real.log y)) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
  have hRynorm : ‖(∫ t in (-T)..T, ((y : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
          (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) - ((2 * Real.pi : ℝ) : ℂ)‖
      ≤ (2 * Real.pi) * (y ^ c / (T * Real.log y))
        + (y ^ c / (T * Real.log y)) + (y ^ c / (T * Real.log y)) := by
    rw [hRy_eq]
    refine ((norm_sub_le _ _).trans ?_)
    rw [norm_mul, Complex.norm_I, one_mul]
    have h := add_le_add (add_le_add hbott htop) hR1
    have hB := norm_sub_le (∫ σ in (-c)..c,
        ((y : ℂ)) ^ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) *
          (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))⁻¹)
      (∫ σ in (-c)..c, ((y : ℂ)) ^ ((σ : ℂ) + (T : ℂ) * Complex.I) *
          (((σ : ℂ) + (T : ℂ) * Complex.I))⁻¹)
    linarith [h, hB]
  rw [hk_eq, norm_mul, hknorm]
  calc (2 * Real.pi)⁻¹ * ‖(∫ t in (-T)..T,
          ((y : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
            (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) - ((2 * Real.pi : ℝ) : ℂ)‖
      ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * (y ^ c / (T * Real.log y))
          + (y ^ c / (T * Real.log y)) + (y ^ c / (T * Real.log y))) :=
        mul_le_mul_of_nonneg_left hRynorm (by positivity)
    _ = (y ^ c / (T * Real.log y)) + (2 * Real.pi)⁻¹ * (2 * (y ^ c / (T * Real.log y))) := by
        field_simp [Real.pi_pos.ne']
        ring
    _ ≤ (y ^ c / (T * Real.log y)) + (y ^ c / (T * Real.log y)) := by
        have hcoeff : (2 * Real.pi)⁻¹ * 2 ≤ 1 := by
          have heq2 : (2 * Real.pi)⁻¹ * 2 = 2 / (2 * Real.pi) := by
            rw [div_eq_mul_inv, mul_comm]
          rw [heq2, div_le_one (by positivity : (0 : ℝ) < 2 * Real.pi)]
          linarith [Real.pi_gt_three]
        have h2 : (2 * Real.pi)⁻¹ * (2 * (y ^ c / (T * Real.log y)))
            ≤ y ^ c / (T * Real.log y) := by
          calc (2 * Real.pi)⁻¹ * (2 * (y ^ c / (T * Real.log y)))
              = ((2 * Real.pi)⁻¹ * 2) * (y ^ c / (T * Real.log y)) := by ring
            _ ≤ 1 * (y ^ c / (T * Real.log y)) :=
                mul_le_mul_of_nonneg_right hcoeff hunitnn
            _ = y ^ c / (T * Real.log y) := one_mul _
        exact add_le_add le_rfl h2
    _ = 2 * (y ^ c / (T * Real.log y)) := by ring

/-- Unified kernel bound: for `y ≠ 1`,
`‖K_T(y) − 1_{y>1}‖ ≤ 2 y^c/(T·|log y|)`. -/
theorem norm_kernel163_sub_indicator {y c T : ℝ} (hy0 : 0 < y) (hy1 : y ≠ 1)
    (hc : 0 < c) (hT : 0 < T) :
    ‖kernel163 y c T - (if 1 < y then (1 : ℂ) else 0)‖
      ≤ 2 * (y ^ c / (T * |Real.log y|)) := by
  rcases lt_or_gt_of_ne hy1 with hlt | hgt
  · have hle : y < 1 := hlt
    rw [ite_eq_right (by linarith [hlt] : ¬1 < y), sub_zero]
    refine ((norm_kernel163_of_lt_one hy0 hle hc hT).trans ?_)
    have hnn : (0 : ℝ) ≤ y ^ c / (T * |Real.log y|) := by positivity
    linarith [hnn]
  · rw [ite_eq_left hgt]
    refine ((norm_kernel163_sub_one_of_gt hgt hc hT).trans_eq ?_)
    rw [abs_of_pos (Real.log_pos hgt)]

/-- Complex Möbius function. -/
noncomputable def muC163 (n : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius n : ℤ) : ℂ)

theorem norm_muC163_le_one (n : ℕ) : ‖muC163 n‖ ≤ 1 := by
  have h : ‖muC163 n‖ = |muReal n| := by
    simp [muC163, muReal]
  rw [h]
  exact abs_muReal_le_one n

theorem muC163_zero : muC163 0 = 0 := by
  simp [muC163, ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    not_squarefree_zero]

/-- **Dirichlet series for `1/ζ`:** for `Re s > 1`,
`HasSum (fun n => term μ s n) (ζ s)⁻¹`. -/
theorem hasSum_muC163 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n => LSeries.term muC163 s n) (riemannZeta s)⁻¹ := by
  have hsumm : LSeriesSummable muC163 s :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hhas := hsumm.LSeriesHasSum
  have hL : LSeries muC163 s = (riemannZeta s)⁻¹ := LSeries_muC hs
  rw [hL] at hhas
  exact hhas

/-- Norm bound for μ-series terms. -/
theorem norm_term_muC163_le {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖LSeries.term muC163 s n‖ ≤ ((n : ℝ) ^ s.re)⁻¹ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow hs.ne']
  · have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hcast : ((n : ℂ)) = (((n : ℝ) : ℂ)) := (Complex.ofReal_natCast n).symm
    rw [LSeries.term_of_ne_zero hn, norm_div, hcast,
      norm_ofReal_cpow163 hnposR]
    have hden : (0 : ℝ) < (n : ℝ) ^ s.re :=
      Real.rpow_pos_of_pos hnposR _
    have hnum : ‖muC163 n‖ ≤ 1 := norm_muC163_le_one n
    calc ‖muC163 n‖ / (n : ℝ) ^ s.re ≤ 1 / (n : ℝ) ^ s.re :=
          div_le_div_of_nonneg_right hnum hden.le
      _ = ((n : ℝ) ^ s.re)⁻¹ := one_div _

/-- Division of positive-real complex powers. -/
theorem ofReal_cpow_div163 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    ((x : ℂ)) ^ s / ((y : ℂ)) ^ s = (((x / y : ℝ) : ℂ)) ^ s := by
  rw [ofReal_cpow_exp163 hx, ofReal_cpow_exp163 hy,
    ofReal_cpow_exp163 (div_pos hx hy), ← Complex.exp_sub]
  congr 1
  rw [Real.log_div hx.ne' hy.ne']
  push_cast
  ring

/-- The `n`-th kernel integrand in the series expansion. -/
noncomputable def F163 (N : ℕ) (c : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  if n = 0 then 0
  else muC163 n * ((Complex.ofReal ((N : ℝ) / (n : ℝ)))
    ^ ((c : ℂ) + (t : ℂ) * Complex.I)
    * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)

/-- Pointwise series expansion of the Perron integrand. -/
theorem perronIntegrand_eq_tsum163 {N : ℕ} {c t : ℝ} (hN : 0 < N) (hc : 1 < c) :
    perronIntegrand157 (N : ℝ) ((c : ℂ) + (t : ℂ) * Complex.I)
      = ∑' n, F163 N c n t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsre : (((c : ℂ) + (t : ℂ) * Complex.I)).re = c := by simp
  have hs1 : ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hsre] at this
    simp at this
    linarith [hc, this]
  have hsum := hasSum_muC163 (s := ((c : ℂ) + (t : ℂ) * Complex.I))
    (by rw [hsre]; exact hc)
  have htsum : invZeta ((c : ℂ) + (t : ℂ) * Complex.I)
      = ∑' n, LSeries.term muC163 (((c : ℂ) + (t : ℂ) * Complex.I)) n := by
    rw [invZeta_of_ne hs1]
    exact hsum.tsum_eq.symm
  rw [perronIntegrand157, htsum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [F163]
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hdiv : (((N : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          / (((n : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
        = ((Complex.ofReal ((N : ℝ) / (n : ℝ))))
          ^ ((c : ℂ) + (t : ℂ) * Complex.I) :=
      ofReal_cpow_div163 hNpos hnpos _
    rw [LSeries.term_of_ne_zero hn]
    have hcast : (((n : ℝ) : ℂ)) = ((n : ℂ)) := by push_cast; ring
    rw [← hcast]
    have heq : (((N : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹
          * (muC163 n / (((n : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I))
        = muC163 n * (((((N : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
            / (((n : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I))
          * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [heq, hdiv]
    simp [F163, hn]

/-- Continuity of `F163 N c n` in `t`. -/
theorem continuous_F163 {N : ℕ} {c : ℝ} (hN : 0 < N) (hc : 0 < c) (n : ℕ) :
    Continuous (F163 N c n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have heq0 : F163 N c 0 = (fun _ : ℝ => (0 : ℂ)) := by
      funext t
      simp [F163]
    rw [heq0]
    exact continuous_const
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hcont := continuous_kernel_integrand_path163
      (y := (N : ℝ) / (n : ℝ)) (div_pos hNpos hnpos)
      (p := fun t : ℝ => ((c : ℂ) + (t : ℂ) * Complex.I)) (by fun_prop) (by
        intro t ht
        have hre := congrArg Complex.re ht
        simp at hre
        exact hc.ne' hre)
    have heq : F163 N c n
        = (fun t : ℝ => muC163 n * ((Complex.ofReal ((N : ℝ) / (n : ℝ)))
          ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)) := by
      funext t
      simp [F163, hn]
    rw [heq]
    exact continuous_const.mul hcont

/-- Integrability of `F163` on the segment. -/
theorem integrable_F163 {N : ℕ} {c T : ℝ} (hN : 0 < N) (hc : 0 < c) (n : ℕ) :
    MeasureTheory.Integrable (F163 N c n)
      (MeasureTheory.volume.restrict (Set.Ioc (-T) T)) := by
  exact ((continuous_F163 hN hc n).integrableOn_Icc).mono_set
    Set.Ioc_subset_Icc_self

/-- Bound for `∫ ‖F163‖`; the dominating series is `Σ n^{−c}`. -/
theorem integral_norm_F163_le {N : ℕ} {c T : ℝ} (hN : 0 < N) (hc : 1 < c)
    (hT : 0 < T) (n : ℕ) :
    ∫ t, ‖F163 N c n t‖
        ∂(MeasureTheory.volume.restrict (Set.Ioc (-T) T))
      ≤ (2 * T) * (((N : ℝ) ^ c / c) * (((n : ℝ) ^ c))⁻¹) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcpos : 0 < c := by linarith [hc]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [F163, Real.zero_rpow hcpos.ne']
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hBnn : (0 : ℝ) ≤ ((N : ℝ) ^ c / c) * (((n : ℝ) ^ c))⁻¹ := by positivity
    have hpt : ∀ t ∈ Set.Icc (-T) T, ‖F163 N c n t‖
        ≤ ((N : ℝ) ^ c / c) * (((n : ℝ) ^ c))⁻¹ := by
      intro t _
      have hF : F163 N c n t
          = muC163 n * ((Complex.ofReal ((N : ℝ) / (n : ℝ)))
            ^ ((c : ℂ) + (t : ℂ) * Complex.I)
            * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
        simp [F163, hn]
      rw [hF, norm_mul, norm_mul]
      have hpow : ‖(Complex.ofReal ((N : ℝ) / (n : ℝ)))
            ^ ((c : ℂ) + (t : ℂ) * Complex.I)‖
          = ((N : ℝ) / (n : ℝ)) ^ c := by
        rw [norm_ofReal_cpow163 (div_pos hNpos hnpos)]
        simp
      have hinvle : ‖(((c : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤ c⁻¹ := by
        rw [norm_inv]
        have hnorm : c ≤ ‖((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
          have h := Complex.abs_re_le_norm (((c : ℂ) + (t : ℂ) * Complex.I))
          simpa [abs_of_pos hcpos] using h
        exact inv_anti₀ hcpos hnorm
      have hAeq : ((N : ℝ) / (n : ℝ)) ^ c * c⁻¹
          = ((N : ℝ) ^ c / c) * (((n : ℝ) ^ c))⁻¹ := by
        rw [Real.div_rpow hNpos.le hnpos.le, div_eq_mul_inv, div_eq_mul_inv]
        ring
      calc ‖muC163 n‖ * (‖(Complex.ofReal ((N : ℝ) / (n : ℝ)))
              ^ ((c : ℂ) + (t : ℂ) * Complex.I)‖
            * ‖(((c : ℂ) + (t : ℂ) * Complex.I))⁻¹‖)
          ≤ 1 * (((N : ℝ) / (n : ℝ)) ^ c * c⁻¹) := by
            rw [hpow]
            exact mul_le_mul (norm_muC163_le_one n)
              (mul_le_mul_of_nonneg_left hinvle
                (Real.rpow_nonneg (div_pos hNpos hnpos).le _))
              (by positivity) zero_le_one
        _ = ((N : ℝ) ^ c / c) * (((n : ℝ) ^ c))⁻¹ := by
            rw [one_mul, hAeq]
    have hint_norm : IntervalIntegrable (fun t => ‖F163 N c n t‖)
        MeasureTheory.volume (-T) T :=
      ((continuous_F163 hN hcpos n).norm).intervalIntegrable _ _
    have hint_const : IntervalIntegrable
        (fun _ : ℝ => ((N : ℝ) ^ c / c) * (((n : ℝ) ^ c))⁻¹)
        MeasureTheory.volume (-T) T :=
      continuous_const.intervalIntegrable _ _
    have hle_interval : (∫ t in (-T)..T, ‖F163 N c n t‖)
        ≤ ∫ _t in (-T)..T, ((N : ℝ) ^ c / c) * (((n : ℝ) ^ c))⁻¹ :=
      intervalIntegral.integral_mono_on (by linarith [hT.le]) hint_norm hint_const hpt
    have hconst_int : (∫ _t in (-T)..T, ((N : ℝ) ^ c / c) * (((n : ℝ) ^ c))⁻¹)
        = (2 * T) * (((N : ℝ) ^ c / c) * (((n : ℝ) ^ c))⁻¹) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hIoc : (∫ t, ‖F163 N c n t‖
          ∂(MeasureTheory.volume.restrict (Set.Ioc (-T) T)))
        = ∫ t in (-T)..T, ‖F163 N c n t‖ :=
      (intervalIntegral.integral_of_le (by linarith [hT.le])).symm
    rw [hIoc]
    exact hle_interval.trans_eq hconst_int

/-- Summability of the dominating bounds in the interchange. -/
theorem summable_integral_norm_F163 {N : ℕ} {c T : ℝ} (hN : 0 < N) (hc : 1 < c)
    (hT : 0 < T) :
    Summable (fun n => ∫ t, ‖F163 N c n t‖
      ∂(MeasureTheory.volume.restrict (Set.Ioc (-T) T))) := by
  have hsumm : Summable (fun n : ℕ => ((n : ℝ) ^ c)⁻¹) := by
    have h := (Real.summable_one_div_nat_rpow).mpr hc
    simpa [one_div] using h
  have hbound : Summable
      (fun n : ℕ => (2 * T) * (((N : ℝ) ^ c / c) * (((n : ℝ) ^ c))⁻¹)) := by
    have h := hsumm.mul_left ((2 * T) * ((N : ℝ) ^ c / c))
    refine h.congr (fun n => ?_)
    ring
  exact hbound.of_nonneg_of_le
    (fun n => MeasureTheory.integral_nonneg (fun t => norm_nonneg _))
    (fun n => integral_norm_F163_le hN hc hT n)

/-- **Integral–series interchange:** the Perron integral equals
`∑' n, μ(n)·K_T(N/n)`. -/
theorem perron_integral_eq_tsum163 {N : ℕ} {c T : ℝ} (hN : 0 < N) (hc : 1 < c)
    (hT : 0 < T) :
    (((2 * Real.pi)⁻¹ : ℝ) : ℂ)
        * (∫ t in (-T)..T, perronIntegrand157 (N : ℝ)
          ((c : ℂ) + (t : ℂ) * Complex.I))
      = ∑' n, muC163 n * kernel163 ((N : ℝ) / (n : ℝ)) c T := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcpos : 0 < c := by linarith [hc]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := MeasureTheory.volume.restrict (Set.Ioc (-T) T)) (F := F163 N c)
    (fun n => integrable_F163 hN hcpos n)
    (summable_integral_norm_F163 hN hc hT)
  have hIntEq : (∫ t in (-T)..T, perronIntegrand157 (N : ℝ)
        ((c : ℂ) + (t : ℂ) * Complex.I))
      = ∫ t in (-T)..T, ∑' n, F163 N c n t := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    exact perronIntegrand_eq_tsum163 hN hc
  have hswap_interval : (∫ t in (-T)..T, ∑' n, F163 N c n t)
      = ∑' n, ∫ t in (-T)..T, F163 N c n t := by
    rw [intervalIntegral.integral_of_le (by linarith [hT.le] : (-T) ≤ T), ← hswap]
    apply tsum_congr
    intro n
    exact (intervalIntegral.integral_of_le (by linarith [hT.le] : (-T) ≤ T)).symm
  rw [hIntEq, hswap_interval, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [F163, muC163_zero]
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hFint : (∫ t in (-T)..T, F163 N c n t)
        = muC163 n * ∫ t in (-T)..T,
          ((Complex.ofReal ((N : ℝ) / (n : ℝ))) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
            * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      simp [F163, hn]
    rw [hFint, kernel163]
    ring

/-- Target (main-term) coefficients: `μ(n)` for `n < N`, `μ(N)/2`
for `n = N`, else `0`. -/
noncomputable def target163 (N n : ℕ) : ℂ :=
  if n < N then muC163 n else if n = N then muC163 n / 2 else 0

theorem target163_eq_zero_of_not_mem {N n : ℕ} (hn : n ∉ Finset.Icc 1 N) :
    target163 N n = 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [target163]
    split_ifs <;> simp [muC163_zero]
  · have hnN : N < n := by
      by_contra hle
      push Not at hle
      exact hn (Finset.mem_Icc.mpr
        ⟨Nat.one_le_iff_ne_zero.mpr hn0, hle⟩)
    simp only [target163,
      ite_eq_right (show ¬n < N by omega), ite_eq_right (show n ≠ N by omega)]

theorem summable_target163 (N : ℕ) : Summable (target163 N) :=
  summable_of_ne_finset_zero (fun _n hn => target163_eq_zero_of_not_mem hn)

/-- The target series sums to `M(N) − μ(N)/2`. -/
theorem tsum_target163 {N : ℕ} (hN : 1 ≤ N) :
    (∑' n, target163 N n)
      = (((mertensReal N - muReal N / 2 : ℝ)) : ℂ) := by
  rw [tsum_eq_sum (fun n hn => target163_eq_zero_of_not_mem hn)]
  have hpoint : ∀ n ∈ Finset.Icc 1 N,
      target163 N n = muC163 n - (if n = N then muC163 N / 2 else 0) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    by_cases hlt : n < N
    · have hne : n ≠ N := by omega
      simp [target163, hlt, hne]
    · have heq : n = N := by omega
      subst heq
      simp [target163]
      ring
  rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib]
  have hsum_if : (∑ n ∈ Finset.Icc 1 N,
        (if n = N then muC163 N / 2 else 0)) = muC163 N / 2 := by
    refine (Finset.sum_eq_single N ?_ ?_).trans ?_
    · intro b _ hb
      exact ite_eq_right hb
    · intro hNmem
      exact absurd (Finset.mem_Icc.mpr ⟨hN, le_refl N⟩) hNmem
    · simp
  have hmert : (((mertensReal N : ℝ)) : ℂ)
      = ∑ n ∈ Finset.Icc 1 N, muC163 n := by
    rw [mertensReal]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    simp [muC163]
  have hmuN : muC163 N = ((muReal N : ℝ) : ℂ) := by
    simp [muC163, muReal]
  rw [hsum_if, ← hmert, hmuN]
  push_cast
  ring

/-- Explicit pointwise bound for the Perron error terms. -/
noncomputable def bound163 (N : ℕ) (c T : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else if n < N then 2 * (((N : ℝ) / (n : ℝ)) ^ c / (T * Real.log ((N : ℝ) / (n : ℝ))))
  else if n = N then 1 / T
  else if n ≤ 2 * N then 2 * ((N : ℝ) / (T * ((n : ℝ) - (N : ℝ))))
  else 2 * (((N : ℝ) / (n : ℝ)) ^ c / (T * Real.log 2))

/-- Pointwise kernel-error bound in all ranges of `n`. -/
theorem norm_err163_le {N : ℕ} {c T : ℝ} (hN : 3 ≤ N) (hc1 : 1 < c)
    (hc2 : c ≤ 2) (hT : 2 ≤ T) (n : ℕ) :
    ‖muC163 n * kernel163 ((N : ℝ) / (n : ℝ)) c T - target163 N n‖
      ≤ bound163 N c T n := by
  have hNposR : (0 : ℝ) < (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcpos : 0 < c := by linarith [hc1]
  have hTpos : (0 : ℝ) < T := by linarith [hT]
  by_cases hn0 : n = 0
  · subst hn0
    have h0N : (0 : ℕ) < N := by omega
    simp [target163, bound163, muC163_zero, h0N]
  · have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    by_cases hlt : n < N
    · -- Case `n < N`: `y = N/n > 1`.
      have hy1 : (1 : ℝ) < (N : ℝ) / (n : ℝ) := by
        rw [one_lt_div hnposR]
        exact_mod_cast hlt
      have hK := norm_kernel163_sub_one_of_gt hy1 hcpos hTpos
      have herr : muC163 n * kernel163 ((N : ℝ) / (n : ℝ)) c T - target163 N n
          = muC163 n * (kernel163 ((N : ℝ) / (n : ℝ)) c T - 1) := by
        simp [target163, hlt]
        ring
      rw [herr, norm_mul]
      simp only [bound163, ite_eq_right hn0, ite_eq_left hlt]
      refine (mul_le_mul (norm_muC163_le_one n) hK (norm_nonneg _) zero_le_one).trans_eq ?_
      rw [one_mul]
    · by_cases hnn : n = N
      · -- Case `n = N`: the jump term.
        rw [hnn]
        have hN0 : (N : ℕ) ≠ 0 := by omega
        have hy1eq : (N : ℝ) / (N : ℝ) = 1 := div_self hNposR.ne'
        have herr : muC163 N * kernel163 ((N : ℝ) / (N : ℝ)) c T - target163 N N
            = muC163 N * (kernel163 1 c T - 1 / 2) := by
          rw [hy1eq]
          simp [target163]
          ring
        have hK := norm_kernel163_one_sub_half hcpos hTpos
        have hclepi : c ≤ Real.pi :=
          le_trans hc2 (by linarith [Real.pi_gt_three])
        have hbound1 : c / (Real.pi * T) ≤ 1 / T := by
          calc c / (Real.pi * T) = (c / Real.pi) * (1 / T) := by
                field_simp [Real.pi_pos.ne', hTpos.ne']
            _ ≤ 1 * (1 / T) :=
                mul_le_mul_of_nonneg_right
                  ((div_le_one Real.pi_pos).mpr hclepi) (by positivity)
            _ = 1 / T := one_mul _
        rw [herr, norm_mul]
        simp only [bound163, ite_eq_right hN0, ite_eq_right (lt_irrefl N),
          ite_true]
        refine (mul_le_mul (norm_muC163_le_one N) (hK.trans hbound1)
          (norm_nonneg _) zero_le_one).trans_eq ?_
        rw [one_mul]
      · -- Cases `n > N`: `y = N/n < 1`, target `0`.
        have hgt : N < n := by omega
        have hy0 : (0 : ℝ) < (N : ℝ) / (n : ℝ) := div_pos hNposR hnposR
        have hy1 : (N : ℝ) / (n : ℝ) < 1 := by
          rw [div_lt_one hnposR]
          exact_mod_cast hgt
        have hK := norm_kernel163_of_lt_one hy0 hy1 hcpos hTpos
        have herrnorm : ‖muC163 n * kernel163 ((N : ℝ) / (n : ℝ)) c T
            - target163 N n‖ ≤ ‖kernel163 ((N : ℝ) / (n : ℝ)) c T‖ := by
          have ht0 : target163 N n = 0 := by
            simp [target163, ite_eq_right (show ¬n < N by omega), ite_eq_right hnn]
          rw [ht0, sub_zero, norm_mul]
          calc ‖muC163 n‖ * ‖kernel163 ((N : ℝ) / (n : ℝ)) c T‖
              ≤ 1 * ‖kernel163 ((N : ℝ) / (n : ℝ)) c T‖ :=
                mul_le_mul_of_nonneg_right (norm_muC163_le_one n) (norm_nonneg _)
            _ = ‖kernel163 ((N : ℝ) / (n : ℝ)) c T‖ := one_mul _
        have hlogabs : |Real.log ((N : ℝ) / (n : ℝ))|
            = Real.log ((n : ℝ) / (N : ℝ)) := by
          have hneg : Real.log ((N : ℝ) / (n : ℝ)) < 0 :=
            Real.log_neg hy0 hy1
          rw [abs_of_neg hneg, Real.log_div hNposR.ne' hnposR.ne',
            Real.log_div hnposR.ne' hNposR.ne']
          ring
        by_cases hmid : n ≤ 2 * N
        · -- Middle range `N < n ≤ 2N`.
          have hstep1 : ‖kernel163 ((N : ℝ) / (n : ℝ)) c T‖
              ≤ (N : ℝ) / (T * ((n : ℝ) - (N : ℝ))) := by
            refine hK.trans ?_
            have hyrc : ((N : ℝ) / (n : ℝ)) ^ c ≤ (N : ℝ) / (n : ℝ) := by
              have hh := Real.rpow_le_rpow_of_exponent_ge hy0 hy1.le
                (show (1 : ℝ) ≤ c by linarith [hc1])
              simpa using hh
            have hlogge : ((n : ℝ) - (N : ℝ)) / (n : ℝ)
                ≤ |Real.log ((N : ℝ) / (n : ℝ))| := by
              rw [hlogabs]
              have hle := Real.log_le_sub_one_of_pos
                (show (0 : ℝ) < (N : ℝ) / (n : ℝ) by positivity)
              rw [Real.log_div hNposR.ne' hnposR.ne'] at hle
              have heq : ((n : ℝ) - (N : ℝ)) / (n : ℝ)
                  = 1 - (N : ℝ) / (n : ℝ) := by
                field_simp [hnposR.ne']
              rw [heq, Real.log_div hnposR.ne' hNposR.ne']
              linarith [hle]
            have hL0pos : (0 : ℝ) < ((n : ℝ) - (N : ℝ)) / (n : ℝ) := by
              apply div_pos _ hnposR
              have : (0 : ℝ) < (n : ℝ) - (N : ℝ) := by
                have hcast : (N : ℝ) < (n : ℝ) := by exact_mod_cast hgt
                linarith
              exact this
            calc ((N : ℝ) / (n : ℝ)) ^ c / (T * |Real.log ((N : ℝ) / (n : ℝ))|)
                ≤ ((N : ℝ) / (n : ℝ)) / (T * (((n : ℝ) - (N : ℝ)) / (n : ℝ))) :=
                  div_le_div₀ hy0.le hyrc
                    (mul_pos hTpos hL0pos)
                    (mul_le_mul_of_nonneg_left hlogge hTpos.le)
              _ = (N : ℝ) / (T * ((n : ℝ) - (N : ℝ))) := by
                  have hsub : ((n : ℝ) - (N : ℝ)) ≠ 0 := by
                    have hcast : (N : ℝ) < (n : ℝ) := by exact_mod_cast hgt
                    exact (sub_pos.mpr hcast).ne'
                  field_simp [hnposR.ne', hTpos.ne', hsub]
          have hstep2 : (N : ℝ) / (T * ((n : ℝ) - (N : ℝ)))
              ≤ bound163 N c T n := by
            simp only [bound163, ite_eq_right hn0, ite_eq_right (show ¬n < N by omega),
              ite_eq_right hnn, ite_eq_left hmid]
            have hnn2 : (0 : ℝ) ≤ (N : ℝ) / (T * ((n : ℝ) - (N : ℝ))) := by
              apply div_nonneg hNposR.le
              apply mul_nonneg hTpos.le
              have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt.le
              linarith
            exact le_mul_of_one_le_left hnn2 (by norm_num)
          exact herrnorm.trans (hstep1.trans hstep2)
        · -- Tail range `n > 2N`.
          have hstep1 : ‖kernel163 ((N : ℝ) / (n : ℝ)) c T‖
              ≤ ((N : ℝ) / (n : ℝ)) ^ c / (T * Real.log 2) := by
            refine hK.trans ?_
            have hlogge : Real.log 2 ≤ |Real.log ((N : ℝ) / (n : ℝ))| := by
              rw [hlogabs]
              apply Real.log_le_log (by norm_num)
              rw [le_div_iff₀ hNposR]
              have hcast : (2 : ℝ) * (N : ℝ) ≤ (n : ℝ) := by
                have hh : 2 * N ≤ n := by omega
                exact_mod_cast hh
              linarith [hcast]
            exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy0.le _)
              (by positivity)
              (mul_le_mul_of_nonneg_left hlogge hTpos.le)
          have hstep2 : ((N : ℝ) / (n : ℝ)) ^ c / (T * Real.log 2)
              ≤ bound163 N c T n := by
            have hnpos2 : ¬n ≤ 2 * N := hmid
            simp only [bound163, ite_eq_right hn0, ite_eq_right (show ¬n < N by omega),
              ite_eq_right hnn, ite_eq_right hnpos2]
            have hnn2 : (0 : ℝ)
                ≤ ((N : ℝ) / (n : ℝ)) ^ c / (T * Real.log 2) := by positivity
            exact le_mul_of_one_le_left hnn2 (by norm_num)
          exact herrnorm.trans (hstep1.trans hstep2)

theorem bound163_nonneg {N : ℕ} {c T : ℝ} (hN : 3 ≤ N) (_hc : 1 < c)
    (hT : 0 < T) (n : ℕ) : 0 ≤ bound163 N c T n := by
  have hNposR : (0 : ℝ) < (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  by_cases hn0 : n = 0
  · subst hn0
    simp [bound163]
  · have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    by_cases hlt : n < N
    · have hy1 : (1 : ℝ) < (N : ℝ) / (n : ℝ) := by
        rw [one_lt_div hnposR]
        exact_mod_cast hlt
      have hlogpos : (0 : ℝ) < Real.log ((N : ℝ) / (n : ℝ)) :=
        Real.log_pos hy1
      simp only [bound163, ite_eq_right hn0, ite_eq_left hlt]
      positivity
    · by_cases hnn : n = N
      · rw [hnn]
        simp only [bound163, ite_eq_right (by omega : (N : ℕ) ≠ 0),
          ite_eq_right (lt_irrefl N), ite_true]
        positivity
      · by_cases hmid : n ≤ 2 * N
        · simp only [bound163, ite_eq_right hn0, ite_eq_right (show ¬n < N by omega),
            ite_eq_right hnn, ite_eq_left hmid]
          apply mul_nonneg (by norm_num)
          apply div_nonneg hNposR.le
          apply mul_nonneg hT.le
          have hcast : (N : ℝ) ≤ (n : ℝ) := by
            have : N ≤ n := by omega
            exact_mod_cast this
          linarith
        · simp only [bound163, ite_eq_right hn0, ite_eq_right (show ¬n < N by omega),
            ite_eq_right hnn, ite_eq_right hmid]
          positivity

/-- Tail of `bound163` is summable, by comparison with `Σ n^{-c}`. -/
theorem summable_tail_bound163 {N : ℕ} {c T : ℝ} (hN : 3 ≤ N) (hc : 1 < c)
    (hT : 0 < T) :
    Summable (fun n : ℕ => if 2 * N < n then bound163 N c T n else 0) := by
  have hNposR : (0 : ℝ) < (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hsumm : Summable (fun n : ℕ => ((n : ℝ) ^ c)⁻¹) := by
    have h := (Real.summable_one_div_nat_rpow).mpr hc
    simpa [one_div] using h
  have hCnn : (0 : ℝ) ≤ 2 * ((N : ℝ) ^ c / (T * Real.log 2)) := by positivity
  have hdom := hsumm.mul_left (2 * ((N : ℝ) ^ c / (T * Real.log 2)))
  refine hdom.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
  · split_ifs
    · exact bound163_nonneg hN hc hT n
    · exact le_refl 0
  · by_cases hn : 2 * N < n
    · have hnposR : (0 : ℝ) < (n : ℝ) := by
        have : (0 : ℕ) < n := by omega
        exact_mod_cast this
      have heq : bound163 N c T n
          = (2 * ((N : ℝ) ^ c / (T * Real.log 2))) * (((n : ℝ) ^ c))⁻¹ := by
        simp only [bound163, ite_eq_right (by omega : n ≠ 0),
          ite_eq_right (show ¬n < N by omega), ite_eq_right (by omega : n ≠ N),
          ite_eq_right (show ¬n ≤ 2 * N by omega)]
        rw [Real.div_rpow hNposR.le hnposR.le, div_eq_mul_inv, div_eq_mul_inv,
          div_eq_mul_inv]
        ring
      rw [ite_eq_left hn, heq]
    · rw [ite_eq_right hn]
      exact mul_nonneg hCnn (inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _))

/-- `bound163` is summable: finite part plus tail. -/
theorem summable_bound163 {N : ℕ} {c T : ℝ} (hN : 3 ≤ N) (hc : 1 < c)
    (hT : 0 < T) : Summable (bound163 N c T) := by
  have hfin : Summable (fun n : ℕ =>
      if n ≤ 2 * N then bound163 N c T n else 0) := by
    apply summable_of_ne_finset_zero (s := Finset.Icc 0 (2 * N))
    intro n hn
    rw [ite_eq_right]
    simp only [Finset.mem_Icc] at hn
    omega
  have htail := summable_tail_bound163 hN hc hT
  have heq : bound163 N c T
      = (fun n : ℕ => (if n ≤ 2 * N then bound163 N c T n else 0)
        + (if 2 * N < n then bound163 N c T n else 0)) := by
    funext n
    by_cases h : n ≤ 2 * N
    · simp [h, show ¬2 * N < n by omega]
    · simp [h, show 2 * N < n by omega]
  rw [heq]
  exact hfin.add htail

/-- Harmonic sum over `Icc 1 N` is at most `1 + log N`. -/
theorem sum_inv_Icc_one_le163 (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹) ≤ 1 + Real.log (N : ℝ) := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

theorem sum_inv_Icc_one_nonneg163 (N : ℕ) :
    (0 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ :=
  Finset.sum_nonneg (fun k _ => inv_nonneg.mpr (by positivity))

/-- Far-below sum bound (`gA`). -/
theorem sum_gA163 (N : ℕ) :
    (∑ n ∈ Finset.Icc 0 (2 * N),
      (if 1 ≤ n ∧ 2 * n ≤ N then (Real.log 2)⁻¹ * ((n : ℝ))⁻¹ else 0))
      ≤ (Real.log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ := by
  have hlog2nn : (0 : ℝ) ≤ (Real.log 2)⁻¹ :=
    inv_nonneg.mpr (Real.log_pos one_lt_two).le
  calc (∑ n ∈ Finset.Icc 0 (2 * N),
          (if 1 ≤ n ∧ 2 * n ≤ N then (Real.log 2)⁻¹ * ((n : ℝ))⁻¹ else 0))
      = ∑ n ∈ (Finset.Icc 0 (2 * N)).filter (fun n => 1 ≤ n ∧ 2 * n ≤ N),
          (Real.log 2)⁻¹ * ((n : ℝ))⁻¹ := (Finset.sum_filter _ _).symm
    _ = (Real.log 2)⁻¹
          * ∑ n ∈ (Finset.Icc 0 (2 * N)).filter (fun n => 1 ≤ n ∧ 2 * n ≤ N),
            ((n : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (Real.log 2)⁻¹ * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ hlog2nn
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          rw [Finset.mem_filter] at hn
          exact Finset.mem_Icc.mpr ⟨hn.2.1, by omega⟩
        · intro k _ _
          positivity

/-- Near-below sum bound (`gB`), by the image `n ↦ N−n`. -/
theorem sum_gB163 (N : ℕ) :
    (∑ n ∈ Finset.Icc 0 (2 * N),
      (if N < 2 * n ∧ n < N then 2 * (((N : ℝ) - (n : ℝ)))⁻¹ else 0))
      ≤ 2 * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ := by
  set F := (Finset.Icc 0 (2 * N)).filter (fun n => N < 2 * n ∧ n < N) with hFdef
  have hsum : (∑ n ∈ Finset.Icc 0 (2 * N),
        (if N < 2 * n ∧ n < N then 2 * (((N : ℝ) - (n : ℝ)))⁻¹ else 0))
      = 2 * ∑ n ∈ F, (((N - n : ℕ) : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_filter] at hn
    have hle : n ≤ N := hn.2.2.le
    rw [Nat.cast_sub hle]
  rw [hsum]
  have hinj : ∀ x ∈ F, ∀ y ∈ F, N - x = N - y → x = y := by
    intro x hx y hy hxy
    rw [hFdef, Finset.mem_filter] at hx hy
    omega
  have himage : (∑ n ∈ F, (((N - n : ℕ) : ℝ))⁻¹)
      = ∑ k ∈ F.image (fun n => N - n), ((k : ℝ))⁻¹ :=
    (Finset.sum_image (g := fun n : ℕ => N - n) (f := fun k : ℕ => ((k : ℝ))⁻¹)
      hinj).symm
  rw [himage]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨n, hn, rfl⟩ := hk
    rw [hFdef, Finset.mem_filter] at hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k _ _
    positivity

/-- Above sum bound (`gD`), by the image `n ↦ n−N`. -/
theorem sum_gD163 (N : ℕ) :
    (∑ n ∈ Finset.Icc 0 (2 * N),
      (if N < n then (((n : ℝ) - (N : ℝ)))⁻¹ else 0))
      ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ := by
  set F := (Finset.Icc 0 (2 * N)).filter (fun n => N < n) with hFdef
  have hsum : (∑ n ∈ Finset.Icc 0 (2 * N),
        (if N < n then (((n : ℝ) - (N : ℝ)))⁻¹ else 0))
      = ∑ n ∈ F, (((n - N : ℕ) : ℝ))⁻¹ := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Nat.cast_sub hn.2.le]
  rw [hsum]
  have hinj : ∀ x ∈ F, ∀ y ∈ F, x - N = y - N → x = y := by
    intro x hx y hy hxy
    rw [hFdef, Finset.mem_filter] at hx hy
    omega
  have himage : (∑ n ∈ F, (((n - N : ℕ) : ℝ))⁻¹)
      = ∑ k ∈ F.image (fun n => n - N), ((k : ℝ))⁻¹ :=
    (Finset.sum_image (g := fun n : ℕ => n - N) (f := fun k : ℕ => ((k : ℝ))⁻¹)
      hinj).symm
  rw [himage]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨n, hn, rfl⟩ := hk
    rw [hFdef, Finset.mem_filter] at hn
    rw [Finset.mem_Icc] at hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k _ _
    positivity

/-- Diagonal sum bound (`gC`). -/
theorem sum_gC163 {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 0 (2 * N),
      (if n = N then ((N : ℝ))⁻¹ else 0))
      ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ := by
  have hsingle : (∑ n ∈ Finset.Icc 0 (2 * N),
        (if n = N then ((N : ℝ))⁻¹ else 0)) = ((N : ℝ))⁻¹ := by
    refine (Finset.sum_eq_single N ?_ ?_).trans ?_
    · intro b _ hb
      exact ite_eq_right hb
    · intro hmem
      exact absurd (Finset.mem_Icc.mpr ⟨Nat.zero_le N, by omega⟩) hmem
    · simp
  rw [hsingle]
  exact Finset.single_le_sum (f := fun k : ℕ => ((k : ℝ))⁻¹)
    (fun k _ => inv_nonneg.mpr (Nat.cast_nonneg k))
    (Finset.mem_Icc.mpr ⟨hN, le_refl N⟩)

/-- Finite-range bound: `∑_{n≤2N} B(n) ≤ 50·N(1+log N)/T` at
`c = 1 + 1/log N`. -/
theorem sum_bound163_fin_le {N : ℕ} {T : ℝ} (hN : 3 ≤ N) (hT : 2 ≤ T) :
    (∑ n ∈ Finset.Icc 0 (2 * N),
      bound163 N (1 + 1 / Real.log (N : ℝ)) T n)
      ≤ 50 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) := by
  set c : ℝ := 1 + 1 / Real.log (N : ℝ) with hcdef
  set K0 : ℝ := 2 * Real.exp 1 * (N : ℝ) / T with hK0def
  have hNposR : (0 : ℝ) < (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hTpos : (0 : ℝ) < T := by linarith [hT]
  have hexp28 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
  have hexpge1 : (1 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp 1
    linarith [h]
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have hexp28' : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact (Real.le_log_iff_exp_le hNposR).mpr (by linarith [hexp28', h3])
  have hlogNpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith [hlogN1]
  have hc1 : 1 < c := by
    rw [hcdef]
    have h : (0 : ℝ) < 1 / Real.log (N : ℝ) := by positivity
    linarith
  have hNc : (N : ℝ) ^ c = Real.exp 1 * (N : ℝ) := by
    have hNpow : (N : ℝ) ^ ((1 : ℝ) / Real.log (N : ℝ)) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hNposR, mul_one_div_cancel hlogNpos.ne']
    rw [hcdef, Real.rpow_add hNposR, Real.rpow_one, hNpow, mul_comm]
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hinvlog2le : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hlog2pos]
    have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    linarith [h2]
  have hK0nn : (0 : ℝ) ≤ K0 := by
    rw [hK0def]
    positivity
  have hHle := sum_inv_Icc_one_le163 N
  have hHnn := sum_inv_Icc_one_nonneg163 N
  -- Pointwise bound on `Icc 0 (2N)`.
  have hpt : ∀ n ∈ Finset.Icc 0 (2 * N), bound163 N c T n
      ≤ K0 * ((if 1 ≤ n ∧ 2 * n ≤ N then (Real.log 2)⁻¹ * ((n : ℝ))⁻¹ else 0)
        + (if N < 2 * n ∧ n < N then 2 * (((N : ℝ) - (n : ℝ)))⁻¹ else 0)
        + (if n = N then ((N : ℝ))⁻¹ else 0)
        + (if N < n then (((n : ℝ) - (N : ℝ)))⁻¹ else 0)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    by_cases hn0 : n = 0
    · subst hn0
      simp [bound163, show (0 : ℕ) ≠ N by omega]
    · have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      by_cases hlt : n < N
      · -- `n < N`
        have hcastlt : (n : ℝ) < (N : ℝ) := by exact_mod_cast hlt
        have hnum : ((N : ℝ) / (n : ℝ)) ^ c ≤ (Real.exp 1 * (N : ℝ)) / (n : ℝ) := by
          have hnleps : (n : ℝ) ≤ (n : ℝ) ^ c := by
            have hh := Real.rpow_le_rpow_of_exponent_le
              (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1) hc1.le
            simpa using hh
          calc ((N : ℝ) / (n : ℝ)) ^ c = ((N : ℝ) ^ c) / ((n : ℝ) ^ c) :=
                Real.div_rpow hNposR.le hnposR.le c
            _ = (Real.exp 1 * (N : ℝ)) / ((n : ℝ) ^ c) := by rw [hNc]
            _ ≤ (Real.exp 1 * (N : ℝ)) / (n : ℝ) :=
                div_le_div_of_nonneg_left
                  (mul_nonneg (Real.exp_pos 1).le hNposR.le) hnposR hnleps
        by_cases h2n : 2 * n ≤ N
        · -- Far below: `2n ≤ N`, use `gA`.
          have hlogge : Real.log 2 ≤ Real.log ((N : ℝ) / (n : ℝ)) := by
            apply Real.log_le_log (by norm_num)
            rw [le_div_iff₀ hnposR]
            have hcast : (2 : ℝ) * (n : ℝ) ≤ (N : ℝ) := by
              have hh : 2 * n ≤ N := h2n
              have hcc : ((2 * n : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hh
              push_cast at hcc
              linarith [hcc]
            linarith [hcast]
          have hstep : bound163 N c T n
              ≤ K0 * ((Real.log 2)⁻¹ * ((n : ℝ))⁻¹) := by
            simp only [bound163, ite_eq_right hn0, ite_eq_left hlt]
            calc 2 * (((N : ℝ) / (n : ℝ)) ^ c / (T * Real.log ((N : ℝ) / (n : ℝ))))
                ≤ 2 * (((Real.exp 1 * (N : ℝ)) / (n : ℝ)) / (T * Real.log 2)) :=
                  mul_le_mul_of_nonneg_left
                    (div_le_div₀ (by positivity) hnum
                      (mul_pos hTpos hlog2pos)
                      (mul_le_mul_of_nonneg_left hlogge hTpos.le)) (by norm_num)
              _ = K0 * ((Real.log 2)⁻¹ * ((n : ℝ))⁻¹) := by
                  rw [hK0def]
                  field_simp [hnposR.ne', hTpos.ne', hlog2pos.ne']
          refine hstep.trans_eq ?_
          rw [ite_eq_left (show (1 ≤ n ∧ 2 * n ≤ N) from ⟨hn1, h2n⟩),
            ite_eq_right (show ¬(N < 2 * n ∧ n < N) by omega),
            ite_eq_right (show n ≠ N by omega), ite_eq_right (show ¬N < n by omega)]
          simp only [add_zero]
        · -- Near below: `N < 2n < 2N`, use `gB`.
          have hN2n : N < 2 * n := by omega
          have hlogge : ((N : ℝ) - (n : ℝ)) / (N : ℝ)
              ≤ Real.log ((N : ℝ) / (n : ℝ)) := by
            have hle := Real.log_le_sub_one_of_pos
              (show (0 : ℝ) < (n : ℝ) / (N : ℝ) by positivity)
            rw [Real.log_div hnposR.ne' hNposR.ne'] at hle
            have heq : ((N : ℝ) - (n : ℝ)) / (N : ℝ)
                = 1 - (n : ℝ) / (N : ℝ) := by
              field_simp [hNposR.ne']
            rw [heq, Real.log_div hNposR.ne' hnposR.ne']
            linarith [hle]
          have hstep : bound163 N c T n
              ≤ K0 * (2 * (((N : ℝ) - (n : ℝ)))⁻¹) := by
            simp only [bound163, ite_eq_right hn0, ite_eq_left hlt]
            have hsubpos : (0 : ℝ) < (N : ℝ) - (n : ℝ) := by linarith [hcastlt]
            have hfac : (N : ℝ) / (2 * (n : ℝ)) ≤ 1 := by
              rw [div_le_one (by positivity)]
              have hcast : (N : ℝ) ≤ 2 * (n : ℝ) := by
                have hh : N ≤ 2 * n := by omega
                have hcc : (N : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hh
                push_cast at hcc
                linarith [hcc]
              linarith [hcast]
            calc 2 * (((N : ℝ) / (n : ℝ)) ^ c / (T * Real.log ((N : ℝ) / (n : ℝ))))
                ≤ 2 * (((Real.exp 1 * (N : ℝ)) / (n : ℝ))
                    / (T * (((N : ℝ) - (n : ℝ)) / (N : ℝ)))) :=
                  mul_le_mul_of_nonneg_left
                    (div_le_div₀ (by positivity) hnum
                      (mul_pos hTpos (div_pos hsubpos hNposR))
                      (mul_le_mul_of_nonneg_left hlogge hTpos.le)) (by norm_num)
              _ = (4 * Real.exp 1 * (N : ℝ) / (T * ((N : ℝ) - (n : ℝ))))
                    * ((N : ℝ) / (2 * (n : ℝ))) := by
                  field_simp [hnposR.ne', hTpos.ne', hsubpos.ne', hNposR.ne']
                  ring
              _ ≤ (4 * Real.exp 1 * (N : ℝ) / (T * ((N : ℝ) - (n : ℝ)))) * 1 :=
                  mul_le_mul_of_nonneg_left hfac (by positivity)
              _ = K0 * (2 * (((N : ℝ) - (n : ℝ)))⁻¹) := by
                  rw [hK0def]
                  field_simp [hTpos.ne', hsubpos.ne']
                  ring
          refine hstep.trans_eq ?_
          rw [ite_eq_right (show ¬(1 ≤ n ∧ 2 * n ≤ N) by omega),
            ite_eq_left (show (N < 2 * n ∧ n < N) from ⟨hN2n, hlt⟩),
            ite_eq_right (show n ≠ N by omega), ite_eq_right (show ¬N < n by omega)]
          simp only [add_zero, zero_add]
      · by_cases hnn : n = N
        · -- Diagonal: `n = N`, use `gC`.
          rw [hnn]
          have hstep : bound163 N c T N ≤ K0 * ((N : ℝ))⁻¹ := by
            simp only [bound163, ite_eq_right (by omega : (N : ℕ) ≠ 0),
              ite_eq_right (lt_irrefl N), ite_true]
            rw [hK0def]
            have heq : (2 * Real.exp 1 * (N : ℝ) / T) * ((N : ℝ))⁻¹
                = (2 * Real.exp 1) / T := by
              field_simp [hNposR.ne', hTpos.ne']
            rw [heq]
            exact div_le_div_of_nonneg_right (by linarith [hexpge1]) hTpos.le
          refine hstep.trans_eq ?_
          simp only [ite_eq_right (show ¬(1 ≤ N ∧ 2 * N ≤ N) by omega),
            ite_eq_right (show ¬(N < 2 * N ∧ N < N) by omega), ite_true,
            ite_eq_right (lt_irrefl N), add_zero, zero_add]
        · -- Above: `N < n ≤ 2N`, use `gD`.
          have hgt : N < n := by omega
          have hcastgt : (N : ℝ) < (n : ℝ) := by exact_mod_cast hgt
          have hstep : bound163 N c T n
              ≤ K0 * (((n : ℝ) - (N : ℝ)))⁻¹ := by
            simp only [bound163, ite_eq_right hn0, ite_eq_right (show ¬n < N by omega),
              ite_eq_right hnn, ite_eq_left hn.2]
            have hvalnn : (0 : ℝ) ≤ (N : ℝ) / (T * ((n : ℝ) - (N : ℝ))) := by
              apply div_nonneg hNposR.le
              apply mul_nonneg hTpos.le
              linarith [hcastgt.le]
            calc 2 * ((N : ℝ) / (T * ((n : ℝ) - (N : ℝ))))
                ≤ (2 * Real.exp 1) * ((N : ℝ) / (T * ((n : ℝ) - (N : ℝ)))) :=
                  mul_le_mul_of_nonneg_right (by linarith [hexpge1]) hvalnn
              _ = K0 * (((n : ℝ) - (N : ℝ)))⁻¹ := by
                  rw [hK0def]
                  field_simp [hTpos.ne', (sub_pos.mpr hcastgt).ne']
          refine hstep.trans_eq ?_
          simp only [ite_eq_right (show ¬(1 ≤ n ∧ 2 * n ≤ N) by omega),
            ite_eq_right (show ¬(N < 2 * n ∧ n < N) by omega),
            ite_eq_right (show n ≠ N by omega), ite_eq_left hgt, add_zero, zero_add]
  -- Assemble the finite sum.
  calc (∑ n ∈ Finset.Icc 0 (2 * N), bound163 N c T n)
      ≤ ∑ n ∈ Finset.Icc 0 (2 * N),
          K0 * ((if 1 ≤ n ∧ 2 * n ≤ N then (Real.log 2)⁻¹ * ((n : ℝ))⁻¹ else 0)
            + (if N < 2 * n ∧ n < N then 2 * (((N : ℝ) - (n : ℝ)))⁻¹ else 0)
            + (if n = N then ((N : ℝ))⁻¹ else 0)
            + (if N < n then (((n : ℝ) - (N : ℝ)))⁻¹ else 0)) :=
        Finset.sum_le_sum hpt
    _ = K0 * ((∑ n ∈ Finset.Icc 0 (2 * N),
            (if 1 ≤ n ∧ 2 * n ≤ N then (Real.log 2)⁻¹ * ((n : ℝ))⁻¹ else 0))
          + (∑ n ∈ Finset.Icc 0 (2 * N),
            (if N < 2 * n ∧ n < N then 2 * (((N : ℝ) - (n : ℝ)))⁻¹ else 0))
          + (∑ n ∈ Finset.Icc 0 (2 * N),
            (if n = N then ((N : ℝ))⁻¹ else 0))
          + (∑ n ∈ Finset.Icc 0 (2 * N),
            (if N < n then (((n : ℝ) - (N : ℝ)))⁻¹ else 0))) := by
        rw [← Finset.mul_sum]
        simp only [Finset.sum_add_distrib]
    _ ≤ K0 * ((Real.log 2)⁻¹ * (∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹)
          + 2 * (∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹)
          + (∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹)
          + (∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (add_le_add (sum_gA163 N) (sum_gB163 N))
            (sum_gC163 (by omega))) (sum_gD163 N)) hK0nn
    _ ≤ K0 * (((Real.log 2)⁻¹ + 4) * (1 + Real.log (N : ℝ))) := by
        have heqH : (Real.log 2)⁻¹ * (∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹)
            + 2 * (∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹)
            + (∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹)
            + (∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹)
            = ((Real.log 2)⁻¹ + 4) * (∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹) := by
          ring
        rw [heqH]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hHle (by positivity)) hK0nn
    _ ≤ 50 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) := by
        have hcoeffnn : (0 : ℝ) ≤ (Real.log 2)⁻¹ + 4 := by positivity
        have hcoeffle : (Real.log 2)⁻¹ + 4 ≤ 6 := by linarith [hinvlog2le]
        have h2ec : 2 * Real.exp 1 * ((Real.log 2)⁻¹ + 4) ≤ 50 := by
          calc 2 * Real.exp 1 * ((Real.log 2)⁻¹ + 4)
              ≤ (2 * 2.8) * 6 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp28.le (by norm_num))
                  hcoeffle hcoeffnn (by norm_num)
            _ ≤ 50 := by norm_num
        calc K0 * (((Real.log 2)⁻¹ + 4) * (1 + Real.log (N : ℝ)))
            = (2 * Real.exp 1 * ((Real.log 2)⁻¹ + 4))
              * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) := by
              rw [hK0def]
              field_simp [hTpos.ne']
          _ ≤ 50 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) :=
              mul_le_mul_of_nonneg_right h2ec
                (div_nonneg (mul_nonneg hNposR.le (by linarith [hlogN1])) hTpos.le)

/-- Tail bound: `∑'_{n>2N} B(n) ≤ 50·N(1+log N)/T` at `c = 1+1/log N`,
by the integral test (`∫_{2N}^∞ x^{−c} dx = (2N)^{1−c}/(c−1) ≤ log N`). -/
theorem tsum_tail_bound163_le {N : ℕ} {T : ℝ} (hN : 3 ≤ N) (hT : 2 ≤ T) :
    (∑' n, (if 2 * N < n
      then bound163 N (1 + 1 / Real.log (N : ℝ)) T n else 0))
      ≤ 50 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) := by
  set c : ℝ := 1 + 1 / Real.log (N : ℝ) with hcdef
  set Ctail : ℝ := 2 * ((N : ℝ) ^ c / (T * Real.log 2)) with hCtaildef
  have hNposR : (0 : ℝ) < (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hTpos : (0 : ℝ) < T := by linarith [hT]
  have hexp28 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.le_log_iff_exp_le hNposR).mpr (by
      have hexp28' : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [hexp28', h3])
  have hlogNpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith [hlogN1]
  have hc1 : 1 < c := by
    rw [hcdef]
    have h : (0 : ℝ) < 1 / Real.log (N : ℝ) := by positivity
    linarith
  have hNc : (N : ℝ) ^ c = Real.exp 1 * (N : ℝ) := by
    have hNpow : (N : ℝ) ^ ((1 : ℝ) / Real.log (N : ℝ)) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hNposR, mul_one_div_cancel hlogNpos.ne']
    rw [hcdef, Real.rpow_add hNposR, Real.rpow_one, hNpow, mul_comm]
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hinvlog2le : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hlog2pos]
    have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    linarith [h2]
  have hCtailnn : (0 : ℝ) ≤ Ctail := by
    rw [hCtaildef]
    positivity
  have hsumm_rpow : Summable (fun n : ℕ => ((n : ℝ) ^ c)⁻¹) := by
    have h := (Real.summable_one_div_nat_rpow).mpr hc1
    simpa [one_div] using h
  have hsumm_h : Summable (fun n : ℕ => Ctail * (((n : ℝ) ^ c))⁻¹) :=
    hsumm_rpow.mul_left Ctail
  have htail_summable :
      Summable (fun n : ℕ => if 2 * N < n then bound163 N c T n else 0) :=
    summable_tail_bound163 hN hc1 hTpos
  have hpoint : ∀ n : ℕ, (if 2 * N < n then bound163 N c T n else 0)
      ≤ Ctail * (((n : ℝ) ^ c))⁻¹ := by
    intro n
    by_cases hn : 2 * N < n
    · have hnposR : (0 : ℝ) < (n : ℝ) := by
        have : (0 : ℕ) < n := by omega
        exact_mod_cast this
      have heq : bound163 N c T n = Ctail * (((n : ℝ) ^ c))⁻¹ := by
        simp only [bound163, ite_eq_right (by omega : n ≠ 0),
          ite_eq_right (show ¬n < N by omega), ite_eq_right (by omega : n ≠ N),
          ite_eq_right (show ¬n ≤ 2 * N by omega)]
        rw [hCtaildef, Real.div_rpow hNposR.le hnposR.le, div_eq_mul_inv,
          div_eq_mul_inv, div_eq_mul_inv]
        ring
      rw [ite_eq_left hn, heq]
    · rw [ite_eq_right hn]
      exact mul_nonneg hCtailnn (inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _))
  -- Reindex the tail and apply the integral test.
  have h2NposR : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by
    have hh : (0 : ℕ) < 2 * N := by omega
    exact_mod_cast hh
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-c)) (Set.Ici (((2 * N : ℕ) : ℝ))) := by
    intro x hx y hy hxy
    rw [Set.mem_Ici] at hx hy
    exact Real.rpow_le_rpow_of_nonpos (h2NposR.trans_le hx) hxy (by linarith [hc1])
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-c)) (Set.Ioi (((2 * N : ℕ) : ℝ))) :=
    integrableOn_Ioi_rpow_of_lt (by linarith [hc1]) h2NposR
  have hnonneg : ∀ t ∈ Set.Ioi (((2 * N : ℕ) : ℝ)), (0 : ℝ) ≤ t ^ (-c) :=
    fun t ht => Real.rpow_nonneg (h2NposR.trans ht).le _
  have hint_le := hanti.tsum_comp_add_le_integral (2 * N) hint hnonneg
  -- The integral value.
  have hintval : (∫ x : ℝ in Set.Ioi (((2 * N : ℕ) : ℝ)), x ^ (-c))
      ≤ Real.log (N : ℝ) := by
    have hval := integral_Ioi_rpow_of_lt (a := (-c)) (c := (((2 * N : ℕ) : ℝ)))
      (by linarith [hc1]) h2NposR
    rw [hval]
    have hXle : (((2 * N : ℕ) : ℝ)) ^ (1 - c) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos _ (by linarith [hc1])
      have hh : (1 : ℕ) ≤ 2 * N := by omega
      exact_mod_cast hh
    have hcm1 : c - 1 = (Real.log (N : ℝ))⁻¹ := by
      rw [hcdef]
      field_simp [hlogNpos.ne']
      ring
    have hge : (0 : ℝ) ≤ c - 1 := by linarith [hc1]
    calc -(((2 * N : ℕ) : ℝ)) ^ (-c + 1) / (-c + 1)
        = (((2 * N : ℕ) : ℝ)) ^ (1 - c) / (c - 1) := by
          rw [show (-c + 1) = 1 - c by ring, show (1 - c) = -(c - 1) by ring,
            neg_div_neg_eq]
      _ ≤ 1 / (c - 1) := div_le_div_of_nonneg_right hXle hge
      _ = Real.log (N : ℝ) := by
          rw [hcm1, one_div, inv_inv]
  -- Assemble.
  have hreindex : (∑' n, (if 2 * N < n then bound163 N c T n else 0))
      = ∑' k, (if 2 * N < k + (2 * N + 1) then bound163 N c T (k + (2 * N + 1)) else 0) := by
    have hsplit := htail_summable.sum_add_tsum_nat_add (2 * N + 1)
    have hfin0 : (∑ i ∈ Finset.range (2 * N + 1),
        (if 2 * N < i then bound163 N c T i else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [ite_eq_right (by omega : ¬2 * N < i)]
    rw [hfin0, zero_add] at hsplit
    linarith [hsplit]
  calc (∑' n, (if 2 * N < n then bound163 N c T n else 0))
      = ∑' k, (if 2 * N < k + (2 * N + 1) then bound163 N c T (k + (2 * N + 1)) else 0) :=
        hreindex
    _ ≤ ∑' k, Ctail * (((k + (2 * N + 1) : ℕ) : ℝ) ^ c)⁻¹ :=
        ((summable_nat_add_iff (2 * N + 1)).mpr htail_summable).tsum_le_tsum
          (fun k => hpoint (k + (2 * N + 1)))
          ((summable_nat_add_iff (2 * N + 1)).mpr hsumm_h)
    _ = Ctail * ∑' k, (((k + (2 * N + 1) : ℕ) : ℝ)) ^ (-c) := by
        rw [tsum_mul_left]
        congr 1
        apply tsum_congr
        intro k
        rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (((k + (2 * N + 1) : ℕ) : ℝ)))]
    _ ≤ Ctail * Real.log (N : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hCtailnn
        have hcast : ∀ k : ℕ, (((k + (2 * N + 1) : ℕ) : ℝ))
            = (((k + 2 * N + 1 : ℕ) : ℝ)) := by
          intro k
          norm_cast
        have htsum_eq : (∑' k, (((k + (2 * N + 1) : ℕ) : ℝ)) ^ (-c))
            = ∑' k, (((k + 2 * N + 1 : ℕ) : ℝ)) ^ (-c) :=
          tsum_congr (fun k => by rw [hcast k])
        rw [htsum_eq]
        exact hint_le.trans hintval
    _ ≤ 50 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) := by
        have hcoef : 2 * Real.exp 1 * (Real.log 2)⁻¹ ≤ 20 := by
          calc 2 * Real.exp 1 * (Real.log 2)⁻¹
              ≤ (2 * 2.8) * 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp28.le (by norm_num))
                  hinvlog2le (inv_nonneg.mpr hlog2pos.le) (by norm_num)
            _ ≤ 20 := by norm_num
        have hfrac : (N : ℝ) * Real.log (N : ℝ) / T
            ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) / T :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [hlogNpos]) hNposR.le) hTpos.le
        have hfracnn : (0 : ℝ) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) / T :=
          div_nonneg (mul_nonneg hNposR.le (by linarith [hlogN1])) hTpos.le
        calc Ctail * Real.log (N : ℝ)
            = (2 * Real.exp 1 * (Real.log 2)⁻¹)
              * ((N : ℝ) * Real.log (N : ℝ) / T) := by
              rw [hCtaildef, hNc]
              field_simp [hTpos.ne', hlog2pos.ne']
          _ ≤ 20 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) :=
              mul_le_mul hcoef hfrac
                (div_nonneg (mul_nonneg hNposR.le hlogNpos.le) hTpos.le)
                (by norm_num)
          _ ≤ 50 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) :=
              mul_le_mul_of_nonneg_right (by norm_num) hfracnn

/-- Total bound: `∑' B(n) ≤ 100·N(1+log N)/T` at `c = 1+1/log N`. -/
theorem tsum_bound163_le {N : ℕ} {T : ℝ} (hN : 3 ≤ N) (hT : 2 ≤ T) :
    (∑' n, bound163 N (1 + 1 / Real.log (N : ℝ)) T n)
      ≤ 100 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) := by
  set c : ℝ := 1 + 1 / Real.log (N : ℝ) with hcdef
  have hTpos : (0 : ℝ) < T := by linarith [hT]
  have hc1 : 1 < c := by
    rw [hcdef]
    have hNposR : (0 : ℝ) < (N : ℝ) := by
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) :=
      (Real.le_log_iff_exp_le hNposR).mpr (by
        have hexp28' : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
        have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith [hexp28', h3])
    have h : (0 : ℝ) < 1 / Real.log (N : ℝ) := by
      apply div_pos (by norm_num)
      linarith [hlogN1]
    linarith
  have hfin_summable : Summable (fun n : ℕ =>
      if n ≤ 2 * N then bound163 N c T n else 0) := by
    apply summable_of_ne_finset_zero (s := Finset.Icc 0 (2 * N))
    intro n hn
    rw [ite_eq_right]
    simp only [Finset.mem_Icc] at hn
    omega
  have htail_summable :
      Summable (fun n : ℕ => if 2 * N < n then bound163 N c T n else 0) :=
    summable_tail_bound163 hN hc1 hTpos
  have heq : bound163 N c T
      = (fun n : ℕ => (if n ≤ 2 * N then bound163 N c T n else 0)
        + (if 2 * N < n then bound163 N c T n else 0)) := by
    funext n
    by_cases h : n ≤ 2 * N
    · simp [h, show ¬2 * N < n by omega]
    · simp [h, show 2 * N < n by omega]
  have hfin_tsum : (∑' n, (if n ≤ 2 * N then bound163 N c T n else 0))
      = ∑ n ∈ Finset.Icc 0 (2 * N), bound163 N c T n := by
    rw [tsum_eq_sum]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mem_Icc] at hn
      rw [ite_eq_left hn.2]
    · intro n hn
      rw [ite_eq_right]
      simp only [Finset.mem_Icc] at hn
      omega
  have hfin_le : (∑' n, (if n ≤ 2 * N then bound163 N c T n else 0))
      ≤ 50 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) := by
    rw [hfin_tsum]
    have h := sum_bound163_fin_le hN hT
    rw [← hcdef] at h
    exact h
  have htail_le : (∑' n, (if 2 * N < n then bound163 N c T n else 0))
      ≤ 50 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) := by
    have h := tsum_tail_bound163_le hN hT
    rw [← hcdef] at h
    exact h
  calc (∑' n, bound163 N c T n)
      = ∑' n, ((if n ≤ 2 * N then bound163 N c T n else 0)
          + (if 2 * N < n then bound163 N c T n else 0)) :=
        tsum_congr (fun n => congrFun heq n)
    _ = (∑' n, (if n ≤ 2 * N then bound163 N c T n else 0))
        + (∑' n, (if 2 * N < n then bound163 N c T n else 0)) :=
        hfin_summable.tsum_add htail_summable
    _ ≤ 50 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T)
        + 50 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) :=
        add_le_add hfin_le htail_le
    _ = 100 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) := by ring

/-- **Corrected truncated Perron formula for `μ`** (main term
`M(N) − μ(N)/2`, the `1/2` being the jump contribution at `n = N`):
for `N ≥ 3`, `T ≥ 2`, `c = 1+1/log N`,
`‖(M(N) − μ(N)/2) − (2π)⁻¹∫_{−T}^{T} N^{c+it}/((c+it)ζ(c+it)) dt‖
 ≤ 100·N(1+log N)/T`. -/
theorem perron_corrected163 {N : ℕ} {T : ℝ} (hN : 3 ≤ N) (hT : 2 ≤ T) :
    ‖(((mertensReal N - muReal N / 2 : ℝ)) : ℂ)
      - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ t in (-T)..T,
        perronIntegrand157 (N : ℝ)
          (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ 100 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) := by
  set c : ℝ := 1 + 1 / Real.log (N : ℝ) with hcdef
  have hNposR : (0 : ℝ) < (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hNpos : 0 < N := by omega
  have hTpos : (0 : ℝ) < T := by linarith [hT]
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.le_log_iff_exp_le hNposR).mpr (by
      have hexp28 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [hexp28, h3])
  have hlogNpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith [hlogN1]
  have hc1 : 1 < c := by
    rw [hcdef]
    have h : (0 : ℝ) < 1 / Real.log (N : ℝ) := by positivity
    linarith
  have hc2 : c ≤ 2 := by
    rw [hcdef]
    have h1log : (1 : ℝ) / Real.log (N : ℝ) ≤ 1 := by
      rw [div_le_one hlogNpos]
      exact hlogN1
    linarith
  have hinterchange := perron_integral_eq_tsum163 (c := c) hNpos hc1 hTpos
  have htarget_tsum := tsum_target163 (N := N) (by omega)
  have herr_norm_summable :
      Summable (fun n => ‖muC163 n * kernel163 ((N : ℝ) / (n : ℝ)) c T
        - target163 N n‖) :=
    (summable_bound163 hN hc1 hTpos).of_nonneg_of_le
      (fun n => norm_nonneg _)
      (fun n => norm_err163_le hN hc1 hc2 hT n)
  have herr_summable :
      Summable (fun n => muC163 n * kernel163 ((N : ℝ) / (n : ℝ)) c T
        - target163 N n) :=
    herr_norm_summable.of_norm
  have hmuK_summable :
      Summable (fun n => muC163 n * kernel163 ((N : ℝ) / (n : ℝ)) c T) := by
    have h := herr_summable.add (summable_target163 N)
    refine h.congr (fun n => ?_)
    simp
  have hdiff_tsum :
      (∑' n, (muC163 n * kernel163 ((N : ℝ) / (n : ℝ)) c T - target163 N n))
        = (∑' n, muC163 n * kernel163 ((N : ℝ) / (n : ℝ)) c T)
          - (∑' n, target163 N n) :=
    hmuK_summable.tsum_sub (summable_target163 N)
  have heqnorm : ‖(((mertensReal N - muReal N / 2 : ℝ)) : ℂ)
        - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ t in (-T)..T,
          perronIntegrand157 (N : ℝ) ((c : ℂ) + (t : ℂ) * Complex.I))‖
      = ‖∑' n, (muC163 n * kernel163 ((N : ℝ) / (n : ℝ)) c T
          - target163 N n)‖ := by
    rw [← htarget_tsum, hinterchange]
    have hneg : (∑' n, target163 N n)
          - (∑' n, muC163 n * kernel163 ((N : ℝ) / (n : ℝ)) c T)
        = -(∑' n, (muC163 n * kernel163 ((N : ℝ) / (n : ℝ)) c T
            - target163 N n)) := by
      rw [hdiff_tsum]
      ring
    rw [hneg, norm_neg]
  rw [heqnorm]
  calc ‖∑' n, (muC163 n * kernel163 ((N : ℝ) / (n : ℝ)) c T - target163 N n)‖
      ≤ ∑' n, ‖muC163 n * kernel163 ((N : ℝ) / (n : ℝ)) c T - target163 N n‖ :=
        norm_tsum_le_tsum_norm herr_norm_summable
    _ ≤ ∑' n, bound163 N c T n :=
        herr_norm_summable.tsum_le_tsum
          (fun n => norm_err163_le hN hc1 hc2 hT n)
          (summable_bound163 hN hc1 hTpos)
    _ ≤ 100 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) := by
        have h := tsum_bound163_le hN hT
        rw [← hcdef] at h
        exact h

/-- Möbius values at `1, 2, 3` for the refutation. -/
theorem mertensReal_three : mertensReal 3 = -1 := by
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [mertensReal, hIcc]
  simp [Finset.sum_insert,
    ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 2),
    ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 3)]

theorem muReal_three : muReal 3 = -1 := by
  simp [muReal, ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 3)]

/-- **Refutation: `PerronHyp157 Cp` is false for every `Cp`.**
At `N = 3`, `μ(3) = −1`, `M(3) = −1`; the corrected Perron formula
forces the integral to `M(3) − μ(3)/2 = −1/2` as `T → ∞`, at
distance `1/2` from `M(3)`, while the stated error
`Cp·3(1+log 3)/T → 0`. For large `T` this is a contradiction. -/
theorem not_perronHyp157 {Cp : ℝ} : ¬PerronHyp157 Cp := by
  intro hP
  obtain ⟨T, hTgt⟩ : ∃ T : ℝ,
      max 2 (24 * (3 * (1 + Real.log (3 : ℝ))) * (|Cp| + 100)) < T :=
    exists_gt _
  have hT2 : (2 : ℝ) ≤ T :=
    (le_max_left _ _).trans hTgt.le
  have hTpos : (0 : ℝ) < T := by linarith [hT2]
  have hApos : (0 : ℝ) < 3 * (1 + Real.log (3 : ℝ)) := by
    have hlog3 : (0 : ℝ) < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    positivity
  have hTgt2 : 24 * (3 * (1 + Real.log (3 : ℝ))) * (|Cp| + 100) < T :=
    (le_max_right _ _).trans_lt hTgt
  have hsmall1 : |Cp| * (3 * (1 + Real.log (3 : ℝ))) / T < 1 / 8 := by
    rw [div_lt_iff₀ hTpos]
    nlinarith [hTgt2, mul_nonneg hApos.le (abs_nonneg Cp), hApos, abs_nonneg Cp]
  have hsmall2 : 100 * (3 * (1 + Real.log (3 : ℝ))) / T < 1 / 8 := by
    rw [div_lt_iff₀ hTpos]
    nlinarith [hTgt2, hApos, abs_nonneg Cp]
  have hcorr := perron_corrected163 (N := 3) (T := T) (by norm_num) hT2
  have hPerr := hP 3 T (by norm_num) hT2
  have hmain : (((mertensReal 3 - muReal 3 / 2 : ℝ)) : ℂ)
      = (((-1 / 2 : ℝ)) : ℂ) := by
    rw [mertensReal_three, muReal_three]
    norm_num
  rw [hmain] at hcorr
  rw [mertensReal_three] at hPerr
  set I : ℂ := (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ t in (-T)..T,
    perronIntegrand157 ((3 : ℕ) : ℝ)
      (((1 + 1 / Real.log ((3 : ℕ) : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) with hIdef
  have htri : ‖((((-1 : ℝ)) : ℂ) - I) - ((((-1 / 2 : ℝ)) : ℂ) - I)‖
      ≤ ‖(((-1 : ℝ)) : ℂ) - I‖ + ‖((((-1 / 2 : ℝ)) : ℂ) - I)‖ :=
    norm_sub_le _ _
  have hdiffnorm : ‖((((-1 : ℝ)) : ℂ) - I) - ((((-1 / 2 : ℝ)) : ℂ) - I)‖
      = 1 / 2 := by
    have heq : (((-1 : ℝ) : ℂ) - I) - ((((-1 / 2 : ℝ) : ℂ)) - I)
        = (((-1 / 2 : ℝ)) : ℂ) := by
      push_cast
      ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hdiffnorm] at htri
  have hPerr' : ‖(((-1 : ℝ)) : ℂ) - I‖ ≤ |Cp| * (3 * (1 + Real.log (3 : ℝ))) / T := by
    refine hPerr.trans ?_
    have hle : Cp * ((3 : ℕ) : ℝ) * (1 + Real.log ((3 : ℕ) : ℝ))
        ≤ |Cp| * (3 * (1 + Real.log (3 : ℝ))) := by
      have hcast : (((3 : ℕ) : ℝ)) = (3 : ℝ) := by norm_cast
      rw [hcast]
      calc Cp * 3 * (1 + Real.log (3 : ℝ))
          = Cp * (3 * (1 + Real.log (3 : ℝ))) := by ring
        _ ≤ |Cp| * (3 * (1 + Real.log (3 : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_abs_self Cp) hApos.le
    exact div_le_div_of_nonneg_right hle hTpos.le
  have hcorr' : ‖((((-1 / 2 : ℝ)) : ℂ) - I)‖ < 1 / 8 := by
    refine hcorr.trans_lt ?_
    have heq : (100 : ℝ) * (((3 : ℕ) : ℝ) * (1 + Real.log ((3 : ℕ) : ℝ)) / T)
        = 100 * (3 * (1 + Real.log (3 : ℝ))) / T := by
      norm_cast
      ring
    rw [heq]
    exact hsmall2
  linarith [htri, hPerr', hsmall1, hcorr']

/-- **Contour-shift assembly with the corrected Perron formula**
(Phase 162's `mertensReal_abs_le_contourErr162` with `PerronHyp157`
replaced by `perron_corrected163`; the extra `‖μ(N)/2‖ ≤ 1/2` is
the only change): `|M(N)| ≤ contourErr161 Cd2 K K0 100 N T + 1/2`
for `N ≥ 3`, `T ≥ T0`, `T ≥ 2`. -/
theorem mertensReal_abs_le_contourErr163 {Cd2 K K0 T0 : ℝ} (hCd2 : 1 ≤ Cd2)
    (hK : 0 < K) (hK0 : 0 ≤ K0)
    (hζ : ZetaInvBoundHyp160 Cd2 K 4)
    (hsmall : ∀ T : ℝ, T0 ≤ T → ∀ s : ℂ, 1 - delta159 Cd2 T ≤ s.re →
      s.re ≤ 2 → |s.im| < 2 → riemannZeta s ≠ 0 ∧ ‖invZeta s‖ ≤ K0)
    {N : ℕ} (hN : 3 ≤ N) {T : ℝ} (hT0T : T0 ≤ T) (hT : 2 ≤ T) :
    |mertensReal N| ≤ contourErr161 Cd2 K K0 100 N T + 1 / 2 := by
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd2
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h3 : (0 : ℝ) < 3 := by norm_num
    have h3N : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith [hN3r]
  have hexp28 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.le_log_iff_exp_le hNpos).mpr (by linarith [hexp28, hN3r])
  have hlogNpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith [hlogN1]
  have hc1 : (1 : ℝ) < 1 + 1 / Real.log (N : ℝ) := by
    have h : (0 : ℝ) < 1 / Real.log (N : ℝ) := by positivity
    linarith
  have hc2 : 1 + 1 / Real.log (N : ℝ) ≤ 2 := by
    have h1log : (1 : ℝ) / Real.log (N : ℝ) ≤ 1 := by
      rw [div_le_one hlogNpos]
      exact hlogN1
    linarith
  have hδle : delta159 Cd2 T ≤ 1 / 4 := delta159_le_quarter hCd2 hT
  have hδpos : 0 < delta159 Cd2 T := width159_pos hCd2pos
  have hσ0ge : (3 : ℝ) / 4 ≤ 1 - delta159 Cd2 T := by linarith [hδle]
  have hσ0pos : (0 : ℝ) < 1 - delta159 Cd2 T := by linarith [hσ0ge]
  have hσcle : 1 - delta159 Cd2 T ≤ 1 + 1 / Real.log (N : ℝ) := by linarith [hc1, hσ0ge]
  have hKTnn : (0 : ℝ) ≤ KT161 K K0 T := KT161_nonneg hK0
  -- Rectangle facts: split at `|Im s| = 2`.
  have hrectfacts : ∀ s : ℂ, 1 - delta159 Cd2 T ≤ s.re →
      s.re ≤ 1 + 1 / Real.log (N : ℝ) → |s.im| ≤ T →
      riemannZeta s ≠ 0 ∧ ‖invZeta s‖ ≤ KT161 K K0 T := by
    intro s hre1 hre2 him
    have hmono : delta159 Cd2 T ≤ width159 Cd2 s.im :=
      delta159_le_width159 hCd2pos (by linarith) him
    have hge : 1 - width159 Cd2 s.im ≤ s.re := by linarith [hmono, hre1]
    have hre2' : s.re ≤ 2 := by linarith [hre2, hc2]
    by_cases hs2 : 2 ≤ |s.im|
    · obtain ⟨hzne, hbound⟩ := hζ s hs2 hge hre2'
      refine ⟨hzne, hbound.trans ?_⟩
      have hpowle : (|s.im| + 2) ^ ((15 : ℝ) / 32) ≤ (T + 2) ^ ((15 : ℝ) / 32) :=
        Real.rpow_le_rpow (by linarith [abs_nonneg s.im]) (by linarith [him])
          (by norm_num)
      have hlogle : Real.log (|s.im| + 2) ≤ Real.log (T + 2) :=
        Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith [him])
      have hbase1 : (0 : ℝ) ≤ 4 + Real.log (|s.im| + 2) := by
        have h := Real.log_nonneg (show (1 : ℝ) ≤ |s.im| + 2 by
          linarith [abs_nonneg s.im])
        linarith
      have hbase2 : 4 + Real.log (|s.im| + 2) ≤ 4 + Real.log (T + 2) := by
        linarith [hlogle]
      have hlogpowle : (4 + Real.log (|s.im| + 2)) ^ ((4 : ℝ))
          ≤ (4 + Real.log (T + 2)) ^ ((4 : ℝ)) :=
        Real.rpow_le_rpow hbase1 hbase2 (by norm_num)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hpowle hK.le) hlogpowle
        (Real.rpow_nonneg hbase1 _) (mul_nonneg hK.le
          (Real.rpow_nonneg (by linarith [abs_nonneg s.im]) _))).trans
        le_KT161_right
    · obtain ⟨hzne, hbound⟩ := hsmall T hT0T s hre1 hre2' (not_le.mp hs2)
      exact ⟨hzne, hbound.trans le_KT161_left⟩
  -- Rectangle contour identity.
  have hrectnorm := norm_integral_perronIntegrand157_c_le (x := (N : ℝ))
    (σ0 := 1 - delta159 Cd2 T) (c := 1 + 1 / Real.log (N : ℝ)) (T := T)
    hNpos hσ0pos hσcle (by linarith)
    (fun s h1 h2 h3 => (hrectfacts s h1 h2 h3).1)
  -- Vertical segment bound.
  have hvert := norm_integral_perronIntegrand157_vertical_le (x := (N : ℝ))
    (σ0 := 1 - delta159 Cd2 T) (T := T) (K := KT161 K K0 T)
    hNpos hσ0pos (by linarith) hKTnn (fun y hy => by
      have h := (hrectfacts (((1 - delta159 Cd2 T : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
          Complex.ofReal_im, neg_zero, add_zero]; exact le_rfl)
        (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
          Complex.ofReal_im, neg_zero, add_zero]; exact hσcle)
        (by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
          Complex.ofReal_re, zero_add]; exact hy))
      exact h.2)
  -- Horizontal segment bounds, converted with `N^{1+1/log N} = e·N`.
  have hNcval : (N : ℝ) ^ (1 + 1 / Real.log (N : ℝ)) = Real.exp 1 * (N : ℝ) := by
    have hNpow : (N : ℝ) ^ ((1 : ℝ) / Real.log (N : ℝ)) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hNpos, mul_one_div_cancel hlogNpos.ne']
    rw [Real.rpow_add hNpos, Real.rpow_one, hNpow, mul_comm]
  have hHbound : ∀ t0 : ℝ, |t0| = T →
      ‖∫ u in (1 - delta159 Cd2 T)..(1 + 1 / Real.log (N : ℝ)),
        perronIntegrand157 (N : ℝ) ((u : ℂ) + (t0 : ℂ) * Complex.I)‖
        ≤ 2 * (Real.exp 1 * (N : ℝ) * (KT161 K K0 T) / T) := by
    intro t0 ht0
    have h := norm_integral_perronIntegrand157_horizontal_le (x := (N : ℝ))
      (σ0 := 1 - delta159 Cd2 T) (c := 1 + 1 / Real.log (N : ℝ)) (T := T) (t0 := t0)
      (K := KT161 K K0 T)
      hN1 hσcle (by linarith) ht0 hKTnn (fun u hu => by
        have h := (hrectfacts ((u : ℂ) + (t0 : ℂ) * Complex.I)
          (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
            Complex.ofReal_im, neg_zero, add_zero]; exact hu.1)
          (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
            Complex.ofReal_im, neg_zero, add_zero]; exact hu.2)
          (by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
            Complex.ofReal_re, zero_add]; exact le_of_eq ht0))
        exact h.2)
    rw [hNcval] at h
    refine h.trans ?_
    have hlen : (1 + 1 / Real.log (N : ℝ)) - (1 - delta159 Cd2 T) ≤ 2 := by
      linarith [hc2, hσ0ge]
    have hnn : (0 : ℝ) ≤ Real.exp 1 * (N : ℝ) * (KT161 K K0 T) / T := by
      positivity
    calc ((1 + 1 / Real.log (N : ℝ)) - (1 - delta159 Cd2 T))
          * (Real.exp 1 * (N : ℝ) * (KT161 K K0 T) / T)
        ≤ 2 * (Real.exp 1 * (N : ℝ) * (KT161 K K0 T) / T) :=
          mul_le_mul_of_nonneg_right hlen hnn
      _ = 2 * (Real.exp 1 * (N : ℝ) * (KT161 K K0 T) / T) := rfl
  have hhlow := hHbound (-T) (by rw [abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)])
  have hhigh := hHbound T (abs_of_nonneg (by linarith : (0 : ℝ) ≤ T))
  -- Corrected Perron input and triangle inequality.
  have hPerron : ‖(mertensReal N : ℂ) - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
        perronIntegrand157 (N : ℝ)
          (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
      ≤ 100 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) + 1 / 2 := by
    have hcorr := perron_corrected163 hN hT
    have hmuHalf : ‖(((muReal N / 2 : ℝ)) : ℂ)‖ ≤ 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
      have h2 : |(2 : ℝ)| = 2 := by norm_num
      rw [h2]
      have h := abs_muReal_le_one N
      linarith [h]
    have heq : (mertensReal N : ℂ) - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
          perronIntegrand157 (N : ℝ)
            (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)
        = ((((mertensReal N - muReal N / 2 : ℝ)) : ℂ)
            - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
              perronIntegrand157 (N : ℝ)
                (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I))
          + (((muReal N / 2 : ℝ)) : ℂ) := by
      push_cast
      ring
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add hcorr hmuHalf)
  have hnormP : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
        perronIntegrand157 (N : ℝ)
          (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
      = (2 * Real.pi)⁻¹ * ‖∫ y in (-T)..T,
        perronIntegrand157 (N : ℝ)
          (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)]
  have hMnorm : ‖(mertensReal N : ℂ)‖
      ≤ (2 * Real.pi)⁻¹ * ‖∫ y in (-T)..T,
          perronIntegrand157 (N : ℝ)
            (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
        + (100 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) + 1 / 2) := by
    calc ‖(mertensReal N : ℂ)‖
        = ‖((mertensReal N : ℂ) - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I))
          + (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖(mertensReal N : ℂ) - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
          + ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖ :=
          norm_add_le _ _
      _ ≤ (100 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) + 1 / 2)
          + (2 * Real.pi)⁻¹ * ‖∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖ := by
          rw [hnormP]
          exact add_le_add hPerron le_rfl
      _ = (2 * Real.pi)⁻¹ * ‖∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
          + (100 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) + 1 / 2) := by ring
  have hMabs : ‖(mertensReal N : ℂ)‖ = |mertensReal N| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  show |mertensReal N| ≤ contourErr161 Cd2 K K0 100 N T + 1 / 2
  rw [contourErr161]
  rw [← hMabs]
  have hπnn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hscale1 := mul_le_mul_of_nonneg_left hrectnorm hπnn
  calc ‖(mertensReal N : ℂ)‖
      ≤ (2 * Real.pi)⁻¹ * ‖∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
          + (100 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) + 1 / 2) := hMnorm
    _ ≤ (2 * Real.pi)⁻¹ * (‖∫ y in (-T)..T,
              perronIntegrand157 (N : ℝ)
                (↑(1 - delta159 Cd2 T) + (y : ℂ) * Complex.I)‖
            + ‖∫ u in (1 - delta159 Cd2 T)..(1 + 1 / Real.log (N : ℝ)),
                perronIntegrand157 (N : ℝ) ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖
            + ‖∫ u in (1 - delta159 Cd2 T)..(1 + 1 / Real.log (N : ℝ)),
                perronIntegrand157 (N : ℝ) ((u : ℂ) + (T : ℂ) * Complex.I)‖)
          + (100 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) + 1 / 2) :=
        add_le_add hscale1 le_rfl
    _ ≤ (2 * Real.pi)⁻¹ * (2 * T * ((N : ℝ) ^ (1 - delta159 Cd2 T)
              * KT161 K K0 T / (1 - delta159 Cd2 T))
            + 4 * (Real.exp 1 * (N : ℝ) * KT161 K K0 T / T))
          + (100 * ((N : ℝ) * (1 + Real.log (N : ℝ)) / T) + 1 / 2) := by
        have hsum : ‖∫ y in (-T)..T,
              perronIntegrand157 (N : ℝ)
                (↑(1 - delta159 Cd2 T) + (y : ℂ) * Complex.I)‖
            + ‖∫ u in (1 - delta159 Cd2 T)..(1 + 1 / Real.log (N : ℝ)),
                perronIntegrand157 (N : ℝ) ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖
            + ‖∫ u in (1 - delta159 Cd2 T)..(1 + 1 / Real.log (N : ℝ)),
                perronIntegrand157 (N : ℝ) ((u : ℂ) + (T : ℂ) * Complex.I)‖
            ≤ 2 * T * ((N : ℝ) ^ (1 - delta159 Cd2 T)
                * KT161 K K0 T / (1 - delta159 Cd2 T))
              + 4 * (Real.exp 1 * (N : ℝ) * KT161 K K0 T / T) := by
          linarith [hvert, hhlow, hhigh]
        exact add_le_add (mul_le_mul_of_nonneg_left hsum hπnn) le_rfl
    _ = 100 * (N : ℝ) * (1 + Real.log (N : ℝ)) / T
          + (2 * Real.pi)⁻¹ * (2 * T * ((N : ℝ) ^ (1 - delta159 Cd2 T)
              * KT161 K K0 T / (1 - delta159 Cd2 T))
            + 4 * (Real.exp 1 * (N : ℝ) * KT161 K K0 T / T)) + 1 / 2 := by ring

/-- **Headline Mertens rate v3 for the corrected Perron input:**
under the Phase 160 strip bound and the Phase 162 small-|Im|
transfer, there are `C`, `N0` with `|M(N)| ≤ C·N/(log N)^{1/3}`
for `N ≥ N0` (the `+1/2` from the corrected Perron jump term is
absorbed since `(log N)^{1/3} ≤ 2N` for large `N`). -/
theorem exists_mertensReal_abs_le_div_log_rpow_v3_163 {Cd2 K K0 T0 : ℝ}
    (hCd2 : 1 ≤ Cd2) (hK : 0 < K) (hK0 : 0 ≤ K0)
    (hT0 : 2 ≤ T0)
    (hζ : ZetaInvBoundHyp160 Cd2 K 4)
    (hsmall : ∀ T : ℝ, T0 ≤ T → ∀ s : ℂ, 1 - delta159 Cd2 T ≤ s.re →
      s.re ≤ 2 → |s.im| < 2 → riemannZeta s ≠ 0 ∧ ‖invZeta s‖ ≤ K0) :
    ∃ C : ℝ, ∃ N0 : ℕ, ∀ N ≥ N0,
      |mertensReal N| ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨C, N0, hbal⟩ :=
    exists_contourErr161_le_div_log_rpow (Cd2 := Cd2) (K := K) (K0 := K0)
      (Cp := 100) hCd2 hK hK0 (by norm_num)
  have hlogtend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev := hlogtend.eventually_ge_atTop (max 8 T0)
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hev
  refine ⟨C + 1, max (max N0 N1) 3, fun N hN => ?_⟩
  have hN0le : N0 ≤ N :=
    le_trans (le_trans (le_max_left N0 N1) (le_max_left _ _)) hN
  have hN1le : N1 ≤ N :=
    le_trans (le_trans (le_max_right N0 N1) (le_max_left _ _)) hN
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hbalN := hbal N hN0le
  have hL8 : (8 : ℝ) ≤ Real.log (N : ℝ) := hbalN.1
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith [hL8]
  have hLge : max 8 T0 ≤ Real.log (N : ℝ) := hN1 N hN1le
  have hLT0 : T0 ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hLge
  have hTgeT0 : T0 ≤ Real.log (N : ℝ) ^ ((4 : ℝ) / 3) :=
    hLT0.trans (by
      calc Real.log (N : ℝ) = Real.log (N : ℝ) ^ (1 : ℝ) :=
            (Real.rpow_one _).symm
        _ ≤ Real.log (N : ℝ) ^ ((4 : ℝ) / 3) :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  have hTge2 : (2 : ℝ) ≤ Real.log (N : ℝ) ^ ((4 : ℝ) / 3) :=
    le_trans hT0 hTgeT0
  have hass := mertensReal_abs_le_contourErr163 hCd2 hK hK0 hζ hsmall
    hN3 hTgeT0 hTge2
  have hNposR : (0 : ℝ) < (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    linarith
  have hhalf : (1 : ℝ) / 2 ≤ (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have hXpos : (0 : ℝ) < Real.log (N : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (by linarith [hL8]) _
    have hXle : Real.log (N : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * (N : ℝ) := by
      calc Real.log (N : ℝ) ^ ((1 : ℝ) / 3)
          ≤ Real.log (N : ℝ) := by
            have hh := Real.rpow_le_rpow_of_exponent_le hL1
              (show ((1 : ℝ) / 3) ≤ 1 by norm_num)
            simpa using hh
        _ ≤ (N : ℝ) := by
            have hh := Real.log_le_sub_one_of_pos hNposR
            linarith [hh]
        _ ≤ 2 * (N : ℝ) := by linarith [hNposR.le]
    rw [le_div_iff₀ hXpos]
    linarith [hXle]
  calc |mertensReal N|
      ≤ contourErr161 Cd2 K K0 100 N (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)) + 1 / 2 :=
        hass
    _ ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) / 3)
        + (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) / 3) :=
        add_le_add hbalN.2 hhalf
    _ = (C + 1) * (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) / 3) := by ring

/-- **Corollary: unconditional Mertens rate** `|M(N)| ≤ C·N/(log N)^{1/3}`
for all large `N`, via the corrected Perron formula (the stated
`PerronHyp157` being false, `not_perronHyp157`). The strip bound
is Phase 160's proved `zetaInvBoundHyp160_proved_four` and the
small-|Im| bound is Phase 162's proved transfer. -/
theorem exists_mertensReal_abs_le_div_log_rpow_v3_corrected163 :
    ∃ Cd2 K C : ℝ, ∃ N0 : ℕ, 1 ≤ Cd2 ∧ 0 < K ∧ ∀ N ≥ N0,
      |mertensReal N| ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨Cd2, K, hCd1, hKpos, hζ⟩ := zetaInvBoundHyp160_proved_four
  obtain ⟨T0, K0, hT0ge2, hK0pos, hseg⟩ :=
    exists_T0_smallIm_rectangle_bound hCd1
  obtain ⟨C, N0, hrate⟩ :=
    exists_mertensReal_abs_le_div_log_rpow_v3_163 hCd1 hKpos hK0pos.le
      hT0ge2 hζ hseg
  exact ⟨Cd2, K, C, N0, hCd1, hKpos, hrate⟩

end ProofGen.Erdos479
