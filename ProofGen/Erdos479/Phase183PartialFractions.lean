module

public import ProofGen.Erdos479.Phase182ZeroFn
public import ProofGen.Erdos479.Phase182CircleLogDeriv
public import ProofGen.Erdos479.Phase182LogDerivBounds
public import ProofGen.Erdos479.Phase182Isolation

/-!
# Erdős Problem 479, Wall 1: partial fractions for `ζ'/ζ` via Cauchy's formula

## Goal

The principal-part lower bound at a zero of `ζ`,
`Re(ζ'/ζ)(σ+it) ≥ 1/(σ-β) - O(log²)`, without Hadamard factorization: the
classical alternative is Cauchy's integral formula for the logarithmic
derivative on a circle around the zero.

## What is delivered

* `logDeriv_eq_sum_div_add_logDeriv_of_factor`: the pointwise split
  `f'/f = ∑ m w/(z-w) + h'/h` for a factored `f = (∏(·-w)^m w)·h`.
* `logDeriv_eq_sum_div_add_two_pi_I_inv_mul_circleIntegral`: **the Cauchy
  representation**
  `f'/f z = ∑_{w∈s} m w/(z-w) + (2πi)⁻¹ ∮_{C(c,R)} (u-z)⁻¹ f'/f u du`
  (Cauchy's formula for `f'/f`, whose only singularities in the disc are the
  zeros `s` of `f`, applied to `h'/h` plus the residue identity
  `∮ (u-z)⁻¹(u-w)⁻¹ = 0`).
* `norm_two_pi_I_inv_mul_circleIntegral_div_sub_le`: the boundary bound
  `‖(2πi)⁻¹ ∮ (u-z)⁻¹ g u‖ ≤ R·M/(R-‖z-c‖)` for `‖g‖ ≤ M` on the circle.
* `re_logDeriv_ge_one_div_sub_two_mul`: the principal-part lower bound
  `Re(f'/f)(z) ≥ 1/(z.re-ρ.re) - 2M` for a single zero `ρ` of multiplicity
  `m ≥ 1` in the disc, with `M` the sup of `‖f'/f‖` on the circle and
  `z.re - ρ.re ≤ R/2`.
* `exists_factorization_riemannZeta_of_isolation`: the divisor/order bridge
  `ζ = (·-ρ)^m·h` on a disc where `ρ` is the only zero, with `m ≥ 1` and `h`
  differentiable and zero-free (closing the gap recorded in
  `Phase182Isolation`).
* `not_localZeroCountHyp182_of_exists_zero`: **`LocalZeroCountHyp182` is
  inconsistent**: at a zero `ρ` the local count is `≥ 1` for every radius,
  while `C·h·log(...) → 0`. (Conditional on a nontrivial zero, which Mathlib
  does not currently provide.)
* `norm_logDeriv_zeta_le_circle_of_left182` and
  `re_logDeriv_zeta_ge_principal_part_near_of_isolation`: the assembled chain
  "isolation + `LeftLogDerivHyp182 c K` ⟹
  `Re(ζ'/ζ)(z) ≥ 1/(σ-β) - 4K·log²(|Im ρ|+2)`" for `σ - β ≤ R/2`.

## Honest status

Tier B: the Cauchy representation, the boundary bound, the principal-part
lemma, the factorization bridge and the near-zero assembly are proved. The full
`ZeroPrincipalPartHyp182` is **not** reached:

* `LocalZeroCountHyp182` is inconsistent (proved below), so no non-vacuous
  conclusion can be derived from it; a correct local count must allow the
  multiplicity of the centre zero, which by itself cannot isolate a multiple
  zero.
* the Cauchy argument only controls `σ` with `σ - β ≤ R/2` (the kernel
  `(u-z)⁻¹` degrades as `z` approaches the circle), not the whole range
  `σ ≤ 2` of `ZeroPrincipalPartHyp182`.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset MeasureTheory
open scoped Topology

noncomputable section

/-! ## 1. The Cauchy representation of `logDeriv` -/

/-- **Pointwise split of the logarithmic derivative.** If `f = (∏ w∈s, (·-w)^(m w))·h`
on a neighbourhood `U` of `z`, with `h` differentiable and zero-free on `U` and
`z ∉ s`, then
`f'/f z = ∑ w∈s, m w/(z-w) + h'/h z`. -/
theorem logDeriv_eq_sum_div_add_logDeriv_of_factor {f h : ℂ → ℂ} {s : Finset ℂ}
    {m : ℂ → ℕ} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hz : z ∈ U)
    (hh_diff : DifferentiableOn ℂ h U) (hh_ne : ∀ u ∈ U, h u ≠ 0)
    (hfac : ∀ u ∈ U, f u = (∏ w ∈ s, (u - w) ^ m w) * h u)
    (hzs : ∀ w ∈ s, z ≠ w) :
    logDeriv f z = (∑ w ∈ s, (m w : ℂ) / (z - w)) + logDeriv h z := by
  have hPz : (∏ w ∈ s, (z - w) ^ m w) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w hw => pow_ne_zero _ (sub_ne_zero.mpr (hzs w hw))
  have hhz : h z ≠ 0 := hh_ne z hz
  have hhd : DifferentiableAt ℂ h z := hh_diff.differentiableAt (hU.mem_nhds hz)
  have hPd : DifferentiableAt ℂ (fun u : ℂ => ∏ w ∈ s, (u - w) ^ m w) z :=
    differentiableAt_prod_sub_pow
  have heq : f =ᶠ[𝓝 z] (fun y => (∏ w ∈ s, (y - w) ^ m w) * h y) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact hfac y hy
  have h1 : logDeriv f z = logDeriv ((fun y : ℂ => ∏ w ∈ s, (y - w) ^ m w) * h) z :=
    (logDeriv_congr_nhds heq).self_of_nhds
  rw [h1, logDeriv_mul z hPz hhz hPd hhd, logDeriv_prod_sub_pow hzs]

/-- **Cauchy representation of the logarithmic derivative.** Let `U` be an open
neighbourhood of the closed disc `closedBall c R` (`R > 0`), let
`f = (∏ w∈s, (·-w)^(m w))·h` on `U` with `h` differentiable and zero-free on `U`
and `s ⊆ ball c R`, and let `z ∈ ball c R`, `z ∉ s`. Then

  `f'/f z = ∑ w∈s, m w/(z-w) + (2πi)⁻¹ ∮_{|u-c|=R} (u-z)⁻¹ f'/f u du`.

This is Cauchy's integral formula
(`two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable`)
for `f'/f`, whose only singularities in the disc are the zeros `s`, combined with
the residue identity `∮ (u-z)⁻¹(u-w)⁻¹ du = 0` for `w, z` inside the circle. -/
theorem logDeriv_eq_sum_div_add_two_pi_I_inv_mul_circleIntegral {f h : ℂ → ℂ}
    {s : Finset ℂ} {m : ℂ → ℕ} {U : Set ℂ} {c z : ℂ} {R : ℝ}
    (hR : 0 < R)
    (hs : ∀ w ∈ s, w ∈ Metric.ball c R)
    (hz : z ∈ Metric.ball c R)
    (hzs : ∀ w ∈ s, z ≠ w)
    (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hh_diff : DifferentiableOn ℂ h U) (hh_ne : ∀ u ∈ U, h u ≠ 0)
    (hfac : ∀ u ∈ U, f u = (∏ w ∈ s, (u - w) ^ m w) * h u) :
    logDeriv f z = (∑ w ∈ s, (m w : ℂ) / (z - w))
      + (2 * (Real.pi : ℂ) * Complex.I)⁻¹
        * circleIntegral (fun u : ℂ => logDeriv f u / (u - z)) c R := by
  have hRle : 0 ≤ R := hR.le
  have hlogh_diff : DifferentiableOn ℂ (logDeriv h) U := by
    intro u hu
    have huan : AnalyticAt ℂ h u := hh_diff.analyticAt (hU.mem_nhds hu)
    exact (huan.deriv.differentiableAt.div huan.differentiableAt (hh_ne u hu)).differentiableWithinAt
  -- Cauchy's formula for `h'/h`
  have hcauchy : (2 * (Real.pi : ℂ) * Complex.I)⁻¹
      * circleIntegral (fun u : ℂ => logDeriv h u / (u - z)) c R = logDeriv h z := by
    have hdc : DiffContOnCl ℂ (logDeriv h) (Metric.ball c R) :=
      DiffContOnCl.mk_ball (hlogh_diff.mono (Metric.ball_subset_closedBall.trans hball))
        (hlogh_diff.continuousOn.mono hball)
    have hc := DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (f := logDeriv h) hdc hz
    simp only [smul_eq_mul] at hc
    have hfun : (fun u : ℂ => (u - z)⁻¹ * logDeriv h u) = fun u => logDeriv h u / (u - z) := by
      funext u
      rw [div_eq_mul_inv, mul_comm]
    rw [hfun] at hc
    exact hc
  -- points of the circle lie in `U` and differ from `z` and from `s`
  have hsphU : ∀ u ∈ Metric.sphere c R, u ∈ U :=
    fun u hu => hball (Metric.sphere_subset_closedBall hu)
  have hsph_ne : ∀ u ∈ Metric.sphere c R, ∀ w ∈ s, u ≠ w := by
    intro u hu w hw huw
    have huR : dist u c = R := Metric.mem_sphere.1 hu
    have hwR : dist w c < R := Metric.mem_ball.1 (hs w hw)
    rw [huw] at huR
    linarith
  have hsph_nez : ∀ u ∈ Metric.sphere c R, u ≠ z := by
    intro u hu huz
    have huR : dist u c = R := Metric.mem_sphere.1 hu
    have hzR : dist z c < R := Metric.mem_ball.1 hz
    rw [huz] at huR
    linarith
  -- the pointwise identity on the circle
  have hlog : ∀ u ∈ Metric.sphere c R,
      logDeriv f u = (∑ w ∈ s, (m w : ℂ) / (u - w)) + logDeriv h u :=
    fun u hu => logDeriv_eq_sum_div_add_logDeriv_of_factor hU (hsphU u hu) hh_diff hh_ne hfac
      (fun w hw => hsph_ne u hu w hw)
  -- integrability of the summands
  have hInt_pair : ∀ w ∈ s,
      CircleIntegrable (fun u : ℂ => (m w : ℂ) * ((u - w)⁻¹ * (u - z)⁻¹)) c R := by
    intro w hw
    apply ContinuousOn.circleIntegrable hRle
    refine continuousOn_const.mul ?_
    refine ((continuousOn_id.sub continuousOn_const).inv₀ ?_).mul
      ((continuousOn_id.sub continuousOn_const).inv₀ ?_)
    · exact fun u hu => sub_ne_zero.mpr (hsph_ne u hu w hw)
    · exact fun u hu => sub_ne_zero.mpr (hsph_nez u hu)
  have hfun_sum : (fun u : ℂ => (∑ w ∈ s, (m w : ℂ) / (u - w)) / (u - z))
      = fun u => ∑ w ∈ s, (m w : ℂ) * ((u - w)⁻¹ * (u - z)⁻¹) := by
    funext u
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have hInt_sum : CircleIntegrable
      (fun u : ℂ => (∑ w ∈ s, (m w : ℂ) / (u - w)) / (u - z)) c R := by
    rw [hfun_sum]
    have hfun2 : (fun u : ℂ => ∑ w ∈ s, (m w : ℂ) * ((u - w)⁻¹ * (u - z)⁻¹))
        = ∑ w ∈ s, (fun u : ℂ => (m w : ℂ) * ((u - w)⁻¹ * (u - z)⁻¹)) := by
      funext u
      simp [Finset.sum_apply]
    rw [hfun2]
    exact CircleIntegrable.sum s hInt_pair
  have hInt_h : CircleIntegrable (fun u : ℂ => logDeriv h u / (u - z)) c R := by
    apply ContinuousOn.circleIntegrable hRle
    refine ContinuousOn.div ?_ (continuousOn_id.sub continuousOn_const) ?_
    · intro u hu
      exact (hlogh_diff.differentiableAt (hU.mem_nhds (hsphU u hu))).continuousAt.continuousWithinAt
    · exact fun u hu => sub_ne_zero.mpr (hsph_nez u hu)
  -- the principal-part sum integrates to zero
  have hsum_zero : circleIntegral
      (fun u : ℂ => (∑ w ∈ s, (m w : ℂ) / (u - w)) / (u - z)) c R = 0 := by
    rw [hfun_sum, circleIntegral.integral_fun_sum hInt_pair]
    apply Finset.sum_eq_zero
    intro w hw
    have hzw : z ≠ w := hzs w hw
    have hpair : ∀ u : ℂ, u ≠ z → u ≠ w →
        (u - w)⁻¹ * (u - z)⁻¹ = (z - w)⁻¹ * ((u - z)⁻¹ - (u - w)⁻¹) := by
      intro u huz huw
      have hzsub : z - w ≠ 0 := sub_ne_zero.mpr hzw
      have h1 : u - z ≠ 0 := sub_ne_zero.mpr huz
      have h2 : u - w ≠ 0 := sub_ne_zero.mpr huw
      field_simp
      ring
    have hcongr : ∀ u ∈ Metric.sphere c R, (m w : ℂ) * ((u - w)⁻¹ * (u - z)⁻¹)
        = (m w : ℂ) * ((z - w)⁻¹ * ((u - z)⁻¹ - (u - w)⁻¹)) := by
      intro u hu
      rw [hpair u (hsph_nez u hu) (hsph_ne u hu w hw)]
    have h1 : CircleIntegrable (fun u : ℂ => (u - z)⁻¹) c R := by
      apply ContinuousOn.circleIntegrable hRle
      exact (continuousOn_id.sub continuousOn_const).inv₀ fun u hu => sub_ne_zero.mpr (hsph_nez u hu)
    have h2 : CircleIntegrable (fun u : ℂ => (u - w)⁻¹) c R := by
      apply ContinuousOn.circleIntegrable hRle
      exact (continuousOn_id.sub continuousOn_const).inv₀ fun u hu => sub_ne_zero.mpr (hsph_ne u hu w hw)
    rw [circleIntegral.integral_congr hRle hcongr, circleIntegral.integral_const_mul,
      circleIntegral.integral_const_mul, circleIntegral.integral_sub h1 h2,
      circleIntegral_inv_sub hz, circleIntegral_inv_sub (hs w hw), sub_self, mul_zero,
      mul_zero]
  -- the integral of `f'/f` equals that of `h'/h`
  have hf_eq : circleIntegral (fun u : ℂ => logDeriv f u / (u - z)) c R
      = circleIntegral (fun u : ℂ => logDeriv h u / (u - z)) c R := by
    have hcongr : ∀ u ∈ Metric.sphere c R, logDeriv f u / (u - z)
        = (∑ w ∈ s, (m w : ℂ) / (u - w)) / (u - z) + logDeriv h u / (u - z) := by
      intro u hu
      rw [hlog u hu, add_div]
    rw [circleIntegral.integral_congr hRle hcongr,
      circleIntegral.integral_add hInt_sum hInt_h, hsum_zero, zero_add]
  -- the value at `z`
  have hz_val : logDeriv f z = (∑ w ∈ s, (m w : ℂ) / (z - w)) + logDeriv h z :=
    logDeriv_eq_sum_div_add_logDeriv_of_factor hU
      (hball (Metric.ball_subset_closedBall hz)) hh_diff hh_ne hfac hzs
  rw [hz_val, hf_eq, hcauchy]

/-! ## 2. The boundary bound -/

/-- **Boundary bound for the Cauchy representation.** For `z` strictly inside the
circle `|u-c| = R` and `‖g‖ ≤ M` on the circle,
`‖(2πi)⁻¹ ∮ (u-z)⁻¹ g u‖ ≤ R·M/(R-‖z-c‖)`.

Proof: on the circle `‖u-z‖ ≥ R - ‖z-c‖`, so `‖(u-z)⁻¹ g u‖ ≤ M/(R-‖z-c‖)`,
and `‖(2πi)⁻¹ ∮‖ ≤ R·sup` (`norm_two_pi_I_inv_smul_circleIntegral_le`). -/
theorem norm_two_pi_I_inv_mul_circleIntegral_div_sub_le {g : ℂ → ℂ} {c z : ℂ} {R M : ℝ}
    (hR : 0 < R) (hz : z ∈ Metric.ball c R)
    (hM : ∀ u ∈ Metric.sphere c R, ‖g u‖ ≤ M) :
    ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹
      * circleIntegral (fun u : ℂ => g u / (u - z)) c R‖ ≤ R * M / (R - ‖z - c‖) := by
  have hzlt : ‖z - c‖ < R := by
    have h := Metric.mem_ball.mp hz
    rwa [dist_eq_norm] at h
  have hden : 0 < R - ‖z - c‖ := by linarith
  have hM0 : 0 ≤ M := by
    have hne : (Metric.sphere c R).Nonempty :=
      ⟨c + (R : ℂ), by rw [Metric.mem_sphere, dist_eq_norm]; simp [abs_of_pos hR]⟩
    obtain ⟨u, hu⟩ := hne
    exact (norm_nonneg _).trans (hM u hu)
  have hbound : ∀ u ∈ Metric.sphere c R, ‖g u / (u - z)‖ ≤ M / (R - ‖z - c‖) := by
    intro u hu
    have huR : ‖u - c‖ = R := by
      have h := Metric.mem_sphere.mp hu
      rwa [dist_eq_norm] at h
    have huz : R - ‖z - c‖ ≤ ‖u - z‖ := by
      have h1 : u - z = (u - c) - (z - c) := by ring
      rw [h1]
      calc ‖(u - c) - (z - c)‖ ≥ ‖u - c‖ - ‖z - c‖ := norm_sub_norm_le _ _
        _ = R - ‖z - c‖ := by rw [huR]
    have huzpos : 0 < ‖u - z‖ := lt_of_lt_of_le hden huz
    rw [norm_div]
    exact div_le_div₀ hM0 (hM u hu) hden huz
  have h := norm_two_pi_I_inv_smul_circleIntegral_le (g := fun u : ℂ => g u / (u - z))
    hR.le hbound
  calc ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹
      * circleIntegral (fun u : ℂ => g u / (u - z)) c R‖
      ≤ R * (M / (R - ‖z - c‖)) := h
    _ = R * M / (R - ‖z - c‖) := by ring

/-! ## 3. The principal part at an isolated zero -/

/-- **Principal-part lower bound at a single zero.** Let `f = (·-ρ)^m·h` on an
open neighbourhood `U` of `closedBall ρ R` (`R > 0`), with `h` differentiable and
zero-free on `U`, `m ≥ 1`, and `‖f'/f‖ ≤ M` on the circle `|u-ρ| = R`. Then for
`z` with `z.im = ρ.im`, `ρ.re < z.re` and `z.re - ρ.re ≤ R/2`,

  `Re(f'/f)(z) ≥ 1/(z.re-ρ.re) - 2M`.

Proof: the Cauchy representation gives `f'/f z = m/(z-ρ) + boundary`, the
principal part is real `m/(z.re-ρ.re) ≥ 1/(z.re-ρ.re)` (since `z-ρ` is real
positive), and `‖boundary‖ ≤ R·M/(R-‖z-ρ‖) ≤ 2M` by the boundary bound. -/
theorem re_logDeriv_ge_one_div_sub_two_mul {f h : ℂ → ℂ} {ρ z : ℂ} {m : ℕ}
    {U : Set ℂ} {R M : ℝ}
    (hR : 0 < R) (hm : 1 ≤ m)
    (hzρ : z ≠ ρ) (him : z.im = ρ.im) (hre : ρ.re < z.re)
    (hd : z.re - ρ.re ≤ R / 2)
    (hU : IsOpen U) (hball : Metric.closedBall ρ R ⊆ U)
    (hh_diff : DifferentiableOn ℂ h U) (hh_ne : ∀ u ∈ U, h u ≠ 0)
    (hfac : ∀ u ∈ U, f u = (u - ρ) ^ m * h u)
    (hM : ∀ u ∈ Metric.sphere ρ R, ‖logDeriv f u‖ ≤ M) :
    (logDeriv f z).re ≥ 1 / (z.re - ρ.re) - 2 * M := by
  have hd0 : 0 < z.re - ρ.re := by linarith
  have hnorm : ‖z - ρ‖ = z.re - ρ.re := by
    have h : z - ρ = ((z.re - ρ.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp [him]
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd0]
  have hz : z ∈ Metric.ball ρ R := by
    rw [Metric.mem_ball, dist_eq_norm, hnorm]
    linarith
  have hρ : ρ ∈ Metric.ball ρ R := Metric.mem_ball_self hR
  have hrep := logDeriv_eq_sum_div_add_two_pi_I_inv_mul_circleIntegral (s := {ρ})
    (m := fun _ => m) hR (fun w hw => by
      rw [Finset.mem_singleton] at hw
      rw [hw]
      exact hρ) hz (fun w hw => by
      rw [Finset.mem_singleton] at hw
      rw [hw]
      exact hzρ) hU hball hh_diff hh_ne (fun u hu => by
      show f u = (∏ w ∈ ({ρ} : Finset ℂ), (u - w) ^ (fun _ => m) w) * h u
      rw [Finset.prod_singleton]
      exact hfac u hu)
  have hbound := norm_two_pi_I_inv_mul_circleIntegral_div_sub_le (g := logDeriv f)
    hR hz hM
  have hM0 : 0 ≤ M := by
    have hne : (Metric.sphere ρ R).Nonempty :=
      ⟨ρ + (R : ℂ), by rw [Metric.mem_sphere, dist_eq_norm]; simp [abs_of_pos hR]⟩
    obtain ⟨u, hu⟩ := hne
    exact (norm_nonneg _).trans (hM u hu)
  have hbound2 : R * M / (R - ‖z - ρ‖) ≤ 2 * M := by
    rw [hnorm]
    have hpos : 0 < R - (z.re - ρ.re) := by linarith
    rw [div_le_iff₀ hpos]
    nlinarith
  have hsum : (∑ w ∈ ({ρ} : Finset ℂ), ((fun _ => m) w : ℂ) / (z - w)) = (m : ℂ) / (z - ρ) := by
    simp
  have hsum_re : 1 / (z.re - ρ.re) ≤ ((m : ℂ) / (z - ρ)).re := by
    have hreal : (m : ℂ) / (z - ρ) = ((m : ℝ) / (z.re - ρ.re) : ℝ) := by
      have hzρ' : z - ρ = ((z.re - ρ.re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simp [him]
      rw [hzρ', ← Complex.ofReal_natCast, ← Complex.ofReal_div]
    rw [hreal, Complex.ofReal_re]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hm) hd0.le
  have hre_bound : (((2 * (Real.pi : ℂ) * Complex.I)⁻¹
      * circleIntegral (fun u : ℂ => logDeriv f u / (u - z)) ρ R)).re
      ≥ -‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹
        * circleIntegral (fun u : ℂ => logDeriv f u / (u - z)) ρ R‖ :=
    neg_le_of_abs_le (Complex.abs_re_le_norm _)
  calc (logDeriv f z).re
      = ((m : ℂ) / (z - ρ)).re
          + (((2 * (Real.pi : ℂ) * Complex.I)⁻¹
            * circleIntegral (fun u : ℂ => logDeriv f u / (u - z)) ρ R)).re := by
        rw [hrep, Complex.add_re, hsum]
    _ ≥ 1 / (z.re - ρ.re) + (-‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹
          * circleIntegral (fun u : ℂ => logDeriv f u / (u - z)) ρ R‖) := by
        have := hre_bound
        linarith
    _ ≥ 1 / (z.re - ρ.re) - 2 * M := by linarith

/-! ## 4. Application to `ζ`

The route to `ZeroPrincipalPartHyp182` from the named inputs of Phase 182 is
blocked by an inconsistency in `LocalZeroCountHyp182` (proved below), and by the
missing divisor/order factorization of `ζ` (recorded in `Phase182Isolation`).
The assembly that *is* available is recorded at the end of this section. -/

/-- A zero of `Ξ` in the disc makes the local zero count at least one. -/
theorem one_le_localZeroCount182 {ρ : ℂ} {h : ℝ} (hh : 0 ≤ h)
    (hxi : riemannXi181 ρ = 0) :
    1 ≤ localZeroCount182 ρ h := by
  have hDsupp := support_divisor_riemannXi181_finite (isCompact_closedBall ρ h)
  have hDρ : (1 : ℤ) ≤ MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ :=
    one_le_divisor_riemannXi181 (Metric.mem_closedBall_self hh) hxi
  have hsum : localZeroCount182 ρ h
      = ∑ u ∈ hDsupp.toFinset, MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) u := by
    rw [localZeroCount182]
    exact finsum_eq_sum_of_support_subset _ (fun u hu => hDsupp.mem_toFinset.mpr hu)
  have hmem : ρ ∈ hDsupp.toFinset := hDsupp.mem_toFinset.mpr (by
    rw [Function.mem_support]
    exact ne_of_gt (by linarith : (0 : ℤ) <
      MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ))
  have hsingle : MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) ρ
      ≤ ∑ u ∈ hDsupp.toFinset,
          MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) u :=
    Finset.single_le_sum (f := fun u =>
      MeromorphicOn.divisor riemannXi181 (Metric.closedBall ρ h) u)
      (fun _ _ => divisor_riemannXi181_nonneg _ _) hmem
  rw [hsum]
  linarith

/-- **`LocalZeroCountHyp182` is inconsistent.** At any zero `ρ` of `ζ` in the
critical strip with `|Im ρ| ≥ 2`, the count of zeros of `Ξ` in `closedBall ρ h`
is at least one for every `h > 0`, while the claimed bound
`C·h·log(|Im ρ| + h + 2)` tends to `0` with `h`.

The correct local input must allow for the multiplicity of `ρ` itself, e.g.
`count(ρ,h) ≤ m(ρ) + C·h·log(...)`; a count bound alone cannot isolate a
multiple zero from several distinct ones.

The hypothesis `∃ ρ, ζ ρ = 0 ∧ 0 < Re ρ < 1 ∧ 2 ≤ |Im ρ|` is the classical
existence of a nontrivial zero; it is not currently available in this codebase
(Mathlib proves no zero of `ζ` in the critical strip). -/
theorem not_localZeroCountHyp182_of_exists_zero
    (hzero : ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 2 ≤ |ρ.im|) :
    ¬ LocalZeroCountHyp182 := by
  rintro ⟨C, hC0, hC⟩
  obtain ⟨ρ, hρ, hρ0, hρ1, hρim⟩ := hzero
  set L : ℝ := Real.log (|ρ.im| + 2) with hLdef
  have h4 : 4 ≤ |ρ.im| + 2 := by linarith
  have hLpos : 0 < L := by rw [hLdef]; exact Real.log_pos (by linarith)
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    have h := Real.log_le_log (by norm_num) h4
    rw [Real.log_four_eq] at h
    nlinarith [Real.log_two_gt_d9]
  set hh : ℝ := (1 / (2 * (C + 1))) / L with hhhdef
  have hhpos : 0 < hh := by rw [hhhdef]; exact div_pos (by positivity) hLpos
  have hh1 : hh ≤ 1 := by
    rw [hhhdef, div_le_one hLpos]
    calc 1 / (2 * (C + 1)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
      _ ≤ L := hL1
  have hcount := hC ρ hh hρ hρ0 hρ1 hρim hhpos hh1
  have hlogT : Real.log (|ρ.im| + hh + 2) ≤ 2 * L := by
    have h1 : |ρ.im| + hh + 2 ≤ 2 * (|ρ.im| + 2) := by
      nlinarith [hρim, hh1]
    have h2 := Real.log_le_log (by linarith) h1
    have h3 : Real.log (2 * (|ρ.im| + 2)) = Real.log 2 + L := by
      rw [Real.log_mul (by norm_num) (by linarith), hLdef]
    have h4' : Real.log 2 ≤ L := by
      rw [hLdef]
      exact Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hbound : C * hh * Real.log (|ρ.im| + hh + 2) ≤ C * (1 / (2 * (C + 1))) * 2 := by
    calc C * hh * Real.log (|ρ.im| + hh + 2)
        ≤ C * hh * (2 * L) := by
          apply mul_le_mul_of_nonneg_left hlogT
          positivity
      _ = C * (1 / (2 * (C + 1))) * 2 := by
          rw [hhhdef]
          field_simp
  have hlt : C * (1 / (2 * (C + 1))) * 2 < 1 := by
    have hC1 : (0 : ℝ) < C + 1 := by linarith
    rw [show C * (1 / (2 * (C + 1))) * 2 = C / (C + 1) by field_simp]
    rw [div_lt_one hC1]
    linarith
  have hcount' : (localZeroCount182 ρ hh : ℝ) < 1 :=
    lt_of_le_of_lt (le_trans hcount hbound) hlt
  have h1 : 1 ≤ localZeroCount182 ρ hh :=
    one_le_localZeroCount182 hhpos.le
      ((riemannXi181_zero_iff hρ0 hρ1).mpr hρ)
  have h2 : (1 : ℝ) ≤ (localZeroCount182 ρ hh : ℝ) := by exact_mod_cast h1
  linarith

/-- **Divisor/order factorization at an isolated zero.** If `ρ` is a zero of `ζ`,
the pole `1` is outside `ball ρ R'`, and `ρ` is the only zero of `ζ` in
`closedBall ρ R'`, then on `ball ρ R'` we can write `ζ = (·-ρ)^m·h` with `m ≥ 1`
and `h` differentiable and zero-free.

This is the divisor/order bridge flagged as missing in `Phase182Isolation`: the
factorization comes from the meromorphic order
(`meromorphicOrderAt_ne_top_iff`), and zero-freeness of the quotient `h` away
from `ρ` from the isolation hypothesis. -/
theorem exists_factorization_riemannZeta_of_isolation {ρ : ℂ} {R' : ℝ} (_hR' : 0 < R')
    (hρ : riemannZeta ρ = 0) (h1 : (1 : ℂ) ∉ Metric.ball ρ R')
    (hiso : ∀ w : ℂ, w ∈ Metric.closedBall ρ R' → riemannZeta w = 0 → w = ρ) :
    ∃ (m : ℕ) (h : ℂ → ℂ), 1 ≤ m ∧ DifferentiableOn ℂ h (Metric.ball ρ R') ∧
      (∀ u ∈ Metric.ball ρ R', h u ≠ 0) ∧
      (∀ u ∈ Metric.ball ρ R', riemannZeta u = (u - ρ) ^ m * h u) := by
  have hρ1 : ρ ≠ 1 := by
    intro h0
    rw [h0] at hρ
    exact riemannZeta_one_ne_zero hρ
  have hzan : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ (by simpa using hρ1)
  have hρmem : ρ ∈ riemannZetaZeros := by rw [mem_riemannZetaZeros]; exact hρ
  obtain ⟨V, hV_open, hV⟩ :=
    (isDiscrete_iff_forall_mem_exists_isOpen.mp isDiscrete_riemannZetaZeros) ρ hρmem
  have hρV : ρ ∈ V := by
    have h1 : ρ ∈ ({ρ} : Set ℂ) := rfl
    rw [← hV] at h1
    exact h1.1
  have hev : ∀ᶠ z in 𝓝[≠] ρ, riemannZeta z ≠ 0 := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (IsOpen.mem_nhds hV_open hρV),
      self_mem_nhdsWithin] with z hzV hzρ hz
    have hz' : z ∈ ({ρ} : Set ℂ) := by rw [← hV]; exact ⟨hzV, hz⟩
    exact hzρ (by simpa using hz')
  have hntop : meromorphicOrderAt riemannZeta ρ ≠ ⊤ :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hzan.meromorphicAt).mpr hev
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ :=
    (meromorphicOrderAt_ne_top_iff hzan.meromorphicAt).mp hntop
  set m : ℤ := (meromorphicOrderAt riemannZeta ρ).untop₀ with hmdef
  have hm1 : 1 ≤ m := one_le_untop₀_meromorphicOrderAt_riemannZeta hρ
  set mN : ℕ := m.toNat with hmNdef
  have hmN : (mN : ℤ) = m := Int.toNat_of_nonneg (by linarith)
  -- the extended quotient `G = ζ/(·-ρ)^m`, continuous at `ρ`
  set G : ℂ → ℂ := fun u => if u = ρ then g ρ else riemannZeta u / (u - ρ) ^ mN with hGdef
  have hGρ : G ρ = g ρ := by rw [hGdef]; simp
  have hpunct : ∀ᶠ z in 𝓝[≠] ρ, G z = g z := by
    filter_upwards [hg_eq, self_mem_nhdsWithin] with z hz hzρ
    have hzρ' : z ≠ ρ := hzρ
    rw [hGdef]
    simp only [ite_eq_right hzρ']
    have hmz : (z - ρ) ^ (m : ℤ) = (z - ρ) ^ mN := by rw [← hmN, zpow_natCast]
    rw [hmz, smul_eq_mul] at hz
    rw [hz, mul_div_cancel_left₀ (g z) (pow_ne_zero _ (sub_ne_zero.mpr hzρ'))]
  have hG_eq_g : G =ᶠ[𝓝 ρ] g := by
    have hp : ∀ᶠ z in 𝓝 ρ, z ≠ ρ → G z = g z := eventually_nhdsWithin_iff.mp hpunct
    filter_upwards [hp] with z hz
    by_cases h : z = ρ
    · subst h
      exact hGρ
    · exact hz h
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball ρ R') := by
    intro u hu
    by_cases huρ : u = ρ
    · rw [huρ]
      exact hg_an.congr hG_eq_g.symm
    · have heq : G =ᶠ[𝓝 u] fun v => riemannZeta v / (v - ρ) ^ mN := by
        filter_upwards [eventually_ne_nhds huρ] with v hv
        rw [hGdef]
        simp only [ite_eq_right hv]
      refine AnalyticAt.congr ?_ heq.symm
      have hu1 : u ≠ 1 := fun h => h1 (h ▸ hu)
      have hzan_u : AnalyticAt ℂ riemannZeta u := analyticOn_riemannZeta u (by simpa using hu1)
      exact hzan_u.div (((analyticAt_id (z := u)).sub
        (analyticAt_const (v := ρ) (x := u))).pow mN)
        (pow_ne_zero _ (sub_ne_zero.mpr huρ))
  have hG_ne : ∀ u ∈ Metric.ball ρ R', G u ≠ 0 := by
    intro u hu
    by_cases huρ : u = ρ
    · rw [huρ, hGρ]
      exact hg_ne
    · rw [hGdef]
      simp only [ite_eq_right huρ]
      refine div_ne_zero ?_ (pow_ne_zero _ (sub_ne_zero.mpr huρ))
      intro h0
      exact huρ (hiso u (Metric.ball_subset_closedBall hu) h0)
  refine ⟨mN, G, ?_, hG_an.differentiableOn, hG_ne, ?_⟩
  · have h1 : (1 : ℤ) ≤ (mN : ℤ) := by rw [hmN]; exact hm1
    exact_mod_cast h1
  · intro u hu
    by_cases huρ : u = ρ
    · rw [huρ, hρ, sub_self, zero_pow (by omega : mN ≠ 0), zero_mul]
    · rw [hGdef]
      simp only [ite_eq_right huρ]
      exact (mul_div_cancel₀ (riemannZeta u) (pow_ne_zero _ (sub_ne_zero.mpr huρ))).symm

/-- **Circle sup bound from the left input.** If the circle `|u-ρ| = R`
(`R ≤ 2`) lies in the left strip `1/2 - c ≤ Re ≤ 1` and at height `|Im| ≥ 2`,
and `ζ` does not vanish there, then `‖ζ'/ζ‖ ≤ K·(2·log(|Im ρ|+2))` on the circle:
the Phase 182 circle bound `K·log(|Im ρ| + R + 2)` with
`|Im ρ| + R + 2 ≤ 2(|Im ρ| + 2)`. -/
theorem norm_logDeriv_zeta_le_circle_of_left182 {c K : ℝ} (hleft : LeftLogDerivHyp182 c K)
    (hK : 0 ≤ K) {ρ : ℂ} {R : ℝ} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hlo : ∀ w : ℂ, ‖w - ρ‖ = R → 1 / 2 - c ≤ w.re)
    (hhi : ∀ w : ℂ, ‖w - ρ‖ = R → w.re ≤ 1)
    (hIm : ∀ w : ℂ, ‖w - ρ‖ = R → 2 ≤ |w.im|)
    (hno : ∀ w : ℂ, ‖w - ρ‖ = R → riemannZeta w ≠ 0) :
    ∀ w : ℂ, ‖w - ρ‖ = R →
      ‖logDeriv riemannZeta w‖ ≤ K * (2 * Real.log (|ρ.im| + 2)) := by
  intro w hw
  refine (norm_logDeriv_zeta_le_circle_left182 hleft hK hlo hhi hIm w hw (hno w hw)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hK
  have h1 : |ρ.im| + R + 2 ≤ 2 * (|ρ.im| + 2) := by
    have := abs_nonneg ρ.im
    linarith
  have h2 := Real.log_le_log (by linarith [abs_nonneg ρ.im]) h1
  have h3 : Real.log (2 * (|ρ.im| + 2)) = Real.log 2 + Real.log (|ρ.im| + 2) :=
    Real.log_mul (by norm_num) (by linarith [abs_nonneg ρ.im])
  have h4 : Real.log 2 ≤ Real.log (|ρ.im| + 2) := by
    apply Real.log_le_log (by norm_num)
    have := abs_nonneg ρ.im
    linarith
  linarith

/-- **Near principal part at a zero of `ζ`** (assembly, tier B). Let `ρ` be a zero
of `ζ` with `|Im ρ| ≥ 2` and multiplicity `m ≥ 1`, the only zero in the disc
`closedBall ρ R` (`0 < R ≤ 2`, isolation on the circle), and let
`ζ = (·-ρ)^m·h` on an open neighbourhood `U` of the disc with `h` differentiable
and zero-free. If the circle `|u-ρ| = R` lies in the left strip
`1/2 - c ≤ Re ≤ 1` at height `≥ 2`, and `LeftLogDerivHyp182 c K` holds, then for
`z = σ + i·Im ρ` with `β < σ` and `σ - β ≤ R/2`,

  `Re(ζ'/ζ)(z) ≥ 1/(σ-β) - 4K·log²(|Im ρ|+2)`.

Proof: the sup bound `K·(2 log)` on the circle plus the principal-part lemma
`re_logDeriv_ge_one_div_sub_two_mul`. -/
theorem re_logDeriv_zeta_ge_principal_part_near {c K : ℝ} (hleft : LeftLogDerivHyp182 c K)
    (hK : 0 ≤ K) {ρ z : ℂ} {m : ℕ} {R : ℝ} {U : Set ℂ} {h : ℂ → ℂ}
    (hR : 0 < R) (hR2 : R ≤ 2) (hm : 1 ≤ m) (hρim : 2 ≤ |ρ.im|)
    (hzρ : z ≠ ρ) (him : z.im = ρ.im) (hre : ρ.re < z.re) (hd : z.re - ρ.re ≤ R / 2)
    (hU : IsOpen U) (hball : Metric.closedBall ρ R ⊆ U)
    (hh_diff : DifferentiableOn ℂ h U) (hh_ne : ∀ u ∈ U, h u ≠ 0)
    (hfac : ∀ u ∈ U, riemannZeta u = (u - ρ) ^ m * h u)
    (hlo : ∀ w : ℂ, ‖w - ρ‖ = R → 1 / 2 - c ≤ w.re)
    (hhi : ∀ w : ℂ, ‖w - ρ‖ = R → w.re ≤ 1)
    (hIm : ∀ w : ℂ, ‖w - ρ‖ = R → 2 ≤ |w.im|)
    (hno : ∀ w : ℂ, ‖w - ρ‖ = R → riemannZeta w ≠ 0) :
    (logDeriv riemannZeta z).re
      ≥ 1 / (z.re - ρ.re) - 4 * K * (Real.log (|ρ.im| + 2)) ^ 2 := by
  have hM := norm_logDeriv_zeta_le_circle_of_left182 hleft hK hR.le hR2 hlo hhi hIm hno
  have hM' : ∀ u ∈ Metric.sphere ρ R,
      ‖logDeriv riemannZeta u‖ ≤ K * (2 * Real.log (|ρ.im| + 2)) :=
    fun u hu => hM u (by rwa [Metric.mem_sphere, dist_eq_norm] at hu)
  have hprinc := re_logDeriv_ge_one_div_sub_two_mul (f := riemannZeta) hR hm hzρ him hre hd
    hU hball hh_diff hh_ne hfac hM'
  have hL1 : 1 ≤ Real.log (|ρ.im| + 2) := by
    have h4 : 4 ≤ |ρ.im| + 2 := by linarith
    have h := Real.log_le_log (by norm_num) h4
    rw [Real.log_four_eq] at h
    nlinarith [Real.log_two_gt_d9]
  have hKL : 4 * K * Real.log (|ρ.im| + 2) ≤ 4 * K * (Real.log (|ρ.im| + 2)) ^ 2 := by
    have h0 : 0 ≤ 4 * K * Real.log (|ρ.im| + 2) :=
      mul_nonneg (by linarith) (Real.log_nonneg (by linarith [abs_nonneg ρ.im]))
    calc 4 * K * Real.log (|ρ.im| + 2)
        = (4 * K * Real.log (|ρ.im| + 2)) * 1 := by ring
      _ ≤ (4 * K * Real.log (|ρ.im| + 2)) * Real.log (|ρ.im| + 2) :=
          mul_le_mul_of_nonneg_left hL1 h0
      _ = 4 * K * (Real.log (|ρ.im| + 2)) ^ 2 := by ring
  have hprinc' : (logDeriv riemannZeta z).re
      ≥ 1 / (z.re - ρ.re) - 2 * (K * (2 * Real.log (|ρ.im| + 2))) := hprinc
  nlinarith [hprinc', hKL]

/-- **Near principal part at a zero of `ζ` from isolation** (tier B, assembled).
Under `LeftLogDerivHyp182 c K`, for a zero `ρ` of `ζ` with `|Im ρ| ≥ 2` isolated
in `closedBall ρ (2R)` (`0 < R ≤ 2`, and `1` outside `ball ρ (2R)`), with the
circle `|u-ρ| = R` in the left strip `1/2 - c ≤ Re ≤ 1` at height `≥ 2`:

  `Re(ζ'/ζ)(σ+i·Im ρ) ≥ 1/(σ-β) - 4K·log²(|Im ρ|+2)` for `β < σ` and `σ - β ≤ R/2`.

This is the full chain "isolation + left log-derivative bound ⟹ principal
part", with the divisor/order factorization supplied by
`exists_factorization_riemannZeta_of_isolation`. -/
theorem re_logDeriv_zeta_ge_principal_part_near_of_isolation {c K : ℝ}
    (hleft : LeftLogDerivHyp182 c K) (hK : 0 ≤ K) {ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hR2 : R ≤ 2) (hρ : riemannZeta ρ = 0) (hρim : 2 ≤ |ρ.im|)
    (hzρ : z ≠ ρ) (him : z.im = ρ.im) (hre : ρ.re < z.re) (hd : z.re - ρ.re ≤ R / 2)
    (h1 : (1 : ℂ) ∉ Metric.ball ρ (2 * R))
    (hiso : ∀ w : ℂ, w ∈ Metric.closedBall ρ (2 * R) → riemannZeta w = 0 → w = ρ)
    (hlo : ∀ w : ℂ, ‖w - ρ‖ = R → 1 / 2 - c ≤ w.re)
    (hhi : ∀ w : ℂ, ‖w - ρ‖ = R → w.re ≤ 1)
    (hIm : ∀ w : ℂ, ‖w - ρ‖ = R → 2 ≤ |w.im|) :
    (logDeriv riemannZeta z).re
      ≥ 1 / (z.re - ρ.re) - 4 * K * (Real.log (|ρ.im| + 2)) ^ 2 := by
  obtain ⟨m, h, hm, hhd, hhne, hfac⟩ :=
    exists_factorization_riemannZeta_of_isolation (ρ := ρ) (R' := 2 * R) (by linarith) hρ h1 hiso
  have hno : ∀ w : ℂ, ‖w - ρ‖ = R → riemannZeta w ≠ 0 := by
    intro w hw hw0
    have hmem : w ∈ Metric.closedBall ρ (2 * R) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith [norm_nonneg (w - ρ)]
    have hwρ : w = ρ := hiso w hmem hw0
    rw [hwρ, sub_self, norm_zero] at hw
    linarith
  exact re_logDeriv_zeta_ge_principal_part_near hleft hK hR hR2 hm hρim hzρ him hre hd
    Metric.isOpen_ball (Metric.closedBall_subset_ball (by linarith)) hhd hhne hfac hlo hhi hIm hno

end

end ProofGen.Erdos479
