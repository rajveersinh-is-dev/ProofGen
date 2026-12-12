module

public import ProofGen.Erdos479.Phase180ArgPrinciple

/-!
# Erdős Problem 479, Wall 1: the argument principle on a circle

## Goal

The circle analogue of Phase 180's rectangle argument principle: a zero-counting
tool for the completion `Ξ` that is independent of Jensen's formula,

  `(2πi)⁻¹ ∮_{|z-c|=R} f'/f = (number of zeros of f inside the disc, with multiplicity)`,

together with the quantitative corollary

  `N ≤ R · sup_{|z-c|=R} ‖f'/f‖`.

## What is delivered

* `circleIntegral_logDeriv_eq_zero`: if `f` is differentiable and zero-free on an
  open neighbourhood of the closed disc, then `∮ f'/f = 0` (Cauchy–Goursat for
  the logarithmic derivative, from Mathlib's disk version).
* `circleIntegral_inv_sub`: for `w` inside the circle, `∮ (z − w)⁻¹ = 2πi`
  (Mathlib's `circleIntegral.integral_sub_inv_of_mem_ball`).
* `circleIntegral_logDeriv_factor`: the argument principle in the factored form
  `f = (∏ w ∈ s, (· − w) ^ m w) · h` with `h` differentiable and zero-free on a
  neighbourhood of the closed disc and all `w ∈ s` inside the disc:
  `∮ f'/f = 2πi · ∑ m w`.
* `norm_circleIntegral_le`, `norm_two_pi_I_inv_smul_circleIntegral_le`: the norm
  bounds `‖∮ g‖ ≤ 2πR·M` and `‖(2πi)⁻¹ ∮ g‖ ≤ R·M` for `‖g‖ ≤ M` on the circle.
* `sum_multiplicity_le_radius_mul`: the zero-counting bound `∑ m w ≤ R·M`.
* `exists_one_le_multiplicity_of_circleIntegral_ne_zero`: a nonzero circle
  integral forces a zero of multiplicity at least one in `s`.

## Honest status

As in Phase 180, the argument principle is stated in the *factored* form: the
input is a factorization `f = P·h` with `h` zero-free on a neighbourhood of the
disc, which is exactly the data "the zeros of `f` in the disc are `s` with
multiplicities `m`". Passing from `analyticOrderAt`/`divisor` data to this
factorization is the remaining bridge, not formalized here.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset MeasureTheory
open scoped Topology

noncomputable section

/-! ## The zero-free case -/

/-- **Cauchy–Goursat for the logarithmic derivative on a disc.** If `f` is complex
differentiable and nonvanishing on an open neighbourhood `U` of the closed disc
`closedBall c R` (`R > 0`), then `∮_{|z-c|=R} f'/f = 0`.

Indeed `logDeriv f = f'/f` is differentiable on `U`, hence on the open disc, and
continuous on the closed disc, so Mathlib's disk Cauchy theorem
`DiffContOnCl.circleIntegral_eq_zero` applies. -/
theorem circleIntegral_logDeriv_eq_zero {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hne : ∀ z ∈ U, f z ≠ 0) :
    circleIntegral (logDeriv f) c R = 0 := by
  have hlogf_diff : DifferentiableOn ℂ (logDeriv f) U := by
    intro z hz
    have hzan : AnalyticAt ℂ f z := hf.analyticAt (hU.mem_nhds hz)
    exact (hzan.deriv.differentiableAt.div hzan.differentiableAt (hne z hz)).differentiableWithinAt
  exact DiffContOnCl.circleIntegral_eq_zero hR.le
    (DiffContOnCl.mk_ball (hlogf_diff.mono (Metric.ball_subset_closedBall.trans hball))
      (hlogf_diff.continuousOn.mono hball))

/-! ## The residue of `1/(z − w)` on a circle -/

/-- For `w` inside the circle `|z − c| = R`, `∮ (z − w)⁻¹ = 2πi`.
This is Mathlib's `circleIntegral.integral_sub_inv_of_mem_ball`. -/
theorem circleIntegral_inv_sub {c w : ℂ} {R : ℝ} (hw : w ∈ Metric.ball c R) :
    circleIntegral (fun z : ℂ => (z - w)⁻¹) c R = (2 : ℂ) * (Real.pi : ℂ) * Complex.I :=
  circleIntegral.integral_sub_inv_of_mem_ball hw

/-! ## Norm bounds -/

/-- **Norm bound for the circle integral:** if `‖g‖ ≤ M` on the circle `|z-c| = R`,
then `‖∮ g‖ ≤ 2πR·M`. -/
theorem norm_circleIntegral_le {g : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 ≤ R)
    (hM : ∀ z ∈ Metric.sphere c R, ‖g z‖ ≤ M) :
    ‖circleIntegral g c R‖ ≤ 2 * Real.pi * R * M :=
  circleIntegral.norm_integral_le_of_norm_le_const hR hM

/-- **Norm bound for the normalized circle integral:** if `‖g‖ ≤ M` on the
circle `|z-c| = R`, then `‖(2πi)⁻¹ ∮ g‖ ≤ R·M`. This is the exact constant
needed for zero counting. -/
theorem norm_two_pi_I_inv_smul_circleIntegral_le {g : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 ≤ R) (hM : ∀ z ∈ Metric.sphere c R, ‖g z‖ ≤ M) :
    ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * circleIntegral g c R‖ ≤ R * M :=
  circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR hM

/-! ## The argument principle on a circle -/

/-- **The argument principle on a circle, factored form.** Let `U` be an open
neighbourhood of the closed disc `closedBall c R` (`R > 0`), let `s : Finset ℂ`
be finitely many points inside the disc with multiplicities `m : ℂ → ℕ`, let `h`
be differentiable and zero-free on `U`, and let `f = (∏ w ∈ s, (· − w) ^ m w) · h`
on `U`. Then

  `∮_{|z-c|=R} f'/f = 2πi · ∑ w ∈ s, m w`.

This says that the circle integral of the logarithmic derivative counts the
zeros of `f` in the disc with multiplicity. It is the circle analogue of the
argument principle, reduced to Cauchy–Goursat on the disc
(`circleIntegral_logDeriv_eq_zero`) plus the residue `∮ (z − w)⁻¹ = 2πi`. -/
theorem circleIntegral_logDeriv_factor {f h : ℂ → ℂ} {s : Finset ℂ} {m : ℂ → ℕ}
    {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R)
    (hs : ∀ w ∈ s, w ∈ Metric.ball c R)
    (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hh_diff : DifferentiableOn ℂ h U) (hh_ne : ∀ z ∈ U, h z ≠ 0)
    (hfac : ∀ z ∈ U, f z = (∏ w ∈ s, (z - w) ^ m w) * h z) :
    circleIntegral (logDeriv f) c R
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (∑ w ∈ s, (m w : ℂ)) := by
  have hRle : 0 ≤ R := hR.le
  -- Points of the circle lie in `U` and are not in `s`.
  have hsphU : ∀ z ∈ Metric.sphere c R, z ∈ U :=
    fun z hz => hball (Metric.sphere_subset_closedBall hz)
  have hsph_ne : ∀ z ∈ Metric.sphere c R, ∀ w ∈ s, z ≠ w := by
    intro z hz w hw hzw
    have hzR : dist z c = R := Metric.mem_sphere.1 hz
    have hwR : dist w c < R := Metric.mem_ball.1 (hs w hw)
    rw [hzw] at hzR
    linarith
  -- The pointwise logarithmic-derivative identity on the circle.
  have hlog : ∀ z ∈ Metric.sphere c R,
      logDeriv f z = (∑ w ∈ s, (m w : ℂ) / (z - w)) + logDeriv h z := by
    intro z hz
    have hzU := hsphU z hz
    have hPz : (∏ w ∈ s, (z - w) ^ m w) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun w hw => pow_ne_zero _ (sub_ne_zero.mpr (hsph_ne z hz w hw))
    have hhz : h z ≠ 0 := hh_ne z hzU
    have hhd : DifferentiableAt ℂ h z := hh_diff.differentiableAt (hU.mem_nhds hzU)
    have hPd : DifferentiableAt ℂ (fun u : ℂ => ∏ w ∈ s, (u - w) ^ m w) z :=
      differentiableAt_prod_sub_pow
    have heq : f =ᶠ[𝓝 z] (fun y => (∏ w ∈ s, (y - w) ^ m w) * h y) := by
      filter_upwards [hU.mem_nhds hzU] with y hy
      exact hfac y hy
    have h1 : logDeriv f z
        = logDeriv ((fun y : ℂ => ∏ w ∈ s, (y - w) ^ m w) * h) z :=
      (logDeriv_congr_nhds heq).self_of_nhds
    rw [h1, logDeriv_mul z hPz hhz hPd hhd,
      logDeriv_prod_sub_pow (fun w hw => hsph_ne z hz w hw)]
  -- Circle integrability of the residue summands.
  have hInt_mul : ∀ w ∈ s, CircleIntegrable (fun z : ℂ => (m w : ℂ) * (z - w)⁻¹) c R := by
    intro w hw
    apply ContinuousOn.circleIntegrable hRle
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun z hz => sub_ne_zero.mpr (hsph_ne z hz w hw))
  have hInt_sum : CircleIntegrable (fun z : ℂ => ∑ w ∈ s, (m w : ℂ) / (z - w)) c R := by
    apply ContinuousOn.circleIntegrable hRle
    exact continuousOn_finsetSum _ fun w hw =>
      continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        (fun z hz => sub_ne_zero.mpr (hsph_ne z hz w hw))
  -- The logarithmic derivative of `h` is differentiable on `U`.
  have hlogh_diff : DifferentiableOn ℂ (logDeriv h) U := by
    intro z hz
    have hzan : AnalyticAt ℂ h z := hh_diff.analyticAt (hU.mem_nhds hz)
    exact (hzan.deriv.differentiableAt.div hzan.differentiableAt (hh_ne z hz)).differentiableWithinAt
  have hInt_h : CircleIntegrable (logDeriv h) c R :=
    ContinuousOn.circleIntegrable hRle fun z hz =>
      (hlogh_diff.differentiableAt (hU.mem_nhds (hsphU z hz))).continuousAt.continuousWithinAt
  -- Cauchy–Goursat for `h'/h`.
  have hzero_h : circleIntegral (logDeriv h) c R = 0 :=
    circleIntegral_logDeriv_eq_zero hR hU hball hh_diff hh_ne
  -- The sum of the residues.
  have hsum_int : circleIntegral (fun z : ℂ => ∑ w ∈ s, (m w : ℂ) / (z - w)) c R
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (∑ w ∈ s, (m w : ℂ)) := by
    have hfun : (fun z : ℂ => ∑ w ∈ s, (m w : ℂ) / (z - w))
        = fun z => ∑ w ∈ s, (m w : ℂ) * (z - w)⁻¹ := by
      funext z
      exact Finset.sum_congr rfl fun w _ => div_eq_mul_inv _ _
    rw [hfun, circleIntegral.integral_fun_sum hInt_mul]
    have hterm : ∀ w ∈ s, circleIntegral (fun z : ℂ => (m w : ℂ) * (z - w)⁻¹) c R
        = (m w : ℂ) * ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) := by
      intro w hw
      rw [circleIntegral.integral_const_mul, circleIntegral_inv_sub (hs w hw)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    push_cast
    ring
  calc circleIntegral (logDeriv f) c R
      = circleIntegral ((fun z : ℂ => ∑ w ∈ s, (m w : ℂ) / (z - w)) + logDeriv h) c R :=
        circleIntegral.integral_congr hRle fun z hz => hlog z hz
    _ = circleIntegral (fun z : ℂ => ∑ w ∈ s, (m w : ℂ) / (z - w)) c R
          + circleIntegral (logDeriv h) c R :=
        circleIntegral.integral_add hInt_sum hInt_h
    _ = ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (∑ w ∈ s, (m w : ℂ)) := by
        rw [hsum_int, hzero_h, add_zero]

/-! ## Corollaries: normalized identity, zero counting, multiplicity -/

/-- **Normalized argument principle on a circle:** in the setting of
`circleIntegral_logDeriv_factor`,
`(2πi)⁻¹ ∮ f'/f = ∑ w ∈ s, m w`. -/
theorem two_pi_I_inv_mul_circleIntegral_logDeriv_factor {f h : ℂ → ℂ} {s : Finset ℂ}
    {m : ℂ → ℕ} {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R)
    (hs : ∀ w ∈ s, w ∈ Metric.ball c R)
    (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hh_diff : DifferentiableOn ℂ h U) (hh_ne : ∀ z ∈ U, h z ≠ 0)
    (hfac : ∀ z ∈ U, f z = (∏ w ∈ s, (z - w) ^ m w) * h z) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * circleIntegral (logDeriv f) c R
      = ∑ w ∈ s, (m w : ℂ) := by
  have hmain := circleIntegral_logDeriv_factor hR hs hU hball hh_diff hh_ne hfac
  have hmain' : circleIntegral (logDeriv f) c R
      = (2 * (Real.pi : ℂ) * Complex.I) * (∑ w ∈ s, (m w : ℂ)) := by
    rw [hmain]
    push_cast
    ring
  have hK : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero]
  rw [hmain', ← mul_assoc, inv_mul_cancel₀ hK, one_mul]

/-- **Zero counting on a circle.** In the factored setting of
`circleIntegral_logDeriv_factor`, if `‖f'/f‖ ≤ M` on the circle, then the number of
zeros inside the disc, with multiplicity, is at most `R·M`:
`∑ w ∈ s, m w ≤ R·M`. -/
theorem sum_multiplicity_le_radius_mul {f h : ℂ → ℂ} {s : Finset ℂ} {m : ℂ → ℕ}
    {U : Set ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R)
    (hs : ∀ w ∈ s, w ∈ Metric.ball c R)
    (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hh_diff : DifferentiableOn ℂ h U) (hh_ne : ∀ z ∈ U, h z ≠ 0)
    (hfac : ∀ z ∈ U, f z = (∏ w ∈ s, (z - w) ^ m w) * h z)
    (hM : ∀ z ∈ Metric.sphere c R, ‖logDeriv f z‖ ≤ M) :
    (∑ w ∈ s, (m w : ℝ)) ≤ R * M := by
  have hid := two_pi_I_inv_mul_circleIntegral_logDeriv_factor hR hs hU hball
    hh_diff hh_ne hfac
  have hnorm := norm_two_pi_I_inv_smul_circleIntegral_le (g := logDeriv f) hR.le hM
  have hsum_norm : ‖(∑ w ∈ s, (m w : ℂ))‖ = ∑ w ∈ s, (m w : ℝ) := by
    set S := ∑ w ∈ s, (m w : ℂ) with hSdef
    set N := ∑ w ∈ s, (m w : ℝ) with hNdef
    have hS_re : S.re = N := by simp [hSdef, hNdef]
    have hS_im : S.im = 0 := by simp [hSdef]
    have hsq : ‖S‖ ^ 2 = N ^ 2 := by
      have h := RCLike.norm_sq_eq_def (K := ℂ) (z := S)
      simp only [RCLike.re_to_complex, RCLike.im_to_complex, hS_re, hS_im] at h
      rw [h]
      ring
    have h1 : ‖S‖ = Real.sqrt (‖S‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    rw [h1, hsq, Real.sqrt_sq (by positivity)]
  calc (∑ w ∈ s, (m w : ℝ)) = ‖(∑ w ∈ s, (m w : ℂ))‖ := hsum_norm.symm
    _ = ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * circleIntegral (logDeriv f) c R‖ := by
        rw [hid]
    _ ≤ R * M := hnorm

/-- The quantitative consistency form of the argument principle:
`‖(2πi)⁻¹ ∮ f'/f − ∑ m w‖ ≤ R·M` whenever `‖f'/f‖ ≤ M` on the circle. In the
factored setting the left-hand side is exactly zero, so this is the statement
that the count `∑ m w` fits in the budget `R·M`. -/
theorem norm_two_pi_I_inv_mul_circleIntegral_logDeriv_sub_sum_le {f h : ℂ → ℂ}
    {s : Finset ℂ} {m : ℂ → ℕ} {U : Set ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R)
    (hs : ∀ w ∈ s, w ∈ Metric.ball c R)
    (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hh_diff : DifferentiableOn ℂ h U) (hh_ne : ∀ z ∈ U, h z ≠ 0)
    (hfac : ∀ z ∈ U, f z = (∏ w ∈ s, (z - w) ^ m w) * h z)
    (hM : ∀ z ∈ Metric.sphere c R, ‖logDeriv f z‖ ≤ M) :
    ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * circleIntegral (logDeriv f) c R
      - ∑ w ∈ s, (m w : ℂ)‖ ≤ R * M := by
  have hM0 : 0 ≤ M := by
    have hz : c + (R : ℂ) ∈ Metric.sphere c R := by
      rw [Metric.mem_sphere, dist_eq_norm]
      simp [abs_of_pos hR]
    exact (norm_nonneg _).trans (hM _ hz)
  rw [two_pi_I_inv_mul_circleIntegral_logDeriv_factor hR hs hU hball hh_diff hh_ne hfac,
    sub_self, norm_zero]
  exact mul_nonneg hR.le hM0

/-- **A nonzero circle integral forces a zero of multiplicity at least one.**
In the factored setting, if `∮ f'/f ≠ 0`, then some `w ∈ s` has `m w ≥ 1`. -/
theorem exists_one_le_multiplicity_of_circleIntegral_ne_zero {f h : ℂ → ℂ} {s : Finset ℂ}
    {m : ℂ → ℕ} {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R)
    (hs : ∀ w ∈ s, w ∈ Metric.ball c R)
    (hU : IsOpen U) (hball : Metric.closedBall c R ⊆ U)
    (hh_diff : DifferentiableOn ℂ h U) (hh_ne : ∀ z ∈ U, h z ≠ 0)
    (hfac : ∀ z ∈ U, f z = (∏ w ∈ s, (z - w) ^ m w) * h z)
    (hne : circleIntegral (logDeriv f) c R ≠ 0) :
    ∃ w ∈ s, 1 ≤ m w := by
  have hid := two_pi_I_inv_mul_circleIntegral_logDeriv_factor hR hs hU hball
    hh_diff hh_ne hfac
  have hS : (∑ w ∈ s, (m w : ℂ)) ≠ 0 := by
    intro h0
    apply hne
    have hK : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero]
    calc circleIntegral (logDeriv f) c R
        = (2 * (Real.pi : ℂ) * Complex.I)
            * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * circleIntegral (logDeriv f) c R) := by
          rw [mul_inv_cancel_left₀ hK]
      _ = (2 * (Real.pi : ℂ) * Complex.I) * (∑ w ∈ s, (m w : ℂ)) := by rw [hid]
      _ = 0 := by rw [h0, mul_zero]
  have hN : (∑ w ∈ s, m w) ≠ 0 := by
    intro h0
    apply hS
    have hall : ∀ w ∈ s, m w = 0 := by
      intro w hw
      have hle : m w ≤ ∑ w ∈ s, m w :=
        Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hw
      omega
    exact Finset.sum_eq_zero fun w hw => by rw [hall w hw]; simp
  by_contra hcon
  push Not at hcon
  exact hN (Finset.sum_eq_zero fun w hw => by
    have := hcon w hw
    omega)

end

end ProofGen.Erdos479
