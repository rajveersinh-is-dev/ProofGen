module

public import ProofGen.Erdos479.Phase199LocalCountAudit
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.PSeries

/-!
# Phase 201: zero repulsion from the exact partial fractions (weighted-sum audit)

## The corrected mean-value identity

The proposed route integrates the principal-part form
`ζ'/ζ = w₀ (1/(z-ρ₀) + 1/ρ₀) + rest` over the circle `|z - ρ₀| = r` and uses the
claim "the mean of `Re (1/(z-ρ))` is `1` for `ρ` inside the circle and `0`
outside".  **That claim is false.**  The mean of `1/(z-ρ)` over `|z-c| = r` is
`0` for `ρ` inside and `1/(c-ρ)` for `ρ` outside
(`circleAverage_inv_sub_eq_zero_of_mem_ball`, `circleAverage_inv_sub_eq_of_lt`).
What does have mean `1` (inside) / `0` (outside) is the *winding kernel*
`(z-c)/(z-ρ)` (`circleAverage_sub_div_sub_eq_indicator`), i.e. the argument
principle: the integration kernel must carry the factor `(z - c)`.

## The exact weighted-sum identity

The correctly weighted summand of the logarithmic derivative is
`w(ρ)(1/(z-ρ) + 1/ρ) = w(ρ) z /((z-ρ)ρ)`, and

`circleAverage (fun z => Re ((z-c)(1/(z-ρ) + 1/ρ))) = 1` if `ρ` is inside,
`0` if outside (`circleAverage_re_mul_inv_sub_eq_indicator`),

because the `1/ρ` term averages to `0` (`circleAverage_sub_center_eq_zero`).
Summing over a finite set gives the exact finite version of the weighted-sum
identity (`circleAverage_re_mul_finset_sum_inv_sub`), and the count bound with
the exact error term `sup ‖(z-c) Σ w (1/(z-ρ) + 1/ρ)‖`
(`finset_weighted_count_le_of_norm_bound`, `finset_weighted_count_le_of_sup_norm`).

## The obstruction

For the *infinite* zero sum the same bound needs
`Σ'ρ w(ρ) ∫ |z-c|/|z-ρ| < ∞`, i.e. control of the **first moment**
`Σ_ρ w(ρ)/‖ρ‖` (the circle average of `r/|z-ρ|` decays like `r/‖ρ‖`).
Only the second moment `Σ w(ρ)/‖ρ‖²` is known (Phase 191), and it does not
imply the first (`not_forall_summable_div_of_summable_div_sq`).  The `h log T`
comparison is exact: the weighted-sum error `r·M` meets the target
`C·r·log T` iff `M ≤ C log T`, and it repels iff `r·M < 1`
(`mul_le_mul_log_of_le`, `repulsion_of_mul_lt_one`); when `M > C log T`
the bound fails the target at the repulsion boundary `r = 1/M`
(`weighted_error_not_target`).  This is the same obstruction Phase 198/199
recorded for the vertical integral and Jensen.

Everything here is unconditional.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Metric Real
open scoped Topology

noncomputable section

/-! ## 1. Mean values of one principal part over a circle -/

/-- A point `z` of the circle `|z - c| = r` is not an excluded point `ρ`. -/
theorem ne_of_mem_sphere_of_not_mem201 {c ρ z : ℂ} {r : ℝ} (hz : z ∈ Metric.sphere c r)
    (hρ : ρ ∉ Metric.sphere c r) : z ≠ ρ := fun h => hρ (h ▸ hz)

/-- On the circle `|z - c| = r` with `r > 0`, `z ≠ c`. -/
theorem ne_center_of_mem_sphere201 {c : ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ Metric.sphere c r) : z ≠ c := by
  intro h
  have h0 : (0 : ℝ) = r := by simpa [h] using hz
  exact hr.ne' h0.symm

/-- `2πi ≠ 0`. -/
theorem two_pi_I_ne_zero201 : (2 * π * Complex.I : ℂ) ≠ 0 := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  simp [hπ]

/-- The mean of `z - c` over every circle centred at `c` is `0`. -/
theorem circleAverage_sub_center_eq_zero {c : ℂ} (r : ℝ) :
    circleAverage (fun z => z - c) c r = 0 := by
  rw [← circleAverage_abs_radius]
  rcases eq_or_lt_of_le (abs_nonneg r) with h | hR
  · rw [← h]
    simp [circleAverage_zero]
  · rw [circleAverage_eq_circleIntegral (F := ℂ) hR.ne']
    have hcongr : (∮ z in C(c, |r|), (z - c)⁻¹ • (fun z => z - c) z)
        = ∮ z in C(c, |r|), (1 : ℂ) := by
      refine circleIntegral.integral_congr hR.le (fun z hz => ?_)
      have hzc : z ≠ c := ne_center_of_mem_sphere201 hR hz
      rw [smul_eq_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hzc)]
    rw [hcongr,
      show (∮ z in C(c, |r|), (1 : ℂ)) = 0 from by
        simpa using circleIntegral.integral_sub_zpow_of_ne (n := 0) (by norm_num) c c |r|,
      smul_zero]

/-- **Winding kernel.** The mean of `z ↦ (z - c)/(z - ρ)` over the circle of
centre `c` and radius `r > 0` is the winding number of the circle around `ρ`:
`1` if `‖ρ - c‖ < r`, `0` if `r < ‖ρ - c‖`. -/
theorem circleAverage_sub_div_sub_eq_indicator {c ρ : ℂ} {r : ℝ} (hr : 0 < r)
    (hρ : ρ ∉ Metric.sphere c r) :
    circleAverage (fun z => (z - c) / (z - ρ)) c r = if ‖ρ - c‖ < r then 1 else 0 := by
  have hR : r ≠ 0 := hr.ne'
  rw [circleAverage_eq_circleIntegral (F := ℂ) hR]
  have hcongr :
      (∮ z in C(c, r), (z - c)⁻¹ • (fun z => (z - c) / (z - ρ)) z)
        = ∮ z in C(c, r), (z - ρ)⁻¹ := by
    refine circleIntegral.integral_congr hr.le (fun z hz => ?_)
    have hzc : z ≠ c := ne_center_of_mem_sphere201 hr hz
    have hzρ : z ≠ ρ := ne_of_mem_sphere_of_not_mem201 hz hρ
    have hfun : (fun z => (z - c) / (z - ρ)) z = (z - c) / (z - ρ) := rfl
    rw [hfun, smul_eq_mul, div_eq_mul_inv, ← mul_assoc,
      inv_mul_cancel₀ (sub_ne_zero.mpr hzc), one_mul]
  rw [hcongr]
  by_cases h : ‖ρ - c‖ < r
  · rw [ite_eq_left h]
    have hmem : ρ ∈ Metric.ball c r := by
      rw [mem_ball, dist_eq_norm]
      exact h
    rw [circleIntegral.integral_sub_inv_of_mem_ball hmem, smul_eq_mul]
    exact inv_mul_cancel₀ two_pi_I_ne_zero201
  · rw [ite_eq_right h]
    have hne : ‖ρ - c‖ ≠ r := fun he => hρ (by rwa [mem_sphere, dist_eq_norm])
    have hgt : r < ‖ρ - c‖ := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne)
    have hout : ρ ∉ Metric.closedBall c r := by
      rw [mem_closedBall, dist_eq_norm]
      linarith
    have hcont' : ContinuousOn (fun z => (z - ρ)⁻¹) (Metric.closedBall c r) :=
      ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h0 =>
        hout (sub_eq_zero.mp h0 ▸ hz)
    have hdiff' : ∀ z ∈ Metric.ball c r \ (∅ : Set ℂ),
        DifferentiableAt ℂ (fun z => (z - ρ)⁻¹) z := by
      intro z hz
      refine (differentiableAt_id.sub_const ρ).inv ?_
      exact sub_ne_zero.mpr fun h0 => hout (by rw [← h0]; exact ball_subset_closedBall hz.1)
    rw [Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
      Set.countable_empty hcont' hdiff', smul_zero]

/-- **Winding kernel, real part.** The mean of `Re ((z - c)/(z - ρ))` is `1` if
`ρ` is inside the circle and `0` if it is outside. -/
theorem circleAverage_re_sub_div_sub_eq_indicator {c ρ : ℂ} {r : ℝ} (hr : 0 < r)
    (hρ : ρ ∉ Metric.sphere c r) :
    circleAverage (fun z => ((z - c) / (z - ρ)).re) c r = if ‖ρ - c‖ < r then 1 else 0 := by
  have hint : CircleIntegrable (fun z => (z - c) / (z - ρ)) c r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact ContinuousOn.div (continuousOn_id.sub continuousOn_const)
      (continuousOn_id.sub continuousOn_const) fun z hz h0 =>
        ne_of_mem_sphere_of_not_mem201 hz hρ (sub_eq_zero.mp h0)
  have hcomm := Complex.reCLM.circleAverage_comp_comm hint
  rw [circleAverage_sub_div_sub_eq_indicator hr hρ] at hcomm
  have hcomm' : circleAverage (Complex.reCLM ∘ fun z => (z - c) / (z - ρ)) c r
      = if ‖ρ - c‖ < r then (1 : ℝ) else 0 := by
    rw [hcomm]
    by_cases h : ‖ρ - c‖ < r <;> simp [h]
  rw [← hcomm']
  apply circleAverage_congr_sphere
  intro z _
  rw [Function.comp_apply, Complex.reCLM_apply]

/-- **Route correction.** The mean of `z ↦ 1/(z - ρ)` over a circle containing
`ρ` is `0`, not `1`: both poles of `(z-c)⁻¹(z-ρ)⁻¹` lie inside and their
residues cancel.

This is the identity that the proposed Jensen-free route mis-states; the
correct count kernel is `(z-c)/(z-ρ)` (`circleAverage_sub_div_sub_eq_indicator`). -/
theorem circleAverage_inv_sub_eq_zero_of_mem_ball {c ρ : ℂ} {r : ℝ} (hr : 0 < r)
    (hρc : ρ ≠ c) (h : ‖ρ - c‖ < r) :
    circleAverage (fun z => (z - ρ)⁻¹) c r = 0 := by
  have hR : r ≠ 0 := hr.ne'
  rw [circleAverage_eq_circleIntegral (F := ℂ) hR]
  have hcongr :
      (∮ z in C(c, r), (z - c)⁻¹ • (fun z => (z - ρ)⁻¹) z)
        = (ρ - c)⁻¹ * ∮ z in C(c, r), ((z - ρ)⁻¹ - (z - c)⁻¹) := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hr.le (fun z hz => ?_)
    have hzc : z ≠ c := ne_center_of_mem_sphere201 hr hz
    have hzρ : z ≠ ρ := fun h0 => by
      have h1 : ‖ρ - c‖ = r := by rw [← h0]; simpa using hz
      linarith
    rw [smul_eq_mul]
    have hzc' : z - c ≠ 0 := sub_ne_zero.mpr hzc
    have hzρ' : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
    have hρc' : ρ - c ≠ 0 := sub_ne_zero.mpr hρc
    field_simp [hzc', hzρ', hρc']
    ring
  rw [hcongr]
  have hmem : ρ ∈ Metric.ball c r := by
    rwa [mem_ball, dist_eq_norm]
  have hcontρ : CircleIntegrable (fun z => (z - ρ)⁻¹) c r := by
    apply ContinuousOn.circleIntegrable hr.le
    refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h0 => ?_
    have h1 : ‖ρ - c‖ = r := by rw [← sub_eq_zero.mp h0]; simpa using hz
    linarith
  have hcontc : CircleIntegrable (fun z => (z - c)⁻¹) c r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h0 =>
      ne_center_of_mem_sphere201 hr hz (sub_eq_zero.mp h0)
  rw [circleIntegral.integral_sub hcontρ hcontc,
    circleIntegral.integral_sub_inv_of_mem_ball hmem,
    circleIntegral.integral_sub_center_inv c hR, sub_self, mul_zero, smul_zero]

/-- The mean of `z ↦ 1/(z - ρ)` over a circle *not* containing `ρ` is
`1/(c - ρ)`: the harmonic mean-value property of the analytic `(z - ρ)⁻¹`. -/
theorem circleAverage_inv_sub_eq_of_lt {c ρ : ℂ} {r : ℝ} (hr : 0 < r)
    (h : r < ‖ρ - c‖) :
    circleAverage (fun z => (z - ρ)⁻¹) c r = (c - ρ)⁻¹ := by
  have hR : r ≠ 0 := hr.ne'
  rw [circleAverage_eq_circleIntegral (F := ℂ) hR]
  have hmem : ρ ∉ Metric.closedBall c r := by
    rw [mem_closedBall, dist_eq_norm]
    linarith
  have hcont : ContinuousOn (fun z => (z - ρ)⁻¹) (Metric.closedBall c r) :=
    ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h0 =>
      hmem (sub_eq_zero.mp h0 ▸ hz)
  have hdiff : ∀ z ∈ Metric.ball c r \ (∅ : Set ℂ),
      DifferentiableAt ℂ (fun z => (z - ρ)⁻¹) z := by
    intro z hz
    refine (differentiableAt_id.sub_const ρ).inv (sub_ne_zero.mpr fun h0 => hmem ?_)
    rw [← h0]
    exact ball_subset_closedBall hz.1
  rw [Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable hr
    Set.countable_empty hcont hdiff]
  rw [smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero201, one_smul]

/-! ## 2. The weighted summand `w (1/(z-ρ) + 1/ρ)` -/

/-- **Scalar multiple of the winding kernel.** -/
theorem circleAverage_mul_div_sub_eq_indicator {c ρ : ℂ} {r : ℝ} (hr : 0 < r)
    (hρ : ρ ∉ Metric.sphere c r) (w : ℂ) :
    circleAverage (fun z => w * ((z - c) / (z - ρ))) c r
      = w * (if ‖ρ - c‖ < r then 1 else 0) := by
  rw [show (fun z => w * ((z - c) / (z - ρ))) = fun z => w • ((z - c) / (z - ρ)) from by
    funext z
    rw [smul_eq_mul]]
  rw [circleAverage_fun_smul, circleAverage_sub_div_sub_eq_indicator hr hρ, smul_eq_mul]

/-- **Weighted summand, single zero (complex form).** For `ρ` off the circle,

`circleAverage (fun z => (z-c) * w * (1/(z-ρ) + 1/ρ)) = w` if `ρ` is inside and
`0` if outside.

The `1/ρ` term contributes `0` because the mean of `z - c` vanishes
(`circleAverage_sub_center_eq_zero`); the `1/(z-ρ)` term is the winding kernel. -/
theorem circleAverage_mul_inv_sub_eq_indicator {c ρ : ℂ} {r : ℝ} (hr : 0 < r)
    (hρ : ρ ∉ Metric.sphere c r) (w : ℕ) :
    circleAverage (fun z => (z - c) * ((w : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹))) c r
      = (w : ℂ) * (if ‖ρ - c‖ < r then 1 else 0) := by
  have hfun : (fun z => (z - c) * ((w : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)))
      = fun z => (w : ℂ) * ((z - c) / (z - ρ)) + ((w : ℂ) * ρ⁻¹) * (z - c) := by
    funext z
    rw [div_eq_mul_inv]
    ring
  have h1 : CircleIntegrable (fun z => (w : ℂ) * ((z - c) / (z - ρ))) c r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact continuousOn_const.mul (ContinuousOn.div (continuousOn_id.sub continuousOn_const)
      (continuousOn_id.sub continuousOn_const) fun z hz h0 =>
        ne_of_mem_sphere_of_not_mem201 hz hρ (sub_eq_zero.mp h0))
  have h2 : CircleIntegrable (fun z => ((w : ℂ) * ρ⁻¹) * (z - c)) c r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
  rw [hfun, circleAverage_fun_add h1 h2, circleAverage_mul_div_sub_eq_indicator hr hρ,
    show circleAverage (fun z => ((w : ℂ) * ρ⁻¹) * (z - c)) c r = 0 by
      rw [show (fun z => ((w : ℂ) * ρ⁻¹) * (z - c)) = fun z => ((w : ℂ) * ρ⁻¹) • (z - c) from by
        funext z
        rw [smul_eq_mul]]
      rw [circleAverage_fun_smul, circleAverage_sub_center_eq_zero, smul_zero],
    add_zero]

/-- **Weighted summand, single zero (real part).** -/
theorem circleAverage_re_mul_inv_sub_eq_indicator {c ρ : ℂ} {r : ℝ} (hr : 0 < r)
    (hρ : ρ ∉ Metric.sphere c r) (w : ℕ) :
    circleAverage (fun z => (((z - c) * ((w : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹))).re)) c r
      = if ‖ρ - c‖ < r then (w : ℝ) else 0 := by
  have hint : CircleIntegrable
      (fun z => (z - c) * ((w : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹))) c r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact (continuousOn_id.sub continuousOn_const).mul (continuousOn_const.mul
      ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h0 =>
        ne_of_mem_sphere_of_not_mem201 hz hρ (sub_eq_zero.mp h0)).add continuousOn_const))
  have hcomm := Complex.reCLM.circleAverage_comp_comm hint
  rw [circleAverage_mul_inv_sub_eq_indicator hr hρ w] at hcomm
  have hcongr : circleAverage (fun z => (((z - c) * ((w : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹))).re)) c r
      = circleAverage (Complex.reCLM ∘
          fun z => (z - c) * ((w : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹))) c r := by
    apply circleAverage_congr_sphere
    intro z _
    rw [Function.comp_apply, Complex.reCLM_apply]
  rw [hcongr, hcomm, Complex.reCLM_apply]
  by_cases h : ‖ρ - c‖ < r <;> simp [h]

/-- **Finite weighted-sum identity (complex form).** -/
theorem circleAverage_mul_finset_sum_inv_sub {c : ℂ} {r : ℝ} (hr : 0 < r) {s : Finset ℂ}
    (hs : ∀ ρ ∈ s, ρ ∉ Metric.sphere c r) (w : ℂ → ℕ) :
    circleAverage (fun z => (z - c) *
        ∑ ρ ∈ s, (w ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)) c r
      = ∑ ρ ∈ s.filter (fun ρ => ‖ρ - c‖ < r), (w ρ : ℂ) := by
  have hpoint : ∀ z, (z - c) * ∑ ρ ∈ s, (w ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)
      = ∑ ρ ∈ s, (z - c) * ((w ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)) := by
    intro z
    rw [Finset.mul_sum]
  simp only [hpoint]
  rw [circleAverage_fun_sum (h := fun ρ hρ => by
    apply ContinuousOn.circleIntegrable hr.le
    exact (continuousOn_id.sub continuousOn_const).mul (continuousOn_const.mul
      ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h0 =>
        ne_of_mem_sphere_of_not_mem201 hz (hs ρ hρ) (sub_eq_zero.mp h0)).add
        continuousOn_const)))]
  have htermS : ∑ ρ ∈ s, circleAverage
        (fun z => (z - c) * ((w ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹))) c r
      = ∑ ρ ∈ s, (w ρ : ℂ) * (if ‖ρ - c‖ < r then 1 else 0) :=
    Finset.sum_congr rfl fun ρ hρ =>
      circleAverage_mul_inv_sub_eq_indicator hr (hs ρ hρ) (w ρ)
  rw [htermS]
  rw [show (∑ ρ ∈ s, (w ρ : ℂ) * (if ‖ρ - c‖ < r then 1 else 0))
      = ∑ ρ ∈ s, if ‖ρ - c‖ < r then (w ρ : ℂ) else 0 from
    Finset.sum_congr rfl fun ρ _ => by
      by_cases h : ‖ρ - c‖ < r <;> simp [h]]
  rw [← Finset.sum_filter]

/-- **Finite weighted-sum identity (real part).** For a finite set `s` of points
off the circle `|z - c| = r` and weights `w ≥ 0`,

`circleAverage (fun z => Re ((z-c) Σ_{ρ∈s} w(ρ)(1/(z-ρ) + 1/ρ))) = Σ_{ρ∈s, |ρ-c|<r} w(ρ)`.

This is the exact finite version of the weighted-sum identity for the principal
part of `ζ'/ζ`: for a finite truncation of the zeros it is unconditional. -/
theorem circleAverage_re_mul_finset_sum_inv_sub {c : ℂ} {r : ℝ} (hr : 0 < r) {s : Finset ℂ}
    (hs : ∀ ρ ∈ s, ρ ∉ Metric.sphere c r) (w : ℂ → ℕ) :
    circleAverage (fun z => (((z - c) *
        ∑ ρ ∈ s, (w ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)).re)) c r
      = ∑ ρ ∈ s.filter (fun ρ => ‖ρ - c‖ < r), (w ρ : ℝ) := by
  have hint : CircleIntegrable
      (fun z => (z - c) * ∑ ρ ∈ s, (w ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)) c r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact (continuousOn_id.sub continuousOn_const).mul
      (continuousOn_finsetSum _ fun ρ hρ =>
        continuousOn_const.mul
          ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h0 =>
            ne_of_mem_sphere_of_not_mem201 hz (hs ρ hρ) (sub_eq_zero.mp h0)).add
            continuousOn_const))
  have hcomm := Complex.reCLM.circleAverage_comp_comm hint
  rw [circleAverage_mul_finset_sum_inv_sub hr hs w] at hcomm
  have hcongr : circleAverage (fun z => (((z - c) *
        ∑ ρ ∈ s, (w ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)).re)) c r
      = circleAverage (Complex.reCLM ∘
          fun z => (z - c) * ∑ ρ ∈ s, (w ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)) c r := by
    apply circleAverage_congr_sphere
    intro z _
    rw [Function.comp_apply, Complex.reCLM_apply]
  rw [hcongr, hcomm, map_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [Complex.reCLM_apply, Complex.natCast_re]

/-- **Count bound with exact error (finite truncation).** If the weighted zero sum
is bounded by `M` on the circle `|z - c| = r`, then the number of weighted zeros
inside is at most `M`:

`Σ_{ρ∈s, |ρ-c|<r} w(ρ) ≤ M` whenever `‖(z-c) Σ_{ρ∈s} w(ρ)(1/(z-ρ)+1/ρ)‖ ≤ M`
on the circle.

`M` is the quantity that needs the first moment of the zero sum
(`finset_weighted_count_le_of_sup_norm` isolates `r · sup`). -/
theorem finset_weighted_count_le_of_norm_bound {c : ℂ} {r M : ℝ} (hr : 0 < r)
    {s : Finset ℂ} (hs : ∀ ρ ∈ s, ρ ∉ Metric.sphere c r) (w : ℂ → ℕ)
    (hM : ∀ z ∈ Metric.sphere c r,
      ‖(z - c) * ∑ ρ ∈ s, (w ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)‖ ≤ M) :
    ∑ ρ ∈ s.filter (fun ρ => ‖ρ - c‖ < r), (w ρ : ℝ) ≤ M := by
  have hid := circleAverage_re_mul_finset_sum_inv_sub hr hs w
  rw [← hid]
  have hcont1 : CircleIntegrable
      (fun z => (((z - c) * ∑ ρ ∈ s, (w ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)).re)) c r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact Complex.continuous_re.comp_continuousOn ((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_finsetSum _ fun ρ hρ =>
        continuousOn_const.mul
          ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h0 =>
            ne_of_mem_sphere_of_not_mem201 hz (hs ρ hρ) (sub_eq_zero.mp h0)).add
            continuousOn_const)))
  have hcont2 : CircleIntegrable
      (fun z => ‖(z - c) * ∑ ρ ∈ s, (w ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)‖) c r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact continuous_norm.comp_continuousOn ((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_finsetSum _ fun ρ hρ =>
        continuousOn_const.mul
          ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h0 =>
            ne_of_mem_sphere_of_not_mem201 hz (hs ρ hρ) (sub_eq_zero.mp h0)).add
            continuousOn_const)))
  have hstep1 : circleAverage (fun z => (((z - c) *
        ∑ ρ ∈ s, (w ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)).re)) c r
      ≤ circleAverage (fun z => ‖(z - c) *
        ∑ ρ ∈ s, (w ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)‖) c r := by
    apply circleAverage_mono hcont1 hcont2
    intro z _
    exact Complex.re_le_norm _
  have hstep2 : circleAverage (fun z => ‖(z - c) *
        ∑ ρ ∈ s, (w ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)‖) c r ≤ M := by
    apply circleAverage_mono_on_of_le_circle hcont2
    intro z hz
    exact hM z (by rwa [abs_of_pos hr] at hz)
  exact hstep1.trans hstep2

/-- **Count bound, weighted-sum form.** The same bound with the supremum of the
zero sum isolated: `Σ_{inside} w ≤ r · sup_{circle} ‖Σ w (1/(z-ρ)+1/ρ)‖`. -/
theorem finset_weighted_count_le_of_sup_norm {c : ℂ} {r : ℝ} (hr : 0 < r)
    {s : Finset ℂ} (hs : ∀ ρ ∈ s, ρ ∉ Metric.sphere c r) (w : ℂ → ℕ) {K : ℝ}
    (hK : ∀ z ∈ Metric.sphere c r,
      ‖∑ ρ ∈ s, (w ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)‖ ≤ K) :
    ∑ ρ ∈ s.filter (fun ρ => ‖ρ - c‖ < r), (w ρ : ℝ) ≤ r * K := by
  apply finset_weighted_count_le_of_norm_bound hr hs w (M := r * K)
  intro z hz
  rw [norm_mul]
  have hzr : ‖z - c‖ = r := by
    have := hz
    rwa [mem_sphere, dist_eq_norm] at this
  rw [hzr]
  exact mul_le_mul_of_nonneg_left (hK z hz) hr.le

/-! ## 3. Comparison with the `h log T` target -/

/-- The weighted-sum error `r * M` meets the target `C * r * log T` exactly when
`M ≤ C log T`. -/
theorem mul_le_mul_log_of_le {r M C T : ℝ} (hr : 0 < r)
    (h : M ≤ C * Real.log T) : r * M ≤ C * r * Real.log T := by
  calc r * M ≤ r * (C * Real.log T) := mul_le_mul_of_nonneg_left h hr.le
    _ = C * r * Real.log T := by ring

/-- **Repulsion from a count bound.** If an integer count is at most `m + e` with
`e < 1`, then it is at most `m`: no further zero can be present. -/
theorem int_le_of_le_add_lt_one {n m : ℤ} {e : ℝ} (h : (n : ℝ) ≤ (m : ℝ) + e) (he : e < 1) :
    n ≤ m := by
  have h' : (n : ℝ) < (m : ℝ) + 1 := by linarith
  have h'' : n < m + 1 := by exact_mod_cast h'
  omega

/-- **Repulsion threshold.** If the weighted-sum error `r * M` is `< 1`, the count
equals the multiplicity: the disc contains no further zero. -/
theorem repulsion_of_mul_lt_one {n m : ℤ} {r M : ℝ}
    (h : (n : ℝ) ≤ (m : ℝ) + r * M) (hM : r * M < 1) : n ≤ m :=
  int_le_of_le_add_lt_one h hM

/-- **The obstruction at the repulsion boundary.** If `M > C log T`, then at
`r = 1/M`, where the weighted-sum error is exactly `1` (the boundary of
repulsion), the target budget `C r log T = C log T / M` is already `< 1`:

`C * (1/M) * log T < 1`.

So the weighted-sum bound cannot imply `LocalZeroCountHyp184` from a first
moment `M` that grows faster than `C log T`; the `h log T` target is exactly the
statement `M = O(log T)`. -/
theorem weighted_error_not_target {M C T : ℝ} (hM : 0 < M) (_hT : 1 ≤ T)
    (hbig : C * Real.log T < M) : C * (1 / M) * Real.log T < 1 := by
  rw [show C * (1 / M) * Real.log T = (C * Real.log T) / M by ring]
  rw [div_lt_one hM]
  exact hbig

/-- **The first moment is not implied by the second.** The weighted-sum bound
needs `Σ w(ρ)/‖ρ‖ < ∞`, while only `Σ w(ρ)/‖ρ‖² < ∞` is known (Phase 191):
`f k = 1` is summable against `k⁻²` but not against `k⁻¹`.

This is the arithmetic core of the obstruction: no argument using only
`Σ w/‖ρ‖²` can bound the zero-sum term of the circle average. -/
theorem not_forall_summable_div_of_summable_div_sq :
    ¬ ∀ f : ℕ → ℝ, Summable (fun k => f k / (k : ℝ) ^ 2) → Summable (fun k => f k / (k : ℝ)) := by
  intro h
  have h2 : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  have h1 := h (fun _ => 1) h2
  have h1' : Summable (fun k : ℕ => 1 / (k : ℝ)) := by simpa using h1
  exact Real.not_summable_one_div_natCast h1'

end

end ProofGen.Erdos479
