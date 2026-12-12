module

public import ProofGen.Erdos479.Phase196PrincipalPart

/-!
# Phase 198: the vertical integral of `‖ζ'/ζ‖` over a zero-free segment

## Status of the target statement

The statement

`∃ C ≥ 0, ∀ σ₀ T, 1/2 ≤ σ₀ → σ₀ ≤ 2 → 3 ≤ T → (∀ t, |t| ≤ T → ζ (σ₀ + t I) ≠ 0) →
  ∫ t in (-T)..T, ‖ζ'/ζ (σ₀ + t I)‖ ≤ C T (log (T+2))²`

is **false**: the segment runs through the pole of `ζ` at `1` when `σ₀ = 1`, and for
`σ₀ → 1` the integral blows up logarithmically while the right-hand side stays
bounded.  Concretely, take `T = 3` and `σ₀ ∈ (1, 2)`: the hypothesis holds because
`Re (σ₀ + t I) = σ₀ ≥ 1` and `ζ` has no zeros with `Re ≥ 1`
(`riemannZeta_ne_zero_of_one_le_re`).  Near `z = 1` we have `ζ(z) = 1/(z-1) + O(1)`,
hence `ζ'/ζ (z) = -1/(z-1) + O(1)`, so for `σ₀` close to `1`

`∫ t in (-3)..3, ‖ζ'/ζ (σ₀ + t I)‖ ≥ (1/2) ∫ t in (-3)..3, 1/√((σ₀-1)² + t²) - O(1)
  = asinh(3/(σ₀-1)) - O(1) → ∞`,

whereas `C · 3 · (log 5)²` is fixed.  No single `C` can work.

## What this file proves

The failure comes only from the principal part `1/(z-1)`; every other ingredient
admits a uniform `T (log (T+2))²` bound on the range where `|σ₀ - 1| ≥ 1/2`.  This
file therefore provides the honest, provable pieces of the route:

* `summable_norm_logDeriv_weight195`: the zero sum of Phase 195 is absolutely
  summable;
* `norm_logDeriv_riemannZeta_le195` (tier C): the pointwise norm bound
  `‖ζ'/ζ z‖ ≤ ‖a‖ + Σ'ρ ‖w(ρ)(1/(z-ρ) + 1/ρ)‖ + 1/‖z‖ + 1/‖z-1‖ + ‖ψ(z/2)‖/2
  + ‖log π‖/2` for `z ≠ 0, 1`, `ζ z ≠ 0`;
* `exists_norm_digamma_le_log_segment198`: `‖ψ(z/2)‖ ≤ C log(|Im z| + 2)` on
  `1/2 ≤ Re z ≤ 2` (Phase 196 extended to the compact range `|Im z| ≤ 2`);
* `integral_norm_digamma_segment198`: the integrated digamma bound
  `∫ t in (-T)..T, ‖ψ((σ₀ + t I)/2)‖ ≤ C T log (T + 2)`;
* `integral_inv_norm_add_mul_I_le198`: `∫ t in (-T)..T, 1/√(d² + t²) ≤ 10 log (T+2)`
  for `d ≥ 1/2`, `T ≥ 1`; this covers the terms `1/z` and `1/(z-1)` whenever
  `|σ₀ - 1| ≥ 1/2` (e.g. `3/2 ≤ σ₀`).

Finally (tier B), `exists_integral_norm_logDeriv_le198_of_zeroSum` proves the
corrected statement

`3/2 ≤ σ₀ → ∫ t in (-T)..T, ‖ζ'/ζ (σ₀ + t I)‖ ≤ C T (log (T+2))²`

conditional on the named hypothesis `ZeroSumIntegralHyp198` (the zero-sum term is
interval integrable with integral `O(T log² T)`).  The remaining input is the
*local* zero count (zeros in discs centred anywhere, with the sharp `r log T`
dependence); the global disc count of Phases 181/191 is not enough to bound the
zero sum by `log² T` uniformly.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter
open MeasureTheory
open scoped Topology

noncomputable section

/-! ## 1. Continuity of `ψ` on the right half-plane -/

/-- `ψ = Γ'/Γ` is continuous at every point with positive real part: `Γ` is
analytic and nonzero there, so `ψ = (Γ')/Γ` is analytic. -/
theorem continuousAt_digamma_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    ContinuousAt Complex.digamma w := by
  have hU : IsOpen {u : ℂ | 0 < u.re} :=
    isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) Complex.continuous_re
  have hdiff : DifferentiableOn ℂ Complex.Gamma {u : ℂ | 0 < u.re} := by
    intro u hu
    exact (Complex.differentiableAt_Gamma u (fun m => by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [Set.mem_ofPred_eq.mp hu])).differentiableWithinAt
  have hΓan : AnalyticAt ℂ Complex.Gamma w := hdiff.analyticOnNhd hU w hw
  have hne : ∀ m : ℕ, w ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hΓne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero hne
  have hψan : AnalyticAt ℂ Complex.digamma w := by
    rw [Complex.digamma_def]
    exact hΓan.deriv.div hΓan hΓne
  exact hψan.continuousAt

/-! ## 2. Norm summability of the zero sum and the pointwise norm bound -/

/-- The zero sum `Σ'ρ w(ρ)(1/(z-ρ) + 1/ρ)` is absolutely summable: in finite
dimension summability over `ℂ` is equivalent to summability of the norms. -/
theorem summable_norm_logDeriv_weight195 (z : ℂ) :
    Summable fun ρ : Zero190 =>
      ‖(weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ))‖ :=
  summable_norm_iff.mpr (summable_logDeriv_weight195 z)

/-- One summand of the zero sum, bounded by the triangle inequality:
`‖w(1/(z-ρ) + 1/ρ)‖ ≤ w (1/‖z-ρ‖ + 1/‖ρ‖)`. -/
theorem norm_logDeriv_weightSummand_le195 (z : ℂ) (ρ : Zero190) :
    ‖(weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
      ≤ (weight190 ρ : ℝ) * (1 / ‖z - (ρ : ℂ)‖ + 1 / ‖(ρ : ℂ)‖) := by
  rw [norm_mul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_add_le _ _).trans ?_
  simp only [norm_div, norm_one, le_refl]

/-- **Pointwise norm bound (tier C).** For the affine Hadamard factorization
`Ξ = e^{az+b} P_w` of Phase 194 and `z ≠ 0, 1` with `ζ z ≠ 0`:

`‖ζ'/ζ z‖ ≤ ‖a‖ + Σ'ρ ‖w(ρ)(1/(z-ρ) + 1/ρ)‖ + 1/‖z‖ + 1/‖z-1‖
  + ‖ψ(z/2)‖/2 + ‖log π‖/2`.

Proof: take the norm of Phase 195's identity
`ζ'/ζ = (a + Σ) - 1/z - 1/(z-1) - ψ(z/2)/2 + (log π)/2` and bound the zero sum
by `norm_tsum_le_tsum_norm`. -/
theorem norm_logDeriv_riemannZeta_le195 {a b : ℂ}
    (hab : ∀ z, riemannXi181 z = Complex.exp (a * z + b) * riemannProductWeighted191 z)
    {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) (hz : riemannZeta z ≠ 0) :
    ‖logDeriv riemannZeta z‖ ≤
      ‖a‖ + (∑' ρ : Zero190,
          ‖(weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
        + 1 / ‖z‖ + 1 / ‖z - 1‖ + (1 / 2) * ‖Complex.digamma (z / 2)‖
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ := by
  have hmain := logDeriv_riemannZeta_eq195 hab h0 h1 hz
  have hsum : Summable fun ρ : Zero190 =>
      ‖(weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ))‖ :=
    summable_norm_logDeriv_weight195 z
  have htsum : ‖∑' ρ : Zero190,
      (weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
      ≤ ∑' ρ : Zero190,
        ‖(weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ))‖ :=
    norm_tsum_le_tsum_norm hsum
  have hψ : ‖(1 / 2 : ℂ) * Complex.digamma (z / 2)‖
      = (1 / 2) * ‖Complex.digamma (z / 2)‖ := by
    rw [norm_mul]
    norm_num
  have hlog : ‖(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ)‖
      = (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ := by
    rw [norm_mul]
    norm_num
  have hz' : ‖1 / z‖ = 1 / ‖z‖ := by rw [norm_div, norm_one]
  have hz1' : ‖1 / (z - 1)‖ = 1 / ‖z - 1‖ := by rw [norm_div, norm_one]
  have hS : ‖∑' ρ : Zero190,
      (weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
      ≤ ∑' ρ : Zero190,
        ‖(weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ))‖ := htsum
  have htri : ‖(a + ∑' ρ : Zero190,
        (weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ)))
        - 1 / z - 1 / (z - 1) - (1 / 2 : ℂ) * Complex.digamma (z / 2)
        + (1 / 2 : ℂ) * Complex.log (Real.pi : ℂ)‖
      ≤ ‖a‖ + ‖∑' ρ : Zero190,
          (weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        + ‖1 / z‖ + ‖1 / (z - 1)‖ + ‖(1 / 2 : ℂ) * Complex.digamma (z / 2)‖
        + ‖(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ)‖ := by
    have h2 := norm_add_le
      ((a + ∑' ρ : Zero190,
        (weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ)))
        - 1 / z - 1 / (z - 1) - (1 / 2 : ℂ) * Complex.digamma (z / 2))
      ((1 / 2 : ℂ) * Complex.log (Real.pi : ℂ))
    have h3 := norm_sub_le
      ((a + ∑' ρ : Zero190,
        (weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ)))
        - 1 / z - 1 / (z - 1))
      ((1 / 2 : ℂ) * Complex.digamma (z / 2))
    have h4 := norm_sub_le
      ((a + ∑' ρ : Zero190,
        (weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ)))
        - 1 / z)
      (1 / (z - 1))
    have h5 := norm_sub_le
      (a + ∑' ρ : Zero190,
        (weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ)))
      (1 / z)
    have h6 := norm_add_le a
      (∑' ρ : Zero190,
        (weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ)))
    linarith [norm_nonneg a,
      norm_nonneg (∑' ρ : Zero190,
        (weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ))),
      norm_nonneg (1 / z : ℂ), norm_nonneg (1 / (z - 1) : ℂ),
      norm_nonneg ((1 / 2 : ℂ) * Complex.digamma (z / 2)),
      norm_nonneg ((1 / 2 : ℂ) * Complex.log (Real.pi : ℂ))]
  calc ‖logDeriv riemannZeta z‖
      = ‖(a + ∑' ρ : Zero190,
          (weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ)))
          - 1 / z - 1 / (z - 1) - (1 / 2 : ℂ) * Complex.digamma (z / 2)
          + (1 / 2 : ℂ) * Complex.log (Real.pi : ℂ)‖ := by rw [hmain]
    _ ≤ ‖a‖ + ‖∑' ρ : Zero190,
          (weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        + ‖1 / z‖ + ‖1 / (z - 1)‖ + ‖(1 / 2 : ℂ) * Complex.digamma (z / 2)‖
        + ‖(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ)‖ := htri
    _ ≤ ‖a‖ + (∑' ρ : Zero190,
          ‖(weight190 ρ : ℂ) * (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
        + 1 / ‖z‖ + 1 / ‖z - 1‖ + (1 / 2) * ‖Complex.digamma (z / 2)‖
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ := by
        rw [hψ, hlog, hz', hz1']
        linarith [hS]

/-! ## 3. The digamma term on the segment -/

/-- **Digamma log bound on `1/4 ≤ Re w ≤ 1`:** there is `C ≥ 0` with
`‖ψ w‖ ≤ C log(|Im w| + 2)`.

For `|Im w| ≥ 2` this is Phase 188.  For `|Im w| ≤ 2` the region is compact
and `ψ` is continuous there (`Re w > 0`), so `‖ψ‖` is bounded by a constant,
which is `≤ C' log(|Im w| + 2)` since the logarithm is `≥ log 2` there. -/
theorem exists_norm_digamma_le_log_half_le_re198 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 1 →
      ‖Complex.digamma w‖ ≤ C * Real.log (|w.im| + 2) := by
  have hKcompact : IsCompact {w : ℂ | 1 / 4 ≤ w.re ∧ w.re ≤ 1 ∧ |w.im| ≤ 2} := by
    have hclosed : IsClosed {w : ℂ | 1 / 4 ≤ w.re ∧ w.re ≤ 1 ∧ |w.im| ≤ 2} := by
      have h1 : IsClosed {w : ℂ | (1 / 4 : ℝ) ≤ w.re} :=
        isClosed_le continuous_const Complex.continuous_re
      have h2 : IsClosed {w : ℂ | w.re ≤ (1 : ℝ)} :=
        isClosed_le Complex.continuous_re continuous_const
      have h4 : IsClosed {w : ℂ | |w.im| ≤ (2 : ℝ)} :=
        isClosed_Iic.preimage (continuous_abs.comp Complex.continuous_im)
      convert h1.inter (h2.inter h4) using 1
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset hclosed ?_
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    obtain ⟨h1, h2, h4⟩ := hw
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ ≤ 1 + 2 := by
          rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ w.re)]
          linarith
      _ = 3 := by norm_num
  have hKcont : ContinuousOn Complex.digamma
      {w : ℂ | 1 / 4 ≤ w.re ∧ w.re ≤ 1 ∧ |w.im| ≤ 2} := by
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    exact (continuousAt_digamma_of_re_pos (by linarith [hw.1])).continuousWithinAt
  obtain ⟨M, hM⟩ := hKcompact.exists_bound_of_continuousOn hKcont
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (1 / 2 + Complex.I) (by
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.I_re, add_zero,
      Complex.add_im, Complex.I_im]
    norm_num))
  obtain ⟨C, hC⟩ := exists_norm_gauss_le_log186
  refine ⟨max C (M / Real.log 2) + 1, by positivity, fun w hw1 hw2 => ?_⟩
  have hlog0 : 0 ≤ Real.log (|w.im| + 2) := by
    apply Real.log_nonneg
    linarith [abs_nonneg w.im]
  have hne : ∀ m : ℕ, w ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hψeq : Complex.digamma w = gaussSeries186 w := by
    rw [gaussSeries186_eq_gaussSeries]
    exact digamma_eq_gaussSeries w hne
  by_cases h2 : 2 ≤ |w.im|
  · have h := hC w (by linarith [hw1]) (by linarith) h2 hne
    rw [hψeq]
    calc ‖gaussSeries186 w‖ ≤ C * Real.log (|w.im| + 2) := h
      _ ≤ (max C (M / Real.log 2) + 1) * Real.log (|w.im| + 2) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_left C (M / Real.log 2)]) hlog0
  · have h2' : |w.im| ≤ 2 := le_of_lt (not_le.mp h2)
    have hmem : w ∈ {w : ℂ | 1 / 4 ≤ w.re ∧ w.re ≤ 1 ∧ |w.im| ≤ 2} :=
      ⟨hw1, hw2, h2'⟩
    have h := hM w hmem
    have hlog2 : Real.log 2 ≤ Real.log (|w.im| + 2) := by
      apply Real.log_le_log (by norm_num)
      linarith [abs_nonneg w.im]
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc ‖Complex.digamma w‖ ≤ M := h
      _ = (M / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ (M / Real.log 2) * Real.log (|w.im| + 2) :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ ≤ (max C (M / Real.log 2) + 1) * Real.log (|w.im| + 2) := by
          apply mul_le_mul_of_nonneg_right _ hlog0
          linarith [le_max_right C (M / Real.log 2)]

/-- **Digamma log bound on the segment:** there is `C ≥ 0` with
`‖ψ(z/2)‖ ≤ C log(|Im z| + 2)` for `1/2 ≤ Re z ≤ 2`. -/
theorem exists_norm_digamma_le_log_segment198 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 2 →
      ‖Complex.digamma (z / 2)‖ ≤ C * Real.log (|z.im| + 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_digamma_le_log_half_le_re198
  refine ⟨C, hC0, fun z h1 h2 => ?_⟩
  have hre : (z / 2).re = z.re / 2 := by
    rw [Complex.div_re]
    norm_num
    ring
  have him : (z / 2).im = z.im / 2 := by
    rw [Complex.div_im]
    norm_num
    ring
  have himabs : |(z / 2).im| = |z.im| / 2 := by
    rw [him, abs_div]
    norm_num
  have h := hC (z / 2) (by rw [hre]; linarith) (by rw [hre]; linarith)
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ hC0
  apply Real.log_le_log (by positivity)
  rw [himabs]
  linarith [abs_nonneg z.im]

/-! ## 4. Integrals of the elementary pieces -/

/-- Continuity on the segment of `t ↦ ψ((σ₀ + t I)/2)` for `σ₀ ≥ 1/2`: `ψ` is
continuous at every point of the right half-plane. -/
theorem continuousOn_digamma_segment198 (σ₀ T : ℝ) (h1 : 1 / 2 ≤ σ₀) :
    ContinuousOn (fun t : ℝ => Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2))
      (Set.uIcc (-T) T) := by
  intro t _
  apply ContinuousAt.continuousWithinAt
  have hz : 0 < (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2).re := by
    rw [Complex.div_re]
    simp
    linarith
  have harg : ContinuousAt (fun t : ℝ => ((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2) t := by
    have heq : (fun t : ℝ => ((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)
        = fun t : ℝ => ((σ₀ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I := by
      funext t
      push_cast
      ring
    rw [heq]
    fun_prop
  exact (continuousAt_digamma_of_re_pos hz).comp'
    (f := fun t : ℝ => ((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2) (x := t) harg

/-- **Integrated digamma bound:** there is `C ≥ 0` with
`∫ t in (-T)..T, ‖ψ((σ₀ + t I)/2)‖ ≤ C T log (T + 2)` for `1/2 ≤ σ₀ ≤ 2`, `3 ≤ T`. -/
theorem integral_norm_digamma_segment198 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ₀ T : ℝ), 1 / 2 ≤ σ₀ → σ₀ ≤ 2 → 3 ≤ T →
      ∫ t in (-T)..T,
          ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖
        ≤ C * T * Real.log (T + 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_digamma_le_log_segment198
  refine ⟨2 * C + 1, by positivity, fun σ₀ T h1 h2 hT => ?_⟩
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hL0 : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  have hpt : ∀ t ∈ Set.Icc (-T) T,
      ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖
        ≤ C * Real.log (T + 2) := by
    intro t ht
    refine (hC ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ?_ ?_).trans ?_
    · simpa using h1
    · simpa using h2
    · apply mul_le_mul_of_nonneg_left _ hC0
      apply Real.log_le_log (by positivity)
      have him : (((σ₀ : ℂ) + (t : ℂ) * Complex.I)).im = t := by simp
      rw [him]
      linarith [abs_le.mpr ⟨ht.1, ht.2⟩]
  have hcont : ContinuousOn (fun t : ℝ =>
      ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖) (Set.uIcc (-T) T) :=
    fun t ht => ((continuousOn_digamma_segment198 σ₀ T h1) t ht).norm
  have hInt : IntervalIntegrable (fun t : ℝ =>
      ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖) volume (-T) T :=
    hcont.intervalIntegrable
  have hIntc : IntervalIntegrable (fun _ : ℝ => C * Real.log (T + 2)) volume (-T) T :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on (by linarith) hInt hIntc hpt
  have hconst : ∫ _ in (-T)..T, (C * Real.log (T + 2))
      = 2 * T * (C * Real.log (T + 2)) := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hconst] at hmono
  calc ∫ t in (-T)..T, ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖
      ≤ 2 * T * (C * Real.log (T + 2)) := hmono
    _ = 2 * C * T * Real.log (T + 2) := by ring
    _ ≤ (2 * C + 1) * T * Real.log (T + 2) := by
        nlinarith [mul_nonneg hT0 hL0]

/-- **Elementary integral, `1/(d+t)`:** for `d > 0`,
`∫ t in 0..T, 1/(d+t) = log (d+T) - log d`. -/
theorem integral_one_div_add_eq_log198 {d T : ℝ} (hd : 0 < d) (hT : 0 ≤ T) :
    ∫ t in (0)..T, 1 / (d + t) = Real.log (d + T) - Real.log d := by
  have hzero : (0 : ℝ) ∉ Set.uIcc d (d + T) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact fun h => absurd h.1 (not_le.mpr hd)
  have hsub : ∫ t in (0)..T, 1 / (d + t) = ∫ t in (0)..T, (fun u : ℝ => u⁻¹) (d + t) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp [one_div]
  have hcomp := intervalIntegral.integral_comp_add_left
    (f := fun u : ℝ => u⁻¹) (a := (0 : ℝ)) (b := T) d
  rw [hsub, hcomp]
  simp only [add_zero]
  rw [integral_inv hzero, Real.log_div (by linarith) hd.ne']

/-- **The elementary vertical integral:** for `d ≥ 1/2` and `T ≥ 1`,
`∫ t in (-T)..T, ‖(d + t I)⁻¹‖ = ∫ t in (-T)..T, 1/√(d²+t²) ≤ 10 log (T + 2)`.

Proof: `1/√(d²+t²) ≤ √2/(d+|t|)` (from `(d+|t|)² ≤ 2(d²+t²)`), and
`∫ t in (-T)..T, 1/(d+|t|) = 2 (log(d+T) - log d) ≤ 2 log(2T+1)`. -/
theorem integral_inv_norm_add_mul_I_le198 {d T : ℝ} (hd : 1 / 2 ≤ d) (hT : 1 ≤ T) :
    ∫ t in (-T)..T, ‖((d : ℂ) + (t : ℂ) * Complex.I)⁻¹‖ ≤ 10 * Real.log (T + 2) := by
  have hd0 : (0 : ℝ) < d := by linarith
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hL1 : 1 ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hne : ∀ t : ℝ, (d : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro t h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp at him hre
    linarith
  -- pointwise comparison
  have hpt : ∀ t ∈ Set.Icc (-T) T,
      ‖((d : ℂ) + (t : ℂ) * Complex.I)⁻¹‖ ≤ Real.sqrt 2 / (d + |t|) := by
    intro t _
    rw [norm_inv, Complex.norm_add_mul_I]
    have hsq : (d + |t|) ^ 2 ≤ 2 * (d ^ 2 + t ^ 2) := by
      have h := sq_abs t
      nlinarith [sq_nonneg (d - |t|)]
    have h2 : d + |t| ≤ Real.sqrt 2 * Real.sqrt (d ^ 2 + t ^ 2) := by
      have h3 : Real.sqrt ((d + |t|) ^ 2) ≤ Real.sqrt (2 * (d ^ 2 + t ^ 2)) :=
        Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num)] at h3
    have hS : (0 : ℝ) < Real.sqrt (d ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [← one_div, div_le_div_iff₀ hS (by positivity)]
    simpa using h2
  -- integrability
  have hcont1 : Continuous fun t : ℝ => ‖((d : ℂ) + (t : ℂ) * Complex.I)⁻¹‖ := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (((by fun_prop : ContinuousAt (fun t : ℝ => (d : ℂ) + (t : ℂ) * Complex.I) t)).inv₀
      (hne t)).norm
  have hcont2 : Continuous fun t : ℝ => Real.sqrt 2 / (d + |t|) :=
    Continuous.div continuous_const (by fun_prop) (fun t => by positivity)
  have hInt1 : IntervalIntegrable (fun t : ℝ => ‖((d : ℂ) + (t : ℂ) * Complex.I)⁻¹‖)
      volume (-T) T :=
    (hcont1.continuousOn.mono (Set.subset_univ _)).intervalIntegrable
  have hInt2 : IntervalIntegrable (fun t : ℝ => Real.sqrt 2 / (d + |t|)) volume (-T) T :=
    (hcont2.continuousOn.mono (Set.subset_univ _)).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on (by linarith) hInt1 hInt2 hpt
  -- the majorant integral
  have hInt2a : IntervalIntegrable (fun t : ℝ => Real.sqrt 2 / (d + |t|)) volume (-T) 0 :=
    (hcont2.continuousOn.mono (Set.subset_univ _)).intervalIntegrable
  have hInt2b : IntervalIntegrable (fun t : ℝ => Real.sqrt 2 / (d + |t|)) volume 0 T :=
    (hcont2.continuousOn.mono (Set.subset_univ _)).intervalIntegrable
  have hsplit : ∫ t in (-T)..T, Real.sqrt 2 / (d + |t|)
      = (∫ t in (-T)..0, Real.sqrt 2 / (d + |t|))
        + ∫ t in 0..T, Real.sqrt 2 / (d + |t|) :=
    (intervalIntegral.integral_add_adjacent_intervals hInt2a hInt2b).symm
  have hleft : ∫ t in (-T)..0, Real.sqrt 2 / (d + |t|)
      = ∫ t in 0..T, Real.sqrt 2 / (d + t) := by
    have h := intervalIntegral.integral_comp_neg
      (f := fun u : ℝ => Real.sqrt 2 / (d + u)) (a := -T) (b := 0)
    simp only [neg_zero, neg_neg] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    show Real.sqrt 2 / (d + |t|) = Real.sqrt 2 / (d + -t)
    rw [abs_of_nonpos ht.2]
  have hright : ∫ t in 0..T, Real.sqrt 2 / (d + t)
      = Real.sqrt 2 * (Real.log (d + T) - Real.log d) := by
    have hfun : (fun t : ℝ => Real.sqrt 2 / (d + t))
        = fun t => Real.sqrt 2 * (1 / (d + t)) := by
      funext t
      ring
    rw [hfun, intervalIntegral.integral_const_mul,
      integral_one_div_add_eq_log198 hd0 hT0]
  -- arithmetic
  have hlog : Real.log (d + T) - Real.log d ≤ Real.log (2 * T + 1) := by
    rw [← Real.log_div (by linarith : d + T ≠ 0) hd0.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hd0]
    nlinarith
  have hlog2 : Real.log (2 * T + 1) ≤ Real.log 3 + Real.log (T + 2) := by
    calc Real.log (2 * T + 1) ≤ Real.log (3 * (T + 2)) :=
          Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 3 + Real.log (T + 2) := Real.log_mul (by norm_num) (by linarith)
  have hlog3 : Real.log 3 ≤ 2 := by
    calc Real.log 3 ≤ Real.log 4 := by
          apply Real.log_le_log <;> norm_num
      _ = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          push_cast
          ring
      _ ≤ 2 := by
          have h : Real.log 2 ≤ 1 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            linarith [Real.exp_one_gt_d9]
          linarith
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hright' : ∫ t in 0..T, Real.sqrt 2 / (d + |t|)
      = ∫ t in 0..T, Real.sqrt 2 / (d + t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hT0] at ht
    show Real.sqrt 2 / (d + |t|) = Real.sqrt 2 / (d + t)
    rw [abs_of_nonneg ht.1]
  calc ∫ t in (-T)..T, ‖((d : ℂ) + (t : ℂ) * Complex.I)⁻¹‖
      ≤ ∫ t in (-T)..T, Real.sqrt 2 / (d + |t|) := hmono
    _ = 2 * (Real.sqrt 2 * (Real.log (d + T) - Real.log d)) := by
        rw [hsplit, hleft, hright', hright]
        ring
    _ ≤ 10 * Real.log (T + 2) := by
        have h0 : 0 ≤ Real.log (d + T) - Real.log d := by
          have := Real.log_le_log hd0 (by linarith : d ≤ d + T)
          linarith
        have hh : Real.sqrt 2 * (Real.log (d + T) - Real.log d)
            ≤ (3 / 2) * (Real.log 3 + Real.log (T + 2)) :=
          mul_le_mul hsqrt2 (hlog.trans hlog2) h0 (by norm_num)
        have hL : (1 : ℝ) ≤ Real.log (T + 2) := hL1
        have h2 : 2 * (Real.sqrt 2 * (Real.log (d + T) - Real.log d))
            ≤ 2 * ((3 / 2) * (Real.log 3 + Real.log (T + 2))) :=
          mul_le_mul_of_nonneg_left hh (by norm_num)
        nlinarith [h2, hlog3, hL]

/-! ## 5. Assembly: the corrected headline, conditional on the zero-sum integral -/

/-- **The missing input (named).** The zero sum of Phase 195 is interval integrable on
the segment and its integral is `O(T log² T)`.

This is the local zero-count gap: bounding `Σ_ρ w(ρ) ∫ dt/‖z-ρ‖` uniformly by
`log² T` needs a count of zeros in discs centred anywhere with the sharp `r log T`
dependence, which the global disc count of Phases 181/191 does not provide. -/
def ZeroSumIntegralHyp198 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ₀ T : ℝ), 1 / 2 ≤ σ₀ → σ₀ ≤ 2 → 3 ≤ T →
    (∀ t : ℝ, |t| ≤ T → riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) →
    IntervalIntegrable (fun t : ℝ => ‖∑' ρ : Zero190,
      (weight190 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖) volume (-T) T ∧
    (∫ t in (-T)..T, ‖∑' ρ : Zero190,
      (weight190 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      ≤ C * T * (Real.log (T + 2)) ^ 2

/-- Monotonicity of the interval integral when only the majorant is known to be
integrable: if `0 ≤ f ≤ g` on `[a,b]` and `g` is interval integrable, then
`∫ f ≤ ∫ g`.  (When `f` is not integrable, `∫ f` is the junk value `0` and
`∫ g ≥ 0`.) -/
theorem intervalIntegral_mono_of_nonneg198 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x ∈ Set.Icc a b, f x ≤ g x)
    (hg : IntervalIntegrable g volume a b) :
    ∫ x in a..b, f x ≤ ∫ x in a..b, g x := by
  by_cases hfi : IntervalIntegrable f volume a b
  · exact intervalIntegral.integral_mono_on hab hfi hg hfg
  · rw [intervalIntegral.integral_undef hfi]
    exact intervalIntegral.integral_nonneg hab (fun x hx => le_trans (hf x) (hfg x hx))

/-- **Corrected headline (tier B, conditional).** If the zero-sum term is interval
integrable with integral `O(T log² T)` (`ZeroSumIntegralHyp198`), then for
`3/2 ≤ σ₀ ≤ 2` and `3 ≤ T`, on a segment avoiding the zeros of `ζ`,

`∫ t in (-T)..T, ‖ζ'/ζ (σ₀ + t I)‖ ≤ C T (log (T+2))²`.

The hypothesis `3/2 ≤ σ₀` (rather than `1/2 ≤ σ₀`) keeps the segment away from the
pole at `1`, where the target statement is false (see the module docs). -/
theorem exists_integral_norm_logDeriv_le198_of_zeroSum (hZS : ZeroSumIntegralHyp198) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ₀ T : ℝ), 3 / 2 ≤ σ₀ → σ₀ ≤ 2 → 3 ≤ T →
      (∀ t : ℝ, |t| ≤ T → riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) →
      ∫ t in (-T)..T, ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C * T * (Real.log (T + 2)) ^ 2 := by
  obtain ⟨Cz, hCz0, hCz⟩ := hZS
  obtain ⟨Cd, hCd0, hCd⟩ := integral_norm_digamma_segment198
  obtain ⟨a, b, hab⟩ := exists_affine_exp_mul_riemannProductWeighted194
  have hL1 : ∀ T : ℝ, 3 ≤ T → 1 ≤ Real.log (T + 2) := by
    intro T hT
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  refine ⟨Cz + Cd + 20 + 2 * ‖a‖ + ‖Complex.log (Real.pi : ℂ)‖ + 1, by positivity,
    fun σ₀ T h1 h2 hT hz => ?_⟩
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hL : 1 ≤ Real.log (T + 2) := hL1 T hT
  have hL0 : 0 ≤ Real.log (T + 2) := by linarith
  have hLsq : 1 ≤ (Real.log (T + 2)) ^ 2 := by nlinarith
  -- the pointwise bound, right-nested for the integral split
  have hpt : ∀ t ∈ Set.Icc (-T) T,
      ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ ‖a‖ + (‖∑' ρ : Zero190,
            (weight190 ρ : ℂ) *
              (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
          + (‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖
          + (‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹‖
          + ((1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖
          + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖)))) := by
    intro t ht
    have htabs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    have hz0 : ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    have hz1 : ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    have hzz : riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := hz t htabs
    have hmain := logDeriv_riemannZeta_eq195 hab hz0 hz1 hzz
    rw [hmain]
    -- triangle inequality on the five pieces, keeping the zero sum unexpanded
    have h2 := norm_add_le
      ((a + ∑' ρ : Zero190, (weight190 ρ : ℂ) *
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)))
        - 1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I))
        - 1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)
        - (1 / 2 : ℂ) * Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2))
      ((1 / 2 : ℂ) * Complex.log (Real.pi : ℂ))
    have h3 := norm_sub_le
      ((a + ∑' ρ : Zero190, (weight190 ρ : ℂ) *
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)))
        - 1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I))
        - 1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1))
      ((1 / 2 : ℂ) * Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2))
    have h4 := norm_sub_le
      ((a + ∑' ρ : Zero190, (weight190 ρ : ℂ) *
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)))
        - 1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I)))
      (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1))
    have h5 := norm_sub_le
      (a + ∑' ρ : Zero190, (weight190 ρ : ℂ) *
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)))
      (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I)))
    have h6 := norm_add_le a
      (∑' ρ : Zero190, (weight190 ρ : ℂ) *
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)))
    have hψn : ‖(1 / 2 : ℂ) * Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖
        = (1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖ := by
      rw [norm_mul]
      norm_num
    have hln : ‖(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ)‖
        = (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ := by
      rw [norm_mul]
      norm_num
    have e1 : ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I))‖
        = ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ := by rw [one_div]
    have e2 : ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)‖
        = ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹‖ := by rw [one_div]
    rw [e1] at h5
    rw [e2] at h4
    linarith [h2, h3, h4, h5, h6, hψn, hln]
  -- integrability of each piece
  have hInt_c : IntervalIntegrable (fun _ : ℝ => ‖a‖) volume (-T) T :=
    intervalIntegrable_const
  have hInt_Z : IntervalIntegrable (fun t : ℝ => ‖∑' ρ : Zero190,
      (weight190 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      volume (-T) T := (hCz σ₀ T (by linarith) h2 hT hz).1
  have hInt_z : IntervalIntegrable (fun t : ℝ =>
      ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖) volume (-T) T := by
    apply ContinuousOn.intervalIntegrable
    intro t _
    exact ((ContinuousAt.inv₀ (by fun_prop) (by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith))).norm.continuousWithinAt
  have hInt_z1 : IntervalIntegrable (fun t : ℝ =>
      ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹‖) volume (-T) T := by
    apply ContinuousOn.intervalIntegrable
    intro t _
    exact ((ContinuousAt.inv₀ (by fun_prop) (by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith))).norm.continuousWithinAt
  have hInt_ψ0 : IntervalIntegrable (fun t : ℝ =>
      ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖) volume (-T) T := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact ((continuousOn_digamma_segment198 σ₀ T (by linarith)) t ht).norm
  have hInt_ψ : IntervalIntegrable (fun t : ℝ =>
      (1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖) volume (-T) T :=
    hInt_ψ0.const_mul _
  have hInt_l : IntervalIntegrable (fun _ : ℝ => (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖)
      volume (-T) T := intervalIntegrable_const
  have hInt_g : IntervalIntegrable (fun t : ℝ => ‖a‖ + (‖∑' ρ : Zero190,
          (weight190 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        + (‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖
        + (‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹‖
        + ((1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖))))) volume (-T) T :=
    hInt_c.add (hInt_Z.add (hInt_z.add (hInt_z1.add (hInt_ψ.add hInt_l))))
  -- split the integral of the majorant
  have hg : ∫ t in (-T)..T, (‖a‖ + (‖∑' ρ : Zero190,
          (weight190 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        + (‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖
        + (‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹‖
        + ((1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖)))))
      = ‖a‖ * (T - -T) + ((∫ t in (-T)..T, ‖∑' ρ : Zero190,
          (weight190 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
        + ((∫ t in (-T)..T, ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖)
        + ((∫ t in (-T)..T, ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹‖)
        + ((∫ t in (-T)..T, (1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖)
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ * (T - -T))))) := by
    rw [intervalIntegral.integral_add hInt_c
      (hInt_Z.add (hInt_z.add (hInt_z1.add (hInt_ψ.add hInt_l))))]
    rw [intervalIntegral.integral_add hInt_Z
      (hInt_z.add (hInt_z1.add (hInt_ψ.add hInt_l)))]
    rw [intervalIntegral.integral_add hInt_z (hInt_z1.add (hInt_ψ.add hInt_l))]
    rw [intervalIntegral.integral_add hInt_z1 (hInt_ψ.add hInt_l)]
    rw [intervalIntegral.integral_add hInt_ψ hInt_l]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  -- individual bounds
  have hI_Z : (∫ t in (-T)..T, ‖∑' ρ : Zero190,
      (weight190 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      ≤ Cz * T * (Real.log (T + 2)) ^ 2 := (hCz σ₀ T (by linarith) h2 hT hz).2
  have hI_z : (∫ t in (-T)..T, ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖)
      ≤ 10 * Real.log (T + 2) :=
    integral_inv_norm_add_mul_I_le198 (d := σ₀) (by linarith) (by linarith)
  have hI_z1 : (∫ t in (-T)..T, ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹‖)
      ≤ 10 * Real.log (T + 2) := by
    have h := integral_inv_norm_add_mul_I_le198 (d := σ₀ - 1) (T := T) (by linarith) (by linarith)
    have hfun : (fun t : ℝ => ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹‖)
        = fun t : ℝ => ‖(((σ₀ - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)⁻¹‖ := by
      funext t
      rw [show ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1
          = ((σ₀ - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring]
    rw [hfun]
    exact h
  have hI_ψ : (∫ t in (-T)..T,
      (1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖)
      ≤ (1 / 2) * (Cd * T * Real.log (T + 2)) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hCd σ₀ T (by linarith) h2 hT) (by norm_num)
  -- assemble
  have hmono : ∫ t in (-T)..T, ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ∫ t in (-T)..T, (‖a‖ + (‖∑' ρ : Zero190,
          (weight190 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        + (‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖
        + (‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹‖
        + ((1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖))))) :=
    intervalIntegral_mono_of_nonneg198 (by linarith) (fun t => norm_nonneg _) hpt hInt_g
  refine hmono.trans ?_
  rw [hg]
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hTL : T ≤ T * (Real.log (T + 2)) ^ 2 := by nlinarith
  have hLsq' : Real.log (T + 2) ≤ (Real.log (T + 2)) ^ 2 := by nlinarith
  have hTL2 : Real.log (T + 2) ≤ T * (Real.log (T + 2)) ^ 2 := by nlinarith
  have hna : ‖a‖ * (T - -T) ≤ 2 * ‖a‖ * T * (Real.log (T + 2)) ^ 2 := by
    have h2T : T - -T = 2 * T := by ring
    rw [h2T]
    nlinarith [norm_nonneg a]
  have hstep10 : 10 * Real.log (T + 2) ≤ 10 * T * (Real.log (T + 2)) ^ 2 := by
    have h2 : 10 * Real.log (T + 2) ≤ 10 * (T * (Real.log (T + 2)) ^ 2) :=
      mul_le_mul_of_nonneg_left hTL2 (by norm_num)
    linarith [h2]
  have hz : (∫ t in (-T)..T, ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖)
      ≤ 10 * T * (Real.log (T + 2)) ^ 2 := by linarith [hI_z, hstep10]
  have hz1 : (∫ t in (-T)..T, ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹‖)
      ≤ 10 * T * (Real.log (T + 2)) ^ 2 := by linarith [hI_z1, hstep10]
  have hψ : (∫ t in (-T)..T,
      (1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖)
      ≤ Cd * T * (Real.log (T + 2)) ^ 2 := by
    have hstep : (1 / 2) * (Cd * T * Real.log (T + 2))
        ≤ Cd * T * (Real.log (T + 2)) ^ 2 := by
      have h2 : (1 / 2) * (Cd * T * Real.log (T + 2))
          ≤ Real.log (T + 2) * (Cd * T * Real.log (T + 2)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      calc (1 / 2) * (Cd * T * Real.log (T + 2))
          ≤ Real.log (T + 2) * (Cd * T * Real.log (T + 2)) := h2
        _ = Cd * T * (Real.log (T + 2)) ^ 2 := by ring
    linarith [hI_ψ, hstep]
  have hl : (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ * (T - -T)
      ≤ ‖Complex.log (Real.pi : ℂ)‖ * T * (Real.log (T + 2)) ^ 2 := by
    have h2T : T - -T = 2 * T := by ring
    rw [h2T]
    nlinarith [norm_nonneg (Complex.log (Real.pi : ℂ))]
  linarith [hna, hI_Z, hz, hz1, hψ, hl]

end

end ProofGen.Erdos479
