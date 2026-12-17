module

public import ProofGen.Erdos479.Phase237DedekindEdgeFinal

/-!
# Erdős Problem 479: Phase 237AboveBand — the above-band vertical `L¹` bound

## What this file does

`Phase237DedekindEdgeFinal` reduced the remaining vertical `L¹` input
`VerticalLogDerivBound237` to a Perron-band part (proved) and the above-band
part `VerticalLogDerivBoundAboveBand237` (named `Prop`). The documented
obstruction for the above-band region `σ₀ ≥ 1 − c/(4 log²(T+2))` was the pole
term `(s−1)⁻¹` of the Hadamard decomposition: the Phase 236 assembly splits
`H'/H = (s−1)⁻¹ + ζ'/ζ + L'/L` and controls `(s−1)⁻¹` only on the band (the
integral `2 asinh(T/(1−σ₀))` is not controlled as `σ₀ → 1⁻`).

The key observation of this file is that `H = ζ₁ · L(χ₃)` where
`ζ₁(s) = (s−1)ζ(s)` is **entire and nonzero at `1`**: the pole of `ζ` is
cancelled by the zero of `ζ₁`, so `H'/H` has **no pole at all**. The correct
Hadamard decomposition for the above-band region is therefore the one of
`ζ₁` (§1):

`ζ₁'/ζ₁ s = a + Σ_ρ w(ρ)(1/(s−ρ) + 1/ρ) − 1/s − (1/2)ψ(s/2) + (1/2) log π`,

in which the `(s−1)⁻¹` term is absent. With it, the Phase 236 zero-sum,
digamma and `1/s` integral estimates apply verbatim on the whole half-band
`1/2 ≤ σ₀ < 1` (§2), and likewise for `L(χ₃)` (§3, the Phase 237 χ assembly
with the band upper edge removed; `L` is entire). Combining the two (§4)
proves `VerticalLogDerivBoundAboveBand237`.

## Delivered

* `logDeriv_riemannZeta₁_eq237`: the pole-free Hadamard decomposition of
  `ζ₁'/ζ₁`;
* `exists_integral_norm_logDeriv_zeta₁_le237`: `∫_{−T}^{T} ‖ζ₁'/ζ₁‖ dt
  ≤ C·T·log²(T+2)` for `1/2 ≤ σ₀ < 1`, `T ≥ 3`, a zero-free segment and
  `StripSeparation236 c σ₀ T`;
* `exists_integral_norm_logDeriv_L3_le237_halfBand`: the same for `L(χ₃)`
  (`ChiStripSeparation237`);
* `exists_verticalLogDerivBoundAboveBandAt237` and
  `verticalLogDerivBoundAboveBand237`: `VerticalLogDerivBoundAboveBand237 κ`
  for every counting package `(κ, θ, C)` of `ℚ(ω)`;
* `exists_verticalLogDerivBoundAboveBand237`: at the Phase 90 counting
  constant.

Erdős 479 remains open. No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics MeasureTheory
open scoped Topology ArithmeticFunction

noncomputable section

/-! ## 1. The pole-free Hadamard decomposition of `ζ₁'/ζ₁` -/

/-- **`ζ₁'/ζ₁ = (s−1)⁻¹ + ζ'/ζ`** for `s ≠ 1` with `ζ s ≠ 0`: `ζ₁ = (s−1)ζ` near
`s` (`ζ₁` is `(z−1)ζ(z)` continued through `z = 1`). -/
theorem logDeriv_riemannZeta₁_eq_inv_sub_add237 {s : ℂ} (h1 : s ≠ 1)
    (hz : riemannZeta s ≠ 0) :
    logDeriv riemannZeta₁ s = 1 / (s - 1) + logDeriv riemannZeta s := by
  have hevζ : riemannZeta₁ =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
    filter_upwards [compl_singleton_mem_nhds h1] with z hz'
    have hz'' : z ≠ 1 := by simpa using hz'
    rw [riemannZeta_eq_inv_sub_mul hz'']
    field_simp
  calc logDeriv riemannZeta₁ s
      = logDeriv (fun z : ℂ => (z - 1) * riemannZeta z) s :=
        (logDeriv_congr_nhds hevζ).eq_of_nhds
    _ = logDeriv (fun z : ℂ => z - 1) s + logDeriv riemannZeta s :=
        logDeriv_mul s (sub_ne_zero.mpr h1) hz (by fun_prop)
          (differentiableAt_riemannZeta h1)
    _ = 1 / (s - 1) + logDeriv riemannZeta s := by
        rw [logDeriv_apply]
        simp

/-- **Log-derivative of `ζ₁` from the Hadamard product (pole cancelled).**
For the affine factorization `Ξ = e^{az+b}·P_w` of Phase 194 and `s ≠ 0, 1` with
`ζ s ≠ 0`,

`ζ₁'/ζ₁ s = a + Σ_ρ w(ρ)(1/(s−ρ) + 1/ρ) − 1/s − (1/2)ψ(s/2) + (1/2) log π`.

This is `logDeriv_riemannZeta_eq195` plus `ζ₁ = (s−1)ζ` near `s` (`s ≠ 1`): the
`1/(s−1)` of `logDeriv ((·)−1)` cancels the `−1/(s−1)` of the `ζ` formula. -/
theorem logDeriv_riemannZeta₁_eq237 {a b : ℂ}
    (hab : ∀ z, riemannXi181 z = Complex.exp (a * z + b) * riemannProductWeighted191 z)
    {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv riemannZeta₁ s =
      (a + ∑' ρ : Zero190, (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)))
        - 1 / s - (1 / 2) * Complex.digamma (s / 2)
        + (1 / 2) * Complex.log (Real.pi : ℂ) := by
  rw [logDeriv_riemannZeta₁_eq_inv_sub_add237 h1 hz,
    logDeriv_riemannZeta_eq195 hab h0 h1 hz]
  ring

/-! ## 2. The vertical `L¹` bound for `ζ₁'/ζ₁` on the half-band

This is the Phase 236 Perron assembly with the `(s−1)⁻¹` term removed (the
decomposition of §1 has no pole), so no band upper edge is needed: the zero
sum, the digamma term and the `1/s` term are all controlled for
`1/2 ≤ σ₀ < 1` on a zero-free segment with `StripSeparation236`. -/

/-- **Vertical `L¹` bound for `ζ₁'/ζ₁` on the half-band.** For the Hadamard
factorization of Phase 194 and `c > 0` there is `C ≥ 0` such that for `T ≥ 3`,
`1/2 ≤ σ₀ < 1`, `σ₀ ≥ 1 − c/(2 log²(T+2))`, a zero-free segment for `ζ` and
`StripSeparation236 c σ₀ T`,

`∫_{−T}^{T} ‖ζ₁'/ζ₁(σ₀+it)‖ dt ≤ C·T·log²(T+2)`.

Proof: the pole-free decomposition `logDeriv_riemannZeta₁_eq237`, the triangle
inequality, and the integrated estimates `integral_norm_tsum_zeroTerm_le236`
(zero sum), `integral_inv_norm_add_mul_I_le198` (`1/s`) and
`integral_norm_digamma_segment198` (digamma). -/
theorem exists_integral_norm_logDeriv_zeta₁_le237 {a b : ℂ}
    (hab : ∀ z, riemannXi181 z = Complex.exp (a * z + b) * riemannProductWeighted191 z)
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ₀ T : ℝ), 1 / 2 ≤ σ₀ →
      1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ →
      σ₀ < 1 → 3 ≤ T →
      (∀ t : ℝ, |t| ≤ T → riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) →
      StripSeparation236 c σ₀ T →
      (∫ t in (-T)..T, ‖logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ C * T * (Real.log (T + 2)) ^ 2 := by
  obtain ⟨Cd, hCd0, hCd⟩ := integral_norm_digamma_segment198
  have hC0 : (0 : ℝ) ≤ zeroSumConst235 c + Cd + 10 + 2 * ‖a‖
      + ‖Complex.log (Real.pi : ℂ)‖ + 1 := by
    have h1 := zeroSumConst235_nonneg hc
    have h3 : (0 : ℝ) ≤ 2 * ‖a‖ := by positivity
    have h4 : (0 : ℝ) ≤ ‖Complex.log (Real.pi : ℂ)‖ := norm_nonneg _
    linarith
  refine ⟨zeroSumConst235 c + Cd + 10 + 2 * ‖a‖
    + ‖Complex.log (Real.pi : ℂ)‖ + 1, hC0, ?_⟩
  intro σ₀ T hσhalf hσlower hσ1 hT hz hsep
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hσ2 : σ₀ ≤ 2 := by linarith
  have hL : 1 ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hL0 : 0 ≤ Real.log (T + 2) := by linarith
  -- the pointwise bound, right-nested
  have hpt : ∀ t ∈ Set.Icc (-T) T,
      ‖logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ ‖a‖ + (‖∑' ρ : Zero190,
            (weight190 ρ : ℂ) *
              (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
          + (‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I))‖
          + ((1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖
          + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖))) := by
    intro t ht
    have htabs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    have hs0 : ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    have hs1 : ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    have hzz : riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := hz t htabs
    have hmain := logDeriv_riemannZeta₁_eq237 hab hs0 hs1 hzz
    rw [hmain]
    have e1 := norm_add_le
      ((a + ∑' ρ : Zero190, (weight190 ρ : ℂ) *
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)))
        - 1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I))
        - (1 / 2 : ℂ) * Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2))
      ((1 / 2 : ℂ) * Complex.log (Real.pi : ℂ))
    have e2 := norm_sub_le
      ((a + ∑' ρ : Zero190, (weight190 ρ : ℂ) *
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)))
        - 1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I)))
      ((1 / 2 : ℂ) * Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2))
    have e3 := norm_sub_le
      (a + ∑' ρ : Zero190, (weight190 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)))
      (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I)))
    have e4 := norm_add_le a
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
    linarith [e1, e2, e3, e4, hψn, hln]
  -- integrability of each piece
  have hInt_c : IntervalIntegrable (fun _ : ℝ => ‖a‖) volume (-T) T :=
    intervalIntegrable_const
  have hInt_Z : IntervalIntegrable (fun t : ℝ => ‖∑' ρ : Zero190,
      (weight190 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      volume (-T) T :=
    intervalIntegrable_norm_tsum_zeroTerm236 hc hT hσhalf hσ1 hsep
  have hInt_z : IntervalIntegrable (fun t : ℝ =>
      ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I))‖) volume (-T) T := by
    apply ContinuousOn.intervalIntegrable
    intro t _
    exact ((ContinuousAt.div continuousAt_const (by fun_prop) (by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith))).norm.continuousWithinAt
  have hInt_ψ0 : IntervalIntegrable (fun t : ℝ =>
      ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖) volume (-T) T := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact ((continuousOn_digamma_segment198 σ₀ T hσhalf) t ht).norm
  have hInt_ψ : IntervalIntegrable (fun t : ℝ =>
      (1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖) volume (-T) T :=
    hInt_ψ0.const_mul _
  have hInt_l : IntervalIntegrable (fun _ : ℝ => (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖)
      volume (-T) T := intervalIntegrable_const
  have hInt_g : IntervalIntegrable (fun t : ℝ => ‖a‖ + (‖∑' ρ : Zero190,
          (weight190 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        + (‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I))‖
        + ((1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖)))) volume (-T) T :=
    hInt_c.add (hInt_Z.add (hInt_z.add (hInt_ψ.add hInt_l)))
  -- split the integral of the majorant
  have hg : ∫ t in (-T)..T, (‖a‖ + (‖∑' ρ : Zero190,
          (weight190 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        + (‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I))‖
        + ((1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖))))
      = ‖a‖ * (T - -T) + ((∫ t in (-T)..T, ‖∑' ρ : Zero190,
          (weight190 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
        + ((∫ t in (-T)..T, ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I))‖)
        + ((∫ t in (-T)..T, (1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖)
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ * (T - -T)))) := by
    rw [intervalIntegral.integral_add hInt_c
      (hInt_Z.add (hInt_z.add (hInt_ψ.add hInt_l)))]
    rw [intervalIntegral.integral_add hInt_Z
      (hInt_z.add (hInt_ψ.add hInt_l))]
    rw [intervalIntegral.integral_add hInt_z (hInt_ψ.add hInt_l)]
    rw [intervalIntegral.integral_add hInt_ψ hInt_l]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  -- individual bounds
  have hI_Z : (∫ t in (-T)..T, ‖∑' ρ : Zero190,
      (weight190 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      ≤ zeroSumConst235 c * T * (Real.log (T + 2)) ^ 2 :=
    integral_norm_tsum_zeroTerm_le236 hc hT hσhalf hσlower hσ1 hsep
  have hI_z : (∫ t in (-T)..T, ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I))‖)
      ≤ 10 * Real.log (T + 2) := by
    have h := integral_inv_norm_add_mul_I_le198 (d := σ₀) hσhalf hT1
    simpa only [one_div] using h
  have hI_ψ : (∫ t in (-T)..T,
      (1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖)
      ≤ (1 / 2) * (Cd * T * Real.log (T + 2)) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hCd σ₀ T hσhalf hσ2 hT) (by norm_num)
  -- assemble
  have hmono : ∫ t in (-T)..T, ‖logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ∫ t in (-T)..T, (‖a‖ + (‖∑' ρ : Zero190,
          (weight190 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        + (‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I))‖
        + ((1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖)))) :=
    intervalIntegral_mono_of_nonneg198 (by linarith) (fun t => norm_nonneg _) hpt hInt_g
  refine hmono.trans ?_
  rw [hg]
  have hTL2 : Real.log (T + 2) ≤ T * (Real.log (T + 2)) ^ 2 := by nlinarith
  have hLsq : 1 ≤ (Real.log (T + 2)) ^ 2 := by nlinarith
  have hna : ‖a‖ * (T - -T) ≤ 2 * ‖a‖ * T * (Real.log (T + 2)) ^ 2 := by
    have h2T : T - -T = 2 * T := by ring
    rw [h2T]
    have hstep : ‖a‖ * (2 * T) = 2 * ‖a‖ * T := by ring
    rw [hstep]
    exact le_mul_of_one_le_right (by positivity) hLsq
  have hstep10 : 10 * Real.log (T + 2) ≤ 10 * T * (Real.log (T + 2)) ^ 2 := by
    have h2 : 10 * Real.log (T + 2) ≤ 10 * (T * (Real.log (T + 2)) ^ 2) :=
      mul_le_mul_of_nonneg_left hTL2 (by norm_num)
    linarith [h2]
  have hz' : (∫ t in (-T)..T, ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I))‖)
      ≤ 10 * T * (Real.log (T + 2)) ^ 2 := by linarith [hI_z, hstep10]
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
    have hstep : (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ * (2 * T)
        = ‖Complex.log (Real.pi : ℂ)‖ * T := by ring
    rw [hstep]
    exact le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) hT0) hLsq
  have hsum : ‖a‖ * (T - -T) + ((∫ t in (-T)..T, ‖∑' ρ : Zero190,
          (weight190 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
        + ((∫ t in (-T)..T, ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I))‖)
        + ((∫ t in (-T)..T, (1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖)
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ * (T - -T))))
      ≤ (zeroSumConst235 c + Cd + 10 + 2 * ‖a‖
          + ‖Complex.log (Real.pi : ℂ)‖ + 1) * T * (Real.log (T + 2)) ^ 2 := by
    have hTL0 : (0 : ℝ) ≤ T * (Real.log (T + 2)) ^ 2 := by positivity
    have hkey : ‖a‖ * (T - -T) + ((∫ t in (-T)..T, ‖∑' ρ : Zero190,
          (weight190 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
        + ((∫ t in (-T)..T, ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I))‖)
        + ((∫ t in (-T)..T, (1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖)
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ * (T - -T))))
        ≤ 2 * ‖a‖ * T * (Real.log (T + 2)) ^ 2
          + zeroSumConst235 c * T * (Real.log (T + 2)) ^ 2
          + 10 * T * (Real.log (T + 2)) ^ 2
          + Cd * T * (Real.log (T + 2)) ^ 2
          + ‖Complex.log (Real.pi : ℂ)‖ * T * (Real.log (T + 2)) ^ 2 := by
      linarith [hna, hI_Z, hz', hψ, hl]
    calc _ ≤ _ := hkey
      _ = (2 * ‖a‖ + zeroSumConst235 c + 10 + Cd
            + ‖Complex.log (Real.pi : ℂ)‖) * T * (Real.log (T + 2)) ^ 2 := by ring
      _ ≤ (zeroSumConst235 c + Cd + 10 + 2 * ‖a‖
            + ‖Complex.log (Real.pi : ℂ)‖ + 1) * T * (Real.log (T + 2)) ^ 2 := by
          have hT0' : (0 : ℝ) ≤ T * (Real.log (T + 2)) ^ 2 := by positivity
          nlinarith [hT0']
  linarith [hsum]

/-! ## 3. The vertical `L¹` bound for `L(χ₃)` on the half-band

The `L(χ₃)` assembly of `Phase237ChiVerticalL1` takes the band upper edge as a
hypothesis but never uses it (`L` is entire, so there is no pole term): the
identical proof with the upper edge removed gives the half-band form below. -/

/-- **Vertical `L¹` bound for `L'/L(·,χ₃)` on the half-band.** For the Hadamard
factorization `Ξχ = e^{A+Bz}·P_w` of Phase 232/234 and `c > 0` there is `C ≥ 0`
such that for `T ≥ 3`, `1/2 ≤ σ₀ < 1`, `σ₀ ≥ 1 − c/(2 log²(T+2))`, a zero-free
segment for `L(χ₃)` and `ChiStripSeparation237 c σ₀ T`,

`∫_{−T}^{T} ‖L'/L(σ₀+it)‖ dt ≤ C·T·log²(T+2)`.

This is `exists_integral_norm_logDeriv_L3_le237` without the unused band upper
edge `σ₀ ≤ 1 − c/(4 log²(T+2))`. -/
theorem exists_integral_norm_logDeriv_L3_le237_halfBand {A B : ℂ}
    (hfact : ∀ z : ℂ, XiChi231 z = Complex.exp (A + B * z) * weightedProductChi232 z)
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ₀ T : ℝ), 1 / 2 ≤ σ₀ →
      1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ → σ₀ < 1 → 3 ≤ T →
      (∀ t : ℝ, |t| ≤ T →
        DirichletCharacter.LFunction chi3Dir226 ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) →
      ChiStripSeparation237 c σ₀ T →
      (∫ t in (-T)..T,
        ‖logDeriv (DirichletCharacter.LFunction chi3Dir226) ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ C * T * (Real.log (T + 2)) ^ 2 := by
  obtain ⟨Cd, hCd0, hCd⟩ := integral_norm_digamma_segment198
  refine ⟨zeroSumConstChi237 c + Cd + 2 * ‖B‖ + ‖Complex.log (3 : ℂ)‖
      + ‖Complex.log (Real.pi : ℂ)‖ + 1, ?_, ?_⟩
  · have h1 := zeroSumConstChi237_nonneg hc
    have h2 : (0 : ℝ) ≤ Cd := hCd0
    have h3 : (0 : ℝ) ≤ 2 * ‖B‖ := by positivity
    have h4 : (0 : ℝ) ≤ ‖Complex.log (3 : ℂ)‖ := norm_nonneg _
    have h5 : (0 : ℝ) ≤ ‖Complex.log (Real.pi : ℂ)‖ := norm_nonneg _
    linarith
  intro σ₀ T hσhalf hσlower hσ1 hT hz hsep
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hL : 1 ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hL0 : 0 ≤ Real.log (T + 2) := by linarith
  -- the pointwise bound
  have hpt : ∀ t ∈ Set.Icc (-T) T,
      ‖logDeriv (DirichletCharacter.LFunction chi3Dir226) ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ ‖B‖ + (‖∑' ρ : ZeroChi234,
            (weightChi234 ρ : ℂ) *
              (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
          + ((1 / 2) * ‖Complex.digamma ((((σ₀ : ℂ) + (t : ℂ) * Complex.I) + 1) / 2)‖
          + ((1 / 2) * ‖Complex.log (3 : ℂ)‖ + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖))) := by
    intro t ht
    have htabs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    set s : ℂ := (σ₀ : ℂ) + (t : ℂ) * Complex.I with hsdef
    have hre : -1 < s.re := by
      rw [hsdef]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_one, mul_zero]
      linarith
    have hLne : DirichletCharacter.LFunction chi3Dir226 s ≠ 0 := hz t htabs
    have hoff : ∀ ρ : ZeroChi234, s ≠ (ρ : ℂ) := by
      intro ρ hρ
      apply hLne
      rw [hρ]
      exact ρ.2.2.2
    have hmain := logDeriv_LFunction_chi3_eq231 (s := s) hre hLne
    have hXi := logDeriv_XiChi_eq235 (A := A) (B := B) hfact (s := s) hoff
    have hconv : (∑' ρ : {ρ : ℂ // NontrivialLZero232 ρ},
          (zeroWeightChi232 (ρ : ℂ) : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)))
        = ∑' ρ : ZeroChi234,
          (weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)) :=
      tsum_congr fun ρ => by rw [weightChi234]
    rw [hconv] at hXi
    rw [hXi] at hmain
    rw [hmain]
    have e1 := norm_sub_le (B + (∑' ρ : ZeroChi234,
          (weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)))
          - (1 / 2) * Complex.log (3 : ℂ) + (1 / 2) * Complex.log (Real.pi : ℂ))
      ((1 / 2) * Complex.digamma ((s + 1) / 2))
    have e2 := norm_add_le (B + (∑' ρ : ZeroChi234,
          (weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)))
          - (1 / 2) * Complex.log (3 : ℂ))
      ((1 / 2) * Complex.log (Real.pi : ℂ))
    have e3 := norm_sub_le (B + (∑' ρ : ZeroChi234,
          (weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))))
      ((1 / 2) * Complex.log (3 : ℂ))
    have e4 := norm_add_le B (∑' ρ : ZeroChi234,
      (weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)))
    have eψ : ‖(1 / 2 : ℂ) * Complex.digamma ((s + 1) / 2)‖
        = (1 / 2) * ‖Complex.digamma ((s + 1) / 2)‖ := by
      rw [norm_mul]
      norm_num
    have e3' : ‖(1 / 2 : ℂ) * Complex.log (3 : ℂ)‖ = (1 / 2) * ‖Complex.log (3 : ℂ)‖ := by
      rw [norm_mul]
      norm_num
    have eπ : ‖(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ)‖
        = (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ := by
      rw [norm_mul]
      norm_num
    linarith [e1, e2, e3, e4, eψ, e3', eπ]
  -- integrability of each piece
  have hInt_c : IntervalIntegrable (fun _ : ℝ => ‖B‖) volume (-T) T :=
    intervalIntegrable_const
  have hInt_Z : IntervalIntegrable (fun t : ℝ => ‖∑' ρ : ZeroChi234,
      (weightChi234 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖) volume (-T) T :=
    intervalIntegrable_norm_tsum_zeroTermChi237 hc hT hσhalf hσ1 hsep
  have harg : ∀ t : ℝ, (((σ₀ : ℂ) + (t : ℂ) * Complex.I) + 1) / 2
      = ((((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) / 2 := by
    intro t
    push_cast
    ring
  have hInt_ψ0 : IntervalIntegrable (fun t : ℝ =>
      ‖Complex.digamma ((((σ₀ : ℂ) + (t : ℂ) * Complex.I) + 1) / 2)‖) volume (-T) T := by
    have hcont : ContinuousOn (fun t : ℝ =>
        ‖Complex.digamma ((((σ₀ : ℂ) + (t : ℂ) * Complex.I) + 1) / 2)‖) (Set.uIcc (-T) T) := by
      simp only [harg]
      exact (continuousOn_digamma_segment198 (σ₀ + 1) T (by linarith)).norm
    exact hcont.intervalIntegrable
  have hInt_ψ : IntervalIntegrable (fun t : ℝ =>
      (1 / 2) * ‖Complex.digamma ((((σ₀ : ℂ) + (t : ℂ) * Complex.I) + 1) / 2)‖)
      volume (-T) T :=
    hInt_ψ0.const_mul _
  have hInt_l : IntervalIntegrable (fun _ : ℝ =>
      (1 / 2) * ‖Complex.log (3 : ℂ)‖ + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖)
      volume (-T) T := intervalIntegrable_const
  have hInt_g : IntervalIntegrable (fun t : ℝ => ‖B‖ + (‖∑' ρ : ZeroChi234,
          (weightChi234 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        + ((1 / 2) * ‖Complex.digamma ((((σ₀ : ℂ) + (t : ℂ) * Complex.I) + 1) / 2)‖
        + ((1 / 2) * ‖Complex.log (3 : ℂ)‖ + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖))))
      volume (-T) T :=
    hInt_c.add (hInt_Z.add (hInt_ψ.add hInt_l))
  -- split the integral of the majorant
  have hg : ∫ t in (-T)..T, (‖B‖ + (‖∑' ρ : ZeroChi234,
          (weightChi234 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        + ((1 / 2) * ‖Complex.digamma ((((σ₀ : ℂ) + (t : ℂ) * Complex.I) + 1) / 2)‖
        + ((1 / 2) * ‖Complex.log (3 : ℂ)‖ + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖))))
      = ‖B‖ * (T - -T) + ((∫ t in (-T)..T, ‖∑' ρ : ZeroChi234,
          (weightChi234 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
        + ((∫ t in (-T)..T,
            (1 / 2) * ‖Complex.digamma ((((σ₀ : ℂ) + (t : ℂ) * Complex.I) + 1) / 2)‖)
        + ((1 / 2) * ‖Complex.log (3 : ℂ)‖ * (T - -T)
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ * (T - -T)))) := by
    rw [intervalIntegral.integral_add hInt_c (hInt_Z.add (hInt_ψ.add hInt_l))]
    rw [intervalIntegral.integral_add hInt_Z (hInt_ψ.add hInt_l)]
    rw [intervalIntegral.integral_add hInt_ψ hInt_l]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  -- individual bounds
  have hI_Z : (∫ t in (-T)..T, ‖∑' ρ : ZeroChi234,
      (weightChi234 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      ≤ zeroSumConstChi237 c * T * (Real.log (T + 2)) ^ 2 :=
    integral_norm_tsum_zeroTerm_le237 hc hT hσhalf hσlower hσ1 hsep
  have hI_ψ : (∫ t in (-T)..T,
      (1 / 2) * ‖Complex.digamma ((((σ₀ : ℂ) + (t : ℂ) * Complex.I) + 1) / 2)‖)
      ≤ (1 / 2) * (Cd * T * Real.log (T + 2)) := by
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simp only [harg]
    exact hCd (σ₀ + 1) T (by linarith) (by linarith) hT
  -- assemble
  have hmono : ∫ t in (-T)..T, ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
      ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ∫ t in (-T)..T, (‖B‖ + (‖∑' ρ : ZeroChi234,
          (weightChi234 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        + ((1 / 2) * ‖Complex.digamma ((((σ₀ : ℂ) + (t : ℂ) * Complex.I) + 1) / 2)‖
        + ((1 / 2) * ‖Complex.log (3 : ℂ)‖ + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖)))) :=
    intervalIntegral_mono_of_nonneg198 (by linarith) (fun t => norm_nonneg _) hpt hInt_g
  refine hmono.trans ?_
  rw [hg]
  have hTL2 : Real.log (T + 2) ≤ T * (Real.log (T + 2)) ^ 2 := by nlinarith
  have hLsq : 1 ≤ (Real.log (T + 2)) ^ 2 := by nlinarith
  have hna : ‖B‖ * (T - -T) ≤ 2 * ‖B‖ * T * (Real.log (T + 2)) ^ 2 := by
    have h2T : T - -T = 2 * T := by ring
    rw [h2T]
    have hstep : ‖B‖ * (2 * T) = 2 * ‖B‖ * T := by ring
    rw [hstep]
    exact le_mul_of_one_le_right (by positivity) hLsq
  have hl3 : (1 / 2) * ‖Complex.log (3 : ℂ)‖ * (T - -T)
      ≤ ‖Complex.log (3 : ℂ)‖ * T * (Real.log (T + 2)) ^ 2 := by
    have h2T : T - -T = 2 * T := by ring
    rw [h2T]
    have hstep : (1 / 2) * ‖Complex.log (3 : ℂ)‖ * (2 * T)
        = ‖Complex.log (3 : ℂ)‖ * T := by ring
    rw [hstep]
    exact le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) hT0) hLsq
  have hlπ : (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ * (T - -T)
      ≤ ‖Complex.log (Real.pi : ℂ)‖ * T * (Real.log (T + 2)) ^ 2 := by
    have h2T : T - -T = 2 * T := by ring
    rw [h2T]
    have hstep : (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ * (2 * T)
        = ‖Complex.log (Real.pi : ℂ)‖ * T := by ring
    rw [hstep]
    exact le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) hT0) hLsq
  have hψ : (∫ t in (-T)..T,
      (1 / 2) * ‖Complex.digamma ((((σ₀ : ℂ) + (t : ℂ) * Complex.I) + 1) / 2)‖)
      ≤ Cd * T * (Real.log (T + 2)) ^ 2 := by
    refine hI_ψ.trans ?_
    have h2 : (1 / 2) * (Cd * T * Real.log (T + 2))
        ≤ Real.log (T + 2) * (Cd * T * Real.log (T + 2)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    calc (1 / 2) * (Cd * T * Real.log (T + 2))
        ≤ Real.log (T + 2) * (Cd * T * Real.log (T + 2)) := h2
      _ = Cd * T * (Real.log (T + 2)) ^ 2 := by ring
  have hsum : ‖B‖ * (T - -T) + ((∫ t in (-T)..T, ‖∑' ρ : ZeroChi234,
          (weightChi234 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
        + ((∫ t in (-T)..T,
            (1 / 2) * ‖Complex.digamma ((((σ₀ : ℂ) + (t : ℂ) * Complex.I) + 1) / 2)‖)
        + ((1 / 2) * ‖Complex.log (3 : ℂ)‖ * (T - -T)
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ * (T - -T))))
      ≤ (zeroSumConstChi237 c + Cd + 2 * ‖B‖ + ‖Complex.log (3 : ℂ)‖
          + ‖Complex.log (Real.pi : ℂ)‖ + 1) * T * (Real.log (T + 2)) ^ 2 := by
    have hTL0 : (0 : ℝ) ≤ T * (Real.log (T + 2)) ^ 2 := by positivity
    have hkey : ‖B‖ * (T - -T) + ((∫ t in (-T)..T, ‖∑' ρ : ZeroChi234,
          (weightChi234 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
        + ((∫ t in (-T)..T,
            (1 / 2) * ‖Complex.digamma ((((σ₀ : ℂ) + (t : ℂ) * Complex.I) + 1) / 2)‖)
        + ((1 / 2) * ‖Complex.log (3 : ℂ)‖ * (T - -T)
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ * (T - -T))))
        ≤ 2 * ‖B‖ * T * (Real.log (T + 2)) ^ 2
          + zeroSumConstChi237 c * T * (Real.log (T + 2)) ^ 2
          + Cd * T * (Real.log (T + 2)) ^ 2
          + ‖Complex.log (3 : ℂ)‖ * T * (Real.log (T + 2)) ^ 2
          + ‖Complex.log (Real.pi : ℂ)‖ * T * (Real.log (T + 2)) ^ 2 := by
      linarith [hna, hI_Z, hψ, hl3, hlπ]
    calc _ ≤ _ := hkey
      _ = (2 * ‖B‖ + zeroSumConstChi237 c + Cd + ‖Complex.log (3 : ℂ)‖
            + ‖Complex.log (Real.pi : ℂ)‖) * T * (Real.log (T + 2)) ^ 2 := by ring
      _ ≤ (zeroSumConstChi237 c + Cd + 2 * ‖B‖ + ‖Complex.log (3 : ℂ)‖
            + ‖Complex.log (Real.pi : ℂ)‖ + 1) * T * (Real.log (T + 2)) ^ 2 := by
          nlinarith [hTL0]
  linarith [hsum]

/-! ## 4. The above-band bound for `H = ζ₁ · L(χ₃)`

On the segment `σ₀ + it`, `|t| ≤ T`, the continuation is `H = ζ₁ · L(χ₃)`
(`zetaExtension_three_eq230`), so `H'/H = ζ₁'/ζ₁ + L'/L`: **no pole term**. The two
half-band bounds of §2 and §3 then give the above-band bound. The separation
conditions also imply the zero-free segments: a zero on the segment would have
real part `σ₀` and `|Im| ≤ T ≤ 2T`, contradicting separation. -/

/-- **Above-band `L¹` bound at a counting package and a fixed `c`.**
For a counting package `(κ, θ, C)` of `ℚ(ω)` (`θ < 1`, `κ ≥ 0`, `C ≥ 0`), `c > 0`
with `c ≤ 2(1 − θ)` (so that the above-band abscissa satisfies `θ < σ₀`), there is
`Cv ≥ 0` with `VerticalLogDerivBoundAboveBandAt237 κ Cv c`.

The proof writes `H'/H = ζ₁'/ζ₁ + L'/L` and applies
`exists_integral_norm_logDeriv_zeta₁_le237` and
`exists_integral_norm_logDeriv_L3_le237_halfBand`. -/
theorem exists_verticalLogDerivBoundAboveBandAt237 {κ θ C c : ℝ}
    (hθ : θ < 1) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (CyclotomicField 3 ℚ) x) - κ * x| ≤ C * x ^ θ)
    (hc : 0 < c) (hcθ : c ≤ 2 * (1 - θ)) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ VerticalLogDerivBoundAboveBandAt237 κ Cv c := by
  obtain ⟨a, b, hab⟩ := exists_affine_exp_mul_riemannProductWeighted194
  obtain ⟨A, B, _hmult, hfact⟩ := xiChiAffineFactorization232_proved234
  obtain ⟨Cζ, hCζ0, hζ⟩ := exists_integral_norm_logDeriv_zeta₁_le237 hab hc
  obtain ⟨Cχ, hCχ0, hχ⟩ := exists_integral_norm_logDeriv_L3_le237_halfBand hfact hc
  refine ⟨Cζ + Cχ, by positivity, ?_⟩
  intro σ₀ T hT hσhalf hσ1 hσupper hsepζ hsepχ
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hL1 : 1 ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hLsq1 : (1 : ℝ) ≤ (Real.log (T + 2)) ^ 2 := by nlinarith
  -- the above-band abscissa is above `θ`
  have hθσ : θ < σ₀ := by
    have h1θ : (0 : ℝ) < 1 - θ := by linarith
    have hden : (0 : ℝ) < 4 * (Real.log (T + 2)) ^ 2 := by positivity
    have hstep : c / (4 * (Real.log (T + 2)) ^ 2) ≤ (1 - θ) / 2 := by
      refine (div_le_div_of_nonneg_right hcθ hden.le).trans ?_
      rw [show 2 * (1 - θ) / (4 * (Real.log (T + 2)) ^ 2)
          = (1 - θ) / (2 * (Real.log (T + 2)) ^ 2) by ring]
      exact div_le_div_of_nonneg_left h1θ.le (by norm_num) (by linarith)
    linarith
  have hσhalf' : (0 : ℝ) < σ₀ := by linarith
  -- separation implies the zero-free segments
  have hzζ : ∀ t : ℝ, |t| ≤ T → riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t ht hzero
    have hρ : NontrivialZero189 ((σ₀ : ℂ) + (t : ℂ) * Complex.I) :=
      ⟨by simpa using hσhalf', by simpa using hσ1, hzero⟩
    have h2T : |(((σ₀ : ℂ) + (t : ℂ) * Complex.I) : ℂ).im| ≤ 2 * T := by
      have him : ((σ₀ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      rw [him]
      linarith [abs_nonneg t]
    have hd := hsepζ ⟨_, hρ⟩ h2T
    have hre : ((σ₀ : ℂ) + (t : ℂ) * Complex.I).re = σ₀ := by simp
    rw [hre, sub_self, abs_zero] at hd
    have hpos : (0 : ℝ) < c / (2 * (Real.log (T + 2)) ^ 2) := by positivity
    linarith
  have hzχ : ∀ t : ℝ, |t| ≤ T →
      DirichletCharacter.LFunction chi3Dir226 ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t ht hzero
    have hρ : NontrivialLZero232 ((σ₀ : ℂ) + (t : ℂ) * Complex.I) :=
      ⟨by simpa using hσhalf', by simpa using hσ1, hzero⟩
    have h2T : |(((σ₀ : ℂ) + (t : ℂ) * Complex.I) : ℂ).im| ≤ 2 * T := by
      have him : ((σ₀ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      rw [him]
      linarith [abs_nonneg t]
    have hd := hsepχ ⟨_, hρ⟩ h2T
    have hre : ((σ₀ : ℂ) + (t : ℂ) * Complex.I).re = σ₀ := by simp
    rw [hre, sub_self, abs_zero] at hd
    have hpos : (0 : ℝ) < c / (2 * (Real.log (T + 2)) ^ 2) := by positivity
    linarith
  -- the log-derivative decomposition `H'/H = ζ₁'/ζ₁ + L'/L`
  have hdec : ∀ t : ℝ, |t| ≤ T →
      logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ) ((σ₀ : ℂ) + (t : ℂ) * Complex.I)
        = logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)
          + logDeriv (DirichletCharacter.LFunction chi3Dir226)
              ((σ₀ : ℂ) + (t : ℂ) * Complex.I) := by
    intro t ht
    have hs1 : ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    have hH := logDeriv_zetaExtension_three237 hθ hκ hC hbound (s := (σ₀ : ℂ) + (t : ℂ) * Complex.I)
      (by simpa using hθσ) hs1 (hzζ t ht) (hzχ t ht)
    rw [hH, logDeriv_riemannZeta₁_eq_inv_sub_add237 hs1 (hzζ t ht)]
  -- integrability of each piece
  have hs1at : ∀ t₀ : ℝ, ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) ≠ 1 := by
    intro t₀ h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hcontζ : ContinuousOn (fun t : ℝ =>
      ‖logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) (Set.uIcc (-T) T) := by
    apply ContinuousOn.norm
    intro t₀ ht₀
    have ht₀' : |t₀| ≤ T := by
      rw [Set.uIcc_of_le (by linarith : (-T : ℝ) ≤ T)] at ht₀
      exact abs_le.mpr ⟨ht₀.1, ht₀.2⟩
    have hne : riemannZeta₁ ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) ≠ 0 := by
      rw [riemannZeta₁_ne_zero_iff237 (hs1at t₀)]
      exact hzζ t₀ ht₀'
    have han : AnalyticAt ℂ riemannZeta₁ ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) :=
      differentiable_riemannZeta₁.analyticAt _
    have hd : ContinuousAt (deriv riemannZeta₁) ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) :=
      han.deriv.continuousAt
    have hc' : ContinuousAt riemannZeta₁ ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) :=
      han.continuousAt
    have hlog : ContinuousAt (fun z : ℂ => logDeriv riemannZeta₁ z)
        ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) := hd.div hc' hne
    have hcont' : ContinuousAt (fun t : ℝ =>
        logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) t₀ := by fun_prop
    exact hcont'.continuousWithinAt
  have hcontχ : ContinuousOn (fun t : ℝ =>
      ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
        ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) (Set.uIcc (-T) T) := by
    apply ContinuousOn.norm
    intro t₀ ht₀
    have ht₀' : |t₀| ≤ T := by
      rw [Set.uIcc_of_le (by linarith : (-T : ℝ) ≤ T)] at ht₀
      exact abs_le.mpr ⟨ht₀.1, ht₀.2⟩
    have hne : DirichletCharacter.LFunction chi3Dir226 ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) ≠ 0 :=
      hzχ t₀ ht₀'
    have han : AnalyticAt ℂ (DirichletCharacter.LFunction chi3Dir226)
        ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) :=
      (chi3Dir226_differentiable_LFunction.differentiableOn.analyticOnNhd
        isOpen_univ) _ (Set.mem_univ _)
    have hd : ContinuousAt (deriv (DirichletCharacter.LFunction chi3Dir226))
        ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) := han.deriv.continuousAt
    have hc' : ContinuousAt (DirichletCharacter.LFunction chi3Dir226)
        ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) := han.continuousAt
    have hlog : ContinuousAt (fun z : ℂ =>
        logDeriv (DirichletCharacter.LFunction chi3Dir226) z)
        ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) := hd.div hc' hne
    have hcont' : ContinuousAt (fun t : ℝ =>
        logDeriv (DirichletCharacter.LFunction chi3Dir226)
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) t₀ := by fun_prop
    exact hcont'.continuousWithinAt
  have hIntζ : IntervalIntegrable (fun t : ℝ =>
      ‖logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) volume (-T) T :=
    hcontζ.intervalIntegrable
  have hIntχ : IntervalIntegrable (fun t : ℝ =>
      ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
        ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) volume (-T) T :=
    hcontχ.intervalIntegrable
  have hIntS : IntervalIntegrable (fun t : ℝ =>
      ‖logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
        + ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
            ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) volume (-T) T :=
    hIntζ.add hIntχ
  -- integrate the pointwise triangle inequality
  have hmono : (∫ t in (-T)..T,
      ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
        ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ ∫ t in (-T)..T,
          (‖logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
            + ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
                ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) :=
    intervalIntegral_mono_of_nonneg198 (by linarith) (fun t => norm_nonneg _)
      (fun t ht => by
        rw [hdec t (abs_le.mpr ⟨ht.1, ht.2⟩)]
        exact norm_add_le _ _) hIntS
  have hσlower : 1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ := by
    have h : c / (4 * (Real.log (T + 2)) ^ 2) ≤ c / (2 * (Real.log (T + 2)) ^ 2) :=
      div_le_div_of_nonneg_left hc.le (by positivity) (by nlinarith)
    linarith
  calc (∫ t in (-T)..T,
        ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ ∫ t in (-T)..T,
          (‖logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
            + ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
                ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) := hmono
    _ = (∫ t in (-T)..T, ‖logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        + (∫ t in (-T)..T, ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
            ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) :=
        intervalIntegral.integral_add hIntζ hIntχ
    _ ≤ Cζ * T * (Real.log (T + 2)) ^ 2 + Cχ * T * (Real.log (T + 2)) ^ 2 := by
        have h1 := hζ σ₀ T hσhalf hσlower hσ1 hT hzζ hsepζ
        have h2 := hχ σ₀ T hσhalf hσlower hσ1 hT hzχ hsepχ
        linarith
    _ = (Cζ + Cχ) * T * (Real.log (T + 2)) ^ 2 := by ring

/-- **Above-band bound from a counting package.** For every counting package
`(κ, θ, C)` of `ℚ(ω)` (`θ < 1`), `VerticalLogDerivBoundAboveBand237 κ`. -/
theorem verticalLogDerivBoundAboveBand237 {κ θ C : ℝ}
    (hθ : θ < 1) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (CyclotomicField 3 ℚ) x) - κ * x| ≤ C * x ^ θ) :
    VerticalLogDerivBoundAboveBand237 κ := by
  obtain ⟨Cv, hCv, h⟩ :=
    exists_verticalLogDerivBoundAboveBandAt237 (κ := κ) (θ := θ) (C := C)
      (c := 2 * (1 - θ)) hθ hκ hC hbound (by linarith) le_rfl
  exact ⟨Cv, 2 * (1 - θ), by linarith, hCv, h⟩

/-- **Above-band bound at the Phase 90 counting constant:**
`∃ κ > 0, VerticalLogDerivBoundAboveBand237 κ`, from
`zetaExtension_three_factor232`. -/
theorem exists_verticalLogDerivBoundAboveBand237 :
    ∃ κ : ℝ, 0 < κ ∧ VerticalLogDerivBoundAboveBand237 κ := by
  obtain ⟨κ, C, hκ, hC, hbound, _⟩ := zetaExtension_three_factor232
  exact ⟨κ, hκ, verticalLogDerivBoundAboveBand237 (θ := (1 : ℝ) / 2) (C := C)
    (by norm_num) hκ.le hC hbound⟩

end

end ProofGen.Erdos479
