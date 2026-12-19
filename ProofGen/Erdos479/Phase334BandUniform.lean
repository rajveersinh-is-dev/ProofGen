module

public import ProofGen.Erdos479.Phase237AboveBand

/-!
# Erdős Problem 479: Phase 334BandUniform — uniform band `L¹` constants in `c ≥ 1`

## What this file does

`Phase237AboveBand` proves the two half-band vertical `L¹` bounds
`exists_integral_norm_logDeriv_zeta₁_le237` and
`exists_integral_norm_logDeriv_L3_le237_halfBand` for a *fixed* `c > 0`, with a
constant `C` depending on `c`. Both constants have the shape

`C(c) = zeroSumConst235 c + (c-independent terms)`  (resp. `zeroSumConstChi237 c`),

and `c` enters the zero-sum constant only through
`zeroTermLogConst235 c = 6 + 2 log(12/c + 2)`, which is *antitone* in `c > 0`.
Hence on the range `c ≥ 1` the constants are dominated by their value at `c = 1`:

* `zeroTermLogConst235_le_one`,
* `zeroSumConst235_le_one`,
* `zeroSumConstChi237_le_one`.

Re-running the two band assemblies with the constant at `c = 1` yields the
uniform statements `exists_integral_norm_logDeriv_zeta₁_le_uniform237` and
`exists_integral_norm_logDeriv_L3_le_uniform237`: a single positive constant
works for every `c ≥ 1`, every `σ₀` in the half-band above
`1 − c/(2 log²(T+2))`, every `T ≥ 3`, on a zero-free segment with separation.

## What this file does NOT do

It does **not** prove `KEdgeVertical237`: that statement also needs the
separation condition to be discharged (Phase 333), which is not done here.
It gives **no infinitude** statement. Erdős 479 remains **OPEN**.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics MeasureTheory
open scoped Topology ArithmeticFunction

noncomputable section

/-! ## 1. Monotonicity of the zero-sum constants in `c ≥ 1` -/

/-- `zeroTermLogConst235` is antitone on `c > 0`: for `c ≥ 1`,
`6 + 2 log(12/c + 2) ≤ 6 + 2 log(12/1 + 2)`. -/
theorem zeroTermLogConst235_le_one {c : ℝ} (hc : 1 ≤ c) :
    zeroTermLogConst235 c ≤ zeroTermLogConst235 1 := by
  unfold zeroTermLogConst235
  have hcpos : 0 < c := by linarith
  have h12 : 12 / c ≤ 12 / 1 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hc
  have harg : 12 / c + 2 ≤ 12 / 1 + 2 := by linarith
  have hpos : 0 < 12 / c + 2 := by
    have : 0 < 12 / c := div_pos (by norm_num) hcpos
    linarith
  have hlog := Real.log_le_log hpos harg
  linarith

/-- `zeroSumConst235` is antitone on `c ≥ 1` (only `zeroTermLogConst235` depends on
`c`, with a nonnegative coefficient). -/
theorem zeroSumConst235_le_one {c : ℝ} (hc : 1 ≤ c) :
    zeroSumConst235 c ≤ zeroSumConst235 1 := by
  unfold zeroSumConst235
  have hterm := zeroTermLogConst235_le_one hc
  have hcount := zeroCountConst235_nonneg
  have hinv := invNormConst234_nonneg
  have h8 : 8 * zeroTermLogConst235 c ≤ 8 * zeroTermLogConst235 1 := by linarith
  have h1 := mul_le_mul_of_nonneg_right h8 hcount
  nlinarith [h1, hinv]

/-- `zeroSumConstChi237` is antitone on `c ≥ 1`. -/
theorem zeroSumConstChi237_le_one {c : ℝ} (hc : 1 ≤ c) :
    zeroSumConstChi237 c ≤ zeroSumConstChi237 1 := by
  unfold zeroSumConstChi237
  have hterm := zeroTermLogConst235_le_one hc
  have hD := divisorCountConstChi232_nonneg stripBoundL231_proved232
  have hF := firstMomentConst234_nonneg stripBoundL231_proved232
  have htail := tailConstChi234_nonneg stripBoundL231_proved232
  have h28 : 28 * zeroTermLogConst235 c ≤ 28 * zeroTermLogConst235 1 := by linarith
  have h1 := mul_le_mul_of_nonneg_right h28 hD
  nlinarith [h1, hF, htail]

/-! ## 2. Uniform vertical `L¹` bound for `ζ₁'/ζ₁` on the half-band

Same assembly as `exists_integral_norm_logDeriv_zeta₁_le237`, but the zero-sum term is
bounded by `zeroSumConst235 1` via `zeroSumConst235_le_one`. -/

/-- **Uniform vertical `L¹` bound for `ζ₁'/ζ₁` on the half-band.** For the Hadamard
factorization of Phase 194 there is `C > 0` such that for every `c ≥ 1`, `T ≥ 3`,
`1/2 ≤ σ₀ < 1`, `σ₀ ≥ 1 − c/(2 log²(T+2))`, a zero-free segment for `ζ` and
`StripSeparation236 c σ₀ T`,

`∫_{−T}^{T} ‖ζ₁'/ζ₁(σ₀+it)‖ dt ≤ C·T·log²(T+2)`.

The constant is uniform in `c ≥ 1` because `zeroSumConst235 c ≤ zeroSumConst235 1`. -/
theorem exists_integral_norm_logDeriv_zeta₁_le_uniform237 {a b : ℂ}
    (hab : ∀ z, riemannXi181 z = Complex.exp (a * z + b) * riemannProductWeighted191 z) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, 1 ≤ c → ∀ (σ₀ T : ℝ), 1 / 2 ≤ σ₀ →
      1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ →
      σ₀ < 1 → 3 ≤ T →
      (∀ t : ℝ, |t| ≤ T → riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) →
      StripSeparation236 c σ₀ T →
      (∫ t in (-T)..T, ‖logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ C * T * (Real.log (T + 2)) ^ 2 := by
  obtain ⟨Cd, hCd0, hCd⟩ := integral_norm_digamma_segment198
  have hC0 : (0 : ℝ) < zeroSumConst235 1 + Cd + 10 + 2 * ‖a‖
      + ‖Complex.log (Real.pi : ℂ)‖ + 1 := by
    have h1 := zeroSumConst235_nonneg (c := 1) (by norm_num)
    have h3 : (0 : ℝ) ≤ 2 * ‖a‖ := by positivity
    have h4 : (0 : ℝ) ≤ ‖Complex.log (Real.pi : ℂ)‖ := norm_nonneg _
    linarith
  refine ⟨zeroSumConst235 1 + Cd + 10 + 2 * ‖a‖
    + ‖Complex.log (Real.pi : ℂ)‖ + 1, hC0, ?_⟩
  intro c hc1 σ₀ T hσhalf hσlower hσ1 hT hz hsep
  have hc : 0 < c := by linarith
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
      ≤ zeroSumConst235 1 * T * (Real.log (T + 2)) ^ 2 := by
    refine (integral_norm_tsum_zeroTerm_le236 hc hT hσhalf hσlower hσ1 hsep).trans ?_
    have hle := zeroSumConst235_le_one hc1
    have hTL : (0 : ℝ) ≤ T * (Real.log (T + 2)) ^ 2 := by positivity
    have h := mul_le_mul_of_nonneg_right hle hTL
    nlinarith [h]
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
      ≤ (zeroSumConst235 1 + Cd + 10 + 2 * ‖a‖
          + ‖Complex.log (Real.pi : ℂ)‖ + 1) * T * (Real.log (T + 2)) ^ 2 := by
    have hTL0 : (0 : ℝ) ≤ T * (Real.log (T + 2)) ^ 2 := by positivity
    have hkey : ‖a‖ * (T - -T) + ((∫ t in (-T)..T, ‖∑' ρ : Zero190,
          (weight190 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
        + ((∫ t in (-T)..T, ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I))‖)
        + ((∫ t in (-T)..T, (1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖)
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ * (T - -T))))
        ≤ 2 * ‖a‖ * T * (Real.log (T + 2)) ^ 2
          + zeroSumConst235 1 * T * (Real.log (T + 2)) ^ 2
          + 10 * T * (Real.log (T + 2)) ^ 2
          + Cd * T * (Real.log (T + 2)) ^ 2
          + ‖Complex.log (Real.pi : ℂ)‖ * T * (Real.log (T + 2)) ^ 2 := by
      linarith [hna, hI_Z, hz', hψ, hl]
    calc _ ≤ _ := hkey
      _ = (2 * ‖a‖ + zeroSumConst235 1 + 10 + Cd
            + ‖Complex.log (Real.pi : ℂ)‖) * T * (Real.log (T + 2)) ^ 2 := by ring
      _ ≤ (zeroSumConst235 1 + Cd + 10 + 2 * ‖a‖
            + ‖Complex.log (Real.pi : ℂ)‖ + 1) * T * (Real.log (T + 2)) ^ 2 := by
          have hT0' : (0 : ℝ) ≤ T * (Real.log (T + 2)) ^ 2 := by positivity
          nlinarith [hT0']
  linarith [hsum]

/-! ## 3. Uniform vertical `L¹` bound for `L(χ₃)` on the half-band

Same assembly as `exists_integral_norm_logDeriv_L3_le237_halfBand`, with
`zeroSumConstChi237 c ≤ zeroSumConstChi237 1`. -/

/-- **Uniform vertical `L¹` bound for `L'/L(·,χ₃)` on the half-band.** For the
Hadamard factorization `Ξχ = e^{A+Bz}·P_w` of Phase 232/234 there is `C > 0` such that
for every `c ≥ 1`, `T ≥ 3`, `1/2 ≤ σ₀ < 1`, `σ₀ ≥ 1 − c/(2 log²(T+2))`, a zero-free
segment for `L(χ₃)` and `ChiStripSeparation237 c σ₀ T`,

`∫_{−T}^{T} ‖L'/L(σ₀+it)‖ dt ≤ C·T·log²(T+2)`. -/
theorem exists_integral_norm_logDeriv_L3_le_uniform237 {A B : ℂ}
    (hfact : ∀ z : ℂ, XiChi231 z = Complex.exp (A + B * z) * weightedProductChi232 z) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, 1 ≤ c → ∀ (σ₀ T : ℝ), 1 / 2 ≤ σ₀ →
      1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ → σ₀ < 1 → 3 ≤ T →
      (∀ t : ℝ, |t| ≤ T →
        DirichletCharacter.LFunction chi3Dir226 ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) →
      ChiStripSeparation237 c σ₀ T →
      (∫ t in (-T)..T,
        ‖logDeriv (DirichletCharacter.LFunction chi3Dir226) ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ C * T * (Real.log (T + 2)) ^ 2 := by
  obtain ⟨Cd, hCd0, hCd⟩ := integral_norm_digamma_segment198
  refine ⟨zeroSumConstChi237 1 + Cd + 2 * ‖B‖ + ‖Complex.log (3 : ℂ)‖
      + ‖Complex.log (Real.pi : ℂ)‖ + 1, ?_, ?_⟩
  · have h1 := zeroSumConstChi237_nonneg (c := 1) (by norm_num)
    have h2 : (0 : ℝ) ≤ Cd := hCd0
    have h3 : (0 : ℝ) ≤ 2 * ‖B‖ := by positivity
    have h4 : (0 : ℝ) ≤ ‖Complex.log (3 : ℂ)‖ := norm_nonneg _
    have h5 : (0 : ℝ) ≤ ‖Complex.log (Real.pi : ℂ)‖ := norm_nonneg _
    linarith
  intro c hc1 σ₀ T hσhalf hσlower hσ1 hT hz hsep
  have hc : 0 < c := by linarith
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
      ≤ zeroSumConstChi237 1 * T * (Real.log (T + 2)) ^ 2 := by
    refine (integral_norm_tsum_zeroTerm_le237 hc hT hσhalf hσlower hσ1 hsep).trans ?_
    have hle := zeroSumConstChi237_le_one hc1
    have hTL : (0 : ℝ) ≤ T * (Real.log (T + 2)) ^ 2 := by positivity
    have h := mul_le_mul_of_nonneg_right hle hTL
    nlinarith [h]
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
      ≤ (zeroSumConstChi237 1 + Cd + 2 * ‖B‖ + ‖Complex.log (3 : ℂ)‖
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
          + zeroSumConstChi237 1 * T * (Real.log (T + 2)) ^ 2
          + Cd * T * (Real.log (T + 2)) ^ 2
          + ‖Complex.log (3 : ℂ)‖ * T * (Real.log (T + 2)) ^ 2
          + ‖Complex.log (Real.pi : ℂ)‖ * T * (Real.log (T + 2)) ^ 2 := by
      linarith [hna, hI_Z, hψ, hl3, hlπ]
    calc _ ≤ _ := hkey
      _ = (2 * ‖B‖ + zeroSumConstChi237 1 + Cd + ‖Complex.log (3 : ℂ)‖
            + ‖Complex.log (Real.pi : ℂ)‖) * T * (Real.log (T + 2)) ^ 2 := by ring
      _ ≤ (zeroSumConstChi237 1 + Cd + 2 * ‖B‖ + ‖Complex.log (3 : ℂ)‖
            + ‖Complex.log (Real.pi : ℂ)‖ + 1) * T * (Real.log (T + 2)) ^ 2 := by
          nlinarith [hTL0]
  linarith [hsum]

end

end ProofGen.Erdos479
