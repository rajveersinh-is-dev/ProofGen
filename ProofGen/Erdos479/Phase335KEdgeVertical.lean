module

public import ProofGen.Erdos479.Phase237VerticalCommon
public import ProofGen.Erdos479.Phase334BandUniform

/-!
# Erdős Problem 479: Phase 335KEdgeVertical — the vertical edge bound for `c₀` in
# the separated range

## What this file does

`KEdgeVertical237` (`Phase237DedekindEdgeFinal`) is the vertical half of the
Perron edge input `KEdgeBound237`. It asks for a single `Ke ≥ 0` such that for
every `c₀ > 0`, eventually in `X`, the left vertical edge integral at
`σ₀ = 1 − c₀/log(T+2)` (`T = height199 X`) is `≤ Ke·X/(log X)²`.

This file proves the prerequisite in the range `c₀ ≤ c★` where the separation
constants are uniform:

* `exists_halfBand_verticalLogDerivBound_uniform237`: the half-band `L¹` bound
  for `H'/H` with a *single* constant `Cv` that works for every `c ≥ 1` (not just
  a fixed one). This is the Phase 237 assembly `exists_halfBand_verticalLogDerivBound237`
  re-run with the `c`-uniform band bounds of `Phase334BandUniform`. It is the
  `c`-uniform form of the vertical `L¹` input that `KEdgeVertical237` needs, with
  `c = 2 c₀ log(T+2)` matching the edge abscissa `σ₀ = 1 − c₀/log(T+2)`.

## Move 2 (`KEdgeVertical237_of_le_const`): obstruction

The exact target
`∃ Ke ≥ 0, ∀ c₀ > 0, c₀ ≤ c★ → ∀ᶠ X, ∫_{−T}^{T} ‖perronIntegrandK230 …‖ ≤ Ke·X/(log X)²`
(arbitrary `κ`, `c★ > 0`) is **not provable** from the in-tree results as stated:

1. **`κ` is unconstrained.** Move 1 (like every vertical `L¹` assembly here)
   requires the counting package
   `∀ x ≥ 1, |idealSummatory K x − κ x| ≤ C x^θ`; only the specific counting
   constant of `zetaExtension_three_factor232` / `counting_three237` is
   available, so an arbitrary `κ` cannot be discharged.
2. **`c★` is unconstrained.** `perronIntegrandK230` contains `H'/H` with
   `H = zetaExtension K κ`, which has a pole at every zero `ρ` of `ζ_K`. The
   edge `σ₀ = 1 − c₀/log(T+2)` lies strictly *below* the zero-free region for
   large `T`, so a zero can have `Re ρ = σ₀`. Separation at the edge (with
   `c = 2 c₀ log(T+2)`) is only known for `4 c₀ ≤ c_sep`
   (`stripSeparation236_edge237`) and `4 c₀ ≤ cχ` for `L(χ₃)`
   (`chiStripSeparation237_of_im_le237`). `EventuallySeparated237` /
   `EventuallySeparatedChi237` separate only at the *band* abscissa
   `sigma199 c T = 1 − c/(2 log²(T+2))`, not at the edge. Without separation the
   per-zero `∫ ‖1/(s − ρ)‖` is not integrable when `Re ρ = σ₀`, so the integral
   is unbounded (even `+∞`) at such `X`.

A provable form therefore needs `κ` from the counting package and `c★` capped by
the separation constants (or separation carried as a hypothesis); the full
`KEdgeVertical237` for all `c₀` additionally needs a below-band `L¹` bound /
local zero count that is not available here. No infinitude is proved, and
Erdős 479 remains **OPEN**.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics MeasureTheory
open scoped Topology ArithmeticFunction

noncomputable section

/-! ## 1. The half-band `L¹` bound with a `c`-uniform constant

This is `exists_halfband_verticalLogDerivBound237` (`Phase237VerticalCommon` §2)
with the two band bounds replaced by their `c ≥ 1`-uniform versions
`exists_integral_norm_logDeriv_zeta₁_le_uniform237` and
`exists_integral_norm_logDeriv_L3_le_uniform237` (`Phase334BandUniform`). The
pointwise decomposition `H'/H = ζ₁'/ζ₁ + L'/L`, the integrability arguments and
the monotone integral comparison are unchanged. -/

/-- **Half-band `L¹` bound at a counting package, uniform in `c ≥ 1`.**
For a counting package `(κ, θ, C)` of `ℚ(ω)` (`θ < 1`, `κ ≥ 0`, `C ≥ 0`) there is
`Cv ≥ 0` such that for every `c ≥ 1`, `T ≥ 3`, `1/2 < σ₀`, `θ < σ₀`, `σ₀ < 1`,
`σ₀ ≥ 1 − c/(2 log²(T+2))` and the two separation conditions,

`∫_{−T}^{T} ‖H'/H(σ₀+it)‖ dt ≤ Cv·T·log²(T+2)`.

The constant `Cv` is independent of `c` because the band constants are dominated
by their value at `c = 1` on `c ≥ 1`. -/
theorem exists_halfBand_verticalLogDerivBound_uniform237 {κ θ C : ℝ} (hθ : θ < 1)
    (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (CyclotomicField 3 ℚ) x) - κ * x| ≤ C * x ^ θ) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧
      ∀ c : ℝ, 1 ≤ c →
      ∀ (σ₀ T : ℝ), 3 ≤ T → 1 / 2 < σ₀ → θ < σ₀ → σ₀ < 1 →
      1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ →
      StripSeparation236 c σ₀ T → ChiStripSeparation237 c σ₀ T →
      (∫ t in (-T)..T,
        ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ Cv * T * (Real.log (T + 2)) ^ 2 := by
  obtain ⟨a, b, hab⟩ := exists_affine_exp_mul_riemannProductWeighted194
  obtain ⟨A, B, _hmult, hfact⟩ := xiChiAffineFactorization232_proved234
  obtain ⟨Cζ, hCζ0, hζ⟩ := exists_integral_norm_logDeriv_zeta₁_le_uniform237 hab
  obtain ⟨Cχ, hCχ0, hχ⟩ := exists_integral_norm_logDeriv_L3_le_uniform237 hfact
  refine ⟨Cζ + Cχ, by positivity, ?_⟩
  intro c hc1 σ₀ T hT hσhalf hθσ hσ1 hσlower hsepζ hsepχ
  have hc : (0 : ℝ) < c := by linarith
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hLpos : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hσhalf0 : (1 / 2 : ℝ) ≤ σ₀ := hσhalf.le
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
    have hH := logDeriv_zetaExtension_three237 hθ hκ hC hbound
      (s := (σ₀ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hθσ) hs1
      (hzζ t ht) (hzχ t ht)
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
        have h1 := hζ c hc1 σ₀ T hσhalf0 hσlower hσ1 hT hzζ hsepζ
        have h2 := hχ c hc1 σ₀ T hσhalf0 hσlower hσ1 hT hzχ hsepχ
        linarith
    _ = (Cζ + Cχ) * T * (Real.log (T + 2)) ^ 2 := by ring

end

end ProofGen.Erdos479
