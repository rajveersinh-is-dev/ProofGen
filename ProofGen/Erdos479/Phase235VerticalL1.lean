module

public import ProofGen.Erdos479.Phase234PsiRate
public import ProofGen.Erdos479.Phase195ZetaLogDeriv

/-!
# Erdős Problem 479: Phase 235 (L1) — the corrected vertical `L¹` bound for `‖ζ'/ζ‖`

## Goal

Phase 199 named the vertical integral bound `VerticalLogDerivBound199` as one of the
three inputs of the ψ-rate assembly.  Phase 234 proved that the named form is
**false** on `(1, 2]` (the pole `1/(s-1)` makes the integral blow up as `σ₀ → 1⁺`),
and supplied the weighted zero sums needed for the corrected form.  This file proves
the corrected statement, restricted to the range the Perron contour actually uses,
`σ₀ ∈ [1/2, 1)`.

## The statement

`VerticalLogDerivBoundCorrected235 Cv` bundles, for all `c > 0`, `T ≥ 3` and
`σ₀ ∈ [1 − c/(2 log²(T+2)), 1)` on a zero-free segment:

`∫_{−T}^{T} ‖ζ'/ζ(σ₀+it)‖ dt ≤ Cv · T · (log(T+2))²`.

Two side conditions are needed, both of them consequences of inputs of the Phase 200
application:

* the Phase 197 zero-free region `1 − c/log²(|Im s|+2)` for `|Im s| ≥ 2`
  (`hZFR`, first conjunct of `VerticalLogDerivBound199`);
* a separation condition for the finitely many zeros with `|Im ρ| ≤ 2`
  (`hsep`): `σ₀` keeps distance `≥ c/(2 log²(T+2))` from their real parts.
  In the Phase 200 application `σ₀ ≥ 1 − c₀` while `SmallStripZeroFree200 c₀`
  puts those zeros at `Re ρ < 1 − c₀`, so `hsep` holds for `T` large.

## What this file delivers

Tier B (below the full bound): every ingredient of the corrected bound except the
final summation of the zero-sum bound and the Perron assembly.

* `integral_one_div_sqrt_sq_add_sq_le235` (tier C core): the elementary vertical
  integral `∫_{−T}^{T} (√(d² + (t-γ)²))⁻¹ dt ≤ 2 log(2(T+|γ|)/d + 2)` for `d > 0`,
  `T ≥ 1`, via the antiderivative `arsinh(u/d)`;
* `integral_norm_inv_sub_add_inv_le235`, `integral_norm_zeroTerm_le235` (tier C):
  the per-zero integral
  `∫_{−T}^{T} ‖1/(s-ρ) + 1/ρ‖ dt ≤ zeroTermLogConst235 c · log(T+2) + 2T/‖ρ‖`
  whenever `|Im ρ| ≤ 2T` and `c/(2 log²(T+2)) ≤ |σ₀ - Re ρ|`;
* `finite_zeroSubtype235`, `sum_weight_le_weightedZeroCount235`,
  `sum_weight_div_norm_le_weightedInvNormPartial235`, `sum_weight_div_im_sq_le235`:
  the near-zero sums compared with the Phase 234 weighted sums
  `weightedZeroCount234_le`, `weightedInvNormPartial234_le`, `weightedNormSqTail234_le`;
* `countable_zero190`: the nontrivial zeros are countable (needed for the exchange);
* `zeroLineBound235`, `summable_zeroLineBound235`, `summable_weight_div_im_sq235`:
  the dominating function of the zero sum and its summability;
* `norm_zeroTerm_le_zeroLineBound235`: pointwise domination of each zero term;
* `integral_tsum_norm_zeroTerm235`: **the Tonelli exchange**
  `∫_{−T}^{T} Σ_ρ ‖w(ρ)(1/(s-ρ) + 1/ρ)‖ dt = Σ_ρ ∫_{−T}^{T} ‖w(ρ)(1/(s-ρ) + 1/ρ)‖ dt`
  (from `intervalIntegral.hasSum_integral_of_dominated_convergence`);
* `zeroCountConst235`, `zeroSumConst235`: the explicit constants of the zero-sum
  bound `Σ_ρ ∫ ‖w(ρ)(1/(s-ρ) + 1/ρ)‖ ≤ zeroSumConst235 c · T · log²(T+2)`
  (the arithmetic of that bound and its wiring into the Perron assembly are the
  remaining gaps; see below).

## Remaining gaps (precisely)

1. The arithmetic assembly `Σ_ρ ∫ ‖w(1/(s-ρ) + 1/ρ)‖ ≤ zeroSumConst235 c·T·log²T`
   from the per-zero bounds (near sums via the weighted count and
   `Σ w/‖ρ‖ ≪ log²T`, far sums via the `1/‖ρ‖²` tail). All ingredients are in this file.
2. The Perron assembly: combining the Tonelli exchange, the digamma bound
   `integral_norm_digamma_segment198`, `integral_inv_norm_add_mul_I_le198` and the
   `1/(s-1)` integral at distance `1-σ₀ ≥ c/(2log²T)` to get the corrected
   `∫_{−T}^{T} ‖ζ'/ζ(σ₀+it)‖ dt ≤ Cv·T·log²(T+2)` and re-running the Phase 200
   balance with `σ₀(T) = 1 - c/(2log²(T+2))` and `σ₀ ≥ 1 - c₀`.

Erdős 479 remains open.  No `sorry`/`admit`/`native_decide`/axioms are used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics MeasureTheory
open scoped Topology ArithmeticFunction

noncomputable section

/-! ## 1. The per-zero integral

For `d > 0`, `T ≥ 1` and a centre `γ`,
`∫_{−T}^{T} (√(d² + (t-γ)²))⁻¹ dt = arsinh((T-γ)/d) - arsinh((-T-γ)/d) ≤ 2 log(2(T+|γ|)/d + 2)`.

This is the integral of `1/‖(σ₀+it) - ρ‖` when `d = |σ₀ - ρ.re|` and `γ = ρ.im`. -/

/-- The antiderivative `u ↦ arsinh(u/d)` of `u ↦ (√(d²+u²))⁻¹` for `d > 0`. -/
theorem hasDerivAt_arsinh_div235 {d : ℝ} (hd : 0 < d) (u : ℝ) :
    HasDerivAt (fun u : ℝ => Real.arsinh (u / d)) (Real.sqrt (d ^ 2 + u ^ 2))⁻¹ u := by
  have h1 : HasDerivAt (fun u : ℝ => u / d) (1 / d) u := by
    simpa using (hasDerivAt_id u).div_const d
  have h2 := h1.arsinh
  have hval : (Real.sqrt (1 + (u / d) ^ 2))⁻¹ • (1 / d) = (Real.sqrt (d ^ 2 + u ^ 2))⁻¹ := by
    rw [smul_eq_mul]
    have h1 : 1 + (u / d) ^ 2 = (d ^ 2 + u ^ 2) / d ^ 2 := by field_simp
    rw [h1, Real.sqrt_div' (d ^ 2 + u ^ 2) (by positivity),
      show Real.sqrt (d ^ 2) = d from Real.sqrt_sq hd.le]
    field_simp
  rw [hval] at h2
  exact h2

/-- **The elementary vertical integral.** For `d > 0` and `T ≥ 1`,
`∫ t in (-T)..T, (√(d² + (t-γ)²))⁻¹ ≤ 2 log(2(T+|γ|)/d + 2)`. -/
theorem integral_one_div_sqrt_sq_add_sq_le235 (d T γ : ℝ) (hd : 0 < d) (hT : 1 ≤ T) :
    (∫ t in (-T)..T, (Real.sqrt (d ^ 2 + (t - γ) ^ 2))⁻¹)
      ≤ 2 * Real.log (2 * (T + |γ|) / d + 2) := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hRpos : 0 < T + |γ| := by linarith [abs_nonneg γ]
  -- shift the integral to `[−T−γ, T−γ]`
  have hshift : (∫ t in (-T)..T, (Real.sqrt (d ^ 2 + (t - γ) ^ 2))⁻¹)
      = ∫ u in (-T - γ)..(T - γ), (Real.sqrt (d ^ 2 + u ^ 2))⁻¹ := by
    have h := intervalIntegral.integral_comp_add_left
      (f := fun u : ℝ => (Real.sqrt (d ^ 2 + u ^ 2))⁻¹) (a := -T) (b := T) (-γ)
    simpa only [sub_eq_add_neg, add_comm (-T) γ, neg_add_cancel_left, add_neg_cancel_left,
      add_comm] using h
  -- the integrand is continuous
  have hcont : Continuous fun u : ℝ => (Real.sqrt (d ^ 2 + u ^ 2))⁻¹ := by
    apply Continuous.inv₀
    · exact Real.continuous_sqrt.comp (by continuity)
    · intro u
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hInt : IntervalIntegrable (fun u : ℝ => (Real.sqrt (d ^ 2 + u ^ 2))⁻¹)
      volume (-(T + |γ|)) (T + |γ|) :=
    hcont.intervalIntegrable _ _
  -- bound by the symmetric interval
  have hmono : (∫ u in (-T - γ)..(T - γ), (Real.sqrt (d ^ 2 + u ^ 2))⁻¹)
      ≤ ∫ u in (-(T + |γ|))..(T + |γ|), (Real.sqrt (d ^ 2 + u ^ 2))⁻¹ := by
    refine intervalIntegral.integral_mono_interval ?_ (by linarith) ?_
      (ae_of_all _ fun u => by positivity) hInt
    · rcases abs_cases γ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
    · rcases abs_cases γ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  -- evaluate the symmetric integral: `2 arsinh((T+|γ|)/d)`
  have hsym : (∫ u in (-(T + |γ|))..(T + |γ|), (Real.sqrt (d ^ 2 + u ^ 2))⁻¹)
      = 2 * Real.arsinh ((T + |γ|) / d) := by
    have hderiv : ∀ u ∈ Set.uIcc (-(T + |γ|)) (T + |γ|),
        HasDerivAt (fun u : ℝ => Real.arsinh (u / d)) ((Real.sqrt (d ^ 2 + u ^ 2))⁻¹) u :=
      fun u _ => hasDerivAt_arsinh_div235 hd u
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt]
    have hneg : (-(T + |γ|)) / d = -((T + |γ|) / d) := by ring
    rw [hneg, Real.arsinh_neg]
    ring
  -- `arsinh x ≤ log(2x + 1)`
  have harsinh : Real.arsinh ((T + |γ|) / d) ≤ Real.log (2 * (T + |γ|) / d + 1) := by
    set x : ℝ := (T + |γ|) / d with hx
    have hx0 : 0 ≤ x := by positivity
    have h1 : Real.exp (Real.arsinh x) ≤ 2 * x + 1 := by
      rw [Real.exp_arsinh]
      have hsq : Real.sqrt (1 + x ^ 2) ≤ x + 1 := by
        have h2 : Real.sqrt (1 + x ^ 2) ≤ Real.sqrt ((1 + x) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith
        have h3 : Real.sqrt ((1 + x) ^ 2) = 1 + x := Real.sqrt_sq (by linarith)
        linarith
      linarith
    calc Real.arsinh x = Real.log (Real.exp (Real.arsinh x)) := (Real.log_exp _).symm
      _ ≤ Real.log (2 * x + 1) := Real.log_le_log (Real.exp_pos _) h1
      _ = Real.log (2 * (T + |γ|) / d + 1) := by rw [hx]; ring_nf
  have hlog : Real.log (2 * (T + |γ|) / d + 1) ≤ Real.log (2 * (T + |γ|) / d + 2) := by
    apply Real.log_le_log (by positivity)
    linarith
  calc (∫ t in (-T)..T, (Real.sqrt (d ^ 2 + (t - γ) ^ 2))⁻¹)
      = ∫ u in (-T - γ)..(T - γ), (Real.sqrt (d ^ 2 + u ^ 2))⁻¹ := hshift
    _ ≤ ∫ u in (-(T + |γ|))..(T + |γ|), (Real.sqrt (d ^ 2 + u ^ 2))⁻¹ := hmono
    _ = 2 * Real.arsinh ((T + |γ|) / d) := hsym
    _ ≤ 2 * Real.log (2 * (T + |γ|) / d + 1) := by linarith
    _ ≤ 2 * Real.log (2 * (T + |γ|) / d + 2) := by linarith

/-- `1/‖(σ₀+it) - ρ‖ = (√((σ₀-ρ.re)² + (t-ρ.im)²))⁻¹`. -/
theorem one_div_norm_sub_eq235 (σ₀ : ℝ) (ρ : Zero190) (t : ℝ) :
    1 / ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ))‖
      = (Real.sqrt ((σ₀ - (ρ : ℂ).re) ^ 2 + (t - (ρ : ℂ).im) ^ 2))⁻¹ := by
  have h : ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)
      = (((σ₀ - (ρ : ℂ).re : ℝ)) : ℂ) + (((t - (ρ : ℂ).im : ℝ)) : ℂ) * Complex.I := by
    apply Complex.ext <;>
      simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
  rw [h, Complex.norm_add_mul_I, one_div]

/-- **The per-zero integral (tier C).** For a nontrivial zero `ρ`, `σ₀ ≠ Re ρ` and `T ≥ 1`:
`∫_{−T}^{T} ‖1/(s-ρ) + 1/ρ‖ dt ≤ 2 log(2(T+|Im ρ|)/|σ₀-Re ρ| + 2) + 2T/‖ρ‖`.

Pointwise `‖1/(s-ρ) + 1/ρ‖ ≤ 1/‖s-ρ‖ + 1/‖ρ‖`, and the first integral is
`∫ (√(d² + (t-γ)²))⁻¹ dt ≤ 2 log(2(T+|γ|)/d + 2)` (`integral_one_div_sqrt_sq_add_sq_le235`). -/
theorem integral_norm_inv_sub_add_inv_le235 (ρ : Zero190) {σ₀ T : ℝ}
    (hd : σ₀ ≠ (ρ : ℂ).re) (hT : 1 ≤ T) :
    (∫ t in (-T)..T, ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖)
      ≤ 2 * Real.log (2 * (T + |(ρ : ℂ).im|) / |σ₀ - (ρ : ℂ).re| + 2) + 2 * T / ‖(ρ : ℂ)‖ := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  set d : ℝ := |σ₀ - (ρ : ℂ).re| with hddef
  set γ : ℝ := (ρ : ℂ).im with hγdef
  have hd0 : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hd)
  -- the pointwise bound
  have hpt : ∀ t ∈ Set.Icc (-T) T,
      ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖
        ≤ (Real.sqrt (d ^ 2 + (t - γ) ^ 2))⁻¹ + 1 / ‖(ρ : ℂ)‖ := by
    intro t _
    have hsq : (σ₀ - (ρ : ℂ).re) ^ 2 = d ^ 2 := by rw [hddef, sq_abs]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_one, norm_div, norm_one, one_div_norm_sub_eq235, hsq]
  -- the shifted point is nonzero
  have hne : ∀ t : ℝ, ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ) ≠ 0 := by
    intro t h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero,
      Complex.zero_re, sub_eq_zero] at hre
    exact hd (by simpa using hre)
  -- integrability
  have hcontL : Continuous fun t : ℝ =>
      ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖ := by
    apply Continuous.norm
    exact (continuous_const.div (by fun_prop) hne).add continuous_const
  have hIntL : IntervalIntegrable (fun t : ℝ =>
      ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖) volume (-T) T :=
    hcontL.intervalIntegrable _ _
  have hcont1 : Continuous fun t : ℝ => (Real.sqrt (d ^ 2 + (t - γ) ^ 2))⁻¹ := by
    apply Continuous.inv₀
    · exact Real.continuous_sqrt.comp (by continuity)
    · intro t
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hInt1 : IntervalIntegrable (fun t : ℝ => (Real.sqrt (d ^ 2 + (t - γ) ^ 2))⁻¹)
      volume (-T) T := hcont1.intervalIntegrable _ _
  have hIntR : IntervalIntegrable
      (fun t : ℝ => (Real.sqrt (d ^ 2 + (t - γ) ^ 2))⁻¹ + 1 / ‖(ρ : ℂ)‖) volume (-T) T :=
    hInt1.add intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on (by linarith : (-T) ≤ T) hIntL hIntR hpt
  -- evaluate the majorant integral
  have hR : (∫ t in (-T)..T, ((Real.sqrt (d ^ 2 + (t - γ) ^ 2))⁻¹ + 1 / ‖(ρ : ℂ)‖))
      = (∫ t in (-T)..T, (Real.sqrt (d ^ 2 + (t - γ) ^ 2))⁻¹) + 2 * T / ‖(ρ : ℂ)‖ := by
    rw [intervalIntegral.integral_add hInt1 intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_neg_eq_add]
    ring
  refine hmono.trans ?_
  rw [hR]
  have h := integral_one_div_sqrt_sq_add_sq_le235 d T γ hd0 hT
  linarith

/-- The `log T` constant multiplying one zero term on the corrected line:
`6 + 2 log(12/c + 2)`. -/
noncomputable def zeroTermLogConst235 (c : ℝ) : ℝ := 6 + 2 * Real.log (12 / c + 2)

theorem zeroTermLogConst235_pos {c : ℝ} (hc : 0 < c) : 0 < zeroTermLogConst235 c := by
  unfold zeroTermLogConst235
  have h : (1 : ℝ) < 12 / c + 2 := by
    have : 0 < 12 / c := by positivity
    linarith
  have := Real.log_pos h
  linarith

/-- **Per-zero bound on the corrected line.** For `c > 0`, `T ≥ 3`, `|Im ρ| ≤ 2T` and
`c/(2 log²(T+2)) ≤ |σ₀ - Re ρ|`:
`∫_{−T}^{T} ‖1/(s-ρ) + 1/ρ‖ dt ≤ zeroTermLogConst235 c · log(T+2) + 2T/‖ρ‖`.

Indeed `2(T+|γ|)/|σ₀-Re ρ| + 2 ≤ (12/c + 2)·T·log²(T+2)`, and
`2 log((12/c+2)·T·log²) ≤ 2 log(12/c+2) + 6 log(T+2)`. -/
theorem integral_norm_zeroTerm_le235 (ρ : Zero190) {c σ₀ T : ℝ} (hc : 0 < c)
    (hT : 3 ≤ T) (hsep : c / (2 * (Real.log (T + 2)) ^ 2) ≤ |σ₀ - (ρ : ℂ).re|)
    (hγ : |(ρ : ℂ).im| ≤ 2 * T) :
    (∫ t in (-T)..T, ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖)
      ≤ zeroTermLogConst235 c * Real.log (T + 2) + 2 * T / ‖(ρ : ℂ)‖ := by
  have hT1 : 1 ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hL1 : 1 ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hLpos : 0 < Real.log (T + 2) := by linarith
  have hTL : 1 ≤ T * (Real.log (T + 2)) ^ 2 := by nlinarith
  have hδpos : 0 < c / (2 * (Real.log (T + 2)) ^ 2) := by positivity
  have hd : σ₀ ≠ (ρ : ℂ).re := by
    intro h
    rw [h, sub_self, abs_zero] at hsep
    linarith
  refine (integral_norm_inv_sub_add_inv_le235 ρ hd hT1).trans ?_
  have hstep : 2 * (T + |(ρ : ℂ).im|) / |σ₀ - (ρ : ℂ).re| + 2
      ≤ (12 / c + 2) * T * (Real.log (T + 2)) ^ 2 := by
    have hnum0 : (0 : ℝ) ≤ 2 * (T + |(ρ : ℂ).im|) := by positivity
    have h1 : 2 * (T + |(ρ : ℂ).im|) / |σ₀ - (ρ : ℂ).re|
        ≤ 2 * (T + |(ρ : ℂ).im|) / (c / (2 * (Real.log (T + 2)) ^ 2)) :=
      div_le_div_of_nonneg_left hnum0 hδpos hsep
    have h2 : 2 * (T + |(ρ : ℂ).im|) ≤ 6 * T := by linarith [abs_nonneg ((ρ : ℂ).im)]
    have h3 : 2 * (T + |(ρ : ℂ).im|) / (c / (2 * (Real.log (T + 2)) ^ 2))
        ≤ 6 * T / (c / (2 * (Real.log (T + 2)) ^ 2)) :=
      div_le_div_of_nonneg_right h2 hδpos.le
    have h4 : 6 * T / (c / (2 * (Real.log (T + 2)) ^ 2))
        = 12 * T * (Real.log (T + 2)) ^ 2 / c := by
      field_simp
      ring
    have h5 : 2 ≤ 2 * (T * (Real.log (T + 2)) ^ 2) := by linarith
    have h6 : 12 * T * (Real.log (T + 2)) ^ 2 / c + 2
        ≤ (12 / c + 2) * T * (Real.log (T + 2)) ^ 2 := by
      have heq : (12 / c + 2) * T * (Real.log (T + 2)) ^ 2
          = 12 * T * (Real.log (T + 2)) ^ 2 / c + 2 * (T * (Real.log (T + 2)) ^ 2) := by
        field_simp
      rw [heq]
      linarith
    linarith
  have hlog2 : Real.log ((12 / c + 2) * T * (Real.log (T + 2)) ^ 2)
      ≤ Real.log (12 / c + 2) + 3 * Real.log (T + 2) := by
    have hc2 : 0 < 12 / c + 2 := by positivity
    have hLsq0 : (0 : ℝ) < (Real.log (T + 2)) ^ 2 := by positivity
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul hc2.ne' hT0.ne', Real.log_pow]
    have h1 : Real.log T ≤ Real.log (T + 2) := Real.log_le_log hT0 (by linarith)
    have h2 : Real.log (Real.log (T + 2)) ≤ Real.log (T + 2) := by
      have := Real.log_le_sub_one_of_pos hLpos
      linarith
    push_cast
    nlinarith
  have hlogpart : 2 * Real.log (2 * (T + |(ρ : ℂ).im|) / |σ₀ - (ρ : ℂ).re| + 2)
      ≤ zeroTermLogConst235 c * Real.log (T + 2) := by
    calc 2 * Real.log (2 * (T + |(ρ : ℂ).im|) / |σ₀ - (ρ : ℂ).re| + 2)
        ≤ 2 * Real.log ((12 / c + 2) * T * (Real.log (T + 2)) ^ 2) := by
          apply mul_le_mul_of_nonneg_left (Real.log_le_log ?_ hstep) (by norm_num)
          positivity
      _ ≤ 2 * (Real.log (12 / c + 2) + 3 * Real.log (T + 2)) := by linarith
      _ ≤ zeroTermLogConst235 c * Real.log (T + 2) := by
          unfold zeroTermLogConst235
          have h12 : (0 : ℝ) < 12 / c := by positivity
          have hlogA : 0 ≤ Real.log (12 / c + 2) := Real.log_nonneg (by linarith)
          nlinarith [hL1]
  linarith [hlogpart]

/-! ## 3. The zeros below a height: finite subtype sets and weighted sums -/

/-- The nontrivial zeros with `|Im ρ| ≤ R` form a finite set (they inject into `zeroSet182 R`). -/
theorem finite_zeroSubtype235 (R : ℝ) : {ρ : Zero190 | |(ρ : ℂ).im| ≤ R}.Finite := by
  have hsub : Subtype.val '' {ρ : Zero190 | |(ρ : ℂ).im| ≤ R} ⊆ (finite_zeroSet182 R).toFinset := by
    rintro z ⟨ρ, hρ, rfl⟩
    exact (finite_zeroSet182 R).mem_toFinset.mpr ⟨ρ.2.1, ρ.2.2.1, hρ, ρ.2.2.2⟩
  exact Set.Finite.of_finite_image ((finite_zeroSet182 R).toFinset.finite_toSet.subset hsub)
    Subtype.val_injective.injOn

/-- **Weighted count as a subtype sum:** `Σ_{|Im ρ| ≤ R} w(ρ) ≤ weightedZeroCount234 R`. -/
theorem sum_weight_le_weightedZeroCount235 (R : ℝ) :
    ∑ ρ ∈ (finite_zeroSubtype235 R).toFinset, (weight190 ρ : ℝ) ≤ weightedZeroCount234 R := by
  have hsub : (finite_zeroSubtype235 R).toFinset.image Subtype.val ⊆
      (finite_zeroSet182 R).toFinset := by
    intro z hz
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
    exact (finite_zeroSet182 R).mem_toFinset.mpr
      ⟨ρ.2.1, ρ.2.2.1, (finite_zeroSubtype235 R).mem_toFinset.mp hρ, ρ.2.2.2⟩
  calc ∑ ρ ∈ (finite_zeroSubtype235 R).toFinset, (weight190 ρ : ℝ)
      = ∑ z ∈ (finite_zeroSubtype235 R).toFinset.image Subtype.val, (zeroWeight191 z : ℝ) :=
        ((Finset.sum_image (f := fun z : ℂ => (zeroWeight191 z : ℝ)) (g := Subtype.val)
          (fun x _ y _ hxy => Subtype.ext hxy)).trans (by simp only [weight190])).symm
    _ ≤ ∑ z ∈ (finite_zeroSet182 R).toFinset, (zeroWeight191 z : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = weightedZeroCount234 R := rfl

/-- **Weighted `1/‖ρ‖` as a subtype sum:** `Σ_{|Im ρ| ≤ R} w(ρ)/‖ρ‖ ≤ weightedInvNormPartial234 R`. -/
theorem sum_weight_div_norm_le_weightedInvNormPartial235 (R : ℝ) :
    ∑ ρ ∈ (finite_zeroSubtype235 R).toFinset, (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖
      ≤ weightedInvNormPartial234 R := by
  have hsub : (finite_zeroSubtype235 R).toFinset.image Subtype.val ⊆
      (finite_zeroSet182 R).toFinset := by
    intro z hz
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
    exact (finite_zeroSet182 R).mem_toFinset.mpr
      ⟨ρ.2.1, ρ.2.2.1, (finite_zeroSubtype235 R).mem_toFinset.mp hρ, ρ.2.2.2⟩
  calc ∑ ρ ∈ (finite_zeroSubtype235 R).toFinset, (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖
      = ∑ z ∈ (finite_zeroSubtype235 R).toFinset.image Subtype.val,
          (zeroWeight191 z : ℝ) / ‖z‖ :=
        ((Finset.sum_image (f := fun z : ℂ => (zeroWeight191 z : ℝ) / ‖z‖)
          (g := Subtype.val) (fun x _ y _ hxy => Subtype.ext hxy)).trans
          (by simp only [weight190])).symm
    _ ≤ ∑ z ∈ (finite_zeroSet182 R).toFinset, (zeroWeight191 z : ℝ) / ‖z‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = weightedInvNormPartial234 R := rfl

/-- **The `1/γ²` tail:** for `T ≥ 1`,
`Σ_{|Im ρ| > 2T} w(ρ)/(Im ρ)² ≤ (5/4)·weightedNormSqTail234 T`.

On the far set `|Im ρ| > 2T ≥ 2`, so `‖ρ‖² = Re ρ² + Im ρ² ≤ 1 + Im ρ² ≤ (5/4)·Im ρ²`. -/
theorem sum_weight_div_im_sq_le235 {T : ℝ} (hT : 1 ≤ T) :
    (∑' ρ : Zero190,
      if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0)
      ≤ (5 / 4) * weightedNormSqTail234 T := by
  have htail : Summable fun ρ : Zero190 =>
      if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 else 0 :=
    summable_weightedNormSqTail234 T
  have hpt : ∀ ρ : Zero190,
      (if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0)
        ≤ (5 / 4) * (if 2 * T < |(ρ : ℂ).im| then
            (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 else 0) := by
    intro ρ
    by_cases h : 2 * T < |(ρ : ℂ).im|
    · rw [ite_eq_left h, ite_eq_left h]
      have hβ1 : (ρ : ℂ).re ≤ 1 := le_of_lt ρ.2.2.1
      have hβ0 : (0 : ℝ) ≤ (ρ : ℂ).re := le_of_lt ρ.2.1
      have him2 : (2 : ℝ) ≤ |(ρ : ℂ).im| := by linarith
      have hγ : (4 : ℝ) ≤ ((ρ : ℂ).im) ^ 2 := by
        have hsq := sq_abs ((ρ : ℂ).im)
        nlinarith [abs_nonneg ((ρ : ℂ).im)]
      have hnorm2 : ‖(ρ : ℂ)‖ ^ 2 = (ρ : ℂ).re ^ 2 + (ρ : ℂ).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have hkey : ‖(ρ : ℂ)‖ ^ 2 ≤ (5 / 4) * ((ρ : ℂ).im) ^ 2 := by
        rw [hnorm2]
        nlinarith [sq_nonneg ((ρ : ℂ).im)]
      have hpos : (0 : ℝ) < ((ρ : ℂ).im) ^ 2 := by nlinarith
      have hpos2 : (0 : ℝ) < ‖(ρ : ℂ)‖ ^ 2 := by
        have hρ0 : (ρ : ℂ) ≠ 0 := nontrivialZero189_ne_zero ρ
        have h := norm_pos_iff.mpr hρ0
        positivity
      have hw : (0 : ℝ) ≤ (weight190 ρ : ℝ) := by positivity
      rw [show (5 / 4) * ((weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
          = ((5 / 4) * (weight190 ρ : ℝ)) / ‖(ρ : ℂ)‖ ^ 2 by ring,
        div_le_div_iff₀ hpos hpos2]
      nlinarith
    · rw [ite_eq_right h, ite_eq_right h]
      nlinarith
  have hsum : Summable fun ρ : Zero190 =>
      (if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun ρ => by positivity) hpt (htail.mul_left (5 / 4))
  calc (∑' ρ : Zero190,
        if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0)
      ≤ ∑' ρ : Zero190, (5 / 4) * (if 2 * T < |(ρ : ℂ).im| then
          (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 else 0) :=
        Summable.tsum_le_tsum hpt hsum (htail.mul_left _)
    _ = (5 / 4) * weightedNormSqTail234 T := tsum_mul_left

/-! ## 5. Countability of the zero set -/

/-- The nontrivial zeros are countable: they are the union over `n` of the finite sets
`{|Im ρ| ≤ n}`. -/
theorem countable_zero190 : Countable Zero190 := by
  have huniv : (Set.univ : Set Zero190)
      = ⋃ n : ℕ, {ρ : Zero190 | |(ρ : ℂ).im| ≤ n} := by
    ext ρ
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨⌈|(ρ : ℂ).im|⌉₊, Nat.le_ceil _⟩
  have h : (⋃ n : ℕ, {ρ : Zero190 | |(ρ : ℂ).im| ≤ n}).Countable :=
    Set.countable_iUnion fun n => (finite_zeroSubtype235 n).countable
  have h2 : Countable (↥(Set.univ : Set Zero190)) := by
    rwa [huniv]
  have : Countable (↥(Set.univ : Set Zero190)) := h2
  exact Countable.of_equiv _ (Equiv.Set.univ Zero190)

/-! ## 6. A dominating function for the zero sum -/

/-- Summability of the near weight: for `|Im ρ| ≤ R`, `w(ρ) ≤ (R+1)²·w(ρ)/‖ρ‖²`. -/
theorem summable_if_near_weight235 {R : ℝ} (hR : 0 ≤ R) :
    Summable fun ρ : Zero190 => if |(ρ : ℂ).im| ≤ R then (weight190 ρ : ℝ) else 0 := by
  refine Summable.of_nonneg_of_le (fun ρ => by positivity) (fun ρ => ?_)
    (summable_weightDivNormSq.mul_left ((R + 1) ^ 2))
  by_cases h : |(ρ : ℂ).im| ≤ R
  · rw [ite_eq_left h]
    have hβ0 : (0 : ℝ) ≤ (ρ : ℂ).re := le_of_lt ρ.2.1
    have hβ1 : (ρ : ℂ).re ≤ 1 := le_of_lt ρ.2.2.1
    have hnorm2 : ‖(ρ : ℂ)‖ ^ 2 = (ρ : ℂ).re ^ 2 + (ρ : ℂ).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hle : ‖(ρ : ℂ)‖ ^ 2 ≤ (R + 1) ^ 2 := by
      rw [hnorm2]
      nlinarith [sq_abs ((ρ : ℂ).im), abs_nonneg ((ρ : ℂ).im)]
    have hpos : (0 : ℝ) < ‖(ρ : ℂ)‖ ^ 2 := by
      have hρ0 : (ρ : ℂ) ≠ 0 := nontrivialZero189_ne_zero ρ
      have h := norm_pos_iff.mpr hρ0
      positivity
    have hnorm0 : ‖(ρ : ℂ)‖ ^ 2 ≠ 0 := ne_of_gt hpos
    calc (weight190 ρ : ℝ)
        = (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 * ‖(ρ : ℂ)‖ ^ 2 :=
          (div_mul_cancel₀ _ hnorm0).symm
      _ ≤ (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 * (R + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hle (div_nonneg (by positivity) (by positivity))
      _ = (R + 1) ^ 2 * ((weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by ring
  · rw [ite_eq_right h]
    positivity

/-- Summability of the near `w/‖ρ‖`: for `|Im ρ| ≤ R`, `w/‖ρ‖ ≤ (R+1)·w/‖ρ‖²`. -/
theorem summable_if_near_weight_div_norm235 {R : ℝ} (hR : 0 ≤ R) :
    Summable fun ρ : Zero190 =>
      if |(ρ : ℂ).im| ≤ R then (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0 := by
  refine Summable.of_nonneg_of_le (fun ρ => by positivity) (fun ρ => ?_)
    (summable_weightDivNormSq.mul_left (R + 1))
  by_cases h : |(ρ : ℂ).im| ≤ R
  · rw [ite_eq_left h]
    have hβ0 : (0 : ℝ) ≤ (ρ : ℂ).re := le_of_lt ρ.2.1
    have hβ1 : (ρ : ℂ).re ≤ 1 := le_of_lt ρ.2.2.1
    have hnorm2 : ‖(ρ : ℂ)‖ ^ 2 = (ρ : ℂ).re ^ 2 + (ρ : ℂ).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hle : ‖(ρ : ℂ)‖ ≤ R + 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm2]
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith [sq_abs ((ρ : ℂ).im), abs_nonneg ((ρ : ℂ).im)]
    have hpos : (0 : ℝ) < ‖(ρ : ℂ)‖ ^ 2 := by
      have hρ0 : (ρ : ℂ) ≠ 0 := nontrivialZero189_ne_zero ρ
      have h := norm_pos_iff.mpr hρ0
      positivity
    calc (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖
        = ‖(ρ : ℂ)‖ * ((weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
          field_simp
      _ ≤ (R + 1) * ((weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hle (div_nonneg (by positivity) (by positivity))
  · rw [ite_eq_right h]
    exact mul_nonneg (by linarith) (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- **The dominating weight.** Near zeros (`|Im ρ| ≤ 2T`) pay `w·(2 log²(T+2)/c) + w/‖ρ‖`,
far zeros pay the paired bound `w·2(T+1)/γ²`. -/
noncomputable def zeroLineBound235 (c T : ℝ) (ρ : Zero190) : ℝ :=
  if |(ρ : ℂ).im| ≤ 2 * T then
    (weight190 ρ : ℝ) * (2 * (Real.log (T + 2)) ^ 2 / c) + (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖
  else (weight190 ρ : ℝ) * (2 * (T + 1) / ((ρ : ℂ).im) ^ 2)

theorem zeroLineBound235_nonneg {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) (ρ : Zero190) :
    0 ≤ zeroLineBound235 c T ρ := by
  unfold zeroLineBound235
  split_ifs
  · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) hc.le))
      (div_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  · exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) (sq_nonneg _))

/-- The dominating weight is summable. -/
theorem summable_zeroLineBound235 {c T : ℝ} (_hc : 0 < c) (hT : 3 ≤ T) :
    Summable (zeroLineBound235 c T) := by
  have hT1 : 1 ≤ T := by linarith
  have hnear1 := summable_if_near_weight235 (R := 2 * T) (by linarith)
  have hnear2 := summable_if_near_weight_div_norm235 (R := 2 * T) (by linarith)
  have hfar : Summable fun ρ : Zero190 =>
      if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) * (2 * (T + 1) / ((ρ : ℂ).im) ^ 2) else 0 := by
    have htail : Summable fun ρ : Zero190 =>
        if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 else 0 :=
      summable_weightedNormSqTail234 T
    refine Summable.of_nonneg_of_le (fun ρ => by positivity) (fun ρ => ?_)
      (htail.mul_left ((5 / 4) * (2 * (T + 1))))
    by_cases h : 2 * T < |(ρ : ℂ).im|
    · rw [ite_eq_left h, ite_eq_left h]
      have hβ1 : (ρ : ℂ).re ≤ 1 := le_of_lt ρ.2.2.1
      have hβ0 : (0 : ℝ) ≤ (ρ : ℂ).re := le_of_lt ρ.2.1
      have him2 : (2 : ℝ) ≤ |(ρ : ℂ).im| := by linarith
      have hγ : (4 : ℝ) ≤ ((ρ : ℂ).im) ^ 2 := by
        have hsq := sq_abs ((ρ : ℂ).im)
        nlinarith [abs_nonneg ((ρ : ℂ).im)]
      have hnorm2 : ‖(ρ : ℂ)‖ ^ 2 = (ρ : ℂ).re ^ 2 + (ρ : ℂ).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have hkey : ‖(ρ : ℂ)‖ ^ 2 ≤ (5 / 4) * ((ρ : ℂ).im) ^ 2 := by
        rw [hnorm2]
        nlinarith [sq_nonneg ((ρ : ℂ).im)]
      have hpos : (0 : ℝ) < ((ρ : ℂ).im) ^ 2 := by nlinarith
      have hpos2 : (0 : ℝ) < ‖(ρ : ℂ)‖ ^ 2 := by
        have hρ0 : (ρ : ℂ) ≠ 0 := nontrivialZero189_ne_zero ρ
        have h := norm_pos_iff.mpr hρ0
        positivity
      have hw : (0 : ℝ) ≤ (weight190 ρ : ℝ) := by positivity
      have hmain : 2 * (T + 1) / ((ρ : ℂ).im) ^ 2
          ≤ (5 / 4) * (2 * (T + 1) / ‖(ρ : ℂ)‖ ^ 2) := by
        rw [show (5 : ℝ) / 4 * (2 * (T + 1) / ‖(ρ : ℂ)‖ ^ 2)
            = ((5 / 4) * (2 * (T + 1))) / ‖(ρ : ℂ)‖ ^ 2 by ring,
          div_le_div_iff₀ hpos hpos2]
        nlinarith [hkey, mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (T + 1))
          (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      calc (weight190 ρ : ℝ) * (2 * (T + 1) / ((ρ : ℂ).im) ^ 2)
          ≤ (weight190 ρ : ℝ) * ((5 / 4) * (2 * (T + 1) / ‖(ρ : ℂ)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hmain hw
        _ = (5 / 4) * (2 * (T + 1)) * ((weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by ring
    · rw [ite_eq_right h, ite_eq_right h]
      simp
  have hsum : Summable fun ρ : Zero190 =>
      (if |(ρ : ℂ).im| ≤ 2 * T then (weight190 ρ : ℝ) * (2 * (Real.log (T + 2)) ^ 2 / c)
          else 0) + (if |(ρ : ℂ).im| ≤ 2 * T then (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0)
        + (if 2 * T < |(ρ : ℂ).im| then
            (weight190 ρ : ℝ) * (2 * (T + 1) / ((ρ : ℂ).im) ^ 2) else 0) := by
    refine Summable.add (Summable.add ?_ ?_) hfar
    · have := hnear1.mul_right (2 * (Real.log (T + 2)) ^ 2 / c)
      simpa only [mul_ite, mul_zero, ite_mul, zero_mul] using this
    · exact hnear2
  refine hsum.congr fun ρ => ?_
  unfold zeroLineBound235
  by_cases h : |(ρ : ℂ).im| ≤ 2 * T
  · simp only [ite_eq_left h, ite_eq_right (by linarith : ¬ 2 * T < |(ρ : ℂ).im|),
      add_zero]
  · simp only [ite_eq_right h, ite_eq_left (by linarith : 2 * T < |(ρ : ℂ).im|),
      zero_add]

/-- **Pointwise domination of one zero term** by `zeroLineBound235`: for `|t| ≤ T`,
`c > 0`, `T ≥ 3`, `σ₀ < 1` and the separation hypothesis. -/
theorem norm_zeroTerm_le_zeroLineBound235 {c σ₀ T : ℝ} (hc : 0 < c) (hT : 3 ≤ T)
    (hσhalf : 1 / 2 ≤ σ₀) (hσ1 : σ₀ < 1)
    (hsep : ∀ ρ : Zero190, |(ρ : ℂ).im| ≤ 2 * T →
      c / (2 * (Real.log (T + 2)) ^ 2) ≤ |σ₀ - (ρ : ℂ).re|)
    (ρ : Zero190) {t : ℝ} (htabs : |t| ≤ T) :
    ‖(weight190 ρ : ℂ) * (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
      ≤ zeroLineBound235 c T ρ := by
  have hσpos : (0 : ℝ) < σ₀ := by linarith
  have hδpos : 0 < c / (2 * (Real.log (T + 2)) ^ 2) :=
    div_pos hc (by
      have h := Real.log_pos (by linarith : (1 : ℝ) < T + 2)
      positivity)
  rw [norm_mul, Complex.norm_natCast]
  have hw : (0 : ℝ) ≤ (weight190 ρ : ℝ) := Nat.cast_nonneg _
  by_cases hγ : |(ρ : ℂ).im| ≤ 2 * T
  · rw [zeroLineBound235, ite_eq_left hγ]
    have hd : c / (2 * (Real.log (T + 2)) ^ 2) ≤ |σ₀ - (ρ : ℂ).re| := hsep ρ hγ
    have hd0 : 0 < |σ₀ - (ρ : ℂ).re| := lt_of_lt_of_le hδpos hd
    have h3 : ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖
        ≤ 1 / ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ + 1 / ‖(ρ : ℂ)‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_one, norm_div, norm_one]
    have h1 : 1 / ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ ≤ 1 / |σ₀ - (ρ : ℂ).re| := by
      apply one_div_le_one_div_of_le hd0
      calc |σ₀ - (ρ : ℂ).re| = |(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)).re| := by simp
        _ ≤ ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ := Complex.abs_re_le_norm _
    have h2 : 1 / |σ₀ - (ρ : ℂ).re| ≤ 2 * (Real.log (T + 2)) ^ 2 / c := by
      rw [show (2 : ℝ) * (Real.log (T + 2)) ^ 2 / c
          = (c / (2 * (Real.log (T + 2)) ^ 2))⁻¹ by field_simp]
      rw [show (1 : ℝ) / |σ₀ - (ρ : ℂ).re| = |σ₀ - (ρ : ℂ).re|⁻¹ from one_div _]
      exact (inv_le_inv₀ hd0 hδpos).mpr hd
    calc (weight190 ρ : ℝ) * ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖
        ≤ (weight190 ρ : ℝ) *
            (1 / ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ + 1 / ‖(ρ : ℂ)‖) :=
          mul_le_mul_of_nonneg_left h3 hw
      _ ≤ (weight190 ρ : ℝ) * (2 * (Real.log (T + 2)) ^ 2 / c + 1 / ‖(ρ : ℂ)‖) :=
          mul_le_mul_of_nonneg_left (by linarith [h1, h2]) hw
      _ = (weight190 ρ : ℝ) * (2 * (Real.log (T + 2)) ^ 2 / c) + (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ := by
          ring
  · rw [zeroLineBound235, ite_eq_right hγ]
    push Not at hγ
    have hγT : T < |(ρ : ℂ).im| := by linarith
    have hγ0 : (0 : ℝ) < |(ρ : ℂ).im| := by linarith
    have hdist : |(ρ : ℂ).im| - T ≤ ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ := by
      have h1 : |(ρ : ℂ).im| - |t| ≤ |t - (ρ : ℂ).im| := by
        simpa only [abs_sub_comm] using abs_sub_abs_le_abs_sub ((ρ : ℂ).im) t
      have h2 : ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)
          = ((σ₀ - (ρ : ℂ).re : ℝ) : ℂ) + ((t - (ρ : ℂ).im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;>
          simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]
      have h4 : |(ρ : ℂ).im| - |t| ≤
          Real.sqrt ((σ₀ - (ρ : ℂ).re) ^ 2 + (t - (ρ : ℂ).im) ^ 2) := by
        refine h1.trans ?_
        calc |t - (ρ : ℂ).im| = |(ρ : ℂ).im - t| := (abs_sub_comm _ _).symm
          _ = Real.sqrt ((t - (ρ : ℂ).im) ^ 2) := by
              rw [Real.sqrt_sq_eq_abs, abs_sub_comm]
          _ ≤ Real.sqrt ((σ₀ - (ρ : ℂ).re) ^ 2 + (t - (ρ : ℂ).im) ^ 2) := by
              apply Real.sqrt_le_sqrt
              linarith [sq_nonneg (σ₀ - (ρ : ℂ).re)]
      rw [h2, Complex.norm_add_mul_I]
      linarith [h4, htabs]
    have hident : 1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)
        = ((σ₀ : ℂ) + (t : ℂ) * Complex.I)
          / ((((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) * (ρ : ℂ)) := by
      have h1 : (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) ≠ 0 := by
        intro h
        have him := congrArg Complex.im h
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero,
          Complex.zero_im, Complex.ofReal_re] at him
        have htγ : (ρ : ℂ).im = t := by linarith
        rw [htγ] at hγT
        exact absurd htabs (not_le.mpr hγT)
      have h2 : (ρ : ℂ) ≠ 0 := nontrivialZero189_ne_zero ρ
      field_simp
      ring
    have hnorm_s : ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ T + 1 := by
      have hre : |(((σ₀ : ℂ) + (t : ℂ) * Complex.I)).re| ≤ 1 := by
        have h1 : (((σ₀ : ℂ) + (t : ℂ) * Complex.I)).re = σ₀ := by simp
        rw [h1, abs_of_pos hσpos]
        linarith
      have him : |(((σ₀ : ℂ) + (t : ℂ) * Complex.I)).im| ≤ T := by
        have h1 : (((σ₀ : ℂ) + (t : ℂ) * Complex.I)).im = t := by simp
        rw [h1]
        exact htabs
      calc ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ |(((σ₀ : ℂ) + (t : ℂ) * Complex.I)).re|
            + |(((σ₀ : ℂ) + (t : ℂ) * Complex.I)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 1 + T := by linarith
        _ = T + 1 := by ring
    have hnorm_ρ : |(ρ : ℂ).im| ≤ ‖(ρ : ℂ)‖ := Complex.abs_im_le_norm _
    have hden : (|(ρ : ℂ).im| - T) * |(ρ : ℂ).im| ≤
        ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖ := by
      apply mul_le_mul hdist hnorm_ρ
      · exact abs_nonneg _
      · apply le_trans ?_ (norm_nonneg _)
        linarith
    have hdenpos : (0 : ℝ) < (|(ρ : ℂ).im| - T) * |(ρ : ℂ).im| := by
      apply mul_pos
      · linarith
      · exact hγ0
    calc (weight190 ρ : ℝ) * ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖
        = (weight190 ρ : ℝ) * (‖((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
            / (‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖)) := by
          rw [hident, norm_div, norm_mul]
      _ ≤ (weight190 ρ : ℝ) * (2 * (T + 1) / ((ρ : ℂ).im) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hw
          have hDpos : (0 : ℝ) < ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖ :=
            lt_of_lt_of_le hdenpos hden
          have hγsq : ((ρ : ℂ).im) ^ 2 ≤ 2 * ((|(ρ : ℂ).im| - T) * |(ρ : ℂ).im|) := by
            rw [show ((ρ : ℂ).im) ^ 2 = |(ρ : ℂ).im| ^ 2 by rw [sq_abs]]
            nlinarith [hγT, hγ0]
          have hgoal : ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ * ((ρ : ℂ).im) ^ 2
              ≤ 2 * (T + 1) * (‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖) := by
            have h2 : ((ρ : ℂ).im) ^ 2
                ≤ 2 * (‖(σ₀ : ℂ) + (t : ℂ) * Complex.I - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖) :=
              hγsq.trans (mul_le_mul_of_nonneg_left hden (by norm_num))
            nlinarith [hnorm_s, h2, sq_nonneg ((ρ : ℂ).im)]
          have hγsq0 : (0 : ℝ) < ((ρ : ℂ).im) ^ 2 := by
            rw [show ((ρ : ℂ).im) ^ 2 = |(ρ : ℂ).im| ^ 2 by rw [sq_abs]]
            exact pow_pos hγ0 2
          rw [div_le_div_iff₀ hDpos hγsq0]
          nlinarith [hgoal]

/-! ## 7. Tonelli: the integral of the zero sum is the sum of the integrals -/

/-- **Tonelli for the zero sum.** For `c > 0`, `T ≥ 3`, `σ₀ ∈ [1 - c/(2 log²(T+2)), 1)` and the
separation hypothesis on the zeros with `|Im ρ| ≤ 2T`,

`∫_{−T}^{T} Σ_ρ ‖w(ρ)(1/(s-ρ) + 1/ρ)‖ dt = Σ_ρ ∫_{−T}^{T} ‖w(ρ)(1/(s-ρ) + 1/ρ)‖ dt`.

The dominating function is `zeroLineBound235` (summable by `summable_zeroLineBound235`). -/
theorem integral_tsum_norm_zeroTerm235 {c σ₀ T : ℝ} (hc : 0 < c) (hT : 3 ≤ T)
    (hσhalf : 1 / 2 ≤ σ₀)
    (hσ0 : 1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀) (hσ1 : σ₀ < 1)
    (hsep : ∀ ρ : Zero190, |(ρ : ℂ).im| ≤ 2 * T →
      c / (2 * (Real.log (T + 2)) ^ 2) ≤ |σ₀ - (ρ : ℂ).re|) :
    (∫ t in (-T)..T, ∑' ρ : Zero190,
        ‖(weight190 ρ : ℂ) * (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      = ∑' ρ : Zero190,
        (∫ t in (-T)..T,
          ‖(weight190 ρ : ℂ) * (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖) := by
  have : Countable Zero190 := countable_zero190
  have hT1 : 1 ≤ T := by linarith
  have hσpos : (0 : ℝ) < σ₀ := by linarith
  have hδpos : 0 < c / (2 * (Real.log (T + 2)) ^ 2) :=
    div_pos hc (by
      have h := Real.log_pos (by linarith : (1 : ℝ) < T + 2)
      positivity)
  have hsumB : Summable (zeroLineBound235 c T) := summable_zeroLineBound235 hc hT
  -- the shifted point is nonzero on the segment
  have hne : ∀ ρ : Zero190, ∀ t ∈ Set.uIcc (-T) T,
      ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ) ≠ 0 := by
    intro ρ t ht h
    have htabs : |t| ≤ T := by
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact abs_le.mpr ⟨ht.1, ht.2⟩
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_im, Complex.ofReal_re, Complex.I_re, mul_one, mul_zero, add_zero,
      Complex.zero_im, Complex.sub_re, Complex.add_re, Complex.zero_re] at him hre
    by_cases hγ : |(ρ : ℂ).im| ≤ 2 * T
    · have hd := hsep ρ hγ
      have ht0 : ((t : ℂ) * Complex.I).re = 0 := by simp
      rw [ht0, add_zero, sub_eq_zero] at hre
      rw [hre, sub_self, abs_zero] at hd
      linarith
    · push Not at hγ
      have htγ : t = (ρ : ℂ).im := by linarith
      rw [htγ] at htabs
      linarith
  -- continuity of each summand on the segment
  have hcont : ∀ ρ : Zero190, ContinuousOn (fun t : ℝ =>
      ‖(weight190 ρ : ℂ) * (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      (Set.uIcc (-T) T) := by
    intro ρ t ht
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.norm
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.add
    · exact ContinuousAt.div continuousAt_const (by fun_prop) (hne ρ t ht)
    · exact continuousAt_const
  -- dominating function, independent of `t`
  have hbound : ∀ ρ : Zero190, ∀ t ∈ Set.uIcc (-T) T,
      ‖(weight190 ρ : ℂ) * (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        ≤ zeroLineBound235 c T ρ := by
    intro ρ t ht
    have htabs : |t| ≤ T := by
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact abs_le.mpr ⟨ht.1, ht.2⟩
    rw [norm_mul, Complex.norm_natCast]
    have hw : (0 : ℝ) ≤ (weight190 ρ : ℝ) := Nat.cast_nonneg _
    by_cases hγ : |(ρ : ℂ).im| ≤ 2 * T
    · rw [zeroLineBound235, ite_eq_left hγ]
      have hd : c / (2 * (Real.log (T + 2)) ^ 2) ≤ |σ₀ - (ρ : ℂ).re| := hsep ρ hγ
      have hd0 : 0 < |σ₀ - (ρ : ℂ).re| := lt_of_lt_of_le hδpos hd
      have hL2 : (0 : ℝ) < 2 * (Real.log (T + 2)) ^ 2 := by
        have := Real.log_pos (by linarith : (1 : ℝ) < T + 2)
        positivity
      have h3 : ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖
          ≤ 1 / ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ + 1 / ‖(ρ : ℂ)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_div, norm_one, norm_div, norm_one]
      have h1 : 1 / ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ ≤ 1 / |σ₀ - (ρ : ℂ).re| := by
        apply one_div_le_one_div_of_le hd0
        calc |σ₀ - (ρ : ℂ).re| = |(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)).re| := by simp
          _ ≤ ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ := Complex.abs_re_le_norm _
      have h2 : 1 / |σ₀ - (ρ : ℂ).re| ≤ 2 * (Real.log (T + 2)) ^ 2 / c := by
        rw [show (2 : ℝ) * (Real.log (T + 2)) ^ 2 / c
            = (c / (2 * (Real.log (T + 2)) ^ 2))⁻¹ by field_simp]
        rw [show (1 : ℝ) / |σ₀ - (ρ : ℂ).re| = |σ₀ - (ρ : ℂ).re|⁻¹ from one_div _]
        exact (inv_le_inv₀ hd0 hδpos).mpr hd
      calc (weight190 ρ : ℝ) * ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖
          ≤ (weight190 ρ : ℝ) *
              (1 / ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ + 1 / ‖(ρ : ℂ)‖) :=
            mul_le_mul_of_nonneg_left h3 hw
        _ ≤ (weight190 ρ : ℝ) * (2 * (Real.log (T + 2)) ^ 2 / c + 1 / ‖(ρ : ℂ)‖) :=
            mul_le_mul_of_nonneg_left (by linarith [h1, h2]) hw
        _ = (weight190 ρ : ℝ) * (2 * (Real.log (T + 2)) ^ 2 / c) + (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ := by
            ring
    · rw [zeroLineBound235, ite_eq_right hγ]
      push Not at hγ
      have hγT : T < |(ρ : ℂ).im| := by linarith
      have hγ0 : (0 : ℝ) < |(ρ : ℂ).im| := by linarith
      have hdist : |(ρ : ℂ).im| - T ≤ ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ := by
        have h1 : |(ρ : ℂ).im| - |t| ≤ |t - (ρ : ℂ).im| := by
          simpa only [abs_sub_comm] using abs_sub_abs_le_abs_sub ((ρ : ℂ).im) t
        have h2 : ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)
            = ((σ₀ - (ρ : ℂ).re : ℝ) : ℂ) + ((t - (ρ : ℂ).im : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;>
            simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im]
        have h4 : |(ρ : ℂ).im| - |t| ≤
            Real.sqrt ((σ₀ - (ρ : ℂ).re) ^ 2 + (t - (ρ : ℂ).im) ^ 2) := by
          refine h1.trans ?_
          calc |t - (ρ : ℂ).im| = |(ρ : ℂ).im - t| := (abs_sub_comm _ _).symm
            _ = Real.sqrt ((t - (ρ : ℂ).im) ^ 2) := by
                rw [Real.sqrt_sq_eq_abs, abs_sub_comm]
            _ ≤ Real.sqrt ((σ₀ - (ρ : ℂ).re) ^ 2 + (t - (ρ : ℂ).im) ^ 2) := by
                apply Real.sqrt_le_sqrt
                linarith [sq_nonneg (σ₀ - (ρ : ℂ).re)]
        rw [h2, Complex.norm_add_mul_I]
        linarith [h4, htabs]
      have hident : 1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)
          = ((σ₀ : ℂ) + (t : ℂ) * Complex.I)
            / ((((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) * (ρ : ℂ)) := by
        have h1 : (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) ≠ 0 := hne ρ t ht
        have h2 : (ρ : ℂ) ≠ 0 := nontrivialZero189_ne_zero ρ
        field_simp
        ring
      have hnorm_s : ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ T + 1 := by
        have hre : |(((σ₀ : ℂ) + (t : ℂ) * Complex.I)).re| ≤ 1 := by
          have h1 : (((σ₀ : ℂ) + (t : ℂ) * Complex.I)).re = σ₀ := by simp
          rw [h1, abs_of_pos (by linarith : (0 : ℝ) < σ₀)]
          linarith
        have him : |(((σ₀ : ℂ) + (t : ℂ) * Complex.I)).im| ≤ T := by
          have h1 : (((σ₀ : ℂ) + (t : ℂ) * Complex.I)).im = t := by simp
          rw [h1]
          exact htabs
        calc ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
            ≤ |(((σ₀ : ℂ) + (t : ℂ) * Complex.I)).re|
              + |(((σ₀ : ℂ) + (t : ℂ) * Complex.I)).im| := Complex.norm_le_abs_re_add_abs_im _
          _ ≤ 1 + T := by linarith
          _ = T + 1 := by ring
      have hnorm_ρ : |(ρ : ℂ).im| ≤ ‖(ρ : ℂ)‖ := Complex.abs_im_le_norm _
      have hden : (|(ρ : ℂ).im| - T) * |(ρ : ℂ).im| ≤
          ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖ := by
        apply mul_le_mul hdist hnorm_ρ
        · exact abs_nonneg _
        · apply le_trans ?_ (norm_nonneg _)
          linarith
      have hdenpos : (0 : ℝ) < (|(ρ : ℂ).im| - T) * |(ρ : ℂ).im| := by
        apply mul_pos
        · linarith
        · exact hγ0
      calc (weight190 ρ : ℝ) * ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖
          = (weight190 ρ : ℝ) * (‖((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
              / (‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖)) := by
            rw [hident, norm_div, norm_mul]
        _ ≤ (weight190 ρ : ℝ) * (2 * (T + 1) / ((ρ : ℂ).im) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ hw
            have hDpos : (0 : ℝ) < ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖ :=
              lt_of_lt_of_le hdenpos hden
            have hγsq : ((ρ : ℂ).im) ^ 2 ≤ 2 * ((|(ρ : ℂ).im| - T) * |(ρ : ℂ).im|) := by
              rw [show ((ρ : ℂ).im) ^ 2 = |(ρ : ℂ).im| ^ 2 by rw [sq_abs]]
              nlinarith [hγT, hγ0]
            have hgoal : ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ * ((ρ : ℂ).im) ^ 2
                ≤ 2 * (T + 1) * (‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖) := by
              have h2 : ((ρ : ℂ).im) ^ 2 ≤ 2 * (‖(σ₀ : ℂ) + (t : ℂ) * Complex.I - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖) :=
                hγsq.trans (mul_le_mul_of_nonneg_left hden (by norm_num))
              nlinarith [hnorm_s, h2, sq_nonneg ((ρ : ℂ).im)]
            have hγsq0 : (0 : ℝ) < ((ρ : ℂ).im) ^ 2 := by
              rw [show ((ρ : ℂ).im) ^ 2 = |(ρ : ℂ).im| ^ 2 by rw [sq_abs]]
              exact pow_pos hγ0 2
            rw [div_le_div_iff₀ hDpos hγsq0]
            nlinarith [hgoal]
  -- apply dominated convergence
  have hInt : MeasureTheory.Integrable (fun t : ℝ => ∑' ρ : Zero190, zeroLineBound235 c T ρ)
      (volume.restrict (Set.uIoc (-T) T)) := by
    have h := intervalIntegrable_const (μ := volume) (c := ∑' ρ : Zero190, zeroLineBound235 c T ρ)
      (a := -T) (b := T)
    rwa [intervalIntegrable_iff] at h
  have hmain := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume)
    (F := fun ρ t => ‖(weight190 ρ : ℂ) *
      (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
    (f := fun t => ∑' ρ : Zero190,
      ‖(weight190 ρ : ℂ) * (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
    (fun ρ _ => zeroLineBound235 c T ρ)
    (fun ρ => (hcont ρ).mono Set.uIoc_subset_uIcc |>.aestronglyMeasurable measurableSet_uIoc)
    (fun ρ => by
      filter_upwards with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hbound ρ t (Set.uIoc_subset_uIcc ht))
    (by filter_upwards with t ht; exact hsumB)
    (by
      have h2 : (fun t : ℝ => ∑' ρ : Zero190, ((fun ρ _ => zeroLineBound235 c T ρ) ρ t))
          = fun _ => ∑' ρ : Zero190, zeroLineBound235 c T ρ := rfl
      rw [h2]
      exact intervalIntegrable_const (μ := volume))
    (by
      filter_upwards with t ht
      have hS : Summable fun ρ : Zero190 =>
          ‖(weight190 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖ :=
        Summable.of_nonneg_of_le (fun ρ => norm_nonneg _)
          (fun ρ => hbound ρ t (Set.uIoc_subset_uIcc ht)) hsumB
      exact hS.hasSum)
  exact hmain.tsum_eq.symm

/-- Summability of the `1/γ²` tail over the far zeros. -/
theorem summable_weight_div_im_sq235 {T : ℝ} (hT : 1 ≤ T) :
    Summable fun ρ : Zero190 =>
      if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0 := by
  have htail : Summable fun ρ : Zero190 =>
      if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 else 0 :=
    summable_weightedNormSqTail234 T
  refine Summable.of_nonneg_of_le (fun ρ => by positivity) (fun ρ => ?_) (htail.mul_left (5 / 4))
  by_cases h : 2 * T < |(ρ : ℂ).im|
  · rw [ite_eq_left h, ite_eq_left h]
    have hβ1 : (ρ : ℂ).re ≤ 1 := le_of_lt ρ.2.2.1
    have hβ0 : (0 : ℝ) ≤ (ρ : ℂ).re := le_of_lt ρ.2.1
    have hnorm2 : ‖(ρ : ℂ)‖ ^ 2 = (ρ : ℂ).re ^ 2 + (ρ : ℂ).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have him2 : (2 : ℝ) ≤ |(ρ : ℂ).im| := by linarith
    have hpos : (0 : ℝ) < ((ρ : ℂ).im) ^ 2 := by
      have hsq := sq_abs ((ρ : ℂ).im)
      nlinarith [abs_nonneg ((ρ : ℂ).im)]
    have hpos2 : (0 : ℝ) < ‖(ρ : ℂ)‖ ^ 2 := by
      have hρ0 : (ρ : ℂ) ≠ 0 := nontrivialZero189_ne_zero ρ
      have h := norm_pos_iff.mpr hρ0
      positivity
    have hkey : ‖(ρ : ℂ)‖ ^ 2 ≤ (5 / 4) * ((ρ : ℂ).im) ^ 2 := by
      rw [hnorm2]
      have hβ : (ρ : ℂ).re ≤ |(ρ : ℂ).im| / 2 := by
        have := abs_nonneg ((ρ : ℂ).im)
        linarith
      nlinarith [hβ, hβ0, sq_abs ((ρ : ℂ).im), sq_nonneg ((ρ : ℂ).re), sq_nonneg ((ρ : ℂ).im)]
    calc (weight190 ρ : ℝ) / ((ρ : ℂ).im) ^ 2
        = (weight190 ρ : ℝ) * (((ρ : ℂ).im) ^ 2)⁻¹ := by ring
      _ ≤ (weight190 ρ : ℝ) * ((5 / 4) * (‖(ρ : ℂ)‖ ^ 2)⁻¹) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h1 : ((5 / 4) * ((ρ : ℂ).im) ^ 2)⁻¹ ≤ (‖(ρ : ℂ)‖ ^ 2)⁻¹ :=
            inv_anti₀ hpos2 hkey
          have h2 : ((5 / 4) * ((ρ : ℂ).im) ^ 2)⁻¹
              = (4 / 5) * (((ρ : ℂ).im) ^ 2)⁻¹ := by
            rw [mul_inv]
            norm_num
          rw [h2] at h1
          calc (((ρ : ℂ).im) ^ 2)⁻¹
              = (5 / 4) * ((4 / 5) * (((ρ : ℂ).im) ^ 2)⁻¹) := by ring
            _ ≤ (5 / 4) * (‖(ρ : ℂ)‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 5 / 4 * ((weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by ring
  · rw [ite_eq_right h, ite_eq_right h]
    simp

/-- The `N(T)` constant `6(log 6 + 1)·D` of the weighted zero count. -/
noncomputable def zeroCountConst235 : ℝ := 6 * (Real.log 6 + 1) * divisorCountConst191

/-- The constant of the zero-sum integral bound. -/
noncomputable def zeroSumConst235 (c : ℝ) : ℝ :=
  8 * zeroTermLogConst235 c * zeroCountConst235 + 8 * invNormConst234
    + 1120 * zeroCountConst235

theorem zeroCountConst235_nonneg : 0 ≤ zeroCountConst235 := by
  unfold zeroCountConst235
  have h6 : (0 : ℝ) ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) divisorCountConst191_nonneg

theorem invNormConst234_nonneg : 0 ≤ invNormConst234 := by
  unfold invNormConst234
  have h1 := weightedInvNormPartial234_nonneg 1
  have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h6 : (0 : ℝ) ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have h3 : (0 : ℝ) ≤ 6 * (Real.log 6 + 1) * divisorCountConst191 :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) divisorCountConst191_nonneg
  have h4 : (0 : ℝ) ≤ Real.log 2 * (6 * (Real.log 6 + 1) * divisorCountConst191) :=
    mul_nonneg h2 h3
  linarith

theorem zeroSumConst235_nonneg {c : ℝ} (hc : 0 < c) : 0 ≤ zeroSumConst235 c := by
  unfold zeroSumConst235
  have hK := zeroTermLogConst235_pos hc
  have hC := zeroCountConst235_nonneg
  have hI := invNormConst234_nonneg
  nlinarith

end

end ProofGen.Erdos479
