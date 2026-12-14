module

public import ProofGen.Erdos479.Phase235VerticalL1
public import ProofGen.Erdos479.Phase235HadamardRest
public import ProofGen.Erdos479.Phase234PsiRate
public import ProofGen.Erdos479.Phase232XiChiHadamard
public import ProofGen.Erdos479.Phase231LChi3Hadamard

/-!
# Erdős Problem 479: Phase 237 (χ vertical L¹) — the corrected vertical `L¹` bound for
# `‖L'/L(s, χ₃)‖`

## Goal

This is the `L(s, χ₃)` analogue of Phases 235/236 (which did `ζ`): the vertical integral
bound on the shifted line is the input of the ψ-rate machinery for the Dirichlet `L` of
`ℚ(ω)`, and Phase 226 named `DirichletL3Rate226` as open.  The plan source is
`research/wave2/DISC_A_analytic.md` §3 ("χ vertical `L¹` + `L(χ₃)` Perron").

## The statement

`ChiVerticalLogDerivBoundCorrected237 Cv` mirrors the corrected ζ predicate
`VerticalLogDerivBoundCorrected236` (`Phase236VerticalL1Assembly.lean:107`) with
`ζ ↦ L(·, χ₃)`, `Zero190 ↦ ZeroChi234`, and the `1/log` zero-free region of
`exists_Lchi3_zfr_log_width235` in place of the `ζ` one:

* `1/2 ≤ σ₀ ≤ 1 − c/(4 log²(T+2))`, `σ₀ < 1`, `T ≥ 3`, a zero-free segment
  `σ₀ + it`, `|t| ≤ T`, and the separation condition `ChiStripSeparation237 c σ₀ T`
  (distance `≥ c/(2 log²(T+2))` from the real parts of the `χ₃`-zeros with
  `|Im ρ| ≤ 2T`) imply
  `∫_{−T}^{T} ‖L'/L(σ₀+it)‖ dt ≤ Cv · T · log²(T+2)`.

`L(s, χ₃)` has no pole, so no pole term and no upper band edge are mathematically
forced (unlike `ζ`); the band is kept identical to the `ζ` one so that the two
predicates compose in the ψ-rate of `ℚ(ω)`.

## What this file proves

* `integral_norm_inv_sub_add_inv237`, `integral_norm_zeroTerm_le237` (§2): the per-zero
  integral `∫_{−T}^{T} ‖1/(s−ρ) + 1/ρ‖ dt ≤ 2 log(2(T+|Im ρ|)/|σ₀−Re ρ| + 2) + 2T/‖ρ‖`,
  stated for an arbitrary complex `ρ` (the Phase-235 proof was type-specialised to
  `Zero190`; the argument never used the zero property);
* `integral_norm_weight_mul_zeroTermChi237`: the same multiplied by the `Ξχ`-multiplicity
  weight, giving `w(ρ)·(zeroTermLogConst235 c · log(T+2) + 2T/‖ρ‖)` on the corrected line;
* `finite_zeroSubtypeChi237`, `countable_zeroChi237`, `summable_if_near_weightChi237`,
  `summable_if_near_weight_div_normChi237`, `summable_weight_div_im_sqChi237`,
  `zeroLineBoundChi237`, `summable_zeroLineBoundChi237`,
  `norm_zeroTerm_le_zeroLineBoundChi237`: the dominating function and its summability
  (from `summable_weightDivNormSqChi232`, now unconditional via `stripBoundL231_proved232`);
* `integral_tsum_norm_zeroTermChi237`: **the Tonelli exchange**
  `∫_{−T}^{T} Σ_ρ ‖w(ρ)(1/(s−ρ) + 1/ρ)‖ dt = Σ_ρ ∫_{−T}^{T} ‖w(ρ)(1/(s−ρ) + 1/ρ)‖ dt`.

Erdős 479 remains open.  No `sorry`/`admit`/`native_decide`/axioms are used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics MeasureTheory
open scoped Topology ArithmeticFunction

noncomputable section

/-! ## 1. The corrected named input for `L(s, χ₃)` -/

/-- **Separation side condition (Phase 237, χ form).** `σ₀` is at distance at least
`c/(2 log²(T+2))` from the real part of every strip zero of `L(·, χ₃)` with
`|Im ρ| ≤ 2T`.  This is the `Zero190 ↦ ZeroChi234` analogue of `StripSeparation236`. -/
def ChiStripSeparation237 (c σ₀ T : ℝ) : Prop :=
  ∀ ρ : ZeroChi234, |(ρ : ℂ).im| ≤ 2 * T →
    c / (2 * (Real.log (T + 2)) ^ 2) ≤ |σ₀ - (ρ : ℂ).re|

/-- **Corrected named input (Phase 237, χ form).** There is `c > 0` with the `1/log`
zero-free region for `L(s, χ₃)` (`exists_Lchi3_zfr_log_width235`) and the vertical
integral bound for `‖L'/L‖` on the shifted line, restricted to the Perron band
`1 − c/(2 log²(T+2)) ≤ σ₀ ≤ 1 − c/(4 log²(T+2))` and with the separation condition
`ChiStripSeparation237`.

This is the `L(s, χ₃)` analogue of `VerticalLogDerivBoundCorrected236`; the ZFR
conjunct is stated in the squared-width form for uniformity (the available
`1/log` region implies it). -/
def ChiVerticalLogDerivBoundCorrected237 (Cv : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    (∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re →
      DirichletCharacter.LFunction chi3Dir226 s ≠ 0) ∧
    (∀ (σ₀ T : ℝ), 1 / 2 ≤ σ₀ →
      1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ →
      σ₀ ≤ 1 - c / (4 * (Real.log (T + 2)) ^ 2) → σ₀ < 1 → 3 ≤ T →
      (∀ t : ℝ, |t| ≤ T →
        DirichletCharacter.LFunction chi3Dir226 ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) →
      ChiStripSeparation237 c σ₀ T →
      (∫ t in (-T)..T,
        ‖logDeriv (DirichletCharacter.LFunction chi3Dir226) ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ Cv * T * (Real.log (T + 2)) ^ 2)

/-! ## 2. The per-zero integral for an arbitrary complex `ρ`

Phase 235 proved `∫_{−T}^{T} ‖1/(s−ρ) + 1/ρ‖ dt ≤ 2 log(2(T+|Im ρ|)/|σ₀−Re ρ| + 2) + 2T/‖ρ‖`
for `ρ : Zero190`, but the proof only uses that `ρ` is a nonzero complex number.
The `χ₃` zeros `ZeroChi234` are not `Zero190`, so the statement is re-proved here in
the general form. -/

/-- `1/‖(σ₀+it) - ρ‖ = (√((σ₀-ρ.re)² + (t-ρ.im)²))⁻¹` for an arbitrary complex `ρ`
(generalisation of `one_div_norm_sub_eq235`). -/
theorem one_div_norm_sub_eq237 (σ₀ : ℝ) (ρ : ℂ) (t : ℝ) :
    1 / ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - ρ)‖
      = (Real.sqrt ((σ₀ - ρ.re) ^ 2 + (t - ρ.im) ^ 2))⁻¹ := by
  have h : ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - ρ
      = (((σ₀ - ρ.re : ℝ)) : ℂ) + (((t - ρ.im : ℝ)) : ℂ) * Complex.I := by
    apply Complex.ext <;>
      simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
  rw [h, Complex.norm_add_mul_I, one_div]

/-- **The per-zero integral (general `ρ`).** For `ρ : ℂ`, `σ₀ ≠ Re ρ` and `T ≥ 1`:
`∫_{−T}^{T} ‖1/(s-ρ) + 1/ρ‖ dt ≤ 2 log(2(T+|Im ρ|)/|σ₀-Re ρ| + 2) + 2T/‖ρ‖`
(generalisation of `integral_norm_inv_sub_add_inv_le235`). -/
theorem integral_norm_inv_sub_add_inv237 (ρ : ℂ) {σ₀ T : ℝ}
    (hd : σ₀ ≠ ρ.re) (hT : 1 ≤ T) :
    (∫ t in (-T)..T, ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - ρ) + 1 / ρ‖)
      ≤ 2 * Real.log (2 * (T + |ρ.im|) / |σ₀ - ρ.re| + 2) + 2 * T / ‖ρ‖ := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  set d : ℝ := |σ₀ - ρ.re| with hddef
  set γ : ℝ := ρ.im with hγdef
  have hd0 : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hd)
  -- the pointwise bound
  have hpt : ∀ t ∈ Set.Icc (-T) T,
      ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - ρ) + 1 / ρ‖
        ≤ (Real.sqrt (d ^ 2 + (t - γ) ^ 2))⁻¹ + 1 / ‖ρ‖ := by
    intro t _
    have hsq : (σ₀ - ρ.re) ^ 2 = d ^ 2 := by rw [hddef, sq_abs]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_one, norm_div, norm_one, one_div_norm_sub_eq237, hsq]
  -- the shifted point is nonzero
  have hne : ∀ t : ℝ, ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - ρ ≠ 0 := by
    intro t h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero,
      Complex.zero_re, sub_eq_zero] at hre
    exact hd (by simpa using hre)
  -- integrability
  have hcontL : Continuous fun t : ℝ =>
      ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - ρ) + 1 / ρ‖ := by
    apply Continuous.norm
    exact (continuous_const.div (by fun_prop) hne).add continuous_const
  have hIntL : IntervalIntegrable (fun t : ℝ =>
      ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - ρ) + 1 / ρ‖) volume (-T) T :=
    hcontL.intervalIntegrable _ _
  have hcont1 : Continuous fun t : ℝ => (Real.sqrt (d ^ 2 + (t - γ) ^ 2))⁻¹ := by
    apply Continuous.inv₀
    · exact Real.continuous_sqrt.comp (by continuity)
    · intro t
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hInt1 : IntervalIntegrable (fun t : ℝ => (Real.sqrt (d ^ 2 + (t - γ) ^ 2))⁻¹)
      volume (-T) T := hcont1.intervalIntegrable _ _
  have hIntR : IntervalIntegrable
      (fun t : ℝ => (Real.sqrt (d ^ 2 + (t - γ) ^ 2))⁻¹ + 1 / ‖ρ‖) volume (-T) T :=
    hInt1.add intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on (by linarith : (-T) ≤ T) hIntL hIntR hpt
  -- evaluate the majorant integral
  have hR : (∫ t in (-T)..T, ((Real.sqrt (d ^ 2 + (t - γ) ^ 2))⁻¹ + 1 / ‖ρ‖))
      = (∫ t in (-T)..T, (Real.sqrt (d ^ 2 + (t - γ) ^ 2))⁻¹) + 2 * T / ‖ρ‖ := by
    rw [intervalIntegral.integral_add hInt1 intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_neg_eq_add]
    ring
  refine hmono.trans ?_
  rw [hR]
  have h := integral_one_div_sqrt_sq_add_sq_le235 d T γ hd0 hT
  linarith

/-- **Per-zero bound on the corrected line (general `ρ`).** For `c > 0`, `T ≥ 3`,
`|Im ρ| ≤ 2T` and `c/(2 log²(T+2)) ≤ |σ₀ - Re ρ|`:
`∫_{−T}^{T} ‖1/(s-ρ) + 1/ρ‖ dt ≤ zeroTermLogConst235 c · log(T+2) + 2T/‖ρ‖`
(generalisation of `integral_norm_zeroTerm_le235`). -/
theorem integral_norm_zeroTerm_le237 (ρ : ℂ) {c σ₀ T : ℝ} (hc : 0 < c)
    (hT : 3 ≤ T) (hsep : c / (2 * (Real.log (T + 2)) ^ 2) ≤ |σ₀ - ρ.re|)
    (hγ : |ρ.im| ≤ 2 * T) :
    (∫ t in (-T)..T, ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - ρ) + 1 / ρ‖)
      ≤ zeroTermLogConst235 c * Real.log (T + 2) + 2 * T / ‖ρ‖ := by
  have hT1 : 1 ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hL1 : 1 ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hLpos : 0 < Real.log (T + 2) := by linarith
  have hTL : 1 ≤ T * (Real.log (T + 2)) ^ 2 := by nlinarith
  have hδpos : 0 < c / (2 * (Real.log (T + 2)) ^ 2) := by positivity
  have hd : σ₀ ≠ ρ.re := by
    intro h
    rw [h, sub_self, abs_zero] at hsep
    linarith
  refine (integral_norm_inv_sub_add_inv237 ρ hd hT1).trans ?_
  have hstep : 2 * (T + |ρ.im|) / |σ₀ - ρ.re| + 2
      ≤ (12 / c + 2) * T * (Real.log (T + 2)) ^ 2 := by
    have hnum0 : (0 : ℝ) ≤ 2 * (T + |ρ.im|) := by positivity
    have h1 : 2 * (T + |ρ.im|) / |σ₀ - ρ.re|
        ≤ 2 * (T + |ρ.im|) / (c / (2 * (Real.log (T + 2)) ^ 2)) :=
      div_le_div_of_nonneg_left hnum0 hδpos hsep
    have h2 : 2 * (T + |ρ.im|) ≤ 6 * T := by linarith [abs_nonneg ρ.im]
    have h3 : 2 * (T + |ρ.im|) / (c / (2 * (Real.log (T + 2)) ^ 2))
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
  have hlogpart : 2 * Real.log (2 * (T + |ρ.im|) / |σ₀ - ρ.re| + 2)
      ≤ zeroTermLogConst235 c * Real.log (T + 2) := by
    calc 2 * Real.log (2 * (T + |ρ.im|) / |σ₀ - ρ.re| + 2)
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

/-- **Weighted per-zero integral bound (χ).** For a strip zero `ρ` of `L(·, χ₃)` on the
corrected line,
`∫_{−T}^{T} ‖w(ρ)(1/(s-ρ) + 1/ρ)‖ dt ≤ w(ρ)·(zeroTermLogConst235 c · log(T+2) + 2T/‖ρ‖)`. -/
theorem integral_norm_weight_mul_zeroTermChi237 (ρ : ZeroChi234) {c σ₀ T : ℝ} (hc : 0 < c)
    (hT : 3 ≤ T) (hsep : c / (2 * (Real.log (T + 2)) ^ 2) ≤ |σ₀ - (ρ : ℂ).re|)
    (hγ : |(ρ : ℂ).im| ≤ 2 * T) :
    (∫ t in (-T)..T,
      ‖(weightChi234 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      ≤ (weightChi234 ρ : ℝ) *
        (zeroTermLogConst235 c * Real.log (T + 2) + 2 * T / ‖(ρ : ℂ)‖) := by
  have hbase := integral_norm_zeroTerm_le237 (ρ := (ρ : ℂ)) hc hT hsep hγ
  have hnorm : ∀ t : ℝ,
      ‖(weightChi234 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        = (weightChi234 ρ : ℝ) *
          ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖ := by
    intro t
    rw [norm_mul, Complex.norm_natCast]
  simp only [hnorm]
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left hbase (weightChi234_nonneg ρ)

/-! ## 3. The zero set: finiteness, countability, near sums and the dominating function -/

/-- The strip zeros of `L₃` with `|Im ρ| ≤ R` form a finite set (they inject into
`zeroSet232 R`). -/
theorem finite_zeroSubtypeChi237 (R : ℝ) :
    {ρ : ZeroChi234 | |(ρ : ℂ).im| ≤ R}.Finite := by
  have hsub : Subtype.val '' {ρ : ZeroChi234 | |(ρ : ℂ).im| ≤ R} ⊆
      (finite_zeroSet232 R).toFinset := by
    rintro z ⟨ρ, hρ, rfl⟩
    exact (finite_zeroSet232 R).mem_toFinset.mpr ⟨ρ.2.1, ρ.2.2.1, hρ, ρ.2.2.2⟩
  exact Set.Finite.of_finite_image ((finite_zeroSet232 R).toFinset.finite_toSet.subset hsub)
    Subtype.val_injective.injOn

/-- The strip zeros of `L₃` are countable: they are the union over `n` of the finite sets
`{|Im ρ| ≤ n}`. -/
theorem countable_zeroChi237 : Countable ZeroChi234 := by
  have huniv : (Set.univ : Set ZeroChi234)
      = ⋃ n : ℕ, {ρ : ZeroChi234 | |(ρ : ℂ).im| ≤ n} := by
    ext ρ
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨⌈|(ρ : ℂ).im|⌉₊, Nat.le_ceil _⟩
  have h : (⋃ n : ℕ, {ρ : ZeroChi234 | |(ρ : ℂ).im| ≤ n}).Countable :=
    Set.countable_iUnion fun n => (finite_zeroSubtypeChi237 n).countable
  have h2 : Countable (↥(Set.univ : Set ZeroChi234)) := by
    rwa [huniv]
  exact Countable.of_equiv _ (Equiv.Set.univ ZeroChi234)

/-- Summability of the near weight (χ): for `|Im ρ| ≤ R`,
`w(ρ) ≤ (R+1)²·w(ρ)/‖ρ‖²`. -/
theorem summable_if_near_weightChi237 {R : ℝ} (hR : 0 ≤ R) :
    Summable fun ρ : ZeroChi234 => if |(ρ : ℂ).im| ≤ R then (weightChi234 ρ : ℝ) else 0 := by
  refine Summable.of_nonneg_of_le (fun ρ => by positivity) (fun ρ => ?_)
    ((summable_weightDivNormSqChi232 stripBoundL231_proved232).mul_left ((R + 1) ^ 2))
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
      have hρ0 : (ρ : ℂ) ≠ 0 := nontrivialLZero232_ne_zero ρ
      have h := norm_pos_iff.mpr hρ0
      positivity
    have hnorm0 : ‖(ρ : ℂ)‖ ^ 2 ≠ 0 := ne_of_gt hpos
    calc (weightChi234 ρ : ℝ)
        = (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 * ‖(ρ : ℂ)‖ ^ 2 :=
          (div_mul_cancel₀ _ hnorm0).symm
      _ ≤ (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 * (R + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hle (div_nonneg (by positivity) (by positivity))
      _ = (R + 1) ^ 2 * ((weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by ring
  · rw [ite_eq_right h]
    positivity

/-- Summability of the near `w/‖ρ‖` (χ): for `|Im ρ| ≤ R`, `w/‖ρ‖ ≤ (R+1)·w/‖ρ‖²`. -/
theorem summable_if_near_weight_div_normChi237 {R : ℝ} (hR : 0 ≤ R) :
    Summable fun ρ : ZeroChi234 =>
      if |(ρ : ℂ).im| ≤ R then (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0 := by
  refine Summable.of_nonneg_of_le (fun ρ => by positivity) (fun ρ => ?_)
    ((summable_weightDivNormSqChi232 stripBoundL231_proved232).mul_left (R + 1))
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
      have hρ0 : (ρ : ℂ) ≠ 0 := nontrivialLZero232_ne_zero ρ
      have h := norm_pos_iff.mpr hρ0
      positivity
    calc (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖
        = ‖(ρ : ℂ)‖ * ((weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
          field_simp
      _ ≤ (R + 1) * ((weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hle (div_nonneg (by positivity) (by positivity))
  · rw [ite_eq_right h]
    exact mul_nonneg (by linarith) (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- The `1/γ²` tail (χ): for `T ≥ 1`,
`Σ_{|Im ρ| > 2T} w(ρ)/(Im ρ)²` is summable, dominated by `(5/4)·Σ w(ρ)/‖ρ‖²`.
On the far set `|Im ρ| > 2T ≥ 2`, so `‖ρ‖² = Re ρ² + Im ρ² ≤ 1 + Im ρ² ≤ (5/4)·Im ρ²`. -/
theorem summable_weight_div_im_sqChi237 {T : ℝ} (hT : 1 ≤ T) :
    Summable fun ρ : ZeroChi234 =>
      if 2 * T < |(ρ : ℂ).im| then (weightChi234 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0 := by
  refine Summable.of_nonneg_of_le (fun ρ => by positivity) (fun ρ => ?_)
    ((summable_weightDivNormSqChi232 stripBoundL231_proved232).mul_left (5 / 4))
  by_cases h : 2 * T < |(ρ : ℂ).im|
  · rw [ite_eq_left h]
    show (zeroWeightChi232 (ρ : ℂ) : ℝ) / ((ρ : ℂ).im) ^ 2
      ≤ (5 / 4) * ((zeroWeightChi232 (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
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
      have hρ0 : (ρ : ℂ) ≠ 0 := nontrivialLZero232_ne_zero ρ
      have h := norm_pos_iff.mpr hρ0
      positivity
    have hw : (0 : ℝ) ≤ (zeroWeightChi232 (ρ : ℂ) : ℝ) := by positivity
    rw [show (5 / 4 : ℝ) * ((zeroWeightChi232 (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
        = ((5 / 4) * (zeroWeightChi232 (ρ : ℂ) : ℝ)) / ‖(ρ : ℂ)‖ ^ 2 by ring,
      div_le_div_iff₀ hpos hpos2]
    nlinarith [hkey, hw]
  · rw [ite_eq_right h]
    positivity

/-- **The dominating weight (χ).** Near zeros (`|Im ρ| ≤ 2T`) pay
`w·(2 log²(T+2)/c) + w/‖ρ‖`, far zeros pay the paired bound `w·2(T+1)/γ²`. -/
noncomputable def zeroLineBoundChi237 (c T : ℝ) (ρ : ZeroChi234) : ℝ :=
  if |(ρ : ℂ).im| ≤ 2 * T then
    (weightChi234 ρ : ℝ) * (2 * (Real.log (T + 2)) ^ 2 / c) + (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖
  else (weightChi234 ρ : ℝ) * (2 * (T + 1) / ((ρ : ℂ).im) ^ 2)

theorem zeroLineBoundChi237_nonneg {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) (ρ : ZeroChi234) :
    0 ≤ zeroLineBoundChi237 c T ρ := by
  unfold zeroLineBoundChi237
  split_ifs
  · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) hc.le))
      (div_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  · exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) (sq_nonneg _))

/-- The dominating weight is summable (χ). -/
theorem summable_zeroLineBoundChi237 {c T : ℝ} (_hc : 0 < c) (hT : 3 ≤ T) :
    Summable (zeroLineBoundChi237 c T) := by
  have hT1 : 1 ≤ T := by linarith
  have hnear1 := summable_if_near_weightChi237 (R := 2 * T) (by linarith)
  have hnear2 := summable_if_near_weight_div_normChi237 (R := 2 * T) (by linarith)
  have hbase := summable_weightDivNormSqChi232 stripBoundL231_proved232
  have hfar : Summable fun ρ : ZeroChi234 =>
      if 2 * T < |(ρ : ℂ).im| then (weightChi234 ρ : ℝ) * (2 * (T + 1) / ((ρ : ℂ).im) ^ 2)
      else 0 := by
    refine Summable.of_nonneg_of_le (fun ρ => by positivity) (fun ρ => ?_)
      (hbase.mul_left ((5 / 4) * (2 * (T + 1))))
    by_cases h : 2 * T < |(ρ : ℂ).im|
    · rw [ite_eq_left h]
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
        have hρ0 : (ρ : ℂ) ≠ 0 := nontrivialLZero232_ne_zero ρ
        have h := norm_pos_iff.mpr hρ0
        positivity
      have hw : (0 : ℝ) ≤ (weightChi234 ρ : ℝ) := by positivity
      have hmain : 2 * (T + 1) / ((ρ : ℂ).im) ^ 2
          ≤ (5 / 4) * (2 * (T + 1) / ‖(ρ : ℂ)‖ ^ 2) := by
        rw [show (5 : ℝ) / 4 * (2 * (T + 1) / ‖(ρ : ℂ)‖ ^ 2)
            = ((5 / 4) * (2 * (T + 1))) / ‖(ρ : ℂ)‖ ^ 2 by ring,
          div_le_div_iff₀ hpos hpos2]
        nlinarith [hkey, mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (T + 1))
          (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      calc (weightChi234 ρ : ℝ) * (2 * (T + 1) / ((ρ : ℂ).im) ^ 2)
          ≤ (weightChi234 ρ : ℝ) * ((5 / 4) * (2 * (T + 1) / ‖(ρ : ℂ)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hmain hw
        _ = (5 / 4) * (2 * (T + 1)) * ((weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by ring
    · rw [ite_eq_right h]
      positivity
  have hsum : Summable fun ρ : ZeroChi234 =>
      (if |(ρ : ℂ).im| ≤ 2 * T then (weightChi234 ρ : ℝ) * (2 * (Real.log (T + 2)) ^ 2 / c)
          else 0) + (if |(ρ : ℂ).im| ≤ 2 * T then (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0)
        + (if 2 * T < |(ρ : ℂ).im| then
            (weightChi234 ρ : ℝ) * (2 * (T + 1) / ((ρ : ℂ).im) ^ 2) else 0) := by
    refine Summable.add (Summable.add ?_ ?_) hfar
    · have := hnear1.mul_right (2 * (Real.log (T + 2)) ^ 2 / c)
      simpa only [mul_ite, mul_zero, ite_mul, zero_mul] using this
    · exact hnear2
  refine hsum.congr fun ρ => ?_
  unfold zeroLineBoundChi237
  by_cases h : |(ρ : ℂ).im| ≤ 2 * T
  · simp only [ite_eq_left h, ite_eq_right (by linarith : ¬ 2 * T < |(ρ : ℂ).im|),
      add_zero]
  · simp only [ite_eq_right h, ite_eq_left (by linarith : 2 * T < |(ρ : ℂ).im|),
      zero_add]

/-- **Pointwise domination of one zero term (χ)** by `zeroLineBoundChi237`: for `|t| ≤ T`,
`c > 0`, `T ≥ 3`, `1/2 ≤ σ₀ < 1` and the separation hypothesis. -/
theorem norm_zeroTerm_le_zeroLineBoundChi237 {c σ₀ T : ℝ} (hc : 0 < c) (hT : 3 ≤ T)
    (hσhalf : 1 / 2 ≤ σ₀) (hσ1 : σ₀ < 1)
    (hsep : ∀ ρ : ZeroChi234, |(ρ : ℂ).im| ≤ 2 * T →
      c / (2 * (Real.log (T + 2)) ^ 2) ≤ |σ₀ - (ρ : ℂ).re|)
    (ρ : ZeroChi234) {t : ℝ} (htabs : |t| ≤ T) :
    ‖(weightChi234 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
      ≤ zeroLineBoundChi237 c T ρ := by
  have hσpos : (0 : ℝ) < σ₀ := by linarith
  have hδpos : 0 < c / (2 * (Real.log (T + 2)) ^ 2) :=
    div_pos hc (by
      have h := Real.log_pos (by linarith : (1 : ℝ) < T + 2)
      positivity)
  rw [norm_mul, Complex.norm_natCast]
  have hw : (0 : ℝ) ≤ (weightChi234 ρ : ℝ) := Nat.cast_nonneg _
  by_cases hγ : |(ρ : ℂ).im| ≤ 2 * T
  · rw [zeroLineBoundChi237, ite_eq_left hγ]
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
    calc (weightChi234 ρ : ℝ) *
        ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖
        ≤ (weightChi234 ρ : ℝ) *
            (1 / ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ + 1 / ‖(ρ : ℂ)‖) :=
          mul_le_mul_of_nonneg_left h3 hw
      _ ≤ (weightChi234 ρ : ℝ) * (2 * (Real.log (T + 2)) ^ 2 / c + 1 / ‖(ρ : ℂ)‖) :=
          mul_le_mul_of_nonneg_left (by linarith [h1, h2]) hw
      _ = (weightChi234 ρ : ℝ) * (2 * (Real.log (T + 2)) ^ 2 / c) + (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ := by
          ring
  · rw [zeroLineBoundChi237, ite_eq_right hγ]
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
      have h2 : (ρ : ℂ) ≠ 0 := nontrivialLZero232_ne_zero ρ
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
    calc (weightChi234 ρ : ℝ) *
        ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖
        = (weightChi234 ρ : ℝ) * (‖((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
            / (‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖)) := by
          rw [hident, norm_div, norm_mul]
      _ ≤ (weightChi234 ρ : ℝ) * (2 * (T + 1) / ((ρ : ℂ).im) ^ 2) := by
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

/-- **Tonelli for the χ zero sum.** For `c > 0`, `T ≥ 3`, `σ₀ ∈ [1 - c/(2 log²(T+2)), 1)` and
the separation hypothesis on the zeros with `|Im ρ| ≤ 2T`,

`∫_{−T}^{T} Σ_ρ ‖w(ρ)(1/(s-ρ) + 1/ρ)‖ dt = Σ_ρ ∫_{−T}^{T} ‖w(ρ)(1/(s-ρ) + 1/ρ)‖ dt`.

The dominating function is `zeroLineBoundChi237` (summable by
`summable_zeroLineBoundChi237`). -/
theorem integral_tsum_norm_zeroTermChi237 {c σ₀ T : ℝ} (hc : 0 < c) (hT : 3 ≤ T)
    (hσhalf : 1 / 2 ≤ σ₀)
    (hσ0 : 1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀) (hσ1 : σ₀ < 1)
    (hsep : ∀ ρ : ZeroChi234, |(ρ : ℂ).im| ≤ 2 * T →
      c / (2 * (Real.log (T + 2)) ^ 2) ≤ |σ₀ - (ρ : ℂ).re|) :
    (∫ t in (-T)..T, ∑' ρ : ZeroChi234,
        ‖(weightChi234 ρ : ℂ) *
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      = ∑' ρ : ZeroChi234,
        (∫ t in (-T)..T,
          ‖(weightChi234 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖) := by
  have : Countable ZeroChi234 := countable_zeroChi237
  have hT1 : 1 ≤ T := by linarith
  have hσpos : (0 : ℝ) < σ₀ := by linarith
  have hδpos : 0 < c / (2 * (Real.log (T + 2)) ^ 2) :=
    div_pos hc (by
      have h := Real.log_pos (by linarith : (1 : ℝ) < T + 2)
      positivity)
  have hsumB : Summable (zeroLineBoundChi237 c T) := summable_zeroLineBoundChi237 hc hT
  -- the shifted point is nonzero on the segment
  have hne : ∀ ρ : ZeroChi234, ∀ t ∈ Set.uIcc (-T) T,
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
  have hcont : ∀ ρ : ZeroChi234, ContinuousOn (fun t : ℝ =>
      ‖(weightChi234 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      (Set.uIcc (-T) T) := by
    intro ρ t ht
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.norm
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.add
    · exact ContinuousAt.div continuousAt_const (by fun_prop) (hne ρ t ht)
    · exact continuousAt_const
  -- dominating function, independent of `t`
  have hbound : ∀ ρ : ZeroChi234, ∀ t ∈ Set.uIcc (-T) T,
      ‖(weightChi234 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        ≤ zeroLineBoundChi237 c T ρ := by
    intro ρ t ht
    have htabs : |t| ≤ T := by
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact abs_le.mpr ⟨ht.1, ht.2⟩
    exact norm_zeroTerm_le_zeroLineBoundChi237 hc hT hσhalf hσ1 hsep ρ htabs
  -- apply dominated convergence
  have hmain := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume)
    (F := fun ρ t => ‖(weightChi234 ρ : ℂ) *
      (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
    (f := fun t => ∑' ρ : ZeroChi234,
      ‖(weightChi234 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
    (fun ρ _ => zeroLineBoundChi237 c T ρ)
    (fun ρ => (hcont ρ).mono Set.uIoc_subset_uIcc |>.aestronglyMeasurable measurableSet_uIoc)
    (fun ρ => by
      filter_upwards with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hbound ρ t (Set.uIoc_subset_uIcc ht))
    (by filter_upwards with t ht; exact hsumB)
    (by
      have h2 : (fun t : ℝ => ∑' ρ : ZeroChi234, ((fun ρ _ => zeroLineBoundChi237 c T ρ) ρ t))
          = fun _ => ∑' ρ : ZeroChi234, zeroLineBoundChi237 c T ρ := rfl
      rw [h2]
      exact intervalIntegrable_const (μ := volume))
    (by
      filter_upwards with t ht
      have hS : Summable fun ρ : ZeroChi234 =>
          ‖(weightChi234 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖ :=
        Summable.of_nonneg_of_le (fun ρ => norm_nonneg _)
          (fun ρ => hbound ρ t (Set.uIoc_subset_uIcc ht)) hsumB
      exact hS.hasSum)
  exact hmain.tsum_eq.symm

/-! ## 4. The zero-sum arithmetic for `L(χ₃)`

The near weighted sums are the Phase-232/234 `L₃` sums (`middle_weight_sum_le234`,
`middle_weight_div_norm_le234`), the far tail is `tsum_compl_weightDivNormSq_le234`.
-/

/-- Multiplicity-weighted count of the `L₃` strip zeros with `|Im ρ| ≤ R`. -/
noncomputable def weightedZeroCountChi237 (R : ℝ) : ℝ :=
  ∑ z ∈ (finite_zeroSet232 R).toFinset, (zeroWeightChi232 z : ℝ)

theorem weightedZeroCountChi237_nonneg (R : ℝ) : 0 ≤ weightedZeroCountChi237 R :=
  Finset.sum_nonneg fun z _ => by positivity

/-- **Weighted zero count `≪ R log R` (χ, unconditional)**, from the divisor-sum
count `sum_zeroWeightChi232_le_divisorSum232` and `divisorSumChi232_le`. -/
theorem weightedZeroCountChi237_le (R : ℝ) (hR : 1 ≤ R) :
    weightedZeroCountChi237 R ≤ divisorCountConstChi232 stripBoundL231_proved232
      * (2 * (R + 3) + 4) * Real.log (2 * (R + 3) + 4) := by
  refine (sum_zeroWeightChi232_le_divisorSum232 (T := R)
    (U := (finite_zeroSet232 R).toFinset)
    (fun z hz => (finite_zeroSet232 R).mem_toFinset.mp hz)).trans ?_
  exact divisorSumChi232_le stripBoundL231_proved232 (by linarith)

/-- A `tsum` supported on the zeros with `|Im ρ| ≤ R` is the finite sum over them (χ). -/
theorem tsum_ite_im_le_eq_sumChi237 {R : ℝ} {f : ZeroChi234 → ℝ} :
    ∑' ρ : ZeroChi234, (if |(ρ : ℂ).im| ≤ R then f ρ else 0)
      = ∑ ρ ∈ (finite_zeroSubtypeChi237 R).toFinset, f ρ := by
  rw [tsum_eq_sum (s := (finite_zeroSubtypeChi237 R).toFinset) (fun ρ hρ => by
    rw [ite_eq_right]
    intro h
    exact hρ ((finite_zeroSubtypeChi237 R).mem_toFinset.mpr h))]
  exact Finset.sum_congr rfl fun ρ hρ => by
    rw [ite_eq_left (show |(ρ : ℂ).im| ≤ R from (finite_zeroSubtypeChi237 R).mem_toFinset.mp hρ)]

/-- **Weighted count as a subtype sum (χ):** `Σ_{|Im ρ| ≤ R} w(ρ) ≤ weightedZeroCountChi237 R`. -/
theorem sum_weight_le_weightedZeroCountChi237 (R : ℝ) :
    ∑ ρ ∈ (finite_zeroSubtypeChi237 R).toFinset, (weightChi234 ρ : ℝ)
      ≤ weightedZeroCountChi237 R := by
  have hsub : (finite_zeroSubtypeChi237 R).toFinset.image Subtype.val ⊆
      (finite_zeroSet232 R).toFinset := by
    intro z hz
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
    exact (finite_zeroSet232 R).mem_toFinset.mpr
      ⟨ρ.2.1, ρ.2.2.1, (finite_zeroSubtypeChi237 R).mem_toFinset.mp hρ, ρ.2.2.2⟩
  calc ∑ ρ ∈ (finite_zeroSubtypeChi237 R).toFinset, (weightChi234 ρ : ℝ)
      = ∑ z ∈ (finite_zeroSubtypeChi237 R).toFinset.image Subtype.val, (zeroWeightChi232 z : ℝ) :=
        ((Finset.sum_image (f := fun z : ℂ => (zeroWeightChi232 z : ℝ)) (g := Subtype.val)
          (fun x _ y _ hxy => Subtype.ext hxy)).trans (by simp only [weightChi234])).symm
    _ ≤ ∑ z ∈ (finite_zeroSet232 R).toFinset, (zeroWeightChi232 z : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = weightedZeroCountChi237 R := rfl

/-- **First moment of the `L₃` zero sum (χ):**
`Σ_{|Im ρ| ≤ 2T} w(ρ)/‖ρ‖ ≤ C₁ log²(2T+2)` for `T ≥ 3`. -/
theorem sum_weight_div_norm_le_middleChi237 {T : ℝ} (hT : 3 ≤ T) :
    ∑ ρ ∈ (finite_zeroSubtypeChi237 (2 * T)).toFinset, (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖
      ≤ firstMomentConst234 stripBoundL231_proved232 * (Real.log (2 * T + 2)) ^ 2 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (s := (finite_zeroSubtypeChi237 (2 * T)).toFinset)
    (t := middleSetChi234 (2 * T)) ?_ (fun _ _ _ => by positivity)).trans ?_
  · intro ρ hρ
    rw [mem_middleSetChi234]
    have him := (finite_zeroSubtypeChi237 (2 * T)).mem_toFinset.mp hρ
    simp only [Set.mem_ofPred_eq] at him
    have h1 : ‖(ρ : ℂ)‖ ≤ |(ρ : ℂ).re| + |(ρ : ℂ).im| := Complex.norm_le_abs_re_add_abs_im _
    have h2 : |(ρ : ℂ).re| ≤ 1 := by rw [abs_of_pos ρ.2.1]; exact le_of_lt ρ.2.2.1
    linarith
  · exact middle_weight_div_norm_le234 stripBoundL231_proved232 (by linarith)

/-- The per-zero majorant of the χ zero-sum integral. -/
noncomputable def zeroTermBoundChi237 (c T : ℝ) (ρ : ZeroChi234) : ℝ :=
  if |(ρ : ℂ).im| ≤ 2 * T then
    (weightChi234 ρ : ℝ) *
      (zeroTermLogConst235 c * Real.log (T + 2) + 2 * T / ‖(ρ : ℂ)‖)
  else
    (weightChi234 ρ : ℝ) * (4 * T * (T + 1) / ((ρ : ℂ).im) ^ 2)

/-- Summability of the per-zero majorant (χ). -/
theorem summable_zeroTermBoundChi237 {c T : ℝ} (_hc : 0 < c) (hT : 3 ≤ T) :
    Summable (zeroTermBoundChi237 c T) := by
  have hR : (0 : ℝ) ≤ 2 * T := by linarith
  have h1 := summable_if_near_weightChi237 (R := 2 * T) hR
  have h2 := summable_if_near_weight_div_normChi237 (R := 2 * T) hR
  have h3 := summable_weight_div_im_sqChi237 (T := T) (by linarith)
  have hsum : Summable fun ρ : ZeroChi234 =>
      (zeroTermLogConst235 c * Real.log (T + 2)) *
        (if |(ρ : ℂ).im| ≤ 2 * T then (weightChi234 ρ : ℝ) else 0)
      + (2 * T) * (if |(ρ : ℂ).im| ≤ 2 * T then (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0)
      + (4 * T * (T + 1)) *
        (if 2 * T < |(ρ : ℂ).im| then (weightChi234 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0) := by
    refine Summable.add (Summable.add ?_ ?_) ?_
    · simpa using h1.mul_left (zeroTermLogConst235 c * Real.log (T + 2))
    · simpa using h2.mul_left (2 * T)
    · simpa using h3.mul_left (4 * T * (T + 1))
  refine hsum.congr fun ρ => ?_
  unfold zeroTermBoundChi237
  by_cases h : |(ρ : ℂ).im| ≤ 2 * T
  · simp only [ite_eq_left h, ite_eq_right (by linarith : ¬ 2 * T < |(ρ : ℂ).im|)]
    ring
  · simp only [ite_eq_right h, ite_eq_left (by linarith : 2 * T < |(ρ : ℂ).im|)]
    ring

/-- The constant of the χ zero-sum integral bound. -/
noncomputable def zeroSumConstChi237 (c : ℝ) : ℝ :=
  28 * zeroTermLogConst235 c * divisorCountConstChi232 stripBoundL231_proved232
    + 8 * firstMomentConst234 stripBoundL231_proved232
    + 5 * tailConstChi234 stripBoundL231_proved232

theorem zeroSumConstChi237_nonneg {c : ℝ} (hc : 0 < c) : 0 ≤ zeroSumConstChi237 c := by
  unfold zeroSumConstChi237
  have hK := zeroTermLogConst235_pos hc
  have h1 := divisorCountConstChi232_nonneg stripBoundL231_proved232
  have h2 := firstMomentConst234_nonneg stripBoundL231_proved232
  have h3 := tailConstChi234_nonneg stripBoundL231_proved232
  nlinarith

/-- **The χ zero-sum arithmetic.** For `c > 0` and `T ≥ 3`,
`Σ_ρ ∫_{−T}^{T} ‖w(ρ)(1/(s-ρ) + 1/ρ)‖ ≤ zeroSumConstChi237 c · T · log²(T+2)`. -/
theorem tsum_zeroTermBoundChi237_le {c T : ℝ} (hc : 0 < c) (hT : 3 ≤ T) :
    ∑' ρ : ZeroChi234, zeroTermBoundChi237 c T ρ
      ≤ zeroSumConstChi237 c * T * (Real.log (T + 2)) ^ 2 := by
  have hT1 : 1 ≤ T := by linarith
  have hL1 : 1 ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hL0 : (0 : ℝ) < Real.log (T + 2) := by linarith
  have hD := divisorCountConstChi232_nonneg stripBoundL231_proved232
  have hC1 := firstMomentConst234_nonneg stripBoundL231_proved232
  have htail := tailConstChi234_nonneg stripBoundL231_proved232
  have hlog2 : Real.log (2 * T + 2) ≤ 2 * Real.log (T + 2) := by
    have harg' : (0 : ℝ) < 2 * T + 2 := by linarith
    have hsq : 2 * T + 2 ≤ (T + 2) ^ 2 := by nlinarith
    calc Real.log (2 * T + 2) ≤ Real.log ((T + 2) ^ 2) := Real.log_le_log harg' hsq
      _ = 2 * Real.log (T + 2) := by rw [Real.log_pow]; push_cast; ring
  have hlog20 : (0 : ℝ) ≤ Real.log (2 * T + 2) := Real.log_nonneg (by linarith)
  -- (1) near weighted count
  have hS1 : (∑' ρ : ZeroChi234, if |(ρ : ℂ).im| ≤ 2 * T then (weightChi234 ρ : ℝ) else 0)
      ≤ 28 * divisorCountConstChi232 stripBoundL231_proved232 * T * Real.log (T + 2) := by
    rw [tsum_ite_im_le_eq_sumChi237]
    refine (sum_weight_le_weightedZeroCountChi237 (2 * T)).trans ?_
    refine (weightedZeroCountChi237_le (2 * T) (by linarith)).trans ?_
    have harg : 2 * (2 * T + 3) + 4 ≤ 14 * T := by linarith
    have harg0 : (0 : ℝ) < 2 * (2 * T + 3) + 4 := by linarith
    have hlog : Real.log (2 * (2 * T + 3) + 4) ≤ 2 * Real.log (T + 2) := by
      have hsq : 2 * (2 * T + 3) + 4 ≤ (T + 2) ^ 2 := by nlinarith
      calc Real.log (2 * (2 * T + 3) + 4) ≤ Real.log ((T + 2) ^ 2) := Real.log_le_log harg0 hsq
        _ = 2 * Real.log (T + 2) := by rw [Real.log_pow]; push_cast; ring
    calc divisorCountConstChi232 stripBoundL231_proved232 * (2 * (2 * T + 3) + 4)
          * Real.log (2 * (2 * T + 3) + 4)
        ≤ (divisorCountConstChi232 stripBoundL231_proved232 * (14 * T))
            * (2 * Real.log (T + 2)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left harg hD
          · exact hlog
          · exact Real.log_nonneg (by linarith)
          · positivity
      _ = 28 * divisorCountConstChi232 stripBoundL231_proved232 * T * Real.log (T + 2) := by ring
  -- (2) near weighted `1/‖ρ‖`
  have hS2 : (∑' ρ : ZeroChi234,
        if |(ρ : ℂ).im| ≤ 2 * T then (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0)
      ≤ 4 * firstMomentConst234 stripBoundL231_proved232 * (Real.log (T + 2)) ^ 2 := by
    rw [tsum_ite_im_le_eq_sumChi237]
    refine (sum_weight_div_norm_le_middleChi237 hT).trans ?_
    have hsq : (Real.log (2 * T + 2)) ^ 2 ≤ (2 * Real.log (T + 2)) ^ 2 :=
      pow_le_pow_left₀ hlog20 hlog2 2
    calc firstMomentConst234 stripBoundL231_proved232 * (Real.log (2 * T + 2)) ^ 2
        ≤ firstMomentConst234 stripBoundL231_proved232 * (2 * Real.log (T + 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hC1
      _ = 4 * firstMomentConst234 stripBoundL231_proved232 * (Real.log (T + 2)) ^ 2 := by ring
  -- (3) far tail
  have hS3 : (∑' ρ : ZeroChi234,
        if 2 * T < |(ρ : ℂ).im| then (weightChi234 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0)
      ≤ (5 / 4) * tailConstChi234 stripBoundL231_proved232 *
          (Real.log (T + 2) / (T + 2)) := by
    set s : Finset ZeroChi234 := (finite_norm_le234 (2 * T)).toFinset with hsdef
    have hs : ∀ ρ : ZeroChi234, ρ ∉ s → 2 * T ≤ ‖((ρ : ZeroChi234) : ℂ)‖ := by
      intro ρ hρ
      have h : ¬ ‖((ρ : ZeroChi234) : ℂ)‖ ≤ 2 * T :=
        fun hle => hρ ((finite_norm_le234 (2 * T)).mem_toFinset.mpr hle)
      linarith
    have htail271 := tsum_compl_weightDivNormSq_le234 stripBoundL231_proved232 s
      (by linarith : (0 : ℝ) ≤ T) hs
    have hcomp : (∑' ρ : ZeroChi234,
          if ρ ∉ s then (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 else 0)
        = ∑' ρ : {ρ : ZeroChi234 // ρ ∉ s},
          (weightChi234 (ρ : ZeroChi234) : ℝ) / ‖((ρ : ZeroChi234) : ℂ)‖ ^ 2 := by
      have h := tsum_subtype {ρ : ZeroChi234 | ρ ∉ s}
        (fun ρ : ZeroChi234 => (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
      simp only [Set.indicator, Set.mem_ofPred_eq] at h
      exact h.symm
    have hbase : Summable fun ρ : ZeroChi234 =>
        if ρ ∉ s then (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 else 0 :=
      Summable.of_nonneg_of_le (fun ρ => by positivity) (fun ρ => by
        by_cases h : ρ ∈ s
        · rw [ite_eq_right (not_not.mpr h)]
          positivity
        · rw [ite_eq_left (show ρ ∉ s from h)]
          exact le_rfl) (summable_weightDivNormSqChi232 stripBoundL231_proved232)
    have hpt : ∀ ρ : ZeroChi234,
        (if 2 * T < |(ρ : ℂ).im| then (weightChi234 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0)
          ≤ (5 / 4) * (if ρ ∉ s then (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 else 0) := by
      intro ρ
      by_cases h : 2 * T < |(ρ : ℂ).im|
      · have hnorm : 2 * T < ‖(ρ : ℂ)‖ := lt_of_lt_of_le h (Complex.abs_im_le_norm _)
        have hnot : ρ ∉ s := by
          intro hmem
          have hle : ‖(ρ : ℂ)‖ ≤ 2 * T := (finite_norm_le234 (2 * T)).mem_toFinset.mp hmem
          linarith
        rw [ite_eq_left h, ite_eq_left hnot]
        have hpos : (0 : ℝ) < ((ρ : ℂ).im) ^ 2 := by
          have h2 : (2 : ℝ) ≤ |(ρ : ℂ).im| := by linarith
          have := sq_abs ((ρ : ℂ).im)
          nlinarith [abs_nonneg ((ρ : ℂ).im)]
        have hpos2 : (0 : ℝ) < ‖(ρ : ℂ)‖ ^ 2 := by
          have hρ0 : (ρ : ℂ) ≠ 0 := nontrivialLZero232_ne_zero ρ
          have hp := norm_pos_iff.mpr hρ0
          positivity
        have hβ1 : (ρ : ℂ).re ≤ 1 := le_of_lt ρ.2.2.1
        have hβ0 : (0 : ℝ) ≤ (ρ : ℂ).re := le_of_lt ρ.2.1
        have hnorm2 : ‖(ρ : ℂ)‖ ^ 2 = (ρ : ℂ).re ^ 2 + (ρ : ℂ).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          ring
        have hkey : ‖(ρ : ℂ)‖ ^ 2 ≤ (5 / 4) * ((ρ : ℂ).im) ^ 2 := by
          rw [hnorm2]
          nlinarith [sq_nonneg ((ρ : ℂ).im)]
        show (zeroWeightChi232 (ρ : ℂ) : ℝ) / ((ρ : ℂ).im) ^ 2
            ≤ (5 / 4) * ((zeroWeightChi232 (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
        rw [show (5 / 4 : ℝ) * ((zeroWeightChi232 (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
            = ((5 / 4) * (zeroWeightChi232 (ρ : ℂ) : ℝ)) / ‖(ρ : ℂ)‖ ^ 2 by ring,
          div_le_div_iff₀ hpos hpos2]
        have hw : (0 : ℝ) ≤ (zeroWeightChi232 (ρ : ℂ) : ℝ) := by positivity
        nlinarith [hkey, hw]
      · rw [ite_eq_right h]
        positivity
    calc (∑' ρ : ZeroChi234, if 2 * T < |(ρ : ℂ).im| then (weightChi234 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0)
        ≤ ∑' ρ : ZeroChi234, (5 / 4) * (if ρ ∉ s then (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 else 0) :=
          Summable.tsum_le_tsum hpt (summable_weight_div_im_sqChi237 hT1) (hbase.mul_left (5 / 4))
      _ = (5 / 4) * ∑' ρ : ZeroChi234, (if ρ ∉ s then (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 else 0) :=
          tsum_mul_left
      _ = (5 / 4) * ∑' ρ : {ρ : ZeroChi234 // ρ ∉ s},
            (weightChi234 (ρ : ZeroChi234) : ℝ) / ‖((ρ : ZeroChi234) : ℂ)‖ ^ 2 := by rw [hcomp]
      _ ≤ (5 / 4) * (tailConstChi234 stripBoundL231_proved232 *
            (Real.log (T + 2) / (T + 2))) :=
          mul_le_mul_of_nonneg_left htail271 (by norm_num)
      _ = (5 / 4) * tailConstChi234 stripBoundL231_proved232 *
            (Real.log (T + 2) / (T + 2)) := by ring
  -- decomposition of the majorant
  have hA1 : Summable fun ρ : ZeroChi234 =>
      (zeroTermLogConst235 c * Real.log (T + 2)) *
        (if |(ρ : ℂ).im| ≤ 2 * T then (weightChi234 ρ : ℝ) else 0) :=
    (summable_if_near_weightChi237 (R := 2 * T) (by linarith)).mul_left _
  have hA2 : Summable fun ρ : ZeroChi234 =>
      (2 * T) * (if |(ρ : ℂ).im| ≤ 2 * T then (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0) :=
    (summable_if_near_weight_div_normChi237 (R := 2 * T) (by linarith)).mul_left _
  have hA3 : Summable fun ρ : ZeroChi234 =>
      (4 * T * (T + 1)) *
        (if 2 * T < |(ρ : ℂ).im| then (weightChi234 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0) :=
    (summable_weight_div_im_sqChi237 hT1).mul_left _
  have hdecomp : ∑' ρ : ZeroChi234, zeroTermBoundChi237 c T ρ
      = (zeroTermLogConst235 c * Real.log (T + 2))
          * (∑' ρ : ZeroChi234, if |(ρ : ℂ).im| ≤ 2 * T then (weightChi234 ρ : ℝ) else 0)
        + (2 * T) * (∑' ρ : ZeroChi234,
            if |(ρ : ℂ).im| ≤ 2 * T then (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0)
        + (4 * T * (T + 1)) * (∑' ρ : ZeroChi234,
            if 2 * T < |(ρ : ℂ).im| then (weightChi234 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0) := by
    rw [show zeroTermBoundChi237 c T = fun ρ : ZeroChi234 =>
        (zeroTermLogConst235 c * Real.log (T + 2)) *
          (if |(ρ : ℂ).im| ≤ 2 * T then (weightChi234 ρ : ℝ) else 0)
        + ((2 * T) * (if |(ρ : ℂ).im| ≤ 2 * T then (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0)
          + (4 * T * (T + 1)) *
            (if 2 * T < |(ρ : ℂ).im| then (weightChi234 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0)) from ?_]
    · rw [hA1.tsum_add (hA2.add hA3), hA2.tsum_add hA3, tsum_mul_left, tsum_mul_left,
        tsum_mul_left]
      ring
    · funext ρ
      unfold zeroTermBoundChi237
      by_cases h : |(ρ : ℂ).im| ≤ 2 * T
      · simp only [ite_eq_left h, ite_eq_right (by linarith : ¬ 2 * T < |(ρ : ℂ).im|)]
        ring
      · simp only [ite_eq_right h, ite_eq_left (by linarith : 2 * T < |(ρ : ℂ).im|)]
        ring
  rw [hdecomp]
  have hK1 : (0 : ℝ) ≤ zeroTermLogConst235 c * Real.log (T + 2) :=
    mul_nonneg (zeroTermLogConst235_pos hc).le hL0.le
  have hK2 : (0 : ℝ) ≤ 2 * T := by linarith
  have hK3 : (0 : ℝ) ≤ 4 * T * (T + 1) := by positivity
  have h1 : (zeroTermLogConst235 c * Real.log (T + 2))
        * (∑' ρ : ZeroChi234, if |(ρ : ℂ).im| ≤ 2 * T then (weightChi234 ρ : ℝ) else 0)
      ≤ 28 * zeroTermLogConst235 c * divisorCountConstChi232 stripBoundL231_proved232 *
          T * (Real.log (T + 2)) ^ 2 := by
    calc (zeroTermLogConst235 c * Real.log (T + 2))
          * (∑' ρ : ZeroChi234, if |(ρ : ℂ).im| ≤ 2 * T then (weightChi234 ρ : ℝ) else 0)
        ≤ (zeroTermLogConst235 c * Real.log (T + 2))
            * (28 * divisorCountConstChi232 stripBoundL231_proved232 * T * Real.log (T + 2)) :=
          mul_le_mul_of_nonneg_left hS1 hK1
      _ = 28 * zeroTermLogConst235 c * divisorCountConstChi232 stripBoundL231_proved232 *
            T * (Real.log (T + 2)) ^ 2 := by ring
  have h2 : (2 * T) * (∑' ρ : ZeroChi234,
        if |(ρ : ℂ).im| ≤ 2 * T then (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0)
      ≤ 8 * firstMomentConst234 stripBoundL231_proved232 * T * (Real.log (T + 2)) ^ 2 := by
    calc (2 * T) * (∑' ρ : ZeroChi234,
          if |(ρ : ℂ).im| ≤ 2 * T then (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0)
        ≤ (2 * T) * (4 * firstMomentConst234 stripBoundL231_proved232 *
            (Real.log (T + 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left hS2 hK2
      _ = 8 * firstMomentConst234 stripBoundL231_proved232 * T * (Real.log (T + 2)) ^ 2 := by ring
  have h4 : (4 * T * (T + 1)) * ((5 / 4) * tailConstChi234 stripBoundL231_proved232 *
        (Real.log (T + 2) / (T + 2)))
      ≤ 5 * tailConstChi234 stripBoundL231_proved232 * T * (Real.log (T + 2)) ^ 2 := by
    have hratio : (T + 1) / (T + 2) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hlogsq : Real.log (T + 2) ≤ (Real.log (T + 2)) ^ 2 := by nlinarith
    have hstep : (4 * T * (T + 1)) * ((5 / 4) * tailConstChi234 stripBoundL231_proved232 *
          (Real.log (T + 2) / (T + 2)))
        = 5 * tailConstChi234 stripBoundL231_proved232 * T *
            ((T + 1) / (T + 2)) * Real.log (T + 2) := by
      field_simp
    rw [hstep]
    have h1 : 5 * tailConstChi234 stripBoundL231_proved232 * T * ((T + 1) / (T + 2)) *
          Real.log (T + 2)
        ≤ 5 * tailConstChi234 stripBoundL231_proved232 * T * 1 * Real.log (T + 2) := by
      apply mul_le_mul_of_nonneg_right _ hL0.le
      apply mul_le_mul_of_nonneg_left hratio
      positivity
    calc 5 * tailConstChi234 stripBoundL231_proved232 * T * ((T + 1) / (T + 2)) *
          Real.log (T + 2)
        ≤ 5 * tailConstChi234 stripBoundL231_proved232 * T * 1 * Real.log (T + 2) := h1
      _ ≤ 5 * tailConstChi234 stripBoundL231_proved232 * T * (Real.log (T + 2)) ^ 2 := by
          have h5 : (0 : ℝ) ≤ 5 * tailConstChi234 stripBoundL231_proved232 * T := by positivity
          nlinarith [hlogsq]
  have h3 : (4 * T * (T + 1)) * (∑' ρ : ZeroChi234,
        if 2 * T < |(ρ : ℂ).im| then (weightChi234 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0)
      ≤ 5 * tailConstChi234 stripBoundL231_proved232 * T * (Real.log (T + 2)) ^ 2 :=
    (mul_le_mul_of_nonneg_left hS3 hK3).trans h4
  have hR : zeroSumConstChi237 c * T * (Real.log (T + 2)) ^ 2
      = 28 * zeroTermLogConst235 c * divisorCountConstChi232 stripBoundL231_proved232 *
          T * (Real.log (T + 2)) ^ 2
        + 8 * firstMomentConst234 stripBoundL231_proved232 * T * (Real.log (T + 2)) ^ 2
        + 5 * tailConstChi234 stripBoundL231_proved232 * T * (Real.log (T + 2)) ^ 2 := by
    unfold zeroSumConstChi237
    ring
  rw [hR]
  exact add_le_add (add_le_add h1 h2) h3

/-! ## 5. Per-zero and zero-sum integral bounds, and the Perron assembly

Mirror of Phase 236 §4–5 for `L(s, χ₃)`: the per-zero integral bound is
`integral_norm_weight_mul_zeroTermChi237` (near zeros) and the pointwise majorant
`zeroLineBoundChi237` (far zeros), the zero sum is bounded by
`tsum_zeroTermBoundChi237_le`, and the Perron assembly combines the log-derivative
bridge `logDeriv_LFunction_chi3_eq231` with the Hadamard partial fractions
`logDeriv_XiChi_eq235`.  `L(s, χ₃)` is entire, so there is **no** pole term
`1/(s−1)` (unlike `ζ`). -/

/-- **The shifted point is nonzero on the segment (χ).** For `T ≥ 3`, `c > 0`, and the
separation condition, `(σ₀ + it) - ρ ≠ 0` for `|t| ≤ T` and any strip zero `ρ`. -/
theorem sub_zero_ne_zeroChi237 {c σ₀ T : ℝ} (hc : 0 < c) (hT : 3 ≤ T)
    (hsep : ChiStripSeparation237 c σ₀ T) (ρ : ZeroChi234) {t : ℝ} (htabs : |t| ≤ T) :
    ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one,
    Complex.zero_re, sub_eq_zero] at hre
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero,
    Complex.zero_im, sub_eq_zero] at him
  by_cases hγ : |(ρ : ℂ).im| ≤ 2 * T
  · have hd := hsep ρ hγ
    have hzero : σ₀ - (ρ : ℂ).re = 0 := by linarith
    rw [hzero, abs_zero] at hd
    have hpos : 0 < c / (2 * (Real.log (T + 2)) ^ 2) := by
      apply div_pos hc
      have hlog : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
      positivity
    linarith
  · push Not at hγ
    have ht : |t| = |(ρ : ℂ).im| := by
      have h' : t = (ρ : ℂ).im := by linarith
      rw [h']
    rw [ht] at htabs
    linarith

/-- Continuity on the segment of one weighted zero term (χ). -/
theorem continuousOn_weight_mul_zeroTermChi237 {c σ₀ T : ℝ} (hc : 0 < c) (hT : 3 ≤ T)
    (hsep : ChiStripSeparation237 c σ₀ T) (ρ : ZeroChi234) :
    ContinuousOn (fun t : ℝ => (weightChi234 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)))
      (Set.uIcc (-T) T) := by
  have hne : ∀ t ∈ Set.uIcc (-T) T,
      (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) ≠ 0 := by
    intro t ht
    have htabs : |t| ≤ T := by
      rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
      exact abs_le.mpr ⟨ht.1, ht.2⟩
    exact sub_zero_ne_zeroChi237 hc hT hsep ρ htabs
  have h1 : ContinuousOn
      (fun t : ℝ => (1 : ℂ) / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)))
      (Set.uIcc (-T) T) :=
    ContinuousOn.div continuousOn_const (by fun_prop) hne
  exact continuousOn_const.mul (h1.add continuousOn_const)

/-- **Per-zero integral bound for the χ zero sum (all zeros):** the integral over
`[−T, T]` of one weighted zero term is at most `zeroTermBoundChi237 c T ρ`.
Near zeros this is `integral_norm_weight_mul_zeroTermChi237`; far zeros
(`|Im ρ| > 2T`) integrate the pointwise majorant `zeroLineBoundChi237`
(`2T · w·2(T+1)/γ² = w·4T(T+1)/γ²`). -/
theorem integral_norm_weight_mul_zeroTerm_le_boundChi237 (ρ : ZeroChi234) {c σ₀ T : ℝ}
    (hc : 0 < c) (hT : 3 ≤ T) (hσhalf : 1 / 2 ≤ σ₀) (hσ1 : σ₀ < 1)
    (hsep : ChiStripSeparation237 c σ₀ T) :
    (∫ t in (-T)..T,
      ‖(weightChi234 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      ≤ zeroTermBoundChi237 c T ρ := by
  by_cases hγ : |(ρ : ℂ).im| ≤ 2 * T
  · rw [zeroTermBoundChi237, ite_eq_left hγ]
    exact integral_norm_weight_mul_zeroTermChi237 ρ hc hT (hsep ρ hγ) hγ
  · rw [zeroTermBoundChi237, ite_eq_right hγ]
    have hInt : IntervalIntegrable (fun t : ℝ =>
        ‖(weightChi234 ρ : ℂ) *
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖) volume (-T) T :=
      ((continuousOn_weight_mul_zeroTermChi237 hc hT hsep ρ).norm).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on (by linarith : (-T) ≤ T) hInt
      intervalIntegrable_const (fun t ht =>
        norm_zeroTerm_le_zeroLineBoundChi237 hc hT hσhalf hσ1 hsep ρ
          (abs_le.mpr ⟨ht.1, ht.2⟩))
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const, zeroLineBoundChi237, ite_eq_right hγ]
    simp only [smul_eq_mul]
    ring

/-- **Continuity on the segment of the norm of the χ zero sum.** Weierstrass
(`continuousOn_tsum`) with dominating function `zeroLineBoundChi237`. -/
theorem continuousOn_norm_tsum_zeroTermChi237 {c σ₀ T : ℝ} (hc : 0 < c) (hT : 3 ≤ T)
    (hσhalf : 1 / 2 ≤ σ₀) (hσ1 : σ₀ < 1) (hsep : ChiStripSeparation237 c σ₀ T) :
    ContinuousOn (fun t : ℝ => ∑' ρ : ZeroChi234,
      ‖(weightChi234 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      (Set.uIcc (-T) T) := by
  have hsumB : Summable (zeroLineBoundChi237 c T) := summable_zeroLineBoundChi237 hc hT
  refine continuousOn_tsum (u := zeroLineBoundChi237 c T) (fun ρ => ?_) hsumB
    (fun ρ t ht => ?_)
  · exact (continuousOn_weight_mul_zeroTermChi237 hc hT hsep ρ).norm
  · have htabs : |t| ≤ T := by
      rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
      exact abs_le.mpr ⟨ht.1, ht.2⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_zeroTerm_le_zeroLineBoundChi237 hc hT hσhalf hσ1 hsep ρ htabs

/-- Interval integrability of the (norm of the) χ zero sum on the segment. -/
theorem intervalIntegrable_norm_tsum_zeroTermChi237 {c σ₀ T : ℝ} (hc : 0 < c) (hT : 3 ≤ T)
    (hσhalf : 1 / 2 ≤ σ₀) (hσ1 : σ₀ < 1) (hsep : ChiStripSeparation237 c σ₀ T) :
    IntervalIntegrable (fun t : ℝ => ‖∑' ρ : ZeroChi234,
      (weightChi234 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      volume (-T) T := by
  have hsumB : Summable (zeroLineBoundChi237 c T) := summable_zeroLineBoundChi237 hc hT
  have hcont : ContinuousOn (fun t : ℝ => ∑' ρ : ZeroChi234,
      (weightChi234 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)))
      (Set.uIcc (-T) T) := by
    refine continuousOn_tsum (u := zeroLineBoundChi237 c T) (fun ρ => ?_) hsumB
      (fun ρ t ht => ?_)
    · exact continuousOn_weight_mul_zeroTermChi237 hc hT hsep ρ
    · have htabs : |t| ≤ T := by
        rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
        exact abs_le.mpr ⟨ht.1, ht.2⟩
      exact norm_zeroTerm_le_zeroLineBoundChi237 hc hT hσhalf hσ1 hsep ρ htabs
  exact hcont.norm.intervalIntegrable

/-- **The χ zero-sum integral bound under separation:**
`∫‖Σ_ρ w(ρ)(1/(s-ρ) + 1/ρ)‖ ≤ zeroSumConstChi237 c · T · log²(T+2)`. -/
theorem integral_norm_tsum_zeroTerm_le237 {c σ₀ T : ℝ} (hc : 0 < c) (hT : 3 ≤ T)
    (hσhalf : 1 / 2 ≤ σ₀) (hσ0 : 1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀)
    (hσ1 : σ₀ < 1) (hsep : ChiStripSeparation237 c σ₀ T) :
    (∫ t in (-T)..T, ‖∑' ρ : ZeroChi234,
      (weightChi234 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      ≤ zeroSumConstChi237 c * T * (Real.log (T + 2)) ^ 2 := by
  have hIntNorm := intervalIntegrable_norm_tsum_zeroTermChi237 hc hT hσhalf hσ1 hsep
  have hIntSum : IntervalIntegrable (fun t : ℝ => ∑' ρ : ZeroChi234,
      ‖(weightChi234 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      volume (-T) T :=
    (continuousOn_norm_tsum_zeroTermChi237 hc hT hσhalf hσ1 hsep).intervalIntegrable
  have hsumB : Summable (zeroLineBoundChi237 c T) := summable_zeroLineBoundChi237 hc hT
  have hmono := intervalIntegral.integral_mono_on (by linarith : (-T) ≤ T) hIntNorm hIntSum
    (fun t ht => norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun ρ => norm_nonneg _)
      (fun ρ => norm_zeroTerm_le_zeroLineBoundChi237 hc hT hσhalf hσ1 hsep ρ
        (abs_le.mpr ⟨ht.1, ht.2⟩)) hsumB))
  refine hmono.trans ?_
  rw [integral_tsum_norm_zeroTermChi237 hc hT hσhalf hσ0 hσ1 hsep]
  refine (Summable.tsum_le_tsum (fun ρ =>
    integral_norm_weight_mul_zeroTerm_le_boundChi237 ρ hc hT hσhalf hσ1 hsep)
    (Summable.of_nonneg_of_le
      (fun ρ => intervalIntegral.integral_nonneg (by linarith) (fun _ _ => norm_nonneg _))
      (fun ρ => integral_norm_weight_mul_zeroTerm_le_boundChi237 ρ hc hT hσhalf hσ1 hsep)
      (summable_zeroTermBoundChi237 hc hT))
    (summable_zeroTermBoundChi237 hc hT)).trans
    (tsum_zeroTermBoundChi237_le hc hT)

/-- **The Perron assembly for `L(χ₃)`.** For the Hadamard factorization
`Ξχ = e^{A+Bz} P_w` of `xiChiAffineFactorization232_proved234` and `c > 0`, there is
`C ≥ 0` such that for `T ≥ 3`, `σ₀` in the Perron band
`1 − c/(2 log²(T+2)) ≤ σ₀ ≤ 1 − c/(4 log²(T+2))` (with `1/2 ≤ σ₀ < 1`), on a zero-free
segment with separation `ChiStripSeparation237 c σ₀ T`,

`∫_{−T}^{T} ‖L'/L(σ₀+it, χ₃)‖ dt ≤ C · T · log²(T+2)`.

Proof: `logDeriv_LFunction_chi3_eq231` (bridge to `Ξχ`), `logDeriv_XiChi_eq235`
(Hadamard partial fractions), triangle inequality, integrated: the zero sum by
`integral_norm_tsum_zeroTerm_le237`, the digamma term by
`integral_norm_digamma_segment198` at `σ₀ + 1`, and `∫ ‖1/s‖ ≤ 10 log(T+2)` by
`integral_inv_norm_add_mul_I_le198`.  There is no `1/(s−1)` pole term: `L(χ₃)` is entire. -/
theorem exists_integral_norm_logDeriv_L3_le237 {A B : ℂ}
    (hfact : ∀ z : ℂ, XiChi231 z = Complex.exp (A + B * z) * weightedProductChi232 z)
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ₀ T : ℝ), 1 / 2 ≤ σ₀ →
      1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ →
      σ₀ ≤ 1 - c / (4 * (Real.log (T + 2)) ^ 2) → σ₀ < 1 → 3 ≤ T →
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
  intro σ₀ T hσhalf hσlower hσupper hσ1 hT hz hsep
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hL : 1 ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hL0 : 0 ≤ Real.log (T + 2) := by linarith
  have hLsq : 1 ≤ (Real.log (T + 2)) ^ 2 := by nlinarith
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
  have hTL : T ≤ T * (Real.log (T + 2)) ^ 2 := by nlinarith
  have hLsq' : Real.log (T + 2) ≤ (Real.log (T + 2)) ^ 2 := by nlinarith
  have hTL2 : Real.log (T + 2) ≤ T * (Real.log (T + 2)) ^ 2 := by nlinarith
  have hna : ‖B‖ * (T - -T) ≤ 2 * ‖B‖ * T * (Real.log (T + 2)) ^ 2 := by
    have h2T : T - -T = 2 * T := by ring
    rw [h2T]
    nlinarith [norm_nonneg B]
  have hl3 : (1 / 2) * ‖Complex.log (3 : ℂ)‖ * (T - -T)
      ≤ ‖Complex.log (3 : ℂ)‖ * T * (Real.log (T + 2)) ^ 2 := by
    have h2T : T - -T = 2 * T := by ring
    rw [h2T]
    nlinarith [norm_nonneg (Complex.log (3 : ℂ))]
  have hlπ : (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ * (T - -T)
      ≤ ‖Complex.log (Real.pi : ℂ)‖ * T * (Real.log (T + 2)) ^ 2 := by
    have h2T : T - -T = 2 * T := by ring
    rw [h2T]
    nlinarith [norm_nonneg (Complex.log (Real.pi : ℂ))]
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

/-! ## 6. Headline: the corrected named input for `L(χ₃)` -/

/-- **Corrected vertical `L¹` bound for `‖L'/L(·, χ₃)‖` (Phase 237).**
There is `Cv ≥ 0` with `ChiVerticalLogDerivBoundCorrected237 Cv`: the zero-free region
is Phase 235's `exists_Lchi3_zfr_log_width235` (squared-width form), and the vertical
integral bound in the Perron band is the Perron assembly
`exists_integral_norm_logDeriv_L3_le237`. -/
theorem exists_chiVerticalLogDerivBoundCorrected237 :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ ChiVerticalLogDerivBoundCorrected237 Cv := by
  obtain ⟨A, B, _hmult, hfact⟩ := xiChiAffineFactorization232_proved234
  obtain ⟨c, hc, hZFR⟩ := exists_Lchi3_zfr_log_width235
  obtain ⟨Cv, hCv0, hCv⟩ := exists_integral_norm_logDeriv_L3_le237 (A := A) (B := B) hfact hc
  refine ⟨Cv, hCv0, c, hc, ?_, hCv⟩
  intro s hs2 hsre
  apply hZFR s hs2
  have hlog1 : 1 ≤ Real.log (|s.im| + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg s.im])]
    linarith [Real.exp_one_lt_d9, abs_nonneg s.im]
  have hlogpos : 0 < Real.log (|s.im| + 2) := by linarith
  have hle : c / (Real.log (|s.im| + 2)) ^ 2 ≤ c / Real.log (|s.im| + 2) := by
    apply div_le_div_of_nonneg_left hc.le hlogpos
    nlinarith
  linarith

end

end ProofGen.Erdos479
