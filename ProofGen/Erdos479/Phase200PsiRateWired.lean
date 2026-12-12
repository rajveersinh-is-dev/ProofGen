module

public import ProofGen.Erdos479.Phase199PsiRateAssembly

/-!
# Erdős Problem 479: Phase 200 — wiring the ψ-rate from the `c/(log T)²` region

## Goal

Phase 199 assembled the analytic pieces of the ψ-rate at the unconditional
zero-free width `c/(log T)²` but left three gaps (its module docs):

1. nonvanishing of `ζ` on the compact piece `|Im s| ≤ 2`, `Re s ∈ [1/2, 2]`;
2. a pointwise log-derivative bound on the two horizontal edges
   `Im s = ±T`, `Re s ∈ [σ₀, c]`;
3. the contour assembly itself.

This phase closes 1 and 3 and names 2.

## Named inputs

* `VerticalLogDerivBound199 Cv` (Phase 199): the Phase 197 zero-free region of
  width `c/(log)²` together with the vertical integral bound for `‖ζ'/ζ‖` on
  the shifted line, for one common constant `c > 0`.
* `SmallStripZeroFree200 c0` (this file): `ζ s ≠ 0` for `|Im s| ≤ 2` and
  `Re s ≥ 1 − c0`, `s ≠ 1`. This is a compact-strip statement: it contains
  the unformalized first-zero fact `|Im ρ₁| ≈ 14.13` (every zero with
  `|Im| ≤ 2` would have to lie left of `Re = 1 − c0`) and would follow from
  rigorous numerics. Note that `Re s ≥ 1` is free in Mathlib
  (`riemannZeta_ne_zero_of_one_le_re`), so the input only concerns
  `Re s < 1`.
* `HorizontalEdgeBound200 Ch` (this file): the pointwise bound
  `‖ζ'/ζ(σ ± iT)‖ ≤ Ch·(log(T+2))²` on the horizontal edges. It is **not**
  derived here: bounding `ζ'/ζ` at a point needs the *local* zero count
  (zeros in discs centred anywhere with sharp `r log T` dependence), which
  Phase 199's local-count audit shows is out of reach of the current
  Hadamard-product + Jensen machinery. It is kept as the third named input.

## What is delivered

* `zf_rect200` (tier C): the rectangle `[max(σ₀, 1−c0), c'] × [−T,T]` is
  zero-free away from `s = 1`, splitting `|Im| ≥ 2` (Phase 197 region,
  inside `hV`) from `|Im| ≤ 2` (the compact input `hSmall`);
* `integral_norm_perronIntegrand_le200`: the vertical piece at a general
  left edge `σ₀ ∈ [1/2, 2]` is `≤ 2·X^{σ₀}·Cv·T·(log(T+2))²`;
* `exists_exp_neg_mul_pow_le200`: the balance core `exp(−εL)·(1+L)^k ≤ C/L²`;
* `vertical_balance200`: the vertical piece at `σ₀ = max(σ₀(T), 1−c0)` is
  `≤ K·X/(log X)²` at `T = (log X)⁴`;
* `horizontal_integral_bound200`: the horizontal edges, from the named
  input, are `≤ K·X/(log X)²`;
* `psiRate_of_named200` (tier B): `psiRate173` from the three named inputs
  (plus `0 < c0`).

Erdős 479 remains open. No `sorry`/`admit`/`native_decide`/axioms are used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology ArithmeticFunction

noncomputable section

/-! ## 1. The compact-strip input -/

/-- **Named input (Phase 200): nonvanishing on the compact strip.**
`ζ s ≠ 0` for `|Im s| ≤ 2` and `Re s ≥ 1 − c0`, away from the pole `s = 1`.

This contains the (unformalized) first-zero fact `|Im ρ₁| ≈ 14.13`: every zero
with `|Im| ≤ 2` would have to lie left of `Re = 1 − c0`. It would follow from
rigorous numerics. For `Re s ≥ 1` it is free in Mathlib
(`riemannZeta_ne_zero_of_one_le_re`), so the content is `Re s < 1`. -/
def SmallStripZeroFree200 (c0 : ℝ) : Prop :=
  ∀ s : ℂ, |s.im| ≤ 2 → 1 - c0 ≤ s.re → s ≠ 1 → riemannZeta s ≠ 0

/-- **Named input (Phase 200): pointwise log-derivative bound on the horizontal
edges.** For `3 ≤ T`, `1/2 ≤ σ ≤ 2` and `|t| = T`,
`‖ζ'/ζ(σ + it)‖ ≤ Ch·(log(T+2))²`.

This is exactly Phase 199's assembly gap 2. The local zero count needed for a
pointwise bound is not available (Phase 199's audit), so it is named. -/
def HorizontalEdgeBound200 (Ch : ℝ) : Prop :=
  0 ≤ Ch ∧ ∀ σ T : ℝ, 3 ≤ T → 1 / 2 ≤ σ → σ ≤ 2 → ∀ t : ℝ, |t| = T →
    ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ Ch * (Real.log (T + 2)) ^ 2

/-! ## 2. The zero-free rectangle: splitting `|Im| ≥ 2` and `|Im| ≤ 2` -/

/-- **Zero-freeness of the Perron rectangle (Phase 200, tier C).** Let
`c > 0`, `c0 > 0`, `T > −1`, `c ≤ log²(T+2)`, `c' ≤ 2`, and let the Phase 197
zero-free region (for `|Im| ≥ 2`) and `SmallStripZeroFree200 c0` hold. Then
`ζ s ≠ 0` on `[max(σ₀(T), 1−c0), c'] × [−T,T]`, `s ≠ 1`.

Split: for `|Im s| ≥ 2` use the zero-free region (`s.re ≥ max(…) ≥ σ₀(T)`);
for `|Im s| ≤ 2` use the compact input (`s.re ≥ max(…) ≥ 1−c0`). -/
theorem zf_rect200 {c T c0 c' : ℝ} (hc : 0 < c) (_hT : -1 < T)
    (hcT : c ≤ (Real.log (T + 2)) ^ 2) (_hc0 : 0 < c0) (_hc' : c' ≤ 2)
    (hZFR : ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re → riemannZeta s ≠ 0)
    (hSmall : SmallStripZeroFree200 c0)
    {s : ℂ} (h1 : max (sigma199 c T) (1 - c0) ≤ s.re) (_h2 : s.re ≤ c')
    (h3 : |s.im| ≤ T) (h4 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  by_cases h : |s.im| ≤ 2
  · exact hSmall s h (le_trans (le_max_right _ _) h1) h4
  · push Not at h
    apply hZFR s h.le
    have hσ : sigma199 c T ≤ s.re := le_trans (le_max_left _ _) h1
    have him0 : (0 : ℝ) ≤ |s.im| := abs_nonneg _
    have hLpos : (0 : ℝ) < Real.log (|s.im| + 2) := Real.log_pos (by linarith)
    have hLTpos : (0 : ℝ) < Real.log (T + 2) := Real.log_pos (by linarith)
    have hsq : (Real.log (|s.im| + 2)) ^ 2 ≤ (Real.log (T + 2)) ^ 2 := by
      have hle : Real.log (|s.im| + 2) ≤ Real.log (T + 2) :=
        Real.log_le_log (by linarith) (by linarith)
      nlinarith
    have hdiv : c / (Real.log (T + 2)) ^ 2 ≤ c / (Real.log (|s.im| + 2)) ^ 2 :=
      div_le_div_of_nonneg_left hc.le (pow_pos hLpos 2) hsq
    have hmid : c / (2 * (Real.log (T + 2)) ^ 2) ≤ c / (Real.log (|s.im| + 2)) ^ 2 := by
      have h2' : c / (2 * (Real.log (T + 2)) ^ 2) ≤ c / (Real.log (T + 2)) ^ 2 := by
        apply div_le_div_of_nonneg_left hc.le (pow_pos hLTpos 2)
        linarith [sq_nonneg (Real.log (T + 2))]
      linarith
    have hσeq : sigma199 c T = 1 - c / (2 * (Real.log (T + 2)) ^ 2) := by
      rw [sigma199, delta199]
    linarith

/-! ## 3. The vertical piece at a general left edge -/

/-- **Vertical piece (Phase 200).** For `1/2 ≤ σ₀ < 1`, `σ₀ ≤ 2`, `T ≥ 3`,
`X ≥ 1` and a zero-free segment `σ₀ + it`, `|t| ≤ T`, the left edge satisfies
`∫_{−T}^{T} ‖X^s/s·(−ζ'/ζ)(s)‖ dt ≤ 2·X^{σ₀}·Cv·T·(log(T+2))²`,
using `‖X^s‖ = X^{σ₀}`, `‖s‖ ≥ σ₀ ≥ 1/2` and the integral bound of the named
input (`VerticalLogDerivBound199`'s second conjunct, passed here as `hline`).

This is Phase 199's `integral_norm_perronIntegrand_le199` with the abscissa
`σ₀(T) = 1 − c/(2 log²(T+2))` replaced by an arbitrary `σ₀ ∈ [1/2, 1)`. -/
theorem integral_norm_perronIntegrand_le200 {Cv c T σ₀ : ℝ} {X : ℕ}
    (hT : 3 ≤ T) (hX : 1 ≤ X)
    (hpre : 1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀)
    (hσhalf : 1 / 2 ≤ σ₀) (hσ1 : σ₀ < 1) (hσ2 : σ₀ ≤ 2)
    (hline : ∀ (σ : ℝ), 1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ → σ ≤ 2 → 3 ≤ T →
      (∀ t : ℝ, |t| ≤ T → riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) →
      (∫ t in (-T)..T, ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ Cv * T * (Real.log (T + 2)) ^ 2)
    (hzero : ∀ t : ℝ, |t| ≤ T →
      riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) :
    (∫ t in (-T)..T,
        ‖perronIntegrand178 X ((σ₀ : ℝ) + (t : ℂ) * Complex.I)‖)
      ≤ 2 * (X : ℝ) ^ σ₀ * (Cv * T * (Real.log (T + 2)) ^ 2) := by
  set σ : ℝ := σ₀ with hσ
  have hTpos : (0 : ℝ) < T := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hσhalf' : 1 / 2 ≤ σ := by rw [hσ]; exact hσhalf
  have hσpos : (0 : ℝ) < σ := by linarith
  have hσlt1 : σ < 1 := by rw [hσ]; exact hσ1
  have hne1 : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
    intro t h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one,
      Complex.one_re] at hre
    linarith
  -- integrability of the log-derivative on the segment
  have hcontζ : ContinuousOn
      (fun t : ℝ => ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      (Set.uIcc (-T) T) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
    have htabs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    have harg : ContinuousAt (fun t : ℝ => ((σ : ℂ) + (t : ℂ) * Complex.I)) t := by
      fun_prop
    have hcomp : ContinuousAt
        (fun t : ℝ => deriv riemannZeta (line199 σ t) / riemannZeta (line199 σ t)) t :=
      (continuousAt_logDeriv_zeta178 (by simpa [line199] using hne1 t)
        (by simpa [line199] using hzero t htabs)).comp' (continuousAt_line199 σ t)
    have h2 : ContinuousAt
        (fun t : ℝ => deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)
          / riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) t := by
      simpa [line199] using hcomp
    simpa [logDeriv_apply] using h2.norm.continuousWithinAt
  have hIntζ : IntervalIntegrable
      (fun t : ℝ => ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume (-T) T :=
    hcontζ.intervalIntegrable
  -- integrability of the Perron integrand
  have hIntP : IntervalIntegrable
      (fun t : ℝ => ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume (-T) T := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
    have htabs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    have hs0 : ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, mul_one,
        Complex.zero_re] at hre
      linarith
    have hs0' : line199 σ t ≠ 0 := by simpa [line199] using hs0
    have hζ : riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := hzero t htabs
    have hζ' : riemannZeta (line199 σ t) ≠ 0 := by simpa [line199] using hζ
    have hne1' : line199 σ t ≠ 1 := by simpa [line199] using hne1 t
    have hpow : ContinuousAt (fun t : ℝ => ((X : ℂ)) ^ (line199 σ t)) t :=
      (continuousAt_const_cpow' (a := (X : ℂ)) hs0').comp' (continuousAt_line199 σ t)
    have hinv : ContinuousAt (fun t : ℝ => (line199 σ t)⁻¹) t :=
      (continuousAt_line199 σ t).inv₀ hs0'
    have hlog : ContinuousAt
        (fun t : ℝ => -(deriv riemannZeta (line199 σ t) / riemannZeta (line199 σ t))) t :=
      ((continuousAt_logDeriv_zeta178 hne1' hζ').neg).comp' (continuousAt_line199 σ t)
    have hmain : ContinuousAt
        (fun t : ℝ => ((X : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)
          * (((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹
          * -(deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)
            / riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))) t := by
      simpa [line199, Pi.mul_def] using (hpow.mul hinv).mul hlog
    simpa [perronIntegrand178, div_eq_mul_inv] using hmain.norm.continuousWithinAt
  -- pointwise comparison
  have hpt : ∀ t ∈ Set.Icc (-T) T,
      ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ 2 * (X : ℝ) ^ σ *
          ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    intro t _
    set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs
    have hre : s.re = σ := by simp [hs]
    have hs0 : s ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      rw [hre] at h'
      simp at h'
      linarith
    have hs1 : s ≠ 1 := by
      intro h
      have h' := congrArg Complex.re h
      rw [hre] at h'
      simp at h'
      linarith
    have hpow : ‖(X : ℂ) ^ s‖ = (X : ℝ) ^ σ := by
      rw [show (X : ℂ) = ((X : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hXpos, hre]
    have hnorm_s : σ ≤ ‖s‖ := by
      have h := Complex.abs_re_le_norm s
      rw [hre, abs_of_pos hσpos] at h
      exact h
    have hinv : ‖s‖⁻¹ ≤ 2 := by
      calc (‖s‖)⁻¹ ≤ σ⁻¹ := inv_anti₀ hσpos hnorm_s
        _ ≤ 2 := by
            rw [show σ⁻¹ = 1 / σ by ring, div_le_iff₀ hσpos]
            linarith
    have hζeq : ‖deriv riemannZeta s / riemannZeta s‖ = ‖logDeriv riemannZeta s‖ := rfl
    rw [perronIntegrand178, div_eq_mul_inv, norm_mul, norm_mul, norm_inv, norm_neg, hpow]
    have h1 : ‖s‖⁻¹ * ‖deriv riemannZeta s / riemannZeta s‖ ≤ 2 * ‖logDeriv riemannZeta s‖ := by
      rw [hζeq]
      exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    calc (X : ℝ) ^ σ * ‖s‖⁻¹ * ‖deriv riemannZeta s / riemannZeta s‖
        = (X : ℝ) ^ σ * (‖s‖⁻¹ * ‖deriv riemannZeta s / riemannZeta s‖) := by ring
      _ ≤ (X : ℝ) ^ σ * (2 * ‖logDeriv riemannZeta s‖) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hXpos.le _)
      _ = 2 * (X : ℝ) ^ σ * ‖logDeriv riemannZeta s‖ := by ring
  have hmono := intervalIntegral.integral_mono_on (by linarith : (-T) ≤ T) hIntP
    (hIntζ.const_mul (2 * (X : ℝ) ^ σ)) hpt
  calc (∫ t in (-T)..T, ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ ∫ t in (-T)..T,
          2 * (X : ℝ) ^ σ *
            ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := hmono
    _ = 2 * (X : ℝ) ^ σ *
          (∫ t in (-T)..T,
            ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ 2 * (X : ℝ) ^ σ * (Cv * T * (Real.log (T + 2)) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hline σ (by rw [hσ]; exact hpre) (by rw [hσ]; exact hσ2) hT hzero

/-! ## 4. Balance cores -/

/-- **Balance core (exponential form).** For `ε > 0` and `k ≥ 0` there is `C > 0`
with `exp(−εL)·(1+L)^k ≤ C/L²` for all `L ≥ 2`.

Proof: `L^{k+2}·exp(−εL) → 0` (`Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero`
composed with `L ↦ εL`), so eventually `exp(−εL) ≤ L^{−(k+2)}`; then
`(1+L)^k ≤ (2L)^k` gives `2^k/L²`. -/
theorem exists_exp_neg_mul_pow_le200 {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 2 ≤ L →
      Real.exp (-(ε * L)) * (1 + L) ^ k ≤ C / L ^ 2 := by
  have hεpos : 0 < ε ^ (k + 2) := pow_pos hε _
  have htend : Tendsto (fun L : ℝ => (ε * L) ^ (k + 2) * Real.exp (-(ε * L)))
      atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 2)).comp
      ((tendsto_const_mul_atTop_of_pos hε).mpr tendsto_id)
  have hev : ∀ᶠ L : ℝ in atTop, (ε * L) ^ (k + 2) * Real.exp (-(ε * L)) ≤ ε ^ (k + 2) :=
    htend.eventually
        (IsOpen.mem_nhds isOpen_Iio (show (0 : ℝ) < ε ^ (k + 2) from hεpos)) |>.mono
      (fun x hx => hx.le)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hev
  refine ⟨max (2 ^ k) ((1 + max L₀ 2) ^ k * (max L₀ 2) ^ 2), ?_, fun L hL => ?_⟩
  · have h1 : (0 : ℝ) < 2 ^ k := pow_pos (by norm_num) k
    have h4 : (0 : ℝ) < max L₀ 2 := lt_of_lt_of_le (by norm_num) (le_max_right L₀ 2)
    have h2 : (0 : ℝ) < (1 + max L₀ 2) ^ k * (max L₀ 2) ^ 2 :=
      mul_pos (pow_pos (by linarith) k) (pow_pos h4 2)
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  · have hLpos : (0 : ℝ) < L := by linarith
    by_cases hcase : L₀ ≤ L
    · -- the exponential is dominated by `L^{−(k+2)}`
      have hbound := hL₀ L hcase
      have h1 : L ^ (k + 2) * Real.exp (-(ε * L)) ≤ 1 := by
        have h2 : ε ^ (k + 2) * (L ^ (k + 2) * Real.exp (-(ε * L))) ≤ ε ^ (k + 2) * 1 := by
          calc ε ^ (k + 2) * (L ^ (k + 2) * Real.exp (-(ε * L)))
              = (ε * L) ^ (k + 2) * Real.exp (-(ε * L)) := by rw [mul_pow]; ring
            _ ≤ ε ^ (k + 2) := hbound
            _ = ε ^ (k + 2) * 1 := (mul_one _).symm
        exact (mul_le_mul_iff_of_pos_left hεpos).mp h2
      have hexp : Real.exp (-(ε * L)) ≤ 1 / L ^ (k + 2) := by
        rw [le_div_iff₀ (pow_pos hLpos _)]
        simpa [mul_comm] using h1
      have hstep : Real.exp (-(ε * L)) * (1 + L) ^ k ≤ 2 ^ k / L ^ 2 := by
        have h1' : (1 + L) ^ k ≤ (2 * L) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith) k
        calc Real.exp (-(ε * L)) * (1 + L) ^ k
            ≤ (1 / L ^ (k + 2)) * (2 * L) ^ k :=
              mul_le_mul hexp h1' (by positivity) (by positivity)
          _ = 2 ^ k / L ^ 2 := by
              rw [mul_pow]
              field_simp
              ring
      calc Real.exp (-(ε * L)) * (1 + L) ^ k ≤ 2 ^ k / L ^ 2 := hstep
        _ ≤ max (2 ^ k) ((1 + max L₀ 2) ^ k * (max L₀ 2) ^ 2) / L ^ 2 :=
            div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hLL₀ : L ≤ max L₀ 2 :=
        (le_of_lt (lt_of_not_ge hcase)).trans (le_max_left _ _)
      have hexp1 : Real.exp (-(ε * L)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hnn : 0 ≤ ε * L := by positivity
        linarith
      have hpow : (1 + L) ^ k ≤ (1 + max L₀ 2) ^ k := by
        have h1 : (0 : ℝ) ≤ 1 + L := by linarith
        have h2le : 1 + L ≤ 1 + max L₀ 2 := by linarith
        exact pow_le_pow_left₀ h1 h2le k
      have hstep : Real.exp (-(ε * L)) * (1 + L) ^ k
          ≤ (1 + max L₀ 2) ^ k := by
        calc Real.exp (-(ε * L)) * (1 + L) ^ k
            ≤ 1 * (1 + max L₀ 2) ^ k :=
              mul_le_mul hexp1 hpow (by positivity) (by norm_num)
          _ = (1 + max L₀ 2) ^ k := one_mul _
      refine hstep.trans ?_
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 2)]
      have hmax2 : (2 : ℝ) ≤ max L₀ 2 := le_max_right L₀ 2
      have hpow2 : (1 + max L₀ 2) ^ k ≤
          (1 + max L₀ 2) ^ k * (max L₀ 2) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (max L₀ 2) ^ 2 := by nlinarith
        nlinarith [pow_pos (by linarith : (0 : ℝ) < 1 + max L₀ 2) k]
      have hL2 : L ^ 2 ≤ (max L₀ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hLL₀ 2
      calc (1 + max L₀ 2) ^ k * L ^ 2
          ≤ (1 + max L₀ 2) ^ k * (max L₀ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hL2 (by positivity)
        _ ≤ max (2 ^ k) ((1 + max L₀ 2) ^ k * (max L₀ 2) ^ 2) := le_max_right _ _

/-- **The height balance.** At `T = height199 X = L^4` (`L = log X ≥ 2`),
`T·(log(T+2))² ≤ 64·(1+L)^6`.

Proof: `L^4 + 2 ≤ (L+2)^4`, so `log(T+2) ≤ 4 log(L+2) ≤ 8L`, and
`L^4·(8L)² = 64 L^6 ≤ 64(1+L)^6`. -/
theorem height199_mul_log_sq_le200 {X : ℕ} {L : ℝ} (hL : L = Real.log (X : ℝ))
    (hL2 : 2 ≤ L) :
    height199 X * (Real.log (height199 X + 2)) ^ 2 ≤ 64 * (1 + L) ^ 6 := by
  have hLpos : (0 : ℝ) < L := by linarith
  have hT : height199 X = L ^ 4 := by rw [height199, hL]
  have hA : L ^ 4 + 2 ≤ (L + 2) ^ 4 := by nlinarith [hLpos, sq_nonneg L, pow_pos hLpos 3]
  have hlog1 : Real.log (height199 X + 2) ≤ 4 * Real.log (L + 2) := by
    rw [hT]
    calc Real.log (L ^ 4 + 2) ≤ Real.log ((L + 2) ^ 4) :=
          Real.log_le_log (by positivity) hA
      _ = 4 * Real.log (L + 2) := by rw [Real.log_pow]; push_cast; ring
  have hlog2 : Real.log (L + 2) ≤ 2 * L := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L + 2 by linarith)
    linarith
  have hlog0 : (0 : ℝ) ≤ Real.log (height199 X + 2) := by
    apply Real.log_nonneg
    rw [hT]
    nlinarith [pow_pos hLpos 4]
  have hsq : (Real.log (height199 X + 2)) ^ 2 ≤ 64 * L ^ 2 := by
    have h : Real.log (height199 X + 2) ≤ 8 * L := by linarith
    nlinarith
  calc height199 X * (Real.log (height199 X + 2)) ^ 2
      = L ^ 4 * (Real.log (height199 X + 2)) ^ 2 := by rw [hT]
    _ ≤ L ^ 4 * (64 * L ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 64 * L ^ 6 := by ring
    _ ≤ 64 * (1 + L) ^ 6 := by
        have : L ^ 6 ≤ (1 + L) ^ 6 := pow_le_pow_left₀ hLpos.le (by linarith) 6
        nlinarith

/-- **Vertical balance (Phase 200).** With `T = height199 X` and
`σ₀ = max(σ₀(T), 1−c0)`, the vertical piece is `≤ K·X/(log X)²`:
`X^{σ₀} ≤ X^{σ₀(T)} + X^{1−c0}`, the first term is Phase 199's
`left_edge_balance199`, and the second is `X·exp(−c0·log X)`, handled by
`exists_exp_neg_mul_pow_le200` (with `T log²(T+2) ≤ 64(1+L)^6`). -/
theorem vertical_balance200 {Cv c c0 : ℝ} (hc : 0 < c) (hCv : 0 ≤ Cv) (hc0 : 0 < c0) :
    ∃ K : ℝ, 0 < K ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      2 * (X : ℝ) ^ max (sigma199 c (height199 X)) (1 - c0)
          * (Cv * height199 X * (Real.log (height199 X + 2)) ^ 2)
        ≤ K * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨K1, hK1, X1, hX1⟩ := left_edge_balance199 hc hCv
  obtain ⟨C2, hC20, hC2⟩ := exists_exp_neg_mul_pow_le200 hc0 6
  obtain ⟨X2, hX2⟩ := exists_nat_ge (Real.exp 3)
  refine ⟨K1 + 128 * Cv * C2, by positivity, max (max X1 X2) 1, fun X hX => ?_⟩
  have hXX1 : X1 ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXX2 : X2 ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX1' : 1 ≤ X := le_trans (le_max_right _ _) hX
  set L : ℝ := Real.log (X : ℝ) with hLdef
  have hXposR : (0 : ℝ) < (X : ℝ) := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1'
    linarith
  have hXexp : Real.exp 3 ≤ (X : ℝ) := le_trans hX2 (by exact_mod_cast hXX2)
  have hL3 : 3 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos 3) hXexp
    rw [Real.log_exp] at h
    rw [hLdef]
    exact h
  have hL2 : 2 ≤ L := by linarith
  have hLpos : (0 : ℝ) < L := by linarith
  have hT : height199 X = L ^ 4 := by rw [height199, hLdef]
  have hTnonneg : (0 : ℝ) ≤ height199 X := by rw [hT]; positivity
  have hlogTpos : (0 : ℝ) < Real.log (height199 X + 2) := by
    apply Real.log_pos
    rw [hT]
    nlinarith [pow_pos hLpos 4]
  have hTlog := height199_mul_log_sq_le200 (X := X) hLdef.symm hL2
  -- `X^{max} ≤ X^{σ₀(T)} + X^{1−c0}`
  have hXpowmax : (X : ℝ) ^ max (sigma199 c (height199 X)) (1 - c0)
      ≤ (X : ℝ) ^ sigma199 c (height199 X) + (X : ℝ) ^ (1 - c0) := by
    rcases le_total (sigma199 c (height199 X)) (1 - c0) with hle | hle
    · rw [max_eq_right hle]
      have h1 : (0 : ℝ) ≤ (X : ℝ) ^ sigma199 c (height199 X) :=
        Real.rpow_nonneg (Nat.cast_nonneg X) _
      linarith
    · rw [max_eq_left hle]
      have h1 : (0 : ℝ) ≤ (X : ℝ) ^ (1 - c0) :=
        Real.rpow_nonneg (Nat.cast_nonneg X) _
      linarith
  -- the second piece: `X^{1−c0} = X·exp(−c0 L)`
  have hXpow : (X : ℝ) ^ (1 - c0) = (X : ℝ) * Real.exp (-(c0 * L)) := by
    have harg : Real.log (X : ℝ) * (1 - c0) = Real.log (X : ℝ) + -(c0 * L) := by
      rw [hLdef]
      ring
    rw [Real.rpow_def_of_pos hXposR, harg, Real.exp_add, Real.exp_log hXposR]
  have hB : 2 * (X : ℝ) ^ (1 - c0) * (Cv * height199 X * (Real.log (height199 X + 2)) ^ 2)
      ≤ 128 * Cv * C2 * (X : ℝ) / L ^ 2 := by
    have hCvX : (0 : ℝ) ≤ Cv * (X : ℝ) := mul_nonneg hCv hXposR.le
    have hexpnn : (0 : ℝ) ≤ Real.exp (-(c0 * L)) := (Real.exp_pos _).le
    calc 2 * (X : ℝ) ^ (1 - c0)
          * (Cv * height199 X * (Real.log (height199 X + 2)) ^ 2)
        = 2 * Cv * (X : ℝ) * (Real.exp (-(c0 * L))
            * (height199 X * (Real.log (height199 X + 2)) ^ 2)) := by
          rw [hXpow]; ring
      _ ≤ 2 * Cv * (X : ℝ) * (Real.exp (-(c0 * L)) * (64 * (1 + L) ^ 6)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hTlog hexpnn
      _ = 128 * Cv * (X : ℝ) * (Real.exp (-(c0 * L)) * (1 + L) ^ 6) := by ring
      _ ≤ 128 * Cv * (X : ℝ) * (C2 / L ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hC2 L hL2
      _ = 128 * Cv * C2 * (X : ℝ) / L ^ 2 := by ring
  have h1 := hX1 X hXX1
  calc 2 * (X : ℝ) ^ max (sigma199 c (height199 X)) (1 - c0)
        * (Cv * height199 X * (Real.log (height199 X + 2)) ^ 2)
      ≤ 2 * ((X : ℝ) ^ sigma199 c (height199 X) + (X : ℝ) ^ (1 - c0))
          * (Cv * height199 X * (Real.log (height199 X + 2)) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [hXpowmax]
    _ = 2 * (X : ℝ) ^ sigma199 c (height199 X)
          * (Cv * height199 X * (Real.log (height199 X + 2)) ^ 2)
        + 2 * (X : ℝ) ^ (1 - c0)
          * (Cv * height199 X * (Real.log (height199 X + 2)) ^ 2) := by ring
    _ ≤ K1 * (X : ℝ) / L ^ 2 + 128 * Cv * C2 * (X : ℝ) / L ^ 2 := by
        linarith [h1, hB]
    _ = (K1 + 128 * Cv * C2) * (X : ℝ) / L ^ 2 := by ring

/-! ## 5. Horizontal edges and the log balance -/

/-- **Horizontal edge integral bound (Phase 200).** On the horizontal edge
`Im s = t` with `|t| = T`, `1/2 ≤ σ₀ ≤ c' ≤ 2`, `T ≥ 3`, the named pointwise
bound gives
`∫_{σ₀}^{c'} ‖X^s/s·(−ζ'/ζ)(s)‖ dσ ≤ (c'−σ₀)·X^{c'}·Ch·(log(T+2))²/T`,
using `‖X^s‖ = X^σ ≤ X^{c'}` and `‖1/s‖ ≤ 1/T`. -/
theorem horizontal_integral_bound200 {Ch : ℝ} (hH : HorizontalEdgeBound200 Ch)
    {X : ℕ} {T t σ₀ c' : ℝ} (hX : 1 ≤ X) (hT : 3 ≤ T) (ht : |t| = T)
    (hc'T : c' ≤ 2) (hσ₀ : 1 / 2 ≤ σ₀) (hσc : σ₀ ≤ c')
    (hζ : ∀ σ ∈ Set.uIcc σ₀ c', riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) :
    (∫ σ in σ₀..c', ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ (c' - σ₀) * (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / T := by
  have hTpos : (0 : ℝ) < T := by linarith
  have hXposR : (0 : ℝ) < (X : ℝ) := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have htne : t ≠ 0 := by
    intro h
    rw [h, abs_zero] at ht
    linarith
  have hsne0 : ∀ σ : ℝ, ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro σ h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
      Complex.ofReal_re, Complex.I_re, mul_one, mul_zero, add_zero, Complex.zero_im] at him
    exact htne (by simpa using him)
  have hsne1 : ∀ σ : ℝ, ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
    intro σ h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
      Complex.ofReal_re, Complex.I_re, mul_one, mul_zero, add_zero, Complex.one_im] at him
    exact htne (by simpa using him)
  -- pointwise bound
  have hpt : ∀ σ ∈ Set.Icc σ₀ c',
      ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / T := by
    intro σ hσ
    have hσ1 : 1 / 2 ≤ σ := le_trans hσ₀ hσ.1
    have hσ2 : σ ≤ 2 := le_trans hσ.2 hc'T
    have hζσ : riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
      hζ σ (by rw [Set.uIcc_of_le hσc]; exact hσ)
    have hlog := hH.2 σ T hT hσ1 hσ2 t ht
    set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs
    have hre : s.re = σ := by simp [hs]
    have him : s.im = t := by simp [hs]
    have hpow : ‖(X : ℂ) ^ s‖ = (X : ℝ) ^ σ := by
      rw [show (X : ℂ) = ((X : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hXposR, hre]
    have hpowle : (X : ℝ) ^ σ ≤ (X : ℝ) ^ c' :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hσ.2
    have hnorm : T ≤ ‖s‖ := by
      calc T = |t| := ht.symm
        _ = |s.im| := by rw [him]
        _ ≤ ‖s‖ := Complex.abs_im_le_norm s
    have hinv : ‖s⁻¹‖ ≤ 1 / T := by
      rw [norm_inv]
      calc ‖s‖⁻¹ ≤ T⁻¹ := inv_anti₀ hTpos hnorm
        _ = 1 / T := by ring
    have hζeq : ‖logDeriv riemannZeta s‖ = ‖deriv riemannZeta s / riemannZeta s‖ := rfl
    rw [perronIntegrand178, div_eq_mul_inv, norm_mul, norm_mul, norm_neg, hpow]
    calc (X : ℝ) ^ σ * ‖s⁻¹‖ * ‖deriv riemannZeta s / riemannZeta s‖
        = (X : ℝ) ^ σ * (‖s⁻¹‖ * ‖logDeriv riemannZeta s‖) := by rw [hζeq]; ring
      _ ≤ (X : ℝ) ^ c' * ((1 / T) * (Ch * (Real.log (T + 2)) ^ 2)) := by
          have h1 : ‖s⁻¹‖ * ‖logDeriv riemannZeta s‖
              ≤ (1 / T) * (Ch * (Real.log (T + 2)) ^ 2) :=
            mul_le_mul hinv (by simpa [him, ht] using hlog) (norm_nonneg _)
              (by positivity)
          exact mul_le_mul hpowle h1 (by positivity) (by positivity)
      _ = (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / T := by ring
  -- integrability of the edge integrand
  have hint : IntervalIntegrable
      (fun σ : ℝ => ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume σ₀ c' := by
    apply ContinuousOn.intervalIntegrable
    intro σ hσ
    rw [Set.uIcc_of_le hσc] at hσ
    have hcomp := (continuousAt_perronIntegrand178 (X := X) (hsne0 σ) (hsne1 σ)
      (hζ σ (by rw [Set.uIcc_of_le hσc]; exact hσ))).comp
      (f := fun u : ℝ => ((u : ℂ) + (t : ℂ) * Complex.I)) (x := σ)
      (by fun_prop)
    simpa using hcomp.norm.continuousWithinAt
  have hconst : IntervalIntegrable
      (fun _ : ℝ => (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / T)
      MeasureTheory.volume σ₀ c' := intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hσc hint hconst hpt
  have hfin := hmono
  rw [intervalIntegral.integral_const, smul_eq_mul] at hfin
  calc (∫ σ in σ₀..c', ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ (c' - σ₀) * ((X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / T) := hfin
    _ = (c' - σ₀) * (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / T := by ring

/-- **Log balance (Phase 200).** For `Ch ≥ 0` there is `X₀` such that
`150·Ch·(log log X)² ≤ (log X)²` for `X ≥ X₀`, since
`(log L)²/L → 0`. -/
theorem exists_log_sq_le200 {Ch : ℝ} (hCh : 0 ≤ Ch) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      150 * Ch * (Real.log (Real.log (X : ℝ))) ^ 2 ≤ (Real.log (X : ℝ)) ^ 2 := by
  have hlim : Tendsto (fun s : ℝ => (Real.log s) ^ 2 / s) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
  have hδ : (0 : ℝ) < 1 / (150 * Ch + 1) := by positivity
  have hev : ∀ᶠ s : ℝ in atTop, (Real.log s) ^ 2 / s ≤ 1 / (150 * Ch + 1) :=
    hlim.eventually (IsOpen.mem_nhds isOpen_Iio hδ) |>.mono (fun x hx => hx.le)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop (1 : ℝ)))
  obtain ⟨X₀, hX₀⟩ := exists_nat_ge (Real.exp L₀)
  refine ⟨X₀, fun X hX => ?_⟩
  set L : ℝ := Real.log (X : ℝ) with hLdef
  have hL0 : L₀ ≤ L := by
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp _).symm
      _ ≤ Real.log (X : ℝ) :=
          Real.log_le_log (Real.exp_pos _) (le_trans hX₀ (by exact_mod_cast hX))
      _ = L := hLdef.symm
  obtain ⟨h1, h2⟩ := hL₀ L hL0
  have hLpos : 0 < L := by linarith
  have h3 : (Real.log L) ^ 2 ≤ (1 / (150 * Ch + 1)) * L := by
    calc (Real.log L) ^ 2 = ((Real.log L) ^ 2 / L) * L := by field_simp
      _ ≤ (1 / (150 * Ch + 1)) * L := mul_le_mul_of_nonneg_right h1 hLpos.le
  have h4 : 150 * Ch * (Real.log L) ^ 2 ≤ 150 * Ch * ((1 / (150 * Ch + 1)) * L) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : 150 * Ch * (1 / (150 * Ch + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  calc 150 * Ch * (Real.log L) ^ 2 ≤ 150 * Ch * ((1 / (150 * Ch + 1)) * L) := h4
    _ = (150 * Ch * (1 / (150 * Ch + 1))) * L := by ring
    _ ≤ 1 * L := mul_le_mul_of_nonneg_right h5 hLpos.le
    _ = L := one_mul _
    _ ≤ L ^ 2 := by nlinarith

/-! ## 6. The main theorem: `psiRate173` from the three named inputs -/

/-- **The jump term is absorbed:** `Λ(X)/2 ≤ X/(log X)²` eventually. -/
theorem exists_vonMangoldt_half_le200 :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ArithmeticFunction.vonMangoldt X / 2 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have h := Real.isLittleO_pow_log_id_atTop (n := 3)
  rw [Asymptotics.isLittleO_iff] at h
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (h (c := 2) (by norm_num))
  obtain ⟨m', hm'⟩ := exists_nat_ge m
  refine ⟨max m' 3, fun X hX => ?_⟩
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hXm : m' ≤ X := le_trans (le_max_left _ _) hX
  have hXR : m ≤ (X : ℝ) := by
    have h1 : (m' : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXm
    have h2 : (m : ℝ) ≤ (m' : ℝ) := hm'
    linarith
  have hstep := hm (X : ℝ) hXR
  simp only [id_eq] at hstep
  have hXposR : (0 : ℝ) < (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    linarith
  have hLpos : 0 < Real.log (X : ℝ) := Real.log_pos (by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    linarith)
  have h1 : Real.log (X : ℝ) ^ 3 ≤ ‖Real.log (X : ℝ) ^ 3‖ := le_abs_self _
  have h2 : ‖(X : ℝ)‖ = (X : ℝ) := Real.norm_of_nonneg hXposR.le
  rw [h2] at hstep
  have hcube : Real.log (X : ℝ) ^ 3 ≤ 2 * (X : ℝ) := by linarith
  have hΛ : ArithmeticFunction.vonMangoldt X ≤ Real.log (X : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  have hsq : 0 < Real.log (X : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hsq]
  nlinarith

/-- **ψ-rate from the three named inputs (Phase 200, tier B).** Assume

* `hV : VerticalLogDerivBound199 Cv` (Phase 197 zero-free region of width
  `c/(log)²` plus the vertical integral bound on the shifted line);
* `hSmall : SmallStripZeroFree200 c0` with `0 < c0` (compact-strip
  nonvanishing, containing the first-zero fact `|Im ρ₁| ≈ 14`);
* `hH : HorizontalEdgeBound200 Ch` (pointwise `ζ'/ζ` bound on the two
  horizontal edges, Phase 199's assembly gap 2).

Then Phase 173's target `psiRate173` holds:
`|ψ(X) − X| ≤ C·X/(log X)²` eventually.

The contour is `[σ₀, 1+1/log X] × [−T,T]` with `T = (log X)⁴` and
`σ₀ = max(σ₀(T), 1−c0)`, `σ₀(T) = 1 − c/(2 log²(T+2))`. `perron_corrected179`
gives the corrected Perron formula for `ψ`, `norm_perron_edge179` the
rectangle identity, and the three pieces are bounded by `hV`
(`integral_norm_perronIntegrand_le200` + `vertical_balance200`), `hH`
(`horizontal_integral_bound200`) and `perron_term_balance199`; the jump term
`Λ(X)/2` is absorbed by `exists_vonMangoldt_half_le200`. -/
theorem psiRate_of_named200 {Cv c0 Ch : ℝ} (hc0 : 0 < c0)
    (hV : VerticalLogDerivBound199 Cv) (hSmall : SmallStripZeroFree200 c0)
    (hH : HorizontalEdgeBound200 Ch) :
    psiRate173 := by
  obtain ⟨c, hc, hZFR, hline⟩ := hV
  obtain ⟨hCh0, hCh⟩ := hH
  -- `Cv ≥ 0` from the named integral bound at `σ = 2`, `T = 3`
  have hCv0 : 0 ≤ Cv := by
    have hint := hline 2 3 (by
        have h2 : (0 : ℝ) ≤ c / (2 * (Real.log 5) ^ 2) := by positivity
        have h5 : Real.log ((3 : ℝ) + 2) = Real.log 5 := by norm_num
        rw [h5]
        linarith) (by norm_num) (by norm_num)
      (fun t _ => riemannZeta_ne_zero_of_one_le_re (by simp))
    have h5 : Real.log ((3 : ℝ) + 2) ^ 2 = (Real.log 5) ^ 2 := by norm_num
    rw [h5] at hint
    have hnn : 0 ≤ ∫ t in (-3)..3, ‖logDeriv riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
      intervalIntegral.integral_nonneg (by norm_num) (fun t _ => norm_nonneg _)
    have hpos : 0 < 3 * (Real.log 5) ^ 2 := by positivity
    nlinarith [hint, hnn, hpos]
  obtain ⟨Kv, hKvpos, Xv, hXv⟩ := vertical_balance200 hc hCv0 hc0
  obtain ⟨Xl, hXl⟩ := exists_log_sq_le200 (Ch := Ch) hCh0
  obtain ⟨X3, hX3ge⟩ := exists_nat_ge (max 3 (Real.exp 3))
  obtain ⟨Xc, hXc⟩ := exists_nat_ge (Real.exp (Real.exp (Real.sqrt c)))
  obtain ⟨X2, hX2⟩ := exists_vonMangoldt_half_le200
  refine ⟨801 + (2 * Real.pi)⁻¹ * (Kv + 2), ?_,
    max (max Xv Xl) (max X3 (max Xc X2)), fun X hX => ?_⟩
  · have h1 : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
    nlinarith
  have hXv' : Xv ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXl' : Xl ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX3' : X3 ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXc' : Xc ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  have hX2' : X2 ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  have hX3R : (3 : ℝ) ≤ (X : ℝ) := by
    have h1 : (3 : ℝ) ≤ (X3 : ℝ) := le_trans (le_max_left _ _) hX3ge
    have h2 : (X3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3'
    linarith
  have hX3 : 3 ≤ X := by exact_mod_cast hX3R
  have hX1 : 1 ≤ X := by omega
  set L : ℝ := Real.log (X : ℝ) with hLdef
  have hXposR : (0 : ℝ) < (X : ℝ) := by linarith
  have hL3 : 3 ≤ L := by
    have h1 : Real.exp 3 ≤ (X3 : ℝ) := le_trans (le_max_right _ _) hX3ge
    have h2 : Real.exp 3 ≤ (X : ℝ) := le_trans h1 (by exact_mod_cast hX3')
    have h3 := Real.log_le_log (Real.exp_pos 3) h2
    rw [Real.log_exp] at h3
    rw [hLdef]
    exact h3
  have hLpos : 0 < L := by linarith
  have hL2 : 2 ≤ L := by linarith
  set T : ℝ := height199 X with hTdef
  have hT4 : T = L ^ 4 := by rw [hTdef, height199, ← hLdef]
  have hL4ge : L ≤ L ^ 4 := by
    have h1 : (1 : ℝ) ≤ L ^ 3 := by
      have := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ L) 3
      simpa using this
    calc L = L * 1 := (mul_one L).symm
      _ ≤ L * L ^ 3 := mul_le_mul_of_nonneg_left h1 hLpos.le
      _ = L ^ 4 := by ring
  have hT3 : 3 ≤ T := by rw [hT4]; linarith
  have hTpos : 0 < T := by linarith
  have hT1 : -1 < T := by linarith
  have hcT : c ≤ (Real.log (T + 2)) ^ 2 := by
    have h1 : Real.sqrt c ≤ Real.log L := by
      have h2 : Real.exp (Real.sqrt c) ≤ L := by
        have h4 : (Xc : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXc'
        have h5 := Real.log_le_log (Real.exp_pos _) (le_trans hXc h4)
        rw [Real.log_exp, ← hLdef] at h5
        exact h5
      calc Real.sqrt c = Real.log (Real.exp (Real.sqrt c)) := (Real.log_exp _).symm
        _ ≤ Real.log L := Real.log_le_log (Real.exp_pos _) h2
    have h3 : c ≤ (Real.log L) ^ 2 := by
      have h4 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
      calc c = (Real.sqrt c) ^ 2 := (Real.sq_sqrt hc.le).symm
        _ ≤ (Real.log L) ^ 2 := by nlinarith
    have h4 : Real.log L ≤ Real.log (T + 2) := by
      apply Real.log_le_log
      · linarith
      · rw [hT4]
        linarith
    have h5 : (Real.log L) ^ 2 ≤ (Real.log (T + 2)) ^ 2 := by
      have h0 : 0 ≤ Real.log L := by linarith [Real.sqrt_nonneg c, h1]
      nlinarith
    linarith
  set σ₀ : ℝ := max (sigma199 c T) (1 - c0) with hσdef
  set c' : ℝ := 1 + 1 / L with hc'def
  have hσhalf : 1 / 2 ≤ σ₀ := by
    rw [hσdef]
    exact le_trans (sigma199_half hc hT1 hcT) (le_max_left _ _)
  have hσlt1 : σ₀ < 1 := by
    rw [hσdef]
    exact max_lt (sigma199_lt_one hc hT1) (by linarith)
  have hσpos : 0 < σ₀ := by linarith
  have hσ2 : σ₀ ≤ 2 := by linarith
  have hσpre : 1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ := by
    rw [hσdef]
    have h : sigma199 c T = 1 - c / (2 * (Real.log (T + 2)) ^ 2) := by
      rw [sigma199, delta199]
    rw [h]
    exact le_max_left _ _
  have hc'1 : 1 < c' := by
    rw [hc'def]
    have h : 0 < 1 / L := by positivity
    linarith
  have hc'2 : c' ≤ 2 := by
    rw [hc'def]
    have h : 1 / L ≤ 1 := by
      rw [div_le_one hLpos]
      linarith
    linarith
  have hσc : σ₀ ≤ c' := by linarith
  -- zero-freeness of the rectangle
  have hZF : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c' → |s.im| ≤ T → s ≠ 1 →
      riemannZeta s ≠ 0 := by
    intro s h1 h2 h3 h4
    refine zf_rect200 hc hT1 hcT hc0 hc'2 hZFR hSmall ?_ h2 h3 h4
    rw [hσdef] at h1
    exact h1
  -- the vertical segment is zero-free
  have hseg : ∀ t : ℝ, |t| ≤ T →
      riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t ht
    have hre : ((σ₀ : ℂ) + (t : ℂ) * Complex.I).re = σ₀ := by simp
    have him : ((σ₀ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    refine hZF _ (by simp) (by linarith) ?_ ?_
    · rw [him]
      exact ht
    · intro h
      have h' := congrArg Complex.re h
      rw [hre] at h'
      simp at h'
      linarith
  -- vertical piece
  have hvert := integral_norm_perronIntegrand_le200 (Cv := Cv) (c := c) (T := T)
    (σ₀ := σ₀) hT3 hX1 hσpre hσhalf hσlt1 hσ2
    (fun σ hσ h2 h3 hz => hline σ T hσ h2 h3 hz) hseg
  have hvertKv : (∫ t in (-T)..T,
      ‖perronIntegrand178 X ((σ₀ : ℝ) + (t : ℂ) * Complex.I)‖) ≤ Kv * (X : ℝ) / L ^ 2 := by
    refine hvert.trans ?_
    have h := hXv X hXv'
    rw [← hTdef, ← hσdef, ← hLdef] at h
    exact h
  -- horizontal edges
  have hlogT5 : Real.log (T + 2) ≤ 5 * Real.log L := by
    rw [hT4]
    have h1 : L ^ 4 + 2 ≤ 2 * L ^ 4 := by nlinarith [pow_pos hLpos 4]
    calc Real.log (L ^ 4 + 2) ≤ Real.log (2 * L ^ 4) := Real.log_le_log (by positivity) h1
      _ = Real.log 2 + Real.log (L ^ 4) := Real.log_mul (by norm_num) (by positivity)
      _ = Real.log 2 + 4 * Real.log L := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 5 * Real.log L := by
          have h2 : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) (by linarith)
          linarith
  have hlogT0 : 0 ≤ Real.log (T + 2) := by
    apply Real.log_nonneg
    linarith
  have hlogTsq : (Real.log (T + 2)) ^ 2 ≤ 25 * (Real.log L) ^ 2 := by nlinarith
  have hXc'e : (X : ℝ) ^ c' ≤ 3 * (X : ℝ) := by
    have hXc' : (X : ℝ) ^ c' = Real.exp 1 * (X : ℝ) := by
      rw [hc'def, Real.rpow_add hXposR, Real.rpow_one]
      have h : (X : ℝ) ^ (1 / L) = Real.exp 1 := by
        rw [Real.rpow_def_of_pos hXposR, ← hLdef]
        have e : L * (1 / L) = 1 := by field_simp
        rw [e]
      rw [h]
      ring
    rw [hXc']
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith
  have hHbound : (c' - σ₀) * (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / T ≤ X / L ^ 2 := by
    have h1 : c' - σ₀ ≤ 2 := by linarith
    have h2 : (0 : ℝ) ≤ c' - σ₀ := by linarith
    have h4 : Ch * (Real.log (T + 2)) ^ 2 ≤ Ch * (25 * (Real.log L) ^ 2) :=
      mul_le_mul_of_nonneg_left hlogTsq hCh0
    have key : (c' - σ₀) * (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2)
        ≤ 150 * Ch * (Real.log L) ^ 2 * (X : ℝ) := by
      calc (c' - σ₀) * (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2)
          ≤ 2 * (3 * (X : ℝ)) * (Ch * (25 * (Real.log L) ^ 2)) := by
            apply mul_le_mul (mul_le_mul h1 hXc'e (by positivity) (by norm_num)) h4
              (by positivity) (by positivity)
        _ = 150 * Ch * (Real.log L) ^ 2 * (X : ℝ) := by ring
    rw [hT4, div_le_iff₀ (by positivity : (0 : ℝ) < L ^ 4)]
    have hXL : 150 * Ch * (Real.log L) ^ 2 ≤ L ^ 2 := hXl X hXl'
    calc (c' - σ₀) * (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2)
        ≤ 150 * Ch * (Real.log L) ^ 2 * (X : ℝ) := key
      _ ≤ L ^ 2 * (X : ℝ) := by nlinarith [hXL, hXposR.le]
      _ = X / L ^ 2 * L ^ 4 := by field_simp
  have hhoriz : ∀ t : ℝ, |t| = T →
      (∫ σ in σ₀..c', ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ X / L ^ 2 := by
    intro t ht
    have hζt : ∀ σ ∈ Set.uIcc σ₀ c',
        riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro σ hσ
      rw [Set.uIcc_of_le hσc] at hσ
      have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      refine hZF _ (by simpa using hσ.1) (by simpa using hσ.2) ?_ ?_
      · rw [him]
        rw [ht]
      · intro h
        have h' := congrArg Complex.im h
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_im, Complex.ofReal_re, Complex.I_re, mul_one, mul_zero,
          add_zero, Complex.one_im] at h'
        have ht0 : t = 0 := by simpa using h'
        rw [ht0] at ht
        simp at ht
        linarith
    exact (horizontal_integral_bound200 ⟨hCh0, hCh⟩ hX1 hT3 ht hc'2 hσhalf hσc hζt).trans hHbound
  have htop : (∫ σ in σ₀..c',
      ‖perronIntegrand178 X ((σ : ℂ) + (T : ℂ) * Complex.I)‖) ≤ X / L ^ 2 := by
    apply hhoriz
    rw [abs_of_pos hTpos]
  have hbot : (∫ σ in σ₀..c',
      ‖perronIntegrand178 X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖) ≤ X / L ^ 2 := by
    have h := hhoriz (-T) (by rw [abs_neg, abs_of_pos hTpos])
    simpa using h
  -- the Perron formula and the rectangle identity
  have hperr := perron_corrected179 (X := X) (T := T) hX3 (by linarith : 2 ≤ T)
  have hperr' : ‖(((psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 : ℝ)) : ℂ)
      - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ t in (-T)..T,
        perronIntegrand178 X (((c' : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T) := by
    simpa [hc'def, hLdef] using hperr
  have hedge := norm_perron_edge179 (X := X) (σ₀ := σ₀) (c := c') (T := T)
    hX3 hTpos hσpos hσlt1 hc'1 hZF
  have hnormsum : ‖(((psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 : ℝ)) : ℂ)
        - (X : ℂ)‖
      ≤ 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T)
        + (2 * Real.pi)⁻¹ *
          ((∫ t in (-T)..T,
              ‖perronIntegrand178 X ((σ₀ : ℝ) + (t : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c',
              ‖perronIntegrand178 X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c',
              ‖perronIntegrand178 X ((σ : ℂ) + (T : ℂ) * Complex.I)‖)) := by
    have hsplit : (((psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 : ℝ)) : ℂ)
          - (X : ℂ)
        = ((((psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 : ℝ)) : ℂ)
            - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
              (∫ t in (-T)..T, perronIntegrand178 X ((c' : ℂ) + (t : ℂ) * Complex.I)))
          + ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
              (∫ t in (-T)..T, perronIntegrand178 X ((c' : ℂ) + (t : ℂ) * Complex.I))
            - (X : ℂ)) := by
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add hperr' ?_)
    exact hedge
  -- |ψ(X) − Λ(X)/2 − X| ≤ O(X/log²)
  have h2 : |psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 - (X : ℝ)|
      ≤ 800 * ((X : ℝ) / L ^ 2)
        + (2 * Real.pi)⁻¹ * (Kv * (X : ℝ) / L ^ 2 + 2 * ((X : ℝ) / L ^ 2)) := by
    have h := hnormsum
    rw [show ((X : ℂ)) = (((X : ℝ)) : ℂ) from by push_cast; ring,
      ← Complex.ofReal_sub] at h
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    have hp : 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T) ≤ 800 * ((X : ℝ) / L ^ 2) := by
      have h1 := perron_term_balance199 hX3
      have e1 : 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T)
          = 200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / height199 X := by
        rw [hTdef]
        ring
      have e2 : 800 * ((X : ℝ) / L ^ 2)
          = 800 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by rw [hLdef]
      rw [e1, e2]
      exact h1
    have hsum : (∫ t in (-T)..T,
          ‖perronIntegrand178 X ((σ₀ : ℝ) + (t : ℂ) * Complex.I)‖)
        + (∫ σ in σ₀..c', ‖perronIntegrand178 X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖)
        + (∫ σ in σ₀..c', ‖perronIntegrand178 X ((σ : ℂ) + (T : ℂ) * Complex.I)‖)
        ≤ Kv * (X : ℝ) / L ^ 2 + X / L ^ 2 + X / L ^ 2 := by
      linarith [hvertKv, htop, hbot]
    have hπ0 : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum hπ0
    have heq : (2 * Real.pi)⁻¹ * (Kv * (X : ℝ) / L ^ 2 + X / L ^ 2 + X / L ^ 2)
        = (2 * Real.pi)⁻¹ * (Kv * (X : ℝ) / L ^ 2 + 2 * ((X : ℝ) / L ^ 2)) := by
      ring
    linarith [h, hp, hmul, heq]
  -- absorb the jump term
  have h1 : |psiNat173 X - (X : ℝ)| ≤
      |psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 - (X : ℝ)|
        + ArithmeticFunction.vonMangoldt X / 2 := by
    have h := abs_add_le (psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 - (X : ℝ))
      (ArithmeticFunction.vonMangoldt X / 2)
    have habs : |ArithmeticFunction.vonMangoldt X / 2|
        = ArithmeticFunction.vonMangoldt X / 2 := abs_of_nonneg (by positivity)
    rw [habs,
      show psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 - (X : ℝ)
        + ArithmeticFunction.vonMangoldt X / 2 = psiNat173 X - (X : ℝ) by ring] at h
    exact h
  have hΛ : ArithmeticFunction.vonMangoldt X / 2 ≤ (X : ℝ) / L ^ 2 := by
    have h := hX2 X hX2'
    simpa [hLdef] using h
  have hXL : 0 ≤ (X : ℝ) / L ^ 2 := by positivity
  have hfin : |psiNat173 X - (X : ℝ)|
      ≤ (801 + (2 * Real.pi)⁻¹ * (Kv + 2)) * (X : ℝ) / L ^ 2 := by
    have h3 : 800 * ((X : ℝ) / L ^ 2)
        + (2 * Real.pi)⁻¹ * (Kv * (X : ℝ) / L ^ 2 + 2 * ((X : ℝ) / L ^ 2))
        + (X : ℝ) / L ^ 2
        ≤ (801 + (2 * Real.pi)⁻¹ * (Kv + 2)) * (X : ℝ) / L ^ 2 := by
      have heq : 800 * ((X : ℝ) / L ^ 2)
          + (2 * Real.pi)⁻¹ * (Kv * (X : ℝ) / L ^ 2 + 2 * ((X : ℝ) / L ^ 2))
          + (X : ℝ) / L ^ 2
          = (801 + (2 * Real.pi)⁻¹ * (Kv + 2)) * (X : ℝ) / L ^ 2 := by
        field_simp
        ring
      exact le_of_eq heq
    linarith [h1, h2, hΛ, h3]
  exact hfin

/-- **Tier-B form at `c0 = 1/2`.** Specialization of `psiRate_of_named200` to the
compact input down to `Re s = 1/2` (the strip used by Phase 179's
`SmallLogDerivHyp178`): `ψ`-rate from the three named inputs. -/
theorem psiRate_of_named200_half {Cv Ch : ℝ} (hV : VerticalLogDerivBound199 Cv)
    (hSmall : SmallStripZeroFree200 (1 / 2)) (hH : HorizontalEdgeBound200 Ch) :
    psiRate173 :=
  psiRate_of_named200 (by norm_num) hV hSmall hH

end

end ProofGen.Erdos479
