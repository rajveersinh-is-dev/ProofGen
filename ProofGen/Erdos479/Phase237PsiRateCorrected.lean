module

public import ProofGen.Erdos479.Phase200PsiRateWired
public import ProofGen.Erdos479.Phase236VerticalL1Assembly
public import ProofGen.Erdos479.Phase237SmallStrip
public import ProofGen.Erdos479.Phase235HorizontalEdge
public import ProofGen.Erdos479.Phase237HorizontalTierB

/-!
# Erdős Problem 479: Phase 237 — the ψ-rate from the *corrected* named inputs

## Goal

`Phase200PsiRateWired.psiRate_of_named200` proved `psiRate173` from three named
inputs, two of which are now known to be ill-posed:

* `VerticalLogDerivBound199` is **false** on `(1,2]` (the pole `1/(s−1)`; Phase 234).
  Its corrected replacement is
  `VerticalLogDerivBoundCorrected236` (`Phase236VerticalL1Assembly.lean`), proved
  unconditionally: `exists_verticalLogDerivBoundCorrected236`.  It restricts the
  vertical integral to the Perron band
  `1 − c/(2 log²(T+2)) ≤ σ₀ ≤ 1 − c/(4 log²(T+2))`, `σ₀ < 1`, and requires the
  separation condition `StripSeparation236 c σ₀ T`.
* `SmallStripZeroFree200 c0` is now proved for an explicit `c0 > 0`
  (`Phase237SmallStrip.exists_smallStripZeroFree200_small237`).
* `HorizontalEdgeBound200` is **false** at the height of any zero
  (`Phase235HorizontalEdge.not_horizontalEdgeBound200_of_zero`, conditional only on
  the unformalized existence of a nontrivial zero).  Its corrected replacement is
  `HorizontalEdgeBoundGoodHeight235`, which asks for the pointwise bound at a *good
  height* `T' ∈ [T, 2T]` (distance `≥ c₁/log(T+2)` from every zero height).  Its
  remaining content is `StripLogLowerGoodHeight237`
  (`Phase237HorizontalTierB.exists_horizontalEdgeBoundGoodHeight237_of_stripLogLower`).

This file re-runs the Phase 200 balance with the corrected predicates.

## What is proved here

* `zf_rect237`: the zero-free Perron rectangle, with the Phase 200 split
  `|Im s| ≥ 2` (Phase 197 zero-free region, the first conjunct of the corrected
  input) versus `|Im s| ≤ 2` (`SmallStripZeroFree200`), stated directly for a
  left edge `σ₀ ≥ sigma199 c T` and `σ₀ ≥ 1 − c0`.
* `integral_norm_perronIntegrand_le237`: the vertical piece at a band abscissa
  `σ₀ ∈ [1/2, 1)`: the Perron integrand is dominated by
  `2·X^{σ₀}·∫‖ζ'/ζ‖`, so the corrected integral bound gives
  `2·X^{σ₀}·Cv·T·log²(T+2)`.
* `horizontal_integral_bound_goodHeight237`: the horizontal edge at a height
  `T' ≥ T` from a pointwise bound normalised at `T`:
  `∫_{σ₀}^{c'} ‖X^s/s·(−ζ'/ζ)(s)‖ dσ ≤ (c'−σ₀)·X^{c'}·Ch·log²(T+2)/T'`.
* `height_mul_log_sq_le237`: at `T' ∈ [height199 X, 2·height199 X]`,
  `T'·log²(T'+2) ≤ 128·(1+log X)^6`.
* `vertical_balance_corrected237`: the extra `X`-decay of the band abscissa,
  `X^{sigma199 c T'} = X·exp(−c·log X/(2 log²(T'+2)))`, is `exp(−(c/50)·L/log²L)`,
  which beats every power of `log` (`exists_exp_neg_div_log_sq_mul_pow_le199`):
  `2·X^{σ₀}·(Cv·T'·log²(T'+2)) ≤ K·X/(log X)²`.
* `psiRate173_of_corrected237`: `psiRate173` from `hV`, `hSmall`, `hH` **and the
  separation hypothesis** `EventuallySeparated237` (see the gap below).

## The gap: separation is not derivable from the three inputs

`StripSeparation236 c σ₀ T` demands `|σ₀ − Re ρ| ≥ c/(2 log²(T+2))` for every
nontrivial zero with `|Im ρ| ≤ 2T`.  The inputs bound real parts only from above:

* `SmallStripZeroFree200 c0` gives `Re ρ < 1 − c0` for `|Im ρ| ≤ 2`;
* the Phase 197 region gives `Re ρ < 1 − c/(log(|Im ρ|+2))²` for `|Im ρ| ≥ 2`.

For a zero with `|Im ρ| ∈ (T, 2T]` the second bound is only
`Re ρ < 1 − c/(log(2T+2))²`, and `log(2T+2) ≤ 2 log(T+2)` gives
`Re ρ < 1 − c/(4 log²(T+2))`; but the band requires
`σ₀ ≥ 1 − c/(2 log²(T+2))`.  Hence `σ₀ − Re ρ` can be as small as
`−c/(4 log²(T+2))` (no separation) for a zero in that window, and no choice of
`σ₀` in the band avoids it: the `c/(2 log²)`-neighbourhood of a single zero with
`Re ρ` inside the band covers the whole band (its width is `c/(4 log²)`).  Zeros
in `(T, 2T]` cannot be excluded or located with the current inputs.  The
separation is therefore carried as an explicit hypothesis (`EventuallySeparated237`),
exactly as in the χ-analogue `Phase237ChiVerticalL1.ChiStripSeparation237`.

Erdős 479 remains open.  No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology ArithmeticFunction

noncomputable section

namespace Phase237

/-! ## 1. The corrected zero-free rectangle

The rectangle splitting of `zf_rect200`, with the left-edge hypothesis split into
the two pieces that the corrected inputs provide: `sigma199 c T` (from the Phase
197 region, for `|Im| ≥ 2`) and `1 − c0` (from `SmallStripZeroFree200`, for
`|Im| ≤ 2`). -/

/-- **Zero-freeness of the Perron rectangle (Phase 237, corrected inputs).** Let
`c > 0`, `c0 > 0`, `T > −1`, `c ≤ log²(T+2)`, `c' ≤ 2`, and let the Phase 197
zero-free region (first conjunct of the corrected input) and
`SmallStripZeroFree200 c0` hold.  Then `ζ s ≠ 0` on
`[max(sigma199 c T, 1−c0), c'] × [−T,T]` away from `s = 1`.

This is `zf_rect200` with the left-edge hypothesis `max … ≤ s.re` split into its
two components (the two branches of the `|Im| ≥ 2` / `|Im| ≤ 2` split). -/
theorem zf_rect237 {c c0 c' T : ℝ} (hc : 0 < c) (hT : -1 < T)
    (hcT : c ≤ (Real.log (T + 2)) ^ 2) (hc0 : 0 < c0) (hc' : c' ≤ 2)
    (hZFR : ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re → riemannZeta s ≠ 0)
    (hSmall : SmallStripZeroFree200 c0)
    {s : ℂ} (h1 : sigma199 c T ≤ s.re) (h1' : 1 - c0 ≤ s.re) (h2 : s.re ≤ c')
    (h3 : |s.im| ≤ T) (h4 : s ≠ 1) :
    riemannZeta s ≠ 0 :=
  zf_rect200 hc hT hcT hc0 hc' hZFR hSmall (max_le h1 h1') h2 h3 h4

/-! ## 2. The vertical piece at a band abscissa

`integral_norm_perronIntegrand_le200` with the named `hline` replaced by the
integral bound at the single abscissa `σ₀` (the corrected bound is only available
on the band, so it cannot be fed in as a `∀ σ ∈ [lower, 2]` hypothesis). -/

/-- **Vertical piece at a band abscissa (Phase 237).** For `1/2 ≤ σ₀ < 1`, `T ≥ 3`,
`X ≥ 1`, a zero-free segment `σ₀ + it`, `|t| ≤ T`, and an integral bound
`∫_{−T}^{T} ‖ζ'/ζ(σ₀+it)‖ dt ≤ Cv·T·log²(T+2)`, the Perron integrand satisfies
`∫_{−T}^{T} ‖X^s/s·(−ζ'/ζ)(s)‖ dt ≤ 2·X^{σ₀}·Cv·T·log²(T+2)`,
using `‖X^s‖ = X^{σ₀}`, `‖s‖ ≥ σ₀ ≥ 1/2`. -/
theorem integral_norm_perronIntegrand_le237 {Cv T σ₀ : ℝ} {X : ℕ}
    (hT : 3 ≤ T) (hX : 1 ≤ X)
    (hσhalf : 1 / 2 ≤ σ₀) (hσ1 : σ₀ < 1)
    (hline : (∫ t in (-T)..T,
        ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ Cv * T * (Real.log (T + 2)) ^ 2)
    (hzero : ∀ t : ℝ, |t| ≤ T →
      riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) :
    (∫ t in (-T)..T,
        ‖perronIntegrand178 X ((σ₀ : ℝ) + (t : ℂ) * Complex.I)‖)
      ≤ 2 * (X : ℝ) ^ σ₀ * (Cv * T * (Real.log (T + 2)) ^ 2) := by
  have hTpos : (0 : ℝ) < T := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hσpos : (0 : ℝ) < σ₀ := by linarith
  have hne1 : ∀ t : ℝ, ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
    intro t h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one,
      Complex.one_re] at hre
    linarith
  -- integrability of the log-derivative on the segment
  have hcontζ : ContinuousOn
      (fun t : ℝ => ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
      (Set.uIcc (-T) T) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
    have htabs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    have hcomp : ContinuousAt
        (fun t : ℝ => deriv riemannZeta (line199 σ₀ t) / riemannZeta (line199 σ₀ t)) t :=
      (continuousAt_logDeriv_zeta178 (by simpa [line199] using hne1 t)
        (by simpa [line199] using hzero t htabs)).comp' (continuousAt_line199 σ₀ t)
    have h2 : ContinuousAt
        (fun t : ℝ => deriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)
          / riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) t := by
      simpa [line199] using hcomp
    simpa [logDeriv_apply] using h2.norm.continuousWithinAt
  have hIntζ : IntervalIntegrable
      (fun t : ℝ => ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume (-T) T :=
    hcontζ.intervalIntegrable
  -- integrability of the Perron integrand
  have hIntP : IntervalIntegrable
      (fun t : ℝ => ‖perronIntegrand178 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume (-T) T := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
    have htabs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    have hs0 : ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, mul_one,
        Complex.zero_re] at hre
      linarith
    have hs0' : line199 σ₀ t ≠ 0 := by simpa [line199] using hs0
    have hζ : riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := hzero t htabs
    have hζ' : riemannZeta (line199 σ₀ t) ≠ 0 := by simpa [line199] using hζ
    have hne1' : line199 σ₀ t ≠ 1 := by simpa [line199] using hne1 t
    have hpow : ContinuousAt (fun t : ℝ => ((X : ℂ)) ^ (line199 σ₀ t)) t :=
      (continuousAt_const_cpow' (a := (X : ℂ)) hs0').comp' (continuousAt_line199 σ₀ t)
    have hinv : ContinuousAt (fun t : ℝ => (line199 σ₀ t)⁻¹) t :=
      (continuousAt_line199 σ₀ t).inv₀ hs0'
    have hlog : ContinuousAt
        (fun t : ℝ => -(deriv riemannZeta (line199 σ₀ t) / riemannZeta (line199 σ₀ t))) t :=
      ((continuousAt_logDeriv_zeta178 hne1' hζ').neg).comp' (continuousAt_line199 σ₀ t)
    have hmain : ContinuousAt
        (fun t : ℝ => ((X : ℂ)) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)
          * (((σ₀ : ℂ) + (t : ℂ) * Complex.I))⁻¹
          * -(deriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)
            / riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I))) t := by
      simpa [line199, Pi.mul_def] using (hpow.mul hinv).mul hlog
    simpa [perronIntegrand178, div_eq_mul_inv] using hmain.norm.continuousWithinAt
  -- pointwise comparison
  have hpt : ∀ t ∈ Set.Icc (-T) T,
      ‖perronIntegrand178 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ 2 * (X : ℝ) ^ σ₀ *
          ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    intro t _
    set s : ℂ := (σ₀ : ℂ) + (t : ℂ) * Complex.I with hs
    have hre : s.re = σ₀ := by simp [hs]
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
    have hpow : ‖(X : ℂ) ^ s‖ = (X : ℝ) ^ σ₀ := by
      rw [show (X : ℂ) = ((X : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hXpos, hre]
    have hnorm_s : σ₀ ≤ ‖s‖ := by
      have h := Complex.abs_re_le_norm s
      rw [hre, abs_of_pos hσpos] at h
      exact h
    have hinv : ‖s‖⁻¹ ≤ 2 := by
      calc (‖s‖)⁻¹ ≤ σ₀⁻¹ := inv_anti₀ hσpos hnorm_s
        _ ≤ 2 := by
            rw [show σ₀⁻¹ = 1 / σ₀ by ring, div_le_iff₀ hσpos]
            linarith
    have hζeq : ‖deriv riemannZeta s / riemannZeta s‖ = ‖logDeriv riemannZeta s‖ := rfl
    rw [perronIntegrand178, div_eq_mul_inv, norm_mul, norm_mul, norm_inv, norm_neg, hpow]
    have h1 : ‖s‖⁻¹ * ‖deriv riemannZeta s / riemannZeta s‖ ≤ 2 * ‖logDeriv riemannZeta s‖ := by
      rw [hζeq]
      exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    calc (X : ℝ) ^ σ₀ * ‖s‖⁻¹ * ‖deriv riemannZeta s / riemannZeta s‖
        = (X : ℝ) ^ σ₀ * (‖s‖⁻¹ * ‖deriv riemannZeta s / riemannZeta s‖) := by ring
      _ ≤ (X : ℝ) ^ σ₀ * (2 * ‖logDeriv riemannZeta s‖) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hXpos.le _)
      _ = 2 * (X : ℝ) ^ σ₀ * ‖logDeriv riemannZeta s‖ := by ring
  have hmono := intervalIntegral.integral_mono_on (by linarith : (-T) ≤ T) hIntP
    (hIntζ.const_mul (2 * (X : ℝ) ^ σ₀)) hpt
  calc (∫ t in (-T)..T, ‖perronIntegrand178 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ ∫ t in (-T)..T,
          2 * (X : ℝ) ^ σ₀ *
            ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ := hmono
    _ = 2 * (X : ℝ) ^ σ₀ *
          (∫ t in (-T)..T,
            ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) := by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ 2 * (X : ℝ) ^ σ₀ * (Cv * T * (Real.log (T + 2)) ^ 2) :=
        mul_le_mul_of_nonneg_left hline (by positivity)

/-! ## 3. The horizontal edge at a good height

`horizontal_integral_bound200` with `HorizontalEdgeBound200` replaced by its
pointwise consequence at a single good height `T' ≥ T`: the bound is normalised at
the balance height `T` (`HorizontalEdgeBoundGoodHeight235`), while the segment is
at height `T'`.

The good-height predicate gives the pointwise bound only at `+T'`; the bottom
edge `−T'` needs the conjugation symmetry of `ζ'/ζ` (`ζ (conj s) = conj (ζ s)`),
proved here as `norm_logDeriv_riemannZeta_conj237`. -/

/-- Conjugation symmetry of `ζ'`: for `s ≠ 1`, `ζ'(conj s) = conj (ζ' s)`.
From `ζ (conj z) = conj (ζ z)` (`riemannZeta_conj`) and the chain rule
`HasDerivAt.conj_conj`. -/
theorem deriv_riemannZeta_conj237 {s : ℂ} (hs : s ≠ 1) :
    deriv riemannZeta ((starRingEnd ℂ) s) = (starRingEnd ℂ) (deriv riemannZeta s) := by
  have hcs1 : (starRingEnd ℂ) s ≠ 1 := by
    intro h
    apply hs
    have := congrArg (starRingEnd ℂ) h
    simpa using this
  have h := (differentiableAt_riemannZeta hcs1).hasDerivAt.conj_conj
  have hfun : ((starRingEnd ℂ) ∘ riemannZeta ∘ (starRingEnd ℂ)) = riemannZeta := by
    funext z
    simp [Function.comp_def]
  rw [hfun] at h
  have h' : HasDerivAt riemannZeta
      ((starRingEnd ℂ) (deriv riemannZeta ((starRingEnd ℂ) s))) s := by
    simpa using h
  have h2 : deriv riemannZeta s
      = (starRingEnd ℂ) (deriv riemannZeta ((starRingEnd ℂ) s)) := h'.deriv
  have h3 := congrArg (starRingEnd ℂ) h2
  simpa using h3.symm

/-- Conjugation symmetry of `‖ζ'/ζ‖`: for `s ≠ 1`,
`‖ζ'/ζ(conj s)‖ = ‖ζ'/ζ(s)‖`. -/
theorem norm_logDeriv_riemannZeta_conj237 {s : ℂ} (hs : s ≠ 1) :
    ‖logDeriv riemannZeta ((starRingEnd ℂ) s)‖ = ‖logDeriv riemannZeta s‖ := by
  have h : logDeriv riemannZeta ((starRingEnd ℂ) s)
      = (starRingEnd ℂ) (logDeriv riemannZeta s) := by
    rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_conj237 hs, riemannZeta_conj,
      map_div₀]
  rw [h, Complex.norm_conj]

/-- **Horizontal edge integral bound at a good height (Phase 237).** On the
horizontal edge `Im s = t` with `|t| = T'`, `T ≤ T'`, `T ≥ 3`,
`1/2 ≤ σ₀ ≤ c' ≤ 2`, a pointwise bound
`‖ζ'/ζ(σ+it)‖ ≤ Ch·log²(T+2)` for `σ ∈ [1/2, 2]` gives
`∫_{σ₀}^{c'} ‖X^s/s·(−ζ'/ζ)(s)‖ dσ ≤ (c'−σ₀)·X^{c'}·Ch·log²(T+2)/T'`,
using `‖X^s‖ = X^σ ≤ X^{c'}` and `‖1/s‖ ≤ 1/T'`. -/
theorem horizontal_integral_bound_goodHeight237 {Ch T Tg t σ₀ c' : ℝ} {X : ℕ}
    (hpoint : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ Ch * (Real.log (T + 2)) ^ 2)
    (hX : 1 ≤ X) (hT : 3 ≤ T) (hTgT : T ≤ Tg) (ht : |t| = Tg)
    (hc'T : c' ≤ 2) (hσ₀ : 1 / 2 ≤ σ₀) (hσc : σ₀ ≤ c')
    (hζ : ∀ σ ∈ Set.uIcc σ₀ c', riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) :
    (∫ σ in σ₀..c', ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ (c' - σ₀) * (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / Tg := by
  have hTgpos : (0 : ℝ) < Tg := by linarith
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
        ≤ (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / Tg := by
    intro σ hσ
    have hσ1 : 1 / 2 ≤ σ := le_trans hσ₀ hσ.1
    have hσ2 : σ ≤ 2 := le_trans hσ.2 hc'T
    have hζσ : riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
      hζ σ (by rw [Set.uIcc_of_le hσc]; exact hσ)
    have hlog := hpoint σ hσ1 hσ2
    set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs
    have hre : s.re = σ := by simp [hs]
    have him : s.im = t := by simp [hs]
    have hpow : ‖(X : ℂ) ^ s‖ = (X : ℝ) ^ σ := by
      rw [show (X : ℂ) = ((X : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hXposR, hre]
    have hpowle : (X : ℝ) ^ σ ≤ (X : ℝ) ^ c' :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hσ.2
    have hnorm : Tg ≤ ‖s‖ := by
      calc Tg = |t| := ht.symm
        _ = |s.im| := by rw [him]
        _ ≤ ‖s‖ := Complex.abs_im_le_norm s
    have hinv : ‖s⁻¹‖ ≤ 1 / Tg := by
      rw [norm_inv]
      calc ‖s‖⁻¹ ≤ Tg⁻¹ := inv_anti₀ hTgpos hnorm
        _ = 1 / Tg := by ring
    have hζeq : ‖logDeriv riemannZeta s‖ = ‖deriv riemannZeta s / riemannZeta s‖ := rfl
    rw [perronIntegrand178, div_eq_mul_inv, norm_mul, norm_mul, norm_neg, hpow]
    calc (X : ℝ) ^ σ * ‖s⁻¹‖ * ‖deriv riemannZeta s / riemannZeta s‖
        = (X : ℝ) ^ σ * (‖s⁻¹‖ * ‖logDeriv riemannZeta s‖) := by rw [hζeq]; ring
      _ ≤ (X : ℝ) ^ c' * ((1 / Tg) * (Ch * (Real.log (T + 2)) ^ 2)) := by
          have h1 : ‖s⁻¹‖ * ‖logDeriv riemannZeta s‖
              ≤ (1 / Tg) * (Ch * (Real.log (T + 2)) ^ 2) :=
            mul_le_mul hinv (by simpa [hs] using hlog) (norm_nonneg _) (by positivity)
          exact mul_le_mul hpowle h1 (by positivity) (by positivity)
      _ = (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / Tg := by ring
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
      (fun _ : ℝ => (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / Tg)
      MeasureTheory.volume σ₀ c' := intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hσc hint hconst hpt
  have hfin := hmono
  rw [intervalIntegral.integral_const, smul_eq_mul] at hfin
  calc (∫ σ in σ₀..c', ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ (c' - σ₀) * ((X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / Tg) := hfin
    _ = (c' - σ₀) * (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / Tg := by ring

/-! ## 4. Exponential balances at height `T' ∈ [height199 X, 2·height199 X]` -/

/-- **Height-log balance at the good height.** For `T' ∈ [L^4, 2·L^4]`,
`T'·log²(T'+2) ≤ 128·(1+L)^6`: `T' ≤ 2L^4` and
`T'+2 ≤ 3L^4 ≤ L^5` for `L ≥ 3`, so `log(T'+2) ≤ 5 log L`. -/
theorem height_mul_log_sq_le237 {X : ℕ} {L T' : ℝ} (hL : L = Real.log (X : ℝ))
    (hL3 : 3 ≤ L) (hT'1 : height199 X ≤ T') (hT'2 : T' ≤ 2 * height199 X) :
    T' * (Real.log (T' + 2)) ^ 2 ≤ 128 * (1 + L) ^ 6 := by
  have hLpos : (0 : ℝ) < L := by linarith
  have hT : height199 X = L ^ 4 := by rw [height199, hL]
  have hT'0 : (0 : ℝ) ≤ T' :=
    le_trans (by rw [hT]; positivity) hT'1
  have hlogT' : Real.log (T' + 2) ≤ 5 * Real.log L := by
    have harg : T' + 2 ≤ 3 * L ^ 4 := by
      rw [hT] at hT'2
      have h2 : (2 : ℝ) ≤ L ^ 4 := by
        have h4 : (9 : ℝ) ≤ L ^ 2 := by nlinarith
        have h5 : (81 : ℝ) ≤ L ^ 4 := by
          calc (81 : ℝ) = 9 ^ 2 := by norm_num
            _ ≤ (L ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) h4 2
            _ = L ^ 4 := by ring
        linarith
      linarith
    have h3 : (0 : ℝ) < 3 * L ^ 4 := by positivity
    calc Real.log (T' + 2) ≤ Real.log (3 * L ^ 4) := Real.log_le_log (by linarith) harg
      _ = Real.log 3 + 4 * Real.log L := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          push_cast
          ring
      _ ≤ 5 * Real.log L := by
          have hlog3 : Real.log 3 ≤ Real.log L := Real.log_le_log (by norm_num) hL3
          linarith
  have hlog0 : (0 : ℝ) ≤ Real.log (T' + 2) := by
    apply Real.log_nonneg
    linarith
  have hlogL0 : (0 : ℝ) ≤ Real.log L := by linarith
  have hsq : (Real.log (T' + 2)) ^ 2 ≤ 25 * (Real.log L) ^ 2 := by nlinarith
  have hT'le : T' ≤ 2 * L ^ 4 := by rw [hT] at hT'2; exact hT'2
  calc T' * (Real.log (T' + 2)) ^ 2
      ≤ (2 * L ^ 4) * (25 * (Real.log L) ^ 2) := by
        apply mul_le_mul hT'le hsq (by positivity) (by positivity)
    _ = 50 * (L ^ 4 * (Real.log L) ^ 2) := by ring
    _ ≤ 50 * (1 + L) ^ 6 := by
        have h1 : L ^ 4 * (Real.log L) ^ 2 ≤ L ^ 4 * L ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h2 : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos hLpos
          nlinarith
        have h2 : L ^ 4 * L ^ 2 = L ^ 6 := by ring
        have h3 : L ^ 6 ≤ (1 + L) ^ 6 := pow_le_pow_left₀ hLpos.le (by linarith) 6
        nlinarith
    _ ≤ 128 * (1 + L) ^ 6 := by
        have h4 : (0 : ℝ) ≤ (1 + L) ^ 6 := by positivity
        linarith

/-- **Vertical balance at the corrected abscissa.** Let `c > 0`. There is `K > 0`
and `X₀` such that for `X ≥ X₀` and `T' ∈ [height199 X, 2·height199 X]`,
`2·X^{sigma199 c T'}·(Cv·T'·log²(T'+2)) ≤ K·X/(log X)²`.

Indeed `X^{sigma199 c T'} = X·exp(−(c/(2 log²(T'+2)))·log X)` and
`log²(T'+2) ≤ 25 log²(log X)` give the decay
`exp(−(c/50)·L/log²L)`, which beats every power of `log`
(`exists_exp_neg_div_log_sq_mul_pow_le199`); `T'·log²(T'+2) ≤ 128(1+L)^6`
(`height_mul_log_sq_le237`).  The constant `Cv` is replaced by `max Cv 0`, so no
sign hypothesis on `Cv` is needed. -/
theorem vertical_balance_corrected237 {Cv c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ T' : ℝ,
      height199 X ≤ T' → T' ≤ 2 * height199 X →
      2 * (X : ℝ) ^ sigma199 c T' * (Cv * T' * (Real.log (T' + 2)) ^ 2)
        ≤ K * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  set Cv' : ℝ := max Cv 0 with hCv'
  have hCv'0 : (0 : ℝ) ≤ Cv' := le_max_right _ _
  have hCvle : Cv ≤ Cv' := le_max_left _ _
  obtain ⟨Cb, hCb0, hCb⟩ := exists_exp_neg_div_log_sq_mul_pow_le199 (ε := c / 50) (by positivity) 8
  obtain ⟨X0, hX0⟩ := exists_nat_ge (max 3 (Real.exp 3))
  refine ⟨256 * Cv' * Cb + 1, by positivity, X0, fun X hX T' hT'1 hT'2 => ?_⟩
  set L : ℝ := Real.log (X : ℝ) with hLdef
  have hX3R : (3 : ℝ) ≤ (X : ℝ) := le_trans (le_max_left _ _) (le_trans hX0 (by exact_mod_cast hX))
  have hXposR : (0 : ℝ) < (X : ℝ) := by linarith
  have hL3 : 3 ≤ L := by
    have h1 : Real.exp 3 ≤ (X : ℝ) :=
      le_trans (le_max_right _ _) (le_trans hX0 (by exact_mod_cast hX))
    have h2 := Real.log_le_log (Real.exp_pos 3) h1
    rw [Real.log_exp, ← hLdef] at h2
    exact h2
  have hLpos : (0 : ℝ) < L := by linarith
  have hT'0 : (0 : ℝ) ≤ T' := by
    have h0 : (0 : ℝ) ≤ height199 X := by rw [height199, ← hLdef]; positivity
    linarith
  have hlogT' : Real.log (T' + 2) ≤ 5 * Real.log L := by
    have hT : height199 X = L ^ 4 := by rw [height199, hLdef]
    have harg : T' + 2 ≤ 3 * L ^ 4 := by
      rw [hT] at hT'2
      have h2 : (2 : ℝ) ≤ L ^ 4 := by
        have h4 : (9 : ℝ) ≤ L ^ 2 := by nlinarith
        have h5 : (81 : ℝ) ≤ L ^ 4 := by
          calc (81 : ℝ) = 9 ^ 2 := by norm_num
            _ ≤ (L ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) h4 2
            _ = L ^ 4 := by ring
        linarith
      linarith
    calc Real.log (T' + 2) ≤ Real.log (3 * L ^ 4) := Real.log_le_log (by linarith) harg
      _ = Real.log 3 + 4 * Real.log L := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          push_cast
          ring
      _ ≤ 5 * Real.log L := by
          have hlog3 : Real.log 3 ≤ Real.log L := Real.log_le_log (by norm_num) hL3
          linarith
  have hlogT'0 : (0 : ℝ) ≤ Real.log (T' + 2) := by
    apply Real.log_nonneg
    linarith
  have hlogL0 : (0 : ℝ) ≤ Real.log L := by linarith
  have hlogTsq : (Real.log (T' + 2)) ^ 2 ≤ 25 * (Real.log L) ^ 2 := by
    nlinarith
  have hTlog : T' * (Real.log (T' + 2)) ^ 2 ≤ 128 * (1 + L) ^ 6 :=
    height_mul_log_sq_le237 (X := X) hLdef.symm hL3 hT'1 hT'2
  -- the decay of the abscissa
  have hXpow : (X : ℝ) ^ sigma199 c T'
      = (X : ℝ) * Real.exp (-(c / (2 * (Real.log (T' + 2)) ^ 2) * L)) := by
    rw [sigma199, delta199, Real.rpow_def_of_pos hXposR]
    have harg : Real.log (X : ℝ) * (1 - c / (2 * (Real.log (T' + 2)) ^ 2))
        = Real.log (X : ℝ) + -(c / (2 * (Real.log (T' + 2)) ^ 2) * L) := by
      rw [hLdef]
      ring
    rw [harg, Real.exp_add, Real.exp_log hXposR]
  have hdenpos : (0 : ℝ) < (Real.log L) ^ 2 :=
    pow_pos (Real.log_pos (by linarith)) 2
  have hexp : Real.exp (-(c / (2 * (Real.log (T' + 2)) ^ 2) * L))
      ≤ Real.exp (-((c / 50) * L / (Real.log L) ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have hfrac : c / (50 * (Real.log L) ^ 2) ≤ c / (2 * (Real.log (T' + 2)) ^ 2) := by
      have h25 : 2 * (Real.log (T' + 2)) ^ 2 ≤ 50 * (Real.log L) ^ 2 := by linarith
      exact div_le_div_of_nonneg_left hc.le
        (mul_pos (by norm_num) (pow_pos (Real.log_pos (by linarith)) 2)) h25
    have : c / (2 * (Real.log (T' + 2)) ^ 2) * L ≥ c / (50 * (Real.log L) ^ 2) * L := by
      exact mul_le_mul_of_nonneg_right hfrac hLpos.le
    have h2 : c / (50 * (Real.log L) ^ 2) * L = (c / 50) * L / (Real.log L) ^ 2 := by
      ring
    rw [h2] at this
    linarith
  have hexpnn : (0 : ℝ) ≤ Real.exp (-((c / 50) * L / (Real.log L) ^ 2)) :=
    (Real.exp_pos _).le
  have hfac : Cv * (T' * (Real.log (T' + 2)) ^ 2) ≤ Cv' * (128 * (1 + L) ^ 6) := by
    rcases le_total Cv 0 with hneg | hpos
    · have h1 : Cv * (T' * (Real.log (T' + 2)) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg (mul_nonneg hT'0 (sq_nonneg _))
      have h2 : (0 : ℝ) ≤ Cv' * (128 * (1 + L) ^ 6) := mul_nonneg hCv'0 (by positivity)
      linarith
    · exact le_trans (mul_le_mul_of_nonneg_right hCvle (mul_nonneg hT'0 (sq_nonneg _)))
        (mul_le_mul_of_nonneg_left hTlog hCv'0)
  have h8 := hCb L (le_trans (by norm_num : (2 : ℝ) ≤ 3) hL3)
  have hpow68 : (1 + L) ^ 6 ≤ (1 + L) ^ 8 :=
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + L) (by norm_num : 6 ≤ 8)
  calc 2 * (X : ℝ) ^ sigma199 c T' * (Cv * T' * (Real.log (T' + 2)) ^ 2)
      = 2 * (X : ℝ) * (Real.exp (-(c / (2 * (Real.log (T' + 2)) ^ 2) * L))
          * (Cv * (T' * (Real.log (T' + 2)) ^ 2))) := by
        rw [hXpow]
        ring
    _ ≤ 2 * (X : ℝ) * (Real.exp (-((c / 50) * L / (Real.log L) ^ 2))
          * (Cv' * (128 * (1 + L) ^ 6))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 : Real.exp (-(c / (2 * (Real.log (T' + 2)) ^ 2) * L))
              * (Cv * (T' * (Real.log (T' + 2)) ^ 2))
            ≤ Real.exp (-(c / (2 * (Real.log (T' + 2)) ^ 2) * L))
              * (Cv' * (128 * (1 + L) ^ 6)) :=
          mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le
        have h2 : Real.exp (-(c / (2 * (Real.log (T' + 2)) ^ 2) * L))
              * (Cv' * (128 * (1 + L) ^ 6))
            ≤ Real.exp (-((c / 50) * L / (Real.log L) ^ 2))
              * (Cv' * (128 * (1 + L) ^ 6)) :=
          mul_le_mul_of_nonneg_right hexp (mul_nonneg hCv'0 (by positivity))
        exact h1.trans h2
    _ = 256 * Cv' * (X : ℝ) *
          (Real.exp (-((c / 50) * L / (Real.log L) ^ 2)) * (1 + L) ^ 6) := by ring
    _ ≤ 256 * Cv' * (X : ℝ) * (Cb / L ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_le_mul_of_nonneg_left hpow68 (Real.exp_pos _).le).trans h8
    _ ≤ (256 * Cv' * Cb + 1) * (X : ℝ) / L ^ 2 := by
        have h1 : (0 : ℝ) ≤ (X : ℝ) / L ^ 2 := by positivity
        have h3 : 256 * Cv' * Cb * ((X : ℝ) / L ^ 2)
            ≤ (256 * Cv' * Cb + 1) * ((X : ℝ) / L ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ h1
          linarith
        calc 256 * Cv' * (X : ℝ) * (Cb / L ^ 2)
            = 256 * Cv' * Cb * ((X : ℝ) / L ^ 2) := by ring
          _ ≤ (256 * Cv' * Cb + 1) * ((X : ℝ) / L ^ 2) := h3
          _ = (256 * Cv' * Cb + 1) * (X : ℝ) / L ^ 2 := by ring

/-! ## 5. The separation predicate and the main assembly -/

/-- **Eventual separation (Phase 237).** For every `c > 0`, the band abscissa
`sigma199 c T = 1 − c/(2 log²(T+2))` is separated from the real parts of the zeros
with `|Im ρ| ≤ 2T` by `c/(2 log²(T+2))`, for all sufficiently large `T`.

This is **not derivable** from `VerticalLogDerivBoundCorrected236`'s zero-free
region, `SmallStripZeroFree200` or `HorizontalEdgeBoundGoodHeight235`: for zeros
with `|Im ρ| ∈ (T, 2T]` the zero-free region only gives
`Re ρ < 1 − c/(4 log²(T+2))`, which is larger than the band abscissa.  See the
module docs.  It is the separation input of `VerticalLogDerivBoundCorrected236`. -/
def EventuallySeparated237 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    StripSeparation236 c (sigma199 c T) T

/-- **ψ-rate from the corrected inputs (Phase 237).** Assume

* `hV : VerticalLogDerivBoundCorrected236 Cv` (Phase 197 zero-free region plus the
  corrected vertical integral bound in the Perron band, under separation);
* `hSmall : SmallStripZeroFree200 c0` with `0 < c0` (proved for some `c0 > 0` in
  `Phase237SmallStrip.exists_smallStripZeroFree200_small237`);
* `hH : HorizontalEdgeBoundGoodHeight235 Ch` (the corrected horizontal-edge input:
  pointwise `ζ'/ζ` bound at a good height `T' ∈ [T, 2T]`);
* `hSep : EventuallySeparated237` (the separation side condition; see the docs of
  that predicate for why it is not derivable).

Then `psiRate173`: `|ψ(X) − X| ≤ C·X/(log X)²` eventually.

The contour is `[σ₀, 1+1/log X] × [−T',T']` with `T'` the good height for the
balance height `T = (log X)^4` and `σ₀ = sigma199 c T'`, the lower edge of the band
at `T'`: `perron_corrected179` gives the corrected Perron formula for `ψ`,
`norm_perron_edge179` the rectangle identity, and the three pieces are bounded by
`hV` (`integral_norm_perronIntegrand_le237` + `vertical_balance_corrected237`),
`hH` (`horizontal_integral_bound_goodHeight237`) and `perron_term_balance199`; the
jump term `Λ(X)/2` is absorbed by `exists_vonMangoldt_half_le200`. -/
theorem psiRate173_of_corrected237 {Cv c0 Ch : ℝ} (hc0 : 0 < c0)
    (hV : VerticalLogDerivBoundCorrected236 Cv) (hSmall : SmallStripZeroFree200 c0)
    (hH : HorizontalEdgeBoundGoodHeight235 Ch)
    (hSep : EventuallySeparated237) :
    psiRate173 := by
  obtain ⟨c, hc, hZFR, hline⟩ := hV
  obtain ⟨hCh0, hCh⟩ := hH
  obtain ⟨Tsep, hTsep⟩ := hSep c hc
  obtain ⟨Kv, hKvpos, Xv, hXv⟩ := vertical_balance_corrected237 (Cv := Cv) hc
  obtain ⟨Xl, hXl⟩ := exists_log_sq_le200 (Ch := Ch) hCh0
  obtain ⟨X3, hX3ge⟩ := exists_nat_ge (max 3 (Real.exp 3))
  obtain ⟨Xc, hXc⟩ := exists_nat_ge (Real.exp (Real.exp (Real.sqrt c)))
  obtain ⟨X2, hX2⟩ := exists_vonMangoldt_half_le200
  obtain ⟨XT, hXT⟩ := exists_nat_ge
    (Real.exp (max (max Tsep 3) (max (Real.exp (Real.sqrt (c / (32 * c0)))) 4)))
  refine ⟨801 + (2 * Real.pi)⁻¹ * (Kv + 2), ?_,
    max (max Xv Xl) (max X3 (max Xc (max X2 XT))), fun X hX => ?_⟩
  · have h1 : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
    nlinarith
  have hXv' : Xv ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXl' : Xl ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX3' : X3 ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXc' : Xc ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  have hX2' : X2 ≤ X :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hX
  have hXT' : XT ≤ X :=
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) hX
  have hX3R : (3 : ℝ) ≤ (X : ℝ) := by
    have h1 : (3 : ℝ) ≤ (X3 : ℝ) := le_trans (le_max_left _ _) hX3ge
    have h2 : (X3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3'
    linarith
  have hX3 : 3 ≤ X := by exact_mod_cast hX3R
  have hX1 : 1 ≤ X := by omega
  set L : ℝ := Real.log (X : ℝ) with hLdef
  have hXposR : (0 : ℝ) < (X : ℝ) := by linarith
  have hLbig : max (max Tsep 3) (max (Real.exp (Real.sqrt (c / (32 * c0)))) 4) ≤ L := by
    have h1 : Real.exp (max (max Tsep 3) (max (Real.exp (Real.sqrt (c / (32 * c0)))) 4))
        ≤ (X : ℝ) := le_trans hXT (by exact_mod_cast hXT')
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, ← hLdef] at h2
    exact h2
  have hL3 : 3 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLbig
  have hL4 : 4 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLbig
  have hLsep : Tsep ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLbig
  have hLexp : Real.exp (Real.sqrt (c / (32 * c0))) ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLbig
  have hLsqrt : Real.sqrt (c / (32 * c0)) ≤ Real.log L := by
    calc Real.sqrt (c / (32 * c0)) = Real.log (Real.exp (Real.sqrt (c / (32 * c0)))) :=
          (Real.log_exp _).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos _) hLexp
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
  have hT3 : 3 ≤ T := by rw [hT4]; nlinarith
  -- the good height at the balance height
  obtain ⟨T', hT'1, hT'2, _hgood, hT'bound⟩ := hCh T hT3
  have hT'3 : 3 ≤ T' := le_trans hT3 hT'1
  have hT'pos : 0 < T' := by linarith
  have hT'sep : Tsep ≤ T' := le_trans (le_trans hLsep hL4ge) hT'1
  have hsepT' : StripSeparation236 c (sigma199 c T') T' := hTsep T' hT'sep
  set σ₀ : ℝ := sigma199 c T' with hσdef
  have hσeq : σ₀ = 1 - c / (2 * (Real.log (T' + 2)) ^ 2) := by
    rw [hσdef, sigma199, delta199]
  have hcT : c ≤ (Real.log (T' + 2)) ^ 2 := by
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
    have h4 : Real.log L ≤ Real.log (T' + 2) := by
      apply Real.log_le_log (by linarith)
      rw [hT4] at hT'1
      linarith
    have h5 : (Real.log L) ^ 2 ≤ (Real.log (T' + 2)) ^ 2 := by
      have h0 : 0 ≤ Real.log L := by linarith [Real.sqrt_nonneg c, h1]
      nlinarith
    linarith
  have hσhalf : 1 / 2 ≤ σ₀ := by
    rw [hσdef]
    exact sigma199_half hc (by linarith) hcT
  have hσlt1 : σ₀ < 1 := by
    rw [hσdef]
    exact sigma199_lt_one hc (by linarith)
  have hσpos : 0 < σ₀ := by linarith
  have hσ2 : σ₀ ≤ 2 := by linarith
  have hσlower : 1 - c / (2 * (Real.log (T' + 2)) ^ 2) ≤ σ₀ := by rw [hσeq]
  have hσupper : σ₀ ≤ 1 - c / (4 * (Real.log (T' + 2)) ^ 2) := by
    rw [hσeq]
    have hlogp : (0 : ℝ) < Real.log (T' + 2) := Real.log_pos (by linarith)
    have h4 : (0 : ℝ) < 4 * (Real.log (T' + 2)) ^ 2 := by positivity
    have h2 : (0 : ℝ) < 2 * (Real.log (T' + 2)) ^ 2 := by positivity
    have hle : c / (4 * (Real.log (T' + 2)) ^ 2) ≤ c / (2 * (Real.log (T' + 2)) ^ 2) :=
      div_le_div_of_nonneg_left hc.le h2 (by linarith)
    linarith
  have hσc0 : 1 - c0 ≤ σ₀ := by
    have hlogT' : 4 * Real.log L ≤ Real.log (T' + 2) := by
      calc 4 * Real.log L = Real.log (L ^ 4) := by rw [Real.log_pow]; push_cast; ring
        _ ≤ Real.log (T' + 2) := by
            apply Real.log_le_log (by positivity)
            rw [hT4] at hT'1
            linarith
    have hsq : c / (32 * c0) ≤ (Real.log L) ^ 2 := by
      have h0 : (0 : ℝ) ≤ c / (32 * c0) := by positivity
      have h1 : Real.sqrt (c / (32 * c0)) ^ 2 ≤ (Real.log L) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hLsqrt 2
      rwa [Real.sq_sqrt h0] at h1
    have hlog2 : c ≤ 2 * c0 * (Real.log (T' + 2)) ^ 2 := by
      have h16 : 16 * (Real.log L) ^ 2 ≤ (Real.log (T' + 2)) ^ 2 := by
        have hlogL : (0 : ℝ) < Real.log L := Real.log_pos (by linarith)
        have h0 : (0 : ℝ) ≤ 4 * Real.log L := by linarith
        have h1 := mul_le_mul hlogT' hlogT' h0 (by linarith : (0 : ℝ) ≤ Real.log (T' + 2))
        nlinarith
      have hc32 : c ≤ 32 * c0 * (Real.log L) ^ 2 := by
        have hne : (32 * c0 : ℝ) ≠ 0 := ne_of_gt (by positivity)
        have h := mul_le_mul_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 32 * c0)
        have h' : c / (32 * c0) * (32 * c0) = c := div_mul_cancel₀ c hne
        rw [h'] at h
        linarith
      have h2c0 : 2 * c0 * (16 * (Real.log L) ^ 2) ≤ 2 * c0 * (Real.log (T' + 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left h16 (by positivity)
      nlinarith [hc32, h2c0]
    have h : c / (2 * (Real.log (T' + 2)) ^ 2) ≤ c0 := by
      have hdenpos : (0 : ℝ) < 2 * (Real.log (T' + 2)) ^ 2 := by
        have := Real.log_pos (by linarith : (1 : ℝ) < T' + 2)
        positivity
      rw [div_le_iff₀ hdenpos]
      nlinarith [hlog2]
    rw [hσeq]
    linarith
  set c' : ℝ := 1 + 1 / L with hc'def
  have hc'1 : 1 < c' := by
    rw [hc'def]
    have h : 0 < 1 / L := div_pos one_pos hLpos
    linarith
  have hc'2 : c' ≤ 2 := by
    rw [hc'def]
    have h : 1 / L ≤ 1 := by
      rw [div_le_one hLpos]
      linarith
    linarith
  have hσc : σ₀ ≤ c' := by
    rw [hσeq, hc'def]
    linarith
  -- zero-freeness of the rectangle at the good height
  have hZF : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c' → |s.im| ≤ T' → s ≠ 1 →
      riemannZeta s ≠ 0 := by
    intro s h1 h2 h3 h4
    refine zf_rect237 hc (by linarith : -1 < T') hcT hc0 hc'2 hZFR hSmall ?_ ?_ h2 h3 h4
    · rw [← hσdef]
      exact h1
    · linarith
  -- the vertical segment is zero-free
  have hseg : ∀ t : ℝ, |t| ≤ T' →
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
  have hlineT' := hline σ₀ T' hσhalf hσlower hσupper hσlt1 hT'3 hseg hsepT'
  have hvert := integral_norm_perronIntegrand_le237 hT'3 hX1 hσhalf hσlt1 hlineT' hseg
  have hvertKv : (∫ t in (-T')..T',
      ‖perronIntegrand178 X ((σ₀ : ℝ) + (t : ℂ) * Complex.I)‖) ≤ Kv * (X : ℝ) / L ^ 2 := by
    refine hvert.trans ?_
    have h := hXv X hXv' T' hT'1 hT'2
    simpa [← hσdef, ← hLdef] using h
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
  have hHbound : (c' - σ₀) * (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / T'
      ≤ X / L ^ 2 := by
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
    have hT'ge : height199 X ≤ T' := hT'1
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < T')]
    have hXL : 150 * Ch * (Real.log L) ^ 2 ≤ L ^ 2 := hXl X hXl'
    have hstep : (c' - σ₀) * (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2)
        ≤ L ^ 2 * (X : ℝ) := by
      refine key.trans ?_
      have h0 : (0 : ℝ) ≤ (X : ℝ) := hXposR.le
      nlinarith [hXL, hXposR.le]
    calc (c' - σ₀) * (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2)
        ≤ L ^ 2 * (X : ℝ) := hstep
      _ ≤ X / L ^ 2 * T' := by
          rw [div_mul_eq_mul_div]
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 2)]
          have hT4' : L ^ 4 ≤ T' := by rw [← hT4]; exact hT'1
          nlinarith [hT4', hXposR.le]
  have hhoriz : ∀ t : ℝ, |t| = T' →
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
    have htval : t = T' ∨ t = -T' := by
      have := ht
      rw [abs_eq (le_of_lt hT'pos)] at this
      exact this
    have hpoint : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 →
        ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ Ch * (Real.log (T + 2)) ^ 2 := by
      intro σ h1 h2
      rcases htval with htT | htT
      · rw [htT]
        exact hT'bound σ h1 h2
      · rw [htT]
        have hs1 : ((σ : ℂ) + (T' : ℂ) * Complex.I) ≠ 1 := by
          intro h
          have h' := congrArg Complex.im h
          simp at h'
          linarith
        have hconj := norm_logDeriv_riemannZeta_conj237 hs1
        have harg : (starRingEnd ℂ) (((σ : ℂ) + (T' : ℂ) * Complex.I))
            = ((σ : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I) := by
          apply Complex.ext <;> simp
        rw [harg] at hconj
        rw [hconj]
        exact hT'bound σ h1 h2
    exact (horizontal_integral_bound_goodHeight237 hpoint hX1 hT3 hT'1 ht hc'2 hσhalf hσc
      hζt).trans hHbound
  have htop : (∫ σ in σ₀..c',
      ‖perronIntegrand178 X ((σ : ℂ) + (T' : ℂ) * Complex.I)‖) ≤ X / L ^ 2 := by
    have h := hhoriz T' (by rw [abs_of_pos hT'pos])
    simpa using h
  have hbot : (∫ σ in σ₀..c',
      ‖perronIntegrand178 X ((σ : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)‖) ≤ X / L ^ 2 := by
    have h := hhoriz (-T') (by rw [abs_neg, abs_of_pos hT'pos])
    simpa using h
  -- the Perron formula and the rectangle identity
  have hperr := perron_corrected179 (X := X) (T := T') hX3 (by linarith : 2 ≤ T')
  have hperr' : ‖(((psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 : ℝ)) : ℂ)
      - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ t in (-T')..T',
        perronIntegrand178 X (((c' : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T') := by
    simpa [hc'def, hLdef] using hperr
  have hedge := norm_perron_edge179 (X := X) (σ₀ := σ₀) (c := c') (T := T')
    hX3 hT'pos hσpos hσlt1 hc'1 hZF
  have hnormsum : ‖(((psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 : ℝ)) : ℂ)
        - (X : ℂ)‖
      ≤ 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T')
        + (2 * Real.pi)⁻¹ *
          ((∫ t in (-T')..T',
              ‖perronIntegrand178 X ((σ₀ : ℝ) + (t : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c',
              ‖perronIntegrand178 X ((σ : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c',
              ‖perronIntegrand178 X ((σ : ℂ) + (T' : ℂ) * Complex.I)‖)) := by
    have hsplit : (((psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 : ℝ)) : ℂ)
          - (X : ℂ)
        = ((((psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 : ℝ)) : ℂ)
            - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
              (∫ t in (-T')..T', perronIntegrand178 X ((c' : ℂ) + (t : ℂ) * Complex.I)))
          + ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
              (∫ t in (-T')..T', perronIntegrand178 X ((c' : ℂ) + (t : ℂ) * Complex.I))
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
    have hp : 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T') ≤ 800 * ((X : ℝ) / L ^ 2) := by
      have h1 := perron_term_balance199 hX3
      have hle : 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T')
          ≤ 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact div_le_div_of_nonneg_left (by positivity) (by rw [hTdef]; linarith) hT'1
      have e1 : 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T)
          = 200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / height199 X := by
        rw [hTdef]
        ring
      have e2 : 800 * ((X : ℝ) / L ^ 2)
          = 800 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by rw [hLdef]
      rw [e1] at hle
      rw [e2]
      exact hle.trans h1
    have hsum : (∫ t in (-T')..T',
          ‖perronIntegrand178 X ((σ₀ : ℝ) + (t : ℂ) * Complex.I)‖)
        + (∫ σ in σ₀..c', ‖perronIntegrand178 X ((σ : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)‖)
        + (∫ σ in σ₀..c', ‖perronIntegrand178 X ((σ : ℂ) + (T' : ℂ) * Complex.I)‖)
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

/-- **Corollary: `hSmall` is discharged.** `SmallStripZeroFree200` holds for an
explicit `c0 > 0` (`Phase237SmallStrip.exists_smallStripZeroFree200_small237`), so
the ψ-rate follows from `hV`, `hH` and the separation input alone. -/
theorem psiRate173_of_corrected237_smallStrip {Cv Ch : ℝ}
    (hV : VerticalLogDerivBoundCorrected236 Cv) (hH : HorizontalEdgeBoundGoodHeight235 Ch)
    (hSep : EventuallySeparated237) :
    psiRate173 := by
  obtain ⟨c0, hc0, hSmall⟩ := exists_smallStripZeroFree200_small237
  exact psiRate173_of_corrected237 hc0 hV hSmall hH hSep

end Phase237

end

end ProofGen.Erdos479
