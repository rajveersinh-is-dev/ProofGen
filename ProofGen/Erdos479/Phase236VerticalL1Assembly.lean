module

public import ProofGen.Erdos479.Phase235VerticalL1
public import ProofGen.Erdos479.Phase200PsiRateWired
public import ProofGen.Erdos479.Phase199PsiRateAssembly

/-!
# Erdős Problem 479: Phase 236 (L1 assembly) — the corrected vertical `L¹` bound for `‖ζ'/ζ‖`

## Goal

Phase 235 proved every ingredient of the corrected vertical `L¹` bound except

1. the arithmetic summation of the zero-sum bound into
   `zeroSumConst235 c · T · log²(T+2)`, and
2. the Perron assembly turning it into the corrected integral bound with
   `σ₀(T) = 1 − c/(2 log²(T+2))`, `σ₀ ≥ 1/2`.

This file closes both, and proves the corrected named input

`VerticalLogDerivBoundCorrected236 Cv`:

there is `c > 0` such that

* (Phase 197 zero-free region) `ζ s ≠ 0` for `|Im s| ≥ 2` and
  `Re s ≥ 1 − c/(log(|Im s|+2))²`;
* (corrected vertical integral) for `3 ≤ T`, `σ₀` in the Perron band
  `1 − c/(2 log²(T+2)) ≤ σ₀ ≤ 1 − c/(4 log²(T+2))`, a zero-free segment `σ₀ + it`,
  `|t| ≤ T`, and the separation condition `StripSeparation236 c σ₀ T` (the distance
  of `σ₀` from the real parts of the zeros with `|Im ρ| ≤ 2T` is at least
  `c/(2 log²(T+2))`),
  `∫_{−T}^{T} ‖ζ'/ζ(σ₀+it)‖ dt ≤ Cv · T · log²(T+2)`.

The range restriction `σ₀ < 1` is forced: Phase 234 showed that the Phase-199 form
(which allowed `σ₀ ≤ 2`) is false on `(1,2]` because of the pole `1/(s−1)`.  The
upper band edge `σ₀ ≤ 1 − c/(4 log²(T+2))` is what keeps the pole term `O(log T)`:
`∫ ‖(s−1)⁻¹‖ ≤ 2 log(2T/(1−σ₀) + 2)`, which diverges as `σ₀ → 1⁻`.  The band is the
one used by the Perron contour: `σ₀(T) = 1 − c/(2 log²(T+2))` (`sigma199`, Phase 199)
is its lower edge, and the upper edge is that line shifted at most twice as far
from `1`.

## Main result

`exists_verticalLogDerivBoundCorrected236 : ∃ Cv, 0 ≤ Cv ∧ VerticalLogDerivBoundCorrected236 Cv`
(unconditional: the zero-free region is Phase 197's, and the integral bound is proved
here for every `c > 0`).

## Proof outline

* **Per-zero integrals** (Phase 235): near zeros (`|Im ρ| ≤ 2T`, separated) pay
  `zeroTermLogConst235 c · log(T+2) + 2T/‖ρ‖`; far zeros (`|Im ρ| > 2T`) pay
  `4T(T+1)/Im ρ²` from the pairing identity `1/(s−ρ)+1/ρ = s/((s−ρ)ρ)`.
* **Summation** (`tsum_zeroTermBound236_le`): the near weighted sums are bounded by the
  Phase 234 sums `weightedZeroCount234`, `weightedInvNormPartial234`, the far tail by
  `weightedNormSqTail234`; the constants are chosen so the total is exactly
  `zeroSumConst235 c · T · log²(T+2)`.
* **Zero-sum term** (`integral_norm_tsum_zeroTerm_le236`): under separation the zero
  sum `‖Σ_ρ w(ρ)(1/(s-ρ) + 1/ρ)‖` is interval integrable (`continuousOn_tsum` with the
  dominating `zeroLineBound235`) with integral `≤ zeroSumConst235 c · T · log²(T+2)`
  (Tonelli `integral_tsum_norm_zeroTerm235` + the summation above).  This discharges
  Phase 198's named `ZeroSumIntegralHyp198` in the separated band.
* **Perron assembly** (`exists_integral_norm_logDeriv_le236`): Phase 195's Hadamard
  decomposition of `ζ'/ζ` plus the zero-sum term, the digamma integral bound
  (`integral_norm_digamma_segment198`), the elementary integrals
  `∫ ‖1/s‖ ≤ 10 log(T+2)` (`integral_inv_norm_add_mul_I_le198`) and the pole integral
  `∫ ‖1/(s−1)‖ ≤ (2 log(8/c + 2) + 6) · T · log²(T+2)`
  (`integral_inv_norm_sub_one_le236`, the Perron band).
* **Headline** (`exists_verticalLogDerivBoundCorrected236`): Phase 197's zero-free
  region (`exists_riemannZeta_ne_zero_log_sq197`) plus the assembly.

Erdős 479 remains open.  No `sorry`/`admit`/`native_decide`/axioms are used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics MeasureTheory
open scoped Topology ArithmeticFunction

noncomputable section

/-! ## 1. The corrected named input -/

/-- **Separation side condition (Phase 236).** `σ₀` is at distance at least
`c/(2 log²(T+2))` from the real part of every nontrivial zero with `|Im ρ| ≤ 2T`.

This is the only extra hypothesis of the corrected vertical integral bound: it is
needed because the per-zero integral `∫ ‖1/(s−ρ) + 1/ρ‖` degenerates when `σ₀` hits
`Re ρ`.  In the Phase 200 application it follows from `SmallStripZeroFree200` for the
finitely many zeros with `|Im| ≤ 2` and from the zero-free region above height `2`. -/
def StripSeparation236 (c σ₀ T : ℝ) : Prop :=
  ∀ ρ : Zero190, |(ρ : ℂ).im| ≤ 2 * T →
    c / (2 * (Real.log (T + 2)) ^ 2) ≤ |σ₀ - (ρ : ℂ).re|

/-- **Corrected named input (Phase 236).** There is `c > 0` with the Phase 197
zero-free region and the vertical integral bound for `‖ζ'/ζ‖` on the shifted line,
restricted to the Perron band
`1 − c/(2 log²(T+2)) ≤ σ₀ ≤ 1 − c/(4 log²(T+2))` and with the separation condition
`StripSeparation236`.

The band upper edge is what makes the pole term `O(log T)`: on the segment
`1 − σ₀ ≥ c/(4 log²(T+2))`, so
`∫_{−T}^{T} ‖(s−1)⁻¹‖ dt ≤ 2 log(2T/(1−σ₀) + 2) ≤ (2 log(8/c + 2) + 6) · log(T+2)`
(`integral_inv_norm_sub_one_le236`).  Without an upper bound on `σ₀` (allowing
`σ₀ → 1⁻`) the pole integral diverges like `asinh(T/(1−σ₀))`, so the statement
would be false for fixed `T` (Phase 234: the Phase-199 form with `σ₀ ≤ 2` is false
on `(1, 2]`).

The band is exactly the one used by the Perron contour of Phases 199/200: the
contour line is `σ₀(T) = 1 − c/(2 log²(T+2))` (`sigma199`, the lower edge), and the
upper edge `1 − c/(4 log²(T+2))` is the contour shifted at most twice as far from
`1` (in particular `σ₀ < 1`). -/
def VerticalLogDerivBoundCorrected236 (Cv : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    (∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re → riemannZeta s ≠ 0) ∧
    (∀ (σ₀ T : ℝ), 1 / 2 ≤ σ₀ →
      1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ →
      σ₀ ≤ 1 - c / (4 * (Real.log (T + 2)) ^ 2) → σ₀ < 1 → 3 ≤ T →
      (∀ t : ℝ, |t| ≤ T → riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) →
      StripSeparation236 c σ₀ T →
      (∫ t in (-T)..T, ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ Cv * T * (Real.log (T + 2)) ^ 2)

/-! ## 2. Per-zero integral bounds and their summation

The zero sum in the Hadamard decomposition `ζ'/ζ = a + Σ_ρ w(ρ)(1/(s-ρ) + 1/ρ) - …`
is integrated with Tonelli (Phase 235) and then bounded termwise:

* near zeros `|Im ρ| ≤ 2T` (separated from `σ₀`) pay the Phase-235 per-zero bound
  `zeroTermLogConst235 c · log(T+2) + 2T/‖ρ‖`;
* far zeros `|Im ρ| > 2T` pay the pairing bound `4T(T+1)/Im ρ²`.

The weighted sums are exactly the Phase-234 counts, and the constants are chosen so
that the total is `zeroSumConst235 c · T · log²(T+2)`. -/

/-- The per-zero majorant of the zero-sum integral. -/
noncomputable def zeroTermBound236 (c T : ℝ) (ρ : Zero190) : ℝ :=
  if |(ρ : ℂ).im| ≤ 2 * T then
    (weight190 ρ : ℝ) *
      (zeroTermLogConst235 c * Real.log (T + 2) + 2 * T / ‖(ρ : ℂ)‖)
  else
    (weight190 ρ : ℝ) * (4 * T * (T + 1) / ((ρ : ℂ).im) ^ 2)

/-- Near-zero per-zero bound: the Phase-235 `integral_norm_zeroTerm_le235`, multiplied by
the (constant, nonnegative) multiplicity weight. -/
theorem integral_norm_weight_mul_zeroTerm_near_le236 (ρ : Zero190) {c σ₀ T : ℝ}
    (hc : 0 < c) (hT : 3 ≤ T)
    (hsep : c / (2 * (Real.log (T + 2)) ^ 2) ≤ |σ₀ - (ρ : ℂ).re|)
    (hγ : |(ρ : ℂ).im| ≤ 2 * T) :
    (∫ t in (-T)..T,
        ‖(weight190 ρ : ℂ) *
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      ≤ (weight190 ρ : ℝ) *
          (zeroTermLogConst235 c * Real.log (T + 2) + 2 * T / ‖(ρ : ℂ)‖) := by
  have hδpos : 0 < c / (2 * (Real.log (T + 2)) ^ 2) :=
    div_pos hc (by
      have h := Real.log_pos (by linarith : (1 : ℝ) < T + 2)
      positivity)
  have hd : σ₀ ≠ (ρ : ℂ).re := by
    intro h
    rw [h, sub_self, abs_zero] at hsep
    linarith
  have hne : ∀ t : ℝ, ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ) ≠ 0 := by
    intro t h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one,
      Complex.zero_re] at hre
    exact hd (sub_eq_zero.mp (by simpa using hre))
  have hcont : Continuous fun t : ℝ =>
      ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖ := by
    apply Continuous.norm
    exact (continuous_const.div (by fun_prop) hne).add continuous_const
  have hnorm : ∀ t : ℝ,
      ‖(weight190 ρ : ℂ) *
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        = (weight190 ρ : ℝ) *
          ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖ := by
    intro t
    rw [norm_mul, Complex.norm_natCast]
  simp only [hnorm]
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_norm_zeroTerm_le235 ρ hc hT hsep hγ)
    (Nat.cast_nonneg _)

/-- Far-zero per-zero bound: for `|Im ρ| > 2T ≥ 2`, the pairing identity
`1/(s-ρ) + 1/ρ = s/((s-ρ)ρ)` gives `‖…‖ ≤ 2(T+1)/Im ρ²` on `|t| ≤ T`, hence
`∫ ≤ 4T(T+1)/Im ρ²`. -/
theorem integral_norm_weight_mul_zeroTerm_far_le236 (ρ : Zero190) {σ₀ T : ℝ}
    (hσhalf : 1 / 2 ≤ σ₀) (hσ1 : σ₀ ≤ 1) (hT : 1 ≤ T)
    (hγ : 2 * T < |(ρ : ℂ).im|) :
    (∫ t in (-T)..T,
        ‖(weight190 ρ : ℂ) *
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      ≤ (weight190 ρ : ℝ) * (4 * T * (T + 1) / ((ρ : ℂ).im) ^ 2) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hγ0 : (0 : ℝ) < |(ρ : ℂ).im| := by linarith
  have hγsq0 : (0 : ℝ) < ((ρ : ℂ).im) ^ 2 := by
    rw [show ((ρ : ℂ).im) ^ 2 = |(ρ : ℂ).im| ^ 2 by rw [sq_abs]]
    positivity
  have hρ0 : (ρ : ℂ) ≠ 0 := zero190_ne_zero ρ
  have hpt : ∀ t ∈ Set.Icc (-T) T,
      ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖
        ≤ 2 * (T + 1) / ((ρ : ℂ).im) ^ 2 := by
    intro t ht
    have htabs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    have hne : ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ) ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, Complex.zero_im] at him
      have him' : t - (ρ : ℂ).im = 0 := by simpa using him
      have htγ : t = (ρ : ℂ).im := by linarith
      have h2 : |t| = |(ρ : ℂ).im| := by rw [htγ]
      linarith
    have hident : 1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)
        = ((σ₀ : ℂ) + (t : ℂ) * Complex.I)
          / ((((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) * (ρ : ℂ)) := by
      field_simp
      ring
    rw [hident, norm_div, norm_mul]
    have hs : ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ T + 1 := by
      have hre : |(((σ₀ : ℂ) + (t : ℂ) * Complex.I)).re| ≤ 1 := by
        have h1 : (((σ₀ : ℂ) + (t : ℂ) * Complex.I)).re = σ₀ := by simp
        rw [h1, abs_of_nonneg (by linarith)]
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
    have hdist : |(ρ : ℂ).im| - T
        ≤ ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ := by
      have h1 : |(ρ : ℂ).im| - |t| ≤ |t - (ρ : ℂ).im| := by
        simpa only [abs_sub_comm] using abs_sub_abs_le_abs_sub ((ρ : ℂ).im) t
      have h2 : ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)
          = ((σ₀ - (ρ : ℂ).re : ℝ) : ℂ) + ((t - (ρ : ℂ).im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;>
          simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]
      have h4 : |t - (ρ : ℂ).im| ≤
          Real.sqrt ((σ₀ - (ρ : ℂ).re) ^ 2 + (t - (ρ : ℂ).im) ^ 2) := by
        calc |t - (ρ : ℂ).im| = Real.sqrt ((t - (ρ : ℂ).im) ^ 2) := by
              rw [Real.sqrt_sq_eq_abs]
          _ ≤ Real.sqrt ((σ₀ - (ρ : ℂ).re) ^ 2 + (t - (ρ : ℂ).im) ^ 2) := by
              apply Real.sqrt_le_sqrt
              linarith [sq_nonneg (σ₀ - (ρ : ℂ).re)]
      rw [h2, Complex.norm_add_mul_I]
      linarith [h1.trans h4]
    have hnormρ : |(ρ : ℂ).im| ≤ ‖(ρ : ℂ)‖ := Complex.abs_im_le_norm _
    have hden : ((ρ : ℂ).im) ^ 2 / 2
        ≤ ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖ := by
      have h1 : |(ρ : ℂ).im| / 2 ≤ |(ρ : ℂ).im| - T := by linarith
      calc ((ρ : ℂ).im) ^ 2 / 2 = (|(ρ : ℂ).im| / 2) * |(ρ : ℂ).im| := by
            rw [← sq_abs]; ring
        _ ≤ (|(ρ : ℂ).im| - T) * |(ρ : ℂ).im| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖ :=
            mul_le_mul hdist hnormρ (abs_nonneg _) (norm_nonneg _)
    have hDpos : (0 : ℝ) < ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖ :=
      lt_of_lt_of_le (by positivity) hden
    have hhalfpos : (0 : ℝ) < ((ρ : ℂ).im) ^ 2 / 2 := by positivity
    have hstep : ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
          / (‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖)
        ≤ 2 * (T + 1) / ((ρ : ℂ).im) ^ 2 := by
      have h1 : ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
            / (‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖)
          ≤ (T + 1)
            / (‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖) :=
        div_le_div_of_nonneg_right hs hDpos.le
      have h2 : (T + 1)
            / (‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖)
          ≤ (T + 1) / (((ρ : ℂ).im) ^ 2 / 2) :=
        div_le_div_of_nonneg_left (by linarith) hhalfpos hden
      have h3 : (T + 1) / (((ρ : ℂ).im) ^ 2 / 2) = 2 * (T + 1) / ((ρ : ℂ).im) ^ 2 := by
        field_simp
      linarith [h1.trans h2, h3.le, h3.ge]
    exact hstep
  have hcont : ContinuousOn (fun t : ℝ =>
      ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖)
      (Set.uIcc (-T) T) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
    have htabs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.norm
    apply ContinuousAt.add
    · exact ContinuousAt.div continuousAt_const (by fun_prop) (by
        intro h
        have him := congrArg Complex.im h
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, Complex.zero_im] at him
        have him' : t - (ρ : ℂ).im = 0 := by simpa using him
        have h2 : |t| = |(ρ : ℂ).im| := by rw [show t = (ρ : ℂ).im by linarith]
        linarith)
    · exact continuousAt_const
  have hInt : IntervalIntegrable (fun t : ℝ =>
      ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖) volume (-T) T :=
    hcont.intervalIntegrable
  have hIntc : IntervalIntegrable (fun _ : ℝ => 2 * (T + 1) / ((ρ : ℂ).im) ^ 2)
      volume (-T) T := intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on (by linarith : (-T) ≤ T) hInt hIntc hpt
  have hconst : (∫ _t in (-T)..T, 2 * (T + 1) / ((ρ : ℂ).im) ^ 2)
      = 2 * T * (2 * (T + 1) / ((ρ : ℂ).im) ^ 2) := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hconst] at hmono
  have hnorm : ∀ t : ℝ,
      ‖(weight190 ρ : ℂ) *
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        = (weight190 ρ : ℝ) *
          ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖ := by
    intro t
    rw [norm_mul, Complex.norm_natCast]
  simp only [hnorm]
  rw [intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc (∫ t in (-T)..T,
        ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)‖)
      ≤ 2 * T * (2 * (T + 1) / ((ρ : ℂ).im) ^ 2) := hmono
    _ = 4 * T * (T + 1) / ((ρ : ℂ).im) ^ 2 := by
        field_simp
        ring

/-- Per-zero integral bound by `zeroTermBound236`. -/
theorem integral_norm_weight_mul_zeroTerm_le236 (ρ : Zero190) {c σ₀ T : ℝ}
    (hc : 0 < c) (hT : 3 ≤ T) (hσhalf : 1 / 2 ≤ σ₀) (hσ1 : σ₀ < 1)
    (hsep : StripSeparation236 c σ₀ T) :
    (∫ t in (-T)..T,
        ‖(weight190 ρ : ℂ) *
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      ≤ zeroTermBound236 c T ρ := by
  by_cases hγ : |(ρ : ℂ).im| ≤ 2 * T
  · rw [zeroTermBound236, ite_eq_left hγ]
    exact integral_norm_weight_mul_zeroTerm_near_le236 ρ hc hT (hsep ρ hγ) hγ
  · rw [zeroTermBound236, ite_eq_right hγ]
    push Not at hγ
    exact integral_norm_weight_mul_zeroTerm_far_le236 ρ hσhalf hσ1.le (by linarith) hγ

/-- A `tsum` supported on the zeros with `|Im ρ| ≤ R` is the finite sum over them. -/
theorem tsum_ite_im_le_eq_sum236 {R : ℝ} {f : Zero190 → ℝ} :
    ∑' ρ : Zero190, (if |(ρ : ℂ).im| ≤ R then f ρ else 0)
      = ∑ ρ ∈ (finite_zeroSubtype235 R).toFinset, f ρ := by
  rw [tsum_eq_sum (s := (finite_zeroSubtype235 R).toFinset) (fun ρ hρ => by
    rw [ite_eq_right]
    intro h
    exact hρ ((finite_zeroSubtype235 R).mem_toFinset.mpr h))]
  exact Finset.sum_congr rfl fun ρ hρ => by
    rw [ite_eq_left (show |(ρ : ℂ).im| ≤ R from (finite_zeroSubtype235 R).mem_toFinset.mp hρ)]

/-- Summability of the per-zero majorant. -/
theorem summable_zeroTermBound236 {c T : ℝ} (_hc : 0 < c) (hT : 3 ≤ T) :
    Summable (zeroTermBound236 c T) := by
  have hT1 : 1 ≤ T := by linarith
  have hR : (0 : ℝ) ≤ 2 * T := by linarith
  have h1 := summable_if_near_weight235 (R := 2 * T) hR
  have h2 := summable_if_near_weight_div_norm235 (R := 2 * T) hR
  have h3 := summable_weight_div_im_sq235 hT1
  have hsum : Summable fun ρ : Zero190 =>
      (zeroTermLogConst235 c * Real.log (T + 2)) *
        (if |(ρ : ℂ).im| ≤ 2 * T then (weight190 ρ : ℝ) else 0)
      + (2 * T) * (if |(ρ : ℂ).im| ≤ 2 * T then (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0)
      + (4 * T * (T + 1)) *
        (if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0) := by
    refine Summable.add (Summable.add ?_ ?_) ?_
    · simpa using h1.mul_left (zeroTermLogConst235 c * Real.log (T + 2))
    · simpa using h2.mul_left (2 * T)
    · simpa using h3.mul_left (4 * T * (T + 1))
  refine hsum.congr fun ρ => ?_
  unfold zeroTermBound236
  by_cases h : |(ρ : ℂ).im| ≤ 2 * T
  · simp only [ite_eq_left h, ite_eq_right (by linarith : ¬ 2 * T < |(ρ : ℂ).im|)]
    ring
  · simp only [ite_eq_right h, ite_eq_left (by linarith : 2 * T < |(ρ : ℂ).im|)]
    ring

/-- **The zero-sum arithmetic.** For `c > 0` and `T ≥ 3`,
`Σ_ρ ∫_{−T}^{T} ‖w(ρ)(1/(s-ρ) + 1/ρ)‖ ≤ zeroSumConst235 c · T · log²(T+2)`.

Near zeros: the Phase-235 per-zero bound summed against the Phase-234 weighted count
and weighted `1/‖ρ‖` sum; far zeros: the `1/Im ρ²` tail. -/
theorem tsum_zeroTermBound236_le {c T : ℝ} (hc : 0 < c) (hT : 3 ≤ T) :
    ∑' ρ : Zero190, zeroTermBound236 c T ρ
      ≤ zeroSumConst235 c * T * (Real.log (T + 2)) ^ 2 := by
  have hT1 : 1 ≤ T := by linarith
  have hL1 : 1 ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hL0 : (0 : ℝ) < Real.log (T + 2) := by linarith
  have hC0 : (0 : ℝ) ≤ 6 * (Real.log 6 + 1) * divisorCountConst191 := by
    have h6 : (0 : ℝ) ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    have hD := divisorCountConst191_nonneg
    positivity
  have hR1 : (1 : ℝ) ≤ 2 * T := by linarith
  have hlog2 : Real.log (2 * T + 2) ≤ 2 * Real.log (T + 2) := by
    have harg' : (0 : ℝ) < 2 * T + 2 := by linarith
    have hsq : 2 * T + 2 ≤ (T + 2) ^ 2 := by nlinarith
    calc Real.log (2 * T + 2) ≤ Real.log ((T + 2) ^ 2) := Real.log_le_log harg' hsq
      _ = 2 * Real.log (T + 2) := by rw [Real.log_pow]; push_cast; ring
  have hlog20 : (0 : ℝ) ≤ Real.log (2 * T + 2) := Real.log_nonneg (by linarith)
  -- (1) near weighted count
  have hS1 : (∑' ρ : Zero190, if |(ρ : ℂ).im| ≤ 2 * T then (weight190 ρ : ℝ) else 0)
      ≤ 8 * zeroCountConst235 * T * Real.log (T + 2) := by
    rw [tsum_ite_im_le_eq_sum236]
    refine (sum_weight_le_weightedZeroCount235 (2 * T)).trans ?_
    refine (weightedZeroCount234_le (2 * T) hR1).trans ?_
    have harg : 2 * T + 2 ≤ 4 * T := by linarith
    have hstep : 6 * (Real.log 6 + 1) * divisorCountConst191 * (2 * T + 2)
        ≤ 6 * (Real.log 6 + 1) * divisorCountConst191 * (4 * T) :=
      mul_le_mul_of_nonneg_left harg hC0
    calc 6 * (Real.log 6 + 1) * divisorCountConst191 * (2 * T + 2) * Real.log (2 * T + 2)
        ≤ (6 * (Real.log 6 + 1) * divisorCountConst191 * (4 * T)) * (2 * Real.log (T + 2)) :=
          mul_le_mul hstep hlog2 hlog20 (by positivity)
      _ = 8 * zeroCountConst235 * T * Real.log (T + 2) := by
          unfold zeroCountConst235
          ring
  -- (2) near weighted `1/‖ρ‖`
  have hS2 : (∑' ρ : Zero190,
        if |(ρ : ℂ).im| ≤ 2 * T then (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0)
      ≤ 4 * invNormConst234 * (Real.log (T + 2)) ^ 2 := by
    rw [tsum_ite_im_le_eq_sum236]
    refine (sum_weight_div_norm_le_weightedInvNormPartial235 (2 * T)).trans ?_
    refine (weightedInvNormPartial234_le (2 * T) hR1).trans ?_
    have hsq : (Real.log (2 * T + 2)) ^ 2 ≤ (2 * Real.log (T + 2)) ^ 2 :=
      pow_le_pow_left₀ hlog20 hlog2 2
    have hI := invNormConst234_nonneg
    calc invNormConst234 * (Real.log (2 * T + 2)) ^ 2
        ≤ invNormConst234 * (2 * Real.log (T + 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hI
      _ = 4 * invNormConst234 * (Real.log (T + 2)) ^ 2 := by ring
  -- (3) far tail
  have hS3 : (∑' ρ : Zero190,
        if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0)
      ≤ 70 * zeroCountConst235 * (Real.log (T + 2) + 1) / T := by
    refine (sum_weight_div_im_sq_le235 hT1).trans ?_
    have htail := weightedNormSqTail234_le hT1
    calc (5 / 4) * weightedNormSqTail234 T
        ≤ (5 / 4) * (56 * (6 * (Real.log 6 + 1) * divisorCountConst191)
            * (Real.log (T + 2) + 1) / T) :=
          mul_le_mul_of_nonneg_left htail (by norm_num)
      _ = 70 * zeroCountConst235 * (Real.log (T + 2) + 1) / T := by
          unfold zeroCountConst235
          ring
  -- decomposition of the majorant
  have hA1 : Summable fun ρ : Zero190 =>
      (zeroTermLogConst235 c * Real.log (T + 2)) *
        (if |(ρ : ℂ).im| ≤ 2 * T then (weight190 ρ : ℝ) else 0) :=
    (summable_if_near_weight235 (R := 2 * T) (by linarith)).mul_left _
  have hA2 : Summable fun ρ : Zero190 =>
      (2 * T) * (if |(ρ : ℂ).im| ≤ 2 * T then (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0) :=
    (summable_if_near_weight_div_norm235 (R := 2 * T) (by linarith)).mul_left _
  have hA3 : Summable fun ρ : Zero190 =>
      (4 * T * (T + 1)) *
        (if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0) :=
    (summable_weight_div_im_sq235 hT1).mul_left _
  have hdecomp : ∑' ρ : Zero190, zeroTermBound236 c T ρ
      = (zeroTermLogConst235 c * Real.log (T + 2))
          * (∑' ρ : Zero190, if |(ρ : ℂ).im| ≤ 2 * T then (weight190 ρ : ℝ) else 0)
        + (2 * T) * (∑' ρ : Zero190,
            if |(ρ : ℂ).im| ≤ 2 * T then (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0)
        + (4 * T * (T + 1)) * (∑' ρ : Zero190,
            if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0) := by
    rw [show zeroTermBound236 c T = fun ρ : Zero190 =>
        (zeroTermLogConst235 c * Real.log (T + 2)) *
          (if |(ρ : ℂ).im| ≤ 2 * T then (weight190 ρ : ℝ) else 0)
        + ((2 * T) * (if |(ρ : ℂ).im| ≤ 2 * T then (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0)
          + (4 * T * (T + 1)) *
            (if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0)) from ?_]
    · rw [hA1.tsum_add (hA2.add hA3), hA2.tsum_add hA3, tsum_mul_left, tsum_mul_left,
        tsum_mul_left]
      ring
    · funext ρ
      unfold zeroTermBound236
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
        * (∑' ρ : Zero190, if |(ρ : ℂ).im| ≤ 2 * T then (weight190 ρ : ℝ) else 0)
      ≤ 8 * zeroTermLogConst235 c * zeroCountConst235 * T * (Real.log (T + 2)) ^ 2 := by
    calc (zeroTermLogConst235 c * Real.log (T + 2))
          * (∑' ρ : Zero190, if |(ρ : ℂ).im| ≤ 2 * T then (weight190 ρ : ℝ) else 0)
        ≤ (zeroTermLogConst235 c * Real.log (T + 2))
            * (8 * zeroCountConst235 * T * Real.log (T + 2)) :=
          mul_le_mul_of_nonneg_left hS1 hK1
      _ = 8 * zeroTermLogConst235 c * zeroCountConst235 * T * (Real.log (T + 2)) ^ 2 := by
          ring
  have h2 : (2 * T) * (∑' ρ : Zero190,
        if |(ρ : ℂ).im| ≤ 2 * T then (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0)
      ≤ 8 * invNormConst234 * T * (Real.log (T + 2)) ^ 2 := by
    calc (2 * T) * (∑' ρ : Zero190,
          if |(ρ : ℂ).im| ≤ 2 * T then (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0)
        ≤ (2 * T) * (4 * invNormConst234 * (Real.log (T + 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left hS2 hK2
      _ = 8 * invNormConst234 * T * (Real.log (T + 2)) ^ 2 := by ring
  have h4 : (4 * T * (T + 1)) * (70 * zeroCountConst235 * (Real.log (T + 2) + 1) / T)
      ≤ 1120 * zeroCountConst235 * T * (Real.log (T + 2)) ^ 2 := by
    have hT1le : T + 1 ≤ 2 * T := by linarith
    have hLle : Real.log (T + 2) + 1 ≤ 2 * Real.log (T + 2) := by linarith
    rw [show (4 * T * (T + 1)) * (70 * zeroCountConst235 * (Real.log (T + 2) + 1) / T)
        = 280 * zeroCountConst235 * ((T + 1) * (Real.log (T + 2) + 1)) by
      field_simp
      ring]
    have hstep : (T + 1) * (Real.log (T + 2) + 1) ≤ (2 * T) * (2 * Real.log (T + 2)) :=
      mul_le_mul hT1le hLle (by linarith) (by linarith)
    have h280 : (0 : ℝ) ≤ 280 * zeroCountConst235 :=
      mul_nonneg (by norm_num) zeroCountConst235_nonneg
    have hlogsq : Real.log (T + 2) ≤ (Real.log (T + 2)) ^ 2 := by nlinarith
    have h1120 : (0 : ℝ) ≤ 1120 * zeroCountConst235 * T :=
      mul_nonneg (mul_nonneg (by norm_num) zeroCountConst235_nonneg) (by linarith)
    calc 280 * zeroCountConst235 * ((T + 1) * (Real.log (T + 2) + 1))
        ≤ 280 * zeroCountConst235 * ((2 * T) * (2 * Real.log (T + 2))) :=
          mul_le_mul_of_nonneg_left hstep h280
      _ = 1120 * zeroCountConst235 * T * Real.log (T + 2) := by ring
      _ ≤ 1120 * zeroCountConst235 * T * (Real.log (T + 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left hlogsq h1120
  have h3 : (4 * T * (T + 1)) * (∑' ρ : Zero190,
        if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0)
      ≤ 1120 * zeroCountConst235 * T * (Real.log (T + 2)) ^ 2 :=
    (mul_le_mul_of_nonneg_left hS3 hK3).trans h4
  have hfinal : (zeroTermLogConst235 c * Real.log (T + 2))
        * (∑' ρ : Zero190, if |(ρ : ℂ).im| ≤ 2 * T then (weight190 ρ : ℝ) else 0)
      + (2 * T) * (∑' ρ : Zero190,
          if |(ρ : ℂ).im| ≤ 2 * T then (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0)
      + (4 * T * (T + 1)) * (∑' ρ : Zero190,
          if 2 * T < |(ρ : ℂ).im| then (weight190 ρ : ℝ) / ((ρ : ℂ).im) ^ 2 else 0)
      ≤ zeroSumConst235 c * T * (Real.log (T + 2)) ^ 2 := by
    have hR : zeroSumConst235 c * T * (Real.log (T + 2)) ^ 2
        = 8 * zeroTermLogConst235 c * zeroCountConst235 * T * (Real.log (T + 2)) ^ 2
          + 8 * invNormConst234 * T * (Real.log (T + 2)) ^ 2
          + 1120 * zeroCountConst235 * T * (Real.log (T + 2)) ^ 2 := by
      unfold zeroSumConst235
      ring
    rw [hR]
    exact add_le_add (add_le_add h1 h2) h3
  exact hfinal

/-! ## 3. The pole integral in the Perron band

On the segment, `‖(s−1)⁻¹‖ = (√(d² + t²))⁻¹` with `d = 1 − σ₀`.  Phase 235's
elementary integral gives `2 log(2T/d + 2)`, and the band upper edge
`d ≥ c/(4 log²(T+2))` turns this into `O(log T)`.  Without it the pole integral
diverges like `asinh(T/d)` as `d → 0`. -/

/-- `∫_{−T}^{T} (√(d² + t²))⁻¹ dt ≤ 2 log(2T/d + 2)` for `d > 0`, `T ≥ 1`:
Phase 235's `integral_one_div_sqrt_sq_add_sq_le235` at centre `0`, in the form used
for the pole `1/(s−1)`. -/
theorem integral_inv_norm_add_mul_I_le236 {d T : ℝ} (hd : 0 < d) (hT : 1 ≤ T) :
    (∫ t in (-T)..T, ‖((d : ℂ) + (t : ℂ) * Complex.I)⁻¹‖)
      ≤ 2 * Real.log (2 * T / d + 2) := by
  have hfun : (fun t : ℝ => ‖((d : ℂ) + (t : ℂ) * Complex.I)⁻¹‖)
      = fun t : ℝ => (Real.sqrt (d ^ 2 + (t - 0) ^ 2))⁻¹ := by
    funext t
    rw [norm_inv, Complex.norm_add_mul_I]
    simp
  rw [hfun]
  simpa using integral_one_div_sqrt_sq_add_sq_le235 d T 0 hd hT

/-- **The pole integral in the Perron band.** For `c > 0`, `T ≥ 3` and
`c/(4 log²(T+2)) ≤ 1 − σ₀`:
`∫_{−T}^{T} ‖(σ₀ + it − 1)⁻¹‖ dt ≤ (2 log(8/c + 2) + 6) · T · log²(T+2)`. -/
theorem integral_inv_norm_sub_one_le236 {c σ₀ T : ℝ} (hc : 0 < c) (hT : 3 ≤ T)
    (hband : c / (4 * (Real.log (T + 2)) ^ 2) ≤ 1 - σ₀) :
    (∫ t in (-T)..T, ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹‖)
      ≤ (2 * Real.log (8 / c + 2) + 6) * T * (Real.log (T + 2)) ^ 2 := by
  have hT1 : 1 ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hL1 : 1 ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hL0 : (0 : ℝ) < Real.log (T + 2) := by linarith
  have hLsq0 : (0 : ℝ) < (Real.log (T + 2)) ^ 2 := by positivity
  have hd : (0 : ℝ) < 1 - σ₀ := lt_of_lt_of_le (by positivity) hband
  have hfun : (fun t : ℝ => ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹‖)
      = fun t : ℝ => ‖(((1 - σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)⁻¹‖ := by
    funext t
    have h1 : ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1
        = ((-(1 - σ₀) : ℝ) : ℂ) + (t : ℂ) * Complex.I := by push_cast; ring
    rw [h1, norm_inv, norm_inv]
    congr 1
    rw [Complex.norm_add_mul_I, Complex.norm_add_mul_I]
    congr 1
    ring
  rw [hfun]
  refine (integral_inv_norm_add_mul_I_le236 hd hT1).trans ?_
  have hstep : 2 * T / (1 - σ₀) + 2 ≤ (8 / c + 2) * T * (Real.log (T + 2)) ^ 2 := by
    have hδpos : (0 : ℝ) < c / (4 * (Real.log (T + 2)) ^ 2) := by positivity
    have h1 : 1 / (1 - σ₀) ≤ 4 * (Real.log (T + 2)) ^ 2 / c := by
      rw [show (4 * (Real.log (T + 2)) ^ 2 / c : ℝ)
          = (c / (4 * (Real.log (T + 2)) ^ 2))⁻¹ by field_simp]
      rw [show (1 : ℝ) / (1 - σ₀) = (1 - σ₀)⁻¹ from one_div _]
      exact (inv_le_inv₀ hd hδpos).mpr hband
    have h2 : 2 * T / (1 - σ₀) = 2 * T * (1 / (1 - σ₀)) := by ring
    have h3 : 2 * T * (1 / (1 - σ₀)) ≤ 2 * T * (4 * (Real.log (T + 2)) ^ 2 / c) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 2 * T * (4 * (Real.log (T + 2)) ^ 2 / c)
        = 8 * T * (Real.log (T + 2)) ^ 2 / c := by ring
    have h5 : 1 ≤ T * (Real.log (T + 2)) ^ 2 := by nlinarith
    have h6 : 8 * T * (Real.log (T + 2)) ^ 2 / c + 2
        ≤ (8 / c + 2) * T * (Real.log (T + 2)) ^ 2 := by
      have heq : (8 / c + 2) * T * (Real.log (T + 2)) ^ 2
          = 8 * T * (Real.log (T + 2)) ^ 2 / c + 2 * (T * (Real.log (T + 2)) ^ 2) := by
        field_simp
      rw [heq]
      linarith
    linarith
  have hlog : Real.log (2 * T / (1 - σ₀) + 2)
      ≤ Real.log (8 / c + 2) + 3 * Real.log (T + 2) := by
    have hc2 : (0 : ℝ) < 8 / c + 2 := by positivity
    calc Real.log (2 * T / (1 - σ₀) + 2)
        ≤ Real.log ((8 / c + 2) * T * (Real.log (T + 2)) ^ 2) :=
          Real.log_le_log (by positivity) hstep
      _ = Real.log (8 / c + 2) + Real.log T
            + Real.log ((Real.log (T + 2)) ^ 2) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul hc2.ne' hT0.ne']
      _ = Real.log (8 / c + 2) + Real.log T + 2 * Real.log (Real.log (T + 2)) := by
          rw [Real.log_pow]
          push_cast
          ring
      _ ≤ Real.log (8 / c + 2) + Real.log (T + 2) + 2 * Real.log (T + 2) := by
          have h1 : Real.log T ≤ Real.log (T + 2) := Real.log_le_log hT0 (by linarith)
          have h2 : Real.log (Real.log (T + 2)) ≤ Real.log (T + 2) := by
            have := Real.log_le_sub_one_of_pos hL0
            linarith
          linarith
      _ = Real.log (8 / c + 2) + 3 * Real.log (T + 2) := by ring
  have hlogA : (0 : ℝ) ≤ Real.log (8 / c + 2) := by
    apply Real.log_nonneg
    have h8 : (0 : ℝ) < 8 / c := by positivity
    linarith
  have hmain : 2 * Real.log (2 * T / (1 - σ₀) + 2)
      ≤ (2 * Real.log (8 / c + 2) + 6) * Real.log (T + 2) := by
    have h := mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : 2 * (Real.log (8 / c + 2) + 3 * Real.log (T + 2))
        ≤ (2 * Real.log (8 / c + 2) + 6) * Real.log (T + 2) := by
      have hkey : (2 * Real.log (8 / c + 2) + 6) * Real.log (T + 2)
          - 2 * (Real.log (8 / c + 2) + 3 * Real.log (T + 2))
          = 2 * Real.log (8 / c + 2) * (Real.log (T + 2) - 1) := by ring
      have h0 : 0 ≤ 2 * Real.log (8 / c + 2) * (Real.log (T + 2) - 1) :=
        mul_nonneg (mul_nonneg (by norm_num) hlogA) (by linarith)
      linarith
    linarith
  have hP0 : 0 ≤ 2 * Real.log (8 / c + 2) + 6 := by linarith
  calc 2 * Real.log (2 * T / (1 - σ₀) + 2)
      ≤ (2 * Real.log (8 / c + 2) + 6) * Real.log (T + 2) := hmain
    _ ≤ (2 * Real.log (8 / c + 2) + 6) * T * (Real.log (T + 2)) ^ 2 := by
        have hTL : Real.log (T + 2) ≤ T * (Real.log (T + 2)) ^ 2 := by nlinarith
        calc (2 * Real.log (8 / c + 2) + 6) * Real.log (T + 2)
            ≤ (2 * Real.log (8 / c + 2) + 6) * (T * (Real.log (T + 2)) ^ 2) :=
              mul_le_mul_of_nonneg_left hTL hP0
          _ = (2 * Real.log (8 / c + 2) + 6) * T * (Real.log (T + 2)) ^ 2 := by ring

/-! ## 4. The zero-sum term under separation: integrability and `O(T log² T)`

Phase 198's assembly needs the zero-sum term `‖Σ_ρ w(ρ)(1/(s-ρ) + 1/ρ)‖` to be
interval integrable with integral `O(T log² T)` (its named `ZeroSumIntegralHyp198`).
Here it is *proved*, under the separation condition: the summands are dominated by
the summable `zeroLineBound235`, so the series is continuous (`continuousOn_tsum`),
and the integral is bounded by Tonelli (`integral_tsum_norm_zeroTerm235`) plus the
zero-sum arithmetic (`tsum_zeroTermBound236_le`). -/

/-- On the segment `t ∈ [-T, T]`, `σ₀ + it` differs from every zero `ρ` when `σ₀` is
separated from the zeros with `|Im ρ| ≤ 2T` (near: real parts differ; far: the
imaginary parts differ because `|t| ≤ T < |Im ρ|/2`). -/
theorem sub_zero_ne_zero236 {c σ₀ T : ℝ} (hc : 0 < c) (hT : 3 ≤ T)
    (hsep : StripSeparation236 c σ₀ T) (ρ : Zero190) {t : ℝ} (htabs : |t| ≤ T) :
    ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ) ≠ 0 := by
  intro h
  by_cases hγ : |(ρ : ℂ).im| ≤ 2 * T
  · have hd := hsep ρ hγ
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one,
      Complex.zero_re, sub_eq_zero] at hre
    have hLpos : (0 : ℝ) < Real.log (T + 2) := Real.log_pos (by linarith)
    have hδpos : (0 : ℝ) < c / (2 * (Real.log (T + 2)) ^ 2) := div_pos hc (by positivity)
    have hre' : σ₀ = (ρ : ℂ).re := by simpa using hre
    rw [hre', sub_self, abs_zero] at hd
    linarith
  · push Not at hγ
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero,
      Complex.zero_im] at him
    have htγ : t = (ρ : ℂ).im := by linarith
    have hposT : (0 : ℝ) ≤ T := by linarith
    have hle : |(ρ : ℂ).im| ≤ T := by rw [← htγ]; exact htabs
    linarith

/-- Continuity on the segment of the norm of the zero sum: Weierstrass
(`continuousOn_tsum`) with dominating function `zeroLineBound235`. -/
theorem continuousOn_norm_tsum_zeroTerm236 {c σ₀ T : ℝ} (hc : 0 < c) (hT : 3 ≤ T)
    (hσhalf : 1 / 2 ≤ σ₀) (hσ1 : σ₀ < 1) (hsep : StripSeparation236 c σ₀ T) :
    ContinuousOn (fun t : ℝ => ∑' ρ : Zero190,
      ‖(weight190 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      (Set.uIcc (-T) T) := by
  have hsumB : Summable (zeroLineBound235 c T) := summable_zeroLineBound235 hc hT
  refine continuousOn_tsum (u := zeroLineBound235 c T) (fun ρ => ?_) hsumB (fun ρ t ht => ?_)
  · have hne : ∀ t ∈ Set.uIcc (-T) T,
        (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) ≠ 0 := by
      intro t ht
      have htabs : |t| ≤ T := by
        rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
        exact abs_le.mpr ⟨ht.1, ht.2⟩
      exact sub_zero_ne_zero236 hc hT hsep ρ htabs
    have h1 : ContinuousOn
        (fun t : ℝ => (1 : ℂ) / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)))
        (Set.uIcc (-T) T) :=
      ContinuousOn.div continuousOn_const (by fun_prop) hne
    have h2 : ContinuousOn
        (fun t : ℝ => (weight190 ρ : ℂ) *
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)))
        (Set.uIcc (-T) T) :=
      continuousOn_const.mul (h1.add continuousOn_const)
    have h3 : ContinuousOn (fun t : ℝ => ‖(weight190 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
        (Set.uIcc (-T) T) :=
      ContinuousOn.norm (f := fun t : ℝ => (weight190 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))) h2
    exact h3
  · have htabs : |t| ≤ T := by
      rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
      exact abs_le.mpr ⟨ht.1, ht.2⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_zeroTerm_le_zeroLineBound235 hc hT hσhalf hσ1
      (fun ρ hγ => hsep ρ hγ) ρ htabs

/-- Interval integrability of the (norm of the) zero sum on the segment, under
separation. -/
theorem intervalIntegrable_norm_tsum_zeroTerm236 {c σ₀ T : ℝ} (hc : 0 < c) (hT : 3 ≤ T)
    (hσhalf : 1 / 2 ≤ σ₀) (hσ1 : σ₀ < 1) (hsep : StripSeparation236 c σ₀ T) :
    IntervalIntegrable (fun t : ℝ => ‖∑' ρ : Zero190,
      (weight190 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      volume (-T) T := by
  have hsumB : Summable (zeroLineBound235 c T) := summable_zeroLineBound235 hc hT
  have hcont : ContinuousOn (fun t : ℝ => ∑' ρ : Zero190,
      (weight190 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)))
      (Set.uIcc (-T) T) := by
    refine continuousOn_tsum (u := zeroLineBound235 c T) (fun ρ => ?_) hsumB (fun ρ t ht => ?_)
    · have hne : ∀ t ∈ Set.uIcc (-T) T,
          (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) ≠ 0 := by
        intro t ht
        have htabs : |t| ≤ T := by
          rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
          exact abs_le.mpr ⟨ht.1, ht.2⟩
        exact sub_zero_ne_zero236 hc hT hsep ρ htabs
      have h1 : ContinuousOn
          (fun t : ℝ => (1 : ℂ) / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)))
          (Set.uIcc (-T) T) :=
        ContinuousOn.div continuousOn_const (by fun_prop) hne
      have h2 : ContinuousOn
          (fun t : ℝ => (weight190 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ)))
          (Set.uIcc (-T) T) :=
        continuousOn_const.mul (h1.add continuousOn_const)
      exact h2
    · have htabs : |t| ≤ T := by
        rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
        exact abs_le.mpr ⟨ht.1, ht.2⟩
      exact norm_zeroTerm_le_zeroLineBound235 hc hT hσhalf hσ1
        (fun ρ hγ => hsep ρ hγ) ρ htabs
  have hnorm : ContinuousOn (fun t : ℝ => ‖∑' ρ : Zero190,
      (weight190 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      (Set.uIcc (-T) T) :=
    ContinuousOn.norm (f := fun t : ℝ => ∑' ρ : Zero190,
      (weight190 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))) hcont
  exact hnorm.intervalIntegrable

/-- **The zero-sum integral bound under separation:**
`∫‖Σ_ρ w(ρ)(1/(s-ρ) + 1/ρ)‖ ≤ zeroSumConst235 c · T · log²(T+2)`.

Proof: `‖Σ‖ ≤ Σ‖·‖` pointwise, Tonelli (`integral_tsum_norm_zeroTerm235`), then the
per-zero bound `integral_norm_weight_mul_zeroTerm_le236` and its summation
`tsum_zeroTermBound236_le`. -/
theorem integral_norm_tsum_zeroTerm_le236 {c σ₀ T : ℝ} (hc : 0 < c) (hT : 3 ≤ T)
    (hσhalf : 1 / 2 ≤ σ₀) (hσ0 : 1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀)
    (hσ1 : σ₀ < 1) (hsep : StripSeparation236 c σ₀ T) :
    (∫ t in (-T)..T, ‖∑' ρ : Zero190,
      (weight190 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      ≤ zeroSumConst235 c * T * (Real.log (T + 2)) ^ 2 := by
  have hIntNorm := intervalIntegrable_norm_tsum_zeroTerm236 hc hT hσhalf hσ1 hsep
  have hIntSum : IntervalIntegrable (fun t : ℝ => ∑' ρ : Zero190,
      ‖(weight190 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      volume (-T) T :=
    (continuousOn_norm_tsum_zeroTerm236 hc hT hσhalf hσ1 hsep).intervalIntegrable
  have hpt : ∀ t : ℝ, ‖∑' ρ : Zero190,
      (weight190 ρ : ℂ) *
        (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
      ≤ ∑' ρ : Zero190,
        ‖(weight190 ρ : ℂ) *
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖ :=
    fun t => norm_tsum_le_tsum_norm (summable_norm_logDeriv_weight195 _)
  have hmono := intervalIntegral.integral_mono_on (by linarith : (-T) ≤ T) hIntNorm hIntSum
    (fun t _ => hpt t)
  have htonelli := integral_tsum_norm_zeroTerm235 hc hT hσhalf hσ0 hσ1
    (fun ρ hγ => hsep ρ hγ)
  have hsummable_int : Summable fun ρ : Zero190 =>
      ∫ t in (-T)..T,
        ‖(weight190 ρ : ℂ) *
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖ :=
    Summable.of_nonneg_of_le
      (fun ρ => intervalIntegral.integral_nonneg (by linarith) (fun _ _ => norm_nonneg _))
      (fun ρ => integral_norm_weight_mul_zeroTerm_le236 ρ hc hT hσhalf hσ1 hsep)
      (summable_zeroTermBound236 hc hT)
  have hle : (∑' ρ : Zero190,
        ∫ t in (-T)..T,
          ‖(weight190 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      ≤ ∑' ρ : Zero190, zeroTermBound236 c T ρ :=
    Summable.tsum_le_tsum
      (fun ρ => integral_norm_weight_mul_zeroTerm_le236 ρ hc hT hσhalf hσ1 hsep)
      hsummable_int (summable_zeroTermBound236 hc hT)
  calc (∫ t in (-T)..T, ‖∑' ρ : Zero190,
        (weight190 ρ : ℂ) *
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
      ≤ ∫ t in (-T)..T, ∑' ρ : Zero190,
          ‖(weight190 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖ := hmono
    _ = ∑' ρ : Zero190,
        ∫ t in (-T)..T,
          ‖(weight190 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖ := htonelli
    _ ≤ ∑' ρ : Zero190, zeroTermBound236 c T ρ := hle
    _ ≤ zeroSumConst235 c * T * (Real.log (T + 2)) ^ 2 := tsum_zeroTermBound236_le hc hT

/-! ## 5. The Perron assembly

Phase 198's assembly (`exists_integral_norm_logDeriv_le198_of_zeroSum`) was
conditional on the named `ZeroSumIntegralHyp198`.  With the zero-sum bound now
proved under separation (`integral_norm_tsum_zeroTerm_le236`) and the pole integral
in the band (`integral_inv_norm_sub_one_le236`), the assembly becomes unconditional
in the Perron band. -/

/-- **The Perron assembly.** For the Hadamard factorization `Ξ = e^{az+b} P_w` of
Phase 194 and `c > 0`, there is `C ≥ 0` such that for `T ≥ 3`, `σ₀` in the Perron band
`1 − c/(2 log²(T+2)) ≤ σ₀ ≤ 1 − c/(4 log²(T+2))` (with `1/2 ≤ σ₀ < 1`), on a zero-free
segment with separation `StripSeparation236 c σ₀ T`,

`∫_{−T}^{T} ‖ζ'/ζ(σ₀+it)‖ dt ≤ C · T · log²(T+2)`.

Proof: Phase 195's Hadamard decomposition and the triangle inequality, integrated:
the zero sum by `integral_norm_tsum_zeroTerm_le236`, `1/s` by
`integral_inv_norm_add_mul_I_le198`, `1/(s−1)` by `integral_inv_norm_sub_one_le236`,
the digamma term by `integral_norm_digamma_segment198`. -/
theorem exists_integral_norm_logDeriv_le236 {a b : ℂ}
    (hab : ∀ z, riemannXi181 z = Complex.exp (a * z + b) * riemannProductWeighted191 z)
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ₀ T : ℝ), 1 / 2 ≤ σ₀ →
      1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ →
      σ₀ ≤ 1 - c / (4 * (Real.log (T + 2)) ^ 2) → σ₀ < 1 → 3 ≤ T →
      (∀ t : ℝ, |t| ≤ T → riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) →
      StripSeparation236 c σ₀ T →
      (∫ t in (-T)..T, ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ C * T * (Real.log (T + 2)) ^ 2 := by
  obtain ⟨Cd, hCd0, hCd⟩ := integral_norm_digamma_segment198
  have hC0 : (0 : ℝ) ≤ zeroSumConst235 c + Cd + 10 + (2 * Real.log (8 / c + 2) + 6)
      + 2 * ‖a‖ + ‖Complex.log (Real.pi : ℂ)‖ + 1 := by
    have h1 := zeroSumConst235_nonneg hc
    have h2 : (0 : ℝ) ≤ 2 * Real.log (8 / c + 2) + 6 := by
      have h8 : (0 : ℝ) ≤ Real.log (8 / c + 2) := by
        apply Real.log_nonneg
        have : (0 : ℝ) < 8 / c := by positivity
        linarith
      linarith
    have h3 : (0 : ℝ) ≤ 2 * ‖a‖ := by positivity
    have h4 : (0 : ℝ) ≤ ‖Complex.log (Real.pi : ℂ)‖ := norm_nonneg _
    linarith
  refine ⟨zeroSumConst235 c + Cd + 10 + (2 * Real.log (8 / c + 2) + 6)
      + 2 * ‖a‖ + ‖Complex.log (Real.pi : ℂ)‖ + 1, hC0,
    fun σ₀ T hσhalf hσlower hσupper hσ1 hT hz hsep => ?_⟩
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hσ2 : σ₀ ≤ 2 := by linarith
  have hL : 1 ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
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
      volume (-T) T :=
    intervalIntegrable_norm_tsum_zeroTerm236 hc hT hσhalf hσ1 hsep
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
    exact ((continuousOn_digamma_segment198 σ₀ T hσhalf) t ht).norm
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
      ≤ zeroSumConst235 c * T * (Real.log (T + 2)) ^ 2 :=
    integral_norm_tsum_zeroTerm_le236 hc hT hσhalf hσlower hσ1 hsep
  have hI_z : (∫ t in (-T)..T, ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖)
      ≤ 10 * Real.log (T + 2) :=
    integral_inv_norm_add_mul_I_le198 (d := σ₀) hσhalf hT1
  have hI_z1 : (∫ t in (-T)..T, ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹‖)
      ≤ (2 * Real.log (8 / c + 2) + 6) * T * (Real.log (T + 2)) ^ 2 :=
    integral_inv_norm_sub_one_le236 hc hT (by linarith)
  have hI_ψ : (∫ t in (-T)..T,
      (1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖)
      ≤ (1 / 2) * (Cd * T * Real.log (T + 2)) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hCd σ₀ T hσhalf hσ2 hT) (by norm_num)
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
  have hz' : (∫ t in (-T)..T, ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖)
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
    nlinarith [norm_nonneg (Complex.log (Real.pi : ℂ))]
  have hsum : ‖a‖ * (T - -T) + ((∫ t in (-T)..T, ‖∑' ρ : Zero190,
          (weight190 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
        + ((∫ t in (-T)..T, ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖)
        + ((∫ t in (-T)..T, ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹‖)
        + ((∫ t in (-T)..T, (1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖)
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ * (T - -T)))))
      ≤ (zeroSumConst235 c + Cd + 10 + (2 * Real.log (8 / c + 2) + 6)
          + 2 * ‖a‖ + ‖Complex.log (Real.pi : ℂ)‖ + 1) * T * (Real.log (T + 2)) ^ 2 := by
    have hTL0 : (0 : ℝ) ≤ T * (Real.log (T + 2)) ^ 2 := by positivity
    have hkey : ‖a‖ * (T - -T) + ((∫ t in (-T)..T, ‖∑' ρ : Zero190,
          (weight190 ρ : ℂ) *
            (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
        + ((∫ t in (-T)..T, ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖)
        + ((∫ t in (-T)..T, ‖(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹‖)
        + ((∫ t in (-T)..T, (1 / 2) * ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2)‖)
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ * (T - -T)))))
        ≤ 2 * ‖a‖ * T * (Real.log (T + 2)) ^ 2
          + zeroSumConst235 c * T * (Real.log (T + 2)) ^ 2
          + 10 * T * (Real.log (T + 2)) ^ 2
          + (2 * Real.log (8 / c + 2) + 6) * T * (Real.log (T + 2)) ^ 2
          + Cd * T * (Real.log (T + 2)) ^ 2
          + ‖Complex.log (Real.pi : ℂ)‖ * T * (Real.log (T + 2)) ^ 2 := by
      linarith [hna, hI_Z, hz', hI_z1, hψ, hl]
    calc _ ≤ _ := hkey
      _ = (2 * ‖a‖ + zeroSumConst235 c + 10 + (2 * Real.log (8 / c + 2) + 6)
            + Cd + ‖Complex.log (Real.pi : ℂ)‖) * T * (Real.log (T + 2)) ^ 2 := by ring
      _ ≤ (zeroSumConst235 c + Cd + 10 + (2 * Real.log (8 / c + 2) + 6)
            + 2 * ‖a‖ + ‖Complex.log (Real.pi : ℂ)‖ + 1) * T * (Real.log (T + 2)) ^ 2 := by
          have hT0' : (0 : ℝ) ≤ T * (Real.log (T + 2)) ^ 2 := by positivity
          nlinarith [hT0']
  linarith [hsum]

/-! ## 6. Headline: the corrected named input, unconditionally -/

/-- **Corrected vertical `L¹` bound for `‖ζ'/ζ‖` (Phase 236, unconditional).**
There is `Cv ≥ 0` with `VerticalLogDerivBoundCorrected236 Cv`: the zero-free region
is Phase 197's (`exists_riemannZeta_ne_zero_log_sq197`), and the vertical integral
bound in the Perron band is the Perron assembly
(`exists_integral_norm_logDeriv_le236`). -/
theorem exists_verticalLogDerivBoundCorrected236 :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ VerticalLogDerivBoundCorrected236 Cv := by
  obtain ⟨a, b, hab⟩ := exists_affine_exp_mul_riemannProductWeighted194
  obtain ⟨c, hc, hZFR⟩ := exists_riemannZeta_ne_zero_log_sq197
  obtain ⟨Cv, hCv0, hCv⟩ := exists_integral_norm_logDeriv_le236 hab hc
  exact ⟨Cv, hCv0, c, hc, hZFR, hCv⟩

end

end ProofGen.Erdos479
