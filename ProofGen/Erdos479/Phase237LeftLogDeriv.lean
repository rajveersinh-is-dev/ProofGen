module

public import ProofGen.Erdos479.Phase182LogDerivBounds
public import ProofGen.Erdos479.Phase195ZetaLogDeriv
public import ProofGen.Erdos479.Phase234PsiRate
public import ProofGen.Erdos479.Phase219LogPrincipal
public import ProofGen.Erdos479.Phase236VerticalL1Assembly
public import ProofGen.Erdos479.Phase237HorizontalTierB

/-!
# Phase 237: the left-half log-derivative bound (corrected form)

## Goal

`LeftLogDerivHyp182 c K` (`Phase182LogDerivBounds.lean:906`) is the remaining
Wall-1 input of the circle-Cauchy isolation argument:

`∀ s, 2 ≤ |Im s| → 1/2 - c ≤ Re s → Re s ≤ 1 → ζ s ≠ 0 → ‖ζ'/ζ s‖ ≤ K·log(|Im s| + 2)`.

## The statement is ill-posed as written

`ζ'/ζ` has a simple pole with residue `-m` at every zero `ρ` of multiplicity `m`,
so `‖ζ'/ζ s‖ → ∞` as `s → ρ` while `log(|Im s| + 2)` stays bounded.  Since
`ζ s ≠ 0` does not exclude `s` arbitrarily close to a zero, no `K` can satisfy
`LeftLogDerivHyp182 c K` (given a nontrivial zero).  The corrected statement must
exclude a neighbourhood of the zero set: it carries the separation hypothesis
`ZeroSeparated237 s δ` (`δ ≤ ‖s - ρ‖` for every nontrivial zero `ρ`).

## What is proved here (unconditional)

* `exists_norm_digamma_le_log_half237`: `‖ψ w‖ ≤ C·log(|Im w| + 2)` on
  `0 ≤ Re w ≤ 1/2`, `|Im w| ≥ 1` (the range needed for `w = s/2` with
  `0 ≤ Re s ≤ 1`, from Phase 188's bound plus compactness).
* `norm_tsum_zeroSummandWeight_le237`: the Hadamard zero sum
  `Σ_ρ w(ρ)(1/(s-ρ) + 1/ρ)` is `≪ (|Im s| + 2)·(log(|Im s| + 2) + 1)²·(1 + 1/δ)`.
  The zeros with `|Im ρ| ≤ 2(|Im s| + 2)` are estimated by
  `weightedInvNormPartial234_le` (Phase 234, `Σ w(ρ)/‖ρ‖ ≪ log²`), the far zeros
  by `weightedNormSqTail234_le` (Phase 234, `Σ w(ρ)/‖ρ‖² ≪ log T / T`).
* `exists_leftLogDerivPoly237`: the corrected left-half bound
  `LeftLogDerivPoly237 K` for some `K > 0`, from the Hadamard partial fractions
  (`logDeriv_riemannZeta_eq195`, Phase 195) and the zero-sum estimate above.

## What remains: the sharp form

The polynomial factor `(|Im s| + 2)` in the proved bound is an artefact of
estimating the zero sum by absolute values: the classical sharp bound
`ζ'/ζ = O(log T)` on the strip needs a *local* zero count
(`N(T+1) - N(T) ≪ log T`), which the tree does not have
(`LocalZeroCountHyp182` refuted in Phase 183, `LocalZeroCountHyp184` open).
The sharp form is recorded as the named `def` `LeftLogDerivSharp237` (not an
axiom), and the implication
`LeftLogDerivSharp237 → StripLogLowerGoodHeight237` is proved
(`stripLogLowerGoodHeight_of_leftLogDerivSharp237`), by integrating
`Re(ζ'/ζ)` along the horizontal segment at a good height from the
Phase 160 narrow-strip lower bound down to `Re = 1/2`.

Erdős 479 is OPEN.  No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Metric
open scoped Topology

noncomputable section

set_option maxHeartbeats 1000000

/-! ## 1. Separation from the zero set -/

/-- **Separation from the nontrivial zeros.**  Every nontrivial zero `ρ` of `ζ`
is at distance at least `δ` from `s`.  This is the corrected hypothesis of
`LeftLogDerivHyp182`: without it `‖ζ'/ζ‖` is unbounded near a zero. -/
def ZeroSeparated237 (s : ℂ) (δ : ℝ) : Prop :=
  ∀ ρ : Zero190, δ ≤ ‖s - (ρ : ℂ)‖

/-- A separated point is not a zero of `ζ` (when `0 < δ` and `|Im s| ≥ 1`). -/
theorem riemannZeta_ne_zero_of_zeroSeparated237 {s : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (him : 1 ≤ |s.im|) (hsep : ZeroSeparated237 s δ) :
    riemannZeta s ≠ 0 := by
  intro hz
  obtain ⟨ρ, hρ⟩ := exists_zero190_of_riemannZeta_eq_zero237 hz him
  have h := hsep ρ
  rw [hρ, sub_self, norm_zero] at h
  linarith

/-! ## 2. The digamma bound on `0 ≤ Re ≤ 1/2` -/

/-- **Digamma bound on `0 ≤ Re w ≤ 1/2`, `|Im w| ≥ 1`:** there is `C ≥ 0` with
`‖ψ w‖ ≤ C·log(|Im w| + 2)`.

Euler's reflection formula `ψ (1 - s) = ψ s + π cot (π s)` at `s = w` gives
`ψ w = ψ (1 - w) - π cot (π w)`.  The point `1 - w` has real part in `[1/2, 1]`
and the same imaginary part, so Phase 196's bound
(`exists_norm_digamma_le_log_of_half_le_re196`) applies to it; and
`cot (π w) = tan (π/2 - π w)` has imaginary part `π·|Im w| ≥ 1`, so Phase 182's
`‖tan‖ ≤ 4` (`norm_tan_le_four`) bounds it by `4`. -/
theorem exists_norm_digamma_le_log_half237 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 / 2 → 1 ≤ |w.im| →
      ‖Complex.digamma w‖ ≤ C * Real.log (|w.im| + 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_digamma_le_log_of_half_le_re196
  refine ⟨C + 4 * Real.pi + 1, by positivity, fun w h1 h2 h3 => ?_⟩
  have hlog1 : 1 ≤ Real.log (|w.im| + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg w.im])]
    linarith [Real.exp_one_lt_d9, abs_nonneg w.im]
  have hwint : ∀ n : ℤ, w ≠ n := by
    intro n hn
    have him := congrArg Complex.im hn
    simp only [Complex.intCast_im] at him
    rw [him] at h3
    norm_num at h3
  -- reflection: `ψ w = ψ (1 - w) - π cot (π w)`
  have href := Complex.digamma_one_sub hwint
  have hpsi : Complex.digamma w
      = Complex.digamma (1 - w) - (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w) := by
    rw [href]
    ring
  -- bound on the shifted digamma
  have h1wre : (1 - w).re = 1 - w.re := by simp
  have h1wim : (1 - w).im = -w.im := by simp
  have h196 : ‖Complex.digamma (1 - w)‖ ≤ C * Real.log (|w.im| + 2) := by
    have h := hC (1 - w) (by rw [h1wre]; linarith) (by rw [h1wre]; linarith)
      (by rw [h1wim]; simpa using h3)
    rwa [h1wim, abs_neg] at h
  -- bound on the cotangent
  have hcot : ‖Complex.cot ((Real.pi : ℂ) * w)‖ ≤ 4 := by
    have heq : Complex.cot ((Real.pi : ℂ) * w)
        = Complex.tan ((Real.pi : ℂ) / 2 - (Real.pi : ℂ) * w) := by
      rw [Complex.tan_pi_div_two_sub, Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos]
      field_simp
    rw [heq]
    apply norm_tan_le_four
    have him : ((Real.pi : ℂ) / 2 - (Real.pi : ℂ) * w).im
        = -(Real.pi * w.im) := by
      simp
    rw [him, abs_neg, abs_mul, abs_of_pos Real.pi_pos]
    exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) h3
  calc ‖Complex.digamma w‖
      = ‖Complex.digamma (1 - w) - (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w)‖ := by
        rw [hpsi]
    _ ≤ ‖Complex.digamma (1 - w)‖ + ‖(Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w)‖ :=
        norm_sub_le _ _
    _ ≤ C * Real.log (|w.im| + 2) + Real.pi * 4 := by
        have hmul : ‖(Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w)‖
            = Real.pi * ‖Complex.cot ((Real.pi : ℂ) * w)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        rw [hmul]
        nlinarith [hcot, Real.pi_pos]
    _ ≤ (C + 4 * Real.pi + 1) * Real.log (|w.im| + 2) := by
        nlinarith [hlog1, Real.pi_pos, hC0]

/-! ## 3. The zero sum `Σ_ρ w(ρ)(1/(s-ρ) + 1/ρ)` -/

/-- The constant of `norm_tsum_zeroSummandWeight_le237`. -/
noncomputable def zeroSumConst237 : ℝ :=
  16 * invNormConst234 + 224 * (6 * (Real.log 6 + 1) * divisorCountConst191)

theorem zeroSumConst237_nonneg : 0 ≤ zeroSumConst237 := by
  unfold zeroSumConst237
  have h1 := invNormConst234_nonneg
  have h6 : (0 : ℝ) ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hD := divisorCountConst191_nonneg
  have h2 : (0 : ℝ) ≤ 6 * (Real.log 6 + 1) * divisorCountConst191 := by positivity
  positivity

/-- **The zero-sum estimate.**  For `δ > 0` separated from the nontrivial zeros,
`2 ≤ |Im s|` and `0 ≤ Re s ≤ 1`,

`‖Σ_ρ w(ρ)(1/(s-ρ) + 1/ρ)‖ ≤ Z·(|Im s|+2)·(log(|Im s|+2)+1)²·(1+1/δ)`

with `Z = zeroSumConst237`.

Split at `R = 2(|Im s|+2)`.  Near zeros: `1/‖s-ρ‖ ≤ 1/δ` by separation and
`1/(s-ρ) + 1/ρ = s/((s-ρ)ρ)`, so the sum is at most
`(‖s‖/δ)·Σ_{|Im ρ|≤R} w(ρ)/‖ρ‖ ≪ (1/δ)·log²` (`weightedInvNormPartial234_le`).
Far zeros: `‖ρ‖ > 2R/2 ≥ 2‖s‖`, hence `‖1/(s-ρ) + 1/ρ‖ ≤ 2/‖ρ‖` and the sum is at
most `2‖s‖·Σ_{|Im ρ|>R} w(ρ)/‖ρ‖² ≪ log T/T` (`weightedNormSqTail234_le`). -/
theorem norm_tsum_zeroSummandWeight_le237 {s : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ZeroSeparated237 s δ) (him : 2 ≤ |s.im|) (hre0 : 0 ≤ s.re) (hre1 : s.re ≤ 1) :
    ‖∑' ρ : Zero190, (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
      ≤ zeroSumConst237 * (|s.im| + 2) * (Real.log (|s.im| + 2) + 1) ^ 2 * (1 + 1 / δ) := by
  set T : ℝ := |s.im| + 2 with hTdef
  have hT4 : 4 ≤ T := by rw [hTdef]; linarith [abs_nonneg s.im]
  have hT1 : 1 ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hR1 : 1 ≤ 2 * T := by linarith
  -- `‖s‖ ≤ T`
  have hnorm_s : ‖s‖ ≤ T := by
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ = s.re + |s.im| := by rw [abs_of_nonneg hre0]
      _ ≤ 1 + |s.im| := by linarith
      _ ≤ T := by rw [hTdef]; linarith
  set L : ℝ := Real.log T + 1 with hLdef
  have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hL1 : 1 ≤ L := by rw [hLdef]; linarith
  have hsum : Summable fun ρ : Zero190 =>
      (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)) := summable_logDeriv_weight195 s
  set P : Set Zero190 := {ρ : Zero190 | |(ρ : ℂ).im| ≤ 2 * T} with hP
  have hsplit := hsum.tsum_subtype_add_tsum_subtype_compl P
  -- near part
  have hnear : ‖∑' ρ : P, (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
      ≤ (‖s‖ / δ) * (invNormConst234 * (Real.log (2 * T + 2)) ^ 2) := by
    have hPsum : Summable fun ρ : P =>
        (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)) := hsum.subtype _
    have hPnorm : Summable fun ρ : P =>
        ‖(weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖ := hPsum.norm
    have hPwn : Summable fun ρ : P => (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ := by
      have h := (summable_if_near_weight_div_norm235 (R := 2 * T) (by linarith)).subtype
        (· ∈ P)
      refine h.congr fun ρ => ?_
      exact ite_eq_left ρ.2
    refine (norm_tsum_le_tsum_norm hPnorm).trans ?_
    have hstep : (∑' ρ : P, ‖(weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
        ≤ ∑' ρ : P, (‖s‖ / δ) * ((weight190 ρ : ℝ) / ‖(ρ : ℂ)‖) := by
      refine Summable.tsum_le_tsum (fun ρ => ?_) hPnorm (hPwn.mul_left _)
      have hρ0 : (ρ : ℂ) ≠ 0 := nontrivialZero189_ne_zero ρ.1
      have hsρ : s ≠ (ρ : ℂ) := by
        intro h
        have h' := hsep ρ.1
        rw [h, sub_self, norm_zero] at h'
        linarith
      have hρnorm : (0 : ℝ) < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr hρ0
      have hsepρ : δ ≤ ‖s - (ρ : ℂ)‖ := hsep ρ.1
      have hident : 1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)
          = s / ((s - (ρ : ℂ)) * (ρ : ℂ)) := by
        field_simp [sub_ne_zero.mpr hsρ, hρ0]
        ring
      calc ‖(weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
          = (weight190 ρ : ℝ) * (‖s‖ / (‖s - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖)) := by
            rw [hident, norm_mul, norm_div, norm_mul, Complex.norm_natCast]
        _ ≤ (weight190 ρ : ℝ) * (‖s‖ / (δ * ‖(ρ : ℂ)‖)) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right hsepρ (norm_nonneg _)
        _ = (‖s‖ / δ) * ((weight190 ρ : ℝ) / ‖(ρ : ℂ)‖) := by
            field_simp
    refine hstep.trans ?_
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hconv : (∑' ρ : P, (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖)
        = ∑' ρ : Zero190,
            (if |(ρ : ℂ).im| ≤ 2 * T then (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0) := by
      rw [tsum_subtype P (fun ρ : Zero190 => (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖)]
      refine tsum_congr fun ρ => ?_
      by_cases h : |(ρ : ℂ).im| ≤ 2 * T
      · rw [Set.indicator_of_mem (show ρ ∈ P from h), ite_eq_left h]
      · rw [Set.indicator_of_notMem (show ρ ∉ P from h), ite_eq_right h]
    rw [hconv, tsum_ite_im_le_eq_sum236]
    exact (sum_weight_div_norm_le_weightedInvNormPartial235 (2 * T)).trans
      (weightedInvNormPartial234_le (2 * T) hR1)
  -- far part
  have hfar : ‖∑' ρ : ↑Pᶜ, (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
      ≤ (2 * ‖s‖) * (56 * (6 * (Real.log 6 + 1) * divisorCountConst191)
          * (Real.log (T + 2) + 1) / T) := by
    have hPsum : Summable fun ρ : ↑Pᶜ =>
        (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)) := hsum.subtype _
    have hPnorm : Summable fun ρ : ↑Pᶜ =>
        ‖(weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖ := hPsum.norm
    have hPw2 : Summable fun ρ : ↑Pᶜ => (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 :=
      summable_weightDivNormSq.subtype _
    refine (norm_tsum_le_tsum_norm hPnorm).trans ?_
    have hstep : (∑' ρ : ↑Pᶜ, ‖(weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
        ≤ ∑' ρ : ↑Pᶜ, (2 * ‖s‖) * ((weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
      refine Summable.tsum_le_tsum (fun ρ => ?_) hPnorm (hPw2.mul_left _)
      have hp : 2 * T < |(ρ : ℂ).im| := lt_of_not_ge ρ.2
      have hρnorm : 2 * ‖s‖ ≤ ‖(ρ : ℂ)‖ := by
        have h1 : |(ρ : ℂ).im| ≤ ‖(ρ : ℂ)‖ := Complex.abs_im_le_norm _
        linarith
      have hgeom : ‖(ρ : ℂ)‖ / 2 ≤ ‖s - (ρ : ℂ)‖ := by
        have h := norm_sub_norm_le (ρ : ℂ) s
        rw [norm_sub_rev] at h
        linarith
      have hρ0 : (ρ : ℂ) ≠ 0 := nontrivialZero189_ne_zero ρ.1
      have hρpos : (0 : ℝ) < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr hρ0
      have hden : s - (ρ : ℂ) ≠ 0 := by
        intro h
        have h0 : ‖s - (ρ : ℂ)‖ = 0 := by rw [h, norm_zero]
        linarith
      have hident : 1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)
          = s / ((s - (ρ : ℂ)) * (ρ : ℂ)) := by
        field_simp [hden, hρ0]
        ring
      calc ‖(weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
          = (weight190 ρ : ℝ) * (‖s‖ / (‖s - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖)) := by
            rw [hident, norm_mul, norm_div, norm_mul, Complex.norm_natCast]
        _ ≤ (weight190 ρ : ℝ) * (‖s‖ / ((‖(ρ : ℂ)‖ / 2) * ‖(ρ : ℂ)‖)) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right hgeom (norm_nonneg _)
        _ = (2 * ‖s‖) * ((weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
            have hρn : ‖(ρ : ℂ)‖ ≠ 0 := hρpos.ne'
            field_simp
    refine hstep.trans ?_
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hconv : (∑' ρ : ↑Pᶜ, (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
        = weightedNormSqTail234 T := by
      rw [tsum_subtype Pᶜ (fun ρ : Zero190 => (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)]
      unfold weightedNormSqTail234
      refine tsum_congr fun ρ => ?_
      by_cases h : |(ρ : ℂ).im| ≤ 2 * T
      · have hmem : ρ ∉ Pᶜ := by
          simpa only [Set.mem_compl_iff, not_not, hP, Set.mem_ofPred_eq] using h
        rw [Set.indicator_of_notMem hmem, ite_eq_right (by linarith)]
      · have hmem : ρ ∈ Pᶜ := by
          simpa only [Set.mem_compl_iff, hP, Set.mem_ofPred_eq] using h
        rw [Set.indicator_of_mem hmem, ite_eq_left (by linarith)]
    rw [hconv]
    exact weightedNormSqTail234_le hT1
  -- arithmetic
  have hlog2T : Real.log (2 * T + 2) ≤ 2 * L := by
    have harg : (0 : ℝ) < 2 * T + 2 := by linarith
    have hsq : 2 * T + 2 ≤ T ^ 2 := by nlinarith
    calc Real.log (2 * T + 2) ≤ Real.log (T ^ 2) := Real.log_le_log harg hsq
      _ = 2 * Real.log T := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 2 * L := by rw [hLdef]; linarith
  have hlogT2 : Real.log (T + 2) ≤ L := by
    rw [hLdef]
    have h2 : Real.log (T + 2) ≤ Real.log (2 * T) :=
      Real.log_le_log (by linarith) (by linarith)
    have h3 : Real.log (2 * T) = Real.log 2 + Real.log T :=
      Real.log_mul (by norm_num) hT0.ne'
    have h4 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    linarith
  have hC0 : (0 : ℝ) ≤ 6 * (Real.log 6 + 1) * divisorCountConst191 := by
    have h6 : (0 : ℝ) ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    have hD := divisorCountConst191_nonneg
    positivity
  have hI0 : (0 : ℝ) ≤ invNormConst234 := invNormConst234_nonneg
  have h1δ : (1 : ℝ) ≤ 1 + 1 / δ := by
    have : 0 ≤ 1 / δ := by positivity
    linarith
  have hinvδ : (1 / δ) ≤ 1 + 1 / δ := by
    have : 0 ≤ 1 / δ := by positivity
    linarith
  have hnear' : ‖∑' ρ : P, (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
      ≤ 16 * invNormConst234 * T * L ^ 2 * (1 + 1 / δ) := by
    refine hnear.trans ?_
    have hlog0 : 0 ≤ Real.log (2 * T + 2) := Real.log_nonneg (by linarith)
    have hsq : (Real.log (2 * T + 2)) ^ 2 ≤ (2 * L) ^ 2 :=
      pow_le_pow_left₀ hlog0 hlog2T 2
    have hstep : (‖s‖ / δ) * (invNormConst234 * (Real.log (2 * T + 2)) ^ 2)
        ≤ (T / δ) * (invNormConst234 * (2 * L) ^ 2) := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right hnorm_s hδ.le
      · exact mul_le_mul_of_nonneg_left hsq hI0
      · positivity
      · positivity
    refine hstep.trans ?_
    have heq : (T / δ) * (invNormConst234 * (2 * L) ^ 2)
        = 4 * invNormConst234 * T * L ^ 2 * (1 / δ) := by ring
    rw [heq]
    have h4 : (0 : ℝ) ≤ 4 * invNormConst234 * T * L ^ 2 := by positivity
    have h5 : 4 * invNormConst234 * T * L ^ 2 * (1 / δ)
        ≤ 16 * invNormConst234 * T * L ^ 2 * (1 + 1 / δ) := by
      have h6 : 4 * invNormConst234 * T * L ^ 2 * (1 / δ)
          ≤ 4 * invNormConst234 * T * L ^ 2 * (1 + 1 / δ) :=
        mul_le_mul_of_nonneg_left hinvδ h4
      have h7 : 4 * invNormConst234 * T * L ^ 2 * (1 + 1 / δ)
          ≤ 16 * invNormConst234 * T * L ^ 2 * (1 + 1 / δ) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        have h8 : 4 * invNormConst234 * T * L ^ 2 ≤ 16 * invNormConst234 * T * L ^ 2 := by
          have h9 : (0 : ℝ) ≤ invNormConst234 * T * L ^ 2 := by positivity
          nlinarith
        exact h8
      exact h6.trans h7
    exact h5
  have hfar' : ‖∑' ρ : ↑Pᶜ, (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
      ≤ 224 * (6 * (Real.log 6 + 1) * divisorCountConst191) * T * L ^ 2 * (1 + 1 / δ) := by
    refine hfar.trans ?_
    have hlogT2' : Real.log (T + 2) + 1 ≤ 2 * L := by rw [hLdef]; linarith
    have hlogpos : (0 : ℝ) ≤ Real.log (T + 2) + 1 := by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T + 2)
      linarith
    have hstep : 2 * ‖s‖ * (56 * (6 * (Real.log 6 + 1) * divisorCountConst191)
          * (Real.log (T + 2) + 1) / T)
        ≤ 2 * T * (56 * (6 * (Real.log 6 + 1) * divisorCountConst191) * (2 * L) / T) := by
      have hB : 2 * ‖s‖ ≤ 2 * T := by linarith
      have hC : 56 * (6 * (Real.log 6 + 1) * divisorCountConst191)
            * (Real.log (T + 2) + 1) / T
          ≤ 56 * (6 * (Real.log 6 + 1) * divisorCountConst191) * (2 * L) / T := by
        apply div_le_div_of_nonneg_right _ hT0.le
        exact mul_le_mul_of_nonneg_left hlogT2' (mul_nonneg (by norm_num) hC0)
      have hD : (0 : ℝ) ≤ 56 * (6 * (Real.log 6 + 1) * divisorCountConst191)
          * (Real.log (T + 2) + 1) / T :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0) hlogpos) hT0.le
      exact mul_le_mul hB hC hD (by linarith)
    refine hstep.trans ?_
    have heq : 2 * T * (56 * (6 * (Real.log 6 + 1) * divisorCountConst191) * (2 * L) / T)
        = 224 * (6 * (Real.log 6 + 1) * divisorCountConst191) * L := by
      field_simp
      ring
    rw [heq]
    have hL2 : L ≤ L ^ 2 := by nlinarith
    have hc0 : (0 : ℝ) ≤ 224 * (6 * (Real.log 6 + 1) * divisorCountConst191) := by positivity
    have h1 : 224 * (6 * (Real.log 6 + 1) * divisorCountConst191) * L
        ≤ 224 * (6 * (Real.log 6 + 1) * divisorCountConst191) * L ^ 2 :=
      mul_le_mul_of_nonneg_left hL2 hc0
    refine h1.trans ?_
    have hT1' : 224 * (6 * (Real.log 6 + 1) * divisorCountConst191)
        ≤ 224 * (6 * (Real.log 6 + 1) * divisorCountConst191) * T := by
      calc 224 * (6 * (Real.log 6 + 1) * divisorCountConst191)
          = 224 * (6 * (Real.log 6 + 1) * divisorCountConst191) * 1 := by ring
        _ ≤ 224 * (6 * (Real.log 6 + 1) * divisorCountConst191) * T :=
            mul_le_mul_of_nonneg_left hT1 hc0
    have h2 : 224 * (6 * (Real.log 6 + 1) * divisorCountConst191) * L ^ 2
        ≤ 224 * (6 * (Real.log 6 + 1) * divisorCountConst191) * T * L ^ 2 :=
      mul_le_mul_of_nonneg_right hT1' (sq_nonneg L)
    refine h2.trans ?_
    calc 224 * (6 * (Real.log 6 + 1) * divisorCountConst191) * T * L ^ 2
        = 224 * (6 * (Real.log 6 + 1) * divisorCountConst191) * T * L ^ 2 * 1 := by ring
      _ ≤ 224 * (6 * (Real.log 6 + 1) * divisorCountConst191) * T * L ^ 2 * (1 + 1 / δ) :=
          mul_le_mul_of_nonneg_left h1δ
            (mul_nonneg (mul_nonneg hc0 hT0.le) (sq_nonneg L))
  rw [← hsplit]
  calc ‖(∑' ρ : P, (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)))
        + ∑' ρ : ↑Pᶜ, (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
      ≤ ‖∑' ρ : P, (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        + ‖∑' ρ : ↑Pᶜ, (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖ :=
        norm_add_le _ _
    _ ≤ 16 * invNormConst234 * T * L ^ 2 * (1 + 1 / δ)
        + 224 * (6 * (Real.log 6 + 1) * divisorCountConst191) * T * L ^ 2 * (1 + 1 / δ) :=
        add_le_add hnear' hfar'
    _ = zeroSumConst237 * (|s.im| + 2) * (Real.log (|s.im| + 2) + 1) ^ 2 * (1 + 1 / δ) := by
        unfold zeroSumConst237
        rw [← hTdef, ← hLdef]
        ring

/-! ## 4. The corrected left-half log-derivative bound -/

/-- **Corrected left-half log-derivative bound (polynomial form).**  For
`1/2 - c ≤ Re s ≤ 1`, `2 ≤ |Im s|` and `s` separated from the zeros by `δ`,

`‖ζ'/ζ s‖ ≤ K·(|Im s|+2)·(log(|Im s|+2)+1)²·(1+1/δ)`.

This is the corrected form of `LeftLogDerivHyp182 c K`: the extra factor
`(|Im s|+2)·(log(|Im s|+2)+1)·(1+1/δ)` is what the Hadamard zero sum honestly
gives (`norm_tsum_zeroSummandWeight_le237`).  Separation implies `ζ s ≠ 0`. -/
def LeftLogDerivPoly237 (c K : ℝ) : Prop :=
  ∀ s : ℂ, 2 ≤ |s.im| → 1 / 2 - c ≤ s.re → s.re ≤ 1 →
    ∀ δ : ℝ, 0 < δ → ZeroSeparated237 s δ →
      ‖logDeriv riemannZeta s‖
        ≤ K * (|s.im| + 2) * (Real.log (|s.im| + 2) + 1) ^ 2 * (1 + 1 / δ)

/-- **The corrected left-half bound holds** for `c ≤ 1/2` (so that `Re s ≥ 0`):
some `K > 0` satisfies `LeftLogDerivPoly237 c K`.

From `logDeriv_riemannZeta_eq195`,
`ζ'/ζ s = a + Σ_ρ w(ρ)(1/(s-ρ)+1/ρ) - 1/s - 1/(s-1) - ψ(s/2)/2 + log π / 2`.
The zero sum is `≪ (|Im s|+2)(log+1)²(1+1/δ)` (`norm_tsum_zeroSummandWeight_le237`),
`1/s` and `1/(s-1)` are `≤ 1/2` (since `|Im s| ≥ 2`), `ψ(s/2) ≪ log(|Im s|+2)`
(`exists_norm_digamma_le_log_half237`, using `0 ≤ Re (s/2) ≤ 1/2`), and the rest is
constant. -/
theorem exists_leftLogDerivPoly237 (c : ℝ) (hc : c ≤ 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ LeftLogDerivPoly237 c K := by
  obtain ⟨a, b, hab⟩ := exists_affine_exp_mul_riemannProductWeighted194
  obtain ⟨Cψ, hCψ0, hCψ⟩ := exists_norm_digamma_le_log_half237
  have hZ0 : (0 : ℝ) ≤ zeroSumConst237 := zeroSumConst237_nonneg
  have hπ1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hLπ0 : (0 : ℝ) ≤ Real.log Real.pi := Real.log_nonneg hπ1
  refine ⟨‖a‖ + Cψ + zeroSumConst237 + Real.log Real.pi + 1, by positivity, ?_⟩
  intro s him hre hre1 δ hδ hsep
  set T : ℝ := |s.im| + 2 with hTdef
  set L : ℝ := Real.log T + 1 with hLdef
  set TL : ℝ := T * L ^ 2 * (1 + 1 / δ) with hTLdef
  have hT1 : 1 ≤ T := by rw [hTdef]; linarith [abs_nonneg s.im]
  have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hL1 : 1 ≤ L := by rw [hLdef]; linarith
  have hTL1 : 1 ≤ TL := by
    rw [hTLdef]
    have h1 : (1 : ℝ) ≤ T * L ^ 2 := by
      have h2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      exact one_le_mul_of_one_le_of_one_le hT1 h2
    have h2 : (1 : ℝ) ≤ 1 + 1 / δ := by
      have : 0 ≤ 1 / δ := by positivity
      linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ T * L ^ 2 * (1 + 1 / δ) := mul_le_mul h1 h2 (by norm_num) (by linarith)
  have him1 : 1 ≤ |s.im| := by linarith
  have hre0 : 0 ≤ s.re := by linarith
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at him
    simp at him
    linarith
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at him
    norm_num at him
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_zeroSeparated237 hδ him1 hsep
  rw [logDeriv_riemannZeta_eq195 hab hs0 hs1 hz]
  set Z : ℂ := ∑' ρ : Zero190,
    (weight190 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)) with hZdef
  have hZb : ‖Z‖ ≤ zeroSumConst237 * T * L ^ 2 * (1 + 1 / δ) :=
    norm_tsum_zeroSummandWeight_le237 hδ hsep him hre0 hre1
  have hZ : ‖a + Z‖ ≤ (‖a‖ + zeroSumConst237) * TL := by
    have hZb' : ‖Z‖ ≤ zeroSumConst237 * TL := by
      calc ‖Z‖ ≤ zeroSumConst237 * T * L ^ 2 * (1 + 1 / δ) := hZb
        _ = zeroSumConst237 * TL := by rw [hTLdef]; ring
    calc ‖a + Z‖ ≤ ‖a‖ + ‖Z‖ := norm_add_le _ _
      _ ≤ ‖a‖ + zeroSumConst237 * TL := by linarith
      _ ≤ (‖a‖ + zeroSumConst237) * TL := by
          rw [add_mul]
          linarith [le_mul_of_one_le_right (norm_nonneg a) hTL1]
  have h1s : ‖1 / s‖ ≤ (1 / 2) * TL := by
    have hs2 : (2 : ℝ) ≤ ‖s‖ := le_trans him (Complex.abs_im_le_norm s)
    have h : (1 : ℝ) / ‖s‖ ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖s‖)]
      linarith
    calc ‖1 / s‖ = 1 / ‖s‖ := by rw [norm_div, norm_one]
      _ ≤ 1 / 2 := h
      _ = (1 / 2) * 1 := by ring
      _ ≤ (1 / 2) * TL := mul_le_mul_of_nonneg_left hTL1 (by norm_num)
  have h1sm : ‖1 / (s - 1)‖ ≤ (1 / 2) * TL := by
    have h2 : (2 : ℝ) ≤ ‖s - 1‖ := by
      have h : |s.im| ≤ ‖s - 1‖ := by
        have := Complex.abs_im_le_norm (s - 1)
        simpa using this
      linarith
    have h : (1 : ℝ) / ‖s - 1‖ ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖s - 1‖)]
      linarith
    calc ‖1 / (s - 1)‖ = 1 / ‖s - 1‖ := by rw [norm_div, norm_one]
      _ ≤ 1 / 2 := h
      _ = (1 / 2) * 1 := by ring
      _ ≤ (1 / 2) * TL := mul_le_mul_of_nonneg_left hTL1 (by norm_num)
  have hLTL : L ≤ TL := by
    rw [hTLdef]
    have h1δ : (1 : ℝ) ≤ 1 + 1 / δ := by
      have : 0 ≤ 1 / δ := by positivity
      linarith
    have hL2 : L ≤ L ^ 2 := by nlinarith
    have h1 : L ≤ T * L ^ 2 := by
      calc L ≤ L ^ 2 := hL2
        _ = 1 * L ^ 2 := by ring
        _ ≤ T * L ^ 2 := mul_le_mul_of_nonneg_right hT1 (sq_nonneg L)
    calc L ≤ T * L ^ 2 := h1
      _ = T * L ^ 2 * 1 := by ring
      _ ≤ T * L ^ 2 * (1 + 1 / δ) :=
          mul_le_mul_of_nonneg_left h1δ (by positivity)
  have hψ : ‖(1 / 2 : ℂ) * Complex.digamma (s / 2)‖ ≤ Cψ * TL := by
    have hwre : 0 ≤ (s / 2).re := by
      have h : (s / 2).re = s.re / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_re]
        norm_num
        ring
      rw [h]
      linarith
    have hwre1 : (s / 2).re ≤ 1 / 2 := by
      have h : (s / 2).re = s.re / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_re]
        norm_num
        ring
      rw [h]
      linarith
    have hwim : 1 ≤ |(s / 2).im| := by
      have h2 : (s / 2).im = s.im / 2 := by simp
      rw [h2, abs_div]
      norm_num
      linarith
    have hbound : ‖Complex.digamma (s / 2)‖ ≤ Cψ * L := by
      refine (hCψ (s / 2) hwre hwre1 hwim).trans ?_
      apply mul_le_mul_of_nonneg_left _ hCψ0
      have h1 : |(s / 2).im| = |s.im| / 2 := by
        rw [show (s / 2).im = s.im / 2 by simp, abs_div]
        norm_num
      rw [h1, hLdef, hTdef]
      have h0 : (0 : ℝ) < |s.im| / 2 + 2 := by linarith [abs_nonneg s.im]
      have hle : |s.im| / 2 + 2 ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
      linarith [Real.log_le_log h0 hle]
    calc ‖(1 / 2 : ℂ) * Complex.digamma (s / 2)‖ = (1 / 2) * ‖Complex.digamma (s / 2)‖ := by
          rw [norm_mul]
          norm_num
      _ ≤ (1 / 2) * (Cψ * L) := by nlinarith [hbound]
      _ ≤ Cψ * L := by nlinarith [hCψ0, hL1]
      _ ≤ Cψ * TL := mul_le_mul_of_nonneg_left hLTL hCψ0
  have hlogπ : ‖(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ)‖ ≤ Real.log Real.pi * TL := by
    have hπ : Complex.log (Real.pi : ℂ) = (Real.log Real.pi : ℂ) := by
      rw [← Complex.ofReal_log (le_of_lt Real.pi_pos)]
    rw [hπ]
    have h : ‖(1 / 2 : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)‖ = (1 / 2) * Real.log Real.pi := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLπ0]
      norm_num
    rw [h]
    calc (1 / 2) * Real.log Real.pi ≤ 1 * Real.log Real.pi := by linarith
      _ = Real.log Real.pi := by ring
      _ ≤ Real.log Real.pi * TL := le_mul_of_one_le_right hLπ0 hTL1
  have htri : ‖(a + Z) - 1 / s - 1 / (s - 1) - (1 / 2) * Complex.digamma (s / 2)
        + (1 / 2) * Complex.log (Real.pi : ℂ)‖
      ≤ ‖a + Z‖ + ‖1 / s‖ + ‖1 / (s - 1)‖ + ‖(1 / 2) * Complex.digamma (s / 2)‖
        + ‖(1 / 2) * Complex.log (Real.pi : ℂ)‖ := by
    have h1 := norm_add_le ((a + Z) - 1 / s - 1 / (s - 1) - (1 / 2) * Complex.digamma (s / 2))
      ((1 / 2) * Complex.log (Real.pi : ℂ))
    have h2 := norm_sub_le ((a + Z) - 1 / s - 1 / (s - 1)) ((1 / 2) * Complex.digamma (s / 2))
    have h3 := norm_sub_le ((a + Z) - 1 / s) (1 / (s - 1))
    have h4 := norm_sub_le (a + Z) (1 / s)
    linarith
  refine htri.trans ?_
  have hsum5 : ‖a + Z‖ + ‖1 / s‖ + ‖1 / (s - 1)‖ + ‖(1 / 2) * Complex.digamma (s / 2)‖
        + ‖(1 / 2) * Complex.log (Real.pi : ℂ)‖
      ≤ (‖a‖ + Cψ + zeroSumConst237 + Real.log Real.pi + 1) * TL := by
    have h1 : ‖a + Z‖ + ‖1 / s‖ + ‖1 / (s - 1)‖ + ‖(1 / 2) * Complex.digamma (s / 2)‖
          + ‖(1 / 2) * Complex.log (Real.pi : ℂ)‖
        ≤ (‖a‖ + zeroSumConst237) * TL + (1 / 2) * TL + (1 / 2) * TL + Cψ * TL
          + Real.log Real.pi * TL := by linarith [hZ, h1s, h1sm, hψ, hlogπ]
    refine h1.trans ?_
    have h2 : (‖a‖ + zeroSumConst237) * TL + (1 / 2) * TL + (1 / 2) * TL + Cψ * TL
          + Real.log Real.pi * TL
        = (‖a‖ + zeroSumConst237 + 1 / 2 + 1 / 2 + Cψ + Real.log Real.pi) * TL := by ring
    rw [h2]
    apply mul_le_mul_of_nonneg_right _ (by linarith : (0 : ℝ) ≤ TL)
    linarith
  refine hsum5.trans ?_
  have hgoal : (‖a‖ + Cψ + zeroSumConst237 + Real.log Real.pi + 1) * TL
      = (‖a‖ + Cψ + zeroSumConst237 + Real.log Real.pi + 1) * T * L ^ 2 * (1 + 1 / δ) := by
    rw [hTLdef]
    ring
  rw [hgoal]

/-! ## 5. The sharp form (named input) -/

/-- **Sharp left-half log-derivative bound (named input, Phase 237).**  There is
`K > 0` such that for `1/2 ≤ Re s ≤ 1`, `2 ≤ |Im s|` and `s` separated from the
nontrivial zeros by `δ`,

`‖ζ'/ζ s‖ ≤ K·log(|Im s| + 2)`.

This is the classical sharp bound `ζ'/ζ = O(log T)` on `Re s ≥ 1/2`.  Unlike
`LeftLogDerivPoly237` it has no polynomial factor `(|Im s|+2)` and no `1/δ`
factor: it needs a *local* zero count (`N(T+1) - N(T) ≪ log T`), whose named
forms are `LocalZeroCountHyp182` (refuted, Phase 183) and
`LocalZeroCountHyp184` (open).  It is a `def`, not an axiom: it is the
hypothesis of the conditional theorem
`stripLogLowerGoodHeight_of_leftLogDerivSharp237`. -/
def LeftLogDerivSharp237 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 2 ≤ |s.im| → 1 / 2 ≤ s.re → s.re ≤ 1 →
    ∀ δ : ℝ, 0 < δ → ZeroSeparated237 s δ →
      ‖logDeriv riemannZeta s‖ ≤ K * Real.log (|s.im| + 2)

/-! ## 6. From the sharp bound to the strip lower bound -/

/-- **Derivative of `log ‖ζ‖` along a horizontal line.**  For `s = x + iT'` with
`s ≠ 1` and `ζ s ≠ 0`, the map `y ↦ log ‖ζ (y + iT')‖` has derivative
`Re (ζ'/ζ s)` at `x`.

`Re (log ζ)` is `log ‖ζ‖` and `(log ζ)' = ζ'/ζ`; the branch point of `log` on
the negative real axis is handled by applying `Complex.log` to `-ζ` there
(`log ‖-ζ‖ = log ‖ζ‖` and `(-ζ)'/(-ζ) = ζ'/ζ`). -/
theorem hasDerivAt_log_norm_zeta237 {x T' : ℝ}
    (h1 : ((x : ℂ) + (T' : ℂ) * Complex.I) ≠ 1)
    (hζ : riemannZeta ((x : ℂ) + (T' : ℂ) * Complex.I) ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.log ‖riemannZeta ((y : ℂ) + (T' : ℂ) * Complex.I)‖)
      (logDeriv riemannZeta ((x : ℂ) + (T' : ℂ) * Complex.I)).re x := by
  set s : ℂ := (x : ℂ) + (T' : ℂ) * Complex.I with hs
  have hζd : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
    (differentiableAt_riemannZeta h1).hasDerivAt
  have hlogDeriv : logDeriv riemannZeta s = deriv riemannZeta s / riemannZeta s := rfl
  have hlin : HasDerivAt (fun w : ℂ => w + (T' : ℂ) * Complex.I) 1 (x : ℂ) :=
    (hasDerivAt_id (x : ℂ)).add_const ((T' : ℂ) * Complex.I)
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hζ with hmem | hmem
  · have hw : HasDerivAt (fun w : ℂ => Complex.log (riemannZeta w)) (logDeriv riemannZeta s) s := by
      simpa [hlogDeriv] using hζd.clog hmem
    have hcomp : HasDerivAt (fun w : ℂ => Complex.log (riemannZeta (w + (T' : ℂ) * Complex.I)))
        (logDeriv riemannZeta s) (x : ℂ) := by
      have := hw.comp (x : ℂ) hlin
      simpa [Function.comp_def, mul_one] using this
    have h := hcomp.real_of_complex
    simpa [Complex.log_re] using h
  · have hneg : HasDerivAt (fun w : ℂ => -riemannZeta w) (-deriv riemannZeta s) s := hζd.neg
    have hw : HasDerivAt (fun w : ℂ => Complex.log (-riemannZeta w))
        ((-deriv riemannZeta s) / (-riemannZeta s)) s := hneg.clog hmem
    have hdiv : ((-deriv riemannZeta s) / (-riemannZeta s))
        = logDeriv riemannZeta s := by
      rw [neg_div_neg_eq, hlogDeriv]
    rw [hdiv] at hw
    have hcomp : HasDerivAt (fun w : ℂ => Complex.log (-riemannZeta (w + (T' : ℂ) * Complex.I)))
        (logDeriv riemannZeta s) (x : ℂ) := by
      have := hw.comp (x : ℂ) hlin
      simpa [Function.comp_def, mul_one] using this
    have h := hcomp.real_of_complex
    simpa [Complex.log_re, norm_neg] using h

/-- **MVT bound on `log ‖ζ‖` along a horizontal segment.**  If `ζ` is nonzero
and has no pole on the segment `[a, b] + iT'` and `‖ζ'/ζ‖ ≤ A` there, then

`log ‖ζ (b + iT')‖ - log ‖ζ (a + iT')‖ ≤ A·(b - a)`.

This is Lagrange's mean value theorem applied to `y ↦ log ‖ζ (y + iT')‖`,
whose derivative is `Re (ζ'/ζ)` (`hasDerivAt_log_norm_zeta237`) and is bounded
by `‖ζ'/ζ‖ ≤ A`. -/
theorem log_norm_sub_le_of_logDeriv_le237 {a b T' A : ℝ} (hab : a ≤ b)
    (hne : ∀ x ∈ Set.Icc a b, riemannZeta ((x : ℂ) + (T' : ℂ) * Complex.I) ≠ 0)
    (h1 : ∀ x ∈ Set.Icc a b, ((x : ℂ) + (T' : ℂ) * Complex.I) ≠ 1)
    (hbd : ∀ x ∈ Set.Icc a b,
      ‖logDeriv riemannZeta ((x : ℂ) + (T' : ℂ) * Complex.I)‖ ≤ A) :
    Real.log ‖riemannZeta ((b : ℂ) + (T' : ℂ) * Complex.I)‖
      - Real.log ‖riemannZeta ((a : ℂ) + (T' : ℂ) * Complex.I)‖ ≤ A * (b - a) := by
  rcases lt_or_eq_of_le hab with hlt | heq
  · have hcont : ContinuousOn
        (fun x : ℝ => Real.log ‖riemannZeta ((x : ℂ) + (T' : ℂ) * Complex.I)‖)
        (Set.Icc a b) := by
      have hcontζ : ContinuousOn
          (fun x : ℝ => riemannZeta ((x : ℂ) + (T' : ℂ) * Complex.I)) (Set.Icc a b) := by
        intro x hx
        have hpath : ContinuousAt (fun y : ℝ => (y : ℂ) + (T' : ℂ) * Complex.I) x := by
          fun_prop
        exact ContinuousAt.comp (x := x)
          (f := fun y : ℝ => (y : ℂ) + (T' : ℂ) * Complex.I)
          (differentiableAt_riemannZeta (h1 x hx)).continuousAt hpath |>.continuousWithinAt
      exact hcontζ.norm.log (fun x hx => norm_ne_zero_iff.mpr (hne x hx))
    have hderiv : ∀ x ∈ Set.Ioo a b,
        HasDerivAt (fun y : ℝ => Real.log ‖riemannZeta ((y : ℂ) + (T' : ℂ) * Complex.I)‖)
          ((logDeriv riemannZeta ((x : ℂ) + (T' : ℂ) * Complex.I)).re) x :=
      fun x hx => hasDerivAt_log_norm_zeta237
        (h1 x (Set.Ioo_subset_Icc_self hx)) (hne x (Set.Ioo_subset_Icc_self hx))
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope
        (fun y : ℝ => Real.log ‖riemannZeta ((y : ℂ) + (T' : ℂ) * Complex.I)‖)
        (fun x : ℝ => (logDeriv riemannZeta ((x : ℂ) + (T' : ℂ) * Complex.I)).re)
        hlt hcont hderiv
    have hcbd := hbd c (Set.Ioo_subset_Icc_self hc)
    have hrele : (logDeriv riemannZeta ((c : ℂ) + (T' : ℂ) * Complex.I)).re
        ≤ A := (Complex.re_le_norm _).trans hcbd
    rw [hslope] at hrele
    rw [div_le_iff₀ (sub_pos.mpr hlt)] at hrele
    exact hrele
  · subst heq
    simp

/-- **Logarithmic lower bound for the Phase 158 width.**  For `Cd2 ≥ 1`, `T ≥ 3`
and `|t| ≤ 2T`,

`log (width159 Cd2 t) ≥ -Cw·log (T+2)`

for an explicit `Cw = log (1536·2592·Cd2⁴) + 10`.  Indeed
`width = 1/(1536·log(|t|+2)·D⁴)` with `D ≤ 6·Cd2·(T+2)·log (T+2)`. -/
theorem exists_log_width_lower237 (Cd2 : ℝ) (hCd1 : 1 ≤ Cd2) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ t T : ℝ, 3 ≤ T → |t| ≤ 2 * T →
      -Cw * Real.log (T + 2) ≤ Real.log (width159 Cd2 t) := by
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd1
  have hc0 : 0 ≤ Real.log (1536 * 2592 * Cd2 ^ 4) := by
    apply Real.log_nonneg
    have h4 : (1 : ℝ) ≤ Cd2 ^ 4 := by
      simpa using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hCd1 4
    nlinarith
  refine ⟨Real.log (1536 * 2592 * Cd2 ^ 4) + 10, by linarith, fun t T hT ht => ?_⟩
  set L : ℝ := Real.log (T + 2) with hL
  have hT2 : (1 : ℝ) ≤ T + 2 := by linarith
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  have hLpos : 0 < L := by linarith
  have hlog2 : Real.log (|t| + 2) ≤ 2 * L := by
    have hle : |t| + 2 ≤ (T + 2) ^ 2 := by nlinarith [abs_nonneg t, hT]
    have h := Real.log_le_log (by linarith [abs_nonneg t]) hle
    rw [Real.log_pow] at h
    push_cast at h
    rw [hL]
    linarith
  -- `D159 Cd2 t ≤ 6·Cd2·(T+2)·L`
  have hD_le : D159 Cd2 t ≤ 6 * Cd2 * (T + 2) * L := by
    rw [D159]
    have h1 : (|t| + 3) ^ ((5 : ℝ) / 32) ≤ T + 2 := by
      have hle : |t| + 3 ≤ (T + 2) ^ 2 := by nlinarith [abs_nonneg t, hT]
      calc (|t| + 3) ^ ((5 : ℝ) / 32) ≤ ((T + 2) ^ 2) ^ ((5 : ℝ) / 32) :=
            Real.rpow_le_rpow (by linarith [abs_nonneg t]) hle (by norm_num)
        _ = (T + 2) ^ ((2 : ℝ) * (5 / 32)) := by
            rw [← Real.rpow_natCast (T + 2) 2,
              ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ T + 2)]
            norm_num
        _ = (T + 2) ^ ((5 : ℝ) / 16) := by norm_num
        _ ≤ (T + 2) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = T + 2 := Real.rpow_one _
    have h2 : 4 + Real.log (|t| + 3) ≤ 6 * L := by
      have hle : |t| + 3 ≤ (T + 2) ^ 2 := by nlinarith [abs_nonneg t, hT]
      have h := Real.log_le_log (by linarith [abs_nonneg t]) hle
      rw [Real.log_pow] at h
      push_cast at h
      have h3 : Real.log (|t| + 3) ≤ 2 * L := by rw [hL]; linarith
      have h4 : 4 ≤ 4 * L := by linarith
      linarith
    calc Cd2 * ((|t| + 3) ^ ((5 : ℝ) / 32) * (4 + Real.log (|t| + 3)))
        ≤ Cd2 * ((T + 2) * (6 * L)) := by
          apply mul_le_mul_of_nonneg_left _ hCd2pos.le
          exact mul_le_mul h1 h2
            (by linarith [Real.log_nonneg (by linarith [abs_nonneg t] : (1 : ℝ) ≤ |t| + 3)])
            (by linarith)
      _ = 6 * Cd2 * (T + 2) * L := by ring
  have hDpos : 0 < D159 Cd2 t := D159_pos hCd2pos
  have hlogD : Real.log (D159 Cd2 t) ≤ Real.log (6 * Cd2) + 2 * L := by
    have h6 : (0 : ℝ) < 6 * Cd2 := by linarith
    have h := Real.log_le_log hDpos hD_le
    have hlog6 : Real.log (6 * Cd2 * (T + 2) * L) = Real.log (6 * Cd2) + L + Real.log L := by
      rw [Real.log_mul (by positivity) hLpos.ne',
        Real.log_mul (by positivity) (by linarith : (T + 2) ≠ 0)]
    rw [hlog6] at h
    have hlogL : Real.log L ≤ L := Real.log_le_self hLpos.le
    linarith
  have hloglog : Real.log (Real.log (|t| + 2)) ≤ 2 * L := by
    calc Real.log (Real.log (|t| + 2)) ≤ Real.log (2 * L) :=
          Real.log_le_log (Real.log_pos (by linarith [abs_nonneg t])) hlog2
      _ ≤ 2 * L := Real.log_le_self (by linarith)
  -- lower bound for the width
  have hwidth_ge : 1 / (1536 * (2 * L) * (6 * Cd2 * (T + 2) * L) ^ 4)
      ≤ width159 Cd2 t := by
    rw [width159]
    apply one_div_le_one_div_of_le
      (by have := Real.log_pos (by linarith [abs_nonneg t] : (1:ℝ) < |t| + 2)
          positivity)
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hlog2 (by norm_num)
    · exact pow_le_pow_left₀ (D159_nonneg hCd2pos.le) hD_le 4
    · exact pow_nonneg (D159_nonneg hCd2pos.le) 4
    · exact mul_nonneg (by norm_num) (by linarith)
  have hlogbig : Real.log (1536 * 2592 * Cd2 ^ 4 * (T + 2) ^ 4 * L ^ 5)
      ≤ (Real.log (1536 * 2592 * Cd2 ^ 4) + 10) * L := by
    have hsplit : Real.log (1536 * 2592 * Cd2 ^ 4 * (T + 2) ^ 4 * L ^ 5)
        = Real.log (1536 * 2592 * Cd2 ^ 4) + 4 * L + 5 * Real.log L := by
      have hT2ne : (T + 2) ≠ 0 := by linarith
      rw [Real.log_mul (by positivity) (pow_ne_zero 5 hLpos.ne'),
        Real.log_mul (by positivity) (pow_ne_zero 4 hT2ne),
        Real.log_mul (by norm_num) (pow_ne_zero 4 hCd2pos.ne'),
        Real.log_pow, Real.log_pow, Real.log_pow]
      rw [← hL]
      push_cast
      ring
    rw [hsplit]
    have hlogL : Real.log L ≤ L := Real.log_le_self hLpos.le
    nlinarith
  have heqden : 1536 * (2 * L) * (6 * Cd2 * (T + 2) * L) ^ 4
      = 1536 * 2592 * Cd2 ^ 4 * (T + 2) ^ 4 * L ^ 5 := by ring
  calc -(Real.log (1536 * 2592 * Cd2 ^ 4) + 10) * L
      ≤ -Real.log (1536 * 2592 * Cd2 ^ 4 * (T + 2) ^ 4 * L ^ 5) := by linarith
    _ = Real.log (1 / (1536 * (2 * L) * (6 * Cd2 * (T + 2) * L) ^ 4)) := by
        rw [one_div, Real.log_inv, heqden]
    _ ≤ Real.log (width159 Cd2 t) := Real.log_le_log (by positivity) hwidth_ge

/-- **Lower bound for `log ‖ζ‖` on the narrow strip.**  On
`1 - width159 Cd2 T' ≤ Re ≤ 2`, Phase 160's fourth-power bound
(`exists_riemannZeta_pow_four_ge_strip160`) and the width lower bound
(`exists_log_width_lower237`) give

`log ‖ζ (σ + iT')‖ ≥ -((3·Cw + log 196608 + 2)/4)·log (T+2)`. -/
theorem strip_log_lower_narrow237 {Cd2 Cw : ℝ} (hCd1 : 1 ≤ Cd2) (hCw0 : 0 ≤ Cw)
    (h160 : ∀ s : ℂ, 2 ≤ |s.im| → 1 - width159 Cd2 s.im ≤ s.re → s.re ≤ 2 →
      riemannZeta s ≠ 0 ∧
        (width159 Cd2 s.im) ^ 3 / (196608 * Real.log (|s.im| + 2)) ≤ ‖riemannZeta s‖ ^ 4)
    (hCw : ∀ t T : ℝ, 3 ≤ T → |t| ≤ 2 * T →
      -Cw * Real.log (T + 2) ≤ Real.log (width159 Cd2 t)) :
    ∀ T T' σ : ℝ, 3 ≤ T → T ≤ T' → T' ≤ 2 * T →
      1 - width159 Cd2 T' ≤ σ → σ ≤ 2 →
      -((3 * Cw + Real.log 196608 + 2) / 4) * Real.log (T + 2)
        ≤ Real.log ‖riemannZeta ((σ : ℂ) + (T' : ℂ) * Complex.I)‖ := by
  intro T T' σ hT hT1 hT2 hσlo hσhi
  set L : ℝ := Real.log (T + 2) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  have hLpos : 0 < L := by linarith
  have hT'3 : 3 ≤ T' := le_trans hT hT1
  have hT'pos : 0 < T' := by linarith
  have hT'abs : |T'| = T' := abs_of_nonneg hT'pos.le
  set s : ℂ := (σ : ℂ) + (T' : ℂ) * Complex.I with hs
  have hsre : s.re = σ := by simp [hs]
  have hsim : s.im = T' := by simp [hs]
  have hs2 : 2 ≤ |s.im| := by rw [hsim, hT'abs]; linarith
  obtain ⟨hzne, hY4⟩ := h160 s hs2 (by rw [hsre, hsim]; exact hσlo)
    (by rw [hsre]; exact hσhi)
  have hY4pos : 0 < ‖riemannZeta s‖ ^ 4 := by
    have := norm_pos_iff.mpr hzne
    positivity
  have hlog4 : Real.log (‖riemannZeta s‖ ^ 4) = 4 * Real.log ‖riemannZeta s‖ := by
    rw [Real.log_pow]
    push_cast
    ring
  have hargpos : 0 < (width159 Cd2 T') ^ 3 / (196608 * Real.log (T' + 2)) := by
    have h1 : 0 < width159 Cd2 T' := width159_pos (t := T') (lt_of_lt_of_le zero_lt_one hCd1)
    have h2 : 0 < Real.log (T' + 2) := Real.log_pos (by linarith)
    positivity
  have hlogY4 : Real.log ((width159 Cd2 T') ^ 3 / (196608 * Real.log (T' + 2)))
      ≤ Real.log (‖riemannZeta s‖ ^ 4) := by
    rw [hsim, hT'abs] at hY4
    exact Real.log_le_log hargpos hY4
  have hwidthlog : -Cw * L ≤ Real.log (width159 Cd2 T') :=
    hCw T' T hT (by rw [hT'abs]; linarith)
  have hloglog : Real.log (Real.log (T' + 2)) ≤ 2 * L := by
    have hle : T' + 2 ≤ (T + 2) ^ 2 := by nlinarith
    have h1 : Real.log (T' + 2) ≤ 2 * L := by
      have h := Real.log_le_log (by linarith) hle
      rw [Real.log_pow] at h
      push_cast at h
      rw [hL]
      linarith
    calc Real.log (Real.log (T' + 2)) ≤ Real.log (2 * L) :=
          Real.log_le_log (Real.log_pos (by linarith)) h1
      _ ≤ 2 * L := Real.log_le_self (by linarith)
  have hsplit : Real.log ((width159 Cd2 T') ^ 3 / (196608 * Real.log (T' + 2)))
      = 3 * Real.log (width159 Cd2 T') - Real.log 196608
        - Real.log (Real.log (T' + 2)) := by
    have hwpos : 0 < width159 Cd2 T' :=
      width159_pos (t := T') (lt_of_lt_of_le zero_lt_one hCd1)
    have hlogpos : 0 < Real.log (T' + 2) := Real.log_pos (by linarith)
    rw [Real.log_div (pow_pos hwpos 3).ne' (mul_pos (by norm_num) hlogpos).ne',
      Real.log_mul (by norm_num) hlogpos.ne', Real.log_pow]
    push_cast
    ring
  rw [hsplit, hlog4] at hlogY4
  have hlog196 : 0 ≤ Real.log 196608 := Real.log_nonneg (by norm_num)
  have hfinal : -((3 * Cw + Real.log 196608 + 2) * L) ≤ 4 * Real.log ‖riemannZeta s‖ := by
    nlinarith
  have : -((3 * Cw + Real.log 196608 + 2) / 4) * L ≤ Real.log ‖riemannZeta s‖ := by
    linarith
  simpa [hs] using this

/-- **The MVT implication:** the sharp left-half bound
(`LeftLogDerivSharp237`) implies the strip lower bound
(`StripLogLowerGoodHeight237`).

Fix `T ≥ 3`, a good height `T' ∈ [T, 2T]` and `σ ∈ [1/2, 2]`.
* If `σ ≥ 1 - width159 Cd2 T'` (narrow strip), Phase 160's fourth-power bound
  and the width lower bound give `log ‖ζ‖ ≥ -A₁·log (T+2)`.
* Otherwise integrate `Re (ζ'/ζ)` from `σ` to `1 - width159 Cd2 T'` along the
  horizontal segment at height `T'` (MVT, `log_norm_sub_le_of_logDeriv_le237`).
  The good height separates the segment from every zero:
  `δ = goodHeightConst235/log (T+2)` (`ZeroSeparated237`), so the sharp bound
  gives `‖ζ'/ζ‖ ≤ 2K·log (T+2)` there, and
  `log ‖ζ (σ+iT')‖ ≥ -A₁·log (T+2) - 2K·log (T+2)`.

No `T`-dependence is lost: `T' ∈ [T, 2T]` gives `log (|T'|+2) ≤ 2 log (T+2)`. -/
theorem stripLogLowerGoodHeight_of_leftLogDerivSharp237 (hsharp : LeftLogDerivSharp237) :
    StripLogLowerGoodHeight237 := by
  obtain ⟨K, hK0, hK⟩ := hsharp
  obtain ⟨Cd2, hCd1, h160⟩ := exists_riemannZeta_pow_four_ge_strip160
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd1
  obtain ⟨Cw, hCw0, hCw⟩ := exists_log_width_lower237 Cd2 hCd1
  refine ⟨(3 * Cw + Real.log 196608 + 2) / 4 + 2 * K, by positivity, ?_⟩
  intro T hT T' hT1 hT2 hgood σ hσ1 hσ2
  set L : ℝ := Real.log (T + 2) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  have hLpos : 0 < L := by linarith
  have hT'3 : 3 ≤ T' := le_trans hT hT1
  have hT'pos : 0 < T' := by linarith
  have hT'abs : |T'| = T' := abs_of_nonneg hT'pos.le
  have hδ0 : 0 < goodHeightConst235 / Real.log (T + 2) :=
    div_pos goodHeightConst235_pos hLpos
  have hwpos : 0 < width159 Cd2 T' := width159_pos (t := T') hCd2pos
  have hwidth4 : width159 Cd2 T' ≤ 1 / 4 :=
    width159_le_quarter hCd1 (by rw [hT'abs]; linarith)
  have hlogT' : Real.log (T' + 2) ≤ 2 * L := by
    have hle : T' + 2 ≤ (T + 2) ^ 2 := by nlinarith
    have h := Real.log_le_log (by linarith) hle
    rw [Real.log_pow] at h
    push_cast at h
    rw [hL]
    linarith
  have hmain : -((3 * Cw + Real.log 196608 + 2) / 4 + 2 * K) * L
      ≤ Real.log ‖riemannZeta ((σ : ℂ) + (T' : ℂ) * Complex.I)‖ := by
    by_cases hcase : 1 - width159 Cd2 T' ≤ σ
    · have hn := strip_log_lower_narrow237 hCd1 hCw0 h160 hCw T T' σ hT hT1 hT2 hcase hσ2
      have h2KL : 0 ≤ 2 * K * L := by positivity
      nlinarith
    · push Not at hcase
      set b : ℝ := 1 - width159 Cd2 T' with hb
      have hb12 : 1 / 2 ≤ b := by rw [hb]; linarith
      have hble1 : b ≤ 1 := by rw [hb]; linarith
      have hre_eq : ∀ x : ℝ, ((x : ℂ) + (T' : ℂ) * Complex.I).re = x := fun x => by simp
      have him_eq : ∀ x : ℝ, ((x : ℂ) + (T' : ℂ) * Complex.I).im = T' := fun x => by simp
      have hsep : ∀ x ∈ Set.Icc σ b, ZeroSeparated237 ((x : ℂ) + (T' : ℂ) * Complex.I)
          (goodHeightConst235 / Real.log (T + 2)) := by
        intro x _ ρ
        have h := hgood ρ
        calc goodHeightConst235 / Real.log (T + 2) ≤ |T' - ((ρ : ℂ).im)| := h
          _ = |(((x : ℂ) + (T' : ℂ) * Complex.I) - (ρ : ℂ)).im| := by simp
          _ ≤ ‖((x : ℂ) + (T' : ℂ) * Complex.I) - (ρ : ℂ)‖ := Complex.abs_im_le_norm _
      have hne : ∀ x ∈ Set.Icc σ b, riemannZeta ((x : ℂ) + (T' : ℂ) * Complex.I) ≠ 0 := by
        intro x hx
        have him : 1 ≤ |((x : ℂ) + (T' : ℂ) * Complex.I).im| := by
          rw [him_eq x, hT'abs]
          linarith
        exact riemannZeta_ne_zero_of_zeroSeparated237 hδ0 him (hsep x hx)
      have h1 : ∀ x ∈ Set.Icc σ b, ((x : ℂ) + (T' : ℂ) * Complex.I) ≠ 1 := by
        intro x hx h
        have hre := congrArg Complex.re h
        rw [hre_eq x] at hre
        simp at hre
        have hxb := hx.2
        rw [hb] at hxb
        rw [hre] at hxb
        linarith [hwpos]
      have hbd : ∀ x ∈ Set.Icc σ b,
          ‖logDeriv riemannZeta ((x : ℂ) + (T' : ℂ) * Complex.I)‖ ≤ 2 * K * L := by
        intro x hx
        have hx1 : 1 / 2 ≤ x := le_trans hσ1 hx.1
        have hx2 : x ≤ 1 := le_trans hx.2 hble1
        have him : 2 ≤ |((x : ℂ) + (T' : ℂ) * Complex.I).im| := by
          rw [him_eq x, hT'abs]
          linarith
        have hb := hK _ him (by rw [hre_eq x]; exact hx1) (by rw [hre_eq x]; exact hx2)
          _ hδ0 (hsep x hx)
        have hlog : Real.log (|((x : ℂ) + (T' : ℂ) * Complex.I).im| + 2) ≤ 2 * L := by
          rw [him_eq x, hT'abs]
          exact hlogT'
        calc ‖logDeriv riemannZeta ((x : ℂ) + (T' : ℂ) * Complex.I)‖
            ≤ K * Real.log (|((x : ℂ) + (T' : ℂ) * Complex.I).im| + 2) := hb
          _ ≤ K * (2 * L) := mul_le_mul_of_nonneg_left hlog hK0.le
          _ = 2 * K * L := by ring
      have hmvt := log_norm_sub_le_of_logDeriv_le237 hcase.le hne h1 hbd
      have hlow := strip_log_lower_narrow237 hCd1 hCw0 h160 hCw T T' b hT hT1 hT2
        (by rw [hb]) (by linarith)
      have hbσ1 : b - σ ≤ 1 := by linarith
      have h2KL0 : 0 ≤ 2 * K * L := by positivity
      have hstep : (2 * K * L) * (b - σ) ≤ 2 * K * L := by
        calc (2 * K * L) * (b - σ) ≤ (2 * K * L) * 1 :=
              mul_le_mul_of_nonneg_left hbσ1 h2KL0
          _ = 2 * K * L := mul_one _
      have heq : -((3 * Cw + Real.log 196608 + 2) / 4 + 2 * K) * L
          = -((3 * Cw + Real.log 196608 + 2) / 4) * L - 2 * K * L := by ring
      rw [heq]
      linarith
  exact hmain

end

end ProofGen.Erdos479
