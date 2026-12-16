module

public import ProofGen.Erdos479.Phase237LeftLogDeriv
public import ProofGen.Erdos479.Phase237ChiVerticalL1
public import ProofGen.Erdos479.Phase237LChi3Rate
public import ProofGen.Erdos479.Phase234PsiRate

/-!
# Phase 251: the `L(χ₃)` analogue of the left log-derivative chain

## Goal

`Phase237LeftLogDeriv.lean` built the `ζ` chain

`ZeroSeparated237 → zero-sum estimate → LeftLogDerivPoly237`,
`LeftLogDerivSharp237 (named) → StripLogLowerGoodHeight237`,

and `Phase237LChi3Rate.lean` records the χ horizontal-edge input
`ChiHorizontalEdgeBoundGoodHeight237` as open, its analytic content being the
χ analogue of `StripLogLowerGoodHeight237`.  This file mirrors the chain for
`L(·, χ₃)`:

* `ChiZeroSeparated251` (§1): separation from the strip zeros `ZeroChi234`, and
  the consequence `L(s,χ₃) ≠ 0`;
* `norm_tsum_zeroSummandWeightChi251` (§2): the zero-sum estimate
  `‖Σ_ρ w(ρ)(1/(s−ρ) + 1/ρ)‖ ≪ (|Im s|+2)·(log(|Im s|+2)+1)²·(1+1/δ)`,
  from `summable_weightDivNormSqChi232`, `sum_weight_div_norm_le_middleChi237`
  and `tsum_compl_weightDivNormSq_le234` (the Phase 232/234 weighted χ sums);
* `ChiLeftLogDerivPoly251` and `exists_chiLeftLogDerivPoly251` (§3): the
  polynomial bound, from `logDeriv_LFunction_chi3_eq231` +
  `logDeriv_XiChi_eq235` (`L(χ₃)` is entire, so there is no pole term);
* `ChiLeftLogDerivSharp251` (§4): the sharp form, a named `def`, not an axiom;
* `ChiStripLogLower251` (§5) and
  `chiStripLogLower_of_leftLogDerivSharpChi251`: the MVT implication from the
  sharp form to the strip lower bound, mirroring
  `stripLogLowerGoodHeight_of_leftLogDerivSharp237`.

## What remains

The MVT step needs an anchor `log ‖L(b+iT')‖ ≥ −A₁·log(T+2)` for `b` in the
narrow strip `[1−width, 1]`.  For `ζ` this is Phase 160's fourth-power bound
`exists_riemannZeta_pow_four_ge_strip160`; its χ analogue is **not in the
tree** and is recorded here as the named `def` `ChiNarrowStripLower251` (the
χ version of the Phase 160 headline, fourth-power form).  Accordingly the
implication is proved with `ChiNarrowStripLower251` as an explicit named
hypothesis.  The final horizontal-edge step
(`ChiStripLogLower251 → ∃ Ch, ChiHorizontalEdgeBoundGoodHeight237 Ch`)
additionally needs a χ good-height selection and a convexity upper bound for
`L(χ₃)` on a disc, neither of which is in the tree; it is not claimed here.

Erdős 479 is OPEN.  No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Metric
open scoped Topology

noncomputable section

set_option maxHeartbeats 1000000

/-! ## 1. Separation from the zeros of `L(·, χ₃)` -/

/-- **Separation from the strip zeros of `L(χ₃)`.**  Every zero `ρ` of `L(·, χ₃)`
in the open strip (`ZeroChi234`) is at distance at least `δ` from `s`.  This is the
χ analogue of `ZeroSeparated237` and the corrected hypothesis needed for
`‖L'/L‖` bounds (the log-derivative has a pole at every zero). -/
def ChiZeroSeparated251 (s : ℂ) (δ : ℝ) : Prop :=
  ∀ ρ : ZeroChi234, δ ≤ ‖s - (ρ : ℂ)‖

/-- **`Ξχ ≠ 0` on `Re ≤ 0`:** by the symmetric functional equation
`Ξχ (1-s) = Ξχ s` (`XiChi231_one_sub231`) and nonvanishing on `Re ≥ 1`
(`XiChi231_ne_zero_of_re_ge_one232`). -/
theorem XiChi231_ne_zero_of_nonpos_re251 {s : ℂ} (hre : s.re ≤ 0) :
    XiChi231 s ≠ 0 := by
  have h1 : (1 : ℝ) ≤ (1 - s).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have h2 : XiChi231 (1 - s) ≠ 0 := XiChi231_ne_zero_of_re_ge_one232 h1
  rwa [XiChi231_one_sub231] at h2

/-- **A zero of `L(·, χ₃)` with `|Im s| ≥ 1` is a strip zero** (`ZeroChi234`).
The `Re ≥ 1` case is Mathlib nonvanishing; the `Re ≤ 0` case reflects through
`Ξχ(1-s) = Ξχ s` (the possible Γ-pole at `s = -1-2m` has `Im s = 0`, excluded). -/
theorem nontrivialLZero232_of_LFunction_eq_zero251 {s : ℂ}
    (hz : DirichletCharacter.LFunction chi3Dir226 s = 0) (him : 1 ≤ |s.im|) :
    NontrivialLZero232 s := by
  have him0 : s.im ≠ 0 := by
    intro h
    rw [h, abs_zero] at him
    linarith
  refine ⟨?_, ?_, hz⟩
  · by_contra h
    push Not at h
    have hXi : XiChi231 s ≠ 0 := XiChi231_ne_zero_of_nonpos_re251 h
    apply hXi
    by_cases hΓ : Complex.Gammaℝ (s + 1) = 0
    · rw [Complex.Gammaℝ_def] at hΓ
      have hπ : (Real.pi : ℂ) ^ (-(s + 1) / 2) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))
      obtain ⟨n, hn⟩ := (Complex.Gamma_eq_zero_iff _).mp ((mul_eq_zero.mp hΓ).resolve_left hπ)
      have him2 : ((s + 1) / 2).im = s.im / 2 := by simp
      have him' := congrArg Complex.im hn
      rw [him2] at him'
      simp at him'
      exact absurd (by linarith : s.im = 0) him0
    · rw [XiChi231_eq231 hΓ, hz]
      simp
  · by_contra h
    push Not at h
    exact chi3Dir226_LFunction_ne_zero_of_one_le_re h hz

/-- A point separated from the zeros of `L(χ₃)` (`0 < δ`, `|Im s| ≥ 1`) is not a
zero of `L(χ₃)`. -/
theorem LFunction_chi3_ne_zero_of_chiZeroSeparated251 {s : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (him : 1 ≤ |s.im|) (hsep : ChiZeroSeparated251 s δ) :
    DirichletCharacter.LFunction chi3Dir226 s ≠ 0 := by
  intro hz
  have h := hsep ⟨s, nontrivialLZero232_of_LFunction_eq_zero251 hz him⟩
  rw [sub_self, norm_zero] at h
  linarith

/-! ## 2. The χ zero-sum estimate

Mirror of `norm_tsum_zeroSummandWeight_le237` with `Zero190 ↦ ZeroChi234`,
`weight190 ↦ weightChi234`, `weightedInvNormPartial234_le ↦
sum_weight_div_norm_le_middleChi237` and `weightedNormSqTail234_le ↦
tsum_compl_weightDivNormSq_le234`. -/

/-- The constant of `norm_tsum_zeroSummandWeightChi251`. -/
noncomputable def zeroSumConstChi251 : ℝ :=
  4 * firstMomentConst234 stripBoundL231_proved232
    + 2 * tailConstChi234 stripBoundL231_proved232

theorem zeroSumConstChi251_nonneg : 0 ≤ zeroSumConstChi251 := by
  unfold zeroSumConstChi251
  have h1 := firstMomentConst234_nonneg stripBoundL231_proved232
  have h2 := tailConstChi234_nonneg stripBoundL231_proved232
  nlinarith

/-- **The χ zero-sum estimate.**  For `δ > 0` separated from the strip zeros,
`2 ≤ |Im s|` and `0 ≤ Re s ≤ 1`,

`‖Σ_ρ w(ρ)(1/(s−ρ) + 1/ρ)‖ ≤ Z·(|Im s|+2)·(log(|Im s|+2)+1)²·(1+1/δ)`

with `Z = zeroSumConstChi251`.  Split at `R = 2(|Im s|+2)`: near zeros use the
separation, `1/(s−ρ)+1/ρ = s/((s−ρ)ρ)` and `sum_weight_div_norm_le_middleChi237`;
far zeros have `‖ρ‖ ≥ 2‖s‖`, hence `‖1/(s−ρ)+1/ρ‖ ≤ 2/‖ρ‖`, and the weighted
tail is `tsum_compl_weightDivNormSq_le234`. -/
theorem norm_tsum_zeroSummandWeightChi251 {s : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ChiZeroSeparated251 s δ) (him : 2 ≤ |s.im|) (hre0 : 0 ≤ s.re)
    (hre1 : s.re ≤ 1) :
    ‖∑' ρ : ZeroChi234, (weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
      ≤ zeroSumConstChi251 * (|s.im| + 2) * (Real.log (|s.im| + 2) + 1) ^ 2
        * (1 + 1 / δ) := by
  set T : ℝ := |s.im| + 2 with hTdef
  have hT3 : 3 ≤ T := by rw [hTdef]; linarith [abs_nonneg s.im]
  have hT1 : 1 ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  -- `‖s‖ ≤ T`
  have hnorm_s : ‖s‖ ≤ T := by
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ = s.re + |s.im| := by rw [abs_of_nonneg hre0]
      _ ≤ 1 + |s.im| := by linarith
      _ ≤ T := by rw [hTdef]; linarith
  set L : ℝ := Real.log T + 1 with hLdef
  have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hL1 : 1 ≤ L := by rw [hLdef]; linarith
  have hsum : Summable fun ρ : ZeroChi234 =>
      (weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)) := by
    have h := summable_zeroSummandChi232 s
    simpa only [weightChi234] using h
  set P : Set ZeroChi234 := {ρ : ZeroChi234 | |(ρ : ℂ).im| ≤ 2 * T} with hP
  have hsplit := hsum.tsum_subtype_add_tsum_subtype_compl P
  -- near part
  have hnear : ‖∑' ρ : P, (weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
      ≤ (‖s‖ / δ) * (firstMomentConst234 stripBoundL231_proved232
          * (Real.log (2 * T + 2)) ^ 2) := by
    have hPsum : Summable fun ρ : P =>
        (weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)) := hsum.subtype _
    have hPnorm : Summable fun ρ : P =>
        ‖(weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖ := hPsum.norm
    have hPwn : Summable fun ρ : P => (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ := by
      have h := (summable_if_near_weight_div_normChi237 (R := 2 * T) (by linarith)).subtype
        (· ∈ P)
      refine h.congr fun ρ => ?_
      exact ite_eq_left ρ.2
    refine (norm_tsum_le_tsum_norm hPnorm).trans ?_
    have hstep : (∑' ρ : P, ‖(weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
        ≤ ∑' ρ : P, (‖s‖ / δ) * ((weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖) := by
      refine Summable.tsum_le_tsum (fun ρ => ?_) hPnorm (hPwn.mul_left _)
      have hρ0 : (ρ : ℂ) ≠ 0 := nontrivialLZero232_ne_zero ρ
      have hsρ : s ≠ (ρ : ℂ) := by
        intro h
        have h' := hsep ρ
        rw [h, sub_self, norm_zero] at h'
        linarith
      have hρnorm : (0 : ℝ) < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr hρ0
      have hsepρ : δ ≤ ‖s - (ρ : ℂ)‖ := hsep ρ
      have hident : 1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)
          = s / ((s - (ρ : ℂ)) * (ρ : ℂ)) := by
        field_simp [sub_ne_zero.mpr hsρ, hρ0]
        ring
      calc ‖(weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
          = (weightChi234 ρ : ℝ) * (‖s‖ / (‖s - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖)) := by
            rw [hident, norm_mul, norm_div, norm_mul, Complex.norm_natCast]
        _ ≤ (weightChi234 ρ : ℝ) * (‖s‖ / (δ * ‖(ρ : ℂ)‖)) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right hsepρ (norm_nonneg _)
        _ = (‖s‖ / δ) * ((weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖) := by
            field_simp
    refine hstep.trans ?_
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hconv : (∑' ρ : P, (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖)
        = ∑' ρ : ZeroChi234,
            (if |(ρ : ℂ).im| ≤ 2 * T then (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ else 0) := by
      rw [tsum_subtype P (fun ρ : ZeroChi234 => (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖)]
      refine tsum_congr fun ρ => ?_
      by_cases h : |(ρ : ℂ).im| ≤ 2 * T
      · rw [Set.indicator_of_mem (show ρ ∈ P from h), ite_eq_left h]
      · rw [Set.indicator_of_notMem (show ρ ∉ P from h), ite_eq_right h]
    rw [hconv, tsum_ite_im_le_eq_sumChi237]
    exact sum_weight_div_norm_le_middleChi237 hT3
  -- far part
  have hfar : ‖∑' ρ : ↑Pᶜ, (weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
      ≤ (2 * ‖s‖) * (tailConstChi234 stripBoundL231_proved232
          * (Real.log (T + 2) / (T + 2))) := by
    have hPsum : Summable fun ρ : ↑Pᶜ =>
        (weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)) := hsum.subtype _
    have hPnorm : Summable fun ρ : ↑Pᶜ =>
        ‖(weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖ := hPsum.norm
    have hPw2 : Summable fun ρ : ↑Pᶜ => (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 :=
      (summable_weightDivNormSqChi232 stripBoundL231_proved232).subtype _
    refine (norm_tsum_le_tsum_norm hPnorm).trans ?_
    have hstep : (∑' ρ : ↑Pᶜ, ‖(weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖)
        ≤ ∑' ρ : ↑Pᶜ, (2 * ‖s‖) * ((weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
      refine Summable.tsum_le_tsum (fun ρ => ?_) hPnorm (hPw2.mul_left _)
      have hp : 2 * T < |(ρ : ℂ).im| := lt_of_not_ge ρ.2
      have hρnorm : 2 * ‖s‖ ≤ ‖(ρ : ℂ)‖ := by
        have h1 : |(ρ : ℂ).im| ≤ ‖(ρ : ℂ)‖ := Complex.abs_im_le_norm _
        linarith
      have hgeom : ‖(ρ : ℂ)‖ / 2 ≤ ‖s - (ρ : ℂ)‖ := by
        have h := norm_sub_norm_le (ρ : ℂ) s
        rw [norm_sub_rev] at h
        linarith
      have hρ0 : (ρ : ℂ) ≠ 0 := nontrivialLZero232_ne_zero (ρ : ZeroChi234)
      have hρpos : (0 : ℝ) < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr hρ0
      have hden : s - (ρ : ℂ) ≠ 0 := by
        intro h
        have h0 : ‖s - (ρ : ℂ)‖ = 0 := by rw [h, norm_zero]
        linarith
      have hident : 1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)
          = s / ((s - (ρ : ℂ)) * (ρ : ℂ)) := by
        field_simp [hden, hρ0]
        ring
      calc ‖(weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
          = (weightChi234 ρ : ℝ) * (‖s‖ / (‖s - (ρ : ℂ)‖ * ‖(ρ : ℂ)‖)) := by
            rw [hident, norm_mul, norm_div, norm_mul, Complex.norm_natCast]
        _ ≤ (weightChi234 ρ : ℝ) * (‖s‖ / ((‖(ρ : ℂ)‖ / 2) * ‖(ρ : ℂ)‖)) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right hgeom (norm_nonneg _)
        _ = (2 * ‖s‖) * ((weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
            have hρn : ‖(ρ : ℂ)‖ ≠ 0 := hρpos.ne'
            field_simp
    refine hstep.trans ?_
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- the weighted tail over `|Im ρ| > 2T` is at most the tail outside `‖ρ‖ ≤ 2T`
    set u : Finset ZeroChi234 := (finite_norm_le234 (2 * T)).toFinset with hudef
    have hu : ∀ ρ : ZeroChi234, ρ ∉ u → 2 * T ≤ ‖((ρ : ZeroChi234) : ℂ)‖ := by
      intro ρ hρ
      have h : ¬ ‖((ρ : ZeroChi234) : ℂ)‖ ≤ 2 * T :=
        fun hle => hρ ((finite_norm_le234 (2 * T)).mem_toFinset.mpr hle)
      linarith
    have htail := tsum_compl_weightDivNormSq_le234 stripBoundL231_proved232 u
      (by linarith : (0 : ℝ) ≤ T) hu
    have hnotu : ∀ ρ : ↑Pᶜ, (ρ : ZeroChi234) ∉ u := by
      intro ρ hmem
      have hle : ‖((ρ : ZeroChi234) : ℂ)‖ ≤ 2 * T :=
        (finite_norm_le234 (2 * T)).mem_toFinset.mp hmem
      have hgt : 2 * T < ‖((ρ : ZeroChi234) : ℂ)‖ :=
        lt_of_lt_of_le (lt_of_not_ge ρ.2) (Complex.abs_im_le_norm _)
      linarith
    have hcomp : (∑' ρ : ZeroChi234,
          if ρ ∉ u then (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 else 0)
        = ∑' ρ : {ρ : ZeroChi234 // ρ ∉ u},
          (weightChi234 (ρ : ZeroChi234) : ℝ) / ‖((ρ : ZeroChi234) : ℂ)‖ ^ 2 := by
      have h := tsum_subtype {ρ : ZeroChi234 | ρ ∉ u}
        (fun ρ : ZeroChi234 => (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
      simp only [Set.indicator, Set.mem_ofPred_eq] at h
      exact h.symm
    have hbase : Summable fun ρ : ZeroChi234 =>
        if ρ ∉ u then (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 else 0 :=
      Summable.of_nonneg_of_le (fun ρ => by positivity) (fun ρ => by
        by_cases h : ρ ∈ u
        · rw [ite_eq_right (not_not.mpr h)]
          positivity
        · rw [ite_eq_left (show ρ ∉ u from h)]
          exact le_rfl) (summable_weightDivNormSqChi232 stripBoundL231_proved232)
    calc (∑' ρ : ↑Pᶜ, (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
        = ∑' ρ : ↑Pᶜ, (if (ρ : ZeroChi234) ∉ u then
            (weightChi234 (ρ : ZeroChi234) : ℝ) / ‖((ρ : ZeroChi234) : ℂ)‖ ^ 2 else 0) := by
          refine tsum_congr fun ρ => ?_
          rw [ite_eq_left (hnotu ρ)]
      _ ≤ ∑' ρ : ZeroChi234,
            (if ρ ∉ u then (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 else 0) :=
          Summable.tsum_subtype_le
            (f := fun ρ : ZeroChi234 =>
              if ρ ∉ u then (weightChi234 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 else 0)
            (β := Pᶜ) (fun _ => by positivity) hbase
      _ = ∑' ρ : {ρ : ZeroChi234 // ρ ∉ u},
            (weightChi234 (ρ : ZeroChi234) : ℝ) / ‖((ρ : ZeroChi234) : ℂ)‖ ^ 2 := hcomp
      _ ≤ tailConstChi234 stripBoundL231_proved232 * (Real.log (T + 2) / (T + 2)) := htail
  -- arithmetic
  have hlog2T : Real.log (2 * T + 2) ≤ 2 * L := by
    have harg : (0 : ℝ) < 2 * T + 2 := by linarith
    have hsq : 2 * T + 2 ≤ T ^ 2 := by nlinarith
    calc Real.log (2 * T + 2) ≤ Real.log (T ^ 2) := Real.log_le_log harg hsq
      _ = 2 * Real.log T := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 2 * L := by rw [hLdef]; linarith
  have hC10 : (0 : ℝ) ≤ firstMomentConst234 stripBoundL231_proved232 :=
    firstMomentConst234_nonneg stripBoundL231_proved232
  have hC20 : (0 : ℝ) ≤ tailConstChi234 stripBoundL231_proved232 :=
    tailConstChi234_nonneg stripBoundL231_proved232
  have h1δ : (1 : ℝ) ≤ 1 + 1 / δ := by
    have : 0 ≤ 1 / δ := by positivity
    linarith
  have hinvδ : (1 / δ) ≤ 1 + 1 / δ := by
    have : 0 ≤ 1 / δ := by positivity
    linarith
  have hnear' : ‖∑' ρ : P, (weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
      ≤ 4 * firstMomentConst234 stripBoundL231_proved232 * T * L ^ 2 * (1 + 1 / δ) := by
    refine hnear.trans ?_
    have hlog0 : 0 ≤ Real.log (2 * T + 2) := Real.log_nonneg (by linarith)
    have hsq : (Real.log (2 * T + 2)) ^ 2 ≤ (2 * L) ^ 2 :=
      pow_le_pow_left₀ hlog0 hlog2T 2
    have hstep : (‖s‖ / δ) * (firstMomentConst234 stripBoundL231_proved232
          * (Real.log (2 * T + 2)) ^ 2)
        ≤ (T / δ) * (firstMomentConst234 stripBoundL231_proved232 * (2 * L) ^ 2) := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right hnorm_s hδ.le
      · exact mul_le_mul_of_nonneg_left hsq hC10
      · positivity
      · positivity
    refine hstep.trans ?_
    have heq : (T / δ) * (firstMomentConst234 stripBoundL231_proved232 * (2 * L) ^ 2)
        = 4 * firstMomentConst234 stripBoundL231_proved232 * T * L ^ 2 * (1 / δ) := by
      ring
    rw [heq]
    have h4 : (0 : ℝ) ≤ 4 * firstMomentConst234 stripBoundL231_proved232 * T * L ^ 2 := by
      positivity
    have h5 : 4 * firstMomentConst234 stripBoundL231_proved232 * T * L ^ 2 * (1 / δ)
        ≤ 4 * firstMomentConst234 stripBoundL231_proved232 * T * L ^ 2 * (1 + 1 / δ) :=
      mul_le_mul_of_nonneg_left hinvδ h4
    exact h5
  have hfar' : ‖∑' ρ : ↑Pᶜ, (weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
      ≤ 2 * tailConstChi234 stripBoundL231_proved232 * T * L ^ 2 * (1 + 1 / δ) := by
    refine hfar.trans ?_
    have hfrac : Real.log (T + 2) / (T + 2) ≤ L := by
      have h3 : Real.log (T + 2) ≤ L := by
        rw [hLdef]
        have hle : T + 2 ≤ 2 * T := by linarith
        have h := Real.log_le_log (by linarith) hle
        rw [Real.log_mul (by norm_num) (by linarith : T ≠ 0)] at h
        have h2 : Real.log 2 ≤ 1 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          linarith [Real.exp_one_gt_d9]
        linarith
      have h2 : Real.log (T + 2) / (T + 2) ≤ Real.log (T + 2) := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < T + 2)]
        have h1 : (0 : ℝ) ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
        nlinarith
      exact h2.trans h3
    have hstep : (2 * ‖s‖) * (tailConstChi234 stripBoundL231_proved232
          * (Real.log (T + 2) / (T + 2)))
        ≤ (2 * T) * (tailConstChi234 stripBoundL231_proved232 * L) := by
      apply mul_le_mul
      · linarith
      · exact mul_le_mul_of_nonneg_left hfrac hC20
      · exact mul_nonneg hC20 (div_nonneg (Real.log_nonneg (by linarith)) (by linarith))
      · linarith
    refine hstep.trans ?_
    have heq : (2 * T) * (tailConstChi234 stripBoundL231_proved232 * L)
        = 2 * tailConstChi234 stripBoundL231_proved232 * T * L := by ring
    rw [heq]
    have hL2 : L ≤ L ^ 2 := by nlinarith
    have hbase0 : (0 : ℝ) ≤ 2 * tailConstChi234 stripBoundL231_proved232 * T := by
      positivity
    have h1 : 2 * tailConstChi234 stripBoundL231_proved232 * T * L
        ≤ 2 * tailConstChi234 stripBoundL231_proved232 * T * L ^ 2 :=
      mul_le_mul_of_nonneg_left hL2 hbase0
    refine h1.trans ?_
    exact le_mul_of_one_le_right (by positivity) h1δ
  rw [← hsplit]
  calc ‖(∑' ρ : P, (weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)))
        + ∑' ρ : ↑Pᶜ, (weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
      ≤ ‖∑' ρ : P, (weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖
        + ‖∑' ρ : ↑Pᶜ, (weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))‖ :=
        norm_add_le _ _
    _ ≤ 4 * firstMomentConst234 stripBoundL231_proved232 * T * L ^ 2 * (1 + 1 / δ)
        + 2 * tailConstChi234 stripBoundL231_proved232 * T * L ^ 2 * (1 + 1 / δ) :=
        add_le_add hnear' hfar'
    _ = zeroSumConstChi251 * (|s.im| + 2) * (Real.log (|s.im| + 2) + 1) ^ 2
        * (1 + 1 / δ) := by
        unfold zeroSumConstChi251
        rw [← hTdef, ← hLdef]
        ring

/-! ## 3. The χ left-half log-derivative bound (polynomial form) -/

/-- **χ left-half log-derivative bound (polynomial form).**  For
`1/2 - c ≤ Re s ≤ 1`, `2 ≤ |Im s|` and `s` separated from the `L(χ₃)` zeros by
`δ`,

`‖L'/L s‖ ≤ K·(|Im s|+2)·(log(|Im s|+2)+1)²·(1+1/δ)`.

This is the χ analogue of `LeftLogDerivPoly237`; the polynomial factor and
`1/δ` are what the Hadamard zero sum honestly gives.  Separation implies
`L(s,χ₃) ≠ 0`. -/
def ChiLeftLogDerivPoly251 (c K : ℝ) : Prop :=
  ∀ s : ℂ, 2 ≤ |s.im| → 1 / 2 - c ≤ s.re → s.re ≤ 1 →
    ∀ δ : ℝ, 0 < δ → ChiZeroSeparated251 s δ →
      ‖logDeriv (DirichletCharacter.LFunction chi3Dir226) s‖
        ≤ K * (|s.im| + 2) * (Real.log (|s.im| + 2) + 1) ^ 2 * (1 + 1 / δ)

/-- **The χ polynomial bound holds** for `c ≤ 1/2` (so that `Re s ≥ 0`): some
`K > 0` satisfies `ChiLeftLogDerivPoly251 c K`.

From `logDeriv_LFunction_chi3_eq231`,
`L'/L s = B + Σ_ρ w(ρ)(1/(s-ρ)+1/ρ) - (log 3)/2 + (log π)/2 - ψ((s+1)/2)/2`
(no pole term: `L(χ₃)` is entire).  The zero sum is
`≪ (|Im s|+2)(log+1)²(1+1/δ)` (`norm_tsum_zeroSummandWeightChi251`),
`ψ((s+1)/2) ≪ log(|Im s|+2)` (`exists_norm_digamma_le_log_of_half_le_re196`,
using `1/2 ≤ Re ((s+1)/2) ≤ 1`), and the rest is constant. -/
theorem exists_chiLeftLogDerivPoly251 (c : ℝ) (hc : c ≤ 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ChiLeftLogDerivPoly251 c K := by
  obtain ⟨A, B, _hmult, hfact⟩ := xiChiAffineFactorization232_proved234
  obtain ⟨Cψ, hCψ0, hCψ⟩ := exists_norm_digamma_le_log_of_half_le_re196
  have hZ0 : (0 : ℝ) ≤ zeroSumConstChi251 := zeroSumConstChi251_nonneg
  refine ⟨‖B‖ + Cψ + zeroSumConstChi251 + (1 / 2) * ‖Complex.log (3 : ℂ)‖
      + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ + 1, by positivity, ?_⟩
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
  have hLne : DirichletCharacter.LFunction chi3Dir226 s ≠ 0 :=
    LFunction_chi3_ne_zero_of_chiZeroSeparated251 hδ him1 hsep
  have hoff : ∀ ρ : {ρ : ℂ // NontrivialLZero232 ρ}, s ≠ (ρ : ℂ) := by
    intro ρ h
    have h' := hsep ρ
    rw [h, sub_self, norm_zero] at h'
    linarith
  rw [logDeriv_LFunction_chi3_eq231 (s := s) (by linarith) hLne]
  set Z : ℂ := ∑' ρ : ZeroChi234,
    (weightChi234 ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)) with hZdef
  have hξ : logDeriv XiChi231 s = B + Z := by
    have h := logDeriv_XiChi_eq235 (A := A) (B := B) hfact (s := s) hoff
    have hconv : (∑' ρ : {ρ : ℂ // NontrivialLZero232 ρ},
          (zeroWeightChi232 (ρ : ℂ) : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))) = Z :=
      tsum_congr fun ρ => by rw [weightChi234]
    rwa [hconv] at h
  rw [hξ]
  have hZb : ‖Z‖ ≤ zeroSumConstChi251 * T * L ^ 2 * (1 + 1 / δ) := by
    rw [hZdef]
    exact norm_tsum_zeroSummandWeightChi251 hδ hsep him hre0 hre1
  have hZ : ‖B + Z‖ ≤ (‖B‖ + zeroSumConstChi251) * TL := by
    have hZb' : ‖Z‖ ≤ zeroSumConstChi251 * TL := by
      calc ‖Z‖ ≤ zeroSumConstChi251 * T * L ^ 2 * (1 + 1 / δ) := hZb
        _ = zeroSumConstChi251 * TL := by rw [hTLdef]; ring
    calc ‖B + Z‖ ≤ ‖B‖ + ‖Z‖ := norm_add_le _ _
      _ ≤ ‖B‖ + zeroSumConstChi251 * TL := by linarith
      _ ≤ (‖B‖ + zeroSumConstChi251) * TL := by
          rw [add_mul]
          linarith [le_mul_of_one_le_right (norm_nonneg B) hTL1]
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
  have hψ : ‖(1 / 2 : ℂ) * Complex.digamma ((s + 1) / 2)‖ ≤ Cψ * TL := by
    have hwre : ((s + 1) / 2).re = (s.re + 1) / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_re]
      norm_num
      ring
    have hwre0 : 1 / 2 ≤ ((s + 1) / 2).re := by rw [hwre]; linarith
    have hwre1 : ((s + 1) / 2).re ≤ 1 := by rw [hwre]; linarith
    have hwim : 1 ≤ |((s + 1) / 2).im| := by
      have h2 : ((s + 1) / 2).im = s.im / 2 := by simp
      rw [h2, abs_div]
      norm_num
      linarith
    have hbound : ‖Complex.digamma ((s + 1) / 2)‖ ≤ Cψ * L := by
      refine (hCψ _ hwre0 hwre1 hwim).trans ?_
      apply mul_le_mul_of_nonneg_left _ hCψ0
      have h1 : |((s + 1) / 2).im| = |s.im| / 2 := by
        rw [show ((s + 1) / 2).im = s.im / 2 by simp, abs_div]
        norm_num
      rw [h1, hLdef, hTdef]
      have h0 : (0 : ℝ) < |s.im| / 2 + 2 := by linarith [abs_nonneg s.im]
      have hle : |s.im| / 2 + 2 ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
      linarith [Real.log_le_log h0 hle]
    calc ‖(1 / 2 : ℂ) * Complex.digamma ((s + 1) / 2)‖
        = (1 / 2) * ‖Complex.digamma ((s + 1) / 2)‖ := by
          rw [norm_mul]
          norm_num
      _ ≤ (1 / 2) * (Cψ * L) := by nlinarith [hbound]
      _ ≤ Cψ * L := by nlinarith [hCψ0, hL1]
      _ ≤ Cψ * TL := mul_le_mul_of_nonneg_left hLTL hCψ0
  have hlog3 : ‖(1 / 2 : ℂ) * Complex.log (3 : ℂ)‖
      ≤ ((1 / 2) * ‖Complex.log (3 : ℂ)‖) * TL := by
    rw [norm_mul]
    have h : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h]
    exact le_mul_of_one_le_right (by positivity) hTL1
  have hlogπ : ‖(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ)‖
      ≤ ((1 / 2) * ‖Complex.log (Real.pi : ℂ)‖) * TL := by
    rw [norm_mul]
    have h : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h]
    exact le_mul_of_one_le_right (by positivity) hTL1
  have htri : ‖(B + Z) - (1 / 2) * Complex.log (3 : ℂ) + (1 / 2) * Complex.log (Real.pi : ℂ)
        - (1 / 2) * Complex.digamma ((s + 1) / 2)‖
      ≤ ‖B + Z‖ + ‖(1 / 2) * Complex.log (3 : ℂ)‖
        + ‖(1 / 2) * Complex.log (Real.pi : ℂ)‖
        + ‖(1 / 2) * Complex.digamma ((s + 1) / 2)‖ := by
    have e1 := norm_sub_le ((B + Z) - (1 / 2) * Complex.log (3 : ℂ)
      + (1 / 2) * Complex.log (Real.pi : ℂ)) ((1 / 2) * Complex.digamma ((s + 1) / 2))
    have e2 := norm_add_le ((B + Z) - (1 / 2) * Complex.log (3 : ℂ))
      ((1 / 2) * Complex.log (Real.pi : ℂ))
    have e3 := norm_sub_le (B + Z) ((1 / 2) * Complex.log (3 : ℂ))
    linarith [e1, e2, e3]
  refine htri.trans ?_
  have hsum4 : ‖B + Z‖ + ‖(1 / 2) * Complex.log (3 : ℂ)‖
        + ‖(1 / 2) * Complex.log (Real.pi : ℂ)‖
        + ‖(1 / 2) * Complex.digamma ((s + 1) / 2)‖
      ≤ (‖B‖ + Cψ + zeroSumConstChi251 + (1 / 2) * ‖Complex.log (3 : ℂ)‖
          + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ + 1) * TL := by
    have h1 : ‖B + Z‖ + ‖(1 / 2) * Complex.log (3 : ℂ)‖
          + ‖(1 / 2) * Complex.log (Real.pi : ℂ)‖
          + ‖(1 / 2) * Complex.digamma ((s + 1) / 2)‖
        ≤ (‖B‖ + zeroSumConstChi251) * TL + ((1 / 2) * ‖Complex.log (3 : ℂ)‖) * TL
          + ((1 / 2) * ‖Complex.log (Real.pi : ℂ)‖) * TL + Cψ * TL := by
      linarith [hZ, hlog3, hlogπ, hψ]
    refine h1.trans ?_
    have h2 : (‖B‖ + zeroSumConstChi251) * TL + ((1 / 2) * ‖Complex.log (3 : ℂ)‖) * TL
          + ((1 / 2) * ‖Complex.log (Real.pi : ℂ)‖) * TL + Cψ * TL
        = (‖B‖ + zeroSumConstChi251 + (1 / 2) * ‖Complex.log (3 : ℂ)‖
            + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ + Cψ) * TL := by ring
    rw [h2]
    apply mul_le_mul_of_nonneg_right _ (by linarith : (0 : ℝ) ≤ TL)
    linarith
  refine hsum4.trans ?_
  have hgoal : (‖B‖ + Cψ + zeroSumConstChi251 + (1 / 2) * ‖Complex.log (3 : ℂ)‖
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ + 1) * TL
      = (‖B‖ + Cψ + zeroSumConstChi251 + (1 / 2) * ‖Complex.log (3 : ℂ)‖
        + (1 / 2) * ‖Complex.log (Real.pi : ℂ)‖ + 1) * T * L ^ 2 * (1 + 1 / δ) := by
    rw [hTLdef]
    ring
  rw [hgoal]

/-! ## 4. The sharp form (named input) -/

/-- **Sharp χ left-half log-derivative bound (named input, Phase 251).**  There is
`K > 0` such that for `1/2 ≤ Re s ≤ 1`, `2 ≤ |Im s|` and `s` separated from the
`L(χ₃)` strip zeros by `δ`,

`‖L'/L s‖ ≤ K·log(|Im s| + 2)`.

This is the χ analogue of `LeftLogDerivSharp237`: the classical sharp bound
`L'/L = O(log T)` on `Re s ≥ 1/2`, needing a *local* zero count for `L(χ₃)`.
It is a `def`, not an axiom: it is the hypothesis of
`chiStripLogLower_of_leftLogDerivSharpChi251`. -/
def ChiLeftLogDerivSharp251 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 2 ≤ |s.im| → 1 / 2 ≤ s.re → s.re ≤ 1 →
    ∀ δ : ℝ, 0 < δ → ChiZeroSeparated251 s δ →
      ‖logDeriv (DirichletCharacter.LFunction chi3Dir226) s‖
        ≤ K * Real.log (|s.im| + 2)

/-! ## 5. From the sharp bound to the χ strip lower bound -/

/-- **χ narrow-strip lower bound (named input, Phase 251).**  The χ analogue of
Phase 160's headline `exists_riemannZeta_pow_four_ge_strip160`: there is
`Cd2 ≥ 1` such that on `2 ≤ |Im s|`, `1 - width159 Cd2 (Im s) ≤ Re s ≤ 2`,
`L(s,χ₃) ≠ 0` and

`(width159 Cd2 (Im s))³/(196608·log(|Im s|+2)) ≤ ‖L(s,χ₃)‖⁴`.

For `ζ` this is proved from the 3-4-1 inequality plus the functional equation
(Phase 160); for `L(χ₃)` the same route needs the χ functional equation in
strip form and the χ 3-4-1 derivative transfer, which are **not in the tree**.
It is a `def`, not an axiom. -/
def ChiNarrowStripLower251 : Prop :=
  ∃ Cd2 : ℝ, 1 ≤ Cd2 ∧ ∀ s : ℂ, 2 ≤ |s.im| →
    1 - width159 Cd2 s.im ≤ s.re → s.re ≤ 2 →
      DirichletCharacter.LFunction chi3Dir226 s ≠ 0 ∧
        (width159 Cd2 s.im) ^ 3 / (196608 * Real.log (|s.im| + 2))
          ≤ ‖DirichletCharacter.LFunction chi3Dir226 s‖ ^ 4

/-- **Named missing input (Phase 251, χ form).**  Lower bound for
`log ‖L(·,χ₃)‖` on the strip `Re ∈ [1/2, 2]` at a good height: there is `A ≥ 0`
such that at every good height `T' ∈ [T, 2T]` (`T ≥ 3`), separated from the
`L(χ₃)` strip zeros by `goodHeightConst235/log (T+2)`,
`log ‖L(σ+iT',χ₃)‖ ≥ -A·log (T+2)` for all `σ ∈ [1/2, 2]`.

This is the χ analogue of `StripLogLowerGoodHeight237` and the analytic content
of `ChiHorizontalEdgeBoundGoodHeight237` (`Phase237LChi3Rate.lean`).  It is a
`def`, not an axiom: it is the conclusion of
`chiStripLogLower_of_leftLogDerivSharpChi251`. -/
def ChiStripLogLower251 : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 3 ≤ T → ∀ T' : ℝ, T ≤ T' → T' ≤ 2 * T →
    (∀ ρ : ZeroChi234, goodHeightConst235 / Real.log (T + 2) ≤ |T' - ((ρ : ℂ).im)|) →
    ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 →
      -A * Real.log (T + 2) ≤
        Real.log ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + (T' : ℂ) * Complex.I)‖

/-- **Narrow-strip lower bound for `log ‖L(χ₃)‖`** (χ analogue of
`strip_log_lower_narrow237`): from the fourth-power χ lower bound
(`ChiNarrowStripLower251`) and the width lower bound, for
`3 ≤ T ≤ T' ≤ 2T` and `1 - width159 Cd2 T' ≤ σ ≤ 2`,

`log ‖L(σ+iT',χ₃)‖ ≥ -((3·Cw + log 196608 + 2)/4)·log (T+2)`. -/
theorem strip_log_lower_narrow_chi251 {Cd2 Cw : ℝ} (hCd1 : 1 ≤ Cd2) (_hCw0 : 0 ≤ Cw)
    (h160 : ∀ s : ℂ, 2 ≤ |s.im| → 1 - width159 Cd2 s.im ≤ s.re → s.re ≤ 2 →
      DirichletCharacter.LFunction chi3Dir226 s ≠ 0 ∧
        (width159 Cd2 s.im) ^ 3 / (196608 * Real.log (|s.im| + 2))
          ≤ ‖DirichletCharacter.LFunction chi3Dir226 s‖ ^ 4)
    (hCw : ∀ t T : ℝ, 3 ≤ T → |t| ≤ 2 * T →
      -Cw * Real.log (T + 2) ≤ Real.log (width159 Cd2 t)) :
    ∀ T T' σ : ℝ, 3 ≤ T → T ≤ T' → T' ≤ 2 * T →
      1 - width159 Cd2 T' ≤ σ → σ ≤ 2 →
      -((3 * Cw + Real.log 196608 + 2) / 4) * Real.log (T + 2)
        ≤ Real.log ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + (T' : ℂ) * Complex.I)‖ := by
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
  have hY4pos : 0 < ‖DirichletCharacter.LFunction chi3Dir226 s‖ ^ 4 := by
    have := norm_pos_iff.mpr hzne
    positivity
  have hlog4 : Real.log (‖DirichletCharacter.LFunction chi3Dir226 s‖ ^ 4)
      = 4 * Real.log ‖DirichletCharacter.LFunction chi3Dir226 s‖ := by
    rw [Real.log_pow]
    push_cast
    ring
  have hargpos : 0 < (width159 Cd2 T') ^ 3 / (196608 * Real.log (T' + 2)) := by
    have h1 : 0 < width159 Cd2 T' := width159_pos (t := T') (lt_of_lt_of_le zero_lt_one hCd1)
    have h2 : 0 < Real.log (T' + 2) := Real.log_pos (by linarith)
    positivity
  have hlogY4 : Real.log ((width159 Cd2 T') ^ 3 / (196608 * Real.log (T' + 2)))
      ≤ Real.log (‖DirichletCharacter.LFunction chi3Dir226 s‖ ^ 4) := by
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
  have hfinal : -((3 * Cw + Real.log 196608 + 2) * L)
      ≤ 4 * Real.log ‖DirichletCharacter.LFunction chi3Dir226 s‖ := by
    nlinarith
  have : -((3 * Cw + Real.log 196608 + 2) / 4) * L
      ≤ Real.log ‖DirichletCharacter.LFunction chi3Dir226 s‖ := by
    linarith
  simpa [hs] using this

/-- **Derivative of `log ‖L(·,χ₃)‖` along a horizontal line.**  For
`L(s,χ₃) ≠ 0`, the map `y ↦ log ‖L(y+iT',χ₃)‖` has derivative `Re (L'/L s)` at
`x`.  `L(χ₃)` is entire (no pole), so unlike `hasDerivAt_log_norm_zeta237` there
is no `s ≠ 1` condition. -/
theorem hasDerivAt_log_norm_L251 {x T' : ℝ}
    (hL : DirichletCharacter.LFunction chi3Dir226 ((x : ℂ) + (T' : ℂ) * Complex.I) ≠ 0) :
    HasDerivAt (fun y : ℝ =>
        Real.log ‖DirichletCharacter.LFunction chi3Dir226 ((y : ℂ) + (T' : ℂ) * Complex.I)‖)
      (logDeriv (DirichletCharacter.LFunction chi3Dir226)
        ((x : ℂ) + (T' : ℂ) * Complex.I)).re x := by
  set s : ℂ := (x : ℂ) + (T' : ℂ) * Complex.I with hs
  have hLd : HasDerivAt (DirichletCharacter.LFunction chi3Dir226)
      (deriv (DirichletCharacter.LFunction chi3Dir226) s) s :=
    (chi3Dir226_differentiable_LFunction s).hasDerivAt
  have hlogDeriv : logDeriv (DirichletCharacter.LFunction chi3Dir226) s
      = deriv (DirichletCharacter.LFunction chi3Dir226) s
        / DirichletCharacter.LFunction chi3Dir226 s := rfl
  have hlin : HasDerivAt (fun w : ℂ => w + (T' : ℂ) * Complex.I) 1 (x : ℂ) :=
    (hasDerivAt_id (x : ℂ)).add_const ((T' : ℂ) * Complex.I)
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hL with hmem | hmem
  · have hw : HasDerivAt (fun w : ℂ => Complex.log (DirichletCharacter.LFunction chi3Dir226 w))
        (logDeriv (DirichletCharacter.LFunction chi3Dir226) s) s := by
      simpa [hlogDeriv] using hLd.clog hmem
    have hcomp : HasDerivAt (fun w : ℂ =>
          Complex.log (DirichletCharacter.LFunction chi3Dir226 (w + (T' : ℂ) * Complex.I)))
        (logDeriv (DirichletCharacter.LFunction chi3Dir226) s) (x : ℂ) := by
      have := hw.comp (x : ℂ) hlin
      simpa [Function.comp_def, mul_one] using this
    have h := hcomp.real_of_complex
    simpa [Complex.log_re] using h
  · have hneg : HasDerivAt (fun w : ℂ => -DirichletCharacter.LFunction chi3Dir226 w)
        (-deriv (DirichletCharacter.LFunction chi3Dir226) s) s := hLd.neg
    have hw : HasDerivAt (fun w : ℂ => Complex.log (-DirichletCharacter.LFunction chi3Dir226 w))
        ((-deriv (DirichletCharacter.LFunction chi3Dir226) s)
          / (-DirichletCharacter.LFunction chi3Dir226 s)) s := hneg.clog hmem
    have hdiv : ((-deriv (DirichletCharacter.LFunction chi3Dir226) s)
          / (-DirichletCharacter.LFunction chi3Dir226 s))
        = logDeriv (DirichletCharacter.LFunction chi3Dir226) s := by
      rw [neg_div_neg_eq, hlogDeriv]
    rw [hdiv] at hw
    have hcomp : HasDerivAt (fun w : ℂ =>
          Complex.log (-DirichletCharacter.LFunction chi3Dir226 (w + (T' : ℂ) * Complex.I)))
        (logDeriv (DirichletCharacter.LFunction chi3Dir226) s) (x : ℂ) := by
      have := hw.comp (x : ℂ) hlin
      simpa [Function.comp_def, mul_one] using this
    have h := hcomp.real_of_complex
    simpa [Complex.log_re, norm_neg] using h

/-- **MVT bound on `log ‖L(·,χ₃)‖` along a horizontal segment** (χ analogue of
`log_norm_sub_le_of_logDeriv_le237`): if `L(χ₃)` is nonzero on the segment
`[a, b] + iT'` and `‖L'/L‖ ≤ A` there, then
`log ‖L(b+iT')‖ - log ‖L(a+iT')‖ ≤ A·(b - a)`. -/
theorem log_norm_sub_le_of_logDeriv_le251 {a b T' A : ℝ} (hab : a ≤ b)
    (hne : ∀ x ∈ Set.Icc a b, DirichletCharacter.LFunction chi3Dir226
      ((x : ℂ) + (T' : ℂ) * Complex.I) ≠ 0)
    (hbd : ∀ x ∈ Set.Icc a b,
      ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
        ((x : ℂ) + (T' : ℂ) * Complex.I)‖ ≤ A) :
    Real.log ‖DirichletCharacter.LFunction chi3Dir226 ((b : ℂ) + (T' : ℂ) * Complex.I)‖
      - Real.log ‖DirichletCharacter.LFunction chi3Dir226 ((a : ℂ) + (T' : ℂ) * Complex.I)‖
      ≤ A * (b - a) := by
  rcases lt_or_eq_of_le hab with hlt | heq
  · have hcont : ContinuousOn
        (fun x : ℝ => Real.log ‖DirichletCharacter.LFunction chi3Dir226
          ((x : ℂ) + (T' : ℂ) * Complex.I)‖) (Set.Icc a b) := by
      have hcontL : ContinuousOn
          (fun x : ℝ => DirichletCharacter.LFunction chi3Dir226
            ((x : ℂ) + (T' : ℂ) * Complex.I)) (Set.Icc a b) := by
        intro x hx
        have hpath : ContinuousAt (fun y : ℝ => (y : ℂ) + (T' : ℂ) * Complex.I) x := by
          fun_prop
        exact ContinuousAt.comp (x := x)
          (f := fun y : ℝ => (y : ℂ) + (T' : ℂ) * Complex.I)
          (chi3Dir226_differentiable_LFunction ((x : ℂ) + (T' : ℂ) * Complex.I)).continuousAt
          hpath |>.continuousWithinAt
      exact hcontL.norm.log (fun x hx => norm_ne_zero_iff.mpr (hne x hx))
    have hderiv : ∀ x ∈ Set.Ioo a b,
        HasDerivAt (fun y : ℝ => Real.log ‖DirichletCharacter.LFunction chi3Dir226
            ((y : ℂ) + (T' : ℂ) * Complex.I)‖)
          ((logDeriv (DirichletCharacter.LFunction chi3Dir226)
            ((x : ℂ) + (T' : ℂ) * Complex.I)).re) x :=
      fun x hx => hasDerivAt_log_norm_L251
        (hne x (Set.Ioo_subset_Icc_self hx))
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope
        (fun y : ℝ => Real.log ‖DirichletCharacter.LFunction chi3Dir226
          ((y : ℂ) + (T' : ℂ) * Complex.I)‖)
        (fun x : ℝ => (logDeriv (DirichletCharacter.LFunction chi3Dir226)
          ((x : ℂ) + (T' : ℂ) * Complex.I)).re)
        hlt hcont hderiv
    have hcbd := hbd c (Set.Ioo_subset_Icc_self hc)
    have hrele : (logDeriv (DirichletCharacter.LFunction chi3Dir226)
        ((c : ℂ) + (T' : ℂ) * Complex.I)).re ≤ A := (Complex.re_le_norm _).trans hcbd
    rw [hslope] at hrele
    rw [div_le_iff₀ (sub_pos.mpr hlt)] at hrele
    exact hrele
  · subst heq
    simp

/-- **The MVT implication (χ form):** the sharp χ left-half bound
(`ChiLeftLogDerivSharp251`) and the narrow-strip χ lower bound
(`ChiNarrowStripLower251`) imply the strip lower bound (`ChiStripLogLower251`).

Fix `T ≥ 3`, a good height `T' ∈ [T, 2T]` and `σ ∈ [1/2, 2]`.
* If `σ ≥ 1 - width159 Cd2 T'` (narrow strip), `strip_log_lower_narrow_chi251`
  gives `log ‖L‖ ≥ -A₁·log (T+2)`.
* Otherwise integrate `Re (L'/L)` from `σ` to `1 - width159 Cd2 T'` along the
  horizontal segment at height `T'` (MVT, `log_norm_sub_le_of_logDeriv_le251`).
  The good height separates the segment from every zero
  (`δ = goodHeightConst235/log (T+2)`), so the sharp bound gives
  `‖L'/L‖ ≤ 2K·log (T+2)` there.

The narrow-strip input is exactly the χ analogue of Phase 160's fourth-power
bound; it is not in the tree (see `ChiNarrowStripLower251`). -/
theorem chiStripLogLower_of_leftLogDerivSharpChi251
    (hsharp : ChiLeftLogDerivSharp251) (hnarrow : ChiNarrowStripLower251) :
    ChiStripLogLower251 := by
  obtain ⟨K, hK0, hK⟩ := hsharp
  obtain ⟨Cd2, hCd1, h160⟩ := hnarrow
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
      ≤ Real.log ‖DirichletCharacter.LFunction chi3Dir226
          ((σ : ℂ) + (T' : ℂ) * Complex.I)‖ := by
    by_cases hcase : 1 - width159 Cd2 T' ≤ σ
    · have hn := strip_log_lower_narrow_chi251 hCd1 hCw0 h160 hCw T T' σ hT hT1 hT2 hcase hσ2
      have h2KL : 0 ≤ 2 * K * L := by positivity
      nlinarith
    · push Not at hcase
      set b : ℝ := 1 - width159 Cd2 T' with hb
      have hb12 : 1 / 2 ≤ b := by rw [hb]; linarith
      have hble1 : b ≤ 1 := by rw [hb]; linarith
      have hre_eq : ∀ x : ℝ, ((x : ℂ) + (T' : ℂ) * Complex.I).re = x := fun x => by simp
      have him_eq : ∀ x : ℝ, ((x : ℂ) + (T' : ℂ) * Complex.I).im = T' := fun x => by simp
      have hsep : ∀ x ∈ Set.Icc σ b, ChiZeroSeparated251 ((x : ℂ) + (T' : ℂ) * Complex.I)
          (goodHeightConst235 / Real.log (T + 2)) := by
        intro x _ ρ
        have h := hgood ρ
        calc goodHeightConst235 / Real.log (T + 2) ≤ |T' - ((ρ : ℂ).im)| := h
          _ = |(((x : ℂ) + (T' : ℂ) * Complex.I) - (ρ : ℂ)).im| := by simp
          _ ≤ ‖((x : ℂ) + (T' : ℂ) * Complex.I) - (ρ : ℂ)‖ := Complex.abs_im_le_norm _
      have hne : ∀ x ∈ Set.Icc σ b, DirichletCharacter.LFunction chi3Dir226
          ((x : ℂ) + (T' : ℂ) * Complex.I) ≠ 0 := by
        intro x hx
        have him : 1 ≤ |((x : ℂ) + (T' : ℂ) * Complex.I).im| := by
          rw [him_eq x, hT'abs]
          linarith
        exact LFunction_chi3_ne_zero_of_chiZeroSeparated251 hδ0 him (hsep x hx)
      have hbd : ∀ x ∈ Set.Icc σ b,
          ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
            ((x : ℂ) + (T' : ℂ) * Complex.I)‖ ≤ 2 * K * L := by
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
        calc ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
              ((x : ℂ) + (T' : ℂ) * Complex.I)‖
            ≤ K * Real.log (|((x : ℂ) + (T' : ℂ) * Complex.I).im| + 2) := hb
          _ ≤ K * (2 * L) := mul_le_mul_of_nonneg_left hlog hK0.le
          _ = 2 * K * L := by ring
      have hmvt := log_norm_sub_le_of_logDeriv_le251 hcase.le hne hbd
      have hlow := strip_log_lower_narrow_chi251 hCd1 hCw0 h160 hCw T T' b hT hT1 hT2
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
