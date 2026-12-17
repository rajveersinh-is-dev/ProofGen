module

public import ProofGen.Erdos479.Phase238PsiOneRate
public import ProofGen.Erdos479.Phase219LogPrincipal
public import ProofGen.Erdos479.Phase236LogDerivDist
public import ProofGen.Erdos479.Phase238CompactStrip
public import ProofGen.Erdos479.Phase236VerticalL1Assembly
public import ProofGen.Erdos479.Phase238ZetaLogDerivBC

/-!
# Phase 239: the `ψ₁` rectangle in the zero-free band

## Mathematical content

Phase 238 (`Phase238PsiOneRate.lean`) reduced the `ψ`-rate `psiRate173` to the
`ψ₁`-rate `PsiOneRate238 A` (`ψ₁(x) = x²/2 + O(x²/log^A x)`), whose Mellin kernel
`−(ζ′/ζ)(s)·x^{s+1}/(s(s+1))` has a rectangle-shift identity
`RectangleShift238` with residue `x²/2` at `s = 1` and the zero residue sum
`rectZeroSum238 x σ₀ T = ∑ᶠ ρ, w(ρ)·x^{ρ+1}/(ρ(ρ+1))` over the zeros with
`σ₀ < Re ρ` and `|Im ρ| ≤ T`.

This file proves that at a *band* abscissa `σ₀ = 1 − c/(3·log²(T+2))` the zero sum is
**empty**: the zero-free region `Re ρ < 1 − c′/log(|Im ρ| + 2)` (Phase 219,
unconditional `SharpWidth173`) puts every zero with `|Im ρ| ≤ T` strictly to the
left of `σ₀` once `c ≤ 3·c′·log(T+2)`. Hence `rectZeroSum238 x σ₀ T = 0` identically
and `RectangleShift238` alone carries no zero-residue term.

This is the Phase 239 formalisation of the memo
`research/wave6/WALL_A_apdev.md`, reduction A5.

Erdős 479 remains open; no infinitude is claimed. No `sorry`/`admit`/axiom/
`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset MeasureTheory
open scoped Topology ArithmeticFunction

noncomputable section

/-! ## 1. The zero residue sum vanishes at a band abscissa -/

/-- **Core vanishing lemma.** If every nontrivial zero with `|Im ρ| ≤ T` has
`Re ρ < σ₀`, then the residue sum `rectZeroSum238 x σ₀ T` is `0`: each summand is
supported on `σ₀ < Re ρ ∧ |Im ρ| ≤ T`, which is empty. -/
theorem rectZeroSum238_eq_zero_of_re_lt {x σ₀ T : ℝ}
    (h : ∀ ρ : Zero190, |(ρ : ℂ).im| ≤ T → (ρ : ℂ).re < σ₀) :
    rectZeroSum238 x σ₀ T = 0 := by
  rw [rectZeroSum238]
  refine finsum_eq_zero_of_forall_eq_zero fun ρ => ?_
  rw [ite_eq_right]
  rintro ⟨hre, him⟩
  exact absurd hre (not_lt.mpr (h ρ him).le)

/-- **Band form (memo A5).** If no zero of `ζ` lies in the `1/log²` band
`{s : 2 ≤ |Im s|, Re s ≥ 1 − c/log²(|Im s|+2)}`, if `σ₀` is right of
`1 − c/log²(T+2)`, and if the finitely many zeros with `|Im| < 2` are left of `σ₀`,
then the `ψ₁` rectangle at `(σ₀, T)` contains no zero on its right side:
`rectZeroSum238 x σ₀ T = 0`. -/
theorem rectZeroSum238_eq_zero_of_band {x σ₀ T c : ℝ} (hc : 0 ≤ c)
    (hZ : ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re → riemannZeta s ≠ 0)
    (hσ : 1 - c / (Real.log (T + 2)) ^ 2 < σ₀)
    (hsmall : ∀ ρ : Zero190, |(ρ : ℂ).im| < 2 → (ρ : ℂ).re < σ₀) :
    rectZeroSum238 x σ₀ T = 0 := by
  refine rectZeroSum238_eq_zero_of_re_lt fun ρ him => ?_
  have hz : riemannZeta (ρ : ℂ) = 0 := ρ.2.2.2
  by_cases h2 : 2 ≤ |(ρ : ℂ).im|
  · -- `2 ≤ |Im ρ| ≤ T`: the zero is excluded by the band zero-free region.
    have hlogpos : 0 < Real.log (|(ρ : ℂ).im| + 2) := Real.log_pos (by linarith)
    have hlogmono : Real.log (|(ρ : ℂ).im| + 2) ≤ Real.log (T + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have hsq : (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 ≤ (Real.log (T + 2)) ^ 2 :=
      pow_le_pow_left₀ hlogpos.le hlogmono 2
    have hdiv : c / (Real.log (T + 2)) ^ 2 ≤ c / (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 :=
      div_le_div_of_nonneg_left hc (by positivity) hsq
    have hlt : (ρ : ℂ).re < 1 - c / (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 := by
      by_contra hcon
      push Not at hcon
      exact hZ (ρ : ℂ) h2 hcon hz
    linarith
  · push Not at h2
    exact hsmall ρ h2

/-- **Sharp-width form.** With `SharpWidth173 c'` (`ζ s ≠ 0` for `|Im s| ≥ 2` and
`Re s ≥ 1 − c′/log(|Im s|+2)`) and `c ≤ 3·c′·log(T+2)`, every zero with `|Im ρ| ≤ T`
is left of `σ₀ = 1 − c/(3·log²(T+2))` (given the small-height condition), so the
residue sum of the `ψ₁` rectangle vanishes. -/
theorem rectZeroSum238_eq_zero239 {x T c c' : ℝ} (hc : 0 < c)
    (hcc : c ≤ 3 * c' * Real.log (T + 2)) (hSW : SharpWidth173 c')
    (hsmall : ∀ ρ : Zero190, |(ρ : ℂ).im| < 2 →
      (ρ : ℂ).re < 1 - c / (3 * (Real.log (T + 2)) ^ 2)) :
    rectZeroSum238 x (1 - c / (3 * (Real.log (T + 2)) ^ 2)) T = 0 := by
  refine rectZeroSum238_eq_zero_of_re_lt fun ρ him => ?_
  have hz : riemannZeta (ρ : ℂ) = 0 := ρ.2.2.2
  have hlogT : 0 < Real.log (T + 2) := by
    by_contra h
    push Not at h
    have h0 : (0 : ℝ) ≤ 3 * c' := by linarith [hSW.1]
    have h1 : 3 * c' * Real.log (T + 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h0 h
    linarith
  by_cases h2 : 2 ≤ |(ρ : ℂ).im|
  · -- sharp width: `Re ρ < 1 − c′/log(|Im ρ|+2) ≤ 1 − c/(3 log²(T+2))`
    have hlog2 : 0 < Real.log (|(ρ : ℂ).im| + 2) := Real.log_pos (by linarith)
    have hle : Real.log (|(ρ : ℂ).im| + 2) ≤ Real.log (T + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have hre : (ρ : ℂ).re < 1 - c' / Real.log (|(ρ : ℂ).im| + 2) := by
      by_contra hcon
      push Not at hcon
      exact hSW.2 (ρ : ℂ) h2 hcon hz
    have hmono : c' / Real.log (T + 2) ≤ c' / Real.log (|(ρ : ℂ).im| + 2) :=
      div_le_div_of_nonneg_left hSW.1.le hlog2 hle
    have hc3 : c / (3 * (Real.log (T + 2)) ^ 2) ≤ c' / Real.log (T + 2) := by
      rw [div_le_div_iff₀ (by positivity) hlogT]
      nlinarith
    linarith
  · push Not at h2
    exact hsmall ρ h2

/-! ## 2. Discharging the small-height condition -/

/-- **Small-height zeros are left of the band abscissa for `T` large.**
For every `c > 0` there is `T₀ ≥ 3` such that every nontrivial zero with
`|Im ρ| < 2` has `Re ρ < 1 − c/(3·log²(T+2))` for all `T ≥ T₀`.

Indeed a zero with `1/2 ≤ |Im ρ| < 2` has `Re ρ < 1 − c₂/log²4` by the
`1/log²` zero-free region of Phase 200, while a zero with `|Im ρ| < 1/2` and
`Re ρ ≥ 1/2` would contradict the certified box `[1/2,1] × [−3/4,3/4]`
(`riemannZeta_ne_zero_box238`); the remaining ones have `Re ρ < 1/2`. -/
theorem exists_T0_small_zeros239 {c : ℝ} (hc : 0 < c) :
    ∃ T₀ : ℝ, 3 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ ρ : Zero190, |(ρ : ℂ).im| < 2 →
      (ρ : ℂ).re < 1 - c / (3 * (Real.log (T + 2)) ^ 2) := by
  obtain ⟨c2, hc2pos, hc2⟩ := exists_riemannZeta_ne_zero_log_sq_small_height200
  -- `ε` is the guaranteed gap of the small zeros from `1`.
  set ε : ℝ := min (c2 / (Real.log 4) ^ 2) (1 / 2) with hεdef
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hεpos : 0 < ε := by
    rw [hεdef]
    exact lt_min (div_pos hc2pos (by positivity)) (by norm_num)
  have hεc2 : ε ≤ c2 / (Real.log 4) ^ 2 := by rw [hεdef]; exact min_le_left _ _
  have hεhalf : ε ≤ 1 / 2 := by rw [hεdef]; exact min_le_right _ _
  refine ⟨max 3 (Real.exp (Real.sqrt (c / (3 * ε)))), le_max_left _ _, fun T hT ρ him => ?_⟩
  have hlogT : Real.sqrt (c / (3 * ε)) ≤ Real.log (T + 2) := by
    have hexp : Real.exp (Real.sqrt (c / (3 * ε))) ≤ T := le_trans (le_max_right _ _) hT
    calc Real.sqrt (c / (3 * ε)) = Real.log (Real.exp (Real.sqrt (c / (3 * ε)))) :=
          (Real.log_exp _).symm
      _ ≤ Real.log (T + 2) := Real.log_le_log (Real.exp_pos _) (by linarith)
  have hlogTpos : 0 < Real.log (T + 2) :=
    lt_of_lt_of_le (Real.sqrt_pos.2 (by positivity)) hlogT
  have hgap : c / (3 * (Real.log (T + 2)) ^ 2) ≤ ε := by
    have hsq : c / (3 * ε) ≤ (Real.log (T + 2)) ^ 2 := by
      have h0 : 0 ≤ Real.sqrt (c / (3 * ε)) := Real.sqrt_nonneg _
      have hs := pow_le_pow_left₀ h0 hlogT 2
      rwa [Real.sq_sqrt (show (0 : ℝ) ≤ c / (3 * ε) by positivity)] at hs
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 3 * ε)
    have hc_eq : (3 * ε) * (c / (3 * ε)) = c := by field_simp
    rw [div_le_iff₀ (by positivity)]
    calc c = (3 * ε) * (c / (3 * ε)) := hc_eq.symm
      _ ≤ (3 * ε) * (Real.log (T + 2)) ^ 2 := hmul
      _ = ε * (3 * (Real.log (T + 2)) ^ 2) := by ring
  by_cases hhalf : 1 / 2 ≤ |(ρ : ℂ).im|
  · -- `1/2 ≤ |Im ρ| < 2`: the Phase 200 zero-free region
    have hz : riemannZeta (ρ : ℂ) = 0 := ρ.2.2.2
    have himle : |(ρ : ℂ).im| + 2 < 4 := by linarith
    have hlogpos : 0 < Real.log (|(ρ : ℂ).im| + 2) := by
      apply Real.log_pos
      have := abs_nonneg (ρ : ℂ).im
      linarith
    have hloglt : Real.log (|(ρ : ℂ).im| + 2) < Real.log 4 :=
      Real.log_lt_log (by linarith) himle
    have hsq : Real.log (|(ρ : ℂ).im| + 2) ^ 2 < (Real.log 4) ^ 2 := by nlinarith
    have hlt : c2 / (Real.log 4) ^ 2 < c2 / Real.log (|(ρ : ℂ).im| + 2) ^ 2 :=
      div_lt_div_of_pos_left hc2pos (by positivity) hsq
    have hre : (ρ : ℂ).re < 1 - c2 / Real.log (|(ρ : ℂ).im| + 2) ^ 2 := by
      by_contra hcon
      push Not at hcon
      exact hc2 (ρ : ℂ) hhalf hcon hz
    linarith
  · push Not at hhalf
    -- `|Im ρ| < 1/2`: either `Re ρ < 1/2`, or the certified box gives a contradiction
    by_cases hre : (ρ : ℂ).re < 1 / 2
    · have hhalf' : (1 / 2 : ℝ) ≤ 1 - c / (3 * (Real.log (T + 2)) ^ 2) := by linarith
      linarith
    · push Not at hre
      exfalso
      have hρ1 : (ρ : ℂ) ≠ 1 := by
        intro h
        have h1 := ρ.2.2.1
        rw [h] at h1
        norm_num at h1
      exact riemannZeta_ne_zero_box238 hre ρ.2.2.1.le (by linarith) hρ1 ρ.2.2.2

/-- **Zero-sum vanishing at the band abscissa (unconditional form).** For every
`c > 0` and every `x`, the `ψ₁` rectangle abscissa `σ₀ = 1 − c/(3·log²(T+2))`
has empty zero residue sum for all `T` large. -/
theorem exists_rectZeroSum238_eq_zero239 (x : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ T₀ : ℝ, 3 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      rectZeroSum238 x (1 - c / (3 * (Real.log (T + 2)) ^ 2)) T = 0 := by
  obtain ⟨c', hc'pos, hSW⟩ := exists_sharpWidth173_unconditional219
  obtain ⟨T₀, hT₀3, hT₀⟩ := exists_T0_small_zeros239 hc
  refine ⟨max T₀ (Real.exp (c / (3 * c'))), le_trans hT₀3 (le_max_left _ _),
    fun T hT => ?_⟩
  have hT₀' : T₀ ≤ T := le_trans (le_max_left _ _) hT
  refine rectZeroSum238_eq_zero239 hc ?_ hSW (hT₀ T hT₀')
  have hexp : Real.exp (c / (3 * c')) ≤ T := le_trans (le_max_right _ _) hT
  have hlog : c / (3 * c') ≤ Real.log (T + 2) := by
    calc c / (3 * c') = Real.log (Real.exp (c / (3 * c'))) := (Real.log_exp _).symm
      _ ≤ Real.log (T + 2) := Real.log_le_log (Real.exp_pos _) (by linarith)
  have h1 : (3 * c') * (c / (3 * c')) = c := by field_simp
  have h2 : (3 * c') * (c / (3 * c')) ≤ (3 * c') * Real.log (T + 2) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  linarith

/-! ## 2. Elementary bounds for the Mellin kernel and for `ζ'/ζ` -/

/-- **Kernel bound.** For `1/2 ≤ Re s ≤ 2` the `ψ₁` Mellin kernel satisfies
`‖1/(s(s+1))‖ ≤ 4/(1+(Im s)²)`.

Indeed `‖s‖ ≥ max(1/2, |Im s|)` and `‖s+1‖ ≥ max(3/2, |Im s|)`, so
`‖s(s+1)‖ ≥ max(3/4, (Im s)²)`, and `max(3/4, v²) ≥ (1+v²)/4` for every `v ≥ 0`. -/
theorem norm_inv_mul_add_one_le239 {s : ℂ} (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖1 / (s * (s + 1))‖ ≤ 4 / (1 + s.im ^ 2) := by
  rw [norm_div, norm_one, norm_mul]
  have hre1 : (s + 1).re = s.re + 1 := by simp
  have hs1 : (1 / 2 : ℝ) ≤ ‖s‖ := by
    have h := Complex.abs_re_le_norm s
    rw [abs_of_pos (by linarith : 0 < s.re)] at h
    linarith
  have hs2 : (3 / 2 : ℝ) ≤ ‖s + 1‖ := by
    have h := Complex.abs_re_le_norm (s + 1)
    rw [hre1, abs_of_pos (by linarith : 0 < s.re + 1)] at h
    linarith
  have him1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have him2 : |s.im| ≤ ‖s + 1‖ := by
    have h := Complex.abs_im_le_norm (s + 1)
    simpa using h
  have h34 : (3 / 4 : ℝ) ≤ ‖s‖ * ‖s + 1‖ := by nlinarith
  have himsq : s.im ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    have h := mul_le_mul him1 him2 (abs_nonneg _) (norm_nonneg _)
    rwa [← sq, sq_abs] at h
  have hkey : (1 + s.im ^ 2) / 4 ≤ ‖s‖ * ‖s + 1‖ := by nlinarith [himsq, h34]
  calc 1 / (‖s‖ * ‖s + 1‖) ≤ 1 / ((1 + s.im ^ 2) / 4) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hkey
    _ = 4 / (1 + s.im ^ 2) := by field_simp

/-- **`ζ'/ζ` is bounded on `Re s ≥ c > 1`** by the value of the `Λ`-series at `c`
(in particular by a constant independent of `Im s`): `ζ'/ζ = −Σ Λ(n)/n^s`
converges absolutely there and every term is dominated by its value at `c`. -/
theorem norm_logDeriv_riemannZeta_le239 {c : ℝ} (hc : 1 < c) {s : ℂ} (hs : c ≤ s.re) :
    ‖logDeriv riemannZeta s‖ ≤ ∑' n : ℕ, ‖LSeries.term lamC173 c n‖ := by
  have hs1 : 1 < s.re := lt_of_lt_of_le hc hs
  have hsum : Summable fun n : ℕ => ‖LSeries.term lamC173 s n‖ :=
    (hasSum_lamC179 hs1).summable.norm
  have hcsum : Summable fun n : ℕ => ‖LSeries.term lamC173 c n‖ :=
    (hasSum_lamC179 hc).summable.norm
  have hle : ∀ n : ℕ, ‖LSeries.term lamC173 s n‖ ≤ ‖LSeries.term lamC173 c n‖ :=
    fun n => LSeries.norm_term_le_of_re_le_re lamC173 hs n
  calc ‖logDeriv riemannZeta s‖ = ‖-(deriv riemannZeta s / riemannZeta s)‖ := by
        rw [logDeriv_apply, norm_neg]
    _ = ‖∑' n : ℕ, LSeries.term lamC173 s n‖ := by rw [(hasSum_lamC179 hs1).tsum_eq]
    _ ≤ ∑' n : ℕ, ‖LSeries.term lamC173 s n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, ‖LSeries.term lamC173 c n‖ := hsum.tsum_le_tsum hle hcsum

/-! ## 3. The Mellin identity on every vertical line `Re s = c > 1` -/

/-- The `ψ₁` Mellin/Perron identity on the line `Re s = c` (`1 < c`): the
integrand `F(c+it)` is integrable and `ψ₁(x) = (1/2π)∫ F(c+it) dt` for `x > 1`. -/
def MellinIdentity238At (c : ℝ) : Prop :=
  ∀ x : ℝ, 1 < x →
    MeasureTheory.Integrable (fun t : ℝ => mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)) ∧
      (psiOne238 x : ℂ) =
        (1 / (2 * Real.pi)) *
          ∫ t : ℝ, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)

/-- **Kernel bound on a vertical line `1 < c ≤ 2`.** For `x > 0` and `t : ℝ`,
`‖F(c+it)‖ ≤ (Σ_n ‖Λ(n)/n^c‖)·x^{c+1}·4/(1+t²)`, using the log-derivative bound
`norm_logDeriv_riemannZeta_le239` and the kernel bound `norm_inv_mul_add_one_le239`. -/
theorem norm_mellinIntegrand238_le239 {x c : ℝ} (hx : 0 < x) (hc : 1 < c) (hc2 : c ≤ 2)
    (t : ℝ) :
    ‖mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (∑' n : ℕ, ‖LSeries.term lamC173 c n‖) * x ^ (c + 1) * (4 / (1 + t ^ 2)) := by
  set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I with hs
  have hre : s.re = c := by simp [hs]
  have him : s.im = t := by simp [hs]
  have hld : ‖logDeriv riemannZeta s‖ ≤ ∑' n : ℕ, ‖LSeries.term lamC173 c n‖ :=
    norm_logDeriv_riemannZeta_le239 hc (by rw [hre])
  have hker : ‖1 / (s * (s + 1))‖ ≤ 4 / (1 + t ^ 2) := by
    have h := norm_inv_mul_add_one_le239 (s := s) (by rw [hre]; linarith) (by rw [hre]; linarith)
    rwa [him] at h
  have hpow : ‖(x : ℂ) ^ (s + 1)‖ = x ^ (c + 1) := by
    rw [norm_ofReal_cpow163 hx]
    simp [hre]
  rw [mellinIntegrand238, norm_div, norm_mul, norm_neg, hpow]
  calc ‖logDeriv riemannZeta s‖ * x ^ (c + 1) / ‖s * (s + 1)‖
      = ‖logDeriv riemannZeta s‖ * x ^ (c + 1) * ‖1 / (s * (s + 1))‖ := by
        rw [norm_div, norm_one]
        ring
    _ ≤ (∑' n : ℕ, ‖LSeries.term lamC173 c n‖) * x ^ (c + 1) * (4 / (1 + t ^ 2)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hld (Real.rpow_nonneg hx.le _)) hker
          (by positivity) (by positivity)

/-- **`mellinIntegrand238 x` is complex differentiable on `Re s > 1`.** At such `s`,
`ζ` is analytic and nonzero (`analyticOn_riemannZeta`, `riemannZeta_ne_zero_of_one_lt_re`),
hence `ζ'/ζ = (deriv ζ)/ζ` is differentiable, and so is `x^{s+1}/(s(s+1))`
(`s ≠ 0`, `s ≠ −1`). -/
theorem differentiableOn_mellinIntegrand238 {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (mellinIntegrand238 x) {s : ℂ | 1 < s.re} := by
  intro s hs
  have hsre : 1 < s.re := hs
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hsre
    norm_num at hsre
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hzan : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s (by simpa using hs1)
  have h0 : s ≠ 0 := by
    intro h
    rw [h] at hsre
    norm_num at hsre
  have h1 : s + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hlog : DifferentiableAt ℂ (fun s => logDeriv riemannZeta s) s := by
    have heq : logDeriv riemannZeta = fun s => deriv riemannZeta s / riemannZeta s := rfl
    rw [heq]
    exact (hzan.deriv.div hzan hζ).differentiableAt
  have hpow : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ (s + 1)) s :=
    DifferentiableAt.const_cpow (differentiableAt_id.add_const 1)
      (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  have hden : DifferentiableAt ℂ (fun s : ℂ => s * (s + 1)) s := by fun_prop
  have hdiv := (hlog.neg.mul hpow).div hden (mul_ne_zero h0 h1)
  exact hdiv.differentiableWithinAt

/-- Continuity of `mellinIntegrand238 x` on `Re s > 1`. -/
theorem continuousOn_mellinIntegrand238 {x : ℝ} (hx : 0 < x) :
    ContinuousOn (mellinIntegrand238 x) {s : ℂ | 1 < s.re} :=
  (differentiableOn_mellinIntegrand238 hx).continuousOn

/-- Continuity of `t ↦ F(c+it)` for `1 < c`. -/
theorem continuous_mellinIntegrand238_at239 {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    Continuous fun t : ℝ => mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I) := by
  have hpath : Continuous fun t : ℝ => (c : ℂ) + (t : ℂ) * Complex.I := by fun_prop
  have hmem : ∀ t : ℝ, (c : ℂ) + (t : ℂ) * Complex.I ∈ {s : ℂ | 1 < s.re} := by
    intro t
    simp only [Set.mem_ofPred_eq]
    simpa using hc
  exact ContinuousOn.comp_continuous (continuousOn_mellinIntegrand238 hx) hpath hmem

/-- **Integrability of the `ψ₁` Mellin integrand on `Re s = c`, `1 < c ≤ 2`**,
dominated by `(Σ‖Λ(n)/n^c‖)·x^{c+1}·4/(1+t²)`. -/
theorem integrable_mellinIntegrand238_at239 {x c : ℝ} (hx : 0 < x) (hc : 1 < c)
    (hc2 : c ≤ 2) :
    MeasureTheory.Integrable
      (fun t : ℝ => mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)) := by
  have hbase : MeasureTheory.Integrable (fun t : ℝ =>
      (∑' n : ℕ, ‖LSeries.term lamC173 c n‖) * x ^ (c + 1) * (4 / (1 + t ^ 2))) := by
    have h := (integrable_inv_one_add_sq.const_mul (4 : ℝ)).const_mul
      ((∑' n : ℕ, ‖LSeries.term lamC173 c n‖) * x ^ (c + 1))
    refine h.congr ?_
    filter_upwards with t
    rw [div_eq_mul_inv]
  refine hbase.mono' (continuous_mellinIntegrand238_at239 hx hc).aestronglyMeasurable ?_
  filter_upwards with t using norm_mellinIntegrand238_le239 hx hc hc2 t

/-- **Cauchy–Goursat on the pole-free rectangle `[c, 2] × [−T, T]`** (`1 < c ≤ 2`,
`T ≥ 0`): the boundary integral of `F` vanishes, i.e.
`∫_c^2 F(u−iT) − ∫_c^2 F(u+iT) + i∫_{−T}^T F(2+it) − i∫_{−T}^T F(c+it) = 0`. -/
theorem integral_boundary_rect_mellin238 {x c T : ℝ} (hx : 0 < x) (hc : 1 < c) (hc2 : c ≤ 2) :
    (∫ u in c..2, mellinIntegrand238 x ((u : ℂ) - (T : ℂ) * Complex.I))
      - (∫ u in c..2, mellinIntegrand238 x ((u : ℂ) + (T : ℂ) * Complex.I))
      + Complex.I • (∫ t in (-T)..T, mellinIntegrand238 x ((2 : ℂ) + (t : ℂ) * Complex.I))
      - Complex.I • (∫ t in (-T)..T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (mellinIntegrand238 x) ((c : ℂ) - (T : ℂ) * Complex.I) ((2 : ℂ) + (T : ℂ) * Complex.I) ∅
    Set.countable_empty
    (by
      -- continuity on the closed rectangle
      refine (continuousOn_mellinIntegrand238 hx).mono ?_
      intro z hz
      have hzre : z.re ∈ Set.uIcc c 2 := by
        have h := hz.1
        simpa using h
      rw [Set.uIcc_of_le hc2] at hzre
      show 1 < z.re
      exact lt_of_lt_of_le hc hzre.1)
    (by
      -- differentiability on the open rectangle
      intro z hz
      have hzre : z.re ∈ Set.Ioo (min c 2) (max c 2) := by
        have h := hz.1.1
        simpa using h
      rw [min_eq_left hc2, max_eq_right hc2] at hzre
      have hz1 : 1 < z.re := lt_trans hc hzre.1
      exact ((differentiableOn_mellinIntegrand238 hx) z hz1).differentiableAt
        (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hz1))
  convert hrect using 2 <;> simp [sub_eq_add_neg]

/-- **Horizontal edge bound.** For `1 ≤ x`, `1 < c ≤ 2` and `T : ℝ`,
`‖∫_c^2 F(u+iT) du‖ ≤ (2−c)·(Σ‖Λ(n)/n^c‖)·x³·4/(1+T²)`; in particular the
horizontal edge tends to `0` as `|T| → ∞`. -/
theorem norm_mellinHorizontal238_le239 {x c T : ℝ} (hx : 1 ≤ x) (hc : 1 < c) (hc2 : c ≤ 2) :
    ‖mellinHorizontal238 x c 2 T‖ ≤
      (2 - c) * ((∑' n : ℕ, ‖LSeries.term lamC173 c n‖) * x ^ 3 * (4 / (1 + T ^ 2))) := by
  have hbound : ∀ u ∈ Set.uIcc c 2,
      ‖mellinIntegrand238 x ((u : ℂ) + (T : ℂ) * Complex.I)‖ ≤
        (∑' n : ℕ, ‖LSeries.term lamC173 c n‖) * x ^ 3 * (4 / (1 + T ^ 2)) := by
    intro u hu
    rw [Set.uIcc_of_le hc2] at hu
    have hu1 : 1 < u := lt_of_lt_of_le hc hu.1
    have hu2 : u ≤ 2 := hu.2
    have hx0 : (0 : ℝ) < x := by linarith
    have h := norm_mellinIntegrand238_le239 (x := x) (c := u) hx0 hu1 hu2 T
    have hmono : (∑' n : ℕ, ‖LSeries.term lamC173 u n‖) ≤ ∑' n : ℕ, ‖LSeries.term lamC173 c n‖ :=
      Summable.tsum_le_tsum (fun n => LSeries.norm_term_le_of_re_le_re lamC173 hu.1 n)
        (hasSum_lamC179 hu1).summable.norm (hasSum_lamC179 hc).summable.norm
    have hxc : x ^ (u + 1) ≤ x ^ 3 := by
      have h3 := Real.rpow_le_rpow_of_exponent_le hx (show u + 1 ≤ (3 : ℝ) by linarith)
      simpa using h3
    have hK : (0 : ℝ) ≤ ∑' n : ℕ, ‖LSeries.term lamC173 c n‖ := tsum_nonneg fun n => norm_nonneg _
    have hx3 : (0 : ℝ) ≤ x ^ 3 := pow_nonneg hx0.le 3
    have hker : (0 : ℝ) ≤ 4 / (1 + T ^ 2) := by positivity
    exact h.trans (mul_le_mul (mul_le_mul hmono hxc (Real.rpow_nonneg hx0.le _) hK) le_rfl hker
      (mul_nonneg hK hx3))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := 2)
    (C := (∑' n : ℕ, ‖LSeries.term lamC173 c n‖) * x ^ 3 * (4 / (1 + T ^ 2)))
    (fun u hu => hbound u (Set.uIoc_subset_uIcc hu))
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 - c)] at h
  rw [mellinHorizontal238]
  calc ‖∫ u in c..2, mellinIntegrand238 x ((u : ℂ) + (T : ℂ) * Complex.I)‖
      ≤ ((∑' n : ℕ, ‖LSeries.term lamC173 c n‖) * x ^ 3 * (4 / (1 + T ^ 2))) * (2 - c) := h
    _ = (2 - c) * ((∑' n : ℕ, ‖LSeries.term lamC173 c n‖) * x ^ 3 * (4 / (1 + T ^ 2))) := by
        ring

/-- The truncated vertical integral at `c` equals the one at `2` plus the
horizontal correction: `∫_{−T}^T F(c+it) = ∫_{−T}^T F(2+it) + i(∫_c^2 F(u+iT) − ∫_c^2 F(u−iT))`. -/
theorem mellinVertical238_eq_add_horizontal {x c T : ℝ} (hx : 0 < x) (hc : 1 < c) (hc2 : c ≤ 2)
    (hT : 0 ≤ T) :
    (∫ t in (-T)..T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
      = (∫ t in (-T)..T, mellinIntegrand238 x ((2 : ℂ) + (t : ℂ) * Complex.I))
        + Complex.I * ((∫ u in c..2, mellinIntegrand238 x ((u : ℂ) + (T : ℂ) * Complex.I))
            - (∫ u in c..2, mellinIntegrand238 x ((u : ℂ) - (T : ℂ) * Complex.I))) := by
  set B1 : ℂ := ∫ u in c..2, mellinIntegrand238 x ((u : ℂ) - (T : ℂ) * Complex.I) with hB1
  set B2 : ℂ := ∫ u in c..2, mellinIntegrand238 x ((u : ℂ) + (T : ℂ) * Complex.I) with hB2
  set A : ℂ := ∫ t in (-T)..T, mellinIntegrand238 x ((2 : ℂ) + (t : ℂ) * Complex.I) with hA
  set C : ℂ := ∫ t in (-T)..T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I) with hC
  have h : B1 - B2 + Complex.I • A - Complex.I • C = 0 :=
    integral_boundary_rect_mellin238 hx hc hc2
  have h' : Complex.I * C = Complex.I * A + (B1 - B2) := by
    rw [smul_eq_mul, smul_eq_mul] at h
    linear_combination -h
  have h1 : (-Complex.I) * (Complex.I * C) = C := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I]
    simp
  have h2 : (-Complex.I) * (Complex.I * A + (B1 - B2)) = A + Complex.I * (B2 - B1) := by
    rw [mul_add, ← mul_assoc, neg_mul, Complex.I_mul_I]
    ring
  rw [← h1, h', h2]

/-- **The Mellin identity on any line `1 < c ≤ 2`** (`MellinIdentity238At c`),
obtained from the `c = 2` identity `mellinIdentity238` by a `T → ∞` limit of
Cauchy–Goursat on the pole-free rectangle `[c, 2] × [−T, T]`. -/
theorem mellinIdentity238_at {c : ℝ} (hc : 1 < c) (hc2 : c ≤ 2) : MellinIdentity238At c := by
  intro x hx
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  obtain ⟨hInt2, hval2⟩ := mellinIdentity238 x hx
  have hIntc := integrable_mellinIntegrand238_at239 hxpos hc hc2
  refine ⟨hIntc, ?_⟩
  have hEq : (∫ t : ℝ, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
      = ∫ t : ℝ, mellinIntegrand238 x ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    have hlimc := intervalIntegral_tendsto_integral hIntc tendsto_neg_atTop_atBot tendsto_id
    have hlim2 := intervalIntegral_tendsto_integral hInt2 tendsto_neg_atTop_atBot tendsto_id
    have hhor1 : Tendsto (fun T : ℝ =>
        ∫ u in c..2, mellinIntegrand238 x ((u : ℂ) + (T : ℂ) * Complex.I)) atTop (𝓝 0) := by
      have hmaj : Tendsto (fun T : ℝ =>
          (2 - c) * ((∑' n : ℕ, ‖LSeries.term lamC173 c n‖) * x ^ 3 * (4 / (1 + T ^ 2))))
          atTop (𝓝 0) := by
        have h2 : Tendsto (fun T : ℝ => 1 + T ^ 2) atTop atTop := by
          refine tendsto_atTop_mono (fun T => ?_) tendsto_id
          show T ≤ 1 + T ^ 2
          nlinarith [sq_nonneg (T - 1 / 2)]
        have h0 : Tendsto (fun T : ℝ => (4 / (1 + T ^ 2))) atTop (𝓝 0) := by
          have h3 : Tendsto (fun T : ℝ => (1 + T ^ 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp h2
          have h4 := h3.const_mul (4 : ℝ)
          simpa [div_eq_mul_inv] using h4
        have h5 := h0.const_mul ((2 - c) * ((∑' n : ℕ, ‖LSeries.term lamC173 c n‖) * x ^ 3))
        simpa [mul_assoc] using h5
      exact squeeze_zero_norm (fun T => norm_mellinHorizontal238_le239 hx.le hc hc2) hmaj
    have hhor2 : Tendsto (fun T : ℝ =>
        ∫ u in c..2, mellinIntegrand238 x ((u : ℂ) - (T : ℂ) * Complex.I)) atTop (𝓝 0) := by
      have hmaj : Tendsto (fun T : ℝ =>
          (2 - c) * ((∑' n : ℕ, ‖LSeries.term lamC173 c n‖) * x ^ 3 * (4 / (1 + T ^ 2))))
          atTop (𝓝 0) := by
        have h2 : Tendsto (fun T : ℝ => 1 + T ^ 2) atTop atTop := by
          refine tendsto_atTop_mono (fun T => ?_) tendsto_id
          show T ≤ 1 + T ^ 2
          nlinarith [sq_nonneg (T - 1 / 2)]
        have h0 : Tendsto (fun T : ℝ => (4 / (1 + T ^ 2))) atTop (𝓝 0) := by
          have h3 : Tendsto (fun T : ℝ => (1 + T ^ 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp h2
          have h4 := h3.const_mul (4 : ℝ)
          simpa [div_eq_mul_inv] using h4
        have h5 := h0.const_mul ((2 - c) * ((∑' n : ℕ, ‖LSeries.term lamC173 c n‖) * x ^ 3))
        simpa [mul_assoc] using h5
      refine squeeze_zero_norm (fun T => ?_) hmaj
      have h := norm_mellinHorizontal238_le239 (x := x) (c := c) (T := -T) hx.le hc hc2
      rw [mellinHorizontal238] at h
      simpa [sub_eq_add_neg] using h
    have hcomb : Tendsto (fun T : ℝ =>
        ∫ t in (-T)..T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)) atTop
        (𝓝 (∫ t : ℝ, mellinIntegrand238 x ((2 : ℂ) + (t : ℂ) * Complex.I))) := by
      have h2 : Tendsto (fun T : ℝ =>
          (∫ t in (-T)..T, mellinIntegrand238 x ((2 : ℂ) + (t : ℂ) * Complex.I))
            + Complex.I * ((∫ u in c..2, mellinIntegrand238 x ((u : ℂ) + (T : ℂ) * Complex.I))
              - (∫ u in c..2, mellinIntegrand238 x ((u : ℂ) - (T : ℂ) * Complex.I)))) atTop
          (𝓝 (∫ t : ℝ, mellinIntegrand238 x ((2 : ℂ) + (t : ℂ) * Complex.I))) := by
        have h := hlim2.add ((hhor1.sub hhor2).const_mul Complex.I)
        simpa using h
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      exact (mellinVertical238_eq_add_horizontal hxpos hc hc2 hT).symm
    exact tendsto_nhds_unique hlimc hcomb
  rw [hEq, hval2]

/-! ## 4. Good heights: avoiding the zero ordinates -/

/-- **Good height.** For every `L : ℝ` and `A : ℕ` there is `θ ∈ [0,1)` such that
`T = L^{A+3} + θ` is neither `Im ρ` nor `−Im ρ` for any zero `ρ` with
`|Im ρ| ≤ L^{A+3} + 1`.

The forbidden set of `θ` is finite (at most the two values `±Im ρ − L^{A+3}` for
each of the finitely many zeros `ρ` with `|Im ρ| ≤ L^{A+3} + 1`), while
`[0,1) = Set.Ico 0 1` is infinite, so some `θ` in it is allowed
(`Set.Infinite.exists_notMem_finite`). -/
theorem exists_goodHeight239 (L : ℝ) (A : ℕ) :
    ∃ θ : ℝ, θ ∈ Set.Ico 0 1 ∧
      ∀ ρ ∈ (finite_zeroSet182 (L ^ (A + 3) + 1)).toFinset,
        (ρ : ℂ).im ≠ L ^ (A + 3) + θ ∧ (ρ : ℂ).im ≠ -(L ^ (A + 3) + θ) := by
  set S : Finset ℂ := (finite_zeroSet182 (L ^ (A + 3) + 1)).toFinset with hS
  -- the finitely many forbidden values of `θ`
  have hbad : ({θ : ℝ | ∃ ρ ∈ S, (ρ : ℂ).im = L ^ (A + 3) + θ ∨
      (ρ : ℂ).im = -(L ^ (A + 3) + θ)} : Set ℝ).Finite := by
    have hfin : (((S.image fun ρ => (ρ : ℂ).im - L ^ (A + 3)) ∪
        (S.image fun ρ => -(ρ : ℂ).im - L ^ (A + 3)) : Finset ℝ) : Set ℝ).Finite :=
      Finset.finite_toSet _
    refine Set.Finite.subset hfin ?_
    rintro θ ⟨ρ, hρ, h | h⟩
    · have hθ : θ = (ρ : ℂ).im - L ^ (A + 3) := by linarith
      rw [hθ]
      exact Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩))
    · have hθ : θ = -(ρ : ℂ).im - L ^ (A + 3) := by linarith
      rw [hθ]
      exact Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩))
  obtain ⟨θ, hθI, hθ⟩ :=
    (Set.Ico_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finite hbad
  exact ⟨θ, hθI, fun ρ hρ =>
    ⟨fun h => hθ ⟨ρ, hρ, Or.inl h⟩, fun h => hθ ⟨ρ, hρ, Or.inr h⟩⟩⟩

/-! ## 5. Asymptotic bookkeeping: exponential decay beats powers -/

/-- **Exponential decay beats any power of `L` and of `log L`.**
For `m j : ℕ` and `b > 0`, `L^m · (log L)^j · exp(−b·L/log²L) → 0` as `L → ∞`.

Indeed `L^m (log L)^j ≤ L^{m+j}` for large `L` (as `log L ≤ L`), and
`L^{m+j} exp(−bL/log²L) = exp((m+j)·log L − bL/log²L)`, whose exponent tends to
`−∞`: `bL/log²L` dominates `(m+j)·log L` because `L/log³L → ∞`, which follows
from `(log L)^3 = o(L)` (`Real.isLittleO_log_rpow_rpow_atTop`). -/
theorem tendsto_pow_mul_log_pow_mul_exp_neg_div_log_sq239 (m j : ℕ) {b : ℝ}
    (hb : 0 < b) :
    Filter.Tendsto (fun L : ℝ => L ^ m * (Real.log L) ^ j *
      Real.exp (-(b * L / (Real.log L) ^ 2))) Filter.atTop (𝓝 0) := by
  have hlog : Filter.Tendsto (fun L : ℝ => Real.log L) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop
  -- `L / log³L → ∞`
  have hdiv : Filter.Tendsto (fun L : ℝ => L / (Real.log L) ^ 3) Filter.atTop Filter.atTop := by
    have hlo : (fun L : ℝ => (Real.log L) ^ 3) =o[Filter.atTop] fun L : ℝ => L ^ (1 : ℝ) := by
      have h := isLittleO_log_rpow_rpow_atTop (r := (3 : ℝ)) (s := 1) one_pos
      refine h.congr' ?_ ?_
      · filter_upwards with L
        simp
      · filter_upwards with L
        rw [Real.rpow_one]
    have hlim : Filter.Tendsto (fun L : ℝ => (Real.log L) ^ 3 / L)
        Filter.atTop (𝓝 0) := by
      simpa using hlo.tendsto_div_nhds_zero
    have hpos : ∀ᶠ L : ℝ in Filter.atTop, (0 : ℝ) < (Real.log L) ^ 3 / L := by
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with L hL
      have h1 : 0 < Real.log L := Real.log_pos hL
      positivity
    have hlim' : Filter.Tendsto (fun L : ℝ => (Real.log L) ^ 3 / L)
        Filter.atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, hpos⟩
    have hinv : Filter.Tendsto (fun L : ℝ => ((Real.log L) ^ 3 / L)⁻¹)
        Filter.atTop Filter.atTop :=
      tendsto_inv_nhdsGT_zero.comp hlim'
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with L hL
    have h1 : Real.log L ≠ 0 := (Real.log_pos hL).ne'
    have h2 : (L : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < L).ne'
    field_simp
  -- the exponent tends to `−∞`
  have hk : Filter.Tendsto
      (fun L : ℝ => b * L / (Real.log L) ^ 2 - (m + j : ℝ) * Real.log L)
      Filter.atTop Filter.atTop := by
    refine tendsto_atTop_mono' _ ?_ hlog
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
      (hdiv.const_mul_atTop hb).eventually_ge_atTop ((m + j : ℝ) + 1)] with L hL hLb
    have hlogpos : 0 < Real.log L := Real.log_pos hL
    have h1' : (1 : ℝ) ≤ b * (L / (Real.log L) ^ 3) - (m + j : ℝ) := by linarith
    have h1 : Real.log L * (1 : ℝ)
        ≤ Real.log L * (b * (L / (Real.log L) ^ 3) - (m + j : ℝ)) :=
      mul_le_mul_of_nonneg_left h1' hlogpos.le
    have h2 : Real.log L * (b * (L / (Real.log L) ^ 3) - (m + j : ℝ))
        = b * L / (Real.log L) ^ 2 - (m + j : ℝ) * Real.log L := by
      field_simp
    linarith
  have hexp : Filter.Tendsto
      (fun L : ℝ => Real.exp ((m + j : ℝ) * Real.log L - b * L / (Real.log L) ^ 2))
      Filter.atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hk)
    convert h using 1
    ext L
    simp only [Function.comp_apply]
    rw [neg_sub]
  -- domination by `exp((m+j) log L − bL/log²L)`
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with L hL
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hlog0 : (0 : ℝ) ≤ Real.log L := (Real.log_pos hL).le
  have hlogL : Real.log L ≤ L := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < L)
    linarith
  rw [Real.norm_of_nonneg (by positivity)]
  have hle : (Real.log L) ^ j ≤ L ^ j := pow_le_pow_left₀ hlog0 hlogL j
  have hstep : L ^ m * (Real.log L) ^ j ≤ L ^ (m + j) := by
    calc L ^ m * (Real.log L) ^ j ≤ L ^ m * L ^ j :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = L ^ (m + j) := by rw [← pow_add]
  have hexpadd : Real.exp ((m + j : ℝ) * Real.log L - b * L / (Real.log L) ^ 2)
      = L ^ (m + j) * Real.exp (-(b * L / (Real.log L) ^ 2)) := by
    rw [show (m + j : ℝ) * Real.log L - b * L / (Real.log L) ^ 2
        = (m + j : ℝ) * Real.log L + -(b * L / (Real.log L) ^ 2) by ring]
    rw [Real.exp_add]
    congr 1
    have hlogpow : Real.log (L ^ (m + j)) = (↑m + ↑j) * Real.log L := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [← hlogpow, Real.exp_log (pow_pos (by linarith : (0 : ℝ) < L) _)]
  calc L ^ m * (Real.log L) ^ j * Real.exp (-(b * L / (Real.log L) ^ 2))
      ≤ L ^ (m + j) * Real.exp (-(b * L / (Real.log L) ^ 2)) :=
        mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le
    _ = Real.exp ((m + j : ℝ) * Real.log L - b * L / (Real.log L) ^ 2) := hexpadd.symm

/-! ## 6. Edge norm bounds for the `ψ₁` rectangle -/

/-- **Vertical-edge norm bound.** For `x > 0`, `0 ≤ T`, `1/2 ≤ σ ≤ 2` and a
zero-free vertical segment `σ + it` (`|t| ≤ T`),
`‖∫_{−T}^{T} F(σ+it) dt‖ ≤ 4·x^{σ+1}·∫_{−T}^{T} ‖ζ'/ζ(σ+it)‖ dt`:
the kernel satisfies `‖1/(s(s+1))‖ ≤ 4/(1+t²) ≤ 4`
(`norm_inv_mul_add_one_le239`). The zero-free hypothesis is what makes `ζ'/ζ`
continuous (hence interval integrable) on the segment. -/
theorem norm_mellinVertical238_le239 {x σ T : ℝ} (hx : 0 < x) (hT : 0 ≤ T)
    (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 2) (hσ1' : σ ≠ 1)
    (hζ : ∀ t ∈ Set.uIcc (-T) T, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) :
    ‖mellinVertical238 x σ T‖ ≤ 4 * x ^ (σ + 1) *
      ∫ t in (-T)..T, ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  let path : ℝ → ℂ := fun t => (σ : ℂ) + (t : ℂ) * Complex.I
  have hpathcont : Continuous path := by
    show Continuous fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I
    fun_prop
  have hcont : ContinuousOn (fun t : ℝ => logDeriv riemannZeta (path t))
      (Set.uIcc (-T) T) := by
    intro t ht
    have hst : path t = (σ : ℂ) + (t : ℂ) * Complex.I := rfl
    have hs1 : path t ≠ 1 := by
      rw [hst]
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, Complex.one_re] at hre
      exact hσ1' (by simpa using hre)
    have hz : riemannZeta (path t) ≠ 0 := by
      rw [hst]
      exact hζ t ht
    have hana : AnalyticAt ℂ riemannZeta (path t) :=
      analyticOn_riemannZeta.analyticOn.analyticAt
        (isOpen_compl_singleton.mem_nhds (by simpa using hs1))
    have hcd : ContinuousAt (fun s : ℂ => deriv riemannZeta s / riemannZeta s) (path t) :=
      (hana.deriv.div hana hz).continuousAt
    have hpath : ContinuousWithinAt path (Set.uIcc (-T) T) t :=
      hpathcont.continuousAt.continuousWithinAt
    have h := hcd.comp_continuousWithinAt hpath
    simpa only [logDeriv_apply, Function.comp_def] using h
  have hint : IntervalIntegrable
      (fun t : ℝ => ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      volume (-T) T :=
    hcont.norm.intervalIntegrable
  have hbint : IntervalIntegrable
      (fun t : ℝ => 4 * x ^ (σ + 1) *
        ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖) volume (-T) T :=
    hint.const_mul _
  rw [mellinVertical238]
  have hmain := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := -T) (b := T)
    (f := fun t : ℝ => mellinIntegrand238 x ((σ : ℂ) + (t : ℂ) * Complex.I))
    (g := fun t : ℝ => 4 * x ^ (σ + 1) *
      ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
    (by linarith) ?_ hbint
  · rwa [intervalIntegral.integral_const_mul] at hmain
  · filter_upwards with t ht
    set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs
    have hre : s.re = σ := by simp [hs]
    have hker : ‖1 / (s * (s + 1))‖ ≤ 4 := by
      refine (norm_inv_mul_add_one_le239 (s := s) ?_ ?_).trans ?_
      · rw [hre]; exact hσ1
      · rw [hre]; exact hσ2
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + s.im ^ 2)]
        nlinarith [sq_nonneg s.im]
    have hpow : ‖(x : ℂ) ^ (s + 1)‖ = x ^ (σ + 1) := by
      rw [norm_ofReal_cpow163 hx]
      simp [hre]
    rw [mellinIntegrand238, norm_div, norm_mul, norm_neg, hpow]
    calc ‖logDeriv riemannZeta s‖ * x ^ (σ + 1) / ‖s * (s + 1)‖
        = ‖logDeriv riemannZeta s‖ * x ^ (σ + 1) * ‖1 / (s * (s + 1))‖ := by
          rw [norm_div, norm_one]; ring
      _ ≤ ‖logDeriv riemannZeta s‖ * x ^ (σ + 1) * 4 := by
          refine mul_le_mul_of_nonneg_left hker (by positivity)
      _ = 4 * x ^ (σ + 1) * ‖logDeriv riemannZeta s‖ := by ring

/-- **Horizontal-edge norm bound from `LogDerivBound177`.**
For `1 ≤ x`, `1/2 ≤ σ₀ ≤ c ≤ 2`, `|T| ≥ 2`, `0 ≤ B`, if `ζ'/ζ` is bounded by
`B·log^A(|T|+2)` on the segment `[σ₀, c] + iT` (`hLD : LogDerivBound177 cl A B`,
with `σ₀ ≥ 1 − cl/log(|T|+2)` so the strip hypothesis covers the segment) and
`ζ` does not vanish there, then
`‖∫_{σ₀}^{c} F(u+iT) du‖ ≤ (c−σ₀)·x^{c+1}·B·log^A(|T|+2)·4/(1+T²)`.

This is the `[σ₀, c]`-edge companion of `norm_mellinHorizontal238_le239` (which
covers the pole-free edge `[c, 2]` with the `Λ`-series bound); the name is new
because the `[c, 2]` version already exists in this file. -/
theorem norm_mellinHorizontal238_logDerivBound239 {x σ₀ c T : ℝ} {A B cl : ℝ}
    (hx : 1 ≤ x) (hσ1 : 1 / 2 ≤ σ₀) (hσc : σ₀ ≤ c) (hc2 : c ≤ 2)
    (hT : 2 ≤ |T|) (hB : 0 ≤ B) (hLD : LogDerivBound177 cl A B)
    (hlow : 1 - cl / Real.log (|T| + 2) ≤ σ₀)
    (hζ : ∀ u ∈ Set.uIcc σ₀ c, riemannZeta ((u : ℂ) + (T : ℂ) * Complex.I) ≠ 0) :
    ‖mellinHorizontal238 x σ₀ c T‖ ≤
      (c - σ₀) * x ^ (c + 1) * B * (Real.log (|T| + 2)) ^ A * (4 / (1 + T ^ 2)) := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hlogT : 0 < Real.log (|T| + 2) := Real.log_pos (by linarith)
  have hbound : ∀ u ∈ Set.uIcc σ₀ c,
      ‖mellinIntegrand238 x ((u : ℂ) + (T : ℂ) * Complex.I)‖ ≤
        B * (Real.log (|T| + 2)) ^ A * x ^ (c + 1) * (4 / (1 + T ^ 2)) := by
    intro u hu
    have hu' : u ∈ Set.uIcc σ₀ c := hu
    rw [Set.uIcc_of_le hσc] at hu
    have hu1 : 1 / 2 ≤ u := le_trans hσ1 hu.1
    have hu2 : u ≤ 2 := le_trans hu.2 hc2
    set s : ℂ := (u : ℂ) + (T : ℂ) * Complex.I with hs
    have hre : s.re = u := by simp [hs]
    have him : s.im = T := by simp [hs]
    have habs : |s.im| = |T| := by rw [him]
    have hs1 : s ≠ 1 := by
      intro h
      have h1 := congrArg Complex.im h
      rw [him] at h1
      simp only [Complex.one_im] at h1
      rw [h1, abs_zero] at hT
      linarith
    have hz : riemannZeta s ≠ 0 := hζ u hu'
    have hld : ‖logDeriv riemannZeta s‖ ≤ B * (Real.log (|T| + 2)) ^ A := by
      have h := hLD s (by rw [habs]; exact hT) hs1 (by rw [habs, hre]; exact le_trans hlow hu.1)
        (by rw [hre]; exact hu2) hz
      rw [habs] at h
      rwa [logDeriv_apply]
    have hker : ‖1 / (s * (s + 1))‖ ≤ 4 / (1 + T ^ 2) := by
      have h := norm_inv_mul_add_one_le239 (s := s) (by rw [hre]; linarith) (by rw [hre]; linarith)
      rwa [him] at h
    have hpow : ‖(x : ℂ) ^ (s + 1)‖ = x ^ (u + 1) := by
      rw [norm_ofReal_cpow163 hx0]
      simp [hre]
    have hxc : x ^ (u + 1) ≤ x ^ (c + 1) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith [hu.2])
    have hlog0 : (0 : ℝ) ≤ Real.log (|T| + 2) := hlogT.le
    rw [mellinIntegrand238, norm_div, norm_mul, norm_neg, hpow]
    calc ‖logDeriv riemannZeta s‖ * x ^ (u + 1) / ‖s * (s + 1)‖
        = ‖logDeriv riemannZeta s‖ * x ^ (u + 1) * ‖1 / (s * (s + 1))‖ := by
          rw [norm_div, norm_one]; ring
      _ ≤ (B * (Real.log (|T| + 2)) ^ A) * x ^ (c + 1) * (4 / (1 + T ^ 2)) := by
          refine mul_le_mul ?_ hker (by positivity) ?_
          · exact mul_le_mul hld hxc (Real.rpow_nonneg hx0.le _) (by positivity)
          · have : (0 : ℝ) ≤ (Real.log (|T| + 2)) ^ A := Real.rpow_nonneg hlog0 A
            positivity
      _ = B * (Real.log (|T| + 2)) ^ A * x ^ (c + 1) * (4 / (1 + T ^ 2)) := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ₀) (b := c)
    (C := B * (Real.log (|T| + 2)) ^ A * x ^ (c + 1) * (4 / (1 + T ^ 2)))
    (fun u hu => hbound u (Set.uIoc_subset_uIcc hu))
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ c - σ₀)] at h
  rw [mellinHorizontal238]
  calc ‖∫ u in σ₀..c, mellinIntegrand238 x ((u : ℂ) + (T : ℂ) * Complex.I)‖
      ≤ B * (Real.log (|T| + 2)) ^ A * x ^ (c + 1) * (4 / (1 + T ^ 2)) * (c - σ₀) := h
    _ = (c - σ₀) * x ^ (c + 1) * B * (Real.log (|T| + 2)) ^ A * (4 / (1 + T ^ 2)) := by ring

/-! ## 7. Strip separation at the band abscissa -/

/-- **Strip separation at the band abscissa, for large `T`.** For every `c > 0`
there is `T₀ ≥ 3` such that `T ≥ T₀` implies `StripSeparation236 c σ₀ T` at
`σ₀ = 1 − c/(3·log²(T+2))`: every zero with `|Im ρ| ≤ 2T` is at distance at least
`c/(2·log²(T+2))` from `σ₀` (indeed strictly to its left).

Zeros with `|Im ρ| < 2` have `Re ρ < 1 − (5/6)c/log²(T+2)` by
`exists_T0_small_zeros239` applied at `(5/2)c`; zeros with `|Im ρ| ≥ 2` are even
further left by the sharp zero-free region `SharpWidth173`, since
`log(|Im ρ|+2) ≤ 2·log(T+2)` and `c'·log(T+2) ≥ (5/3)c` for `T` large. -/
theorem exists_T0_stripSeparation239 {c : ℝ} (hc : 0 < c) :
    ∃ T₀ : ℝ, 3 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      StripSeparation236 c (1 - c / (3 * (Real.log (T + 2)) ^ 2)) T := by
  obtain ⟨c', hc', hSW⟩ := exists_sharpWidth173_unconditional219
  obtain ⟨Tz, hTz3, hTz⟩ := exists_T0_small_zeros239 (c := (5 / 2) * c) (by positivity)
  refine ⟨max 3 (max Tz (Real.exp (5 * c / (3 * c')))), le_trans (by norm_num) (le_max_left _ _),
    fun T hT ρ him => ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_left _ _) hT
  have hTzT : Tz ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hT)
  have hexpT : Real.exp (5 * c / (3 * c')) ≤ T :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT)
  have hT0 : 0 ≤ T := by linarith
  have hlogT : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hlogL : (5 / 3) * c ≤ c' * Real.log (T + 2) := by
    have h1 : 5 * c / (3 * c') ≤ Real.log (T + 2) := by
      calc 5 * c / (3 * c') = Real.log (Real.exp (5 * c / (3 * c'))) := (Real.log_exp _).symm
        _ ≤ Real.log (T + 2) := Real.log_le_log (Real.exp_pos _) (by linarith)
    have h2 : c' * (5 * c / (3 * c')) = (5 / 3) * c := by field_simp
    calc (5 / 3) * c = c' * (5 * c / (3 * c')) := h2.symm
      _ ≤ c' * Real.log (T + 2) := mul_le_mul_of_nonneg_left h1 hc'.le
  -- every zero with `|Im ρ| ≤ 2T` satisfies `Re ρ ≤ 1 − (5/6)c/log²(T+2)`
  have hgap : (5 / 6) * c / (Real.log (T + 2)) ^ 2 ≤ 1 - (ρ : ℂ).re := by
    by_cases h2 : 2 ≤ |(ρ : ℂ).im|
    · have hz : riemannZeta (ρ : ℂ) = 0 := ρ.2.2.2
      have hlog2 : 0 < Real.log (|(ρ : ℂ).im| + 2) :=
        Real.log_pos (by have := abs_nonneg (ρ : ℂ).im; linarith)
      have hlog2le : Real.log (|(ρ : ℂ).im| + 2) ≤ 2 * Real.log (T + 2) := by
        have h1 : |(ρ : ℂ).im| + 2 ≤ 2 * T + 2 := by linarith
        have h2' : 2 * T + 2 ≤ (T + 2) ^ 2 := by nlinarith [sq_nonneg T]
        calc Real.log (|(ρ : ℂ).im| + 2) ≤ Real.log (2 * T + 2) :=
              Real.log_le_log (by positivity) h1
          _ ≤ Real.log ((T + 2) ^ 2) := Real.log_le_log (by linarith) h2'
          _ = 2 * Real.log (T + 2) := by rw [Real.log_pow]; push_cast; ring
      have hre : (ρ : ℂ).re < 1 - c' / Real.log (|(ρ : ℂ).im| + 2) := by
        by_contra hcon
        push Not at hcon
        exact hSW.2 (ρ : ℂ) h2 hcon hz
      have hkey : (5 / 6) * c / (Real.log (T + 2)) ^ 2 ≤ c' / Real.log (|(ρ : ℂ).im| + 2) := by
        have h1 : c' / (2 * Real.log (T + 2)) ≤ c' / Real.log (|(ρ : ℂ).im| + 2) :=
          div_le_div_of_nonneg_left hc'.le hlog2 hlog2le
        have h2' : (5 / 6) * c / (Real.log (T + 2)) ^ 2 ≤ c' / (2 * Real.log (T + 2)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hlogL, hlogT]
        linarith
      linarith
    · push Not at h2
      have h := hTz T hTzT ρ h2
      have heq : (5 / 2) * c / (3 * (Real.log (T + 2)) ^ 2)
          = (5 / 6) * c / (Real.log (T + 2)) ^ 2 := by
        field_simp
        ring
      linarith [h, heq.le]
  have hσ0le : 1 - (5 / 6) * c / (Real.log (T + 2)) ^ 2
      ≤ 1 - c / (3 * (Real.log (T + 2)) ^ 2) := by
    have h1 : c / (3 * (Real.log (T + 2)) ^ 2) ≤ (5 / 6) * c / (Real.log (T + 2)) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (Real.log (T + 2))]
    linarith
  have hrele : (ρ : ℂ).re ≤ 1 - (5 / 6) * c / (Real.log (T + 2)) ^ 2 := by linarith
  have habs : |(1 - c / (3 * (Real.log (T + 2)) ^ 2)) - (ρ : ℂ).re|
      = 1 - c / (3 * (Real.log (T + 2)) ^ 2) - (ρ : ℂ).re := by
    rw [abs_of_nonneg]
    linarith
  rw [habs]
  have hmain : c / (2 * (Real.log (T + 2)) ^ 2)
      ≤ (1 - c / (3 * (Real.log (T + 2)) ^ 2)) - (ρ : ℂ).re := by
    have heq : (1 - c / (3 * (Real.log (T + 2)) ^ 2))
        - (1 - (5 / 6) * c / (Real.log (T + 2)) ^ 2)
        = c / (2 * (Real.log (T + 2)) ^ 2) := by ring
    linarith
  exact hmain

/-! ## 8. Logarithm majorants and the tail of the kernel majorant -/

/-- **Powers of `log` are dominated by `t^{1/2}`.** For `a ≥ 0` there is `C > 0` with
`Real.log (t+2)^a ≤ C·t^{1/2}` for all `t ≥ 3`.

Indeed `log(t+2) ≤ 2·log t`, `(2·log t)^a = 2^a·(log t)^a`, and
`log t ≤ 4a·t^{1/(4a)}` (`Real.log_le_rpow_div`) gives
`(log t)^a ≤ (4a)^a·t^{1/4} ≤ (4a)^a·t^{1/2}`. -/
theorem exists_log_rpow_le_mul_sqrt239 {a : ℝ} (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 3 ≤ t → Real.log (t + 2) ^ a ≤ C * t ^ (1 / 2 : ℝ) := by
  refine ⟨2 ^ a * (4 * a) ^ a, ?_, ?_⟩
  · have h2 : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) a
    have h4a : (0 : ℝ) ≤ 4 * a := by linarith
    rcases eq_or_lt_of_le h4a with h | h
    · have ha0 : a = 0 := by linarith
      rw [ha0]
      simp
    · exact mul_pos h2 (Real.rpow_pos_of_pos h a)
  · intro t ht
    have ht0 : (0 : ℝ) < t := by linarith
    have ht1 : (1 : ℝ) ≤ t := by linarith
    rcases eq_or_lt_of_le ha with h | h
    · have ha0 : a = 0 := h.symm
      rw [ha0]
      have h1 : (1 : ℝ) ≤ t ^ (1 / 2 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
      simpa using h1
    · have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht1
      have hlog2 : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
      have hle1 : Real.log (t + 2) ≤ 2 * Real.log t := by
        have h1 : Real.log (t + 2) ≤ Real.log (3 * t) :=
          Real.log_le_log (by linarith) (by linarith)
        have h2 : Real.log (3 * t) = Real.log 3 + Real.log t :=
          Real.log_mul (by norm_num) (by linarith)
        have h3 : Real.log 3 ≤ Real.log t := Real.log_le_log (by norm_num) (by linarith)
        linarith
      have hstep1 : Real.log (t + 2) ^ a ≤ (2 * Real.log t) ^ a :=
        Real.rpow_le_rpow hlog2 hle1 h.le
      have hstep2 : (2 * Real.log t) ^ a = 2 ^ a * (Real.log t) ^ a :=
        Real.mul_rpow (by norm_num) hlogt
      have hlog3 : Real.log t ≤ 4 * a * t ^ (1 / (4 * a)) := by
        have hε : (0 : ℝ) < 1 / (4 * a) := by positivity
        have h := Real.log_le_rpow_div ht0.le hε
        have heq : t ^ (1 / (4 * a)) / (1 / (4 * a)) = 4 * a * t ^ (1 / (4 * a)) := by
          field_simp
        linarith
      have hstep3 : (Real.log t) ^ a ≤ (4 * a * t ^ (1 / (4 * a))) ^ a :=
        Real.rpow_le_rpow hlogt hlog3 h.le
      have h4a : (0 : ℝ) ≤ 4 * a := by linarith
      have ht14 : (0 : ℝ) ≤ t ^ (1 / (4 * a)) := Real.rpow_nonneg ht0.le _
      have hstep4 : (4 * a * t ^ (1 / (4 * a))) ^ a = (4 * a) ^ a * t ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow h4a ht14, ← Real.rpow_mul ht0.le]
        congr 1
        field_simp
      have hstep5 : t ^ (1 / 4 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
      have hC0 : (0 : ℝ) ≤ 2 ^ a * (4 * a) ^ a :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) a) (Real.rpow_nonneg h4a a)
      calc Real.log (t + 2) ^ a ≤ (2 * Real.log t) ^ a := hstep1
        _ = 2 ^ a * (Real.log t) ^ a := hstep2
        _ ≤ 2 ^ a * (4 * a * t ^ (1 / (4 * a))) ^ a :=
            mul_le_mul_of_nonneg_left hstep3 (Real.rpow_nonneg (by norm_num) a)
        _ = 2 ^ a * ((4 * a) ^ a * t ^ (1 / 4 : ℝ)) := by rw [hstep4]
        _ = 2 ^ a * (4 * a) ^ a * t ^ (1 / 4 : ℝ) := by ring
        _ ≤ 2 ^ a * (4 * a) ^ a * t ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hstep5 hC0

/-- **The `Ioi`-tail of the kernel majorant.** For `a ≥ 0` there are `C > 0`, `T₀ ≥ 2`
with `∫_{t>T} log(t+2)^a/(1+t²) ≤ C·T^{−1/2}` for every `T ≥ T₀`:
`log(t+2)^a ≤ Cl·t^{1/2}` and `t^{1/2}/(1+t²) ≤ t^{−3/2}`, whose tail integral is
`2·T^{−1/2}` (`integral_Ioi_rpow_of_lt`). -/
theorem exists_integral_Ioi_log_rpow_div_one_add_sq_le239 {a : ℝ} (ha : 0 ≤ a) :
    ∃ C T₀ : ℝ, 0 < C ∧ 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ∫ t in Set.Ioi T, Real.log (t + 2) ^ a / (1 + t ^ 2) ≤ C * T ^ (-(1 / 2) : ℝ) := by
  obtain ⟨Cl, hCl, hlog⟩ := exists_log_rpow_le_mul_sqrt239 ha
  refine ⟨2 * Cl, 3, by positivity, by norm_num, fun T hT => ?_⟩
  have hT0 : (0 : ℝ) < T := by linarith
  have hg_int : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-(3 / 2) : ℝ)) (Set.Ioi T) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT0
  have hcont : ContinuousOn (fun t : ℝ => Real.log (t + 2) ^ a / (1 + t ^ 2))
      (Set.Ioi T) := by
    have hp : ContinuousOn (fun t : ℝ => t + 2) (Set.Ioi T) := by fun_prop
    have hlog' : ContinuousOn (fun t : ℝ => Real.log (t + 2)) (Set.Ioi T) :=
      Real.continuousOn_log.comp' hp (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have := Set.mem_Ioi.mp ht
        linarith)
    exact (hlog'.rpow_const (fun t _ => Or.inr ha)).div (by fun_prop)
      (fun t _ => by positivity)
  -- pointwise majorant for `t ≥ 3`: `log(t+2)^a/(1+t²) ≤ Cl·t^{−3/2}`
  have hpoint : ∀ t : ℝ, 3 ≤ t →
      Real.log (t + 2) ^ a / (1 + t ^ 2) ≤ Cl * t ^ (-(3 / 2) : ℝ) := by
    intro t ht3
    have ht0 : (0 : ℝ) < t := by linarith
    have h1 := hlog t ht3
    have h2 : (0 : ℝ) ≤ Cl * t ^ (1 / 2 : ℝ) := by positivity
    have h3 : t * t ≤ (1 : ℝ) + t * t := by nlinarith [mul_self_nonneg t]
    have hpow : t ^ (1 / 2 : ℝ) / (t * t) = t ^ (-(3 / 2) : ℝ) := by
      have h2' : t * t = t ^ (2 : ℝ) := by rw [Real.rpow_two, pow_two]
      rw [h2', ← Real.rpow_sub ht0 (1 / 2 : ℝ) (2 : ℝ)]
      have he : (1 / 2 : ℝ) - 2 = -(3 / 2) := by norm_num
      rw [he]
    calc Real.log (t + 2) ^ a / (1 + t ^ 2)
        = Real.log (t + 2) ^ a / (1 + t * t) := by rw [pow_two]
      _ ≤ Cl * t ^ (1 / 2 : ℝ) / (1 + t * t) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ Cl * t ^ (1 / 2 : ℝ) / (t * t) :=
          div_le_div_of_nonneg_left h2 (by positivity) h3
      _ = Cl * (t ^ (1 / 2 : ℝ) / (t * t)) := by ring
      _ = Cl * t ^ (-(3 / 2) : ℝ) := by rw [hpow]
  have hf_int : MeasureTheory.IntegrableOn
      (fun t : ℝ => Real.log (t + 2) ^ a / (1 + t ^ 2)) (Set.Ioi T) := by
    refine (hg_int.const_mul Cl).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht3 : 3 ≤ t := by linarith [Set.mem_Ioi.mp ht]
    rw [Real.norm_of_nonneg
      (div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) a) (by positivity))]
    exact hpoint t ht3
  have hmono : ∫ t in Set.Ioi T, Real.log (t + 2) ^ a / (1 + t ^ 2)
      ≤ ∫ t in Set.Ioi T, Cl * t ^ (-(3 / 2) : ℝ) :=
    MeasureTheory.setIntegral_mono_on hf_int (hg_int.const_mul Cl) measurableSet_Ioi
      fun t ht => hpoint t (by linarith [Set.mem_Ioi.mp ht])
  have hval : ∫ t in Set.Ioi T, Cl * t ^ (-(3 / 2) : ℝ) = 2 * Cl * T ^ (-(1 / 2) : ℝ) := by
    rw [MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (a := -(3 / 2)) (by norm_num) hT0]
    have hexp : T ^ (-(3 / 2) + 1 : ℝ) = T ^ (-(1 / 2) : ℝ) := by
      rw [Real.rpow_right_inj hT0 (by linarith : T ≠ 1)]
      norm_num
    have hdiv : (-(3 / 2) + 1 : ℝ) = -(1 / 2) := by norm_num
    rw [hexp, hdiv, neg_div_neg_eq, div_eq_mul_inv,
      show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num, mul_comm]
    ring
  rw [hval] at hmono
  exact hmono

/-- Integrability of the kernel majorant `log(t+2)^a/(1+t²)` on `Ioi T`, `T ≥ 3`:
it is dominated by `Cl·t^{−3/2}` (`exists_log_rpow_le_mul_sqrt239`). -/
theorem integrableOn_log_rpow_div_one_add_sq239 {a : ℝ} (ha : 0 ≤ a) {T : ℝ} (hT : 3 ≤ T) :
    MeasureTheory.IntegrableOn (fun t : ℝ => Real.log (t + 2) ^ a / (1 + t ^ 2))
      (Set.Ioi T) := by
  obtain ⟨Cl, hCl, hlog⟩ := exists_log_rpow_le_mul_sqrt239 ha
  have hT0 : (0 : ℝ) < T := by linarith
  have hg_int : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-(3 / 2) : ℝ)) (Set.Ioi T) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT0
  have hcont : ContinuousOn (fun t : ℝ => Real.log (t + 2) ^ a / (1 + t ^ 2))
      (Set.Ioi T) := by
    have hp : ContinuousOn (fun t : ℝ => t + 2) (Set.Ioi T) := by fun_prop
    have hlog' : ContinuousOn (fun t : ℝ => Real.log (t + 2)) (Set.Ioi T) :=
      Real.continuousOn_log.comp' hp (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have := Set.mem_Ioi.mp ht
        linarith)
    exact (hlog'.rpow_const (fun t _ => Or.inr ha)).div (by fun_prop)
      (fun t _ => by positivity)
  refine (hg_int.const_mul Cl).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht3 : 3 ≤ t := by linarith [Set.mem_Ioi.mp ht]
  have ht0 : (0 : ℝ) < t := by linarith
  have h1 := hlog t ht3
  have h2 : (0 : ℝ) ≤ Cl * t ^ (1 / 2 : ℝ) := by positivity
  have h3 : t * t ≤ (1 : ℝ) + t * t := by nlinarith [mul_self_nonneg t]
  have hpow : t ^ (1 / 2 : ℝ) / (t * t) = t ^ (-(3 / 2) : ℝ) := by
    have h2' : t * t = t ^ (2 : ℝ) := by rw [Real.rpow_two, pow_two]
    rw [h2', ← Real.rpow_sub ht0 (1 / 2 : ℝ) (2 : ℝ)]
    have he : (1 / 2 : ℝ) - 2 = -(3 / 2) := by norm_num
    rw [he]
  rw [Real.norm_of_nonneg
    (div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) a) (by positivity))]
  calc Real.log (t + 2) ^ a / (1 + t ^ 2)
      = Real.log (t + 2) ^ a / (1 + t * t) := by rw [pow_two]
    _ ≤ Cl * t ^ (1 / 2 : ℝ) / (1 + t * t) :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ ≤ Cl * t ^ (1 / 2 : ℝ) / (t * t) :=
        div_le_div_of_nonneg_left h2 (by positivity) h3
    _ = Cl * (t ^ (1 / 2 : ℝ) / (t * t)) := by ring
    _ = Cl * t ^ (-(3 / 2) : ℝ) := by rw [hpow]

/-- **Pointwise norm bound for the `ψ₁` Mellin integrand from a log-derivative
bound.** For `x > 0`, `1/2 ≤ c ≤ 2` and `t : ℝ`,
`‖−(ζ'/ζ)(c+it)·x^{c+it+1}/((c+it)(c+it+1))‖ ≤ x^{c+1}·B·log^K(|t|+2)·4/(1+t²)`
whenever `‖(ζ'/ζ)(c+it)‖ ≤ B·log^K(|t|+2)`: the kernel satisfies
`‖1/(s(s+1))‖ ≤ 4/(1+(Im s)²)` (`norm_inv_mul_add_one_le239`) and
`‖x^{s+1}‖ = x^{Re s+1}`. -/
theorem norm_mellinIntegrand238_le_logDeriv239 {x c t B K : ℝ} (hx : 0 < x)
    (hc1 : 1 / 2 ≤ c) (hc2 : c ≤ 2) (hB : 0 ≤ B)
    (hld : ‖logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ B * Real.log (|t| + 2) ^ K) :
    ‖mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ x ^ (c + 1) * B * 4 * (Real.log (|t| + 2) ^ K / (1 + t ^ 2)) := by
  set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I with hs
  have hre : s.re = c := by simp [hs]
  have him : s.im = t := by simp [hs]
  have hker : ‖1 / (s * (s + 1))‖ ≤ 4 / (1 + t ^ 2) := by
    have h := norm_inv_mul_add_one_le239 (s := s) (by rw [hre]; linarith) (by rw [hre]; linarith)
    rwa [him] at h
  have hpow : ‖(x : ℂ) ^ (s + 1)‖ = x ^ (c + 1) := by
    rw [norm_ofReal_cpow163 hx]
    simp [hre]
  rw [mellinIntegrand238, norm_div, norm_mul, norm_neg, hpow]
  calc ‖logDeriv riemannZeta s‖ * x ^ (c + 1) / ‖s * (s + 1)‖
      = ‖logDeriv riemannZeta s‖ * x ^ (c + 1) * ‖1 / (s * (s + 1))‖ := by
        rw [norm_div, norm_one]; ring
    _ ≤ (B * Real.log (|t| + 2) ^ K) * x ^ (c + 1) * (4 / (1 + t ^ 2)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hld (by positivity)) hker (by positivity) ?_
        have hlog0 : (0 : ℝ) ≤ Real.log (|t| + 2) ^ K :=
          Real.rpow_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) K
        positivity
    _ = x ^ (c + 1) * B * 4 * (Real.log (|t| + 2) ^ K / (1 + t ^ 2)) := by ring

/-- **`Ioi`-tail bound for the `ψ₁` Mellin integrand.** With `1 < c ≤ 2`, `T ≥ 0`,
a log-derivative bound `‖(ζ'/ζ)(c+it)‖ ≤ B·log^K(|t|+2)` for `|t| ≥ T`, and a
bound `∫_{Ioi T} log^K(t+2)/(1+t²) ≤ C`, the tail integral of the `ψ₁` Mellin
integrand is at most `x^{c+1}·B·4·C`. -/
theorem norm_setIntegral_Ioi_mellin238_le239 {x c T B C K : ℝ}
    (hx : 0 < x) (hc : 1 < c) (hc2 : c ≤ 2) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hLD : ∀ t : ℝ, T ≤ |t| →
      ‖logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B * Real.log (|t| + 2) ^ K)
    (hint : MeasureTheory.IntegrableOn
      (fun t : ℝ => Real.log (t + 2) ^ K / (1 + t ^ 2)) (Set.Ioi T))
    (hintval : ∫ t in Set.Ioi T, Real.log (t + 2) ^ K / (1 + t ^ 2) ≤ C) :
    ‖∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ x ^ (c + 1) * B * 4 * C := by
  have hkernel : ∀ t ∈ Set.Ioi T,
      ‖mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ x ^ (c + 1) * B * 4 * (Real.log (t + 2) ^ K / (1 + t ^ 2)) := by
    intro t ht
    have htT : T < t := ht
    have ht0 : 0 < t := lt_of_le_of_lt hT htT
    have hld := hLD t (by rw [abs_of_pos ht0]; linarith)
    have h := norm_mellinIntegrand238_le_logDeriv239 (t := t) hx (by linarith) hc2 hB hld
    rwa [abs_of_pos ht0] at h
  have hmaj : MeasureTheory.IntegrableOn
      (fun t : ℝ => x ^ (c + 1) * B * 4 * (Real.log (t + 2) ^ K / (1 + t ^ 2)))
      (Set.Ioi T) :=
    hint.const_mul _
  have hF : MeasureTheory.IntegrableOn
      (fun t : ℝ => mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)) (Set.Ioi T) := by
    refine hmaj.mono' ((continuous_mellinIntegrand238_at239 hx hc).aestronglyMeasurable.restrict) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    exact hkernel t ht
  calc ‖∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ∫ t in Set.Ioi T, ‖mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi T,
          x ^ (c + 1) * B * 4 * (Real.log (t + 2) ^ K / (1 + t ^ 2)) := by
        refine MeasureTheory.setIntegral_mono_on hF.norm hmaj measurableSet_Ioi
          (fun t ht => hkernel t ht)
    _ = x ^ (c + 1) * B * 4 * ∫ t in Set.Ioi T, Real.log (t + 2) ^ K / (1 + t ^ 2) := by
        rw [MeasureTheory.integral_const_mul]
    _ ≤ x ^ (c + 1) * B * 4 * C := by
        refine mul_le_mul_of_nonneg_left hintval ?_
        have hx0 : (0 : ℝ) ≤ x ^ (c + 1) := Real.rpow_nonneg hx.le _
        positivity

/-- **`Iic (−T)`-tail bound for the `ψ₁` Mellin integrand.** Same hypotheses as
`norm_setIntegral_Ioi_mellin238_le239`; the integral over `Iic (−T)` is the
integral over `Ioi T` of `t ↦ F(c−it)` (`integral_comp_neg_Iic`), and
`‖F(c−it)‖ = ‖F(c+it)‖` is bounded by the same majorant. -/
theorem norm_setIntegral_Iic_neg_mellin238_le239 {x c T B C K : ℝ}
    (hx : 0 < x) (hc : 1 < c) (hc2 : c ≤ 2) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hLD : ∀ t : ℝ, T ≤ |t| →
      ‖logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B * Real.log (|t| + 2) ^ K)
    (hint : MeasureTheory.IntegrableOn
      (fun t : ℝ => Real.log (t + 2) ^ K / (1 + t ^ 2)) (Set.Ioi T))
    (hintval : ∫ t in Set.Ioi T, Real.log (t + 2) ^ K / (1 + t ^ 2) ≤ C) :
    ‖∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ x ^ (c + 1) * B * 4 * C := by
  -- substitute `t ↦ −t`: the integral over `Iic (−T)` becomes one over `Ioi T`
  have hsub : (∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
      = ∫ u in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + ((-u : ℝ) : ℂ) * Complex.I) := by
    have h := integral_comp_neg_Iic (-T)
      (fun u : ℝ => mellinIntegrand238 x ((c : ℂ) + ((-u : ℝ) : ℂ) * Complex.I))
    simpa only [neg_neg] using h
  rw [hsub]
  have hkernel : ∀ u ∈ Set.Ioi T,
      ‖mellinIntegrand238 x ((c : ℂ) + ((-u : ℝ) : ℂ) * Complex.I)‖
        ≤ x ^ (c + 1) * B * 4 * (Real.log (u + 2) ^ K / (1 + u ^ 2)) := by
    intro u hu
    have hu0 : 0 < u := lt_of_le_of_lt hT hu
    have hld := hLD (-u) (by rw [abs_neg, abs_of_pos hu0]; exact le_of_lt hu)
    have h := norm_mellinIntegrand238_le_logDeriv239 (t := -u) hx (by linarith) hc2 hB hld
    rwa [abs_neg, abs_of_pos hu0, neg_sq] at h
  have hmaj : MeasureTheory.IntegrableOn
      (fun t : ℝ => x ^ (c + 1) * B * 4 * (Real.log (t + 2) ^ K / (1 + t ^ 2)))
      (Set.Ioi T) :=
    hint.const_mul _
  have hF : MeasureTheory.IntegrableOn
      (fun u : ℝ => mellinIntegrand238 x ((c : ℂ) + ((-u : ℝ) : ℂ) * Complex.I))
      (Set.Ioi T) := by
    refine hmaj.mono' ?_ ?_
    · have hcont : Continuous fun u : ℝ => mellinIntegrand238 x ((c : ℂ) + ((-u : ℝ) : ℂ) * Complex.I) := by
        have hpath : Continuous fun u : ℝ => (c : ℂ) + ((-u : ℝ) : ℂ) * Complex.I := by fun_prop
        exact ContinuousOn.comp_continuous (continuousOn_mellinIntegrand238 hx)
          hpath (fun u => by simpa using hc)
      exact hcont.aestronglyMeasurable.restrict
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      exact hkernel u hu
  calc ‖∫ u in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + ((-u : ℝ) : ℂ) * Complex.I)‖
      ≤ ∫ u in Set.Ioi T,
          ‖mellinIntegrand238 x ((c : ℂ) + ((-u : ℝ) : ℂ) * Complex.I)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u in Set.Ioi T,
          x ^ (c + 1) * B * 4 * (Real.log (u + 2) ^ K / (1 + u ^ 2)) := by
        refine MeasureTheory.setIntegral_mono_on hF.norm hmaj measurableSet_Ioi
          (fun u hu => hkernel u hu)
    _ = x ^ (c + 1) * B * 4 * ∫ u in Set.Ioi T, Real.log (u + 2) ^ K / (1 + u ^ 2) := by
        rw [MeasureTheory.integral_const_mul]
    _ ≤ x ^ (c + 1) * B * 4 * C := by
        refine mul_le_mul_of_nonneg_left hintval ?_
        have hx0 : (0 : ℝ) ≤ x ^ (c + 1) := Real.rpow_nonneg hx.le _
        positivity

/-! ## 9. Logarithm bounds for the height `T = (log x)^M` -/

/-- `log (L + 3) ≤ 2 log L` for `L ≥ 3`. -/
theorem log_add_three_le_two_mul_log239 {L : ℝ} (hL : 3 ≤ L) :
    Real.log (L + 3) ≤ 2 * Real.log L := by
  have hpos : (0 : ℝ) < L := by linarith
  have h1 : L + 3 ≤ L * L := by nlinarith
  calc Real.log (L + 3) ≤ Real.log (L * L) := Real.log_le_log (by linarith) h1
    _ = 2 * Real.log L := by
        rw [Real.log_mul hpos.ne' hpos.ne']
        ring

/-- `log (L ^ M + 3) ≤ 2 M log L` for `L ≥ 3`, `M ≥ 1`. -/
theorem log_pow_add_three_le_two_mul239 {L : ℝ} (hL : 3 ≤ L) {M : ℕ} (hM : 1 ≤ M) :
    Real.log (L ^ M + 3) ≤ 2 * M * Real.log L := by
  have hpos : (0 : ℝ) < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos (by linarith)
  have hLM3 : 3 ≤ L ^ M := by
    calc (3 : ℝ) ≤ L := hL
      _ = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ M := pow_le_pow_right₀ (by linarith) hM
  have h1 : L ^ M + 3 ≤ 2 * L ^ M := by linarith
  have h2 : Real.log 2 ≤ M * Real.log L := by
    have h3 : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log 2 ≤ Real.log L := h3
      _ = 1 * Real.log L := (one_mul _).symm
      _ ≤ M * Real.log L := by
          apply mul_le_mul_of_nonneg_right _ hlog.le
          exact_mod_cast hM
  calc Real.log (L ^ M + 3) ≤ Real.log (2 * L ^ M) := Real.log_le_log (by linarith) h1
    _ = Real.log 2 + M * Real.log L := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    _ ≤ 2 * M * Real.log L := by linarith

/-! ## 10. The `ψ₁`-rate from the rectangle shift identity -/

set_option maxHeartbeats 3000000 in
/-- **The `ψ₁`-rate from the rectangle shift identity** (`RectangleShift238`), at the
band abscissa `σ₀ = 1 − c/(3 log²(T+2))` of the vertical `L¹` bound, the right edge
`c = 1 + 1/log x` and the good height `T = (log x)^M + θ`. -/
theorem psiOneRate238_of_rectangle239 (hR : RectangleShift238) (A : ℕ) :
    PsiOneRate238 A := by
  obtain ⟨Cv, hCv0, cZ, hcZ, hZFR, hVint⟩ := exists_verticalLogDerivBoundCorrected236
  obtain ⟨cLD, ALD, BLD, hcLD, hBLD, hLD⟩ := exists_logDerivBound177_smallC238
  obtain ⟨c2, hc2pos, hZFR2⟩ := exists_riemannZeta_ne_zero_log_sq_small_height200
  obtain ⟨Tsep, hTsep3, hTsep⟩ := exists_T0_stripSeparation239 hcZ
  obtain ⟨Tz, hTz3, hTz⟩ := exists_T0_small_zeros239 hcZ
  -- exponent bookkeeping: `K = ⌊A'⌋ + 1 ≥ A'` and `M = 2A + 10 + 4K`
  set K : ℕ := ⌊ALD⌋₊ + 1 with hK
  have hALDle : ALD ≤ (K : ℝ) := by
    have h := Nat.lt_floor_add_one ALD
    rw [hK]
    push_cast
    linarith
  set M : ℕ := 2 * A + 10 + 4 * K with hM
  have hM1 : 1 ≤ M := by omega
  have hM3 : 3 ≤ M := by omega
  have hM2A : A + K + 2 ≤ 2 * M := by omega
  -- `LogDerivBound177` at the integer exponent `K ≥ A'`
  have hLDK : LogDerivBound177 cLD (K : ℝ) BLD := by
    intro s hT hs1 hlo hhi hζ
    have h := hLD s hT hs1 hlo hhi hζ
    have hlog1 : (1 : ℝ) ≤ Real.log (|s.im| + 2) := one_le_log_abs_add_two235 hT
    have hpow : (Real.log (|s.im| + 2)) ^ ALD ≤ (Real.log (|s.im| + 2)) ^ (K : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 hALDle
    exact h.trans (mul_le_mul_of_nonneg_left hpow hBLD.le)
  -- tail constant of the kernel majorant at exponent `K`
  obtain ⟨CtailK, TtailK, hCtailK, hTtailK2, htailK⟩ :=
    exists_integral_Ioi_log_rpow_div_one_add_sq_le239 (a := (K : ℝ)) (Nat.cast_nonneg K)
  -- decay constant of the vertical edge
  set b : ℝ := cZ / (12 * (M : ℝ) ^ 2) with hb
  have hb0 : 0 < b := by rw [hb]; positivity
  -- eventual facts in `x`
  have hlogtop : Tendsto (fun x : ℝ => Real.log x) atTop atTop := Real.tendsto_log_atTop
  have evx1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x := eventually_ge_atTop 1
  have evL3 : ∀ᶠ x : ℝ in atTop, 3 ≤ Real.log x :=
    hlogtop.eventually (eventually_ge_atTop 3)
  have evTsep : ∀ᶠ x : ℝ in atTop, Tsep ≤ Real.log x :=
    hlogtop.eventually (eventually_ge_atTop Tsep)
  have evTz : ∀ᶠ x : ℝ in atTop, Tz ≤ Real.log x :=
    hlogtop.eventually (eventually_ge_atTop Tz)
  have evC1 : ∀ᶠ x : ℝ in atTop, Real.exp (2 * cZ) ≤ Real.log x :=
    hlogtop.eventually (eventually_ge_atTop (Real.exp (2 * cZ)))
  have evC2 : ∀ᶠ x : ℝ in atTop,
      Real.exp (cZ * (Real.log 4) ^ 2 / (3 * c2)) ≤ Real.log x :=
    hlogtop.eventually (eventually_ge_atTop (Real.exp (cZ * (Real.log 4) ^ 2 / (3 * c2))))
  have evC3 : ∀ᶠ x : ℝ in atTop, Real.exp (cZ / (3 * cLD)) ≤ Real.log x :=
    hlogtop.eventually (eventually_ge_atTop (Real.exp (cZ / (3 * cLD))))
  have evCons : ∀ᶠ x : ℝ in atTop,
      (8 * Real.exp 1 * BLD * (2 * (M : ℝ)) ^ K + 1) ≤ Real.log x :=
    hlogtop.eventually (eventually_ge_atTop (8 * Real.exp 1 * BLD * (2 * (M : ℝ)) ^ K + 1))
  have evTtail : ∀ᶠ x : ℝ in atTop, TtailK ≤ Real.log x :=
    hlogtop.eventually (eventually_ge_atTop TtailK)
  have evTailK : ∀ᶠ x : ℝ in atTop, Real.exp 1 * BLD * 4 * CtailK ≤ Real.log x :=
    hlogtop.eventually (eventually_ge_atTop (Real.exp 1 * BLD * 4 * CtailK))
  have evV : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ (M + A) * (Real.log (Real.log x)) ^ 2
          * Real.exp (-(b * Real.log x / (Real.log (Real.log x)) ^ 2))
        ≤ 1 / (64 * (Cv + 1) * (M : ℝ) ^ 2 + 1) :=
    ((tendsto_pow_mul_log_pow_mul_exp_neg_div_log_sq239 (M + A) 2 hb0).comp hlogtop).eventually
      (eventually_le_nhds (by positivity))
  -- the main eventual estimate
  have hmain : ∀ᶠ x : ℝ in atTop, |psiOne238 x - x ^ 2 / 2| ≤ 5 * x ^ 2 / (Real.log x) ^ A := by
    filter_upwards [evx1, evL3, evTsep, evTz, evC1, evC2, evC3, evCons, evTtail, evTailK, evV] with
      x hx1 hL3 hTsepL hTzL hC1 hC2 hC3 hCons hTtailL hTailKL hVdec
    set L : ℝ := Real.log x with hL
    have hL0 : 0 < L := by linarith
    have hL1 : 1 ≤ L := by linarith
    have hx0 : 0 < x := by linarith
    have hx1' : 1 < x := by
      have hexp : x = Real.exp L := by rw [hL]; exact (Real.exp_log hx0).symm
      rw [hexp, Real.one_lt_exp_iff]
      linarith
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hLM3 : 3 ≤ L ^ M := by
      calc (3 : ℝ) ≤ L := hL3
        _ = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ M := pow_le_pow_right₀ (by linarith) hM1
    have hLM1 : 1 ≤ L ^ M := le_trans (by norm_num) hLM3
    have hlogL0 : 0 < Real.log L := Real.log_pos (by linarith)
    have hMlogL1 : 1 ≤ M * Real.log L := by
      have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      have h2 : (1 : ℝ) ≤ Real.log L := by
        have h : Real.log 3 ≤ Real.log L := Real.log_le_log (by norm_num) hL3
        have h3 : (1 : ℝ) ≤ Real.log 3 := by
          rw [show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
          exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
        linarith
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (M : ℝ) * Real.log L := by
            apply mul_le_mul h1 h2 zero_le_one (by linarith)
    have hMlogL0 : 0 < M * Real.log L := lt_of_lt_of_le zero_lt_one hMlogL1
    -- good height and the height `T`
    obtain ⟨θ, hθI, hθgood⟩ := exists_goodHeight239 L (M - 3)
    have hMeq : M - 3 + 3 = M := Nat.sub_add_cancel hM3
    rw [hMeq] at hθgood
    have hθ0 : 0 ≤ θ := hθI.1
    have hθ1 : θ < 1 := hθI.2
    set T : ℝ := L ^ M + θ with hT
    have hTM : L ^ M ≤ T := by rw [hT]; linarith
    have hTM1 : T ≤ L ^ M + 1 := by rw [hT]; linarith
    have hT3 : 3 ≤ T := le_trans hLM3 hTM
    have hT2 : 2 ≤ T := by linarith
    have hT1 : 1 ≤ T := by linarith
    have hT0 : 0 ≤ T := by linarith
    -- logarithm bounds
    have hlogTpos : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
    have hlogTge : (M : ℝ) * Real.log L ≤ Real.log (T + 2) := by
      calc (M : ℝ) * Real.log L = Real.log (L ^ M) := by
            rw [Real.log_pow]
        _ ≤ Real.log (T + 2) := Real.log_le_log (by positivity) (by linarith)
    have hlogTle : Real.log (T + 2) ≤ 2 * M * Real.log L := by
      have h1 : T + 2 ≤ 2 * L ^ M := by linarith
      have h2 : Real.log (T + 2) ≤ Real.log (2 * L ^ M) :=
        Real.log_le_log (by positivity) h1
      have h3 : Real.log (2 * L ^ M) = Real.log 2 + M * Real.log L := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have h4 : Real.log 2 ≤ M * Real.log L := by
        have h5 : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) (by linarith)
        calc Real.log 2 ≤ Real.log L := h5
          _ = 1 * Real.log L := (one_mul _).symm
          _ ≤ M * Real.log L := by
              apply mul_le_mul_of_nonneg_right _ (by linarith)
              exact_mod_cast hM1
      rw [h3] at h2
      linarith
    have hlogTsq : (Real.log (T + 2)) ^ 2 ≤ 4 * (M : ℝ) ^ 2 * (Real.log L) ^ 2 := by
      have h0 : 0 ≤ Real.log (T + 2) := hlogTpos.le
      nlinarith [hlogTle]
    have hlogT1 : (1 : ℝ) ≤ Real.log (T + 2) := le_trans hMlogL1 hlogTge
    have hM1' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    -- the right edge and the band abscissa
    set c : ℝ := 1 + 1 / L with hc
    have hc1 : 1 < c := by
      rw [hc]
      have : 0 < 1 / L := by positivity
      linarith
    have hc2 : c ≤ 2 := by
      rw [hc]
      have : 1 / L ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      linarith
    set σ₀ : ℝ := 1 - cZ / (3 * (Real.log (T + 2)) ^ 2) with hσ
    have hσlt1 : σ₀ < 1 := by
      rw [hσ]
      have : 0 < cZ / (3 * (Real.log (T + 2)) ^ 2) := by positivity
      linarith
    have hσhalf : 1 / 2 ≤ σ₀ := by
      rw [hσ]
      have h2c : 2 * cZ ≤ M * Real.log L := by
        have h1 : 2 * cZ ≤ Real.log L := by
          have h := Real.log_le_log (Real.exp_pos (2 * cZ)) hC1
          rwa [Real.log_exp] at h
        calc 2 * cZ ≤ Real.log L := h1
          _ = 1 * Real.log L := (one_mul _).symm
          _ ≤ M * Real.log L := by
              apply mul_le_mul_of_nonneg_right _ (by linarith)
              exact_mod_cast hM1
      have hlog2 : 2 * cZ ≤ Real.log (T + 2) := le_trans h2c hlogTge
      have hsq : 2 * cZ ≤ 3 * (Real.log (T + 2)) ^ 2 := by
        nlinarith [hlog2, hlogT1]
      have h4 : cZ / (3 * (Real.log (T + 2)) ^ 2) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [hsq]
      linarith only [h4]
    have hσ0pos : 0 < σ₀ := by linarith
    have hσ0c : σ₀ < c := lt_trans hσlt1 hc1
    -- every zero with `|Im ρ| ≤ T` is left of `σ₀`
    have hre_lt : ∀ ρ : Zero190, |(ρ : ℂ).im| ≤ T → (ρ : ℂ).re < σ₀ := by
      intro ρ him
      by_cases h2 : 2 ≤ |(ρ : ℂ).im|
      · have hz : riemannZeta (ρ : ℂ) = 0 := ρ.2.2.2
        have hlog2 : 0 < Real.log (|(ρ : ℂ).im| + 2) := Real.log_pos (by linarith)
        have hle : Real.log (|(ρ : ℂ).im| + 2) ≤ Real.log (T + 2) :=
          Real.log_le_log (by linarith) (by linarith)
        have hlt : (ρ : ℂ).re < 1 - cZ / (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 := by
          by_contra hcon
          push Not at hcon
          exact hZFR (ρ : ℂ) h2 hcon hz
        have hkey : cZ / (3 * (Real.log (T + 2)) ^ 2)
            ≤ cZ / (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 := by
          have hsq : (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 ≤ (Real.log (T + 2)) ^ 2 :=
            pow_le_pow_left₀ hlog2.le hle 2
          calc cZ / (3 * (Real.log (T + 2)) ^ 2) ≤ cZ / (Real.log (T + 2)) ^ 2 := by
                apply div_le_div_of_nonneg_left hcZ.le (by positivity)
                nlinarith [sq_nonneg (Real.log (T + 2))]
            _ ≤ cZ / (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 :=
                div_le_div_of_nonneg_left hcZ.le (by positivity) hsq
        show (ρ : ℂ).re < 1 - cZ / (3 * (Real.log (T + 2)) ^ 2)
        linarith
      · push Not at h2
        have hLT : L ≤ L ^ M := by
          have h := pow_le_pow_right₀ hL1 hM1
          simpa using h
        exact hTz T (le_trans hTzL (le_trans hLT hTM)) ρ h2
    have hzeroSum : rectZeroSum238 x σ₀ T = 0 := rectZeroSum238_eq_zero_of_re_lt hre_lt
    -- nonvanishing on the vertical line `Re = σ₀`, `|t| ≤ T`
    have hnonvan : ∀ t : ℝ, |t| ≤ T →
        riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro t ht
      set s : ℂ := (σ₀ : ℂ) + (t : ℂ) * Complex.I with hs
      have hre : s.re = σ₀ := by simp [hs]
      have him : s.im = t := by simp [hs]
      have hs1 : s ≠ 1 := by
        intro h
        have h' := congrArg Complex.re h
        simp only [hs, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, Complex.one_re] at h'
        linarith
      rcases le_or_gt |t| (3 / 4) with hsmall | hbig
      · exact riemannZeta_ne_zero_box238 (s := (σ₀ : ℂ) + (t : ℂ) * Complex.I)
          (by simpa using hσhalf) (by simpa using hσlt1.le) (by rwa [him]) hs1
      · rcases le_or_gt |t| 2 with h2 | h2
        · apply hZFR2 s
          · rw [him]; exact le_trans (by norm_num) (le_of_lt hbig)
          · rw [him, hre, hσ]
            have hlog4 : cZ * (Real.log 4) ^ 2 / (3 * c2) ≤ Real.log (T + 2) := by
              have h0 : cZ * (Real.log 4) ^ 2 / (3 * c2) ≤ Real.log L := by
                have h := Real.log_le_log (Real.exp_pos _) hC2
                rwa [Real.log_exp] at h
              have h1 : Real.log L ≤ M * Real.log L := by nlinarith [hL0, hM1']
              linarith
            have h2' : cZ / (3 * (Real.log (T + 2)) ^ 2) ≤ c2 / (Real.log 4) ^ 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have h4 : cZ * (Real.log 4) ^ 2 ≤ 3 * c2 * Real.log (T + 2) := by
                have heq : cZ * (Real.log 4) ^ 2
                    = (cZ * (Real.log 4) ^ 2 / (3 * c2)) * (3 * c2) := by field_simp
                rw [heq]
                calc (cZ * (Real.log 4) ^ 2 / (3 * c2)) * (3 * c2)
                    ≤ Real.log (T + 2) * (3 * c2) :=
                      mul_le_mul_of_nonneg_right hlog4 (by positivity)
                  _ = 3 * c2 * Real.log (T + 2) := by ring
              have h5 : 3 * c2 * Real.log (T + 2) ≤ 3 * c2 * Real.log (T + 2) ^ 2 := by
                have h6 : Real.log (T + 2) ≤ Real.log (T + 2) ^ 2 := by
                  have hp := mul_nonneg hlogTpos.le (sub_nonneg.mpr hlogT1)
                  nlinarith [hp]
                exact mul_le_mul_of_nonneg_left h6 (by positivity)
              linarith [h4, h5]
            have hlogt2 : 0 < Real.log (|t| + 2) :=
              Real.log_pos (by have := abs_nonneg t; linarith)
            have h3 : c2 / (Real.log 4) ^ 2 ≤ c2 / (Real.log (|t| + 2)) ^ 2 := by
              apply div_le_div_of_nonneg_left hc2pos.le (pow_pos hlogt2 2)
              apply pow_le_pow_left₀ (by positivity)
              exact Real.log_le_log (by positivity) (by linarith)
            linarith
        · apply hZFR s
          · rw [him]; exact le_of_lt h2
          · rw [him, hre, hσ]
            have hlogt2 : 0 < Real.log (|t| + 2) :=
              Real.log_pos (by have := abs_nonneg t; linarith)
            have hsq : (Real.log (|t| + 2)) ^ 2 ≤ (Real.log (T + 2)) ^ 2 :=
              pow_le_pow_left₀ hlogt2.le
                (Real.log_le_log (by positivity) (by linarith)) 2
            have hkey : cZ / (3 * (Real.log (T + 2)) ^ 2)
                ≤ cZ / (Real.log (|t| + 2)) ^ 2 := by
              calc cZ / (3 * (Real.log (T + 2)) ^ 2) ≤ cZ / (Real.log (T + 2)) ^ 2 := by
                    apply div_le_div_of_nonneg_left hcZ.le (by positivity)
                    nlinarith [sq_nonneg (Real.log (T + 2))]
                _ ≤ cZ / (Real.log (|t| + 2)) ^ 2 :=
                    div_le_div_of_nonneg_left hcZ.le (pow_pos hlogt2 2) hsq
            exact sub_le_sub_left hkey 1
    -- separation and the vertical `L¹` bound
    have hLT : L ≤ L ^ M := by
      have h := pow_le_pow_right₀ hL1 hM1
      simpa using h
    have hsep : StripSeparation236 cZ σ₀ T :=
      hTsep T (le_trans hTsepL (le_trans hLT hTM))
    have hVint' : (∫ t in (-T)..T, ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ Cv * T * (Real.log (T + 2)) ^ 2 :=
      hVint σ₀ T hσhalf
        (by
          rw [hσ]
          have h : cZ / (3 * (Real.log (T + 2)) ^ 2) ≤ cZ / (2 * (Real.log (T + 2)) ^ 2) := by
            apply div_le_div_of_nonneg_left hcZ.le (by positivity)
            nlinarith [sq_nonneg (Real.log (T + 2))]
          linarith)
        (by
          rw [hσ]
          have h : cZ / (4 * (Real.log (T + 2)) ^ 2) ≤ cZ / (3 * (Real.log (T + 2)) ^ 2) := by
            apply div_le_div_of_nonneg_left hcZ.le (by positivity)
            nlinarith [sq_nonneg (Real.log (T + 2))]
          linarith)
        hσlt1 hT3 hnonvan hsep
    have hVbound : ‖mellinVertical238 x σ₀ T‖
        ≤ 4 * x ^ (σ₀ + 1) * (Cv * T * (Real.log (T + 2)) ^ 2) := by
      calc ‖mellinVertical238 x σ₀ T‖
          ≤ 4 * x ^ (σ₀ + 1)
              * ∫ t in (-T)..T, ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ :=
            norm_mellinVertical238_le239 hx0 hT0 hσhalf (by linarith) (by linarith)
              (fun t ht => by
                rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
                exact hnonvan t (abs_le.mpr ⟨ht.1, ht.2⟩))
        _ ≤ 4 * x ^ (σ₀ + 1) * (Cv * T * (Real.log (T + 2)) ^ 2) := by
            apply mul_le_mul_of_nonneg_left hVint'
            positivity
    have hVb : ‖mellinVertical238 x σ₀ T‖ ≤ x ^ 2 / L ^ A := by
      have hxpow : x ^ (σ₀ + 1)
          = x ^ 2 * Real.exp (-(cZ / (3 * (Real.log (T + 2)) ^ 2)) * L) := by
        have hx2 : x ^ (2 : ℝ) = x ^ 2 := by rw [Real.rpow_two, pow_two]
        rw [show σ₀ + 1 = (σ₀ - 1) + 2 by ring, Real.rpow_add hx0, hx2]
        rw [mul_comm (x ^ (σ₀ - 1)) (x ^ 2)]
        have hinner : x ^ (σ₀ - 1)
            = Real.exp (-(cZ / (3 * (Real.log (T + 2)) ^ 2)) * L) := by
          have h1 : σ₀ - 1 = -(cZ / (3 * (Real.log (T + 2)) ^ 2)) := by
            rw [hσ]; ring
          calc x ^ (σ₀ - 1) = Real.exp (Real.log x * (σ₀ - 1)) := by
                rw [Real.rpow_def_of_pos hx0]
            _ = Real.exp (-(cZ / (3 * (Real.log (T + 2)) ^ 2)) * L) := by
                rw [h1, ← hL]
                exact congrArg Real.exp (mul_comm L _)
        rw [hinner]
      have hexp_le : Real.exp (-(cZ / (3 * (Real.log (T + 2)) ^ 2)) * L)
          ≤ Real.exp (-(b * L / (Real.log L) ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have hkey : cZ / (12 * (M : ℝ) ^ 2 * (Real.log L) ^ 2)
            ≤ cZ / (3 * (Real.log (T + 2)) ^ 2) := by
          apply div_le_div_of_nonneg_left hcZ.le (by positivity)
          nlinarith [hlogTsq]
        rw [hb]
        have h1 : cZ / (12 * (M : ℝ) ^ 2) * L / (Real.log L) ^ 2
            = cZ / (12 * (M : ℝ) ^ 2 * (Real.log L) ^ 2) * L := by
          field_simp
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_right hkey hL0.le
        linarith
      have hTlog : T * (Real.log (T + 2)) ^ 2
          ≤ (L ^ M + 1) * (4 * (M : ℝ) ^ 2 * (Real.log L) ^ 2) :=
        mul_le_mul hTM1 hlogTsq (by positivity) (by positivity)
      have hfin : 16 * Cv * (M : ℝ) ^ 2 * (L ^ M + 1) * (Real.log L) ^ 2
          * Real.exp (-(b * L / (Real.log L) ^ 2)) * L ^ A ≤ 1 := by
        have h1 : L ^ M + 1 ≤ 2 * L ^ M := by linarith [hLM1]
        have h2 : L ^ M * L ^ A = L ^ (M + A) := by rw [← pow_add]
        calc 16 * Cv * (M : ℝ) ^ 2 * (L ^ M + 1) * (Real.log L) ^ 2
              * Real.exp (-(b * L / (Real.log L) ^ 2)) * L ^ A
            ≤ 16 * Cv * (M : ℝ) ^ 2 * (2 * L ^ M) * (Real.log L) ^ 2
              * Real.exp (-(b * L / (Real.log L) ^ 2)) * L ^ A := by
              gcongr
          _ = 32 * Cv * (M : ℝ) ^ 2
              * (L ^ (M + A) * (Real.log L) ^ 2
                * Real.exp (-(b * L / (Real.log L) ^ 2))) := by
              rw [← h2]
              ring
          _ ≤ 32 * Cv * (M : ℝ) ^ 2 * (1 / (64 * (Cv + 1) * (M : ℝ) ^ 2 + 1)) := by
              gcongr
          _ ≤ 1 := by
              have hden : (0 : ℝ) < 64 * (Cv + 1) * (M : ℝ) ^ 2 + 1 := by positivity
              rw [mul_one_div, div_le_one hden]
              nlinarith [hCv0, sq_nonneg (M : ℝ)]
      refine hVbound.trans ?_
      calc 4 * x ^ (σ₀ + 1) * (Cv * T * (Real.log (T + 2)) ^ 2)
          = 4 * (x ^ 2 * Real.exp (-(cZ / (3 * (Real.log (T + 2)) ^ 2)) * L))
              * (Cv * T * (Real.log (T + 2)) ^ 2) := by rw [hxpow]
        _ ≤ 4 * (x ^ 2 * Real.exp (-(b * L / (Real.log L) ^ 2)))
              * (Cv * T * (Real.log (T + 2)) ^ 2) := by
              gcongr
        _ = x ^ 2 * (4 * Cv * Real.exp (-(b * L / (Real.log L) ^ 2)) * T
              * (Real.log (T + 2)) ^ 2) := by ring
        _ ≤ x ^ 2 * (4 * Cv * Real.exp (-(b * L / (Real.log L) ^ 2))
              * ((L ^ M + 1) * (4 * (M : ℝ) ^ 2 * (Real.log L) ^ 2))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hfac : 4 * Cv * Real.exp (-(b * L / (Real.log L) ^ 2)) * T
                    * (Real.log (T + 2)) ^ 2
                  = (4 * Cv * Real.exp (-(b * L / (Real.log L) ^ 2)))
                    * (T * (Real.log (T + 2)) ^ 2) := by ring
              rw [hfac]
              exact mul_le_mul_of_nonneg_left hTlog (by positivity)
        _ = x ^ 2 * (16 * Cv * (M : ℝ) ^ 2 * (L ^ M + 1) * (Real.log L) ^ 2
              * Real.exp (-(b * L / (Real.log L) ^ 2))) := by ring
        _ ≤ x ^ 2 * (1 / L ^ A) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [le_div_iff₀ (pow_pos hL0 A)]
              exact hfin
        _ = x ^ 2 / L ^ A := by rw [mul_one_div]
    -- `x^{c+1} = x²·e` since `c − 1 = 1/log x`
    have hxpowc : x ^ (c + 1) = x ^ 2 * Real.exp 1 := by
      have hx2 : x ^ (2 : ℝ) = x ^ 2 := by rw [Real.rpow_two, pow_two]
      have hc1' : c - 1 = 1 / L := by rw [hc]; ring
      rw [show c + 1 = (c - 1) + 2 by ring, Real.rpow_add hx0, hx2, hc1']
      rw [mul_comm (x ^ (1 / L)) (x ^ 2)]
      congr 1
      rw [Real.rpow_def_of_pos hx0, hL]
      have h1 : L * (1 / L) = 1 := by field_simp
      rw [h1]
    -- the horizontal edges at `±T`
    have hHor : ∀ T' : ℝ, |T'| = T → ‖mellinHorizontal238 x σ₀ c T'‖ ≤ x ^ 2 / L ^ A := by
      intro T' hT'abs
      have hT'2 : 2 ≤ |T'| := by rw [hT'abs]; linarith
      have hlogT' : Real.log (|T'| + 2) = Real.log (T + 2) := by rw [hT'abs]
      have hX : ∀ u ∈ Set.uIcc σ₀ c, riemannZeta ((u : ℂ) + (T' : ℂ) * Complex.I) ≠ 0 := by
        intro u hu
        rw [Set.uIcc_of_le hσ0c.le] at hu
        refine hZFR _ ?_ ?_
        · show 2 ≤ |((u : ℂ) + (T' : ℂ) * Complex.I).im|
          rw [show ((u : ℂ) + (T' : ℂ) * Complex.I).im = T' by simp]
          exact hT'2
        · show 1 - cZ / Real.log (|((u : ℂ) + (T' : ℂ) * Complex.I).im| + 2) ^ 2
              ≤ ((u : ℂ) + (T' : ℂ) * Complex.I).re
          rw [show ((u : ℂ) + (T' : ℂ) * Complex.I).im = T' by simp,
            show ((u : ℂ) + (T' : ℂ) * Complex.I).re = u by simp, hT'abs]
          have h1 : 1 - cZ / Real.log (T + 2) ^ 2 ≤ σ₀ := by
            rw [hσ]
            have h2 : cZ / (3 * Real.log (T + 2) ^ 2) ≤ cZ / Real.log (T + 2) ^ 2 := by
              apply div_le_div_of_nonneg_left hcZ.le (by positivity)
              nlinarith [sq_nonneg (Real.log (T + 2))]
            linarith
          linarith [hu.1]
      have hH := norm_mellinHorizontal238_logDerivBound239 (x := x) (σ₀ := σ₀) (c := c)
        (T := T') (A := (K : ℝ)) (B := BLD) (cl := cLD)
        hx1 hσhalf hσ0c.le hc2 hT'2 hBLD.le hLDK (by
          rw [hlogT', hσ]
          have hlogpos : 0 < Real.log (T + 2) := hlogTpos
          have hC3' : cZ ≤ 3 * cLD * Real.log (T + 2) := by
            have h0 : cZ / (3 * cLD) ≤ Real.log L := by
              have h := Real.log_le_log (Real.exp_pos _) hC3
              rwa [Real.log_exp] at h
            have h1 : Real.log L ≤ Real.log (T + 2) :=
              Real.log_le_log (by linarith) (by linarith)
            have hmul : cZ / (3 * cLD) * (3 * cLD) ≤ Real.log (T + 2) * (3 * cLD) :=
              mul_le_mul_of_nonneg_right (le_trans h0 h1) (by positivity)
            have heq : cZ / (3 * cLD) * (3 * cLD) = cZ := by field_simp
            linarith [hmul, heq]
          have hkey : cZ / (3 * Real.log (T + 2) ^ 2) ≤ cLD / Real.log (T + 2) := by
            rw [div_le_div_iff₀ (by positivity) hlogpos]
            nlinarith [hC3', hlogpos]
          linarith) hX
      rw [hlogT'] at hH
      have hT'2sq : T' ^ 2 = T ^ 2 := by rw [← sq_abs T', hT'abs]
      have h1 : c - σ₀ ≤ 2 := by linarith [hσ0pos, hc2]
      have h2 : x ^ (c + 1) ≤ x ^ 2 * Real.exp 1 := le_of_eq hxpowc
      have h3 : Real.log (T + 2) ^ (K : ℝ) ≤ (2 * (M : ℝ)) ^ K * (Real.log L) ^ K := by
        refine (Real.rpow_le_rpow hlogTpos.le hlogTle (Nat.cast_nonneg K)).trans ?_
        have heq : (2 * (M : ℝ) * Real.log L) ^ (K : ℝ)
            = (2 * (M : ℝ)) ^ K * (Real.log L) ^ K := by
          rw [Real.mul_rpow (x := 2 * (M : ℝ)) (y := Real.log L) (by positivity) hlogL0.le,
            Real.rpow_natCast, Real.rpow_natCast]
        exact heq.le
      have h4 : 4 / (1 + T' ^ 2) ≤ 4 / L ^ (2 * M) := by
        rw [hT'2sq]
        have heq : (L ^ M) ^ 2 = L ^ (2 * M) := by rw [← pow_mul]; ring_nf
        have hTM2 : L ^ (2 * M) ≤ T ^ 2 := by rw [← heq]; exact pow_le_pow_left₀ (by positivity) hTM 2
        calc 4 / (1 + T ^ 2) ≤ 4 / T ^ 2 := by
              apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
              nlinarith [sq_nonneg T]
          _ ≤ 4 / L ^ (2 * M) := by
              apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
              exact hTM2
      have h5 : (c - σ₀) * x ^ (c + 1) * BLD * Real.log (T + 2) ^ (K : ℝ)
            * (4 / (1 + T' ^ 2))
          ≤ 2 * (x ^ 2 * Real.exp 1) * BLD
              * ((2 * (M : ℝ)) ^ K * (Real.log L) ^ K) * (4 / L ^ (2 * M)) := by
        gcongr
      have h6 : 2 * (x ^ 2 * Real.exp 1) * BLD
            * ((2 * (M : ℝ)) ^ K * (Real.log L) ^ K) * (4 / L ^ (2 * M))
          = x ^ 2 * (8 * Real.exp 1 * BLD * (2 * (M : ℝ)) ^ K * (Real.log L) ^ K
              / L ^ (2 * M)) := by
        field_simp
        ring
      have h7 : 8 * Real.exp 1 * BLD * (2 * (M : ℝ)) ^ K * (Real.log L) ^ K / L ^ (2 * M)
          ≤ 1 / L ^ A := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have h8 : 8 * Real.exp 1 * BLD * (2 * (M : ℝ)) ^ K ≤ L := by linarith [hCons]
        have h9 : (Real.log L) ^ K ≤ L ^ K :=
          pow_le_pow_left₀ hlogL0.le (Real.log_le_self hL0.le) K
        have h10 : 8 * Real.exp 1 * BLD * (2 * (M : ℝ)) ^ K * (Real.log L) ^ K * L ^ A
            ≤ L * L ^ K * L ^ A := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul h8 h9 (by positivity) (by linarith)
        have h11 : L * L ^ K * L ^ A = L ^ (1 + K + A) := by
          rw [← pow_succ', ← pow_add]
          congr 1
          omega
        have h12 : L ^ (1 + K + A) ≤ L ^ (2 * M) :=
          pow_le_pow_right₀ hL1 (by omega)
        linarith [h10, h11, h12]
      refine hH.trans ?_
      calc (c - σ₀) * x ^ (c + 1) * BLD * Real.log (T + 2) ^ (K : ℝ)
            * (4 / (1 + T' ^ 2))
          ≤ 2 * (x ^ 2 * Real.exp 1) * BLD
              * ((2 * (M : ℝ)) ^ K * (Real.log L) ^ K) * (4 / L ^ (2 * M)) := h5
        _ = x ^ 2 * (8 * Real.exp 1 * BLD * (2 * (M : ℝ)) ^ K * (Real.log L) ^ K
              / L ^ (2 * M)) := by rw [h6]
        _ ≤ x ^ 2 * (1 / L ^ A) := by
            apply mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = x ^ 2 / L ^ A := by rw [mul_one_div]
    have hHorT : ‖mellinHorizontal238 x σ₀ c T‖ ≤ x ^ 2 / L ^ A :=
      hHor T (abs_of_nonneg hT0)
    have hHorNegT : ‖mellinHorizontal238 x σ₀ c (-T)‖ ≤ x ^ 2 / L ^ A :=
      hHor (-T) (by rw [abs_neg]; exact abs_of_nonneg hT0)
    -- the log-derivative bound on `|t| ≥ T`, from `LogDerivBound177`
    have hLDc : ∀ t : ℝ, T ≤ |t| →
        ‖logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ BLD * Real.log (|t| + 2) ^ (K : ℝ) := by
      intro t ht
      have hre : ((c : ℂ) + (t : ℂ) * Complex.I).re = c := by simp
      have him : ((c : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      have hlogpos : 0 < Real.log (|t| + 2) := Real.log_pos (by linarith [abs_nonneg t])
      have h2 : 2 ≤ |((c : ℂ) + (t : ℂ) * Complex.I).im| := by
        rw [him]; linarith [abs_nonneg t]
      have hs1 : ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
        intro h
        have him' := congrArg Complex.im h
        rw [him, Complex.one_im] at him'
        rw [him', abs_zero] at ht
        linarith
      have hlo : 1 - cLD / Real.log (|((c : ℂ) + (t : ℂ) * Complex.I).im| + 2)
          ≤ ((c : ℂ) + (t : ℂ) * Complex.I).re := by
        rw [him, hre]
        have h0 : 0 ≤ cLD / Real.log (|t| + 2) := by positivity
        linarith [hc1.le]
      have hhi : ((c : ℂ) + (t : ℂ) * Complex.I).re ≤ 2 := by rw [hre]; exact hc2
      have hz : riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
        riemannZeta_ne_zero_of_one_lt_re (by rw [hre]; exact hc1)
      have h := hLDK ((c : ℂ) + (t : ℂ) * Complex.I) h2 hs1 hlo hhi hz
      simpa only [logDeriv_apply, him] using h
    have hintInt : MeasureTheory.IntegrableOn
        (fun t : ℝ => Real.log (t + 2) ^ (K : ℝ) / (1 + t ^ 2)) (Set.Ioi T) :=
      integrableOn_log_rpow_div_one_add_sq239 (Nat.cast_nonneg K) (by linarith)
    have hvalInt : ∫ t in Set.Ioi T, Real.log (t + 2) ^ (K : ℝ) / (1 + t ^ 2)
        ≤ CtailK * T ^ (-(1/2) : ℝ) :=
      htailK T (le_trans hTtailL (le_trans hLT hTM))
    have hTtailT := norm_setIntegral_Ioi_mellin238_le239 (x := x) (c := c) (T := T)
      (B := BLD) (C := CtailK * T ^ (-(1/2) : ℝ)) (K := (K : ℝ))
      hx0 hc1 hc2 hT0 hBLD.le hLDc hintInt hvalInt
    have hTtailN := norm_setIntegral_Iic_neg_mellin238_le239 (x := x) (c := c) (T := T)
      (B := BLD) (C := CtailK * T ^ (-(1/2) : ℝ)) (K := (K : ℝ))
      hx0 hc1 hc2 hT0 hBLD.le hLDc hintInt hvalInt
    -- numerical decay of the tail constant
    have hTinv : T ^ (-(1/2) : ℝ) ≤ 1 / L ^ (A + 5 + 2 * K) := by
      have hTpos : 0 < T := by linarith
      have hsq : (L ^ (A + 5 + 2 * K)) ^ 2 ≤ T := by
        have heq : (L ^ (A + 5 + 2 * K)) ^ 2 = L ^ M := by
          rw [← pow_mul]
          congr 1
          rw [hM]
          ring
        rw [heq]
        exact hTM
      have hsqrt : L ^ (A + 5 + 2 * K) ≤ Real.sqrt T :=
        (Real.le_sqrt (by positivity) hTpos.le).mpr hsq
      rw [Real.sqrt_eq_rpow] at hsqrt
      rw [Real.rpow_neg hTpos.le, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) hsqrt
    have hconst : Real.exp 1 * BLD * 4 * CtailK ≤ L ^ (5 + 2 * K) := by
      calc Real.exp 1 * BLD * 4 * CtailK ≤ L := hTailKL
        _ = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ (5 + 2 * K) := pow_le_pow_right₀ hL1 (by omega)
    have hnum : ∀ w : ℂ, ‖w‖ ≤ x ^ (c + 1) * BLD * 4 * (CtailK * T ^ (-(1/2) : ℝ)) →
        ‖w‖ ≤ x ^ 2 / L ^ A := by
      intro w hw
      refine hw.trans ?_
      calc x ^ (c + 1) * BLD * 4 * (CtailK * T ^ (-(1/2) : ℝ))
          = x ^ 2 * (Real.exp 1 * BLD * 4 * CtailK) * T ^ (-(1/2) : ℝ) := by
            rw [hxpowc]; ring
        _ ≤ x ^ 2 * L ^ (5 + 2 * K) * (1 / L ^ (A + 5 + 2 * K)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hconst (by positivity)) hTinv
              (Real.rpow_nonneg (by linarith) _) (by positivity)
        _ = x ^ 2 / L ^ A := by
            rw [mul_one_div, show A + 5 + 2 * K = A + (5 + 2 * K) from by ring]
            have hc' : ∀ a b : ℕ, x ^ 2 * L ^ b / L ^ (a + b) = x ^ 2 / L ^ a := by
              intro a b
              rw [pow_add, mul_div_mul_right _ _ (pow_ne_zero _ hL0.ne')]
            exact hc' A (5 + 2 * K)
    have hTailTb : ‖∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ x ^ 2 / L ^ A :=
      hnum _ hTtailT
    have hTailNb : ‖∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ x ^ 2 / L ^ A :=
      hnum _ hTtailN
    -- split the full-line Mellin integral
    obtain ⟨hIntc, hvalc⟩ := mellinIdentity238_at hc1 hc2 x hx1'
    have hleft : MeasureTheory.IntegrableOn
        (fun t : ℝ => mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)) (Set.Iic (-T)) :=
      hIntc.integrableOn
    have hright : MeasureTheory.IntegrableOn
        (fun t : ℝ => mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)) (Set.Ioi (-T)) :=
      hIntc.integrableOn
    have hII := intervalIntegral.integral_Iic_add_Ioi hleft hright
    have hIoc : MeasureTheory.IntegrableOn
        (fun t : ℝ => mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)) (Set.Ioc (-T) T) :=
      hIntc.integrableOn
    have hIoiT : MeasureTheory.IntegrableOn
        (fun t : ℝ => mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)) (Set.Ioi T) :=
      hIntc.integrableOn
    have hsplitIoi : (∫ t in Set.Ioi (-T),
          mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
        = (∫ t in Set.Ioc (-T) T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
          + ∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (by linarith : -T ≤ T)]
      have hdisj : Disjoint (Set.Ioc (-T) T) (Set.Ioi T) :=
        Set.disjoint_left.mpr (fun a ha hb => (not_lt.mpr (Set.mem_Ioc.mp ha).2) hb)
      rw [setIntegral_union hdisj measurableSet_Ioi hIoc hIoiT]
    have hIocEq : (∫ t in Set.Ioc (-T) T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
        = mellinVertical238 x c T := by
      rw [mellinVertical238, intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    have hsplit : (∫ t : ℝ, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
        = mellinVertical238 x c T
          + (∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
          + (∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [← hII, hsplitIoi, hIocEq]
      ring
    -- the zero-free rectangle
    have hboundary : ∀ ρ ∈ (finite_zeroSet182 T).toFinset,
        (ρ : ℂ).re ≠ σ₀ ∧ (ρ : ℂ).re ≠ c ∧ (ρ : ℂ).im ≠ T ∧ (ρ : ℂ).im ≠ -T := by
      intro ρ hρ
      have hρmem : ρ ∈ zeroSet182 T := ((finite_zeroSet182 T).mem_toFinset).mp hρ
      obtain ⟨hρ0, hρ1, hρim, hρζ⟩ := hρmem
      have hlt : ρ.re < σ₀ := hre_lt ⟨ρ, hρ0, hρ1, hρζ⟩ hρim
      have hρmem' : ρ ∈ zeroSet182 (L ^ M + 1) :=
        zeroSet182_mono (by linarith) ⟨hρ0, hρ1, hρim, hρζ⟩
      have hgood := hθgood ρ (((finite_zeroSet182 (L ^ M + 1)).mem_toFinset).mpr hρmem')
      exact ⟨ne_of_lt hlt, ne_of_lt (lt_trans hlt hσ0c),
        by simpa [hT] using hgood.1, by simpa [hT] using hgood.2⟩
    have hrect := hR x c T σ₀ hx1' hc1 hT2 hσ0pos hσlt1 hσ0c hboundary
    rw [hzeroSum, sub_zero] at hrect
    -- solve the rectangle identity for the vertical piece at `c`
    have hVc : mellinVertical238 x c T
        = (Real.pi : ℂ) * (x : ℂ) ^ 2 + mellinVertical238 x σ₀ T
          - Complex.I * mellinHorizontal238 x σ₀ c T
          + Complex.I * mellinHorizontal238 x σ₀ c (-T) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h := congrArg (fun z : ℂ => ((2 * Real.pi : ℝ) : ℂ) * z) hrect
      push_cast at h
      field_simp at h
      linear_combination h
    -- assemble `ψ₁(x) − x²/2`
    have hpsi : (psiOne238 x : ℂ) - (x : ℂ) ^ 2 / 2
        = (1 / (2 * Real.pi)) * (mellinVertical238 x σ₀ T
            - Complex.I * mellinHorizontal238 x σ₀ c T
            + Complex.I * mellinHorizontal238 x σ₀ c (-T)
            + (∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
            + (∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rw [hvalc, hsplit, hVc]
      push_cast
      field_simp
      ring
    have hnormZ : ‖mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T
        + Complex.I * mellinHorizontal238 x σ₀ c (-T)
        + (∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
        + (∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ 5 * x ^ 2 / L ^ A := by
      have htri : ‖mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T
            + Complex.I * mellinHorizontal238 x σ₀ c (-T)
            + (∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
            + (∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))‖
          ≤ ‖mellinVertical238 x σ₀ T‖ + ‖Complex.I * mellinHorizontal238 x σ₀ c T‖
            + ‖Complex.I * mellinHorizontal238 x σ₀ c (-T)‖
            + ‖∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖
            + ‖∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
        have ha := norm_add_le (mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T
              + Complex.I * mellinHorizontal238 x σ₀ c (-T)
              + (∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)))
            (∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
        have hb := norm_add_le (mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T
              + Complex.I * mellinHorizontal238 x σ₀ c (-T))
            (∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
        have hc' := norm_add_le (mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T)
            (Complex.I * mellinHorizontal238 x σ₀ c (-T))
        have hd := norm_sub_le (mellinVertical238 x σ₀ T)
            (Complex.I * mellinHorizontal238 x σ₀ c T)
        have he := norm_sub_le (mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T)
            (-(Complex.I * mellinHorizontal238 x σ₀ c (-T)))
        have hf : ‖mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T‖
            ≤ ‖mellinVertical238 x σ₀ T‖ + ‖mellinHorizontal238 x σ₀ c T‖ := by
          calc ‖mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T‖
              ≤ ‖mellinVertical238 x σ₀ T‖ + ‖Complex.I * mellinHorizontal238 x σ₀ c T‖ := by
                simpa using hd
            _ = ‖mellinVertical238 x σ₀ T‖ + ‖mellinHorizontal238 x σ₀ c T‖ := by
                simp
        have hg : ‖mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T
              + Complex.I * mellinHorizontal238 x σ₀ c (-T)‖
            ≤ ‖mellinVertical238 x σ₀ T‖ + ‖mellinHorizontal238 x σ₀ c T‖
              + ‖mellinHorizontal238 x σ₀ c (-T)‖ := by
          calc _ ≤ ‖mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T‖
                + ‖Complex.I * mellinHorizontal238 x σ₀ c (-T)‖ := hc'
            _ = ‖mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T‖
                + ‖mellinHorizontal238 x σ₀ c (-T)‖ := by
                rw [norm_mul, Complex.norm_I, one_mul]
            _ ≤ _ := by linarith [hf]
        have hh : ‖mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T
              + Complex.I * mellinHorizontal238 x σ₀ c (-T)
              + (∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))‖
            ≤ ‖mellinVertical238 x σ₀ T‖ + ‖mellinHorizontal238 x σ₀ c T‖
              + ‖mellinHorizontal238 x σ₀ c (-T)‖
              + ‖∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
          calc _ ≤ _ + ‖∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖ := hb
            _ ≤ _ := by linarith [hg]
        calc _ ≤ _ + ‖∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖ := ha
          _ ≤ _ := by
              simp only [norm_mul, Complex.norm_I, one_mul]
              linarith [hh]
      calc _ ≤ ‖mellinVertical238 x σ₀ T‖ + ‖Complex.I * mellinHorizontal238 x σ₀ c T‖
            + ‖Complex.I * mellinHorizontal238 x σ₀ c (-T)‖
            + ‖∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖
            + ‖∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖ := htri
        _ = ‖mellinVertical238 x σ₀ T‖ + ‖mellinHorizontal238 x σ₀ c T‖
            + ‖mellinHorizontal238 x σ₀ c (-T)‖
            + ‖∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖
            + ‖∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
            simp only [norm_mul, Complex.norm_I, one_mul]
        _ ≤ x ^ 2 / L ^ A + x ^ 2 / L ^ A + x ^ 2 / L ^ A + x ^ 2 / L ^ A + x ^ 2 / L ^ A := by
            gcongr
        _ = 5 * x ^ 2 / L ^ A := by ring
    have hfin : |psiOne238 x - x ^ 2 / 2| ≤ 5 * x ^ 2 / L ^ A := by
      have h1 : ‖(psiOne238 x : ℂ) - (x : ℂ) ^ 2 / 2‖ ≤ 5 * x ^ 2 / L ^ A := by
        rw [hpsi]
        calc ‖(1 / (2 * ↑Real.pi) : ℂ)
              * (mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T
                + Complex.I * mellinHorizontal238 x σ₀ c (-T)
                + (∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
                + (∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)))‖
            = (1 / (2 * Real.pi)) * ‖mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T
                + Complex.I * mellinHorizontal238 x σ₀ c (-T)
                + (∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
                + (∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))‖ := by
              rw [norm_mul]
              congr 1
              rw [show (1 : ℂ) / (2 * ↑Real.pi) = ↑(1 / (2 * Real.pi)) by push_cast; ring]
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          _ ≤ 1 * (5 * x ^ 2 / L ^ A) := by
              gcongr
              rw [div_le_one (by positivity)]
              linarith [Real.pi_gt_three]
          _ = 5 * x ^ 2 / L ^ A := one_mul _
      calc |psiOne238 x - x ^ 2 / 2|
          = ‖((psiOne238 x - x ^ 2 / 2 : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs]
        _ = ‖(psiOne238 x : ℂ) - (x : ℂ) ^ 2 / 2‖ := by
            congr 1
            push_cast
            ring
        _ ≤ 5 * x ^ 2 / L ^ A := h1
    exact hfin

  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hmain
  exact ⟨5, by norm_num, x₀, hx₀⟩

/-- **Rectangle form of the `ψ`-rate.** The `ψ₁` rectangle shift `RectangleShift238`
implies the `ψ`-rate `psiRate173`, applied at the loss exponent `A = 4`. -/
theorem psiRate173_of_rectangle239 (hR : RectangleShift238) : psiRate173 :=
  psiRate173_of_psiOneRate238 (le_refl 4) (psiOneRate238_of_rectangle239 hR 4)

end

end ProofGen.Erdos479
