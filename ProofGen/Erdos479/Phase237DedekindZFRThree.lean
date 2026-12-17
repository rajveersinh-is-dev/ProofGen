module

public import ProofGen.Erdos479.Phase232StitchZetaOmega
public import ProofGen.Erdos479.Phase219LogPrincipal
public import ProofGen.Erdos479.Phase235HadamardRest
public import ProofGen.Erdos479.Phase237ZKRect

/-!
# Erdős Problem 479: Phase 237 (Dedekind ZFR at `ℚ(ω)`) — sharp width, `log²` form,
# and the zero-free vertical segment of the Perron band

## What this phase does

At `K = ℚ(ω) = CyclotomicField 3 ℚ` the continued Dedekind zeta stitched in
Phase 230/232 is `H(s) = zetaExtension K κ s = ζ₁(s)·L(s, χ₃)` on `Re s > 1/2`
(`zetaExtension_three_eq230`, `zetaExtension_three_factor232`). Both factors have
unconditional `1/log` zero-free regions (`exists_sharpWidth173_unconditional219`
for `ζ`, `exists_Lchi3_zfr_log_width235` for `L(χ₃)`), and `ZKRect230` at
`ℚ(ω)` is now unconditional (`exists_zKRect230_three237_uncond_zkr237`,
`Phase237ZKRect.lean`, via the compact strip).

The target statement of the phase brief is
`zetaExtension ℚ(ω) κ s ≠ 0` for `|Im s| ≥ 2`,
`1 − c/log(|Im s|+2) ≤ Re s ≤ 2`, `s ≠ 1`. The counting constant `κ` is not a
free variable of a closed theorem (`zetaExtension κ` depends on it), so it is
quantified existentially, exactly as in the Phase 230/232 stitch
`∃ c > 0, ∃ κ > 0, …`.

## Delivered (Tier A, all unconditional)

* §1 elementary log comparisons on `|Im s| ≥ 2` (`log(|Im|+2) ≥ 1`, hence
  `log ≤ log²`);
* §2 `exists_dedekindSharpWidth_three237`, the requested sharp-width region
  with the Perron cap `Re s ≤ 2`, and `exists_dedekindSharpWidth_three_half237`,
  the same region in the whole stitch half-plane `Re s > 1/2` (right edge
  arbitrary);
* §3 the `c/log²` forms used by the Perron machinery:
  `exists_dedekindLogSqWidth_three237` for `H` and `exists_combined_log_sq_zfr237`
  for the pair `(ζ, L(χ₃))` at a common constant;
* §4 the zero-free vertical segment of the Perron band,
  `exists_zetaExtension_three_segment_ne_zero237` (parameterised constant) and
  `exists_zetaExtension_three_band_ne_zero237` (the `c/(2 log²)` band of
  `Phase237DedekindPsiRate.lean`'s vertical `L¹` bound).

## What remains (named `Prop`, not an axiom)

`VerticalLogDerivBound237 κ` (§5) is the remaining vertical `L¹` input for the
edge integral `KEdgeBound237` of `Phase237DedekindPsiRate.lean`: the size bound
for `‖H'/H‖` on the Perron segment (`O(T log²(T+2))`). Its *zero-free segment*
ingredient is proved here (§4); the size bound itself (the ζ and `L(χ₃)`
vertical `L¹` estimates plus separation) is not available in this file's import
cone, so it is documented as a `Prop`.

Erdős 479 remains open. No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

set_option linter.style.openClassical false

namespace ProofGen.Erdos479

open Classical Filter
open scoped NumberField Topology

noncomputable section

/-! ## 1. Elementary log comparisons on `|Im s| ≥ 2` -/

/-- For `|Im s| ≥ 2`, `log(|Im s| + 2) ≥ 1` (as `exp 1 < 2.8 ≤ |Im s| + 2`). -/
theorem one_le_log_abs_im_add_two237 {s : ℂ} (h : 2 ≤ |s.im|) :
    (1 : ℝ) ≤ Real.log (|s.im| + 2) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have hexp : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
  have h2 : (2 : ℝ) ≤ |s.im| := h
  linarith

/-- For `|Im s| ≥ 2`, `log(|Im s| + 2) > 0`. -/
theorem log_abs_im_add_two_pos237 {s : ℂ} (_h : 2 ≤ |s.im|) :
    (0 : ℝ) < Real.log (|s.im| + 2) :=
  Real.log_pos (by linarith [abs_nonneg s.im])

/-- For `|Im s| ≥ 2`, `log(|Im s| + 2) ≤ log(|Im s| + 2)²`. -/
theorem log_le_log_sq237 {s : ℂ} (h : 2 ≤ |s.im|) :
    Real.log (|s.im| + 2) ≤ (Real.log (|s.im| + 2)) ^ 2 := by
  have h1 := one_le_log_abs_im_add_two237 h
  nlinarith

/-! ## 2. The sharp-width zero-free region for the continued `ζ_{ℚ(ω)}`

Both theorems below instantiate the unconditional `ZKRect230` at `ℚ(ω)`
(`exists_zKRect230_three237_uncond_zkr237`) with `T = |Im s|` and
`σ₀ = 1 − c/log(|Im s|+2)`. The constant is capped by `log 4 / 4` so that
`σ₀ ≥ 3/4 > 1/2` always (the abscissa of the continuation). -/

/-- **Sharp width for `ζ_{ℚ(ω)}` in the whole stitch half-plane (Phase 237).**
There are `κ > 0` and `c > 0` with `zetaExtension ℚ(ω) κ s ≠ 0` for
`|Im s| ≥ 2`, `1 − c/log(|Im s|+2) ≤ Re s`, `Re s > 1/2`, `s ≠ 1`. The right
edge is arbitrary (`ZKRect230` holds for every right edge `c`), so this covers
the full domain `Re > 1/2` of the Phase 230 stitch. -/
theorem exists_dedekindSharpWidth_three_half237 :
    ∃ κ : ℝ, 0 < κ ∧ ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / Real.log (|s.im| + 2) ≤ s.re → (1 : ℝ) / 2 < s.re → s ≠ 1 →
      zetaExtension (CyclotomicField 3 ℚ) κ s ≠ 0 := by
  obtain ⟨κ, hκ, cR, hcR, hZR⟩ := exists_zKRect230_three237_uncond_zkr237
  have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  set c : ℝ := min cR (Real.log 4 / 4) with hcdef
  have hc : 0 < c := lt_min hcR (by linarith)
  have hcRle : c ≤ cR := min_le_left _ _
  have hc4 : c ≤ Real.log 4 / 4 := min_le_right _ _
  refine ⟨κ, hκ, c, hc, ?_⟩
  intro s him hre hhalf _hs1
  have hT : (2 : ℝ) ≤ |s.im| := him
  have hlogpos : (0 : ℝ) < Real.log (|s.im| + 2) := log_abs_im_add_two_pos237 him
  have hlog4le : Real.log 4 ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hσhalf : (1 : ℝ) / 2 < 1 - c / Real.log (|s.im| + 2) := by
    have hcdiv : c / Real.log (|s.im| + 2) ≤ 1 / 4 := by
      have h1 : c / Real.log (|s.im| + 2) ≤ (Real.log 4 / 4) / Real.log (|s.im| + 2) :=
        div_le_div_of_nonneg_right hc4 hlogpos.le
      have h2 : (Real.log 4 / 4) / Real.log (|s.im| + 2)
          ≤ (Real.log 4 / 4) / Real.log 4 :=
        div_le_div_of_nonneg_left (by positivity) hlog4 hlog4le
      have h3 : (Real.log 4 / 4) / Real.log 4 = 1 / 4 := by
        field_simp
      linarith
    linarith
  have hrect : ZKRect230 (CyclotomicField 3 ℚ) κ
      (1 - c / Real.log (|s.im| + 2)) s.re |s.im| :=
    hZR hT hσhalf (by
      have h : c / Real.log (|s.im| + 2) ≤ cR / Real.log (|s.im| + 2) :=
        div_le_div_of_nonneg_right hcRle hlogpos.le
      linarith)
  exact hrect s hre le_rfl (le_refl _)

/-- **Sharp-width zero-free region for the continued `ζ_{ℚ(ω)}` (Phase 237,
the phase target).** There are `κ > 0` and `c > 0` such that
`zetaExtension ℚ(ω) κ s ≠ 0` for `|Im s| ≥ 2`,
`1 − c/log(|Im s|+2) ≤ Re s ≤ 2` and `s ≠ 1`. This is
`exists_dedekindSharpWidth_three_half237` restricted to the Perron rectangle
`Re s ≤ 2` (the `Re > 1/2` half-plane hypothesis is discharged since the lower
edge is `≥ 3/4`). -/
theorem exists_dedekindSharpWidth_three237 :
    ∃ κ : ℝ, 0 < κ ∧ ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / Real.log (|s.im| + 2) ≤ s.re → s.re ≤ 2 → s ≠ 1 →
      zetaExtension (CyclotomicField 3 ℚ) κ s ≠ 0 := by
  obtain ⟨κ, hκ, c, hc, h⟩ := exists_dedekindSharpWidth_three_half237
  have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨κ, hκ, min c (Real.log 4 / 4), lt_min hc (by linarith), ?_⟩
  intro s him hre hre2 hs1
  have hlogpos : (0 : ℝ) < Real.log (|s.im| + 2) := log_abs_im_add_two_pos237 him
  have hlog4le : Real.log 4 ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  refine h s him ?_ ?_ hs1
  · have hcdiv : min c (Real.log 4 / 4) / Real.log (|s.im| + 2) ≤ c / Real.log (|s.im| + 2) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hlogpos.le
    linarith
  · have hcdiv : min c (Real.log 4 / 4) / Real.log (|s.im| + 2) ≤ 1 / 4 := by
      have h2 : min c (Real.log 4 / 4) / Real.log (|s.im| + 2)
          ≤ (Real.log 4 / 4) / Real.log 4 := by
        refine le_trans (div_le_div_of_nonneg_right (min_le_right _ _) hlogpos.le) ?_
        exact div_le_div_of_nonneg_left (by positivity) hlog4 hlog4le
      have h3 : (Real.log 4 / 4) / Real.log 4 = 1 / 4 := by
        field_simp
      linarith
    linarith

/-! ## 3. The `c/log²` forms used by the Perron machinery -/

/-- **`c/log²` width for the continued `ζ_{ℚ(ω)}` (Phase 237).** There are
`κ > 0` and `c > 0` with `zetaExtension ℚ(ω) κ s ≠ 0` for `|Im s| ≥ 2`,
`1 − c/log²(|Im s|+2) ≤ Re s`. Since `log ≤ log²` on the region, this is the
`1/log` form of Phase 235 (`exists_zetaOmega_ne_zero_log_width235`) rewritten
in the width consumed by the Perron band of `Phase237DedekindPsiRate.lean`. -/
theorem exists_dedekindLogSqWidth_three237 :
    ∃ κ : ℝ, 0 < κ ∧ ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re →
      zetaExtension (CyclotomicField 3 ℚ) κ s ≠ 0 := by
  obtain ⟨c, hc, κ, hκ, h⟩ := exists_zetaOmega_ne_zero_log_width235
  refine ⟨κ, hκ, c, hc, fun s him hre => h s him ?_⟩
  have hpos := log_abs_im_add_two_pos237 him
  have hle := log_le_log_sq237 him
  have hdiv : c / (Real.log (|s.im| + 2)) ^ 2 ≤ c / Real.log (|s.im| + 2) :=
    div_le_div_of_nonneg_left hc.le hpos hle
  linarith

/-- **`c/log²` width for both factors at a common constant (Phase 237).** There
is `c > 0` with `ζ s ≠ 0` and `L(s,χ₃) ≠ 0` for `|Im s| ≥ 2`,
`1 − c/log²(|Im s|+2) ≤ Re s`. This is the first conjunct of Phase 237's
`exists_verticalLogDerivBound_combined237`, from the Phase 197 `log²` width for
`ζ` (`riemannZeta_ne_zero_log_sq232`) and the Phase 235 `1/log` width for
`L(χ₃)` (`exists_Lchi3_zfr_log_width235`). -/
theorem exists_combined_log_sq_zfr237 :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re →
      riemannZeta s ≠ 0 ∧ DirichletCharacter.LFunction chi3Dir226 s ≠ 0 := by
  obtain ⟨cζ, hcζ, hζ⟩ := riemannZeta_ne_zero_log_sq232
  obtain ⟨cχ, hcχ, hχ⟩ := exists_Lchi3_zfr_log_width235
  refine ⟨min cζ cχ, lt_min hcζ hcχ, fun s him hre => ⟨?_, ?_⟩⟩
  · apply hζ s him
    have hsq : (0 : ℝ) ≤ (Real.log (|s.im| + 2)) ^ 2 := by positivity
    have h1 : min cζ cχ / (Real.log (|s.im| + 2)) ^ 2
        ≤ cζ / (Real.log (|s.im| + 2)) ^ 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) hsq
    linarith
  · apply hχ s him
    have hpos := log_abs_im_add_two_pos237 him
    have hle := log_le_log_sq237 him
    have h1 : min cζ cχ / (Real.log (|s.im| + 2)) ^ 2
        ≤ cχ / (Real.log (|s.im| + 2)) ^ 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    have h2 : cχ / (Real.log (|s.im| + 2)) ^ 2 ≤ cχ / Real.log (|s.im| + 2) :=
      div_le_div_of_nonneg_left hcχ.le hpos hle
    linarith

/-! ## 4. The zero-free vertical segment of the Perron band

`Phase237DedekindPsiRate.lean` bounds `∫ ‖H'/H(σ₀+it)‖ dt` on the band
`1 − c/(2 log²(T+2)) ≤ σ₀ ≤ 1 − c/(4 log²(T+2))` under the hypothesis that `H`
does not vanish on the segment. That hypothesis is now discharged from the
unconditional `ZKRect230` at `ℚ(ω)`: the lower band edge is `≥ 1 − (c/2)/log`,
which lies in the rectangle. -/

/-- **Zero-free vertical segment from `ZKRect230` (Phase 237, parameterised
constant).** There are `κ > 0` and `cR > 0` such that for every `c` with
`0 < c ≤ cR`, every `T ≥ 2` and every `σ₀ ≥ 1 − c/log(T+2)` with `σ₀ > 1/2`,
the continuation does not vanish on `σ₀ + it`, `|t| ≤ T`. -/
theorem exists_zetaExtension_three_segment_ne_zero237 :
    ∃ κ : ℝ, 0 < κ ∧ ∃ cR : ℝ, 0 < cR ∧
      ∀ (c : ℝ), 0 < c → c ≤ cR → ∀ (T : ℝ), 2 ≤ T →
      ∀ σ₀ : ℝ, 1 - c / Real.log (T + 2) ≤ σ₀ → (1 : ℝ) / 2 < σ₀ →
      ∀ t : ℝ, |t| ≤ T →
      zetaExtension (CyclotomicField 3 ℚ) κ ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  obtain ⟨κ, hκ, cR, hcR, hZR⟩ := exists_zKRect230_three237_uncond_zkr237
  have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨κ, hκ, min cR (Real.log 4 / 4), lt_min hcR (by linarith), ?_⟩
  intro c hc hcR' T hT σ₀ hσ hσhalf t ht
  have hTlogpos : (0 : ℝ) < Real.log (T + 2) := Real.log_pos (by linarith)
  have hrect : ZKRect230 (CyclotomicField 3 ℚ) κ σ₀ σ₀ T :=
    hZR hT hσhalf (by
      have h : c / Real.log (T + 2) ≤ cR / Real.log (T + 2) :=
        div_le_div_of_nonneg_right (le_trans hcR' (min_le_left _ _)) hTlogpos.le
      linarith)
  have him : |(((σ₀ : ℂ) + (t : ℂ) * Complex.I)).im| ≤ T := by
    simpa using ht
  exact hrect ((σ₀ : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp) him

/-- **Zero-free vertical segment on the Perron band (Phase 237).** There are
`κ > 0` and `c > 0` such that for `T ≥ 3` and every `σ₀` with
`1 − c/(2 log²(T+2)) ≤ σ₀ < 1`, the continuation does not vanish on
`σ₀ + it`, `|t| ≤ T`. The `σ₀ < 1` bound is the separation from the pole at `1`
required by the vertical `L¹` bound. -/
theorem exists_zetaExtension_three_band_ne_zero237 :
    ∃ κ : ℝ, 0 < κ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (T σ₀ : ℝ), 3 ≤ T →
      1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ → σ₀ < 1 →
      ∀ t : ℝ, |t| ≤ T →
      zetaExtension (CyclotomicField 3 ℚ) κ ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  obtain ⟨κ, hκ, cR, hcR, hseg⟩ := exists_zetaExtension_three_segment_ne_zero237
  have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  set cb : ℝ := min cR (Real.log 4 / 4) with hcb
  have hcb0 : 0 < cb := lt_min hcR (by linarith)
  have hcble : cb ≤ cR := min_le_left _ _
  have hcb1 : cb < 1 := by
    have h1 : cb ≤ Real.log 4 / 4 := min_le_right _ _
    have h2 : Real.log 4 < 4 := by
      have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num) (by norm_num)
      linarith
    linarith
  refine ⟨κ, hκ, cb, hcb0, ?_⟩
  intro T σ₀ hT hσ hσ1 t ht
  have hlog1 : (1 : ℝ) ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hexp : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    have h3 : (3 : ℝ) ≤ T := hT
    linarith
  have hlogpos : (0 : ℝ) < Real.log (T + 2) := by linarith
  have hsq : Real.log (T + 2) ≤ (Real.log (T + 2)) ^ 2 := by nlinarith
  refine hseg (cb / 2) (by linarith) (by linarith) T (by linarith) σ₀ ?_ ?_ t ht
  · have hdiv : cb / 2 / (Real.log (T + 2)) ^ 2 ≤ cb / 2 / Real.log (T + 2) :=
      div_le_div_of_nonneg_left (by linarith) hlogpos hsq
    have he : cb / 2 / (Real.log (T + 2)) ^ 2 = cb / (2 * (Real.log (T + 2)) ^ 2) := by
      ring
    rw [he] at hdiv
    linarith
  · have h1 : cb / (2 * (Real.log (T + 2)) ^ 2) ≤ cb / 2 :=
      div_le_div_of_nonneg_left hcb0.le (by norm_num) (by nlinarith [hlog1])
    linarith

/-! ## 5. The remaining vertical `L¹` input (named `Prop`)

`KEdgeBound237 κ` (`Phase237DedekindPsiRate.lean`) asks for the three Perron
edge integrals at `T = (log X)^4` and `σ₀ = 1 − c₀/log(T+2)` to be
`O(X/(log X)²)` for every `c₀ > 0`. Its vertical edge needs a size bound for
`‖H'/H‖` on the segment, which in turn needs the segment to be zero-free (now
proved, §4) and the log-derivative to be `L¹` with an `O(T log²(T+2))` bound.
That `L¹` bound is the remaining content; it is stated here as a `Prop` (not an
axiom), with the band of §4. -/

/-- **Remaining vertical `L¹` input for the Perron edge at `ℚ(ω)`** (named
`Prop`, not an axiom, not proved here). For the counting constant `κ` there are
`Cv ≥ 0` and `c₀ > 0` such that on the Perron band
`1 − c₀/(2 log²(T+2)) ≤ σ₀ < 1` (`T ≥ 3`) the log-derivative of the
continuation is `L¹` with `∫_{−T}^{T} ‖H'/H(σ₀+it)‖ dt ≤ Cv·T·log²(T+2)`.

The zero-free segment this bound needs is proved in this file
(`exists_zetaExtension_three_band_ne_zero237`). What remains is the size bound
for `H'/H` itself: the ζ and `L(χ₃)` vertical `L¹` estimates together with the
strip separation conditions (`StripSeparation236`, `ChiStripSeparation237`),
whose assembly lives in `exists_verticalLogDerivBound_combined237`
(`Phase237DedekindPsiRate.lean`, outside this file's import cone). -/
def VerticalLogDerivBound237 (κ : ℝ) : Prop :=
  ∃ Cv c0 : ℝ, 0 < c0 ∧ 0 ≤ Cv ∧
    ∀ (σ₀ T : ℝ), 3 ≤ T → 1 / 2 ≤ σ₀ → σ₀ < 1 →
      1 - c0 / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ →
      (∫ t in (-T)..T,
        ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ Cv * T * (Real.log (T + 2)) ^ 2

end

end ProofGen.Erdos479
