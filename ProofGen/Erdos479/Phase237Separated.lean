module

public import ProofGen.Erdos479.Phase237PsiRateCorrected
public import ProofGen.Erdos479.Phase219LogPrincipal
public import ProofGen.Erdos479.Phase237SmallStrip

/-!
# Phase 237: eventual separation from the sharp width and the small strip

## Goal

`EventuallySeparated237` (`Phase237PsiRateCorrected.lean`) is the separation side
condition of the corrected vertical log-derivative bound
`VerticalLogDerivBoundCorrected236`: for every `c > 0` and all sufficiently large
`T`, the band abscissa `sigma199 c T = 1 - c/(2 log²(T+2))` is at distance at least
`c/(2 log²(T+2))` from the real part of every nontrivial zero `ρ` with
`|Im ρ| ≤ 2T`.

The Phase 237 module docs show it is not derivable from the three inputs
`VerticalLogDerivBoundCorrected236`, `SmallStripZeroFree200`,
`HorizontalEdgeBoundGoodHeight235` alone: those only give a `1/log²` zero-free
region, which for zeros with `|Im ρ| ∈ (T, 2T]` is wider than the band.  With the
*sharp* `1/log` width `SharpWidth173` (proved unconditionally in Phase 219,
`exists_sharpWidth173_unconditional219`) together with `SmallStripZeroFree200`
(proved in `Phase237SmallStrip.exists_smallStripZeroFree200_small237`) the
separation is elementary.

## Proof

Fix `c > 0`, `T ≥ 3`, `L = log(T+2) ≥ 1`, `σ₀ = sigma199 c T = 1 - c/(2L²)`, and a
nontrivial zero `ρ : Zero190` with `|Im ρ| ≤ 2T`.

* If `|Im ρ| ≤ 2`: `SmallStripZeroFree200 c0` gives `Re ρ < 1 - c0`, hence
  `σ₀ - Re ρ > c0 - c/(2L²) ≥ c/(2L²)` once `L² ≥ c/c0`.
* If `|Im ρ| ≥ 2`: `SharpWidth173 c₂` gives `Re ρ < 1 - c₂/log(|Im ρ|+2)`, and
  `log(|Im ρ|+2) ≤ log(2T+2) ≤ 2L` (as `2T+2 ≤ (T+2)²` for `T ≥ 0`), hence
  `σ₀ - Re ρ ≥ c₂/(2L) - c/(2L²) ≥ c/(2L²)` once `c₂L ≥ 2c`.

In both cases `Re ρ < σ₀`, so `|σ₀ - Re ρ| = σ₀ - Re ρ`.  Taking
`T₀ = max 3 (exp (max (2c/c₂) (max 1 (c/c0))))` makes `L ≥ 2c/c₂`, `L ≥ 1` and
`L ≥ c/c0`, which gives both conditions.

## What is proved here

* `eventuallySeparated237` : `Phase237.EventuallySeparated237`, unconditional;
* `eventuallySeparated237_of_sharpWidth_of_smallStrip` : the parametric form;
* `psiRate173_of_corrected237_noSep` : the Phase 237 ψ-rate assembly with the
  separation hypothesis removed.

Erdős 479 remains **OPEN**.  No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology ArithmeticFunction

noncomputable section

namespace Phase237

/-! ## 1. Real-part bounds for nontrivial zeros

The two zero-free statements (`SharpWidth173` above height `2` and
`SmallStripZeroFree200` up to height `2`) applied to a zero: the real part is
strictly below the corresponding zero-free boundary. -/

/-- **Sharp width at a zero.** A nontrivial zero `ρ` with `|Im ρ| ≥ 2` satisfies
`Re ρ < 1 - c₂/log(|Im ρ|+2)` whenever `SharpWidth173 c₂` holds. -/
theorem re_lt_of_sharpWidth237 {c₂ : ℝ} (hW : SharpWidth173 c₂) {ρ : Zero190}
    (hρ : 2 ≤ |(ρ : ℂ).im|) :
    (ρ : ℂ).re < 1 - c₂ / Real.log (|(ρ : ℂ).im| + 2) := by
  have hnot : ¬ (1 - c₂ / Real.log (|(ρ : ℂ).im| + 2) ≤ (ρ : ℂ).re) := by
    intro h
    exact hW.2 (ρ : ℂ) hρ h ρ.2.2.2
  linarith

/-- **Small strip at a zero.** A nontrivial zero `ρ` with `|Im ρ| ≤ 2` satisfies
`Re ρ < 1 - c0` whenever `SmallStripZeroFree200 c0` holds. -/
theorem re_lt_of_smallStrip237 {c0 : ℝ} (hS : SmallStripZeroFree200 c0) {ρ : Zero190}
    (hρ : |(ρ : ℂ).im| ≤ 2) :
    (ρ : ℂ).re < 1 - c0 := by
  have hnot : ¬ (1 - c0 ≤ (ρ : ℂ).re) := by
    intro h
    have hne1 : (ρ : ℂ) ≠ 1 := by
      intro h1
      have hre : (ρ : ℂ).re = 1 := by rw [h1]; simp
      linarith [ρ.2.2.1]
    exact hS (ρ : ℂ) hρ h hne1 ρ.2.2.2
  linarith

/-- **Logarithm comparison.** For `T ≥ 0` and any real `t` with `|t| ≤ 2T`,
`log(|t|+2) ≤ 2 log(T+2)`: `|t| + 2 ≤ 2T + 2 ≤ (T+2)²` (as
`(T+2)² - (2T+2) = T² + 2T + 2 ≥ 0`), then `log` is monotone. -/
theorem log_abs_add_two_le_two_mul_log237 {T t : ℝ} (hT : 0 ≤ T) (ht : |t| ≤ 2 * T) :
    Real.log (|t| + 2) ≤ 2 * Real.log (T + 2) := by
  have h1 : |t| + 2 ≤ 2 * T + 2 := by linarith
  have h2 : (0 : ℝ) < |t| + 2 := by positivity
  have h3 : 2 * T + 2 ≤ (T + 2) ^ 2 := by nlinarith [sq_nonneg T, sq_nonneg (T + 1)]
  have h4 : Real.log (2 * T + 2) ≤ Real.log ((T + 2) ^ 2) :=
    Real.log_le_log (by linarith) h3
  rw [Real.log_pow] at h4
  push_cast at h4
  linarith [Real.log_le_log h2 h1]

/-! ## 2. Separation at a fixed height -/

/-- **`StripSeparation236` at a fixed `T`.** Assume the sharp width
`SharpWidth173 c₂`, the small strip `SmallStripZeroFree200 c0` (`c0 > 0`),
`c > 0`, `T ≥ 0`, and the two size conditions
`c ≤ c0 log²(T+2)` and `2c ≤ c₂ log(T+2)`.  Then the band abscissa
`sigma199 c T` is `c/(2 log²(T+2))`-separated from the real parts of all zeros
with `|Im ρ| ≤ 2T`. -/
theorem stripSeparation236_of_sharpWidth_of_smallStrip {c₂ c0 c T : ℝ}
    (hW : SharpWidth173 c₂) (_hc0 : 0 < c0) (hS : SmallStripZeroFree200 c0)
    (hc : 0 < c) (hT : 0 ≤ T) (hLc : c ≤ c0 * (Real.log (T + 2)) ^ 2)
    (hc2 : 2 * c ≤ c₂ * Real.log (T + 2)) :
    StripSeparation236 c (sigma199 c T) T := by
  intro ρ hρ
  set L : ℝ := Real.log (T + 2) with hLdef
  have hLpos : 0 < L := by
    rw [hLdef]
    exact Real.log_pos (by linarith)
  have hsigma : sigma199 c T = 1 - c / (2 * L ^ 2) := by
    rw [sigma199, delta199, ← hLdef]
  -- `2·(c/(2L²)) = c/L²`: relates the goal's atom to the size conditions
  have h2x : 2 * (c / (2 * L ^ 2)) = c / L ^ 2 := by
    field_simp
  have hmain : c / (2 * L ^ 2) ≤ sigma199 c T - (ρ : ℂ).re := by
    by_cases hsmall : |(ρ : ℂ).im| ≤ 2
    · -- small height: the small strip pushes `Re ρ` below `1 - c0`
      have hlt : (ρ : ℂ).re < 1 - c0 := re_lt_of_smallStrip237 hS hsmall
      have hc0le : c / L ^ 2 ≤ c0 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < L ^ 2)]
        exact hLc
      rw [hsigma]
      linarith
    · -- large height: the sharp width pushes `Re ρ` below `1 - c₂/log`
      have hlarge : 2 ≤ |(ρ : ℂ).im| := by
        have h := lt_of_not_ge hsmall
        linarith
      have hlt : (ρ : ℂ).re < 1 - c₂ / Real.log (|(ρ : ℂ).im| + 2) :=
        re_lt_of_sharpWidth237 hW hlarge
      have hlogpos : 0 < Real.log (|(ρ : ℂ).im| + 2) :=
        Real.log_pos (by linarith [abs_nonneg (ρ : ℂ).im])
      have hlogle : Real.log (|(ρ : ℂ).im| + 2) ≤ 2 * L := by
        rw [hLdef]
        exact log_abs_add_two_le_two_mul_log237 hT hρ
      have hdiv : c₂ / (2 * L) ≤ c₂ / Real.log (|(ρ : ℂ).im| + 2) :=
        div_le_div_of_nonneg_left hW.1.le hlogpos hlogle
      have hstep : c / L ^ 2 ≤ c₂ / (2 * L) := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 2)
          (by positivity : (0 : ℝ) < 2 * L)]
        nlinarith [hc2, hLpos.le]
      rw [hsigma]
      linarith
  have hpos : 0 < sigma199 c T - (ρ : ℂ).re := by
    have hcpos : 0 < c / (2 * L ^ 2) := by positivity
    linarith
  rw [abs_of_pos hpos]
  exact hmain

/-! ## 3. The eventual statement -/

/-- **`EventuallySeparated237` from the sharp width and the small strip**
(parametric form).  For every `c > 0`, the threshold
`T₀ = max 3 (exp (max (2c/c₂) (max 1 (c/c0))))` works: for `T ≥ T₀` one has
`L = log(T+2) ≥ 2c/c₂`, `L ≥ 1` and `L ≥ c/c0`, hence `2c ≤ c₂L` and
`c ≤ c0L²`; apply `stripSeparation236_of_sharpWidth_of_smallStrip`. -/
theorem eventuallySeparated237_of_sharpWidth_of_smallStrip {c₂ c0 : ℝ}
    (hW : SharpWidth173 c₂) (hc0 : 0 < c0) (hS : SmallStripZeroFree200 c0) :
    EventuallySeparated237 := by
  intro c hc
  refine ⟨max 3 (Real.exp (max (2 * c / c₂) (max 1 (c / c0)))), ?_⟩
  intro T hT
  have hT3 : 3 ≤ T := le_trans (le_max_left _ _) hT
  have hT0 : 0 ≤ T := by linarith
  have hexp : Real.exp (max (2 * c / c₂) (max 1 (c / c0))) ≤ T + 2 := by
    have h1 : Real.exp (max (2 * c / c₂) (max 1 (c / c0))) ≤ T :=
      le_trans (le_max_right _ _) hT
    linarith
  have hLbig : max (2 * c / c₂) (max 1 (c / c0)) ≤ Real.log (T + 2) := by
    have h := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h
  have hL1 : 1 ≤ Real.log (T + 2) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLbig
  have hLc0 : c / c0 ≤ Real.log (T + 2) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLbig
  have hc2 : 2 * c ≤ c₂ * Real.log (T + 2) := by
    have h1 : 2 * c / c₂ ≤ Real.log (T + 2) := le_trans (le_max_left _ _) hLbig
    have h2 : 2 * c / c₂ * c₂ = 2 * c := div_mul_cancel₀ _ (ne_of_gt hW.1)
    calc 2 * c = 2 * c / c₂ * c₂ := h2.symm
      _ = c₂ * (2 * c / c₂) := by ring
      _ ≤ c₂ * Real.log (T + 2) := mul_le_mul_of_nonneg_left h1 hW.1.le
  have hLc : c ≤ c0 * (Real.log (T + 2)) ^ 2 := by
    have hLpos : 0 < Real.log (T + 2) := by linarith
    have hsq : c / c0 ≤ (Real.log (T + 2)) ^ 2 := by
      rcases le_total (c / c0) 1 with h | h
      · have h1 : (1 : ℝ) ≤ (Real.log (T + 2)) ^ 2 := by nlinarith
        linarith
      · have h' : c / c0 * 1 ≤ Real.log (T + 2) * Real.log (T + 2) :=
          mul_le_mul hLc0 hL1 (by norm_num) hLpos.le
        nlinarith
    have h3 : c = c0 * (c / c0) := by
      rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hc0)]
    rw [h3]
    exact mul_le_mul_of_nonneg_left hsq hc0.le
  exact stripSeparation236_of_sharpWidth_of_smallStrip hW hc0 hS hc hT0 hLc hc2

/-- **`EventuallySeparated237` is true** (unconditional): the sharp width is
`exists_sharpWidth173_unconditional219` and the small strip is
`exists_smallStripZeroFree200_small237`.  This removes the separation
side condition from the Phase 237 ψ-rate assembly. -/
theorem eventuallySeparated237 : EventuallySeparated237 := by
  obtain ⟨c₂, _, hW⟩ := exists_sharpWidth173_unconditional219
  obtain ⟨c0, hc0, hS⟩ := exists_smallStripZeroFree200_small237
  exact eventuallySeparated237_of_sharpWidth_of_smallStrip hW hc0 hS

/-! ## 4. The ψ-rate without the separation hypothesis -/

/-- **ψ-rate from the corrected inputs, separation discharged.** This is
`psiRate173_of_corrected237` with `hSep : EventuallySeparated237` supplied by
`eventuallySeparated237`. -/
theorem psiRate173_of_corrected237_noSep {Cv c0 Ch : ℝ} (hc0 : 0 < c0)
    (hV : VerticalLogDerivBoundCorrected236 Cv) (hSmall : SmallStripZeroFree200 c0)
    (hH : HorizontalEdgeBoundGoodHeight235 Ch) :
    psiRate173 :=
  psiRate173_of_corrected237 hc0 hV hSmall hH eventuallySeparated237

end Phase237

end

end ProofGen.Erdos479

