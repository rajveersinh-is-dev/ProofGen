module

public import ProofGen.Erdos479.Phase237DedekindZFRThree
public import ProofGen.Erdos479.Phase237DedekindPsiRate

/-!
# Erdős Problem 479: Phase 237DedekindEdgeFinal — connecting the two Phase 237
# Dedekind files: the vertical `L¹` bound on the Perron band and the vertical half
# of the edge input

## What this file does

This file imports both `Phase237DedekindZFRThree` (the zero-free / sharp-width
side at `ℚ(ω)`) and `Phase237DedekindPsiRate` (the `ψ`-rate side with the edge
input `KEdgeBound237`), and glues them:

* `PerronBandSeparation237 c` / `PerronBandSeparationAll237 c` (§1): the
  separation side conditions (`StripSeparation236` for `ζ`,
  `ChiStripSeparation237` for `L(χ₃)`), on the band and on the whole region
  below `1`, as named `Prop`s (not axioms);
* `zetaExtension_band_ne_zero237` (§2): the zero-free segment for the
  continuation `H = zetaExtension ℚ(ω) κ` on the Perron band, for *any* counting
  package `(κ, θ, C)`. It combines the zero-free region of
  `exists_verticalLogDerivBound_combined237` (first conjunct, `|Im| ≥ 2`) with
  the compact strip (`|Im| ≤ 2`, `SmallStripZeroFree200` /
  `SmallStripLChi3ZeroFree237`), whose constants are carried explicitly;
* `exists_verticalLogDerivBound_band237` (§3): the vertical `L¹` bound
  `∫_{−T}^{T} ‖H'/H(σ₀+it)‖ dt ≤ Cv·T·log²(T+2)` on the Perron band at the
  Phase 232 counting constant, with the zero-free-segment hypothesis
  *discharged* (it was a hypothesis of the second conjunct of
  `exists_verticalLogDerivBound_combined237`);
* `VerticalLogDerivBoundBand237` (§4): the band-restricted form of the named
  input `VerticalLogDerivBound237`, proved to hold for some `κ`;
* `VerticalLogDerivBoundAboveBandAt237` / `VerticalLogDerivBoundAboveBand237`
  (§5): the *remaining* region of `VerticalLogDerivBound237` (above the Perron
  band), as named `Prop`s;
* `VerticalLogDerivBound237_of_band_above` and
  `exists_verticalLogDerivBound237_of_aboveBand` (§6): the exact reductions
  `band + above band → VerticalLogDerivBound237` and
  `(∀ c > 0, separation) + (∀ above-band constants) → ∃ κ > 0,
  VerticalLogDerivBound237 κ`;
* `KEdgeVertical237`, `KEdgeHorizontal237`, `KEdgeBound237_of_vertical_horizontal`
  (§7): the vertical half of `KEdgeBound237` isolated as its own named `Prop`,
  with the proof that it together with the horizontal half gives
  `KEdgeBound237`.

## What remains (and why it is not provable from the in-tree bounds as stated)

`VerticalLogDerivBound237 κ` (`Phase237DedekindZFRThree` §5) as *defined* has
two gaps:

1. **It has no separation hypothesis.** For `σ₀` equal to the real part of a
   nontrivial zero `ρ` the integrand `‖H'/H‖` has a pole at `t = Im ρ`, and as
   `σ₀ → Re ρ` the integral grows without bound; a bound with a fixed `Cv` on
   the *whole* interval `1 − c₀/(2 log²(T+2)) ≤ σ₀ < 1` is false without a
   separation condition (this is exactly why `StripSeparation236` /
   `ChiStripSeparation237` are hypotheses of the corrected Phase 236/237
   bounds). `PerronBandSeparationAll237` is the named repair.
2. **The Perron band has an upper edge.** The in-tree `L¹` assemblies
   (`exists_integral_norm_logDeriv_le236`, `exists_integral_norm_logDeriv_L3_le237`
   and their combination `exists_verticalLogDerivBound_combined237`) only cover
   `σ₀ ≤ 1 − c/(4 log²(T+2))`: above that edge the pole term `(s−1)⁻¹` of the
   Hadamard decomposition is not controlled by the band. The region
   `σ₀ ≥ 1 − c/(4 log²(T+2))` is therefore kept as the named `Prop`
   `VerticalLogDerivBoundAboveBand237`.

For `KEdgeBound237` the vertical edge is at `σ₀ = 1 − c₀/log(T+2)`
(`T = height199 X = (log X)^4`), which lies *below* the Perron band
(`c₀/log(T+2) ≫ c/(2 log²(T+2))` for large `T`): the band `L¹` bound does not
apply there. Discharging `KEdgeVertical237` therefore needs a vertical `L¹`
bound in the region `σ₀ ≤ 1 − c/(2 log²(T+2))` (with separation / zero-free for
the segment), which is not stated anywhere in the import cone of this file.
`KEdgeBound237_of_vertical_horizontal` reduces `KEdgeBound237` to exactly the
two halves, of which the horizontal half is also not assembled in tree (for `ζ`
it is Phase 235's `HorizontalEdgeBoundGoodHeight235`, conditional on the open
`StripLogLowerGoodHeight237`; no `L(χ₃)` analogue is in tree).

Erdős 479 remains open. No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter
open scoped NumberField Topology

noncomputable section

/-! ## 1. The separation side conditions -/

/-- **Separation side condition on the Perron band (Phase 237 final).** For
`σ₀` in the Perron band `1 − c/(2 log²(T+2)) ≤ σ₀ ≤ 1 − c/(4 log²(T+2))`
(`T ≥ 3`, `1/2 ≤ σ₀ < 1`) both the `ζ` separation `StripSeparation236 c σ₀ T`
and the `L(χ₃)` separation `ChiStripSeparation237 c σ₀ T` hold. This is the
only extra hypothesis of the band vertical `L¹` bound; it is a `Prop`, not an
axiom. -/
def PerronBandSeparation237 (c : ℝ) : Prop :=
  ∀ (σ₀ T : ℝ), 3 ≤ T → 1 / 2 ≤ σ₀ → σ₀ < 1 →
    1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ →
    σ₀ ≤ 1 - c / (4 * (Real.log (T + 2)) ^ 2) →
    StripSeparation236 c σ₀ T ∧ ChiStripSeparation237 c σ₀ T

/-- **Separation on the whole half-band below `1` (Phase 237 final).** For
`T ≥ 3`, `1/2 ≤ σ₀ < 1` and `σ₀ ≥ 1 − c/(2 log²(T+2))` (no upper edge) both
separation conditions hold at `c`. This is the form the final reduction
`VerticalLogDerivBound237_of_band_above` consumes; it implies
`PerronBandSeparation237 c`. -/
def PerronBandSeparationAll237 (c : ℝ) : Prop :=
  ∀ (σ₀ T : ℝ), 3 ≤ T → 1 / 2 ≤ σ₀ → σ₀ < 1 →
    1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ →
    StripSeparation236 c σ₀ T ∧ ChiStripSeparation237 c σ₀ T

/-- The band separation follows from the half-band separation. -/
theorem PerronBandSeparation237_of_all {c : ℝ}
    (h : PerronBandSeparationAll237 c) : PerronBandSeparation237 c :=
  fun σ₀ T hT h1 h2 h3 _ => h σ₀ T hT h1 h2 h3

/-! ## 2. The zero-free segment on the Perron band at any counting package -/

/-- **Zero-free vertical segment of the Perron band at a counting package
(Phase 237 final).** Let `(κ, θ, C)` be a counting package of `ℚ(ω)`, `c ≥ 0` a
constant with the combined zero-free region for `ζ` and `L(χ₃)` (first conjunct
of `exists_verticalLogDerivBound_combined237`), and `cζ`, `cχ > 0` the compact
strip widths of `SmallStripZeroFree200` and `SmallStripLChi3ZeroFree237`. Then
for `T ≥ 3`, `1/2 ≤ σ₀ < 1`, `θ < σ₀`, `σ₀ ≥ 1 − c/(2 log²(T+2))`,
`σ₀ ≥ 1 − cζ` and `σ₀ ≥ 1 − cχ`, the continuation `H = zetaExtension ℚ(ω) κ`
does not vanish on the segment `σ₀ + it`, `|t| ≤ T`.

This is the same conclusion as `exists_zetaExtension_three_band_ne_zero237`,
but for the counting constant `κ` (the imported theorem is for a `κ` without a
counting package, so it cannot feed the `L¹` bound, which quantifies over
counting packages). Proof: `H = ζ₁·L` on `Re s > θ`; for `|t| ≥ 2` use the
zero-free region (the band lower edge is `≥ 1 − c/log²`), for `|t| ≤ 2` the
compact strips at their own widths. -/
theorem zetaExtension_band_ne_zero237 {κ θ C c cζ cχ : ℝ}
    (hθ : θ < 1) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (CyclotomicField 3 ℚ) x) - κ * x| ≤ C * x ^ θ)
    (hc : 0 ≤ c)
    (hZFR : ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re →
      riemannZeta s ≠ 0 ∧ DirichletCharacter.LFunction chi3Dir226 s ≠ 0)
    (hζstrip : SmallStripZeroFree200 cζ)
    (hχstrip : SmallStripLChi3ZeroFree237 cχ)
    {σ₀ T : ℝ} (_hT : 3 ≤ T) (hσhalf : 1 / 2 ≤ σ₀) (hθσ : θ < σ₀) (hσ1 : σ₀ < 1)
    (hσlower : 1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀)
    (hσζ : 1 - cζ ≤ σ₀) (hσχ : 1 - cχ ≤ σ₀) :
    ∀ t : ℝ, |t| ≤ T →
      zetaExtension (CyclotomicField 3 ℚ) κ ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  intro t ht
  have hre : ((σ₀ : ℂ) + (t : ℂ) * Complex.I).re = σ₀ := by simp
  have him : ((σ₀ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  have hs1 : ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  -- the zero-free region at the band lower edge
  have htabs : |t| ≤ T := ht
  have hLt : Real.log (|t| + 2) ≤ Real.log (T + 2) :=
    Real.log_le_log (by positivity) (by linarith [abs_le.mp htabs])
  have hLtpos : (0 : ℝ) < Real.log (|t| + 2) := Real.log_pos (by linarith [abs_nonneg t])
  have hsq : (Real.log (|t| + 2)) ^ 2 ≤ (Real.log (T + 2)) ^ 2 :=
    pow_le_pow_left₀ hLtpos.le hLt 2
  have hreg : 1 - c / (Real.log (|t| + 2)) ^ 2 ≤ σ₀ := by
    have h1 : c / (2 * (Real.log (T + 2)) ^ 2) ≤ c / (Real.log (|t| + 2)) ^ 2 :=
      div_le_div_of_nonneg_left hc (by positivity) (by nlinarith)
    linarith
  rw [zetaExtension_three_eq230 hθ hκ hC hbound (by rw [hre]; exact hθσ)]
  refine mul_ne_zero ?_ ?_
  · -- the `ζ₁` factor
    rw [riemannZeta₁_ne_zero_iff237 hs1]
    by_cases ht2 : |t| ≤ 2
    · -- compact strip at its own width
      exact hζstrip _ (by rw [him]; exact ht2) (by rw [hre]; exact hσζ) hs1
    · -- zero-free region
      have ht2' : 2 ≤ |t| := (not_le.mp ht2).le
      exact (hZFR ((σ₀ : ℂ) + (t : ℂ) * Complex.I) (by rw [him]; exact ht2')
        (by rw [him, hre]; exact hreg)).1
  · -- the `L(χ₃)` factor
    by_cases ht2 : |t| ≤ 2
    · exact hχstrip _ (by rw [him]; exact ht2) (by rw [hre]; exact hσχ)
        (by rw [hre]; exact hσ1.le)
    · have ht2' : 2 ≤ |t| := (not_le.mp ht2).le
      exact (hZFR ((σ₀ : ℂ) + (t : ℂ) * Complex.I) (by rw [him]; exact ht2')
        (by rw [him, hre]; exact hreg)).2

/-! ## 3. The vertical `L¹` bound on the Perron band, zero-free discharged -/

/-- **Vertical `L¹` bound for `H'/H` on the Perron band (Phase 237 final).** There
are `κ > 0`, `Cv ≥ 0`, `c > 0` (the counting constant of Phase 232 and the
common abscissa constant of `exists_verticalLogDerivBound_combined237`) and
compact-strip widths `cζ`, `cχ > 0` such that for `T ≥ 3`, `1/2 < σ₀ < 1`,
`σ₀` in the band `1 − c/(2 log²(T+2)) ≤ σ₀ ≤ 1 − c/(4 log²(T+2))`,
`σ₀ ≥ 1 − cζ`, `σ₀ ≥ 1 − cχ` and the two separation conditions,
`∫_{−T}^{T} ‖H'/H(σ₀+it)‖ dt ≤ Cv·T·log²(T+2)`.

Compared with the second conjunct of `exists_verticalLogDerivBound_combined237`
the zero-free-segment hypothesis is removed: it is supplied by
`zetaExtension_band_ne_zero237` (§2) at the same `κ`. -/
theorem exists_verticalLogDerivBound_band237 :
    ∃ κ Cv c cζ cχ : ℝ, 0 < κ ∧ 0 ≤ Cv ∧ 0 < c ∧ 0 < cζ ∧ 0 < cχ ∧
      ∀ (σ₀ T : ℝ), 3 ≤ T → 1 / 2 < σ₀ → σ₀ < 1 →
        1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ →
        σ₀ ≤ 1 - c / (4 * (Real.log (T + 2)) ^ 2) →
        1 - cζ ≤ σ₀ → 1 - cχ ≤ σ₀ →
        StripSeparation236 c σ₀ T → ChiStripSeparation237 c σ₀ T →
        (∫ t in (-T)..T,
          ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
            ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
          ≤ Cv * T * (Real.log (T + 2)) ^ 2 := by
  obtain ⟨Cv, c, hc, hCv, hZFR, hvert⟩ := exists_verticalLogDerivBound_combined237
  obtain ⟨κ, C, hκ, hC, hbound, _hfac⟩ := zetaExtension_three_factor232
  obtain ⟨cζ, hcζ, hζstrip⟩ := exists_smallStripZeroFree200_small237
  obtain ⟨cχ, hcχ, hχstrip⟩ := exists_smallStripLChi3ZeroFree237_zkr237
  refine ⟨κ, Cv, c, cζ, cχ, hκ, hCv, hc, hcζ, hcχ, ?_⟩
  intro σ₀ T hT hσhalf hσ1 hσlower hσupper hσζ hσχ hsepζ hsepχ
  have hH : ∀ t : ℝ, |t| ≤ T →
      zetaExtension (CyclotomicField 3 ℚ) κ ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
    zetaExtension_band_ne_zero237 (κ := κ) (θ := (1 : ℝ) / 2) (C := C) (c := c)
      (cζ := cζ) (cχ := cχ) (by norm_num) hκ.le hC hbound hc.le hZFR hζstrip hχstrip
      hT hσhalf.le hσhalf hσ1 hσlower hσζ hσχ
  exact hvert κ ((1 : ℝ) / 2) C (by norm_num) hκ.le hC hbound σ₀ T hσhalf.le
    hσlower hσupper hσ1 hT hσhalf hH hsepζ hsepχ

/-! ## 4. The band-restricted named input -/

/-- **Band-restricted form of `VerticalLogDerivBound237` (Phase 237 final).**
For the counting constant `κ` there are `Cv ≥ 0`, `c > 0` and compact-strip
widths `cζ`, `cχ > 0` such that on the Perron band
`1 − c/(2 log²(T+2)) ≤ σ₀ ≤ 1 − c/(4 log²(T+2))` (`T ≥ 3`, `1/2 < σ₀ < 1`),
with `σ₀ ≥ 1 − cζ`, `σ₀ ≥ 1 − cχ` and the two separation conditions, the
log-derivative of the continuation is `L¹` with
`∫_{−T}^{T} ‖H'/H(σ₀+it)‖ dt ≤ Cv·T·log²(T+2)`.

This is the band form of `VerticalLogDerivBound237` (which has no upper band
edge and no separation hypothesis); see the module header. -/
def VerticalLogDerivBoundBand237 (κ : ℝ) : Prop :=
  ∃ Cv c cζ cχ : ℝ, 0 < c ∧ 0 ≤ Cv ∧ 0 < cζ ∧ 0 < cχ ∧
    ∀ (σ₀ T : ℝ), 3 ≤ T → 1 / 2 < σ₀ → σ₀ < 1 →
      1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ →
      σ₀ ≤ 1 - c / (4 * (Real.log (T + 2)) ^ 2) →
      1 - cζ ≤ σ₀ → 1 - cχ ≤ σ₀ →
      StripSeparation236 c σ₀ T → ChiStripSeparation237 c σ₀ T →
      (∫ t in (-T)..T,
        ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ Cv * T * (Real.log (T + 2)) ^ 2

/-- **The band form holds for some `κ` (Phase 237 final):** immediate from
`exists_verticalLogDerivBound_band237`. -/
theorem exists_verticalLogDerivBoundBand237 :
    ∃ κ : ℝ, VerticalLogDerivBoundBand237 κ := by
  obtain ⟨κ, Cv, c, cζ, cχ, hκ, hCv, hc, hcζ, hcχ, h⟩ :=
    exists_verticalLogDerivBound_band237
  exact ⟨κ, Cv, c, cζ, cχ, hc, hCv, hcζ, hcχ, h⟩

/-! ## 5. The remaining region: above the Perron band -/

/-- **Above-band form of `VerticalLogDerivBound237` at fixed constants
(Phase 237 final, named `Prop`, not proved).** For `T ≥ 3`, `1/2 ≤ σ₀ < 1`,
`σ₀ ≥ 1 − c/(4 log²(T+2))` and the two separation conditions,
`∫_{−T}^{T} ‖H'/H(σ₀+it)‖ dt ≤ Cv·T·log²(T+2)`.

This is the region of `VerticalLogDerivBound237` not covered by the in-tree
assemblies: above the band the pole term is not controlled by the band upper
edge. What is needed is either a Hadamard decomposition of `ζ₁` (whose
log-derivative has no pole at `1`) with the zero-sum bound, or a comparison
principle between vertical lines. -/
def VerticalLogDerivBoundAboveBandAt237 (κ Cv c : ℝ) : Prop :=
  ∀ (σ₀ T : ℝ), 3 ≤ T → 1 / 2 ≤ σ₀ → σ₀ < 1 →
    1 - c / (4 * (Real.log (T + 2)) ^ 2) ≤ σ₀ →
    StripSeparation236 c σ₀ T → ChiStripSeparation237 c σ₀ T →
    (∫ t in (-T)..T,
      ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
        ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ Cv * T * (Real.log (T + 2)) ^ 2

/-- **Above-band form of `VerticalLogDerivBound237` (Phase 237 final, named
`Prop`, not proved).** There are `Cv ≥ 0` and `c > 0` with
`VerticalLogDerivBoundAboveBandAt237 κ Cv c`. -/
def VerticalLogDerivBoundAboveBand237 (κ : ℝ) : Prop :=
  ∃ Cv c : ℝ, 0 < c ∧ 0 ≤ Cv ∧ VerticalLogDerivBoundAboveBandAt237 κ Cv c

/-! ## 6. The exact reduction `band + above band → VerticalLogDerivBound237` -/

/-- **Split of `VerticalLogDerivBound237` into band and above-band parts
(Phase 237 final).** If the band `L¹` bound (with compact-strip widths `cζ`,
`cχ`) and the above-band `L¹` bound hold with the *same* constants `Cv`, `c`,
and the separation condition holds on the half-band, then
`VerticalLogDerivBound237 κ` holds with
`c₀ = min (1/2) (min c (min cζ cχ))`. The split at `σ₀ = 1 − c/(4 log²(T+2))`
is the band upper edge; the `min` with `1/2`, `cζ`, `cχ` makes the band lower
edge of the conclusion cover the compact-strip widths and keep `σ₀ > 1/2`. -/
theorem VerticalLogDerivBound237_of_band_above {κ Cv c cζ cχ : ℝ}
    (hc : 0 < c) (hCv : 0 ≤ Cv) (hcζ : 0 < cζ) (hcχ : 0 < cχ)
    (hsep : PerronBandSeparationAll237 c)
    (hband : ∀ (σ₀ T : ℝ), 3 ≤ T → 1 / 2 < σ₀ → σ₀ < 1 →
      1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ →
      σ₀ ≤ 1 - c / (4 * (Real.log (T + 2)) ^ 2) →
      1 - cζ ≤ σ₀ → 1 - cχ ≤ σ₀ →
      StripSeparation236 c σ₀ T → ChiStripSeparation237 c σ₀ T →
      (∫ t in (-T)..T,
        ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ Cv * T * (Real.log (T + 2)) ^ 2)
    (habove : VerticalLogDerivBoundAboveBandAt237 κ Cv c) :
    VerticalLogDerivBound237 κ := by
  refine ⟨Cv, min (1 / 2) (min c (min cζ cχ)), ?_, hCv, ?_⟩
  · exact lt_min (by norm_num) (lt_min hc (lt_min hcζ hcχ))
  intro σ₀ T hT hσhalf hσ1 hσlower
  have hL1 : (1 : ℝ) ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hexp : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    linarith
  have hLpos : (0 : ℝ) < Real.log (T + 2) := by linarith
  have hL2 : (1 : ℝ) ≤ (Real.log (T + 2)) ^ 2 := by nlinarith
  have hc0 : (0 : ℝ) < min (1 / 2) (min c (min cζ cχ)) :=
    lt_min (by norm_num) (lt_min hc (lt_min hcζ hcχ))
  have hc0half : min (1 / 2) (min c (min cζ cχ)) ≤ 1 / 2 := min_le_left _ _
  have hc0c : min (1 / 2) (min c (min cζ cχ)) ≤ c :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hc0ζ : min (1 / 2) (min c (min cζ cχ)) ≤ cζ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc0χ : min (1 / 2) (min c (min cζ cχ)) ≤ cχ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hσc : 1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ := by
    have h : min (1 / 2) (min c (min cζ cχ)) / (2 * (Real.log (T + 2)) ^ 2)
        ≤ c / (2 * (Real.log (T + 2)) ^ 2) :=
      div_le_div_of_nonneg_right hc0c (by positivity)
    linarith
  have hσhalf' : 1 / 2 < σ₀ := by
    have h : min (1 / 2) (min c (min cζ cχ)) / (2 * (Real.log (T + 2)) ^ 2) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hc0half, hL2, hc0.le]
    linarith
  have hσζ : 1 - cζ ≤ σ₀ := by
    have h : min (1 / 2) (min c (min cζ cχ)) / (2 * (Real.log (T + 2)) ^ 2) ≤ cζ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hc0ζ, hcζ.le, hL2]
    linarith
  have hσχ : 1 - cχ ≤ σ₀ := by
    have h : min (1 / 2) (min c (min cζ cχ)) / (2 * (Real.log (T + 2)) ^ 2) ≤ cχ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hc0χ, hcχ.le, hL2]
    linarith
  have hsp := hsep σ₀ T hT hσhalf hσ1 hσc
  by_cases h : σ₀ ≤ 1 - c / (4 * (Real.log (T + 2)) ^ 2)
  · exact hband σ₀ T hT hσhalf' hσ1 hσc h hσζ hσχ hsp.1 hsp.2
  · push Not at h
    exact habove σ₀ T hT hσhalf hσ1 h.le hsp.1 hsp.2

/-- **`VerticalLogDerivBound237` for some `κ` from the named above-band input
(Phase 237 final).** Assume the separation condition on the half-band for every
`c > 0`, and the above-band `L¹` bound at every choice of constants. Then there
is `κ > 0` with `VerticalLogDerivBound237 κ`.

The band part is *proved* (`exists_verticalLogDerivBound_band237`); the only
remaining inputs are the separation `Prop` and the above-band `Prop`. -/
theorem exists_verticalLogDerivBound237_of_aboveBand
    (hsep : ∀ c : ℝ, 0 < c → PerronBandSeparationAll237 c)
    (habove : ∀ (κ Cv c : ℝ), 0 < c → 0 ≤ Cv →
      VerticalLogDerivBoundAboveBandAt237 κ Cv c) :
    ∃ κ : ℝ, 0 < κ ∧ VerticalLogDerivBound237 κ := by
  obtain ⟨κ, Cv, c, cζ, cχ, hκ, hCv, hc, hcζ, hcχ, hband⟩ :=
    exists_verticalLogDerivBound_band237
  exact ⟨κ, hκ, VerticalLogDerivBound237_of_band_above hc hCv hcζ hcχ (hsep c hc)
    hband (habove κ Cv c hc hCv)⟩

/-! ## 7. The two halves of the edge input `KEdgeBound237` -/

/-- **Vertical half of `KEdgeBound237` (Phase 237 final, named `Prop`).** There is
`Ke ≥ 0` such that for every `c₀ > 0`, eventually in `X`, the left vertical
Perron edge integral at `σ₀ = 1 − c₀/log(height199 X + 2)` is
`≤ Ke·X/(log X)²`. This is exactly the first integral of `KEdgeBound237`. -/
def KEdgeVertical237 (κ : ℝ) : Prop :=
  ∃ Ke : ℝ, 0 ≤ Ke ∧ ∀ c0 : ℝ, 0 < c0 → ∀ᶠ X : ℕ in atTop,
    (∫ t in (-(height199 X))..height199 X,
        ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
          (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ Ke * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Horizontal half of `KEdgeBound237` (Phase 237 final, named `Prop`).** There
is `Ke ≥ 0` such that for every `c₀ > 0`, eventually in `X`, the sum of the
bottom and top horizontal Perron edge integrals is `≤ Ke·X/(log X)²`. This is
exactly the last two integrals of `KEdgeBound237`. -/
def KEdgeHorizontal237 (κ : ℝ) : Prop :=
  ∃ Ke : ℝ, 0 ≤ Ke ∧ ∀ c0 : ℝ, 0 < c0 → ∀ᶠ X : ℕ in atTop,
    (∫ σ in (1 - c0 / Real.log (height199 X + 2))..(1 + 1 / Real.log (X : ℝ)),
        ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
          ((σ : ℂ) + ((-(height199 X) : ℝ) : ℂ) * Complex.I)‖)
      + (∫ σ in (1 - c0 / Real.log (height199 X + 2))..(1 + 1 / Real.log (X : ℝ)),
          ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
            ((σ : ℂ) + ((height199 X : ℝ) : ℂ) * Complex.I)‖)
      ≤ Ke * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **`KEdgeBound237` from its two halves (Phase 237 final).** If the vertical
edge and the horizontal edges are `O(X/(log X)²)` with constants `KeV`, `KeH`,
then all three together are `O(X/(log X)²)` with constant `KeV + KeH`, i.e.
`KEdgeBound237 κ`. The vertical half is `KEdgeVertical237`; see the module
header for why it is not yet discharged from the Perron-band `L¹` bound. -/
theorem KEdgeBound237_of_vertical_horizontal {κ : ℝ}
    (hV : KEdgeVertical237 κ) (hH : KEdgeHorizontal237 κ) : KEdgeBound237 κ := by
  obtain ⟨KeV, hKeV, hV'⟩ := hV
  obtain ⟨KeH, hKeH, hH'⟩ := hH
  refine ⟨KeV + KeH, by positivity, ?_⟩
  intro c0 hc0
  filter_upwards [hV' c0 hc0, hH' c0 hc0] with X h1 h2
  calc (∫ t in (-(height199 X))..height199 X,
          ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
            (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
        + (∫ σ in (1 - c0 / Real.log (height199 X + 2))..(1 + 1 / Real.log (X : ℝ)),
            ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
              ((σ : ℂ) + ((-(height199 X) : ℝ) : ℂ) * Complex.I)‖)
        + (∫ σ in (1 - c0 / Real.log (height199 X + 2))..(1 + 1 / Real.log (X : ℝ)),
            ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
              ((σ : ℂ) + ((height199 X : ℝ) : ℂ) * Complex.I)‖)
      ≤ KeV * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
          + KeH * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by linarith
    _ = (KeV + KeH) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

end

end ProofGen.Erdos479
