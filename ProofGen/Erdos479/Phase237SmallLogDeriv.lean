module

public import ProofGen.Erdos479.Phase178PsiRateSharp
public import ProofGen.Erdos479.Phase237SmallStrip
public import ProofGen.Erdos479.Phase201CompactStrip

/-!
# Erdős Problem 479: Phase 237 follow-up — auditing `SmallStripZeroFree200 → SmallLogDerivHyp178`

## The claim under audit

`research/wave2/DISC_A_analytic.md` §5 (lines 343–369) proposes

> `theorem exists_smallLogDerivHyp178_of_smallStrip {c0 : ℝ} (hc0 : 0 < c0)
>     (h : SmallStripZeroFree200 c0) : ∃ Cpp Bs : ℝ, SmallLogDerivHyp178 Cpp Bs`

with proof sketch (lines 364–366): "for `Re ∈ [1/2,1]` the input `h`".
Here `SmallStripZeroFree200 c0` (`Phase200PsiRateWired.lean:77`) only asserts
`ζ s ≠ 0` for `|Im s| ≤ 2` and `Re s ≥ 1 - c0`, while `SmallLogDerivHyp178`
(`Phase178PsiRateSharp.lean:104`) quantifies over the full box
`1/2 ≤ Re s ≤ 2`, `|Im s| ≤ 2`, `s ≠ 1`, and also demands the log-derivative
bound `‖ζ'/ζ s‖ ≤ Cpp/‖s-1‖ + Bs`.

## Verdict

The reduction is **valid exactly when `c0 ≥ 1/2`**:

* The sketch's use of `h` on `1/2 ≤ Re s ≤ 1` is justified iff
  `1 - c0 ≤ 1/2`, i.e. `c0 ≥ 1/2` (`smallStrip200_covers_box_iff237`: the range
  of `h` covers the Phase 178 box iff `1/2 ≤ c0`).
* The `c0` produced in the tree is `min (1/2) (m/(4K+2))`
  (`Phase237SmallStrip.lean:222`) with only `0 < c0` proved
  (`exists_smallStripZeroFree200_small237`, `Phase237SmallStrip.lean:208`);
  nothing proves `1/2 ≤ c0`.
* On `[1/2, 1 - c0]` the only proved piece is the critical line
  `riemannZeta_ne_zero_half_line237` (`Phase237ZKRect.lean:327`). See
  `research/wave3/DISC_F_shortest_path.md` §4.4.

The *derivative* half of the sketch is sound once nonvanishing on the whole box
is available: `ζ₁ = (s-1)ζ` is nonzero on the box, so `ζ₁'/ζ₁` is continuous on
the compact box and bounded, and `ζ'/ζ = ζ₁'/ζ₁ - 1/(s-1)` gives
`‖ζ'/ζ s‖ ≤ 1/‖s-1‖ + Bs` (with `Cpp = 1`). This file formalizes that
(`exists_smallLogDeriv178_of_boxZeroFree237`).

## Delivered

* `smallStrip200_mono237`: `SmallStripZeroFree200` is monotone in `c0`.
* `smallStrip200_covers_box_iff237`: the exact range condition
  `(∀ s in the box, 1 - c0 ≤ s.re) ↔ 1/2 ≤ c0`.
* `exists_uncovered_of_lt_half237`: for `c0 < 1/2` the point `s = 1/2` lies in
  the Phase 178 box but outside the range of the small strip.
* `smallStrip200_of_smallLogDeriv178`: conversely,
  `SmallLogDerivHyp178 Cpp Bs` implies `SmallStripZeroFree200 c0` for every
  `c0 ≤ 1/2` (the implication runs from the log-derivative input to the strip).
* `logDeriv_riemannZeta_eq_neg_inv_sub_add237`: the pointwise decomposition
  `ζ'/ζ = -1/(s-1) + ζ₁'/ζ₁`.
* `exists_smallLogDeriv178_of_boxZeroFree237`: the core bridge from
  zero-freeness on the whole Phase 178 box.
* `exists_smallLogDerivHyp178_of_smallStrip237`: the corrected small-strip
  reduction, requiring `1/2 ≤ c0`.
* `exists_smallLogDerivHyp178_of_compactStrip201`: the compact-strip form
  (`CompactStripZeroFree201`, the hypothesis suggested by
  `DISC_F_shortest_path.md` §4.4).
* `smallStrip200_half_iff_exists_smallLogDeriv178`: at the boundary width
  `c0 = 1/2` the small strip and the Phase 178 compact input are equivalent.

Erdős 479 remains open. No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Filter Metric
open scoped Topology NNReal

noncomputable section

/-! ## 1. The quantifier gap: the small strip covers the box iff `c0 ≥ 1/2` -/

/-- `SmallStripZeroFree200` is monotone in the width `c0`: a zero-free strip of
width `c0'` is also one of width `c0 ≤ c0'`. -/
theorem smallStrip200_mono237 {c0 c0' : ℝ} (h : c0 ≤ c0') (hc : SmallStripZeroFree200 c0') :
    SmallStripZeroFree200 c0 := by
  intro s him hre hs1
  exact hc s him (by linarith) hs1

/-- The range of the small strip covers every point of the Phase 178 box
`1/2 ≤ Re ≤ 2`, `|Im| ≤ 2` (away from `s = 1`) exactly when `c0 ≥ 1/2`. This is
the precise quantifier mismatch in the proposed
`SmallStripZeroFree200 → SmallLogDerivHyp178` reduction: the proof sketch of
`DISC_A_analytic.md` §5 applies `h` on `Re ∈ [1/2, 1]`, which needs
`1 - c0 ≤ 1/2`. -/
theorem smallStrip200_covers_box_iff237 (c0 : ℝ) :
    (∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 2 → s ≠ 1 → 1 - c0 ≤ s.re) ↔
      1 / 2 ≤ c0 := by
  constructor
  · intro h
    have h' := h (1 / 2 : ℂ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h'' : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    rw [h''] at h'
    linarith
  · intro h s h1 _ _ _
    linarith

/-- For `c0 < 1/2` the point `s = 1/2` lies in the Phase 178 box but outside
the range of `SmallStripZeroFree200 c0`: the hypothesis gives nothing there. -/
theorem exists_uncovered_of_lt_half237 {c0 : ℝ} (h : c0 < 1 / 2) :
    ∃ s : ℂ, 1 / 2 ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ 2 ∧ s ≠ 1 ∧ ¬ (1 - c0 ≤ s.re) := by
  refine ⟨1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have h' : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  rw [h']
  linarith

/-! ## 2. The implication goes the other way: the log-derivative input gives the strip -/

/-- `SmallLogDerivHyp178 Cpp Bs` implies `SmallStripZeroFree200 c0` for every
`c0 ≤ 1/2`: the box of the log-derivative input covers `Re ∈ [1/2, 2]`, and for
`Re > 2` Mathlib's zero-free half-plane `riemannZeta_ne_zero_of_one_le_re`
applies. Thus the small strip is a *consequence* of the Phase 178 compact
input, not a source for it. -/
theorem smallStrip200_of_smallLogDeriv178 {Cpp Bs c0 : ℝ} (h : SmallLogDerivHyp178 Cpp Bs)
    (hc0 : c0 ≤ 1 / 2) : SmallStripZeroFree200 c0 := by
  intro s him hre hs1
  by_cases h2 : s.re ≤ 2
  · exact (h.2.2 s him hs1 (by linarith) h2).1
  · push Not at h2
    exact riemannZeta_ne_zero_of_one_le_re (by linarith)

/-! ## 3. The corrected reduction: zero-freeness on the whole Phase 178 box -/

/-- Pointwise log-derivative decomposition at `s ≠ 1`:
`ζ'/ζ = -1/(s-1) + ζ₁'/ζ₁` (the pointwise form of Mathlib's
`log_deriv_riemannZeta_eq_neg_inv_sub_add`, from
`deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add` and `riemannZeta_eq_inv_sub_mul`). -/
theorem logDeriv_riemannZeta_eq_neg_inv_sub_add237 {s : ℂ} (hs1 : s ≠ 1)
    (hζ₁ : riemannZeta₁ s ≠ 0) :
    deriv riemannZeta s / riemannZeta s
      = -(s - 1)⁻¹ + deriv riemannZeta₁ s / riemannZeta₁ s := by
  rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1, riemannZeta_eq_inv_sub_mul hs1]
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [h1, hζ₁]

/-- **The core bridge.** If `ζ` has no zeros on the Phase 178 box
`1/2 ≤ Re s ≤ 2`, `|Im s| ≤ 2`, `s ≠ 1`, then `SmallLogDerivHyp178 1 Bs` holds
for some `Bs`: `ζ₁ = (s-1)ζ` has no zeros on the box (`ζ₁ 1 = 1`), so
`ζ₁'/ζ₁` is continuous on the compact box and bounded by `Bs`, and
`ζ'/ζ = ζ₁'/ζ₁ - 1/(s-1)` gives `‖ζ'/ζ s‖ ≤ 1/‖s-1‖ + Bs`. -/
theorem exists_smallLogDeriv178_of_boxZeroFree237
    (h : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 2 → s ≠ 1 → riemannZeta s ≠ 0) :
    ∃ Cpp Bs : ℝ, SmallLogDerivHyp178 Cpp Bs := by
  -- `ζ₁` does not vanish on the box
  have hζ₁_ne : ∀ s ∈ box237 (1 / 2) 2 2, riemannZeta₁ s ≠ 0 := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hs
    rcases eq_or_ne s 1 with rfl | hs1
    · simp
    · rw [riemannZeta₁_eq_mul_riemannZeta237 hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1) (h s h1 h2 h3 hs1)
  -- `ζ₁'/ζ₁` is continuous on the compact box
  have hcont : ContinuousOn (fun s : ℂ => deriv riemannZeta₁ s / riemannZeta₁ s)
      (box237 (1 / 2) 2 2) := by
    refine ContinuousOn.div ?_ ?_ hζ₁_ne
    · exact differentiable_riemannZeta₁.deriv.continuous.continuousOn
    · exact differentiable_riemannZeta₁.continuous.continuousOn
  -- hence bounded there
  obtain ⟨B, hB⟩ :=
    (isCompact_box237 (a := 1 / 2) (b := 2) (c := 2)).exists_bound_of_continuousOn hcont
  refine ⟨1, max B 0, by norm_num, le_max_right _ _, ?_⟩
  intro s him hs1 h12 h2
  have hs : s ∈ box237 (1 / 2) 2 2 := ⟨h12, h2, him⟩
  have hζ_ne : riemannZeta s ≠ 0 := h s h12 h2 him hs1
  have hζ₁_ne_s : riemannZeta₁ s ≠ 0 := hζ₁_ne s hs
  refine ⟨hζ_ne, ?_⟩
  rw [logDeriv_riemannZeta_eq_neg_inv_sub_add237 hs1 hζ₁_ne_s]
  calc ‖-(s - 1)⁻¹ + deriv riemannZeta₁ s / riemannZeta₁ s‖
      ≤ ‖-(s - 1)⁻¹‖ + ‖deriv riemannZeta₁ s / riemannZeta₁ s‖ := norm_add_le _ _
    _ = ‖(s - 1)⁻¹‖ + ‖deriv riemannZeta₁ s / riemannZeta₁ s‖ := by rw [norm_neg]
    _ ≤ ‖s - 1‖⁻¹ + max B 0 := by
        rw [norm_inv]
        exact add_le_add le_rfl ((hB s hs).trans (le_max_left _ _))
    _ = 1 / ‖s - 1‖ + max B 0 := by rw [one_div]

/-- **Corrected reduction (small strip).** For `c0 ≥ 1/2` the small strip
covers the whole Phase 178 box, so `SmallStripZeroFree200 c0` does give
`∃ Cpp Bs, SmallLogDerivHyp178 Cpp Bs`. This is the repaired form of the
`DISC_A_analytic.md` §5 proposal; `1/2 ≤ c0` is not known for the `c0` produced
by `exists_smallStripZeroFree200_small237`. -/
theorem exists_smallLogDerivHyp178_of_smallStrip237 {c0 : ℝ} (hc0 : 1 / 2 ≤ c0)
    (h : SmallStripZeroFree200 c0) : ∃ Cpp Bs : ℝ, SmallLogDerivHyp178 Cpp Bs :=
  exists_smallLogDeriv178_of_boxZeroFree237 fun s h1 h2 him hs1 =>
    h s him (by linarith) hs1

/-- **Corrected reduction (compact strip).** The full compact box
(`CompactStripZeroFree201`) does suffice: this is the form suggested by
`DISC_F_shortest_path.md` §4.4 ("the Phase 178 route therefore still needs the
full compact strip `CompactStripZeroFree201`, not just the small strip"). -/
theorem exists_smallLogDerivHyp178_of_compactStrip201 (h : CompactStripZeroFree201) :
    ∃ Cpp Bs : ℝ, SmallLogDerivHyp178 Cpp Bs := by
  obtain ⟨_m, _hm, hzf⟩ := h
  exact exists_smallLogDeriv178_of_boxZeroFree237 fun s h1 h2 him hs1 => hzf s him h1 h2

/-- **The exact relation at the boundary width.** At `c0 = 1/2` the small strip
and the Phase 178 compact input are equivalent:
`SmallStripZeroFree200 (1/2) ↔ ∃ Cpp Bs, SmallLogDerivHyp178 Cpp Bs`. -/
theorem smallStrip200_half_iff_exists_smallLogDeriv178 :
    SmallStripZeroFree200 (1 / 2) ↔ ∃ Cpp Bs : ℝ, SmallLogDerivHyp178 Cpp Bs := by
  constructor
  · intro h
    exact exists_smallLogDerivHyp178_of_smallStrip237 le_rfl h
  · rintro ⟨Cpp, Bs, h⟩
    exact smallStrip200_of_smallLogDeriv178 h le_rfl

end

end ProofGen.Erdos479
