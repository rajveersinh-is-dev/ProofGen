module

public import ProofGen.Erdos479.Phase200PsiRateWired
public import ProofGen.Erdos479.Phase235LogDeriv177
public import ProofGen.Erdos479.Phase195ZetaLogDeriv

/-!
# Phase 237: `SmallStripZeroFree200` at a small positive width

## Goal

`SmallStripZeroFree200 c0` (`Phase200PsiRateWired.lean:77`) is the compact-strip input of
the ψ-rate assembly: `ζ s ≠ 0` for `|Im s| ≤ 2`, `Re s ≥ 1 − c0`, `s ≠ 1`.  It was believed
to need rigorous first-zero numerics (`|Im ρ₁| ≈ 14.13`); the numerics matter only for
`c0` of order `1/2`.  This file proves it for *some* `c0 > 0`:

`exists_smallStripZeroFree200_small237 : ∃ c0, 0 < c0 ∧ SmallStripZeroFree200 c0`.

## Proof

`ζ₁ s = (s − 1)ζ s` (the entire `riemannZeta₁` of Mathlib's `ZetaAsymp.lean`) is `C¹`, hence
`K`-Lipschitz on the compact box `[1/2, 3/2] × [−5/2, 5/2]` (mean value theorem on a convex
set; `K` existential).  On the smaller box `[1, 3/2] × [−2, 2]` the norm `‖ζ₁‖` is continuous
and nowhere zero (`ζ z ≠ 0` for `Re z ≥ 1`, and `ζ₁ 1 = 1`), so by compactness there is
`m > 0` with `m ≤ ‖ζ₁ z‖` there.  For `|Im s| ≤ 2` and `1 − c0 ≤ Re s < 1`, the point
`a = s + (1 + δ − Re s)` (same imaginary part) has `Re a = 1 + δ`, `‖s − a‖ ≤ 2δ`, so

`‖ζ₁ s‖ ≥ ‖ζ₁ a‖ − K‖s − a‖ ≥ m − 2Kδ > 0` for `δ = min (1/2) (m / (4K + 2))`,

and `ζ s = ζ₁ s / (s − 1) ≠ 0` as `s ≠ 1`.  For `Re s ≥ 1`, Mathlib's
`riemannZeta_ne_zero_of_one_le_re` applies.

Remark on the route sketched in `research/wave2/DISC_A_analytic.md` §1: anchoring at
`1 + δ + it` with Phase 235's 3-4-1 lower bound `≍ δ^{3/4}` against a mean-value loss `≍ δ`
leaves a *lower* bound on `δ` (`δ ≳ M^{4/3}` for the derivative sup `M`) which need not be
`≤ 1/2`; the uniform compact lower bound `m` above is independent of `δ` and closes the
argument without numerics.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Filter Metric
open scoped Topology NNReal

noncomputable section

/-! ## 1. Boxes in `ℂ` -/

/-- The closed box `[a, b] × [-c, c]` of `ℂ` (as a set of complex numbers). -/
def box237 (a b c : ℝ) : Set ℂ := {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ |z.im| ≤ c}

/-- Membership form of `box237`: the box is the intersection of the preimages of
`[a, b]` and `[-c, c]` under `re` and `im`. -/
theorem box237_eq_inter237 {a b c : ℝ} :
    box237 a b c = Complex.reCLM ⁻¹' Set.Icc a b ∩ Complex.imCLM ⁻¹' Set.Icc (-c) c := by
  ext z
  simp only [box237, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc,
    Complex.reCLM_apply, Complex.imCLM_apply]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, abs_le.mp h3⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h2, abs_le.mpr ⟨h3, h4⟩⟩

theorem convex_box237 {a b c : ℝ} : Convex ℝ (box237 a b c) := by
  rw [box237_eq_inter237]
  exact ((convex_Icc a b).linear_preimage (Complex.reCLM : ℂ →ₗ[ℝ] ℝ)).inter
    ((convex_Icc (-c) c).linear_preimage (Complex.imCLM : ℂ →ₗ[ℝ] ℝ))

theorem isClosed_box237 {a b c : ℝ} : IsClosed (box237 a b c) := by
  rw [box237_eq_inter237]
  exact (isClosed_Icc.preimage Complex.reCLM.continuous).inter
    (isClosed_Icc.preimage Complex.imCLM.continuous)

theorem isBounded_box237 {a b c : ℝ} : Bornology.IsBounded (box237 a b c) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨max |a| |b| + c, ?_⟩
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ max |a| |b| + c := by
        have h1 : |z.re| ≤ max |a| |b| := by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hz.1],
            by linarith [le_abs_self b, le_max_right |a| |b|, hz.2.1]⟩
        linarith [hz.2.2]

theorem isCompact_box237 {a b c : ℝ} : IsCompact (box237 a b c) :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_box237, isBounded_box237⟩

/-! ## 2. `ζ₁ = (s - 1) ζ` -/

/-- Away from the pole, `riemannZeta₁` is `(s - 1) ζ s`. -/
theorem riemannZeta₁_eq_mul_riemannZeta237 {z : ℂ} (hz : z ≠ 1) :
    riemannZeta₁ z = (z - 1) * riemannZeta z := by
  rw [riemannZeta_eq_inv_sub_mul hz]
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  rw [← mul_assoc, mul_inv_cancel₀ hz1, one_mul]

/-! ## 3. Lipschitz constant of `ζ₁` on the box -/

/-- `ζ₁` is Lipschitz on `[1/2, 3/2] × [-5/2, 5/2]`: it is `C¹` (entire), and the box is
convex and compact. -/
theorem exists_lipschitzOnWith_riemannZeta₁237 :
    ∃ K : ℝ≥0, LipschitzOnWith K riemannZeta₁ (box237 (1 / 2) (3 / 2) (5 / 2)) := by
  have hCDℂ : ContDiffOn ℂ 1 riemannZeta₁ Set.univ :=
    differentiable_riemannZeta₁.differentiableOn.contDiffOn isOpen_univ
  have hCD : ContDiffOn ℝ 1 riemannZeta₁ (box237 (1 / 2) (3 / 2) (5 / 2)) :=
    (hCDℂ.mono (Set.subset_univ _)).restrict_scalars (𝕜 := ℝ)
  exact ContDiffOn.exists_lipschitzOnWith hCD one_ne_zero convex_box237 isCompact_box237

/-! ## 4. Uniform lower bound for `‖ζ₁‖` on the anchor box -/

/-- `‖ζ₁‖` has a positive minimum on `[1, 3/2] × [-2, 2]`: `ζ₁` is continuous and nonzero
there (`ζ z ≠ 0` for `Re z ≥ 1`, and `ζ₁ 1 = 1`), and the box is compact. -/
theorem exists_pos_le_norm_riemannZeta₁237 :
    ∃ m : ℝ, 0 < m ∧
      ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 3 / 2 → |z.im| ≤ 2 → m ≤ ‖riemannZeta₁ z‖ := by
  have hne : (box237 1 (3 / 2) 2).Nonempty :=
    ⟨1, by simp only [box237, Set.mem_ofPred_eq]; norm_num⟩
  have hcont : ContinuousOn (fun z : ℂ => ‖riemannZeta₁ z‖) (box237 1 (3 / 2) 2) :=
    differentiable_riemannZeta₁.continuous.norm.continuousOn
  obtain ⟨x₀, hx₀, hmin⟩ :=
    (isCompact_box237 (a := 1) (b := 3 / 2) (c := 2)).exists_isMinOn hne hcont
  have hmem : 1 ≤ x₀.re ∧ x₀.re ≤ 3 / 2 ∧ |x₀.im| ≤ 2 := hx₀
  refine ⟨‖riemannZeta₁ x₀‖, ?_, ?_⟩
  · have hne0 : riemannZeta₁ x₀ ≠ 0 := by
      rcases eq_or_ne x₀ 1 with rfl | h
      · simp
      · rw [riemannZeta₁_eq_mul_riemannZeta237 h]
        exact mul_ne_zero (sub_ne_zero.mpr h) (riemannZeta_ne_zero_of_one_le_re hmem.1)
    exact norm_pos_iff.mpr hne0
  · intro z h1 h2 h3
    exact hmin ⟨h1, h2, h3⟩

/-! ## 5. The strip from the Lipschitz constant and the anchor lower bound -/

/-- If `ζ₁` is `K`-Lipschitz on the box and `‖ζ₁‖ ≥ m` on the anchor box, then `ζ` is
zero-free on `|Im s| ≤ 2`, `Re s ≥ 1 − δ` for every `δ ∈ (0, 1/2]` with `δ ≤ m/(4K+2)`. -/
theorem smallStripZeroFree200_of_lipschitz237 {K m δ : ℝ} (hK0 : 0 ≤ K) (hm0 : 0 < m)
    (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hδm : δ ≤ m / (4 * K + 2))
    (hlip : ∀ x ∈ box237 (1 / 2) (3 / 2) (5 / 2), ∀ y ∈ box237 (1 / 2) (3 / 2) (5 / 2),
      ‖riemannZeta₁ x - riemannZeta₁ y‖ ≤ K * ‖x - y‖)
    (hmin : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 3 / 2 → |z.im| ≤ 2 → m ≤ ‖riemannZeta₁ z‖) :
    SmallStripZeroFree200 δ := by
  intro s him hre hs1
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1
  intro hζ
  have h1' : s.re < 1 := lt_of_not_ge h1
  have hs_mem : s ∈ box237 (1 / 2) (3 / 2) (5 / 2) :=
    ⟨by linarith, by linarith, by linarith⟩
  -- anchor at the same imaginary part, on the line `Re = 1 + δ`
  set a : ℂ := s + ((1 + δ - s.re : ℝ) : ℂ) with ha
  have ha_re : a.re = 1 + δ := by simp [ha]
  have ha_im : a.im = s.im := by simp [ha]
  have ha_mem : a ∈ box237 (1 / 2) (3 / 2) (5 / 2) :=
    ⟨by rw [ha_re]; linarith, by rw [ha_re]; linarith, by rw [ha_im]; linarith⟩
  have hm_a : m ≤ ‖riemannZeta₁ a‖ :=
    hmin a (by rw [ha_re]; linarith) (by rw [ha_re]; linarith) (by rw [ha_im]; exact him)
  have hlip' : ‖riemannZeta₁ s - riemannZeta₁ a‖ ≤ K * ‖s - a‖ := hlip s hs_mem a ha_mem
  have hdist : ‖s - a‖ ≤ 2 * δ := by
    have hsa : s - a = -(((1 + δ - s.re : ℝ)) : ℂ) := by
      rw [ha]
      ring
    rw [hsa, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hζ₁s : riemannZeta₁ s = 0 := by
    rw [riemannZeta₁_eq_mul_riemannZeta237 hs1, hζ, mul_zero]
  have hbound : m ≤ ‖riemannZeta₁ s‖ + K * (2 * δ) := by
    calc m ≤ ‖riemannZeta₁ a‖ := hm_a
      _ ≤ ‖riemannZeta₁ s‖ + ‖riemannZeta₁ s - riemannZeta₁ a‖ := by
          have h := norm_add_le (riemannZeta₁ a - riemannZeta₁ s) (riemannZeta₁ s)
          rw [sub_add_cancel, norm_sub_rev] at h
          linarith
      _ ≤ ‖riemannZeta₁ s‖ + K * ‖s - a‖ := by
          have h := mul_le_mul_of_nonneg_left hlip' hK0
          linarith
      _ ≤ ‖riemannZeta₁ s‖ + K * (2 * δ) := by
          have h := mul_le_mul_of_nonneg_left hdist hK0
          linarith
  have h2Kδ : K * (2 * δ) < m := by
    have hden : (0 : ℝ) < 4 * K + 2 := by linarith
    have hA : K * (2 * δ) ≤ K * (2 * (m / (4 * K + 2))) := by
      refine mul_le_mul_of_nonneg_left ?_ hK0
      linarith
    have hB : K * (2 * (m / (4 * K + 2))) < m := by
      have heq : K * (2 * (m / (4 * K + 2))) = m * (2 * K / (4 * K + 2)) := by ring
      rw [heq]
      have h3 : 2 * K / (4 * K + 2) < 1 := by
        rw [div_lt_one hden]
        linarith
      calc m * (2 * K / (4 * K + 2)) < m * 1 := mul_lt_mul_of_pos_left h3 hm0
        _ = m := mul_one m
    linarith
  rw [hζ₁s, norm_zero] at hbound
  linarith

/-! ## 6. The headline -/

/-- **`SmallStripZeroFree200` holds at some `c0 > 0`** (no first-zero numerics needed):
`c0 = min (1/2) (m/(4K+2))` with `K` a Lipschitz constant of `ζ₁` on the box and `m` the
minimum of `‖ζ₁‖` on the anchor box. -/
theorem exists_smallStripZeroFree200_small237 :
    ∃ c0 : ℝ, 0 < c0 ∧ SmallStripZeroFree200 c0 := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_riemannZeta₁237
  obtain ⟨m, hm0, hmin⟩ := exists_pos_le_norm_riemannZeta₁237
  have hlip : ∀ x ∈ box237 (1 / 2) (3 / 2) (5 / 2), ∀ y ∈ box237 (1 / 2) (3 / 2) (5 / 2),
      ‖riemannZeta₁ x - riemannZeta₁ y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    have h := hK hx hy
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal (p := K)] at h
    rw [← ENNReal.ofReal_mul K.coe_nonneg] at h
    have h2 :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.coe_nonneg dist_nonneg)).mp h
    simpa [dist_eq_norm] using h2
  have hden : (0 : ℝ) < 4 * (K : ℝ) + 2 := by linarith [K.coe_nonneg]
  refine ⟨min (1 / 2) (m / (4 * (K : ℝ) + 2)), ?_, ?_⟩
  · exact lt_min (by norm_num) (div_pos hm0 hden)
  · exact smallStripZeroFree200_of_lipschitz237 K.coe_nonneg hm0 (lt_min (by norm_num)
      (div_pos hm0 hden)) (min_le_left _ _) (min_le_right _ _) hlip hmin

end

end ProofGen.Erdos479
