module

public import ProofGen.Erdos479.Phase235HorizontalEdge
public import ProofGen.Erdos479.Phase235LogDeriv177
public import ProofGen.Erdos479.Phase182Isolation
public import ProofGen.Erdos479.Phase150MertensRate
public import ProofGen.Erdos479.Phase153MiddleStrip

/-!
# Phase 237: one-step Borel–Carathéodory for the horizontal edge

## Goal

`HorizontalEdgeBoundGoodHeight235 Ch` (`Phase235HorizontalEdge.lean:395`) is the
corrected horizontal-edge input: at a good height `T' ∈ [T, 2T]` (distance
`≥ goodHeightConst235 / log (T+2)` from every zero height), the log-derivative of
`ζ` is `≤ Ch·(log (T+2))²` on `Re ∈ [1/2, 2]`.  The plan is
`research/wave2/DISC_A_analytic.md` §2 ("One-step Borel–Carathéodory horizontal
edge", class 1, difficulty 3–4): the distance from any point of the strip to a
suitable anchor on `Re ≥ 1` is `O(1/log T)`, the same order as the zero-free
disc radius, so *one* BC step replaces the `O(log T)`-disc chain.

## What is proved here (unconditional)

* `exists_good_height235_explicit`: the good height of Phase 235 with the
  explicit constant `goodHeightConst235` (Phase 235 states the selection with
  an existentially quantified `c₁`; the definition of
  `HorizontalEdgeBoundGoodHeight235` uses the explicit constant).
* `exists_zero190_of_riemannZeta_eq_zero237`: a zero of `ζ` with `|Im| ≥ 1`
  is a nontrivial zero (`Zero190`).
* `norm_logDeriv_le_of_ball237` (BC step): if `ζ` is differentiable and
  zero-free on `ball c R`, `ζ c ≠ 0`, `log ‖ζ‖ ≤ U` there and `V ≤ log ‖ζ c‖`,
  then `‖ζ'/ζ s‖ ≤ 8(U - V + 1)/R` for `s ∈ ball c (R/4)`.  This is the
  Borel–Carathéodory log-derivative tool `norm_logDeriv_le_of_zeroFree`
  (Phase 182) applied to the normalized function `ζ/ζ c`.
* `exists_horizontalEdgeBoundNearOne237`: the one-step bound on the part of the
  strip reachable from the anchor `1 + δ + iT'` without any strip lower bound,
  namely `1 - min (1/64) (c₁/(64 log (T+2))) ≤ σ ≤ 2` (with
  `c₁ = goodHeightConst235`).  The anchor lies within `R/4` of `s = σ + iT'`
  (`R = min (1/4) (c₁/(2 log (T+2))))`, the disc `ball c₁ R` is zero-free by the
  good height, `log ‖ζ‖ ≤ U = O(log T)` on it (Phase 153/235 upper bounds), and
  the 3-4-1 inequality gives `log ‖ζ c₁‖ ≥ -O(log T)` since `δ ≥ δmin ≍ 1/log T`
  (Phase 235's lower bound at `1 + δ`).  The rest of the strip is what
  `StripLogLowerGoodHeight237` supplies.

## The missing link: `StripLogLowerGoodHeight237`

To finish `exists_horizontalEdgeBoundGoodHeight237` one BC step at the point
`s = σ + iT'` itself is enough (the disc of radius `R = min (1/4) (c/(2 log))`
around `s` is zero-free at a good height for *every* `σ ∈ [1/2, 2]`, and the
upper bound `log ‖ζ‖ ≤ O(log T)` on that disc is Phase 153/235), **provided**
a lower bound `log ‖ζ s‖ ≥ -A·log (T+2)` is available on the whole strip.
Such a bound is a standard consequence of Jensen's formula together with a
*local* zero count, and it is exactly what the tree does not have: the local
zero count input `LocalZeroCountHyp182` is refuted (`Phase183PartialFractions`)
and its consistent replacement `LocalZeroCountHyp184` is a named open input,
while the only unconditional strip lower bound
(`exists_riemannZeta_pow_four_ge_strip160`) lives in the narrow strip
`1 - width159 ≤ Re ≤ 2` with `width159 ≍ |Im|^{-5/8}/log`.

The exact missing statement is recorded as the **named Prop**
`StripLogLowerGoodHeight237` (a `def`, not an axiom), and the implication
`StripLogLowerGoodHeight237 → ∃ Ch, 0 ≤ Ch ∧ HorizontalEdgeBoundGoodHeight235 Ch`
is proved: `exists_horizontalEdgeBoundGoodHeight237_of_stripLogLower`.  The
unconditional target `exists_horizontalEdgeBoundGoodHeight237` is **not**
proved here; it is reduced to that single Prop.

A disc chain is *not* a substitute: each BC step loses a factor `3` in the
lower bound (`M ↦ 3M + 2U`), so `O(log T)` steps give `M = exp(O(log T))`, not
`O(log T)`; the `log²` exponent of the target needs the one-shot lower bound.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Metric
open scoped Topology

noncomputable section

set_option maxHeartbeats 1000000

/-! ## 1. The good height with the explicit constant -/

/-- **Good height, explicit constant.** For `T ≥ 3` there is `T' ∈ [T, 2T]` at
distance `≥ goodHeightConst235/log (T+2)` from the imaginary part of every
nontrivial zero of `ζ`.  This is Phase 235's selection
(`exists_height_avoiding235` + `count_mul_epsilon235_lt`) with the constant
`c₁` of `exists_good_height235` pinned to its definition `goodHeightConst235`. -/
theorem exists_good_height235_explicit {T : ℝ} (hT : 3 ≤ T) :
    ∃ T' : ℝ, T ≤ T' ∧ T' ≤ 2 * T ∧
      ∀ ρ : Zero190, goodHeightConst235 / Real.log (T + 2) ≤ |T' - ((ρ : ℂ).im)| := by
  have hsmall : ENNReal.ofReal ((zeroCount182 (2 * T + 1) : ℝ) * (2 * epsilon235 T)) <
      ENNReal.ofReal T := by
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith : (0 : ℝ) < T)]
    exact count_mul_epsilon235_lt T hT
  obtain ⟨T', hT', hgood⟩ := exists_height_avoiding235 T (epsilon235 T)
    (epsilon235_pos hT).le (epsilon235_le_one hT) hsmall
  refine ⟨T', hT'.1, hT'.2, fun ρ => ?_⟩
  have h := hgood ρ
  rwa [epsilon235] at h

/-! ## 2. Zeros of `ζ` off the real axis are nontrivial -/

/-- A zero of `ζ` with `|Im| ≥ 1` is a nontrivial zero: `Re z > 0` (the trivial
zeros `-2(n+1)` are real) and `Re z < 1` (`ζ` has no zeros on `Re ≥ 1`). -/
theorem exists_zero190_of_riemannZeta_eq_zero237 {z : ℂ} (hz0 : riemannZeta z = 0)
    (him : 1 ≤ |z.im|) : ∃ ρ : Zero190, (ρ : ℂ) = z := by
  have hzre0 : 0 < z.re := by
    by_contra h
    push Not at h
    obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos h).mp hz0
    have him0 : z.im = 0 := by rw [hn]; simp
    rw [him0] at him
    norm_num at him
  have hzre1 : z.re < 1 := by
    by_contra h
    push Not at h
    exact riemannZeta_ne_zero_of_one_le_re h hz0
  exact ⟨⟨z, hzre0, hzre1, hz0⟩, rfl⟩

/-! ## 3. Borel–Carathéodory step for `ζ'/ζ` on a zero-free disc -/

/-- **BC step for `ζ'/ζ` on a zero-free disc.**  If `ζ` is differentiable and
zero-free on `ball c R`, `ζ c ≠ 0`, `log ‖ζ z‖ ≤ U` on that ball and
`V ≤ log ‖ζ c‖`, then for `s ∈ ball c (R/4)`,

  `‖ζ'/ζ s‖ ≤ 8·(U - V + 1)/R`.

Proof: apply `norm_logDeriv_le_of_zeroFree` (Phase 182) to `g = ζ / ζ c`
(which satisfies `g c = 1`, is zero-free, and has `log ‖g‖ ≤ U - V + 1` on the
disc), and note `logDeriv g = logDeriv ζ`. -/
theorem norm_logDeriv_le_of_ball237 {c s : ℂ} {R U V : ℝ}
    (hR : 0 < R) (hs1 : s ≠ 1)
    (hdiff : DifferentiableOn ℂ riemannZeta (Metric.ball c R))
    (hne : ∀ z ∈ Metric.ball c R, riemannZeta z ≠ 0)
    (hc0 : riemannZeta c ≠ 0)
    (hU : ∀ z ∈ Metric.ball c R, Real.log ‖riemannZeta z‖ ≤ U)
    (hV : V ≤ Real.log ‖riemannZeta c‖)
    (hs : s ∈ Metric.ball c (R / 4)) :
    ‖logDeriv riemannZeta s‖ ≤ 8 * (U - V + 1) / R := by
  have hcmem : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hζs : riemannZeta s ≠ 0 :=
    hne s (Metric.ball_subset_ball (by linarith : R / 4 ≤ R) hs)
  -- the pointwise bound at the centre forces `0 ≤ U - V`
  have hUV : (0 : ℝ) ≤ U - V := by
    have h1 : Real.log ‖riemannZeta c‖ ≤ U := hU c hcmem
    linarith
  have hM : (0 : ℝ) < U - V + 1 := by linarith
  have hg : DifferentiableOn ℂ (fun z => riemannZeta z / riemannZeta c)
      (Metric.ball c R) := hdiff.div_const _
  have hg_ne : ∀ z ∈ Metric.ball c R, riemannZeta z / riemannZeta c ≠ 0 :=
    fun z hz => div_ne_zero (hne z hz) hc0
  have hg_c : riemannZeta c / riemannZeta c = 1 := div_self hc0
  have hg_bound : ∀ z ∈ Metric.ball c R,
      Real.log ‖riemannZeta z / riemannZeta c‖ ≤ U - V + 1 := by
    intro z hz
    have hz0 : riemannZeta z ≠ 0 := hne z hz
    have h1 : Real.log ‖riemannZeta z / riemannZeta c‖
        = Real.log ‖riemannZeta z‖ - Real.log ‖riemannZeta c‖ := by
      rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hz0) (norm_ne_zero_iff.mpr hc0)]
    have h2 : Real.log ‖riemannZeta z‖ ≤ U := hU z hz
    have h3 : Real.log ‖riemannZeta c‖ ≥ V := hV
    rw [h1]
    linarith
  have hmain := norm_logDeriv_le_of_zeroFree hR hM hg hg_ne hg_c hg_bound s hs
  have hlog : logDeriv (fun z => riemannZeta z / riemannZeta c) s = logDeriv riemannZeta s := by
    have hd : deriv (fun z : ℂ => riemannZeta z / riemannZeta c) s
        = deriv riemannZeta s / riemannZeta c := by
      have h1 : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
        (differentiableAt_riemannZeta hs1).hasDerivAt
      exact (h1.div_const (riemannZeta c)).deriv
    rw [logDeriv_apply, logDeriv_apply, hd]
    field_simp
  rwa [hlog] at hmain

/-! ## 4. The one-step bound in the range reachable from the anchor `1 + δ` -/

/-- **One-step BC bound, unconditional part.**  There is `Ch ≥ 0` such that for
every `T ≥ 3`, at a good height `T' ∈ [T, 2T]`, for every `σ` with
`1 - min (1/64) (c₁/(64·log (T+2))) ≤ σ ≤ 2` we have
`‖ζ'/ζ (σ + iT')‖ ≤ Ch·(log (T+2))²`.

This is the part of `HorizontalEdgeBoundGoodHeight235` that one BC step reaches.
The anchor is `c₁ = 1 + δ + iT'` with `δ = max δmin |σ-1|`,
`δmin = min (1/64) (c₁/(64L))`: it lies within `R/4` of `s = σ+iT'`
(`R = min (1/4) (c₁/(2L))`), the disc `ball c₁ R` is zero-free by the good
height, `log ‖ζ‖ ≤ U = O(L)` on it (Phase 153/235 upper bounds), and the 3-4-1
inequality gives `log ‖ζ c₁‖ ≥ -O(L)` since `δ ≥ δmin ≍ 1/L`.  The remaining
range `σ < 1 - O(1/L)` is exactly what `StripLogLowerGoodHeight237` supplies. -/
theorem exists_horizontalEdgeBoundNearOne237 :
    ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ T : ℝ, 3 ≤ T →
      ∃ T' : ℝ, T ≤ T' ∧ T' ≤ 2 * T ∧
        (∀ ρ : Zero190, goodHeightConst235 / Real.log (T + 2) ≤ |T' - ((ρ : ℂ).im)|) ∧
        ∀ σ : ℝ,
          1 - min (1 / 64) (goodHeightConst235 / (64 * Real.log (T + 2))) ≤ σ →
          σ ≤ 2 →
          ‖logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * Complex.I)‖
            ≤ Ch * (Real.log (T + 2)) ^ 2 := by
  obtain ⟨Cup, hCup, hUp⟩ := exists_norm_riemannZeta_le_ball235
  obtain ⟨Clo, hClo, hLo⟩ := exists_riemannZeta_pow_four_lower_at_one_add235
  set K : ℝ := max (Real.log Cup) 0 + |Real.log Clo| + |Real.log goodHeightConst235| + 100
    with hKdef
  have hKpos : 0 < K := by
    have h1 : (0 : ℝ) ≤ max (Real.log Cup) 0 := le_max_right _ _
    have h2 : (0 : ℝ) ≤ |Real.log Clo| := abs_nonneg _
    have h3 : (0 : ℝ) ≤ |Real.log goodHeightConst235| := abs_nonneg _
    rw [hKdef]
    linarith
  set Ch : ℝ := 16 * K * (4 + 2 / goodHeightConst235) with hChdef
  have hChpos : 0 < Ch := by
    rw [hChdef]
    have h4 : (0 : ℝ) < 4 + 2 / goodHeightConst235 := by
      have h1 : (0 : ℝ) < 2 / goodHeightConst235 :=
        div_pos (by norm_num) goodHeightConst235_pos
      linarith
    exact mul_pos (mul_pos (by norm_num) hKpos) h4
  refine ⟨Ch, hChpos.le, ?_⟩
  intro T hT
  set L : ℝ := Real.log (T + 2) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < T + 2)]
    linarith [Real.exp_one_lt_three]
  have hLpos : 0 < L := by linarith
  obtain ⟨T', hT'1, hT'2, hgood⟩ := exists_good_height235_explicit hT
  have hT'3 : 3 ≤ T' := le_trans hT hT'1
  have hT'abs : 2 ≤ |T'| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hT'bound : |T'| + 2 ≤ 2 * (T + 2) := by
    have h3 : |T'| ≤ 2 * T := by
      rw [abs_of_nonneg (by linarith)]
      exact hT'2
    linarith
  refine ⟨T', hT'1, hT'2, hgood, ?_⟩
  intro σ hσ hσ2
  -- parameters
  set δmin : ℝ := min (1 / 64) (goodHeightConst235 / (64 * L)) with hδmindef
  have hδminpos : 0 < δmin := by
    rw [hδmindef]
    exact lt_min (by norm_num) (div_pos goodHeightConst235_pos (by positivity))
  have hδmin1 : δmin ≤ 1 / 64 := by rw [hδmindef]; exact min_le_left _ _
  have hδminr : δmin ≤ goodHeightConst235 / (64 * L) := by
    rw [hδmindef]; exact min_le_right _ _
  have hσδ : |σ - 1| ≤ δmin ∨ 1 ≤ σ := by
    rcases le_or_gt σ 1 with h | h
    · left
      rw [abs_of_nonpos (by linarith)]
      have h0 : 1 - δmin ≤ σ := hσ
      linarith
    · right
      linarith
  set δ : ℝ := max δmin |σ - 1| with hδdef
  have hδpos : 0 < δ := lt_of_lt_of_le hδminpos (le_max_left _ _)
  have hδminle : δmin ≤ δ := le_max_left _ _
  have hδ1 : δ ≤ 1 := by
    rw [hδdef]
    apply max_le
    · linarith [hδmin1]
    · rcases hσδ with h | h
      · linarith
      · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ σ - 1)]
        linarith
  set c1 : ℂ := ((1 + δ : ℝ) : ℂ) + Complex.I * (T' : ℂ) with hc1def
  have hc1re : c1.re = 1 + δ := by rw [hc1def]; simp
  have hc1im : c1.im = T' := by rw [hc1def]; simp
  set R : ℝ := min (1 / 4) (goodHeightConst235 / (2 * L)) with hRdef
  have hRpos : 0 < R := by
    rw [hRdef]
    exact lt_min (by norm_num) (div_pos goodHeightConst235_pos (by positivity))
  have hR4 : R ≤ 1 / 4 := by rw [hRdef]; exact min_le_left _ _
  have hRr : R ≤ goodHeightConst235 / (2 * L) := by rw [hRdef]; exact min_le_right _ _
  have hR4eq : R / 4 = min (1 / 16) (goodHeightConst235 / (8 * L)) := by
    rw [hRdef]
    rcases le_total (1 / 4 : ℝ) (goodHeightConst235 / (2 * L)) with h | h
    · have h' : (1 : ℝ) / 16 ≤ goodHeightConst235 / (8 * L) := by
        rw [show goodHeightConst235 / (8 * L) = (goodHeightConst235 / (2 * L)) / 4 by ring,
          show (1 : ℝ) / 16 = (1 / 4) / 4 by norm_num]
        exact div_le_div_of_nonneg_right h (by norm_num)
      rw [min_eq_left h, min_eq_left h']
      norm_num
    · have h' : goodHeightConst235 / (8 * L) ≤ 1 / 16 := by
        rw [show goodHeightConst235 / (8 * L) = (goodHeightConst235 / (2 * L)) / 4 by ring,
          show (1 : ℝ) / 16 = (1 / 4) / 4 by norm_num]
        exact div_le_div_of_nonneg_right h (by norm_num)
      rw [min_eq_right h, min_eq_right h']
      ring
  have h2δ : 2 * δmin < R / 4 := by
    rw [hR4eq]
    apply lt_min
    · linarith [hδmin1]
    · have h4 : 2 * (goodHeightConst235 / (64 * L)) < goodHeightConst235 / (8 * L) := by
        rw [show 2 * (goodHeightConst235 / (64 * L)) = goodHeightConst235 / (32 * L) by ring]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [goodHeightConst235_pos, hLpos]
      linarith [hδminr]
  -- the point
  set s : ℂ := (σ : ℂ) + (T' : ℂ) * Complex.I with hsdef
  have hsre : s.re = σ := by rw [hsdef]; simp
  have hsim : s.im = T' := by rw [hsdef]; simp
  have hs1 : s ≠ 1 := by
    intro h
    have h1 : s.im = 0 := by rw [h]; simp
    rw [hsim] at h1
    linarith
  -- distance from `s` to the anchor
  have hsub : s - c1 = ((σ - 1 - δ : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.sub_re, hc1re, hsre, Complex.ofReal_re]; ring
    · rw [Complex.sub_im, hc1im, hsim, Complex.ofReal_im]; simp
  have hdist_abs : ‖s - c1‖ = |σ - 1 - δ| := by
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  have hdist_le : ‖s - c1‖ < R / 4 := by
    rw [hdist_abs]
    rcases hσδ with h | h
    · -- `|σ - 1| ≤ δmin`, hence `δ = δmin`
      have hδeq : δ = δmin := by rw [hδdef]; exact max_eq_left h
      rw [hδeq]
      have h3 : σ - 1 - δmin ≤ 0 := by linarith [(abs_le.mp h).2]
      rw [abs_of_nonpos h3]
      linarith [(abs_le.mp h).1, h2δ]
    · -- `1 ≤ σ`
      have hδeq : δ = max δmin (σ - 1) := by
        rw [hδdef, abs_of_nonneg (by linarith : (0 : ℝ) ≤ σ - 1)]
      rw [hδeq]
      rcases le_or_gt δmin (σ - 1) with h5 | h5
      · rw [max_eq_right h5]
        have h6 : σ - 1 - (σ - 1) = 0 := by ring
        rw [h6, abs_zero]
        linarith [hRpos]
      · rw [max_eq_left h5.le]
        have h3 : σ - 1 - δmin ≤ 0 := by linarith
        rw [abs_of_nonpos h3]
        linarith [h2δ]
  -- geometry of the disc around the anchor
  have hz_aux : ∀ z ∈ Metric.ball c1 R, ‖z - c1‖ < R ∧ 3 / 4 ≤ z.re ∧ z.re ≤ 9 / 4 ∧
      1 ≤ |z.im| ∧ |z.im| ≤ |T'| + R := by
    intro z hz
    have hzR : ‖z - c1‖ < R := by
      have h := hz
      rw [Metric.mem_ball, dist_eq_norm] at h
      exact h
    have hre_abs : |z.re - c1.re| ≤ ‖z - c1‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - c1)
    have him_abs : |z.im - c1.im| ≤ ‖z - c1‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - c1)
    have hre1 : 3 / 4 ≤ z.re := by
      have h1 := (abs_le.mp hre_abs).1
      rw [hc1re] at h1
      linarith [hR4, hδpos]
    have hre2 : z.re ≤ 9 / 4 := by
      have h1 := (abs_le.mp hre_abs).2
      rw [hc1re] at h1
      linarith [hR4, hδ1]
    have him1 : 1 ≤ |z.im| := by
      have h1 : |T'| ≤ |z.im| + ‖z - c1‖ := by
        calc |T'| = |c1.im| := by rw [hc1im]
          _ = |z.im + (c1.im - z.im)| := by
              congr 1
              ring
          _ ≤ |z.im| + |c1.im - z.im| := abs_add_le _ _
          _ = |z.im| + |z.im - c1.im| := by rw [abs_sub_comm]
          _ ≤ |z.im| + ‖z - c1‖ := by linarith [him_abs]
      linarith [hT'3, hR4]
    have him2 : |z.im| ≤ |T'| + R := by
      have h1 : |z.im| ≤ |T'| + ‖z - c1‖ := by
        calc |z.im| = |T' + (z.im - T')| := by
              congr 1
              ring
          _ ≤ |T'| + |z.im - T'| := abs_add_le _ _
          _ = |T'| + |z.im - c1.im| := by rw [hc1im]
          _ ≤ |T'| + ‖z - c1‖ := by linarith [him_abs]
      linarith [hzR.le]
    exact ⟨hzR, hre1, hre2, him1, him2⟩
  -- differentiability on the disc
  have hdiff : DifferentiableOn ℂ riemannZeta (Metric.ball c1 R) := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      have h2 := (hz_aux z hz).2.2.2.1
      rw [h] at h2
      norm_num at h2
    exact (differentiableAt_riemannZeta hz1).differentiableWithinAt
  -- zero-freeness on the disc (separation at `s` + triangle inequality)
  have hne : ∀ z ∈ Metric.ball c1 R, riemannZeta z ≠ 0 := by
    intro z hz hz0
    have hzR : ‖c1 - z‖ < R := by
      have h := (hz_aux z hz).1
      rwa [norm_sub_rev] at h
    obtain ⟨ρ, hρ⟩ := exists_zero190_of_riemannZeta_eq_zero237 hz0 (hz_aux z hz).2.2.2.1
    have hsep : goodHeightConst235 / L ≤ |T' - z.im| := by
      have h1 := hgood ρ
      rwa [hρ] at h1
    have htri : |T' - z.im| ≤ ‖s - z‖ := by
      calc |T' - z.im| = |(s - z).im| := by
            rw [Complex.sub_im, hsim]
        _ ≤ ‖s - z‖ := Complex.abs_im_le_norm _
    have htri2 : ‖s - z‖ ≤ ‖s - c1‖ + ‖c1 - z‖ := by
      calc ‖s - z‖ = ‖(s - c1) + (c1 - z)‖ := by ring_nf
        _ ≤ ‖s - c1‖ + ‖c1 - z‖ := norm_add_le _ _
    have hlt : ‖s - z‖ < goodHeightConst235 / L := by
      have h2 : R / 4 + R ≤ goodHeightConst235 / L := by
        have h3 : R ≤ goodHeightConst235 / (2 * L) := hRr
        have h4 : R / 4 ≤ goodHeightConst235 / (8 * L) := by
          rw [hR4eq]
          exact min_le_right _ _
        have h5 : goodHeightConst235 / (8 * L) + goodHeightConst235 / (2 * L)
            = 5 * goodHeightConst235 / (8 * L) := by ring
        have h6 : 5 * goodHeightConst235 / (8 * L) ≤ goodHeightConst235 / L := by
          rw [div_le_div_iff₀ (by positivity) hLpos]
          nlinarith [goodHeightConst235_pos]
        linarith
      linarith [hdist_le, hzR.le, h2]
    linarith
  -- upper bound on the disc
  set U : ℝ := max (Real.log Cup) 0 + 6 * (L + 2) + 40 with hUdef
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog_le : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → Real.log x ≤ max 0 (Real.log y) := by
    intro x y hx0 hxy
    rcases eq_or_lt_of_le hx0 with h | h
    · rw [← h, Real.log_zero]
      exact le_max_left _ _
    · exact (Real.log_le_log h hxy).trans (le_max_right _ _)
  have hzsize : ∀ z ∈ Metric.ball c1 R, ‖z‖ + 2 ≤ 2 * (|T'| + 2) ∧
      |z.im| + 2 ≤ 2 * (|T'| + 2) := by
    intro z hz
    have hzR : ‖z - c1‖ < R := (hz_aux z hz).1
    have hnorm_c : ‖c1‖ ≤ |T'| + 2 := by
      have h1 : ‖c1‖ ≤ 1 + δ + |T'| := by
        rw [hc1def]
        calc ‖((1 + δ : ℝ) : ℂ) + Complex.I * (T' : ℂ)‖
            ≤ ‖((1 + δ : ℝ) : ℂ)‖ + ‖Complex.I * (T' : ℂ)‖ := norm_add_le _ _
          _ = 1 + δ + |T'| := by
              rw [Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (by linarith : (0 : ℝ) < 1 + δ), Complex.norm_mul,
                Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (by linarith : (0 : ℝ) ≤ T')]
      linarith
    constructor
    · have h1 : ‖z‖ ≤ ‖c1‖ + R := by
        calc ‖z‖ = ‖c1 + (z - c1)‖ := by ring_nf
          _ ≤ ‖c1‖ + ‖z - c1‖ := norm_add_le _ _
          _ ≤ ‖c1‖ + R := by linarith [hzR.le]
      linarith
    · have h1 : |z.im| ≤ |T'| + R := (hz_aux z hz).2.2.2.2
      linarith
  have hlogim : ∀ z ∈ Metric.ball c1 R, Real.log (|z.im| + 2) ≤ L + 2 := by
    intro z hz
    have h5 : |z.im| + 2 ≤ 4 * (T + 2) := by
      have h1 := (hzsize z hz).2
      linarith
    have h1 : Real.log (|z.im| + 2) ≤ Real.log (4 * (T + 2)) :=
      Real.log_le_log (by positivity) h5
    rw [Real.log_mul (by norm_num) (by linarith), ← hLdef] at h1
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith
    linarith
  have hlogz : ∀ z ∈ Metric.ball c1 R, Real.log (‖z‖ + 2) ≤ L + 2 := by
    intro z hz
    have h5 : ‖z‖ + 2 ≤ 4 * (T + 2) := by
      have h1 := (hzsize z hz).1
      linarith
    have h1 : Real.log (‖z‖ + 2) ≤ Real.log (4 * (T + 2)) :=
      Real.log_le_log (by positivity) h5
    rw [Real.log_mul (by norm_num) (by linarith), ← hLdef] at h1
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith
    linarith
  have hUbound : ∀ z ∈ Metric.ball c1 R, Real.log ‖riemannZeta z‖ ≤ U := by
    intro z hz
    obtain ⟨-, hre1, hre2, him1, him2⟩ := hz_aux z hz
    rcases le_or_gt z.re (1 / 2) with hhalf | hhalf
    · have hzre0 : 0 < z.re := by linarith
      have hp := norm_riemannZeta_le_of_eta hzre0 hhalf
      have hlog : Real.log ‖riemannZeta z‖ ≤ max 0 (Real.log (30 * (1 + ‖z‖ ^ 2))) :=
        hlog_le (norm_nonneg _) hp
      have h2 : max 0 (Real.log (30 * (1 + ‖z‖ ^ 2))) ≤ U := by
        have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
        have hsq : 1 + ‖z‖ ^ 2 ≤ (‖z‖ + 2) ^ 2 := by nlinarith [norm_nonneg z]
        have h3 : Real.log (30 * (1 + ‖z‖ ^ 2)) ≤ Real.log 30 + 2 * (L + 2) := by
          rw [Real.log_mul (by norm_num) hpos.ne']
          have h4 : Real.log (1 + ‖z‖ ^ 2) ≤ Real.log ((‖z‖ + 2) ^ 2) :=
            Real.log_le_log hpos hsq
          rw [Real.log_pow] at h4
          push_cast at h4
          linarith [hlogz z hz]
        have h6 : Real.log 30 + 2 * (L + 2) ≤ U := by
          have h7 : Real.log 30 ≤ 30 := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 30 by norm_num)
            linarith
          rw [hUdef]
          linarith [le_max_right (Real.log Cup) 0]
        rw [max_le_iff]
        exact ⟨by rw [hUdef]; linarith [le_max_right (Real.log Cup) 0], h3.trans h6⟩
      linarith
    · rcases le_or_gt z.re (3 / 2) with h32 | h32
      · have hp := hUp z (by linarith) h32 him1
        have hlog : Real.log ‖riemannZeta z‖ ≤
            max 0 (Real.log (Cup * (‖z‖ + 2) ^ 6)) :=
          hlog_le (norm_nonneg _) hp
        have h2 : max 0 (Real.log (Cup * (‖z‖ + 2) ^ 6)) ≤ U := by
          rw [Real.log_mul hCup.ne' (by positivity), Real.log_pow]
          push_cast
          rw [max_le_iff, hUdef]
          exact ⟨by linarith [le_max_right (Real.log Cup) 0],
            by linarith [le_max_left (Real.log Cup) 0, hlogz z hz]⟩
        linarith
      · have h1 : 1 ≤ z.re := by linarith
        rcases le_or_gt z.re 2 with h2 | h2
        · have hp := norm_riemannZeta_le_of_mem_one_le h1 h2 him1
          have hlog : Real.log ‖riemannZeta z‖
              ≤ max 0 (Real.log (8 + Real.log (|z.im| + 2))) :=
            hlog_le (norm_nonneg _) hp
          have h2' : max 0 (Real.log (8 + Real.log (|z.im| + 2))) ≤ U := by
            have h3 : Real.log (8 + Real.log (|z.im| + 2)) ≤ L + 10 := by
              have hpos : (0 : ℝ) < 8 + Real.log (|z.im| + 2) := by
                have h0 : (0 : ℝ) < Real.log (|z.im| + 2) :=
                  Real.log_pos (by linarith [abs_nonneg z.im])
                linarith
              have h4 : Real.log (8 + Real.log (|z.im| + 2)) ≤ Real.log (L + 10) := by
                apply Real.log_le_log hpos
                linarith [hlogim z hz]
              have h5 : Real.log (L + 10) ≤ L + 10 := by
                have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L + 10 by linarith)
                linarith
              linarith
            have h7 : L + 10 ≤ U := by
              rw [hUdef]
              linarith [le_max_right (Real.log Cup) 0]
            rw [max_le_iff]
            exact ⟨by linarith, h3.trans h7⟩
          linarith
        · have hp := norm_riemannZeta_le_of_one_lt_re (s := z) (by linarith)
          have hlog : Real.log ‖riemannZeta z‖
              ≤ max 0 (Real.log (1 + 1 / (z.re - 1))) :=
            hlog_le (norm_nonneg _) hp
          have h2' : max 0 (Real.log (1 + 1 / (z.re - 1))) ≤ U := by
            have h3 : 1 + 1 / (z.re - 1) ≤ 2 := by
              have h5 : 1 ≤ z.re - 1 := by linarith
              have h6 : 1 / (z.re - 1) ≤ 1 := by
                rw [div_le_one (by linarith)]
                exact h5
              linarith
            have h4 : Real.log (1 + 1 / (z.re - 1)) ≤ 1 := by
              have h5 : Real.log (1 + 1 / (z.re - 1)) ≤ Real.log 2 :=
                Real.log_le_log (by positivity) h3
              linarith [hlog2]
            have h5 : (1 : ℝ) ≤ U := by
              rw [hUdef]
              linarith [le_max_right (Real.log Cup) 0]
            rw [max_le_iff]
            exact ⟨by linarith, by linarith⟩
          linarith
  -- lower bound at the anchor (3-4-1)
  have hlow : Clo * δ ^ 3 / (L + 11) ≤ ‖riemannZeta c1‖ ^ 4 := by
    have h := hLo δ T' hδpos hδ1 hT'abs
    have hlog : Real.log (|T'| + 2) ≤ L + 1 := by
      have h0 : Real.log (|T'| + 2) ≤ Real.log (2 * (T + 2)) :=
        Real.log_le_log (by positivity) hT'bound
      rw [Real.log_mul (by norm_num) (by linarith), ← hLdef] at h0
      linarith [hlog2]
    have hden : 10 + Real.log (|T'| + 2) ≤ L + 11 := by linarith
    have h1 : Clo * δ ^ 3 / (L + 11) ≤ Clo * δ ^ 3 / (10 + Real.log (|T'| + 2)) := by
      have hb : (0 : ℝ) < 10 + Real.log (|T'| + 2) := by
        have h0 : (0 : ℝ) < |T'| + 2 := by linarith [abs_nonneg T']
        have h1 : 0 < Real.log (|T'| + 2) := Real.log_pos (by linarith)
        linarith
      exact div_le_div_of_nonneg_left (by positivity) hb hden
    rw [← hc1def] at h
    exact h1.trans h
  have hc10 : riemannZeta c1 ≠ 0 := by
    intro h0
    rw [h0] at hlow
    norm_num at hlow
    have hpos : (0 : ℝ) < Clo * δ ^ 3 / (L + 11) := by positivity
    linarith
  -- the BC conclusion
  have hsball : s ∈ Metric.ball c1 (R / 4) := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hdist_le
  have hVbound : (1 / 4) * Real.log (Clo * δmin ^ 3 / (L + 11)) ≤ Real.log ‖riemannZeta c1‖ := by
    have h1 : Clo * δmin ^ 3 / (L + 11) ≤ Clo * δ ^ 3 / (L + 11) := by
      apply div_le_div_of_nonneg_right _ (by linarith : (0 : ℝ) ≤ L + 11)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδminpos.le hδminle 3) hClo.le
    have h3 : (0 : ℝ) < Clo * δmin ^ 3 / (L + 11) := by positivity
    have h4 : Real.log (Clo * δmin ^ 3 / (L + 11)) ≤ Real.log (‖riemannZeta c1‖ ^ 4) :=
      Real.log_le_log h3 (h1.trans hlow)
    rw [Real.log_pow] at h4
    push_cast at h4
    linarith
  have hmain := norm_logDeriv_le_of_ball237 hRpos hs1 hdiff hne hc10 hUbound hVbound hsball
  -- arithmetic
  have hVexp : -(1 / 4) * Real.log (Clo * δmin ^ 3 / (L + 11)) ≤ (1 / 4) *
      (|Real.log Clo| + 3 * (63 + L + |Real.log goodHeightConst235|) + (L + 11)) := by
    have h1 : -(1 / 4) * Real.log (Clo * δmin ^ 3 / (L + 11)) = -(1 / 4) *
        (Real.log Clo + 3 * Real.log δmin - Real.log (L + 11)) := by
      have h2 : Clo * δmin ^ 3 / (L + 11) = Clo * δmin ^ 3 * (L + 11)⁻¹ := by ring
      rw [h2, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv]
      push_cast
      ring
    have hlogdelta : -Real.log δmin ≤ 63 + L + |Real.log goodHeightConst235| := by
      have hinv : -Real.log δmin = Real.log δmin⁻¹ := (Real.log_inv δmin).symm
      rw [hinv]
      have h9 : Real.log 64 ≤ 63 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 64 by norm_num)
        linarith
      rcases le_total (1 / 64 : ℝ) (goodHeightConst235 / (64 * L)) with h | h
      · have hδeq : δmin = 1 / 64 := by rw [hδmindef]; exact min_eq_left h
        rw [hδeq]
        have h64 : (1 / 64 : ℝ)⁻¹ = 64 := by norm_num
        rw [h64]
        linarith [abs_nonneg (Real.log goodHeightConst235), hL1]
      · have hδeq : δmin = goodHeightConst235 / (64 * L) := by
          rw [hδmindef]; exact min_eq_right h
        rw [hδeq]
        have h6 : (goodHeightConst235 / (64 * L))⁻¹ = 64 * L / goodHeightConst235 := by
          rw [inv_div]
        rw [h6, Real.log_div (by positivity : (0 : ℝ) < 64 * L).ne'
            goodHeightConst235_pos.ne', Real.log_mul (by norm_num) hLpos.ne']
        have h7 : -Real.log goodHeightConst235 ≤ |Real.log goodHeightConst235| := neg_le_abs _
        have h8 : Real.log L ≤ L := by
          have := Real.log_le_sub_one_of_pos hLpos
          linarith
        linarith
    have hlogDL : Real.log (L + 11) ≤ L + 11 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L + 11 by linarith)
      linarith
    have h2 : -Real.log Clo ≤ |Real.log Clo| := neg_le_abs _
    rw [h1]
    nlinarith [h2, hlogdelta, hlogDL]
  have hW : U - (1 / 4) * Real.log (Clo * δmin ^ 3 / (L + 11)) + 1 ≤ K * (L + 1) := by
    rw [hUdef, hKdef]
    nlinarith [hVexp, hL1, le_max_left (Real.log Cup) 0, le_max_right (Real.log Cup) 0,
      abs_nonneg (Real.log Clo), abs_nonneg (Real.log goodHeightConst235)]
  have hRinv : 1 / R ≤ 4 + 2 * L / goodHeightConst235 := by
    rcases le_total (1 / 4 : ℝ) (goodHeightConst235 / (2 * L)) with h | h
    · have hR : R = 1 / 4 := by rw [hRdef]; exact min_eq_left h
      rw [hR]
      have hone : (1 : ℝ) / (1 / 4) = 4 := by norm_num
      rw [hone]
      have h0 : (0 : ℝ) ≤ 2 * L / goodHeightConst235 :=
        (div_pos (by linarith) goodHeightConst235_pos).le
      linarith
    · have hR : R = goodHeightConst235 / (2 * L) := by rw [hRdef]; exact min_eq_right h
      rw [hR, one_div, inv_div]
      have h0 : (0 : ℝ) ≤ 2 * L / goodHeightConst235 :=
        (div_pos (by linarith) goodHeightConst235_pos).le
      linarith
  have hfinal : 8 * (U - (1 / 4) * Real.log (Clo * δmin ^ 3 / (L + 11)) + 1) / R ≤ Ch * L ^ 2 := by
    rw [hChdef]
    have h5 : (0 : ℝ) ≤ 8 * (K * (L + 1)) := by
      have hK0 : (0 : ℝ) ≤ K := hKpos.le
      have hL0 : (0 : ℝ) ≤ L := hLpos.le
      nlinarith
    have h5' : (0 : ℝ) ≤ 8 * K := by linarith [hKpos.le]
    have h6 : (0 : ℝ) ≤ 1 / R := by
      rw [one_div]
      exact inv_nonneg.mpr hRpos.le
    have step1 : 8 * (U - (1 / 4) * Real.log (Clo * δmin ^ 3 / (L + 11)) + 1) / R
        = 8 * (U - (1 / 4) * Real.log (Clo * δmin ^ 3 / (L + 11)) + 1) * (1 / R) := by ring
    rw [step1]
    have step2 : 8 * (U - (1 / 4) * Real.log (Clo * δmin ^ 3 / (L + 11)) + 1) * (1 / R) ≤
        8 * (K * (L + 1)) * (4 + 2 * L / goodHeightConst235) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hW (by norm_num)
      · exact hRinv
      · exact h6
      · exact h5
    have step3 : 8 * (K * (L + 1)) * (4 + 2 * L / goodHeightConst235) ≤
        16 * K * (4 + 2 / goodHeightConst235) * L ^ 2 := by
      have h6' : L + 1 ≤ 2 * L := by linarith
      have h7 : 4 + 2 * L / goodHeightConst235 ≤ (4 + 2 / goodHeightConst235) * L := by
        have h8 : (4 + 2 / goodHeightConst235) * L = 4 * L + 2 * L / goodHeightConst235 := by
          ring
        rw [h8]
        linarith
      have hstep : (L + 1) * (4 + 2 * L / goodHeightConst235) ≤
          (2 * L) * ((4 + 2 / goodHeightConst235) * L) :=
        mul_le_mul h6' h7 (by linarith : (0 : ℝ) ≤ 4 + 2 * L / goodHeightConst235)
          (by linarith : (0 : ℝ) ≤ 2 * L)
      have h8 : 8 * (K * (L + 1)) * (4 + 2 * L / goodHeightConst235)
          = 8 * K * ((L + 1) * (4 + 2 * L / goodHeightConst235)) := by ring
      rw [h8]
      have h9 : 8 * K * ((2 * L) * ((4 + 2 / goodHeightConst235) * L))
          = 16 * K * (4 + 2 / goodHeightConst235) * L ^ 2 := by ring
      rw [← h9]
      exact mul_le_mul_of_nonneg_left hstep h5'
    exact step2.trans step3
  calc ‖logDeriv riemannZeta s‖
      ≤ 8 * (U - (1 / 4) * Real.log (Clo * δmin ^ 3 / (L + 11)) + 1) / R := hmain
    _ ≤ Ch * L ^ 2 := hfinal

/-! ## 5. The missing link -/

/-- **Named missing input (Phase 237).**  Lower bound for `log ‖ζ‖` on the strip
`Re ∈ [1/2, 2]` at a good height: there is `A ≥ 0` such that at every good height
`T' ∈ [T, 2T]` (`T ≥ 3`), `log ‖ζ (σ + iT')‖ ≥ -A·log (T+2)` for all
`σ ∈ [1/2, 2]`.

This is the standard `log |ζ| ≫ -log T` bound on `Re ≥ 1/2`.  It is not in the
tree: it needs a *local* zero count (Jensen), whose named forms are
`LocalZeroCountHyp182` (refuted, Phase 183) and `LocalZeroCountHyp184` (open).
It is a `def`, not an axiom: it is a hypothesis of the conditional theorem
`exists_horizontalEdgeBoundGoodHeight237_of_stripLogLower`. -/
def StripLogLowerGoodHeight237 : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 3 ≤ T → ∀ T' : ℝ, T ≤ T' → T' ≤ 2 * T →
    (∀ ρ : Zero190, goodHeightConst235 / Real.log (T + 2) ≤ |T' - ((ρ : ℂ).im)|) →
    ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 →
      -A * Real.log (T + 2) ≤
        Real.log ‖riemannZeta ((σ : ℂ) + (T' : ℂ) * Complex.I)‖

/-! ## 6. One BC step gives the horizontal edge from the strip lower bound -/

/-- **One-step BC assembly.**  `StripLogLowerGoodHeight237` implies the
corrected horizontal-edge input `HorizontalEdgeBoundGoodHeight235 Ch` for an
explicit `Ch`.

Fix `T ≥ 3`, a good height `T'` and `σ ∈ [1/2, 2]`, and let `s = σ + iT'`,
`L = log (T+2)`, `R = min (1/4) (goodHeightConst235/(2L))`.  The disc `ball s R`
is zero-free (a zero `z` there is a `Zero190` with `|T' - Im z| < R ≤ c₁/L`,
contradicting the good height), `log ‖ζ‖ ≤ U = O(L)` on it (the η bound for
`Re ≤ 1/2`, Phase 235's polynomial bound for `1/2 ≤ Re ≤ 3/2`, and the
right-half bounds of Phase 153 for `Re ≥ 3/2`), and `log ‖ζ s‖ ≥ -A·L` at the
centre by hypothesis.  BC (`norm_logDeriv_le_of_ball237`) gives
`‖ζ'/ζ s‖ ≤ 8(U + A·L + 1)/R ≤ Ch·L²`. -/
theorem exists_horizontalEdgeBoundGoodHeight237_of_stripLogLower
    (hstrip : StripLogLowerGoodHeight237) :
    ∃ Ch : ℝ, 0 ≤ Ch ∧ HorizontalEdgeBoundGoodHeight235 Ch := by
  obtain ⟨Cup, hCup, hUp⟩ := exists_norm_riemannZeta_le_ball235
  obtain ⟨A, hA0, hA⟩ := hstrip
  -- the constant
  set K : ℝ := max (Real.log Cup) 0 + A + 100 with hKdef
  have hKpos : 0 < K := by
    have h1 : (0 : ℝ) ≤ max (Real.log Cup) 0 := le_max_right _ _
    have h2 : (0 : ℝ) ≤ A := hA0
    rw [hKdef]
    linarith
  set Ch : ℝ := 16 * K * (4 + 2 / goodHeightConst235) with hChdef
  have hChpos : 0 < Ch := by
    rw [hChdef]
    have h4 : (0 : ℝ) < 4 + 2 / goodHeightConst235 := by
      have h1 : (0 : ℝ) < 2 / goodHeightConst235 :=
        div_pos (by norm_num) goodHeightConst235_pos
      linarith
    exact mul_pos (mul_pos (by norm_num) hKpos) h4
  refine ⟨Ch, hChpos.le, hChpos.le, ?_⟩
  intro T hT
  set L : ℝ := Real.log (T + 2) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < T + 2)]
    linarith [Real.exp_one_lt_three]
  have hLpos : 0 < L := by linarith
  obtain ⟨T', hT'1, hT'2, hgood⟩ := exists_good_height235_explicit hT
  have hT'3 : 3 ≤ T' := le_trans hT hT'1
  have hT'abs : 2 ≤ |T'| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  refine ⟨T', hT'1, hT'2, hgood, ?_⟩
  intro σ hσ1 hσ2
  -- the point
  set s : ℂ := (σ : ℂ) + (T' : ℂ) * Complex.I with hsdef
  have hsre : s.re = σ := by rw [hsdef]; simp
  have hsim : s.im = T' := by rw [hsdef]; simp
  have hs1 : s ≠ 1 := by
    intro h
    have h1 : s.im = 0 := by rw [h]; simp
    rw [hsim] at h1
    linarith
  -- the disc radius
  set R : ℝ := min (1 / 4) (goodHeightConst235 / (2 * L)) with hRdef
  have hRpos : 0 < R := by
    rw [hRdef]
    exact lt_min (by norm_num) (div_pos goodHeightConst235_pos (by positivity))
  have hR4 : R ≤ 1 / 4 := by rw [hRdef]; exact min_le_left _ _
  have hRr : R ≤ goodHeightConst235 / (2 * L) := by rw [hRdef]; exact min_le_right _ _
  -- geometry of the disc
  have hz_aux : ∀ z ∈ Metric.ball s R, ‖z - s‖ < R ∧ 1 / 4 ≤ z.re ∧ z.re ≤ 9 / 4 ∧
      1 ≤ |z.im| ∧ |z.im| ≤ |T'| + R := by
    intro z hz
    have hzR : ‖z - s‖ < R := by
      have h := hz
      rw [Metric.mem_ball, dist_eq_norm] at h
      exact h
    have hre_abs : |z.re - s.re| ≤ ‖z - s‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - s)
    have him_abs : |z.im - s.im| ≤ ‖z - s‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - s)
    have hre1 : 1 / 4 ≤ z.re := by
      have h1 := (abs_le.mp hre_abs).1
      rw [hsre] at h1
      linarith [hR4]
    have hre2 : z.re ≤ 9 / 4 := by
      have h1 := (abs_le.mp hre_abs).2
      rw [hsre] at h1
      linarith [hR4, hσ2]
    have him1 : 1 ≤ |z.im| := by
      have h1 : |T'| ≤ |z.im| + ‖z - s‖ := by
        calc |T'| = |s.im| := by rw [hsim]
          _ = |z.im + (s.im - z.im)| := by
              congr 1
              ring
          _ ≤ |z.im| + |s.im - z.im| := abs_add_le _ _
          _ = |z.im| + |z.im - s.im| := by rw [abs_sub_comm]
          _ ≤ |z.im| + ‖z - s‖ := by linarith [him_abs]
      linarith [hT'3, hR4]
    have him2 : |z.im| ≤ |T'| + R := by
      have h1 : |z.im| ≤ |T'| + ‖z - s‖ := by
        calc |z.im| = |T' + (z.im - T')| := by
              congr 1
              ring
          _ ≤ |T'| + |z.im - T'| := abs_add_le _ _
          _ = |T'| + |z.im - s.im| := by rw [hsim]
          _ ≤ |T'| + ‖z - s‖ := by linarith [him_abs]
      linarith [hzR.le]
    exact ⟨hzR, hre1, hre2, him1, him2⟩
  -- differentiability on the disc
  have hdiff : DifferentiableOn ℂ riemannZeta (Metric.ball s R) := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      have h2 := (hz_aux z hz).2.2.2.1
      rw [h] at h2
      norm_num at h2
    exact (differentiableAt_riemannZeta hz1).differentiableWithinAt
  -- zero-freeness on the disc
  have hne : ∀ z ∈ Metric.ball s R, riemannZeta z ≠ 0 := by
    intro z hz hz0
    have hzR : ‖s - z‖ < R := by
      have h := (hz_aux z hz).1
      rwa [norm_sub_rev] at h
    obtain ⟨ρ, hρ⟩ := exists_zero190_of_riemannZeta_eq_zero237 hz0 (hz_aux z hz).2.2.2.1
    have hsep : goodHeightConst235 / L ≤ |T' - z.im| := by
      have h1 := hgood ρ
      rwa [hρ] at h1
    have htri : |T' - z.im| ≤ ‖s - z‖ := by
      calc |T' - z.im| = |(s - z).im| := by
            rw [Complex.sub_im, hsim]
        _ ≤ ‖s - z‖ := Complex.abs_im_le_norm _
    have hlt : ‖s - z‖ < goodHeightConst235 / L := by
      have h2 : goodHeightConst235 / (2 * L) < goodHeightConst235 / L := by
        rw [div_lt_div_iff₀ (by positivity) hLpos]
        nlinarith [goodHeightConst235_pos]
      linarith [hzR.le, hRr, h2]
    linarith
  -- upper bound on the disc
  set U : ℝ := max (Real.log Cup) 0 + 6 * (L + 2) + 40 with hUdef
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog_le : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → Real.log x ≤ max 0 (Real.log y) := by
    intro x y hx0 hxy
    rcases eq_or_lt_of_le hx0 with h | h
    · rw [← h, Real.log_zero]
      exact le_max_left _ _
    · exact (Real.log_le_log h hxy).trans (le_max_right _ _)
  -- `‖z‖ + 2 ≤ 2(|T'| + 2)` and `|z.im| + 2 ≤ 2(|T'| + 2)` on the disc
  have hzsize : ∀ z ∈ Metric.ball s R, ‖z‖ + 2 ≤ 2 * (|T'| + 2) ∧ |z.im| + 2 ≤ 2 * (|T'| + 2) := by
    intro z hz
    have hzR : ‖z - s‖ < R := (hz_aux z hz).1
    have hnorm_s : ‖s‖ ≤ |T'| + 2 := by
      have h1 : ‖s‖ ≤ σ + |T'| := by
        rw [hsdef]
        calc ‖(σ : ℂ) + (T' : ℂ) * Complex.I‖ ≤ ‖(σ : ℂ)‖ + ‖(T' : ℂ) * Complex.I‖ :=
              norm_add_le _ _
          _ = σ + |T'| := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
                Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (by linarith)]
      linarith
    constructor
    · have h1 : ‖z‖ ≤ ‖s‖ + R := by
        calc ‖z‖ = ‖s + (z - s)‖ := by ring_nf
          _ ≤ ‖s‖ + ‖z - s‖ := norm_add_le _ _
          _ ≤ ‖s‖ + R := by linarith [hzR.le]
      linarith
    · have h1 : |z.im| ≤ |T'| + R := (hz_aux z hz).2.2.2.2
      linarith
  have hT'bound : |T'| + 2 ≤ 2 * (T + 2) := by
    have h3 : |T'| ≤ 2 * T := by
      rw [abs_of_nonneg (by linarith)]
      exact hT'2
    linarith
  have hlogim : ∀ z ∈ Metric.ball s R, Real.log (|z.im| + 2) ≤ L + 2 := by
    intro z hz
    have h5 : |z.im| + 2 ≤ 4 * (T + 2) := by
      have h1 := (hzsize z hz).2
      linarith
    have h1 : Real.log (|z.im| + 2) ≤ Real.log (4 * (T + 2)) :=
      Real.log_le_log (by positivity) h5
    rw [Real.log_mul (by norm_num) (by linarith), ← hLdef] at h1
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith
    linarith
  have hlogz : ∀ z ∈ Metric.ball s R, Real.log (‖z‖ + 2) ≤ L + 2 := by
    intro z hz
    have h5 : ‖z‖ + 2 ≤ 4 * (T + 2) := by
      have h1 := (hzsize z hz).1
      linarith
    have h1 : Real.log (‖z‖ + 2) ≤ Real.log (4 * (T + 2)) :=
      Real.log_le_log (by positivity) h5
    rw [Real.log_mul (by norm_num) (by linarith), ← hLdef] at h1
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith
    linarith
  have hUbound : ∀ z ∈ Metric.ball s R, Real.log ‖riemannZeta z‖ ≤ U := by
    intro z hz
    obtain ⟨-, hre1, hre2, him1, him2⟩ := hz_aux z hz
    rcases le_or_gt z.re (1 / 2) with hhalf | hhalf
    · -- `0 < Re z ≤ 1/2`: the η bound
      have hzre0 : 0 < z.re := by linarith
      have hp := norm_riemannZeta_le_of_eta hzre0 hhalf
      have hlog : Real.log ‖riemannZeta z‖ ≤ max 0 (Real.log (30 * (1 + ‖z‖ ^ 2))) :=
        hlog_le (norm_nonneg _) hp
      have h2 : max 0 (Real.log (30 * (1 + ‖z‖ ^ 2))) ≤ U := by
        have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
        have hsq : 1 + ‖z‖ ^ 2 ≤ (‖z‖ + 2) ^ 2 := by nlinarith [norm_nonneg z]
        have h3 : Real.log (30 * (1 + ‖z‖ ^ 2)) ≤ Real.log 30 + 2 * (L + 2) := by
          rw [Real.log_mul (by norm_num) hpos.ne']
          have h4 : Real.log (1 + ‖z‖ ^ 2) ≤ Real.log ((‖z‖ + 2) ^ 2) :=
            Real.log_le_log hpos hsq
          rw [Real.log_pow] at h4
          push_cast at h4
          linarith [hlogz z hz]
        have h6 : Real.log 30 + 2 * (L + 2) ≤ U := by
          have h7 : Real.log 30 ≤ 30 := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 30 by norm_num)
            linarith
          rw [hUdef]
          linarith [le_max_right (Real.log Cup) 0]
        rw [max_le_iff]
        constructor
        · rw [hUdef]
          linarith [le_max_right (Real.log Cup) 0]
        · exact h3.trans h6
      linarith
    · rcases le_or_gt z.re (3 / 2) with h32 | h32
      · -- `1/2 ≤ Re z ≤ 3/2`: Phase 235's polynomial bound
        have hp := hUp z (by linarith) h32 him1
        have hlog : Real.log ‖riemannZeta z‖ ≤
            max 0 (Real.log (Cup * (‖z‖ + 2) ^ 6)) :=
          hlog_le (norm_nonneg _) hp
        have h2 : max 0 (Real.log (Cup * (‖z‖ + 2) ^ 6)) ≤ U := by
          rw [Real.log_mul hCup.ne' (by positivity), Real.log_pow]
          push_cast
          rw [max_le_iff, hUdef]
          constructor
          · linarith [le_max_right (Real.log Cup) 0]
          · linarith [le_max_left (Real.log Cup) 0, hlogz z hz]
        linarith
      · have h1 : 1 ≤ z.re := by linarith
        rcases le_or_gt z.re 2 with h2 | h2
        · -- `1 ≤ Re z ≤ 2`
          have hp := norm_riemannZeta_le_of_mem_one_le h1 h2 him1
          have hlog : Real.log ‖riemannZeta z‖
              ≤ max 0 (Real.log (8 + Real.log (|z.im| + 2))) :=
            hlog_le (norm_nonneg _) hp
          have h2' : max 0 (Real.log (8 + Real.log (|z.im| + 2))) ≤ U := by
            have h3 : Real.log (8 + Real.log (|z.im| + 2)) ≤ L + 10 := by
              have hpos : (0 : ℝ) < 8 + Real.log (|z.im| + 2) := by
                have h0 : (0 : ℝ) < Real.log (|z.im| + 2) :=
                  Real.log_pos (by linarith [abs_nonneg z.im])
                linarith
              have h4 : Real.log (8 + Real.log (|z.im| + 2)) ≤ Real.log (L + 10) := by
                apply Real.log_le_log hpos
                linarith [hlogim z hz]
              have h5 : Real.log (L + 10) ≤ L + 10 := by
                have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L + 10 by linarith)
                linarith
              linarith
            have h6 : (0 : ℝ) ≤ L + 10 := by linarith
            have h7 : L + 10 ≤ U := by
              rw [hUdef]
              linarith [le_max_right (Real.log Cup) 0]
            rw [max_le_iff]
            exact ⟨h6.trans h7, h3.trans h7⟩
          linarith
        · -- `2 < Re z ≤ 9/4`: the right-half Dirichlet bound
          have hp := norm_riemannZeta_le_of_one_lt_re (s := z) (by linarith)
          have hlog : Real.log ‖riemannZeta z‖
              ≤ max 0 (Real.log (1 + 1 / (z.re - 1))) :=
            hlog_le (norm_nonneg _) hp
          have h2' : max 0 (Real.log (1 + 1 / (z.re - 1))) ≤ U := by
            have h3 : 1 + 1 / (z.re - 1) ≤ 2 := by
              have h5 : 1 ≤ z.re - 1 := by linarith
              have h6 : 1 / (z.re - 1) ≤ 1 := by
                rw [div_le_one (by linarith)]
                exact h5
              linarith
            have h4 : Real.log (1 + 1 / (z.re - 1)) ≤ 1 := by
              have h5 : Real.log (1 + 1 / (z.re - 1)) ≤ Real.log 2 :=
                Real.log_le_log (by positivity) h3
              linarith [hlog2]
            have h5 : (1 : ℝ) ≤ U := by
              rw [hUdef]
              linarith [le_max_right (Real.log Cup) 0]
            rw [max_le_iff]
            exact ⟨by linarith, by linarith⟩
          linarith
  -- lower bound at the centre
  have hVbound : -A * L ≤ Real.log ‖riemannZeta s‖ := by
    have h := hA T hT T' hT'1 hT'2 hgood σ hσ1 hσ2
    rwa [← hsdef] at h
  have hsball : s ∈ Metric.ball s (R / 4) := Metric.mem_ball_self (by linarith)
  have hmain := norm_logDeriv_le_of_ball237 hRpos hs1 hdiff hne
    (hne s (Metric.mem_ball_self hRpos)) hUbound hVbound hsball
  -- arithmetic
  have hloggh : Real.log goodHeightConst235 ≤ 0 := by
    have h1 : (0 : ℝ) < goodHeightConst235 := goodHeightConst235_pos
    have h2 : goodHeightConst235 ≤ 1 := goodHeightConst235_le_one
    have h3 := Real.log_le_log h1 h2
    rwa [Real.log_one] at h3
  have hlog64 : Real.log 64 ≤ 63 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 64 by norm_num)
    linarith
  have hW : U - (-A * L) + 1 ≤ K * (L + 1) := by
    rw [hUdef, hKdef]
    nlinarith [hL1, le_max_left (Real.log Cup) 0, le_max_right (Real.log Cup) 0,
      abs_nonneg A]
  have hRinv : 1 / R ≤ 4 + 2 * L / goodHeightConst235 := by
    rcases le_total (1 / 4 : ℝ) (goodHeightConst235 / (2 * L)) with h | h
    · have hR : R = 1 / 4 := by rw [hRdef]; exact min_eq_left h
      rw [hR]
      have h0 : (0 : ℝ) ≤ 2 * L / goodHeightConst235 :=
        (div_pos (by linarith) goodHeightConst235_pos).le
      have hone : (1 : ℝ) / (1 / 4) = 4 := by norm_num
      rw [hone]
      linarith
    · have hR : R = goodHeightConst235 / (2 * L) := by rw [hRdef]; exact min_eq_right h
      rw [hR, one_div, inv_div]
      have h0 : (0 : ℝ) ≤ 2 * L / goodHeightConst235 :=
        (div_pos (by linarith) goodHeightConst235_pos).le
      linarith
  have hfinal : 8 * (U - (-A * L) + 1) / R ≤ Ch * L ^ 2 := by
    rw [hChdef]
    have h4 : (0 : ℝ) ≤ 4 + 2 * L / goodHeightConst235 := by
      have := (div_pos (by linarith : (0 : ℝ) < 2 * L) goodHeightConst235_pos).le
      linarith
    have h5 : (0 : ℝ) ≤ 8 * (K * (L + 1)) := by
      have hK0 : (0 : ℝ) ≤ K := hKpos.le
      have hL0 : (0 : ℝ) ≤ L := hLpos.le
      nlinarith
    have h5' : (0 : ℝ) ≤ 8 * K := by linarith [hKpos.le]
    have h6 : (0 : ℝ) ≤ 1 / R := by
      rw [one_div]
      exact inv_nonneg.mpr hRpos.le
    have step1 : 8 * (U - (-A * L) + 1) / R = 8 * (U - (-A * L) + 1) * (1 / R) := by ring
    rw [step1]
    have step2 : 8 * (U - (-A * L) + 1) * (1 / R) ≤
        8 * (K * (L + 1)) * (4 + 2 * L / goodHeightConst235) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hW (by norm_num)
      · exact hRinv
      · exact h6
      · exact h5
    have step3 : 8 * (K * (L + 1)) * (4 + 2 * L / goodHeightConst235) ≤
        16 * K * (4 + 2 / goodHeightConst235) * L ^ 2 := by
      have h6' : L + 1 ≤ 2 * L := by linarith
      have h7 : 4 + 2 * L / goodHeightConst235 ≤ (4 + 2 / goodHeightConst235) * L := by
        have h8 : (4 + 2 / goodHeightConst235) * L = 4 * L + 2 * L / goodHeightConst235 := by
          ring
        rw [h8]
        linarith
      have hstep : (L + 1) * (4 + 2 * L / goodHeightConst235) ≤
          (2 * L) * ((4 + 2 / goodHeightConst235) * L) :=
        mul_le_mul h6' h7 (by linarith : (0 : ℝ) ≤ 4 + 2 * L / goodHeightConst235)
          (by linarith : (0 : ℝ) ≤ 2 * L)
      have h8 : 8 * (K * (L + 1)) * (4 + 2 * L / goodHeightConst235)
          = 8 * K * ((L + 1) * (4 + 2 * L / goodHeightConst235)) := by ring
      rw [h8]
      have h9 : 8 * K * ((2 * L) * ((4 + 2 / goodHeightConst235) * L))
          = 16 * K * (4 + 2 / goodHeightConst235) * L ^ 2 := by ring
      rw [← h9]
      exact mul_le_mul_of_nonneg_left hstep h5'
    exact step2.trans step3
  calc ‖logDeriv riemannZeta s‖ ≤ 8 * (U - (-A * L) + 1) / R := hmain
    _ ≤ Ch * L ^ 2 := hfinal

end

end ProofGen.Erdos479
