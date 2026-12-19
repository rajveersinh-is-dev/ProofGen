module

public import ProofGen.Erdos479.Phase237DedekindPsiRate
public import ProofGen.Erdos479.Phase237HorizontalTierB
public import ProofGen.Erdos479.Phase237LChi3Rate
public import ProofGen.Erdos479.Phase234XiChiAffine
public import ProofGen.Erdos479.Phase232StripL

/-!
# Erdős Problem 479: Phase 339GoodHeightEdge — the Perron edge input at a good height

## What this file does

`KEdgeBound237 κ` (`Phase237DedekindPsiRate` §4) asks for the three Perron
edge integrals at the *fixed* height `T = height199 X = (log X)^4`.  The fixed
height is the wrong target for the horizontal edges: `‖ζ'/ζ(σ+iT)‖` is
unbounded at the height of a zero (Phase 235 §10), while at a *good height*
`Tg ∈ [T, 2T]` (distance `≫ 1/log T` from every zero height) the horizontal
edge is exactly what the Borel–Carathéodory assembly bounds
(`exists_horizontalEdgeBoundGoodHeight237_of_stripLogLower`).

This file defines the good-height edge predicate

* `KEdgeBoundGoodHeight237 κ`: the edge sum at a height
  `Tg ∈ [height199 X, 2·height199 X]`, with `σ₀ = 1 − c0/log(Tg+2)`, is
  `O(X/(log X)²)`, uniformly over good heights `Tg` for the zeros of `ζ`
  (`Zero190`, margin `goodHeightConst235`) and of `L(χ₃)` (`ZeroChi234`, margin
  `goodHeightChiConst339`);

and delivers

* `exists_good_height_both339`: a height `Tg ∈ [T, 2T]` which is simultaneously
  good for `ζ` and for `L(χ₃)` (the `ζ` half is Phase 235's covering argument
  with `N(T) ≪ T log T`; the `χ₃` half is the same argument with the weighted
  zero count `middle_weight_sum_le234` from the Hadamard product of `Ξχ`);
* `dedekindPsiRate226_of_edgeGoodHeight237`: `KEdgeBoundGoodHeight237 κ`
  together with a counting package of `ℚ(ω)` at `θ = 1/2` implies
  `DedekindPsiRate226`.

## Status

The good-height edge predicate is *not* proved: compared with the fixed-height
`KEdgeBound237` it differs only in that it selects the height `Tg` (which makes
the horizontal half accessible, the vertical half is the same analytic content,
cf. `Phase338KEdgeCorrected.KEdgeVertical237_of_le_sep` for the `c0`-capped
vertical edge).  `dedekindPsiRate226_of_edgeGoodHeight237` is only a
conditional reduction: it does not prove `DedekindPsiRate226`, because the
predicate itself is open.  No infinitude is proved and Erdős 479 remains
**OPEN**.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics MeasureTheory
open scoped Topology ArithmeticFunction NumberField ENNReal

noncomputable section

/-! ## 1. The `χ₃` zero-count constant and its good height -/

/-- The zero-count constant for the strip zeros of `L(χ₃)`: from the weighted
count `∑_{‖ρ‖ ≤ 2r} weight ρ ≤ 7(log 7+1)·D·(r+2)log(r+2)` of
`middle_weight_sum_le234` and `weight ρ ≥ 1`. -/
noncomputable def chiCountConst339 : ℝ :=
  7 * (Real.log 7 + 1) * divisorCountConstChi232 stripBoundL231_proved232

theorem chiCountConst339_nonneg : 0 ≤ chiCountConst339 := by
  unfold chiCountConst339
  refine mul_nonneg (mul_nonneg (by norm_num) ?_)
    (divisorCountConstChi232_nonneg stripBoundL231_proved232)
  have h : (0 : ℝ) ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  linarith

/-- The good-height margin for `L(χ₃)`-zeros, `1/(32·chiCountConst339 + 1)`
(same shape as `goodHeightConst235 = 1/(32·C + 1)`). -/
noncomputable def goodHeightChiConst339 : ℝ := 1 / (32 * chiCountConst339 + 1)

theorem goodHeightChiConst339_pos : 0 < goodHeightChiConst339 := by
  unfold goodHeightChiConst339
  have := chiCountConst339_nonneg
  positivity

theorem goodHeightChiConst339_le_one : goodHeightChiConst339 ≤ 1 := by
  unfold goodHeightChiConst339
  rw [div_le_one (by have := chiCountConst339_nonneg; linarith)]
  have := chiCountConst339_nonneg
  linarith

/-! ## 2. Counting the `χ₃` zeros in a height window -/

/-- The `χ₃` strip zeros with `|Im| ≤ 2T+1` form a finite set.  Since
`0 < Re ρ < 1` for `NontrivialLZero232`, `‖ρ‖ ≤ 1 + |Im ρ| ≤ 2(T+1)`. -/
theorem finite_im_chi339 (T : ℝ) : {ρ : ZeroChi234 | |((ρ : ℂ).im)| ≤ 2 * T + 1}.Finite := by
  refine (finite_norm_le234 (2 * (T + 1))).subset ?_
  intro ρ hρ
  have him : |((ρ : ℂ).im)| ≤ 2 * T + 1 := hρ
  have hre1 : (ρ : ℂ).re ≤ 1 := le_of_lt ρ.2.2.1
  have hre0 : 0 ≤ (ρ : ℂ).re := le_of_lt ρ.2.1
  have hn := Complex.norm_le_abs_re_add_abs_im (ρ : ℂ)
  have habs : |(ρ : ℂ).re| ≤ 1 := abs_le.mpr ⟨by linarith, hre1⟩
  show ‖(ρ : ℂ)‖ ≤ 2 * (T + 1)
  linarith

/-- The number of `χ₃` zeros with `|Im| ≤ 2T+1` is at most
`chiCountConst339·(T+3)·(2 log(T+2))` for `T ≥ 2`. -/
theorem card_im_chi339_le (T : ℝ) (hT : 2 ≤ T) :
    (((finite_im_chi339 T).toFinset.card : ℕ) : ℝ)
      ≤ chiCountConst339 * (T + 3) * (2 * Real.log (T + 2)) := by
  have hsub : (finite_im_chi339 T).toFinset ⊆ middleSetChi234 (T + 1) := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    have him : |((ρ : ℂ).im)| ≤ 2 * T + 1 := hρ
    rw [mem_middleSetChi234]
    have hre1 : (ρ : ℂ).re ≤ 1 := le_of_lt ρ.2.2.1
    have hre0 : 0 ≤ (ρ : ℂ).re := le_of_lt ρ.2.1
    have hn := Complex.norm_le_abs_re_add_abs_im (ρ : ℂ)
    have habs : |(ρ : ℂ).re| ≤ 1 := abs_le.mpr ⟨by linarith, hre1⟩
    linarith
  have hcard : (((finite_im_chi339 T).toFinset.card : ℕ) : ℝ)
      ≤ ∑ ρ ∈ (finite_im_chi339 T).toFinset, (weightChi234 ρ : ℝ) := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_le_sum fun ρ _ => ?_
    exact_mod_cast one_le_weightChi234 ρ
  have hmono : ∑ ρ ∈ (finite_im_chi339 T).toFinset, (weightChi234 ρ : ℝ)
      ≤ ∑ ρ ∈ middleSetChi234 (T + 1), (weightChi234 ρ : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => weightChi234_nonneg _
  have hmain := middle_weight_sum_le234 stripBoundL231_proved232 (T + 1) (by linarith)
  have hlog : Real.log (T + 3) ≤ 2 * Real.log (T + 2) := by
    have hle : T + 3 ≤ (T + 2) ^ 2 := by nlinarith
    calc Real.log (T + 3) ≤ Real.log ((T + 2) ^ 2) :=
          Real.log_le_log (by linarith) hle
      _ = 2 * Real.log (T + 2) := by
          rw [Real.log_pow]
          push_cast
          ring
  have hD := divisorCountConstChi232_nonneg stripBoundL231_proved232
  have hlog7 : (0 : ℝ) ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have hlogpos : (0 : ℝ) ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  have hT3 : (0 : ℝ) ≤ T + 3 := by linarith
  calc (((finite_im_chi339 T).toFinset.card : ℕ) : ℝ)
      ≤ ∑ ρ ∈ (finite_im_chi339 T).toFinset, (weightChi234 ρ : ℝ) := hcard
    _ ≤ ∑ ρ ∈ middleSetChi234 (T + 1), (weightChi234 ρ : ℝ) := hmono
    _ ≤ 7 * (Real.log 7 + 1) * divisorCountConstChi232 stripBoundL231_proved232
          * (T + 3) * Real.log (T + 3) := by
        have hmain' := hmain
        rw [show T + 1 + 2 = T + 3 by ring] at hmain'
        exact hmain'
    _ ≤ 7 * (Real.log 7 + 1) * divisorCountConstChi232 stripBoundL231_proved232
          * (T + 3) * (2 * Real.log (T + 2)) := by
        have h1 : (0 : ℝ) ≤ 7 * (Real.log 7 + 1) * divisorCountConstChi232 stripBoundL231_proved232
            * (T + 3) := by positivity
        exact mul_le_mul_of_nonneg_left hlog h1
    _ = chiCountConst339 * (T + 3) * (2 * Real.log (T + 2)) := by
        unfold chiCountConst339
        ring

/-! ## 3. The forbidden heights for both zero sets -/

/-- The forbidden heights in `[T, 2T]`: within `εζ` of a `ζ`-zero height or
within `εχ` of an `L(χ₃)`-zero height. -/
def forbiddenBoth339 (T εζ εχ : ℝ) : Set ℝ :=
  {t : ℝ | t ∈ Set.Icc T (2 * T) ∧
    ((∃ ρ : Zero190, |t - ((ρ : ℂ).im)| < εζ) ∨
     (∃ ρ : ZeroChi234, |t - ((ρ : ℂ).im)| < εχ))}

/-- The forbidden set is contained in the union of the `2ε`-intervals around
the zero heights of the two factors with `|Im| ≤ 2T+1`. -/
theorem forbiddenBoth339_subset (T εζ εχ : ℝ) (hεζ1 : εζ ≤ 1) (hεχ1 : εχ ≤ 1) :
    forbiddenBoth339 T εζ εχ ⊆
      (⋃ ρ ∈ (finite_zero190_im235 T).toFinset,
        Set.Ioo (((ρ : ℂ).im) - εζ) (((ρ : ℂ).im) + εζ))
      ∪ (⋃ ρ ∈ (finite_im_chi339 T).toFinset,
        Set.Ioo (((ρ : ℂ).im) - εχ) (((ρ : ℂ).im) + εχ)) := by
  rintro t ⟨ht, h | h⟩
  · left
    obtain ⟨ρ, hρt⟩ := h
    have hlt := abs_lt.mp hρt
    have hT0 : 0 ≤ T := by linarith [ht.1, ht.2]
    have him : |((ρ : ℂ).im)| ≤ 2 * T + 1 := by
      have h1 : t < ((ρ : ℂ).im) + εζ := by linarith [hlt.2]
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have htabs : |t| ≤ 2 * T := by
        rw [abs_of_nonneg ht0]
        exact ht.2
      have hsplit : |((ρ : ℂ).im)| ≤ |((ρ : ℂ).im) - t| + |t| := by
        calc |((ρ : ℂ).im)| = |(((ρ : ℂ).im) - t) + t| := by ring_nf
          _ ≤ |((ρ : ℂ).im) - t| + |t| := abs_add_le _ _
      have hdiff : |((ρ : ℂ).im) - t| < εζ := by
        rw [abs_sub_comm]
        exact hρt
      linarith
    refine Set.mem_iUnion₂.mpr ⟨ρ, ?_, ?_⟩
    · show ρ ∈ (finite_zero190_im235 T).toFinset
      rw [Set.Finite.mem_toFinset]
      exact him
    · exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
  · right
    obtain ⟨ρ, hρt⟩ := h
    have hlt := abs_lt.mp hρt
    have hT0 : 0 ≤ T := by linarith [ht.1, ht.2]
    have him : |((ρ : ℂ).im)| ≤ 2 * T + 1 := by
      have h1 : t < ((ρ : ℂ).im) + εχ := by linarith [hlt.2]
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have htabs : |t| ≤ 2 * T := by
        rw [abs_of_nonneg ht0]
        exact ht.2
      have hsplit : |((ρ : ℂ).im)| ≤ |((ρ : ℂ).im) - t| + |t| := by
        calc |((ρ : ℂ).im)| = |(((ρ : ℂ).im) - t) + t| := by ring_nf
          _ ≤ |((ρ : ℂ).im) - t| + |t| := abs_add_le _ _
      have hdiff : |((ρ : ℂ).im) - t| < εχ := by
        rw [abs_sub_comm]
        exact hρt
      linarith
    refine Set.mem_iUnion₂.mpr ⟨ρ, ?_, ?_⟩
    · show ρ ∈ (finite_im_chi339 T).toFinset
      rw [Set.Finite.mem_toFinset]
      exact him
    · exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩

/-- **Measure bound.** The forbidden set has measure at most
`2εζ·N_ζ(2T+1) + 2εχ·N_χ(2T+1)`. -/
theorem volume_forbiddenBoth339_le (T εζ εχ : ℝ) (hεζ0 : 0 ≤ εζ) (hεχ0 : 0 ≤ εχ)
    (hεζ1 : εζ ≤ 1) (hεχ1 : εχ ≤ 1) :
    volume (forbiddenBoth339 T εζ εχ) ≤
      ENNReal.ofReal ((zeroCount182 (2 * T + 1) : ℝ) * (2 * εζ)
        + (((finite_im_chi339 T).toFinset.card : ℕ) : ℝ) * (2 * εχ)) := by
  refine (measure_mono (forbiddenBoth339_subset T εζ εχ hεζ1 hεχ1)).trans ?_
  refine (measure_union_le _ _).trans ?_
  have h1 : volume (⋃ ρ ∈ (finite_zero190_im235 T).toFinset,
        Set.Ioo (((ρ : ℂ).im) - εζ) (((ρ : ℂ).im) + εζ))
      ≤ ENNReal.ofReal ((zeroCount182 (2 * T + 1) : ℝ) * (2 * εζ)) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hsum : ∑ ρ ∈ (finite_zero190_im235 T).toFinset,
          volume (Set.Ioo (((ρ : ℂ).im) - εζ) (((ρ : ℂ).im) + εζ)) =
        ENNReal.ofReal (((finite_zero190_im235 T).toFinset.card : ℝ) * (2 * εζ)) := by
      have hterm : ∀ ρ ∈ (finite_zero190_im235 T).toFinset,
          volume (Set.Ioo (((ρ : ℂ).im) - εζ) (((ρ : ℂ).im) + εζ))
            = ENNReal.ofReal (2 * εζ) := by
        intro ρ _
        rw [Real.volume_Ioo]
        congr 1
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [hsum]
    refine ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_zero190_im235_le T) (by positivity)
  have h2 : volume (⋃ ρ ∈ (finite_im_chi339 T).toFinset,
        Set.Ioo (((ρ : ℂ).im) - εχ) (((ρ : ℂ).im) + εχ))
      ≤ ENNReal.ofReal ((((finite_im_chi339 T).toFinset.card : ℕ) : ℝ) * (2 * εχ)) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hsum : ∑ ρ ∈ (finite_im_chi339 T).toFinset,
          volume (Set.Ioo (((ρ : ℂ).im) - εχ) (((ρ : ℂ).im) + εχ)) =
        ENNReal.ofReal ((((finite_im_chi339 T).toFinset.card : ℕ) : ℝ) * (2 * εχ)) := by
      have hterm : ∀ ρ ∈ (finite_im_chi339 T).toFinset,
          volume (Set.Ioo (((ρ : ℂ).im) - εχ) (((ρ : ℂ).im) + εχ))
            = ENNReal.ofReal (2 * εχ) := by
        intro ρ _
        rw [Real.volume_Ioo]
        congr 1
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [hsum]
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-! ## 4. Selecting a height good for both factors -/

/-- **Selection.** For `T ≥ 3`, if the forbidden set has measure `< T`, then
`[T, 2T]` contains a height good for both factors. -/
theorem exists_height_avoiding_both339 (T : ℝ) (hT : 3 ≤ T)
    (hsmall : ENNReal.ofReal ((zeroCount182 (2 * T + 1) : ℝ) * (2 * epsilon235 T)
        + (((finite_im_chi339 T).toFinset.card : ℕ) : ℝ)
          * (2 * (goodHeightChiConst339 / Real.log (T + 2)))) < ENNReal.ofReal T) :
    ∃ T' ∈ Set.Icc T (2 * T),
      (∀ ρ : Zero190, epsilon235 T ≤ |T' - ((ρ : ℂ).im)|) ∧
      (∀ ρ : ZeroChi234, goodHeightChiConst339 / Real.log (T + 2)
        ≤ |T' - ((ρ : ℂ).im)|) := by
  by_contra h
  push Not at h
  have hcover : Set.Icc T (2 * T) ⊆
      forbiddenBoth339 T (epsilon235 T) (goodHeightChiConst339 / Real.log (T + 2)) := by
    intro t ht
    refine ⟨ht, ?_⟩
    by_cases hA : (∀ ρ : Zero190, epsilon235 T ≤ |t - ((ρ : ℂ).im)|)
    · right
      exact h t ht hA
    · left
      push Not at hA
      obtain ⟨ρ, hρ⟩ := hA
      exact ⟨ρ, hρ⟩
  have hvol : volume (Set.Icc T (2 * T)) ≤
      volume (forbiddenBoth339 T (epsilon235 T) (goodHeightChiConst339 / Real.log (T + 2))) :=
    measure_mono hcover
  have hIcc : volume (Set.Icc T (2 * T)) = ENNReal.ofReal T := by
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [hIcc] at hvol
  have hlogT : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hlog1 : 1 ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  refine absurd (hvol.trans (volume_forbiddenBoth339_le T _ _
    (epsilon235_pos hT).le
    (div_nonneg goodHeightChiConst339_pos.le hlogT.le)
    (epsilon235_le_one hT) ?_)) (not_le.mpr hsmall)
  rw [div_le_one hlogT]
  exact le_trans goodHeightChiConst339_le_one hlog1

/-- Arithmetic: the measure bound is `< T` at the margins
`goodHeightConst235/log(T+2)` and `goodHeightChiConst339/log(T+2)`. -/
theorem count_mul_epsilon_both339_lt (T : ℝ) (hT : 3 ≤ T) :
    (zeroCount182 (2 * T + 1) : ℝ) * (2 * epsilon235 T)
      + (((finite_im_chi339 T).toFinset.card : ℕ) : ℝ)
        * (2 * (goodHeightChiConst339 / Real.log (T + 2))) < T := by
  have hC := zeroCountConst189_nonneg
  have hlogT : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hN := zeroCount182_le_const189 (2 * T + 1) (by linarith)
  rw [show 2 * T + 1 + 2 = 2 * T + 3 by ring] at hN
  have hlog_le : Real.log (2 * T + 3) ≤ 2 * Real.log (T + 2) := by
    have hsq : 2 * T + 3 ≤ (T + 2) ^ 2 := by nlinarith [sq_nonneg (T + 1)]
    calc Real.log (2 * T + 3) ≤ Real.log ((T + 2) ^ 2) :=
          Real.log_le_log (by linarith) hsq
      _ = 2 * Real.log (T + 2) := by
          rw [Real.log_pow]
          push_cast
          ring
  have hlin : 2 * T + 3 ≤ 4 * T := by linarith
  have hN' : (zeroCount182 (2 * T + 1) : ℝ) ≤
      8 * zeroCountConst189 * T * Real.log (T + 2) := by
    have hlog2 : 0 ≤ Real.log (2 * T + 3) := Real.log_nonneg (by linarith)
    have h4T : 0 ≤ zeroCountConst189 * (4 * T) := by nlinarith
    calc (zeroCount182 (2 * T + 1) : ℝ)
        ≤ zeroCountConst189 * (2 * T + 3) * Real.log (2 * T + 3) := hN
      _ ≤ zeroCountConst189 * (4 * T) * Real.log (2 * T + 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin hC) hlog2
      _ ≤ zeroCountConst189 * (4 * T) * (2 * Real.log (T + 2)) :=
          mul_le_mul_of_nonneg_left hlog_le h4T
      _ = 8 * zeroCountConst189 * T * Real.log (T + 2) := by ring
  -- the `ζ` term
  have h1 : (zeroCount182 (2 * T + 1) : ℝ) * (2 * epsilon235 T) < T / 2 := by
    have h2eps : 2 * epsilon235 T = 2 * (goodHeightConst235 / Real.log (T + 2)) := by
      rw [epsilon235]
    have hstep : (zeroCount182 (2 * T + 1) : ℝ) * (2 * epsilon235 T)
        ≤ (8 * zeroCountConst189 * T * Real.log (T + 2))
          * (2 * (goodHeightConst235 / Real.log (T + 2))) := by
      rw [h2eps]
      exact mul_le_mul_of_nonneg_right hN'
        (by have := goodHeightConst235_pos; positivity)
    refine hstep.trans_lt ?_
    have hrewrite : (8 * zeroCountConst189 * T * Real.log (T + 2))
          * (2 * (goodHeightConst235 / Real.log (T + 2)))
        = 16 * zeroCountConst189 * T * goodHeightConst235 := by
      field_simp
      ring
    rw [hrewrite, goodHeightConst235]
    rw [show 16 * zeroCountConst189 * T * (1 / (32 * zeroCountConst189 + 1))
        = T * (16 * zeroCountConst189 / (32 * zeroCountConst189 + 1)) by field_simp]
    have hlt : 16 * zeroCountConst189 / (32 * zeroCountConst189 + 1) < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hmul := mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < T)
    linarith
  -- the `χ₃` term
  have h2 : (((finite_im_chi339 T).toFinset.card : ℕ) : ℝ)
        * (2 * (goodHeightChiConst339 / Real.log (T + 2))) ≤ T / 2 := by
    have hcard := card_im_chi339_le T (by linarith)
    have hstep : (((finite_im_chi339 T).toFinset.card : ℕ) : ℝ)
          * (2 * (goodHeightChiConst339 / Real.log (T + 2)))
        ≤ (chiCountConst339 * (T + 3) * (2 * Real.log (T + 2)))
          * (2 * (goodHeightChiConst339 / Real.log (T + 2))) :=
      mul_le_mul_of_nonneg_right hcard
        (by have := goodHeightChiConst339_pos; positivity)
    refine hstep.trans ?_
    have hrewrite : (chiCountConst339 * (T + 3) * (2 * Real.log (T + 2)))
          * (2 * (goodHeightChiConst339 / Real.log (T + 2)))
        = 4 * goodHeightChiConst339 * chiCountConst339 * (T + 3) := by
      field_simp
      ring
    rw [hrewrite, goodHeightChiConst339]
    rw [show 4 * (1 / (32 * chiCountConst339 + 1)) * chiCountConst339 * (T + 3)
        = (4 * chiCountConst339 / (32 * chiCountConst339 + 1)) * (T + 3) by ring]
    have hle : 4 * chiCountConst339 / (32 * chiCountConst339 + 1) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by have := chiCountConst339_nonneg; linarith)]
      have := chiCountConst339_nonneg
      linarith
    have hT1 : (1 : ℝ) ≤ T := by linarith
    have hfinal : (1 / 8 : ℝ) * (T + 3) ≤ T / 2 := by linarith
    exact (mul_le_mul_of_nonneg_right hle (by linarith)).trans hfinal
  linarith

/-- **Good height for both factors.** For `T ≥ 3` there is `Tg ∈ [T, 2T]` at
distance `≥ goodHeightConst235/log(T+2)` from every `ζ`-zero height and
`≥ goodHeightChiConst339/log(T+2)` from every `L(χ₃)`-zero height. -/
theorem exists_good_height_both339 {T : ℝ} (hT : 3 ≤ T) :
    ∃ Tg : ℝ, T ≤ Tg ∧ Tg ≤ 2 * T ∧
      (∀ ρ : Zero190, goodHeightConst235 / Real.log (T + 2) ≤ |Tg - ((ρ : ℂ).im)|) ∧
      (∀ ρ : ZeroChi234, goodHeightChiConst339 / Real.log (T + 2) ≤ |Tg - ((ρ : ℂ).im)|) := by
  have hlt := count_mul_epsilon_both339_lt T hT
  have hsmall : ENNReal.ofReal ((zeroCount182 (2 * T + 1) : ℝ) * (2 * epsilon235 T)
      + (((finite_im_chi339 T).toFinset.card : ℕ) : ℝ)
        * (2 * (goodHeightChiConst339 / Real.log (T + 2)))) < ENNReal.ofReal T := by
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith : (0 : ℝ) < T)]
    exact hlt
  obtain ⟨T', hT', hgoodζ, hgoodχ⟩ := exists_height_avoiding_both339 T hT hsmall
  exact ⟨T', hT'.1, hT'.2, fun ρ => by
      have := hgoodζ ρ
      rwa [epsilon235] at this, hgoodχ⟩

/-! ## 5. The good-height edge predicate -/

/-- **Perron edge input at a good height** (named `Prop`, not an axiom).  For the
counting constant `κ` there is `Ke ≥ 0` such that for every `c₀ > 0`, eventually
in `X`, for every `Tg ∈ [height199 X, 2·height199 X]` at distance
`≥ goodHeightConst235/log(height199 X + 2)` from every `ζ`-zero height and
`≥ goodHeightChiConst339/log(height199 X + 2)` from every `L(χ₃)`-zero height,
the three Perron edge integrals at height `Tg` and
`σ₀ = 1 − c₀/log(Tg+2)` are `≤ Ke·X/(log X)²`.

This is `KEdgeBound237` with the fixed height `height199 X` replaced by a good
height `Tg`; the horizontal half is accessible at a good height (BC step), the
vertical half is the same analytic content.  It is not proved here. -/
def KEdgeBoundGoodHeight237 (κ : ℝ) : Prop :=
  ∃ Ke : ℝ, 0 ≤ Ke ∧ ∀ c0 : ℝ, 0 < c0 → ∀ᶠ X : ℕ in atTop, ∀ Tg : ℝ,
    height199 X ≤ Tg → Tg ≤ 2 * height199 X →
    (∀ ρ : Zero190, goodHeightConst235 / Real.log (height199 X + 2)
      ≤ |Tg - ((ρ : ℂ).im)|) →
    (∀ ρ : ZeroChi234, goodHeightChiConst339 / Real.log (height199 X + 2)
      ≤ |Tg - ((ρ : ℂ).im)|) →
    (∫ t in (-Tg)..Tg,
        ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
          (((1 - c0 / Real.log (Tg + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
      + (∫ σ in (1 - c0 / Real.log (Tg + 2))..(1 + 1 / Real.log (X : ℝ)),
          ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
            ((σ : ℂ) + ((-Tg : ℝ) : ℂ) * Complex.I)‖)
      + (∫ σ in (1 - c0 / Real.log (Tg + 2))..(1 + 1 / Real.log (X : ℝ)),
          ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
            ((σ : ℂ) + ((Tg : ℝ) : ℂ) * Complex.I)‖)
      ≤ Ke * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-! ## 6. The Dedekind `ψ`-rate from the good-height edge input -/

/-- **Dedekind `ψ`-rate at `ℚ(ω)` from the good-height edge input.** Let
`κ > 0`, `C ≥ 0` be a counting package for `K₃ = ℚ(ω)` at `θ = 1/2`.  If
`KEdgeBoundGoodHeight237 κ` holds, then `DedekindPsiRate226`.

Proof: same Perron rectangle as `dedekindPsiRate226_of_edge237`, at the
height `Tg` selected by `exists_good_height_both339`: the rectangle bound
`psiK_rect230` at `Tg` (with `σ₀ = 1 − c0/log(Tg+2)` and `ZKRect230` from
`zKRect230_three237_of_counting`), the Perron term balance at `Tg ≥ T`, and
the edge sum from the predicate. -/
theorem dedekindPsiRate226_of_edgeGoodHeight237 {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (CyclotomicField 3 ℚ) x) - κ * x| ≤ C * x ^ ((1 : ℝ) / 2))
    (hedge : KEdgeBoundGoodHeight237 κ) :
    DedekindPsiRate226 := by
  obtain ⟨Ke, hKe, hedge'⟩ := hedge
  obtain ⟨c0, hc0, hZR⟩ :=
    zKRect230_three237_of_counting (θ := (1 : ℝ) / 2) (by norm_num) hκ hC hbound
  obtain ⟨Xe, hXe⟩ := Filter.eventually_atTop.mp (hedge' c0 hc0)
  obtain ⟨XΛ, hXΛ⟩ := exists_vonMangoldt_half_le200
  obtain ⟨Xbig, hXbig⟩ := exists_nat_ge (Real.exp (Real.exp (2 * c0 + 2)))
  refine ⟨1602 + (2 * Real.pi)⁻¹ * Ke, by positivity,
    max (max Xe XΛ) (max Xbig 3), fun X hX => ?_⟩
  have hXe' : Xe ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXΛ' : XΛ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXbig' : Xbig ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX3 : 3 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hXbigR : Real.exp (Real.exp (2 * c0 + 2)) ≤ (X : ℝ) :=
    le_trans hXbig (by exact_mod_cast hXbig')
  have hXposR : (0 : ℝ) < (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    linarith
  set L : ℝ := Real.log (X : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := one_le_log_three237 hX3
  have hLpos : (0 : ℝ) < L := by linarith
  set T : ℝ := height199 X with hTdef
  have hT4 : T = L ^ 4 := by rw [hTdef, height199, ← hLdef]
  -- `log L ≥ 2c₀ + 2`, hence `log(T+2) ≥ 2c₀ + 2`
  have hLge : 2 * c0 + 2 ≤ Real.log L := by
    have h1 : Real.exp (2 * c0 + 2) ≤ L := by
      have h := Real.log_le_log (Real.exp_pos (Real.exp (2 * c0 + 2))) hXbigR
      rwa [Real.log_exp, ← hLdef] at h
    have h2 := Real.log_le_log (Real.exp_pos (2 * c0 + 2)) h1
    rwa [Real.log_exp] at h2
  have hL2 : (2 : ℝ) ≤ L := by
    have h := Real.log_le_sub_one_of_pos hLpos
    linarith
  have hT2 : (2 : ℝ) ≤ T := by
    rw [hT4]
    have h : (2 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL2 4
    norm_num at h
    linarith
  have hT3 : 3 ≤ T := by
    rw [hT4]
    have h : (2 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL2 4
    norm_num at h
    linarith
  have hlogT2 : 2 * c0 + 2 ≤ Real.log (T + 2) := by
    have hTL : L ≤ T + 2 := by
      rw [hT4]
      have h3 : (1 : ℝ) ≤ L ^ 3 := by
        have h := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hL1 3
        simpa using h
      calc L = L * 1 := (mul_one L).symm
        _ ≤ L * L ^ 3 := by nlinarith
        _ = L ^ 4 := by ring
        _ ≤ L ^ 4 + 2 := by linarith
    have h := Real.log_le_log hLpos hTL
    linarith
  -- select the good height `Tg`
  obtain ⟨Tg, hTg1, hTg2, hgoodζ, hgoodχ⟩ := exists_good_height_both339 hT3
  have hTg2' : (2 : ℝ) ≤ Tg := le_trans hT2 hTg1
  have hlogTg : 2 * c0 + 2 ≤ Real.log (Tg + 2) := by
    have hmono : Real.log (T + 2) ≤ Real.log (Tg + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  have hlogTgpos : (0 : ℝ) < Real.log (Tg + 2) := by linarith
  -- `σ₀ = 1 − c₀/log(Tg+2)` lies in `(1/2, 1)`
  have hσ1 : 1 - c0 / Real.log (Tg + 2) < 1 := by
    have h : 0 < c0 / Real.log (Tg + 2) := div_pos hc0 hlogTgpos
    linarith
  have hσpos : 0 < 1 - c0 / Real.log (Tg + 2) := by
    have hlt : c0 / Real.log (Tg + 2) < 1 := by
      rw [div_lt_one hlogTgpos]
      linarith
    linarith
  have hσhalf : (1 : ℝ) / 2 < 1 - c0 / Real.log (Tg + 2) := by
    have hle : c0 / Real.log (Tg + 2) ≤ c0 / (2 * c0 + 2) :=
      div_le_div_of_nonneg_left hc0.le (by linarith) hlogTg
    have hlt : c0 / (2 * c0 + 2) < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * c0 + 2)]
      linarith
    linarith
  have hZF : ZKRect230 (CyclotomicField 3 ℚ) κ (1 - c0 / Real.log (Tg + 2))
      (1 + 1 / Real.log (X : ℝ)) Tg :=
    hZR hTg2' (by linarith) le_rfl
  have hrect := psiK_rect230 (K := CyclotomicField 3 ℚ) (κ := κ) (θ := (1 : ℝ) / 2)
    (C := C) (by norm_num) hκ hC hbound hX3 hTg2' hσpos hσhalf hσ1 hZF
  have hcoef : (200 * (Module.finrank ℚ (CyclotomicField 3 ℚ) : ℝ)) = 400 := by
    rw [finrank_three226]
    norm_num
  rw [hcoef] at hrect
  -- the edge sum is the predicate
  have hEdges : (∫ t in (-Tg)..Tg,
        ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
          (((1 - c0 / Real.log (Tg + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
      + (∫ σ in (1 - c0 / Real.log (Tg + 2))..(1 + 1 / Real.log (X : ℝ)),
          ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
            ((σ : ℂ) + ((-Tg : ℝ) : ℂ) * Complex.I)‖)
      + (∫ σ in (1 - c0 / Real.log (Tg + 2))..(1 + 1 / Real.log (X : ℝ)),
          ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
            ((σ : ℂ) + ((Tg : ℝ) : ℂ) * Complex.I)‖)
      ≤ Ke * (X : ℝ) / L ^ 2 := by
    have hXedge := hXe X hXe'
    have h := hXedge Tg hTg1 hTg2 hgoodζ hgoodχ
    rwa [← hLdef] at h
  have hmain : 400 * ((X : ℝ) * (1 + L) ^ 2 / Tg) ≤ 1600 * ((X : ℝ) / L ^ 2) := by
    have hpb := perron_term_balance199 hX3
    rw [← hTdef, ← hLdef] at hpb
    have hdiv : (X : ℝ) * (1 + L) ^ 2 / Tg ≤ (X : ℝ) * (1 + L) ^ 2 / T :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hTg1
    calc 400 * ((X : ℝ) * (1 + L) ^ 2 / Tg)
        ≤ 400 * ((X : ℝ) * (1 + L) ^ 2 / T) := by linarith
      _ = 2 * (200 * (X : ℝ) * (1 + L) ^ 2 / T) := by ring
      _ ≤ 2 * (800 * ((X : ℝ) / L ^ 2)) := by linarith
      _ = 1600 * ((X : ℝ) / L ^ 2) := by ring
  have hjump : LambdaK (CyclotomicField 3 ℚ) X / 2 ≤ 2 * ((X : ℝ) / L ^ 2) := by
    have hΛK : LambdaK (CyclotomicField 3 ℚ) X
        ≤ 2 * ArithmeticFunction.vonMangoldt X := by
      have h := LambdaK_le_finrank_mul_vonMangoldt (K := CyclotomicField 3 ℚ) X
      rw [finrank_three226] at h
      norm_num at h
      exact h
    have hΛ := hXΛ X hXΛ'
    rw [← hLdef] at hΛ
    have hnn : (0 : ℝ) ≤ LambdaK (CyclotomicField 3 ℚ) X := LambdaK_nonneg _ _
    nlinarith
  have hπ : (2 * Real.pi)⁻¹ *
      ((∫ t in (-Tg)..Tg,
          ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
            (((1 - c0 / Real.log (Tg + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
        + (∫ σ in (1 - c0 / Real.log (Tg + 2))..(1 + 1 / Real.log (X : ℝ)),
            ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
              ((σ : ℂ) + ((-Tg : ℝ) : ℂ) * Complex.I)‖)
        + (∫ σ in (1 - c0 / Real.log (Tg + 2))..(1 + 1 / Real.log (X : ℝ)),
            ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
              ((σ : ℂ) + ((Tg : ℝ) : ℂ) * Complex.I)‖))
      ≤ (2 * Real.pi)⁻¹ * (Ke * (X : ℝ) / L ^ 2) :=
    mul_le_mul_of_nonneg_left hEdges (by positivity)
  calc |psiK (CyclotomicField 3 ℚ) X - (X : ℝ)|
      ≤ 400 * ((X : ℝ) * (1 + L) ^ 2 / Tg)
          + LambdaK (CyclotomicField 3 ℚ) X / 2
          + (2 * Real.pi)⁻¹ *
            ((∫ t in (-Tg)..Tg,
                ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
                  (((1 - c0 / Real.log (Tg + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
            + (∫ σ in (1 - c0 / Real.log (Tg + 2))..(1 + 1 / Real.log (X : ℝ)),
                ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
                  ((σ : ℂ) + ((-Tg : ℝ) : ℂ) * Complex.I)‖)
            + (∫ σ in (1 - c0 / Real.log (Tg + 2))..(1 + 1 / Real.log (X : ℝ)),
                ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
                  ((σ : ℂ) + ((Tg : ℝ) : ℂ) * Complex.I)‖)) := hrect
    _ ≤ 1600 * ((X : ℝ) / L ^ 2) + 2 * ((X : ℝ) / L ^ 2)
          + (2 * Real.pi)⁻¹ * (Ke * (X : ℝ) / L ^ 2) := by
        linarith [hmain, hjump, hπ]
    _ = (1602 + (2 * Real.pi)⁻¹ * Ke) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        rw [hLdef]
        ring

/-- **Dedekind `ψ`-rate at `ℚ(ω)` from the good-height edge input, counting
discharged.** The counting constant is the Phase 90 one
(`Classical.choose counting_three237`), so the only remaining input is
`KEdgeBoundGoodHeight237` at that constant. -/
theorem dedekindPsiRate226_of_edgeGoodHeight237_auto
    (hedge : KEdgeBoundGoodHeight237 (Classical.choose counting_three237)) :
    DedekindPsiRate226 := by
  obtain ⟨hκ, C, hC, hbound⟩ := Classical.choose_spec (counting_three237)
  exact dedekindPsiRate226_of_edgeGoodHeight237 hκ hC hbound hedge

end

end ProofGen.Erdos479
