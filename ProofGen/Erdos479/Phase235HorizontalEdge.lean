module

public import ProofGen.Erdos479.Phase200PsiRateWired
public import ProofGen.Erdos479.Phase191CircleSelection
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Phase 235: a good height for the horizontal-edge bound `HorizontalEdgeBound200`

## Goal and outcome

`HorizontalEdgeBound200 Ch` (`Phase200PsiRateWired.lean:86`) is the named input

`∀ σ T, 3 ≤ T → 1/2 ≤ σ → σ ≤ 2 → ∀ t, |t| = T → ‖ζ'/ζ(σ+it)‖ ≤ Ch·(log(T+2))²`.

**Tier C (proved here): the good-height selection.** From `N(T) ≪ T log T`
(Phase 181/182) we prove that for every `T ≥ 3` there is `T' ∈ [T, 2T]` at
distance `≥ c₁/log(T+2)` from *every* nontrivial zero height
(`exists_good_height235`), with an explicit constant `c₁ = 1/(32C+1)` where
`C` is the Phase 182 zero-count constant. This is the analogue for the
imaginary coordinate of Phase 191's circle selection, and it is the first
ingredient of the Borel–Carathéodory route to the horizontal-edge bound
(`research/wave1/DISC_1_analytic.md`, Idea 1). We also package the
consequence that matters for BC: the disc of radius `r < c₁/log(T+2)` around
`σ + iT'`, `σ ∈ [1/2, 2]`, is zero-free for `ζ` (`riemannZeta_ne_zero_on_ball235`,
`exists_good_height_ball235`).

## The literal `HorizontalEdgeBound200` is false

The definition quantifies over *all* `T ≥ 3` and all `σ ∈ [1/2, 2]`. Let
`ρ = β + iγ` be a nontrivial zero with `|γ| ≥ 3` and `β ∈ [1/2, 1)`
(every zero has `0 < β < 1`; if `β < 1/2` use the mirror zero `1 - ρ`), and
take `T = |γ|`, `t = γ`. For `σ ≠ β` near `β`, `ζ(σ+iγ) ≠ 0` and
`‖ζ'/ζ(σ+iγ)‖ → ∞` as `σ → β` (the zero has finite order `m ≥ 1`, so
locally `ζ = (s-ρ)^m g` with `g(ρ) ≠ 0` and `ζ'/ζ = m/(s-ρ) + g'/g`).
Hence for `σ` close enough to `β`, `‖ζ'/ζ(σ+iγ)‖ > Ch·(log(T+2))²`, and
`HorizontalEdgeBound200 Ch` fails for every `Ch`.

**Blocker (honest):** the refutation cannot be made unconditional in the
current tree because *no nontrivial zero of `ζ` is known to exist* in Lean:
there is no existence theorem for a zero of `ζ` in `0 < Re s < 1` anywhere in
the project or Mathlib (`Mathlib/NumberTheory/LSeries/HardyZ.lean` provides
only the tooling `hardyZ_eq_zero_iff`/`continuous_hardyZ`;
`riemannZeta_eq_zero_iff_of_re_nonpos` covers only the trivial zeros). The
refutation is therefore formalized as the conditional theorem
`not_horizontalEdgeBound200_of_zero`: if a zero with `|Im ρ| ≥ 3` and
`1/2 ≤ Re ρ` exists, `HorizontalEdgeBound200 Ch` is false for every `Ch`
(the limit argument at the zero uses `AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff`
for the local factorization `ζ =ᶠ (z-ρ)^m·g`). The corrected replacement
used below is `HorizontalEdgeBoundGoodHeight235`, which asks the same bound
only at a good height `T' ∈ [T, 2T]` (where no zero is close) and is exactly
what the Borel–Carathéodory argument of DISC_1 Idea 1 proves.

## What is not done (tier B is open)

The pointwise bound at a good height itself (tier B) needs the BC chain
`|ζ(1+it)| ≥ c/log^B t` → overlapping discs across `[1/2, 1]` → `log|ζ| ≥ -O(log²T)`;
none of the three links is in the tree, and Phase 177's audit
(`Phase177SharpWidth.lean`, "the BC obstruction") shows the naive disc argument
fails without the propagation. This file supplies the disc-selection half.

## Main results

* `epsilon235`/`goodHeightConst235`: the margin `c₁/log(T+2)`.
* `volume_forbiddenIm235_le`: the forbidden heights have measure `≤ 2ε·N(2T+1)`.
* `exists_height_avoiding235`: measure `< T` gives a height in `[T,2T]` avoiding
  every zero height by `ε`.
* `exists_good_height235` (tier C): the good height exists for all `T ≥ 3`.
* `riemannZeta_ne_zero_on_ball235`: the zero-free disc at a good height.
* `exists_good_height_ball235`: selection + zero-free disc in one statement.
* `HorizontalEdgeBoundGoodHeight235`: the corrected named predicate.
* `not_horizontalEdgeBound200_of_zero`: the literal predicate is false once a
  zero with `|Im| ≥ 3` and `Re ≥ 1/2` exists (conditional: zero existence is
  not formalized in the tree).

No `sorry`/`admit`/`native_decide`/axioms are used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical MeasureTheory
open scoped Topology ENNReal

noncomputable section

/-! ## 1. The margin and its elementary properties -/

/-- The good-height margin constant `c₁ = 1/(32·C + 1)`, where `C` is the
zero-count constant of Phase 182 (`zeroCountConst189`). -/
noncomputable def goodHeightConst235 : ℝ := 1 / (32 * zeroCountConst189 + 1)

/-- The height margin `ε(T) = c₁ / log(T+2)` at height window `[T, 2T]`. -/
noncomputable def epsilon235 (T : ℝ) : ℝ := goodHeightConst235 / Real.log (T + 2)

theorem goodHeightConst235_pos : 0 < goodHeightConst235 := by
  have hC := zeroCountConst189_nonneg
  rw [goodHeightConst235]
  positivity

theorem goodHeightConst235_le_one : goodHeightConst235 ≤ 1 := by
  have hC := zeroCountConst189_nonneg
  rw [goodHeightConst235, div_le_one (by positivity)]
  linarith

theorem epsilon235_pos {T : ℝ} (hT : 3 ≤ T) : 0 < epsilon235 T := by
  have hlog : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  rw [epsilon235]
  exact div_pos goodHeightConst235_pos hlog

theorem epsilon235_le_one {T : ℝ} (hT : 3 ≤ T) : epsilon235 T ≤ 1 := by
  have hlog1 : 1 ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < T + 2)]
    linarith [Real.exp_one_lt_three]
  have hlog : 0 < Real.log (T + 2) := by linarith
  rw [epsilon235, div_le_one hlog]
  exact le_trans goodHeightConst235_le_one hlog1

/-! ## 2. The forbidden heights -/

/-- The forbidden heights in `[T, 2T]`: those within `ε` of the imaginary part
of some nontrivial zero of `ζ`. -/
def forbiddenIm235 (T ε : ℝ) : Set ℝ :=
  {t : ℝ | t ∈ Set.Icc T (2 * T) ∧ ∃ ρ : Zero190, |t - ((ρ : ℂ).im)| < ε}

/-! ## 3. Zeros in a height window are finite, and counted by `N(T)` -/

/-- The nontrivial zeros with `|Im ρ| ≤ 2T+1` form a finite set. -/
theorem finite_zero190_im235 (T : ℝ) :
    {ρ : Zero190 | |((ρ : ℂ).im)| ≤ 2 * T + 1}.Finite := by
  have himage :
      ((fun ρ : Zero190 => (ρ : ℂ)) '' {ρ : Zero190 | |((ρ : ℂ).im)| ≤ 2 * T + 1}) ⊆
        zeroSet182 (2 * T + 1) := by
    rintro _ ⟨ρ, hρ, rfl⟩
    exact ⟨ρ.2.1, ρ.2.2.1, hρ, ρ.2.2.2⟩
  exact Set.Finite.of_finite_image ((finite_zeroSet182 (2 * T + 1)).subset himage)
    Subtype.coe_injective.injOn

/-- The number of nontrivial zeros with `|Im ρ| ≤ 2T+1` is at most `N(2T+1)`. -/
theorem card_zero190_im235_le (T : ℝ) :
    (finite_zero190_im235 T).toFinset.card ≤ zeroCount182 (2 * T + 1) := by
  have hcard :
      ((finite_zero190_im235 T).toFinset.image (fun ρ : Zero190 => (ρ : ℂ))).card =
        (finite_zero190_im235 T).toFinset.card :=
    Finset.card_image_of_injective _ Subtype.coe_injective
  rw [← hcard]
  refine Finset.card_le_card ?_
  intro x hx
  obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hx
  rw [Set.Finite.mem_toFinset] at hρ ⊢
  exact ⟨ρ.2.1, ρ.2.2.1, hρ, ρ.2.2.2⟩

/-! ## 4. The measure of the forbidden set -/

/-- The forbidden set is contained in the union of the `2ε`-intervals around
the zero heights with `|Im ρ| ≤ 2T+1`. -/
theorem forbiddenIm235_subset_iUnion (T ε : ℝ) (hε1 : ε ≤ 1) :
    forbiddenIm235 T ε ⊆
      ⋃ ρ ∈ (finite_zero190_im235 T).toFinset,
        Set.Ioo (((ρ : ℂ).im) - ε) (((ρ : ℂ).im) + ε) := by
  rintro t ⟨ht, ρ, hρt⟩
  have hlt := abs_lt.mp hρt
  have hT0 : 0 ≤ T := by linarith [ht.1, ht.2]
  have him : |((ρ : ℂ).im)| ≤ 2 * T + 1 := by
    have h1 : t < ((ρ : ℂ).im) + ε := by linarith [hlt.2]
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have htabs : |t| ≤ 2 * T := by
      rw [abs_of_nonneg ht0]
      exact ht.2
    have hsplit : |((ρ : ℂ).im)| ≤ |((ρ : ℂ).im) - t| + |t| := by
      calc |((ρ : ℂ).im)| = |(((ρ : ℂ).im) - t) + t| := by ring_nf
        _ ≤ |((ρ : ℂ).im) - t| + |t| := abs_add_le _ _
    have hdiff : |((ρ : ℂ).im) - t| < ε := by
      rw [abs_sub_comm]
      exact hρt
    linarith
  refine Set.mem_iUnion₂.mpr ⟨ρ, ?_, ?_⟩
  · show ρ ∈ (finite_zero190_im235 T).toFinset
    rw [Set.Finite.mem_toFinset]
    exact him
  · exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩

/-- **Measure bound.** The forbidden set has measure at most
`2ε · N(2T+1)`: it is a union of `N(2T+1)` intervals of length `2ε`. -/
theorem volume_forbiddenIm235_le (T ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    volume (forbiddenIm235 T ε) ≤
      ENNReal.ofReal ((zeroCount182 (2 * T + 1) : ℝ) * (2 * ε)) := by
  have hsub := forbiddenIm235_subset_iUnion T ε hε1
  have hmono : volume (forbiddenIm235 T ε) ≤
      volume (⋃ ρ ∈ (finite_zero190_im235 T).toFinset,
        Set.Ioo (((ρ : ℂ).im) - ε) (((ρ : ℂ).im) + ε)) :=
    measure_mono hsub
  refine hmono.trans ?_
  have hunion : volume (⋃ ρ ∈ (finite_zero190_im235 T).toFinset,
        Set.Ioo (((ρ : ℂ).im) - ε) (((ρ : ℂ).im) + ε)) ≤
      ∑ ρ ∈ (finite_zero190_im235 T).toFinset,
        volume (Set.Ioo (((ρ : ℂ).im) - ε) (((ρ : ℂ).im) + ε)) :=
    measure_biUnion_finset_le _ _
  refine hunion.trans ?_
  have hsum : ∑ ρ ∈ (finite_zero190_im235 T).toFinset,
        volume (Set.Ioo (((ρ : ℂ).im) - ε) (((ρ : ℂ).im) + ε)) =
      ENNReal.ofReal (((finite_zero190_im235 T).toFinset.card : ℝ) * (2 * ε)) := by
    have hterm : ∀ ρ ∈ (finite_zero190_im235 T).toFinset,
        volume (Set.Ioo (((ρ : ℂ).im) - ε) (((ρ : ℂ).im) + ε)) = ENNReal.ofReal (2 * ε) := by
      intro ρ _
      rw [Real.volume_Ioo]
      congr 1
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [hsum]
  refine ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_zero190_im235_le T

/-! ## 5. Selecting a height -/

/-- **Selection.** If the forbidden set has measure `< T`, then `[T, 2T]`
contains a height avoiding every zero height by `ε`. -/
theorem exists_height_avoiding235 (T ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsmall : ENNReal.ofReal ((zeroCount182 (2 * T + 1) : ℝ) * (2 * ε)) < ENNReal.ofReal T) :
    ∃ T' ∈ Set.Icc T (2 * T), ∀ ρ : Zero190, ε ≤ |T' - ((ρ : ℂ).im)| := by
  by_contra h
  push Not at h
  have hcover : Set.Icc T (2 * T) ⊆ forbiddenIm235 T ε := fun t ht => ⟨ht, h t ht⟩
  have hvol : volume (Set.Icc T (2 * T)) ≤ volume (forbiddenIm235 T ε) := measure_mono hcover
  have hIcc : volume (Set.Icc T (2 * T)) = ENNReal.ofReal T := by
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [hIcc] at hvol
  exact absurd (hvol.trans (volume_forbiddenIm235_le T ε hε0 hε1)) (not_le.mpr hsmall)

/-! ## 6. Arithmetic with the zero-count constant -/

/-- Arithmetic core: `N(2T+1)·2ε(T) < T` for `T ≥ 3`, from
`N(2T+1) ≤ C(2T+3)log(2T+3)` and `ε = c₁/log(T+2)`, `c₁ = 1/(32C+1)`. -/
theorem count_mul_epsilon235_lt (T : ℝ) (hT : 3 ≤ T) :
    (zeroCount182 (2 * T + 1) : ℝ) * (2 * epsilon235 T) < T := by
  have hC := zeroCountConst189_nonneg
  have hlogT : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hN := zeroCount182_le_const189 (2 * T + 1) (by linarith)
  rw [show 2 * T + 1 + 2 = 2 * T + 3 by ring] at hN
  -- `log (2T+3) ≤ 2 log (T+2)` from `2T+3 ≤ (T+2)^2`
  have hlog_le : Real.log (2 * T + 3) ≤ 2 * Real.log (T + 2) := by
    have hsq : 2 * T + 3 ≤ (T + 2) ^ 2 := by nlinarith [sq_nonneg (T + 1)]
    calc Real.log (2 * T + 3) ≤ Real.log ((T + 2) ^ 2) :=
          Real.log_le_log (by linarith) hsq
      _ = 2 * Real.log (T + 2) := by
          rw [Real.log_pow]
          push_cast
          ring
  -- `2T+3 ≤ 4T`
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
  have hε0' : 0 ≤ 2 * (goodHeightConst235 / Real.log (T + 2)) := by
    have h := epsilon235_pos hT
    rw [epsilon235] at h
    linarith
  have hstep : (zeroCount182 (2 * T + 1) : ℝ) * (2 * epsilon235 T) ≤
      (8 * zeroCountConst189 * T * Real.log (T + 2)) *
        (2 * (goodHeightConst235 / Real.log (T + 2))) := by
    rw [epsilon235]
    exact mul_le_mul_of_nonneg_right hN' hε0'
  refine hstep.trans_lt ?_
  have hrewrite : (8 * zeroCountConst189 * T * Real.log (T + 2)) *
        (2 * (goodHeightConst235 / Real.log (T + 2))) =
      16 * zeroCountConst189 * T * goodHeightConst235 := by
    field_simp
    ring
  rw [hrewrite, goodHeightConst235]
  rw [mul_one_div, div_lt_iff₀ (by linarith [zeroCountConst189_nonneg] :
    (0 : ℝ) < 32 * zeroCountConst189 + 1)]
  have hpos : 0 < T * (16 * zeroCountConst189 + 1) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

/-! ## 7. The good height exists (tier C) -/

/-- **Good height (tier C, Phase 235).** There is `c₁ > 0` such that for every
`T ≥ 3` some `T' ∈ [T, 2T]` is at distance `≥ c₁/log(T+2)` from the imaginary
part of every nontrivial zero of `ζ`. Explicitly `c₁ = 1/(32C+1)` with `C`
the Phase 182 zero-count constant.

Proof: the forbidden heights in `[T,2T]` form `N(2T+1)` intervals of length
`2ε`, so their measure is `≤ 2ε·N(2T+1) ≤ 16CT/(32C+1) < T = |[T,2T]|`;
hence `[T,2T]` is not covered. -/
theorem exists_good_height235 :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ T : ℝ, 3 ≤ T →
      ∃ T' : ℝ, T ≤ T' ∧ T' ≤ 2 * T ∧
        ∀ ρ : Zero190, c₁ / Real.log (T + 2) ≤ |T' - ((ρ : ℂ).im)| := by
  refine ⟨goodHeightConst235, goodHeightConst235_pos, fun T hT => ?_⟩
  have hsmall : ENNReal.ofReal ((zeroCount182 (2 * T + 1) : ℝ) * (2 * epsilon235 T)) <
      ENNReal.ofReal T := by
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith : (0 : ℝ) < T)]
    exact count_mul_epsilon235_lt T hT
  obtain ⟨T', hT', hgood⟩ := exists_height_avoiding235 T (epsilon235 T)
    (epsilon235_pos hT).le (epsilon235_le_one hT) hsmall
  exact ⟨T', hT'.1, hT'.2, hgood⟩

/-! ## 8. The zero-free disc at a good height -/

/-- **Zero-free disc at a good height.** If `T' ∈ [T,2T]` is at distance
`≥ c₁/log(T+2)` from every zero height, `σ ∈ [1/2, 2]`, and
`r < c₁/log(T+2)`, `r ≤ 1`, then the disc `‖z - (σ+iT')‖ < r` contains no zero
of `ζ`.

Any zero `z` of `ζ` in the disc is nontrivial: `z.re ≥ 0` would give a
trivial zero `-2(n+1)` with imaginary part `0`, but `|z.im| ≥ T - r ≥ 2`; and
`z.re ≥ 1` is impossible by `riemannZeta_ne_zero_of_one_le_re`. So it is a
`Zero190`, contradicting the distance estimate
`|T' - z.im| ≤ ‖z - (σ+iT')‖ < r < c₁/log(T+2)`. -/
theorem riemannZeta_ne_zero_on_ball235 {c₁ T T' σ r : ℝ}
    (hgood : ∀ ρ : Zero190, c₁ / Real.log (T + 2) ≤ |T' - ((ρ : ℂ).im)|)
    (hT : 3 ≤ T) (hT' : T ≤ T') (_hT'2 : T' ≤ 2 * T)
    (_hσ1 : 1 / 2 ≤ σ) (_hσ2 : σ ≤ 2)
    (hr : r < c₁ / Real.log (T + 2)) (hr1 : r ≤ 1)
    {z : ℂ} (hz : ‖z - ((σ : ℂ) + (T' : ℂ) * Complex.I)‖ < r) :
    riemannZeta z ≠ 0 := by
  intro hz0
  have him : |z.im - T'| ≤ ‖z - ((σ : ℂ) + (T' : ℂ) * Complex.I)‖ := by
    calc |z.im - T'| = |(z - ((σ : ℂ) + (T' : ℂ) * Complex.I)).im| := by simp
      _ ≤ ‖z - ((σ : ℂ) + (T' : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
  have him_lt : |z.im - T'| < r := lt_of_le_of_lt him hz
  have hT3 : 3 ≤ |T'| := by
    calc 3 ≤ T := hT
      _ ≤ T' := hT'
      _ ≤ |T'| := le_abs_self T'
  -- `z.re > 0`: otherwise `z` is a trivial zero with `im = 0`, too far from `T'`.
  have hzre0 : 0 < z.re := by
    by_contra h
    push Not at h
    obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos h).mp hz0
    have him0 : z.im = 0 := by rw [hn]; simp
    have hlt : |T'| < r := by
      have h1 : |0 - T'| < r := by rwa [him0] at him_lt
      rwa [zero_sub, abs_neg] at h1
    linarith
  -- `z.re < 1`: else `ζ z ≠ 0` on the half-plane `Re ≥ 1`.
  have hzre1 : z.re < 1 := by
    by_contra h
    push Not at h
    exact riemannZeta_ne_zero_of_one_le_re h hz0
  let ρ : Zero190 := ⟨z, hzre0, hzre1, hz0⟩
  have hdist := hgood ρ
  have hnorm : |T' - z.im| ≤ ‖z - ((σ : ℂ) + (T' : ℂ) * Complex.I)‖ := by
    calc |T' - z.im| = |(z - ((σ : ℂ) + (T' : ℂ) * Complex.I)).im| := by simp [abs_sub_comm]
      _ ≤ ‖z - ((σ : ℂ) + (T' : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
  have hlt : |T' - z.im| < r := lt_of_le_of_lt hnorm hz
  have := abs_sub_comm T' z.im
  linarith [hdist, hlt, hr]

/-- **Selection + zero-free disc (Phase 235).** There is `c₁ > 0` such that for
every `T ≥ 3` there is a good height `T' ∈ [T,2T]`, and for every
`σ ∈ [1/2, 2]` the disc of radius `r < c₁/log(T+2)` (and `r ≤ 1`) around
`σ + iT'` is zero-free for `ζ`. -/
theorem exists_good_height_ball235 :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ T : ℝ, 3 ≤ T →
      ∃ T' : ℝ, T ≤ T' ∧ T' ≤ 2 * T ∧
        (∀ ρ : Zero190, c₁ / Real.log (T + 2) ≤ |T' - ((ρ : ℂ).im)|) ∧
        ∀ (σ r : ℝ), 1 / 2 ≤ σ → σ ≤ 2 → r < c₁ / Real.log (T + 2) → r ≤ 1 →
          ∀ z : ℂ, ‖z - ((σ : ℂ) + (T' : ℂ) * Complex.I)‖ < r → riemannZeta z ≠ 0 := by
  obtain ⟨c₁, hc₁, hsel⟩ := exists_good_height235
  refine ⟨c₁, hc₁, fun T hT => ?_⟩
  obtain ⟨T', hT', hT'2, hgood⟩ := hsel T hT
  refine ⟨T', hT', hT'2, hgood, fun σ r hσ1 hσ2 hr hr1 z hz => ?_⟩
  exact riemannZeta_ne_zero_on_ball235 hgood hT hT' hT'2 hσ1 hσ2 hr hr1 hz

/-! ## 9. The corrected named predicate -/

/-- **Corrected horizontal-edge input (Phase 235).** The replacement for
`HorizontalEdgeBound200` after the literal predicate is refuted (see the
module docs: it is false at the height of any zero, and no zero existence is
formalized in the tree): the pointwise bound is required only at a *good
height* `T' ∈ [T, 2T]`, i.e. at distance `≥ c₁/log(T+2)` from every zero
height. `T'` exists for every `T ≥ 3` by `exists_good_height235`; the
remaining content is the BC estimate of DISC_1 Idea 1.

The bound is stated with `log(T+2)` (the window height) rather than
`log(T'+2)`; since `T' ≤ 2T`, the two agree up to the factor `2`
(`log(T'+2) ≤ 2 log(T+2)` for `T ≥ 2`), so normalising at `T` loses nothing. -/
def HorizontalEdgeBoundGoodHeight235 (Ch : ℝ) : Prop :=
  0 ≤ Ch ∧ ∀ T : ℝ, 3 ≤ T →
    ∃ T' : ℝ, T ≤ T' ∧ T' ≤ 2 * T ∧
      (∀ ρ : Zero190, goodHeightConst235 / Real.log (T + 2) ≤ |T' - ((ρ : ℂ).im)|) ∧
      ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 →
        ‖logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * Complex.I)‖
          ≤ Ch * (Real.log (T + 2)) ^ 2

/-- The bound of `HorizontalEdgeBound200` at any height transfers to the
`[T, 2T]`-normalised form used by `HorizontalEdgeBoundGoodHeight235`: for
`T' ∈ [T, 2T]`, `log(T'+2) ≤ 2 log(T+2)`, so the constant grows by `4`.

This is the only direction that holds: the distance clause of the corrected
predicate is not implied by the literal one (indeed the literal one is false). -/
theorem horizontalEdgeBound200_at_normalized235 {Ch : ℝ} (hH : HorizontalEdgeBound200 Ch)
    {T T' : ℝ} (hT : 3 ≤ T) (hT' : T ≤ T') (hT'2 : T' ≤ 2 * T) :
    ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * Complex.I)‖
        ≤ 4 * Ch * (Real.log (T + 2)) ^ 2 := by
  have hT'3 : 3 ≤ T' := le_trans hT hT'
  have hlogpos : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  -- `log (T'+2) ≤ 2 log (T+2)` from `T'+2 ≤ 2T+2 ≤ (T+2)^2`
  have hlog_le : Real.log (T' + 2) ≤ 2 * Real.log (T + 2) := by
    have hle : T' + 2 ≤ (T + 2) ^ 2 := by nlinarith
    calc Real.log (T' + 2) ≤ Real.log ((T + 2) ^ 2) :=
          Real.log_le_log (by linarith) hle
      _ = 2 * Real.log (T + 2) := by
          rw [Real.log_pow]
          push_cast
          ring
  intro σ hσ1 hσ2
  have h := hH.2 σ T' hT'3 hσ1 hσ2 T' (abs_of_nonneg (by linarith))
  have hlog0 : 0 ≤ Real.log (T' + 2) := Real.log_nonneg (by linarith)
  have hsq : (Real.log (T' + 2)) ^ 2 ≤ (2 * Real.log (T + 2)) ^ 2 := by
    apply pow_le_pow_left₀ hlog0 hlog_le
  refine h.trans ?_
  have h1 : Ch * (Real.log (T' + 2)) ^ 2 ≤ Ch * (2 * Real.log (T + 2)) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hH.1
  have h2 : Ch * (2 * Real.log (T + 2)) ^ 2 = 4 * Ch * (Real.log (T + 2)) ^ 2 := by ring
  exact h1.trans_eq h2

/-! ## 10. The literal predicate fails once a zero exists -/

/-- **Conditional refutation of `HorizontalEdgeBound200`.** If `ζ` has a zero
`ρ` with `|Im ρ| ≥ 3` and `1/2 ≤ Re ρ`, then `HorizontalEdgeBound200 Ch` is
false for every `Ch`.

Near the zero, `ζ` has finite order `m ≥ 1`: by the identity principle `ζ`
does not vanish identically near `ρ`, so
`AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff` gives `g` analytic with
`g ρ ≠ 0` and `ζ =ᶠ (z-ρ)^m · g`. On the horizontal line at height `Im ρ`,
`logDeriv ζ = m/(z-ρ) + logDeriv g`, and `logDeriv g` is bounded near `ρ`
(it is `g'/g` with `g ρ ≠ 0`), so `‖logDeriv ζ‖ ≥ m/|σ-Re ρ| - B → ∞` as
`σ → Re ρ`, contradicting the fixed bound `Ch·(log(T+2))²`.

The hypothesis cannot be discharged in the current tree: no nontrivial zero
of `ζ` is known to exist in Lean. -/
theorem not_horizontalEdgeBound200_of_zero {Ch : ℝ} {ρ : ℂ}
    (hρ : riemannZeta ρ = 0) (hγ : 3 ≤ |ρ.im|) (hβ : 1 / 2 ≤ ρ.re) :
    ¬ HorizontalEdgeBound200 Ch := by
  intro hH
  have hρ1 : ρ ≠ 1 := by
    intro h
    rw [h] at hρ
    exact riemannZeta_one_ne_zero hρ
  have hzan : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ (by simpa using hρ1)
  have hβ1 : ρ.re < 1 := by
    by_contra h
    push Not at h
    exact riemannZeta_ne_zero_of_one_le_re h hρ
  -- `ζ` does not vanish identically near `ρ` (identity principle, `ζ 2 ≠ 0`)
  have hne : ¬ ∀ᶠ z in 𝓝 ρ, riemannZeta z = 0 := by
    intro h0
    have h0' : riemannZeta =ᶠ[𝓝 ρ] (fun _ => (0 : ℂ)) := h0.mono (fun z hz => hz)
    have h2 : riemannZeta 2 = 0 :=
      analyticOn_riemannZeta.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
        (by simpa using hρ1) h0' (by simp)
    exact riemannZeta_ne_zero_of_one_le_re (by norm_num) h2
  obtain ⟨m, g, hg_an, hg_ne, hg_eq⟩ :=
    hzan.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hne
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · exfalso
      rw [hm] at hg_eq
      simp only [pow_zero, one_smul] at hg_eq
      have hval : riemannZeta ρ = g ρ := hg_eq.self_of_nhds
      rw [hρ] at hval
      exact hg_ne hval.symm
    · exact hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  -- open neighbourhood `U` of `ρ` on which the factorization holds
  rw [eventually_nhds_iff] at hg_eq
  obtain ⟨U, hU, hUopen, hρU⟩ := hg_eq
  obtain ⟨rU, hrU0, hrU⟩ := Metric.isOpen_iff.mp hUopen ρ hρU
  -- `g` is nonzero near `ρ`
  have hg_cont : ContinuousAt g ρ := hg_an.continuousAt
  rw [Metric.continuousAt_iff] at hg_cont
  obtain ⟨rg, hrg0, hrg⟩ := hg_cont ‖g ρ‖ (norm_pos_iff.mpr hg_ne)
  -- `logDeriv g` is bounded near `ρ`
  have hlg_cont : ContinuousAt (logDeriv g) ρ := by
    have h1 : ContinuousAt (deriv g) ρ := hg_an.deriv.continuousAt
    have h2 : ContinuousAt g ρ := hg_an.continuousAt
    have h3 : logDeriv g = fun w => deriv g w / g w := rfl
    rw [h3]
    exact h1.div h2 hg_ne
  rw [Metric.continuousAt_iff] at hlg_cont
  obtain ⟨rl, hrl0, hrl⟩ := hlg_cont (‖logDeriv g ρ‖ + 1) (by positivity)
  -- analyticity radius of `g`, so that `g` is differentiable at the chosen point
  obtain ⟨ran, hran0, hran⟩ := hg_an.exists_ball_analyticOnNhd
  -- constants
  set M : ℝ := Ch * (Real.log (|ρ.im| + 2)) ^ 2 with hM
  set B : ℝ := 2 * ‖logDeriv g ρ‖ + 2 with hB
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg hH.1 (sq_nonneg _)
  have hB1 : 1 ≤ B := by
    rw [hB]
    linarith [norm_nonneg (logDeriv g ρ)]
  -- a radius that is simultaneously small for all four purposes
  set r₀ : ℝ := min rU (min rg (min rl ran)) with hr₀
  have hr₀pos : 0 < r₀ := lt_min hrU0 (lt_min hrg0 (lt_min hrl0 hran0))
  have hr₀U : r₀ ≤ rU := min_le_left _ _
  have hr₀g : r₀ ≤ rg := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr₀l : r₀ ≤ rl :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr₀an : r₀ ≤ ran :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  -- the displacement
  set δ : ℝ := min (1 / 2) (min ((m : ℝ) / (2 * (B + M + 1))) (r₀ / 2)) with hδ
  have hδpos : 0 < δ := by
    rw [hδ]
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · positivity
    · linarith
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδK : δ ≤ (m : ℝ) / (2 * (B + M + 1)) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hδr₀ : δ < r₀ := by
    have h1 : δ ≤ r₀ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hδrU : δ < rU := lt_of_lt_of_le hδr₀ hr₀U
  have hδrg : δ < rg := lt_of_lt_of_le hδr₀ hr₀g
  have hδrl : δ < rl := lt_of_lt_of_le hδr₀ hr₀l
  have hδran : δ < ran := lt_of_lt_of_le hδr₀ hr₀an
  -- the point
  set σ : ℝ := ρ.re + δ with hσ
  set z : ℂ := (σ : ℂ) + (ρ.im : ℂ) * Complex.I with hz
  have hσ1 : 1 / 2 ≤ σ := by rw [hσ]; linarith
  have hσ2 : σ ≤ 2 := by rw [hσ]; linarith
  have hzρ : z - ρ = ((δ : ℝ) : ℂ) := by
    have hρdecomp : ρ = (ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I := (Complex.re_add_im ρ).symm
    rw [hz, hρdecomp]
    apply Complex.ext <;> simp [hσ]
  have hznorm : ‖z - ρ‖ = δ := by
    rw [hzρ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδpos]
  have hzU : z ∈ U := hrU (by rw [Metric.mem_ball, dist_eq_norm, hznorm]; exact hδrU)
  have hfac : ∀ᶠ w in 𝓝 z, riemannZeta w = ((fun w : ℂ => (w - ρ) ^ m) * g) w :=
    eventually_nhds_iff.mpr
      ⟨U, fun w hw => by rw [Pi.mul_apply, hU w hw, smul_eq_mul], hUopen, hzU⟩
  have hzρne : z - ρ ≠ 0 := by
    rw [hzρ]
    exact_mod_cast ne_of_gt hδpos
  have hgz : g z ≠ 0 := by
    have h := hrg (x := z) (by rw [dist_eq_norm, hznorm]; exact hδrg)
    rw [dist_eq_norm] at h
    intro h0
    rw [h0, zero_sub, norm_neg] at h
    exact lt_irrefl _ h
  have hgz_an : AnalyticAt ℂ g z :=
    hran z (by rw [Metric.mem_ball, dist_eq_norm, hznorm]; exact hδran)
  have hlgz : ‖logDeriv g z‖ ≤ B := by
    have h := hrl (x := z) (by rw [dist_eq_norm, hznorm]; exact hδrl)
    rw [dist_eq_norm] at h
    have h2 : ‖logDeriv g z‖ ≤ ‖logDeriv g z - logDeriv g ρ‖ + ‖logDeriv g ρ‖ := by
      calc ‖logDeriv g z‖ = ‖(logDeriv g z - logDeriv g ρ) + logDeriv g ρ‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have h3 : ‖logDeriv g z - logDeriv g ρ‖ < B := by
      rw [hB]
      linarith [norm_nonneg (logDeriv g ρ)]
    linarith
  -- the identity `logDeriv ζ z = m/(z-ρ) + logDeriv g z`
  have hlog1 : logDeriv riemannZeta z = logDeriv ((fun w : ℂ => (w - ρ) ^ m) * g) z :=
    (logDeriv_congr_nhds hfac).eq_of_nhds
  have hlog2 : logDeriv ((fun w : ℂ => (w - ρ) ^ m) * g) z
      = logDeriv (fun w => (w - ρ) ^ m) z + logDeriv g z :=
    logDeriv_mul (f := fun w : ℂ => (w - ρ) ^ m) (g := g) z
      (pow_ne_zero m hzρne) hgz (by fun_prop) hgz_an.differentiableAt
  have hlog3 : logDeriv (fun w => (w - ρ) ^ m) z = (m : ℂ) / (z - ρ) := by
    have hdiff : DifferentiableAt ℂ (fun w : ℂ => w - ρ) z := by fun_prop
    rw [logDeriv_fun_pow hdiff m]
    have h2 : logDeriv (fun w : ℂ => w - ρ) z = 1 / (z - ρ) := by
      rw [logDeriv_apply]
      simp
    rw [h2]
    ring
  -- lower bound
  have hmain : (m : ℝ) / δ - B ≤ ‖logDeriv riemannZeta z‖ := by
    rw [hlog1, hlog2, hlog3]
    have hnorm : ‖(m : ℂ) / (z - ρ)‖ = (m : ℝ) / δ := by
      rw [norm_div, hznorm, Complex.norm_natCast]
    have htri : ‖(m : ℂ) / (z - ρ) + logDeriv g z‖
        ≥ ‖(m : ℂ) / (z - ρ)‖ - ‖logDeriv g z‖ := by
      have h := norm_sub_le ((m : ℂ) / (z - ρ) + logDeriv g z) (logDeriv g z)
      simp only [add_sub_cancel_right] at h
      linarith
    calc (m : ℝ) / δ - B ≤ ‖(m : ℂ) / (z - ρ)‖ - ‖logDeriv g z‖ := by
          rw [hnorm]
          linarith
      _ ≤ _ := htri
  -- the upper bound from `HorizontalEdgeBound200`
  have hupper : ‖logDeriv riemannZeta z‖ ≤ M := by
    have h := hH.2 σ |ρ.im| hγ hσ1 hσ2 ρ.im rfl
    rw [hM]
    exact h
  -- arithmetic: `m/δ - B > M`
  have habove : M < (m : ℝ) / δ - B := by
    have hden : (0 : ℝ) < B + M + 1 := by linarith
    have hmdiv : (m : ℝ) / ((m : ℝ) / (2 * (B + M + 1))) = 2 * (B + M + 1) := by
      field_simp
    have h2 : (m : ℝ) / ((m : ℝ) / (2 * (B + M + 1))) ≤ (m : ℝ) / δ :=
      div_le_div_of_nonneg_left hmpos.le hδpos hδK
    linarith
  linarith [hmain, hupper, habove]

end

end ProofGen.Erdos479
