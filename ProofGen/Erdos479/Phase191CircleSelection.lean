module

public import ProofGen.Erdos479.Phase190ProductLowerBound
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Wall 1 layer-5 (Phase 191): choosing a circle that avoids the ζ zeros

Phase 182 gives `N(T) ≪ T log T` for the number of nontrivial zeros of `ζ` with
`|Im ρ| ≤ T` (`exists_zeroCount182_le`).  Phase 190 needs the canonical product
lower bound uniformly in `z` on a circle, which fails at `z` equal to a zero.
This file removes the distance factor by selecting the radius.

For `R ≥ 2` and `ε > 0` the "forbidden" radii in `[R, 2R]` are those within `ε`
of `‖ρ‖` for some nontrivial zero `ρ`.  They are contained in a union of at most
`N(2R+1)` intervals of length `2ε`, so their measure is at most
`2ε N(2R+1) ≤ 2ε C (2R+3) log (2R+3)`.  With `ε = 1/(8 R log (R+2))` this is
`≤ 2C < R`, hence the forbidden set cannot cover `[R, 2R]`:

* `exists_circle_avoiding_zeros191`: for all `R ≥ R₀`,
  `∃ r ∈ [R, 2R], ∀ ρ, ε(R) ≤ |r - ‖ρ‖|`;
* `exists_circle_avoiding_zeros_dist191`: on the circle `‖z‖ = r`,
  `‖z - ρ‖ ≥ ε(R)` for every nontrivial zero `ρ` (reverse triangle inequality);
* `exists_circle_avoiding_zeros_weak191`: the weaker margin `1/(R² log (R+2))`;
* `eventually_volume_forbidden191_lt`: the underlying measure bound
  `volume {t ∈ [R,2R] | ∃ ρ, |t - ‖ρ‖| < ε(R)} < R`.

Everything here is unconditional.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Complex MeasureTheory
open scoped Topology ENNReal

noncomputable section

/-! ## 1. Definitions -/

/-- The radius margin `ε(R) = 1 / (8 R log (R + 2))`. -/
def epsilon191 (R : ℝ) : ℝ := 1 / (8 * R * Real.log (R + 2))

/-- A weaker radius margin `1 / (R² log (R + 2))`. -/
def epsilon191Weak (R : ℝ) : ℝ := 1 / (R ^ 2 * Real.log (R + 2))

/-- The forbidden radii in `[R, 2R]`: those within `ε` of `‖ρ‖` for some
nontrivial zero `ρ` of `ζ`. -/
def forbidden191 (R ε : ℝ) : Set ℝ :=
  {t : ℝ | t ∈ Set.Icc R (2 * R) ∧ ∃ ρ : Zero190, |t - ‖(ρ : ℂ)‖| < ε}

/-! ## 2. Positivity and smallness of the margins -/

theorem epsilon191_pos {R : ℝ} (hR : 2 ≤ R) : 0 < epsilon191 R := by
  have hR0 : 0 < R := by linarith
  have hlog : 0 < Real.log (R + 2) := Real.log_pos (by linarith)
  rw [epsilon191]
  positivity

theorem epsilon191_le_one {R : ℝ} (hR : 2 ≤ R) : epsilon191 R ≤ 1 := by
  have hR0 : 0 < R := by linarith
  have hlog : 0 < Real.log (R + 2) := Real.log_pos (by linarith)
  have hden : 0 < 8 * R * Real.log (R + 2) := by positivity
  rw [epsilon191, div_le_one hden]
  have hlog1 : 1 ≤ Real.log (R + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < R + 2)]
    linarith [Real.exp_one_lt_three]
  have hR1 : 1 ≤ R := by linarith
  nlinarith

theorem epsilon191Weak_pos {R : ℝ} (hR : 2 ≤ R) : 0 < epsilon191Weak R := by
  have hR0 : 0 < R := by linarith
  have hlog : 0 < Real.log (R + 2) := Real.log_pos (by linarith)
  rw [epsilon191Weak]
  positivity

theorem epsilon191Weak_le_one {R : ℝ} (hR : 2 ≤ R) : epsilon191Weak R ≤ 1 := by
  have hR0 : 0 < R := by linarith
  have hlog : 0 < Real.log (R + 2) := Real.log_pos (by linarith)
  have hden : 0 < R ^ 2 * Real.log (R + 2) := by positivity
  rw [epsilon191Weak, div_le_one hden]
  have hlog1 : 1 ≤ Real.log (R + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < R + 2)]
    linarith [Real.exp_one_lt_three]
  have hR1 : 1 ≤ R := by linarith
  nlinarith

/-! ## 3. Zeros in a disc are finitely many, and counted by `N(T)` -/

/-- The nontrivial zeros with `‖ρ‖ ≤ 2R + 1` form a finite set. -/
theorem finite_zero190_middle191 (R : ℝ) :
    {ρ : Zero190 | ‖(ρ : ℂ)‖ ≤ 2 * R + 1}.Finite := by
  have himage :
      ((fun ρ : Zero190 => (ρ : ℂ)) '' {ρ : Zero190 | ‖(ρ : ℂ)‖ ≤ 2 * R + 1}) ⊆
        zeroSet182 (2 * R + 1) := by
    rintro _ ⟨ρ, hρ, rfl⟩
    exact ⟨ρ.2.1, ρ.2.2.1, le_trans (Complex.abs_im_le_norm _) hρ, ρ.2.2.2⟩
  exact Set.Finite.of_finite_image ((finite_zeroSet182 (2 * R + 1)).subset himage)
    Subtype.coe_injective.injOn

/-- The number of nontrivial zeros with `‖ρ‖ ≤ 2R + 1` is at most `N(2R+1)`. -/
theorem card_zero190_middle191_le (R : ℝ) :
    (finite_zero190_middle191 R).toFinset.card ≤ zeroCount182 (2 * R + 1) := by
  have hcard :
      ((finite_zero190_middle191 R).toFinset.image (fun ρ : Zero190 => (ρ : ℂ))).card =
        (finite_zero190_middle191 R).toFinset.card :=
    Finset.card_image_of_injective _ Subtype.coe_injective
  rw [← hcard]
  refine Finset.card_le_card ?_
  intro x hx
  obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hx
  rw [Set.Finite.mem_toFinset] at hρ
  have hρ' : ‖(ρ : ℂ)‖ ≤ 2 * R + 1 := hρ
  rw [Set.Finite.mem_toFinset]
  exact ⟨ρ.2.1, ρ.2.2.1, le_trans (Complex.abs_im_le_norm _) hρ', ρ.2.2.2⟩

/-! ## 4. The measure of the forbidden set -/

/-- The forbidden set is contained in the union of the `2ε`-intervals around the
norms of the zeros with `‖ρ‖ ≤ 2R + 1`. -/
theorem forbidden191_subset_iUnion (R ε : ℝ) (hε1 : ε ≤ 1) :
    forbidden191 R ε ⊆
      ⋃ ρ ∈ (finite_zero190_middle191 R).toFinset,
        Set.Ioo (‖(ρ : ℂ)‖ - ε) (‖(ρ : ℂ)‖ + ε) := by
  rintro t ⟨ht, ρ, hρt⟩
  have hnorm : ‖(ρ : ℂ)‖ ≤ 2 * R + 1 := by
    have hlt : ‖(ρ : ℂ)‖ < t + ε := by
      have h := (abs_lt.mp hρt).1
      linarith
    linarith [ht.2]
  refine Set.mem_iUnion₂.mpr ⟨ρ, ?_, ?_⟩
  · show ρ ∈ (finite_zero190_middle191 R).toFinset
    rw [Set.Finite.mem_toFinset]
    exact hnorm
  · have h := abs_lt.mp hρt
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **Measure bound.** The forbidden set has measure at most
`2ε · N(2R+1)`: it is a union of `N(2R+1)` intervals of length `2ε`. -/
theorem volume_forbidden191_le (R ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    volume (forbidden191 R ε) ≤ ENNReal.ofReal ((zeroCount182 (2 * R + 1) : ℝ) * (2 * ε)) := by
  have hsub := forbidden191_subset_iUnion R ε hε1
  have hmono : volume (forbidden191 R ε) ≤
      volume (⋃ ρ ∈ (finite_zero190_middle191 R).toFinset,
        Set.Ioo (‖(ρ : ℂ)‖ - ε) (‖(ρ : ℂ)‖ + ε)) :=
    measure_mono hsub
  refine hmono.trans ?_
  have hunion : volume (⋃ ρ ∈ (finite_zero190_middle191 R).toFinset,
        Set.Ioo (‖(ρ : ℂ)‖ - ε) (‖(ρ : ℂ)‖ + ε)) ≤
      ∑ ρ ∈ (finite_zero190_middle191 R).toFinset,
        volume (Set.Ioo (‖(ρ : ℂ)‖ - ε) (‖(ρ : ℂ)‖ + ε)) :=
    measure_biUnion_finset_le _ _
  refine hunion.trans ?_
  have hsum : ∑ ρ ∈ (finite_zero190_middle191 R).toFinset,
        volume (Set.Ioo (‖(ρ : ℂ)‖ - ε) (‖(ρ : ℂ)‖ + ε)) =
      ENNReal.ofReal (((finite_zero190_middle191 R).toFinset.card : ℝ) * (2 * ε)) := by
    have hterm : ∀ ρ ∈ (finite_zero190_middle191 R).toFinset,
        volume (Set.Ioo (‖(ρ : ℂ)‖ - ε) (‖(ρ : ℂ)‖ + ε)) = ENNReal.ofReal (2 * ε) := by
      intro ρ _
      rw [Real.volume_Ioo]
      congr 1
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [hsum]
  refine ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_zero190_middle191_le R

/-! ## 5. Selecting a radius and transferring to the circle -/

/-- **Selection.** If the forbidden set has measure `< R`, then `[R, 2R]` contains a
radius avoiding every zero by `ε`. -/
theorem exists_radius_avoiding191 (R ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsmall : ENNReal.ofReal ((zeroCount182 (2 * R + 1) : ℝ) * (2 * ε)) < ENNReal.ofReal R) :
    ∃ r ∈ Set.Icc R (2 * R), ∀ ρ : Zero190, ε ≤ |r - ‖(ρ : ℂ)‖| := by
  by_contra h
  push Not at h
  have hcover : Set.Icc R (2 * R) ⊆ forbidden191 R ε := fun t ht => ⟨ht, h t ht⟩
  have hvol : volume (Set.Icc R (2 * R)) ≤ volume (forbidden191 R ε) := measure_mono hcover
  have hIcc : volume (Set.Icc R (2 * R)) = ENNReal.ofReal R := by
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [hIcc] at hvol
  exact absurd (hvol.trans (volume_forbidden191_le R ε hε0 hε1)) (not_le.mpr hsmall)

/-- **Circle transfer.** If `|r - ‖ρ‖| ≥ ε` for every zero `ρ` and `‖z‖ = r`, then
`z` is at distance at least `ε` from every zero (reverse triangle inequality). -/
theorem epsilon_le_norm_sub_of_norm_eq (z : ℂ) (ρ : Zero190) {r ε : ℝ}
    (hz : ‖z‖ = r) (h : ε ≤ |r - ‖(ρ : ℂ)‖|) : ε ≤ ‖z - (ρ : ℂ)‖ :=
  h.trans (by
    have htri := abs_norm_sub_norm_le z (ρ : ℂ)
    rwa [hz] at htri)

/-! ## 6. Arithmetic with the zero-count constant -/

/-- Convert the `N(T)` bound at `T = 2R+1` into the `2R+3` form used below. -/
theorem zeroCount182_two_mul_add_one_le191 {C R : ℝ}
    (hcount : ∀ T : ℝ, 1 ≤ T → (zeroCount182 T : ℝ) ≤ C * (T + 2) * Real.log (T + 2))
    (hR : 0 ≤ R) :
    (zeroCount182 (2 * R + 1) : ℝ) ≤ C * (2 * R + 3) * Real.log (2 * R + 3) := by
  have h := hcount (2 * R + 1) (by linarith)
  rwa [show 2 * R + 1 + 2 = 2 * R + 3 by ring] at h

/-- Arithmetic core: `C·(2R+3)·log(2R+3) ≤ 8·C·R·log(R+2)` for `R ≥ 2`, `C ≥ 0`.

Indeed `2R+3 ≤ 4R` and `log(4R) = log 4 + log R ≤ 2 log(R+2)` because
`4 ≤ R+2` and `R ≤ R+2`. -/
theorem mul_log_two_mul_add_three_le191 {C R : ℝ} (hC : 0 ≤ C) (hR : 2 ≤ R) :
    C * (2 * R + 3) * Real.log (2 * R + 3) ≤ 8 * C * R * Real.log (R + 2) := by
  have hR0 : 0 < R := by linarith
  have hlog : 0 < Real.log (R + 2) := Real.log_pos (by linarith)
  have hlog_bound : Real.log (2 * R + 3) ≤ 2 * Real.log (R + 2) := by
    have h1 : 2 * R + 3 ≤ 4 * R := by linarith
    have h2 : Real.log (2 * R + 3) ≤ Real.log (4 * R) :=
      Real.log_le_log (by linarith) h1
    have h3 : Real.log (4 * R) = Real.log 4 + Real.log R :=
      Real.log_mul (by norm_num) (ne_of_gt hR0)
    have h4 : Real.log 4 ≤ Real.log (R + 2) := Real.log_le_log (by norm_num) (by linarith)
    have h5 : Real.log R ≤ Real.log (R + 2) := Real.log_le_log hR0 (by linarith)
    linarith
  calc C * (2 * R + 3) * Real.log (2 * R + 3)
      ≤ C * (2 * R + 3) * (2 * Real.log (R + 2)) :=
        mul_le_mul_of_nonneg_left hlog_bound (mul_nonneg hC (by linarith))
    _ ≤ C * (4 * R) * (2 * Real.log (R + 2)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : 2 * R + 3 ≤ 4 * R) hC)
          (by linarith : 0 ≤ 2 * Real.log (R + 2))
    _ = 8 * C * R * Real.log (R + 2) := by ring

/-- Arithmetic for the main margin: `N(2R+1)·2ε(R) < R` when `2C < R` and
`N(2R+1) ≤ C(2R+3)log(2R+3)`. -/
theorem count_mul_epsilon191_lt {C R : ℝ} (hC : 0 ≤ C) (hR : 2 ≤ R) (hR2 : 2 * C < R)
    (hN : (zeroCount182 (2 * R + 1) : ℝ) ≤ C * (2 * R + 3) * Real.log (2 * R + 3)) :
    (zeroCount182 (2 * R + 1) : ℝ) * (2 * epsilon191 R) < R := by
  have hR0 : 0 < R := by linarith
  have hlog : 0 < Real.log (R + 2) := Real.log_pos (by linarith)
  have hε0 : 0 ≤ 2 * epsilon191 R := by
    have h : 0 < 8 * R * Real.log (R + 2) := by positivity
    rw [epsilon191]
    positivity
  have hstep : (zeroCount182 (2 * R + 1) : ℝ) * (2 * epsilon191 R) ≤
      (C * (2 * R + 3) * Real.log (2 * R + 3)) * (2 * epsilon191 R) :=
    mul_le_mul_of_nonneg_right hN hε0
  refine hstep.trans_lt ?_
  have hmain : (C * (2 * R + 3) * Real.log (2 * R + 3)) * (2 * epsilon191 R) ≤ 2 * C := by
    have hcore := mul_log_two_mul_add_three_le191 hC hR
    have hden : 0 < 8 * R * Real.log (R + 2) := by positivity
    have hrewrite : (C * (2 * R + 3) * Real.log (2 * R + 3)) * (2 * epsilon191 R) =
        (C * (2 * R + 3) * Real.log (2 * R + 3) * 2) / (8 * R * Real.log (R + 2)) := by
      rw [epsilon191]
      ring
    rw [hrewrite, div_le_iff₀ hden]
    nlinarith [hcore]
  linarith

/-- Arithmetic for the weaker margin: `N(2R+1)·2ε(R) < R` when `16C < R` and
`N(2R+1) ≤ C(2R+3)log(2R+3)`, with `ε = 1/(R² log(R+2))`. -/
theorem count_mul_epsilon191Weak_lt {C R : ℝ} (hC : 0 ≤ C) (hR : 2 ≤ R) (hR2 : 16 * C < R)
    (hN : (zeroCount182 (2 * R + 1) : ℝ) ≤ C * (2 * R + 3) * Real.log (2 * R + 3)) :
    (zeroCount182 (2 * R + 1) : ℝ) * (2 * epsilon191Weak R) < R := by
  have hR0 : 0 < R := by linarith
  have hlog : 0 < Real.log (R + 2) := Real.log_pos (by linarith)
  have hε0 : 0 ≤ 2 * epsilon191Weak R := by
    have h : 0 < R ^ 2 * Real.log (R + 2) := by positivity
    rw [epsilon191Weak]
    positivity
  have hstep : (zeroCount182 (2 * R + 1) : ℝ) * (2 * epsilon191Weak R) ≤
      (C * (2 * R + 3) * Real.log (2 * R + 3)) * (2 * epsilon191Weak R) :=
    mul_le_mul_of_nonneg_right hN hε0
  refine hstep.trans_lt ?_
  have hmain : (C * (2 * R + 3) * Real.log (2 * R + 3)) * (2 * epsilon191Weak R) ≤ 16 * C / R := by
    have hcore := mul_log_two_mul_add_three_le191 hC hR
    have hden : 0 < R ^ 2 * Real.log (R + 2) := by positivity
    have hrewrite : (C * (2 * R + 3) * Real.log (2 * R + 3)) * (2 * epsilon191Weak R) =
        2 * (C * (2 * R + 3) * Real.log (2 * R + 3)) / (R ^ 2 * Real.log (R + 2)) := by
      rw [epsilon191Weak]
      ring
    rw [hrewrite, div_le_iff₀ hden]
    have h16 : (16 * C / R) * (R ^ 2 * Real.log (R + 2)) =
        16 * C * R * Real.log (R + 2) := by
      field_simp
    rw [h16]
    nlinarith [hcore]
  refine hmain.trans_lt ?_
  rw [div_lt_iff₀ hR0]
  nlinarith

/-! ## 7. The circle-selection theorems -/

/-- **(A) Circle selection.** For all sufficiently large `R` there is a radius
`r ∈ [R, 2R]` with `|r - ‖ρ‖| ≥ 1/(8 R log(R+2))` for every nontrivial zero. -/
theorem exists_circle_avoiding_zeros191 :
    ∃ R0 : ℝ, ∀ R : ℝ, R0 ≤ R → ∃ r ∈ Set.Icc R (2 * R),
      ∀ ρ : Zero190, epsilon191 R ≤ |r - ‖(ρ : ℂ)‖| := by
  obtain ⟨C, hC, hcount⟩ := exists_zeroCount182_le
  refine ⟨max 2 (2 * C + 1), fun R hR => ?_⟩
  have hR2 : 2 ≤ R := le_trans (le_max_left _ _) hR
  have hRC : 2 * C + 1 ≤ R := le_trans (le_max_right _ _) hR
  have hN := zeroCount182_two_mul_add_one_le191 hcount (by linarith)
  refine exists_radius_avoiding191 R (epsilon191 R) (epsilon191_pos hR2).le
    (epsilon191_le_one hR2) ?_
  rw [ENNReal.ofReal_lt_ofReal_iff (by linarith : (0 : ℝ) < R)]
  exact count_mul_epsilon191_lt hC hR2 (by linarith) hN

/-- **(A) Distance corollary.** On the circle of radius `r` from the selection,
every point is at distance `≥ 1/(8 R log(R+2))` from every nontrivial zero. -/
theorem exists_circle_avoiding_zeros_dist191 :
    ∃ R0 : ℝ, ∀ R : ℝ, R0 ≤ R → ∃ r ∈ Set.Icc R (2 * R),
      ∀ (z : ℂ) (ρ : Zero190), ‖z‖ = r → epsilon191 R ≤ ‖z - (ρ : ℂ)‖ := by
  obtain ⟨R0, hR0⟩ := exists_circle_avoiding_zeros191
  refine ⟨R0, fun R hR => ?_⟩
  obtain ⟨r, hr, h⟩ := hR0 R hR
  exact ⟨r, hr, fun z ρ hz => epsilon_le_norm_sub_of_norm_eq z ρ hz (h ρ)⟩

/-- **(B) Weaker margin.** Same selection with `ε = 1/(R² log(R+2))`. -/
theorem exists_circle_avoiding_zeros_weak191 :
    ∃ R0 : ℝ, ∀ R : ℝ, R0 ≤ R → ∃ r ∈ Set.Icc R (2 * R),
      ∀ ρ : Zero190, epsilon191Weak R ≤ |r - ‖(ρ : ℂ)‖| := by
  obtain ⟨C, hC, hcount⟩ := exists_zeroCount182_le
  refine ⟨max 2 (16 * C + 1), fun R hR => ?_⟩
  have hR2 : 2 ≤ R := le_trans (le_max_left _ _) hR
  have hRC : 16 * C + 1 ≤ R := le_trans (le_max_right _ _) hR
  have hN := zeroCount182_two_mul_add_one_le191 hcount (by linarith)
  refine exists_radius_avoiding191 R (epsilon191Weak R) (epsilon191Weak_pos hR2).le
    (epsilon191Weak_le_one hR2) ?_
  rw [ENNReal.ofReal_lt_ofReal_iff (by linarith : (0 : ℝ) < R)]
  exact count_mul_epsilon191Weak_lt hC hR2 (by linarith) hN

/-- **(C) Measure bound.** For all sufficiently large `R` the forbidden set has
measure `< R`. -/
theorem eventually_volume_forbidden191_lt :
    ∃ R0 : ℝ, ∀ R : ℝ, R0 ≤ R → volume (forbidden191 R (epsilon191 R)) < ENNReal.ofReal R := by
  obtain ⟨C, hC, hcount⟩ := exists_zeroCount182_le
  refine ⟨max 2 (2 * C + 1), fun R hR => ?_⟩
  have hR2 : 2 ≤ R := le_trans (le_max_left _ _) hR
  have hRC : 2 * C + 1 ≤ R := le_trans (le_max_right _ _) hR
  have hN := zeroCount182_two_mul_add_one_le191 hcount (by linarith)
  have hlt : ENNReal.ofReal ((zeroCount182 (2 * R + 1) : ℝ) * (2 * epsilon191 R)) <
      ENNReal.ofReal R := by
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith : (0 : ℝ) < R)]
    exact count_mul_epsilon191_lt hC hR2 (by linarith) hN
  exact lt_of_le_of_lt
    (volume_forbidden191_le R (epsilon191 R) (epsilon191_pos hR2).le (epsilon191_le_one hR2))
    hlt

end

end ProofGen.Erdos479
