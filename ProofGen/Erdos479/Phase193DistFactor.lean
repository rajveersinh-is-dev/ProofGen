module

public import ProofGen.Erdos479.Phase191CircleSelection
public import ProofGen.Erdos479.Phase191WeightedProduct

/-!
# Wall 1 (Phase 193): the distance-factor product bound on the selected circle

Phase 191 selects a radius `r ∈ [R, 2R]` such that every nontrivial zero `ρ` of `ζ` is at
distance `≥ ε = 1/(8 R log (R+2))` from every point of the circle `‖z‖ = r`
(`exists_circle_avoiding_zeros_dist191`).  On such a circle the canonical product has no
zero factor, and the Hadamard argument needs a *lower* bound for the middle product of
distances `∏ ‖z - ρ‖ / ‖ρ‖` over the zeros with `‖ρ‖ ≤ 2r`, counted with their
multiplicity `weight190 ρ`.

This file proves that lower bound:

`∏'_{‖ρ‖ ≤ 2r} (‖z - ρ‖ / ‖ρ‖) ^ weight ρ ≥ exp (-(C (r+2) log (r+2) log (r+2)))`.

## Strategy

For every zero with `‖ρ‖ ≤ 2r` the factor is at least `b = ε / (2r)`, so the product is at
least `b ^ W` where `W` is the total multiplicity of the zeros in the disc `‖ρ‖ ≤ 2r`.
The multiplicity count `W` is bounded by the Jensen/divisor count of `ξ`
(`exists_sum_divisor_riemannXi181_le` through `sum_zeroWeight_le_divisorSum191`):
`W ≤ D (r+2) log (r+2)`.  Finally `log b = -log (16 r² log (r+2)) ≥ -19 log (r+2)`
for `r ≥ 3`, which gives the `r log² r` exponent.

The exponent `r log² r` (rather than `r log r`) is inherent to this method: the count of
zeros contributes `r log r` and `log (1/ε) ≈ log r` another `log r`.  It is still
subquadratic, so `exists_affine_of_re_le_mul_log_sq193` accepts it downstream.

Everything here is unconditional.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical
open scoped Topology

noncomputable section

/-! ## 1. The middle zero set -/

/-- The finite set of nontrivial zeros with `‖ρ‖ ≤ 2r`. -/
def middleSet193 (r : ℝ) : Finset Zero190 := (finite_middleSet190 r).toFinset

theorem mem_middleSet193 {r : ℝ} {ρ : Zero190} :
    ρ ∈ middleSet193 r ↔ ‖(ρ : ℂ)‖ ≤ 2 * r := by
  rw [middleSet193, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- The product over all zeros with factors `1` outside `middleSet193 r` is the finite
product over `middleSet193 r`. -/
theorem tprod_middle193 (r : ℝ) (z : ℂ) :
    (∏' ρ : Zero190,
      if ‖(ρ : ℂ)‖ ≤ 2 * r then (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ^ (weight190 ρ : ℕ) else 1) =
    ∏ ρ ∈ middleSet193 r, (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ^ (weight190 ρ : ℕ) := by
  rw [tprod_eq_prod (s := middleSet193 r)]
  · exact Finset.prod_congr rfl fun ρ hρ => by rw [ite_eq_left (mem_middleSet193.mp hρ)]
  · intro ρ hρ
    rw [ite_eq_right]
    intro h
    exact hρ (mem_middleSet193.mpr h)

/-! ## 2. The multiplicity count in the middle disc -/

/-- `1 ≤ log (r + 2)` for `r ≥ 3`. -/
theorem one_le_log_add_two193 {r : ℝ} (hr : 3 ≤ r) : 1 ≤ Real.log (r + 2) := by
  rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < r + 2)]
  linarith [Real.exp_one_lt_three]

/-- Every zero with `‖ρ‖ ≤ 2r` is a zero of `ζ` in the strip with `|Im| ≤ 2r`. -/
theorem middleSet193_subset_zeroSet (r : ℝ) :
    ∀ z ∈ (middleSet193 r).image (Subtype.val : Zero190 → ℂ), z ∈ zeroSet182 (2 * r) := by
  intro z hz
  obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
  have hρ' : ‖(ρ : ℂ)‖ ≤ 2 * r := mem_middleSet193.mp hρ
  exact ⟨ρ.2.1, ρ.2.2.1, le_trans (Complex.abs_im_le_norm _) hρ', ρ.2.2.2⟩

/-- **Multiplicity count.** The total multiplicity of the zeros with `‖ρ‖ ≤ 2r` is at most
the divisor sum of `ξ` on the disc `closedBall 2 (2r+3)`, hence at most
`D (r+2) log (r+2)` for `r ≥ 3`. -/
theorem middle_weight_sum_le193 (r : ℝ) (hr : 3 ≤ r) :
    ∑ ρ ∈ middleSet193 r, (weight190 ρ : ℝ) ≤
      7 * (Real.log 7 + 1) * divisorCountConst191 * (r + 2) * Real.log (r + 2) := by
  have h1 : ∑ ρ ∈ middleSet193 r, (weight190 ρ : ℝ) ≤ (divisorSum191 (2 * r + 3) : ℝ) := by
    have h := sum_zeroWeight_le_divisorSum191 (T := 2 * r) (middleSet193_subset_zeroSet r)
    rw [Finset.sum_image (fun x _ y _ hxy => Subtype.ext hxy)] at h
    simpa [weight190] using h
  have h2 : (divisorSum191 (2 * r + 3) : ℝ) ≤
      divisorCountConst191 * (4 * r + 10) * Real.log (4 * r + 10) := by
    have h := divisorSum191_le (R := 2 * r + 3) (by linarith)
    rwa [show 2 * (2 * r + 3) + 4 = 4 * r + 10 by ring] at h
  refine h1.trans (h2.trans ?_)
  have hD := divisorCountConst191_nonneg
  have hL1 : 1 ≤ Real.log (r + 2) := one_le_log_add_two193 hr
  have hpos : (0 : ℝ) < 4 * r + 10 := by linarith
  have hle : 4 * r + 10 ≤ 7 * (r + 2) := by linarith
  have hlog1 : (0 : ℝ) ≤ Real.log (4 * r + 10) := Real.log_nonneg (by linarith)
  have hlog2 : Real.log (4 * r + 10) ≤ (Real.log 7 + 1) * Real.log (r + 2) := by
    calc Real.log (4 * r + 10) ≤ Real.log (7 * (r + 2)) := Real.log_le_log hpos hle
      _ = Real.log 7 + Real.log (r + 2) := Real.log_mul (by norm_num) (by linarith)
      _ ≤ (Real.log 7 + 1) * Real.log (r + 2) := by
          have hlog7 : (0 : ℝ) ≤ Real.log 7 := Real.log_nonneg (by norm_num)
          nlinarith [mul_nonneg hlog7 (by linarith : (0 : ℝ) ≤ Real.log (r + 2) - 1)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hle hD) hlog2 hlog1 ?_).trans (le_of_eq ?_)
  · positivity
  · ring

/-! ## 3. The logarithmic size of the per-factor lower bound -/

/-- For `r ≥ 3`, the base `b = ε/(2r) = 1/(16 r² log (r+2))` of the distance-factor bound
satisfies `log b ≥ -19 log (r+2)`. -/
theorem log_epsilon_div_two_mul_ge193 (r : ℝ) (hr : 3 ≤ r) :
    -(19 * Real.log (r + 2)) ≤ Real.log (epsilon191 r / (2 * r)) := by
  have hr0 : 0 < r := by linarith
  have hL1 : 1 ≤ Real.log (r + 2) := one_le_log_add_two193 hr
  have hL0 : 0 < Real.log (r + 2) := by linarith
  have hr2 : (0 : ℝ) < r ^ 2 := by positivity
  have h16 : (0 : ℝ) < 16 * r ^ 2 := by positivity
  have hb : epsilon191 r / (2 * r) = 1 / (16 * r ^ 2 * Real.log (r + 2)) := by
    rw [epsilon191]
    field_simp
    ring
  have hlog : Real.log (epsilon191 r / (2 * r)) =
      -(Real.log 16 + 2 * Real.log r + Real.log (Real.log (r + 2))) := by
    rw [hb, one_div, Real.log_inv, Real.log_mul (ne_of_gt h16) (ne_of_gt hL0),
      Real.log_mul (by norm_num) (ne_of_gt hr2), Real.log_pow]
    ring
  have h1 : Real.log 16 ≤ 15 * Real.log (r + 2) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
    linarith
  have h2 : Real.log r ≤ Real.log (r + 2) := Real.log_le_log hr0 (by linarith)
  have h3 : Real.log (Real.log (r + 2)) ≤ Real.log (r + 2) := Real.log_le_self hL0.le
  rw [hlog]
  linarith

/-! ## 4. The distance-factor product bound -/

/-- The constant `D₁ = 7 (log 7 + 1) D` in the multiplicity bound. -/
def weightBoundConst193 : ℝ := 7 * (Real.log 7 + 1) * divisorCountConst191

theorem weightBoundConst193_nonneg : 0 ≤ weightBoundConst193 := by
  unfold weightBoundConst193
  have h1 := divisorCountConst191_nonneg
  have h2 : (0 : ℝ) ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  positivity

/-- The final constant `C = 19 D₁` of the distance-factor bound. -/
def distFactorConst193 : ℝ := 19 * weightBoundConst193

theorem distFactorConst193_nonneg : 0 ≤ distFactorConst193 := by
  unfold distFactorConst193
  exact mul_nonneg (by norm_num) weightBoundConst193_nonneg

/-- **Distance-factor product bound.** On the circle `‖z‖ = r` (`r ≥ 3`) where every zero is
at distance at least `ε = epsilon191 r`, the weighted product of the distance factors over the
zeros with `‖ρ‖ ≤ 2r` is at least `exp (-(C (r+2) log (r+2) log (r+2)))`. -/
theorem middle_dist_prod_lower193 (r : ℝ) (hr : 3 ≤ r) (z : ℂ) (_hz : ‖z‖ = r)
    (havoid : ∀ ρ : Zero190, epsilon191 r ≤ ‖z - (ρ : ℂ)‖) :
    Real.exp (-(distFactorConst193 * (r + 2) * Real.log (r + 2) * Real.log (r + 2))) ≤
      ∏ ρ ∈ middleSet193 r, (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ^ (weight190 ρ : ℕ) := by
  have hr0 : 0 < r := by linarith
  have hL1 : 1 ≤ Real.log (r + 2) := one_le_log_add_two193 hr
  have hε0 : 0 < epsilon191 r := epsilon191_pos (by linarith)
  have hε1 : epsilon191 r ≤ 1 := epsilon191_le_one (by linarith)
  have hb0 : 0 < epsilon191 r / (2 * r) := by positivity
  have hb1 : epsilon191 r / (2 * r) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hfac : ∀ ρ : Zero190, ‖(ρ : ℂ)‖ ≤ 2 * r →
      (epsilon191 r / (2 * r)) ^ weight190 ρ ≤
        (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ^ weight190 ρ := by
    intro ρ hρn
    have hρpos : 0 < ‖(ρ : ℂ)‖ := zero190_norm_pos ρ
    have hratio : epsilon191 r / (2 * r) ≤ ‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ :=
      (div_le_div_of_nonneg_right (havoid ρ) (by positivity)).trans
        (div_le_div_of_nonneg_left (norm_nonneg _) hρpos hρn)
    exact pow_le_pow_left₀ hb0.le hratio _
  have hprod_gen : ∀ s : Finset Zero190, (∀ ρ ∈ s, ‖(ρ : ℂ)‖ ≤ 2 * r) →
      (epsilon191 r / (2 * r)) ^ (∑ ρ ∈ s, weight190 ρ) ≤
        ∏ ρ ∈ s, (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ^ (weight190 ρ : ℕ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert x s hx ih =>
        intro hs
        rw [Finset.sum_insert hx, Finset.prod_insert hx, pow_add]
        exact mul_le_mul (hfac x (hs x (Finset.mem_insert_self x s)))
          (ih fun ρ hρ => hs ρ (Finset.mem_insert_of_mem hρ))
          (by positivity) (by positivity)
  have hprod := hprod_gen (middleSet193 r) fun ρ hρ => mem_middleSet193.mp hρ
  have hsum_cast : ((∑ ρ ∈ middleSet193 r, weight190 ρ : ℕ) : ℝ) =
      ∑ ρ ∈ middleSet193 r, (weight190 ρ : ℝ) := by
    push_cast
    rfl
  have hW : ((∑ ρ ∈ middleSet193 r, weight190 ρ : ℕ) : ℝ) ≤
      weightBoundConst193 * (r + 2) * Real.log (r + 2) := by
    rw [hsum_cast]
    exact middle_weight_sum_le193 r hr
  have hW0 : 0 ≤ weightBoundConst193 * (r + 2) * Real.log (r + 2) := by
    have h := weightBoundConst193_nonneg
    have hL : 0 ≤ Real.log (r + 2) := by linarith
    positivity
  have hlogb : -(19 * Real.log (r + 2)) ≤ Real.log (epsilon191 r / (2 * r)) :=
    log_epsilon_div_two_mul_ge193 r hr
  have hlogb0 : Real.log (epsilon191 r / (2 * r)) ≤ 0 := Real.log_nonpos hb0.le hb1
  have hexp : (epsilon191 r / (2 * r)) ^ (∑ ρ ∈ middleSet193 r, weight190 ρ) =
      Real.exp (((∑ ρ ∈ middleSet193 r, weight190 ρ : ℕ) : ℝ) *
        Real.log (epsilon191 r / (2 * r))) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hb0 _)]
  have hexp_lower :
      Real.exp (-(distFactorConst193 * (r + 2) * Real.log (r + 2) * Real.log (r + 2))) ≤
        Real.exp (((∑ ρ ∈ middleSet193 r, weight190 ρ : ℕ) : ℝ) *
          Real.log (epsilon191 r / (2 * r))) := by
    apply Real.exp_le_exp.mpr
    have h1 : (weightBoundConst193 * (r + 2) * Real.log (r + 2)) *
          Real.log (epsilon191 r / (2 * r)) ≤
        ((∑ ρ ∈ middleSet193 r, weight190 ρ : ℕ) : ℝ) *
          Real.log (epsilon191 r / (2 * r)) :=
      mul_le_mul_of_nonpos_right hW hlogb0
    have h2 : (weightBoundConst193 * (r + 2) * Real.log (r + 2)) *
          (-(19 * Real.log (r + 2))) ≤
        (weightBoundConst193 * (r + 2) * Real.log (r + 2)) *
          Real.log (epsilon191 r / (2 * r)) :=
      mul_le_mul_of_nonneg_left hlogb hW0
    have h3 : -(distFactorConst193 * (r + 2) * Real.log (r + 2) * Real.log (r + 2)) =
        (weightBoundConst193 * (r + 2) * Real.log (r + 2)) * (-(19 * Real.log (r + 2))) := by
      unfold distFactorConst193
      ring
    linarith
  calc Real.exp (-(distFactorConst193 * (r + 2) * Real.log (r + 2) * Real.log (r + 2)))
      ≤ Real.exp (((∑ ρ ∈ middleSet193 r, weight190 ρ : ℕ) : ℝ) *
          Real.log (epsilon191 r / (2 * r))) := hexp_lower
    _ = (epsilon191 r / (2 * r)) ^ (∑ ρ ∈ middleSet193 r, weight190 ρ) := hexp.symm
    _ ≤ ∏ ρ ∈ middleSet193 r, (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ^ (weight190 ρ : ℕ) := hprod

/-! ## 5. Main result -/

/-- **Distance-factor product bound (main).** There is `C ≥ 0` such that for every circle
`‖z‖ = r` with `r ≥ 3` on which all nontrivial zeros are at distance at least
`epsilon191 r`, the multiplicity-weighted product of distance factors over the zeros with
`‖ρ‖ ≤ 2r` is at least `exp (-(C (r+2) log (r+2) log (r+2)))`.

The exponent is `r log² r`, not `r log r`: the multiplicity count contributes `r log r`
and `log (1/ε) ≈ log r` contributes another `log r`.  It is subquadratic, which is what the
downstream affinity argument (`exists_affine_of_re_le_mul_log_sq193`) consumes. -/
theorem exists_distFactor_lower_bound193 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ) (z : ℂ), 3 ≤ r → ‖z‖ = r →
      (∀ ρ : Zero190, epsilon191 r ≤ ‖z - (ρ : ℂ)‖) →
      Real.exp (-(C * (r + 2) * Real.log (r + 2) * Real.log (r + 2))) ≤
        ∏' ρ : Zero190,
          if ‖(ρ : ℂ)‖ ≤ 2 * r then
            (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ^ (weight190 ρ : ℕ)
          else 1 :=
  ⟨distFactorConst193, distFactorConst193_nonneg, fun r z hr hz havoid => by
    rw [tprod_middle193 r z]
    exact middle_dist_prod_lower193 r hr z hz havoid⟩

/-- The margin `epsilon191` is antitone for radii `≥ 2`. -/
theorem epsilon191_antitone193 {R r : ℝ} (hR : 2 ≤ R) (hRr : R ≤ r) :
    epsilon191 r ≤ epsilon191 R := by
  have hR0 : 0 < R := by linarith
  have hr0 : 0 < r := by linarith
  have hLR : 0 < Real.log (R + 2) := Real.log_pos (by linarith)
  have hLr : 0 < Real.log (r + 2) := Real.log_pos (by linarith)
  have hden : 0 < 8 * R * Real.log (R + 2) := by positivity
  have hden' : 8 * R * Real.log (R + 2) ≤ 8 * r * Real.log (r + 2) :=
    mul_le_mul (by linarith : 8 * R ≤ 8 * r)
      (Real.log_le_log (by linarith) (by linarith)) hLR.le (by linarith : (0 : ℝ) ≤ 8 * r)
  rw [epsilon191]
  exact one_div_le_one_div_of_le hden hden'

/-- **Selected circle with the distance-factor bound.** For all sufficiently large `R` there
is `r ∈ [R, 2R]` such that on the circle `‖z‖ = r` the weighted distance-factor product is at
least `exp (-(C (r+2) log (r+2) log (r+2)))` for every `z`.

This composes the circle selection of Phase 191 (which avoids the zeros by `epsilon191 R`)
with the product bound above (which only needs the margin `epsilon191 r`, and
`epsilon191 r ≤ epsilon191 R`). -/
theorem exists_circle_distFactor_lower_bound193 :
    ∃ R0 : ℝ, ∀ R : ℝ, R0 ≤ R → ∃ r ∈ Set.Icc R (2 * R),
      ∀ (z : ℂ), ‖z‖ = r →
        Real.exp (-(distFactorConst193 * (r + 2) * Real.log (r + 2) * Real.log (r + 2))) ≤
          ∏' ρ : Zero190,
            if ‖(ρ : ℂ)‖ ≤ 2 * r then
              (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ^ (weight190 ρ : ℕ)
            else 1 := by
  obtain ⟨R0, hR0⟩ := exists_circle_avoiding_zeros_dist191
  refine ⟨max R0 3, fun R hR => ?_⟩
  have hR0' : R0 ≤ R := le_trans (le_max_left _ _) hR
  have hR3 : 3 ≤ R := le_trans (le_max_right _ _) hR
  obtain ⟨r, hr, hdist⟩ := hR0 R hR0'
  have hr3 : 3 ≤ r := le_trans hR3 hr.1
  have hε : epsilon191 r ≤ epsilon191 R := epsilon191_antitone193 (by linarith) hr.1
  refine ⟨r, hr, fun z hz => ?_⟩
  rw [tprod_middle193 r z]
  exact middle_dist_prod_lower193 r hr3 z hz fun ρ => hε.trans (hdist z ρ hz)

end

end ProofGen.Erdos479
