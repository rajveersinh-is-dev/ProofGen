module

public import ProofGen.Erdos479.Phase194XiAffine
public import ProofGen.Erdos479.Phase184IsolationRepair
public import ProofGen.Erdos479.Phase198VerticalIntegral

/-!
# Phase 199: local-zero-count audit from the Hadamard product

## Question

Can the Hadamard product `Ξ = e^{a z + b} · P_w` (Phase 194) together with
Jensen's inequality prove the local zero count input `LocalZeroCountHyp184`
(Phase 184),

`count(ρ,h) ≤ m(ρ) + C·h·log(|Im ρ| + h + 2)` ?

## Answer (audit verdict)

**No.**  Jensen applied to `U = P_w / (z - ρ₀)^{w₀}` on a disc of radius
`R ≍ 1/log T` around `ρ₀` produces a bound of the shape

`count(ρ₀,h) ≤ w₀ + C·T²·K`   (`T = ‖ρ₀‖`, `K = Σ_ρ w(ρ)/‖ρ‖²`),

whose error term is **quadratic in `T`** and *independent of the radius `h`*.
The named input needs the error to be `O(h log T)`, which for `h ≤ 1` is
`O(log T)`.  Since `T² K ≫ log T` for large `T`, the Jensen bound is strictly
weaker: it is satisfied by counts that violate the named input
(`exists_not_le_of_jensenBound199`).  Reaching `h log T` would require
`h ≳ T² K / log T ≳ T²`, contradicting `h ≤ 1`.

## Contents

1. **Tail lower bound at a point (tier C).**
   `tailProduct192_lower_bound`: for `2‖z‖ ≤ ‖ρ‖` for every zero `ρ`,
   `‖∏_{ρ ≠ ρ₀} ((1 - z/ρ) e^{z/ρ})^{w(ρ)}‖ ≥ exp (-(15/2)‖z‖² K)`.
   The separation hypothesis is not available unconditionally: the first zero
   `14.13…` is not formalized here, so the honest form is a named hypothesis
   `ZeroNormTwo189` (`‖ρ‖ ≥ 2` for every nontrivial zero), under which the
   bound holds for `‖z‖ ≤ 1`
   (`tailProduct192_lower_bound_zeroNormTwo`).  Zeros in the strip may have
   small imaginary part, so `|Im ρ| ≥ 2` is *not* a substitute.
2. **Upper bound on the same product** (`tailProduct192_upper_bound`), giving the
   `log M` side of Jensen.
3. **Two-sided bounds for the local unit** `U = P_w/(z-ρ₀)^{w₀}`
   (`norm_localUnit192_le`, `norm_localUnit192_self_ge`) and their logarithmic
   forms (`log_norm_localUnit192_le`, `log_norm_localUnit192_self_ge`).
4. **Jensen setup.**  `localUnit192 ρ₀` is entire, so Mathlib's
   `AnalyticOnNhd.sum_divisor_le` applies: `jensen_localUnit192`.
5. **The exact local-count bound** `localCount_jensen199` /
   `localCount_jensen199_of_product` (`n ≤ (w₀/T + 15(T+1)²K)/log 2`) and the
   **arithmetic obstruction** `jensenBound_le_quadratic199`,
   `exists_not_le_of_jensenBound199`, `localZeroCount184_not_from_jensen199`,
   `localFormError_lt_jensenError199`.
6. **Divisor decomposition**
   `localZeroCount182_eq_weight_add_divisor_localUnit`:
   `count(ρ₀,r) = w₀ + Σᶠ u, divisor U (closedBall ρ₀ r) u`, identifying the
   Jensen count with the left-hand side of `LocalZeroCountHyp184`.
7. **Assembly** `localZeroCount182_le_of_jensen199`: the local count is at most
   `w₀ + (w₀/T + 15(T+1)²K)/log 2`.

Everything here is unconditional except where a named hypothesis is carried.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Metric
open scoped Topology

noncomputable section

/-! ## 1. The tail lower bound at a point -/

/-- **Named hypothesis (zero separation).** Every nontrivial zero of `ζ` has
modulus at least `2`.

This is not proved in this development: it needs the formalization of the first
zero (`|Im ρ₁| = 14.13…`) or at least `|Im ρ| ≥ 2` for all zeros, which is the
zero-free region statement at small height.  It is carried as a hypothesis, not
claimed.  Note that `|Im ρ| ≥ 2` alone would also suffice for `‖z‖ ≤ 1`, but the
hypothesis is stated with the modulus because that is what the product estimate
uses. -/
def ZeroNormTwo189 : Prop := ∀ ρ : Zero191, 2 ≤ ‖(ρ : ℂ)‖

/-- If `2‖z‖ ≤ ‖ρ‖` then `‖z/ρ‖ ≤ 1/2` (with the junk value `z/0 = 0`). -/
theorem norm_div_le_half_of_two_mul_le {z ρ : ℂ} (h : 2 * ‖z‖ ≤ ‖ρ‖) :
    ‖z / ρ‖ ≤ 1 / 2 := by
  have hz0 : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
  have hρ0 : (0 : ℝ) ≤ ‖ρ‖ := norm_nonneg ρ
  rcases eq_or_lt_of_le hρ0 with hρ | hρ
  · have hρ' : ρ = 0 := norm_eq_zero.mp hρ.symm
    have hz : z = 0 := by
      have h0 : ‖z‖ = 0 := by nlinarith
      exact norm_eq_zero.mp h0
    simp [hρ', hz]
  · rw [norm_div]
    rw [div_le_iff₀ hρ]
    linarith

/-- The weighted zero sum over the complement of a single zero is bounded by the
global constant `weightedSumBound191`. -/
theorem tsum_weightDivNormSq_compl_one_le (ρ₀ : Zero191) :
    (∑' i : {ρ : Zero191 // ρ ≠ ρ₀}, (weight190 (i : Zero191) : ℝ) / ‖((i : Zero191) : ℂ)‖ ^ 2)
      ≤ weightedSumBound191 := by
  refine (Summable.tsum_subtype_le
    (f := fun ρ : Zero191 => (weight190 ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
    (β := {ρ : Zero191 | ρ ≠ ρ₀}) (fun _ => by positivity)
    summable_weightDivNormSq).trans ?_
  exact Real.tsum_le_of_sum_le (fun ρ => by positivity) (fun u => weightSum191_finset_sum_le u)

/-- **Tail lower bound at a point (tier C).**

For `2‖z‖ ≤ ‖ρ‖` for every nontrivial zero `ρ` (so in particular `‖z/ρ‖ ≤ 1/2`),
the tail of the multiplicity-weighted Hadamard product over the zeros different
from `ρ₀` is bounded below by `exp (-(15/2)·‖z‖²·K)` with `K = weightedSumBound191`.

This is the `k ≥ 2` expansion of the logarithm,
`log ‖∏_{ρ ≠ ρ₀} (1 - z/ρ) e^{z/ρ}‖ = -Σ_{ρ ≠ ρ₀} Σ_{k ≥ 2} Re ((z/ρ)^k)/k
 ≥ -(15/2) Σ_{ρ ≠ ρ₀} w(ρ) ‖z/ρ‖² ≥ -(15/2) ‖z‖² K`,
in the form provided by Phase 193 (`exp_neg_le_norm_tprod_weighted_of_summable_sq`). -/
theorem tailProduct192_lower_bound {ρ₀ : Zero191} {z : ℂ}
    (hsep : ∀ ρ : Zero191, 2 * ‖z‖ ≤ ‖(ρ : ℂ)‖) :
    Real.exp (-(15 / 2) * (‖z‖ ^ 2 * weightedSumBound191)) ≤ ‖tailProduct192 ρ₀ z‖ := by
  have hw : ∀ i : {ρ : Zero191 // ρ ≠ ρ₀}, 1 ≤ weight190 (i : Zero191) :=
    fun i => one_le_weight190 i
  have hu : Summable fun i : {ρ : Zero191 // ρ ≠ ρ₀} =>
      (weight190 (i : Zero191) : ℝ) * ‖-(z / ((i : Zero191) : ℂ))‖ ^ 2 := by
    have h := (summable_weightMulRatioSq191 z).subtype (fun ρ : Zero191 => ρ ≠ ρ₀)
    simpa [Function.comp_def, norm_neg] using h
  have hsmall : ∀ i : {ρ : Zero191 // ρ ≠ ρ₀}, ‖-(z / ((i : Zero191) : ℂ))‖ ≤ 1 / 2 := by
    intro i
    rw [norm_neg]
    exact norm_div_le_half_of_two_mul_le (hsep i)
  have hK : (∑' i : {ρ : Zero191 // ρ ≠ ρ₀},
      (weight190 (i : Zero191) : ℝ) * ‖-(z / ((i : Zero191) : ℂ))‖ ^ 2)
      ≤ ‖z‖ ^ 2 * weightedSumBound191 := by
    have hcongr : (∑' i : {ρ : Zero191 // ρ ≠ ρ₀},
        (weight190 (i : Zero191) : ℝ) * ‖-(z / ((i : Zero191) : ℂ))‖ ^ 2)
        = ‖z‖ ^ 2 * ∑' i : {ρ : Zero191 // ρ ≠ ρ₀},
            (weight190 (i : Zero191) : ℝ) / ‖((i : Zero191) : ℂ)‖ ^ 2 := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro i
      rw [norm_neg, norm_div, div_pow]
      ring
    rw [hcongr]
    exact mul_le_mul_of_nonneg_left (tsum_weightDivNormSq_compl_one_le ρ₀) (sq_nonneg ‖z‖)
  have hmain := exp_neg_le_norm_tprod_weighted_of_summable_sq hw hu hsmall hK
  -- identify the abstract product with the tail product
  have hfac : ∀ i : {ρ : Zero191 // ρ ≠ ρ₀},
      ((1 + -(z / ((i : Zero191) : ℂ))) * Complex.exp (- -(z / ((i : Zero191) : ℂ)))) ^
          weight190 (i : Zero191) = weightedFactor191 z (i : Zero191) := by
    intro i
    rw [weightedFactor191, canonicalFactor191, sub_eq_add_neg, neg_neg]
  have hprod : (∏' i : {ρ : Zero191 // ρ ≠ ρ₀},
      ‖((1 + -(z / ((i : Zero191) : ℂ))) * Complex.exp (- -(z / ((i : Zero191) : ℂ)))) ^
          weight190 (i : Zero191)‖)
      = ∏' i : {ρ : Zero191 // ρ ≠ ρ₀}, ‖weightedFactor191 z (i : Zero191)‖ :=
    tprod_congr fun i => by rw [hfac i]
  rw [hprod] at hmain
  have hmult : Multipliable fun i : {ρ : Zero191 // ρ ≠ ρ₀} =>
      weightedFactor191 z (i : Zero191) := by
    have hne : Summable fun i : {ρ : Zero191 // ρ ≠ ρ₀} =>
        ‖weightedFactor191 z (i : Zero191) - 1‖ :=
      (summable_norm_weightedFactor191_sub_one z).subtype (fun ρ : Zero191 => ρ ≠ ρ₀)
    have h := multipliable_one_add_of_summable
      (f := fun i : {ρ : Zero191 // ρ ≠ ρ₀} => weightedFactor191 z (i : Zero191) - 1) hne
    simpa [add_sub_cancel] using h
  have hnorm : ‖tailProduct192 ρ₀ z‖ =
      ∏' i : {ρ : Zero191 // ρ ≠ ρ₀}, ‖weightedFactor191 z (i : Zero191)‖ :=
    hmult.norm_tprod
  rw [hnorm]
  exact hmain

/-- **Tail lower bound under the named separation hypothesis (tier C).**

If every nontrivial zero has modulus at least `2` (`ZeroNormTwo189`) and
`‖z‖ ≤ 1`, then the tail product over the zeros different from `ρ₀` is at least
`exp (-(15/2)·K)`, `K = weightedSumBound191`.

`ZeroNormTwo189` is a named hypothesis: it needs the first-zero formalization
(see its docstring). -/
theorem tailProduct192_lower_bound_zeroNormTwo (h2 : ZeroNormTwo189) {ρ₀ : Zero191}
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Real.exp (-(15 / 2) * weightedSumBound191) ≤ ‖tailProduct192 ρ₀ z‖ := by
  have hsep : ∀ ρ : Zero191, 2 * ‖z‖ ≤ ‖(ρ : ℂ)‖ := by
    intro ρ
    have h := h2 ρ
    nlinarith [norm_nonneg z]
  have hK : (0 : ℝ) ≤ weightedSumBound191 := weightedSumBound191_nonneg
  have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have hexp : Real.exp (-(15 / 2) * weightedSumBound191) ≤
      Real.exp (-(15 / 2) * (‖z‖ ^ 2 * weightedSumBound191)) := by
    apply Real.exp_le_exp.mpr
    have hle : ‖z‖ ^ 2 * weightedSumBound191 ≤ 1 * weightedSumBound191 :=
      mul_le_mul_of_nonneg_right hz2 hK
    nlinarith
  exact hexp.trans (tailProduct192_lower_bound hsep)

/-! ## 2. The upper bound at a point -/

/-- Upper-bound companion of `exp_neg_le_norm_tprod_weighted_of_summable_sq`: for
`‖u i‖ ≤ 1/2` everywhere and `Σ w i ‖u i‖² ≤ K`, the weighted product is at most
`exp ((15/2) K)`.

This is the `log M` side of Jensen: `log ‖∏ ((1+u) e^{-u})^w‖ ≤ (15/2) Σ w‖u‖²`. -/
theorem norm_tprod_weighted_le_exp_of_summable_sq {ι : Type*} {u : ι → ℂ} {w : ι → ℕ}
    (hu : Summable fun i => (w i : ℝ) * ‖u i‖ ^ 2)
    (hsmall : ∀ i, ‖u i‖ ≤ 1 / 2) {K : ℝ}
    (hK : (∑' i, (w i : ℝ) * ‖u i‖ ^ 2) ≤ K) :
    ∏' i, ‖((1 + u i) * Complex.exp (-u i)) ^ w i‖ ≤ Real.exp ((15 / 2) * K) := by
  have hw0 : ∀ i, (0 : ℝ) ≤ (w i : ℝ) := fun i => by positivity
  have hne : ∀ i, (1 + u i) * Complex.exp (-u i) ≠ 0 := by
    intro i h0
    have h1 : 1 + u i = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact h
      · exact absurd h (Complex.exp_ne_zero _)
    have hu1 : ‖u i‖ = 1 := by
      have : u i = -1 := by linear_combination h1
      rw [this, norm_neg]
      norm_num
    linarith [hsmall i]
  have hpos : ∀ i, 0 < ‖(1 + u i) * Complex.exp (-u i)‖ := fun i =>
    norm_pos_iff.mpr (hne i)
  have hlogw : Summable fun i =>
      (w i : ℝ) * Real.log ‖(1 + u i) * Complex.exp (-u i)‖ := by
    refine Summable.of_norm_bounded
      (g := fun i => (15 / 2) * ((w i : ℝ) * ‖u i‖ ^ 2)) (hu.mul_left _) fun i => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 i)]
    have h := mul_le_mul_of_nonneg_left
      (abs_log_norm_one_add_mul_exp_neg_le (hsmall i)) (hw0 i)
    nlinarith
  have hpoint : ∀ i, (w i : ℝ) * Real.log ‖(1 + u i) * Complex.exp (-u i)‖ ≤
      (15 / 2) * ((w i : ℝ) * ‖u i‖ ^ 2) := by
    intro i
    have h := mul_le_mul_of_nonneg_left
      (abs_log_norm_one_add_mul_exp_neg_le (hsmall i)) (hw0 i)
    have h2 : (w i : ℝ) * Real.log ‖(1 + u i) * Complex.exp (-u i)‖ ≤
        (w i : ℝ) * |Real.log ‖(1 + u i) * Complex.exp (-u i)‖| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (hw0 i)
    linarith
  have hle := hlogw.tsum_le_tsum hpoint (hu.mul_left (15 / 2))
  have hK' : (∑' i, (15 / 2) * ((w i : ℝ) * ‖u i‖ ^ 2)) ≤ (15 / 2) * K := by
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hK (by norm_num)
  have hExp : Real.exp (∑' i,
        (w i : ℝ) * Real.log ‖(1 + u i) * Complex.exp (-u i)‖) ≤
      Real.exp ((15 / 2) * K) :=
    Real.exp_le_exp.mpr (hle.trans hK')
  have hlogpw : (∑' i, (w i : ℝ) * Real.log ‖(1 + u i) * Complex.exp (-u i)‖) =
      ∑' i, Real.log (‖(1 + u i) * Complex.exp (-u i)‖ ^ w i) :=
    tsum_congr fun i => (Real.log_pow _ _).symm
  have hlogpw' : Summable fun i =>
      Real.log (‖(1 + u i) * Complex.exp (-u i)‖ ^ w i) :=
    hlogw.congr fun i => (Real.log_pow _ _).symm
  have htprod : Real.exp (∑' i,
        (w i : ℝ) * Real.log ‖(1 + u i) * Complex.exp (-u i)‖) =
      ∏' i, ‖((1 + u i) * Complex.exp (-u i)) ^ w i‖ := by
    rw [hlogpw]
    rw [Real.rexp_tsum_eq_tprod
      (f := fun i => ‖(1 + u i) * Complex.exp (-u i)‖ ^ w i)
      (fun i => pow_pos (hpos i) _) hlogpw']
    exact tprod_congr fun i => by rw [norm_pow]
  calc ∏' i, ‖((1 + u i) * Complex.exp (-u i)) ^ w i‖
      = Real.exp (∑' i, (w i : ℝ) * Real.log ‖(1 + u i) * Complex.exp (-u i)‖) :=
        htprod.symm
    _ ≤ Real.exp ((15 / 2) * K) := hExp

/-- **Tail upper bound at a point.** For `2‖z‖ ≤ ‖ρ‖` for every zero `ρ`, the tail
of the weighted Hadamard product is at most `exp ((15/2)·‖z‖²·K)`. -/
theorem tailProduct192_upper_bound {ρ₀ : Zero191} {z : ℂ}
    (hsep : ∀ ρ : Zero191, 2 * ‖z‖ ≤ ‖(ρ : ℂ)‖) :
    ‖tailProduct192 ρ₀ z‖ ≤ Real.exp ((15 / 2) * (‖z‖ ^ 2 * weightedSumBound191)) := by
  have hw : ∀ i : {ρ : Zero191 // ρ ≠ ρ₀}, 1 ≤ weight190 (i : Zero191) :=
    fun i => one_le_weight190 i
  have hu : Summable fun i : {ρ : Zero191 // ρ ≠ ρ₀} =>
      (weight190 (i : Zero191) : ℝ) * ‖-(z / ((i : Zero191) : ℂ))‖ ^ 2 := by
    have h := (summable_weightMulRatioSq191 z).subtype (fun ρ : Zero191 => ρ ≠ ρ₀)
    simpa [Function.comp_def, norm_neg] using h
  have hsmall : ∀ i : {ρ : Zero191 // ρ ≠ ρ₀}, ‖-(z / ((i : Zero191) : ℂ))‖ ≤ 1 / 2 := by
    intro i
    rw [norm_neg]
    exact norm_div_le_half_of_two_mul_le (hsep i)
  have hK : (∑' i : {ρ : Zero191 // ρ ≠ ρ₀},
      (weight190 (i : Zero191) : ℝ) * ‖-(z / ((i : Zero191) : ℂ))‖ ^ 2)
      ≤ ‖z‖ ^ 2 * weightedSumBound191 := by
    have hcongr : (∑' i : {ρ : Zero191 // ρ ≠ ρ₀},
        (weight190 (i : Zero191) : ℝ) * ‖-(z / ((i : Zero191) : ℂ))‖ ^ 2)
        = ‖z‖ ^ 2 * ∑' i : {ρ : Zero191 // ρ ≠ ρ₀},
            (weight190 (i : Zero191) : ℝ) / ‖((i : Zero191) : ℂ)‖ ^ 2 := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro i
      rw [norm_neg, norm_div, div_pow]
      ring
    rw [hcongr]
    exact mul_le_mul_of_nonneg_left (tsum_weightDivNormSq_compl_one_le ρ₀) (sq_nonneg ‖z‖)
  have hmain := norm_tprod_weighted_le_exp_of_summable_sq hu hsmall hK
  have hfac : ∀ i : {ρ : Zero191 // ρ ≠ ρ₀},
      ((1 + -(z / ((i : Zero191) : ℂ))) * Complex.exp (- -(z / ((i : Zero191) : ℂ)))) ^
          weight190 (i : Zero191) = weightedFactor191 z (i : Zero191) := by
    intro i
    rw [weightedFactor191, canonicalFactor191, sub_eq_add_neg, neg_neg]
  have hprod : (∏' i : {ρ : Zero191 // ρ ≠ ρ₀},
      ‖((1 + -(z / ((i : Zero191) : ℂ))) * Complex.exp (- -(z / ((i : Zero191) : ℂ)))) ^
          weight190 (i : Zero191)‖)
      = ∏' i : {ρ : Zero191 // ρ ≠ ρ₀}, ‖weightedFactor191 z (i : Zero191)‖ :=
    tprod_congr fun i => by rw [hfac i]
  rw [hprod] at hmain
  have hmult : Multipliable fun i : {ρ : Zero191 // ρ ≠ ρ₀} =>
      weightedFactor191 z (i : Zero191) := by
    have hne : Summable fun i : {ρ : Zero191 // ρ ≠ ρ₀} =>
        ‖weightedFactor191 z (i : Zero191) - 1‖ :=
      (summable_norm_weightedFactor191_sub_one z).subtype (fun ρ : Zero191 => ρ ≠ ρ₀)
    have h := multipliable_one_add_of_summable
      (f := fun i : {ρ : Zero191 // ρ ≠ ρ₀} => weightedFactor191 z (i : Zero191) - 1) hne
    simpa [add_sub_cancel] using h
  have hnorm : ‖tailProduct192 ρ₀ z‖ =
      ∏' i : {ρ : Zero191 // ρ ≠ ρ₀}, ‖weightedFactor191 z (i : Zero191)‖ :=
    hmult.norm_tprod
  rw [hnorm]
  exact hmain

/-! ## 3. The local unit `U = P_w / (z - ρ₀)^{w₀}` -/

/-- The local unit is entire: it is a power of an exponential times the entire tail
product. -/
theorem differentiable_localUnit192 (ρ₀ : Zero191) : Differentiable ℂ (localUnit192 ρ₀) := by
  unfold localUnit192
  exact Differentiable.mul (by fun_prop) (differentiable_tailProduct192 ρ₀)

/-- The local unit is analytic on every closed ball. -/
theorem analyticOnNhd_localUnit192 (ρ₀ : Zero191) (R : ℝ) :
    AnalyticOnNhd ℂ (localUnit192 ρ₀) (Metric.closedBall (ρ₀ : ℂ) R) :=
  ((differentiable_localUnit192 ρ₀).differentiableOn.analyticOnNhd isOpen_univ).mono
    (Set.subset_univ _)

/-- The factor at `ρ₀` of the local unit, in modulus:
`‖(-(1/ρ₀) e^{z/ρ₀})^{w₀}‖ = (1/‖ρ₀‖)^{w₀} · exp (w₀ · Re (z/ρ₀))`. -/
theorem norm_localUnitFactor192 (ρ₀ : Zero191) (z : ℂ) :
    ‖(-(1 / (ρ₀ : ℂ)) * Complex.exp (z / (ρ₀ : ℂ))) ^ weight190 ρ₀‖ =
      (1 / ‖(ρ₀ : ℂ)‖) ^ weight190 ρ₀ *
        Real.exp ((weight190 ρ₀ : ℝ) * (z / (ρ₀ : ℂ)).re) := by
  rw [norm_pow, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_exp, mul_pow,
    ← Real.exp_nat_mul]

/-- **Upper bound for the local unit on a circle.**
For `2‖z‖ ≤ ‖ρ‖` for every zero,
`‖U z‖ ≤ (1/‖ρ₀‖)^{w₀} exp (w₀ ‖z‖/‖ρ₀‖) exp ((15/2) ‖z‖² K)`. -/
theorem norm_localUnit192_le {ρ₀ : Zero191} {z : ℂ}
    (hsep : ∀ ρ : Zero191, 2 * ‖z‖ ≤ ‖(ρ : ℂ)‖) :
    ‖localUnit192 ρ₀ z‖ ≤ (1 / ‖(ρ₀ : ℂ)‖) ^ weight190 ρ₀ *
      Real.exp ((weight190 ρ₀ : ℝ) * (‖z‖ / ‖(ρ₀ : ℂ)‖)) *
      Real.exp ((15 / 2) * (‖z‖ ^ 2 * weightedSumBound191)) := by
  have hT : (0 : ℝ) < ‖(ρ₀ : ℂ)‖ := zero190_norm_pos ρ₀
  have hw0 : (0 : ℝ) ≤ (weight190 ρ₀ : ℝ) := by positivity
  have htail := tailProduct192_upper_bound (ρ₀ := ρ₀) hsep
  have hfac : ‖(-(1 / (ρ₀ : ℂ)) * Complex.exp (z / (ρ₀ : ℂ))) ^ weight190 ρ₀‖ ≤
      (1 / ‖(ρ₀ : ℂ)‖) ^ weight190 ρ₀ *
        Real.exp ((weight190 ρ₀ : ℝ) * (‖z‖ / ‖(ρ₀ : ℂ)‖)) := by
    rw [norm_localUnitFactor192]
    have hre : (z / (ρ₀ : ℂ)).re ≤ ‖z‖ / ‖(ρ₀ : ℂ)‖ := by
      have h1 : (z / (ρ₀ : ℂ)).re ≤ ‖z / (ρ₀ : ℂ)‖ := Complex.re_le_norm _
      rwa [norm_div] at h1
    have h2 : Real.exp ((weight190 ρ₀ : ℝ) * (z / (ρ₀ : ℂ)).re) ≤
        Real.exp ((weight190 ρ₀ : ℝ) * (‖z‖ / ‖(ρ₀ : ℂ)‖)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre hw0)
    have h3 : (0 : ℝ) ≤ (1 / ‖(ρ₀ : ℂ)‖) ^ weight190 ρ₀ := by positivity
    exact mul_le_mul_of_nonneg_left h2 h3
  have h1 : ‖localUnit192 ρ₀ z‖ = ‖(-(1 / (ρ₀ : ℂ)) * Complex.exp (z / (ρ₀ : ℂ))) ^ weight190 ρ₀‖ *
      ‖tailProduct192 ρ₀ z‖ := by
    rw [localUnit192, norm_mul]
  rw [h1]
  refine mul_le_mul hfac htail (norm_nonneg _) ?_
  exact mul_nonneg (by positivity) (Real.exp_pos _).le

/-- **Lower bound for the local unit at its centre.**
For `2‖ρ₀‖ ≤ ‖ρ‖` for every zero,
`‖U ρ₀‖ ≥ (1/‖ρ₀‖)^{w₀} · e^{w₀} · exp (-(15/2) ‖ρ₀‖² K)`. -/
theorem norm_localUnit192_self_ge {ρ₀ : Zero191}
    (hsep : ∀ ρ : Zero191, 2 * ‖(ρ₀ : ℂ)‖ ≤ ‖(ρ : ℂ)‖) :
    (1 / ‖(ρ₀ : ℂ)‖) ^ weight190 ρ₀ * Real.exp ((weight190 ρ₀ : ℝ)) *
      Real.exp (-(15 / 2) * (‖(ρ₀ : ℂ)‖ ^ 2 * weightedSumBound191)) ≤
      ‖localUnit192 ρ₀ (ρ₀ : ℂ)‖ := by
  have hρ0 : (ρ₀ : ℂ) ≠ 0 := zero190_ne_zero ρ₀
  have htail := tailProduct192_lower_bound (ρ₀ := ρ₀) (z := (ρ₀ : ℂ)) hsep
  have hfac : ‖(-(1 / (ρ₀ : ℂ)) * Complex.exp ((ρ₀ : ℂ) / (ρ₀ : ℂ))) ^ weight190 ρ₀‖ =
      (1 / ‖(ρ₀ : ℂ)‖) ^ weight190 ρ₀ * Real.exp ((weight190 ρ₀ : ℝ)) := by
    rw [norm_localUnitFactor192, div_self hρ0, Complex.one_re, mul_one]
  have h1 : ‖localUnit192 ρ₀ (ρ₀ : ℂ)‖ =
      ‖(-(1 / (ρ₀ : ℂ)) * Complex.exp ((ρ₀ : ℂ) / (ρ₀ : ℂ))) ^ weight190 ρ₀‖ *
        ‖tailProduct192 ρ₀ (ρ₀ : ℂ)‖ := by
    rw [localUnit192, norm_mul]
  rw [h1, hfac]
  exact mul_le_mul_of_nonneg_left htail (by positivity)

/-! ## 4. Jensen's inequality for the local unit -/

/-- **Jensen's inequality for `U = P_w/(z - ρ₀)^{w₀}`** (Mathlib's
`AnalyticOnNhd.sum_divisor_le`): if `‖U‖ ≤ M` on the circle of radius `R` around `ρ₀`
and `U ρ₀ ≠ 0`, then the zeros of `U` in the disc of radius `r < R` (with multiplicity)
are counted by `Σᶠ u, divisor U (closedBall ρ₀ r) u ≤ log (M / ‖U ρ₀‖) / log (R/r)`.

The zeros of `U` are exactly the zeros of the weighted product `P_w` other than `ρ₀`,
with the same multiplicities. -/
theorem jensen_localUnit192 {ρ₀ : Zero191} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hM : 1 ≤ M)
    (hbound : ∀ z ∈ Metric.sphere (ρ₀ : ℂ) R, ‖localUnit192 ρ₀ z‖ ≤ M) :
    ∑ᶠ u, MeromorphicOn.divisor (localUnit192 ρ₀) (Metric.closedBall (ρ₀ : ℂ) r) u ≤
      Real.log (M / ‖localUnit192 ρ₀ (ρ₀ : ℂ)‖) / Real.log (R / r) := by
  have h := AnalyticOnNhd.sum_divisor_le (c := (ρ₀ : ℂ)) (r := r) (R := R) (M := M)
    (f := localUnit192 ρ₀) (r_pos := by rwa [abs_of_pos hr]) ?_ hM
    (analyticOnNhd_localUnit192 ρ₀ |R|) (localUnit192_ne_zero ρ₀) ?_
  · rw [abs_of_pos hr] at h
    exact h
  · rwa [abs_of_pos hr, abs_of_pos (hr.trans hrR)]
  · intro z hz
    exact hbound z (by simpa [abs_of_pos (hr.trans hrR)] using hz)

/-! ## 5. The exact local-count bound and the obstruction -/

/-- **The exact local-count bound from Jensen + the product estimates (tier A).**

Let `T = ‖ρ₀‖`, `K = weightedSumBound191`, and suppose the product bounds give
`log M ≤ -w₀ log T + w₀ (T+1)/T + (15/2)(T+1)² K` (from `norm_localUnit192_le` on the
circle of radius `R ≤ 1`: `‖z‖ ≤ T + R ≤ T + 1`) and
`log U₀ ≥ -w₀ log T + w₀ - (15/2) T² K` (from `norm_localUnit192_self_ge`).
Then Jensen at `r = R/2` gives, for `n` the number of *other* zeros in the disc,

  `n ≤ (w₀/T + 15 (T+1)² K) / log 2`.

Note the absence of `R` (hence of `h = R/2`) on the right-hand side: the error is
`O(T² K)`, independent of the radius. -/
theorem localCount_jensen199 {n T K M U₀ w₀ : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (hM : 0 < M) (hU₀ : 0 < U₀)
    (hlogM : Real.log M ≤
      -w₀ * Real.log T + w₀ * ((T + 1) / T) + (15 / 2) * (T + 1) ^ 2 * K)
    (hlogU : -w₀ * Real.log T + w₀ - (15 / 2) * T ^ 2 * K ≤ Real.log U₀)
    (hjensen : n ≤ Real.log (M / U₀) / Real.log 2) :
    n ≤ (w₀ / T + 15 * (T + 1) ^ 2 * K) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log (M / U₀) = Real.log M - Real.log U₀ :=
    Real.log_div hM.ne' hU₀.ne'
  have hw : w₀ * ((T + 1) / T) - w₀ = w₀ / T := by
    field_simp
    ring_nf
  have hsq : T ^ 2 ≤ (T + 1) ^ 2 := by nlinarith [hT.le]
  have h2 : Real.log M - Real.log U₀ ≤ w₀ / T + 15 * (T + 1) ^ 2 * K := by
    nlinarith
  rw [h1] at hjensen
  exact hjensen.trans (div_le_div_of_nonneg_right h2 hlog2.le)

/-- The Jensen bound is `O (T² K)`: for `T ≥ 1`,
`(w₀/T + 15 (T+1)² K)/log 2 ≤ 2 (w₀ + 60 K) T²`. -/
theorem jensenBound_le_quadratic199 {w₀ K T : ℝ} (hT : 1 ≤ T) (hK : 0 ≤ K) (hw₀ : 0 ≤ w₀) :
    (w₀ / T + 15 * (T + 1) ^ 2 * K) / Real.log 2 ≤ 2 * (w₀ + 60 * K) * T ^ 2 := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTpos : (0 : ℝ) < T := by linarith
  have hT2 : (1 : ℝ) ≤ T ^ 2 := by nlinarith
  have hnum : w₀ / T + 15 * (T + 1) ^ 2 * K ≤ w₀ + 60 * T ^ 2 * K := by
    have h1 : w₀ / T ≤ w₀ := by
      rw [div_le_iff₀ hTpos]
      nlinarith
    have h2 : (T + 1) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
    have h3 : 15 * (T + 1) ^ 2 * K ≤ 15 * (4 * T ^ 2) * K := by
      have hK' : (0 : ℝ) ≤ K := hK
      nlinarith
    linarith
  have hnum0 : (0 : ℝ) ≤ w₀ / T + 15 * (T + 1) ^ 2 * K := by
    have : 0 ≤ w₀ / T := div_nonneg hw₀ hTpos.le
    have : 0 ≤ 15 * (T + 1) ^ 2 * K := by positivity
    linarith
  have hstep : (w₀ / T + 15 * (T + 1) ^ 2 * K) / Real.log 2 ≤
      (w₀ + 60 * T ^ 2 * K) / Real.log 2 :=
    div_le_div_of_nonneg_right hnum hlog2pos.le
  have hlast : (w₀ + 60 * T ^ 2 * K) / Real.log 2 ≤ 2 * (w₀ + 60 * K) * T ^ 2 := by
    rw [div_le_iff₀ hlog2pos]
    have hwT : w₀ ≤ w₀ * T ^ 2 := by nlinarith
    have h2 : (w₀ + 60 * K) * T ^ 2 ≤ 2 * (w₀ + 60 * K) * T ^ 2 * Real.log 2 := by
      have h3 : (0 : ℝ) ≤ (w₀ + 60 * K) * T ^ 2 := by
        have : 0 ≤ w₀ + 60 * K := by linarith
        positivity
      nlinarith
    have h4 : w₀ + 60 * T ^ 2 * K ≤ (w₀ + 60 * K) * T ^ 2 := by nlinarith
    linarith
  exact hstep.trans hlast

/-- **The arithmetic obstruction (tier A).** If `K > 0`, `C, C' > 0`, `0 < h ≤ 1` and
`T ≥ 1` with `T > C'/(C K)`, then the Jensen bound `n ≤ w₀ + C T² K` is satisfied by
some `n` which violates the local-count form `n ≤ w₀ + C' h log T`.

Equivalently: the Jensen bound does not imply the local-count form, with any constants,
once `T` is large relative to `1/K`. -/
theorem exists_not_le_of_jensenBound199 {w₀ K T h C C' : ℝ} (hK : 0 < K) (hC : 0 < C)
    (hC' : 0 < C') (hh1 : h ≤ 1) (hT : 1 ≤ T) (hTbig : C' / (C * K) < T) :
    ∃ n : ℝ, n ≤ w₀ + C * T ^ 2 * K ∧ ¬ n ≤ w₀ + C' * h * Real.log T := by
  refine ⟨w₀ + C * T ^ 2 * K, le_refl _, ?_⟩
  intro hcon
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
  have h1 : C' * h * Real.log T ≤ C' * Real.log T := by
    have h2 : C' * h ≤ C' * 1 := mul_le_mul_of_nonneg_left hh1 hC'.le
    calc C' * h * Real.log T ≤ C' * 1 * Real.log T := mul_le_mul_of_nonneg_right h2 hlogT
      _ = C' * Real.log T := by ring
  have h2 : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < T)
    linarith
  have h3 : C' * Real.log T ≤ C' * T := mul_le_mul_of_nonneg_left h2 hC'.le
  have hCK : (0 : ℝ) < C * K := mul_pos hC hK
  have hTpos : (0 : ℝ) < T := by linarith
  have h4 : C' < C * K * T := by
    have h := hTbig
    rw [div_lt_iff₀ hCK] at h
    nlinarith
  have h5 : C' * T < C * K * T ^ 2 := by nlinarith
  have h6 : C * T ^ 2 * K = C * K * T ^ 2 := by ring
  linarith

/-- **Verdict (tier A): the Jensen route cannot give `LocalZeroCountHyp184`.**

The named input asks for `count ≤ m + C' h log(|Im ρ| + h + 2)` for *all*
`0 < h ≤ 1`. At `h = 1` this is at most `m + C' log T` (up to the additive `2`).
The Jensen bound produces `m + C T² K`, and `C T² K > C' log T` for `T > C'/(C K)`.
So there is no choice of the Jensen radius `R` (equivalently of `h`) that makes the
Jensen bound strong enough: the `T² K` error is radius-independent. -/
theorem localZeroCount184_not_from_jensen199 {w₀ K T h C C' : ℝ} (hK : 0 < K) (hC : 0 < C)
    (hC' : 0 < C') (hh1 : h ≤ 1) (hT : 1 ≤ T) (hTbig : C' / (C * K) < T) :
    ¬ (w₀ + C * T ^ 2 * K ≤ w₀ + C' * h * Real.log T) := by
  intro hcon
  obtain ⟨n, h1, h2⟩ := exists_not_le_of_jensenBound199 hK hC hC' hh1 hT hTbig
  exact h2 (le_trans h1 hcon)

/-- The tail product is nonzero at `z` when `z` is not one of the excluded zeros. -/
theorem tailProduct192_ne_zero_of_ne {ρ₀ : Zero191} {z : ℂ}
    (hz : ∀ ρ : Zero191, ρ ≠ ρ₀ → z ≠ (ρ : ℂ)) : tailProduct192 ρ₀ z ≠ 0 := by
  have hf : ∀ ρ : {ρ : Zero191 // ρ ≠ ρ₀},
      1 + (weightedFactor191 z (ρ : Zero191) - 1) ≠ 0 := by
    intro ρ
    have h := weightedFactor191_ne_zero (hz (ρ : Zero191) ρ.2)
    simpa using h
  have hsum : Summable fun ρ : {ρ : Zero191 // ρ ≠ ρ₀} =>
      ‖weightedFactor191 z (ρ : Zero191) - 1‖ :=
    (summable_norm_weightedFactor191_sub_one z).subtype (fun ρ : Zero191 => ρ ≠ ρ₀)
  have h := tprod_one_add_ne_zero_of_summable hf hsum
  simpa [tailProduct192, add_sub_cancel] using h

/-- Under the separation hypothesis the local unit does not vanish: a zero of the
weighted product at `z` would be a zero `ρ` with `‖z‖ = ‖ρ‖`, contradicting
`2‖z‖ ≤ ‖ρ‖` and `ρ ≠ 0`. -/
theorem localUnit192_ne_zero_of_sep {ρ₀ : Zero191} {z : ℂ}
    (hsep : ∀ ρ : Zero191, 2 * ‖z‖ ≤ ‖(ρ : ℂ)‖) : localUnit192 ρ₀ z ≠ 0 := by
  have hz : ∀ ρ : Zero191, ρ ≠ ρ₀ → z ≠ (ρ : ℂ) := by
    intro ρ _ hzρ
    have h := hsep ρ
    rw [hzρ] at h
    have hpos : 0 < ‖((ρ : Zero191) : ℂ)‖ := zero190_norm_pos ρ
    linarith
  unfold localUnit192
  refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero ?_ (Complex.exp_ne_zero _)))
    (tailProduct192_ne_zero_of_ne hz)
  rw [neg_ne_zero, one_div]
  exact inv_ne_zero (zero190_ne_zero ρ₀)

/-- **Logarithmic upper bound for the local unit** (the `log M` side of Jensen):
for `2‖z‖ ≤ ‖ρ‖` for every zero,
`log ‖U z‖ ≤ -w₀ log ‖ρ₀‖ + w₀ ‖z‖/‖ρ₀‖ + (15/2) ‖z‖² K`. -/
theorem log_norm_localUnit192_le {ρ₀ : Zero191} {z : ℂ}
    (hsep : ∀ ρ : Zero191, 2 * ‖z‖ ≤ ‖(ρ : ℂ)‖) :
    Real.log ‖localUnit192 ρ₀ z‖ ≤
      -((weight190 ρ₀ : ℝ)) * Real.log ‖(ρ₀ : ℂ)‖
        + (weight190 ρ₀ : ℝ) * (‖z‖ / ‖(ρ₀ : ℂ)‖)
        + (15 / 2) * (‖z‖ ^ 2 * weightedSumBound191) := by
  have hT : (0 : ℝ) < ‖(ρ₀ : ℂ)‖ := zero190_norm_pos ρ₀
  have hpos : 0 < ‖localUnit192 ρ₀ z‖ := norm_pos_iff.mpr (localUnit192_ne_zero_of_sep hsep)
  have h := norm_localUnit192_le (ρ₀ := ρ₀) hsep
  have hlog := Real.log_le_log hpos h
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp, Real.log_exp, Real.log_div one_ne_zero hT.ne',
    Real.log_one] at hlog
  have hw : ((weight190 ρ₀ : ℝ)) * (0 - Real.log ‖(ρ₀ : ℂ)‖) =
      -((weight190 ρ₀ : ℝ)) * Real.log ‖(ρ₀ : ℂ)‖ := by ring
  linarith [hlog]

/-- **Logarithmic lower bound for the local unit at its centre** (the `log U₀` side of
Jensen): for `2‖ρ₀‖ ≤ ‖ρ‖` for every zero,
`-w₀ log ‖ρ₀‖ + w₀ - (15/2) ‖ρ₀‖² K ≤ log ‖U ρ₀‖`. -/
theorem log_norm_localUnit192_self_ge {ρ₀ : Zero191}
    (hsep : ∀ ρ : Zero191, 2 * ‖(ρ₀ : ℂ)‖ ≤ ‖(ρ : ℂ)‖) :
    -((weight190 ρ₀ : ℝ)) * Real.log ‖(ρ₀ : ℂ)‖ + (weight190 ρ₀ : ℝ)
        - (15 / 2) * (‖(ρ₀ : ℂ)‖ ^ 2 * weightedSumBound191) ≤
      Real.log ‖localUnit192 ρ₀ (ρ₀ : ℂ)‖ := by
  have hT : (0 : ℝ) < ‖(ρ₀ : ℂ)‖ := zero190_norm_pos ρ₀
  have hpos : 0 < ‖localUnit192 ρ₀ (ρ₀ : ℂ)‖ :=
    norm_pos_iff.mpr (localUnit192_ne_zero ρ₀)
  have h := norm_localUnit192_self_ge (ρ₀ := ρ₀) hsep
  have hApos : 0 < (1 / ‖(ρ₀ : ℂ)‖) ^ weight190 ρ₀ * Real.exp ((weight190 ρ₀ : ℝ)) *
      Real.exp (-(15 / 2) * (‖(ρ₀ : ℂ)‖ ^ 2 * weightedSumBound191)) := by positivity
  have hlog := Real.log_le_log hApos h
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp, Real.log_exp, Real.log_div one_ne_zero hT.ne',
    Real.log_one] at hlog
  have hw : ((weight190 ρ₀ : ℝ)) * (0 - Real.log ‖(ρ₀ : ℂ)‖) =
      -((weight190 ρ₀ : ℝ)) * Real.log ‖(ρ₀ : ℂ)‖ := by ring
  linarith [hlog]

/-- **The exact local-count bound from Jensen + the Hadamard product (tier A).**

Let `ρ₀` be a nontrivial zero with `T = ‖ρ₀‖`, `K = weightedSumBound191`, `R ≤ 1` the
Jensen radius and `r = R/2`.  Assume the separation `2‖u‖ ≤ ‖ρ‖` for all zeros `ρ`
and all `‖u‖ ≤ T + R` (and at `‖ρ₀‖` for the centre bound), and `1 ≤ M` for the
explicit circle bound `M` of `norm_localUnit192_le`.  Then the zeros of the weighted
product `P_w` other than `ρ₀` in `closedBall ρ₀ (R/2)` are counted by

  `Σᶠ u, divisor U (closedBall ρ₀ (R/2)) u ≤ (w₀/T + 15 (T+1)² K)/log 2`.

The right-hand side does **not** depend on `R`: this is the `T² K` error of the audit.
-/
theorem localCount_jensen199_of_product {ρ₀ : Zero191} {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hsep : ∀ z : ℂ, ‖z‖ ≤ ‖(ρ₀ : ℂ)‖ + R → ∀ ρ : Zero191, 2 * ‖z‖ ≤ ‖(ρ : ℂ)‖)
    (hsep0 : ∀ ρ : Zero191, 2 * ‖(ρ₀ : ℂ)‖ ≤ ‖(ρ : ℂ)‖)
    (hM1 : 1 ≤ (1 / ‖(ρ₀ : ℂ)‖) ^ weight190 ρ₀ *
      Real.exp ((weight190 ρ₀ : ℝ) * ((‖(ρ₀ : ℂ)‖ + R) / ‖(ρ₀ : ℂ)‖)) *
      Real.exp ((15 / 2) * ((‖(ρ₀ : ℂ)‖ + R) ^ 2 * weightedSumBound191))) :
    ((∑ᶠ u, MeromorphicOn.divisor (localUnit192 ρ₀)
        (Metric.closedBall (ρ₀ : ℂ) (R / 2)) u : ℤ) : ℝ) ≤
      ((weight190 ρ₀ : ℝ) / ‖(ρ₀ : ℂ)‖ + 15 * (‖(ρ₀ : ℂ)‖ + 1) ^ 2 * weightedSumBound191) /
        Real.log 2 := by
  have hT : (0 : ℝ) < ‖(ρ₀ : ℂ)‖ := zero190_norm_pos ρ₀
  have hK : (0 : ℝ) ≤ weightedSumBound191 := weightedSumBound191_nonneg
  have hw : (0 : ℝ) ≤ (weight190 ρ₀ : ℝ) := by positivity
  have hU0 : 0 < ‖localUnit192 ρ₀ (ρ₀ : ℂ)‖ := norm_pos_iff.mpr (localUnit192_ne_zero ρ₀)
  have hM0 : 0 < (1 / ‖(ρ₀ : ℂ)‖) ^ weight190 ρ₀ *
      Real.exp ((weight190 ρ₀ : ℝ) * ((‖(ρ₀ : ℂ)‖ + R) / ‖(ρ₀ : ℂ)‖)) *
      Real.exp ((15 / 2) * ((‖(ρ₀ : ℂ)‖ + R) ^ 2 * weightedSumBound191)) := by positivity
  have hbound : ∀ z ∈ Metric.sphere (ρ₀ : ℂ) R,
      ‖localUnit192 ρ₀ z‖ ≤
        (1 / ‖(ρ₀ : ℂ)‖) ^ weight190 ρ₀ *
          Real.exp ((weight190 ρ₀ : ℝ) * ((‖(ρ₀ : ℂ)‖ + R) / ‖(ρ₀ : ℂ)‖)) *
          Real.exp ((15 / 2) * ((‖(ρ₀ : ℂ)‖ + R) ^ 2 * weightedSumBound191)) := by
    intro z hz
    have hzR : ‖z - (ρ₀ : ℂ)‖ = R := by
      have h := hz
      rwa [Metric.mem_sphere, dist_eq_norm] at h
    have hzn : ‖z‖ ≤ ‖(ρ₀ : ℂ)‖ + R := by
      calc ‖z‖ = ‖(ρ₀ : ℂ) + (z - (ρ₀ : ℂ))‖ := by rw [add_sub_cancel]
        _ ≤ ‖(ρ₀ : ℂ)‖ + ‖z - (ρ₀ : ℂ)‖ := norm_add_le _ _
        _ = ‖(ρ₀ : ℂ)‖ + R := by rw [hzR]
    refine (norm_localUnit192_le (ρ₀ := ρ₀) (hsep z hzn)).trans ?_
    have h1 : Real.exp ((weight190 ρ₀ : ℝ) * (‖z‖ / ‖(ρ₀ : ℂ)‖)) ≤
        Real.exp ((weight190 ρ₀ : ℝ) * ((‖(ρ₀ : ℂ)‖ + R) / ‖(ρ₀ : ℂ)‖)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by gcongr) hw
    have h2 : Real.exp ((15 / 2) * (‖z‖ ^ 2 * weightedSumBound191)) ≤
        Real.exp ((15 / 2) * ((‖(ρ₀ : ℂ)‖ + R) ^ 2 * weightedSumBound191)) := by
      apply Real.exp_le_exp.mpr
      have hsq : ‖z‖ ^ 2 ≤ (‖(ρ₀ : ℂ)‖ + R) ^ 2 := by nlinarith [norm_nonneg z]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq hK) (by norm_num)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
      (Real.exp_pos _).le (by positivity)
  have hR2pos : 0 < R / 2 := by linarith
  have hR2lt : R / 2 < R := by linarith
  have hRR : R / (R / 2) = 2 := by
    rw [div_div_eq_mul_div]
    field_simp
  have hjensen := jensen_localUnit192 (ρ₀ := ρ₀) (r := R / 2) (R := R)
    (M := (1 / ‖(ρ₀ : ℂ)‖) ^ weight190 ρ₀ *
      Real.exp ((weight190 ρ₀ : ℝ) * ((‖(ρ₀ : ℂ)‖ + R) / ‖(ρ₀ : ℂ)‖)) *
      Real.exp ((15 / 2) * ((‖(ρ₀ : ℂ)‖ + R) ^ 2 * weightedSumBound191)))
    hR2pos hR2lt hM1 hbound
  rw [hRR] at hjensen
  have hlogM : Real.log ((1 / ‖(ρ₀ : ℂ)‖) ^ weight190 ρ₀ *
      Real.exp ((weight190 ρ₀ : ℝ) * ((‖(ρ₀ : ℂ)‖ + R) / ‖(ρ₀ : ℂ)‖)) *
      Real.exp ((15 / 2) * ((‖(ρ₀ : ℂ)‖ + R) ^ 2 * weightedSumBound191))) ≤
      -((weight190 ρ₀ : ℝ)) * Real.log ‖(ρ₀ : ℂ)‖
        + (weight190 ρ₀ : ℝ) * ((‖(ρ₀ : ℂ)‖ + 1) / ‖(ρ₀ : ℂ)‖)
        + (15 / 2) * (‖(ρ₀ : ℂ)‖ + 1) ^ 2 * weightedSumBound191 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp, Real.log_exp, Real.log_div one_ne_zero hT.ne',
      Real.log_one]
    have h1 : (weight190 ρ₀ : ℝ) * ((‖(ρ₀ : ℂ)‖ + R) / ‖(ρ₀ : ℂ)‖) ≤
        (weight190 ρ₀ : ℝ) * ((‖(ρ₀ : ℂ)‖ + 1) / ‖(ρ₀ : ℂ)‖) := by
      apply mul_le_mul_of_nonneg_left _ hw
      have hT0 : (0 : ℝ) ≤ ‖(ρ₀ : ℂ)‖ := hT.le
      gcongr
    have h2 : (15 / 2) * ((‖(ρ₀ : ℂ)‖ + R) ^ 2 * weightedSumBound191) ≤
        (15 / 2) * ((‖(ρ₀ : ℂ)‖ + 1) ^ 2 * weightedSumBound191) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_right _ hK
      nlinarith [hT.le]
    have h3 : (weight190 ρ₀ : ℝ) * (0 - Real.log ‖(ρ₀ : ℂ)‖) =
        -((weight190 ρ₀ : ℝ)) * Real.log ‖(ρ₀ : ℂ)‖ := by ring
    linarith
  have hlogU : -((weight190 ρ₀ : ℝ)) * Real.log ‖(ρ₀ : ℂ)‖ + (weight190 ρ₀ : ℝ)
      - (15 / 2) * ‖(ρ₀ : ℂ)‖ ^ 2 * weightedSumBound191 ≤
      Real.log ‖localUnit192 ρ₀ (ρ₀ : ℂ)‖ := by
    linarith [log_norm_localUnit192_self_ge (ρ₀ := ρ₀) hsep0]
  exact localCount_jensen199 (n := ((∑ᶠ u, MeromorphicOn.divisor (localUnit192 ρ₀)
      (Metric.closedBall (ρ₀ : ℂ) (R / 2)) u : ℤ) : ℝ))
    (T := ‖(ρ₀ : ℂ)‖) (K := weightedSumBound191)
    (M := (1 / ‖(ρ₀ : ℂ)‖) ^ weight190 ρ₀ *
      Real.exp ((weight190 ρ₀ : ℝ) * ((‖(ρ₀ : ℂ)‖ + R) / ‖(ρ₀ : ℂ)‖)) *
      Real.exp ((15 / 2) * ((‖(ρ₀ : ℂ)‖ + R) ^ 2 * weightedSumBound191)))
    (U₀ := ‖localUnit192 ρ₀ (ρ₀ : ℂ)‖) (w₀ := (weight190 ρ₀ : ℝ))
    hT hK hM0 hU0 hlogM hlogU hjensen

/-! ## 6. The local count is the weight plus the zeros of the local unit -/

/-- **Divisor decomposition of the local count:** the zeros of `Ξ` in `closedBall ρ₀ r`
are the `w₀`-fold zero at `ρ₀` together with the zeros of the local unit `U`,

`count(ρ₀,r) = w₀ + Σᶠ u, divisor U (closedBall ρ₀ r) u`.

This identifies the left-hand side of `LocalZeroCountHyp184` with `w₀` plus the Jensen
count of `jensen_localUnit192`. -/
theorem localZeroCount182_eq_weight_add_divisor_localUnit (ρ₀ : Zero191) {r : ℝ} (hr : 0 < r) :
    localZeroCount182 (ρ₀ : ℂ) r = (weight190 ρ₀ : ℤ) +
      ∑ᶠ u, MeromorphicOn.divisor (localUnit192 ρ₀) (Metric.closedBall (ρ₀ : ℂ) r) u := by
  set D : Set ℂ := Metric.closedBall (ρ₀ : ℂ) r with hD
  have hDc : IsConnected D := by rw [hD]; exact isConnected_closedBall hr.le
  have hDmem : (ρ₀ : ℂ) ∈ D := Metric.mem_closedBall_self hr.le
  set m : ℂ → ℂ := (fun x : ℂ => x - (ρ₀ : ℂ)) ^ weight190 ρ₀ with hmdef
  have hm_apply : ∀ z, m z = (z - (ρ₀ : ℂ)) ^ weight190 ρ₀ := fun z => Pi.pow_apply ..
  have hq_an : AnalyticOnNhd ℂ quotient192 D :=
    (differentiable_quotient192.differentiableOn.analyticOnNhd isOpen_univ).mono
      (Set.subset_univ _)
  have hm_an : AnalyticOnNhd ℂ m D := by
    intro z _
    rw [hmdef]
    exact (analyticAt_id.sub analyticAt_const).pow _
  have hU_an : AnalyticOnNhd ℂ (localUnit192 ρ₀) D := analyticOnNhd_localUnit192 ρ₀ r
  -- the product identity
  have hfun : riemannXi181 = fun z => quotient192 z * (m z * localUnit192 ρ₀ z) := by
    funext z
    rw [hm_apply, ← riemannProductWeighted191_eq_pow_mul_localUnit,
      ← quotient192_mul_riemannProductWeighted191]
  -- finiteness of the orders on `D`
  have hq_ne : ∀ z ∈ D, meromorphicOrderAt quotient192 z ≠ ⊤ := by
    intro z hz
    have h := (hq_an z hz).meromorphicOrderAt_eq
    rw [h, (hq_an z hz).analyticOrderAt_eq_zero.mpr (quotient192_ne_zero z)]
    simp
  have hm_order : meromorphicOrderAt m (ρ₀ : ℂ) = (weight190 ρ₀ : WithTop ℤ) := by
    have h := (hm_an (ρ₀ : ℂ) hDmem).meromorphicOrderAt_eq
    rw [h, hmdef, analyticOrderAt_centeredMonomial, ENat.map_natCast]
    norm_num
  have hm_ne : ∀ z ∈ D, meromorphicOrderAt m z ≠ ⊤ := by
    intro z hz
    have h := (hm_an z hz).meromorphicOrderAt_eq
    by_cases hz0 : z = (ρ₀ : ℂ)
    · rw [h, hz0, hmdef, analyticOrderAt_centeredMonomial, ENat.map_natCast]
      norm_num
    · rw [h, (hm_an z hz).analyticOrderAt_eq_zero.mpr (by
        rw [hmdef, Pi.pow_apply]
        exact pow_ne_zero _ (sub_ne_zero.mpr hz0))]
      simp
  have hU_order : meromorphicOrderAt (localUnit192 ρ₀) (ρ₀ : ℂ) = 0 := by
    have h := (hU_an (ρ₀ : ℂ) hDmem).meromorphicOrderAt_eq
    rw [h, (hU_an (ρ₀ : ℂ) hDmem).analyticOrderAt_eq_zero.mpr (localUnit192_ne_zero ρ₀)]
    simp
  have hU_ne : ∀ z ∈ D, meromorphicOrderAt (localUnit192 ρ₀) z ≠ ⊤ := by
    have hmain := (MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall
      hU_an.meromorphicOn hDc).mp ⟨⟨(ρ₀ : ℂ), hDmem⟩, by rw [hU_order]; exact WithTop.zero_ne_top⟩
    intro z hz
    exact hmain ⟨z, hz⟩
  have hmU_ne : ∀ z ∈ D, meromorphicOrderAt (fun z => m z * localUnit192 ρ₀ z) z ≠ ⊤ := by
    have hmain := (MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall
      ((hm_an.mul hU_an).meromorphicOn) hDc).mp ⟨⟨(ρ₀ : ℂ), hDmem⟩, ?_⟩
    · intro z hz
      exact hmain ⟨z, hz⟩
    · change meromorphicOrderAt (m * localUnit192 ρ₀) (ρ₀ : ℂ) ≠ ⊤
      rw [meromorphicOrderAt_mul ((hm_an (ρ₀ : ℂ) hDmem).meromorphicAt)
        ((hU_an (ρ₀ : ℂ) hDmem).meromorphicAt), hm_order, hU_order, add_zero]
      simp
  -- the divisor identity
  have hdiv : MeromorphicOn.divisor riemannXi181 D =
      MeromorphicOn.divisor m D + MeromorphicOn.divisor (localUnit192 ρ₀) D := by
    have hcongr : MeromorphicOn.divisor riemannXi181 D =
        MeromorphicOn.divisor (fun z => quotient192 z * (m z * localUnit192 ρ₀ z)) D := by
      rw [hfun]
    rw [hcongr, MeromorphicOn.divisor_fun_mul hq_an.meromorphicOn
      (hm_an.mul hU_an).meromorphicOn hq_ne hmU_ne,
      MeromorphicOn.divisor_fun_mul hm_an.meromorphicOn hU_an.meromorphicOn hm_ne hU_ne]
    have hq0 : MeromorphicOn.divisor quotient192 D = 0 := by
      ext z
      rw [MeromorphicOn.divisor_def]
      by_cases hz : z ∈ D
      · rw [ite_eq_left ⟨hq_an.meromorphicOn, hz⟩]
        have h := (hq_an z hz).meromorphicOrderAt_eq
        rw [h, (hq_an z hz).analyticOrderAt_eq_zero.mpr (quotient192_ne_zero z)]
        simp
      · rw [ite_eq_right (by tauto)]
        rfl
    rw [hq0, zero_add]
  -- take finsums
  have hfin : Function.HasFiniteSupport
      (⇑(MeromorphicOn.divisor m D) : ℂ → ℤ) ∧ Function.HasFiniteSupport
      (⇑(MeromorphicOn.divisor (localUnit192 ρ₀) D) : ℂ → ℤ) :=
    ⟨(Function.locallyFinsuppWithin.finiteSupport _ (isCompact_closedBall _ _)),
      (Function.locallyFinsuppWithin.finiteSupport _ (isCompact_closedBall _ _))⟩
  have hsum : (∑ᶠ u, MeromorphicOn.divisor riemannXi181 D u) =
      (∑ᶠ u, MeromorphicOn.divisor m D u) +
        ∑ᶠ u, MeromorphicOn.divisor (localUnit192 ρ₀) D u := by
    have h1 : (∑ᶠ u, MeromorphicOn.divisor riemannXi181 D u) =
        ∑ᶠ u, (MeromorphicOn.divisor m D u +
          MeromorphicOn.divisor (localUnit192 ρ₀) D u) := by
      rw [hdiv]
      exact finsum_congr fun u => by simp
    rw [h1, finsum_add_distrib hfin.1 hfin.2]
  have hmono : (∑ᶠ u, MeromorphicOn.divisor m D u) = (weight190 ρ₀ : ℤ) := by
    rw [finsum_eq_single _ (ρ₀ : ℂ)]
    · rw [MeromorphicOn.divisor_apply hm_an.meromorphicOn hDmem, hm_order]
      simp
    · intro u hu
      rw [MeromorphicOn.divisor_def]
      by_cases h : u ∈ D
      · rw [ite_eq_left ⟨hm_an.meromorphicOn, h⟩]
        have h1 := (hm_an u h).meromorphicOrderAt_eq
        rw [h1, (hm_an u h).analyticOrderAt_eq_zero.mpr (by
          rw [hmdef, Pi.pow_apply]
          exact pow_ne_zero _ (sub_ne_zero.mpr hu))]
        simp
      · rw [ite_eq_right (by tauto)]
  unfold localZeroCount182
  rw [hD] at hsum hmono ⊢
  rw [hsum, hmono]

/-! ## 7. Assembly: the local count bound and the verdict -/

/-- **The local count from Jensen + the Hadamard product (tier A).** Under the
hypotheses of `localCount_jensen199_of_product` (separation, `R ≤ 1`, and `1 ≤ M`),

`count(ρ₀,R/2) ≤ w₀ + (w₀/T + 15 (T+1)² K)/log 2`.

This is the exact form of the local count obtained from the product: the error term
`(w₀/T + 15(T+1)²K)/log 2` is independent of the radius `R/2`. -/
theorem localZeroCount182_le_of_jensen199 {ρ₀ : Zero191} {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hsep : ∀ z : ℂ, ‖z‖ ≤ ‖(ρ₀ : ℂ)‖ + R → ∀ ρ : Zero191, 2 * ‖z‖ ≤ ‖(ρ : ℂ)‖)
    (hsep0 : ∀ ρ : Zero191, 2 * ‖(ρ₀ : ℂ)‖ ≤ ‖(ρ : ℂ)‖)
    (hM1 : 1 ≤ (1 / ‖(ρ₀ : ℂ)‖) ^ weight190 ρ₀ *
      Real.exp ((weight190 ρ₀ : ℝ) * ((‖(ρ₀ : ℂ)‖ + R) / ‖(ρ₀ : ℂ)‖)) *
      Real.exp ((15 / 2) * ((‖(ρ₀ : ℂ)‖ + R) ^ 2 * weightedSumBound191))) :
    (localZeroCount182 (ρ₀ : ℂ) (R / 2) : ℝ) ≤
      (weight190 ρ₀ : ℝ) +
        ((weight190 ρ₀ : ℝ) / ‖(ρ₀ : ℂ)‖ + 15 * (‖(ρ₀ : ℂ)‖ + 1) ^ 2 * weightedSumBound191) /
          Real.log 2 := by
  have h1 := localCount_jensen199_of_product hR hR1 hsep hsep0 hM1
  have h2 := localZeroCount182_eq_weight_add_divisor_localUnit ρ₀ (by linarith : (0 : ℝ) < R / 2)
  rw [h2]
  push_cast
  linarith

/-- **The error terms: the Jensen error dominates the local-count error (tier A).**

The local count from Jensen is `w₀ + J` with `J = (w₀/T + 15(T+1)²K)/log 2`, while the
local-count form allows an error `C' h log T` with `h ≤ 1`. For `T > C'/(15K)`,

`C' h log T < J`:

the error produced by Jensen is larger than the whole error budget of
`LocalZeroCountHyp184`, at the largest allowed radius `h = 1`. No choice of the Jensen
radius changes `J` (it is independent of `R`), so the deficit cannot be repaired. -/
theorem localFormError_lt_jensenError199 {w₀ K T h C' : ℝ} (hK : 0 < K) (hw₀ : 0 ≤ w₀)
    (hC' : 0 < C') (hh1 : h ≤ 1) (hT : 1 ≤ T) (hTbig : C' / (15 * K) < T) :
    C' * h * Real.log T < (w₀ / T + 15 * (T + 1) ^ 2 * K) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
  have hlogTle : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < T)
    linarith
  have h1 : C' * h * Real.log T ≤ C' * T := by
    have h2 : C' * h ≤ C' := by nlinarith
    have h3 : C' * h * Real.log T ≤ C' * Real.log T := by nlinarith
    nlinarith
  have h2 : C' < 15 * K * T := by
    have h := hTbig
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 15 * K)] at h
    linarith
  have h3 : C' * T < 15 * K * T ^ 2 := by nlinarith
  have h4 : 15 * K * T ^ 2 ≤ (w₀ / T + 15 * (T + 1) ^ 2 * K) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    have h5 : 15 * K * T ^ 2 * Real.log 2 ≤ 15 * K * T ^ 2 := by
      have : 0 ≤ 15 * K * T ^ 2 := by positivity
      nlinarith
    have h6 : 15 * K * T ^ 2 ≤ 15 * (T + 1) ^ 2 * K := by nlinarith
    have h7 : 0 ≤ w₀ / T := div_nonneg hw₀ (by linarith)
    nlinarith
  linarith

end

end ProofGen.Erdos479
