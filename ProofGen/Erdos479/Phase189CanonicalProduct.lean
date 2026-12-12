module

public import Mathlib

/-!
# Wall 1 foundation: convergence of the Hadamard canonical product

For a sequence of nonzero complex numbers `a n` with `∑ ‖a n‖⁻¹ ^ 2 < ∞`
(square-summable reciprocal moduli), the canonical factors

`(1 - z / a n) * exp (z / a n)`

are multipliable for every `z`, and the resulting product is an entire
function of `z`.  The proof is the standard one:

* for `‖u‖ ≤ 1/2`, `‖(1 + u) exp (-u) - 1‖ ≤ (5/2) ‖u‖ ^ 2`;
* hence the factors are `1 + f n` with `∑ ‖f n‖ < ∞` (eventual comparison);
* local uniform convergence follows from the same comparison on compact
  discs, and a locally uniform limit of holomorphic finite products is
  holomorphic.

Everything here is unconditional complex analysis; no number-theoretic
hypotheses are used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Filter Finset
open scoped Topology

/-! ## The exponential estimate for one canonical factor -/

/-- For `‖u‖ ≤ 1/2`, the canonical factor `(1 + u) exp (-u)` is within
`(5/2)‖u‖²` of `1`.  This is the `O(u²)` cancellation that makes the
canonical product converge under a square-summable hypothesis. -/
lemma norm_one_add_mul_exp_neg_sub_one_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖(1 + u) * Complex.exp (-u) - 1‖ ≤ (5 / 2) * ‖u‖ ^ 2 := by
  have hu1 : ‖-u‖ ≤ 1 := by
    rw [norm_neg]
    linarith
  have hr := Complex.norm_exp_sub_one_sub_id_le (x := -u) hu1
  rw [norm_neg] at hr
  have hident : (1 + u) * Complex.exp (-u) - 1 =
      -u ^ 2 + (1 + u) * (Complex.exp (-u) - 1 + u) := by ring
  rw [hident]
  have h1 : ‖(1 + u : ℂ)‖ ≤ 3 / 2 := by
    calc ‖(1 + u : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖u‖ := norm_add_le _ _
      _ = 1 + ‖u‖ := by norm_num
      _ ≤ 3 / 2 := by linarith
  have hr' : ‖Complex.exp (-u) - 1 + u‖ ≤ ‖u‖ ^ 2 := by
    simpa [sub_eq_add_neg, add_assoc] using hr
  calc
    ‖-u ^ 2 + (1 + u) * (Complex.exp (-u) - 1 + u)‖
        ≤ ‖-u ^ 2‖ + ‖(1 + u) * (Complex.exp (-u) - 1 + u)‖ := norm_add_le _ _
    _ = ‖u‖ ^ 2 + ‖(1 + u : ℂ)‖ * ‖Complex.exp (-u) - 1 + u‖ := by
        rw [norm_neg, norm_pow, norm_mul]
    _ ≤ ‖u‖ ^ 2 + (3 / 2) * ‖u‖ ^ 2 := by
        gcongr
    _ = (5 / 2) * ‖u‖ ^ 2 := by ring

/-- The same estimate written with a zero `a` and a point `w`:
`(1 - w/a) exp (w/a) - 1 = O(‖w‖² ‖a‖⁻²)` as long as `‖w/a‖ ≤ 1/2`. -/
lemma norm_one_sub_div_mul_exp_sub_one_le {w a : ℂ} (hwa : ‖w / a‖ ≤ 1 / 2) :
    ‖(1 - w / a) * Complex.exp (w / a) - 1‖ ≤ (5 / 2) * ‖w‖ ^ 2 * ‖a‖⁻¹ ^ 2 := by
  have hcanon : (1 - w / a) * Complex.exp (w / a) - 1 =
      (1 + (-(w / a))) * Complex.exp (-(-(w / a))) - 1 := by
    rw [neg_neg]
    ring
  rw [hcanon]
  have hwa' : ‖-(w / a)‖ ≤ 1 / 2 := by simpa using hwa
  calc
    ‖(1 + -(w / a)) * Complex.exp (-(-(w / a))) - 1‖
        ≤ (5 / 2) * ‖-(w / a)‖ ^ 2 := norm_one_add_mul_exp_neg_sub_one_le hwa'
    _ = (5 / 2) * ‖w‖ ^ 2 * ‖a‖⁻¹ ^ 2 := by
        rw [norm_neg, norm_div, div_eq_mul_inv]
        ring

/-! ## Summability of the deviations `(1 + u) exp (-u) - 1` -/

/-- If `∑ ‖u n‖²` converges, the deviations of the canonical factors from `1`
are absolutely summable: eventually `‖u n‖ ≤ 1/2`, where the quadratic
estimate applies. -/
lemma summable_norm_one_add_mul_exp_neg_sub_one {u : ℕ → ℂ}
    (hu : Summable fun n => ‖u n‖ ^ 2) :
    Summable fun n => ‖(1 + u n) * Complex.exp (-u n) - 1‖ := by
  have hsmall : ∀ᶠ n in atTop, ‖u n‖ ≤ 1 / 2 := by
    have h := hu.tendsto_cofinite_zero.eventually_le_const (u := (1 / 2) ^ 2) (by norm_num)
    rw [Nat.cofinite_eq_atTop] at h
    filter_upwards [h] with n hn
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hn
  refine Summable.of_norm_bounded_eventually_nat (g := fun n => (5 / 2) * ‖u n‖ ^ 2) ?_ ?_
  · exact hu.mul_left _
  · filter_upwards [hsmall] with n hn
    simpa using norm_one_add_mul_exp_neg_sub_one_le hn

/-- The canonical factors `(1 + u n) exp (-u n)` are multipliable when
`∑ ‖u n‖²` converges. -/
theorem multipliable_one_add_mul_exp_neg_of_summable_sq {u : ℕ → ℂ}
    (hu : Summable fun n => ‖u n‖ ^ 2) :
    Multipliable fun n => (1 + u n) * Complex.exp (-u n) := by
  have hf : Summable fun n => ‖(1 + u n) * Complex.exp (-u n) - 1‖ :=
    summable_norm_one_add_mul_exp_neg_sub_one hu
  have h := multipliable_one_add_of_summable
    (f := fun n => (1 + u n) * Complex.exp (-u n) - 1) hf
  simpa [add_sub_cancel] using h

/-! ## The canonical product of a square-summable zero sequence -/

/-- **Convergence of the Hadamard canonical product.**  If `a n ≠ 0` and
`∑ ‖a n‖⁻¹² < ∞`, then for every `z` the product
`∏ (1 - z/a n) exp (z/a n)` is multipliable. -/
theorem multipliable_canonicalProduct (a : ℕ → ℂ) (_ha : ∀ n, a n ≠ 0)
    (hsum : Summable fun n => ‖a n‖⁻¹ ^ 2) (z : ℂ) :
    Multipliable fun n => (1 - z / a n) * Complex.exp (z / a n) := by
  have hu : Summable fun n => ‖(-(z / a n) : ℂ)‖ ^ 2 := by
    have h : Summable fun n => ‖z‖ ^ 2 * (‖a n‖⁻¹ ^ 2) := hsum.mul_left _
    refine h.congr fun n => ?_
    rw [norm_neg, norm_div, div_eq_mul_inv, mul_pow]
  have h := multipliable_one_add_mul_exp_neg_of_summable_sq hu
  simpa [sub_eq_add_neg] using h

/-! ## Local uniform convergence of the canonical product -/

/-- On a closed disc, the canonical factors converge uniformly: the deviations
are bounded by a fixed multiple of `‖a n‖⁻¹²`, uniformly in the disc. -/
theorem multipliableUniformlyOn_canonicalProduct_closedBall
    (a : ℕ → ℂ) (hsum : Summable fun n => ‖a n‖⁻¹ ^ 2) (z0 : ℂ) :
    MultipliableUniformlyOn
      (fun n z => (1 - z / a n) * Complex.exp (z / a n))
      (Metric.closedBall z0 1) := by
  set R : ℝ := ‖z0‖ + 1 with hR
  have hRpos : 0 < R := by
    rw [hR]
    positivity
  have hmain : MultipliableUniformlyOn
      (fun n z => 1 + ((1 - z / a n) * Complex.exp (z / a n) - 1))
      (Metric.closedBall z0 1) := by
    refine Summable.multipliableUniformlyOn_nat_one_add
      (K := Metric.closedBall z0 1) (isCompact_closedBall z0 1)
      (u := fun n => (5 / 2) * R ^ 2 * ‖a n‖⁻¹ ^ 2) ?_ ?_ ?_
    · exact hsum.mul_left _
    · have hsmallA : ∀ᶠ n in atTop, ‖a n‖⁻¹ ≤ 1 / (2 * R) := by
        have hsq : ∀ᶠ n in atTop, ‖a n‖⁻¹ ^ 2 ≤ (1 / (2 * R)) ^ 2 := by
          have h := hsum.tendsto_cofinite_zero.eventually_le_const
            (u := (1 / (2 * R)) ^ 2) (by positivity)
          rwa [Nat.cofinite_eq_atTop] at h
        filter_upwards [hsq] with n hn
        exact (sq_le_sq₀ (inv_nonneg.mpr (norm_nonneg _)) (by positivity)).mp hn
      filter_upwards [hsmallA] with n hn
      intro z hz
      have hzR : ‖z‖ ≤ R := by
        have hzdist : dist z z0 ≤ 1 := by
          simpa [Metric.mem_closedBall] using hz
        have hznorm : ‖z - z0‖ ≤ 1 := by
          simpa [dist_eq_norm] using hzdist
        calc ‖z‖ = ‖z0 + (z - z0)‖ := by rw [show z0 + (z - z0) = z by ring]
          _ ≤ ‖z0‖ + ‖z - z0‖ := norm_add_le _ _
          _ ≤ ‖z0‖ + 1 := by linarith
          _ = R := hR
      have hzsmall : ‖z / a n‖ ≤ 1 / 2 := by
        rw [norm_div, div_eq_mul_inv]
        calc ‖z‖ * ‖a n‖⁻¹ ≤ R * (1 / (2 * R)) :=
              mul_le_mul hzR hn (inv_nonneg.mpr (norm_nonneg _)) hRpos.le
          _ = 1 / 2 := by field_simp
      calc
        ‖(1 - z / a n) * Complex.exp (z / a n) - 1‖
            ≤ (5 / 2) * ‖z‖ ^ 2 * ‖a n‖⁻¹ ^ 2 :=
                norm_one_sub_div_mul_exp_sub_one_le hzsmall
        _ ≤ (5 / 2) * R ^ 2 * ‖a n‖⁻¹ ^ 2 := by
            have hz2 : ‖z‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg z]
            have hcoef : 0 ≤ (5 / 2) * ‖a n‖⁻¹ ^ 2 := by positivity
            nlinarith [mul_le_mul_of_nonneg_right hz2 hcoef]
    · intro n
      fun_prop
  exact (hmain.hasProdUniformlyOn.congr (by
    filter_upwards with s
    intro z _
    exact Finset.prod_congr rfl fun n _ => by ring)).multipliableUniformlyOn

/-- **The canonical product is entire.**  The product
`z ↦ ∏' n, (1 - z/a n) exp (z/a n)` is differentiable on `ℂ`, being the
locally uniform limit of its holomorphic finite partial products. -/
theorem differentiable_tprod_canonicalProduct
    (a : ℕ → ℂ) (hsum : Summable fun n => ‖a n‖⁻¹ ^ 2) :
    Differentiable ℂ fun z => ∏' n, (1 - z / a n) * Complex.exp (z / a n) := by
  rw [← differentiableOn_univ]
  have hloc : MultipliableLocallyUniformlyOn
      (fun n z => (1 - z / a n) * Complex.exp (z / a n)) Set.univ := by
    apply multipliableLocallyUniformlyOn_of_of_forall_exists_nhds
    intro z _
    refine ⟨Metric.closedBall z 1, ?_,
      multipliableUniformlyOn_canonicalProduct_closedBall a hsum z⟩
    rw [nhdsWithin_univ]
    exact Metric.closedBall_mem_nhds z zero_lt_one
  have hlim := hloc.hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
  refine hlim.differentiableOn ?_ isOpen_univ
  filter_upwards with N
  have hfinite : Differentiable ℂ
      (fun z => ∏ n ∈ Finset.range N, (1 - z / a n) * Complex.exp (z / a n)) := by
    induction N with
    | zero => simp
    | succ N ih =>
        simp_rw [Finset.prod_range_succ]
        exact ih.mul (by fun_prop)
  exact hfinite.differentiableOn

end ProofGen.Erdos479
