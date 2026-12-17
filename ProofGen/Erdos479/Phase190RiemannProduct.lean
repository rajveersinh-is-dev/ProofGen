module

public import ProofGen.Erdos479.Phase189CanonicalProduct
public import ProofGen.Erdos479.Phase189ZeroSum

/-!
# Wall 1: the Riemann canonical product over the nontrivial zeros of `ζ`

For the nontrivial zeros `ρ` of the Riemann zeta function (in the open critical
strip), Phase 189 proved `Σ_ρ 1/‖ρ‖² < ∞` and that the Hadamard canonical
factors `(1 - z/ρ) exp (z/ρ)` are multipliable whenever `Σ_ρ 1/‖ρ‖² < ∞`.
This file assembles them into the canonical product

`riemannProduct190 z = ∏'_ρ (1 - z/ρ) exp (z/ρ)`

and proves that it is entire, that it is nonzero off the zero set, that its
logarithmic derivative is the sum of the logarithmic derivatives of the
factors, and that in the critical strip it vanishes exactly at the zeros of
`ζ`.

Phase 189 states its convergence theorems for sequences `ℕ → ℂ`.  Since the
zeros form a subtype of `ℂ` with no canonical enumeration, the first part of
this file re-proves those statements for an arbitrary index type `ι`; the
proofs are identical, only the filter is `cofinite` instead of `atTop`.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Filter Finset
open scoped Topology

/-! ## Arbitrary index type: convergence of the canonical product -/

/-- If `∑ ‖u i‖²` converges, the deviations of the canonical factors from `1`
are absolutely summable: eventually `‖u i‖ ≤ 1/2`, where the quadratic
estimate `‖(1+u)exp(-u) - 1‖ ≤ (5/2)‖u‖²` applies. -/
lemma summable_norm_one_add_mul_exp_neg_sub_one_gen {ι : Type*} {u : ι → ℂ}
    (hu : Summable fun n => ‖u n‖ ^ 2) :
    Summable fun n => ‖(1 + u n) * Complex.exp (-u n) - 1‖ := by
  have hsmall : ∀ᶠ n in cofinite, ‖u n‖ ≤ 1 / 2 := by
    have h := hu.tendsto_cofinite_zero.eventually_le_const (u := (1 / 2) ^ 2) (by norm_num)
    filter_upwards [h] with n hn
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hn
  refine Summable.of_norm_bounded_eventually (g := fun n => (5 / 2) * ‖u n‖ ^ 2) ?_ ?_
  · exact hu.mul_left _
  · filter_upwards [hsmall] with n hn
    simpa using norm_one_add_mul_exp_neg_sub_one_le hn

/-- The canonical factors `(1 + u i) exp (-u i)` are multipliable when
`∑ ‖u i‖²` converges. -/
theorem multipliable_one_add_mul_exp_neg_of_summable_sq_gen {ι : Type*} {u : ι → ℂ}
    (hu : Summable fun n => ‖u n‖ ^ 2) :
    Multipliable fun n => (1 + u n) * Complex.exp (-u n) := by
  have hf : Summable fun n => ‖(1 + u n) * Complex.exp (-u n) - 1‖ :=
    summable_norm_one_add_mul_exp_neg_sub_one_gen hu
  have h := multipliable_one_add_of_summable
    (f := fun n => (1 + u n) * Complex.exp (-u n) - 1) hf
  simpa [add_sub_cancel] using h

/-- **Convergence of the Hadamard canonical product.**  If
`∑ ‖a i‖⁻¹² < ∞`, then for every `z` the product
`∏ (1 - z/a i) exp (z/a i)` is multipliable. -/
theorem multipliable_canonicalProduct_gen {ι : Type*} (a : ι → ℂ)
    (hsum : Summable fun n => ‖a n‖⁻¹ ^ 2) (z : ℂ) :
    Multipliable fun n => (1 - z / a n) * Complex.exp (z / a n) := by
  have hu : Summable fun n => ‖(-(z / a n) : ℂ)‖ ^ 2 := by
    have h : Summable fun n => ‖z‖ ^ 2 * (‖a n‖⁻¹ ^ 2) := hsum.mul_left _
    refine h.congr fun n => ?_
    rw [norm_neg, norm_div, div_eq_mul_inv, mul_pow]
  have h := multipliable_one_add_mul_exp_neg_of_summable_sq_gen hu
  simpa [sub_eq_add_neg] using h

/-- On a closed disc, the canonical factors converge uniformly: the deviations
are bounded by a fixed multiple of `‖a i‖⁻¹²`, uniformly in the disc. -/
theorem multipliableUniformlyOn_canonicalProduct_closedBall_gen {ι : Type*}
    (a : ι → ℂ) (hsum : Summable fun n => ‖a n‖⁻¹ ^ 2) (z0 : ℂ) :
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
    refine Summable.multipliableUniformlyOn_one_add
      (K := Metric.closedBall z0 1) (isCompact_closedBall z0 1)
      (u := fun n => (5 / 2) * R ^ 2 * ‖a n‖⁻¹ ^ 2) ?_ ?_ ?_
    · exact hsum.mul_left _
    · have hsmallA : ∀ᶠ n in cofinite, ‖a n‖⁻¹ ≤ 1 / (2 * R) := by
        have hsq : ∀ᶠ n in cofinite, ‖a n‖⁻¹ ^ 2 ≤ (1 / (2 * R)) ^ 2 := by
          have h := hsum.tendsto_cofinite_zero.eventually_le_const
            (u := (1 / (2 * R)) ^ 2) (by positivity)
          exact h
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

/-- The canonical product converges locally uniformly on all of `ℂ`. -/
theorem multipliableLocallyUniformlyOn_canonicalProduct_gen {ι : Type*}
    (a : ι → ℂ) (hsum : Summable fun n => ‖a n‖⁻¹ ^ 2) :
    MultipliableLocallyUniformlyOn
      (fun n z => (1 - z / a n) * Complex.exp (z / a n)) Set.univ := by
  apply multipliableLocallyUniformlyOn_of_of_forall_exists_nhds
  intro z _
  refine ⟨Metric.closedBall z 1, ?_,
    multipliableUniformlyOn_canonicalProduct_closedBall_gen a hsum z⟩
  rw [nhdsWithin_univ]
  exact Metric.closedBall_mem_nhds z zero_lt_one

/-- **The canonical product is entire.**  The product
`z ↦ ∏' i, (1 - z/a i) exp (z/a i)` is differentiable on `ℂ`, being the
locally uniform limit of its holomorphic finite partial products. -/
theorem differentiable_tprod_canonicalProduct_gen {ι : Type*} (a : ι → ℂ)
    (hsum : Summable fun n => ‖a n‖⁻¹ ^ 2) :
    Differentiable ℂ fun z => ∏' n, (1 - z / a n) * Complex.exp (z / a n) := by
  rw [← differentiableOn_univ]
  have hlim := (multipliableLocallyUniformlyOn_canonicalProduct_gen a hsum)
    |>.hasProdLocallyUniformlyOn
  refine hlim.differentiableOn ?_ isOpen_univ
  filter_upwards with s
  have hfinite : Differentiable ℂ
      (fun z => ∏ n ∈ s, (1 - z / a n) * Complex.exp (z / a n)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
        have hstep : (fun z => ∏ n ∈ insert x t,
              (1 - z / a n) * Complex.exp (z / a n)) =
            fun z => ((1 - z / a x) * Complex.exp (z / a x)) *
              ∏ n ∈ t, (1 - z / a n) * Complex.exp (z / a n) := by
          funext z
          rw [Finset.prod_insert hx]
        rw [hstep]
        have hfac : Differentiable ℂ
            (fun z : ℂ => (1 - z / a x) * Complex.exp (z / a x)) := by
          have hlin : Differentiable ℂ fun z : ℂ => 1 - z / a x := by
            simp
          have hexp : Differentiable ℂ fun z : ℂ => Complex.exp (z / a x) :=
            Complex.differentiable_exp.comp (differentiable_id.div_const (a x))
          exact hlin.mul hexp
        exact hfac.mul ih
  exact hfinite.differentiableOn

/-! ## The canonical product over the nontrivial zeros -/

/-- A nontrivial zero `ρ` of `ζ` is nonzero (it lies in the open strip). -/
theorem nontrivialZero189_ne_zero (ρ : {ρ : ℂ // NontrivialZero189 ρ}) :
    (ρ : ℂ) ≠ 0 := by
  intro h
  have h1 := ρ.2.1
  rw [h] at h1
  simp at h1

/-- The embedding of the nontrivial zeros of `ζ` into `ℂ` (as an index map). -/
def zeroEmbedding190 : {ρ : ℂ // NontrivialZero189 ρ} → ℂ := Subtype.val

/-- **The zero sum `Σ 1/‖ρ‖²` over the nontrivial zeros**, in the form required by
the canonical product theory: `Σ ‖ρ‖⁻¹² < ∞`. -/
theorem summable_riemannProduct190_index :
    Summable fun ρ : {ρ : ℂ // NontrivialZero189 ρ} => ‖zeroEmbedding190 ρ‖⁻¹ ^ 2 := by
  refine summable_zeroSum189.congr fun ρ => ?_
  rw [zeroSummand189, zeroEmbedding190, inv_pow, one_div]

/-- **The Riemann canonical product over the nontrivial zeros of `ζ`**:
`∏'_ρ (1 - z/ρ) exp (z/ρ)`. -/
noncomputable def riemannProduct190 (z : ℂ) : ℂ :=
  ∏' ρ : {ρ : ℂ // NontrivialZero189 ρ},
    (1 - z / zeroEmbedding190 ρ) * Complex.exp (z / zeroEmbedding190 ρ)

/-- **The Riemann canonical product is entire.** -/
theorem differentiable_riemannProduct190 : Differentiable ℂ riemannProduct190 :=
  differentiable_tprod_canonicalProduct_gen zeroEmbedding190
    summable_riemannProduct190_index

/-! ## Nonvanishing off the zero set -/

/-- Each canonical factor `(1 - z/ρ) exp (z/ρ)` is nonzero away from its zero `ρ`. -/
theorem canonicalFactor190_ne_zero {ρ : ℂ} (hρ : ρ ≠ 0) {z : ℂ} (hz : z ≠ ρ) :
    (1 - z / ρ) * Complex.exp (z / ρ) ≠ 0 := by
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [sub_ne_zero]
  intro h
  exact hz ((div_eq_one_iff_eq hρ).mp h.symm)

/-- **The Riemann canonical product is nonzero off its zero set.** -/
theorem riemannProduct190_ne_zero_off (z : ℂ)
    (hz : ∀ ρ : {ρ : ℂ // NontrivialZero189 ρ}, z ≠ zeroEmbedding190 ρ) :
    riemannProduct190 z ≠ 0 := by
  have hf : ∀ ρ : {ρ : ℂ // NontrivialZero189 ρ},
      1 + ((1 - z / zeroEmbedding190 ρ) * Complex.exp (z / zeroEmbedding190 ρ) - 1) ≠ 0 := by
    intro ρ
    have h := canonicalFactor190_ne_zero (nontrivialZero189_ne_zero ρ) (hz ρ)
    simpa [zeroEmbedding190] using h
  have hsum : Summable fun ρ : {ρ : ℂ // NontrivialZero189 ρ} =>
      ‖(1 - z / zeroEmbedding190 ρ) * Complex.exp (z / zeroEmbedding190 ρ) - 1‖ := by
    have hu : Summable fun ρ : {ρ : ℂ // NontrivialZero189 ρ} =>
        ‖(-(z / zeroEmbedding190 ρ) : ℂ)‖ ^ 2 := by
      have h : Summable fun ρ : {ρ : ℂ // NontrivialZero189 ρ} =>
          ‖z‖ ^ 2 * (‖zeroEmbedding190 ρ‖⁻¹ ^ 2) :=
        summable_riemannProduct190_index.mul_left _
      refine h.congr fun ρ => ?_
      rw [norm_neg, norm_div, div_eq_mul_inv, mul_pow]
    simpa only [neg_neg, sub_eq_add_neg] using
      summable_norm_one_add_mul_exp_neg_sub_one_gen hu
  have h := tprod_one_add_ne_zero_of_summable hf hsum
  simpa [riemannProduct190, add_sub_cancel] using h

/-! ## The zero set of the canonical product -/

/-- The Riemann canonical product vanishes exactly at the nontrivial zeros. -/
theorem riemannProduct190_eq_zero_iff_exists (z : ℂ) :
    riemannProduct190 z = 0 ↔
      ∃ ρ : {ρ : ℂ // NontrivialZero189 ρ}, z = zeroEmbedding190 ρ := by
  constructor
  · intro hzero
    by_contra h
    exact riemannProduct190_ne_zero_off z (fun ρ hz => h ⟨ρ, hz⟩) hzero
  · rintro ⟨ρ, rfl⟩
    have hfac : (1 - zeroEmbedding190 ρ / zeroEmbedding190 ρ) *
        Complex.exp (zeroEmbedding190 ρ / zeroEmbedding190 ρ) = 0 := by
      have hρ : zeroEmbedding190 ρ ≠ 0 := nontrivialZero189_ne_zero ρ
      rw [div_self hρ, sub_self, zero_mul]
    have h : (∏' ρ' : {ρ : ℂ // NontrivialZero189 ρ},
        (1 - zeroEmbedding190 ρ / zeroEmbedding190 ρ') *
          Complex.exp (zeroEmbedding190 ρ / zeroEmbedding190 ρ')) = 0 :=
      tprod_of_exists_eq_zero ⟨ρ, hfac⟩
    show (∏' ρ' : {ρ : ℂ // NontrivialZero189 ρ},
        (1 - zeroEmbedding190 ρ / zeroEmbedding190 ρ') *
          Complex.exp (zeroEmbedding190 ρ / zeroEmbedding190 ρ')) = 0
    exact h

/-- **In the critical strip the canonical product vanishes exactly at the zeros of `ζ`**
(matching the `riemannXi181_zero_iff` convention). -/
theorem riemannProduct190_eq_zero_iff {z : ℂ} (h1 : 0 < z.re) (h2 : z.re < 1) :
    riemannProduct190 z = 0 ↔ riemannZeta z = 0 := by
  rw [riemannProduct190_eq_zero_iff_exists]
  constructor
  · rintro ⟨ρ, rfl⟩
    exact ρ.2.2.2
  · intro hζ
    exact ⟨⟨z, h1, h2, hζ⟩, rfl⟩

/-! ## The logarithmic derivative of the canonical product -/

/-- The logarithmic derivative of one canonical factor:
`logDeriv ((1 - z/ρ) exp (z/ρ)) z = 1/(z - ρ) + 1/ρ`. -/
theorem logDeriv_canonicalFactor190 {ρ : ℂ} (hρ : ρ ≠ 0) {z : ℂ} (hz : z ≠ ρ) :
    logDeriv (fun w : ℂ => (1 - w / ρ) * Complex.exp (w / ρ)) z =
      1 / (z - ρ) + 1 / ρ := by
  have hzρ : z - ρ ≠ 0 := sub_ne_zero.mpr hz
  have hderiv : HasDerivAt (fun w : ℂ => (1 - w / ρ) * Complex.exp (w / ρ))
      (Complex.exp (z / ρ) * (-z / ρ ^ 2)) z := by
    have h1 : HasDerivAt (fun w : ℂ => 1 - w / ρ) (-1 / ρ) z := by
      have h := (hasDerivAt_const (x := z) (c := (1 : ℂ))).sub
        ((hasDerivAt_id z).div_const ρ)
      convert h using 1
      · ext w
        simp
      · ring
    have h2 : HasDerivAt (fun w : ℂ => Complex.exp (w / ρ))
        (Complex.exp (z / ρ) * (1 / ρ)) z := by
      have hinner : HasDerivAt (fun w : ℂ => w / ρ) (1 / ρ) z := by
        simpa using (hasDerivAt_id z).div_const ρ
      exact hinner.cexp
    have hmul := h1.mul h2
    convert hmul using 1
    ring
  have h1z : (1 - z / ρ) ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    exact hz ((div_eq_one_iff_eq hρ).mp h.symm)
  have hexp : Complex.exp (z / ρ) ≠ 0 := Complex.exp_ne_zero _
  rw [logDeriv_apply, hderiv.deriv]
  field_simp [hρ, hzρ, h1z, hexp]
  ring

/-- **The logarithmic derivative of the Riemann canonical product** is the
series `Σ_ρ (1/(z-ρ) + 1/ρ)`, absolutely convergent off the zero set. -/
theorem logDeriv_riemannProduct190 (z : ℂ)
    (hz : ∀ ρ : {ρ : ℂ // NontrivialZero189 ρ}, z ≠ zeroEmbedding190 ρ) :
    logDeriv riemannProduct190 z =
      ∑' ρ : {ρ : ℂ // NontrivialZero189 ρ},
        (1 / (z - zeroEmbedding190 ρ) + 1 / zeroEmbedding190 ρ) := by
  have hf : ∀ ρ : {ρ : ℂ // NontrivialZero189 ρ},
      (fun w : ℂ => (1 - w / zeroEmbedding190 ρ) *
        Complex.exp (w / zeroEmbedding190 ρ)) z ≠ 0 :=
    fun ρ => canonicalFactor190_ne_zero (nontrivialZero189_ne_zero ρ) (hz ρ)
  have hd : ∀ ρ : {ρ : ℂ // NontrivialZero189 ρ}, DifferentiableOn ℂ
      (fun w : ℂ => (1 - w / zeroEmbedding190 ρ) *
        Complex.exp (w / zeroEmbedding190 ρ)) Set.univ := by
    intro ρ
    have h : Differentiable ℂ
        (fun w : ℂ => (1 - w / zeroEmbedding190 ρ) *
          Complex.exp (w / zeroEmbedding190 ρ)) := by
      have hlin : Differentiable ℂ fun w : ℂ => 1 - w / zeroEmbedding190 ρ := by simp
      exact hlin.mul (Complex.differentiable_exp.comp (differentiable_id.div_const _))
    exact h.differentiableOn
  have hm : Summable fun ρ : {ρ : ℂ // NontrivialZero189 ρ} =>
      logDeriv (fun w : ℂ => (1 - w / zeroEmbedding190 ρ) *
        Complex.exp (w / zeroEmbedding190 ρ)) z := by
    have hcongr : (fun ρ : {ρ : ℂ // NontrivialZero189 ρ} =>
        logDeriv (fun w : ℂ => (1 - w / zeroEmbedding190 ρ) *
          Complex.exp (w / zeroEmbedding190 ρ)) z)
        = fun ρ => 1 / (z - zeroEmbedding190 ρ) + 1 / zeroEmbedding190 ρ := by
      funext ρ
      exact logDeriv_canonicalFactor190 (nontrivialZero189_ne_zero ρ) (hz ρ)
    rw [hcongr]
    refine Summable.of_norm_bounded_eventually
      (g := fun ρ : {ρ : ℂ // NontrivialZero189 ρ} => 2 * ‖z‖ * zeroSummand189 ρ) ?_ ?_
    · exact summable_zeroSum189.mul_left _
    · -- eventually `‖ρ‖ ≥ 2‖z‖`, where the summand is `O(‖ρ‖⁻²)`
      have hfin : ({ρ : {ρ : ℂ // NontrivialZero189 ρ} |
          ‖zeroEmbedding190 ρ‖ < 2 * ‖z‖}).Finite := by
        have hsub : zeroEmbedding190 '' {ρ : {ρ : ℂ // NontrivialZero189 ρ} |
            ‖zeroEmbedding190 ρ‖ < 2 * ‖z‖} ⊆ (finite_zeroSet182 (2 * ‖z‖)).toFinset := by
          rintro w ⟨ρ, hρ, rfl⟩
          refine (finite_zeroSet182 (2 * ‖z‖)).mem_toFinset.mpr
            ⟨ρ.2.1, ρ.2.2.1, ?_, ρ.2.2.2⟩
          change |(ρ : ℂ).im| ≤ 2 * ‖z‖
          calc |(ρ : ℂ).im| ≤ ‖(ρ : ℂ)‖ := Complex.abs_im_le_norm _
            _ ≤ 2 * ‖z‖ := le_of_lt hρ
        exact Set.Finite.of_finite_image
          ((finite_zeroSet182 (2 * ‖z‖)).toFinset.finite_toSet.subset hsub)
          Subtype.val_injective.injOn
      have hev : ∀ᶠ ρ in cofinite, 2 * ‖z‖ ≤ ‖zeroEmbedding190 ρ‖ := by
        rw [Filter.eventually_cofinite]
        simpa only [not_le] using hfin
      filter_upwards [hev] with ρ hρ
      have hρ0 : zeroEmbedding190 ρ ≠ 0 := nontrivialZero189_ne_zero ρ
      have hzρ0 : z - zeroEmbedding190 ρ ≠ 0 := sub_ne_zero.mpr (hz ρ)
      have hgeom : ‖zeroEmbedding190 ρ‖ / 2 ≤ ‖z - zeroEmbedding190 ρ‖ := by
        have h := norm_sub_norm_le (zeroEmbedding190 ρ) z
        rw [norm_sub_rev] at h
        linarith
      have hident : 1 / (z - zeroEmbedding190 ρ) + 1 / zeroEmbedding190 ρ =
          z / ((z - zeroEmbedding190 ρ) * zeroEmbedding190 ρ) := by
        field_simp [hzρ0, hρ0]
        ring
      rw [hident, norm_div, norm_mul]
      have hden : (‖zeroEmbedding190 ρ‖ / 2) * ‖zeroEmbedding190 ρ‖ ≤
          ‖z - zeroEmbedding190 ρ‖ * ‖zeroEmbedding190 ρ‖ :=
        mul_le_mul_of_nonneg_right hgeom (norm_nonneg _)
      have hpos : 0 < (‖zeroEmbedding190 ρ‖ / 2) * ‖zeroEmbedding190 ρ‖ := by
        have h := norm_pos_iff.mpr hρ0
        positivity
      calc ‖z‖ / (‖z - zeroEmbedding190 ρ‖ * ‖zeroEmbedding190 ρ‖)
          ≤ ‖z‖ / ((‖zeroEmbedding190 ρ‖ / 2) * ‖zeroEmbedding190 ρ‖) :=
            div_le_div_of_nonneg_left (norm_nonneg _) hpos hden
        _ = 2 * ‖z‖ * zeroSummand189 ρ := by
            simp only [zeroSummand189, zeroEmbedding190]
            have h : ‖(ρ : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hρ0
            field_simp
  have htend : MultipliableLocallyUniformlyOn
      (fun (ρ : {ρ : ℂ // NontrivialZero189 ρ}) (w : ℂ) =>
        (1 - w / zeroEmbedding190 ρ) * Complex.exp (w / zeroEmbedding190 ρ)) Set.univ :=
    multipliableLocallyUniformlyOn_canonicalProduct_gen zeroEmbedding190
      summable_riemannProduct190_index
  have hnez : (∏' ρ : {ρ : ℂ // NontrivialZero189 ρ},
      (1 - z / zeroEmbedding190 ρ) * Complex.exp (z / zeroEmbedding190 ρ)) ≠ 0 := by
    simpa only [riemannProduct190] using riemannProduct190_ne_zero_off z hz
  have h := logDeriv_tprod_eq_tsum (s := Set.univ) isOpen_univ (Set.mem_univ z)
    hf hd hm htend hnez
  beta_reduce at h
  have hfunc : riemannProduct190 = fun x =>
      ∏' ρ : {ρ : ℂ // NontrivialZero189 ρ},
        (1 - x / zeroEmbedding190 ρ) * Complex.exp (x / zeroEmbedding190 ρ) := rfl
  rw [hfunc]
  rw [h]
  exact tsum_congr fun ρ =>
    logDeriv_canonicalFactor190 (nontrivialZero189_ne_zero ρ) (hz ρ)

end ProofGen.Erdos479
