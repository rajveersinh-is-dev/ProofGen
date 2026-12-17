module

public import Mathlib.Analysis.Complex.CanonicalDecomposition
public import Mathlib.Tactic

/-!
# Erdős Problem 479: Phase 180 (foundation task B) — finite Blaschke products

For `R > 0` and a finite set `s` of points of the open disc `‖w‖ < R`, the finite
Blaschke product with zeros `s` is

`blaschke180 R s z = ∏ w ∈ s, R (z - w) / (R ^ 2 - conj w * z)`.

Each factor is the reciprocal of Mathlib's canonical factor
`Complex.canonicalFactor R w z = (R ^ 2 - conj w * z) / (R (z - w))`
(`Mathlib/Analysis/Complex/CanonicalDecomposition.lean`), which is analytic and
nonzero on the disc and has norm one on the circle of radius `R`. We record:

* `blaschke180_denom_ne_zero`: every denominator is nonzero on the disc;
* `blaschke180_ne_zero_on_ball`: the product has no zeros on the disc away from
  its zero set `s`;
* `blaschke180_analytic`: the product is analytic, hence differentiable, on the
  disc `‖z‖ < R` (the poles `R ^ 2 / conj w` all have norm `R ^ 2 / ‖w‖ > R`);
* `norm_blaschke180_eq_one_on_circle`: the product has norm one on `‖z‖ = R`;
* `blaschke180_zero_iff`: on the disc the product vanishes exactly on `s`;
* `norm_blaschke180_zero`: its value at the origin has norm `∏ w ∈ s, ‖w‖ / R`.

## Note on the first requested item

The specification read "for `‖z‖ < R`, `blaschke180 R s z ≠ 0`", but this is false
when `z ∈ s`: the factor at `w = z` has numerator `0` while its denominator is
`R ^ 2 - ‖z‖ ^ 2 > 0`. We prove instead the correct statement with the additional
hypothesis `z ∉ s`; the exact zero set on the disc is `blaschke180_zero_iff`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open scoped ComplexConjugate Topology
open Finset Metric

noncomputable section

/-- Finite Blaschke product of radius `R` with zeros in the finite set `s`. -/
def blaschke180 (R : ℝ) (s : Finset ℂ) (z : ℂ) : ℂ :=
  ∏ w ∈ s, (R * (z - w)) / (R ^ 2 - (starRingEnd ℂ w) * z)

/-- Each Blaschke factor is the reciprocal of Mathlib's canonical factor. -/
lemma blaschke180_eq_prod_inv_canonical (R : ℝ) (s : Finset ℂ) (z : ℂ) :
    blaschke180 R s z = ∏ w ∈ s, (Complex.canonicalFactor R w z)⁻¹ := by
  simp only [blaschke180, Complex.canonicalFactor_apply, inv_div]

/-- The denominator of every factor is nonzero on the open disc of radius `R`:
`‖conj w * z‖ = ‖w‖ ‖z‖ < R * R = ‖R ^ 2‖`. -/
lemma blaschke180_denom_ne_zero {R : ℝ} (hR : 0 < R) {s : Finset ℂ}
    (hs : ∀ w ∈ s, ‖w‖ < R) {z : ℂ} (hz : ‖z‖ < R) {w : ℂ} (hw : w ∈ s) :
    (R : ℂ) ^ 2 - (starRingEnd ℂ w) * z ≠ 0 := by
  intro h
  have h' : (R : ℂ) ^ 2 = (starRingEnd ℂ w) * z := sub_eq_zero.mp h
  have hnorm : R ^ 2 = ‖w‖ * ‖z‖ := by
    have h1 := congrArg norm h'
    rwa [norm_pow, norm_mul, starRingEnd_apply, norm_star,
      Complex.norm_of_nonneg hR.le] at h1
  have hlt : ‖w‖ * ‖z‖ < R ^ 2 := by
    have hwR := hs w hw
    have hzR := hz
    nlinarith [norm_nonneg w, norm_nonneg z]
  linarith

/-- On the disc, the Blaschke product vanishes exactly on its zero set `s`. -/
theorem blaschke180_zero_iff {R : ℝ} {s : Finset ℂ}
    (hs : ∀ w ∈ s, ‖w‖ < R) {z : ℂ} (hz : ‖z‖ < R) :
    blaschke180 R s z = 0 ↔ z ∈ s := by
  rw [blaschke180_eq_prod_inv_canonical, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨w, hw, hw0⟩
    have hcf : Complex.canonicalFactor R w z = 0 := by
      by_contra hne
      exact inv_ne_zero hne hw0
    have hzw : z = w :=
      (Complex.canonicalFactor_eq_zero_iff (mem_ball_zero_iff.mpr (hs w hw))
        (mem_ball_zero_iff.mpr hz)).mp hcf
    rwa [hzw]
  · intro hzs
    exact ⟨z, hzs, by simp [Complex.canonicalFactor_apply_self]⟩

/-- The Blaschke product has no zeros on the disc away from its zero set. -/
theorem blaschke180_ne_zero_on_ball {R : ℝ} {s : Finset ℂ}
    (hs : ∀ w ∈ s, ‖w‖ < R) {z : ℂ} (hz : ‖z‖ < R) (hzs : z ∉ s) :
    blaschke180 R s z ≠ 0 := by
  rw [blaschke180_eq_prod_inv_canonical]
  rw [Finset.prod_ne_zero_iff]
  intro w hw
  refine inv_ne_zero (Complex.canonicalFactor_ne_zero ?_ ?_ ?_)
  · exact mem_ball_zero_iff.mpr (hs w hw)
  · exact mem_closedBall_zero_iff.mpr hz.le
  · intro hzw
    exact hzs (hzw ▸ hw)

/-- `blaschke180 R s` is differentiable on the disc `‖z‖ < R` (all poles
`R ^ 2 / conj w` have norm `R ^ 2 / ‖w‖ > R`). -/
theorem blaschke180_analytic {R : ℝ} (hR : 0 < R) {s : Finset ℂ}
    (hs : ∀ w ∈ s, ‖w‖ < R) :
    DifferentiableOn ℂ (blaschke180 R s) (ball (0 : ℂ) R) := by
  have hmain : ∀ s : Finset ℂ, (∀ w ∈ s, ‖w‖ < R) →
      DifferentiableOn ℂ (blaschke180 R s) (ball (0 : ℂ) R) := by
    intro s
    induction s using Finset.induction with
    | empty =>
        intro _
        have h : blaschke180 R (∅ : Finset ℂ) = fun _ => (1 : ℂ) := by
          funext z
          simp [blaschke180]
        rw [h]
        exact differentiableOn_const (𝕜 := ℂ) (E := ℂ) (1 : ℂ)
    | insert a s ha ih =>
        intro hs
        have hs' : ∀ w ∈ s, ‖w‖ < R := fun w hw => hs w (mem_insert_of_mem hw)
        have hfa : DifferentiableOn ℂ
            (fun z : ℂ => (R * (z - a)) / (R ^ 2 - (starRingEnd ℂ a) * z))
            (ball (0 : ℂ) R) := by
          apply DifferentiableOn.div
          · exact (differentiableOn_const (𝕜 := ℂ) (R : ℂ)).mul
              ((differentiableOn_id (𝕜 := ℂ) (E := ℂ)).sub
                (differentiableOn_const (𝕜 := ℂ) a))
          · exact (differentiableOn_const (𝕜 := ℂ) ((R : ℂ) ^ 2)).sub
              ((differentiableOn_const (𝕜 := ℂ) (starRingEnd ℂ a)).mul
                (differentiableOn_id (𝕜 := ℂ) (E := ℂ)))
          · intro z hz
            exact blaschke180_denom_ne_zero hR hs (mem_ball_zero_iff.mp hz)
              (mem_insert_self a s)
        have hprod : DifferentiableOn ℂ
            ((fun z : ℂ => (R * (z - a)) / (R ^ 2 - (starRingEnd ℂ a) * z)) *
              blaschke180 R s) (ball (0 : ℂ) R) :=
          hfa.mul (ih hs')
        have hfun : blaschke180 R (insert a s) =
            (fun z : ℂ => (R * (z - a)) / (R ^ 2 - (starRingEnd ℂ a) * z)) *
              blaschke180 R s := by
          funext z
          simp only [blaschke180, Finset.prod_insert ha, Pi.mul_apply]
        rwa [hfun]
  exact hmain s hs

/-- On the circle `‖z‖ = R`, every Blaschke factor has norm one, so the product
has norm one. -/
theorem norm_blaschke180_eq_one_on_circle {R : ℝ} {s : Finset ℂ}
    (hs : ∀ w ∈ s, ‖w‖ < R) {z : ℂ} (hz : ‖z‖ = R) :
    ‖blaschke180 R s z‖ = 1 := by
  rw [blaschke180_eq_prod_inv_canonical, norm_prod]
  refine Finset.prod_eq_one fun w hw => ?_
  have hw' : w ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (hs w hw)
  have hz' : z ∈ sphere (0 : ℂ) R := mem_sphere_zero_iff_norm.mpr hz
  rw [norm_inv, Complex.norm_canonicalFactor_eval_circle_eq_one hw' hz', inv_one]

/-- The Blaschke product at the origin has norm `∏ w ∈ s, ‖w‖ / R`. -/
theorem norm_blaschke180_zero {R : ℝ} (hR : 0 < R) (s : Finset ℂ) :
    ‖blaschke180 R s 0‖ = ∏ w ∈ s, ‖w‖ / R := by
  have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [blaschke180, norm_prod]
  refine Finset.prod_congr rfl fun w _hw => ?_
  have hfac : (R * (0 - w)) / (R ^ 2 - (starRingEnd ℂ w) * 0) = -(w / (R : ℂ)) := by
    rw [starRingEnd_apply, Complex.star_def, mul_zero, sub_zero]
    field_simp [hRne]
    ring
  rw [hfac, norm_neg, norm_div, Complex.norm_of_nonneg hR.le]

end

end ProofGen.Erdos479
