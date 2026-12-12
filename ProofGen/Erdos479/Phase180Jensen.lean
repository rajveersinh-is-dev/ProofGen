module

public import Mathlib.Analysis.Complex.JensenFormula

/-!
# Erdős Problem 479, Wall 1 foundation: Jensen's formula

## Goal

For `R > 0`, an analytic function `f` on the closed disc `Metric.closedBall 0 R` with
`f 0 ≠ 0`, and a finite list `s` of the zeros of `f` in the open disc (with multiplicity),

  `Real.log ‖f 0‖ + ∑ z ∈ s, Real.log (R / ‖z‖) = Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R`.

## What is delivered

* Blaschke factors `blaschkeFactor180 R a z = R (z - a) / (R² - ā z)` and Blaschke products:
  the denominator is nonzero on the disc, `‖blaschkeFactor180 R a z‖ = 1` on the circle
  `‖z‖ = R`, `‖blaschkeFactor180 R a 0‖ = ‖a‖ / R`, and analyticity on the disc.
* The zero-free mean value property for `Real.log ‖g ·‖`.
* `jensen_formula_finsum`: Mathlib's Jensen formula
  (`AnalyticOnNhd.circleAverage_log_norm`) in the classical shape
  `log ‖f 0‖ + ∑ᶠ u, divisor f u * log (R / ‖u‖) = circleAverage …`.
* `jensen_formula_multiset`: the same with the zeros listed as a multiset `s`
  (multiplicity = `s.count`), i.e. the classical textbook statement, and
  `jensen_formula_finset` for simple zeros listed in a `Finset`.

Mathlib already proves the analytic core (`MeromorphicOn.circleAverage_log_norm` in
`Mathlib/Analysis/Complex/JensenFormula.lean`); this file provides the classical
reformulations and the Blaschke material.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set
open scoped Topology

namespace ProofGen.Erdos479

noncomputable section

/-! ## Blaschke factors -/

/-- The Blaschke factor of `a` for the disc of radius `R`:
`b(z) = R (z - a) / (R² - ā z)`.  It vanishes at `a`, has a pole at `R² / ā`
(outside the disc when `‖a‖ < R`), and has modulus `1` on the circle `‖z‖ = R`. -/
def blaschkeFactor180 (R : ℝ) (a z : ℂ) : ℂ :=
  (R : ℂ) * (z - a) / ((R : ℂ) ^ 2 - star a * z)

/-- Algebraic identity behind the Blaschke factor: on the circle of radius `R`,
`R² - ā z = z · conj (z - a)`. -/
theorem blaschkeFactor180_denom_eq {a z : ℂ} {R : ℝ} (hz : ‖z‖ = R) :
    (R : ℂ) ^ 2 - star a * z = z * star (z - a) := by
  have h : z * star z = ((‖z‖ : ℂ)) ^ 2 := Complex.mul_conj' z
  rw [hz] at h
  rw [star_sub]
  rw [mul_sub, ← h]
  ring

/-- The denominator of the Blaschke factor has norm `R ‖z - a‖` on the circle of radius `R`. -/
theorem norm_blaschkeFactor180_denom {a z : ℂ} {R : ℝ} (hz : ‖z‖ = R) :
    ‖(R : ℂ) ^ 2 - star a * z‖ = R * ‖z - a‖ := by
  rw [blaschkeFactor180_denom_eq hz, norm_mul, hz, norm_star]

/-- The Blaschke denominator does not vanish on the open disc when `‖a‖ < R`. -/
theorem blaschkeFactor180_denom_ne_zero {R : ℝ} (hR : 0 < R) {a z : ℂ}
    (ha : ‖a‖ < R) (hz : ‖z‖ < R) :
    (R : ℂ) ^ 2 - star a * z ≠ 0 := by
  intro h
  have h' : star a * z = (R : ℂ) ^ 2 := by
    rw [sub_eq_zero] at h
    exact h.symm
  have hnorm : ‖star a * z‖ = R ^ 2 := by
    rw [h', norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hlt : ‖star a * z‖ < R ^ 2 := by
    rw [norm_mul, norm_star]
    rcases eq_or_ne z 0 with hz0 | hz0
    · simp [hz0]
      positivity
    · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      calc ‖a‖ * ‖z‖ < R * ‖z‖ := by gcongr
        _ < R * R := by gcongr
        _ = R ^ 2 := (pow_two R).symm
  rw [hnorm] at hlt
  exact (lt_irrefl _) hlt

/-- The Blaschke factor has modulus one on the circle `‖z‖ = R` (for `‖a‖ < R`, `R > 0`). -/
theorem norm_blaschkeFactor180_eq_one {R : ℝ} (hR : 0 < R) {a z : ℂ}
    (ha : ‖a‖ < R) (hz : ‖z‖ = R) :
    ‖blaschkeFactor180 R a z‖ = 1 := by
  have hz0 : z ≠ 0 := by
    rw [← norm_ne_zero_iff, hz]
    exact hR.ne'
  have hden : (R : ℂ) ^ 2 - star a * z ≠ 0 := by
    rw [blaschkeFactor180_denom_eq hz]
    exact mul_ne_zero (by simpa using hz0) (star_ne_zero.mpr (sub_ne_zero.mpr (by
      intro h
      have hza : ‖a‖ = R := by rw [← h]; exact hz
      rw [hza] at ha
      exact (lt_irrefl _) ha)))
  have hne : ‖z - a‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]
    intro h
    have hza : ‖a‖ = R := by rw [← h]; exact hz
    rw [hza] at ha
    exact (lt_irrefl _) ha
  unfold blaschkeFactor180
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    norm_blaschkeFactor180_denom hz]
  field_simp

/-- The value of the Blaschke factor at the centre: `‖b(0)‖ = ‖a‖ / R`. -/
theorem norm_blaschkeFactor180_zero {R : ℝ} (hR : 0 < R) (a : ℂ) :
    ‖blaschkeFactor180 R a 0‖ = ‖a‖ / R := by
  unfold blaschkeFactor180
  rw [zero_sub, mul_zero, sub_zero, mul_neg, norm_div, norm_neg, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hR]
  field_simp

/-- The Blaschke factor is analytic on the open disc when `‖a‖ < R`. -/
theorem analyticAt_blaschkeFactor180 {R : ℝ} (hR : 0 < R) {a z : ℂ}
    (ha : ‖a‖ < R) (hz : ‖z‖ < R) :
    AnalyticAt ℂ (blaschkeFactor180 R a) z := by
  have hden := blaschkeFactor180_denom_ne_zero hR ha hz
  unfold blaschkeFactor180
  exact (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hden

/-- A Blaschke factor vanishes exactly at its zero `a` inside the disc. -/
theorem blaschkeFactor180_eq_zero_iff {R : ℝ} (hR : 0 < R) {a z : ℂ}
    (ha : ‖a‖ < R) (hz : ‖z‖ < R) :
    blaschkeFactor180 R a z = 0 ↔ z = a := by
  have hden := blaschkeFactor180_denom_ne_zero hR ha hz
  unfold blaschkeFactor180
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by exact_mod_cast hR.ne'))
    · exact absurd h hden
  · intro h
    left
    rw [h, sub_self, mul_zero]

/-! ## Blaschke products -/

/-- The Blaschke product over a finite set of zeros. -/
def blaschkeProduct180 (R : ℝ) (s : Finset ℂ) : ℂ → ℂ :=
  ∏ a ∈ s, blaschkeFactor180 R a

/-- A Blaschke product has modulus one on the circle `‖z‖ = R`. -/
theorem norm_blaschkeProduct180_eq_one {R : ℝ} (hR : 0 < R) {s : Finset ℂ}
    (hs : ∀ a ∈ s, ‖a‖ < R) {z : ℂ} (hz : ‖z‖ = R) :
    ‖blaschkeProduct180 R s z‖ = 1 := by
  rw [blaschkeProduct180, Finset.prod_apply, norm_prod]
  exact Finset.prod_eq_one fun a ha => norm_blaschkeFactor180_eq_one hR (hs a ha) hz

/-- The modulus of a Blaschke product at the centre is the product of `‖a‖ / R`. -/
theorem norm_blaschkeProduct180_zero {R : ℝ} (hR : 0 < R) (s : Finset ℂ) :
    ‖blaschkeProduct180 R s 0‖ = ∏ a ∈ s, ‖a‖ / R := by
  rw [blaschkeProduct180, Finset.prod_apply, norm_prod]
  exact Finset.prod_congr rfl fun a _ => norm_blaschkeFactor180_zero hR a

/-- A Blaschke product is analytic on the open disc. -/
theorem analyticAt_blaschkeProduct180 {R : ℝ} (hR : 0 < R) {s : Finset ℂ}
    (hs : ∀ a ∈ s, ‖a‖ < R) {z : ℂ} (hz : ‖z‖ < R) :
    AnalyticAt ℂ (blaschkeProduct180 R s) z :=
  Finset.analyticAt_prod s fun a ha => analyticAt_blaschkeFactor180 hR (hs a ha) hz

/-- Inside the disc, a Blaschke product vanishes exactly at the listed zeros. -/
theorem blaschkeProduct180_eq_zero_iff {R : ℝ} (hR : 0 < R) {s : Finset ℂ}
    (hs : ∀ a ∈ s, ‖a‖ < R) {z : ℂ} (hz : ‖z‖ < R) :
    blaschkeProduct180 R s z = 0 ↔ z ∈ s := by
  rw [blaschkeProduct180, Finset.prod_apply, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨a, ha, hza⟩
    rw [blaschkeFactor180_eq_zero_iff hR (hs a ha) hz] at hza
    rwa [hza]
  · intro hz'
    exact ⟨z, hz', (blaschkeFactor180_eq_zero_iff hR (hs z hz') hz).mpr rfl⟩

/-- Inside the disc but away from the zeros, a Blaschke product does not vanish. -/
theorem blaschkeProduct180_ne_zero {R : ℝ} (hR : 0 < R) {s : Finset ℂ}
    (hs : ∀ a ∈ s, ‖a‖ < R) {z : ℂ} (hz : ‖z‖ < R) (hzs : z ∉ s) :
    blaschkeProduct180 R s z ≠ 0 :=
  fun h => hzs ((blaschkeProduct180_eq_zero_iff hR hs hz).mp h)

/-- The circle average of `log ‖b‖` for a Blaschke product is zero: a Blaschke product
is an inner function with `‖b‖ = 1` on the circle. -/
theorem circleAverage_log_norm_blaschkeProduct180 {R : ℝ} (hR : 0 < R) {s : Finset ℂ}
    (hs : ∀ a ∈ s, ‖a‖ < R) :
    circleAverage (fun z => Real.log ‖blaschkeProduct180 R s z‖) 0 R = 0 := by
  rw [circleAverage_congr_sphere (f₂ := fun _ => 0) fun z hz => ?_]
  · rw [circleAverage_const]
  · have hz' : ‖z‖ = R := by
      simpa [abs_of_pos hR] using mem_sphere_iff_norm.mp hz
    rw [norm_blaschkeProduct180_eq_one hR hs hz']
    simp

end

/-! ## The mean value property for `log ‖g‖` -/

/-- Mean value property of `Real.log ‖g ·‖` for a zero-free analytic function on a closed disc,
proved from the harmonic mean value property. -/
theorem circleAverage_log_norm_eq_log_norm_of_ne_zero {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (h₁g : AnalyticOnNhd ℂ g (closedBall 0 R))
    (h₂g : ∀ u ∈ closedBall 0 R, g u ≠ 0) :
    circleAverage (fun z => Real.log ‖g z‖) 0 R = Real.log ‖g 0‖ := by
  have h₁g' : AnalyticOnNhd ℂ g (closedBall 0 |R|) := by rwa [abs_of_pos hR]
  have h₂g' : ∀ u ∈ closedBall 0 |R|, g u ≠ 0 := by
    intro u hu
    exact h₂g u (by rwa [abs_of_pos hR] at hu)
  -- `log ‖g ·‖` is harmonic on the closed disc, so the mean value property applies
  exact InnerProductSpace.HarmonicOnNhd.circleAverage_eq fun x hx =>
    (h₁g' x hx).harmonicAt_log_norm (h₂g' x hx)

/-! ## Jensen's formula -/

/-- **Jensen's formula**, finsum form: for `f` analytic on the closed disc of radius `R`
around `0` with `f 0 ≠ 0`, the circle average of `log ‖f‖` equals `log ‖f 0‖` plus the
zero correction `∑ᶠ u, (order of f at u) · log (R / ‖u‖)`. -/
theorem jensen_formula_finsum {R : ℝ} {f : ℂ → ℂ}
    (h₁f : AnalyticOnNhd ℂ f (closedBall 0 |R|)) (h₀f : f 0 ≠ 0) :
    Real.log ‖f 0‖
        + ∑ᶠ u, MeromorphicOn.divisor f (closedBall 0 |R|) u * Real.log (R / ‖u‖)
      = circleAverage (fun z => Real.log ‖f z‖) 0 R := by
  have hj := h₁f.circleAverage_log_norm h₀f
  rw [hj, add_comm (Real.log ‖f 0‖)]
  congr 1
  apply finsum_congr
  intro u
  rw [zero_sub, norm_neg, div_eq_mul_inv]

/-- **Jensen's formula**, classical form: for `f` analytic on the closed disc of radius `R`
around `0` with `f 0 ≠ 0`, and a multiset `s` listing the zeros of `f` in the disc with
multiplicity (`divisor f u = s.count u`), one has
`log ‖f 0‖ + ∑ z ∈ s, log (R / ‖z‖) = circleAverage (log ‖f‖) 0 R`. -/
theorem jensen_formula_multiset {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (h₁f : AnalyticOnNhd ℂ f (closedBall 0 R)) (h₀f : f 0 ≠ 0) {s : Multiset ℂ}
    (hdiv : ∀ z, MeromorphicOn.divisor f (closedBall 0 R) z = s.count z) :
    Real.log ‖f 0‖ + (s.map fun z => Real.log (R / ‖z‖)).sum
      = circleAverage (fun z => Real.log ‖f z‖) 0 R := by
  have h₁f' : AnalyticOnNhd ℂ f (closedBall 0 |R|) := by rwa [abs_of_pos hR]
  have hj := jensen_formula_finsum h₁f' h₀f
  have hbridge : (s.map fun z => Real.log (R / ‖z‖)).sum
      = ∑ᶠ u, MeromorphicOn.divisor f (closedBall 0 |R|) u * Real.log (R / ‖u‖) := by
    -- the divisor is supported on the listed zeros
    have hsupp : (fun u => MeromorphicOn.divisor f (closedBall 0 |R|) u
        * Real.log (R / ‖u‖)).support ⊆ s.toFinset := by
      intro u hu
      rw [Function.mem_support] at hu
      by_contra h
      apply hu
      have hu' : u ∉ s := fun hu' => h (Multiset.mem_toFinset.mpr hu')
      rw [abs_of_pos hR, hdiv, Multiset.count_eq_zero.mpr hu']
      simp
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    trans ∑ u ∈ s.toFinset, s.count u • Real.log (R / ‖u‖)
    · exact Finset.sum_multiset_map_count s (fun z => Real.log (R / ‖z‖))
    · apply Finset.sum_congr rfl
      intro u hu
      rw [abs_of_pos hR, hdiv u, ← zsmul_eq_mul, natCast_zsmul]
  rw [hbridge, hj]

/-- **Jensen's formula**, finset form with simple zeros: if `s` lists the zeros of `f` in the
disc, each simply (`divisor f u = 1` for `u ∈ s`, `0` otherwise), then
`log ‖f 0‖ + ∑ z ∈ s, log (R / ‖z‖) = circleAverage (log ‖f‖) 0 R`. -/
theorem jensen_formula_finset {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (h₁f : AnalyticOnNhd ℂ f (closedBall 0 R)) (h₀f : f 0 ≠ 0) {s : Finset ℂ}
    (hdiv : ∀ z, MeromorphicOn.divisor f (closedBall 0 R) z = if z ∈ s then 1 else 0) :
    Real.log ‖f 0‖ + ∑ z ∈ s, Real.log (R / ‖z‖)
      = circleAverage (fun z => Real.log ‖f z‖) 0 R := by
  have hcount : ∀ z, s.val.count z = if z ∈ s then 1 else 0 := by
    intro z
    split_ifs with hz
    · exact Multiset.count_eq_one_of_mem s.nodup (Finset.mem_val.mpr hz)
    · exact Multiset.count_eq_zero.mpr (by rwa [Finset.mem_val])
  have h := jensen_formula_multiset hR h₁f h₀f (s := s.val) fun z => by
    rw [hdiv z, hcount z]
    split_ifs <;> simp
  change Real.log ‖f 0‖ + (s.val.map fun z => Real.log (R / ‖z‖)).sum
      = circleAverage (fun z => Real.log ‖f z‖) 0 R
  exact h

/-- **Jensen's formula** for simple zeros: if the zeros of `f` in the open disc are exactly the
finite set `s`, each of them simple, and `f` has no zeros on the boundary circle, then
`log ‖f 0‖ + ∑ z ∈ s, log (R / ‖z‖) = circleAverage (log ‖f‖) 0 R`. -/
theorem jensen_formula_of_simple_zeros {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (h₁f : AnalyticOnNhd ℂ f (closedBall 0 R)) (h₀f : f 0 ≠ 0) {s : Finset ℂ}
    (hs : ∀ z ∈ s, z ∈ ball 0 R)
    (hzero : ∀ z ∈ ball 0 R, f z = 0 ↔ z ∈ s)
    (hsimple : ∀ z ∈ s, analyticOrderAt f z = 1)
    (hsphere : ∀ z ∈ sphere 0 R, f z ≠ 0) :
    Real.log ‖f 0‖ + ∑ z ∈ s, Real.log (R / ‖z‖)
      = circleAverage (fun z => Real.log ‖f z‖) 0 R := by
  apply jensen_formula_finset hR h₁f h₀f
  intro z
  by_cases hz : z ∈ closedBall 0 R
  · rw [MeromorphicOn.AnalyticOnNhd.divisor_apply h₁f hz]
    by_cases hzs : z ∈ s
    · rw [ite_eq_left hzs, hsimple z hzs]
      simp
    · rw [ite_eq_right hzs]
      have hne : f z ≠ 0 := by
        by_cases hzb : z ∈ ball 0 R
        · exact fun h => hzs ((hzero z hzb).mp h)
        · have hzsph : z ∈ sphere 0 R := by
            rw [mem_ball, not_lt, dist_zero_right] at hzb
            rw [mem_closedBall, dist_zero_right] at hz
            rw [mem_sphere_iff_norm]
            simpa using le_antisymm hz hzb
          exact hsphere z hzsph
      rw [(h₁f z hz).analyticOrderAt_eq_zero.mpr hne]
      simp
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz, ite_eq_right]
    intro hzs
    exact hz (ball_subset_closedBall (hs z hzs))

end ProofGen.Erdos479
