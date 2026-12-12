module

public import ProofGen.Erdos479.Phase179PerronRect

/-!
# Erdős Problem 479, Wall 1 foundation: the argument principle on rectangles

## Goal

A zero-counting tool for the completion `Ξ` that is independent of Jensen's formula:
the argument principle on an axis-parallel rectangle `[a,b] × [c,d]`,

  `(2πi)⁻¹ ∮_{∂R} f'/f = (number of zeros of f inside R, with multiplicity)`,

together with the quantitative corollary

  `N ≤ (perimeter/(2π)) · sup_{∂R} ‖f'‖ / c`   whenever `‖f‖ ≥ c > 0` on `∂R`.

## What is delivered

* `rectBoundary180 f a b c d`: the counterclockwise boundary integral of `f`
  over `[a,b] × [c,d]`, written as the four edge integrals
  `bottom − top + i·right − i·left` (the orientation of
  `boundary_inv_rect_general179`).
* `rectBoundary180_eq_zero_of_continuousOn_of_differentiableOn`: Cauchy–Goursat
  for the rectangle (Mathlib's
  `Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`).
* `rectBoundary180_inv_general`: for any rectangle containing `0` in its
  interior, `∮ 1/z = 2πi`. The symmetric case is Phase 179's
  `boundary_inv_rect_general179`; the general `[c,d]` follows by Cauchy–Goursat
  on the strip between `[c,d]` and the symmetric `[−d,d]` (the strip avoids `0`).
* `rectBoundary180_inv_sub`: for `z₀` in the interior, `∮ 1/(z − z₀) = 2πi`
  (translation of the previous point).
* `rectBoundary180_logDeriv_factor`: the argument principle in the factored
  form `f = (∏ w ∈ s, (z − w) ^ m w) * h` with `h` differentiable and zero-free
  on a neighbourhood of the rectangle: `∮ f'/f = 2πi · ∑ m w`.
* `count_le_of_bound`: the norm corollary `(∑ m w) ≤ perimeter·M/(2π·c)`
  for `‖f‖ ≥ c` and `‖f'‖ ≤ M` on the boundary.

## Honest status

The argument principle is stated in the *factored* form: the input is a
factorization `f = P·h` with `h` zero-free on a neighbourhood of the rectangle,
which is exactly the data "the zeros of `f` in the rectangle are `s` with
multiplicities `m`". Passing from `analyticOrderAt` data to this factorization
(for an entire `f`) is the remaining bridge, not formalized here.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset MeasureTheory
open scoped Topology

noncomputable section

/-! ## The rectangle boundary integral -/

/-- The boundary integral of `f` over the rectangle `[a,b] × [c,d]`, oriented
counterclockwise: the bottom edge (height `c`, left to right), the right edge
(`b`, bottom to top), the top edge (height `d`, right to left), and the left
edge (`a`, top to bottom):
`bottom − top + i·right − i·left`. -/
def rectBoundary180 (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ σ in a..b, f ((σ : ℂ) + (c : ℂ) * Complex.I))
    - (∫ σ in a..b, f ((σ : ℂ) + (d : ℂ) * Complex.I))
    + Complex.I * (∫ t in c..d, f ((b : ℂ) + (t : ℂ) * Complex.I))
    - Complex.I * (∫ t in c..d, f ((a : ℂ) + (t : ℂ) * Complex.I))

/-- The closed rectangle `[a,b] × [c,d]` as a subset of `ℂ`. -/
def rect180 (a b c d : ℝ) : Set ℂ := Set.Icc a b ×ℂ Set.Icc c d

/-- The open rectangle `(a,b) × (c,d)` as a subset of `ℂ`. -/
def rectOpen180 (a b c d : ℝ) : Set ℂ := Set.Ioo a b ×ℂ Set.Ioo c d

/-- The boundary of the rectangle `[a,b] × [c,d]`: the union of its four edges. -/
def rectBoundarySet180 (a b c d : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Set.uIcc a b ∧ z.im ∈ ({c, d} : Set ℝ)}
    ∪ {z : ℂ | z.re ∈ ({a, b} : Set ℝ) ∧ z.im ∈ Set.uIcc c d}

theorem mem_rect180 {a b c d : ℝ} {z : ℂ} :
    z ∈ rect180 a b c d ↔ a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d := by
  simp [rect180, Complex.mem_reProdIm, Set.mem_Icc, and_assoc]

theorem mem_rectOpen180 {a b c d : ℝ} {z : ℂ} :
    z ∈ rectOpen180 a b c d ↔ a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d := by
  simp [rectOpen180, Complex.mem_reProdIm, Set.mem_Ioo, and_assoc]

/-- **Cauchy–Goursat for the rectangle.** If `f` is continuous on the closed
rectangle and complex differentiable on its interior, the boundary integral
vanishes. This is Mathlib's
`Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`,
restated for `rectBoundary180`. -/
theorem rectBoundary180_eq_zero_of_continuousOn_of_differentiableOn {f : ℂ → ℂ}
    {a b c d : ℝ}
    (Hc : ContinuousOn f (Set.uIcc a b ×ℂ Set.uIcc c d))
    (Hd : DifferentiableOn ℂ f (Set.Ioo (min a b) (max a b) ×ℂ
      Set.Ioo (min c d) (max c d))) :
    rectBoundary180 f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
    ((a : ℂ) + (c : ℂ) * Complex.I) ((b : ℂ) + (d : ℂ) * Complex.I) ?_ ?_
  · simpa [rectBoundary180, smul_eq_mul] using h
  · simpa using Hc
  · simpa using Hd

/-! ## The residue of `1/(z − z₀)` on a rectangle -/

/-- `z⁻¹` is continuous and differentiable off the imaginary axis
`{z | z.im < 0}`. -/
theorem inv_continuousOn_im_neg {s : Set ℂ} (hs : ∀ z ∈ s, z.im < 0) :
    ContinuousOn (fun z : ℂ => z⁻¹) s := by
  refine ContinuousOn.inv₀ continuousOn_id (fun z hz => ?_)
  intro h
  have hz0 : z.im = 0 := by rw [h]; simp
  have := hs z hz
  rw [hz0] at this
  exact lt_irrefl _ this

/-- **The boundary integral of `1/z` over a strip below the real axis vanishes**:
the strip `[a,b] × [c,−d]` with `c < 0 < d` avoids `0`. -/
theorem rectBoundary180_inv_strip {a b c d : ℝ} (hc : c < 0) (hd : 0 < d) :
    rectBoundary180 (fun z : ℂ => z⁻¹) a b c (-d) = 0 := by
  refine rectBoundary180_eq_zero_of_continuousOn_of_differentiableOn ?_ ?_
  · refine inv_continuousOn_im_neg (fun z hz => ?_)
    rw [Complex.mem_reProdIm] at hz
    have hmax : max c (-d) < 0 := max_lt hc (by linarith)
    exact lt_of_le_of_lt hz.2.2 hmax
  · intro z hz
    rw [Complex.mem_reProdIm] at hz
    have hmax : max c (-d) < 0 := max_lt hc (by linarith)
    have hzlt : z.im < 0 := lt_trans hz.2.2 hmax
    have hzne : z ≠ 0 := by
      intro h
      rw [h] at hzlt
      simp at hzlt
    exact (differentiableAt_inv (𝕜 := ℂ) hzne).differentiableWithinAt

/-- **The symmetric rectangle:** for `a < 0 < b` and `T > 0`,
`∮_{∂([a,b] × [−T,T])} 1/z = 2πi`. This is Phase 179's
`boundary_inv_rect_general179`. -/
theorem rectBoundary180_inv_symm {a b T : ℝ} (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    rectBoundary180 (fun z : ℂ => z⁻¹) a b (-T) T
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
  simpa [rectBoundary180] using boundary_inv_rect_general179 ha hb hT

/-- **The residue of `1/z` on any rectangle containing `0` in its interior** is
`2πi`. Reduce to the symmetric rectangle `[a,b] × [−d,d]` (Phase 179) plus the
strip `[a,b] × [c,−d]`, where `1/z` is holomorphic. -/
theorem rectBoundary180_inv_general {a b c d : ℝ} (ha : a < 0) (hb : 0 < b)
    (hc : c < 0) (hd : 0 < d) :
    rectBoundary180 (fun z : ℂ => z⁻¹) a b c d
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
  have hsym := rectBoundary180_inv_symm ha hb hd
  have hstrip := rectBoundary180_inv_strip (a := a) (b := b) hc hd
  have hcontb : Continuous fun t : ℝ => ((b : ℂ) + (t : ℂ) * Complex.I)⁻¹ := by
    apply Continuous.inv₀
    · fun_prop
    · intro t h
      have hre := congrArg Complex.re h
      simp at hre
      exact hb.ne' hre
  have hconta : Continuous fun t : ℝ => ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹ := by
    apply Continuous.inv₀
    · fun_prop
    · intro t h
      have hre := congrArg Complex.re h
      simp at hre
      exact ha.ne hre
  have hvb : (∫ t in c..d, ((b : ℂ) + (t : ℂ) * Complex.I)⁻¹)
      = (∫ t in c..(-d), ((b : ℂ) + (t : ℂ) * Complex.I)⁻¹)
        + ∫ t in (-d)..d, ((b : ℂ) + (t : ℂ) * Complex.I)⁻¹ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcontb.intervalIntegrable c (-d)) (hcontb.intervalIntegrable (-d) d)).symm
  have hva : (∫ t in c..d, ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹)
      = (∫ t in c..(-d), ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹)
        + ∫ t in (-d)..d, ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hconta.intervalIntegrable c (-d)) (hconta.intervalIntegrable (-d) d)).symm
  unfold rectBoundary180 at *
  rw [hvb, hva]
  linear_combination hsym + hstrip

/-- Decomposition of a difference in real and imaginary parts. -/
theorem sub_re_im (z : ℂ) (x t : ℝ) :
    ((x : ℂ) + (t : ℂ) * Complex.I) - z
      = ((x - z.re : ℝ) : ℂ) + ((t - z.im : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

/-- **The residue of `1/(z − z₀)` on any rectangle containing `z₀` in its
interior** is `2πi`. Translation of `rectBoundary180_inv_general`. -/
theorem rectBoundary180_inv_sub {a b c d : ℝ} {z₀ : ℂ}
    (ha : a < z₀.re) (hb : z₀.re < b) (hc : c < z₀.im) (hd : z₀.im < d) :
    rectBoundary180 (fun z : ℂ => (z - z₀)⁻¹) a b c d
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
  have h := rectBoundary180_inv_general (a := a - z₀.re) (b := b - z₀.re)
    (c := c - z₀.im) (d := d - z₀.im) (by linarith) (by linarith) (by linarith) (by linarith)
  have hsub : ∀ t : ℝ,
      (∫ σ in a..b, (((σ : ℂ) + (t : ℂ) * Complex.I) - z₀)⁻¹)
        = ∫ u in a - z₀.re..b - z₀.re, (((u : ℂ) + (((t - z₀.im : ℝ)) : ℂ) * Complex.I))⁻¹ := by
    intro t
    rw [← intervalIntegral.integral_comp_sub_right (a := a) (b := b)
      (f := fun u : ℝ => (((u : ℂ) + (((t - z₀.im : ℝ)) : ℂ) * Complex.I))⁻¹) (d := z₀.re)]
    apply intervalIntegral.integral_congr
    intro x _
    simp [sub_re_im]
  have hv : ∀ t : ℝ,
      (∫ τ in c..d, (((t : ℂ) + (τ : ℂ) * Complex.I) - z₀)⁻¹)
        = ∫ v in c - z₀.im..d - z₀.im, (((t - z₀.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)⁻¹ := by
    intro t
    rw [← intervalIntegral.integral_comp_sub_right (a := c) (b := d)
      (f := fun v : ℝ => (((t - z₀.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)⁻¹) (d := z₀.im)]
    apply intervalIntegral.integral_congr
    intro x _
    simp [sub_re_im]
  rw [← h]
  simp only [rectBoundary180]
  rw [hsub c, hsub d, hv b, hv a]

/-! ## Linearity of the boundary integral -/

/-- Integrability of the four edge integrands, from continuity at the boundary. -/
theorem intervalIntegrable_edges_of_continuousAt {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : ∀ z ∈ rectBoundarySet180 a b c d, ContinuousAt f z) :
    IntervalIntegrable (fun σ : ℝ => f ((σ : ℂ) + (c : ℂ) * Complex.I)) volume a b ∧
    IntervalIntegrable (fun σ : ℝ => f ((σ : ℂ) + (d : ℂ) * Complex.I)) volume a b ∧
    IntervalIntegrable (fun t : ℝ => f ((b : ℂ) + (t : ℂ) * Complex.I)) volume c d ∧
    IntervalIntegrable (fun t : ℝ => f ((a : ℂ) + (t : ℂ) * Complex.I)) volume c d := by
  have hbc : ContinuousOn (fun σ : ℝ => f ((σ : ℂ) + (c : ℂ) * Complex.I)) (Set.uIcc a b) :=
    fun σ hσ => (hf _ (Or.inl ⟨by simpa using hσ, by simp⟩)).comp_continuousWithinAt (by fun_prop)
  have hbd : ContinuousOn (fun σ : ℝ => f ((σ : ℂ) + (d : ℂ) * Complex.I)) (Set.uIcc a b) :=
    fun σ hσ => (hf _ (Or.inl ⟨by simpa using hσ, by simp⟩)).comp_continuousWithinAt (by fun_prop)
  have hbr : ContinuousOn (fun t : ℝ => f ((b : ℂ) + (t : ℂ) * Complex.I)) (Set.uIcc c d) :=
    fun t ht => (hf _ (Or.inr ⟨by simp, by simpa using ht⟩)).comp_continuousWithinAt (by fun_prop)
  have hbl : ContinuousOn (fun t : ℝ => f ((a : ℂ) + (t : ℂ) * Complex.I)) (Set.uIcc c d) :=
    fun t ht => (hf _ (Or.inr ⟨by simp, by simpa using ht⟩)).comp_continuousWithinAt (by fun_prop)
  exact ⟨hbc.intervalIntegrable, hbd.intervalIntegrable, hbr.intervalIntegrable,
    hbl.intervalIntegrable⟩

/-- Additivity of the boundary integral. -/
theorem rectBoundary180_add {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf : ∀ z ∈ rectBoundarySet180 a b c d, ContinuousAt f z)
    (hg : ∀ z ∈ rectBoundarySet180 a b c d, ContinuousAt g z) :
    rectBoundary180 (fun z => f z + g z) a b c d
      = rectBoundary180 f a b c d + rectBoundary180 g a b c d := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := intervalIntegrable_edges_of_continuousAt hf
  obtain ⟨hg1, hg2, hg3, hg4⟩ := intervalIntegrable_edges_of_continuousAt hg
  simp only [rectBoundary180]
  rw [intervalIntegral.integral_add hf1 hg1, intervalIntegral.integral_add hf2 hg2,
    intervalIntegral.integral_add hf3 hg3, intervalIntegral.integral_add hf4 hg4]
  ring

/-- Homogeneity of the boundary integral. -/
theorem rectBoundary180_const_mul (k : ℂ) {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : ∀ z ∈ rectBoundarySet180 a b c d, ContinuousAt f z) :
    rectBoundary180 (fun z => k * f z) a b c d = k * rectBoundary180 f a b c d := by
  obtain ⟨h1, h2, h3, h4⟩ := intervalIntegrable_edges_of_continuousAt hf
  simp only [rectBoundary180]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- The boundary integral of the zero function vanishes. -/
theorem rectBoundary180_zero (a b c d : ℝ) :
    rectBoundary180 (fun _ => (0 : ℂ)) a b c d = 0 := by
  simp [rectBoundary180]

/-- Congruence of the boundary integral from equality on the boundary. -/
theorem rectBoundary180_congr {f g : ℂ → ℂ} {a b c d : ℝ}
    (h : ∀ z ∈ rectBoundarySet180 a b c d, f z = g z) :
    rectBoundary180 f a b c d = rectBoundary180 g a b c d := by
  have hbot : ∀ σ ∈ Set.uIcc a b,
      f ((σ : ℂ) + (c : ℂ) * Complex.I) = g ((σ : ℂ) + (c : ℂ) * Complex.I) :=
    fun σ hσ => h _ (Or.inl ⟨by simpa using hσ, by simp⟩)
  have htop : ∀ σ ∈ Set.uIcc a b,
      f ((σ : ℂ) + (d : ℂ) * Complex.I) = g ((σ : ℂ) + (d : ℂ) * Complex.I) :=
    fun σ hσ => h _ (Or.inl ⟨by simpa using hσ, by simp⟩)
  have hright : ∀ t ∈ Set.uIcc c d,
      f ((b : ℂ) + (t : ℂ) * Complex.I) = g ((b : ℂ) + (t : ℂ) * Complex.I) :=
    fun t ht => h _ (Or.inr ⟨by simp, by simpa using ht⟩)
  have hleft : ∀ t ∈ Set.uIcc c d,
      f ((a : ℂ) + (t : ℂ) * Complex.I) = g ((a : ℂ) + (t : ℂ) * Complex.I) :=
    fun t ht => h _ (Or.inr ⟨by simp, by simpa using ht⟩)
  simp only [rectBoundary180]
  rw [intervalIntegral.integral_congr hbot, intervalIntegral.integral_congr htop,
    intervalIntegral.integral_congr hright, intervalIntegral.integral_congr hleft]

/-- Continuity of a finite sum at a point. -/
theorem continuousAt_finset_sum {ι : Type*} {s : Finset ι} {g : ι → ℂ → ℂ} {z : ℂ}
    (hg : ∀ i ∈ s, ContinuousAt (g i) z) :
    ContinuousAt (fun y => ∑ i ∈ s, g i y) z := by
  induction s using Finset.cons_induction with
  | empty =>
    have : (fun y => ∑ i ∈ (∅ : Finset ι), g i y) = fun _ => (0 : ℂ) := by
      funext y
      simp
    rw [this]
    exact continuousAt_const
  | cons x s hx ih =>
    rw [Finset.forall_mem_cons] at hg
    have hfun : (fun y => ∑ i ∈ Finset.cons x s hx, g i y)
        = fun y => g x y + ∑ i ∈ s, g i y := by
      funext y
      rw [Finset.sum_cons]
    rw [hfun]
    exact hg.1.add (ih hg.2)

/-- The function `z ↦ ∏ w ∈ s, (z − w) ^ m w` is differentiable everywhere. -/
theorem differentiableAt_prod_sub_pow {s : Finset ℂ} {m : ℂ → ℕ} {z : ℂ} :
    DifferentiableAt ℂ (fun u : ℂ => ∏ w ∈ s, (u - w) ^ m w) z := by
  induction s using Finset.cons_induction with
  | empty =>
    have : (fun u : ℂ => ∏ w ∈ (∅ : Finset ℂ), (u - w) ^ m w) = fun _ => (1 : ℂ) := by
      funext u
      simp
    rw [this]
    exact differentiableAt_const 1
  | cons x s hx ih =>
    have hfun : (fun u : ℂ => ∏ w ∈ Finset.cons x s hx, (u - w) ^ m w)
        = fun u => (u - x) ^ m x * ∏ w ∈ s, (u - w) ^ m w := by
      funext u
      rw [Finset.prod_cons]
    rw [hfun]
    exact ((differentiableAt_id.sub_const x).pow _).mul ih

/-- The logarithmic derivative of `(· − w) ^ n` at `z ≠ w` is `n/(z − w)`. -/
theorem logDeriv_sub_pow {w z : ℂ} (_hz : z ≠ w) (n : ℕ) :
    logDeriv (fun u : ℂ => (u - w) ^ n) z = (n : ℂ) / (z - w) := by
  have h := logDeriv_fun_pow (f := fun u : ℂ => u - w) (x := z)
    (differentiableAt_id.sub_const w) n
  rw [h]
  have h1 : logDeriv (fun u : ℂ => u - w) z = 1 / (z - w) := by
    simp [logDeriv_apply]
  rw [h1, mul_one_div]

/-- The logarithmic derivative of `∏ w ∈ s, (· − w) ^ m w` is
`∑ w ∈ s, m w/(z − w)` away from `s`. -/
theorem logDeriv_prod_sub_pow {s : Finset ℂ} {m : ℂ → ℕ} {z : ℂ}
    (hz : ∀ w ∈ s, z ≠ w) :
    logDeriv (fun u : ℂ => ∏ w ∈ s, (u - w) ^ m w) z
      = ∑ w ∈ s, (m w : ℂ) / (z - w) := by
  have hfun : (fun u : ℂ => ∏ w ∈ s, (u - w) ^ m w)
      = ∏ w ∈ s, (fun u : ℂ => (u - w) ^ m w) := by
    funext u
    simp [Finset.prod_apply]
  rw [hfun, logDeriv_prod]
  · exact Finset.sum_congr rfl fun w hw => logDeriv_sub_pow (hz w hw) (m w)
  · exact fun w hw => pow_ne_zero _ (sub_ne_zero.mpr (hz w hw))
  · exact fun w hw => (differentiableAt_id.sub_const w).pow (m w)

/-- Additivity of the boundary integral over a finite sum. -/
theorem rectBoundary180_sum {ι : Type*} {s : Finset ι} {g : ι → ℂ → ℂ} {a b c d : ℝ}
    (hg : ∀ i ∈ s, ∀ z ∈ rectBoundarySet180 a b c d, ContinuousAt (g i) z) :
    rectBoundary180 (fun z => ∑ i ∈ s, g i z) a b c d
      = ∑ i ∈ s, rectBoundary180 (g i) a b c d := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact rectBoundary180_zero a b c d
  | cons x s hx ih =>
    rw [Finset.forall_mem_cons] at hg
    have hfun : (fun z => ∑ i ∈ Finset.cons x s hx, g i z)
        = fun z => g x z + ∑ i ∈ s, g i z := by
      funext z
      rw [Finset.sum_cons]
    rw [hfun, Finset.sum_cons,
      rectBoundary180_add hg.1 (fun z hz => continuousAt_finset_sum (fun i hi => hg.2 i hi z hz)),
      ih hg.2]

/-- The boundary of the rectangle is contained in the closed rectangle. -/
theorem rectBoundarySet180_subset180 {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    rectBoundarySet180 a b c d ⊆ rect180 a b c d := by
  intro z hz
  rw [rectBoundarySet180, Set.mem_union] at hz
  rw [rect180, Complex.mem_reProdIm, Set.mem_Icc, Set.mem_Icc]
  have hab' : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hcd' : Set.uIcc c d = Set.Icc c d := Set.uIcc_of_le hcd
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hab', Set.mem_Icc] at h1
    rw [Set.mem_insert_iff] at h2
    rcases h2 with rfl | rfl
    · exact ⟨⟨h1.1, h1.2⟩, ⟨le_refl _, hcd⟩⟩
    · exact ⟨⟨h1.1, h1.2⟩, ⟨hcd, le_refl _⟩⟩
  · rw [hcd', Set.mem_Icc] at h2
    rw [Set.mem_insert_iff] at h1
    rcases h1 with rfl | rfl
    · exact ⟨⟨le_refl _, hab⟩, ⟨h2.1, h2.2⟩⟩
    · exact ⟨⟨hab, le_refl _⟩, ⟨h2.1, h2.2⟩⟩

/-! ## The argument principle on a rectangle -/

/-- **The argument principle on a rectangle, factored form.** Let `U` be an open
neighbourhood of the closed rectangle `[a,b] × [c,d]` (`a < b`, `c < d`), let
`s : Finset ℂ` be finitely many points inside the rectangle with multiplicities
`m : ℂ → ℕ`, let `h` be differentiable and zero-free on `U`, and let
`f = (∏ w ∈ s, (· − w) ^ m w) · h` on `U`. Then

  `∮_{∂R} f'/f = 2πi · ∑ w ∈ s, m w`.

This says that the boundary integral of the logarithmic derivative counts the
zeros of `f` in the rectangle with multiplicity. It is the rectangle analogue of
the argument principle, reduced to Cauchy–Goursat on the rectangle plus the
residue `∮ 1/(z − z₀) = 2πi` of `rectBoundary180_inv_sub`. -/
theorem rectBoundary180_logDeriv_factor {f h : ℂ → ℂ} {s : Finset ℂ} {m : ℂ → ℕ}
    {U : Set ℂ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d)
    (hs : ∀ w ∈ s, a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d)
    (hU : IsOpen U) (hrect : rect180 a b c d ⊆ U)
    (hh_diff : DifferentiableOn ℂ h U) (hh_ne : ∀ z ∈ U, h z ≠ 0)
    (hfac : ∀ z ∈ U, f z = (∏ w ∈ s, (z - w) ^ m w) * h z) :
    rectBoundary180 (logDeriv f) a b c d
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (∑ w ∈ s, (m w : ℂ)) := by
  have hR : Set.uIcc a b ×ℂ Set.uIcc c d ⊆ U := by
    rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le]
    exact hrect
  -- Boundary points lie in `U` and are not in `s`.
  have hbU : ∀ z ∈ rectBoundarySet180 a b c d, z ∈ U :=
    fun z hz => hrect (rectBoundarySet180_subset180 hab.le hcd.le hz)
  have hbs : ∀ z ∈ rectBoundarySet180 a b c d, ∀ w ∈ s, z ≠ w := by
    intro z hz w hw hzw
    obtain ⟨h5, h6, h7, h8⟩ := hs w hw
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Set.mem_insert_iff] at h2
      rcases h2 with h2 | h2
      · have : w.im = c := by rw [← hzw, h2]
        linarith
      · have : w.im = d := by rw [← hzw, h2]
        linarith
    · rw [Set.mem_insert_iff] at h1
      rcases h1 with h1 | h1
      · have : w.re = a := by rw [← hzw, h1]
        linarith
      · have : w.re = b := by rw [← hzw, h1]
        linarith
  -- The pointwise logarithmic-derivative identity on the boundary.
  have hlog : ∀ z ∈ rectBoundarySet180 a b c d,
      logDeriv f z = (∑ w ∈ s, (m w : ℂ) / (z - w)) + logDeriv h z := by
    intro z hz
    have hzU := hbU z hz
    have hPz : (∏ w ∈ s, (z - w) ^ m w) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun w hw => pow_ne_zero _ (sub_ne_zero.mpr (hbs z hz w hw))
    have hhz : h z ≠ 0 := hh_ne z hzU
    have hhd : DifferentiableAt ℂ h z := hh_diff.differentiableAt (hU.mem_nhds hzU)
    have hPd : DifferentiableAt ℂ (fun u : ℂ => ∏ w ∈ s, (u - w) ^ m w) z :=
      differentiableAt_prod_sub_pow
    have heq : f =ᶠ[𝓝 z] (fun y => (∏ w ∈ s, (y - w) ^ m w) * h y) := by
      filter_upwards [hU.mem_nhds hzU] with y hy
      exact hfac y hy
    have h1 : logDeriv f z
        = logDeriv ((fun y : ℂ => ∏ w ∈ s, (y - w) ^ m w) * h) z :=
      (logDeriv_congr_nhds heq).self_of_nhds
    rw [h1, logDeriv_mul z hPz hhz hPd hhd,
      logDeriv_prod_sub_pow (fun w hw => hbs z hz w hw)]
  -- The logarithmic derivative of `h` is differentiable on `U`.
  have hlogh_diff : DifferentiableOn ℂ (logDeriv h) U := by
    intro z hz
    have hzan : AnalyticAt ℂ h z := hh_diff.analyticAt (hU.mem_nhds hz)
    exact (hzan.deriv.differentiableAt.div hzan.differentiableAt
      (hh_ne z hz)).differentiableWithinAt
  -- Continuity of the two summands on the boundary.
  have hcont_sum : ∀ z ∈ rectBoundarySet180 a b c d,
      ContinuousAt (fun y => ∑ w ∈ s, (m w : ℂ) / (y - w)) z := by
    intro z hz
    apply continuousAt_finset_sum
    intro w hw
    exact continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr (hbs z hz w hw))
  have hginv : ∀ w ∈ s, ∀ z ∈ rectBoundarySet180 a b c d,
      ContinuousAt (fun y : ℂ => (y - w)⁻¹) z := by
    intro w hw z hz
    exact (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr (hbs z hz w hw))
  have hcont_h : ∀ z ∈ rectBoundarySet180 a b c d,
      ContinuousAt (fun y => logDeriv h y) z := by
    intro z hz
    exact (hlogh_diff.differentiableAt (hU.mem_nhds (hbU z hz))).continuousAt
  -- Cauchy–Goursat for `h'/h`.
  have hcauchy : rectBoundary180 (fun z => logDeriv h z) a b c d = 0 := by
    refine rectBoundary180_eq_zero_of_continuousOn_of_differentiableOn
      (hlogh_diff.continuousOn.mono hR) ?_
    rw [min_eq_left hab.le, max_eq_right hab.le, min_eq_left hcd.le, max_eq_right hcd.le]
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    have hzR : z ∈ Set.uIcc a b ×ℂ Set.uIcc c d := by
      rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le, Complex.mem_reProdIm]
      exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
    exact (hlogh_diff.differentiableAt (hU.mem_nhds (hR hzR))).differentiableWithinAt
  -- The sum of the residues.
  have hres : rectBoundary180 (fun z => ∑ w ∈ s, (m w : ℂ) / (z - w)) a b c d
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (∑ w ∈ s, (m w : ℂ)) := by
    have hgf : (fun z => ∑ w ∈ s, (m w : ℂ) / (z - w))
        = fun z => ∑ w ∈ s, (m w : ℂ) * (z - w)⁻¹ := by
      funext z
      exact Finset.sum_congr rfl fun w _ => div_eq_mul_inv _ _
    rw [hgf, rectBoundary180_sum (g := fun w y => (m w : ℂ) * (y - w)⁻¹) ?_,
      Finset.mul_sum]
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [rectBoundary180_const_mul (m w : ℂ) (hginv w hw),
        rectBoundary180_inv_sub (hs w hw).1 (hs w hw).2.1 (hs w hw).2.2.1 (hs w hw).2.2.2]
      ring
    · intro w hw z hz
      exact continuousAt_const.mul (hginv w hw z hz)
  calc rectBoundary180 (logDeriv f) a b c d
      = rectBoundary180 (fun z => (∑ w ∈ s, (m w : ℂ) / (z - w)) + logDeriv h z)
          a b c d := rectBoundary180_congr hlog
    _ = rectBoundary180 (fun z => ∑ w ∈ s, (m w : ℂ) / (z - w)) a b c d
          + rectBoundary180 (logDeriv h) a b c d := rectBoundary180_add hcont_sum hcont_h
    _ = ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (∑ w ∈ s, (m w : ℂ)) := by
        rw [hres, hcauchy, add_zero]

/-- **The zero-free case:** if `f` is differentiable and nonvanishing on an open
neighbourhood of the closed rectangle, then `∮ f'/f = 0` (Cauchy–Goursat for the
logarithmic derivative). -/
theorem rectBoundary180_logDeriv_eq_zero {f : ℂ → ℂ} {U : Set ℂ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hU : IsOpen U) (hrect : rect180 a b c d ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hne : ∀ z ∈ U, f z ≠ 0) :
    rectBoundary180 (logDeriv f) a b c d = 0 := by
  have h := rectBoundary180_logDeriv_factor (f := f) (h := f) (s := ∅)
    (m := fun _ => 0) hab hcd (by simp) hU hrect hf hne (by
      intro z hz
      simp)
  simpa using h

/-- Norm bound for the boundary combination `A − B + iC − iD`. -/
theorem norm_rect_combination_le (A B C D : ℂ) :
    ‖A - B + Complex.I * C - Complex.I * D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
  calc ‖A - B + Complex.I * C - Complex.I * D‖
      ≤ ‖A - B + Complex.I * C‖ + ‖Complex.I * D‖ := norm_sub_le _ _
    _ ≤ (‖A - B‖ + ‖Complex.I * C‖) + ‖Complex.I * D‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ ((‖A‖ + ‖B‖) + ‖C‖) + ‖D‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
        gcongr
        exact norm_sub_le _ _
    _ = ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by ring

/-- **Norm bound for the boundary integral.** If `g` is continuous at every boundary
point and `‖g‖ ≤ M` on the boundary, then
`‖∮_{∂R} g‖ ≤ (2(b−a) + 2(d−c))·M` (the perimeter times `M`). -/
theorem norm_rectBoundary180_le {g : ℂ → ℂ} {a b c d M : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hcont : ∀ z ∈ rectBoundarySet180 a b c d, ContinuousAt g z)
    (hM : ∀ z ∈ rectBoundarySet180 a b c d, ‖g z‖ ≤ M) :
    ‖rectBoundary180 g a b c d‖ ≤ (2 * (b - a) + 2 * (d - c)) * M := by
  obtain ⟨h1, h2, h3, h4⟩ := intervalIntegrable_edges_of_continuousAt hcont
  have h1n : IntervalIntegrable (fun σ : ℝ => ‖g ((σ : ℂ) + (c : ℂ) * Complex.I)‖)
      volume a b := h1.norm
  have h2n : IntervalIntegrable (fun σ : ℝ => ‖g ((σ : ℂ) + (d : ℂ) * Complex.I)‖)
      volume a b := h2.norm
  have h3n : IntervalIntegrable (fun t : ℝ => ‖g ((b : ℂ) + (t : ℂ) * Complex.I)‖)
      volume c d := h3.norm
  have h4n : IntervalIntegrable (fun t : ℝ => ‖g ((a : ℂ) + (t : ℂ) * Complex.I)‖)
      volume c d := h4.norm
  have hc1 : IntervalIntegrable (fun _ : ℝ => M) volume a b := intervalIntegrable_const
  have hc2 : IntervalIntegrable (fun _ : ℝ => M) volume c d := intervalIntegrable_const
  have hmono1 : (∫ σ in a..b, ‖g ((σ : ℂ) + (c : ℂ) * Complex.I)‖) ≤ ∫ _σ in a..b, M :=
    intervalIntegral.integral_mono_on hab h1n hc1
      (fun σ hσ => hM _ (Or.inl ⟨by simpa [Set.uIcc_of_le hab] using hσ, by simp⟩))
  have hmono2 : (∫ σ in a..b, ‖g ((σ : ℂ) + (d : ℂ) * Complex.I)‖) ≤ ∫ _σ in a..b, M :=
    intervalIntegral.integral_mono_on hab h2n hc1
      (fun σ hσ => hM _ (Or.inl ⟨by simpa [Set.uIcc_of_le hab] using hσ, by simp⟩))
  have hmono3 : (∫ t in c..d, ‖g ((b : ℂ) + (t : ℂ) * Complex.I)‖) ≤ ∫ _t in c..d, M :=
    intervalIntegral.integral_mono_on hcd h3n hc2
      (fun t ht => hM _ (Or.inr ⟨by simp, by simpa [Set.uIcc_of_le hcd] using ht⟩))
  have hmono4 : (∫ t in c..d, ‖g ((a : ℂ) + (t : ℂ) * Complex.I)‖) ≤ ∫ _t in c..d, M :=
    intervalIntegral.integral_mono_on hcd h4n hc2
      (fun t ht => hM _ (Or.inr ⟨by simp, by simpa [Set.uIcc_of_le hcd] using ht⟩))
  have hb1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab
    (f := fun σ : ℝ => g ((σ : ℂ) + (c : ℂ) * Complex.I))
  have hb2 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab
    (f := fun σ : ℝ => g ((σ : ℂ) + (d : ℂ) * Complex.I))
  have hb3 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hcd
    (f := fun t : ℝ => g ((b : ℂ) + (t : ℂ) * Complex.I))
  have hb4 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hcd
    (f := fun t : ℝ => g ((a : ℂ) + (t : ℂ) * Complex.I))
  have htri : ‖rectBoundary180 g a b c d‖
      ≤ ‖∫ σ in a..b, g ((σ : ℂ) + (c : ℂ) * Complex.I)‖
        + ‖∫ σ in a..b, g ((σ : ℂ) + (d : ℂ) * Complex.I)‖
        + ‖∫ t in c..d, g ((b : ℂ) + (t : ℂ) * Complex.I)‖
        + ‖∫ t in c..d, g ((a : ℂ) + (t : ℂ) * Complex.I)‖ := by
    simp only [rectBoundary180]
    exact norm_rect_combination_le _ _ _ _
  have hfinal : ‖rectBoundary180 g a b c d‖
      ≤ (∫ σ in a..b, ‖g ((σ : ℂ) + (c : ℂ) * Complex.I)‖)
        + (∫ σ in a..b, ‖g ((σ : ℂ) + (d : ℂ) * Complex.I)‖)
        + (∫ t in c..d, ‖g ((b : ℂ) + (t : ℂ) * Complex.I)‖)
        + (∫ t in c..d, ‖g ((a : ℂ) + (t : ℂ) * Complex.I)‖) := by
    linarith [htri, hb1, hb2, hb3, hb4]
  have hbound : (∫ σ in a..b, ‖g ((σ : ℂ) + (c : ℂ) * Complex.I)‖)
        + (∫ σ in a..b, ‖g ((σ : ℂ) + (d : ℂ) * Complex.I)‖)
        + (∫ t in c..d, ‖g ((b : ℂ) + (t : ℂ) * Complex.I)‖)
        + (∫ t in c..d, ‖g ((a : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ (∫ _σ in a..b, M) + (∫ _σ in a..b, M) + (∫ _t in c..d, M) + (∫ _t in c..d, M) := by
    linarith [hmono1, hmono2, hmono3, hmono4]
  have hconst : (∫ _σ in a..b, M) + (∫ _σ in a..b, M) + (∫ _t in c..d, M) + (∫ _t in c..d, M)
      = (2 * (b - a) + 2 * (d - c)) * M := by
    have hM1 : (∫ _σ in a..b, M) = (b - a) * M := by
      rw [intervalIntegral.integral_const]
      simp
    have hM2 : (∫ _t in c..d, M) = (d - c) * M := by
      rw [intervalIntegral.integral_const]
      simp
    rw [hM1, hM2]
    ring
  exact hfinal.trans (hbound.trans (le_of_eq hconst))

/-- **Zero counting on a rectangle.** In the factored setting of
`rectBoundary180_logDeriv_factor`, if moreover `‖f‖ ≥ c₀ > 0` and `‖f'‖ ≤ M` on the
boundary, then the number of zeros inside the rectangle (with multiplicity) is at most
`perimeter · M / (2π · c₀)`. -/
theorem count_le_of_bound {f h : ℂ → ℂ} {s : Finset ℂ} {m : ℂ → ℕ} {U : Set ℂ}
    {a b c d c0 M : ℝ}
    (hab : a < b) (hcd : c < d)
    (hs : ∀ w ∈ s, a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d)
    (hU : IsOpen U) (hrect : rect180 a b c d ⊆ U)
    (hh_diff : DifferentiableOn ℂ h U) (hh_ne : ∀ z ∈ U, h z ≠ 0)
    (hfac : ∀ z ∈ U, f z = (∏ w ∈ s, (z - w) ^ m w) * h z)
    (hc0 : 0 < c0) (hM0 : 0 ≤ M)
    (hcont : ∀ z ∈ rectBoundarySet180 a b c d, ContinuousAt (logDeriv f) z)
    (hfl : ∀ z ∈ rectBoundarySet180 a b c d, c0 ≤ ‖f z‖)
    (hfu : ∀ z ∈ rectBoundarySet180 a b c d, ‖deriv f z‖ ≤ M) :
    (∑ w ∈ s, (m w : ℝ))
      ≤ (2 * (b - a) + 2 * (d - c)) * M / (2 * Real.pi * c0) := by
  have hN := rectBoundary180_logDeriv_factor hab hcd hs hU hrect hh_diff hh_ne hfac
  have hnormS : ‖(∑ w ∈ s, (m w : ℂ))‖ = ∑ w ∈ s, (m w : ℝ) := by
    set S := ∑ w ∈ s, (m w : ℂ) with hSdef
    set N := ∑ w ∈ s, (m w : ℝ) with hNdef
    have hS_re : S.re = N := by simp [hSdef, hNdef]
    have hS_im : S.im = 0 := by simp [hSdef]
    have hsq : ‖S‖ ^ 2 = N ^ 2 := by
      have h := RCLike.norm_sq_eq_def (K := ℂ) (z := S)
      simp only [RCLike.re_to_complex, RCLike.im_to_complex, hS_re, hS_im] at h
      rw [h]
      ring
    have h1 : ‖S‖ = Real.sqrt (‖S‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    rw [h1, hsq, Real.sqrt_sq (by positivity)]
  have hnorm2 : ‖(((2 * Real.pi : ℝ)) : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hleft : ‖rectBoundary180 (logDeriv f) a b c d‖
      = 2 * Real.pi * (∑ w ∈ s, (m w : ℝ)) := by
    rw [hN, norm_mul, hnorm2, hnormS]
  have hnorm := norm_rectBoundary180_le hab.le hcd.le hcont
    (fun z hz => by
      rw [logDeriv_apply, norm_div]
      exact div_le_div₀ hM0 (hfu z hz) hc0 (hfl z hz))
  have h2 : 2 * Real.pi * (∑ w ∈ s, (m w : ℝ))
      ≤ (2 * (b - a) + 2 * (d - c)) * (M / c0) := by
    rw [← hleft]
    exact hnorm
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfin : (∑ w ∈ s, (m w : ℝ))
      ≤ (2 * (b - a) + 2 * (d - c)) * (M / c0) / (2 * Real.pi) :=
    (le_div_iff₀ hpi).mpr (by linarith [h2])
  refine hfin.trans (le_of_eq ?_)
  field_simp

end

end ProofGen.Erdos479

