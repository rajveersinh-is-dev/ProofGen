module

public import ProofGen.Erdos479.Phase190EntireLog
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Wall 1 (Phase 191): order at most one forces the logarithm to be affine

Phase 190 produced an entire logarithm `g` with `exp ∘ g = Ξ`. This file proves the next
Hadamard input: if `exp ∘ g` has order at most one with a linear type bound,
`‖exp (g z)‖ ≤ exp (A + B * ‖z‖)`, then `g` is affine, `g z = a * z + b`.

## Main results

* `exists_affine_of_re_le_one` : an entire `g` with `Re g z ≤ A + B * ‖z‖` is affine.
* `exists_polynomial_of_exp_order_le_one` : an entire `g` with
  `‖exp (g z)‖ ≤ exp (A + B * ‖z‖)` is affine.

## Strategy

`‖exp w‖ = exp w.re`, so the exponential bound gives `Re g z ≤ A + |B| * ‖z‖`. Fix `z`.
Borel–Carathéodory on the ball of radius `R = 2‖z‖` around `0` (where
`Re g ≤ |A| + |B| R + 1`) bounds `‖g z‖` by `2M + 3‖g 0‖ = O(‖z‖)`. Hence
`g =O[cobounded] (·^1)`, so Liouville's theorem in polynomial form makes `g` a polynomial
of degree at most one, i.e. affine.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Complex Filter Asymptotics Bornology

noncomputable section

/-- **Linear one-sided growth forces affinity.** An entire `g : ℂ → ℂ` whose real part
grows at most linearly, `Re g z ≤ A + B * ‖z‖`, is affine: `g z = a * z + b`. -/
theorem exists_affine_of_re_le_one {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : ∃ A B : ℝ, ∀ z, (g z).re ≤ A + B * ‖z‖) :
    ∃ a b : ℂ, ∀ z, g z = a * z + b := by
  obtain ⟨A, B, hAB⟩ := h
  -- Replace `B` by `|B|`: only an upper bound is needed.
  have hRe : ∀ z, (g z).re ≤ A + |B| * ‖z‖ := by
    intro z
    have hB : B * ‖z‖ ≤ |B| * ‖z‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg z)
    linarith [hAB z]
  -- Borel–Carathéodory turns the one-sided bound into `‖g z‖ = O(‖z‖)`.
  have hgrowth : g =O[cobounded ℂ] (· ^ 1) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * |A| + 2 + 3 * ‖g 0‖ + 4 * |B| + 1, ?_⟩
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz1
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz1
    set R : ℝ := 2 * ‖z‖ with hR
    have hRpos : 0 < R := by positivity
    have hMpos : 0 < |A| + |B| * R + 1 := by positivity
    have hmem : z ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, hR]
      linarith
    have hmap : Set.MapsTo g (Metric.ball (0 : ℂ) R)
        {w : ℂ | w.re ≤ |A| + |B| * R + 1} := by
      intro w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hA : A ≤ |A| := le_abs_self A
      have hwR : |B| * ‖w‖ ≤ |B| * R := by gcongr
      simp only [Set.mem_ofPred_eq]
      linarith [hRe w]
    have hBC := Complex.borelCaratheodory (f := g) (M := |A| + |B| * R + 1) (R := R)
      hMpos hg.differentiableOn hmap hRpos hmem
    -- Evaluate the right-hand side at `R = 2‖z‖`.
    have hden : R - ‖z‖ = ‖z‖ := by rw [hR]; ring
    rw [hden, hR] at hBC
    have h1 : 2 * (|A| + |B| * (2 * ‖z‖) + 1) * ‖z‖ / ‖z‖
        = 2 * (|A| + |B| * (2 * ‖z‖) + 1) := by
      field_simp
    have h2 : ‖g 0‖ * (2 * ‖z‖ + ‖z‖) / ‖z‖ = 3 * ‖g 0‖ := by
      field_simp
      ring
    rw [h1, h2] at hBC
    have hC : 2 * (|A| + |B| * (2 * ‖z‖) + 1) + 3 * ‖g 0‖
        ≤ (2 * |A| + 2 + 3 * ‖g 0‖ + 4 * |B| + 1) * ‖z‖ := by
      nlinarith [abs_nonneg A, abs_nonneg B, norm_nonneg (g 0)]
    calc ‖g z‖ ≤ 2 * (|A| + |B| * (2 * ‖z‖) + 1) + 3 * ‖g 0‖ := hBC
      _ ≤ (2 * |A| + 2 + 3 * ‖g 0‖ + 4 * |B| + 1) * ‖z‖ := hC
      _ = (2 * |A| + 2 + 3 * ‖g 0‖ + 4 * |B| + 1) * ‖z ^ 1‖ := by simp
  -- Liouville in polynomial form: `g` is a polynomial of degree at most one.
  obtain ⟨p, hpdeg, hp⟩ := hg.exists_eq_polynomial_eval_of_isBigO_pow (n := 1) hgrowth
  obtain ⟨a, b, hab⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hpdeg
  refine ⟨a, b, fun z => ?_⟩
  have hz := congrFun hp z
  rw [hab] at hz
  simpa using hz

/-- **Order at most one forces the logarithm to be affine.** If `g` is entire and
`‖exp (g z)‖ ≤ exp (A + B * ‖z‖)` for some `A B`, then `g z = a * z + b`. -/
theorem exists_polynomial_of_exp_order_le_one {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hord : ∃ A B : ℝ, ∀ z, ‖Complex.exp (g z)‖ ≤ Real.exp (A + B * ‖z‖)) :
    ∃ a b : ℂ, ∀ z, g z = a * z + b := by
  apply exists_affine_of_re_le_one hg
  obtain ⟨A, B, hAB⟩ := hord
  refine ⟨A, |B|, fun z => ?_⟩
  have hz : Real.exp (g z).re ≤ Real.exp (A + B * ‖z‖) := by
    simpa only [Complex.norm_exp] using hAB z
  have hz' : (g z).re ≤ A + B * ‖z‖ := (Real.exp_le_exp).mp hz
  have hB : B * ‖z‖ ≤ |B| * ‖z‖ :=
    mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg z)
  linarith

end

end ProofGen.Erdos479
