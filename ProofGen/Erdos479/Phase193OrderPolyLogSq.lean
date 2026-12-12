module

public import ProofGen.Erdos479.Phase192OrderPolyLog
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Wall 1 (Phase 193): `R * log² R` growth of `Re g` forces the logarithm to be affine

Phase 192 proved that a one-sided bound `Re g (R * exp (θ * I)) ≤ A + B * R * log (R + 2)` on
circles forces an entire `g` to be affine. This file strengthens the growth to a squared
logarithm,

`Re g (R * exp (θ * I)) ≤ A + B * R * (log (R + 2)) ^ 2` for all `R ≥ R0` and all `θ`,

and proves the same conclusion `g z = a * z + b`. Since `log²` still grows slower than any
positive power of `R`, the Cauchy estimate on the second derivative still tends to `0`.

## Strategy

1. Every point of the circle of radius `R` is `R * exp (arg w * I)`, so the hypothesis gives
   `Re g w ≤ |A| + |B| * R * log (R + 2) ^ 2 + 1` on the circle.
2. The maximum modulus principle applied to `exp ∘ g` (whose modulus is `exp (Re g)`) extends this
   to the whole disc `‖w‖ < R`.
3. Borel–Carathéodory on the disc of radius `R = 2 (‖z‖ + s)` bounds `‖g‖` by
   `O(R log² R)` on the disc of radius `R / 2`.
4. Cauchy's estimate for the second derivative at `z` with radius `s` gives
   `‖g'' z‖ ≤ 2 * O(s log² s) / s ^ 2 → 0` as `s → ∞`, hence `g'' = 0`.
   The limit uses `Real.isLittleO_pow_log_id_atTop`: `log² = o(id)`, so `log² s / s → 0`.
5. `g'' = 0` means `deriv g` is constant, so `g z = c * z + g 0` is affine.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Complex Filter Asymptotics Bornology

open scoped Topology

noncomputable section

/-- `(c + s) * log (2 * (c + s) + 2) ^ 2 / s ^ 2` tends to `0` at infinity: a squared logarithm
grows slower than any positive power. -/
private lemma tendsto_add_mul_log_sq_div_sq (c : ℝ) :
    Tendsto (fun s : ℝ => (c + s) * Real.log (2 * (c + s) + 2) ^ 2 / s ^ 2) atTop (𝓝 0) := by
  have hu : Tendsto (fun s : ℝ => 2 * (c + s) + 2) atTop atTop := by
    have h1 : Tendsto (fun s : ℝ => 2 * s) atTop atTop := tendsto_id.const_mul_atTop two_pos
    have h2 : Tendsto (fun s : ℝ => 2 * s + (2 * c + 2)) atTop atTop :=
      tendsto_atTop_add_const_right atTop (2 * c + 2) h1
    exact h2.congr fun s => by ring
  have hlog : Tendsto (fun s : ℝ => Real.log (2 * (c + s) + 2) ^ 2 / (2 * (c + s) + 2))
      atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp hu
  have hcs : Tendsto (fun s : ℝ => (c + s) / s) atTop (𝓝 1) := by
    have h2 : Tendsto (fun s : ℝ => c / s + 1) atTop (𝓝 1) := by
      simpa using (tendsto_id.const_div_atTop c).add tendsto_const_nhds
    refine Tendsto.congr' ?_ h2
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    field_simp
  have hus : Tendsto (fun s : ℝ => (2 * (c + s) + 2) / s) atTop (𝓝 2) := by
    have h2 : Tendsto (fun s : ℝ => (2 * c + 2) / s + 2) atTop (𝓝 2) := by
      simpa using (tendsto_id.const_div_atTop (2 * c + 2)).add tendsto_const_nhds
    refine Tendsto.congr' ?_ h2
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    field_simp
    ring
  have hprod : Tendsto (fun s : ℝ => (c + s) / s *
      (Real.log (2 * (c + s) + 2) ^ 2 / (2 * (c + s) + 2)) * ((2 * (c + s) + 2) / s))
      atTop (𝓝 (1 * 0 * 2)) :=
    (hcs.mul hlog).mul hus
  refine Tendsto.congr' ?_ (by simpa using hprod)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (-c)] with s hs hsc
  have hu' : 2 * (c + s) + 2 ≠ 0 := by
    have : 0 < 2 * (c + s) + 2 := by linarith
    exact ne_of_gt this
  have h1 : Real.log (2 * (c + s) + 2) ^ 2 / (2 * (c + s) + 2) * ((2 * (c + s) + 2) / s) =
      Real.log (2 * (c + s) + 2) ^ 2 / s := by
    rw [div_mul_div_comm]
    rw [show (2 * (c + s) + 2) * s = s * (2 * (c + s) + 2) by ring]
    exact mul_div_mul_right _ _ hu'
  calc
    (c + s) / s * (Real.log (2 * (c + s) + 2) ^ 2 / (2 * (c + s) + 2)) * ((2 * (c + s) + 2) / s)
      = (c + s) / s * (Real.log (2 * (c + s) + 2) ^ 2 / (2 * (c + s) + 2) *
          ((2 * (c + s) + 2) / s)) := by ring
    _ = (c + s) / s * (Real.log (2 * (c + s) + 2) ^ 2 / s) := by rw [h1]
    _ = (c + s) * Real.log (2 * (c + s) + 2) ^ 2 / (s * s) := by rw [div_mul_div_comm]
    _ = (c + s) * Real.log (2 * (c + s) + 2) ^ 2 / s ^ 2 := by ring

/-- `1 / s ^ 2` tends to `0` at infinity. -/
private lemma tendsto_one_div_sq : Tendsto (fun s : ℝ => 1 / s ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => (1 / s) * (1 / s)) atTop (𝓝 (0 * 0)) :=
    (tendsto_id.const_div_atTop (1 : ℝ)).mul (tendsto_id.const_div_atTop (1 : ℝ))
  refine Tendsto.congr' ?_ (by simpa using h)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  field_simp

/-- **Subquadratic one-sided growth forces affinity.** An entire `g : ℂ → ℂ` whose real part on
circles of radius `R` grows at most like `R * log² R` is affine: `g z = a * z + b`. -/
theorem exists_affine_of_re_le_mul_log_sq193 {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : ∃ A B R0, ∀ R : ℝ, R0 ≤ R → ∀ θ : ℝ,
      (g (R * Complex.exp (θ * Complex.I))).re ≤ A + B * R * (Real.log (R + 2)) ^ 2) :
    ∃ a b : ℂ, ∀ z, g z = a * z + b := by
  obtain ⟨A, B, R0, hbound⟩ := h
  -- Step 1: a circle bound with `|B| ≥ 0`.
  have hcircle : ∀ R : ℝ, max R0 0 ≤ R → ∀ w : ℂ, ‖w‖ = R →
      (g w).re ≤ |A| + |B| * R * Real.log (R + 2) ^ 2 + 1 := by
    intro R hR w hw
    have hR0 : R0 ≤ R := le_trans (le_max_left _ _) hR
    have hRnn : 0 ≤ R := le_trans (le_max_right _ _) hR
    have harg : R * Complex.exp (Complex.arg w * Complex.I) = w := by
      rw [← hw, Complex.norm_mul_exp_arg_mul_I]
    have hθ := hbound R hR0 (Complex.arg w)
    rw [harg] at hθ
    have hB : B * R * Real.log (R + 2) ^ 2 ≤ |B| * R * Real.log (R + 2) ^ 2 := by
      calc B * R * Real.log (R + 2) ^ 2 = B * (R * Real.log (R + 2) ^ 2) := by ring
        _ ≤ |B| * (R * Real.log (R + 2) ^ 2) :=
            mul_le_mul_of_nonneg_right (le_abs_self B) (mul_nonneg hRnn (sq_nonneg _))
        _ = |B| * R * Real.log (R + 2) ^ 2 := by ring
    linarith [le_abs_self A]
  -- Step 2: the same bound on the whole disc, by the maximum modulus principle.
  have hdisc : ∀ R : ℝ, max R0 0 ≤ R → 0 < R → ∀ w : ℂ, ‖w‖ < R →
      (g w).re ≤ |A| + |B| * R * Real.log (R + 2) ^ 2 + 1 := by
    intro R hR hRpos w hw
    have hf : DiffContOnCl ℂ (fun z => Complex.exp (g z)) (Metric.ball (0 : ℂ) R) :=
      (Complex.differentiable_exp.comp hg).diffContOnCl
    have hC : ∀ z ∈ frontier (Metric.ball (0 : ℂ) R),
        ‖Complex.exp (g z)‖ ≤ Real.exp (|A| + |B| * R * Real.log (R + 2) ^ 2 + 1) := by
      intro z hz
      rw [frontier_ball 0 hRpos.ne'] at hz
      have hzR : ‖z‖ = R := by
        simpa [Metric.mem_sphere] using hz
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr (hcircle R hR z hzR)
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le
      (f := fun z => Complex.exp (g z)) Metric.isBounded_ball hf hC
      (z := w) (subset_closure (by
        rw [Metric.mem_ball, dist_zero_right]
        exact hw))
    rw [Complex.norm_exp] at hle
    exact Real.exp_le_exp.mp hle
  -- Step 3: Borel–Carathéodory bounds `‖g‖` by `O(R log² R)` on the disc of radius `R / 2`.
  have hBCbound : ∀ (w : ℂ) (R : ℝ), max R0 0 ≤ R → 0 < R → ‖w‖ ≤ R / 2 →
      ‖g w‖ ≤ 2 * (|A| + |B| * R * Real.log (R + 2) ^ 2 + 1) + 3 * ‖g 0‖ := by
    intro w R hR hRpos hw
    have hwR : ‖w‖ < R := by linarith
    have hMpos : 0 < |A| + |B| * R * Real.log (R + 2) ^ 2 + 1 := by
      have h1 : 0 ≤ |B| * R * Real.log (R + 2) ^ 2 :=
        mul_nonneg (mul_nonneg (abs_nonneg B) hRpos.le) (sq_nonneg _)
      have h2 : 0 ≤ |A| := abs_nonneg A
      linarith
    have hmap : Set.MapsTo g (Metric.ball (0 : ℂ) R)
        {u : ℂ | u.re ≤ |A| + |B| * R * Real.log (R + 2) ^ 2 + 1} := by
      intro u hu
      rw [Metric.mem_ball, dist_zero_right] at hu
      exact hdisc R hR hRpos u hu
    have hBC := Complex.borelCaratheodory (f := g)
      (M := |A| + |B| * R * Real.log (R + 2) ^ 2 + 1) (R := R) hMpos
      hg.differentiableOn hmap hRpos (by rw [Metric.mem_ball, dist_zero_right]; exact hwR)
    have hden : 0 < R - ‖w‖ := by linarith
    have ht1 : 2 * (|A| + |B| * R * Real.log (R + 2) ^ 2 + 1) * ‖w‖ / (R - ‖w‖) ≤
        2 * (|A| + |B| * R * Real.log (R + 2) ^ 2 + 1) := by
      rw [div_le_iff₀ hden]
      have h1 : ‖w‖ ≤ R - ‖w‖ := by linarith
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have ht2 : ‖g 0‖ * (R + ‖w‖) / (R - ‖w‖) ≤ 3 * ‖g 0‖ := by
      rw [div_le_iff₀ hden]
      have h1 : R + ‖w‖ ≤ 3 * (R - ‖w‖) := by linarith
      calc ‖g 0‖ * (R + ‖w‖) ≤ ‖g 0‖ * (3 * (R - ‖w‖)) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = 3 * ‖g 0‖ * (R - ‖w‖) := by ring
    linarith [hBC]
  -- Step 4: Cauchy's estimate for the second derivative: `g'' = 0`.
  have hderiv2 : ∀ z : ℂ, iteratedDeriv 2 g z = 0 := by
    intro z
    have hlim : Tendsto (fun s : ℝ =>
        2 * (2 * (|A| + |B| * (2 * (‖z‖ + s)) * Real.log (2 * (‖z‖ + s) + 2) ^ 2 + 1)
          + 3 * ‖g 0‖) / s ^ 2) atTop (𝓝 0) := by
      have hG := tendsto_add_mul_log_sq_div_sq ‖z‖
      have hI := tendsto_one_div_sq
      have hcomb : Tendsto (fun s : ℝ => (4 * |A| + 4 + 6 * ‖g 0‖) * (1 / s ^ 2) +
          (8 * |B|) * ((‖z‖ + s) * Real.log (2 * (‖z‖ + s) + 2) ^ 2 / s ^ 2))
          atTop (𝓝 0) := by
        have h1 := hI.const_mul (4 * |A| + 4 + 6 * ‖g 0‖)
        have h2 := hG.const_mul (8 * |B|)
        simpa using h1.add h2
      refine hcomb.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      field_simp
      ring
    have hev : ∀ᶠ s : ℝ in atTop, ‖iteratedDeriv 2 g z‖ ≤
        2 * (2 * (|A| + |B| * (2 * (‖z‖ + s)) * Real.log (2 * (‖z‖ + s) + 2) ^ 2 + 1)
          + 3 * ‖g 0‖) / s ^ 2 := by
      filter_upwards [eventually_ge_atTop (max R0 0), eventually_gt_atTop (0 : ℝ)] with s hsR hs
      have hR : max R0 0 ≤ 2 * (‖z‖ + s) := by nlinarith [norm_nonneg z]
      have hRpos : (0 : ℝ) < 2 * (‖z‖ + s) := by nlinarith [norm_nonneg z]
      have hsph : ∀ w ∈ Metric.sphere z s, ‖g w‖ ≤
          2 * (|A| + |B| * (2 * (‖z‖ + s)) * Real.log (2 * (‖z‖ + s) + 2) ^ 2 + 1)
            + 3 * ‖g 0‖ := by
        intro w hw
        apply hBCbound w (2 * (‖z‖ + s)) hR hRpos
        rw [Metric.mem_sphere, dist_eq_norm] at hw
        rw [show 2 * (‖z‖ + s) / 2 = ‖z‖ + s by ring]
        calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ = s + ‖z‖ := by rw [hw]
          _ = ‖z‖ + s := by ring
      have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
        (f := g) (c := z) (R := s)
        (C := 2 * (|A| + |B| * (2 * (‖z‖ + s)) * Real.log (2 * (‖z‖ + s) + 2) ^ 2 + 1)
          + 3 * ‖g 0‖) 2 hs hg.diffContOnCl hsph
      simpa using hc
    exact norm_le_zero_iff.mp (ge_of_tendsto hlim hev)
  -- Step 5: `g'' = 0` makes `deriv g` constant, hence `g` affine.
  have hgg : ∀ z, deriv (deriv g) z = 0 := by
    intro z
    have hz := hderiv2 z
    rwa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at hz
  have hg' : Differentiable ℂ (deriv g) := fun z => (hg.analyticAt z).deriv.differentiableAt
  have hc : ∀ w, deriv g w = deriv g 0 := fun w => is_const_of_deriv_eq_zero hg' hgg w 0
  have hderiv : Set.EqOn (deriv g) (deriv fun z => deriv g 0 * z) Set.univ := by
    intro x _
    rw [deriv_const_mul_id]
    exact hc x
  obtain ⟨a, ha⟩ := IsOpen.exists_eq_add_of_deriv_eq (s := Set.univ) isOpen_univ
    isPreconnected_univ hg.differentiableOn
    (differentiable_id.const_mul (deriv g 0)).differentiableOn hderiv
  exact ⟨deriv g 0, a, fun z => ha (Set.mem_univ z)⟩

end

end ProofGen.Erdos479
