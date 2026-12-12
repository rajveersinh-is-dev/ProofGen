module

public import ProofGen.Erdos479.Phase180Jensen
public import ProofGen.Erdos479.Phase180Xi

/-!
# Wall 1 assembly (Phase 181): zero-counting bound `N(T) ≪ T log T` for Ξ

The entire extension `riemannXi181 s = ((s(s-1))/2)·Λ₀(s) + 1/2` of
`xi180` is differentiable everywhere (unlike the literal
`((s(s-1))/2)·Λ(s)`, which is discontinuous at `0, 1`). Applying
Mathlib's Jensen inequality `AnalyticOnNhd.sum_divisor_le` on the disc
`closedBall 2 R` with `r = R/2` bounds the number of zeros (with
multiplicity) in the half-disc by `O(R log R)`.

Since zeros of Ξ in the strip are exactly zeros of ζ (Phase 180 Xi,
`xi180_eq_zero_iff`), this is the classical zero-density estimate for
the critical strip.

Everything here is unconditional.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped Topology

/-- Entire (extended) Riemann Ξ function:
`riemannXi181 s = ((s*(s-1))/2)·Λ₀(s) + 1/2`, agreeing with
`xi180` off `{0, 1}` and equal to `1/2` at `0` and `1`. -/
noncomputable def riemannXi181 (s : ℂ) : ℂ :=
  ((s * (s - 1)) / 2) * completedRiemannZeta₀ s + 1 / 2

theorem differentiable_riemannXi181 : Differentiable ℂ riemannXi181 := by
  unfold riemannXi181
  have hpoly : Differentiable ℂ (fun s : ℂ => (s * (s - 1)) / 2) :=
    (differentiable_id.mul (differentiable_id.sub_const 1)).div_const 2
  exact (hpoly.mul differentiable_completedZeta₀).add_const _

theorem riemannXi181_eq_xi180_of_ne {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    riemannXi181 s = xi180 s := by
  rw [riemannXi181, xi180_eq180_of_ne h0 h1]

theorem riemannXi181_zero_iff {s : ℂ} (h1 : 0 < s.re) (h2 : s.re < 1) :
    riemannXi181 s = 0 ↔ riemannZeta s = 0 := by
  have h0 : s ≠ 0 := by
    intro h
    rw [h] at h1
    simp at h1
  have hne1 : s ≠ 1 := by
    intro h
    rw [h] at h2
    simp at h2
  rw [riemannXi181_eq_xi180_of_ne h0 hne1]
  exact xi180_eq_zero_iff h1 h2

theorem riemannXi181_two_ne_zero : riemannXi181 2 ≠ 0 := by
  have h2 : riemannXi181 2 = xi180 2 :=
    riemannXi181_eq_xi180_of_ne (by norm_num) (by norm_num)
  rw [h2, xi180]
  have hzeta : riemannZeta (2 : ℂ) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_lt_re
    simp
  have hgamma : Complex.Gammaℝ (2 : ℂ) ≠ 0 := by
    simp [Complex.Gammaℝ]
  have hdef := riemannZeta_def_of_ne_zero (s := (2 : ℂ)) (by norm_num)
  have hlam : completedRiemannZeta (2 : ℂ) = riemannZeta 2 * Complex.Gammaℝ 2 := by
    have h := congrArg (fun x => x * Complex.Gammaℝ 2) hdef
    rw [div_mul_cancel₀ _ hgamma] at h
    exact h.symm
  rw [hlam]
  have hcoef : ((2 : ℂ) * ((2 : ℂ) - 1)) / 2 ≠ 0 := by norm_num
  exact mul_ne_zero hcoef (mul_ne_zero hzeta hgamma)

/-- Growth of `riemannXi181` on the sphere of radius `R ≥ 3` around `2`,
with a normalized right-hand side at least `1`. -/
theorem exists_riemannXi181_bound_on_sphere :
    ∃ A B : ℝ, 1 ≤ A ∧ 0 ≤ B ∧
      ∀ R : ℝ, 3 ≤ R → ∀ z : ℂ, ‖z - 2‖ = R →
        ‖riemannXi181 z‖ ≤ Real.exp (A + B * (R + 4) * Real.log (R + 4)) := by
  obtain ⟨A0, B0, hAB⟩ := xi180_growth
  refine ⟨max A0 1, |B0|, le_max_right _ _, abs_nonneg _, fun R hR z hz => ?_⟩
  have hne0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    norm_num at hz
    linarith
  have hne1 : z ≠ 1 := by
    intro h
    rw [h] at hz
    norm_num at hz
    linarith
  rw [riemannXi181_eq_xi180_of_ne hne0 hne1]
  refine (hAB z).trans (Real.exp_le_exp.mpr ?_)
  have hnorm : ‖z‖ + 2 ≤ R + 4 := by
    have h := norm_sub_norm_le z 2
    have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
    linarith
  have hLpos : 0 ≤ Real.log (‖z‖ + 2) :=
    Real.log_nonneg (by linarith [norm_nonneg z])
  have hLmono : Real.log (‖z‖ + 2) ≤ Real.log (R + 4) :=
    Real.log_le_log (by positivity) hnorm
  have hmul : B0 * (‖z‖ + 2) * Real.log (‖z‖ + 2)
      ≤ |B0| * (R + 4) * Real.log (R + 4) := by
    calc B0 * (‖z‖ + 2) * Real.log (‖z‖ + 2)
        = B0 * ((‖z‖ + 2) * Real.log (‖z‖ + 2)) := by ring
      _ ≤ |B0| * ((R + 4) * Real.log (R + 4)) := by
          refine mul_le_mul (le_abs_self B0) ?_ ?_ (abs_nonneg _)
          · exact mul_le_mul hnorm hLmono hLpos (by positivity)
          · exact mul_nonneg (by linarith [norm_nonneg z]) hLpos
      _ = |B0| * (R + 4) * Real.log (R + 4) := by ring
  linarith [le_max_left A0 1, hmul]

/-- **Jensen zero-count for Ξ (headline):** the number of zeros of
iemannXi181\ in \closedBall 2 R\, counted with multiplicity, is
\O(R log R)\. -/
theorem exists_sum_divisor_riemannXi181_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 3 ≤ R →
      (∑ᶠ u, MeromorphicOn.divisor riemannXi181 (Metric.closedBall 2 R) u)
        ≤ C * (2*R + 4) * Real.log (2*R + 4) := by
  obtain ⟨A, B, hA1, hB, hsphere⟩ := exists_riemannXi181_bound_on_sphere
  have hA0 : 0 ≤ A := le_trans zero_le_one hA1
  set A2 : ℝ := |Real.log ‖riemannXi181 2‖| with hA2def
  refine ⟨max 2 (1/Real.log 2) * (A + A2 + B + 1), by positivity, fun R hR => ?_⟩
  have hRpos : (0:ℝ) < R := by linarith
  have h2R : (3:ℝ) ≤ 2 * R := by linarith
  set P : ℝ := (2*R + 4) * Real.log (2*R + 4) with hPdef
  have hP0 : 0 ≤ P := by
    rw [hPdef]
    exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  set M : ℝ := Real.exp (A + B * P) with hMdef
  have hlogP1 : (1:ℝ) ≤ Real.log (2*R + 4) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hM1 : 1 ≤ M := by
    rw [hMdef, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hBP : 0 ≤ B * P := mul_nonneg hB hP0
    linarith [hA0, hBP]
  have hsphere' : ∀ z ∈ Metric.sphere (2:ℂ) |2*R|, ‖riemannXi181 z‖ ≤ M := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm, abs_of_pos (by linarith : (0:ℝ) < 2*R)] at hz
    have h := hsphere (2*R) h2R z hz
    show ‖riemannXi181 z‖ ≤ Real.exp (A + B * P)
    rw [hPdef]
    simpa only [mul_assoc] using h
  have hcount := AnalyticOnNhd.sum_divisor_le
    (c := (2:ℂ)) (r := R) (R := 2*R) (M := M)
    (by rw [abs_of_pos hRpos]; exact hRpos)
    (by rw [abs_of_pos hRpos, abs_of_pos (by linarith : (0:ℝ) < 2*R)]; linarith)
    hM1 (fun z _ => differentiable_riemannXi181.analyticAt z) riemannXi181_two_ne_zero
    hsphere'
  have hcount' : (∑ᶠ u, MeromorphicOn.divisor riemannXi181 (Metric.closedBall 2 R) u)
      ≤ Real.log (M / ‖riemannXi181 2‖) / Real.log ((2*R) / R) := by
    rw [abs_of_pos hRpos] at hcount
    exact hcount
  have hdiv : Real.log ((2*R) / R) = Real.log 2 := by
    rw [show (2*R)/R = 2 from by field_simp]
  have hlog2pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogM : Real.log M = A + B * P := by rw [hMdef, Real.log_exp]
  have hstep1 : Real.log (M / ‖riemannXi181 2‖) ≤ (A + A2 + B) * P := by
    rw [Real.log_div (ne_of_gt (by rw [hMdef]; exact Real.exp_pos _))
      (norm_ne_zero_iff.mpr riemannXi181_two_ne_zero), hlogM]
    have hneg : -Real.log ‖riemannXi181 2‖ ≤ A2 := by
      rw [hA2def]
      exact neg_le_abs _
    have hP1 : 1 ≤ P := by
      rw [hPdef]
      nlinarith [hlogP1]
    have hAA2 : A + A2 ≤ (A + A2) * P := by
      have h0 : (0:ℝ) ≤ A + A2 := by linarith [abs_nonneg (Real.log ‖riemannXi181 2‖)]
      have h := mul_le_mul_of_nonneg_left hP1 h0
      linarith [h]
    nlinarith [hneg, hAA2]
  calc (∑ᶠ u, MeromorphicOn.divisor riemannXi181 (Metric.closedBall 2 R) u)
      ≤ Real.log (M / ‖riemannXi181 2‖) / Real.log 2 := by rw [← hdiv]; exact hcount'
    _ ≤ ((A + A2 + B) * P) / Real.log 2 :=
        div_le_div_of_nonneg_right hstep1 hlog2pos.le
    _ = (A + A2 + B) * (1/Real.log 2) * P := by rw [div_eq_mul_inv]; ring
    _ ≤ (max 2 (1/Real.log 2) * (A + A2 + B + 1)) * P := by
        apply mul_le_mul_of_nonneg_right _ hP0
        have h1 : (1/Real.log 2) ≤ max 2 (1/Real.log 2) := le_max_right _ _
        have h2 : 0 ≤ 1/Real.log 2 := le_of_lt (by positivity)
        have h3 : A + A2 + B ≤ A + A2 + B + 1 := by linarith
        calc (A + A2 + B) * (1/Real.log 2)
            ≤ (A + A2 + B + 1) * (max 2 (1/Real.log 2)) := by
              refine mul_le_mul h3 h1 h2 (by linarith [abs_nonneg (Real.log ‖riemannXi181 2‖)])
          _ = max 2 (1/Real.log 2) * (A + A2 + B + 1) := by ring
    _ = max 2 (1/Real.log 2) * (A + A2 + B + 1) * (2*R + 4) * Real.log (2*R + 4) := by
        rw [hPdef]; ring

end ProofGen.Erdos479
