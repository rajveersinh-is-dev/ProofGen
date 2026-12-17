module

public import ProofGen.Erdos479.Phase186GaussRep
public import ProofGen.Erdos479.Phase186SeriesBound

/-!
# Wall 1: logarithmic bound for digamma (assembly)

Combines the Gauss representation of `digamma`
(`Phase186GaussRep.lean`, tier A) with the logarithmic bound on the
Gauss series (`Phase186SeriesBound.lean`, tier A):

`∃ C, ∀ z, −1 ≤ Re z ≤ 2 → 2 ≤ |Im z| → ‖digamma z‖ ≤ C·log(|Im z|+2)`.

At the poles `z = −m` the value `digamma z` is the junk value `0`
(`digamma = logDeriv Γ` and `logDeriv` returns `0` where `f` is not
differentiable), so the bound is trivial there.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

theorem gaussSeries186_eq_gaussSeries (z : ℂ) :
    gaussSeries186 z = gaussSeries z := by
  unfold gaussSeries186 gaussSeries gaussTerm186 gaussTerm
  simp only [one_div]

/-- **Logarithmic bound for digamma** (Wall-1 input): there is `C ≥ 0`
with `‖digamma z‖ ≤ C·log(|Im z| + 2)` on `−1 ≤ Re z ≤ 2`, `|Im z| ≥ 2`. -/
theorem exists_norm_digamma_le_log188 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → 2 ≤ |z.im| →
      ‖Complex.digamma z‖ ≤ C * Real.log (|z.im| + 2) := by
  obtain ⟨C, hC⟩ := exists_norm_gauss_le_log186
  refine ⟨max C 0, le_max_right _ _, fun z h1 h2 ht => ?_⟩
  have hlog0 : (0 : ℝ) ≤ Real.log (|z.im| + 2) :=
    Real.log_nonneg (by linarith [abs_nonneg z.im])
  by_cases hp : ∃ m : ℕ, z = -(m : ℂ)
  · obtain ⟨m, rfl⟩ := hp
    have h0 : Complex.digamma (-(m : ℂ)) = 0 := by
      have hG : Complex.Gamma (-(m : ℂ)) = 0 := by
        rw [Complex.Gamma_eq_zero_iff]
        exact ⟨m, rfl⟩
      simp [Complex.digamma_def, logDeriv_apply, hG]
    rw [h0, norm_zero]
    exact mul_nonneg (le_max_right _ _) hlog0
  · push Not at hp
    have hrep := digamma_eq_gaussSeries z hp
    rw [hrep, ← gaussSeries186_eq_gaussSeries]
    exact le_trans (hC z h1 h2 ht hp)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0)

end ProofGen.Erdos479
