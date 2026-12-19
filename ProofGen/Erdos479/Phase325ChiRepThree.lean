module

public import ProofGen.Erdos479.Phase226FourPart

/-!
# Erdős Problem 479: Phase 325 — the `ℓ = 3` term of the summed four-part input

`FourCubicSumHyp226 k` (Phase226FourPart:710) bounds the *sum* over
`levelRange169 X` of the `μ_ℓ`-centred four-part statistics
`fourMuLChiSq226 X ℓ k` by `C·X√X/(log X)^6`.  Since `3 ∈ levelRange169 X`
for every `X ≥ 16` (`levelRange169` is the prime `ℓ ∈ [3, X]` with
`ℓ ≤ √X·log X`, and `√X ≥ 4`, `log X ≥ 1` there), the single `ℓ = 3`
summand is at most the whole sum (`Finset.single_le_sum`, all summands
nonnegative by `chiSqMuL226_nonneg`), and `chiRepFour225 X 3 k` equals
that summand (`chiRepFour225_eq_fourMuL226` at the prime `3`).  Hence
`FourCubicSumHyp226 k → CubicChiThree226 k` (Phase226FourPart:545).

This is the *only* `ℓ = 3` content the summed input yields: it does not
prove `FourCubicSumHyp226` itself (an open/named hypothesis), and it
does not prove Erdős 479, which remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- **The `ℓ = 3` term from the summed four-part bound (Phase 325):**
`FourCubicSumHyp226 k` implies the single-level `ℓ = 3` four-part bound
`CubicChiThree226 k`, at the same constant `C` and threshold
`max X₀ 16` (the `16` guarantees `3 ∈ levelRange169 X`). -/
theorem cubicChiThree226_of_fourCubicSum226 {k : ℤ}
    (h : FourCubicSumHyp226 k) : CubicChiThree226 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, max X₀ 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans hX
  -- `3` is one of the levels summed over at `X ≥ 16`.
  have hmem : 3 ∈ levelRange169 X := by
    rw [mem_levelRange169]
    refine ⟨by norm_num, by omega, by norm_num, ?_⟩
    have hlog1 : 1 ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
    have hsqrt : (4 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      have h16X : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16
      simpa only [show ((4 : ℝ) ^ 2) = 16 by norm_num] using h16X
    have h4 : (4 : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
      simpa using
        mul_le_mul hsqrt hlog1 (by norm_num) (Real.sqrt_nonneg (X : ℝ))
    exact le_trans (by norm_num : (3 : ℝ) ≤ 4) h4
  -- The single summand is dominated by the sum (all summands `≥ 0`).
  have hsingle : fourMuLChiSq226 X 3 k ≤
      ∑ ℓ ∈ levelRange169 X, fourMuLChiSq226 X ℓ k :=
    Finset.single_le_sum
      (f := fun ℓ => fourMuLChiSq226 X ℓ k)
      (fun ℓ _ => chiSqMuL226_nonneg powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k))
      hmem
  -- The `ℓ = 3` summand is exactly `chiRepFour225 X 3 k`.
  rw [chiRepFour225_eq_fourMuL226 (by norm_num : Nat.Prime 3) k X]
  exact hsingle.trans (hb X hX₀)

end ProofGen.Erdos479
