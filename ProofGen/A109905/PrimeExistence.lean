module

public import ProofGen.A109905.Divisibility

/-!
# OEIS A109905 — Prime-Forcing Theorems (Programme A)

Unconditional theorems establishing `0 < a n` for structural families of `n`:
- `a_pos_of_three_mul_sub_eight_prime`: if `n ≥ 6` and `3 * n - 8` is prime, then `0 < a n`
  (witnessed at `k = 3`).
-/

@[expose] public section

namespace ProofGen.A109905

/-- If `n ≥ 6` and `3 * n - 8` is prime, then `P n 3 = 3 * n - 8` is prime, so `0 < a n`. -/
theorem a_pos_of_three_mul_sub_eight_prime {n : ℕ} (hn : 6 ≤ n) (hp : (3 * n - 8).Prime) :
    0 < a n := by
  rw [a_pos_iff]
  refine ⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have h : P n 3 = 3 * n - 8 := by unfold P; omega
  rwa [h]

end ProofGen.A109905
