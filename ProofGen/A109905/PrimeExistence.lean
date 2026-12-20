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

/-- If `n ≥ 8` and `4 * n - 15` is prime, then `P n 4 = 4 * n - 15` is prime, so `0 < a n`. -/
theorem a_pos_of_four_mul_sub_fifteen_prime {n : ℕ} (hn : 8 ≤ n) (hp : (4 * n - 15).Prime) :
    0 < a n := by
  rw [a_pos_iff]
  refine ⟨4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have h : P n 4 = 4 * n - 15 := by unfold P; omega
  rwa [h]

/-- Shifted-prime divisor-pair bridge (Wave 2, Programme A):
`0 < a n` iff some prime `p` factors as `p - 1 = u * v` with `1 ≤ u ≤ v`, `u + v = n`. -/
theorem a_pos_iff_exists_shifted_prime_factorization (n : ℕ) :
    0 < a n ↔ ∃ p u v : ℕ, p.Prime ∧ 1 ≤ u ∧ u ≤ v ∧ u + v = n ∧ u * v = p - 1 := by
  rw [a_pos_iff]
  constructor
  · rintro ⟨k, hk, hp⟩
    rw [Finset.mem_Icc] at hk
    refine ⟨P n k, k, n - k, hp, hk.1, by omega, by omega, ?_⟩
    unfold P
    omega
  · rintro ⟨p, u, v, hp, hu1, huv, huvn, huvp⟩
    refine ⟨u, Finset.mem_Icc.mpr ⟨hu1, by omega⟩, ?_⟩
    have hn : n - u = v := by omega
    have hp2 : 2 ≤ p := hp.two_le
    have hPu : P n u = p := by
      unfold P
      rw [hn]
      omega
    rwa [hPu]

end ProofGen.A109905
