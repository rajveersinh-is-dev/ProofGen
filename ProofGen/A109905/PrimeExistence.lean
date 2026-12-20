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

/-- Coprimality of `k` and `1 - k^2` (enabling Dirichlet / Siegel–Walfisz on
`P_n(k) = k * n + (1 - k^2)`). -/
theorem bezout_k_one_sub_k_sq (k : ℤ) : k * k + 1 * (1 - k ^ 2) = 1 := by
  ring

/-- `Nat.Coprime k (k^2 - 1)` for `k ≥ 1`, enabling Dirichlet / Siegel–Walfisz on
`P_n(k) = k * n + (1 - k^2) ≡ 1 (mod k)`. -/
theorem coprime_k_sq_sub_one {k : ℕ} (hk : 1 ≤ k) : Nat.Coprime k (k ^ 2 - 1) := by
  have h : k ∣ k ^ 2 := ⟨k, by ring⟩
  rw [Nat.coprime_comm]
  refine Nat.coprime_of_dvd' fun p _ hd1 hd2 => ?_
  have hsub : p ∣ k ^ 2 - (k ^ 2 - 1) := Nat.dvd_sub (dvd_trans hd2 h) hd1
  have hone : k ^ 2 - (k ^ 2 - 1) = 1 := by
    have hge : 1 ≤ k ^ 2 := by nlinarith
    omega
  rwa [hone] at hsub

/-- Corrected Wave 3 determinant identity for the pair of linear forms
`L₁(n) = k₁ n + (1 - k₁^2)` and `L₂(n) = k₂ n + (1 - k₂^2)`. -/
theorem det_pair_linear_forms (k₁ k₂ : ℤ) :
    k₁ * (1 - k₂ ^ 2) - k₂ * (1 - k₁ ^ 2) = (k₁ - k₂) * (1 + k₁ * k₂) := by
  ring

/-- Non-vanishing of the pair determinant for distinct positive `k₁ < k₂`. -/
theorem det_pair_linear_forms_ne_zero {k₁ k₂ : ℕ} (h12 : k₁ < k₂) :
    ((k₁ : ℤ) * (1 - (k₂ : ℤ) ^ 2) - (k₂ : ℤ) * (1 - (k₁ : ℤ) ^ 2)) ≠ 0 := by
  rw [det_pair_linear_forms]
  have h1 : (k₁ : ℤ) - (k₂ : ℤ) < 0 := by omega
  have h2 : (0 : ℤ) < 1 + (k₁ : ℤ) * (k₂ : ℤ) := by positivity
  exact ne_of_lt (mul_neg_of_neg_of_pos h1 h2)

end ProofGen.A109905
