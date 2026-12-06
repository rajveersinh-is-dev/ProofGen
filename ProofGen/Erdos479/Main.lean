module

public import ProofGen.Erdos479.Statement
public import ProofGen.Erdos479.PrimeAdjoining
public import ProofGen.Erdos479.LocalObstructions
public import ProofGen.Erdos479.SpecialCases
public import ProofGen.Erdos479.NegTwoPow
public import ProofGen.Erdos479.StructuralTheorems

/-!
# Erdős Problem 479 — Unified Verified Results

This module collects all machine-verified theorems for Erdős Problem 479:

1. `erdos_479_known_infinite`: `solutionSet k` is infinite for every
   `k ∈ {0, -1} ∪ {2^i : i ≥ 1} ∪ {-2^i : i ≥ 1}`.
2. `erdos_479_non_trivial`: Every `k ≠ 1` admits at least one solution `n > 1` in `A k`.
3. `erdos_479_finite_support_barrier`: For `k ∉ {-1, 0, 1}`, only finitely many `n ∈ A k`
   have all prime factors in any fixed finite set `S`.
4. `erdos_479_fixed_cofactor_barrier`: For `k` not a power of `2`, any fixed cofactor `M`
   yields only finitely many primes `p ∤ M` with `M * p ∈ A k`.
5. `adjoin_prime_of_dvd` (in `PrimeAdjoining.lean`): General prime-adjoining theorem
   without assuming `gcd(k, n) = 1`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- Unified infinitude theorem for all resolved families:
`k = 0`, `k = -1`, `k = 2^i` (`i ≥ 1`), and `k = -2^i` (`i ≥ 1`). -/
theorem erdos_479_known_infinite {k : ℤ}
    (hk : k = 0 ∨ k = -1 ∨ (∃ i : ℕ, 1 ≤ i ∧ k = (2 : ℤ) ^ i) ∨
      (∃ i : ℕ, 1 ≤ i ∧ k = -((2 : ℤ) ^ i))) :
    (solutionSet k).Infinite := by
  rcases hk with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact erdos_479_zero
  · exact erdos_479_neg_one
  · exact erdos_479_two_pow hi
  · exact erdos_479_neg_two_pow hi

/-- Every integer `k ≠ 1` admits a nontrivial solution `n > 1` in `A k`. -/
theorem erdos_479_non_trivial {k : ℤ} (hk : k ≠ 1) :
    ∃ n : ℕ, 1 < n ∧ n ∈ A k :=
  exists_gt_one_mem_A hk

/-- Every `k ∉ {-1, 0, 1}` has only finitely many solutions in `A k` supported on any
fixed finite set of primes `S`. -/
theorem erdos_479_finite_support_barrier {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (S : Finset ℕ) :
    { n : ℕ | n ∈ A k ∧ n.primeFactors ⊆ S }.Finite :=
  finite_mem_A_of_primeFactors_subset hk0 hk1 hkm1 S

/-- Every `k` not of the form `2^i` admits only finitely many solutions `M * p ∈ A k`
with fixed cofactor `M ≥ 1` and prime `p ∤ M`. -/
theorem erdos_479_fixed_cofactor_barrier {k : ℤ}
    (hk : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) {M : ℕ} (hM : 0 < M) :
    { p : ℕ | p.Prime ∧ ¬ p ∣ M ∧ M * p ∈ A k }.Finite :=
  finite_fixed_cofactor_prime_of_not_two_pow hk hM

end ProofGen.Erdos479
