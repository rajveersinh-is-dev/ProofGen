# Phase 1 — Foundational Problem Formalization, Resolved Families & Local Obstructions

**Git Baseline Commit:** `3105307` (`Checkpoint: Erdős Problem 479 Phase 1 baseline (verified PARTIAL RESULTS)`)
**Modules:** `Statement.lean`, `PrimeAdjoining.lean`, `LocalObstructions.lean`, `SpecialCases.lean`, `NegTwoPow.lean`, `StructuralTheorems.lean`

---

## 1. Executive Summary

Phase 1 established the formal Lean 4 foundation for Erdős Problem 479 (`479.lean` from `google-deepmind/formal-conjectures`), proved infinitude of `solutionSet k` for **all classically resolved parameter families** `k ∈ {0, -1} ∪ {±2^i : i ≥ 1}`, established universal non-triviality (`∃ n > 1, n ∈ A k` for every `k ≠ 1`), and proved the first two structural finiteness barriers showing why elementary support-bounded or fixed-cofactor strategies fail outside those families.

---

## 2. Formalized Modules & Verified Results

### 2.1 [`Statement.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Statement.lean) (9 declarations)
- Preserves the exact binder statement `erdos_479` (`∀ᵉ (k : ℤ) (k ≠ 1), { n : ℕ | (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] }.Infinite`) via `Erdos479Statement` and proves `erdos479Statement_iff : Erdos479Statement ↔ Erdos479Canonical`.
- Defines `solutionSet k` and `A k = { n : ℕ | 0 < n ∧ (n : ℤ) ∣ 2 ^ n - k }`.
- Proves `zero_not_mem_solutionSet`, `solutionSet_eq_A` (`solutionSet k = A k` for all `k ≠ 1`), and `mem_A_one_iff` (`n ∈ A 1 ↔ n = 1`, explaining the exclusion `k ≠ 1`).

### 2.2 [`PrimeAdjoining.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/PrimeAdjoining.lean) (4 declarations)
- `adjoin_coprime_of_dvd`: if `n ∈ A k`, `0 < m`, `Nat.Coprime n m`, `(m : ℤ) ∣ 2^(n * m) - k`, and `k^m ≡ k [ZMOD n]`, then `n * m ∈ A k`.
- `adjoin_prime_of_dvd`: specialization to a prime `p ∤ n` using Fermat's Little Theorem (`(p : ℤ) ∣ 2^n - k` and `k^p ≡ k [ZMOD n] → n * p ∈ A k`).
- `pow_modEq_self_of_pow_sub_one_eq_one` & `pow_modEq_self_of_orderOf_dvd`: sufficient order condition `orderOf (k : ZMod n) ∣ p - 1`.

### 2.3 [`LocalObstructions.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/LocalObstructions.lean) (7 declarations)
- **Parity & valuation constraints:** `odd_of_mem_A_of_odd` (odd `k` forces odd `n`), `two_pow_dvd_k_of_mem_A` (`2^a ∣ n → (2^a : ℤ) ∣ k`), and `not_dvd_of_mem_A_of_odd_prime_dvd_k` (odd prime `p ∣ k` implies `p ∤ n` for all `n ∈ A k`).
- **Small witnesses & universal non-triviality:** `prime_mem_A_iff` (`p ∈ A k ↔ (p : ℤ) ∣ 2 - k`), `two_mem_A_of_even`, `witness_4700063497_mem_A_three` (`4700063497 ∈ A 3`), and `exists_gt_one_mem_A` (for every `k ≠ 1`, there exists `n > 1` with `n ∈ A k`).

### 2.4 [`SpecialCases.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/SpecialCases.lean) (5 declarations)
- `erdos_479_zero`: `(solutionSet 0).Infinite` via `n = 2^(m + 1)`.
- `erdos_479_two`: `(solutionSet 2).Infinite` via all odd primes.
- `erdos_479_neg_one`: `(solutionSet (-1)).Infinite` via Novák numbers `n = 3^m`, proved from `three_pow_succ_dvd_two_pow_three_pow_add_one` (`3^(m + 1) ∣ 2^(3^m) + 1`).
- `erdos_479_two_pow`: for every `i ≥ 1`, `(solutionSet ((2 : ℤ) ^ i)).Infinite` via `n = i * p` with `p ≡ 1 [MOD orderOf (2 : ZMod m)]` using Mathlib's elementary cyclotomic `Nat.exists_prime_gt_modEq_one`.

### 2.5 [`NegTwoPow.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/NegTwoPow.lean) (10 declarations)
- Proves Bang's theorem / Zsigmondy-style primitive prime existence for base `2` via cyclotomic polynomials `Φ_N(2)`, lifting-the-exponent, and cyclotomic size bounds (`isRoot_two_of_dvd`, `orderOf_two_eq`, `eval_cyclotomic_mul_pow`, `cyclotomic_eval_real`, `size_aux`, `exists_prime_orderOf_two_eq` for `N ≥ 2, N ≠ 6`, and `exists_prime_dvd_two_pow_add_one`).
- Deduces `erdos_479_neg_two_pow`: `(solutionSet (-(2 ^ i : ℤ))).Infinite` for all `i ≥ 1`, iterating `n ↦ n * p` (`orderOf (2 : ZMod p) = 2 * (n - i)`) from `n = 2^i` via `neg_two_pow_lift` and `two_pow_bounds`.

### 2.6 [`StructuralTheorems.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/StructuralTheorems.lean) (3 declarations)
- `odd_prime_pow_dvd_k_pow_pred_sub_one`: if `n ∈ A k` and `p^a ∣ n` (odd prime `p`), then `(p^a : ℤ) ∣ k^(p - 1) - 1`.
- `finite_mem_A_of_primeFactors_subset`: for `k ∉ {-1, 0, 1}`, `{ n ∈ A k | n.primeFactors ⊆ S }.Finite` for every finite prime set `S` (any infinite subset of `A k` must introduce infinitely many distinct prime factors).
- `finite_fixed_cofactor_prime_of_not_two_pow`: for `k ≠ 2^i` and fixed cofactor `M ≥ 1`, `{ p.Prime | ¬ p ∣ M ∧ M * p ∈ A k }.Finite`, ruling out fixed-cofactor single-prime families outside `{2^i}`.

---

## 3. Outcome & Remaining Domain

Phase 1 reduced Erdős Problem 479 to the unresolved parameter domain
\[
K_{\mathrm{remaining}} = \mathbb{Z} \setminus \left(\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\}\right).
\]
