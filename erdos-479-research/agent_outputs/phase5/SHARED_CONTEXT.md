# ProofGen Erdős Problem 479 — Verified Phase 4 Baseline & Phase 5 Cycle 1 Data

## 1. Target Problem & Domains
- $A(k) := \{n \in \mathbb{N}_{>0} : n \mid 2^n - k\}$, `solutionSet k := {n : ℕ | (2 : ℤ)^n ≡ k [ZMOD n]}` (equal to `A k` for `k ≠ 1`).
- Target (`Erdos479Statement`): `∀ k : ℤ, k ≠ 1 → (solutionSet k).Infinite`.
- Solved in Lean: `k ∈ {0, -1, 1} ∪ {±2^i : i ≥ 1}` (`erdos_479_known_infinite`, `mem_A_one_iff`).
- Unresolved domain: `K_remaining = ℤ \ ({0, -1, 1} ∪ {±2^i : i ≥ 1})`.

## 2. Verified Lean 4 Declarations (119 audited, Lean v4.36.0 / Mathlib v4.36.0)
- **LocalObstructions:** `odd_of_mem_A_of_odd`, `two_pow_dvd_k_of_mem_A` (`2^a ∣ n ∈ A(k) → 2^a ∣ k`), `not_dvd_of_mem_A_of_odd_prime_dvd_k` (odd `p ∣ k → p ∤ n`), `prime_mem_A_iff` (`p prime → (p ∈ A(k) ↔ p ∣ 2 - k)`), `exists_gt_one_mem_A` (`4700063497 = 19 * 47 * 5263229 ∈ A(3)`).
- **StructuralTheorems:** `odd_prime_pow_dvd_k_pow_pred_sub_one` (`p^a ∣ n ∈ A(k) → p^a ∣ k^(p-1) - 1`), `finite_mem_A_of_primeFactors_subset` (`k ∉ {-1,0,1}`), `finite_fixed_cofactor_prime_of_not_two_pow` (`k ≠ 2^i → {p prime : p ∤ M ∧ M*p ∈ A(k)}.Finite`).
- **BoundedSupport & TwoPrimeStructure:** `omegaO n := #{p ∈ n.primeFactors : p ≠ 2}`.
  - `A_le_one_infinite_iff`: `(A k ∩ {n | omegaO n ≤ 1}).Infinite ↔ k = 0 ∨ k = -1 ∨ ∃ a, k = 2^(2^a)`.
  - `A_two_pow_two_pow_omegaO_eq_two`: `(A (2^(2^s)) ∩ {n | omegaO n = 2}).Infinite`.
  - `two_primes_gt_of_infinite_subset_A`: for `k ∉ {0,-1} ∪ {2^i : i≥1}`, every infinite `T ⊆ A k` has elements with two primes `p ≠ q > B`.
  - `insideCofactor_le_max`: `insideCofactor S n` is bounded for `n ∈ A(k)` (`k ∉ {-1,0,1}`).
  - `finite_mem_A_of_order_aligned_outside_support` (`ord_p(2) ∣ Q - 1`), `finite_mem_A_of_equal_order_outside_support`.
- **MultiPrimeExtensions & ClosingReductions:**
  - `odd_prime_pow_dvd_two_pow_mul_sub_iff`: `(p^e : ℤ) ∣ 2^(M * p^e) - k ↔ (p : ℤ) ∣ 2^M - k ∧ (p^e : ℤ) ∣ k^(p-1) - 1` (for odd prime `p`, `e ≥ 1`).
  - `adjoin_coprime_iff`: for `n ∈ A k`, `gcd(n, Q) = 1`: `n * Q ∈ A k ↔ k^Q ≡ k [ZMOD n] ∧ Q ∣ 2^(n*Q) - k`.
  - `pow_modEq_self_mem_A_iff_orderOf`: for `n ∈ A k`, `Q ≥ 1`: `k^Q ≡ k [ZMOD n] ↔ orderOf (k : ZMod (oddPart n)) ∣ Q - 1`.
  - `adjoin_two_primes_iff`: `n * (p₁ * p₂) ∈ A k ↔ ord_{oddPart n}(k) ∣ p₁*p₂ - 1 ∧ p₁ ∣ 2^(n*p₂) - k ∧ p₂ ∣ 2^(n*p₁) - k`.
  - `unbounded_orderOf_k_mod_oddPart_of_infinite`.
- **WeakenedReductions:**
  - `not_H_adjoin_zero`, `not_H_adjoin_neg_two_pow_pow`, `not_H_pair_zero`, `two_pow_mul_odd_gt_one_not_mem_neg_two_pow` (`2^a * m ∉ A(-2^(2^a))` for odd `m > 1`).
  - `A_infinite_iff_exists_two_pow_oddPart_infinite`: for `k ≠ 0`, `(A k).Infinite ↔ ∃ a, 2^a ∣ k ∧ {m odd : m ∣ 2^(2^a m) - k}.Infinite`.
  - `H_seeded_noncoprime_adjoin k := ∃ P : Set ℕ, P.Nonempty ∧ P ⊆ A k ∧ ∀ n ∈ P, ∃ Q > 1, n * Q ∈ P`.
  - `adjoin_odd_prime_pow_boost_iff`: `(M*p^a)*p^e ∈ A k ↔ k^(p^e) ≡ k [ZMOD M] ∧ p^(a+e) ∣ k^(p-1) - 1`.
  - `adjoin_two_pow_boost_iff`: `(2^a*m)*2^e ∈ A k ↔ 2^(a+e) ∣ k ∧ k^(2^e) ≡ k [ZMOD m]`.
  - `two_pow_mul_prod_prime_pow_mem_A_iff`: `2^a * ∏_{p∈P} p^{e_p} ∈ A k ↔ 2^a ∣ k ∧ ∀ p ∈ P, p^{e_p} ∣ k^(p-1) - 1 ∧ 2^(2^a * ∏_{q≠p} q^{e_q}) ≡ k [ZMOD p]`.
  - `H_multi_pair_iff_solutionSet_infinite`: `H_multi_pair k ↔ (solutionSet k).Infinite` (for `k ≠ 1`!).
  - `H_analytic k ↔ H_pair k`; `H_analytic k → H_analytic_anchored k → (solutionSet k).Infinite`.
  - `erdos_479_reduced_to_weakened`: `(∀ k ∈ K_remaining, H_seeded_noncoprime_adjoin k ∨ H_multi_pair k ∨ H_analytic_anchored k) → Erdos479Statement`. (NOTE: because `H_multi_pair k ↔ (solutionSet k).Infinite`, this disjunction is logically equivalent to `(solutionSet k).Infinite`.)
  - `not_T3_of_two_pow_gt_natAbs`: for `k ∉ {-1,0,1}`, `|k| < 2^n → p ∣ 2^n - k → ord_p(2) ≠ 2^n`.
- **CyclotomicObstructions:**
  - `finite_mem_A_of_bounded_index_outside_support` (`ord_p(2) / gcd(ord_p(2), Q-1) ≤ C` on outside primes).
  - `exponential_factor_small_remainder_obstruction` / `mersenne_fermat_multiple_not_mem_A` (`|k| + 1 < 2^(u-1) → (2^u ± 1) ∤ n ∈ A(k)`).
  - `finite_odd_of_bounded_fraction_order`, `orderOf_two_pow_sub_lower_bound`.
  - `finite_mem_A_of_linear_order_dvd_iff` (`ord_{oddPart n}(2) ∣ A*n + B`), `finite_mem_A_of_linear_order_dvd_v2_gcd`.
  - `finite_mem_A_of_geometric_progression` (`M * b^t ∈ A(k)` finite).
  - `orderOf_two_dvd_oddPart_pow_imp_eq_one` (`ord_m(2) ∣ m^d → m = 1` for odd `m`), `oddPart_minFac_dvd_of_orderOf_two_dvd_mul_pow`, `finite_mem_A_of_orderOf_two_dvd_mul_oddPart` (`d = 1`), `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_omegaO_le` (general `d ≥ 0` under `omegaO n ≤ R`).
- **SubclassClassification:**
  - `orderOf_k_eq_orderOf_two_div_gcd_of_mem_A`: `ord_{oddPart n}(k) = ord_{oddPart n}(2) / gcd(ord_{oddPart n}(2), n)`.
  - `finite_mem_A_lt_two_large_order_primes`, `finite_mem_A_lt_two_large_order_two_primes`.
  - `non_coprime_two_pow_mul_mem_A_iff`, `non_coprime_odd_prime_pow_mul_mem_A_iff`.
  - `two_stage_crt_repair_compat_iff`: `gcd(Q₁, d₀) = 1 → (∃ Q₂ > 0, Q₁*Q₂ ≡ 1 [MOD d₀] ∧ Q₂ ≡ 1 [MOD D₁]) ↔ Q₁ ≡ 1 [MOD gcd d₀ D₁]`.
  - `A_inter_omegaO_eq_one_empty_iff` (`{3, 6}` Theorem): `A k ∩ {n | omegaO n = 1} = ∅ ↔ k ∈ {0, 1, 3, 6}`.
  - `even_or_odd_power_transfer_mem_A`: `m > 0 → (2 ∣ m → Even c) → (∀ odd prime p ∣ m, p ∣ t ∨ (p-1 ∣ m ∧ p ∤ c)) → t ∈ A c → m * t ∈ A (c^m)`.
  - `odd_prime_pow_transfer_mem_A` (`p ∣ t → t ∈ A c → p^r * t ∈ A(c^(p^r))`).
  - `even_ne_zero_exists_two_gt_one_mem_A`, `mod_six_eq_five_exists_two_gt_one_mem_A` (`|A(k) ∩ {n > 1}| ≥ 2` on `2/3` of `ℤ`).

## 3. Phase 5 Cycle 1 Computational Data
- Divisibility chains in `A(k) ∩ [2, 200000]` for `k ∈ K_remaining ∩ [-40, 40]`:
  - `21` values (`-39, -35, -29, -27, -21, -17, -15, -11, -3, 3, 5, 6, 9, 11, 13, 21, 25, 27, 31, 33, 39`) have **ZERO** divisibility pairs `(a, b)` with `1 < a < b, a ∣ b` up to `200,000`.
  - Longest chains up to `1,000,000`: `k = -24: [2, 4, 8, 40, 200, 1400]`, `k = 10: [2, 6, 18, 262134]`, `k = 14: [2, 10, 1010, 61610]`, `k = 17: [3, 9, 99, 53559]`, `k = 18: [2, 14, 98, 686]`, `k = -19: [7, 49, 343]`.
- Multiplicity gaps (`k ≡ 1, 3 (mod 6)` with `|2 - k| = p^m`, `k ∈ [-100, 100]`):
  - `51` gap cases scanned up to `1,000,000`. `37` have `≥ 2` solutions (e.g., `k = -87: [35, 89, ...]`, `k = -17: [19, 35, 203, ...]`, `k = 43: [41, 55, 275, 935, ...]`, `k = 7: [5, 25, 1727]`, `k = -9: [11, 121, 323, ...]`, `k = -3: [5, 917, 3223, ...]`).
  - `14` had only `1` solution `≤ 10^6`: `k ∈ {-99, -39, -29, -21, -11, 9, 21, 27, 33, 69, 73, 75, 91, 99}` (plus `k = 3` which had `0` in `[2, 10^6]`, known `4700063497`).
