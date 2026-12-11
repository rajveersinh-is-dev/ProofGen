# Phase 4 — Weakened Reductions, Cyclotomic Obstructions & Subclass Transfers

**Git Baseline Commits:**
- `a49efed` (`Erdos479 Phase 4: weakened reductions, cyclotomic obstructions, {3,6} classification and transfers`)
- `f855cd9` (`Erdos479 Phase 4 Cycle 4: mixed LTE transfers, 2/3 multiplicity bounds and bounded-omegaO monomial barriers`)
**Modules:** `WeakenedReductions.lean`, `CyclotomicObstructions.lean`, `SubclassClassification.lean`

---

## 1. Executive Summary

Phase 4 weakened and audited the conditional closure hypotheses (`H_seeded_*`, `H_multi_pair`, `H_anchor_pair`, `H_analytic`), proved Phase 3's `T₃` primitive-order hypothesis false via `not_T3_of_two_pow_gt_natAbs`, formally proved strengthened cyclotomic/linear/geometric/monomial finiteness barriers, classified `ω_o(n) ≤ 1` intersections (`A_inter_omegaO_eq_one_empty_remaining_iff`), introduced exact `{3, 6}` congruence exclusions, and built the Phase 4 power-transfer and two-prime existence toolkit (`even_ne_zero_exists_two_gt_one_mem_A`, `mod_six_eq_five_exists_two_gt_one_mem_A`).

---

## 2. Formalized Modules & Verified Results

### 2.1 [`WeakenedReductions.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/WeakenedReductions.lean) (29 declarations)
- **Negations & parity reductions:** `two_pow_mul_odd_gt_one_not_mem_neg_two_pow` (no `2^a * m ∈ A (-(2^(2^a)))` for odd `m > 1`), `not_H_adjoin_neg_two_pow_pow`, `not_H_adjoin_zero`, `not_H_pair_zero`, `two_pow_oddPart_infinite_implies_solutionSet_infinite`, `A_infinite_iff_exists_two_pow_oddPart_infinite`, and `odd_k_solutionSet_infinite_iff`.
- **Weakened hypotheses & boosting:** defines `H_seeded_coprime_adjoin`, `H_seeded_noncoprime_adjoin`, `H_multi_pair`, `H_anchor_pair`, `H_analytic`, and `H_analytic_anchored`, proving exact CRT multi-prime equivalences (`two_pow_mul_prod_prime_pow_mem_A_iff`, `two_pow_mul_prod_prime_pow_mem_A_iff_orderOf`), boosting (`adjoin_odd_prime_pow_boost_iff`, `adjoin_two_pow_boost_iff`), and `erdos_479_reduced_to_weakened`.
- **Refutation of Phase 3 `T₃`:** `not_T3_of_two_pow_gt_natAbs` proves no prime `p ∣ 2^n - k` has `orderOf (2 : ZMod p) = 2^n` once `|k| < 2^n` for `k ∉ {-1, 0, 1}`.

### 2.2 [`CyclotomicObstructions.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/CyclotomicObstructions.lean) (12 declarations)
- **Bounded-index outside-support finiteness:** `finite_mem_A_of_bounded_index_outside_support` generalizes Phase 3's index-`1` barrier to any fixed upper bound `≤ C` on `ord_p(2) / gcd(ord_p(2), Q - 1)`.
- **Repaired informal obstructions:** `exponential_factor_small_remainder_obstruction` (`(2^u ± 1) ∤ 2^n - k` when `|k| + 1 < 2^(u - 1)`), `mersenne_fermat_multiple_not_mem_A`, `finite_odd_of_bounded_fraction_order`, and `orderOf_two_pow_sub_lower_bound` (`Ω(n² / log |u|)`).
- **Linear, geometric & monomial period barriers:** `finite_mem_A_of_linear_order_dvd_iff`, `finite_mem_A_of_linear_order_dvd_v2_gcd`, `finite_mem_A_of_geometric_progression` (`M * b^t ∈ A k` finite), `orderOf_two_dvd_oddPart_pow_imp_eq_one`, `oddPart_minFac_dvd_of_orderOf_two_dvd_mul_pow`, `finite_mem_A_of_orderOf_two_dvd_mul_oddPart`, and `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_omegaO_le`.

### 2.3 [`SubclassClassification.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/SubclassClassification.lean) (25 declarations)
- **Order necessary conditions:** `orderOf_k_eq_orderOf_two_div_gcd_of_mem_A`, `orderOf_k_dvd_orderOf_two_of_mem_A`, `finite_mem_A_of_orderOf_k_le`, `finite_mem_A_of_orderOf_two_le`, `finite_mem_A_lt_two_large_order_primes`, `finite_mem_A_lt_two_large_order_two_primes`.
- **Non-coprime boosting & CRT repair:** `non_coprime_two_pow_mul_mem_A_iff`, `non_coprime_odd_prime_pow_mul_mem_A_iff`, `finite_mem_A_of_primeFactors_eq_seed`, `two_stage_crt_repair_compat_iff`, `finite_single_prime_stage2_of_fixed_stage1`.
- **Domain classification & `{3, 6}` exclusions:** `mem_A_omegaO_eq_zero_iff`, `three_not_dvd_mem_A_of_mod_six_eq_one`, `six_not_dvd_mem_A_of_mod_six_eq_two`, `A_inter_omegaO_eq_one_empty_iff`, `A_inter_omegaO_eq_one_empty_remaining_iff`.
- **Transfers & two-prime existence:** `even_base_unified_power_transfer_mem_A`/`infinite`, `even_base_two_pow_transfer_mem_A`/`infinite`, `even_or_odd_power_transfer_mem_A`/`infinite`, `odd_prime_pow_transfer_mem_A`, `even_ne_zero_exists_two_gt_one_mem_A`, and `mod_six_eq_five_exists_two_gt_one_mem_A`.
