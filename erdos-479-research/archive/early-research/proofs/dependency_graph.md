# Erdős Problem 479 — Verified Proof Dependency Graph (Phases 1–5)

Root target (`Statement.lean`, unchanged):
`Erdos479Statement := ∀ k : ℤ, k ≠ 1 → (solutionSet k).Infinite`

```text
Statement.lean (A, solutionSet, Erdos479Statement)
 ├── LocalObstructions.lean (2^a ∣ n → 2^a ∣ k, prime_mem_A_iff, p ∣ 2^p - k)
 ├── PrimeAdjoining.lean (single coprime prime adjoining)
 ├── SpecialCases.lean (k ∈ {0, -1, 1} ∪ {2^i : i ≥ 1}, 4700063497 ∈ A 3)
 ├── NegTwoPow.lean (k = -2^i infinite for all i ≥ 1)
 ├── StructuralTheorems.lean (finite_mem_A_of_primeFactors_subset, fixed-cofactor barrier)
 ├── BoundedSupport.lean (A_le_one_infinite_iff, two_primes_gt_of_infinite_subset_A)
 ├── MultiPrime.lean (adjoin_coprime_iff, adjoin_squarefree_finset_iff)
 ├── Recurrences.lean (ngai_lam_wong_step, alekseyev_map_mem_A)
 │
 ├── TwoPrimeStructure.lean + MultiPrimeExtensions.lean (Phase 3)
 ├── StructuralBarriers.lean + ClosingReductions.lean (Phase 3 → K_remaining reduction)
 ├── WeakenedReductions.lean (Phase 4 weakened reduction, H_seeded, H_multi_pair, H_analytic_anchored)
 ├── CyclotomicObstructions.lean (Phase 4 order-power / linear-order barriers)
 ├── SubclassClassification.lean (Phase 4 orderOf_k = orderOf_2 / gcd, mod 6 multiplicity, even/odd transfers)
 │
 └── PHASE 5 MODULES:
      ├── ReductionAudit.lean
      │    ├── weakened_disjunction_iff_infinite (audits Phase 4 H_multi_pair tautology)
      │    ├── H_seeded_neg_two_pow & neg_two_pow_chain_two_val_tail
      │    ├── H_fs1_implies_H_seeded (König tree) & H_fs2_implies_infinite
      │    ├── erdos_479_reduced_to_H_alt_or_ExpFamAP (non-tautological replacement)
      │    └── flt_divisor_finset_mem_A_iff & twisted_cyclotomic_mem_iff
      │
      ├── OrderLiftingAndShift.lean
      │    ├── orderOf_k_prime_pow_eq_of_mem_A & odd_prime_pow_dvd_k_pow_orderOf_sub_one (N2)
      │    ├── infinite_imp_unbounded_outsideOrderIndex_or_infinite_wieferichOrderPrimes (N3)
      │    ├── monomial_triangular_order_primeFactors & finite_mem_A_of_forall_prime_orderOf_two_dvd_mul_n (N4)
      │    └── shift_order_dvd_u_pow_bound, finite_ngw_linear_shift_of_not_two_pow,
      │        alekseyev_no_nontrivial_power_cycle, bang_adjoin_index_bound (Group E)
      │
      └── TransferAndMultiplicity.lean
           ├── modEq_pow_prime_pow_from_ge, exact_power_transfer_zero_iff,
           │   exact_power_transfer_mem_A_iff (Group F exact transfer iff)
           ├── density_one_exists_two_gt_one_mem_A (natural density-1 multiplicity ≥ 2)
           └── two_prime_add_prime_pow_mem_A, crt_prime_pair_gap_family_mem_A,
               eighty_five_mem_A_two_add_five_pow, two_hundred_seventeen_mem_A_two_add_seven_pow
```

## Non-Circularity Verification (Phase 5 Audit)
- `weakened_disjunction_iff_infinite` proves `H_multi_pair k ↔ (solutionSet k).Infinite`, showing the Phase 4 disjunction is equivalent to its target.
- `erdos_479_reduced_to_H_alt_or_ExpFamAP` replaces `H_multi_pair` with the genuinely constructive exponential-AP condition `ExpFamAP` and König finite-seed-set condition `H_alt := H_seeded_noncoprime_adjoin ∨ H_fs2`.
- None of `ReductionAudit`, `OrderLiftingAndShift`, `TransferAndMultiplicity` introduces any new axiom (`AxiomAudit.lean`: 159 declarations, standard Lean axioms only).
