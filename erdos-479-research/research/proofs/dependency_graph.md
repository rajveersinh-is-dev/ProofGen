# Theorem Dependency Graph — `ProofGen.Erdos479` (Phase 4)

```mermaid
flowchart TD
    ST["Statement.lean<br/>(Erdos479Statement, A, mem_A_one_iff)"]
    PA["PrimeAdjoining.lean<br/>(adjoin_coprime_of_dvd, adjoin_prime_of_dvd)"]
    LO["LocalObstructions.lean<br/>(odd_of_mem_A_of_odd, two_pow_dvd_k_of_mem_A,<br/>not_dvd_of_mem_A_of_odd_prime_dvd_k, exists_gt_one_mem_A)"]
    SC["SpecialCases.lean<br/>(erdos_479_zero, erdos_479_two,<br/>erdos_479_neg_one, erdos_479_two_pow)"]
    NT["NegTwoPow.lean<br/>(erdos_479_neg_two_pow)"]
    TH["StructuralTheorems.lean<br/>(odd_prime_pow_dvd_k_pow_pred_sub_one,<br/>finite_mem_A_of_primeFactors_subset)"]
    BS["BoundedSupport.lean<br/>(A_le_one_infinite_iff, A_neg_one_omegaO_eq_infinite,<br/>exists_aurifeuillean_primes_gt, A_two_omegaO_eq_two_infinite,<br/>finite_mem_A_of_primeFactors_sdiff_card_le_one)"]
    MP["MultiPrime.lean<br/>(adjoin_coprime_iff, adjoin_squarefree_finset_iff,<br/>bypass_ten_witness, bypass_twelve_witness)"]
    RC["Recurrences.lean<br/>(ngai_lam_wong_step, alekseyev_map_mem_A)"]
    TPS["TwoPrimeStructure.lean<br/>(A_two_pow_two_pow_omegaO_eq_two, insideCofactor_le_max,<br/>finite_mem_A_of_order_aligned_outside_support)"]
    MPE["MultiPrimeExtensions.lean<br/>(odd_prime_pow_dvd_two_pow_mul_sub_iff, adjoin_composite_odd_iff,<br/>pow_modEq_self_mem_A_iff_orderOf,<br/>unbounded_orderOf_k_mod_oddPart_of_infinite, H_adjoin_implies_infinite)"]
    SB["StructuralBarriers.lean<br/>(two_adic_descent_neg_two_pow_empty, gcd_orderOf_dvd_of_mem_A_*pow,<br/>finite_mem_A_of_linear_order_dvd, finite_mem_A_of_bounded_order_exponent)"]
    CR["ClosingReductions.lean<br/>(adjoin_two_primes_iff, H_pair_implies_infinite,<br/>erdos_479_reduced_to_remaining)"]
    WR["WeakenedReductions.lean (Phase 4)<br/>(not_H_adjoin_*, not_T3_of_two_pow_gt_natAbs,<br/>H_seeded_noncoprime_adjoin, H_multi_pair, H_analytic_anchored,<br/>erdos_479_reduced_to_weakened)"]
    CO["CyclotomicObstructions.lean (Phase 4)<br/>(finite_mem_A_of_bounded_index_outside_support,<br/>exponential_factor_*, finite_odd_of_bounded_fraction_order,<br/>finite_mem_A_of_linear_order_dvd_iff, orderOf_two_dvd_*_pow)"]
    SUB["SubclassClassification.lean (Phase 4)<br/>(orderOf_k_eq_orderOf_two_div_gcd_of_mem_A,<br/>finite_mem_A_lt_two_large_order_*, non_coprime_*,<br/>two_stage_crt_repair_compat_iff, A_inter_omegaO_eq_one_empty_iff,<br/>even_base_unified_power_transfer_infinite)"]
    MN["Main.lean<br/>(Unified Barrel & Export)"]

    ST --> PA
    ST --> LO
    ST --> NT
    ST --> RC
    LO --> SC
    LO --> TH
    PA --> MP
    TH --> BS
    BS --> TPS
    MP --> MPE
    TH --> MPE
    TPS --> SB
    MPE --> SB
    TPS --> CR
    MPE --> CR
    SB --> CR
    SC --> CR
    NT --> CR
    CR --> WR
    SC --> WR
    NT --> WR
    TPS --> CO
    MPE --> CO
    SB --> CO
    SC --> CO
    NT --> CO
    TPS --> SUB
    MPE --> SUB
    SB --> SUB
    WR --> SUB
    WR --> MN
    CO --> MN
    SUB --> MN
    RC --> MN
```
