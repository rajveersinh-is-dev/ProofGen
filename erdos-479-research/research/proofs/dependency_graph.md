# Theorem Dependency Graph — `ProofGen.Erdos479` (Phase 3)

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
    TPS["TwoPrimeStructure.lean<br/>(A_two_pow_two_pow_omegaO_eq_two,<br/>finite_mem_A_of_order_aligned_outside_support,<br/>finite_two_pow_equal_order_odd_primes)"]
    MPE["MultiPrimeExtensions.lean<br/>(odd_prime_pow_dvd_two_pow_mul_sub_iff, adjoin_composite_odd_iff,<br/>pow_modEq_self_mem_A_iff_orderOf,<br/>unbounded_orderOf_k_mod_oddPart_of_infinite, H_adjoin_implies_infinite)"]
    SB["StructuralBarriers.lean<br/>(two_adic_descent_neg_two_pow_empty, gcd_orderOf_dvd_of_mem_A_*pow,<br/>finite_mem_A_of_linear_order_dvd, finite_mem_A_of_bounded_order_exponent)"]
    CR["ClosingReductions.lean<br/>(adjoin_two_primes_iff, H_pair_implies_infinite,<br/>erdos_479_reduced_to_remaining)"]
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
    CR --> MN
    RC --> MN
```
