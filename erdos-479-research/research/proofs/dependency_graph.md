# Theorem Dependency Graph — `ProofGen.Erdos479`

```mermaid
flowchart TD
    ST["Statement.lean<br/>(solutionSet, A, Erdos479Statement, mem_A_one_iff)"]
    PA["PrimeAdjoining.lean<br/>(adjoin_coprime_of_dvd, adjoin_prime_of_dvd)"]
    LO["LocalObstructions.lean<br/>(odd_of_mem_A_of_odd, two_pow_dvd_k_of_mem_A,<br/>not_dvd_of_mem_A_of_odd_prime_dvd_k, exists_gt_one_mem_A)"]
    SC["SpecialCases.lean<br/>(erdos_479_zero, erdos_479_two,<br/>erdos_479_neg_one, erdos_479_two_pow)"]
    NT["NegTwoPow.lean<br/>(exists_prime_orderOf_two_eq,<br/>erdos_479_neg_two_pow)"]
    TH["StructuralTheorems.lean<br/>(odd_prime_pow_dvd_k_pow_pred_sub_one,<br/>finite_mem_A_of_primeFactors_subset,<br/>finite_fixed_cofactor_prime_of_not_two_pow)"]
    MN["Main.lean<br/>(erdos_479_known_infinite, erdos_479_non_trivial,<br/>erdos_479_finite_support_barrier, erdos_479_fixed_cofactor_barrier)"]

    ST --> PA
    ST --> LO
    ST --> NT
    LO --> SC
    LO --> TH
    PA --> MN
    LO --> MN
    SC --> MN
    NT --> MN
    TH --> MN
```
