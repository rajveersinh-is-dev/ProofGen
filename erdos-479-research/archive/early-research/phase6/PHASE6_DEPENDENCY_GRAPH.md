# Phase 6 Dependency Graph (Phases 1–6 Formalized Architecture)

All verified modules import down cleanly to the untouched target conjecture in [Statement.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Statement.lean) and export through [Main.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Main.lean) and [ProofGen.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen.lean).

```mermaid
flowchart TD
  Statement["Statement.lean<br/>(A(k), solutionSet k, Erdos479Statement)"] --> SpecialCases["SpecialCases.lean<br/>(k in {0, -1} union {±2^i})"]
  Statement --> Barriers["Barriers & PrimeAdjoining<br/>(finite support, fixed cofactor)"]
  Barriers --> Phase3["Phase 3 Modules<br/>(TwoPrimeStructure, MultiPrimeExtensions, StructuralBarriers, ClosingReductions)"]
  Phase3 --> Phase4["Phase 4 Modules<br/>(WeakenedReductions, CyclotomicObstructions, SubclassClassification)"]
  Phase4 --> RedAudit["ReductionAudit.lean<br/>(erdos_479_reduced_to_H_alt_or_ExpFamAP, FLT, twisted cyclotomic)"]
  Phase4 --> OrdShift["OrderLiftingAndShift.lean<br/>(orderOf_k_prime_pow_eq_of_mem_A, Phase 5 Lifting Dichotomy, NGW)"]
  Phase4 --> TransMult["TransferAndMultiplicity.lean<br/>(exact_power_transfer_mem_A_iff, density_one_exists_two_gt_one_mem_A)"]

  OrdShift --> P6Lifting["Phase6LiftingDichotomy.lean<br/>(orderOf_k_mod_oddPart_eq_outsideOrderIndex,<br/>infinite_A_iff_unbounded_outsideOrderIndex,<br/>orderOf_two_mod_prime_pow,<br/>wieferichOrderPrimes_487_mem_and_not_dvd_mem_A_ten)"]
  TransMult --> P6Gap["Phase6PrimePowerGap.lean<br/>(gap_iff_abs_two_sub_eq_prime_pow_ge_five,<br/>exists_three_gt_one_mem_A_of_*,<br/>odd_prime_pow_mem_A_iff,<br/>exact_neg_power_transfer_mem_A_iff,<br/>mod_six_eq_five_pow_three_pow_infinite)"]

  P6Lifting --> P6Mono["Phase6MonomialAndAlignment.lean<br/>(padicVal_two_pow_sub_k_dvd_of_mem_A,<br/>finite_mem_A_of_orderOf_two_dvd_mul_pow_of_excessChainBound_le,<br/>GoodPrimeStep / GoodBlockStep,<br/>bare_NAP_of_odd_mem_A, NAPUnbounded, RecurrenceAlign)"]
  P6Gap --> P6Mono
  RedAudit --> P6Mono

  P6Lifting --> Main["Main.lean & ProofGen.lean<br/>(193 audited declarations)"]
  P6Gap --> Main
  P6Mono --> Main
```

## Module Dependency Edges Added in Phase 6
1. **`Phase6LiftingDichotomy.lean`** imports `OrderLiftingAndShift` and `TransferAndMultiplicity`, collapsing `infinite_imp_unbounded_outsideOrderIndex_or_infinite_wieferichOrderPrimes` into the equivalence `infinite_A_iff_unbounded_outsideOrderIndex`, proving the `487 ∈ W_{10}^*` non-membership counterexample, and establishing LTE order lifting, exponent caps, and parity exclusions.
2. **`Phase6PrimePowerGap.lean`** imports `TransferAndMultiplicity` and `SubclassClassification`, proving the exact `p ≥ 5` gap classification, strengthening density-1 multiplicity to `≥ 3` nontrivial solutions (`> 1`), adding `k ≡ 1 (mod 6)` prime-power-gap families (`85`, `365`, `133`), and proving negative power-transfer & unconditional `3^r` infinitude transfer for `c ≡ 5 (mod 6)`.
3. **`Phase6MonomialAndAlignment.lean`** imports `Phase6LiftingDichotomy`, `Phase6PrimePowerGap`, and `ReductionAudit`, unifying Track F (`padicVal_two_pow_sub_k_dvd_of_mem_A`, `GoodPrimeStep`, `GoodBlockStep`), Track C (`finite_mem_A_of_orderOf_two_dvd_mul_pow_of_excessChainBound_le` for all `d : ℕ`), and Track D (`bare_NAP_of_odd_mem_A`, `ExpFamAP_implies_NAPUnbounded`, `NAPUnbounded_implies_infinite`, `RecurrenceAlign_implies_infinite`).
4. **`Main.lean` & `ProofGen.lean`** publicly export all three Phase 6 modules alongside all Phase 1–5 modules; **`AxiomAudit.lean`** checks all **193** theorems (`159` baseline + `34` Phase 6).
