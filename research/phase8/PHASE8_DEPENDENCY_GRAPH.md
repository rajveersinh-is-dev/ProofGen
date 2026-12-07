# Phase 8 — Formal Dependency Graph (`ProofGen/Erdos479`)

All formalized Phase 8 modules import cleanly down to the unmodified foundational statement in [Statement.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Statement.lean) and are wired into [Main.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Main.lean), [ProofGen.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen.lean), and [AxiomAudit.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/formal/AxiomAudit.lean).

```mermaid
flowchart TD
    Stmt["Statement.lean\n(solutionSet, A, Erdos479Statement, mem_A_one_iff)"]
    Spec["SpecialCases.lean\n(k = 0, -1, 2^i, -2^i infinite; k = 1 finite)"]
    Order["OrderLiftingAndShift.lean\n(Λ, U, X = outsideOrderIndex, W_k*)"]
    Trans["TransferAndMultiplicity.lean\n(exact_power_transfer_mem_A_iff, density-1 >= 2)"]
    P6Gap["Phase6PrimePowerGap.lean\n(finite_neg_power_transfer_domain, mod6=5 3^r)"]
    P6Lift["Phase6LiftingDichotomy.lean\n(infinite_A_iff_unbounded_outsideOrderIndex)"]
    Bridge["BridgeLiftingTransfer.lean\n(W* monotonicity, boost step bounds)"]
    TrackF["TrackFAnalyticDynamics.lean\n(trackF_pair_mem_A, TrackFPairHypothesis, TrackFGoodStep)"]
    P7Gap["Phase7PrimePowerGap.lean\n(gap_four_way_classification, quad_chain, even_order)"]
    P7TE["Phase7UnboundedLiftAndTrackE.lean\n(legendre_2k, orderOf_k_dvd_X, carmichael_alignment)"]
    P7Mono["Phase7MonomialAndAlignment.lean\n(excessChain, odd_k_NAPUnbounded_iff_infinite, k=-2)"]

    P8Trans["Phase8TransferGraph.lean (16 theorems)\n(odd_order_power_transfer_*, forces_mod6=5,\nodd_universal_obstruction, 3-base obstruction,\neven_universal_iff, even_mul_closed, gap_iff,\nneg_ninety_one_pow_657, fifty_three_pow_5414031)"]
    P8Seed["Phase8SeedAndObstructions.lean (14 theorems)\n(preseed_cofactor, finite_mul_prime_pow_X_le,\neven_mem_A_two, anchored_reciprocal_two,\ndead_ends, reciprocal_order_eq, legendre_iff,\nexists_aligned_s_iff_mem_A, padic_cap, A21 witness)"]

    Main["Main.lean & ProofGen.lean\n(erdos_479_known_infinite, Phase 1–8 barrel)"]
    Audit["AxiomAudit.lean\n(standard axioms only)"]
    Open["OPEN: ∃ k₀ ∈ K_remaining, (A(k₀)).Infinite\n(and full Erdos479Canonical)"]

    Stmt --> Spec
    Stmt --> TrackF
    Spec --> Order
    Order --> Trans
    Order --> P6Lift
    Trans --> P6Gap
    Trans --> Bridge
    P6Lift --> Bridge
    P6Gap --> P7Gap
    P6Lift --> P7TE
    TrackF --> P7TE
    P7TE --> P7Mono
    P7Gap --> P8Trans
    Bridge --> P8Trans
    P7TE --> P8Seed
    P7Mono --> P8Seed
    TrackF --> P8Seed
    P8Trans --> Main
    P8Seed --> Main
    Main --> Audit
    Main -. "blocked by non-cyclotomic prime supply" .-> Open
```

## Module Theorem Distribution (Phase 8 Additions)

- [Phase8TransferGraph.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase8TransferGraph.lean) (**16 public theorems**):
  - Sharp odd-base order transfer & separations: `odd_order_power_transfer_mem_A`, `odd_order_power_transfer_infinite`, `mod_six_eq_five_order_power_transfer_infinite`, `odd_order_power_transfer_iff_forall_odd`, `neg_ninety_one_pow_657_infinite`, `fifty_three_pow_5414031_infinite`.
  - Odd-base scope & `c = 3` obstructions: `odd_order_power_transfer_forces_mod_six_eq_five`, `odd_universal_transfer_obstruction`, `three_base_no_nontrivial_power_transfer`.
  - Even-base saturation, closure, & gap transfer: `even_universal_power_transfer_iff`, `even_order_power_transfer_forces_even_m`, `even_order_power_transfer_mul_closed`, `gap_prime_power_transfer_iff`, `gap_prime_pow_two_mem_A`, `fifteen_mem_A_two_add_three_pow`, `fifteen_mem_A_two_sub_three_pow`.
- [Phase8SeedAndObstructions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase8SeedAndObstructions.lean) (**14 public theorems**):
  - Pre-seed cofactor & prime-adjoining bounds: `preseed_cofactor_orderOf_k_dvd_outsideOrderIndex`, `finite_mem_A_mul_prime_pow_of_outsideOrderIndex_le`, `outsideOrderIndex_mul_prime_eq_lcm`, `dead_end_prime_adjoin_examples`.
  - Anchored reciprocal reduction: `even_mem_A_two`, `anchored_reciprocal_two_implies_infinite`, `gap_twenty_one_second_witness`.
  - Reciprocal order & Legendre criteria: `reciprocal_smaller_prime_orderOf_eq`, `legendre_two_mul_k_eq_one_of_orderOf_eq`, `odd_exp_dvd_prime_iff_orderOf_quot_odd`, `even_mem_A_legendre_k_eq_one`.
  - Carmichael anti-circularity & `p`-adic cap: `finite_carmichael_alignment_fixed_s`, `exists_aligned_s_iff_mem_A`, `padic_teichmuller_prime_pow_cap`.
