# Phase 7 — Dependency Graph

All verified Phase 1–7 Lean modules compile down cleanly to the untouched target conjecture in [Statement.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Statement.lean) and export through [Main.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Main.lean) and [ProofGen.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen.lean).

```mermaid
flowchart TD
  Stmt["Statement.lean<br/>(A(k), solutionSet k, Erdos479Statement) [PROVED/BASE]"] --> Spec["SpecialCases.lean & NegTwoPow.lean<br/>(k in {0, -1} union {±2^i}) [PROVED]"]
  Stmt --> P345["Phases 2–5 Modules<br/>(ClosingReductions, SubclassClassification,<br/>ReductionAudit [REPAIRED], OrderLiftingAndShift,<br/>TransferAndMultiplicity) [PROVED]"]
  Stmt --> TrackF["TrackFAnalyticDynamics.lean [PROVED/WIRED]<br/>(T_k orbit, TrackFPairHypothesis)"]

  P345 --> P6["Phase 6 Modules<br/>(Phase6LiftingDichotomy, Phase6PrimePowerGap,<br/>Phase6MonomialAndAlignment) [PROVED]"]
  P345 --> Bridge["BridgeLiftingTransfer.lean [REPAIRED/WIRED]"]

  P6 --> P7A["Phase7UnboundedLiftAndTrackE.lean [PROVED]<br/>(legendre_two_mul_k_*, orderOf_k_dvd_outsideOrderIndex,<br/>carmichael_alignment_mem_A)"]
  TrackF --> P7A
  P6 --> P7B["Phase7PrimePowerGap.lean [PROVED]<br/>(gap_coprime_six_mem_A, gap_four_way_classification,<br/>three_sols_*_mod_144/592, mod_six_eq_five_pow_quad_chain_*,<br/>even_order_power_transfer_*, finite_neg_power_transfer_domain)"]
  P6 --> P7C["Phase7MonomialAndAlignment.lean [PROVED]<br/>(excessEdge_lt_and_dvd_outsideOrderIndex,<br/>excessChain_length_bound_of_mem_A,<br/>odd_k_NAPUnbounded_iff_infinite, not_NAPUnbounded_neg_two)"]

  P7A --> Main["Main.lean & ProofGen.lean [PROVED: 242 audited decls]"]
  P7B --> Main
  P7C --> Main
  Bridge --> Main

  Unres1["UNRESOLVED: Construct B < X(n) for fixed k in K_remaining"] -.-> Target["Erdos479Statement (OPEN on K_remaining)"]
  Unres2["UNRESOLVED: TrackFPairHypothesis / RecurrenceAlign / ExpFamSeq on K_remaining"] -.-> Target
  Spec --> Target
```

## Legend & Classification
- **Solid nodes (`[PROVED]`)**: Machine-verified in Lean 4 + Mathlib (`v4.36.0`), `lake build` (`6,562` jobs, exit `0`), `AxiomAudit.lean` (`242` theorems, foundational axioms only).
- **Dashed nodes (`UNRESOLVED`)**: Unproved mathematical obligations required to close `Erdos479Statement` on $K_{\mathrm{remaining}}$.
