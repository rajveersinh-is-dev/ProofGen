# Erdős Problem 479 — Research & Verification Status

- **Conjecture Statement (`ProofGen.Erdos479.Erdos479Statement`)**:
  For every integer $k \ne 1$, $\{n \in \mathbb N_{>0} : n \mid 2^n - k\}$ is infinite.
- **Current Phase**: **Phase 5 Complete (`erdos-479-phase5`)**
- **Mathematical Status**: **PARTIALLY SOLVED — Target `Erdos479Statement` remains OPEN on $K_{\mathrm{remaining}} = \mathbb Z \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$.**

## Verification Snapshot

- **Lean Toolchain**: Lean 4 + Mathlib (`v4.36.0`)
- **Full Build**: `lake build` -> exit code `0`, **`6546` jobs**, zero errors, zero `sorry` warnings
- **Formal Modules**: `20` Lean modules under `ProofGen/Erdos479/` (17 Phase 1–4 + 3 Phase 5: `ReductionAudit.lean`, `OrderLiftingAndShift.lean`, `TransferAndMultiplicity.lean`)
- **Axiom Audit**: `lake env lean erdos-479-research/formal/AxiomAudit.lean` -> exit code `0`, **`159` audited declarations**, depending only on `[propext]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]`
- **Phase 5 Verification Suite**: `python erdos-479-research/research/computations/phase5_scripts/phase5_cycle3_verify.py` -> exit code `0`

## Key Phase 5 Reports & Documentation

- [PHASE5_FINAL_REPORT.md](erdos-479-research/reports/PHASE5_FINAL_REPORT.md) (includes `OpenCode Model Utilization`)
- [PHASE5_PROGRESS_REPORT.md](erdos-479-research/reports/PHASE5_PROGRESS_REPORT.md)
- [theorem_inventory_phase5.md](erdos-479-research/research/phase5/theorem_inventory_phase5.md)
- [open_obligations_phase5.md](erdos-479-research/research/phase5/open_obligations_phase5.md)
- [phase5_referee_reviews.md](erdos-479-research/research/reviews/phase5_referee_reviews.md)
- [dependency_graph.md](erdos-479-research/research/proofs/dependency_graph.md)
- [final_proof_report.md](erdos-479-research/reports/final_proof_report.md) (Phase 4 historical baseline)
