# Phase 250 — Final Report (retrospective record)

> **Retrospective record, created 2026-12-18** during the repository hygiene pass: no contemporaneous six-report suite (BASELINE/FINAL/VERIFICATION/NOVELTY/RECURSION_LEDGER/UNRESOLVED_OBLIGATIONS) was produced for this phase at the time. This file is compiled strictly from the git history and the tracked Lean module list at that point; no verification numbers are reconstructed beyond what the cited commit messages themselves record. For phases from 180 onward the programme's accepted record pattern was a FINAL_REPORT only (see `research/README.md`).

## Lean modules (tracked at HEAD)

- [`Phase250Base2ExcBound.lean`](../../ProofGen/Erdos479/Phase250Base2ExcBound.lean)
- [`Phase250Kummer2DR3.lean`](../../ProofGen/Erdos479/Phase250Kummer2DR3.lean)
- [`Phase250Orbit1D.lean`](../../ProofGen/Erdos479/Phase250Orbit1D.lean)
- [`Phase250TypeIIL2Collapse.lean`](../../ProofGen/Erdos479/Phase250TypeIIL2Collapse.lean)

## Commits mentioning this phase (git log, newest first)

- `037371ea2` Erdos479 Phase 250b: base-2 discriminant support and UniformExcBoundTwo proved (SubQ)
- `af97357a3` Erdos479 Phase 250: exact 2-D Kummer expansion (R3), Type II collapse to psi mean square + BV from AP second moment / max majority (SubQ)

## Scope note

This record does not by itself claim a solution of Erdős 479. Consult the listed Lean modules for the exact statements proved and any named hypotheses; the programme-level state (what is unconditional, what remains conditional/open) is tracked in `../../erdos-479-research/STATUS.md` and the root `README.md`.
