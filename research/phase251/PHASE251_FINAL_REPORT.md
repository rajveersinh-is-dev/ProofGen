# Phase 251 — Final Report (retrospective record)

> **Retrospective record, created 2026-12-18** during the repository hygiene pass: no contemporaneous six-report suite (BASELINE/FINAL/VERIFICATION/NOVELTY/RECURSION_LEDGER/UNRESOLVED_OBLIGATIONS) was produced for this phase at the time. This file is compiled strictly from the git history and the tracked Lean module list at that point; no verification numbers are reconstructed beyond what the cited commit messages themselves record. For phases from 180 onward the programme's accepted record pattern was a FINAL_REPORT only (see `research/README.md`).

## Lean modules (tracked at HEAD)

- [`Phase251ChiStripLower.lean`](../../ProofGen/Erdos479/Phase251ChiStripLower.lean)
- [`Phase251GeoConstMargin.lean`](../../ProofGen/Erdos479/Phase251GeoConstMargin.lean)
- [`Phase251M4Edge.lean`](../../ProofGen/Erdos479/Phase251M4Edge.lean)
- [`Phase251SignedFour.lean`](../../ProofGen/Erdos479/Phase251SignedFour.lean)
- [`Phase251WithinMin.lean`](../../ProofGen/Erdos479/Phase251WithinMin.lean)

## Commits mentioning this phase (git log, newest first)

- `b10f2c3b2` Erdos479 Phase 251 (wave 8): GeoConst margin at 4, M4 vertical edge L1, chi strip-lower chain (SubQ)
- `4d25514c5` Erdos479 Phase 251: within-part twist minimum + exact excess form; k=4 signed reduction to one threshold (Bang half and main divergence unconditional) (SubQ)

## Scope note

This record does not by itself claim a solution of Erdős 479. Consult the listed Lean modules for the exact statements proved and any named hypotheses; the programme-level state (what is unconditional, what remains conditional/open) is tracked in `../../erdos-479-research/STATUS.md` and the root `README.md`.
