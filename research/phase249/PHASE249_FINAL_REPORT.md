# Phase 249 — Final Report (retrospective record)

> **Retrospective record, created 2026-12-18** during the repository hygiene pass: no contemporaneous six-report suite (BASELINE/FINAL/VERIFICATION/NOVELTY/RECURSION_LEDGER/UNRESOLVED_OBLIGATIONS) was produced for this phase at the time. This file is compiled strictly from the git history and the tracked Lean module list at that point; no verification numbers are reconstructed beyond what the cited commit messages themselves record. For phases from 180 onward the programme's accepted record pattern was a FINAL_REPORT only (see `research/README.md`).

## Lean modules (tracked at HEAD)

- [`Phase249Base2Instances.lean`](../../ProofGen/Erdos479/Phase249Base2Instances.lean)
- [`Phase249EquivalentRefute.lean`](../../ProofGen/Erdos479/Phase249EquivalentRefute.lean)
- [`Phase249KummerTwo.lean`](../../ProofGen/Erdos479/Phase249KummerTwo.lean)
- [`Phase249MasterRewire.lean`](../../ProofGen/Erdos479/Phase249MasterRewire.lean)
- [`Phase249Mersenne.lean`](../../ProofGen/Erdos479/Phase249Mersenne.lean)
- [`Phase249OrbitCheap.lean`](../../ProofGen/Erdos479/Phase249OrbitCheap.lean)
- [`Phase249RectangleShift.lean`](../../ProofGen/Erdos479/Phase249RectangleShift.lean)
- [`Phase249SectorTwo.lean`](../../ProofGen/Erdos479/Phase249SectorTwo.lean)
- [`Phase249SignedSquare.lean`](../../ProofGen/Erdos479/Phase249SignedSquare.lean)
- [`Phase249TypeIIL2.lean`](../../ProofGen/Erdos479/Phase249TypeIIL2.lean)

## Commits mentioning this phase (git log, newest first)

- `069c40618` Erdos479 Phase 249 (wave 7): base-2 Kummer orbit 2D decomposition, sector/PPow instances; commit the imported Phase218 box modules (SubQ)
- `84835a456` Erdos479 Phase 249 (wave 6): masters rewired to the exact AP input, base-2 sector chain, sixth-power refutations propagated (SubQ)
- `04302f196` Erdos479 Phase 249 (wave 5): orbit O1-O4 all proved (sixth-power refutations), signed square bridge, Type II mean square, Mersenne normal forms (SubQ)
- `fb1a846bc` Erdos479 Phase 249: psiRate173 UNCONDITIONAL - zero-free rectangle shift identity proved (SubQ)

## Scope note

This record does not by itself claim a solution of Erdős 479. Consult the listed Lean modules for the exact statements proved and any named hypotheses; the programme-level state (what is unconditional, what remains conditional/open) is tracked in `../../erdos-479-research/STATUS.md` and the root `README.md`.
