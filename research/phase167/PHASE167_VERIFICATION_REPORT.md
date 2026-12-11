# Phase 167 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `727c20f` plus uncommitted
Phase 167 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9198 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase167/computational/axiom_audit_phase167.txt`
- **Audited declarations:** `20770` (`20745` + `25` Phase 167 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase167SecondMoment.lean`: **0 code hits**.

## 4. Computational verification

- `phase167_verify_suite.py`: exit 0 PASS (31 checks; chains to
  Phase 166 suite, thence to Phase 17).

## 5. Lean changes

- `Phase167SecondMoment.lean` (new file, 25 theorems; headlines
  `not_secondMomentHypFour_of_eventually_forall_good167`,
  `correctedSecondMomentBoundFour_proved167`,
  `weightedCharSecondMomentFour_le167`).
- `Main.lean`: import + documentation item 172 (correction record).
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +25 entries.

## 6. Honest scope

SecondMomentHypFour refuted in good regime; corrected bound
proved; SignedEquid open.
