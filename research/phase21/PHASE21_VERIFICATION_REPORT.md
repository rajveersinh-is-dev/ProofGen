# Phase 21 — Verification Report

**Date:** 2026-12-08
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `1b954d1` plus uncommitted Phases 10–21
(Phases 10–20 committed this phase; see PHASE21_FINAL_REPORT §4).

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8318 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase21/computational/axiom_audit_phase21.txt`
- **Audited declarations:** `466` (`463` pre-Phase-21 + `3` Phase 21 entries).
- **Non-standard axioms:** `0`.
- Phase 21 entries on `[propext, Classical.choice, Quot.sound]`:
  `errFour_le_totient_mul_mainTermFour` and the two complete-chain theorems.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan: **0 code hits** (one known prose mention, `SpecialCases.lean:9`).

## 4. Computational verification

- **Command:** `python research/phase21/computational/phase21_verify_suite.py`
- **Exit code:** `0`, `PASS` (**11 records, 0 failures**; chains Phase 20→17).
- S2/S3 computational artifacts under `research/phase21/computational/`
  (base-2 routes search; equidistribution proxy experiment) are reported in
  the final report with their own scopes.

## 5. Lean changes

- `Phase21ErrorBridge.lean` (new): per-prime error barrier + two complete
  conditional chain theorems.
- `Main.lean`, `ProofGen.lean`: import wiring + documentation item 31.
- `AxiomAudit.lean`: +3 entries.

## 6. Honest scope

All three analytic inputs in the chain theorems are hypotheses. The error
clause is not proved; base-2 non-smoothness is not proved. See
`PHASE21_FINAL_REPORT.md`.
