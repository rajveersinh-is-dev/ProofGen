# Phase 163 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `0842bfd` plus uncommitted
Phase 163 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9190 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase163/computational/axiom_audit_phase163.txt`
- **Audited declarations:** `20705` (`20639` + `66` Phase 163 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase163Perron.lean`: **0 code hits**.

## 4. Computational verification

- `phase163_verify_suite.py`: exit 0 PASS (72 checks; chains to
  Phase 162 suite, thence to Phase 17).

## 5. Lean changes

- `Phase163Perron.lean` (new file, 66 theorems; headlines
  `perron_corrected163`, `not_perronHyp157`,
  `exists_mertensReal_abs_le_div_log_rpow_v3_corrected163`).
- `Main.lean`: import + documentation item 168 (correction record).
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +66 entries.

## 6. Honest scope

PerronHyp157 refuted as stated; corrected Perron + unconditional
Mertens rate proved. Phase 162 Perron headline vacuous.
