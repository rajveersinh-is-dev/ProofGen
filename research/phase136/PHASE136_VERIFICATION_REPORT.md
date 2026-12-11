# Phase 136 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `60d5667` plus uncommitted
Phase 136 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9046 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase136/computational/axiom_audit_phase136.txt`
- **Audited declarations:** `19780` (`19771` + `9` Phase 136 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase136TypeII.lean`: **0 code hits**.

## 4. Computational verification

- `phase136_verify_suite.py`: exit 0 PASS (15 checks; chains to
  Phase 135 suite, thence to Phase 17).

## 5. Lean changes

- `Phase136TypeII.lean` (new file, 9 theorems; headlines
  `typeII_box_mean_le`, `typeII_dyadic_mean_le_of_sq_le`).
- `Main.lean`: import + documentation item 141.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +9 entries.

## 6. Honest scope

Subrange Type-II only; central BV regime open. No discharge.
