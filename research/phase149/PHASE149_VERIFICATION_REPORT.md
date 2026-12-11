# Phase 149 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `4a41535` plus uncommitted
Phase 149 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9144 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase149/computational/axiom_audit_phase149.txt`
- **Audited declarations:** `20451` (`20392` + `59` Phase 149 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase149Mertens.lean`: **0 code hits**.

## 4. Computational verification

- `phase149_verify_suite.py`: exit 0 PASS (65 checks; chains to
  Phase 148 suite, thence to Phase 17).

## 5. Lean changes

- `Phase149Mertens.lean` (new file, 59 theorems; headlines
  `tendsto_mertensReal_div_atTop`, `mertensReal_abs_le_epsilon`,
  `typeII_central_bound_epsilon_merged`).
- `Main.lean`: import + documentation item 154.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +59 entries.

## 6. Honest scope

Mertens o(x) proved; ε-Type-II with Q·logQ coefficient loss; quantitative rate open.
