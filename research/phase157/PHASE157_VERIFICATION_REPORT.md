# Phase 157 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `59fa4a9` plus uncommitted
Phase 157 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9178 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase157/computational/axiom_audit_phase157.txt`
- **Audited declarations:** `20585` (`20565` + `20` Phase 157 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase157MertensRate.lean`: **0 code hits**.

## 4. Computational verification

- `phase157_verify_suite.py`: exit 0 PASS (26 checks; chains to
  Phase 156 suite, thence to Phase 17).

## 5. Lean changes

- `Phase157MertensRate.lean` (new file, 20 theorems; headlines
  `mertensReal_abs_le_contourErr157`, `contourErr157_ge`).
- `Main.lean`: import + documentation item 162.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +20 entries.

## 6. Honest scope

Conditional assembly + proved obstruction; no Mertens rate.
