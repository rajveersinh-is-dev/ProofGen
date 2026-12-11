# Phase 158 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `091d166` plus uncommitted
Phase 158 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9180 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase158/computational/axiom_audit_phase158.txt`
- **Audited declarations:** `20593` (`20585` + `8` Phase 158 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase158SharpWidth.lean`: **0 code hits**.

## 4. Computational verification

- `phase158_verify_suite.py`: exit 0 PASS (14 checks; chains to
  Phase 157 suite, thence to Phase 17).

## 5. Lean changes

- `Phase158SharpWidth.lean` (new file, 8 theorems; headlines
  `exists_norm_riemannZeta_le_rpow_interp01_v2`,
  `exists_norm_deriv_riemannZeta_le_interp01_v2`,
  `exists_riemannZeta_ne_zero_interp01_v2`).
- `Main.lean`: import + documentation item 163.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +8 entries.

## 6. Honest scope

Width exponent β=5/8<1 proved; Mertens rate still conditional
(Phase 159).
