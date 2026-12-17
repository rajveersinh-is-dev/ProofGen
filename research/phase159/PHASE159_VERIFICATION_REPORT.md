# Phase 159 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `d29c769` plus uncommitted
Phase 159 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9182 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase159/computational/axiom_audit_phase159.txt`
- **Audited declarations:** `20607` (`20593` + `14` Phase 159 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase159MertensRate2.lean`: **0 code hits**.

## 4. Computational verification

- `phase159_verify_suite.py`: exit 0 PASS (20 checks; chains to
  Phase 158 suite, thence to Phase 17).

## 5. Lean changes

- `Phase159MertensRate2.lean` (new file, 14 theorems; headlines
  `mertensReal_abs_le_contourErr159`,
  `exists_contourErr159_le_div_log_rpow`,
  `exists_mertensReal_abs_le_div_log_rpow`).
- `Main.lean`: import + documentation item 164.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +14 entries.

## 6. Honest scope

Conditional rate under named hypotheses; unconditional inputs
remain (Phase 160+).
