# Phase 162 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `7e4aaad` plus uncommitted
Phase 162 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9188 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase162/computational/axiom_audit_phase162.txt`
- **Audited declarations:** `20639` (`20628` + `11` Phase 162 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase162SmallIm.lean`: **0 code hits**.

## 4. Computational verification

- `phase162_verify_suite.py`: exit 0 PASS (17 checks; chains to
  Phase 161 suite, thence to Phase 17).

## 5. Lean changes

- `Phase162SmallIm.lean` (new file, 11 theorems; headlines
  `exists_T0_smallIm_rectangle_bound`,
  `exists_mertensReal_abs_le_div_log_rpow_v3_of_perron`).
- `Main.lean`: import + documentation item 167.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +11 entries.

## 6. Honest scope

Rate under PerronHyp157 only; Perron discharge open (Phase 163).
