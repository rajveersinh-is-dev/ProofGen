# Phase 161 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `ca52c1f` plus uncommitted
Phase 161 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9186 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase161/computational/axiom_audit_phase161.txt`
- **Audited declarations:** `20628` (`20618` + `10` Phase 161 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase161MertensRate3.lean`: **0 code hits**.

## 4. Computational verification

- `phase161_verify_suite.py`: exit 0 PASS (16 checks; chains to
  Phase 160 suite, thence to Phase 17).

## 5. Lean changes

- `Phase161MertensRate3.lean` (new file, 10 theorems; headlines
  `mertensReal_abs_le_contourErr161`,
  `exists_mertensReal_abs_le_div_log_rpow_v2_of_perron`).
- `Main.lean`: import + documentation item 166.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +10 entries.

## 6. Honest scope

Rate under PerronHyp157 + SmallImInvBoundHyp160 (tier B).
