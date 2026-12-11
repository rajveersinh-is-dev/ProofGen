# Phase 175 — Verification Report

**Date:** 2026-12-12
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `1cbaf73` plus uncommitted
Phase 175 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9216 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase175/computational/axiom_audit_phase175.txt`
- **Audited declarations:** `20915` (`20902` + `13` Phase 175 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase175PiPsi.lean`: **0 code hits**
  (one docstring mention).

## 4. Computational verification

- `phase175_verify_suite.py`: exit 0 PASS (19 checks; chains to
  Phase 174 suite, thence to Phase 17).

## 5. Lean changes

- `Phase175PiPsi.lean` (new file, 13 theorems; headlines
  `piAP_eq_thetaAP_div_log_add_integral175`,
  `psiAP_eq_thetaAP_add_ppCorr175`,
  `ppCorr175_le_sqrt_mul_log`).
- `Main.lean`: import + documentation item 180.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +13 entries.

## 6. Honest scope

Components only (tier C+); two-sided conversion open.
