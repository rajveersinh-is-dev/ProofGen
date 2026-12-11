# Phase 165 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `edc54fd` plus uncommitted
Phase 165 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9194 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase165/computational/axiom_audit_phase165.txt`
- **Audited declarations:** `20731` (`20712` + `19` Phase 165 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase165PsiMean.lean`: **0 code hits**.

## 4. Computational verification

- `phase165_verify_suite.py`: exit 0 PASS (25 checks; chains to
  Phase 164 suite, thence to Phase 17).

## 5. Lean changes

- `Phase165PsiMean.lean` (new file, 19 theorems; headlines
  `sum_erase_psiChi_norm_sq_le_three165`,
  `uniformBT_prime_of_uniformPsiMeanHyp165Log165_ex`).
- `Main.lean`: import + documentation item 170.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +19 entries.

## 6. Honest scope

Components proved; hyp164/hyp165Log not discharged (tier C).
