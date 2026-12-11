# Phase 178 — Verification Report

**Date:** 2026-12-12
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `a97f1a3` plus uncommitted
Phase 178 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9262 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase178/computational/axiom_audit_phase178.txt`
- **Audited declarations:** `20970` (`20937` + `33` Phase 178 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase178PsiRateSharp.lean`: **0 code hits**
  (one docstring mention).

## 4. Computational verification

- `phase178_verify_suite.py`: exit 0 PASS (39 checks; chains to
  Phase 177 suite, thence to Phase 17).

## 5. Lean changes

- `Phase178PsiRateSharp.lean` (new file, 33 theorems; headlines
  `psiRate_of_sharp178`, `exists_psiSharpErr178_le`,
  `exists_sharpWidth173`).
- `Main.lean`: import + documentation item 183.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +33 entries.

## 6. Honest scope

ψ-rate conditional on three named inputs + Perron rectangle;
balance arithmetic fully proved.
