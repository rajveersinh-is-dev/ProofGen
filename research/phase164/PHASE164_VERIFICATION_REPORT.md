# Phase 164 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `a7a1e05` plus uncommitted
Phase 164 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9192 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase164/computational/axiom_audit_phase164.txt`
- **Audited declarations:** `20712` (`20705` + `7` Phase 164 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase164UniformBT.lean`: **0 code hits**.

## 4. Computational verification

- `phase164_verify_suite.py`: exit 0 PASS (13 checks; chains to
  Phase 163 suite, thence to Phase 17).

## 5. Lean changes

- `Phase164UniformBT.lean` (new file, 7 theorems; headlines
  `uniformBT_prime_of_uniformPsiMeanHyp164Ex`,
  `piAP_le_prime_of_sq_le164`).
- `Main.lean`: import + documentation item 169.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +7 entries (one docstring regex false-positive excluded).

## 6. Honest scope

Conditional BT + subranges; full uniform BT open.
