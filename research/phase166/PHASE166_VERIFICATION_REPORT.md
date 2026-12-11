# Phase 166 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `88264e2` plus uncommitted
Phase 166 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9196 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase166/computational/axiom_audit_phase166.txt`
- **Audited declarations:** `20745` (`20731` + `14` Phase 166 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase166BV.lean`: **0 code hits**.

## 4. Computational verification

- `phase166_verify_suite.py`: exit 0 PASS (20 checks; chains to
  Phase 165 suite, thence to Phase 17).

## 5. Lean changes

- `Phase166BV.lean` (new file, 14 theorems; headlines
  `bvChi166_of_uniformVaughanPieceMeanHyp166`,
  `primAbsSum166_sq_le_uncond_clean166`).
- `Main.lean`: import + documentation item 171.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +14 entries.

## 6. Honest scope

Conditional BVChi + components; AveragedChebotarev not implied.
