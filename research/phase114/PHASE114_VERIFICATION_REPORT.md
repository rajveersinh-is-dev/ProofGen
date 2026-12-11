# Phase 114 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `5dfd6f4` plus uncommitted
Phase 114 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8966 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase114/computational/axiom_audit_phase114.txt`
- **Audited declarations:** `11078` (`10473` + `605` Phase 114 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase114MoreK14.lean`: **0 code hits**.

## 4. Computational verification

- `phase114_verify_suite.py`: exit 0 PASS (611 checks; chains to
  Phase 113 suite, thence to Phase 17).
- Python mirror validated vs all Phase 113 values pre-generation.

## 5. Lean changes

- `Phase114MoreK14.lean` (new file, 605 theorems; headlines
  `A_{156,158,160,164,166,-58}_infinite_of_uniformSplit_abc_HTAD`).
- `Main.lean`: import + documentation item 122.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +605 entries.

## 6. Honest scope

Six more conditional capstones (UniformSplit+abc+HTAD named/open).
No unconditional claim. Stale-process check at phase open: clean.
