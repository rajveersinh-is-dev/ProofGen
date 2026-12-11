# Phase 113 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `04e0e7a` plus uncommitted
Phase 113 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8964 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase113/computational/axiom_audit_phase113.txt`
- **Audited declarations:** `10473` (`9717` + `756` Phase 113 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase113MoreK13.lean`: **0 code hits**.

## 4. Computational verification

- `phase113_verify_suite.py`: exit 0 PASS (762 checks; chains to
  Phase 112 suite, thence to Phase 17).
- Python mirror validated vs Phase102-112 bases pre-generation.

## 5. Lean changes

- `Phase113MoreK13.lean` (new file, 756 theorems; headlines
  `A_{146,148,150,152,154,-50}_infinite_of_uniformSplit_abc_HTAD`).
- `Main.lean`: import + documentation item 121.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +756 entries.

## 6. Honest scope

Six more conditional capstones (UniformSplit+abc+HTAD named/open).
No unconditional claim. Stale-process check at phase open: clean.
