# Phase 105 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `54bbd96` plus uncommitted
Phase 105 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8948 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase105/computational/axiom_audit_phase105.txt`
- **Audited declarations:** `4203` (`3595` + `608` Phase 105 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase105MoreK5.lean`: **0 code hits**.

## 4. Computational verification

- `phase105_verify_suite.py`: exit 0 PASS (614 checks; chains to
  Phase 104 suite, thence to Phase 17).
- Python mirror validated vs Phase102/103/104 bases pre-generation.

## 5. Lean changes

- `Phase105MoreK5.lean` (new file, 608 theorems; headlines
  `A_{56,58,60,-12,-18,-22}_infinite_of_uniformSplit_abc_HTAD`).
- `Main.lean`: import + documentation item 113.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +608 entries.

## 6. Honest scope

Six more conditional capstones (UniformSplit+abc+HTAD named/open).
No unconditional claim. Stale-process check at phase open: clean.
