# Phase 123 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `1ca0bf5` plus uncommitted
Phase 123 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8984 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase123/computational/axiom_audit_phase123.txt`
- **Audited declarations:** `19582` (`18682` + `900` Phase 123 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase123MoreK23.lean`: **0 code hits**.

## 4. Computational verification

- `phase123_verify_suite.py`: exit 0 PASS (906 checks; chains to
  Phase 122 suite, thence to Phase 17).
- Python mirror validated vs Phase102-122 bases pre-generation.

## 5. Lean changes

- `Phase123MoreK23.lean` (new file, 900 theorems; headlines
  `A_{254,258,260,262,264,-94}_infinite_of_uniformSplit_abc_HTAD`).
- `Main.lean`: import + documentation item 131.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +900 entries.

## 6. Honest scope

Six more conditional capstones (UniformSplit+abc+HTAD named/open).
Final batch per user pivot. No unconditional claim.
Stale-process check at phase open: clean.
