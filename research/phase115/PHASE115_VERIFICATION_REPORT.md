# Phase 115 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `e7a3a81` plus uncommitted
Phase 115 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8968 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase115/computational/axiom_audit_phase115.txt`
- **Audited declarations:** `11979` (`11078` + `901` Phase 115 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase115MoreK15.lean`: **0 code hits**.

## 4. Computational verification

- `phase115_verify_suite.py`: exit 0 PASS (907 checks; chains to
  Phase 114 suite, thence to Phase 17).
- Python mirror validated vs Phase102-114 bases pre-generation.

## 5. Lean changes

- `Phase115MoreK15.lean` (new file, 901 theorems; headlines
  `A_{168,170,172,174,176,-62}_infinite_of_uniformSplit_abc_HTAD`).
- `Main.lean`: import + documentation item 123.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +901 entries.

## 6. Honest scope

Six more conditional capstones (UniformSplit+abc+HTAD named/open).
No unconditional claim. Stale-process check at phase open: clean.
