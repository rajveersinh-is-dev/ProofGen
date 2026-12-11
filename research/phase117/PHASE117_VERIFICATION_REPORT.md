# Phase 117 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `f3b71ef` plus uncommitted
Phase 117 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8972 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase117/computational/axiom_audit_phase117.txt`
- **Audited declarations:** `13794` (`13024` + `770` Phase 117 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase117MoreK17.lean`: **0 code hits**.

## 4. Computational verification

- `phase117_verify_suite.py`: exit 0 PASS (776 checks; chains to
  Phase 116 suite, thence to Phase 17).
- Python mirror validated vs Phase102-116 bases pre-generation.

## 5. Lean changes

- `Phase117MoreK17.lean` (new file, 770 theorems; headlines
  `A_{188,190,192,194,196,-70}_infinite_of_uniformSplit_abc_HTAD`,
  188 slug `hundredeightyeight188`).
- `Main.lean`: import + documentation item 125.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +770 entries.

## 6. Honest scope

Six more conditional capstones (UniformSplit+abc+HTAD named/open).
No unconditional claim. Stale-process check at phase open: clean.
