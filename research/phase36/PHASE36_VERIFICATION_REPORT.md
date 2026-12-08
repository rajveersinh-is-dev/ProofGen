# Phase 36 — Verification Report

**Date:** 2026-12-09
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `62359df` plus uncommitted Phase 36.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8350 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase36/computational/axiom_audit_phase36.txt`
- **Audited declarations:** `619` (`617` pre-Phase-36 + `2` Phase 36 entries).
- **Non-standard axioms:** `0`.
- Spot-verified: `mem_A_of_compHit`,
  `solutionSet_infinite_of_CompSupplyHypFour`
  on `[propext, Classical.choice, Quot.sound]`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan: **0 code hits** (one known prose mention, `SpecialCases.lean:9`).

## 4. Computational verification

- **Command:** `python research/phase36/computational/phase36_verify_suite.py`
- **Exit code:** `0`, `PASS` (**10 records, 0 failures**; chains to Phase 17).

## 5. Lean changes

- `Phase36Comp.lean` (new): compHitDivsFour def, mem_A_of_compHit,
  CompSupplyHypFour def, infinitude theorem.
- `Main.lean`, `ProofGen.lean`: import wiring + documentation item 46.
- `AxiomAudit.lean`: +2 entries.

## 6. Honest scope

CompSupplyHyp open (divisor-class equidistribution strength, audits pending).
No input proved. See final report.
