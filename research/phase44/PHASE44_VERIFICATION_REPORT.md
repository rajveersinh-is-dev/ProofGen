# Phase 44 — Verification Report

**Date:** 2026-12-09
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `db381cd` plus uncommitted Phase 44.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8698 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase44/computational/axiom_audit_phase44.txt`
- **Audited declarations:** `655` (`651` pre-Phase-44 + `4` Phase 44 entries).
- **Non-standard axioms:** `0`.
- Spot-verified: `psiK1_le_psiK`, `psiK_le_psiK1_add`
  on `[propext, Classical.choice, Quot.sound]`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan: **0 code hits** (one known prose mention, `SpecialCases.lean:9`).

## 4. Computational verification

- **Command:** `python research/phase44/computational/phase44_verify_suite.py`
- **Exit code:** `0`, `PASS` (**12 records, 0 failures**; chains to Phase 17).
- S2: degree formula matches empiricals ≤1.6% (all 1805 pairs, 0 mismatches
  vs independent Kummer implementation); cyclotomic ψ_K(x)/x within 0.13% of 1.

## 5. Lean changes

- `Phase44SplitDensity.lean` (new): importing Mathlib DedekindZeta;
  primeIdealsLe, psiK/psiK1, PIT hypothesis, elementary bounds + tail.
- `Main.lean`, `ProofGen.lean`: import wiring + documentation item 54.
- `AxiomAudit.lean`: +4 entries.

## 6. Honest scope

PIT(K) remains open (ζ_K continuation blocked, multi-phase per S1);
split-prime isolation from PIT (needs Galois + inertiaDeg) is Phase 45.
SectorSplitHypFour NOT discharged. See final report.
