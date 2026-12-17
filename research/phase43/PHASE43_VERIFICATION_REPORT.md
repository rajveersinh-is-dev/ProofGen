# Phase 43 — Verification Report

**Date:** 2026-12-09
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `8916755` plus uncommitted Phase 43.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8364 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase43/computational/axiom_audit_phase43.txt`
- **Audited declarations:** `651` (`647` pre-Phase-43 + `4` Phase 43 entries).
- **Non-standard axioms:** `0`.
- Spot-verified: `finPassCard_eq_sum_split`,
  `SectorDensityHypFour_of_SectorChebUBHypFour`
  on `[propext, Classical.choice, Quot.sound]`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan: **0 code hits** (one known prose mention, `SpecialCases.lean:9`).

## 4. Computational verification

- **Command:** `python research/phase43/computational/phase43_verify_suite.py`
- **Exit code:** `0`, `PASS` (**12 records, 0 failures**; chains to Phase 17).
- S2: inclusion–exclusion identity exact (integer diff 0, 100 combos);
  S1 degree predictions match empirical c_{m,n} ≤1.6% (c≥0.02).

## 5. Lean changes

- `Phase43Split.lean` (new): radCondEquiv, powerset expansion, FinPass
  identity (unconditional), SectorSplitHypFour, derivation to FinPass
  lower bound and sector density.
- `Main.lean`, `ProofGen.lean`: import wiring + documentation item 53.
- `AxiomAudit.lean`: +4 entries.

## 6. Honest scope

SectorSplitHypFour open (identity-class Frobenius density in fixed
Kummer fields; Dedekind-zeta route absent from Mathlib). FinPassHyp
eliminated as separate input — replaced by the single split-density
package. See final report.
