# Phase 41 — Verification Report

**Date:** 2026-12-09
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `f8c8fcc` plus uncommitted Phase 41.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8360 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase41/computational/axiom_audit_phase41.txt`
- **Audited declarations:** `643` (`639` pre-Phase-41 + `4` Phase 41 entries).
- **Non-standard axioms:** `0`.
- Spot-verified: `sectorCard_eq_moebius`,
  `SectorDensityHypFour_of_SectorUBHypFour`
  on `[propext, Classical.choice, Quot.sound]`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan: **0 code hits** (one known prose mention, `SpecialCases.lean:9`).

## 4. Computational verification

- **Command:** `python research/phase41/computational/phase41_verify_suite.py`
- **Exit code:** `0`, `PASS` (**14 records, 0 failures**; chains to Phase 17).
- S1 check at X=2·10⁵: full double-Möbius identity asserted exact;
  FinPass − ΣBad ≤ sector verified for all five k.

## 5. Lean changes

- `Phase41UB.lean` (new): Möbius indicator + summed identity (unconditional),
  FinPass/Bad decomposition, UB hypotheses, derivation to sector density
  and reciprocal divergence.
- `Main.lean`, `ProofGen.lean`: import wiring + documentation item 51.
- `AxiomAudit.lean`: +4 entries.
- `research/phase30/PHASE30_BOUNDARY_MAP.md`: Phases 31–40 update appended.

## 6. Honest scope

SectorUBHyp open (averaged Chebotarev strength; per-prime UB1 + finite
Chebotarev + Φ_d tail). TailAbs route refuted as sufficient target
(multiplicity countermodel, S1). See final report.
