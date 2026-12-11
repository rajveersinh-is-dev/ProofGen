# Phase 124 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `2e295eb` plus uncommitted
Phase 124 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8986 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase124/computational/axiom_audit_phase124.txt`
- **Audited declarations:** `19590` (`19582` + `8` Phase 124 theorems).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase124WeakMaster.lean`: **0 code hits**.

## 4. Computational verification

- `phase124_verify_suite.py`: exit 0 PASS (14 checks; chains to
  Phase 123 suite, thence to Phase 17).

## 5. Lean changes

- `Phase124WeakMaster.lean` (new file; def `UniformSplitPlusOneHypFour`;
  theorems: `uniformSplitPlusOne_of_uniformSplit`,
  `UBAveragedHypFour_of_uniformSplitPlusOneHypFour`,
  `tendsto_mainFour_of_abcPow10_of_tendsto_sumInvPrimeFour`,
  `A_infinite_of_UBAvg_abcPow10_signed_of_sectorSplit`,
  `A_infinite_of_uniformSplitPlusOne_abcPow10_signed`,
  `A_infinite_of_strong_of_weak_master`,
  `A_six/ten_infinite_of_uniformSplitPlusOne_abcPow10_signed`).
- `Main.lean`: import + documentation item 132.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +8 entries.

## 6. Honest scope

Strictly weaker conditional master. All three weak hypotheses
remain open. No unconditional claim.
