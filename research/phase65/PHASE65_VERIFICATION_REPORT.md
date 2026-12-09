# Phase 65 — Verification Report

**Date:** 2026-12-09
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `9d91e3f` plus uncommitted Phase 65.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8850 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.
- **Other warnings:** 40 `exponentiation.threshold` elaborator warnings.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase65/computational/axiom_audit_phase65.txt`
- **Audited declarations:** `968` (`965` pre-Phase-65 + `3` Phase 65 entries).
- **Non-standard axioms:** `0` (all 968 lines checked programmatically).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase65Assembly2.lean`: **0 code hits**.

## 4. Computational verification

- **Command:** `python research\phase65\computational\phase65_verify_suite.py`
- chains to the Phase 64 suite (and thence to Phase 17).

## 5. Lean changes

- `Phase65Assembly2.lean` (new file): `depends_symm`,
  `finrank_adjoin_prime_pow_order`, `finrank_adjoin_pair_prime`.
- `Main.lean`: import + documentation item 76.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +3 entries.

## 6. Honest scope

Pairing assembly proved. Odd evaluation, 2-part, PIT, and
continuation remain open. No infinitude claim. Stale-process
check at phase start: none running.
