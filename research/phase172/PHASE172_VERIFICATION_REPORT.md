# Phase 172 — Verification Report

**Date:** 2026-12-11
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `487a13d` plus uncommitted
Phase 172 at verification time.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (9210 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase172/computational/axiom_audit_phase172.txt`
- **Audited declarations:** `20858` (`20842` + `16` Phase 172 entries).
- **Non-standard axioms:** `0` (token-parsed; `sorryAx` absent).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase172RemainderSplit.lean`: **0 code hits**.

## 4. Computational verification

- `phase172_verify_suite.py`: exit 0 PASS (22 checks; chains to
  Phase 171 suite, thence to Phase 17).

## 5. Lean changes

- `Phase172RemainderSplit.lean` (new file, 16 theorems; headlines
  `KMNCharRemainder169_of_APDev_Kummer172`, `tailAPDev172_le`,
  `A_infinite_of_APDevSmall_Kummer_SignedEquid_abc172`).
- `Main.lean`: import + documentation item 177.
- `ProofGen.lean`: import.
- `AxiomAudit.lean`: +16 entries.

## 6. Honest scope

Decomposition + unconditional tail; small-ℓ AP part named/blocked.
