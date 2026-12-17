# Phase 13 — Verification Report

**Date:** 2026-12-08
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `1b954d1` plus uncommitted Phases 10–13.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8260 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.
- **Warnings:** pre-existing style lints only (project-wide copyright header, long lines).

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase13/computational/axiom_audit_phase13.txt`
- **Audited declarations:** `406` (`391` pre-Phase-13 + `15` Phase 13).
- **Non-standard axioms:** `0`.
- Phase 13 entries:
  - `compositeSharp_of_squarefree_carmichael`
  - `carmichael_divisor_mem_A`
  - `three_mul_mem_A_125_of_mem_A_five`
  - `A_125_infinite_of_A_five_infinite`
  - `eq_zero_of_infinite_prime_dvd`
  - `eq_two_pow_of_infinite_prime_dvd_sub`
  - `not_isSquare_two_of_mod_eight`
  - `even_of_two_pow_eq_sq_of_not_isSquare`
  - `not_selfLog_of_mod_eight`
  - `mod_three_eq_one_of_prime_dvd_four_pow_add_three`
  - `mod_five_eq_one_or_four_of_prime_dvd_four_pow_sub_five`
  - `prime_dvd_two_pow_sub_or_add_of_dvd_four_pow_sub_sq`
  - `networkSupply_implies_infinite`
  - `networkSupply_implies_solutionSet_infinite`
  - `trackF_composite_mem_A`
  each on `[propext, Classical.choice, Quot.sound]`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan over all `ProofGen/Erdos479/*.lean`: **0 code hits** (prose mentions only).

## 4. Computational verification

- **Command:** `python research/phase13/computational/phase13_verify_suite.py`
- **Exit code:** `0`, `PASS`
- It re-runs the Phase 12 suite (`191` witnesses, 0 failures) and scans every JSON under
  `research/phase13/computational/` (recursively), re-validating each `(k, n)` record with
  `pow(2, n, n) == k % n`. It also re-checks every signed pair in
  `phase13_signed_pairs.json`: both divisibilities `q ∣ 2^p − s·c`, `p ∣ 2^q − t·c`,
  and the stored `pq ∈ A(c²)`, `pq ∈ A(c)` flags. It also checks the four coherent-triple
  witnesses reported by the S4 mechanism audit (`18995 ∈ A(18)`, `555 ∈ A(23)`,
  `777 ∈ A(29)`, `3830879 ∈ A(7)`). Latest run: `41` Phase 13 records checked,
  `0` failures, `PASS`.
- Extended `k = 9` self-log search to `p ≤ 300,000` (base-2 track, exact validation):
  `2` self-log hits, both the known Phase 9 witnesses (`2228071`, `16888457`) and both
  with `p ≡ 7 (mod 8)`; `0` failures and no new hit. Saved as
  `research/phase13/computational/phase13_k9_extended.json`. This is a finite negative
  observation, not a proof.
- Programme probes: see `PHASE13_SIGNED_PAIRS.md` and the other programme reports for
  their exact commands and exit codes.

## 5. Lean module

`ProofGen/Erdos479/Phase13FactorizedTarget.lean`: `15` theorems
(`compositeSharp_of_squarefree_carmichael`, `carmichael_divisor_mem_A`,
`three_mul_mem_A_125_of_mem_A_five`, `A_125_infinite_of_A_five_infinite`,
`eq_zero_of_infinite_prime_dvd`, `eq_two_pow_of_infinite_prime_dvd_sub`,
`not_isSquare_two_of_mod_eight`, `even_of_two_pow_eq_sq_of_not_isSquare`,
`not_selfLog_of_mod_eight`, `mod_three_eq_one_of_prime_dvd_four_pow_add_three`,
`mod_five_eq_one_or_four_of_prime_dvd_four_pow_sub_five`,
`prime_dvd_two_pow_sub_or_add_of_dvd_four_pow_sub_sq`,
`networkSupply_implies_infinite`, `networkSupply_implies_solutionSet_infinite`,
`trackF_composite_mem_A`), integrated in `ProofGen.lean`, `Main.lean`, and
`AxiomAudit.lean`.

## 6. Honest scope

The build and audit certify the two theorems with standard axioms. They do not certify
Erdős 479. G1–G4 were not achieved in Phase 13; see `PHASE13_FINAL_REPORT.md`.
