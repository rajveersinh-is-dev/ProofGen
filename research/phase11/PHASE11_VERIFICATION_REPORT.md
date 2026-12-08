# Phase 11 — Verification Report

**Date:** 2026-12-08
**Lean toolchain:** `leanprover/lean4:v4.36.0`
**Working tree:** branch `erdos-479-phase9` at commit `1b954d1` plus uncommitted
Phase 10 artifacts and the Phase 11 additions listed below.

---

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8256 jobs).`
- **Errors:** `0`
- **`sorry` / incomplete-proof warnings:** `0`
- **Warnings:** only pre-existing style lints (copyright-header length in many
  modules, >100-character lines in `Main.lean`, `Phase9PrimePairConstruction.lean`,
  and others). The new module has the same project-wide copyright-header lint and
  no other warning.

## 2. Kernel axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase11/computational/axiom_audit_phase11.txt`
- **Audited declarations:** `386`
  * `374` pre-existing in the working tree (the Phase 10 report's `367` omitted
    the `7` declarations of `ProgrammeE.lean`; `348 + 19 + 7 = 374`),
  * `12` new Phase 11 declarations.
- **Non-standard axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
  custom axioms):** `0`.
- Every Phase 11 declaration depends only on
  `[propext, Classical.choice, Quot.sound]`.

Phase 11 declarations audited:

```
selfLog_two_mul_mem_A
selfLog_mem_A
prime_dvd_four_pow_sub_mem_admissibleFourPrimes
selfLogSupply_implies_infinite
composite_spectrum_mem_A
selfLog_witness_neg_thirty
selfLog_witness_thirty_six
selfLog_witness_neg_seven
selfLog_witness_seven
mem_A_prime_mul_of_prime_dvd_two_pow_sub
infinite_pow_of_infinite_prime_dvd_two_pow_sub
powerTransfer_witness
```

## 3. Statement integrity

- **Command:** `git diff -- ProofGen/Erdos479/Statement.lean`
- **Result:** `0` bytes. The original Erdős 479 statement is untouched.

## 4. Forbidden-marker scan

- **Command:** `Select-String -Path ProofGen/Erdos479/Phase11DivisorSpectrum.lean -Pattern "\bsorry\b|\badmit\b|\bAdmitted\b|\baxiom\b|native_decide|ofReduceBool|trustCompiler"`
- **Result:** no matches. The new module uses no placeholder, no custom axiom,
  and no kernel bypass.

## 5. Computational verification

- **Command:** `python research/phase11/computational/phase11_spectrum_probe.py`
- **Exit code:** `0`
- **Search bound:** odd primes `p ≤ 5000`, band `t ≤ 40`.
- **Result:** `35` hit records (14 self-log, 21 band), all validated exactly by
  `pow(2, n, n) == k % n`; `19` distinct `(k, n)` witnesses; `0` failures.
- An extended run at `p ≤ 50,000` and `p ≤ 150,000` (same functions, documented
  default unchanged) gave `39` and `42` hit records (`16` and `19` self-log,
  `0` failures), saved as `phase11_spectrum_results_50k.json` and
  `phase11_spectrum_results_150k.json`. New self-log hits include
  `k = 49, p = 11087, a = 97`, `k = -3, p = 5531, a = 59`,
  `k = 9, p = 131063, a = 17`, `k = 9, p = 70663, a = 239`, and
  `k = 11, p = 90313, a = 4231`. Both Phase 9 `k = 9` witnesses
  (`2228071`, `16888457`) turn out to be self-log pairs.
- The JSON output is `research/phase11/computational/phase11_spectrum_results.json`.

## 6. Files added or changed in Phase 11

Added:
- `ProofGen/Erdos479/Phase11DivisorSpectrum.lean`
- `research/phase11/computational/phase11_spectrum_probe.py`
- `research/phase11/computational/phase11_spectrum_results.json`
- `research/phase11/computational/phase11_spectrum_results_50k.json`
- `research/phase11/computational/phase11_spectrum_results_150k.json`
- `research/phase11/computational/axiom_audit_phase11.txt`
- `research/phase11/PHASE11_BASELINE_AUDIT.md`
- `research/phase11/PHASE11_COMPUTATIONAL_RESULTS.md`
- `research/phase11/PHASE11_SELFLOG_DESCENT.md`
- `research/phase11/PHASE11_AVERAGE_SUPPLY.md`
- `research/phase11/PHASE11_VERIFICATION_REPORT.md`
- `research/phase11/PHASE11_FINAL_REPORT.md`

Changed:
- `ProofGen.lean` (import of the new module)
- `ProofGen/Erdos479/Main.lean` (import and documentation entry)
- `erdos-479-research/formal/AxiomAudit.lean` (12 `#print axioms` lines)
- `erdos-479-research/STATUS.md`, `README.md`, `reports/README.md`
  (Phase 10/11 status consolidation)

## 7. Honest scope

`Erdos479Statement` is **not** proved. Phase 11 adds kernel-checked reductions
and witnesses around the self-log case of the prime-supply bottleneck, plus a new
power-transfer route. No fixed `k ∈ K_remaining` was solved, and the open
supply hypothesis remains open.
