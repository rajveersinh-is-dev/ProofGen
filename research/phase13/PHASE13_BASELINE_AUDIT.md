# Phase 13 — Baseline Audit

**Date:** 2026-12-08
**Branch:** `erdos-479-phase9`, **HEAD** `1b954d1` (Phases 10–12 uncommitted).
**Mandate:** Phase 13 "Operation Factorized Target" (G0 repair, then G1–G4).

## 1. Verified baseline

| Check | Pre-Phase-13 | Post-Phase-13 |
|---|---|---|
| `lake build` | exit 0, `8258` jobs | exit 0, `8260` jobs |
| Axiom audit | exit 0, `391` declarations, 0 non-standard | exit 0, `406` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes | 0 bytes |
| Forbidden markers | 0 code hits | 0 code hits |

## 2. G0 repairs (mandatory)

| Red-team finding | Repair | Status |
|---|---|---|
| (a) `PHASE11_AVERAGE_SUPPLY.md` Bridge 2.5 `R4PS ⇒ H2♯` invalid (unboundedness ≠ positive density) | Withdrawn as stated; replaced by the correct unbounded version `H2♯_∞` and the note that R4PS does not imply the density form. After S5 found the claim surviving at three further places (table row, §2.4 text, §6), all were corrected and the file re-audited | DONE (second repair) |
| (b) `(F2) log_2 p ≤ d_p` false at `p = 5` | Corrected to `log_2 (p−1) ≤ d_p`, with the `p = 5` counterexample recorded | DONE |
| (c) §3.6 primitive-divisor step missing `d_p ∣ e` | Hypothesis added; counterexample `k=−30, p=79, a_p=23, d_p=39, q=179, e=89` recorded | DONE |
| (d) Phase 10 "barriers" presented as if machine-checked | Scope note added at the top of `PHASE10_PRIME_SUPPLY_ATTACKS.md`: prose arguments, not kernel-checked | DONE |
| Minor: Bridge 2.1 bound `log_2 N_p ≤ 2p` false for `k < 0` | Corrected to `2p + log_2(1+|k|)` | DONE |
| Minor: descent-forest finiteness uses König's lemma without saying so (`PHASE11_SELFLOG_DESCENT.md`) | **NOT repaired**: that file is outside the G0-authorised set. Recorded in `PHASE13_RECURSION_LEDGER.md` and `PHASE13_UNRESOLVED_OBLIGATIONS.md` | OPEN |

## 3. Scope

Phase 13 touched `ProofGen/Erdos479/Phase13FactorizedTarget.lean`, `ProofGen.lean`,
`Main.lean`, `AxiomAudit.lean`, `research/phase13/`, and the G0-authorised repair files.
Unrelated Conjecture 84/199 work was left untouched.
