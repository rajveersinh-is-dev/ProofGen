# Phase 52 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `09f9c7b`.
**Mandate:** continue the infinitude hunt; kill/check stale processes
first; run ECM stage-2/higher-B1 campaigns on the remaining
unresolved cofactors (348–9492 bits) to test for qualifying adjoin
primes `>10⁸`, or pursue the analytic PIT/local-factor route.

Outcome: stale check clean (no processes). Higher-B1 stage-1 ECM
campaign (B1 ∈ {10⁶, 3×10⁶}, 360 curves, 1891s wall, pure Python
Montgomery ladder from Phase 51) on the nine unresolved cofactors
348–923 bits found exactly **two** further qualifying adjoin primes;
both kernel-verified in Lean. Their successor stop points have
`L > 10⁸`, so no adjoin prime `≤10⁸` exists there (rigorous).
No infinitude proved. (Stage-2 was not implemented; the campaign
used higher B1 with many more curves instead — see ledger.)

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8794` jobs |
| Axiom audit | exit 0, `876` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-52 baseline was 8792 jobs / 874 declarations; Phase 52 added
2 audited theorems. Build log: 0 errors, 0 `sorry` warnings,
40 `exponentiation.threshold` warnings (kernel-checked).

## 2. New Lean module `ProofGen/Erdos479/Phase52Adjoin.lean`

- `55619730959085420534 = 594·93635910705531011 ∈ A 82`
- `32360547675460201794930 = 930·34796287823075485801 ∈ A 94`

both via `adjoin_coprime_of_dvd`.
