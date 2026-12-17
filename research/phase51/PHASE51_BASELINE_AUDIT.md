# Phase 51 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `e363753`.
**Mandate:** continue the infinitude hunt; kill/check stale processes
first; factor the unresolved composite cofactors of `2^n − k`
(118–9528 bits) via ECM to test for qualifying adjoin primes `>10⁸`
at remaining stop points, or formalize a mechanism for a specific `k`.

Outcome: stale check clean (no processes). Pure-Python Montgomery
ECM (XZ ladder validated against affine arithmetic on 300 random
small-field trials; Suyama parametrization; stage-1 to B1=10⁶
schedule, 12 workers, 717s wall) factored cofactors at 12 stop
points. **No new qualifying adjoin prime found.** The `k=98`
cofactor is now fully factored — its chain provably terminates.
Four complete factorizations kernel-verified in Lean. No infinitude.

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8792` jobs |
| Axiom audit | exit 0, `874` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-51 baseline was 8790 jobs / 870 declarations; Phase 51 added
4 audited factorization theorems (each depends only on `propext`).
Build log: 0 errors, 0 `sorry` warnings, 38 threshold warnings.

## 2. ECM results summary

| stop point | cofactor | ECM outcome |
|---|---|---|
| `k=98, n=207` | 179 bits | **fully factored** (extra `28968335287404809`, `6102301193748581293`); neither qualifies |
| `k=36, n=697` | 695 bits | factors `17, 41, 69602376889`; 650-bit unresolved remains |
| `k=43, n=935` | 931 bits | factors `11, 17`; 923-bit unresolved |
| `k=94, n=930` | 921 bits | no factor found |
| `k=82, n=414` | 409 bits | extra `5467268583671`; 348-bit unresolved |
| `k=15, n=481` | 428 bits | no factor found |
| `k=-62, n=462` | 457 bits | small factors only; 450-bit unresolved |
| `k=23, n=555` | 546 bits | 479-bit unresolved remains |
| `k=-19, n=531` | 528 bits | 499-bit unresolved remains |
| `k=82, n=594` | 584 bits | no factor found |
| `k=44, n=3010` | 3008 bits | factors `5,7,43`; 2998-bit unresolved |
| `k=34, n=9570` | 9528 bits | factor `64077552887` (fails `L=14` condition); 9492-bit unresolved |

No divisor found at any point satisfies the adjoin conditions.
