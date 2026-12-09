# Phase 53 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `db3440f`.
**Mandate:** continue the infinitude hunt; kill/check stale processes
first; pursue the analytic PIT/local-factor route from the Phase 46
roadmap (prove the prime-ideal local factor identity for
`dedekindZeta`, then continuation/nonvanishing inputs).

Outcome: stale check clean (no processes). **Prime-ideal local
factor identity and global Euler product proved in Lean**:
`ζ_K(s) = ∏'_{𝔭}(1 − N𝔭^{-s})^{-1}` for `Re s > 1` over the
height-one spectrum. This completes the prime-ideal Euler product
step of the Phase 46 roadmap; analytic continuation/nonvanishing
(and hence PIT) remain open, blocked as scoped in Phase 44.

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8800` jobs |
| Axiom audit | exit 0, `897` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-53 baseline was 8794 jobs / 876 declarations; Phase 53 added
21 audited theorems. Build log: 0 errors, 0 `sorry` warnings,
40 `exponentiation.threshold` warnings (kernel-checked).

## 2. New Lean module `ProofGen/Erdos479/Phase53LocalFactor.lean`

Key results (all kernel-verified):
- `mem_primesOverFinset_of_factorization_ne_zero`: prime factors of
  norm-`p^e` ideals lie over `p`, with `N𝔭 = p^{inertiaDeg}`.
- `idealEquivExp` / `idealCount_prime_pow`: ideals of norm `p^e`
  counted by exponent functions of weighted degree `e`.
- `summable_norm_pi_pow`, `hasSum_pi_pow`: pi-type geometric
  summability/HasSum by Finset induction (manual insert equiv).
- `localFactor_eq`: `∑'_e a(p^e)(p^e)^{-s} = ∏_{𝔭∣p}(1−N𝔭^{-s})^{-1}`.
- `primeIdealsEquiv`: sigma type of primes over rational primes
  ≃ height-one spectrum (via `primeBelow` = norm of contraction).
- `dedekindZeta_eq_eulerProduct_primeIdeals`: global product.
