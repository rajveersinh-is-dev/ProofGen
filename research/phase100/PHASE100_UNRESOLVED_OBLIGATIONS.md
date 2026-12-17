# Phase 100 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.**
Master conditional form proved (Phase100): even k≠0,±1 with
HrAll k ∧ DeltaBasePosFour k ∧ UniformSplitPrimeUpperHypFour k
∧ AbcConjecture ∧ HTADFour k ⟹ (A k).Infinite.
Finite checks discharged for k∈{−6,6,10,18,30,36} (corollaries
for 18,36,−6,30 via Phase82 inputs are Phase 101).
G1–G4 not achieved unconditionally.

## 2. Exact missing statements (after Phase 100) — analytic only

- `UniformSplitPrimeUpperHypFour k`: uniform split-prime upper
  bound in ℓ-family (effective Chebotarev uniformity).
- `HTADFour k`: signed equidistribution of prime divisors of
  4^p−k (minimal input; Phase99 scout blocked).
- `AbcConjecture`.
- Per-k finite checks for further even k (mechanical:
  HrAll_of_val_mem + DeltaBasePosFour computations).

## 3. Recorded defects / housekeeping

1. Phase 100 to be committed (follow-up to Phase 99 `3e9b8ab`).
2. `PHASE11_SELFLOG_DESCENT.md` §5 König's-lemma step still open.
3. README "556 audited declarations" stale metric (real: 2071).
