# Phase 79 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.**
Conditional chain now: IdealCountingHyp(θ<1, ∀ fields) + UB +
abc + error ⟹ (A 6)/(A 10) infinite. G1–G4 not achieved.

## 2. Exact missing statements (after Phase 79)

- `IdealCountingHyp K θ` (θ<1) for KMN fields (or general K):
  lattice-point counting error term; Mathlib has only θ=1.
  Deepest PIT-side wall.
- `UBPerPrimeHypFour k` (Phase 80 scoping/proof attempt).
- `AbcConjecture`, err `IsLittleO` (capstone hyps).
- Non-squarefree m,n steps; general k beyond 6/10 (HrAll route
  for k=18,36 etc. + finite δ checks).

## 3. Recorded defects / housekeeping

1. Phase 79 to be committed (follow-up to Phase 78 `3ed6233`).
2. `PHASE11_SELFLOG_DESCENT.md` §5 König's-lemma step still open.
3. README "556 audited declarations" stale metric (real: 1412).
