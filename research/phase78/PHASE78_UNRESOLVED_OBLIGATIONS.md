# Phase 78 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.**
Conditional chain complete modulo: ZetaKContinuationHyp (∀ fields
in capstone), UBPerPrimeHypFour, AbcConjecture, err IsLittleO.
G1–G4 not achieved unconditionally.

## 2. Exact missing statements (after Phase 78)

- Continuation reduction (Phase 79): 
  `IdealCountingHyp K θ` (∃κ>0 C, ∀x≥1, |A_K(x)−κx| ≤ C·x^θ,
  fixed θ<1, A_K = partial sums of idealCount) ⟹
  `ZetaKContinuationHyp K` via partial summation
  (ζ_K(s) = κ/(s−1) + holomorphic remainder on Re>θ).
- `IdealCountingHyp` itself for KMN fields (or general K):
  lattice-point counting in 𝒪K — no Mathlib theorem known;
  deepest remaining analytic wall on PIT side.
- `UBPerPrimeHypFour k`, `AbcConjecture`, err `IsLittleO`.
- Non-squarefree m,n; general k beyond 6/10.

## 3. Recorded defects / housekeeping

1. Phase 78 to be committed (follow-up to Phase 77 `378f437`).
2. `PHASE11_SELFLOG_DESCENT.md` §5 König's-lemma step still open.
3. README "556 audited declarations" stale metric (real: 1389).
