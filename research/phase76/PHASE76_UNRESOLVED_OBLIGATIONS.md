# Phase 76 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.**
Conditional forms proved for k=6,10 (four named hypotheses
each); unconditionally open for all k. G1–G4 not achieved.

## 2. Exact missing statements (after Phase 76)

The conditional chain for k=6 (resp. 10) needs exactly:
1. `∀ m n ≠0, PrimeIdealTheoremHyp (KMN m n k)` — Phase 77
   reduces this to named ζ_K continuation + nonvanishing
   inputs (Wiener–Ikehara assembly); continuation itself is
   the deepest blocker (Phase44 (ii): no O(x^θ) ideal-count
   error in Mathlib).
2. `UBPerPrimeHypFour k` (intermediate upper bound, Phase41).
3. `AbcConjecture`.
4. `IsLittleO atTop (errSumFour k) (mainFour k)` (error term).
Plus, for general k: HrOne/DeltaBasePosFour per k (finite
checks; k=36 needs HrAll route since HrOne fails), and
non-squarefree m,n steps for full generality.

## 3. Recorded defects / housekeeping

1. Phase 76 to be committed (follow-up to Phase 75 `df8d469`).
2. `PHASE11_SELFLOG_DESCENT.md` §5 König's-lemma step still open.
3. README "556 audited declarations" stale metric (real: 1349).
