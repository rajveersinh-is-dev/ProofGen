# Phase 75 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.

## 2. Exact missing statements (after Phase 75)

- `DeltaBasePosFour k` for concrete k (Phase 76, target k=6):
  `∃ yB ≥ max 2 |k|, 0 < deltaSumOver k (primeSetUpTo yB)` —
  finite alternating sum of rationals (arithC values via
  d2arith); discharge by explicit computation (norm_num/decide
  with Finset evaluation; explorer data: S₆(10)≈0.211).
- `HrOne 6`: r₀=3, 3∣6, padicValRat 3 (6:ℚ)=1 (finite check).
- Capstone assembly (Phase 76): SectorSplitHypFour 6 ⟹
  (with UBPerPrimeHypFour 6 + SectorDensityHypFour route +
  AbcConjecture + err IsLittleO) ⟹ (A 6).Infinite, using
  EXISTING Phase20/21/40/43 conditional theorems. All
  hypotheses named in headline.
- Intermediate UB (`UBPerPrimeHypFour`) — independent open hyp.
- PIT for KMN fields (∀ m n): ζ_K continuation, deepest blocker.
- Non-squarefree m,n (not needed for δ products).
- General k beyond HrOne examples (DeltaBasePosFour per k).

## 3. Recorded defects / housekeeping

1. Phase 75 to be committed (follow-up to Phase 74 `7151193`).
2. `PHASE11_SELFLOG_DESCENT.md` §5 König's-lemma step still open.
3. README "556 audited declarations" stale metric (real: 1202).
