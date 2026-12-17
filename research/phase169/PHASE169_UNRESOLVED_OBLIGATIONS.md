# Phase 169 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k`, `(A k).Infinite`. **OPEN.**

## 2. Exact missing statements (after Phase 169)

- Unconditional `¬AveragedChebotarevHypFour k`: ℓ=3 term lower
  bound `splitPrimesLe (M4 3 k) X ≥ X/(6logX) − O(X/(logX)²)`
  (fixed-field Chebotarev / fixed-modulus AP PNT for χ mod 9,18;
  Phase 170 attempt, fallback: conditional on named ℓ=3 AP hyp).
- `KMNCharRemainder169 k` discharge (BDH-strength AP + Kummer sums).
- `SignedEquidHypFour` (conductorCoeff168); `AbcPow10`.

## 3. Recorded defects / housekeeping

1. Phase 169 to be committed (follow-up to Phase 168 `26ba33b`).
2. CORRECTION: Phase 134 AveragedChebotarevHypFour main term
   X/(ℓ²logX) incompatible with corrected mains; downstream
   Phase 134/141 consumers of the original hyp are vacuous if
   original is false — corrected169 route replaces it.
3. README "556 audited declarations" stale metric (real: 20825).
