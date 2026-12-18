# Phase 313 Final Report

**Module:** [`Phase313DeltaOddBatchFour.lean`](../../ProofGen/Erdos479/Phase313DeltaOddBatchFour.lean)
**Plan:** DeltaBasePos coverage map, fourth odd batch.

## What was done

Generic helper:
```lean
theorem deltaBasePosFour_of_mul_four_of_sqfInt_ne {k : ℤ}
    (h1 : sqfInt k ≠ 1) (h2 : sqfInt k ≠ -1) (h : DeltaBasePosFour (4 * k)) :
    DeltaBasePosFour k
```

For each `k ∈ {43, 45, 47, 51, 53, 55, 57, 59, 61, 63, 65}` (with
`4k = 172, 180, 188, 204, 212, 220, 228, 236, 244, 252, 260` all proved):
`hrAll_<k>313 : HrAll k`, `deltaBasePosFour_<k>`, and
`sectorSplitHypFour_<k>` (Phase 298).  No `k` was skipped.

## Source correction

The `188` instance is `deltaBasePosFour_hundredeightyeight188` /
`hrAll_hundredeightyeight188` in `Phase117MoreK17.lean`; the unsuffixed
`deltaBasePosFour_hundredeightyeight` in `Phase116MoreK16.lean` is
`DeltaBasePosFour 178`.

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker scan 0 hits.
- Full gate: `lake build` exit 0, 19362 jobs, zero `sorry` warnings.
- Axiom audit: 27819 declarations, 0 non-standard; the new sector-split theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## Remaining obligations

Concrete instances only; no general `DeltaBasePosFour`, no analytic input, no
infinitude.  Erdős 479 remains OPEN.
