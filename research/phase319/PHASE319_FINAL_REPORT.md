# Phase 319 Final Report

**Module:** [`Phase319DeltaSquares.lean`](../../ProofGen/Erdos479/Phase319DeltaSquares.lean)
**Plan:** the two square-blocked values `k = 25, 49`.

## What was done

```lean
theorem deltaBasePosFour_twentyfive : DeltaBasePosFour (25 : ℤ)
theorem sectorSplitHypFour_twentyfive : SectorSplitHypFour (25 : ℤ)

theorem hrAll_fortynine319 : HrAll (49 : ℤ)
theorem deltaBasePosFour_fortynine : DeltaBasePosFour (49 : ℤ)
theorem sectorSplitHypFour_fortynine : SectorSplitHypFour (49 : ℤ)
```

These are the values where `sqfInt k = 1` (`25 = 5²`, `49 = 7²`), so the ordinary
square descent cannot apply.  A computational explorer (EVIDENCE, model validated
against proved Lean values) found both sums positive; the Lean proof computes the
base subset sums (`deltaSumOver 25 {2,5} = 29/50`, `deltaSumOver 49 {2,7} = 709/1176`)
and extends over the remaining primes with the proved `deltaSumOver_union_prod`
local factors.

## Intermediate corrections (not target changes)

- `arithC 49 14 7` is `1/1176`, not `1/588` (`d2arith 14 7 49 = 2`, `φ 28 = 12`,
  `oddPart 14 · oddPart 7 = 49`).
- The `quadDisc` values in the quartic case-split were swapped (`|quadDisc(sqfInt 7)| = 28`,
  `|quadDisc(sqfInt (−7))| = 7`, since `7 % 4 = 3`).

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker scan 0 hits.
- Full gate: `lake build` exit 0, 19374 jobs, zero `sorry` warnings.
- Axiom audit: 27834 declarations, 0 non-standard; the new sector-split theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## Remaining obligations

Concrete instances only; no general `DeltaBasePosFour`, no analytic input, no
infinitude.  Erdős 479 remains OPEN.
