# Phase 312 Final Report

**Module:** [`Phase312DeltaOddBatchThree.lean`](../../ProofGen/Erdos479/Phase312DeltaOddBatchThree.lean)
**Plan:** DeltaBasePos coverage map, third odd batch.

## What was done

For `k ∈ {33, 35, 37, 39, 41}` (all with `4k = 132, 140, 148, 156, 164` already proved):

```lean
theorem hrAll_<k>312 / deltaBasePosFour_<k> / sectorSplitHypFour_<k>
```
i.e. `HrAll k`, `DeltaBasePosFour k` (square descent
`deltaSumOver_mul_four_of_sqfInt_ne` from `4k`) and `SectorSplitHypFour k`
(via Phase 298).  Helper: `hrAll_of_hrAll_mul_four312`.

`k = 25` is **not** done and is documented: `sqfInt 25 = 1` blocks the square
descent, `25·s⁴` (`s ≥ 2`) matches no proved instance or parametric family, and a
direct `deltaSumOver` computation at `yB ≥ 25` has `2^18` terms.

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker scan 0 hits.
- Full gate: `lake build` exit 0, 19360 jobs, zero `sorry` warnings.
- Axiom audit: 27815 declarations, 0 non-standard; the new sector-split theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## Remaining obligations

Concrete instances only; no general `DeltaBasePosFour`, no analytic input, no
infinitude.  Erdős 479 remains OPEN.
