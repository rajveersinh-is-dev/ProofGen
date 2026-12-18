# Phase 311 Final Report

**Module:** [`Phase311DeltaOddBatch.lean`](../../ProofGen/Erdos479/Phase311DeltaOddBatch.lean)
**Plan:** DeltaBasePos coverage map, second odd batch (plus the k = 72 cutoff retry).

## What was done

`HrAll` (new for these k): `hrAll_nineteen311`, `hrAll_twentyone311`,
`hrAll_twentythree311`, `hrAll_twentynine311`, `hrAll_thirtyone311` (via
`HrAll_of_HrOne`), and `hrAll_twentyfive311` (via `hrAll_mul_sq_iff_of_no_odd_dvd`
from `hrAll_hundred`).

`DeltaBasePosFour` by the square descent `deltaSumOver_mul_four_of_sqfInt_ne`
(Phase 309) from `4k`: `19 ← 76`, `21 ← 84`, `23 ← 92`, `29 ← 116`, `31 ← 124`,
and `deltaBasePosFour_seventytwo ← 18` with the cutoff extended to `max yB 72`
using `deltaSumOver_union_prod` (positive local factors,
`d2InvAtPrime_of_not_dvd` for primes `> yB ≥ 18`).  This closes the Phase 309
obstruction for `k = 72`.

`sectorSplitHypFour_{nineteen,twentyone,twentythree,twentynine,thirtyone,seventytwo}`
follow via Phase 298.

`k = 25` was skipped for delta/sector: `25 = 5²`, so `sqfInt 25 = 1`
(`sqfInt_twentyfive311`), exactly the exception where the square descent fails.

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker scan 0 hits.
- Full gate: `lake build` exit 0, 19358 jobs, zero `sorry` warnings.
- Axiom audit: 27810 declarations, 0 non-standard; the sector-split theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## Remaining obligations

Concrete instances only; no general `DeltaBasePosFour`, no analytic input, no
infinitude.  Erdős 479 remains OPEN.
