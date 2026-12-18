# Phase 309 Final Report

**Module:** [`Phase309DeltaMoreK.lean`](../../ProofGen/Erdos479/Phase309DeltaMoreK.lean)
**Plan:** DeltaBasePos coverage map (smallest uncovered eligible odd `k`).

## What was done

```lean
theorem hrAll_five309 : HrAll (5 : ℤ)
theorem deltaBasePosFour_five : DeltaBasePosFour (5 : ℤ)
theorem sectorSplitHypFour_five : SectorSplitHypFour (5 : ℤ)

theorem hrAll_seventeen309 : HrAll (17 : ℤ)
theorem deltaBasePosFour_seventeen : DeltaBasePosFour (17 : ℤ)
theorem sectorSplitHypFour_seventeen : SectorSplitHypFour (17 : ℤ)

theorem hrAll_seventytwo309 : HrAll (72 : ℤ)
```

Method: a square descent at `4 = 2^2` for `d2arith` when `sqfInt k ≠ ±1`
(`d2arith_mul_four_of_sqfInt_ne`, `deltaSumOver_mul_four_of_sqfInt_ne`):
`DeltaBasePosFour 5` descends from `20 = 4·5`, `17` from `68 = 4·17`.
This is *not* the false general square invariance refuted in Phase 299 (which
fails exactly at `sqfInt k = ±1`).  `HrAll 5`, `17` come from `HrOne`;
`HrAll 72` from `HrAll 18` via `hrAll_mul_sq_iff_of_no_odd_dvd` (`72 = 18·2^2`).
Sector splits via Phase 298.

## Obstruction (honest)

`DeltaBasePosFour 72` was **not** delivered: the `18` instance supplies a cutoff
`yB ≥ 18`, below the `yB ≥ 72` required by `DeltaBasePosFour 72`, so the descent
gives positivity only at the smaller cutoff.  Documented in the module docstring.

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker scan 0 hits.
- Full gate (with Phase 310): `lake build` exit 0, 19356 jobs, zero `sorry` warnings.
- Axiom audit: 27804 declarations, 0 non-standard; standard axioms only.

## Remaining obligations

Concrete instances only; no general `DeltaBasePosFour`, no infinitude. Erdős 479 remains OPEN.
