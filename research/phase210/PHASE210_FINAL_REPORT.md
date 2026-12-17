# Phase 210 — Zone brackets in t∈[1/2,2] and large-K box certificates

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `82b6617` (Phase 209,
18834 jobs, 22012 declarations).

## Results (muse ember round)

| File | Tier | Content |
|---|---|---|
| `Phase210ZoneBrackets.lean` | **B** | `‖η(s)‖ ≥ 1/100` on `[1/2,1]×[1/2,3/4]` (full σ-range): ten zones with brackets `≥1/2, −1/10, −127/200, −403/400, −5/4`, weights telescoped via sharp `√x` rational bounds, K=2048, tail `≤5/128`, exact rational net ≈ 0.01888. |
| `Phase210LargeKEnclosure.lean` | **B** | K=64 correlated enclosure (validity + width), analytic box certificates: two boxes in `[1/2,1]×[1/2,17/32]`-type region at **`‖η‖ ≥ 1/100`** (Re bounds 0.0348, 0.0304); a third box at `|t|≈1` only gives a negative bound (−0.508), reported honestly. |

Documented blockers: for `|t| ∈ [3/4,2]` the bracket contains a full negativity dip whose weighted
cost exceeds the zone-1 gain; needs `t`-dependent zone boundaries at period `e^{2π/t}`
(Section 7 of the zone header). The K=64 interval enclosure cannot be kernel-evaluated because
the log table is `Classical.choose`-opaque.

Lead integration: `rpow_neg_half_31_ge210`/`_le210` collided between the parallel files; the LargeKEnclosure copies were renamed with an `L` suffix (statements unchanged).

## η coverage summary

`[1/2,1]×[−1/8,1/8]`, `[1/2,9/16]×[−1/2,1/2]`, `[1/2,1]×[1/2,3/4]` (all ≥1/100), selected boxes in `[1/2,1]×[1/2,17/32]`, and `[1,2]×[−2,2]` (≥1/20).
Remaining for `EtaLowerBound203`: `[1/2,1]×(|t|∈[3/4,2])`.

## Verification evidence

- `lake build`: **exit 0**, **18838 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **22135** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase210_verify_suite.py`: **exit 0**, PASS (13 checks).
