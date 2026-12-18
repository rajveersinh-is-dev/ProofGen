# Phase 301 — Final Report

**Module:** [`Phase301DeltaDescents.lean`](../../ProofGen/Erdos479/Phase301DeltaDescents.lean)
**Plan:** `DeltaBasePosFour` coverage scout Move 1 (fourth-power descents to odd `k`).

## What was done

Helpers:
```lean
theorem hrAll_of_hrAll_mul_sixteen (h : HrAll (k * 16)) : HrAll k
theorem deltaBasePosFour_of_mul_sixteen (h : DeltaBasePosFour (k * 16)) : DeltaBasePosFour k
```
(instances of `hrAll_mul_sq_iff_of_no_odd_dvd` with `t = 4` and
`deltaBasePosFour_of_mul_pow_four` with `s = 2`).

New concrete instances, each with `SectorSplitHypFour` via
`sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond` (Phase 298):

| k | DeltaBasePosFour | SectorSplitHypFour |
|---|---|---|
| 3 | `deltaBasePosFour_three` | `sectorSplitHypFour_three` |
| 7 | `deltaBasePosFour_seven` | `sectorSplitHypFour_seven` |
| 9 | `deltaBasePosFour_nine` | `sectorSplitHypFour_nine` |
| 11 | `deltaBasePosFour_eleven` | `sectorSplitHypFour_eleven` |
| 13 | `deltaBasePosFour_thirteen` | `sectorSplitHypFour_thirteen` |
| 15 | `deltaBasePosFour_fifteen` | `sectorSplitHypFour_fifteen` |

Sources: `48 = 3·2⁴`, `112 = 7·2⁴`, `144 = 9·2⁴`, `176 = 11·2⁴`, `208 = 13·2⁴`,
`240 = 15·2⁴` from the existing even instances.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase301DeltaDescents.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19338 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27787 declarations, 0 non-standard; all new theorems depend only on `[propext, Classical.choice, Quot.sound]`.
- Marker scan on the file: 0 hits.

## Source corrections

The scout's instance names/line numbers were wrong for five of six bases.  Actual:
`deltaBasePosFour_fortyeight` (`Phase104MoreK4.lean:2207`),
`deltaBasePosFour_hundredtwelve` (`Phase110MoreK10.lean:497`),
`deltaBasePosFour_hundredfortyfour` (`Phase112MoreK12.lean:3815`),
`deltaBasePosFour_hundredseventysix` (`Phase115MoreK15.lean:1109`),
`deltaBasePosFour_twohundredeight` (`Phase119MoreK19.lean:621`),
`deltaBasePosFour_twohundredforty` (`Phase121MoreK21.lean:4906`).
`hrAll_three` does not exist (`hrAll_three249` is the upstream one); `hrAll_three'`
was derived here from `hrAll_fortyeight` by square invariance.

## Remaining obligations

These are concrete instances only.  There is no general `DeltaBasePosFour` and no
infinitude.  Erdős 479 remains OPEN.
