# Phase 317 Final Report

**Module:** [`Phase317DeltaEvenGaps.lean`](../../ProofGen/Erdos479/Phase317DeltaEvenGaps.lean)
**Plan:** DeltaBasePos coverage map, even gaps.

## What was done

```lean
theorem hrAll_eighty317 : HrAll (80 : ℤ)
theorem deltaBasePosFour_eighty : DeltaBasePosFour (80 : ℤ)
theorem sectorSplitHypFour_eighty : SectorSplitHypFour (80 : ℤ)

theorem hrAll_eightysix317 : HrAll (86 : ℤ)
theorem deltaBasePosFour_eightysix : DeltaBasePosFour (86 : ℤ)
theorem sectorSplitHypFour_eightysix : SectorSplitHypFour (86 : ℤ)
```

- `80`: square descent at `4` from `DeltaBasePosFour 20` (Phase 309 pattern), then the
  cutoff extension to `max yB 80` via `deltaSumOver_union_prod` / `localFactor_spec`.
- `86`: direct exact-rational base computation at `86` (tables `d2arith_eightysix317_*`,
  `arithC_eightysix317_*`, `deltaSumOver_eightysix317_2_43 = 193975/621264`,
  `deltaSumOver_eightysix317_primeSetUpTo_86` positive).

## Corrections (documented in the file)

- The brief's hint `80 = 5·2⁴` was directionally wrong: `deltaBasePosFour_of_mul_pow_four`
  *descends* `k·s⁴ → k`, so it cannot lift `5` to `80`; the `20` route was used instead.
- The first attempt left a duplicate `deltaBasePosFour_eightysix : DeltaBasePosFour (−86)`;
  it was removed (the target is `86`), and the docstrings that still said `−86` were corrected.

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker scan 0 hits.
- Full gate: `lake build` exit 0, 19370 jobs, zero `sorry` warnings.
- Axiom audit: 27829 declarations, 0 non-standard; `sectorSplitHypFour_eighty`/`_eightysix` depend only on `[propext, Classical.choice, Quot.sound]`.

## Remaining obligations

Concrete instances only; no general `DeltaBasePosFour`, no analytic input, no
infinitude.  Erdős 479 remains OPEN.
