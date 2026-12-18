# Phase 281 — Final Report

**Module:** [`Phase281UniformSplitBridge.lean`](../../ProofGen/Erdos479/Phase281UniformSplitBridge.lean)
**Plan:** Move 1 of the wave-D uniform-split scout (per-level bridge).

## What was done

The uniform split target is now canonically the per-level character remainder:

- `PerLevelKummerDevFour k`: a named, open hypothesis bounding, uniformly in
  `ℓ ≤ √X log X`, the six-term per-level deviation for both fields
  `ℚ(ζ_{2ℓ})` pieces (`E4'`, `Ek'`): the AP deviations with their main terms,
  the Kummer character sums, and the split-prime intersections with the
  exception sets.
- `uniformSplitPlusOne_of_perLevelKummerDevFour {k : ℤ} (hk : k ≠ 0)
  (h : PerLevelKummerDevFour k) : UniformSplitPlusOneHypFour k`, with
  constant `C + 3/2` and threshold `max X₀ 3`.

The `3/2` is `ℓ/(ℓ−1) ≤ 3/2` for `ℓ ≥ 3`; the `+1` is the Phase 124
integrality slack. The exception-set terms are deliberately kept inside
`PerLevelKummerDevFour`, since `|E4'| + |Ek'| ≤ 4 + ω(k)` can exceed the
single unit of slack.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase281UniformSplitBridge.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19302 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27741 declarations, 0 non-standard (only `propext`, `Classical.choice`, `Quot.sound`).
- Marker scan on the file: 0 hits.
- Every cited name was re-verified against source before use (no scout citation was wrong).

## Remaining obligations

`PerLevelKummerDevFour` is not proved: it is a per-level, conductor-uniform
Hecke averaged Chebotarev second moment over the power-residue family, which
no in-tree machinery supplies. `UniformSplitPlusOneHypFour` remains open;
this phase only reshapes it. Erdős 479 remains OPEN.
