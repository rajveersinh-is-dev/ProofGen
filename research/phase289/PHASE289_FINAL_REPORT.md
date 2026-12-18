# Phase 289 — Final Report

**Module:** [`Phase289SignedEquidInstances.lean`](../../ProofGen/Erdos479/Phase289SignedEquidInstances.lean)
**Plan:** `SignedEquidHypFour` scout Move 1.

## What was done

The only currently known instances of the sharp signed-equidistribution wall:

```lean
theorem signedEquidHypFour_zero : SignedEquidHypFour 0
theorem signedEquidHypFour_one : SignedEquidHypFour 1
theorem signedEquidHypFour_negOne : SignedEquidHypFour (-1)
```

Proofs: `(signedEquidHypFour_iff_weakHalf168 k).mpr (...)` with
`weakSigned168_zero237 (1/2)`, `weakSigned168_one237` and
`weakSigned168_negOne237` (both at `c = 1/2 ≤ 1`).

Caveats recorded in the module: `k = −1` is not usable where `k` must be
even, and the terminal chain also needs `k ≠ 0` and `mainFour k → ∞`, which
fails for all three instances.  These are instances of the wall, not inputs
to the main proof.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase289SignedEquidInstances.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19314 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27753 declarations, 0 non-standard.
- Marker scan on the file: 0 hits.

## Remaining obligations

The wall is unchanged: no Phase 276–288 result feeds it, and the
class-count/bad-set route produces a constant `< 1/12 < 1/2` on top of the
Phase 168 factor-4 Cauchy–Schwarz barrier.  Erdős 479 remains OPEN.
