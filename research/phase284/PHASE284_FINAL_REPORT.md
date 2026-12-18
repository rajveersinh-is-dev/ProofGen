# Phase 284 — Final Report

**Module:** [`Phase284OrbitHRefuted.lean`](../../ProofGen/Erdos479/Phase284OrbitHRefuted.lean)
**Plan:** OrbitH-remainder scout Move 1 (NO-GO refinement).

## What was done

```lean
theorem not_orbitHRemainderTwo_two_pow (a : ℕ) :
    ¬ OrbitHRemainderTwo ((2 : ℤ) ^ a)
```

`OrbitHRemainderTwo` (`Phase267UniformSplit.lean:103`) is the ℓ²-centre
aggregate `∑ orbitWeighted2D ≤ C·X·√X/(log X)^5`.  At `k = 2^a` the
`ℓ = 3` term is unbounded at that scale
(`not_eventually_sum_levelRangeTwo_orbitWeighted2D_two_pow_le`,
`Phase250Orbit1D.lean:585`), so the named remainder is false on the whole
family `2^a`.  The proof instantiates the refutation with range
`max X₀ 1` and rewrites `X^(3/2)` by `rpow_three_halves`.

The scout also found that the genuinely H-centred object the docstring
describes does not exist in the tree: under `HrAll` the two are asserted
equal only in a memo, and that equality is not formalised.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase284OrbitHRefuted.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19308 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27745 declarations, 0 non-standard.
- Marker scan on the file: 0 hits.

## Remaining obligations

This refines a NO-GO; it is not progress toward the bound.  The wall
statement has to be redefined H-centrically before it can be attacked.
Erdős 479 remains OPEN.
