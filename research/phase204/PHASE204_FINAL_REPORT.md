# Phase 204 — Validated-numerics foundation: interval core + real η bounds

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `13f0de6` (Phase 203,
18810 jobs, 21631 declarations).

## Results

| File | Tier | Content |
|---|---|---|
| `Phase204Interval.lean` | **A** | `RatInterval` (rational endpoints, validity), membership `Mem`, subset; containment-preserving `add`, `neg`, `sub`, `mul` (sharp four-product), `pow`, `inv` (positive), `div`, `abs`, `exp`. Rigorous `exp` inclusion for every rational: `expTaylor`/`expRem` from Mathlib `Real.exp_bound`, and range reduction `exp a = (exp(a/N))^N` for arbitrary `a`. Demos: `2.7 ≤ exp 1 ≤ 2.72`, `3.08 ≤ exp 1 + exp(−1) ≤ 3.09`. Trig deferred: no certified π/sin/cos intervals in Mathlib. |
| `Phase204EtaNumeric.lean` | **A (real segment)** | Pair positivity for every real `σ>0`; `η(x) = Σ′_k P_k(x)`; partial sums ≤ η; explicit rational bounds `0.29 ≤ η(1/2)` (K=4), `1/3 ≤ η(1/2)` (K=8), `1/2 ≤ η(1)`. Header documents why complex `s` needs 2-D interval boxes. |

## Wall-1 assessment

This starts the validated-numerics foundation that the compact-strip input
requires: a working interval core with certified `exp`, and the first rigorous
real-η lower bounds. Remaining for `EtaLowerBound203`: sin/cos interval
machinery (certified π) and a 2-D box subdivision of `[1/2,2]×[−2,2]` with
complex η enclosure. The `1/log` width remains unproved.

## Verification evidence

- `lake build`: **exit 0**, **18814 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **21677** declarations, **0** non-standard
  (registry names namespace-qualified: `ProofGen.Erdos479.RatInterval.*`).
- `Statement.lean`: **0-byte diff**.
- `phase204_verify_suite.py`: **exit 0**, PASS (13 checks).
