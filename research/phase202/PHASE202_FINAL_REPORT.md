# Phase 202 — First moment and interval probe

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `385d8a4` (Phase 201,
18802 jobs, 21587 declarations).

## Results

| File | Tier | Content |
|---|---|---|
| `Phase202FirstMoment.lean` | **A** | Truncated first moment `Σ_{\|Im ρ\|≤T} m/‖ρ‖ ≤ C·log²(T+2)` (dyadic layers, monotone partials); winding-identity local count with exact error `Σ_{ball} m ≤ r·M` (uniform-in-truncation hypothesis documented as not derivable without first-moment summability); **comparison theorem** `¬ ∀ T≥3, c/logT·(C log²(T+2)) ≤ C′c`: the moment route misses `LocalZeroCountHyp184` by exactly a factor `log T`. |
| `Phase202IntervalProbe.lean` | **B** | Explicit rigorous lower bounds: `1/3000 ≤ ‖Γ(1/4+iy/2)‖` (`\|y\|≤2`, constant not the requested 1/10), `1/100 ≤ ‖1−2^{1−s}‖` for `\|Im s\|≤2`, `‖s−1‖≥1/4`. Inventory: **no interval arithmetic / ball arithmetic** in Mathlib (only order-theoretic intervals and hard-coded exp/log/π bounds); compact-strip zero-freeness still needs `‖η‖` lower bound or certified numerics. |

## Wall-1 assessment

The first-moment route is now quantitatively closed: it yields count
`≤ C·c·log T` against the constant budget `C′·c`, so it cannot
discharge `LocalZeroCountHyp184` (formalized, Tier A). The compact
strip needs either certified numerics (absent) or an `η` lower bound
(hard). The `(log)²`-width zero-free region remains the unconditional
endpoint in the tree; the sharp `1/log` width remains unproved.

## Verification evidence

- `lake build`: **exit 0**, **18806 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **21606** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase202_verify_suite.py`: **exit 0**, PASS (13 checks).
