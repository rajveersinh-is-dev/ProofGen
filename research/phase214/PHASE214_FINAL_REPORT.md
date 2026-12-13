# Phase 214 — Fine log table to 128 and coarse table to 256

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `1664732` (Phase 213,
18848 jobs, 22306 declarations).

## Results (muse ember round, both Tier A)

| File | Content |
|---|---|
| `Phase214LogTableFine.lean` | 1/16-width explicit computable log table for `n ≤ 128`: one order-6 Taylor enclosure of `exp(1/16)` raised to powers (width ≤ 1/10000 for `k ≤ 80`), decidable threshold chain `k214` (cap 80 — the brief’s cap 40 is mathematically impossible since `⌊16 log 128⌋ = 77`), `logI214` width 1/16 by `rfl`, table check in 16-case `norm_num` chunks (kernel `decide` cannot reduce ℚ comparisons here), membership `mem_logI214`, and `cpowBox214_128_lo = −195/32` by `norm_num`. |
| `Phase214LogTable256.lean` | 1/4-width computable table to `n ≤ 256`: grid to `k ≤ 45` with sharpened 10⁻⁸ quarter bounds (Phase 212’s crude `Hi22 = 246` would break tiling at 245), threshold chain `k214b` (cap 45), width 1/4, four verified 64-case blocks, membership `mem_logI214b`, `cpowBox214b_256_lo = −115/16`. |

## Wall-1 assessment

Both documented log-table bottlenecks are removed: a 1/16-width table to 128 (for K=64 certificates) and a 1/4-width table to 256 (for K=128 tails). Next: re-run the K=64 kernel boxes over `[1/2,1]×[3/4,2]` with `logI214` and assemble.

## Verification evidence

- `lake build`: **exit 0**, **18852 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **22390** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase214_verify_suite.py`: **exit 0**, PASS (13 checks).
