# Phase 208 — Middle tiling and correlated pair enclosure

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `6fb7df8` (Phase 207,
18826 jobs, 21807 declarations).

## Results (muse ember round)

| File | Tier | Content |
|---|---|---|
| `Phase208MiddleTiling.lean` | **A** | `‖η(s)‖ ≥ 1/20` on `[1,3/2]×[−2,2]` by 24 certified boxes (K=2, scale-16 exp, per-box tail `≤B/4` at σ≥1 and `≤4B/25` at σ≥5/4, `norm_num` certificates). With Phase 207, the η lower bound now covers `[1,2]×[−2,2]`. |
| `Phase208PairTaylor.lean` | **A** | Exact integral form `(2k+1)^{−s}−(2k+2)^{−s}=s∫x^{−s−1}`; correlated pair enclosure; width comparison: `Σ widths ≤ 54(wσ+wt)+324` (correlated) vs `≤6804` (independent) — >14× smaller in the regime; and a certified box **`‖η(s)‖ ≥ 1/100` on `[1/2,9/16]×[−1/8,1/8]`** proved analytically at K=512 (`Re η ≥ 217/2304 − 3/80 ≈ 0.0567`). |

Lead integration: the parallel files collided on 3 names (`etaPartialIm208`,
`etaPartialReal208`, `mem_etaPartial208`); the PairTaylor copies were renamed
with a `P` suffix (statements unchanged) and everything re-audited.

## Wall-1 assessment

Covered η regions: `[1/2,9/16]×[−1/8,1/8]`, `[1,2]×[−2,2]` (all with explicit
positive constants). Remaining for `EtaLowerBound203`: `[9/16,1]×[−2,2]` and
the wider-`t` part of `[1/2,9/16]`. The correlated enclosure removes the width
bottleneck for these. The `1/log` zero-free width remains conditional.

## Verification evidence

- `lake build`: **exit 0**, **18830 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **21929** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase208_verify_suite.py`: **exit 0**, PASS (13 checks).
