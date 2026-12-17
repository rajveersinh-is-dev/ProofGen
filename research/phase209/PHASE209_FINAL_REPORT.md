# Phase 209 — Lower-middle and wider-t η bounds

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `84f53d3` (Phase 208,
18830 jobs, 21929 declarations).

## Results (muse ember round)

| File | Tier | Content |
|---|---|---|
| `Phase209LowerMid.lean` | **A** | `‖η(s)‖ ≥ 1/100` on `[9/16,1]×[−1/8,1/8]`: generalized secant sum `≥47/96`, sharper cos bracket `σcosθ+t sinθ ≥ 63/512`, sharp tail `≤1/24` at K=512 (needs the fractional bound `1024^{−9/16} ≤ 1/48`, proved by `48^16 ≤ 2^90`); `Re η ≥ 913/49152 ≈ 0.0186`. |
| `Phase209WideT.lean` | **B** | `‖η(s)‖ ≥ 1/100` on `[1/2,9/16]×[−1/2,1/2]` via zone-wise bracket bounds (`1/3`, `−1/5`, `−2/5`, `−1/2`, `−4/5` by Cauchy) from `sin θ ≥ θ−θ³/6`, `cos θ ≥ 1−θ²/2`, π-reflection `157/50<π<63/20`, weight telescoping and tail `≤1/20`. Wider-`t` bracket can be negative (documented: no uniform positive bracket for `|t|≤1`). |

Lead integration: `tail_le209_512`, `norm_le209`, `re_etaPair_ge209` collided between the
parallel files; the WideT copies were renamed with a `W` suffix (statements
unchanged) and everything re-audited.

## Coverage summary (η lower bound, explicit constants)

- `[1/2,1]×[−1/8,1/8]`: **≥ 1/100**
- `[1/2,9/16]×[−1/2,1/2]`: **≥ 1/100**
- `[1,2]×[−2,2]`: **≥ 1/20**

Remaining for `EtaLowerBound203`: `[1/2,1]` with `|t|` between `1/2` and `2`.

## Verification evidence

- `lake build`: **exit 0**, **18834 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **22012** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase209_verify_suite.py`: **exit 0**, PASS (13 checks).
