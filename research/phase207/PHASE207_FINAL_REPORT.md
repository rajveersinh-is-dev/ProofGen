# Phase 207 — Right-rectangle tiling and middle-strip box (muse ember round)

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `0bc999e` (Phase 206,
18822 jobs, 21755 declarations).

## Results

| File | Tier | Content |
|---|---|---|
| `Phase207Tiling.lean` | **A** | The Phase 206 enclosure re-run per `t`-strip `[j/2,(j+1)/2]`, j=−4..3, with eight `norm_num` certificates, assembled by case split: **`‖η(s)‖ ≥ 1/10` on the whole rectangle `[3/2,2]×[−2,2]`** (`eta_lower_right_rect207`). Worst strips (numerically ≈0.1116) still clear 1/10; no weakening needed. |
| `Phase207MiddlePrep.lean` | **A** | **Certified middle-strip box**: `‖η(s)‖ ≥ 1/20` on `[1,5/4]×[−1/4,1/4]` (`eta_lower_middle_box207`), certificate at K=2 pairs with new 1/16-width validated log intervals (`expStep207`); K=512 API and tail bounds (`≤1/768` at σ≥1; `≤3/16` at σ≥1/2) also proved. Key finding: at K=512 interval widths accumulate past the value, so the certificate is vacuous beyond K≈8 (documented). |

Lead integration notes: the two parallel files collided on 12 shared declaration
names; the MiddlePrep declarations were renamed with an `M` suffix (no statement
changes) so both can live in the same namespace. All names re-audited.

## Wall-1 assessment

The validated-numerics route now covers the right rectangle `[3/2,2]×[−2,2]` and
a first middle-strip box. The remaining region for `EtaLowerBound203` is the
middle `[1/2,3/2]` (needs narrow-box tiling with fine log intervals; the width
accumulation at large K is the documented bottleneck). The `1/log` zero-free
width remains conditional.

## Verification evidence

- `lake build`: **exit 0**, **18826 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **21807** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase207_verify_suite.py`: **exit 0**, PASS (13 checks).
