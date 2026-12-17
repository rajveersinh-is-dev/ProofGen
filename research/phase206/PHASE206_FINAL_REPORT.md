# Phase 206 — Log grid to 1024 and first certified η box

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `8b433f2` (Phase 205,
18818 jobs, 21723 declarations).

## Results

| File | Tier | Content |
|---|---|---|
| `Phase206LogGrid.lean` | **A** | Validated quarter-grid `exp(k/4)` for `k ≤ 40` (one Taylor enclosure of `exp(1/4)` raised to powers, width ≤ 1/1000) and rational `log n` enclosures of width ≤ 1/4 for all `2 ≤ n ≤ 1024` via a `Nat.find` bracketing lemma (no case analysis over n). |
| `Phase206EtaBox.lean` | **B** | Complex-η enclosure API per box (`cexp` Re/Im inclusion for arbitrary boxes, interval summation, cpow exponent boxes, pair boxes, tail ball) and a fully certified single box: **`‖η(s)‖ ≥ 1/10` on `[3/2,2]×[−1/2,1/2]`** (`eta_lower_right_strip206`), with the numeric certificate `(1/10 : ℚ) ≤ (etaEnclosure206 4).1.lo` by `norm_num`. |

## Honest limits

- Full `[3/2,2]×[−2,2]` needs a tiling into `t`-strips with per-strip certificates and sharper `log n` intervals than the 1/4-wide grid (documented at `Phase206EtaBox.lean:42-50`).
- The middle strip `[1/2,3/2]` is untouched; `EtaLowerBound203` remains unproved.
- The `1/log` zero-free width remains conditional.

## Verification evidence

- `lake build`: **exit 0**, **18822 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **21755** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase206_verify_suite.py`: **exit 0**, PASS (13 checks).
