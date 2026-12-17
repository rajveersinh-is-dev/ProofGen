# Phase 213 — Zone cancellation bookkeeping and K=64 kernel certificates

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `c682116` (Phase 212,
18844 jobs, 22237 declarations).

## Results (muse ember round)

| File | Tier | Content |
|---|---|---|
| `Phase213ZoneCancel.lean` | **A** | Telescoped zone identity `∫₁^X wB = X^{-σ}A(X) − A(1) + σ∫₁^X wA` (proved; the brief’s `−σ` sign corrected); exact boundary/antiderivative cancellation giving `∫₁^X wB ≥ −4`; pair/gap decomposition `pairSum = (full + alternating)/2` linked to `Re(etaPair203)`; alternating mass `≤3`; and the honest conclusion `exact_bookkeeping_negative213`: at `t=3/4`, `−7/2 < 0` lower bound for every finite pair part — no positivity from absolute-block bounds. |
| `Phase213KernelBoxes.lean` | **B** | K=64 kernel-computable enclosure with the explicit `logI212` table (`norm_num` on 64 pairs works now); tail ball corrected to the honest uniform `9/22`; four box certificates: **box c `[3/4,49/64]×[3/4,49/64]`: `‖η‖ ≥ 1/10` (positive)**, boxes a/b/d negative (`−1/20, −3/10, −1/12`) because quarter-width logs inflate the enclosure (a finer 1/16 table would likely flip them). |

## Wall-1 assessment

The exact-cancellation route is now closed with a proved negative certificate, and the kernel-certificate route works (one positive box) but is lossy at quarter-width logs. The remaining η region `[1/2,1]×(|t|∈[3/4,2])` still lacks a certificate scheme that beats these obstructions. The `1/log` zero-free width remains conditional; the unconditional endpoint is the `(log)²`-width ZFR.

## Verification evidence

- `lake build`: **exit 0**, **18848 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **22306** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase213_verify_suite.py`: **exit 0**, PASS (13 checks).
