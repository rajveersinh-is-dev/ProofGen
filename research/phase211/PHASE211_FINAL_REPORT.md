# Phase 211 — t-dependent zones and computable log table

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `f9c36f7` (Phase 210,
18838 jobs, 22135 declarations).

## Results (muse ember round)

| File | Tier | Content |
|---|---|---|
| `Phase211ComputableLog.lean` | **A** | Explicit computable log table for `n ≤ 64`: `k211` decidable threshold chain, `logI211 n = [k/4,(k+1)/4]`, membership `mem_logI211` against the validated exp grid, width 1/4, and `norm_num` sanity certificates (`cpowBox211_37_lo = −75/16`) that the opaque table blocked in Phase 210. |
| `Phase211TDependentZones.lean` | **B + C** | `t`-dependent zones with period `e^{2π/t}`: zone index/spec, amplitude bound `\|σcosθ+t sinθ\| ≤ √(σ²+t²)` (sharp in every zone), **corrected antiderivative** `d/dx[(σ sinθ − t cosθ)/t] = (σcosθ+t sinθ)/x` (the brief’s formula missed the `1/x`), exact weighted identity `∫wB = W A\| − ∫ σ w A`, per-zone integral bounds; zone-1 bracket `≥1/10` for `3/4≤\|t\|≤1`; **honest obstruction** `zone_net_negative211`: the coarse uniform-bracket net at K=2048 is ≈ −0.547 < 0, so this scheme cannot certify positivity there (numerically `Re η ≈ 0.6`; needs exact per-zone cancellation with non-contiguous pairs). |

## Wall-1 assessment

The computable-log brick removes the kernel-evaluation blocker (Phase 210) for `n ≤ 64`
(`K ≤ 32`). The `t`-dependent zone brick delivers the infrastructure and the exact
identity, plus a proved obstruction for the coarse bracket scheme in `|t|∈[3/4,1]`.
The remaining uncovered η region stays `[1/2,1]×(|t|∈[3/4,2])`; closing it needs the
exact per-zone cancellation bookkeeping. The `1/log` zero-free width remains conditional.

## Verification evidence

- `lake build`: **exit 0**, **18842 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **22202** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase211_verify_suite.py`: **exit 0**, PASS (13 checks).
