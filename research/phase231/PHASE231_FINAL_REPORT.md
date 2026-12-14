# Phase 231 — Kummer round 13: canonical chain, harvest, L(χ₃) Hadamard, finer log table, η on the line

**Date:** 2026-12-14
**Branch:** `erdos-479-phase9`, HEAD `497263a` (Phase 230).

## Results (Muse Ember 1.1 Max subagents)

| File | Tier | Key content |
|---|---|---|
| `Phase231CanonicalChain.lean` | **A** | Terminal chain restated for the canonical `C220` family (honest statement; 169 is spec-ambiguous): `KummerSignedRemainderC231` ⟺ `220` ⟺ `220SM`, `APDevSmall + C231 ⟹ CorrectedAveragedChebotarev169 ⟹ UBAveragedHypFour`, and the canonical master `terminal_package231` (+ k=6/10, abc-form variant). |
| `Phase231Harvest.lean` | **A** | New combination `WeakK229 ∧ FourChiSqLogFive230 ⟹ MixedWeak230 ⟹ KummerSignedRemainder220` and the terminal master with the one-log-weaker a=4 input; new edges `WeakFour230 ⟹ CubicCharSumSmall225` and `FourChiSqLogFive230 ⟹ ∀A, CubicCharSumSmall225 A`; full harvest table of every named hyp with closable/no reasons. |
| `Phase231LChi3Hadamard.lean` | **A** (pieces) + **B** | Mathlib HAS the completed Dirichlet L and its FE: `Ξχ(s) := 3^{s/2}·completedLFunction χ₃ s` proved entire, symmetric `Ξχ(1−s)=Ξχ(s)`, with strip zero correspondence and the `logDeriv` bridge; `PrincipalPartChi230` then follows from two named inputs (`StripBoundL231`, `HadamardXiChi231`+`HadamardRest231`) by proved implications. |
| `Phase231LogTable32.lean` | **A** | 1/32-width computable log table for `n ≤ 128` (validated grid to `k ≤ 160`, width ≤ 1/10000, verified blocks, membership, `cpowBox231_128_lo = −195/32`). |
| `Phase231EtaHalf.lean` | **B** | Exact closed forms at `σ=1/2` (pair integral = `(a^{−s}−(a+1)^{−s})/s`, trig forms, `−e^{−u/2}cos(tu)` antiderivative); tail `≤ 3/32` at 2048 pairs; `PartialReHalf231 ⟹ ‖η(1/2+it)‖ ≥ 1/10`; unconditional `‖η(1/2+it)‖ ≥ 1/100` for `|t| ≤ 3/4` and a consolidated certified-region theorem. |

Lead integration: no collisions this round; two registry entries were docstring false positives (`in`, `axioms`) and were removed.

## Verification evidence

- `lake build`: **exit 0**, **18984 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **24273** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase231_verify_suite.py`: **exit 0**, PASS (31 checks).

## Kummer state

Still open. The weakest sufficient package is now expressible as `WeakK229 ∧ FourChiSqLogFive230` (one log weaker than the master on the a=4 side), with the canonical-family master as the honest terminal statement. Remaining named inputs are unchanged in kind: `WeakK229`, `WeakFour230`/`FourChiSqLogFive230`, `APDevSmallHyp172`, `WeakSignedEquidFour168`, `PPowHyp219`, `PartialReHalf231`, `StripBoundL231`, `HadamardXiChi231`. Erdős 479 remains open.
