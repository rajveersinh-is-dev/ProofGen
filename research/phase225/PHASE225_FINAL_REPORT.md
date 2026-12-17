# Phase 225 — Kummer round 7: repaired χ², exact ℓ=3, Type-II boxes, signed master

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `6864cc2` (Phase 224).

## Results (Muse Ember 1.1 Max subagents)

| File | Tier | Key content |
|---|---|---|
| `Phase225ChiSqRepair.lean` | **A** | Repaired χ² (principal `j=ℓ` deleted): `χ²_repaired = χ²(4) − N²/(2ℓ)`; Parseval and `μ_ℓ` forms proved; the truth-gate floor `N²/(2ℓ) ≤ χ²(4)` formalized; `OffDiagChiSqRepairedHyp225 → KummerSignedRemainder220` and its converse (tight modulo the proved diagonal). |
| `Phase225EqualPair.lean` | **A + B** | Exact pair identities, `N ≤ EP ≤ N²`, ℓ=3 decomposition `EP₃ = (N₁²+M²/2)+D²/2`, `EqualPairThreeCentered ↔ CubicCharSumSmall225`, `Im S₁ = (√3/2)D`; densities `N₁·logX/X → 1/6`, principal `~ X²/(12log²X)` (confirming the truth gate). |
| `Phase225ThreeExact.lean` | **B + A cond.** | Exact ℓ=3 term `= (2/3)‖S₁⁽⁴⁾‖ + k-part`; Hecke-sum identification under coherence; `threeTerm_reduced225` (ℓ=3 canonical deviation `O(X/log²X)` under named reciprocity + Hecke rates); scale witness that Phase 220's qualitative rate is short. |
| `Phase225TypeIIBox.lean` | **A** | `TypeIIBoxDecomp224` proved: exact dyadic cut-grouping, leftover bound, the exact isolation point for sharpening, non-coprime remainder `≤ Q²·(…)²`. Error `E225` not at target scale (documented). |
| `Phase225SignedAssembly.lean` | **A** | Minimal set: `KChiSqOnly225` + `FourPartHyp225` ⟹ `KummerSignedRemainder220` (`master_of_named225`); a=4 exact bound `≤ X/2 + (3/2)logX` with proved gap identities (an `O(X/logX)` a=4 input does NOT suffice); bonus `¬DyadicChiSqHyp221` from the floor. |

## Verification evidence

- `lake build`: **exit 0**, **18926 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **23498** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase225_verify_suite.py`: **exit 0**, PASS (31 checks).

## Kummer state

`KummerSignedRemainder220` remains open, now with the cleanest named set:
`KChiSqOnly225` (a=k χ²) + `FourPartHyp225` (repaired a=4 χ²), both χ²-scale statements,
plus the reciprocity/Hecke-rate inputs for the ℓ=3 term. The a=4 floor is repaired
and the principal term is proved to be Θ(X²/log²X) exactly. Erdős 479 remains open.
