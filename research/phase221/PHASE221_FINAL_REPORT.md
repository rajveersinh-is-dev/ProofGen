# Phase 221 — Kummer round 3: named-input reduction

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `75eaffc` (Phase 220).
**Source:** round-2 outputs / KUM reports.

## Results (Muse Ember 1.1 Max subagents)

| File | Tier | Content |
|---|---|---|
| `Phase221DyadicCS.lean` | **A** | Exact Parseval for signed sums (`Σ_{j≠0}‖S_j‖² = 2ℓ·Σ_v(N_v−N/(2ℓ))²`), CS assembly `‖(2ℓ)⁻¹Σ S_j‖ ≤ √χ²`, per-level `kummerSignedDev ≤ √χ²(4)+√χ²(k)`, ℓ-summed arithmetic. **`KummerSignedRemainder220_of_dyadicChiSq221`**: one named input `DyadicChiSqHyp221` (summed χ² ≪ X^{3/2}/(logX)⁶) suffices. Correction: a *uniform per-level* χ² bound is X^{1/4} too weak; the summed form is needed. |
| `Phase221MediumL.lean` | **A** | `KummerBDHHyp221 C A k` exactly stated; medium tranche `≤ 2√C·X/(logX)²` for `A≥4`; **`KummerSignedRemainder220_of_BDH221`** (with named small/large tranches); proved diagonal bounds and a scale audit. |
| `Phase221SignedCollapse.lean` | **A+B** | General-ℓ exact identities: `Σ_j S_j = 2ℓN₁`, `N₁−N/(2ℓ) = (2ℓ)⁻¹ReΣ_{j≠0}S_j`; a=4 doubling and the documented correction (`j=ℓ` contributes N, so `Σ_{j≠0,ℓ} = 2Σ_{j=1}^{ℓ−1}`; `N₁−N/ℓ = ℓ⁻¹Σ_{j=1}^{ℓ−1}S_j⁽⁴⁾`); per-prime `ε_p = z_p^ℓ ∈ {±1}` and the exact `S_{j+ℓ}` split; remainder split `KummerSignedRemainder221SC ⟺ FourSigned ∧ KSigned` (equivalent to 220 and its SM variant) + downstream link. |
| `Phase221GroupedSum.lean` | **B** | Multiplicity bounds `φ(d)·multWeight ≤ m/2` and `#{ℓ : d∣2ℓ} ≤ 1+X/d` (unconditional); grouped main sum under named `QuadGrouped221` + `BVChi166`; summed theorem with **exponent exactly A (no log loss)** from `Σ multiplicity/φ` being controlled. |
| `Phase221DedekindRate.lean` | **B** | Uniformity audit: no unconditional ℓ-range (qualitative PIT only; proved `pit_not_imply_psiRate221`). Unconditional fragments: `ζ_K`-extension growth on `Re≥1`, `ψ_K(x)−x=o(x)`. Conditional `DedekindNZHyp221` ⟹ summed split deviation `≤ C₂X/(logX)²` for `ℓ ≤ (log X)^A`, `A<1/4`. |

Lead integration notes: 4 parallel-file name collisions (`chiSq221`, …) renamed with per-file suffixes; `Phase221GroupedSum` was finished late and is now imported; a full-build failure was traced to **four stale `lean` processes holding ~18 GB** (not corrupted artifacts) and resolved by killing them.

## Verification evidence

- `lake build`: **exit 0**, **18888 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **23029** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase221_verify_suite.py`: **exit 0**, PASS (31 checks).

## Kummer state

`KummerSignedRemainder220` is now implied by EITHER
`DyadicChiSqHyp221` (single BDH-strength χ² input) OR
`KummerBDHHyp221` + named tranches. Both are open, but the target has been
strictly reduced to well-posed named inputs with the full downstream chain
proved. Erdős 479 remains open.
