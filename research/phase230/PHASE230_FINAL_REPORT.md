# Phase 230 — Kummer round 12: consolidation, weak a=4, geo threshold, Dedekind Perron, relative PIT

**Date:** 2026-12-14
**Branch:** `erdos-479-phase9`, HEAD `d8653a5` (Phase 229).

## Results (Muse Ember 1.1 Max subagents)

| File | Tier | Key content |
|---|---|---|
| `Phase230Consolidate.lean` | **A** | One reference master `terminal_package230` (MixedWeak229 + APDevSmall + WeakSigned + PPowHyp219 + finite side ⟹ (A k).Infinite), the weakest downstream `terminal_package230_geoConst`, sharp-signed and full-Weak variants, k=6/10 corollaries, proved equivalence graph (`PPowHyp219 ⟺ ω₄>0 eventually`, `AbcPow10 → PPowHyp219`, signed ⟺ weak-half, mixed ⟺ summed), and an inventory of every live named hypothesis by wall. |
| `Phase230WeakFour.lean` | **A** | Correction: the weighted `(2ℓ)⁻¹` form is not what the master consumes. Formalized `WeakFour230` (`∑√χ² ≤ CX/log²`), the new `FourChiSqLogFive230` (one log weaker) sufficient for it, chain `FourRepChiSq225 → FourChiSqLogFive230 → WeakFour230`, and `MixedWeak230 ⟹ KummerSignedRemainder220`. |
| `Phase230GeoConst.lean` | **A** | Sharp geometric threshold doubled to `c_star = δ/2` (sharp PNT conversion), proved exact for the route (residual iff `c<δ/2`; factor 1 the infimum). Bundled `KummerSignedRemainderGeoConst230` master + corollaries + scale-strictness. |
| `Phase230RelativePIT.lean` | **A** (unconditional pieces) + **B** | Additive 3-4-1 for `L(s,χ₃)` proved (`2(1±cosθ)²` per term), principal mod-3

transfer of the σ-term and third slot, `ζ_{ℚ(ω)}-extension = ζ₁·L(s,χ₃)` on `Re>θ`, and `L(s,χ₃)` zero-free at `1/log` width conditional on the single named `PrincipalPartChi230` (Hadamard for a Dirichlet L). |
| `Phase230PsiKPerron.lean` | **A/B** | Λ_K series `HasSum`; **Λ-Perron for ψ_K proved unconditionally per field** (`≤200[K:ℚ]X(1+logX)²/T`, counting discharged); rectangle identity + edge bound conditional on named `ZKRect230` (no zero-free strip for ζ_K yet). |

Lead integration: one collision (`geoConst230_of_sectorSplit_geo228`) renamed in Consolidate with a `CO` suffix; stale Lean processes killed before the final build.

## Verification evidence

- `lake build`: **exit 0**, **18974 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **24153** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase230_verify_suite.py`: **exit 0**, PASS (31 checks).

## Kummer state

Still open. The weakest sufficient package is now `MixedWeak230` (or the geometric constant form with `c < δ/2`). Remaining named: `WeakK229`, `WeakFour230`, `APDevSmallHyp172`, `WeakSignedEquidFour168`, `PPowHyp219`, `PrincipalPartChi230`, `ZKRect230`. Erdős 479 remains open.
