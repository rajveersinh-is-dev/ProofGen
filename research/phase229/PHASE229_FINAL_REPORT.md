# Phase 229 — Kummer round 11: weak targets, odd-k base-2 track, PPow census

**Date:** 2026-12-14
**Branch:** `erdos-479-phase9`, HEAD `d32a27a` (Phase 228).

## Results (Muse Ember 1.1 Max subagents; the round survived a server restart)

| File | Tier | Key content |
|---|---|---|
| `Phase229WeakKummer.lean` | **A** | New strictly-weaker sufficient input `MixedWeak229` (a=k at weak `X logX` scale ∧ a=4 at master scale) ⟹ `KummerSignedRemainder220` (`master_of_uniformEquidPair229`), implied by `WeakKummerHyp228`; `WeakKummerHyp228` ⟺ summed χ² `O(X logX)`; weak-scale links from `UniformEquidK227`/new `UniformEquidFour229`; ℓ=3 split. Correction: `UniformEquidK227` alone does not control the a=4 statistic. |
| `Phase229DSq.lean` | **B** | Premise correction: all three fibre densities do NOT follow from PIT over ℚ (`S₃` lumps ω/ω²). Proved: `D = (2/√3)Im S₁`, adversarial obstruction (`D/N→2/3`), fibre densities ⟺ `D·logX/X→0` (named), and conditionally `D² = o(X²/log²X)`, `χ²_repaired = o(X²/log²X)` at ℓ=3; exact scale gap `√X(logX)⁴`. |
| `Phase229Geo.lean` | **A** (see file) | Geometric-subsequence package on top of Phase 228 (constant-form threshold for the block-bracketing upgrade). |
| `Phase229OddK.lean` | **A** | Odd-k base-2 architecture: `2` is never an ℓ-th power in ℚ(ζ_N) (proved, exception check); `[M2 ℓ:ℚ] = ℓ(ℓ−1)` with `M2field = Falpha` (so `[M2:M4]=1`); base-2 split characterization `ℓ∣p−1 ∧ 2^{(p−1)/ℓ}=1` equivalent to the base-4 form; Galois PIT + split density `1/(ℓ(ℓ−1))`; reciprocal-pair anchor `pq ∈ A k` for every k. |
| `research/phase229/computational/` | evidence | PPow census (exact, no giant factoring): 157/181 k pass at every tested p≤5000; all failures at p≤7; no failure at p≥11; no new family. |

Lead integration notes: `Phase229OddK.lean` needed two orientation fixes in the full-build context
(`Nat.mul_div_left`/`right` argument shapes differ from the standalone elaboration), and one registry
entry (`supplies`, a structure field) was dropped from the axiom registry.

## Verification evidence

- `lake build`: **exit 0**, **18964 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **24034** declarations, **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**.
- `phase229_verify_suite.py`: **exit 0**, PASS (25 checks).

## Kummer state

Still open. The weakest sufficient target so far is `MixedWeak229`, and the geometric
subsequence form remains available. The recurring wall is relative equidistribution over
ℚ(ω)/ℚ(ζ_ℓ) (Hecke PIT with rate). Erdős 479 remains open.
