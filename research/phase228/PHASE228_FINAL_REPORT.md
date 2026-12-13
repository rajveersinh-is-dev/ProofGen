# Phase 228 — Kummer round 10: discovery hunt

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `9cb7b11` (Phase 227).

## Results (Muse Ember 1.1 Max subagents, five discovery lenses)

| File | Tier | Discovery |
|---|---|---|
| `Phase228Discover1.lean` | **A** (disproof) | `CubicReciprocityZero227` and `CubicReciprocityOne227` are **FALSE as defined** (no `Primary` hypothesis); counterexample at p=43 proved. Corrected primary-restricted `Zero228`/`One228` named open, arithmetic restatements proved, Phase 224 bridge repaired. |
| `Phase228Discover2.lean` | **A** | **`KummerSignedRemainderGeo228`** (only a geometric subsequence, scale `o(X/logX)`) ⟹ full `DensityHypFour` (geo→∀ upgrade via block bracketing + sector monotonicity + `π(X)≤4R·π(X_j)`), then the full terminal masters `A_infinite_of_...`. Strictly weaker than `KummerSignedRemainder220` in scale and quantifier. |
| `Phase228Discover3.lean` | **A** | The repaired a=4 statistic in five exact faces (Cauchy defect `ΣN_v²−N²/ℓ ≥ 0`, centered pairs, off-diagonal, Parseval, old form minus principal floor); correction: the sketched `(1/2)(...)` form is wrong (true harmonic term `N²/ℓ−N`); ℓ=3 `Re` part `o(X²/log²X)` (Tier B); `FourCenteredPairsHyp228` iff `FourPartHyp225` and feeds the master. |
| `Phase228Discover4.lean` | **A** | **`WeakKummerHyp228`** (both centered sums `≤ C·X·logX`) ⟹ `KummerSignedRemainder220` (`weakened_suffices228`); scale `X logX` intermediate between heuristic `X loglogX/logX` and the master `X√X/log⁶`. Honest caveat: a=4 least-root numerics do not support plausibility (labelling sensitivity). |
| `Phase228Discover5.lean` | **A** | **Additive 3-4-1 for `ζ_K` proved for every number field** (log-derivative form), σ-term bound, and a sharp-width replay for `ζ_K` reduced to two named inputs with the six absent foundations documented. |

## Verification evidence

- `lake build`: **exit 0**, **18956 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **23926** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase228_verify_suite.py`: **exit 0**, PASS (31 checks).

## Kummer state

Still open, but round 10 substantially weakened what is needed:
`WeakKummerHyp228` (scale `X log X`, both centered sums) suffices for
`KummerSignedRemainder220`, and a geometric-subsequence `o(X/logX)` form suffices
for the full density chain. Round 11 should attack `WeakKummerHyp228` directly.
Erdős 479 remains open.
