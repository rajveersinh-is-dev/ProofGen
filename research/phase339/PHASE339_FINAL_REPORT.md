# Phase 339 Final Report

**Module:** [`Phase339GoodHeightEdge.lean`](../../ProofGen/Erdos479/Phase339GoodHeightEdge.lean)
**Plan:** horizontal edge at a good height, conditional reduction.

## What was done

```lean
def KEdgeBoundGoodHeight237 (κ : ℝ) : Prop := ...

theorem dedekindPsiRate226_of_edgeGoodHeight237 {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : counting error at θ = 1/2) (hedge : KEdgeBoundGoodHeight237 κ) :
    DedekindPsiRate226

theorem dedekindPsiRate226_of_edgeGoodHeight237_auto
    (hedge : KEdgeBoundGoodHeight237 (Classical.choose counting_three237)) : DedekindPsiRate226
```

The predicate is the vertical + two horizontal Perron edge integrals at a good
height `Tg ∈ [height199 X, 2·height199 X]` (good for both `ζ` and `L(χ₃)` zeros),
bounded by `Ke·X/(log X)²`.  The reduction re-runs the Phase 237 edge-to-rate
argument at `Tg`: decay `X^{σ₀'} ≤ X·exp(−(c₀/2)logX/log(T+2))`, separation at
`Tg` (Phase 333/338), constants ×4 (pole) and ×8 (band), Perron balance at
`Tg ≥ T`.

Supporting: a **new** good-height selection for `L(χ₃)` zeros
(`exists_good_height_both339`, from the weighted χ zero count
`middle_weight_sum_le234`, `Phase234XiChiAffine:95`); the tree had only the ζ
selection.

## Corrections (verified against source)

- There is no `L(χ₃)` good-height selection in the tree; the χ margin here is
  `goodHeightChiConst339 := 1/(32·chiCountConst339+1)`, not `goodHeightConst235`
  (the two count constants are unrelated).
- `dedekindPsiRate226_of_edgeGoodHeight237` keeps the source's counting-package
  binders (`hκ, hC, hbound`); an `_auto` variant at
  `Classical.choose counting_three237` mirrors `dedekindPsiRate226_of_edge237_auto`.

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker hit docstring-only.
- Full gate: `lake build` exit 0, 19414 jobs, zero `sorry` warnings.
- Axiom audit: 27870 declarations, 0 non-standard; standard axioms only.

## Remaining obligations

The predicate differs from fixed-height `KEdgeBound237` only by selecting `Tg`;
it is OPEN, so `DedekindPsiRate226` is not proved. No infinitude.
Erdős 479 remains OPEN.
