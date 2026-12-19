# Phase 338 Final Report

**Module:** [`Phase338KEdgeCorrected.lean`](../../ProofGen/Erdos479/Phase338KEdgeCorrected.lean)
**Plan:** KEdge vertical assembly, corrected form (specific counting constant, `c₀ ≤ c★`).

## What was done

```lean
theorem exists_edgeSeparation237 :
    ∃ cStar : ℝ, 0 < cStar ∧ ∀ c0, 0 < c0 → c0 ≤ cStar → ∀ T, 3 ≤ T →
      StripSeparation236 (2*c0*log(T+2)) (1 - c0/log(T+2)) T ∧
        ChiStripSeparation237 (2*c0*log(T+2)) (1 - c0/log(T+2)) T

theorem KEdgeVertical237_of_le_sep ... : ∃ Ke, 0 ≤ Ke ∧ ∀ c0, 0 < c0 → c0 ≤ cStar → ∀ᶠ X,
    (vertical integral of the Perron integrand) ≤ Ke * X / (log X)^2     -- Ke = 2

theorem exists_KEdgeVertical237_capped :
    ∃ kappa, 0 < kappa ∧ ∃ cStar, 0 < cStar ∧ ∃ Ke, 0 ≤ Ke ∧
      ∀ c0, 0 < c0 → c0 ≤ cStar → ∀ᶠ X, ... ≤ Ke * X / (log X)^2
```

`exists_edgeSeparation237` assembles both edge separations for `c₀ ≤ c★` from
`stripSeparation236_edge237` (Phase 333), `exists_Lchi3_zfr_log_width235` and
`exists_smallStripLChi3ZeroFree237_zkr237` via `chiStripSeparation237_of_im_le237`.
The capped vertical bound then uses the uniform half-band bound (Phase 335) with
`σ₀ = sigma199 c T`, `T = (log X)^4`, and the pole-integral estimate.

## Corrections

The first attempt's arithmetic diagnosis ("`Ke = 2` impossible") was wrong: the
first Perron summand is `htermP/2`, so the total is `2·(X/log²/2 + X/(2log²)) = 2X/log²`
and `Ke = 2` is correct.  The final proof also needed explicit composition
continuity (`fun_prop`), `uIoc` measurability, and a clean real-part extraction for
the pole term.

## Verification

- Single-file: `lake env lean` exit 0 (one unused-binder warning), marker hit docstring-only.
- Full gate: `lake build` exit 0, 19412 jobs, zero `sorry` warnings.
- Axiom audit: 27867 declarations, 0 non-standard; all three theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## Remaining obligations

The full `KEdgeVertical237 κ` for arbitrary `κ` and all `c₀` remains OPEN (needs a
below-band `L¹` bound / local zero count).  `DedekindPsiRate226` remains OPEN.
Erdős 479 remains OPEN.
