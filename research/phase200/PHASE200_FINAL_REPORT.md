# Phase 200 — Small-height ZFR and ψ-rate wiring

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `7e1e2ef` (Phase 199,
18794 jobs, 21539 declarations).

## Results

| File | Tier | Content |
|---|---|---|
| `Phase200SmallHeight.lean` | **A** | Zero-free region at `|Im| ≥ 1/2`: `exists_riemannZeta_ne_zero_log_sq_small_height200 : ∃c>0, ∀s, 1/2≤|Im s| → Re s ≥ 1−c/log²(|Im s|+2) → ζ s ≠ 0`. Auxiliary extensions: digamma log bound at `1/4≤|Im|`; restricted principal part at `1/2≤|t|` (K explicit); third-slot bound at `1/2≤|t|`; arithmetic core with `0<L`. |
| `Phase200PsiRateWired.lean` | **B** | `psiRate_of_named200` (+`_half`): `psiRate173` from `VerticalLogDerivBound199 Cv` + `SmallStripZeroFree200 c0` + `HorizontalEdgeBound200 Ch`. Tier-C pieces proved: rectangle split `zf_rect200`, vertical piece at general edge, exponential balance, vertical balance, horizontal-edge integral from the named bound, full Perron assembly with jump absorption and explicit final constant `801 + (2π)⁻¹(Cv+2)`. |

## Honest scope

- The `|Im| ≤ 2` rectangle nonvanishing is the compact named input
  `SmallStripZeroFree200` (contains the unformalized first-zero fact
  `|Im ρ₁| ≈ 14.13`; `Re ≥ 1` is free from Mathlib). Phase 200 shrank
  the provable part of the ZFR to `|Im| ≥ 1/2`, so this compact input
  now only concerns `|Im| ≤ 1/2`.
- The horizontal-edge pointwise bound is not derivable from the
  vertical-integral input (local zero count wall, proved obstruction
  in Phase 199), so it remains named.
- The sharp `1/log` width is still NOT proved: the `(log)²` width is
  what is unconditional.

## Verification evidence

- `lake build`: **exit 0**, **18798 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **21556** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase200_verify_suite.py`: **exit 0**, PASS (13 checks).
