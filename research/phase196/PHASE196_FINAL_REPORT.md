# Phase 196 — Principal part with log² (Tier A, restricted)

**Date:** 2026-12-13
**Branch:** `erdos-479-phase9`, HEAD `515a7b6` (Phase 195,
18784 jobs, 21484 declarations).

## Result

`Phase196PrincipalPart.lean` (4 theorems):

- `exists_norm_digamma_le_log_of_half_le_re196`: digamma log bound
  extended to `1/2 ≤ Re ≤ 1`, `|Im| ≥ 1` (compact piece by continuity).
- `zeroSummand_re196`: `Re(w·(1/(z−ρ)+1/ρ)) = w·[(σ−β′)/‖z−ρ‖² + β′/‖ρ‖²]`.
- `ZeroPrincipalPartHyp182Restricted196 K`: exactly
  `ZeroPrincipalPartHyp182 K` with `1 ≤ σ` added
  (plus `zeroPrincipalPartHyp182Restricted196_of182`).
- **`exists_zeroPrincipalPartHyp182Restricted196`**: `∃ K ≥ 0`,
  restricted principal part, **unconditional**:
  `Re(ζ′/ζ)(σ+it) ≥ 1/(σ−β) − K·log²(|t|+2)` for `1 ≤ σ ≤ 2`, `|t| ≥ 2`,
  `β` a zero with `β < 1`, `β < σ`.

Route: Phase 195 principal form; other-zero terms dropped as positive
(`β′ < 1 ≤ σ`); `ρ₀` term `≥ 1/(σ−β)` (`weight ≥ 1`, `z−ρ₀ = σ−β` real,
`Re(1/ρ₀) ≥ 0`); the rest bounded by `‖a‖ + 1 + Cd·log`.

## Honest limit (important)

The full `ZeroPrincipalPartHyp182` (all `σ ∈ (β,2]`) is **false** if two
zeros share an imaginary part: `Re(1/(z−ρ′)) = −1/(β′−σ) → −∞` as
`σ → β′⁻`. No two zeros sharing an imaginary part is open. The
restricted form (`σ ≥ 1`) is what the sharp-width assembly uses.

## Verification evidence

- `lake build`: **exit 0**, **18786 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **21488** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase196_verify_suite.py`: **exit 0**, PASS (7 checks).

## Next

Third-slot bound `Re(−ζ′/ζ)(σ+2it) ≤ C log²` (same zero-sum dropping
at `Re > 1`) + the 3-4-1 assembly gives an unconditional
`(log)²`-width zero-free region (Phase 197, running).
