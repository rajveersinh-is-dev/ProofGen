# Phase 315 Final Report

**Module:** [`Phase315TypeIINoGo.lean`](../../ProofGen/Erdos479/Phase315TypeIINoGo.lean)
**Plan:** Type-II structure audit Move 1 (machine-checked no-go certificate).

## What was done

```lean
theorem sum_sq_vaughanTypeII_one_one_ge260 (X : ℕ) (hX : 16 ≤ Real.log (X : ℝ)) :
    (X : ℝ) * Real.log (X : ℝ) ^ 2 / 16 ≤
      ∑ n ∈ Finset.range (X + 1), ‖vaughanTypeII 1 1 n‖ ^ 2

theorem sum_sq_vaughanTypeII_one_one_ge260_eventually :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (X : ℝ) * Real.log (X : ℝ) ^ 2 / 16 ≤
        ∑ n ∈ Finset.range (X + 1), ‖vaughanTypeII 1 1 n‖ ^ 2

theorem boxRoute_shortfall238_two {X Q : ℕ} {K L : ℝ} (hQ : 1 ≤ Q) (hX : 2 ≤ X)
    (hL : (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ L)
    (hreq : 8 * ((X : ℝ) + (Q : ℝ) ^ 2) * L ≤ K * vaughanScale238 X Q 2) :
    (Q : ℝ) * (Real.log (X : ℝ)) ^ 6 ≤ K / 8

theorem boxRoute_shortfall238_two_bv ... (hQbv : Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 ≤ (Q : ℝ)) :
    Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤ K / 8
```

Meaning: the coefficient mass is `Θ(X log²X)` (not `o`), so any large-sieve target
`K·vaughanScale238 X Q 2` forces `Q·log⁶X ≤ K/8`; on the BV range
`Q = √X/log³X` this is `√X·log³X ≤ K/8`, i.e. no fixed `K` works.

## Corrections (verified against source)

- The briefed first target is false for small `X` (`X = 2, 3, 5`), so the exact
  inequality is proved under `16 ≤ log X` plus the eventual form (threshold
  `⌈exp 16⌉`); constant `1/16` and expression kept.
- The scout's `K/128` is wrong: `boxRoute_shortfall238` concludes
  `Q·log^{2A+2}X ≤ K/8`; at `A = 2` this is `K/8`.
- Route: Cauchy–Schwarz with `b n = log n − Λ n = −II(1,1)n`,
  `∑ log n = log X!` (`Real.sum_log_add_one_eq_log_factorial`), Stirling, and
  Chebyshev `∑ Λ ≤ (log 4 + 4)X`.

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker hit docstring-only (line 38).
- Full gate: `lake build` exit 0, 19366 jobs, zero `sorry` warnings.
- Axiom audit: 27824 declarations, 0 non-standard; the three headline theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## Remaining obligations

A no-go certificate only: the Type-II bound is not proved; no infinitude.
Erdős 479 remains OPEN.
