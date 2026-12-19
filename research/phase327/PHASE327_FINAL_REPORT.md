# Phase 327 Final Report

**Module:** [`Phase327AdjoinStructure.lean`](../../ProofGen/Erdos479/Phase327AdjoinStructure.lean)
**Plan:** AdjoinableAboveHyp scout Moves 1-2.

## What was done

```lean
theorem AdjoinableAboveHyp.mono {k : ℤ} {B B' : ℕ} (hBB : B ≤ B')
    (h : AdjoinableAboveHyp k B) : AdjoinableAboveHyp k B'

theorem AdjoinableAboveHyp.of_adjoinableHyp {k : ℤ} {B : ℕ}
    (h : AdjoinableHyp k) : AdjoinableAboveHyp k B

theorem not_adjoinableAbove_three_one : ¬ AdjoinableAboveHyp (3 : ℤ) 1

theorem not_adjoinableAbove_six_two : ¬ AdjoinableAboveHyp (6 : ℤ) 2
```

Antitonicity in the bound `B`, the transfer from the global to the eventual form,
and the two dead instances (`2^1 − 3 = −1` has no prime divisor; `2^2 − 6 = −2`
only has `p = 2`, forbidden by `¬ p ∣ n` at `n = 2`).  Axiom check: `mono` uses
only `[propext]`, `of_adjoinableHyp` `[propext, Quot.sound]`, the negatives the
standard three.

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker scan 0 hits.
- Full gate (with Phases 325-326): `lake build` exit 0, 19390 jobs, zero `sorry` warnings.
- Axiom audit: 27850 declarations, 0 non-standard.

## Remaining obligations

`AdjoinableAboveHyp` remains OPEN for every useful `B`; no infinitude follows.
Erdős 479 remains OPEN.
