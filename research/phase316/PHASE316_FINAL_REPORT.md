# Phase 316 Final Report

**Module:** [`Phase316TypeIIHyperbola.lean`](../../ProofGen/Erdos479/Phase316TypeIIHyperbola.lean)
**Plan:** Type-II bilinear audit Move 1 (hyperbola split + two-piece reduction).

## What was done

```lean
theorem psiChiOf_mul_zetaR_eq_hyperbola224 (f : ArithmeticFunction ℝ) {q : ℕ}
    (X : ℕ) (χ : DirichletCharacter ℂ q) :
    psiChiOf (fun n => (f * zetaR) n) X χ =
      (∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
          ∑ k ∈ (Finset.Icc 1 X).filter (fun k => d * k ≤ X), f d * χ (d * k)) +
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => Nat.sqrt X < d),
          ∑ k ∈ Finset.Icc 1 (Nat.sqrt X).filter (fun k => d * k ≤ X), f d * χ (d * k))

theorem vaughanTypeII_eq_hyperbola224 (u v X n : ℕ) (hnX : n ≤ X) :
    vaughanTypeII u v n = typeIIHyperbolaA u v X n + typeIIHyperbolaB u v X n

theorem typeIIPieceL2Hyp238_of_hyperbolaHalf {H : ℝ} {A : ℕ}
    (h : TypeIIHyperbolaHalfHyp238 H A) : TypeIIPieceL2Hyp238 (4 * H) A
```

`typeIIHyperbolaA/B` are the two halves of the hyperbola (`d ≤ √X` / `k ≤ √X`)
with `typeIICore225 u v d = (μ − μ_{≤u}) * (Λ − Λ_{≤v}) d`; `TypeIIHyperbolaHalfHyp238 H A`
says both halves are bounded by `H · vaughanScale238 X Q A` on the BV range.

## Corrections (proved in Lean)

- The scouted second piece (inner `k ∈ Icc 1 √X` without the cut) is **false**:
  `X = 100, d = 100, k = 10` gives `d·k = 1000 > 100`. The true statement keeps
  `d·k ≤ X` in the inner sum.
- `vaughanTypeII_eq_hyperbola224` needs `n ≤ X` (counterexample `n = 12, X = 5`
  misses divisor pair `(2, 6)`); the `n = 0` case is proved too.

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker hit docstring-only.
- Full gate: `lake build` exit 0, 19368 jobs, zero `sorry` warnings.
- Axiom audit: 27827 declarations, 0 non-standard; all three theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## Remaining obligations

A decomposition only: neither half is bounded, so `TypeIIPieceL2Hyp238` is not
proved and no infinitude follows.  Erdős 479 remains OPEN.
