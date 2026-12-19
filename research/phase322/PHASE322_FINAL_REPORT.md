# Phase 322 Final Report

**Module:** [`Phase322AbcInterface.lean`](../../ProofGen/Erdos479/Phase322AbcInterface.lean)
**Plan:** abc literature scout (interface edge).

## What was done

```lean
noncomputable def abcConst (n : ℕ) : ℝ := (2 : ℝ) ^ ((2 : ℕ) ^ ((2 : ℕ) ^ (12 * n + 90)))

theorem abcConjecture_of_explicit
    (h : ∀ n : ℕ, 1 ≤ n → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ abcConst n *
        ((radical (a * b * c) : ℕ) : ℝ) ^ ((1 : ℝ) + 1 / ((n : ℝ) + 1))) :
    AbcConjecture

theorem abcPow10_of_explicit (same h) : AbcPow10
```

This pins the exact plug-in interface for an explicit abc inequality of the shape
used in the Dec-2026 claims.  It does **not** prove abc: `h` is an unverified
external claim, and no external repository is imported.

## Adaptations (documented in the file)

- The radical cast matches `AbcConjecture` exactly: `((radical (a*b*c) : ℕ) : ℝ)`.
- The constant is packaged as `abcConst n` (definitionally the tower) to avoid
  elaboration blow-up; the exponent is ascribed to `ℝ` to select `rpow`
  (`1 + 1/(n+1)`), avoiding the silent `ℕ`-exponent interpretation.

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker scan 0 hits.
- Full gate (with Phases 323-324): `lake build` exit 0, 19384 jobs, zero `sorry` warnings.
- Axiom audit: 27843 declarations, 0 non-standard; both theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## Remaining obligations

An interface only; abc remains OPEN and Erdős 479 remains OPEN.
