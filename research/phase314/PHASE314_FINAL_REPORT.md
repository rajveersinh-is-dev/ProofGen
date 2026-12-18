# Phase 314 Final Report

**Module:** [`Phase314PsiMeanTypeII.lean`](../../ProofGen/Erdos479/Phase314PsiMeanTypeII.lean)
**Plan:** primitive-mass sublemma hunt (isolate the Type-II blocker).

## What was done

```lean
theorem psiMeanSq166_two_of_typeII {K : ℝ}
    (hII : ∀ X Q : ℕ, 1 ≤ Q → 2 ≤ X →
      (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 →
      primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n) ≤ K * vaughanScale238 X Q 2) :
    PsiMeanSqHyp166 (3 * (1024 + K)) 2

theorem primMeanSq166_le_sum_inv_totient_ne_one (Q X : ℕ) (hX : 1 ≤ X) :
    primMeanSq166 Q X (fun n => ArithmeticFunction.vonMangoldt n)
      ≤ ∑ q ∈ Finset.Icc 2 Q, ((q.totient : ℝ))⁻¹ *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            ‖psiChi X χ‖ ^ 2
```

The first is a conditional reduction: the ψ-mass at `A = 2` follows from a
Type-II Vaughan-piece bound alone, because Type-I at the target scale is already
proved (`typeIPieceL2AtOne239`, `Phase239BVTypeI.lean:726`) and Type-I₂ is zero
(`vaughanTypeI2_one239`), via `primMeanSq166_psi_le_three166` (`Phase166BV.lean:407`).
It does **not** prove the Type-II bound.

The second compares the primitive mass with the full non-principal character mass,
using the per-modulus inclusion of primitive characters in the non-principal ones
(no dependence on the untracked WIP `Phase272ConductorRegroup.lean`).

## Context (scout, verified)

The unconditional large sieve is `96(X+Q²)X log X` (`Phase166BV.lean:341`), short of
the target `K·X^{3/2}/log X` by `√X·(log X)²`; `boxRoute_shortfall238` rules out the
L²/box route at the BV range.  The target is BV-strength.

## Verification

- Single-file: `lake env lean` exit 0 (two style warnings: `haveI` at :127, unused `hX`).
- Full gate: `lake build` exit 0, 19364 jobs, zero `sorry` warnings.
- Axiom audit: 27821 declarations, 0 non-standard; both theorems depend only on `[propext, Classical.choice, Quot.sound]`.
- Marker scan: one hit, docstring prose only.

## Remaining obligations

The Type-II Vaughan bound at the BV range is unproved; no analytic input is
discharged and no infinitude follows.  Erdős 479 remains OPEN.
