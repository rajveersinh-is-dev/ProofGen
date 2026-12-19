# Phase 326 Final Report

**Module:** [`Phase326SignedBudgetInterface.lean`](../../ProofGen/Erdos479/Phase326SignedBudgetInterface.lean)
**Plan:** weakest-signed-hypothesis scout Moves 1-2.

## What was done

```lean
theorem exists_badSetBudget_of_tail252 {P₀ : ℕ} (h : SignedFourTail252 P₀) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ BadSetBudget257 c

theorem weakSignedFour168_of_sq_le_slack259 {c : ℝ} (hc : c ≤ 1)
    (h : ∃ X₀, ∀ X ≥ X₀,
      Real.sqrt (((badSetFour257 X).card : ℝ) *
        weightedCharSecondMomentFour (4 : ℤ) X) ≤
      ((goodSetFour257 X).card : ℝ) - c * goodMassFour257 X
        + (1 - c) * badMassFour257 X) :
    WeakSignedEquidFour168 (4 : ℤ) c
```

The first converts the tail hypothesis into a bad-set budget (via
`exists_badSetBudget_of_badSetPointwise257`, `Phase257:346`); the second converts a
second-moment-plus-good-prime-count bound into the signed equidistribution wall at
the same `c` (`Phase259:161`, `abs_signedCharSum_le_sqrt261`,
`badNu_sub_badMass_eq_signedCharSum261`, `mainFour_four_eq_badMass_add_good257`).
The `c ≤ 1` binder is unused by the second proof (the implication holds for all `c`);
kept to match the requested statement.

## Verification

- Single-file: `lake env lean` exit 0 (one unused-variable warning for `hc`); marker scan 0 hits.
- Full gate (with Phases 325, 327): `lake build` exit 0, 19390 jobs, zero `sorry` warnings.
- Axiom audit: 27850 declarations, 0 non-standard; standard axioms only.

## Remaining obligations

Interface lemmas: no hypothesis is discharged. The needed defect bound is still absent
from the tree (Phase 300). Erdős 479 remains OPEN.
