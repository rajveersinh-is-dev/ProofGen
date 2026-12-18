# Phase 278 — Final Report

**Module:** [`Phase278ClassCountBudget.lean`](../../ProofGen/Erdos479/Phase278ClassCountBudget.lean)
**Plan:** moves M5.1–M5.3 of `research/wave21/SIGNED_BUDGET_NEXT.md` §M5.

## What was done

The exact class-count form of the pointwise signed budget is now formalised:

- `sum_classCountFour_eq_omega` and `nuFour_four_eq_classCount_one`:
  the class counts of `1` sum to `ω_p`, and `ν_p = n_1`.
- `sum_classCount_mul_ite_sub_one`: the weighted class sum splits as
  `φ · n_1 − Σ_r n_r`.
- `phi_mul_nu_sub_omega_eq_sum_classCount` (M5.1): the exact identity
  `φ_p · ν_p − ω_p = Σ_r n_r · (φ_p · [r = 1] − 1)`.
- `badSetPointwise_one_iff_classCount` (M5.2): `BadSetPointwise257 1` is
  equivalent to the class-count inequality `Σ_r n_r ≤ φ_p · n_1` eventually
  on admissible primes with `1 ≤ m_p`.
- `mainTerm_le_nuFour_of_classCount` (M5.3): if the class of `1` carries at
  least the average multiplicity then `m_p ≤ ν_p`.

Statement adaptations (binder-level, documented in the file header, no
weakening): `[NeZero (ordFour p)]` is required for `ZMod (ordFour p)` to be a
finite type, and M5.1/M5.3 carry the admissibility hypothesis.  Both are
inhabited on admissible `p` (`ordFour p > 0`), so the mathematical content is
unchanged.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase278ClassCountBudget.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19294 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27736 declarations, 0 non-standard.
- Marker scan on the file: 0 hits.

## Remaining obligations

`BadSetPointwise257 1` remains open: the surviving content is a bias of the
residue multiset toward `1`, which no in-tree identity supplies.  Erdős 479
remains OPEN.
