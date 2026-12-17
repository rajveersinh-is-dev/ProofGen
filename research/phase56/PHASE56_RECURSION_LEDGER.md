# Phase 56 — Self-Recursion Ledger (Lemma R)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale process check

[DATA] No `python`/`lean` processes running at phase start.

## Step R1 — Double-quotient equiv + `f` formula

[PROVED-LEAN] `quotSpanFactorEquiv`: `(R/I)[X]/(Q mod I) ≃+*
S/(I·S, Q(x))` from Mathlib's `quotMapEquivQuotQuotMap` via
`quotientEquiv` + `DoubleQuot` (relativized
`ZModXQuotSpanEquivQuotSpanPair`). `inertiaDeg_span_aeval_eq_natDegree`
via `inertiaDeg_eq_of_isMaximal` + `finrank_quotient_span_eq_natDegree`;
compatibility by `RingHom.ext` + quotient computation.

## Step R2 — `e` formula + factor criterion

[PROVED-LEAN] `ramificationIdx_span_aeval_eq_multiplicity` via
`ramificationIdx_eq_multiplicity` +
`emultiplicity_factors_map_eq_emultiplicity`.
`forall_eq_one_iff_forall_factors`: both directions through the KD
equiv `normalizedFactorsMapEquivNormalizedFactorsMinPolyMk` and
polynomial lifts (`map_surjective`).

## Step R3 — Root step + Lemma R

[PROVED-LEAN] `forall_factors_eq_one_iff_exists_root`:
`minpoly ∣ X^N - Ca` (`isIntegrallyClosed_dvd`), forward via a linear
factor root (`Monic.eq_X_add_C`), reverse via
`X_pow_sub_C_eq_prod`, prime divisibility into the product, and
separability (`emultiplicity_le_one_of_separable`).
`lemmaR` (number-field form): `P` maximal (lies over `(p)`),
residue glue (Phase 55) for the primitive root, separability from
`p ∤ N` (`separable_X_pow_sub_C`), integrality `α` over `𝓞F` by
tower from ℤ.

## Fixpoint

Lemma R is in Lean. Remaining on this route: `K_{m,n}` splitting
assembly (two steps + tower bookkeeping + conductor exceptions from
Lemma C1 norms), degree closed form (G4–G8), PIT (continuation).
No G1–G4 claim; Erdős 479 open.
