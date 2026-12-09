# Phase 54 — Self-Recursion Ledger (`K_{m,n}` Construction + Galois)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale process check

[DATA] No `python`/`lean` processes running at phase start.

## Step R1 — ℂ-adjoin construction

[PROVED-LEAN] `zetaC`/`alphaC`/`betaC` via `Complex.exp (log a / N)`
with uniform power law `exp_log_div_pow`; `KMN m n k :=
adjoin ℚ {ζ_{2l}, 4^{1/(2m)}, k^{1/(2n})}` inside `ℂ`;
`zetaC_prim` (`Complex.isPrimitiveRoot_exp`), `alphaC_pow`,
`betaC_pow`. Integrality of all three generators
(primitive roots via `IsPrimitiveRoot.isIntegral` + tower;
radicals via `monic_X_pow_sub_C`). `numberField_KMN` via
`IntermediateField.finiteDimensional_adjoin` +
`NumberField.of_module_finite`.

## Step R2 — Internal packaging + cyclotomic tower

[PROVED-LEAN] Generators as elements `zetaK`/`alphaK`/`betaK` of
`↥(KMN m n k)`; cyclotomic subfield `Fcyc = ℚ⟮ζK⟯` internal to
`K_{m,n}`; `zetaK_prim` (transport along coercion);
`isCyclotomicExtension_fcyc` (singleton criterion);
`finrank_fcyc = φ(2l)`; tower formula `finrank_KMN_eq`:
`[K_{m,n}:ℚ] = φ(2l)·[K_{m,n}:Fcyc]`.

## Step R3 — Galois

[PROVED-LEAN] `splits_minpoly_radical`: minpoly of a radical
generator splits over any intermediate field containing it and a
primitive N-th root (all `X^N−a` roots are `r·η^j`);
`isGalois_of_splits`: adjoin of splitting integral generators is
Galois (`splits_of_mem_adjoin` + `normal_iff` + separability);
`isGalois_KMN`: applied to the three generators
(`η = ζ, ζ^{l/m}, ζ^{l/n}` primitive `2l`, `2m`, `2n` roots).

## Fixpoint

`K_{m,n}` exists in Lean as a Galois number field with known
cyclotomic subfield degree — Phase 45 isolation now has its field
inputs ((i) and (ii) of the Phase 46 audit). Remaining: splitting
characterization (Lemma R relative Kummer–Dedekind + conductor
Lemma C1, enlarged finite exceptions), degree closed form
(G4–G8), PIT (continuation). No G1–G4 claim; Erdős 479 open.
