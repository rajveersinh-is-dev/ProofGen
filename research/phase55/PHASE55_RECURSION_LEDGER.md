# Phase 55 — Self-Recursion Ledger (Kummer Ingredients + Lemma C1)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale process check

[DATA] No `python`/`lean` processes running at phase start. (Resumed
from checkpoint: chunk 1 (ℤ/p criterion + primitive roots) already
compiled standalone; chunk 2 finished this phase.)

## Step R1 — ℤ/p power criterion + primitive roots

[PROVED-LEAN] `exists_pow_zmod_iff` (N-th power criterion in `ZMod p`
for `N ∣ p-1`), adapted from the finite-field square criterion;
`exists_primitive_root_zmod` (generator of `(ZMod p)ˣ` has order
`p-1`; take its `(p-1)/N` power).

## Step R2 — Residue-field glue

[PROVED-LEAN] `quotientEquivZModOfInertiaDegEqOne`: for `𝔓` over
`(p)` with `inertiaDeg = 1`, `CharP (𝓞F/𝔓) p` (via under-ideal
membership), algebra structure from `ZMod.castHom`, finrank one over
`ZMod p` ⟹ `𝓞F/𝔓 ≃+* ℤ/p`.

## Step R3 — Denominators + Lemma C1

[PROVED-LEAN] `exists_denom_ringOfIntegers` (fraction-ring
surjectivity); `exists_conductor_denom`: finite generation of `𝓞E`
as `𝓞F`-module, generator representatives as polynomials in `x.1`
over `F` (integral adjoin = intermediate adjoin), finite coefficient
set `C`, uniform product denominator `∏ dn c`, coefficientwise
clearing, transport back to `𝓞E` via `aeval_map_algebraMap` +
tower algebraMap, span induction to all of `𝓞E`.

## Fixpoint

Lemma C1 and the G3 glue are in Lean. Remaining on this route:
Lemma R (relative Kummer–Dedekind, Phase 46 audit §3.5, est.
250–400 lines), the splitting characterization outside enlarged
finite exceptions, degree closed form (G4–G8), PIT (continuation).
No G1–G4 claim; Erdős 479 open.
