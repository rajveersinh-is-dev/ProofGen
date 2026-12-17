# Phase 58 — Self-Recursion Ledger (Splitting Infrastructure)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale process check

[DATA] No `python`/`lean` processes running at phase start.

## Step R1 — `Fα` tower + integral generators

[PROVED-LEAN] `Falpha := adjoin (Fcyc) {alphaK}` inside `K_{m,n}`;
`alphaFa`; integrality over `ℤ` transported along subtype inclusions
(`isIntegral_subtype_val`, `aeval` computations in `ℂ` via
`alphaC_pow`/`betaC_pow`); `alphaO`, `betaO` with power laws
`α^(2m) = 4`, `β^(2n) = k` by iterated `Subtype.ext`.

## Step R2 — NumberField instances

[PROVED-LEAN] `numberField_fcyc` (finite-dimensional adjoin of
integral `ζK`), `numberField_falpha` (subtype of `K_{m,n}`).

## Step R3 — Primitive generation

[PROVED-LEAN] `adjoin_alphaFa_eq_top`: subalgebra-adjoin transport
induction along `Fα ↪ K_{m,n}`.
`adjoin_betaK_eq_top`: `map`-along-`val` identifies
`adjoin ℚ {ζ,α,β} = ⊤`, generators land in
`adjoin Fα {β}` by subalgebra conversions, `restrictScalars`
lattice argument. (`KMN_toSubalgebra` helper.)

## Fixpoint

Both Lemma R steps are fully instantiated at the field/generator
level. Remaining: cyclotomic step, tower assembly
(`splitCompletely ⟺ Level`), degree closed form (G4–G8), PIT.
No G1–G4 claim; Erdős 479 open.
