# Phase 60 — Self-Recursion Ledger (Assembly)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale process check

[DATA] No `python`/`lean` processes running at phase start.

## Step R1 — Helpers

[PROVED-LEAN] `intCast_not_mem_of_not_dvd` (integers prime to `p`
avoid primes over `p`), root transport along equivs, tower chains
for `e`/`f` through `ℚ ⊆ Fcyc ⊆ Fα ⊆ K_{m,n}` (going-up +
`under`/`over` bookkeeping).

## Step R2 — Forward (splitting ⟹ level)

[PROVED-LEAN] Cyclotomic step for `2l ∣ p-1`; α-step Lemma R at
`𝔓₀` (∀ over `𝔓₀` by going-up + splitting); β-step Lemma R at
`𝔓₂₀`; roots transported to `ℤ/p` by residue glue, converted by
the power criterion; `m,n ∣ t` from `l = lcm`.

## Step R3 — Reverse (level ⟹ splitting)

[PROVED-LEAN] Cyclotomic ∀; α/β Lemma R reverses at every prime
(roots from `ℤ/p` power conditions, transported back); total
`f=1` by tower, total `e=1` by discriminant
(`dvd_discr_of_two_le_ramificationIdx`).

## Fixpoint

Splitting characterization complete in Lean. Remaining: degree
closed form (G4–G8), PIT (continuation). No G1–G4 claim;
Erdős 479 open.
