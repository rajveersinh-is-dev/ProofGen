# Phase 96 — Self-Recursion Ledger (Exceptions Partial)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale check

[DATA] Clean at open.

## Step R1 — Ramification core

[PROVED-LEAN] ramificationIdx_eq_one_of_pow_eq: x^N=c, p∤Nc,
lower unramified ⟹ e=1 (tower + derivative-in-different).

## Step R2 — Discriminant control

[PROVED-LEAN] not_int_dvd_discr_M4/Mk;
primeFactors_discr ⊆ {2,ℓ}(∪pf(k)); cardinal bounds ≤2, ≤2+ω(k).

## Step R3 — Decomposition

[PROVED-LEAN] E4/Ek ⊆ discr-primes ∪ conductor-norm primes;
card_E4_le/card_Ek_le.

## Step R4 — Conductor obstruction

[PROVED-LEAN] conductorBound_spec_mul: spec scale-invariant ⟹
prime control impossible from spec alone.
[OPEN] ConductorPrimeDivisorsBound (named Prop).
Conditional: exceptionBoundHypFour_of_conductorBound.

## Fixpoint

Exceptions: discriminant done, conductor named. Remaining:
explicit conductor (Phase 97), uniform prime bound, abc, HTAD.
No unconditional claim; Erdős 479 open.
