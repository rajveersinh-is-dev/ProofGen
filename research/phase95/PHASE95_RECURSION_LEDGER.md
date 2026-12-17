# Phase 95 — Self-Recursion Ledger (Subfield Bridge)

Labels: [PROVED-LEAN | OPEN-HYP].

## Step R0 — Stale check + scout correction

[DATA] Clean at open. Phase94 scout: A_K route log-lossy dead;
controlling fields are M4/Mk subfields (not full KMN).

## Step R1 — Subfields: instances + Galois + degrees

[PROVED-LEAN] M4/Mk NumberField instances (degenerate-covering),
isGalois_M4/Mk (ℂ-image route), le_finrank_M4/Mk (ℓ(ℓ−1) bound).

## Step R2 — One-step splitting

[PROVED-LEAN] splitCompletely_M4_iff / _Mk_iff outside explicit
exception finsets E4/Ek (conductor norms via Phase57 + discr);
card_bad4/ksSetFour_le bridges.

## Step R3 — Uniform props + reduction

[OPEN-HYP] UniformPrimeIdealUpperHypFour, ExceptionBoundHypFour
(named, unproved). [PROVED-LEAN] UBAveragedHypFour_of_uniform:
split-fiber counting + degree ≥ℓ²/2 + Σ1/ℓ² + exception o(π(X)).

## Fixpoint

UBavg ⟸ two named uniform hyps. Remaining: ExceptionBound
discharge (Phase 96), uniform prime-ideal bound, abc, HTAD.
No unconditional claim; Erdős 479 open.
