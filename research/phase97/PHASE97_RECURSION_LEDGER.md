# Phase 97 — Self-Recursion Ledger (Explicit Conductor)

Labels: [PROVED-LEAN | OPEN-HYP].

## Step R0 — Stale check

[DATA] Clean at open.

## Step R1 — Explicit conductor

[PROVED-LEAN] exists_explicit_conductor: d=discr(power basis)
denominator property (discr_mul_isIntegral_mem_adjoin) +
Phase57 sup-spec via mem_conductor_iff; prime control via
discr_powerBasis_eq_norm (d=±Norm f′(x)).

## Step R2 — E′ smallness

[PROVED-LEAN] pf(Norm d)⊆{2,ℓ}(∪pf(k) Mk) via f′(x)∣N·x^{N−1}
+ norm divisibility; E4'⊆{2,ℓ}, Ek'⊆{2,ℓ}∪pf(k) (+Phase96 discr).

## Step R3 — Bridge + assembly

[PROVED-LEAN] splitCompletely_M4/Mk_iff' (E′ exceptions);
card_bad' bridges; exceptionBoundHypFour'_proved;
UBAveragedHypFour_of_uniformPrimeIdealUpperHypFour'.

## Step R4 — Bonus capstone

[PROVED-LEAN] A_six_infinite_of_uniform_abc_HTAD'
(counting Phase90 + sector Phase76 + UBavg' + HTAD bridge).

## Fixpoint

Exceptions discharged (E′ form). Remaining: uniform prime-ideal
bound in CORRECT split-prime shape (Phase 98), abc, HTAD.
No unconditional claim; Erdős 479 open.
