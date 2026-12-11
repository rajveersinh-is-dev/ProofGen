# Phase 129 — Self-Recursion Ledger (Tail Counting)

Labels: [PROVED-LEAN | OPEN-HYP].

## Step R0 — Inventory

[DATA] Phase 42 already discharged union-form tail (a^d−1 bound);
Phase 40 §4.4 informal φ(d) sharpening; intermediate range open (§4.5).

## Step R1 — Cyclotomic bound

[PROVED-LEAN] ord_p(a)=d ⇒ p∣Φ_d(a) (no p∤d needed);
|Φ_d(a)|≤(|a|+1)^{φ(d)}; count ≤3φ(d) for a=4.

## Step R2 — Summed tail

[PROVED-LEAN] multiplicity-one for ℓ>√X via s_p;
`tailSum_badFour_le_eps` (ℓ>√X·logX tail = o(π(X))).

## Step R3 — Gate

[PROVED-LEAN] G129 tail passed.
[OPEN-HYP] Intermediate range inside UBAveragedHypFour;
AbcPow10; SignedEquidHypFour.

## Fixpoint

Tail discharged; intermediate range is the remaining Wall-1 core.
Next: Phase 130 numerics gate G130.
