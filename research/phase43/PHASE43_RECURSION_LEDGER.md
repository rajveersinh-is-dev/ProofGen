# Phase 43 — Self-Recursion Ledger

Labels: [PROVED-LEAN | OPEN].

## Step R1 — Radical equivalence + powerset expansion

[PROVED-LEAN] radCondEquiv (Bad_ℓ ∀ℓ∈S ⟺ rad conditions; via
j=t/ord, ℓ∣j ⟺ d∣t/ℓ, prod-of-primes∣j by Finset induction with
Nat.Coprime.mul_dvd_of_dvd_of_dvd). prod_one_sub_eq_sum_powerset.

## Step R2 — FinPass finite identity (unconditional)

[PROVED-LEAN] finPass_indicator_eq (per-prime inclusion–exclusion;
¬prime and ¬base cases handled), finPassCard_eq_sum_split (summed).

## Step R3 — Split hypothesis + derivation

[PROVED-LEAN conditional] SectorSplitHypFour def;
finPass_lower_bound_of_SectorSplitHypFour (finite ε over powerset pairs,
card_powerset bound); SectorDensityHypFour_of_SectorChebUBHypFour
(split+UB, large tail Phase 42).
[OPEN] SectorSplitHypFour itself.

## Step R4 — Audits

S1: identity [PROVED paper]; degrees [K_{m,n}:Q]=φ(2l)·l_odd·gcd_odd·d₂
modulo Kummer/conductor lemmas; δ(y₀)=δ(5)∏L_q ↓δ∞>0, δ(y₀)≥δ∞/2 ∀y₀;
k=−30 correction δ∞=0.182786; K_{m,n} NONABELIAN metabelian (brief's
"abelian" wrong); route = ζ_K+Wiener–Ikehara prime ideal theorem
(Mathlib: WI ✓, PNT-AP ✓, ζ_K residue on ℝ only; continuation/
nonvanishing/PIT absent).
S2: identity exact 100/100 combos; empirical δ(y₀) ↓ toward δ_{k,2}.
S3 pending integration.

## Step R6 — FinPass identity red team (S3)

[PASS] radCondEquiv (t=0, S=∅ edges verified), expansion, per-prime +
summed identities, split⟹FinPass derivation — all independently
scratch-compiled exit 0, no warnings; committed file exit 0.
Flag adopted: 0<c_{m,n} → 0≤c_{m,n} (falsified at k=0).

## Fixpoint

FinPass density reduced to complete-splitting densities with exact
finite identity; remaining input is identity-class Frobenius density
in fixed fields — one clean statement, absent from Mathlib.
No G1–G4 claimed.
