# Phase 41 — Self-Recursion Ledger

Labels: [PROVED-LEAN | OPEN].

## Step R1 — Möbius indicator + summed identity (unconditional)

[PROVED-LEAN] moebius_indicator_eq: Σ_{m∣t}μ(m)[g^{t/m}=1]=[ord g=t]
(d=0 / d∤t / filter-to-divisors cases; via moebius_mul_coe_zeta).
[PROVED-LEAN] sectorCard_eq_moebius: sector count = Σ μμ·levelCount
(per-prime identity, Icc-extension, sum_comm interchange).

## Step R2 — FinPass decomposition (unconditional)

[PROVED-LEAN] mem_finPassFour_cases: finPass p ⟹ sector ∨ Bad4 at some
prime ℓ>y₀ ∨ Badk at some ℓ>y₀ (prime factor of index j_p).
[PROVED-LEAN] finPass_card_le: card finPass ≤ sector + Σ_{y₀<ℓ≤Z}bad + large.

## Step R3 — UB package + derivation

[PROVED-LEAN conditional] sum_inv_sq_le (Σ1/ℓ²≤1/y₀ telescoping);
SectorDensityHypFour_of_SectorUBHypFour; tendsto corollary.
[OPEN] SectorUBHypFour: FinPass main term (finite Chebotarev) +
per-prime UB (Bad≪π(X)/ℓ², intermediate ℓ) + large tail (Φ_d).

## Step R4 — S1 correction: TailAbs route obstructed

[PROVED paper, S1] absolute tail NOT implied by clean per-ℓ UB
(multiplicity countermodel: bad at r primes counts 2^r in tail);
FinPass route avoids multiplicity. FinMain unconditional modulo
finite Chebotarev (absent from Mathlib).

## Step R5 — Boundary map updated (S2)

Phases 31–40 routes 17–26 + 13-hypothesis summary appended to Phase 30 map.

## Step R6 — Möbius red team (S3)

[PASS] Summed identity independently scratch-compiled (exit 0, standard
axioms). Fatal trap in naive plan: range(X+1) levelCount counts p=2
(t=0) — Fix A (Icc 3 X, as committed) mandatory, counterexample
k=1,X=3: LHS 2 vs sector 1. Extension needs m∣t conjunct retained;
¬Prime case + open Classical load-bearing.

## Fixpoint

UB isolated in FinPass form with complete Lean derivation to
Σ_{P_k}1/p→∞; analytic content remains averaged-Chebotarev strength.
No G1–G4 claimed.
