# Phase 35 — Self-Recursion Ledger

Labels: [PROVED-LEAN | OPEN].

## Step R1 — t_p=1 filter characterization

[PROVED-LEAN] Top filter {¬ord≤X/4} = {2·ord=p−1 ∧ X<4·ord} on admLeFour
(base 4; base 2 via X<4·ordTwo predicate). Nat-division edges by omega.

## Step R2 — UTCHyp1 derivation

[PROVED-LEAN] UTCHyp1 ⟹ UTCHyp (filter identity) ⟹ TopBlockHyp
(Phase 34) — no weakening: UTCHyp1 ≡ UTCHyp ≡ TopBlockHyp-level input.

## Step R3 — Top CS bound

[PROVED-LEAN] ‖topMoving‖² ≤ N_top·Σ_{top}pairs_p (CS over top filter +
Phase 26 defect bound). Quantifies √N loss in t_p=1 regime.

## Step R4 — Audits (S1 landed; S2/S3 pending)

S1: filter predicate exact as implemented (brute-force verified);
GRH-Chebotarev BLOCKED at θ=1 (realistic error/main X^{3θ−1/2}, summed
X^{5/2} vs X/logX; no truncation window θ<1/6 vs θ>1/2); large sieve
blocked (injective moduli, p-dependent coefficients, length 4^X).
UTCHyp1⟺UTCHyp⟺TopBlockHyp proved equivalence.

## Step R5 — Top CS computation (S2)

[COMPUTED truncated] CS-pairs/Main_Q = 1443/1514/1518 at corner, growing
monotonically; rescue condition Main_true ≥ 7513/2250/2871 (~10³× scale).
CS route dead in top regime (strategy, not TopBlockHyp). t_p=1 filter
equality verified on 21/21 checkpoint×k instances.

## Fixpoint

t_p=1 regime isolated exactly in Lean; analytic content unchanged
(UTCHyp1 ≡ UTCHyp open). No G1–G4 milestone claimed.
