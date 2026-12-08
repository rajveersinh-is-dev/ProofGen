# Phase 28 — Self-Recursion Ledger

Labels: [PROVED-LEAN | PROVED-INFORMAL | HEURISTIC-FALSE | OPEN].

## Step R1 — BMResp formalization

Periodic-coefficient hypothesis named both tracks [PROVED-LEAN defs];
hierarchy BMHyp ⟹ BMRespHyp [PROVED-LEAN]; specialization f≡1 ⟹ HT-AD
[PROVED-LEAN, S2 scratch-confirmed patterns].

## Step R2 — Truth assessment (S1 bias audit, pending integration)

BMResp(M) ⟺ per-residue-class cancellation S_r=o(Main) for all r mod M.
gcd(d_p,M)=1 classes: CRT independence gives bias 0. gcd>1 classes:
bias B_r from a_p mod g restrictions — vanishing requires a_p
equidistribution mod g (HT-AD-strength per residue). Plausible
conditional on Main→∞ + bias vanishing (S3 Phase 27 numerics: B_r
saturating O(1)).

## Step R3 — Strength hierarchy

BMHyp (uniform β, heuristic-false, Phase 27 S2/S3) ⟹ BMResp(M)
(fixed modulus, plausibly true conditional) ⟹ HT-AD (β≡1). M=1 collapses
BMResp to HT-AD exactly. No form is proved; each layer isolates where
uniformity breaks.

## Fixpoint

The analytic input now has a calibrated strength ladder with proved
implications between rungs. Remaining: HT-AD itself (weakest rung).
No G1–G4 milestone claimed.
