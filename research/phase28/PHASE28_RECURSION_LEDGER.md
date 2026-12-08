# Phase 28 — Self-Recursion Ledger

Labels: [PROVED-LEAN | PROVED-INFORMAL | HEURISTIC-FALSE | OPEN].

## Step R1 — BMResp formalization

Periodic-coefficient hypothesis named both tracks [PROVED-LEAN defs];
hierarchy BMHyp ⟹ BMRespHyp [PROVED-LEAN]; specialization f≡1 ⟹ HT-AD
[PROVED-LEAN, S2 scratch-confirmed patterns].

## Step R2 — Truth assessment (S1 bias audit)

Bias formula proved on paper: `B_r = Σ_p (m_p/φ(M))(φ(g_p)1[a_p≡r mod g_p]−1)`.
Generic (k,M): plausibly true conditional on Main→∞ (a_p proportions
uniform within noise, |B_r| saturating O(1), c_g≈0.4–0.6 mass but
cancelling). Kummer-dependent (k,M) ([k]=λ[4]≠0 mod ℓ-th powers):
heuristic-FALSE (a_p mod ℓ concentrates 96–99%, B≍0.15–0.19·Main;
k=±2ⁿ elementary forcing). S2: M=2 collapses to HT-AD (support odd),
M=1≡HT-AD and M=0≡BMHyp proved in Lean this phase.

## Step R3 — Strength hierarchy

BMHyp (uniform β, heuristic-false, Phase 27 S2/S3) ⟹ BMResp(M)
(fixed modulus, plausibly true conditional) ⟹ HT-AD (β≡1). M=1 collapses
BMResp to HT-AD exactly. No form is proved; each layer isolates where
uniformity breaks.

## Fixpoint

The analytic input now has a calibrated strength ladder with proved
implications between rungs. Remaining: HT-AD itself (weakest rung).
No G1–G4 milestone claimed.
