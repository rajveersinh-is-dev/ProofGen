# Phase 32 — Self-Recursion Ledger

Labels: [PROVED-LEAN | COMPUTED | HEURISTIC-FALSE | OPEN].

## Step R1 — Moving split formalization

[PROVED-LEAN] Split identity both tracks; CS bound for small-moving sum
(sq_sum_le_card_mul_sum_sq + Phase 26 defect bound, ℂ-cast→real conversion
confirmed by S3 scratch); sqrt transfer SmallMovingBoundHyp ⟹ small=o(Main);
HTAD from TopBlockHyp + SmallMovingBoundHyp.

## Step R2 — SmallMovingBoundHyp truth (S3)

[HEURISTIC-FALSE as CS route] Diagonal bound pairs≥ω + dyadic brackets:
card_small∈[11614,19399] (k=36,X=10⁶), C_lb=8.48×10⁷ vs Main_Q²≈27
(ratio 3.1×10⁶). Rescue needs Main(10⁶)≥9208 (1769× Main_Q) — excluded.
CSH is sufficient not necessary for small=o(Main) (countermodel CM5);
small=o itself remains plausible via cancellation, unprovable by CS.

## Step R3 — Top block (S1 audit)

[BLOCKED] Top forces t_p=1 exactly (d_p=(p−1)/2, p∈(X/2,X]); top count
35–41% of admLe but μ-mass share only 2.2–3.7% (Θ(1) absolute). TopSigned
heuristically true (√MainMu_top/MainMu≈0.04 at 10⁷) but blocked: d_p
injective (one p per modulus), e_q>X fibres singleton — no averaging
variable. Small CS overshoot 2.5–3.0×10⁴ at 10⁷ growing ≍X/(logX)^{3/2};
even ideal CS (Σ|D|²≈Main_small) overshoots 84–91×. Logic (S3):
(B∧Tp)⟺(A∧B)⟺(A∧Tp); HT-AD alone ⇏ TopBlockHyp.

## Step R4 — Top-block computation (S2)

[PLAUSIBLE truncated] TopSum/Main_Q corner −0.0037/−0.0022/−0.0027,
decaying diagonally; ν_top=0 throughout (TopSum=−Main_top in-window,
share 0.2–0.4%); bias scale √missing exceeds ratio 77–328× — cannot
confirm untruncated. t_p=1 fractions 0.76–0.86 validate S1 census.

## Fixpoint

Moving split formalized with CS-optimal bound; CS route to small part
proved heuristic-false by 6 orders of magnitude; top block remains
singleton-regime HT-AD. No G1–G4 milestone claimed.
