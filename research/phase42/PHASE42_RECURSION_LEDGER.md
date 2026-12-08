# Phase 42 — Self-Recursion Ledger

Labels: [PROVED-LEAN | OPEN].

## Step R1 — ω(N) ≤ log₂N

[PROVED-LEAN] card_primeFactors_le_log2 via 2^ω ≤ ∏p ∣ N (S3-supplied proof).

## Step R2 — Small-order counting

[PROVED-LEAN] card_smallOrder_le: partition by exact order d; p∣a^d−1;
log₂|a^d−1| ≤ d(log₂(|a|+1)+1) (log2_pow_le — no power rule exists, S3);
Σ_{d≤Y} ≤ (log₂(|a|+1)+1)(Y+1)². Hypothesis a^d≠1 ∀d≥1 (pow_ne_one_of_ne:
a≠±1; a=0 included) — S3 counterexamples a=±1 show necessity.

## Step R3 — Large ⊆ small-order

[PROVED-LEAN] largeBadSetFour_subset: witness ℓ>√X·logX gives
ord ≤ t/ℓ < √X/(2logX) (cast_div_le chainpe).

## Step R4 — Asymptotics + main theorem

[PROVED-LEAN] LargeTailHypFour_of_ne: (Y+1)² ≤ X/(2log²X)+2;
2L₁(Y+1)² ≤ (X/(2logX))·(2L₁/logX + 8L₁logX/X) ≤ επ(X) eventually
((logX)⁻¹→0, logX/X→0 via isLittleO_log_id_atTop, PNT π lower bound).

## Step R5 — Audits

S1: elementary bound sufficient (Φ_d unnecessary, improves constant only);
exceptions k=±1 exact (Dickman-density sketch for falsity ⟹ direction).
S2: card=0 to 10⁶, ≤3 at 10⁷ (k∉±1); ratios 0.28/0.12 rising for ±1.
S3: counterexamples for a=±1 (Lemma A needs a^d≠1 hyp ✓ as committed);
log-power substitute ✓; Y must be √X/logX scale ✓.

## Fixpoint

LargeTailHypFour discharged unconditionally for k∉{±1}; UB now has two
remaining inputs (FinPass Chebotarev + intermediate per-prime UB).
No G1–G4 claimed.
