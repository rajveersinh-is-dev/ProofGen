# Phase 137 — Self-Recursion Ledger (HrAll Classification)

Labels: [PROVED-LEAN | OPEN-HYP].

## Step R1 — Reduction to divisors

[PROVED-LEAN] padicValRat = (valAt : ℤ); zero off prime divisors
of k.natAbs, so only r∣k matters in HrAll's ∀∃.

## Step R2 — Gcd criterion

[PROVED-LEAN] ¬HrAll ↔ ∃ odd prime q∣valGcd k (empty case
valGcd=0 included); positive forms; pow-two sufficient form.

## Step R3 — Instances

[PROVED-LEAN] Failures at 108/216/250/−54; HrAll 162 holds
(valGcd=4) — correction recorded.

## Fixpoint

HrAll decided by gcd criterion for all k. DeltaBasePosFour
remains per-k. Next: Phase 138 SignedEquid second moment.
