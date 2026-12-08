# Phase 31 — Self-Recursion Ledger

Labels: [PROVED-LEAN | COMPUTED | HEURISTIC-FALSE | OPEN].

## Step R1 — Dyadic partition + per-d freeness

[PROVED-LEAN] Partition identity both tracks; per-fixed-d sums eventually
constant (finite prime divisors of 4^d−1), hence o(Main) given Main→∞
without any uniformity. Quantifier gap (S3): per-d free ⇏ UniDyadic
uniform rate — uniformity in d is exactly the content.

## Step R2 — UniDyadicHyp derivation

[PROVED-LEAN] Uniform rate ⟹ HT-AD (sum over ≤log₂X+2 blocks, each
≤ε·Main/(log₂X+2)). S3 scratch-confirmed patterns (Nat.log_mono_right,
fiberwise, sum_le_card_nsmul traps documented).

## Step R3 — Truth assessment (S1/S2)

S1: UniDyadicHyp heuristic-FALSE in every regime — fixed-j blocks →
nonzero constants C_j≠0 (computed −1/2, −3/4) vs ε·M* threshold;
intermediate/top blocks fluctuate Θ(1) vs ε·Θ(1) at Main≍log X scale
(block masses ≈const per block, census X=10⁷). Per-block o(Main)
plausible (fixed-j free proved; moving-j O_p(√loglog X)).
S2 [COMPUTED truncated, WEAK]: max_j|B_j|/Main_Q = 0.145/0.468/0.154,
Σ|B_j|/Main_Q ≤1.88 not →0; ν frozen artefact.

## Fixpoint

Dyadic uniformity isolated as the smallest unresolved sub-statement with
proved derivation to HT-AD; per-d finiteness free. No G1–G4 claimed.
