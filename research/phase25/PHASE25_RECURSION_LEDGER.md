# Phase 25 — Self-Recursion Ledger

Labels: [PROVED-LEAN | PROVED-INFORMAL | CONDITIONAL | COMPUTED | HEURISTIC | OPEN].

## Step R1 — MV derivation

Double-sum rearrangement [PROVED-LEAN both tracks]: AvgCharSum = double sum
(per-prime Finset.mul_sum/sum_comm), hence MVHyp ⟺ AvgCharHyp ⟺ HT-AD.
S2 independently confirms on paper; S3 scratch checks rearrangement.

## Step R2 — Strength audit (S2)

Identical repackaging, zero weakening vs AvgCharHyp. Classical large sieve/
BV inapplicable: varying modulus d_p, p-dependent support q|4^p−k (length
~4^X, dual modulus ~4^X ≫ BV level X^{1/2}), signed first moment vs second.
L² strengthening via Cauchy–Schwarz must beat Parseval diagonal — heuristically
false, not formalized as target. Mathlib: 0 hits (large sieve/BV/PV/MV).

## Step R3 — k=27 census (S1)

Exactly 1 reciprocal-pair seed in complete box (p≤10⁶, q≤10⁷):
11213·15601=174934013 (already Phase 9 witness; recertified, 0 mismatches,
12.9M-test brute sub-box). Prime seed 5 only (p|25 forcing). Density
5.1·10⁻⁵/admissible. [COMPUTED]; formalized alias [PROVED-LEAN].

## Step R4 — Red team (S3, pending integration)

Sign/cast/rearrangement audit + MV-L2 falsity computation; follow-up commit.

## Fixpoint

HT-AD now has three equivalent forms (real first-moment, character sum,
double-sum MV) — all open, all proved equivalent in Lean. Seed censuses
exhausted at −3 (6), 36 (2), 27 (1+prime). No G1–G4 milestone claimed.
