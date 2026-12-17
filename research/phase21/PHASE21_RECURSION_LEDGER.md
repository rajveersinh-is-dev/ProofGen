# Phase 21 — Self-Recursion Ledger

Labels: [PROVED-LEAN | PROVED-INFORMAL | CONDITIONAL | COMPUTED | HEURISTIC | REFUTED | OPEN].

## Step R1 — Per-prime error barrier

**C.** `errFour k p ≤ (1/2)·mainTermFour k p` per prime (would trivialize HD′).
**Objection.** ω=1 concentrated in one class: every nontrivial char has
`|T_χ|=1`, err=(φ−1)/φ, main=1/φ, ratio φ−1.
**Verdict.** [REFUTED per-prime] [PROVED-LEAN sharp general bound]
`errFour_le_totient_mul_mainTermFour`: err ≤ (φ−1)·main. The half bound is
irreducibly averaged over `p ≤ X` — equidistribution, not orthogonality.

## Step R2 — Complete conditional chains

abc (Phase 20) + `Σ1/p` divergence (Phase 20 reduction) + `err=o(main)`
⟹ infinite (even k base 4); base-2 analogue with ω₂≥1 explicit.
**Verdict.** [PROVED-LEAN] both chain theorems. The error input is now
packaged as little-o, strictly stronger than the eventual half bound —
convenient but still open.

## Step R3 — Error clause provability (S1, S3)

Truncated proxy experiments [COMPUTED, lower-bound only]: at small X the
deviation ratio |ν−main|/main exceeds 1 (no signal either way at X=10³–10⁴);
full err requires all big prime divisors + all characters mod d_p —
infeasible exactly, and any proof needs averaged character-sum cancellation
(Chebotarev/GRH-strength; Mathlib audit in S3 report).
**Verdict.** [OPEN] genuine equidistribution input.

## Step R4 — Base-2 non-smoothness routes (S2)

Special-k scans [COMPUTED]: k=±2^m classes show smooth p only finitely
(Mersenne-type factorizations at small p, e.g. k=2: p∈{2,3,5,7,13} ≤2000,
consistent with primitive-divisor q≡1 mod t giving q>p only in ranges);
new k=3 scan to 5·10⁴: 1441 admissible, 0 smooth. LTE cancellation
v₅(2^p−3) records show small-prime valuations can grow ~log, no contradiction.
**Verdict.** No general non-primorial argument found; special classes only
in ranges. [OPEN in general]

## Step R5 — Parseval obstruction + signed repair (S1/S3 + lead)

**C.** `err ≤ main/2` eventually (HD′ clause ii).
**Objection.** Parseval: `Σ_χ‖T_χ‖² = φ·#{q≡q'} ≥ φω`, so
`err_p ≥ √(main_p − main_p²)`; with `main_p ≪ 1` this exceeds `main_p/2`
by factor ~`1/√main_p → ∞` (median φ(d_p)≈1.2·10⁴ at X=10⁵).
**Verdicts.** Inequality [PROVED-LEAN `sqrt_mainTermFour_sub_sq_le_errFour`];
averaged falsity [HEURISTIC, S1/S3 — not rigourously proved];
per-prime clause [REFUTED]. Signed repair νSum→∞ ⟹ infinite
[PROVED-LEAN `solutionSet_infinite_of_tendsto_nuSumFour`]; signed
equidistribution itself [OPEN, Chebotarev-strength]. GRH would not imply
the literal clause (wrong shape, S3).

## Step R6 — Base-2 Bang classes (S2 + lead)

Bang-homogeneous classes [PROVED-LEAN, unconditional]:
k=−2^m (p≥2m, p≠m+3), k=2^m m even — formalized F2/F3.
k=2^m m odd [REFUTED for Bang-only; needs Stewart F8, OPEN].
General k [OPEN]: LTE cancellation kills valuation counting.

## Fixpoint

The full conditional architecture is now a single Lean theorem per track
with exactly three/four named open inputs; the err½ clause is replaced by
the signed clause. Commits `eef260a` + follow-up land Phases 9–21.
No G1–G4 milestone is claimed.
