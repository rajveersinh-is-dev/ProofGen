# Phase 70 — Self-Recursion Ledger (Two-Part Closed Form)

Labels: [PROVED-LEAN | VERIFIED-BOUND | OPEN].

## Step R0 — Stale check + independent Phase 69 audit

[DATA] Clean at open; proof-auditor PASS on Phase 69 committed
state (8858/988) before Phase 70 work began.

## Step R1 — Fourth-power helpers

[PROVED-LEAN] `exists_pow_four_eq_sq_iff`,
`finrank_adjoin_radical_pow_four` (D1@4 ∈ {1,2,4}),
`exists_sq_algebraMap_iff_of_mul_sq` / `_pow_iff_of_odd` /
`_pow_of_even`.

## Step R2 — Pairing at 2 + descent at 2

[PROVED-LEAN] `finrank_adjoin_pair_sq` (η=−1);
`exists_pow_four_eq_of_mem_adjoin_sq`: 4th powers over
`F⟮α⟯` (α²∈F) descend via σ(α)=−α eigenspaces — no odd-prime
hypothesis needed. `finrank_adjoin_pair_four`: pair degree
(1|2)·(1|2|4) with Dep₁/Dep₂ corrections.

## Step R3 — Boundary (T-4)(i) + first factor

[PROVED-LEAN] `not_exists_pow_four_mul_algebraMap_of_not_exists_sq`
(Dep₁ ⇒ Pow2(a₂)); `exists_pow_four_algebraMap_four_pow_iff`
(even l/m, or ±2 a square in Fcyc).

## Step R4 — Census gate (mid-flight)

[VERIFIED-BOUND] §3.4 transcription: Table 3.2 exact, NC1–NC4
pass, d₂∣2^(2s) always; undecided regime = 83,158 combos
(sqf(k) odd≠1, |sqf(k)|∣l_odd, v₂(n)=1, s=2) routed to named
`Dep₁` predicate. [HEURISTIC — necessary conditions only.]

## Step R5 — Concrete evaluation + headline

[PROVED-LEAN] s=1 unconditional (`finrank_two_step_eq_of_factorization_two_eq_one`);
s=2 product formula; decided-regime corollary;
`finrank_KMN_eq_twoPart_closed`: `[K:ℚ]=φ(2l)·l_odd·gcd_odd·d₂closed`.

## Fixpoint

Closed form modulo named predicates. Remaining: (T-sq)/D4
arithmetic evaluation (Phase 71), `Dep₁` quartic test, PIT.
No G1–G4 claim; Erdős 479 open.
