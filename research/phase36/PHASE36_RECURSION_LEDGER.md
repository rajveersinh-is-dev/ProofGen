# Phase 36 — Self-Recursion Ledger

Labels: [PROVED-LEAN | OPEN].

## Step R1 — Composite supply formalization

[PROVED-LEAN] compHitDivsFour def (ℤ natAbs divisors, Classical filter),
mem_A_of_compHit via Phase 13 criterion, CompSupplyHyp ⟹ infinite.
Korselt condition needs ≥3 prime factors (2-prime squarefree M cannot
satisfy r−1∣M−1 for both r unless equal) — composite supply is genuinely
composite-only, disjoint from prime-hit ν_p.

## Step R2 — Census (S1, pending)

Truncated composite-hit counts vs Σ2^{ω^Q}/φ scale; integrated on landing.

## Step R3 — Theory (S2, pending)

Divisor character sums ∏(1+χ(q)): main term 2^{ω_p}/φ_p ~ (log X)³ total
scale ≫ Main — supply counts abundant; equidistribution of divisor
classes mod d_p is the obstruction (Paley–Zygmund second-moment route
assessed in audit).

## Step R4 — Red team (S3, pending)

Formalization audit (cast route, decidability, edge cases).

## Step R5 — Composite census (S1)

[COMPUTED truncated] ν^comp_Q ≡ 0 at all checkpoints (k=36/18/10/6,
X≤10⁶, Q≤10⁷): 0 of 6,716 enumerated subsets Carmichael (size-2
impossible by Korselt; size≥3 subsets exist but fail r−1∣M−1).
Composite supply produces 0 new p beyond prime hits in box.
Heuristic scale Σ2^ω/φ=27.2 total vs 6 mod-only hits.

## Step R6 — Composite theory (S2)

Exact criterion: sharp ⟺ ord-Korselt ord_r(k)∣M−1 (Carmichael strictly
stronger; 2-prime sharp allowed). Heuristic Σν^comp ~ C_k·S(X)~loglog X
(c=0), suppressed vs prime Main~log X. Probe: 0/389 sharp-compound
(p≤500 complete factorisation); k=2 control positive. Paley–Zygmund
moments = HT-AD-strength (sharp-divisor equidistribution + pair/AP
uniformity). Composite supply ≙ HT-AD, not weaker.

## Fixpoint

Composite supply formalized end-to-end (def + criterion + infinitude);
its hypothesis remains open at divisor-equidistribution strength.
No G1–G4 milestone claimed.
