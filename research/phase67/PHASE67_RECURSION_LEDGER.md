# Phase 67 — Self-Recursion Ledger (Odd Evaluation)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale process check

[DATA] No `python`/`lean` processes running at phase start.

## Step R1 — Valuations of `4`

[PROVED-LEAN] `v₂(4)=2` (pow+self), `v_r(4)=0` odd `r`
(factorization formula).

## Step R2 — Power criteria

[PROVED-LEAN] `padicValRat.pow` + Phase 66 criterion;
`r₀`-coordinate forces `q∣e` for `k^e`; `r=2` for `4^e`
(`q` odd ⟹ coprime to `2`).

## Step R3 — Dependence forces

[PROVED-LEAN] `padicValRat.mul/pow` at `r₀`: dependence gives
`q ∣ e₂·v_{r₀}(k)` resp. `q ∣ i·e₂·v_{r₀}(k)`; prime
divisibility + `q∤v_{r₀}(k)` conclude.

## Fixpoint

Evaluation in Lean. Remaining: odd product assembly, 2-part
(G7–G8), closed form, PIT. No G1–G4 claim; Erdős 479 open.
