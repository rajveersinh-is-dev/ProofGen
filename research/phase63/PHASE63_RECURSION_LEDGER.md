# Phase 63 — Self-Recursion Ledger (G5 Infrastructure)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale process check

[DATA] No `python`/`lean` processes running at phase start.

## Step R1 — Coprime product over finite sup

[PROVED-LEAN] `finrank_sup_finset_eq_prod` by Finset induction:
`LinearDisjoint.of_finrank_coprime` (coprime to a product from
pairwise coprime) + `finrank_sup`.

## Step R2 — Bézout compositum

[PROVED-LEAN] `adjoin_pair_eq_sup_pow`: `α = ∏ (α^(e i))^(u i)`
(zpow prod induction), each factor in its step, hence in the sup;
reverse by `Finset.sup_le` + `pow_mem`.

## Step R3 — Combined formula

[PROVED-LEAN] `finrank_adjoin_pair_eq_prod`: rewrite by R2, apply R1.

## Fixpoint

Decomposition infrastructure in Lean. Remaining: pairing count
(G5), 2-part (G7–G8), closed form, PIT. No G1–G4 claim;
Erdős 479 open.
