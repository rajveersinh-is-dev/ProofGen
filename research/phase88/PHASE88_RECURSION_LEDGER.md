# Phase 88 — Self-Recursion Ledger (Davenport Sandwich)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale check

[DATA] Clean at open. Namespace note: file uses
`ProofGen.Erdos479.Phase88` (audit entries prefixed accordingly).

## Step R1 — Upper bound

[PROVED-LEAN] disjoint translates: card·μ(F) ≤ μ(S+F)
(measure_iUnion₀ over lattice∩S, finiteness via bounded+discrete).

## Step R2 — Lower bound (erosion)

[PROVED-LEAN] μ(erosion S F) ≤ card·μ(F); inner erosion variant.

## Step R3 — Difference bound

[PROVED-LEAN] segment-meets-frontier ⟹ S+F ⊆ S ∪ (frontier+(F−F))
and S ⊆ erosion ∪ (frontier+(F−F)) ⟹ |card·μ.real F − μ.real S|
≤ μ.real(frontier S + (F−F)); scaled + ZLattice forms.

## Fixpoint

Ingredient 1 done. Remaining: frontier-tube bound for
normLeOne (Phase 89), assembly (Phase 90), UB/abc.
No unconditional claim; Erdős 479 open.
