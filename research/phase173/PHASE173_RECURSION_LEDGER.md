# Phase 173 — Self-Recursion Ledger (Principal ψ-Rate)

Labels: [PROVED-LEAN | REFUTED-ROUTE | OPEN-HYP].

## Step R1 — Λ-Perron kernel bound

[PROVED-LEAN] Λ-kernel error ≤200·X(1+logX)²/T.

## Step R2 — Obstruction at β=5/8

[REFUTED-ROUTE] psiContourErr173_lower173: ∀T, error
≥cX(logX)^{2/5} (Perron needs T≫(logX)²; vertical T≪(logX)^{8/5}).

## Step R3 - μ-transfer + planned sharp route

[PROVED-LEAN] Λ=log*μ identity; ψ=Σμ·logSum.
[ANALYSIS-ONLY] Insufficiency (log)^{5/3}; sharp-width route
(not declared in Lean).

## Fixpoint

G1 open. Phase 174: G2 conductor grouping.
