# Phase 73 — Self-Recursion Ledger (Arithmetic Completion)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale check + scout correction

[DATA] Clean at open. Explore scout scoped Phase 44 chain and
corrected Phase 72's scope: (1,0)/(1,1) Dep₁ and Dep₂ remained
∃-form. Errata appended to PHASE72_FINAL_REPORT.md.

## Step R1 — (0,1) without hkdvd

[PROVED-LEAN] Dep₁ ⇔ quarticArith (√k∉Fcyc ⟹ Dep₁ false by
(T-4)(i)); Dep₂ ⇔ D(k)∨D(−k) by (T-4)(ii) on a₂.

## Step R2 — (1,0) swapped roles

[PROVED-LEAN] a₂ rational square root v=k^{l/2n}; Dep₁ ⇔
D(v)∨D(−v)∨D(J)∨D(−J), J=v·2^{l/m}; Dep₂ always true.

## Step R3 — (1,1) both odd

[PROVED-LEAN] Dep₁ ⇔ quarticArith l k ∨ quarticArith l (4k)
(second root differs by F-square); Dep₂ ⇔ D(k)∨D(−k)∨D(J₂)∨D(−J₂).

## Step R4 — Assembly

[PROVED-LEAN] d2arith def (case table) +
finrank_KMN_eq_arithComplete: [K:ℚ] = φ(2l)·oddPart(l)·
oddPart(gcd)·d2arith, no Fcyc ∃-predicates, no residuals.

## Fixpoint

Degree formula arithmetic-closed (squarefree, hr). Remaining:
SectorSplitHypFour assembly (Phase 74), δ-positivity (Phase 75),
PIT, non-squarefree steps. No G1–G4 claim; Erdős 479 open.
