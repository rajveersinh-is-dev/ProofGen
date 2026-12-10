# Phase 72 — Self-Recursion Ledger (Quartic Dep₁ Test)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale check

[DATA] Clean at open (Phase 71 commit verified; an unrelated
untracked duplicate draft Phase72Dep1.lean noted, untouched).

## Step R1 — Galois negation

[PROVED-LEAN] `exists_gal_neg_of_sq_eq_mem_cycloAdj`: in the
abelian cyclotomic adjoin, some automorphism negates √d
(via IsGalois.mem_bot_iff_fixed).

## Step R2 — Degree obstruction

[PROVED-LEAN] `{1,i,s,is}` linearly independent
(`linearIndependent_one_I_s_Is`); `[ℚ(i,s):ℚ] ≥ 4`
(`four_le_finrank_adjoin_I_s`). If y⁴=k∈Fcyc then
ℚ(i,s)⊆ℚ(y), degrees force ℚ(y)=ℚ(i,s), y=a+bs gives
(a/b)²=−d in ℚ(i) — impossible for squarefree d∉{±1}
(`false_of_pow_four_mem_cycloAdj_of_sqfInt_ne_pm_one`).

## Step R3 — Criterion assembly

[PROVED-LEAN] `exists_sq_sqrt_or_neg_cycloAdj_iff` (d=1, −1
reduce to (T-sq); else never); Fcyc bridge;
`dep1_iff_dep1Arith_undecided`.

## Step R4 — Headline

[PROVED-LEAN] `finrank_KMN_eq_arith_dep1Arith_uncond`:
single-valued d₂ in undecided regime; corollary d₂=2 for
sqfInt k ∉ {±1}. No residual hypothesis.

## Fixpoint

Degree formula fully arithmetic (squarefree, hr). Remaining:
conditional infinitude under PIT (Phase 73), PIT,
non-squarefree steps. No G1–G4 claim; Erdős 479 open.
