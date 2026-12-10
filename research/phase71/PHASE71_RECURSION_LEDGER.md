# Phase 71 — Self-Recursion Ledger ((T-sq)/D4)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale check + recovery

[DATA] Clean at open. Two prover sessions lost to harness
errors; drafts recovered from disk (lead compile-checked:
74 theorems, 8 tail errors at lines 1584–1626); finisher
session completed via ∀-wrapped adjoin induction fix.

## Step R1 — sqf/discInt API

[PROVED-LEAN] `sqfNat`/`sqfInt` (squarefree kernel via
factorization parity), `quadDisc` (= d if d≡1(4) else 4d),
divisibility characterisations (`prime_dvd_quadDisc_*`,
`four/eight_dvd_quadDisc_iff`).

## Step R2 — Discriminant of ℚ(√d)

[PROVED-LEAN] `discr_adjoin_sqrt`: NumberField.discr ℚ⟮√d⟯ =
quadDisc d (QuadraticAlgebra integral closure +
discr_quadraticAlgebra; elementary integral-basis route in
parallel draft). `quadDisc_isFundamentalDiscr`.

## Step R3 — Sufficiency (Gauss sums)

[PROVED-LEAN] `exists_sq_eq_chi4_mul_prime_mem_cycloAdj`
(τ²=χ₄(p)p, τ∈ℚ⟮ζ_p⟯ termwise), composed:
`exists_sq_mem_cycloAdj_of_natAbs_dvd` — |disc|∣N ⟹ √d∈ℚ(ζ_N).

## Step R4 — Necessity + D4

[PROVED-LEAN] ramification route (`not_dvd_discr_of_mem_cycloAdj`,
tower discr divisibility); 2-case descent
`twoPartSqNecessity_proved` along ℚ(ζ_{4m})=ℚ(ζ_m)(i).
Assembled: `exists_sq_mem_cycloAdj_iff`,
`exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond`.

## Step R5 — Tests + headline

[PROVED-LEAN] ±1/±2 decided (`exists_sq_neg_one_fcyc_iff`,
`not_exists_sq_two/neg_two_fcyc`); odd-power preservation;
`finrank_KMN_eq_arith_uncond` (arithmetic closed form).
`Dep₁` reduced to √√k ∈ Fcyc (`undecided_regime_dep1`).

## Fixpoint

(T-sq) closed. Remaining: `Dep₁` quartic test (Phase 72),
PIT, non-squarefree steps. No G1–G4 claim; Erdős 479 open.
