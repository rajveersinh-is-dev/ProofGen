# Phase 71 — (T-sq) Proved Unconditionally; Arithmetic Closed Form

**Outcome: FAILED to achieve G1–G4. No infinitude proved.**
Phase 71 evaluates Phase 70's named square tests arithmetically.
For arbitrary integer radicand `a ≠ 0`:
`∃ x ∈ Fcyc, x² = (a:ℚ) ↔ |(quadDisc (sqfInt a))| ∣ 2·lcm(m,n)`
(`exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond`), where
`sqfInt` is the squarefree kernel and `quadDisc d = d` if
`d ≡ 1 (4)`, else `4d`. Sufficiency by quadratic Gauss sums
(`gaussSum_sq` + termwise membership in ℚ(ζ_p), composed over
prime squarefree components); discriminant of ℚ(√d) computed
(`discr_adjoin_sqrt`); necessity by ramification
(`not_dvd_discr_iff_forall_liesOver` + cyclotomic unramifiedness);
the hard 2-case D4 proved by descent along
`ℚ(ζ_{4m}) = ℚ(ζ_m)(i)` (`twoPartSqNecessity_proved`).

Headline: `finrank_KMN_eq_arith_uncond` — Phase 70's closed
form with every ∃-square test replaced by disc-divisibility
arithmetic (`s=1`: `(quadDisc (sqfInt k)).natAbs ∣ 2l`;
`s=2`: `Even (l/m) ∨ 8 ∣ 2l` first-factor test, ±2 tests
decided: √2, √−2 ∉ Fcyc for squarefree l; √−1 ∈ Fcyc iff 2∣l).

**Sole residual:** the quartic `Dep₁` predicate in the
undecided regime, reduced exactly (`dep1_iff_exists_sq_sqrt_or_neg`,
`undecided_regime_dep1`) to whether `√(√k) ∈ ℚ(ζ_{2l})` —
no (T-sq) argument decides it; not guessed. Phase 72 target.

Remaining thereafter: PIT (deepest blocker); non-squarefree
prime-power steps.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase71SquareTests.lean`, 82 theorems + 6 defs)

Key: `discr_adjoin_sqrt`, `exists_sq_mem_cycloAdj_of_natAbs_dvd`,
`exists_sq_mem_cycloAdj_iff`, `twoPartSqNecessity_proved`,
`exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond`,
`exists_sq_neg_one_fcyc_iff`, `not_exists_sq_two_fcyc`,
`not_exists_sq_neg_two_fcyc`, `dep1_iff_exists_sq_sqrt_or_neg`,
`undecided_regime_dep1`, `finrank_KMN_eq_arith_uncond`.
Defs: `cycloAdj`, `quadDisc`, `sqfNat`, `sqfInt`,
`TwoPartSqNecessity` (discharged).

Audit total: **1086 declarations** (1080 with standard axioms
+ 6 axiom-free `decide` computations), **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8886 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **1086** declarations accounted,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase71_verify_suite.py`: **exit 0**, `PASS` (88 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude mechanism; the quartic
  `Dep₁` test (√√k membership); PIT; continuation; non-squarefree
  case.

## 5. Honest assessment

The Kummer-algebraic degree formula is now arithmetic except
for one quartic membership question in a thin regime
(5.59% of census combos). That question (Phase 72) is a
concrete quartic-Gauss-sum/2-adic problem. After it, the
remaining wall is purely analytic (PIT).

## 6. Recommendation

Commit Phase 71. Next: Phase 72 `Dep₁` quartic test.
