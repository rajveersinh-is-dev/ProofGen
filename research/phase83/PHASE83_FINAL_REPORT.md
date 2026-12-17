# Phase 83 — 2-Part Arithmetic at s₂=3 (One Named Subcase Left)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 83 evaluates the
2-part orders of Phase 81's `finrank_twoStep_general` for
rational radicands in Fcyc:

- Squares: (T-sq) rational form (`exists_sq_fcyc_iff_sqfRat`).
- Fourth powers (all s₂): classified
  (`exists_pow_four_rat_iff_pow2Arith`): sqfRat∉{±1} impossible
  (Phase72 Galois obstruction after scaling); d=1 iff ±s pass
  (T-sq); d=−1 iff 4∣2l and ±2s pass (T-sq) via (1±i) trick.
- General obstruction: 2^j-th root (j≥2) forces sqfRat∈{±1}
  (`sqfRat_eq_pm_one_of_exists_pow_two_pow`).
- Recursion: `exists_pow_two_pow_succ_eq_sq_iff`
  (Pow_{j+1}(b²) ↔ Pow_j(±b)) for general j.
- Eighth powers at s₂=3 classified except k<0 subcase:
  d∉{±1} impossible; |sqfRat B|∉{1,2} impossible (σx/x
  degree argument, ℚ(ζ₈,s_d) forcing); remaining case named
  `powThreeNegSq83` ((|sqfRat B|∈{1,2}) ∧ ∃x∈Fcyc, x⁸=−alg(B²)).
- Orders at s₂=3: ord₁=2^max(0,v₂(m)−1); ord₂rel read off
  powThreeCond83. Headline `finrank_KMN_eq_arithComplete_general`
  (all m,n; d2arithGeneral: Phase73 values s₂≤2, explicit s₂=3,
  sInf form s₂≥4) with regression lemmas to Phase73 at s₂≤2.

Residuals (exact): (i) powThreeNegSq83 subcase (needs
compositum/Kummer correspondence for quadratic subextensions
of ℚ(ζ_{8m})/ℚ(ζ₈), ramification at 2) — Phase 84 target;
(ii) s₂≥4 closed 2^(s₂)-power criterion.

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase83TwoPartGeneral.lean`, 51 theorems + 7 defs)

Key: `exists_sq_fcyc_iff_sqfRat`, `exists_pow_two_pow_succ_eq_sq_iff`,
`exists_pow_four_rat_iff_pow2Arith`,
`sqfRat_eq_pm_one_of_exists_pow_two_pow`,
`exists_pow_eight_rat_iff_powThreeArith83`,
`sInf_ord_one_eq_of_factorization_two_eq_three`,
`sInf_ord_two_rel_eq_of_factorization_two_eq_three`,
`finrank_twoStep_eq_arith_general`,
`finrank_KMN_eq_arithComplete_general` (headline).

Audit total: **1868 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8910 jobs)`;
  0 errors, 0 `sorry` warnings (rebuilt after final Main edit).
- Axiom audit: **exit 0**, **1868** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase83_verify_suite.py`: **exit 0**, `PASS` (57 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; powThreeNegSq83 subcase; s₂≥4
  arithmetic; counting estimate; averaged UB; abc.

## 5. Honest assessment

The degree formula is arithmetic for v₂(2l)≤3 outside one
explicit finite subcase (k<0, |sqfRat B|∈{1,2} at s₂=3), and
in exact sInf form beyond. Phase 84 targets that subcase via
ramification at 2 in the ζ_{8m} tower.

## 6. Recommendation

Commit Phase 83. Next: Phase 84 powThreeNegSq83 closure.
