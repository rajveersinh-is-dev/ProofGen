# Phase 84 — powThreeNegSq83 Closed (Never Occurs)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 84 discharges Phase
83's sole s₂=3 residual:

For `8 ∣ 2l`, `16 ∤ 2l`, `B ≠ 0`, `|sqfRat B| ∈ {1,2}`: no
`x ∈ Fcyc` with `x⁸ = −B²` (`powThreeNegSq83_iff_false84`).
Proof in cycloAdj ℚ(ζ_{8m}): conjugation ρ′=σ(x)/x forces
x²∈ℚ(ζ₈); coefficient comparison then contradicts (T-sq)
descent ℚ(ζ_{4m})→ℚ(ζ_m) (√2 would lie in ℚ(ζ_m), m odd).
Both |sqf|=1 and =2 subcases impossible.

Complete eighth-power criterion:
`exists_pow_eight_rat_iff_powThreeArith84` (no residual);
headline `finrank_KMN_eq_arithComplete_general_s2three`
(s₂=3 arithmetic for all m,n, no named predicate).

Remaining: s₂≥4 closed 2^(s₂)-power criterion (Phase 85;
recursion + obstruction classification for general j),
IdealCountingHyp, averaged UB, abc, error bound.

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase84NegSq.lean`, 16 theorems + 3 defs)

Key: `false_of_pow_eight_neg_sq_mem_cycloAdj`,
`false_of_sq_eq_mem_cycloAdj_sq_two`,
`not_exists_pow_eight_neg_sq_fcyc84`,
`powThreeNegSq83_iff_false84`,
`exists_pow_eight_rat_iff_powThreeArith84`,
`powThreeCond84_iff`, `d2arithThree84` (def),
`finrank_KMN_eq_arithComplete_general_s2three` (headline).

Audit total: **1884 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8912 jobs)`;
  0 errors, 0 `sorry` warnings (rebuilt after final Main edit).
- Axiom audit: **exit 0**, **1884** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase84_verify_suite.py`: **exit 0**, `PASS` (22 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; s₂≥4 arithmetic criterion;
  counting estimate; averaged UB; abc.

## 5. Honest assessment

The degree formula is now arithmetic for v₂(2l)≤3 without
exception. The s₂≥4 criterion (Phase 85) is the last algebraic
gap; beyond it lie only the analytic walls (counting, UB, abc).

## 6. Recommendation

Commit Phase 84. Next: Phase 85 general-j criterion.
