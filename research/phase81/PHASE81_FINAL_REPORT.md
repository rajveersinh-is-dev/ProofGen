# Phase 81 — Non-Squarefree Degree Formula (Odd Part Complete)

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Phase 81 removes Squarefree
from the odd part of the degree formula:

- Prime-power descent (`exists_pow_eq_mul_pow_of_mem_adjoin_pow`,
  DescentPP) + G6PP (`exists_pow_prime_pow_eq_of_cyclotomic`):
  q^s-th power descent ℚ(ζ_N)→ℚ and over first-step adjoin.
- Odd step (`finrank_step_odd_prime_pow`): for odd prime q with
  a=v_q(m), b=v_q(n), degree = `q^(a+b)` — α-order q^a,
  relative β-order q^b. Generalized `hr` has the SAME form as
  Phase 68 (∃ odd prime r₀, `q ∤ v_{r₀}(k)`); without it the
  formula fails (counterexample q=3,m=3,n=9,k=27: degree ≤9<27).
- Assembly: `[K_{m,n}:Fcyc] = d₂ · oddPart(m)·oddPart(n)` for
  ALL m,n≠0 (`finrank_fcyc_KMN_eq_general`); headline
  `finrank_KMN_eq_general`: `[K:ℚ] = φ(2l)·oddPart(m)·oddPart(n)·d₂`.
- Arithmetic d₂ recovered when v₂(2l)≤2
  (`finrank_KMN_eq_d2arith_general`, Phase73 values).

Residual (named, exact): s₂≥3 2-part — `finrank_twoStep_general`
gives d₂ as product of two sInf order predicates (a₁=4^{l/m},
a₂=k^{l/n} in Fcyc); arithmetic evaluation needs 8th+-power
criteria in Fcyc beyond Phase 73's quartic tests.

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase81GeneralMN.lean`, 15 theorems)

Key: `exists_pow_rat_iff_forall_dvd_of_odd`,
`exists_pow_prime_pow_cyclotomic_iff`,
`exists_pow_eq_mul_pow_of_mem_adjoin_pow`,
`finrank_adjoin_pair_pow`, `finrank_step_odd_prime_pow`,
`prod_odd_primeFactors_erase_two_pow_eq`,
`gcd_two_mul_lcm_exponents_general`,
`finrank_fcyc_KMN_eq_general`, `finrank_twoStep_general`,
`finrank_KMN_eq_general` (headline),
`finrank_KMN_eq_d2arith_general`.

Audit total: **1435 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8906 jobs)`;
  0 errors, 0 `sorry` warnings (rebuilt after final Main edit).
- Axiom audit: **exit 0**, **1435** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase81_verify_suite.py`: **exit 0**, `PASS` (21 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; s₂≥3 arithmetic 2-part; counting
  estimate; averaged UB; abc; error bound.

## 5. Honest assessment

The degree formula is now complete for odd primes in full
generality, with the 2-part arithmetic exactly where Phase 73
left it (v₂≤2) and named predicates beyond. Remaining analytic
walls (counting, averaged UB, abc) are untouched by design.

## 6. Recommendation

Commit Phase 81. Next: Phase 82 HrAll capstone batch.
