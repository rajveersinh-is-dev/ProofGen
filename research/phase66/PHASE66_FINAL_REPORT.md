# Phase 66 — Odd Evaluation Bridge Proved

**Outcome: FAILED to achieve G1–G4. No infinitude proved.** Phase 66
reduces odd-part power tests over `Fcyc` to rational valuations:
a natural with `q`-divisible factorization everywhere is a `q`-th
power (explicit product root); `padicValRat r a` is the difference
of `Nat.factorization` values of numerator/denominator; hence
(odd `q`) `a` is a `q`-th power in `ℚ` iff `q ∣ padicValRat r a`
for all primes `r` (coprimality of num/den separates the two
factorizations; sign absorbed since `q` is odd). By G6
(Phase 62), powers and dependence of rationals in `ℚ(ζ_N)`
descend to `ℚ`, so the pairing assembly (Phase 65) over `Fcyc`
is evaluated by `padicValRat` of `4^{l/m}` and `k^{l/n}`.
Remaining: the odd product formula (`∏ d_q = l_odd·gcd_odd`),
2-part tests, closed form, PIT.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.
Stale-process check at phase start: none running.

## 2. Kernel-checked Lean results (new file `Phase66OddEval.lean`)

- `exists_pow_eq_of_forall_prime_dvd_factorization`: Nat root.
- `padicValRat_eq_factorization_sub`: valuation formula.
- `exists_pow_rat_iff_forall_dvd`: rational power criterion.
- `exists_pow_cyclotomic_iff`, `depends_cyclotomic_iff`: G6 descents.

Audit total: **973 declarations**, standard axioms only.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8852 jobs)`;
  0 errors, 0 `sorry` warnings; 40 threshold warnings (kernel-checked).
- Axiom audit: **exit 0**, **973** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase66_verify_suite.py`: **exit 0**, `PASS` (chains to Phase 17).

## 4. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude mechanism; odd product
  formula, 2-part, closed form; PIT; continuation.

## 5. Honest assessment

Odd-part dependence over `Fcyc` is now a finite valuation check
in `ℚ`. Evaluating `∏_{q odd} d_q` needs the case analysis on
`v_q(m), v_q(n)` and `v_r(k)` (Phase 43 §3.3/3.5), then the
2-part finite tests. PIT remains the deepest blocker.

## 6. Recommendation

Commit Phase 66. Next: odd product evaluation.
