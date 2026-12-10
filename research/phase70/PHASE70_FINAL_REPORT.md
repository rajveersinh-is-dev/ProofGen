# Phase 70 — Two-Part Closed Form Proved (with Named Residual Predicate)

**Outcome: FAILED to achieve G1–G4. No infinitude proved.**
Phase 70 closes the `d₂` factor of the degree formula as an
explicit if-formula in `Fcyc` power tests: for squarefree
`m, n` under Phase 69's hypothesis `hr`,
`[K_{m,n}:ℚ] = φ(2l) · oddPart(l) · oddPart(gcd) · d₂closed`
(`finrank_KMN_eq_twoPart_closed`). The `s=1` case is
unconditional: `d₂ = if k is a square in Fcyc then 1 else 2`.
The `s=2` case is the explicit product formula
(`finrank_two_step_eq_of_factorization_two_eq_two`), and in the
decided sub-regime (a₂ not a square in Fcyc) it collapses to the
single-valued `finrank_two_step_eq_two_of_not_exists_sq`.

New descent at the prime 2: fourth powers over the quadratic
first step descend via the σ(α)=−α eigenvalue argument
(`exists_pow_four_eq_of_mem_adjoin_sq`) — Phase 64's argument
needs no odd-prime hypothesis. Pairing at 2
(`finrank_adjoin_pair_sq`) and pair-four assembly
(`finrank_adjoin_pair_four`) complete the algebra.

**Undecided regime (honest residual):** §3.4's tests (i)/(ii)
do not evaluate the dependence predicate `Dep₁` when
`a ∉ ℚ²` but `a` is a square in `Fcyc` (census regime:
`s=2`, `v₂(n)=1`, `sqf(k)` odd ≠1, `|sqf(k)| ∣ l_odd`;
83,158/1,488,400 combos ≈ 5.59% [VERIFIED within bound]).
There `d₂closed` keeps `Dep₁` as a named ∃-predicate; the
boundary `Dep₁ ⇒ Pow2(a₂)` is proved (T-4)(i); no value is
guessed. Supplying the quartic test there is equivalent to
evaluating (T-sq)/D4 arithmetically — the named missing input
for Phase 71.

Computational support [HEURISTIC / necessary-condition sanity]:
§3.4 transcription validated (Table 3.2 reproduced exactly;
NC1–NC4 pass; 0 anomalies vs Phase 69 bound) on squarefree
m,n ≤ 200 × |k| ≤ 50 (`two_adic_check.py`).

Remaining: (T-sq)/D4 evaluation of Fcyc square tests; `Dep₁`
quartic test; PIT (deepest blocker).

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase70TwoPart.lean`, 16 theorems)

Helpers: `exists_pow_four_eq_sq_iff`, `finrank_adjoin_radical_pow_four`,
`exists_sq_algebraMap_iff_of_mul_sq`, `exists_sq_algebraMap_pow_iff_of_odd`,
`exists_sq_algebraMap_pow_of_even`.
Pairing/descent: `finrank_adjoin_pair_sq`,
`exists_pow_four_eq_of_mem_adjoin_sq`, `finrank_adjoin_pair_four`.
Boundary: `not_exists_pow_four_mul_algebraMap_of_not_exists_sq`,
`exists_pow_four_algebraMap_four_pow_iff`.
Concrete: `finrank_two_step_eq_of_factorization_two_eq_one` (s=1),
`finrank_two_step_eq_of_factorization_two_eq_two` (s=2),
`finrank_two_step_eq_two_of_not_exists_sq`,
`factorization_two_mul_lcm_cases`,
`finrank_KMN_eq_twoPart_closed` (headline),
`finrank_KMN_eq_twoPart_closed_of_not_exists_sq`.

Audit total: **1004 declarations**, standard axioms only.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8860 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **1004** declarations, **0** non-standard
  (token-parsed; `sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase70_verify_suite.py`: **exit 0**, `PASS` (22 checks).
- `two_adic_check.py`: exit 0 (transcription sanity; see §4).

## 4. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude mechanism; single-valued
  `d₂` in the undecided regime; (T-sq)/D4 arithmetic evaluation;
  PIT; continuation.

## 5. Honest assessment

The degree formula is now closed modulo exactly two named
inputs: evaluating squarehood in `Fcyc` for rational `a`
(disc criterion) and the resulting quartic `Dep₁` test. Both
are finite, concrete number-theory statements (Phase 71) —
unlike PIT, they are not analytic walls.

## 6. Recommendation

Commit Phase 70. Next: Phase 71 (T-sq)/D4 evaluation.
