# Phase 142 — Odd-a Bang Extension (omegaFour for all a)

**Outcome: Tier A proved for all a. Infrastructure, not new coverage.**

New file `Phase142OddBang.lean` (9 theorems):
- `dvd_half_sub_one_of_orderOf_four_eq`: ord_q(4)=n (q odd prime)
  ⟹ n ∣ (q−1)/2 [4=2² square mod q].
- `two_mul_add_one_le_of_orderOf_four_eq`: q ≥ 2n+1.
- `ne_add_one_of_orderOf_four_eq_of_two_le`: q ≠ n+1 (n≥2).
- `not_dvd_cycloFourNatAbs_add_one_of_prime`: v_{n+1}(Φ_n(4))=0
  when n+1 prime — the exact valuation the size route needed.
- `omegaFour_pos_eventually_four_pow_of_odd` (headline, Odd a),
  `omegaFour_pos_eventually_four_pow` (ALL a, subsumes Phase 139),
  concrete k=4, divergence transfer form.

Standing caveat (docstring): k=4^a ∈ {0,−1,±2^i} known family
regardless; value is Bang infrastructure completeness.
AbcPow10 remains needed for general k (omegaFour route).

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9058 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **19938** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase142_verify_suite.py`: **exit 0**, `PASS` (15 checks).

## Recommendation

Commit Phase 142. Next: Phase 143 general Bang (all bases b≥2).
