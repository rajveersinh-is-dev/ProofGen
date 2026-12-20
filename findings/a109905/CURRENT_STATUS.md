# Project A109905 — Current Status

- **Branch:** `a109905-research`
- **Resolution Status:** OPEN
- **Completed Waves:** 2 (all 10 reports received across Waves 1–2 and audited line-by-line by Antigravity)
- **Next Wave:** Wave 3 (5 parallel OpenCode `subquadratic/subq-savant-1.4#high` agents via JSONL streaming)
- **Authoritative Lean 4 Build:** PASS (`lake build ProofGen.A109905.Main`, exit 0, 5915 jobs, 0 errors, 0 `sorry`)
- **Axiom Audit:** PASS (**68** audited theorems in `ProofGen.A109905.*`, all using only `[propext, Classical.choice, Quot.sound]`; zero forbidden markers in code)

## Lean Modules (`ProofGen/A109905/`)

| Module | Verified Contents | Status |
|---|---|---|
| `Statement.lean` | `P`, `a`, `knownZeros`, `conjecture`, `noAdditionalZeros`, `conjecture_iff_not_noAdditionalZeros` | PASS |
| `BasicLemmas.lean` | Zero/pos iff, bounds, monotonicity, `four_mul_P_*`, `a_1..a_6, a_30, a_54`, `not_isSquare_n_sq_add_four`, shift/pairing/Bézout, linear-sub discriminant, **corrected Theorem 4.3** (`sq_add_four_poly_natDegree_zero`, `sq_add_four_poly_int_eq_zero`) | PASS |
| `Divisibility.lean` | Parity, mod-3, `6 ∣ n`, `dvd_P_of_dvd_n_of_sq_modEq_one`, `dvd_P_iff_zmod_sq`, `not_dvd_P_of_not_isSquare`, **pairwise coprimality** (`P_add_mul_sub_eq`, `dvd_sub_or_add_of_dvd_two_P`, `not_dvd_two_P_of_ge_n`) | PASS |
| `Congruences.lean` | `mod 36/72`, exact `2/4/8`-adic iff, `dvd_P_iff_sq_modEq_one_of_dvd`, **Theorem C** (`no_finite_covering`, `no_finite_covering_six_mul`), **`2*3^b` periodicity** (`P_two_mul_three_pow_six_mul`, `P_two_mul_three_pow_six_eq`, `five_not_dvd_*`, `seven_not_dvd_*`, `disc_two_mul_three_pow_zmod`, `isSquare_disc_*_add_orderOf`, `not_dvd_P_two_mul_three_pow_of_period`) | PASS |
| `PrimeExistence.lean` | `a_pos_of_three_mul_sub_eight_prime` (`k=3`), `a_pos_of_four_mul_sub_fifteen_prime` (`k=4`), **`a_pos_iff_exists_shifted_prime_factorization`** | PASS |
| `Covering.lean` | `exists_dvd_P_iff_legendreSym` (`p ≤ n`), `a_eq_zero_iff_forall_exists_prime_dvd_le`, `prod_covering_gt`, `lcm_eq_prod_of_pairwise_coprime`, `lcm_covering_primes_gt`, `lcm_q2_regression` | PASS |
| `Main.lean` | Re-export barrel | PASS |

## Wave 3 High-Leverage Targets
1. **Unconditional positive lower density `#{n ≤ X : a(n) > 0} ≥ c₀ X`?** (Wave 3 Agent 3: inclusion-exclusion over `k ≤ c log X` with uniform Selberg sieve upper bound on prime pairs `k₁n + 1 - k₁²`, `k₂n + 1 - k₂²`!)
2. **Unconditional polynomial 2-class Jacobsthal bound `g₂(M; A) ≪ ω(M)^C`?** (Wave 3 Agent 2: immediately kills Horn I `"all q ∣ N"` zeros unconditionally and proves `max Q ≫ N^{1/C}`!)
3. **Exact Jacobsthal sum `∑_{n mod p} ((n²+4)/p) = -1` and `p`-adic lifting + odd-`n` structure** (Wave 3 Agent 1)
4. **Combined small-prime immunity & CRT structure for `n = 2·3^b` and `n = 2·3^b·5^c`** (Wave 3 Agent 4)
5. **Lean 4 formalization** of `at_most_one_pair_dvd_of_gt_half_n`, `eleven_not_dvd_*`, `thirteen_not_dvd_*`, `sum_legendreSym_n_sq_add_four`, `card_survivor_classes` (Wave 3 Agent 5)
