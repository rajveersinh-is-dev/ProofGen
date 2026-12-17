# Phase 143 — General Bang (all b≥3; base 2 prime powers)

**Outcome: Zsigmondy completed except base 2 general n. No
unconditional infinitude proved.**

New file `Phase143GeneralBang.lean` (34 theorems):
- `cycloBNatAbs b n := |Φ_n(b)|`; classification
  `orderOf_b_eq_ordCompl_of_prime_dvd` (general b);
  product formula; LTE valuation bound
  `factorization_cycloBNatAbs_le` for n≥3 (q=2 case via
  Φ_{2^s}(b)=b^{2^{s-1}}+1 ≡2 [MOD 4] for odd b);
  size `(b−1)^{φ(n)} < |Φ_n(b)|` (Mathlib Eval.lean:292),
  b=3 handled via `n ≤ 2^{φ(n)}` unless n=6 (explicit Φ_6(3)=7).
- **Headline** `exists_primitive_prime_dvd_pow_sub_one_of_three_le`:
  b≥3, n≥1, except (n=2 ∧ b+1=2^k): ∃ prime q∣b^n−1 with
  ord_q(b)=n. Corollary with n∣q−1, q≥n+1.
- Base 2 prime powers: `exists_primitive_prime_dvd_two_pow_sub_one_of_prime_pow`
  (includes n=2). (2,6) documented: Φ_6(2)=3 proved, no
  primitive divisor (genuine Zsigmondy exception).

Remaining gap (exact): b=2, n≥3 not a prime power — need
Φ_n(2) > n (or equivalent) since (b−1)^{φ(n)}=1 degenerates.
Phase 144 attempts this.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9060 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **19972** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase143_verify_suite.py`: **exit 0**, `PASS` (40 checks).

## Recommendation

Commit Phase 143. Next: Phase 144 base-2 Bang completion attempt.
