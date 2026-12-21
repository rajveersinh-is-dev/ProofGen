Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a crisp Lean 4 formalization & adversarial audit report for Project A109905 Wave 22 Agent 5:
**Blueprints for Three Clean Lean 4 Theorems + Threshold Audit (`survFactor <= 23` verified -> `B = 24`).**
Currently `ProofGen.A109905` has **174** audited theorems (zero `sorry`, zero `native_decide`, std axioms only), including `no_zero_with_card_S_lt_twelve` (`12 <= |S(n)|`) and `brun_block_ratio_lt_one_at_quarter`.
1. **`omega_N_minimal_unit_int`**: pure `ℤ` formalization of Wave 21 A4's fundamental-unit theorem for `O_N = ℤ[ω_N]`:
   for all `N : ℕ`, `1 ≤ N`, and `u v : ℤ` with `0 < u`, `1 ≤ v`, `u^2 - (N^2 + 4) * v^2 = 4 ∨ u^2 - (N^2 + 4) * v^2 = -4`:
   if `v = 1` then `(N = 1 ∧ u = 3) ∨ (u = N ∧ u^2 - (N^2 + 4) * v^2 = -4)`.
   Give a complete, zero-`sorry` Lean 4 proof (case split `N = 1, 2, 3` by `nlinarith`/`omega`, and `N ≥ 4` via `N^2 < N^2 + 8 < (N + 1)^2`!).
2. **`covering_per_prime_ordering`**: for every real `q : ℝ` with `5 ≤ q`,
   `1 - 2 / q < Real.sqrt (1 - 2 / q) ∧ Real.sqrt (1 - 2 / q) < 1 - 1 / q ∧ 1 - 1 / q < 1 ∧ 1 - 2 / q < (1 - 1 / q) ^ 2`.
   Give a clean, zero-`sorry` Lean 4 proof (check `0 < 1 - 2 / q < 1` so `x < √x`, and `√(1 - 2/q) < 1 - 1/q` by squaring!).
3. **`cyclotomic_two_mul_odd_eq`**: over `ℤ` (using Mathlib's `Polynomial.X_pow_sub_one_eq_prod_cyclotomic` or exact `Finset.prod`), sketch the exact hypotheses and proof of `x ^ (2 * m) + 1 = ∏ d ∈ m.divisors, (Polynomial.cyclotomic (4 * d) ℤ).eval x` for odd `m : ℕ` (`1 ≤ m`) and any `x : ℤ`. Flag any subtle Mathlib edge case (e.g., `x = 1` makes `x^(2m) - 1 = 0`, so prove it as a polynomial identity in `ℤ[X]` first, then evaluate at `x`!).
4. Note cleanly that `B = 24` is the FIRST `survFactor` threshold where `n_max` jumps from `210` to `240` (verify `240 = 2^4 * 3 * 5 -> survFactor 240 = 8 * 1 * 3 = 24`).
End with a 3-line summary.