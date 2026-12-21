Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a crisp Lean 4 formalization & adversarial audit report for Project A109905 Wave 23 Agent 5:
**Blueprints for Three Clean Lean 4 Theorems (`survFactor_mul_of_dvd_rad`, `smallest_prime_factor_le_half`, `card_dvd_P_le_one_of_ge_n`).**
Currently `ProofGen.A109905` has **178** audited theorems (zero `sorry`, zero `native_decide`, zero long-line warnings, std axioms only).
1. **`survFactor_mul_of_dvd_rad`**: for any `m n : ℕ`, `1 ≤ m`, `1 ≤ n`, `(∀ p ∈ m.primeFactors, p ∣ n)`, prove:
   `survFactor (m * n) = m * survFactor n`.
   Strategy: `(m * n).primeFactors = n.primeFactors`, `2 ∣ m * n ↔ 2 ∣ n`, and for every `p ∈ n.primeFactors`, `(m * n).factorization p = m.factorization p + n.factorization p` (with `n.factorization p ≥ 1` so `(a + b) - 1 = a + (b - 1)`!). Pull out `∏ p, p ^ m.factorization p = m`!
   Give a clean, zero-`sorry` Lean 4 proof outline with exact Mathlib v4.36.0 lemmas.
2. **`smallest_prime_factor_le_half`**: for any even `N ≥ 4` and `k ∈ [1, N/2]`, if `¬ (P N k).Prime` and `2 ≤ P N k`, then `(P N k).minFac ≤ N / 2`.
   Check the exact inequality: `((P N k).minFac)^2 ≤ P N k = k*(N-k)+1 ≤ (N/2)^2 + 1 < (N/2 + 1)^2`, hence `minFac ≤ N/2`! (Check `N = 4`: `(N/2)^2 + 1 = 5 < 9 = 3^2`, so `minFac ≤ 2`! Check `N = 2`: `k = 1`, `P 2 1 = 2`, prime.)
3. **`card_dvd_P_le_one_of_ge_n`** (or check if `card_dvd_P_le_two_of_gt_half` already exists in `Divisibility.lean`!): for any prime `q ≥ N` and `k₁, k₂ ∈ [1, N/2]`, if `q ∣ P N k₁` and `q ∣ P N k₂`, then `k₁ = k₂`!
   Check the exact proof: `q ∣ P N k₁ - P N k₂` (in `ℤ`), where `P N k₁ - P N k₂ = (k₁ - k₂) * (N - k₁ - k₂)`. Both `|k₁ - k₂| < N/2 < q` and `0 < N - k₁ - k₂ < N ≤ q` (assuming `k₁ ≠ k₂`), contradiction with `q.Prime`!
   (Check edge case `k₁ = k₂ = N/2`: ruled out by `k₁ ≠ k₂`, so `k₁ + k₂ ≤ N/2 + (N/2 - 1) = N - 1`, hence `N - k₁ - k₂ ≥ 1` and `≤ N - 3 < N`!)
End with a 3-line summary.