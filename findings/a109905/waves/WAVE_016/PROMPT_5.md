Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO `sorry`, NO `native_decide`) for:
1. `quadNorm_eps_mul`: define `def quadNorm (N a b : ℤ) : ℤ := a ^ 2 - a * b * N - b ^ 2` and prove:
   - `quadNorm N a 1 = -(a * (N - a) + 1)`
   - `quadNorm N (-b) (b * N - a) = -quadNorm N a b`
   - `quadNorm N (b * N - a) (-(b * N - a) * N - b)`? (No, just the second step `b₂ = b * N + b₀`, i.e., for `a₁ = -b₀, b₁ = b₀ * N - a₀, a₂ = -b₁, b₂ = b₁ * N - a₁`, prove `b₂ = N * b₁ + b₀` and `Int.gcd b₀ b₁ = Int.gcd a₀ b₀`!)
2. `brun_stirling_lower`: for all `n : ℕ`, prove `(n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ)` (1–2 lines via `Real.pow_div_factorial_le_exp`!).
3. `moment_no_go_two_atom`: formalize the exact **Higher-Moment No-Go Theorem**! Given `c₂ : ℝ` with `1 ≤ c₂`, define `p := 1 / c₂`, and prove:
   - `p + (1 - p) = 1`
   - `0 ≤ p ∧ p ≤ 1`
   - `p * c₂ + (1 - p) * 0 = 1`
   - `p * c₂ ^ 2 + (1 - p) * 0 ^ 2 = c₂`
   - `∀ k : ℕ, 1 ≤ k → p * c₂ ^ k + (1 - p) * 0 ^ k = c₂ ^ (k - 1)`!
4. `N_surv_dvd_factor_bounds`: define the exact odd-prime factor `def survFactor (n : ℕ) : ℕ := (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p - 1) * (p - 2)`.
   Prove that if `survFactor n ≤ 9`, then:
   - `∀ p ∈ n.primeFactors, p ≤ 11`
   - `n.factorization 2 ≤ 4`
   - `n.factorization 3 ≤ 3`
   - `n.factorization 5 ≤ 1`
   - `n.factorization 7 ≤ 1`
   - `n.factorization 11 ≤ 1`!
Conclude with a 3-line summary.