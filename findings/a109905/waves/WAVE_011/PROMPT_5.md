Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO sorry, NO native_decide) for the **combinatorial heart of Theorem J2-Brun**!
Provide complete Lean 4 proofs for:
1. brun_binom_alternating_sum: for all m, K : Nat with 1 <= K and K <= m,
   ∑ j ∈ Finset.Icc K m, (-1 : ℤ) ^ (j - K) * (Nat.choose m j : ℤ) =
     (Nat.choose (m - 1) (K - 1) : ℤ).
   (Hint: Pascal's identity Nat.choose (n+1) (r+1) = Nat.choose n r + Nat.choose n (r+1) makes this a 3-line telescoping induction on m!)
2. brun_binom_alternating_le: for all m, K : Nat with 1 <= K and K <= m,
   (Nat.choose (m - 1) (K - 1) : ℤ) ≤ (Nat.choose m K : ℤ).
   (Immediate from Pascal's identity!)
3. brun_single_block_mobius_nonneg: for any finite type/set P and 1 <= K,
   0 ≤ ∑ T ∈ P.powerset.filter (fun T => K ≤ T.card), (-1 : ℤ) ^ (T.card - K).
   (Group by T.card = j and apply brun_binom_alternating_sum!)
4. brun_s0_bound_rational_b3: for any e_val : ℚ with (41 : ℚ) / 32 ≤ e_val,
   (2 * 3 - 1 : ℚ) + 2 / (e_val - 1) < 13.
5. interval_block_rem_abs_le: for L, d, rho, c : ℤ with 0 < d, 0 <= rho, 0 <= c, c <= rho,
   let m := L / d; let rem := L % d;
   |((m * rho + c : ℤ) : ℚ) - (rho : ℚ) * (L : ℚ) / (d : ℚ)| ≤ (rho : ℚ).
   (Exact Flag 2 remainder bound |r_d| <= rho(d) <= 2^{nu(d)}!)
Conclude with a 3-line summary.