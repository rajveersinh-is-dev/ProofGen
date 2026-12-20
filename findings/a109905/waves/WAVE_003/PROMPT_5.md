Do NOT call any tools. Write a rigorous, self-contained Markdown report (700-1000 words) for Project A109905 Wave 3 Agent 5 (Lean 4 Proofs & Adversarial Audit Blueprint).
Note: ProofGen/A109905/ currently has 68 audited Lean 4 theorems (all exit 0, standard axioms only, ZERO sorry, ZERO native_decide). Do NOT mention Erdos 479 (this project is strictly OEIS A109905!).
Provide complete, clean, ready-to-compile Lean 4 proof sketches (using Mathlib v4.36.0 API) for:
1. at_most_one_pair_dvd_of_gt_half_n: if p.Prime, n/2 < p, 1 <= k1 < k2 <= n/2, p | P n k1, p | P n k2, then k1 + k2 = n - p.
2. card_dvd_P_le_two_of_gt_half_n: for prime p with n/2 < p, #{k in Icc 1 (n/2) : p | P n k} <= 2 (and <= 1 when n <= p!).
3. eleven_not_dvd_P_two_mul_three_pow_of_mod_5: b % 5 in {0, 1, 4} (b >= 1, j <= 3^(b-1)) => ¬ 11 | P (2 * 3^b) (6 * j).
4. thirteen_not_dvd_P_two_mul_three_pow_of_three_dvd: 3 | b (b >= 1, j <= 3^(b-1)) => ¬ 13 | P (2 * 3^b) (6 * j).
5. Also adversarially check the Wave 3 Agent 3 Bonferroni positive-density idea:
   #{n <= X : a(n) > 0} >= sum_{k<=K} |A_k(X)| - sum_{k1<k2<=K} |A_{k1}(X) cap A_{k2}(X)| with K = alpha * log X.
   What exact Mathlib/analytic gap separates this from an unconditional c_0 * X theorem? Check every subtle trap: Siegel-Walfisz uniformity at q = k <= alpha log X, uniform 2D Selberg sieve error term, AND the fact that k <= alpha log X implies 1 - k^2 has size ~ k^2 (is gcd(k, 1-k^2)=1 enough for Siegel-Walfisz when the shift is 1 - k^2, NOT fixed?! Remember P_n(k) = kn + (1 - k^2) runs up to k X <= alpha X log X!).
Finish with a 3-line summary.