Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a complete, rigorous, textbook-clean Markdown proof of the three remaining analytic helper lemmas inside **Theorem PD-1D-BV** for Project A109905 Wave 9 Agent 3:
1. **Lemma A (Divisor-sum bound):** Prove rigorously that for all D >= 2,
     sum_{d <= D} mu^2(d) * 9^{omega(d)} / phi(d) <= prod_{p <= D} (1 + 9/(p-1)) <= prod_{p <= D} (1 - 1/p)^{-9} << (log D)^9,
   using Bernoulli's inequality (1 + 9/(p-1)) <= (1 + 1/(p-1))^9 = (1 - 1/p)^{-9} and Mertens' theorem!
   Then use phi(k_1 d) >= phi(k_1) phi(d) to deduce the first Cauchy-Schwarz factor is << (k_1 / phi(k_1))^{1/2} X^{1/2} (log X)^{9/2} << X^{1/2} (log X)^5!
2. **Lemma B (Tail convergence of the primorial-index ratio):** Prove rigorously that
     prod_{p > p_r} E[S_p]^2 / E[g_p']  ->  1   as r -> inf,
   where E[S_p] = 1 + 1/(p(p-1)), E[g_p] = 1 + (3p - z_p - 2)/(p(p-1)^2) (z_p in {0, 2}), and the extra q | k_1, q nmid k_2 factor gives E[g_p'] <= E[g_p] * (1 + 1/(p(p-1)))!
   (Use absolute convergence of sum_p 1/p^2 < inf.)
3. **Lemma C (Small-value and 2K-cutoff bounds):** Prove rigorously that for K = floor((log X)^2), M = floor(K / Q_r), z = X^{1/4}/(log X)^{B/2}:
   - #{n in [1, 2K) : a(n) > 0} <= 2K = o(X),
   - for each pair (m_1, m_2), #{n in [2K, X] : P_n(k_1) <= z or P_n(k_2) <= z} <= 2z + 2 = o(X / M^2)!
End with a 3-line summary.