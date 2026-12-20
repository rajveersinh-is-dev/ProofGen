Do NOT call any tools. Write a rigorous, self-contained Markdown report (700-1000 words) for Project A109905 Wave 3 Agent 3 (Unconditional Lower Bound on #{n <= X : a(n) > 0} — Positive Density Test!).
Problem: P_n(k) = k(n-k)+1, a(n) > 0 <=> exists k in [1, floor(n/2)], P_n(k) prime.
Wave 1 claimed the best provable lower bound on #{n <= X : a(n) > 0} is pi(X) ~ X / log X.
WAIT — TEST THIS BREAKTHROUGH IDEA RIGOROUSLY:
Let A_k(X) = {n in [2k, X] : P_n(k) = kn + (1 - k^2) is prime}.
1. For any FIXED K >= 1, by Dirichlet's theorem |A_k(X)| ~ (k / phi(k)) * X / log X!
2. For any 1 <= k1 < k2 <= K, consider the intersection |A_{k1}(X) cap A_{k2}(X)| = #{n in [2k2, X] : k1*n + 1 - k1^2 and k2*n + 1 - k2^2 are BOTH prime}.
   Compute the resultant / determinant of the two linear forms:
   det([[k1, 1-k1^2], [k2, 1-k2^2]]) = k1 - k2 + k1*k2*(k2 - k1) = (k2 - k1)*(k1*k2 - 1) != 0 (for k1 < k2)!
   By the 2-dimensional Selberg upper-bound sieve (uniform in k1, k2!), bound |A_{k1}(X) cap A_{k2}(X)| <= C * S(k1, k2) * X / (log X)^2 where S(k1, k2) is the exact singular series for the pair!
3. APPLY BONFERRONI: |bigcup_{k=1}^K A_k(X)| >= sum_{k=1}^K |A_k(X)| - sum_{1 <= k1 < k2 <= K} |A_{k1}(X) cap A_{k2}(X)|!
   - Compute the EXACT singular series S(k1, k2) (prime factors dividing k1, k2, and (k2-k1)*(k1*k2-1)!).
   - Check the EXACT average of S(k1, k2) over 1 <= k1 < k2 <= K!
   - Substitute K = alpha * log X (with Bombieri-Vinogradov / uniform Brun-Titchmarsh for the diagonal sum_{k<=K} |A_k(X)|, OR Siegel-Walfisz for K = (log X)^A, OR Chen/BV for K = c log X)!
   - **DOES THIS PROVE #{n <= X : a(n) > 0} >= c_0 * X FOR AN EXPLICIT ABSOLUTE CONSTANT c_0 > 0 UNCONDITIONALLY?!**
   - Check the EXACT threshold: diagonal ~ C_L * alpha * X, off-diagonal <= C_sieve * (alpha^2 / 2) * X! As long as C_L * alpha - C_sieve * alpha^2 / 2 > 0 (i.e. alpha = C_L / C_sieve!), you get **c_0 = C_L^2 / (2 * C_sieve) > 0**!!
   - **WAIT — CHECK IF k <= alpha * log X HAS UNIFORM |A_k(X)| (Siegel-Walfisz!) AND UNIFORM 2D SELBERG SIEVE ERROR TERM O(k^O(1) X^{1-delta})!!**
   - Audit EVERY SINGLE hypothesis rigorously (especially: gcd(k, 1-k^2)=1, q = k <= alpha log X, Siegel zero issue if any, exact constant C_sieve from Halberstam-Richert Theorem 5.7, exact S(k1, k2) average!).
   - If the proof works unconditionally, state the EXACT theorem and constant! If there is ANY gap, pinpoint it line-by-line! Finish with a 3-line summary.