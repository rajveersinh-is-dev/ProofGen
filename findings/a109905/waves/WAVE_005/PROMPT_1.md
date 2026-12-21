Do NOT call any tools. Write a sharp, rigorous Markdown proof report (550-800 words) for Project A109905 Wave 5 Agent 1 (Paley-Zygmund Upgrade of Theorem PD!).
Recall Wave 4 proved unconditionally using Bonferroni over 1 <= k <= K = alpha * log X:
- sum_{k<=K} |A_k(X)| ~ C_L * K * X / log X, with C_L = zeta(2)*zeta(3)/zeta(6) ~ 1.9436.
- sum_{1<=k1<k2<=K} S(k1, k2) <= C_S * K^2 (exact asymptotic ~ 2.675 * K^2, since E[S] ~ 5.35).
- 2D Selberg upper bound at z = X^{1/2-eps}, D = X^{1-2eps}: |A_{k1} cap A_{k2}| <= (8+eps) S(k1, k2) X / (log X)^2 + o(X/K^2).
NOW UPGRADE BONFERRONI TO PALEY-ZYGMUND (CAUCHY-SCHWARZ) WITH K = floor((log X)^2):
1. Prove (sum 1_{n in A_k})^2 <= |union A_k| * (sum |A_k| + 2 * sum_{k1<k2} |A_{k1} cap A_{k2}|) (Cauchy-Schwarz!).
2. Check Siegel-Walfisz validity for ALL k <= (log X)^2 (q = k <= (log(kX))^2, error O(K^2 * X * exp(-c*sqrt(log X))) = o(X * log X)!).
3. Check the 2D Selberg remainder summed over K^2 = (log X)^4 pairs: O(X^{1-2eps} * (log X)^9) = o(X * (log X)^2)!
4. Check the small-value correction 2*z*K^2 = O(X^{1/2-eps}*(log X)^4) = o(X * (log X)^2)!
5. Show the diagonal term C_L * X * log X is O(1/log X) relative to the off-diagonal term 16 * C_S' * X * (log X)^2 (where C_S' = C_S_total/2 ~ 2.675)!
6. Derive the EXACT doubled unconditional lower density:
   liminf_{X->inf} #{n <= X : a(n) > 0} / X >= C_L^2 / (16 * C_S') = 1 / (8 * Var(S))? WAIT — CAREFUL WITH THE FACTOR OF 2!!
   CHECK EVERY FACTOR OF 2:
   - sum_{k1<k2<=K} S(k1,k2) ~ (1/2) * E[S] * K^2  (with E[S] ~ 5.347).
   - 2 * sum_{k1<k2} |A_{k1} cap A_{k2}| <= 2 * 8 * (1/2 * E[S]) * K^2 * X / (log X)^2 = 8 * E[S] * K^2 * X / (log X)^2!
   - Numerator: (C_L * K * X / log X)^2 = C_L^2 * K^2 * X^2 / (log X)^2!
   - Ratio: C_L^2 / (8 * E[S]) * X = 1 / (8 * Var(S)) * X ~ 1 / (8 * 1.4133) * X = 8.84%!!
   - Check n = 6m: c_6^{PZ} = 2 * 5.72% = 11.44%!!
   - Check primorial limit n = P_r# * m: c_{P_r#}^{PZ} -> 1/8 = 12.5%!!
   VERIFY EVERY SINGLE FACTOR OF 2 WITH ZERO ERRORS, and check whether 2*z/K or anything fails at K = (log X)^2! End with a 3-line summary.