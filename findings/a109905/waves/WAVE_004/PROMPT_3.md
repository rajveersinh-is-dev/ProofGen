Do NOT call any tools. Write a rigorous, self-contained proof report (600-900 words) for Project A109905 Wave 4 Agent 3.
Assemble the COMPLETE, publication-grade proof of:
  THEOREM PD (Positive Lower Density for OEIS A109905):
  There exists an absolute constant c_0 > 0 such that for all sufficiently large X,
    #{n <= X : a(n) > 0} >= c_0 * X.
CHECK AND FIX EVERY SINGLE DETAIL (including Wave 3 Agent 5 audit catches!):
1. Define A_k(X) = {n in [2k, X] : P_n(k) = k*n + (1 - k^2) is prime} for 1 <= k <= K = floor(alpha * log X).
   Prove exact equality |A_k(X)| = pi(k*X + 1 - k^2; k, 1) - pi(k^2; k, 1) (check the k^2 cutoff when k^2+1 is prime AND check n = 2k gives P_{2k}(k) = k^2 + 1!).
   Check k = 1 explicitly (P_n(1) = n, n in [2, X], gives pi(X)!).
2. Diagonal bound via Siegel-Walfisz: verify gcd(1, k) = 1, q = k <= alpha log X <= log(k*X)^1, uniform error O(k*X * exp(-c*sqrt(log X))), lower term pi(k^2; k, 1) <= k^2.
   Sum over 1 <= k <= K to get sum_{k<=K} |A_k(X)| >= (C_L * alpha - o(1)) * X with C_L = zeta(2)*zeta(3)/zeta(6) ~ 1.9436!
3. Off-diagonal bound via 2D Selberg upper-bound sieve (Halberstam-Richert Thm 5.7 / Friedlander-Iwaniec Thm 6.9):
   Sift {L_1(n) * L_2(n) : 2*k2 <= n <= X} with z = X^{1/4 - eps} (or X^{1/2 - eps}), D = z^2.
   Verify |r_d| <= nu(d) <= 2^{omega(d)} is COMPLETELY independent of k1, k2!
   Verify the small-value correction #{n : L_1(n) <= z or L_2(n) <= z} <= 2z = O(X^{1/2 - eps}).
   Verify total remainder summed over all K^2 pairs is o(X)!
   State the exact main term <= (8 + eps) * S(k1, k2) * X / (log X)^2.
4. Combine with average singular-series bound sum_{1<=k1<k2<=K} S(k1, k2) <= C_S * K^2 (state explicitly as a sub-lemma proved by Agent 1!), optimize alpha, and compute numerical estimate of c_0 (and check whether restricting k to odd k or gcd(k,6)=1 improves c_0!).
5. Clearly list every external cited theorem (Siegel-Walfisz, Halberstam-Richert Thm 5.7) and confirm NO open conjecture is assumed. End with a 3-line summary.