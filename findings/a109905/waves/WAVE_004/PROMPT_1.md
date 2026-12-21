Do NOT call any tools. Write a rigorous, self-contained proof report (600-900 words) for Project A109905 Wave 4 Agent 1.
THEOREM TO PROVE COMPLETELY (zero gaps, NO handwaving, NO unjustified Holder step!):
For 1 <= k1 < k2, let Delta(k1, k2) = (k2 - k1) * (1 + k1 * k2), and let
S(k1, k2) = prod_p (1 - nu(p)/p) / (1 - 1/p)^2,
where nu(p) = #{n mod p : p | k1*n + 1 - k1^2 or p | k2*n + 1 - k2^2}.
Prove unconditionally that there exists an explicit absolute constant C_S > 0 such that for all K >= 2:
  sum_{1 <= k1 < k2 <= K} S(k1, k2) <= C_S * K^2.
CRITICAL REQUIREMENTS:
1. First prove pointwise: S(k1, k2) <= prod_{p | k1*k2*(k2-k1)*(1+k1*k2)} (p/(p-1)) * prod_{p | gcd(k1,k2)} (p/(p-1)).
   Verify at p=2 and odd p! (Wait: if p | gcd(k1,k2), nu=0, factor=(p/(p-1))^2; if p | exactly one of k1,k2, nu=1, factor=p/(p-1); if p nmid k1*k2 and p | Delta, nu=1, factor=p/(p-1); else nu=2, factor=1-1/(p-1)^2 < 1!)
2. Notice every p/(p-1) = 1 + 1/(p-1). So expanding the product over squarefree d1 | k1, d2 | k2, d3 | (k2-k1), d4 | (1+k1*k2) (OR expanding a SINGLE squarefree d | k1*k2*(k2-k1)*(1+k1*k2) with 1/(p-1), plus a factor for p | gcd(k1,k2)):
   S(k1, k2) <= (sum_{d1 | k1} mu^2(d1)/phi(d1)) * (sum_{d2 | k2} mu^2(d2)/phi(d2)) * (sum_{d3 | k2-k1} mu^2(d3)/phi(d3)) * (sum_{d4 | 1+k1*k2} mu^2(d4)/phi(d4)).
3. Expand the 4-fold sum and bound the EXACT count of pairs 1 <= k1 < k2 <= K satisfying d1 | k1, d2 | k2, d3 | (k2-k1), d4 | (1+k1*k2)!
   Check whether the pair-count split d4 <= K vs d4 > K works (OR whether using 4-factor expansion with lcm(d1, d2, d3, d4) or restricting k1, k2 to PRIMES p1, p2 in [K/2, K] — WAIT: if k1=p1, k2=p2 are primes > sqrt(K), then d1/phi(d1) = 1+O(1/sqrt(K)) AND d2/phi(d2) = 1+O(1/sqrt(K)), leaving only d3 | (p2-p1) and d4 | (1+p1*p2)!!).
   Compare BOTH: (a) general 1<=k1<k2<=K, and (b) k1, k2 restricted to primes p1 < p2 in [K/2, K] (if needed to make the proof 100% bulletproof — remember Chebyshev gives sum_{K/2 < p <= K} p/phi(p) ~ K/(2 log K) which is only K/log K, NOT K, so check general k first, OR k with P^-(k) > z_0!).
4. Prove the EXACT bound with NO missing case (careful with d4 > K in #{k1, k2 <= K : d4 | 1+k1*k2}!). End with a 3-line summary.