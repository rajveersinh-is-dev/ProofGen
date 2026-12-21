Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (550-700 words).
Write a complete, gap-free Markdown proof for Project A109905 Wave 7 Agent 1:
**Theorem PD-1D-BV: Unconditional Global Lower Density 1/4 = 25.0%!**
We proved in Waves 4-6 (all Lean-verified backbones: paley_zygmund_card_biUnion_ge, linear_form_elim, gcd_linear_form_elim, totient_primorial_mul_split):
- Fix r >= 1, Q_r = P_r#. For large X, set K = floor((log X)^2), M = floor(K / Q_r). For 1 <= m <= M, k = Q_r m, and A_m(X) = {n in [2K, X] : P_n(Q_r m) prime}.
- Exact 1st moment (Siegel-Walfisz): sum_{m<=M} |A_m| = (1+o(1)) C_r M X / log X, where C_r = (prod_{p<=p_r} p/(p-1)) * prod_{p>p_r} (1 + 1/(p(p-1))).
- Exact elimination: k_1 P_n(k_2) = k_2 p + (k_1 - k_2)(1 + k_1 k_2) where p = P_n(k_1) == 1 (mod k_1), and gcd(a, b) = 1 for a = k_2/g, b = (k_1-k_2)(1+k_1 k_2)/g (g = gcd(k_1,k_2)).
- Exact 1D Selberg + Bombieri-Vinogradov constant verified numerically: for twin primes, G(z) = sum_{d<=z, d odd} mu^2(d)/prod_{q|d}(q-2) has slope (G(160k)-G(40k))/log 4 = 0.757718 -> 1/(2 C_2) = 0.757389! So at D = X^{1/2}/(log X)^B, z = D^{1/2} = X^{1/4}/(log X)^{B/2}, pi_2(X) <= (X/log X)/G(z) ~ 8 C_2 X/(log X)^2 = 4 * (2 C_2) X/(log X)^2 (Halberstam-Richert Thm 3.11)!
NOW WRITE OUT THE COMPLETE, RIGOROUS, GAP-FREE PROOF:
1. Apply 1D Selberg Lambda^2 sieve to the primes p = P_n(k_1) <= k_1 X, p == 1 (mod k_1), sifting a*p + b by odd/coprime-to-k_1 primes q <= z = X^{1/4}/(log X)^{B/2}.
2. Check EVERY prime q:
   - q | k_1, q | k_2 (incl. ALL q <= p_r): 1st moment gives q/(q-1), omitting q from G(z) gives another q/(q-1) => product = (q/(q-1))^2 = S_q(k_1,k_2)!
   - q nmid k_1: matches S_q(k_1,k_2) identically!
   - q | k_1, q nmid k_2 (necessarily q > p_r!): omitting q gives an extra factor q/(q-1) beyond S_q(k_1,k_2); verify that the average over m_1, m_2 mod q of this extra factor is 1 + 1/(q(q-1)), whose tail product over q > p_r -> 1 as r -> inf!
3. Check the Bombieri-Vinogradov remainder summed over ALL M^2 <= (log X)^4 pairs using Cauchy-Schwarz:
   sum_{d<=D} 3^{omega(d)} |E(k_1 X; k_1 d, a_d)| <= (sum 9^{omega(d)} k_1 X / phi(k_1 d))^{1/2} * (sum_{q <= k_1 D} max_{(a,q)=1} |E(k_1 X; q, a)|)^{1/2}.
   Pick exact A and B so that M^2 * remainder = o(X) (check exact exponent of log X!).
4. Check the small-value term #{p : (a p + b)/c <= z} = O(z) summed over M^2 pairs: o(X)!
5. Check the exact diagonal/off-diagonal Paley-Zygmund limit:
   liminf #{n <= X : a(n) > 0} / X >= (1/4) * prod_{p > p_r} E[S_p]^2 / E[g_p'] -> 1/4 = 25.0% as r -> inf!
   (State explicitly that E[S_p]^2 < E[g_p] for all p >= 3, and check whether the extra factor for q | k_1, q nmid k_2 preserves monotonicity or just convergence -> 1!)
6. Check every single line for hidden traps (especially: does (k_1, d) = 1 guarantee a_d is uniquely determined mod k_1 d and coprime to k_1 d? What if q | b? What about the shift 2K in n in [2K, X]?).
End with a 3-line summary.