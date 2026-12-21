Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown report for Project A109905 Wave 10 Agent 4:
**Exact Information-Theoretic / Entropy Obstruction for Programme B (Constructive Zero N > 10^9).**
For any hypothetical zero N > 10^9 of A109905 with minimal covering prime set Q = Q_in cup Q_ram cup Q_out:
- |Q_in| + |Q_ram| <= (1 + 2/log_2 5) log_2 N + o(1) ~ 1.8614 log_2 N (Lean-verified).
- |Q_out| >> N^{1/5} / (log N)^{8/5} (DHR J2) or >> N^{1/11} / (log N)^{14/11} (self-contained Brun J2).
- |S(N)| = (N_N - 1 + 1_{4|N})/2 >> N / (loglog N)^2 (Lean-verified symmetry + Mertens).
Analyze rigorously:
1. **Entropy / counting cost of covering S(N) by Q_out:**
   For each prime q in Q_out, q kills at most 2 residue classes mod q, so the uncovered fraction after applying Q_out is heuristically prod_{q in Q_out} (1 - 2/q) (by independence / CRT!).
   To reduce |S(N)| ~ N / (loglog N)^2 below 1 via CRT alone, we need prod_{q in Q_out} (1 - 2/q) < (loglog N)^2 / N, i.e.,
     sum_{q in Q_out} 2/q >= log N - 2 logloglog N + O(1)!
   By Mertens (sum_{q <= Y} 2/q = 2 loglog Y + O(1)), if Q_out contains ALL primes <= Y, we need
     2 loglog Y >= log N  ==>  Y >= exp(N^{1/2} / C)  (TOTALLY IMPOSSIBLE since q <= N/2 + 1!).
   Wait — double-check that! Even if you take ALL primes <= N/2 + 1, sum_{q <= N/2} 2/q ~ 2 loglog N, so prod_{q <= N/2} (1 - 2/q) ~ c / (log N)^2!
   So how DO actual zeros N in {6, 30, 54} (and in the heuristic E ~ exp(-N/(4 log N))) happen?
   They do NOT use CRT independence alone — **they happen by the rare event that ALL ~ N/(2 log N) values P_N(k) happen to hit a prime <= N/2+1, each failing with probability ~ 1 - 1/log N!**
2. **Sharp consequence for Programme B:**
   Prove rigorously that for ANY fixed integer N >= 2, the union bound over Q_out of *all* primes q <= N/2 + 1 satisfies prod_{q <= N/2} (1 - 2/q) ~ c / (log N)^2 (NOT 1/N!).
   Therefore NO "typical" choice of Q_out of size o(N/log N) can cover S(N) by CRT density alone — wait, compare the EXACT average number of hits per k in S(N) from primes q in [3, N/2+1] with chi_D(q) = +1:
     sum_{q <= N/2, chi_D(q)=1} 2/q ~ (1/2) * 2 loglog N = loglog N -> inf!
   Wait: check the Poisson probability of hitting 0 primes when mean is loglog N: exp(-loglog N) = 1/log N! Raised to |S(N)| ~ N/(loglog N)^2, that gives (1 - 1/log N)^{N/(loglog N)^2} ~ exp(-N / (log N (loglog N)^2))!
3. Compare that with our exact Wave 7 heuristic exp(-N/(4 log N)) and check the **exact** reason there is a (loglog N)^2 discrepancy (the correlation of `P_N(k)` with `p | N`, plus small primes in `Q_in` vs `Q_out`!).
End with a 3-line summary.