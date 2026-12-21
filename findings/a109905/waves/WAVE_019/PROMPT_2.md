Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, quantitative Programme B report for Project A109905 Wave 19 Agent 2:
**Exact Survivor & Covering-Budget Analysis at `N = P_10# = 6,469,693,230` (Using Primorial Horn I-bis!).**
Notice `P_9# = 223,092,870 < 10^9 < 6,469,693,230 = P_10#`.
For `N = P_10# = prod_{p <= 29} p`:
1. **Exact `|S(N)|`:** Compute `N_N = prod_{3 <= p <= 29} (p - 2)` and `|S(N)| = (N_N - 1)/2` (`4 ∤ P_10#`), verifying the exact fraction `|S(N)| / N`. (Note `Q_in = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29}`, `|Q_in| = 10`!)
2. **Exact `Q_ram` upper bound:** Since `∏_{q in Q_ram} q <= N^2 + 4` and `gcd(P_10#, N^2+4) = 2`, every prime `q in Q_ram` is `q >= 31` AND `q == 1 (mod 4)`! Compute how many primes `q >= 31, q == 1 (mod 4)` fit in `prod q <= P_10#^2 + 4 ~ 4.19 * 10^{19}`! (Check `37*41*53*61*73*89*97*101*109*113`.)
3. **Exact `Q_out` burden:** Compute the CRT survival probability of `Q_ram` (`prod_{q in Q_ram} (1 - 1/q)`) and the exact remaining survivor count `|S(N)| * prod_{q in Q_ram} (1 - 1/q)` that `Q_out` (primes `q >= 31`, `q nmid N^2+4`, `chi_D(q) = +1`) MUST cover!
4. **Compare with `sum_{31 <= q <= N/2, chi_D(q) = +1} 1/q`:** By Mertens, `sum_{31 <= q <= N/2} 1/q = ln(ln(N/2)) - ln(ln 31) + O(1)` (~ `3.09 - 1.23 = 1.86`). Half of those are split, giving expected `sum 1/q ~ 0.93` — so `prod (1 - 2/q) ~ exp(-1.86) ~ 0.156`! Multiply by `|S(N)|` (`~ 2 * 10^8`!): **expected uncovered survivors even after ALL primes `q <= N/2`!** Verify carefully and label heuristic vs exact!
End with a 3-line summary.