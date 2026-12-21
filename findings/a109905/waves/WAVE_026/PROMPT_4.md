Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp combinatorial/graph-theoretic Programme B report for Project A109905 Wave 26 Agent 4:
**Bipartite Incidence Graph Between `P_6` Survivors `S_6(N)` and Covering Primes `Q_out^*(N)`.**
For any sufficiently large `N` with `a(N) = 0`, define the bipartite graph `G_N = (L, R, E)` where:
- `L = H_6 = {k in S(N) : Omega(P_N(k)) <= 6, (P_N(k), P(z)) = 1}` (size `>= c N / (log N)^2`, `z = D^{1/22}`).
- `R = Q_out(N) ∩ [z, N/2]` (wait: drop the `o(1)` fraction of `L` hit by `Q_ram(N)` so every `k in L'` has `deg(k) >= 1`!).
- Edge `(k, q) in E <==> q | P_N(k)`.
1. **Exact degree bounds:**
   - Left degree: `1 <= deg(k) <= 6` for every `k in L'` (since `Omega(P_N(k)) <= 6` and `a(N) = 0` forces a prime divisor `<= N/2`!).
   - Right degree: `deg(q) <= 2 N / q` for every `q in R` (since `q <= N/2 ==> N/q + 2 <= 2 N / q`!).
   - Double counting: `|L'| <= |E| <= 6 |L'|`, and `|E| = sum_{q in R} deg(q) <= 2 N sum_{q in R} 1/q`.
2. **Test whether bipartite expansion / Hall's theorem / edge density gives ANY contradiction with `a(N) = 0`:**
   - Total edges: `|E| ~ (c' N / (log N)^2)` (`1` to `6` times `|L'|`).
   - Available capacity if `R` contains ALL primes in `[z, N/2]` with `chi_D(q) = +1`: `sum_{q in R} deg(q) ~ N * log(11)` (`(1/2) * 2 * log(22) = log 22`? Check `2 * (1/2) * log 22 = log 22 ≈ 3.09`!).
   - Even restricting to `q in [N^{1/22}, N^{1/2}]`, the capacity is `Theta(N)`, vastly exceeding `6 |L'| = Theta(N / (log N)^2)`.
3. **Give a brutally honest verdict:** Prove cleanly why NO purely degree-based / Hall-type argument on `G_N` can refute `a(N) = 0`, AND identify the **exact missing graph property** (e.g., pairwise intersection `|N(q_1) ∩ N(q_2)|` is `O(N/(q_1 q_2))`, yet that only helps if `|R|` is forced tiny — which `Horn I-bis` does for `Q_in ∪ Q_ram`, NOT for `Q_out`!).
End with a 3-line summary.