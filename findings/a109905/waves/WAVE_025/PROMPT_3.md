Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a crisp, quantitative Programme A/B structural report for Project A109905 Wave 25 Agent 3:
**Quantitative Density of `P_7` Survivors in `S(N)` and Exact Covering Obstruction Against `a(N) = 0`.**
For every sufficiently large `N ≥ N₀`, our zero-black-box Brun-Richert sieve produces NOT just one survivor `k ∈ S(N)` with `Ω(P_N(k)) ≤ 7` and all prime factors `≥ z = N^{1/23}`, it produces **`≥ c N / (log N)^2`** distinct such survivors!
1. **Verify the exact lower bound `c N / (log N)^2` on `#{k ∈ S(N) : P_N(k) = P_7, (P_N(k), P(z)) = 1}`:**
   Since the Richert weight satisfies `w(k) <= 1` pointwise on all `k` with `(P_N(k), P(z)) = 1` (`w(k) <= 0` when `Ω(P_N(k)) >= 8`!), we have:
   `#{k ∈ S(N) : Ω(P_N(k)) <= 7, (P_N(k), P(z)) = 1} >= sum_{k ∈ S(N), (P_N(k), P(z))=1} w(k) >= c_0 X V(z) - o(X / (log N)^2) >> N / (log N)^2`!
   (Check the `V(z)` lower bound: `V(z) = prod_{p < z} (1 - ρ_N(p)/p) >= prod_{p < z, p odd} (1 - 2/p) >> 1 / (log z)^2 = s^2 / (log N)^2` — completely elementary, zero character sums!)
2. **Suppose `a(N) = 0`. What must `Q_out(N) ∪ Q_ram(N)` accomplish on this `P_7` subset?**
   Every one of these `≫ N / (log N)^2` survivors `k` is composite, so by `smallest_prime_factor_le_half` (Lean!), it has a prime divisor `q` in `[z, N/2] = [N^{1/23}, N/2]`.
   Count the **maximum number of hits** from all primes in `[N^{1/23}, N/2]`:
   `sum_{N^{1/23} <= q <= N/2} (N/q + 2) ~ N * log(23) + O(N / log N)`.
   Compare with `c N / (log N)^2`: the union bound allows covering with density `1 / (log N)^2` using only a `1 / (log(23) (log N)^2)` fraction of the primes in `[N^{1/23}, N/2]`.
   Even more sharply, **every** prime in `Q_ram(N)` contributes at most `1` residue class mod `q` (`N/2q + 1`), and `|Q_ram(N)| <= 2 log_5 N`, so `Q_ram(N)` hits at most `O(N log N / N^{1/23}) = o(N / (log N)^2)` of these `P_7` survivors!
   Therefore **almost all (`1 - o(1)`) of the `≫ N / (log N)^2` `P_7` survivors must be killed by `Q_out(N) ∩ [N^{1/23}, N/2]`!**
3. **Consequence:** State cleanly as a theorem why `Q_out(N) ∩ [N^{1/23}, N/2]` must carry `100% - o(1)` of the `P_7` survivors if `a(N) = 0` (and note honestly that this does not contradict `a(N) = 0` by itself).
End with a 3-line summary.