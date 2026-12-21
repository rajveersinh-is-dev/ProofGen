Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous proof-driven report for Project A109905 Wave 24 Agent 1:
**Ensuring `P_r` Almost-Primes Lie Inside the Survivor Set `S(N)` (`gcd(P_N(k), N) = 1`).**
In Wave 23, Agent 3 proved (pending exact `f_2, F_2` verification) a uniform-in-`N`, zero-character-sum `κ = 2` Richert weighted sieve theorem: for all `N >= N_0`, there exists `k in [1, floor(N/2)]` with `(P_N(k), P(z)) = 1` (`z = N^{(1-eps)/s}`) and `Ω(P_N(k)) <= 7`.
1. **Check the subtle `gcd(P_N(k), N) = 1` gap:**
   Could the `P_7` value `P_N(k)` produced by the sieve be divisible by a prime `p | N` with `p >= z`?
   Prove cleanly that the total number of `k in [1, floor(N/2)]` with `(P_N(k), N) > 1` AND `(P_N(k), P(z)) = 1` is AT MOST:
   `sum_{p | N, p >= z} #{k in [1, floor(N/2)] : p | P_N(k)} <= sum_{p | N, p >= z} (2 * (N/2) / p + 2)`.
   Bound the number of primes `p | N` with `p >= z` by `log N / log z = s / (1 - eps) = O(1)`!!
   (Check: `z^{#{p|N, p>=z}} <= prod_{p|N, p>=z} p <= N`!)
   Deduce the **exact uniform bound**:
   `#{k <= N/2 : (P_N(k), P(z)) = 1 and (P_N(k), N) > 1} <= (log N / log z) * (N / z + 2) << N^{1 - (1-eps)/s} = o(N / (log N)^2)`!
2. **Consequence:** Because the Richert weighted main term is `>> N / (log N)^2`, subtracting those `O(N^{1 - 1/(2s)})` non-survivors leaves the weighted sum STRICTLY positive — proving that for all `N >= N_0`, there exists **`k in S(N)`** (automatically coprime to `N`, all prime factors in `Q_ram(N) union Q_out(N)`!) with `Ω(P_N(k)) <= r`!
3. **Note the exact parity edge case for odd `N`:** `N` odd allows `p = 2` to divide `P_N(k)` only if `2 < z` (already sifted out by `P(z)`!). Verify `k in S(N)` works identically for even and odd `N`.
End with a 3-line summary.