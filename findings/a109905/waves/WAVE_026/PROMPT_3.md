Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a crisp Programme A/B comparison report for Project A109905 Wave 26 Agent 3:
**Elementary `|Q_out(N) ∩ [N^{1/22}, N/2]|` Lower Bound From `P_6` vs `Theorem J2-Brun` & `Theorem J2`.**
From our zero-black-box `P_6` theorem (`|H_6| >= c N / (log N)^2`, `z = D^{1/22}`, `Q_ram` hits `o(N / (log N)^2)`):
If `a(N) = 0`, then `Q_out^* := Q_out(N) ∩ [z, N/2]` must cover `(1 - o(1)) c N / (log N)^2` distinct elements of `H_6`.
1. **Derive the exact elementary harmonic-sum lower bound:**
   Since each `q in Q_out^*` hits at most `N / q + 2` elements of `H_6`,
   `sum_{q in Q_out^*} (N / q + 2) >= (1 - o(1)) c N / (log N)^2`,
   hence **`sum_{q in Q_out^*} 1 / q >= (1 - o(1)) c / (log N)^2`** (since `2 |Q_out^*| <= 2 pi(N/2) << N / log N`, WAIT — CHECK `2 |Q_out^*| / N`: that's `O(1 / log N)`, which is **LARGER** than `1 / (log N)^2`!! WHOA! Good check: instead split at `q <= N^{1/2}` vs `q > N^{1/2}`, or note each `q <= N/2` hits `<= 2 * (N/(2q) + 1) <= 3 N / q`!! CHECK: `N / q >= 2` for ALL `q <= N/2`!! SO `N / q + 2 <= 2 N / q` FOR ALL `q <= N/2`!!).
   **CHECK THAT:** For `q <= N/2`, `2 <= N / q`, so `N / q + 2 <= 2 N / q`! Therefore:
   **`sum_{q in Q_out^*} 1 / q >= (1 - o(1)) (c / 2) / (log N)^2`** (100% rigorous, zero `+2` blowup!).
2. **Deduce the cardinality bound:** Since `1 / q <= 1 / z`,
   **`|Q_out^*| >= (1 - o(1)) (c / 2) z / (log N)^2 >> N^{1/22} / (log N)^{24/11}`**!
3. **Compare side-by-side in a clean table:**
   - Elementary `P_6` bound (ZERO `J2`, ZERO character sums): `|Q_out ∩ [z, N/2]| >> N^{1/22} / (log N)^{24/11}` AND `sum 1/q >> 1/(log N)^2`.
   - `Theorem J2-Brun` (Waves 8–15, zero black box): `|Q_out| >> N^{1/11} / (log N)^{14/11}` (`max Q_out >> N^{1/11}/(log N)^{3/11}`).
   - `Theorem J2` (Wave 4, cited DHR `f_2(5) > 0`): `|Q_out| >> N^{1/5} / (log N)^{8/5}`.
   - Explain cleanly the **exact** advantage of `P_6`: it forces `Q_out` primes specifically inside **`[N^{1/22}, N/2]`** (not merely `Q_out` at arbitrary scale!).
End with a 3-line summary.