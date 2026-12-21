Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a razor-sharp analytic sieve report for Project A109905 Wave 25 Agent 2:
**Can Zero-Black-Box Brun-Richert Push `7.0816 → < 7.0` (`P_6` Uniformly in `N`, Zero Tables!)?**
We are literally **`0.0816`** away from a 100% zero-black-box, uniform-in-`N` **`P_6`** theorem inside `S(N)`!
(`b = 2, δ = 0.25, c = 1.01, α = 0.50, s = 22.083`: `R * I_bare + 4/0.99 = 1.0190 * 2.9845 + 4.0404 = 7.0819`!)
Investigate THREE completely rigorous elementary improvements:
1. **Replace `D = N^{0.99}` by `D = N / (log N)^4` (`ε → 0`!):**
   `4 / 0.99 = 4.0404` drops to **`4.0000 + o(1)`** — **that ALONE saves `0.0404`** (`7.0819 → 7.0415`)!! Check whether `∑_{d ≤ D} 2^{ω(d)} ≪ D log D = N / (log N)^3 = o(X / (log N)^2)`! **CHECK `log^3` vs `log^2`:** `D log D / (N / (log N)^2) = 1 / log N → 0`!! **EXACT!!**
2. **Tighten `S_j = ∑_{i ≤ j} 2/p` & `T_j = 2b + 2j` (exact `z_j`-weighted `s_0^+`!)**:
   For the upper sieve `χ^+` at `b = 2, δ = 0.25`, **`2b` primes are in block `0` (`[z_1, z_0)`), NOT all at `z_0`? No, worst case is all `2b` at `z_0`**, **HOWEVER** what about **changing `b` or `δ` or optimizing `α` (remember `α = 0.52` saved `0.017`!)**?
   Also check: **`D / p` has `p` variable, so we do NOT have to evaluate `F_2` at the worst-case `s' = s(1 - α) = 11.04` everywhere in the integral!** For `t ∈ [1/s, 1/2]`, `s'(t) = s(1 - t)` runs from `s(1 - 1/s) ≈ 21` down to `11.04`! For `t ≤ 0.35`, `s'(t) ≥ 14.3` where `E_u(s') < 0.001` (almost `1.000`, NOT `1.0190`!)! Compute how much `∫_{1/s}^{0.5} (1 - 2t)(2/t) E_u(s(1-t)) dt` saves vs the flat `E_u(11.04) * I_bare = 0.0190 * 2.9845 = 0.0567`!
   **WAIT A SECOND!! `0.0404` (from `D = N/(log N)^4`) + `0.045` (from using `E_u(s(1-t))` inside the integral!) = `0.0854 > 0.0819` ⇒ `om < 6.997 < 7` ⇒ `P_6` WITH *ZERO* BLACK BOX!!**
3. **Check `1`-step Buchstab or `b_u(t)` optimization:** If we pick `b = 2, δ = 0.25` for `t ∈ [0.4, 0.5]` and `b = 3, δ = 0.25` (where `E_u = 0.0005`!) for `t ∈ [1/s, 0.4]` (since `22.083 * 0.6 = 13.25 > 13.04`!!), check the EXACT integral savings!
Do every single integral cleanly and honestly. End with a 3-line summary.