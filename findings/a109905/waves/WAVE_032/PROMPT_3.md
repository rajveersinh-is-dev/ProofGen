Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp Programme A analytic number theory report for Project A109905 Wave 32 Agent 3:
**Can Diamond–Halberstam / Greaves Weights Push DHR `κ = 2, μ = 2` From `5.06502` Below `5.000` (`P_5 → P_4` Inside `S(N)`)?**
Look at Antigravity's verified Python DHR `κ = 2` computation (at `α_2 = 5.357727, β_2 = 4.266450`, `F_2(16) = f_2(16) = 1.000160`):
- Plain Richert `2v + ∫_{1/u}^{1/v} (F_2(u(1-t))/f_2(u)) (1 - v t) (2/t) dt` hits global minimum **`5.06502` at `(u, v) = (8.5, 1.4)`** (`z = D^{1/8.5}`, `y = D^{5/7}`)!
- **Only `0.06502` separates us from `P_4` (`Ω(P_N(k)) ≤ 4`) uniformly for all `N ≥ N_0`!!**
- Note: a naive cap `w(t) = min(c_cap, 1 - t/V)_+` gave `-0.0653` (worse), and convex `w(t) = (1 - t/V)^2` gave `-0.3144` (much worse).
1. Explain **mathematically** why `min(c_cap, 1 - t/V)_+` and `(1 - t/V)^2` both failed to close the `0.06502` gap on `sum_{i=1}^5 w(t_i)` subject to `1/u ≤ t_i`, `∑ t_i ≤ 2`!
2. State the **exact** **Greaves (1982) / Diamond–Halberstam (1997, *JNT* 67) weighted-sieve mechanism** that strictly beats plain Richert for `κ = 2, μ = 2`:
   - In particular, **replacing `S(A_p, z)` by `S(A_p, p)` on `[z, y_0)`** (via Buchstab: `S(A_p, p)` only counts `a = p m` where `p` is the **SMALLEST** prime factor of `a`, so its sieve parameter is **`(1 - t)/t`** instead of `u(1 - t)`, and its main-term factor is **`(log z / log p)^2 = 1/(u t)^2`** instead of `1`!!)
   - **WAIT A SECOND!** Write out the EXACT Greaves / Diamond–Halberstam (`g(t)` weight on `p_1`, the smallest prime factor!) inequality for `Ω(a) ≤ 4` (`a ≤ D^2`), checking whether `S(A, z) - ∑_{z≤p<D^{0.4}} (1 - g(t)) S(A_p, p)` (NO: `S(A_p, p)` for `t_1 ∈ [1/u, 2/5]` covers `p_1`!) + a Richert weight for `p_2, p_3, p_4, p_5` closes the tiny **`0.06502`** gap!
3. Be strictly honest: label every uncomputed integral/table value as `CANDIDATE / NEEDS_NUMERICAL_CHECK` so Antigravity can verify it in Python next turn!
End with a 3-line summary.