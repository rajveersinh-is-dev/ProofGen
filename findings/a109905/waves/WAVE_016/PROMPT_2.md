Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, completely rigorous Markdown proof for Project A109905 Wave 16 Agent 2:
**The Higher-Moment No-Go Theorem: No Polynomial / Moment Bound Using `E[X], E[X^2], ..., E[X^m]` Can Beat Paley–Zygmund's `1/c_2 = 25.0%`!**
Recall our verified `Theorem PD-1D-BV` achieves global density `>= 1/4 = 25.0%` using `X_n = sum_{k = P_r# * m <= K} 1_{P_n(k) prime}` with `E[X] = lambda -> inf` and `E[X^2] <= c_2 lambda^2` (`c_2 = 4` from BV + 1D Selberg).
1. **Prove the exact Higher-Moment No-Go Theorem (PROVED):** For ANY `c_2 > 1` and ANY finite collection of finite moment upper bounds `E[Y^k] <= c_k` (`k = 3, ..., m`) consistent with `E[Y] = 1, E[Y^2] = c_2` (specifically `c_k >= c_2^{k-1}` for all `k >= 3`), the exact infimum of `P(Y > 0)` over all random variables `Y >= 0` satisfying `E[Y] = 1`, `E[Y^2] <= c_2`, `E[Y^k] <= c_k` (`3 <= k <= m`) equals **`1 / c_2` exactly**!
   **Proof idea to verify and make airtight:** Take a 2-atom (or 3-atom) distribution! Put mass `1/c_2 - eps` at `y_1 = c_2` and mass `eps` at `y_2`? WAIT — check if `c_k >= c_2^{k-1}` works directly with the **2-atom** distribution `P(Y = 0) = 1 - 1/c_2`, `P(Y = c_2) = 1/c_2`!!
   **CHECK THAT:** For `P(Y = c_2) = 1/c_2, P(Y = 0) = 1 - 1/c_2`:
   - `E[Y] = (1/c_2) * c_2 = 1`!
   - `E[Y^2] = (1/c_2) * c_2^2 = c_2`!
   - `E[Y^k] = (1/c_2) * c_2^k = c_2^{k-1}` for ALL `k >= 1`!
   - `P(Y > 0) = 1/c_2`!!
   **WHOA!!** What a **3-line, devastatingly clean proof!!** And for any sieve upper bounds `c_k` coming from `k`-dimensional Selberg sieve (`c_k >= c_2^{k-1}` — verify `c_3 = 32 >= 4^2 = 16`!), the extremal 2-atom law `{0, c_2}` is **100% feasible** for EVERY `m`, so NO combination of upper bounds on `E[Y^2], E[Y^3], ..., E[Y^m]` can EVER prove `P(Y > 0) > 1/c_2`!
2. **State the exact escape routes:** To beat `25.0%` for A109905, a proof MUST use at least one of:
   - (i) **Strict lower bound** on `E[Y^2]`? Wait: check if `E[Y^2] = c_2` with `c_3 < c_2^2` is impossible by Holder/Cauchy–Schwarz (`c_2^2 <= c_3`)!
   - (ii) **Lower** `c_2 < 4` (i.e., level of distribution `theta > 1/2` or Chen switching);
   - (iii) **Bounded support** `Y <= M` (`M < c_2`? No, `E[Y^2] = c_2` requires `M >= c_2`! Check what happens if `Y <= M` is combined with `E[Y^3] <= c_3`? No, `{0, c_2}` still fits whenever `M >= c_2`!);
   - (iv) **Non-moment / structural lower bounds** (e.g., Bonferroni on small `k`, switching sieve `w_{n,k}`, or `Y` conditioned on `n (mod q)`).
   Verify (i)–(iv) rigorously!
End with a 3-line summary.