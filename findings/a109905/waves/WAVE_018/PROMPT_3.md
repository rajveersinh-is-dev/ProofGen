Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, proof-driven analytic number theory report for Project A109905 Wave 18 Agent 3:
**Parameter-Range Optimization of `Theorem PD-1D-BV`: Can Growing `K = X^delta` or `K = exp(c sqrt(log X))` Change `25.0%`?**
Recall `Theorem PD-1D-BV` takes `k = P_r# * m <= K` with `K = floor((log X)^2)`, uses `k_1 P_n(k_2) = k_2 p + (k_1 - k_2)(1 + k_1 k_2)` with `p = P_n(k_1) <= k_1 X`, runs 1D Selberg + Bombieri–Vinogradov (`theta = 1/2`, `d <= D`), and gets `liminf_{X->inf} #{n <= X : a(n) > 0} / X >= 1/4 = 25.0%`.
Now test **systematically** whether ANY choice of `K = K(X)` (e.g., `K = (log X)^A`, `K = exp(c sqrt(log X))`, `K = X^delta` for `delta in (0, 1/2)`) changes the lower density `1/4`!
1. **Effective BV level as a function of `K = X^delta`:**
   `p = P_n(k_1) = k_1(n - k_1) + 1` has size `~ k_1 X = X^{1 + delta}` (for `k_1 ~ K`).
   Wait — **STOP AND CHECK THE MODULUS `k_1 d`!!**
   In BV for `#{p <= k_1 X : p == 1 (mod k_1), a p + b == 0 (mod d)}`:
   The combined modulus is `q = k_1 d`! Standard BV holds for `q <= (k_1 X)^{1/2} / (log X)^B`!
   Therefore:
   `d <= (k_1 X)^{1/2} / (k_1 (log X)^B) = X^{1/2} / (k_1^{1/2} (log X)^B) = X^{(1 - delta)/2} / (log X)^B`!!
   **CHECK THAT:** At `z = D^{1/2}`, `log z = ((1 - delta)/4) log X`, so `2 / (log z / log X) = 4 / (1 - delta)`? WAIT: `log p = (1 + delta) log X`, so **`p` contributes `(1 + delta) log X` in `pi(k_1 X; k_1, 1) ~ k_1 X / (phi(k_1) (1 + delta) log X)`**!
   Compute the **exact** ratio `E[X^2] / E[X]^2`:
   - `E[X]` has `1 / ((1 + delta) log X)` (WAIT: for fixed `n <= X`, `P_n(k) ~ k X` has `log P_n(k) = (1 + delta) log X`!)
   - `E[X^2]` has `2 / (log z * log(k_1 X))`!
   - Thus **`c_2(delta) = (2 / (log z / log X)) * (1 + delta) = (4 / (1 - delta)) * (1 + delta)`**? Wait — check the exact factor of `2`: at `delta = 0`, `c_2(0) = 4` (`25.0%`); for `delta > 0`, `(1 + delta) / (1 - delta) > 1`, so `c_2(delta) = 4 (1 + delta) / (1 - delta) > 4`!!
2. **Double-check sub-polynomial `K = exp(c sqrt(log X))`** (so `delta -> 0`) and **non-uniform `k_1` near `X^{delta_1}`, `k_2` near `X^{delta_2}`** (`delta_1 + delta_2 > 0`).
3. **State cleanly the exact optimization theorem:** `delta = 0` (`K` sub-polynomial, e.g., `(log X)^2`) is the unique global optimum of `c_2(delta) = 4(1+delta)/(1-delta)` (WAIT: check the `(k_1, k_2)` cross-term in `p = P_n(k_1)` for `k_1 << k_2` — does choosing `k_1` SMALL and `k_2` LARGE help, or does `a = k_2/g` inside `d` still give `c_2 >= 4`?!).
End with a 3-line summary.