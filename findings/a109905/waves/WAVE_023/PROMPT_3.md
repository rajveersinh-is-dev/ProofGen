Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a **rigorous, gap-free** analytic/sieve number theory report for Project A109905 Wave 23 Agent 3:
**Fixing W22 A4's Pólya–Vinogradov Gap: Unconditional Uniform-in-`N` `P_r` Theorem for `P_N(k) = k(N - k) + 1` on `1 <= k <= floor(N/2)`.**
CRITICAL AUDIT FIX: W22 Agent 4 claimed `P_3` holds uniformly in `N` using Pólya–Vinogradov to bound `sum_{w <= p < z} chi_{N^2+4}(p)/p = O(1)`. That is **FALSE** because `D_N = N^2 + 4` has `sqrt(D_N) ≈ N ≫ z = N^{1/2 - eps}`! CRT can even force `chi_{N^2+4}(p) = +1` for ALL primes `p <= c log N`!
Now solve this honestly and rigorously:
1. **Route A — Zero-Character-Sum `kappa = 2` Sieve (`rho_N(p) <= 2`):**
   For ALL `N >= 2` and ALL odd primes `p`, `rho_N(p) <= 2` (and `rho_N(2) <= 1`).
   Hence `Omega_2(2, L)` holds **100% unconditionally and uniformly in `N`** with an absolute constant `L = O(1)` — ZERO character sums, ZERO Siegel zeros, ZERO `p | N` loss!
   With `L_seq = floor(N/2)`, `M = N^2 / 4 + 1`, and elementary level `D = N^{1 - eps}` (`sum_{d <= D} |r_d| <= sum_{d <= D} 2^{omega(d)} << D log D`):
   - Compute the exact sieve ratio `u = log M / log D = 2 + O(eps)`.
   - Take `z = D^{1/s}` with `s = 5 > beta_2 ≈ 4.2665` (so the `kappa = 2` lower-bound sieve `f_2(5) > 0` is strictly positive!).
   - With NO weights, `z = N^{(1-eps)/5}` gives `Omega(P_N(k)) <= floor(log M / log z) = floor(10/(1-eps)) = 10` (`P_{10}`!).
   - **NOW apply Richert's logarithmic weights** `w_k = 1 - (1/lambda) sum_{z <= p < y, p | P_N(k)} (1 - log p / log y)` with `y = N^{alpha}` (check valid range of `alpha` — e.g. `y = D^{1/2}` or `y = D` using `sum_{d <= D} 2^{omega(d)}`!). Compute the **exact smallest integer `r`** achievable unconditionally and uniformly in `N` with `kappa = 2`! (`P_7`? `P_8`? `P_6`? Check the exact integral `int_{1/s}^{alpha} (1 - t/alpha) (2/t) dt` and upper-bound `S(A_p, z)` for `z <= p < y` where `s' = log(D/p) / log z`!)
2. **Route B — Can `kappa = 1` Be Rescued Uniformly in `N`?**
   Explain rigorously whether ANY unconditional theorem (Burgess, quadratic large sieve, Landau–Page, Siegel) prevents `prod_{p < N^{1/2}} (1 - rho_N(p)/p)` from behaving like `kappa = 2` (`1 / (log N)^2`) for a sparse sequence of adversarial `N`, and what `P_r` that gives.
3. **Verdict:** State the exact **unconditional, uniform-in-`N` `P_r`** theorem proved by Route A (zero gaps!), noting cleanly whether `P_r` can be pushed lower and clearly flagging any cited `f_2(s), F_2(s)` values.
End with a 3-line summary.