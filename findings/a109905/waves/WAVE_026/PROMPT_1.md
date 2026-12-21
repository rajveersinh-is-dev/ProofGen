Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a **publication-ready, gap-free** proof assembly for Project A109905 Wave 26 Agent 1:
**Theorem P6-Brun-Richert: Unconditional Uniform-in-`N` `P_6` Inside `S(N)` (Zero Black Box).**
Statement: *There exist absolute constants `N_0` and `c > 0` such that for every integer `N >= N_0`, there are at least `c N / (log N)^2` distinct `k in S(N)` (`1 <= k <= floor(N/2)`, `gcd(P_N(k), N) = 1`) such that every prime factor of `P_N(k)` exceeds `z = D^{1/22}` (where `D = N / (log N)^4`) and `Omega(P_N(k)) <= 6`.*
Assemble EVERY step cleanly, explicitly closing ALL W25 A1 audit points:
1. **Peeling `p < C_1`:** Choose `C_1 >= 50` an absolute constant so that (a) for all `p >= C_1`, `(1 - 2/p)^{-1} <= exp(1.05 * 2/p)` (`c = 1.05`), and (b) explicit Mertens ensures `sum_{z_{j+1} <= p < z_j} 2/p <= 2*delta + 0.01` (`eta = 0.01`) on every block down to `C_1`. Put `P_0 = prod_{p < C_1} p = O(1)` (fixed!). Notice: `P_0 * D * log D = O_{C_1}(N / (log N)^3) = o(X / (log N)^2)` AND for the `p`-slice remainder sum `sum_{z <= p < y} (1 - log p / log y) P_0 (D/p) log D << P_0 (N / (log N)^3) loglog N = o(X / (log N)^2)`!
2. **Exact `rho_N(p^2)` closure:** `4 P_N(k) = (N^2 + 4) - (N - 2k)^2`.
   - If `p ∤ N^2 + 4` (odd `p`): Hensel lifts each of `<= 2` simple roots uniquely mod `p^2`, so `rho_N(p^2) <= 2`.
   - If `p || N^2 + 4`: `p^2 | P_N(k) ==> p | N - 2k ==> p^2 | (N - 2k)^2 ==> p^2 | N^2 + 4`, contradiction! So `rho_N(p^2) = 0`.
   - If `p^2 | N^2 + 4`: at most `X/p + 1` hits; since `sum_{p >= z, p^2 | N^2+4} 1 <= log(N^2+4) / (2 log z) = O(1)`, total contribution is `O(X / z) = o(X / (log N)^2)`.
3. **2-Piece Brun Certificate (`s = 22, alpha = 0.50, lambda = 2.99`):**
   - Piece 1 (`t in [1/22, 0.4072]`): `b_1 = 3, delta_1 = 0.25`, `s_0^+ = 13.042 <= 22*(1 - 0.4072)`, `E_1 <= 0.00079`.
   - Piece 2 (`t in [0.4072, 0.50]`): `b_2 = 2, delta_2 = 0.255`, `s_0^+ = 10.886 <= 11.00`, `E_2 <= 0.03681`.
   - Lower sieve (`s = 22`): `b_f = 6, delta_f = 0.25`, `s_0^+ = 19.042 <= 22`, `E_f <= 1.81e-8`.
   - `I_1 = 2.93820`, `I_2 = 0.03941`, `I_eff = (1+E_1)I_1 + (1+E_2)I_2 = 2.98138`, `lam_min = 2.98138 < 2.99`.
   - Hence `Omega(P_N(k)) < 2.99 + 4.0000 + o(1) < 7 ==> Omega <= 6`!
4. **Non-survivor deletion (`card_non_survivor_dvd_ge_z_le`):** `|E_N| <= (log N / log z)(N/z + 2) = o(N / (log N)^2)`.
5. **Flag ANY remaining subtlety** (e.g., exact Mertens error bound constant for `C_1`, `2*(1+0.01)` in `w(k)` lower bound when swapping `p`-sum, `e >= 3` prime powers).
End with a 3-line summary.