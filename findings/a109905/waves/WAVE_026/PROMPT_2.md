Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp analytic sieve report for Project A109905 Wave 26 Agent 2:
**Can Zero-Black-Box Combinatorial Sieves Push Uniform-in-`N` `P_6` Down to `P_5`?**
We just established zero-black-box uniform-in-`N` `P_6` inside `S(N)` (`s = 22, alpha = 0.50, D = N / (log N)^4`, `om = 6.98138 < 7`).
To reach **`P_5`**, we need `om < 6.0` (saving **nearly a full `1.0`** below `6.981`!).
1. **Check the theoretical ceiling of plain Richert weights `w(k) = 1 - (1/lambda) sum_{z <= p < y} (1 - log p / log y)` at `D = N / (log N)^4`, `M = N^2 / 4` (`u = 2 + o(1)`):**
   Even if `f_2 = F_2 = 1` EXACTLY (the impossibly strong limit `E_u = E_f = 0`!), the bare value is:
   `om_ideal(s, alpha) = 2 * (log(s * alpha) - 1 + 1 / (s * alpha)) + 2 / alpha`.
   Optimize `om_ideal(s, alpha)` over `alpha in (0, 1]` and `s * (1 - alpha) >= beta_2 ≈ 4.2665` (for DHR) or `>= 10.5` (for Brun `b=2`):
   - At Brun `s' = 10.5`: `alpha = 0.50, s = 21 ==> om_ideal = 2.893 + 4.000 = 6.893` (IMPOSSIBLE to beat `6.0`!).
   - At Brun `s' = 10.5`: `alpha = 0.70, s = 35 ==> s*alpha = 24.5, 2*(ln 24.5 - 1 + 1/24.5) = 4.479, 2/0.7 = 2.857 ==> om_ideal = 7.336` (WORSE!).
   - **Check DHR `beta_2 ≈ 4.2665`:** `alpha = 0.50, s = 8.533 ==> s*alpha = 4.267, 2*(ln 4.267 - 1 + 1/4.267) = 1.370, 2/0.5 = 4.000 ==> om_ideal = 5.370` (YES, `P_5` is theoretically open if DHR `R` is small enough!).
2. **Prove cleanly:** With **zero-black-box Brun** (`s' >= 10.5`), plain Richert weights CANNOT reach `P_5` (global minimum `om_ideal ≈ 6.86` at `alpha ≈ 0.52`). Reaching `P_5` uniformly in `N` requires EITHER (a) cited DHR `f_2, F_2` with `s' ~ 4.5–5.5`, OR (b) Greaves's / Kuhn's sharper weighted sieve (check if Greaves saves `>= 0.9` at `s' = 10.5`!).
3. **Verify the exact `om_ideal` derivative in `alpha`** (`s = s' / (1 - alpha)`).
End with a 3-line summary.