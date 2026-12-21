Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, exact analytic number theory report for Project A109905 Wave 16 Agent 3:
**Can Weighted/Switching Sieves or Truncation Beat `1/c_2 = 25.0%` Unconditionally Under Standard BV (`theta = 1/2`)?**
Wave 16 Agent 2 just noticed the **exact 2-atom extremal law** `P(Y = 0) = 1 - 1/c_2, P(Y = c_2) = 1/c_2` kills ALL higher-moment upper bounds `E[Y^k] <= c_k` whenever `c_k >= c_2^{k-1}`!
Now investigate **the remaining unconditional escape routes under standard BV (`theta = 1/2`)**:
1. **Exact 1D+Switching upper bound on `c_2` (Chen 1978 / Bombieri–Davenport 1966):**
   In the twin-prime / `ap + b` literature, `#{p <= x : (ap+b)/c prime} <= (C + o(1)) S(a,b,c) x / (log x)^2`:
   - Standard Selberg upper bound at `theta = 1/2` gives `C = 4` (`c_2 = 4 -> 25.0%`).
   - **Bombieri–Davenport (1966)** / **Pan (1978)** / **Chen (1978)**: can **Chen's switching / double-sieve** reduce the *upper* bound constant `C` below `4` using ONLY standard BV (`theta = 1/2`) — recall Chen (1978) proved `C <= 7.8342` for `2 C_2` (i.e. `C <= 3.9171`, giving `1/3.9171 = 25.53%`!)?
   Check **explicitly** whether Chen's `7.8342 C_2` applies to `#{p <= k_1 X : p == 1 (mod k_1), (a p + b)/c prime}` uniformly for `k_1, k_2 <= (log X)^2`! Identify the EXACT single lemma in Chen (1978) / Halberstam–Richert that must hold uniformly in `a, b, c, k_1`.
2. **Upper bound on `c_2` via `Y = X / lambda` with `P_n(k)` replaced by `P_n(k) * 1_{P_n(k) > X^{1-eps}}` (no effect) vs replacing primes by `P_2` (almost-primes):**
   Wait — `P_2` does NOT prove `a(n) > 0`! Only **exact primes** work for A109905.
   What about **weight modification** inside `X_n = sum_{k in S} w_k 1_{P_n(k) prime}`? Wave 11 A3 proved uniform weights beat all `w_k >= 0` for `k = P_r# * m`. What about **signed weights** `w_k in R` or **`n`-dependent weights `w(n)`** (e.g., **Maynard–Tao** weights `lambda_d` supported on `d | prod P_n(k)` — wait, Maynard–Tao gives `>= 1` prime in a tuple for a *positive proportion of `n`*, **NOT** necessarily `> 25%` — in fact Maynard–Tao's proportion is tiny, `exp(-O(k))`)!
3. **Label every route cleanly** (`PROVED` / `CANDIDATE` / `CITATION_GAP` / `REFUTED`) and state the **single sharpest unconditional density > 25.0%** attainable under standard BV (`theta = 1/2`).
End with a 3-line summary.