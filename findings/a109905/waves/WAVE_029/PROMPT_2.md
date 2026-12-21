Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Programme B report for Project A109905 Wave 29 Agent 2:
**Global Valuation / Product Inequality for `∏_{k ∈ S(N)} P_N(k)` When `a(N) = 0`.**
Suppose `N` is sufficiently large with `a(N) = 0`. Let `S(N)` be the survivor set (`1 ≤ k ≤ ⌊N/2⌋`, `gcd(P_N(k), N) = 1`).
Careful! Our Lean-verified `smallest_prime_factor_le_half` proves `minFac(P_N(k)) ≤ N/2` (for even `N ≥ 4`), NOT `maxFac(P_N(k)) ≤ N/2`! (For example, `P_{30}(12) = 217 = 7 · 31` has `minFac = 7 ≤ 15` and `maxFac = 31 > 15`!)
1. Compute the exact asymptotic of `log ∏_{k ∈ S(N)} P_N(k)`:
   show it equals `2 |S(N)| log N - c |S(N)| + o(|S(N)|)` (give the exact constant `c` from `∫_0^{1/2} log(x(1-x)) dx`!).
2. Decompose `log ∏_{k ∈ S(N)} P_N(k) = ∑_{q ∈ Q_out(N)} v_q(∏_{k ∈ S(N)} P_N(k)) log q`.
   Using `ρ_N(q^e) ≤ 2` (for odd `q ∤ D_N`, `D_N = N^2 + 4`), upper-bound `v_q` separately in the three ranges:
   - `q ∈ [7, N/2]`: `v_q ≤ 2 |S(N)| / (q - 1) + O(log N)` (or carefully track the exact root-spacing bound for `k ∈ S(N)`!).
   - `q ∈ (N/2, N^2/4 + 1]`: `v_q ≤ 2` (in fact `≤ 1` for `q > N` except for `q^2 | P_N(k)`!).
3. Subtract the contribution of `q ∈ Q_out ∩ [7, z]` (`z = N^{1/22}`) and compare with `2 |S(N)| log N`:
   what exact unconditional lower bound on `∑_{q ∈ Q_out ∩ (z, N/2]} (log q) / q` (or on `∑_{q ∈ Q_out ∩ (z, N^2/4]} v_q log q`) follows?
   Check whether this beats our Wave 26 `P_6` bound `∑_{q ∈ Q_out ∩ [z, N/2]} 1/q ≫ 1/(log N)^2` — and check honestly whether `Q_out = {all split primes ≤ N/2}` trivially satisfies it!
End with a 3-line summary.