Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Programme B report for Project A109905 Wave 30 Agent 4:
**Asymptotic CRT Balance on `N = P_r# · m` As `r → ∞`: Exact Impossibility Threshold for Covering `S(N)` By Prescribed `Q_out`.**
Fix the primorial `P_r# = ∏_{p ≤ p_r} p` and write `N = P_r# · m` with `m` coprime to `P_r#` (or unrestricted `m ≥ 1`).
1. Compute cleanly the exact survivor count `|S(P_r# · m)|` in terms of `|S(m)|`:
   Recall our **Lean-verified** Wave 23 theorem `card_S_lift_of_rad`:
   if `q` is an odd prime with `q ∤ n`, then `|S(q n)| = q |S(n)| + (q - 1)/2` if `4 ∤ n`, and `q |S(n)| + q/2` if `4 ∣ n`.
   (Wait: since `P_r#` is squarefree and even, for `r ≥ 1`, `4 ∣ P_r#` iff `2 ∣ m`.)
   What is the asymptotic fraction `|S(N)| / N` for `N = P_r# · m` when `m` is fixed vs `m → ∞`?
   Using `∏_{3 ≤ p ≤ p_r} (1 - 2/p) ~ 2 C_2 e^{-2γ} / (log p_r)^2` (and `1/2` from `p = 2`), show:
   `|S(N)| / N ~ (C_2 e^{-2γ}) / (log p_r)^2 * ∏_{p ∣ m, p > p_r} (1 - 2/p)`!
   (Check exact constant: `C_2 = ∏_{p ≥ 3} (1 - 1/(p-1)^2) ≈ 0.66016`, `e^{-2γ} ≈ 0.31523`, `C_2 e^{-2γ} ≈ 0.20810`!)
2. Suppose we attempt to choose `m mod Q` (for `Q = ∏_{p_r < q ≤ Y} q`, using the conic `N^2 - r^2 ≡ -4 (mod q)` from our Lean-verified `conic_mod_prime_card`!) to force `q ∈ Q_out(N)` for ALL primes `q ∈ (p_r, Y]`.
   To keep `N = P_r# · m` valid (i.e., `m ≥ 1`), the CRT modulus must satisfy `Q ≤ N / P_r# = m`, i.e., `Y ≤ (1 + o(1)) log m`.
   Then the remaining uncovered survivor count is:
   `|S(N)| · ∏_{p_r < q ≤ Y} (1 - 2/q)` (or `1 - 1/q` if ramified, worse!).
   Show the exact **asymptotic balance equation**:
   `∏_{p_r < q ≤ Y} (1 - 2/q) ~ (log p_r / log Y)^2`!
   **HOLD ON!! STOP AND LOOK AT THAT CANCELLATION!!**
   `(|S(N)| / N) · ∏_{p_r < q ≤ Y} (1 - 2/q) ~ C_2 e^{-2γ} / (log Y)^2`!!
   **THE `(log p_r)^2` CANCELS COMPLETELY!!**
   So with `Y = (1 + o(1)) log m`, the remaining expected survivor count is:
   `~ (C_2 e^{-2γ}) · (P_r# · m) / (loglog m)^2 → ∞` (for EVERY `r ≥ 1` and `m → ∞`!!)!
   Verify that cancellation explicitly and check whether choosing `p_r = (1 + o(1)) log N` (i.e. `m = 1`, `N = P_r#` itself!) changes the outcome (NO — `m = 1` leaves `Y = 0`, giving `~ 0.2081 N / (loglog N)^2 → ∞`!).
End with a 3-line summary.