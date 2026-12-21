Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp Programme A analytic number theory report for Project A109905 Wave 28 Agent 3:
**Can `Theorem PD-1D-BV` (`25.0%` Global) Be Combined With `Theorem P6-Brun-Richert` (Uniform `P_6`) to Bound `E(X) = {n ≤ X : a(n) = 0}`?**
We now have two orthogonal unconditional Programme A theorems:
1. **`Theorem PD-1D-BV` + W27 A4:** `liminf #{n ≤ X : n ≡ r (mod M), a(n) > 0} / (X / M) ≥ 1/4 = 25.0%` for EVERY fixed `(M, r)` — hence `limsup #{n ≤ X : a(n) = 0} / X ≤ 3/4 = 75.0%` unconditionally (and `≤ 3/4` in every fixed progression `n ≡ r (mod M)`!).
2. **`Theorem P6-Brun-Richert`:** For EVERY `N ≥ N_0`, `≥ c N / (log N)^2` distinct `k ∈ S(N)` (`N^{1/22}`-rough) satisfy `Ω(P_N(k)) ≤ 6` (zero black box!).
**Question:** What unconditional upper bound on `|E(X)|` (even `o(X)`?) is currently known or achievable by combining `P_N(k)` across `n ≤ X`?
Check honestly:
- **Average `P_N(k)` prime count** over `n ≤ X` and `1 ≤ k ≤ n/2`: `∑_{n ≤ X} #{k ≤ n/2 : P_n(k) prime} = ∑_{p ≤ X^2/4} #{(n, k) : k(n-k) = p - 1, 1 ≤ k ≤ n/2, n ≤ X} ≍ X^2 / log X`!
- **Variance / second moment** over `n ≤ X`: `∑_{n ≤ X} (#{k ≤ n/2 : P_n(k) prime})^2` — recall from Wave 10 that the **mean** is `Θ(X / log X)` per `n`, and the **variance** of `π_N` across `N ≤ X` is governed by **4-tuple prime correlations** `(P_N(k_1), P_N(k_2))`!
  **WAIT A SECOND!!** Can **Cauchy–Schwarz / Chebyshev's inequality** on `X_N = #{k ∈ S(N) : P_N(k) prime}` (using the **exact upper-bound 2D sieve** `∑_{n ≤ X} X_n^2 ≤ (C_2_sieve) * X * (X / log X)^2`, versus `E[X_N] = Θ(X / log X)`!) prove **`#{n ≤ X : a(n) > 0} ≥ c_var * X`** — wait: we ALREADY have `25.0%`! What about **Chebyshev / 2nd moment on the *linear* count `#{k ≤ K : P_N(k) prime}`** with `K = X^δ` (`0 < δ < 1/2`)? Does **any** unconditional upper bound on `∑_{n ≤ X} (#primes)^2` give `E(X) = o(X)`?
  NO — because **even with the optimal upper bound `E[X_N^2] ≤ 4 (E[X_N])^2` (sieve factor `4` for pairs of primes!)**, Paley–Zygmund gives `1/4 = 25.0%` (and to prove `E(X) = o(X)` via Chebyshev you need `E[X_N^2] = (1 + o(1)) (E[X_N])^2`, i.e., **the twin-prime / pair-prime asymptotic constant `1` instead of sieve upper bound `4`!** — which requires breaking the parity barrier!).
- State this **exact structural equivalence** cleanly!
End with a 3-line summary.