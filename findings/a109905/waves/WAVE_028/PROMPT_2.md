Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Programme B report for Project A109905 Wave 28 Agent 2:
**New Structural Restriction on `Q_out(N)`: Combining `coprime_P_add_two_of_coprime_n` and `gcd_P_shift_dvd` With `P_6`.**
For any sufficiently large `N` with `a(N) = 0`:
- For `d = 1`: `gcd(P_N(k), P_N(k+1)) | N^2 + 3` (`N` odd; vacuous in `S(N)` for even `N`).
- For `d = 2`: `gcd(P_N(k), P_N(k+2)) = 1` for ALL `k in S(N)` (Lean-verified!).
- For `d = 6` (`6 | N`): `gcd(P_{6t}(6j), P_{6t}(6(j+1))) | 9 t^2 - 8`.
1. **Consequence for ANY prime `q ∈ Q_out(N)` with `q ∤ 9 t^2 - 8` (when `6 | N`):**
   `q` can hit NO two consecutive elements `6j, 6(j+1)` of `S(6t)`! In particular, in `H_6` (our `≥ c N / (log N)^2` `P_6` survivors), the primes `q | 9 t^2 - 8` have total count `ω(9 t^2 - 8) ≤ log_5(9 t^2) = O(log N)`, so for `q ≥ z = N^{1/22}`, there are AT MOST **`44`** such primes (`(N^{1/22})^{44} = N^2`)!
2. **Even sharper:** For ANY **odd** `N` with `a(N) = 0`, `gcd(P_N(k), P_N(k+2)) = 1` means `S(N)` contains NO two elements at distance `2` sharing ANY prime factor — so for ANY single prime `q ∈ Q_out(N)`, the hit set `{k ∈ S(N) : q | P_N(k)}` is a **distance-2-free subset of `S(N)`** (and for `q ∤ N^2 + 3`, a **distance-1-free subset** too)!
3. **Honest check:** Does distance-`1, 2, 6` freeness cut the union bound `∑_{q ∈ Q_out^*} (N/q + 2)` below `c N / (log N)^2`? Explain cleanly why the `q`-spaced roots (`k` mod `q`) ALREADY have spacing `≫ 6` for `q ≥ z = N^{1/22}` (unless the TWO distinct roots `r_1, r_2 mod q` happen to satisfy `r_1 - r_2 ≡ ±6 mod q` — which is literally `q | 9 t^2 - 8`!).
End with a 3-line summary.