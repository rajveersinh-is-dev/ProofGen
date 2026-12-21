Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp structural/global report for Project A109905 Wave 23 Agent 4:
**Semiprime Anatomy of Known Zeros `{30, 54}` and `P_2`-Forcing Obstructions on `Q_out(N)`.**
Look at ALL survivors `k in S(N)` for the known positive zeros:
- `N = 6`: `S(6) = ∅`.
- `N = 30`: `S(30) = {12}`, `P_30(12) = 217 = 7 * 31` (`Omega = 2`, **`P_2`!**).
- `N = 54`: `S(54) = {6, 12, 18, 24}`:
  - `P_54(6) = 289 = 17^2` (`Omega = 2`, **`P_2`!**)
  - `P_54(12) = 505 = 5 * 101` (`Omega = 2`, **`P_2`!**)
  - `P_54(18) = 649 = 11 * 59` (`Omega = 2`, **`P_2`!**)
  - `P_54(24) = 721 = 7 * 103` (`Omega = 2`, **`P_2`!**)
Notice EVERY survivor value in `N = 30` and `N = 54` is a **`P_2`** with smallest prime factor `p_1 <= sqrt(P_N(k)) <= N/2 + 1`!
1. **Prove the exact `P_2`-divisor bound:** If `P_N(k)` is composite (`a(N) = 0`), its smallest prime factor satisfies `p_1 <= floor(sqrt(k(N-k) + 1)) <= floor(sqrt(N^2/4 + 1)) = floor(N/2)` (for `N >= 4` even — check `N = 4`: `sqrt(5) = 2 = 4/2`; for `N = 6`: `sqrt(10) = 3 = 6/2`; verify for ALL even `N >= 4` that `(N/2)^2 < N^2/4 + 1 < (N/2 + 1)^2`!!).
   Hence for every even `N >= 4` with `a(N) = 0`, EVERY `k in S(N)` is covered by a **split or ramified prime `q <= N/2`** (`q >= 5` if ramified, `q >= 7` if in `Q_out(N)`!).
2. **Sharp `P_2` counting question:** Suppose `N` has `a(N) = 0` AND a survivor `k in S(N)` is a `P_2`: `P_N(k) = p_1 p_2` with `p_1 <= N/2 < p_2` (or `p_1 <= p_2 <= N/2`).
   Observe `p_2 = P_N(k) / p_1`: for `N = 54`, the cofactor `p_2` is `{101, 59, 103} > N/2 = 27`, so those `p_2` hit NO other survivor in `S(54)` (`p_2 > N/2` can hit at most `1` value in `[1, N/2]`!).
   Prove the exact **uniqueness lemma**: if a prime `q > N/2` divides `P_N(k)` for `k in [1, floor(N/2)]`, then `q` divides `P_N(k')` for **NO other** `k' in [1, floor(N/2)]` (check: `q | (k - k')(N - k - k')`, and `0 < |k - k'| < N/2 < q` and `0 < N - k - k' < N` — **WAIT: `N - k - k'` CAN be `> N/2` up to `N - 3`, so `q` in `(N/2, N - 3]` CAN hit a second `k'`!!** Only **`q >= N`** guarantees uniqueness! Check that carefully and state the exact bound `q >= N` vs `q > N/2`!).
3. **Explain clearly what `q <= N/2` vs `q > N/2` tells us about the `Q_out` covering budget of any hypothetical zero `N > 10^9`.**
End with a 3-line summary.