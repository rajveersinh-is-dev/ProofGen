Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorously corrected Programme B report for Project A109905 Wave 22 Agent 2:
**True Optimal Covering Family Theorem (Minimizing Survivors, NOT Maximizing!).**
CRITICAL SIGN NOTE: For Programme B (`a(N) = 0`), we want to **COVER** all `k` in `S(N)`, so a **SMALLER** survival factor `(remaining / total)` is **BETTER**! (An earlier report inverted this sign.)
1. **Prove the exact strict per-prime covering inequality for every odd prime `q >= 5`:**
   - `Q_in` (`q | N`): removes 2 classes mod `q`, survival factor `s_in(q) = 1 - 2/q`.
   - `Q_out` (split vs inert, 50/50 geometric mean): `s_out_geom(q) = sqrt(1 - 2/q)`.
   - `Q_ram` (`q | N^2 + 4`, `q == 1 mod 4` only): removes 1 class mod `q`, survival factor `s_ram(q) = 1 - 1/q`.
   - `Q_out` (inert): `s_inert(q) = 1`.
   Prove cleanly that `1 - 2/q < sqrt(1 - 2/q) < 1 - 1/q < 1`, AND prove `(1 - 2/q) < (1 - 1/q)^2` (so in log-survival per bit of modulus, `Q_in` beats `Q_ram` by **strictly more than a factor of 2** for every odd prime `q >= 5`!).
2. **Prove the squarefree optimality lemma:** For any positive integer `N` and any fixed set `Q_in` of prime divisors of `N`, replacing `N` by its radical `rad(N) = prod_{p in Q_in} p` strictly shrinks `N` (and `|S(N)|`) while keeping the EXACT same `Q_in` survivor fraction `(1/2) * prod_{p in Q_in, p>=3} (1 - 2/p)` (Wait: check `2 | N` vs `4 | N`! `survFactor` doubles per extra factor of `p`, so `|S(rad(N))|` shrinks by `N / rad(N)`, while the covering primes needed are determined by `Q_in`! Note `N = 54 = 2*3^3` works only because `Q_ram = {5}` and `Q_out = {7, 11, 17}` happen to hit all 4 survivors of `54`, whereas `rad(54) = 6` has 0 survivors!).
3. **State honestly what this proves:** Asymptotically, no mixed CRT forcing of `Q_ram` primes beats extending `P_r#` to `P_s#` of comparable size `N`. Still, for a fixed finite `N`, accidental hits from `Q_out` and `Q_ram` are NOT ruled out, so this is a heuristic dominance theorem, not a disproof of `conjecture`.
End with a 3-line summary.