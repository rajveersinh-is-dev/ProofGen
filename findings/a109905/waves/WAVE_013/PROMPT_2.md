Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown report for Project A109905 Wave 13 Agent 2:
**Can `k(n-k)+1` Be Resolved on ANY Infinite Structured Family `n = f(t)` Unconditionally?**
Waves 1-12 proved:
- Global `liminf #{n <= X : a(n) > 0} / X >= 1/4 = 25.0%` unconditionally.
- Zero known unconditional theorem proves `a(n) > 0` for ALL `n > 54`.
NOW ASK A CLASSIC NUMBER-THEORY QUESTION:
Can we prove `a(n) > 0` for ALL sufficiently large `n` inside some **thin infinite structured family** (beyond `{n prime}`, `{2n-3 prime}`, etc.)?
Specifically check:
1. **Highly composite / primorial family `n = P_r#`:** we know `a(6)=0, a(30)=0, a(210)=2377>0, a(2310)=41257>0`. Can we prove `a(P_r#) > 0` for ALL large `r`?
   Look at `k = P_{r-1}#`? No, `P_{P_r#}(1) = P_r#` is composite. What about `k = 6, 12, 18, ...`? By Bertrand/Linnik, the smallest prime `p == 1 (mod Q_s)` is `p << Q_s^L` (Linnik's theorem, `L = 5`, Xylouris 2011!).
   **HOLD ON — CHECK `k = Q_s` IN `P_n(k) = k n + 1 - k^2` WHEN `n = P_r#`!!**
   For `n = P_r#` and `k = Q_s` (`s < r`), `P_n(k) = Q_s (P_r# - Q_s) + 1 <= Q_s P_r#`.
   That's just one value per `s`, NOT enough for Linnik (`p` must be EXACTLY `P_n(k)`!).
2. **Smooth family `n = 2^a`:** `P_{2^a}(k) = k(2^a - k) + 1`. Can we prove `a(2^a) > 0` for all `a >= 1`? Check `k = 1`: `2^a` (composite for `a >= 2`); `k = 2`: `2^{a+1} - 3` (not always prime — e.g. `a=5`: 61 prime, `a=6`: 125 composite!).
3. **Factorial family `n = m!` or `n = m! + 1`:** `P_{m!+1}(1) = m! + 1` (not always prime).
4. **General theorem (linear-value obstruction):** Prove that for ANY family `n = f(t)` with `f(t) -> inf` such that no single `k = k(t)` makes `P_{f(t)}(k(t))` a prime-generating polynomial (note: **no polynomial** `P_{f(t)}(k(t))` is proved to take infinitely many prime values if degree >= 2!), proving `a(f(t)) > 0` for all large `t` requires either (i) `P_{f(t)}(k(t))` being linear (i.e. `k(t)` bounded and `f(t)` linear, still only primes in APs — not all `t`!), OR (ii) a **positive density** inside `f(t)`? Wait: **our `Theorem PD-1D-BV` already gives `>= 25.0%` density inside `n = c m + d` for any fixed `c >= 1`, `gcd(c, d)`!** Verify!
   Wait — **WHAT ABOUT `n = P_r#` via our survivor count `|S(P_r#)|` vs `P_r#`?** Note `P_r#` gives `2 <= r`, so `P_n(k)` has `k = Q_s m` covering `~1/log P_r#` of values. Can `a(P_r#) > 0` for ALL large `r` be proved unconditionally via **sieve (`P_2`)**? No, `P_2` ≠ prime!
End with a 3-line summary.