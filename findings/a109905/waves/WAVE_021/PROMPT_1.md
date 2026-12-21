Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown report for Project A109905 Wave 21 Agent 1:
**Cyclotomic & Zsigmondy Ramification Theorem for `N_t = 2 * 3^{2t+1}` (and General `2 * p^{2t+1}`).**
For `N_t = 2 * 3^{2t+1}`, we have `N_t^2 + 4 = 4 * (3^{4t+2} + 1)`.
Note the exact prime factorizations:
- `t=0` (`2t+1=1`): `3^2+1 = 2 * 5`
- `t=1` (`2t+1=3`): `3^6+1 = 2 * 5 * 73`
- `t=2` (`2t+1=5`): `3^{10}+1 = 2 * 5^2 * 1181`
- `t=3` (`2t+1=7`): `3^{14}+1 = 2 * 5 * 29 * 16493`
- `t=4` (`2t+1=9`): `3^{18}+1 = 2 * 5 * 73 * 530713`
- `t=5` (`2t+1=11`): `3^{22}+1 = 2 * 5 * 5501 * 570461`
1. **Prove the exact cyclotomic identity:** `3^{2m} + 1 = prod_{d | m} Phi_{4d}(3)` for every odd `m = 2t+1` (since `4d` runs over all divisors of `4m` not dividing `2m`).
2. **Prove the non-primitive divisor rule and Zsigmondy lower bound:** For every odd `d | (2t+1)` with `d >= 1`, apply Zsigmondy's theorem to `3^{4d} - 1` (checking all exceptions: `n=2,6` — here `4d >= 4` and `4d != 6` so ZERO exceptions!) to prove that every odd `d | (2t+1)` contributes at least one **new, distinct** odd prime `q_d in Q_ram(N_t)` with `q_d == 1 (mod 4d)` (hence `q_d >= 4d + 1`). Note carefully `d = 5`: `Phi_{20}(3) = 5905 = 5 * 1181`, so `gcd(Phi_{4d}(3), 4d)` can be `5`, yet `Phi_{20}(3)/5 = 1181 > 1` is still primitive! State carefully whether `q_d` could fail to be distinct from `5` for any `d > 1` (hint: `ord_{q_d}(3) = 4d`, whereas `ord_5(3) = 4`!).
3. **Deduce `|Q_ram(2 * 3^{2t+1})| >= tau(2t+1)` unconditionally**, generalize to `2 * p^{2t+1}` (noting the exact exception check for Zsigmondy), and prove why `tau(2t+1) << (log N_t)^{o(1)}` is completely insufficient to cover the `N_t / 15 + O(1)` post-`{2,3,5}` survivors!
End with a 3-line summary.