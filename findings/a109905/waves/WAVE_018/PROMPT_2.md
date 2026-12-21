Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a brutally honest analytic number theory audit for Project A109905 Wave 18 Agent 2:
**Correction of W17 A1's Major-Arc Cutoff (`Q = (log X)^B`, NOT `Q = X`) & Non-`L^2` Alternatives for `m^2 + 1 = p + j^2`.**
In Wave 17 Agent 1, we set `Q ~ X` inside `int_m |S_P(a)|^2 |S_Q(a)|^2 da << X^4 log X / Q`, claiming the gap to `X^3` was only `log X`!
1. **Audit that error sharply:** If `Q ~ X`, then the *major* arcs `q <= Q` include ALL moduli `q <= X`, where evaluating `S_P(a/q + beta)` requires GRH / Siegel–Walfisz far beyond unconditional reach (`q <= (log X)^B`)!
   With the true **unconditional** major-arc cutoff `Q = (log X)^B`:
   - `sup_{a in m} |S_Q(a)| << X (log X)^{-B/2}` (from Gauss/Weyl),
   - `int_m |S_P|^2 |S_Q|^2 << X^4 / (log X)^{B - 1}`!
   So Bessel over all `n <= X^2` misses the `X^3` main-term energy by a **FULL POWER `X / (log X)^{B - 1}`**, NOT `log X`!
   (Check also whether Bombieri–Vinogradov allows major arcs up to `Q = X^{1/2}`: NO, you can't handle `a/q` with `q <= X^{1/2}` in a **pointwise** minor/major split without `q <= X^{1/2}` being on *average* over `n`, which still leaves `Q = X^{1/2}` giving `X^4 / X^{1/2} = X^{3.5} >> X^3`!)
2. **Check non-`L^2` circle-method / sieve alternatives for `a(2m) > 0` (`m^2 + 1 = p + j^2`):**
   Specifically, can **ANY** unconditional method (weighted/switching sieve, Harman's sieve, `L^1` circle method, or **Iwanec's half-dimensional sieve** for `p = m^2 + 1 - j^2` as `m` varies over `[1, X]`) prove `liminf_{X->inf} #{m <= X : a(2m) > 0} / X > 1/4 = 25.0%`?
   Check whether fixing `j` and running BV on `m^2 + 1 - j^2` fails (degree-2 polynomial in `m`!) vs switching variables (`m - j = k`).
3. Label every result `PROVED`, `CANDIDATE`, `BLOCKED`, or `OPEN`.
End with a 3-line summary.