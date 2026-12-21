Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown report for Project A109905 Wave 15 Agent 4:
**Exact CRT-Entropy & Conic Freedom Analysis for Programme B (Constructive Covering).**
Fix `N` even with `P_r# | N` (so `Q_in` covers `2` and all odd `p <= p_r`). For any odd prime `q > p_r`:
  `q | P_N(k)  <==>  (2k - N)^2 == N^2 + 4 (mod q)`.
1. **Exact conic count (PROVED!):** Prove that for every odd prime `q >= 5` and every `r in Z/qZ`, the number of `N in Z/qZ` such that `N^2 + 4 == r^2 (mod q)` is:
   - `2` if `r^2 - 4` is a nonzero square mod `q`,
   - `1` if `r^2 == 4 (mod q)` (i.e. `r == +-2`, giving `N == 0 (mod q)` which is `Q_in`, NOT `Q_out`!),
   - `0` otherwise.
   Equivalently, `{(N, r) in (Z/qZ)^2 : N^2 - r^2 = -4}` has **exact size `q - 1`** (bijection `u = N - r, v = N + r`, `u * v = -4`), so the number of **nonzero** attainable unordered pairs `{+-r}` with `N nmid 0 (mod q)` is **`(q - 3)/2` if `(-1/q) = +1`? CHECK CAREFULLY!** (Wait: `r = 0` has `N^2 = -4`, which has `2` solutions if `q == 1 (mod 4)` and `0` if `q == 3 (mod 4)`! Total `q - 1` minus `(N = 0: 2 solutions (0, +-2))` minus `(r = 0: 1 + (-1/q) solutions)` divided by `4` gives `((q - 4 - (-1/q)) / 4)` unordered pairs `{+-r}` with `N != 0, r != 0`, PLUS `1` ramified choice `r = 0` if `q == 1 (mod 4)` — CHECK exact formula for `q = 5, 7, 11, 13`!)
2. **Exact CRT prescription limit:** By CRT across distinct odd primes `q in (p_r, Y]`, we can independently prescribe `N (mod q)` to hit ANY attainable pair `+-r_q`, which shifts the two killed residue classes `k == (N +- r_q)/2 (mod q)` on the interval `[1, floor(N/2)]`!
   **However**, the CRT modulus is `M_Y = prod_{q <= Y} q = exp((1 + o(1)) Y)`. For `N <= X` (so `M_Y <= X`), this restricts `Y <= (1 + o(1)) log X`!
3. **Exact interval-covering deficiency for `q <= Y`:** Even if we could pick `2` **completely arbitrary** residue classes mod `q` for every `q <= Y` (strictly stronger than A109905's conic constraint!), how many integers in `[1, floor(N/2)]` remain uncovered?
   Compute rigorously: by CRT/Brun/Selberg sieve on `[1, floor(N/2)]` with `Y = (1+o(1)) log N`, the number of uncovered integers is at least `c * N / (log Y)^2 = c * N / (loglog N)^2` (wait: check whether `D = N^{1/2}` permits `Y = log N` with `s = log(N^{1/2}) / log(log N) ~ (1/2) log N / loglog N -> inf`!! **YES!!** Because `Y ~ log N` is **TINY** compared to `N^{1/2}` — the fundamental lemma of the sieve gives an **exact asymptotic** `(1 + o(1)) (N/2) prod_{q <= Y} (1 - 2/q) ~ c N / (loglog N)^2`, **WITH ZERO ERROR**!!).
4. **Consequence:** Prove rigorously that NO CRT prescription of primes `q <= (1 + o(1)) log N` (even optimally chosen!) can cover more than `(1 - c/(loglog N)^2)` of `[1, floor(N/2)]`! Any additional zero `N > 54` MUST rely on **unprescribed** primes `q > log N` covering `Omega(N / (loglog N)^2)` survivors.
End with a 3-line summary.