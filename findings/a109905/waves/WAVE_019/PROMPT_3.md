Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a brutally honest literature & structural audit for Project A109905 Wave 19 Agent 3:
**Do Modern Two-Variable Prime Theorems (Friedlander–Iwaniec, Heath-Brown, Maynard 2020, Merikoski) Apply to `P_N(k) = k(N-k)+1`?**
Write `P_N(k) = (m^2 + 1) - j^2` (for `N = 2m`) or `4 P_N(k) = (N^2 + 4) - x^2` (general `N`), and `P_N(k) = u v + 1` with `u + v = N`!
Audit rigorously whether ANY of these landmark unconditional theorems applies (or can be adapted) to either:
  (A) forcing `a(N) > 0` for all sufficiently large `N` (Outcome B), OR
  (B) pushing `liminf #{n <= X : a(n) > 0} / X` above `25.0%` (e.g., `50%` or `100%`).
Check each theorem's **exact hypotheses** (degree, homogeneity, number of variables, uniformity in parameter `N`):
1. **Friedlander–Iwaniec (1998, Ann. of Math.):** primes of the form `x^2 + y^4` (`2` variables, total degree `4` / weighted degree `4`, positive definite). Compare with `N^2 - x^2 + 4` (indefinite, fixed `N`, **1** free variable `x`!).
2. **Heath-Brown (2001, Acta Math.):** primes of the form `x^3 + 2 y^3` (degree `3`, **2** free variables).
3. **Maynard (2020, Ann. of Math.):** primes represented by incomplete norm forms `f(x_1, ..., x_k)` (requires `>= 3` variables of degree `d`, or **degree `2`? No, Gauss/Dirichlet/Iwaniec covers `ax^2 + bxy + cy^2` in 2 variables!**).
   **WAIT A SECOND!!** `k(N - k) + 1 = -k^2 + k N + 1` IS a **2-variable quadratic polynomial** in `(k, N)`! By Iwaniec (1978, Invent. Math.) `n^2 + 1 = P_2`, and **Fouvy–Iwaniec (1997)** `p^2 + n^2` / **Friedlander–Iwaniec (1998)** `x^2 + y^4` / **Heath-Brown–Li (2017)** `a^2 + p^4` — what about **primes of the form `u v + 1` with `u + v <= X`** (we already know `~ C X`, **NOT** fixing `N`!)?
4. **Exact structural diagnosis:** Explain in one crisp paragraph the **exact** missing theorem separating A109905 from ALL 2-variable prime-representing theorems (`1`-variable uniformity: fixing `N`, `k` varies over `[1, N/2]`, with `N` NOT allowed to vary!). Label every theorem `DOES_NOT_APPLY` / `CITATION_GAP` / `OPEN`.
End with a 3-line summary.