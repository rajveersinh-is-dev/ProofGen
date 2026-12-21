Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, proof-driven report for Project A109905 Wave 17 Agent 4:
**Programme B — The `p + j^2 = m^2 + 1` Singular Series & Geometry of Known Even Zeros (`N = 6, 30, 54`).**
For even `N = 2m`, `a(2m) = 0` means `(m^2 + 1) - j^2` is composite for ALL `0 <= j <= m - 1`.
1. **Compute the exact local density / Hardy–Littlewood singular series** for `p + j^2 = m^2 + 1`:
   For every odd prime `q`, count the number of `j in Z/qZ` such that `q nmid (m^2 + 1 - j^2)`:
   - If `q | m^2 + 1`: `j^2 == 0 (mod q)` has **`1` forbidden class**, leaving `q - 1` good classes -> local factor `(q-1)/(q-1) = 1`? WAIT: check the ratio to random `1 - 1/q`! `(1 - 1/q) / (1 - 1/q) = 1`? NO! Since `p` is prime, `q nmid p`, so the ratio is **`((q - 1)/q) / ((q - 1)/q)` = `1`!** WAIT — check `1 - (1/q) / (1 - 1/q)`:
     - If `((m^2 + 1)/q) = +1`: `q` divides `m^2 + 1 - j^2` for **`2`** values of `j`, leaving `q - 2` classes! Ratio to `(1 - 1/q)` is **`(1 - 2/q) / (1 - 1/q) = (q - 2)/(q - 1) = 1 - 1/(q - 1)`**!
     - If `((m^2 + 1)/q) = -1`: `0` forbidden classes! Ratio to `(1 - 1/q)` is **`1 / (1 - 1/q) = q / (q - 1) = 1 + 1/(q - 1)`**!
     - If `q | m^2 + 1`: `1` forbidden class! Ratio is **`1`**!
   **Verify that exact formula!** `S(m^2 + 1) = prod_{q >= 3} (1 - ((m^2+1)/q) / (q - 1))` (with `q = 2` factor `2` if `m` even, `1` if `m` odd — check `m` odd: `m^2+1 == 2 (4)`, so `j` odd gives `m^2+1-j^2` odd, leaving `1/2` of `j`, which equals `(1 - 1/2)` so ratio = `1`; check `m` even: `m^2+1 == 1 (4)`, so `j` even gives `m^2+1-j^2` odd, leaving `1/2` of `j` — WAIT: `m` even makes `j=0` odd, `m` odd makes `j=0` even, so BOTH have `1/2` of `j` odd, giving `q=2` ratio `1`! Double-check `m=3: 10-j^2` for `j=0,1,2`: `10,9,6` — 1 odd out of 3; `m=2: 5-j^2` for `j=0,1`: `5,4` — 1 odd out of 2! So `q=2` ALWAYS leaves `1/2` of `j`, ratio = `1`!).
2. **OH! Notice the exact identity between `S(m^2+1)` and `P_{2m}(k)`'s `Q_in` primes!**
   When odd `p | m`, `m^2 + 1 == 1 (mod p)`, so **`((m^2+1)/p) = (1/p) = +1`**, giving factor **`1 - 1/(p-1) = (p-2)/(p-1)`** — which matches our EXACT Survivor Theorem `|S(2m)| / m ~ prod_{p|m} (1 - 2/p) / (1 - 1/p)`!!
   Compare the three known even zeros `m = 3, 15, 27` (`2m = 6, 30, 54`), listing `m^2 + 1`, its factorization, and the exact values of `m^2 + 1 - j^2` (`0 <= j <= m - 1`) that escape `Q_in`!
3. **Can `S(m^2 + 1)` be forced `<< 1 / (loglog m)^2`?** Note `prod_{q <= Y} (1 - ((m^2+1)/q)/(q-1))` is simply **`L(1, chi_{m^2+1})^{-1}`** (up to convergent factor)! Since `L(1, chi_D) << log D` (and `loglog D` under GRH), **`S(m^2 + 1) >> 1 / log m` unconditionally** (and `>> 1 / loglog m` under GRH)!
   **Verify that exact class-number link:** `S(m^2+1) = (constant) * (1 / L(1, chi_{4(m^2+1)}))` — wait: **`prod (1 - chi(q)/(q-1)) = (1 / L(1, chi)) * prod (1 - chi(q)/q) / ...`**, confirm the sign! (`L(1, chi)^{-1} = prod (1 - chi(q)/q)` — YES, **same** sign as `(1 - chi(q)/(q-1))`!).
   Hence `m^2 + 1` can have SMALL `S(m^2+1)` ONLY when `L(1, chi_{m^2+1})` is LARGE (maximal class number `h(D)` / regulator — matching our Wave 15–16 `ℚ(√(N²+4))` investigation!).
End with a 3-line summary.