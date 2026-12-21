Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, self-contained Markdown report for Project A109905 Wave 14 Agent 3:
**Elementary Small-vs-Large Covering Tradeoff Inequality & Quantitative Necessity on `Q_out`.**
For ANY zero `N > 54` of A109905 with covering prime set `Q = Q_in cup Q_ram cup Q_out` (Lean-verified disjoint partition):
Let `S(N) = {k in [1, floor(N/2)] : forall p | N, p nmid P_N(k)}`.
Partition `Q_out` into:
- `Q_small = {q in Q_out : q <= N / 2}` (each hits at most `2 * ceil(N / (2q)) <= N/q + 2` elements of `[1, floor(N/2)]`),
- `Q_large = {q in Q_out : q > N / 2}` (each hits AT MOST `2` elements of `[1, floor(N/2)]`, Lean-verified `card_dvd_P_le_two_of_gt_half`!).
And recall `Q_ram` (each `q >= 5`, `|Q_ram| <= (2/log_2 5) log_2 N + o(1)`) hits at most `ceil(N / (2q)) <= N/(2q) + 1` elements (since `nu_q = 1` for ramified primes!).
1. Prove rigorously the exact **small-vs-large tradeoff inequality**:
     `|S(N)| <= sum_{q in Q_ram} (N/(2q) + 1) + sum_{q in Q_small} (N/q + 2) + 2 * |Q_large|`.
   Check every ceiling! (`q` kills `nu_q` residue classes mod `q` in an interval of length `floor(N/2)`, so at most `nu_q * (floor(N/2) / q + 1) <= nu_q * (N / (2q) + 1)` — **OH: exact for `nu_q = 1` AND `nu_q = 2`!!**)
2. Combine with `|S(N)| = (N_N - 1 + 1_{4|N})/2` and `|Q_ram| <= 0.862 log_2 N`:
   prove the sharp consequence on the **reciprocal weight + large-prime count**:
     `sum_{q in Q_small} (1/q + 2/N) + 2 |Q_large| / N >= |S(N)| / N - sum_{q in Q_ram} (1/(2q) + 1/N)`.
3. Check the two extreme regimes:
   - If `Q_large = empty` (`max Q <= N/2`), then `sum_{q in Q_small} 1/q >= |S(N)|/N - O(logloglog N)`. (Compare with `sum_{q <= N/2, chi_D(q)=1} 1/q ~ (1/2) loglog N`.)
   - If `Q_small = empty` (no small `Q_out` primes), then `|Q_large| >= (1/2) |S(N)| - O(N logloglog N)` — wait, check `sum_{q in Q_ram} 1/(2q) <= (1/2) sum_{q <= 0.862 log_2 N, q >= 5} 1/q = (1/2) logloglog N`!!
   OH! **Compare `(1/2) logloglog N` vs `|S(N)| / N >> 1 / (loglog N)^2`!**
   **WHOA — WAIT:** `logloglog N` is LARGER than `1/(loglog N)^2`! So `Q_ram` alone could have larger `sum 1/(2q)` than `|S(N)|/N` when `N` is primorial-like (`|S(N)|/N ~ 1/(loglog N)^2`), whereas when `N` is prime/semi-prime (`|S(N)|/N ~ 1/2`), `Q_ram` contributes only `o(1)`! Verify both cases honestly!
4. State clearly the exact Lean-formalizable form of Step 1. End with a 3-line summary.