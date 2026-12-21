Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Programme B report for Project A109905 Wave 31 Agent 2:
**General Theory of `survFactor n ≤ B` Lower Bounds (Beyond `B = 23` / `12 ≤ |S(N)|`).**
Recall our Lean-verified theorems (209 total):
- `survFactor n = ∏_{p ∣ n, p odd} (p - 2) * ∏_{p ∣ n} p^{v_p(n) - 1}` (wait: double-check exact definition for even `n`: `v_2(n) ≥ 1 ⇒ 2^{v_2(n) - 1}` factor!).
- `no_zero_with_card_S_lt_twelve`: `a n = 0 ∧ n ∉ {1, 6, 30, 54} ⇒ 24 ≤ survFactor n ∧ 12 ≤ |S(n)|` (72-element set, `max n = 210`).
- `no_zero_ge_fortynine`: `49 ≤ n ∧ ¬ n.Prime` (and `58 ≤ n` if even).
1. **Pure-theory bound on `max {n : survFactor n ≤ B}`:**
   Prove cleanly that for any odd prime `p ∣ n` with `p ≥ 5`, `p - 2 ≤ B`, and for any `n` with `survFactor n ≤ B`:
   - `2^{v_2(n) - 1} ≤ B` (if `2 ∣ n`)
   - `3^{v_3(n) - 1} ≤ B` (if `3 ∣ n`)
   - for `p ≥ 5`, `(p - 2) p^{v_p(n) - 1} ≤ B`.
   Wait: **what is `max {n : survFactor n ≤ B}` asymptotically as `B → ∞`?!**
   Compare the candidates:
   - `n = 2 * 3 * B` (if `B` prime? No, `p = B + 2`: `survFactor(2 * 3 * (B+2)) = 1 * 1 * B = B`! Giving `n = 6(B + 2)`!)
   - `n = 2 * 3 * 5 * 7 = 210` (`survFactor = 1 * 1 * 3 * 5 = 15`, so `n / survFactor = 14`!)
   - `n = 2 * P_r#`: what is `max_{n} n / survFactor(n)`? It is `∏_{p ∣ n, p odd} p/(p-2)` × `2` (if even), which grows like `(loglog n)^2`!!
   **SO `max {n : survFactor n ≤ B} ≍ B (loglog B)^2`!!**
2. Compute explicitly (by pure support factoring, NO brute force!) which **new** odd primes & prime-power supports enter between `B = 23` and `B = 31` (`16 ≤ |S(N)|`):
   namely `survFactor ∈ {24..31}`! Check `n = 2 * 3 * 5 * 11 = 330` (`survFactor = 1*1*3*9 = 27`!), `n = 2 * 3 * 5 * 7 * ...` (`3*5*9 = 135 > 31`), `n = 4 * 3 * 5 * 7 = 420` (`2*1*3*5 = 30`!).
   Identify whether `n = 420` (`survFactor = 30`) is the maximum for `B = 31`, and check the exact growth of the support table (`B = 23 → 12`, `B = 31 → 16`, `B = 39 → 20`).
3. Honestly note why pushing `B` from `23` to `31` (or even `1000`) is **purely incremental** against Outcome A (`N > 10^9`) and CANNOT resolve A109905 alone.
End with a 3-line summary.