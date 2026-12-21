Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, completely rigorous Markdown proof for Project A109905 Wave 19 Agent 1:
**Extending Unconditional Elimination Beyond `survFactor n <= 9` to `survFactor n <= 15` (`|S(n)| <= 7`)!**
Recall in ProofGen we ALREADY **Lean-verified** (`no_zero_with_survFactor_le_nine`, std axioms only):
  `forall n > 0, a n = 0 -> n notin {1, 6, 30, 54} -> 10 <= survFactor n` (and `5 <= (survFactor n - 1 + 1_{4|n})/2`).
Now extend the exact same multiplicative-factor analysis to `survFactor n <= 15`:
1. **Unconditional prime and valuation bounds (`PROVED`):** Prove for ALL `n >= 1` with `survFactor n <= 15`:
   - `p | n ==> p <= 17` (since `p - 2 <= 15 ==> p <= 17`).
   - `v_2(n) <= 4` (`2^4 = 16 > 15`).
   - `v_3(n) <= 3` (`3^3 = 27 > 15`).
   - `v_5(n) <= 2` (`3 * 5 = 15 <= 15`, `3 * 25 = 75 > 15`!).
   - `v_7(n) <= 1` (`5 * 7 = 35 > 15`), `v_{11}(n) <= 1`, `v_{13}(n) <= 1`, `v_{17}(n) <= 1`.
2. **Exact odd-support enumeration (`PROVED`):** List ALL odd supports `P subset {3, 5, 7, 11, 13, 17}` with `prod_{p in P} (p - 2) <= 15` (including `{3, 5, 7}` since `1 * 3 * 5 = 15 <= 15`!!), and compute the exact maximum `n` achieved on each support (note: `P = {3, 5, 7}` forces `v_2 <= 1, v_3 <= 1, v_5 = v_7 = 1`, giving `max n = 2*3*5*7 = 210`!).
   Check `P = {3, 5}` (`v_5 = 2` gives `3*5 = 15`, so `v_2 <= 1, v_3 <= 1`, max `n = 2*3*25 = 150`; `v_5 = 1` gives `2^{v_2-1}*3^{v_3-1} <= 5`, max `n = 4*9*5 = 180` or `8*3*5 = 120` — wait, `2^1 * 3^1 = 6 > 5`, `2^2 * 1 = 4 <= 5` gives `8*3*5 = 120`, `2^1 * 3^1`? No, `2^0 * 3^1 = 3 <= 5` gives `2*9*5 = 90`, `1*3^1 = 3` gives `9*5 = 45` — CHECK `n = 270 = 2*27*5`? `survFactor(270) = 1*9*3 = 27 > 15`!).
3. **Check `|S(n)|` boundary:** What is the exact implication for `a(n) = 0, n notin {1, 6, 30, 54}` once `survFactor n <= 15` is cleared? (`16 <= survFactor n`, and since `16` is even -> `4 | n`, `|S(n)| >= 8`!)
End with a 3-line summary.