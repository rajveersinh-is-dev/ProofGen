Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, completely rigorous Markdown proof for Project A109905 Wave 16 Agent 4:
**Complete Classification of `|S(n)| <= 4` and Structural Anatomy of All Small-Survivor Candidates!**
Recall our exact verified survivor formula:
  `N_n = n * prod_{p | n} (1 - nu_p / p)`, where `nu_2 = 1` and `nu_p = 2` for odd `p | n`;
  `|S(n)| = (N_n - 1 + 1_{4|n}) / 2`.
We ALREADY verified deterministically for `n <= 20000`:
- `|S(n)| = 0`: `{1, 2, 3, 6}` (A109905 zeros: `{1, 6}`).
- `|S(n)| = 1`: `{4, 5, 9, 10, 12, 15, 18, 30}` (A109905 zero: `{30}`).
- `|S(n)| = 2`: `{7, 8, 14, 21, 24, 42}` (no zeros).
- `|S(n)| = 3`: `{20, 36, 60}` (no zeros).
- `|S(n)| = 4`: `{11, 16, 22, 27, 33, 45, 48, 54, 66, 90}` (A109905 zero: `{54}`).
1. **Prove UNCONDITIONALLY for ALL `n >= 1` (zero upper search bound!):**
   `N_n <= 9  ==>  p | n ==> p <= 11`, AND `v_2(n) <= 4`, `v_3(n) <= 3`, `v_5(n) <= 2`, `v_7(n) <= 1`, `v_{11}(n) <= 1`!
   **Proof:** Write `n = 2^{e_2} * prod_{p odd, p | n} p^{e_p}`. Then `N_n = (2^{e_2 - 1} if e_2 >= 1 else 1) * prod_{p odd} p^{e_p - 1} (p - 2)`!
   Each factor is a **positive integer**! Therefore `N_n <= 9` forces:
   - Every odd prime `p | n` satisfies `p - 2 <= 9`, so `p <= 11`!
   - If `e_2 >= 1`, `2^{e_2 - 1} <= 9`, so `e_2 <= 4`!
   - For odd `p | n`, `p^{e_p - 1} (p - 2) <= 9` gives: `p = 3 ==> e_3 <= 3`; `p = 5 ==> 3 * 5^{e_5 - 1} <= 9 ==> e_5 <= 2`; `p = 7 ==> 5 * 7^{e_7 - 1} <= 9 ==> e_7 <= 1`; `p = 11 ==> 9 * 11^{e_{11} - 1} <= 9 ==> e_{11} <= 1`!
   - Even better: check `5^2 = 25` gives `3 * 5 = 15 > 9`, so **`e_5 <= 1`!!** Check that!!
   - Check the exact product bound `n <= 2^4 * 3^3 * 5 * 7 * 11` — and even tighter, `|S(n)| <= 4 ==> N_n <= 9 ==> n <= 90`!
2. **Prove cleanly** that the complete set of `n >= 1` with `|S(n)| <= 4` is EXACTLY the 33 integers above, and verify directly why `30` and `54` are the ONLY zeros in `|S(n)| in [1, 4]` (e.g., list one prime witness `P_n(k)` for `n = 60, 66, 90`, etc. — carefully double-check arithmetic!).
3. **State the exact Lean 4 implication:** Every additional zero `N` of A109905 outside `{1, 6, 30, 54}` satisfies **`|S(N)| >= 5`** (equivalently `N_N >= 10`)!
End with a 3-line summary.