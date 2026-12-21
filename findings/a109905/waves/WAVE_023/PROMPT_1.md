Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous algebraic report for Project A109905 Wave 23 Agent 1:
**Exact Radical-Lifting Identity for `survFactor` and `|S(N)|` (Fixing W22 A2's `|S(54)|` Typo).**
Recall: `survFactor n = (if 2 | n then 2^(v_2(n)-1) else 1) * prod_{p | n, p odd} p^(v_p(n)-1) * (p - 2)`.
And `|S(n)| = (survFactor n - 1 + 1_{4 | n}) / 2` for all `n >= 2` (Lean-verified!).
1. **Prove the exact multiplicativity-on-support lemma:** For any `m, n >= 1` such that every prime factor of `m` divides `n`, prove:
   `survFactor (m * n) = m * survFactor n`.
   In particular, for every `n >= 1`, writing `rad(n) = prod_{p | n} p` and `q = n / rad(n)`:
   `survFactor n = q * survFactor (rad n)`.
   Check `n = 54 = 9 * 6`: `survFactor 54 = 9 * survFactor 6 = 9 * 1 = 9`.
   Check `n = 240 = 8 * 30`: `survFactor 240 = 8 * survFactor 30 = 8 * 3 = 24`.
2. **Derive the exact `|S(n)|` lifting formula (all 3 parity cases!):**
   - Case 1 (`2 | rad(n)` and `4 ∤ n`, so `q` is odd): `|S(n)| = q * |S(rad n)| + (q - 1) / 2`. (Check `54`: `9 * 0 + (9 - 1)/2 = 4`!)
   - Case 2 (`4 | n`, so `q` is even): `|S(n)| = q * |S(rad n)| + q / 2`. (Check `240`: `rad(240)=30`, `|S(30)|=1`, `q=8`, `|S(240)| = 8*1 + 4 = 12`! Check `240` directly: `survFactor 240 = 24`, `24/2 = 12`!)
   - Case 3 (`n` odd): `|S(n)| = q * |S(rad n)| + (q - 1) / 2`.
   Verify that `n` non-squarefree (`q >= 2`) ALWAYS satisfies `|S(n)| > |S(rad n)|`!
3. **Implication for Programme B:** If `n` is a zero of `A109905`, must `rad(n)` be a zero? NO (`rad(54) = 6` happens to be, `rad(30) = 30`), because extra prime powers multiply the classes to cover without changing the mod-`rad(n)` survivors — wait, check `q = 2`! Adding a factor of `2` creates *new* residues mod `2 * rad(n)` that weren't in `S(rad n)`! Explain cleanly why `|S(n)| = (n / rad n) * |S(rad n)|` holds for *densities* / `survFactor`, NOT for `|S|` itself.
End with a 3-line summary.