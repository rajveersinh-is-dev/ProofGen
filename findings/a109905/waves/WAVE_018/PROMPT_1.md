Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a complete, sharp Markdown proof for Project A109905 Wave 18 Agent 1:
**Exact CRT Proof of `survFactor n = #{k in ZMod n : forall p | n, p nmid k(n-k)+1}` (Closing `5 <= |S(n)|` End-to-End!).**
Recall in ProofGen we have ALREADY **Lean-verified**:
- `no_zero_with_survFactor_le_nine`: `forall n > 0, a n = 0 -> n notin {1, 6, 30, 54} -> 10 <= survFactor n`
- `surv_half_card_eq`: `|S(n)| = (N_n - 1 + 1_{4 | n}) / 2` (exact symmetry relation!)
- `survFactor n := (if 2 | n then 2^(v_2(n) - 1) else 1) * prod_{p | n, p odd} p^(v_p(n) - 1) * (p - 2)`.
Now write out the **complete, gap-free proof** linking `survFactor n` to `N_n := #{k in ZMod n : forall p | n, p nmid k(n-k)+1}`:
1. **Prime-power count lemma:** Fix a prime `p | n` with `e = v_p(n) >= 1`. Show that for `k in ZMod (p^e)`, `p | k(n - k) + 1  <==>  (k mod p)^2 == 1 (mod p)` (since `p | n`).
   - For `p = 2`: `k^2 == 1 (mod 2) <==> k == 1 (mod 2)`, so the surviving `k in ZMod (2^e)` are the `2^{e-1}` **even** residues!
   - For odd `p >= 3`: `k^2 == 1 (mod p) <==> k == +-1 (mod p)` (two DISTINCT classes since `p >= 3`), so the surviving `k in ZMod (p^e)` are the `p^{e-1} * (p - 2)` residues not `== +-1 (mod p)`!
2. **CRT bijection:** Prove that `ZMod n ≃ ∏_{p | n} ZMod (p^{v_p(n)})` preserves the predicate `forall p | n, p nmid (1 - k^2)` exactly, hence `N_n = survFactor n` for ALL `n >= 1`!
3. **Final corollary:** Chain with `no_zero_with_survFactor_le_nine` and `surv_half_card_eq` to prove:
   - For ALL `n > 0`: `a n = 0 ∧ n ∉ {1, 6, 30, 54} → 10 ≤ N_n → 5 ≤ |S(n)|`!
   - Check the exact edge case `4 ∣ n` vs `4 ∤ n`: for `N_n = 10`, `(10 - 1 + 1)/2 = 5` (if `4 ∣ n`) and `(10 - 1)/2 = 4` (WAIT!! **CHECK `4 ∤ n` WITH `N_n = 10`!!** Can `N_n = 10` occur with `4 ∤ n`?! `10 = 2 * 5`, and `2 | survFactor n` requires `4 | n` since `2^{v_2 - 1}` is even iff `v_2 >= 2`, OR some odd `p | n` has `p - 2` even — wait `p - 2` is ODD for all odd `p`, and `p^{e-1}` is ODD! **SO `survFactor n` IS EVEN IFF `4 ∣ n`!!** Therefore `N_n = 10` implies `4 ∣ n`, giving `|S(n)| = (10 - 1 + 1)/2 = 5`, and if `4 ∤ n`, `N_n` is ODD so `N_n >= 11`, giving `|S(n)| = (11 - 1)/2 = 5`!! **BOOM — `5 ≤ |S(n)|` holds in BOTH cases!!**)
Verify every detail! End with a 3-line summary.