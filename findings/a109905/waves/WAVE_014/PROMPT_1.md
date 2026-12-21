Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a complete, sharp Markdown proof for Project A109905 Wave 14 Agent 1:
**Exact Weighted Multi-Block Brun Error Bound (Connecting All Verified Lean 4 Pieces!).**
In ProofGen we have ALREADY **Lean-verified** (zero `sorry`, standard axioms only):
- `brun_multi_block_mobius_le`
- `brun_weighted_single_block_bounds` (`0 <= T_K(R) <= e_K(R)`)
- `brun_esym_le_pow_div_fact` (`K! * e_K(R) <= (sum_{q in R} p q)^K`)
- `brun_s0_bound_rational` (`s_0 <= 91/9 < 11`), `tau_eq_two_pow_card_primeFactors_of_squarefree`, `interval_block_rem_abs_le`.
Now write out with TOTAL precision the exact Lean-ready proof of the **single connecting theorem** `brun_weighted_multi_block_error_le`:
For pairwise disjoint finite sets `P : Fin J -> Finset alpha`, weights `p : alpha -> Q` with `0 <= p q <= 1`, `b >= 1`, `t j = 2*b - 1 + 2*j`, `T j = t j + 1 = 2*b + 2*j`, `X j = sum_{q in P j} p q`, `S j = sum_{i <= j} X i`, `V_gt j = prod_{i > j} prod_{q in P i} (1 - p q)`:
1. Prove the exact first-failure identity:
     `prod_{q in U} (1 - p q) - sum_{T subset U, chi^-(T)} (-1)^{|T|} w(T) = sum_{j : Fin J} V_gt j * sum_{A in goodLt j} (-1)^{|A| + K(A)} w(A) * T_K(P j)`
   and confirm the exact sign `(-1)^{|A| + K(A)} = (-1)^{2b + 2j} = +1`!
2. Using `0 <= T_K(P j) <= e_K(P j) <= X_j^{K(A)} / K(A)!` (already Lean-verified!), prove:
     `0 <= LHS <= sum_{j : Fin J} V_gt j * (sum_{A in goodLt j} w(A) * X_j^{T j - |A|} / (T j - |A|)!)`.
3. Using the Cauchy-product step `sum_{A in goodLt j} w(A) * X_j^{T j - |A|} / (T j - |A|)! <= sum_{m=0}^{T j} e_m(P_{<j}) * X_j^{T j - m} / (T j - m)! <= S_j^{T j} / T j!`, prove:
     `0 <= prod_{q in U} (1 - p q) - sum_{chi^-(T)} (-1)^{|T|} w(T) <= sum_{j : Fin J} V_gt j * (S_j^{T j} / T j!)`!
4. Note the exact subtlety: `e_m(P_{<j})` uses `A subset P_{<j}` with `|A| = m`, and `K(A) = T j - m` has `m <= t_{j-1} = T j - 2 <= T j`, so NO term is dropped incorrectly and every single inequality is exact!
End with a 3-line summary.