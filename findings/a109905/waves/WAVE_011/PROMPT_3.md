Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown report for Project A109905 Wave 11 Agent 3:
**Is 25.0% the Exact Ceiling of All Linear-Form BV Second-Moment Methods for A109905?**
We established unconditionally:
  liminf_{X -> inf} #{n <= X : a(n) > 0} / X >= 1/4 = 25.0%  (Theorem PD-1D-BV),
using the linear forms L_m(n) = Q_r m n + 1 - (Q_r m)^2 for 1 <= m <= M = floor((log X)^2 / Q_r).
Analyze rigorously whether ANY modification of the index set, weights, or residue classes can push this past 25.0% using ONLY BV (theta = 1/2) + Selberg upper bound:
1. **Optimal residue class r_0 mod Q_r for k:** Show that r_0 = 0 (i.e. Q_r | k) maximizes C_r and minimizes Var(S_r) over ALL residue classes mod Q_r! (Check p = 2 and odd p: if p nmid r_0, then P_n(k) = 0 mod p hits 1 class of n mod p instead of 0 classes, strictly lowering the 1st-moment factor at p from p/(p-1) to 1 + 1/(p(p-1))!)
2. **Non-uniform weights w_m on 1 <= m <= M:** Prove that once Q_r = P_r# is fixed and r -> inf, the 2nd-moment ratio
     (sum w_m E[1_{L_m prime}])^2 / (sum_{m1, m2} w_{m1} w_{m2} * 4 S'(k_1, k_2) / (log X)^2)
   is ALREADY bounded above by 1/4 * (1 + O(1/p_r)) for ALL nonnegative weight vectors w_m >= 0! (Because S'(k_1, k_2) >= 1 - O(1/p_r) uniformly for all pairs, so no weighting beats uniform w_m = 1!)
   WAIT — check if S'(k_1, k_2) can be < 1 for small pairs (e.g., k_1 = Q_r m_1, k_2 = Q_r m_2 with p | k_1 - k_2 or p | 1 + k_1 k_2 makes S_p = p/(p-1) > 1, NOT < 1!). For generic p > p_r, S_p = p(p-2)/(p-1)^2 = 1 - 1/(p-1)^2 < 1, whose product over ALL p > p_r converges to prod_{p > p_r} (1 - 1/(p-1)^2) -> 1!
3. **Restricting n to a parity or congruence class:** Can we prove a HIGHER density (e.g. > 25.0%) on n == 0 (mod 2) or n == 0 (mod 6) and combine disjoint classes? Check! Since Q_r | k already kills ALL p <= p_r for ALL n mod Q_r, restricting n to any class mod Q_r leaves the local factor unchanged — confirm!
4. **Conclusion:** State the exact structural theorem: **25.0% (= 1/4)** is the exact sharp limit of ALL weighted Paley-Zygmund linear-form methods under BV + 1D Selberg! To break 25.0% requires either (a) beating Selberg's 4 = 2/theta (Chen switching / BFI / EH), or (b) moving beyond Paley-Zygmund (higher moments / parity-breaking).
End with a 3-line summary.