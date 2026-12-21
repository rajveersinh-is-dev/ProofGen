Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown report for Project A109905 Wave 10 Agent 2:
**Maynard-Tao (2015) Weights on the Linear Tuple L_m(n) = Q_r m n + 1 - (Q_r m)^2 (Correction of Wave 6 Agent 2!).**
CRITICAL CORRECTION: Wave 6 Agent 2 wrongly dismissed Maynard-Tao saying "A109905 is quadratic, not linear"!
In fact, for fixed r >= 1, Q_r = P_r#, and fixed M >= 1, the finite family
  H_M = {L_m(n) = (Q_r m) n + (1 - (Q_r m)^2) : 1 <= m <= M}
IS a finite family of **DISTINCT, LINEAR, ADMISSIBLE** forms in n (every p <= p_r divides NO L_m(n), and for p > p_r the local root count is at most min(M, p-1) — wait, check admissibility for p <= M! Pick a subset of m in (M, 2M] that avoids 0 mod p for all p <= M, e.g., m coprime to P_s#!).
1. State Maynard's (2015) theorem accurately for an admissible k-tuple of linear forms L_1(n), ..., L_k(n) with BV level theta = 1/2:
     sum_{X <= n < 2X} (sum_{i=1}^k 1_{L_i(n) prime} - rho) w_n^2 > 0
   whenever rho < (theta / 2) * log k (for large k; i.e., rho < (1/4) log k!).
2. Apply this with rho = 1 (forcing at least 1 prime? Wait: for rho = 1, we just need k large enough that (1/4) log k > 1, i.e., k >= 55 -> actually with Maynard's exact M_k, M_k > 1 for k = 2 already — wait, k = 1 gives PNT!).
   Now compute rigorously what **LOWER BOUND ON DENSITY** #{n in [X, 2X) : exists i, L_i(n) prime} / X follows from Maynard's weighted inequality!
   Using Cauchy-Schwarz on S_1 = sum_{n in U} w_n^2 (or Hölder with S_2 = sum_{n in U} w_n^4):
   what is the exact scaling of (sum w_n^2)^2 / sum w_n^4 as k -> inf (for Selberg-Maynard weights w_n = sum_{d_i | L_i(n)} lambda_{d_1,...,d_k})?!
   BE COMPLETELY HONEST: does Maynard's weight beat **1/4 = 25.0%** unconditionally (for ANY fixed k or k -> inf)? Or does the extra factor (log R)^{...} from sum w_n^4 force the implied density to go to 0 as k -> inf (or stay < 1/4)?
3. Compare explicitly with **Theorem PD-1D-BV (25.0%)**: where does Maynard's weight lose vs win?
End with a 3-line summary.