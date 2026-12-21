Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown report for Project A109905 Wave 9 Agent 2:
**Explicit 1-Step Buchstab Upper Bound Beyond 4 (Can BV-Only Push Global Density Past 25.0%?).**
Recall Theorem PD-1D-BV proves liminf #{n <= X : a(n) > 0}/X >= 1/4 = 25.0% unconditionally using 1D Selberg + BV on
  A = {a p + b : p <= k_1 X, p == 1 (mod k_1)}
with z = X^{1/4}/(log X)^{B/2}, D = X^{1/2}/(log X)^B, giving |A_{m_1} cap A_{m_2}| <= (4 + o(1)) S'(k_1, k_2) X / (log X)^2.
NOW TRY TO BEAT 4 USING *ONLY* STANDARD BOMBIERI-VINOGRADOV (NO BFI, NO unverified citations!):
1. Recall the exact 1-step Buchstab identity for 2 < z_1 < z_2 = X^{1/2}:
     S(A, P, z_2) = S(A, P, z_1) - sum_{z_1 <= q < z_2} S(A_q, P, q).
   Here S(A, P, z_1) is bounded ABOVE by linear sieve F(s_1) (s_1 = log D / log z_1), and S(A_q, P, q) is bounded BELOW by linear sieve f(s_q) (s_q = log(D/q) / log q)!
2. Plug in the exact classical 1D linear sieve formulas (kappa = 1, Iwaniec-Kowalski Theorem 11.12):
   - F(s) = 2 e^gamma / s  for 1 <= s <= 3,
   - f(s) = 2 e^gamma log(s - 1) / s  for 2 <= s <= 4!
   Check s_1 = 3 (z_1 = D^{1/3}): gives 4 / log X (exact tie with Selberg at s = 2!).
   Check s_1 = 4 (z_1 = D^{1/4}): F(4) = (2 e^gamma / 4)(1 + int_2^3 log(t-1)/t dt) minus int_{1/4}^{1/3} f(1/u - 1) du / u^2 — does switching to F(4) minus the f-integral beat 4, OR does 4 = 2/theta (theta = 1/2) equal the linear-sieve infimum with BV alone?
3. Check the exact role of Chen's switching (q_1 q_2 = a p + b, using ONLY BV level 1/2, NO BFI!) for getting Chen's 1978 constant 7.8342 C_2 (= 3.9171 * S -> 25.5%!). Verify this mechanism honestly.
End with a 3-line summary.