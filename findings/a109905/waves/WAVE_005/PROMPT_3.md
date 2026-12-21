Do NOT call any tools. Write a sharp, rigorous Markdown report (550-800 words) for Project A109905 Wave 5 Agent 3 (Can Paley-Zygmund Density Be Pushed Past 1/8 = 12.5%?).
We just proved (Wave 4 + Wave 5 Agent 1):
- General n: liminf #{n <= X : a(n) > 0} / X >= 1 / (8 * Var(S)) ~ 8.84%!
- n = 6m: >= 11.44%!
- n = P_r# * m (as r -> inf): -> 1/8 = 12.5%!
NOW INVESTIGATE:
1. Where does the factor 8 come from? From 2D Selberg upper bound (8 + eps) * S(k1, k2) * X / (log X)^2 using sifting level z = X^{1/2-eps} (D = X^{1-2eps}).
2. Can the constant 8 be improved UNCONDITIONALLY on average over k1 < k2 <= K (using Bombieri-Vinogradov level of distribution, or weighted/bilinear sieves, or Maynard-type weights, or Chen/Iwaniec switching)?
   - Careful! Recall twin primes: Selberg gives 8, Bombieri-Vinogradov + Chen/Pan/Iwaniec/Wu gives ~3.3996 * 2 C_2 (i.e., ~6.80? No, Wu 2004 gives 6.8325 * C_2 = 3.416 * (2 C_2) for twin primes! So 8 -> ~3.42, which would push 1/8 = 12.5% to 1/3.42 ~ 29%!!).
   - Check specifically whether Wu/Bombieri-Davenport/Chen's improved 2D upper-bound sieve constant applies uniformly to k1*n + 1 - k1^2 and k2*n + 1 - k2^2 when k1, k2 <= (log X)^2!
3. What about replacing K = (log X)^2 by K = X^{1/4 - eps} using Bombieri-Vinogradov for the first moment (if we shift to a common upper endpoint)? Does increasing K past (log X)^2 improve the Paley-Zygmund ratio? (NO, because K already cancelled out once K >> log X! Explain why!)
4. What is the exact gap between unconditional density c_0 ~ 8.84% (or ~20% with Chen/Wu) and 1 - o(1) (almost all n)? Be completely honest about the barrier. End with a 3-line summary.