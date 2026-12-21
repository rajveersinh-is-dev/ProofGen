Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write the final, publication-grade, error-free Markdown proof of **Theorem PD-1D-BV** for Project A109905 Wave 8 Agent 1:
  liminf_{X -> inf} #{n <= X : a(n) > 0} / X >= 1/4 = 25.0%  (unconditionally, for ALL n <= X, even and odd!).
Fix these two exact Wave 7 audit items:
1. In the prime sequence p = P_n(k_1) == 1 (mod k_1) with q nmid k_1, p already avoids 0 (mod q), so the true density of bad classes for a*p + b == 0 (mod q) is rho(q) = 1/(q - 1) (when q nmid a and q nmid b), NOT 1/q! Verify that (1 - 1/(q-1))/(1 - 1/q) = q(q-2)/(q-1)^2 = S_q(k_1, k_2) identically! (And when q | a or q | b with q nmid k_1, rho(q) = 0, giving q/(q-1) = S_q(k_1, k_2) identically!)
2. In the Bombieri-Vinogradov Cauchy-Schwarz remainder, the upper endpoint is Y = k_1 X <= K X <= X (log X)^2, so summing over M^2 <= (log X)^4 pairs multiplies the remainder by M^2 * K <= (log X)^6!
   Write out the exact exponent check picking A = 28 and B = B_0(28) + 2 so that M^2 * R <= O(X (log X)^{6 + (11 - 28)/2}) = O(X / (log X)^{5/2}) = o(X)!
3. Cite Lean-verified backbones: paley_zygmund_card_biUnion_ge, linear_form_elim, gcd_linear_form_elim, totient_primorial_mul_split, pair_density_E_lt_nat.
4. Check the exact diagonal/off-diagonal assembly (factor 2 cancels 1/2 from unordered pairs, diagonal is O(X log X) = o(X (log X)^2)), the q | k_1, q nmid k_2 tail product (1 + 1/(q(q-1)), tail -> 1 as r -> inf), and the small-value term O(z M^2) = o(X).
5. Explicitly list every classical theorem invoked (Siegel-Walfisz, Bombieri-Vinogradov, Halberstam-Richert Thm 3.11) and confirm whether ANY hypothesis fails.
End with a 3-line summary.