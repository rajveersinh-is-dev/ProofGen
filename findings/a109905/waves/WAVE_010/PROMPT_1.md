Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, ORIGINAL Markdown research report for Project A109905 Wave 10 Agent 1:
**Average Variance / Circle-Method / Shifted-Prime Divisor-Pair Attack for Density 1 - o(1)!**
Recall the Lean-verified exact equivalence:
  a(n) > 0  <=>  exists p prime, u, v >= 1 with u + v = n and u * v = p - 1.
Equivalently, n is in the image set A = {u + v : u, v >= 1, u*v + 1 is prime}.
Waves 1-9 proved unconditionally #{n <= X : a(n) > 0} >= (1/4 - o(1)) X (Theorem PD-1D-BV) by fixing k = P_r# * m <= (log X)^2.
NOW TRY A COMPLETELY NEW 3-VARIABLE ATTACK (summing over u, v, AND n <= X!):
Let W(n) = #{(u, v) : 1 <= u <= v, u + v = n, u*v + 1 prime} (or weighted by Lambda(u*v + 1)).
1. Compute the exact heuristic first moment sum_{n <= X} W(n) = sum_{u+v <= X, u<=v} 1_{uv+1 prime} ~ X^2 / (4 log X) (verify exact constant via hyperbolic region u*v <= X^2/4 and PNT!).
2. Consider the Cauchy-Schwarz / variance bound:
     #{n <= X : W(n) > 0} >= (sum_{n<=X} W(n))^2 / sum_{n<=X} W(n)^2,
   where sum_{n<=X} W(n)^2 = #{(u1,v1,u2,v2) : u1+v1 = u2+v2 <= X, u1*v1+1 & u2*v2+1 both prime}.
   Notice the key structural change: fixing u1, u2 (or fixing delta = u2 - u1 = v1 - v2), we get TWO linear forms in n (or in v1)!
   Can we get an ASYMPTOTIC (not just 4x upper bound!) on sum_{n<=X} W(n)^2 — OR on a truncated sum with u in [1, U] where U = X^{alpha}?
   Check carefully: for u1, u2 <= U, when you sum over u1, u2 AND n <= X, you are averaging the twin-prime correlation over |b| <= U^3!
   Does **Bombieri-Vinogradov / Barban-Davenport-Halberstam / Large Sieve / dispersion / circle method (Hardy-Littlewood)** give an asymptotic for sum_{n<=X} W_U(n)^2 (giving density 1 - o(1)!!), OR does the parity barrier kill even the 3-variable average?
3. Check the exact diagonal/off-diagonal ratio for U = (log X)^2 vs U = X^{eps} vs U = X/2! (Specifically: in the average over n <= X, can you apply **circle method** to sum_{p1,p2} 1_{u1+v1 = u2+v2} where u1*v1 = p1-1, u2*v2 = p2-1?)
End with a 3-line summary.