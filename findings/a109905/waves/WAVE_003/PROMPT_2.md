Do NOT call any tools. Write a rigorous, self-contained Markdown report (700-1000 words) for Project A109905 Wave 3 Agent 2 (Generalized 2-Class Jacobsthal Bound g_2(M; A) & Horn I).
Problem: P_n(k) = k(n-k)+1. Recall Wave 2 established:
- Any prime covering set Q of [1, floor(N/2)] satisfies N/2 < prod_{q in Q} q = lcm(Q) (Lean-verified).
- Horn I: if every q in Q divides N, then r = |Q| <= log_2 N.
- Kanold 3^r gives 3^{log_2 N} = N^{log_2 3} ~ N^{1.585} >> N (useless for Horn I!).
- We need an UNCONDITIONAL polynomial bound g_2(M; A) << r^C (where g_2(M; A) = max gap between consecutive integers e with gcd(e^2 - A, M) = 1, r = omega(M), M odd squarefree).
Investigate rigorously:
1. Can an ELEMENTARY Selberg/Brun upper-bound sieve + averaging (Iwaniec 1978 shifted-sieve method!) prove g_2(M; A) << (r log r)^2 or g_2(M; A) << r^C unconditionally for an explicit C? Give the EXACT step-by-step sieve argument, checking every error term and modulus range (especially whether dimension kappa = 2 introduces an extra log r factor or changes the exponent!).
2. If g_2(M; A) <= C_0 * r^C holds unconditionally, derive the EXACT consequence for Horn I (an explicit threshold N_0 above which NO zero N can have all covering primes dividing N!) AND the exact polynomial lower bound max Q >> N^{1/C} for EVERY zero N > 54!
3. Explicitly flag every step that is PROVED vs requires an external citation (e.g. Iwaniec 1978 / Rosser-Iwaniec beta-sieve theorem — state exact hypotheses and do NOT invent unverified arXiv IDs!).
4. Check the special case where M is a product of primes all <= y (e.g., M = P_r#): what is the sharpest unconditional bound on g_2(P_r#; A)? Finish with a 3-line summary.