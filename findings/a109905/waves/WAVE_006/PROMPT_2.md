Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Markdown report for Project A109905 Wave 6 Agent 2 (Shifted-Prime Factorizations u+v=n, uv=p-1 & Density Toward 1 - o(1)).
Recall Lean-verified equivalence a_pos_iff_exists_shifted_prime_factorization:
  a(n) > 0  <=>  exists p prime, u, v >= 1 with u + v = n and u * v = p - 1.
Address rigorously:
1. Contrast this with Ford's multiplication table theorem: here u + v = n (fixed sum) and p - 1 = u*v ranges up to n^2/4, so the average number of prime hits per n is ~ n/(2 log n) -> inf, NOT -> 0!
2. Survey the exact known unconditional theorems that could push density of {n <= X : a(n) > 0} beyond 1/8 = 12.5% toward 1 - o(1):
   - Maynard-Tao multidimensional sieve weights: if we apply Maynard weights to {L_1(n), ..., L_k(n)} with L_i(n) = k_i n + 1 - k_i^2 (admissible subset of k_i <= K!), Maynard proves infinitely many n have >= m primes among L_1(n), ..., L_k(n). Wait: does Maynard's weight give a BETTER lower bound than 1/8 (or even -> 1 as k -> inf?!) on #{n <= X : at least 1 of L_1(n), ..., L_k(n) is prime}?!
   STOP AND CHECK THAT: in Maynard (2015) with dimension k and fixed choice of tuple, Maynard proves
     sum_{n<=X} (sum_{i=1}^k 1_{L_i(n) prime} - rho) w_n^2 > 0
   for ANY rho < (1/4) log k (under BV level theta = 1/2)! Wait: that implies a positive proportion of n have >= m primes, NOT necessarily density -> 1 because w_n^2 concentrates on special n! Check explicitly whether Maynard's inequality can prove density -> 1, OR whether it only gives c_k X with c_k -> 0!
   - Higher moments / Turan / Bonferroni-type / Erdős-Wagstaff / Ford-Luca-Pomerance on divisors of p - 1.
   - Binary/ternary additive problems or Linnik/Matomaki-Radziwill-style ideas.
3. State honestly the exact theoretical obstacle between density c in (0, 1) and density 1 - o(1) (almost all n), and between almost all n and ALL n > 54.
End with a 3-line summary.