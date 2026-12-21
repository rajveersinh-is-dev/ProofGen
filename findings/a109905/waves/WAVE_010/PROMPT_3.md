Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a complete, FROM-SCRATCH, zero-black-box Markdown proof of **Theorem J2-Brun** for Project A109905 Wave 10 Agent 3:
**Self-Contained Elementary Derivation of the Brun Combinatorial Sieve Inequality (Resolving Wave 9 Agent 1's Two Flags!).**
Recall Wave 9 Agent 1 flagged two items in our proof of g_2(M; A) <= K r^{11} (log r)^{14}:
- Flag 1: derive the exact main-term lower-bound error E_-(b, delta) from FIRST PRINCIPLES (no unverified display citation to "HR eq (2.1.11)")!
- Flag 2: prove explicitly the exact remainder bound |r_d| <= 2^{nu(d)} (NOT 4^{nu(d)}!), where nu(d) = #{distinct primes q | d} = omega_{ordinary}(d)!
Write out both proofs with total precision:
1. **Exact remainder bound (Flag 2):** For odd squarefree M, A in Z, and an interval I of L consecutive integers, let A_d = #{e in I : d | A - e^2} for odd squarefree d | M.
   By CRT and S_two_class_density_le (Lean-verified!), the number of solutions to e^2 == A (mod d) is rho(d) = prod_{q | d} rho(q) where rho(q) in {0, 1, 2}.
   Write L = m*d + rem (0 <= rem < d). In each complete block of length d, exactly rho(d) integers satisfy d | A - e^2; in the partial block of length rem, between 0 and rho(d) satisfy it!
   Therefore A_d = (rho(d)/d) L + r_d with **|r_d| <= rho(d) <= 2^{nu(d)}**!
   Hence sum_{d <= D, d | P(z)} |r_d| <= sum_{d <= D} 2^{nu(d)} <= sum_{d <= D} tau(d) = D log D + O(D) (in fact <= D (log D + 1)!!).
   Wait — verify that! For squarefree d, 2^{nu(d)} = tau(d) identically! Zero ambiguity!
2. **From-scratch Brun combinatorial sieve lower-bound inequality (Flag 1):**
   Let P_1, ..., P_J be disjoint sets of primes covering P(z) with sum_{q in P_j} rho(q)/q <= 2*delta + eps, and define for each d = d_1...d_J (d_j | P_j):
     chi^-(d) = 1 iff for all j = 1..J, sum_{i=1}^j nu(d_i) <= t_j, where t_j = 2*b - 1 + 2*(j - 1).
   Prove directly from the exact Möbius identity
     1_{gcd(n, P(z)) = 1} >= sum_{d | gcd(n, P(z))} mu(d) chi^-(d)
   (check the sign! By induction on J, the first failing j has odd total sum t_j + 1 = 2b + 2(j-1) = EVEN! Prove that the partial sum over d with first failing index j has positive contribution, so mu(d) chi^-(d) <= 1_{gcd=1}!)
   and bound the EXACT difference V(z) - sum_{d | P(z)} mu(d) chi^-(d) rho(d)/d by summing over the first failing index j = 1..J:
     <= sum_{j=1}^J (sum_{i=1}^j X_i)^{t_j + 1} / (t_j + 1)! * prod_{i=j+1}^J (1 + ...)
   Pin down the EXACT inequality with NO hidden constants or off-by-one errors, and verify at (b, delta) = (2, 0.25) (or (3, 0.25)) that E_- < 1/2!
End with a 3-line summary.