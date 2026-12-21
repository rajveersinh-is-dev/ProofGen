Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO sorry, NO native_decide) for:
1. shifted_prime_centered_iff (3-variable equivalence for Wave 10 Agent 1!):
   for n, p, u, v : Nat with 1 <= u, u <= v, 1 <= p:
   (u + v = n ∧ u * v = p - 1) ↔ (u + v = n ∧ 4 * p = n ^ 2 + 4 - (v - u) ^ 2).
2. brun_s0_bound_rational (exact rational upper bound backing Theorem J2-Brun, b = 2, delta = 1/4!):
   Using the exact rational lower bound 1 + 1/4 + (1/4)^2 / 2 = 41/32 <= exp(1/4) (wait: just state it cleanly in Q for any e_val : Q with 41/32 <= e_val!):
   for e_val : Q with (41 : Q) / 32 <= e_val,
   (2 * 2 - 1 : Q) + 2 / (e_val - 1) < 11!
   (Check: 3 + 2 / (9/32) = 3 + 64/9 = 91/9 = 10.111... < 11!! Pure rational arithmetic, ZERO Real.exp!)
3. tau_eq_two_pow_card_primeFactors_of_squarefree (backing Flag 2 of Theorem J2-Brun!):
   for d : Nat with Squarefree d, (Nat.divisors d).card = 2 ^ d.primeFactors.card.
4. Q_disjoint_partition: for N : Nat and Q : Finset Nat, the three subsets
   Q_in = Q.filter (· ∣ N),
   Q_ram = Q.filter (fun q => q ∣ N^2 + 4 ∧ ¬ q ∣ N),
   Q_out = Q.filter (fun q => ¬ q ∣ N ∧ ¬ q ∣ N^2 + 4)
   are pairwise disjoint and their union equals Q!
5. P_two_mul_three_pow_four_mul_le: for b >= 1 and 1 <= k <= 3^b,
   4 * P (2 * 3 ^ b) k <= 4 * 9 ^ b + 4.
Conclude with a 3-line summary.