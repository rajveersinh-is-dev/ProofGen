Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO sorry, NO native_decide) for:
1. surv_nonempty_of_prime_ge_five: for any prime n >= 5, k = 2 lies in the survivor set
   (Finset.Icc 1 (n / 2)).filter (fun k => forall p in Finset.Icc 1 n, p.Prime -> p | n -> not p | P n k),
   hence S(n) is Nonempty!
2. a_pos_of_six_mul_prime_sub: for m >= 2, if 36 * (m - 1) + 1 is prime, then 0 < a (6 * m)!
3. surv_two_mod_four_nonempty_of_card_ge_three: for even n >= 2 with not 4 | n, if 3 <= S_all(n).card, then (S_half n).Nonempty.
4. selberg_bernoulli_factor_le: for any p : Rat with 2 <= p,
   (1 + 9 / (p - 1)) <= (1 + 1 / (p - 1)) ^ 9.
5. phi_mul_ge_mul_phi: for any a, b : Nat, a.totient * b.totient <= (a * b).totient.
Conclude with a 3-line summary.