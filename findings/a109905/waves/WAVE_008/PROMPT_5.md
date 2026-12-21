Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a clean, complete Markdown report for Project A109905 Wave 8 Agent 5 (Lean 4 Code Blueprints — Mathlib v4.36.0, NO sorry, NO native_decide).
Provide complete, clean Lean 4 proofs for:
1. surv_nonempty_of_four_dvd: for any n >= 4 with 4 | n, the survivor set
   (Finset.Icc 1 (n / 2)).filter (fun k => ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k)
   is Nonempty! (Proof: 0 belongs to the full range-n survivor set S_all, so S_all.card >= 1; by surv_half_card_eq, 2 * S_half.card + 1 = S_all.card + 1 >= 2, hence S_half.card >= 1!)
2. legendre_split_of_dvd_P: for any odd prime q (with [Fact q.Prime], q ≠ 2), n, k : Nat with k <= n and ((n^2 + 4 : Nat) : ZMod q) ≠ 0,
   if q | P n k then legendreSym q ((n^2 + 4 : Nat) : Z) = 1!
   (Immediate from dvd_P_iff_zmod_sq and legendreSym.eq_one_iff'!)
3. a_zero_of_all_prime_dvd_lt: for n >= 2, if every k in Finset.Icc 1 (n / 2) has a prime divisor p of P n k with p < P n k, then a n = 0!
   (Immediate from a_eq_zero_iff and not_prime_of_dvd_of_lt!)
4. P_six_mul_four_mul_le: for m >= 1 and 1 <= j <= m / 2,
   4 * P (6 * m) (6 * j) <= 36 * m ^ 2 + 4.
   (Immediate from four_mul_P_le!)
5. even_n_g2_eq: for m >= 1 and k <= m,
   P (2 * m) (m - k) = m ^ 2 + 1 - k ^ 2 (in Nat, noting k ^ 2 <= m ^ 2 + 1!).
Conclude with a 3-line summary.