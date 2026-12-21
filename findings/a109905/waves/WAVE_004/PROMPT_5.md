Do NOT call any tools. Provide clean, complete, Mathlib-v4.36.0-compatible Lean 4 proofs (NO sorry, NO native_decide, NO custom axioms) for Project A109905 Wave 4 Agent 5 (strictly OEIS A109905!).
Target theorems (in namespace ProofGen.A109905, importing ProofGen.A109905.Main):
1. bonferroni_card_biUnion_ge: for any finite set s : Finset alpha and family A : alpha -> Finset beta (DecidableEq),
     (∑ k ∈ s, (A k).card : ℤ) - (∑ p ∈ (s.offDiag.filter fun p => p.1 < p.2), (A p.1 ∩ A p.2).card : ℤ)
       ≤ ((s.biUnion A).card : ℤ)
   (use Finset.induction_on on s with exact inclusion-exclusion step!).
2. P_odd_eq_sub_mul_succ: for t k : ℕ with k ≤ t,
     P (2 * t + 1) k + (t - k) * (t + 1 - k) = t * (t + 1) + 1.
3. horn_one_two_pow_card_le: for N : ℕ (1 ≤ N) and Q : Finset ℕ with (∀ q ∈ Q, q.Prime ∧ q ∣ N),
     2 ^ Q.card ≤ N.
4. a_pos_of_five_mul_sub_twenty_four_prime: n ≥ 10 → (5 * n - 24).Prime → 0 < a n.
5. det_pair_six_mul: for j1 j2 : ℤ,
     (36 * j1) * (1 - 36 * j2 ^ 2) - (36 * j2) * (1 - 36 * j1 ^ 2) = 36 * (j1 - j2) * (1 + 36 * j1 * j2).
6. coprime_thirty_six_mul_sq_sub_one: for j : ℕ with 1 ≤ j, Nat.Coprime (36 * j) ((36 * j) ^ 2 - 1).
Conclude with a 3-line summary.