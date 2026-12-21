Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a clean, complete Markdown report for Project A109905 Wave 7 Agent 5 (Lean 4 Code Blueprints — Mathlib v4.36.0, NO sorry, NO native_decide).
Provide complete, clean Lean 4 proofs for:
1. neg_recip_of_dvd_P: for q, n, k : Nat with k <= n and q | P n k,
   (k : ZMod q) * ((n - k : Nat) : ZMod q) = -1.
2. one_sub_two_div_eq: for p : Rat with p != 0 and p != 1,
   (1 - 2 / p : Rat) = (1 - 1 / p) ^ 2 * (1 - 1 / (p - 1) ^ 2).
3. pair_density_E_lt (Lean verification of strict monotonicity of global 1/4 and 1/8 limits!):
   for p : Rat with 3 <= p and z : Rat with 0 <= z,
   (1 + 1 / (p * (p - 1))) ^ 2 < 1 + (3 * p - z - 2) / (p * (p - 1) ^ 2)  (WAIT: check hypothesis! We need z <= 2, NOT 0 <= z!! Prove with hz : z <= 2!).
4. pair_density_E_lt_nat: specialize to p : Nat, 3 <= p, z : Nat, z <= 2.
5. surv_zero_small: prove using decide / norm_num that for n in {1, 2, 3, 6}, the survivor set
   (Finset.Icc 1 (n / 2)).filter (fun k => forall p in Finset.Icc 1 n, p.Prime -> p | n -> not p | P n k) = ∅,
   and for n in {4, 5, 12}, it is nonempty!
Conclude with a 3-line summary.