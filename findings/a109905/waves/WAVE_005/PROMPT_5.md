Do NOT call any tools. Write a clean, complete Markdown report (500-700 words) for Project A109905 Wave 5 Agent 5 (Lean 4 Code Blueprints — strictly OEIS A109905, Mathlib v4.36.0, NO sorry, NO native_decide).
Provide complete, clean Lean 4 proofs for:
1. paley_zygmund_card_biUnion_ge:
     (∑ k ∈ s, (A k).card : ℤ) ^ 2 ≤ ((s.biUnion A).card : ℤ) * ((∑ k ∈ s, (A k).card : ℤ) + 2 * (∑ p ∈ s.offDiag.filter (fun p => p.1 < p.2), (A p.1 ∩ A p.2).card : ℤ))
   (Hint: apply Cauchy-Schwarz ∑_{x ∈ U} f(x)^2 * |U| ≥ (∑_{x ∈ U} f(x))^2 where f(x) = #{k ∈ s : x ∈ A k}, and expand ∑ f(x)^2 = ∑ |A k| + 2 ∑_{k1<k2} |A k1 ∩ A k2|!).
2. Q_ram_prime_ge_five: for any prime q with q ∣ N^2 + 4 and ¬ q ∣ N, prove q % 4 = 1 and 5 ≤ q! (Use ZMod.exists_sq_eq_neg_one_iff and exclude q = 2, 3!)
3. horn_one_bis_bound: if every q ∈ Q_ram is prime, divides N^2 + 4, and does not divide N, then 5 ^ Q_ram.card ≤ N ^ 2 + 4!
4. S_two_class_density_le: for any odd prime p and A : ℤ,
     ((Finset.univ.filter (fun x : ZMod p => x ^ 2 = (A : ZMod p))).card) ≤ 2!
Conclude with a 3-line summary.