Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a clean, complete Markdown report for Project A109905 Wave 6 Agent 5 (Lean 4 Code Blueprints — Mathlib v4.36.0, NO sorry, NO native_decide).
Provide complete, clean Lean 4 proofs for:
1. linear_form_elim (exact identity enabling Bombieri-Davenport 8 -> 4!):
   theorem linear_form_elim (k₁ k₂ n : ℤ) :
     k₁ * (k₂ * (n - k₂) + 1) = k₂ * (k₁ * (n - k₁) + 1) + (k₁ - k₂) * (1 + k₁ * k₂)
2. gcd_linear_form_elim (exact gcd identity!):
   theorem gcd_linear_form_elim (k₁ k₂ : ℕ) :
     Nat.gcd k₂ (Int.natAbs ((k₁ - k₂ : ℤ) * (1 + (k₁ : ℤ) * (k₂ : ℤ)))) = Nat.gcd k₁ k₂
   (Hint: mod k₂, (k₁ - k₂)*(1 + k₁*k₂) == k₁ * 1 = k₁! Prove via Int.gcd / dvd_antisymm!)
3. dvd_P_iff_not_survivor_of_prime_dvd (exact characterization for S(n)!):
   For any prime p with p ∣ n and k ≤ n, p ∤ P n k ↔ (if p = 2 then Even k else k % p ≠ 1 ∧ k % p ≠ p - 1).
4. surv_half_card_eq (symmetry k ↔ n - k gives exact |S(n)| from surv_mod_n, or at least for odd n = 2m+1: 2 * |S(n)| + 1 = surv_mod_n!).
5. totient_primorial_mul_split (for global 1/8 theorem): if Nat.Coprime Q m, then (Q * m) / (Q * m).totient = ... expressed cleanly without division truncation as:
   (Q * m).totient = Q.totient * m.totient.
Conclude with a 3-line summary.