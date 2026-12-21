Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a crisp Lean 4 formalization & adversarial audit report for Project A109905 Wave 24 Agent 5:
**Blueprints for Three Clean Lean 4 Theorems (`a_pos_of_prime`, `richert_omega_bound_real`, `card_non_survivor_dvd_ge_z_le`).**
Currently `ProofGen.A109905` has **181** audited theorems (zero `sorry`, zero `native_decide`, zero long-line warnings, std axioms only).
1. **`a_pos_of_prime`**: `∀ {N : ℕ}, N.Prime → 0 < a N`.
   Check `N = 2` (`2 / 2 = 1`, `k = 1`, `P 2 1 = 2` prime!), `N ≥ 3` (`1 ≤ N / 2`, `k = 1`, `P N 1 = N` prime!). Give a 4-line zero-`sorry` Lean 4 proof using `a_pos_iff`. Also state corollary `no_zero_of_prime : ∀ {N : ℕ}, N.Prime → a N ≠ 0`.
2. **`richert_omega_bound_real`**: pure real-algebra heart of the Wave 23/24 uniform-in-`N` `P_r` theorem!
   Given any `L : List ℕ` (prime factorization of `v = P_N(k)` with multiplicity, `v = L.prod`, all `p ∈ L` satisfy `z ≤ (p : ℝ)`), `y M λ : ℝ` with `1 < y`, `0 < v`, `(v : ℝ) ≤ M`, and:
   `((L.filter (fun p => (p : ℝ) < y)).map (fun p => 1 - Real.log (p : ℝ) / Real.log y)).sum < λ`,
   prove: `(L.length : ℝ) < λ + Real.log M / Real.log y`!
   (Proof outline: split `L` into `< y` and `≥ y`; for `p ≥ y`, `1 - log p / log y ≤ 0`; sum over ALL `p ∈ L` gives `L.length - (∑ log p) / log y = L.length - log (L.prod) / log y ≥ L.length - log M / log y`!)
3. **`card_non_survivor_dvd_ge_z_le`**: formalizing Wave 24 Agent 1's `S(N)` cleanup!
   For any `N z : ℕ` (`1 ≤ N`, `2 ≤ z`), let `Q := N.primeFactors.filter (fun p => z ≤ p)`.
   Prove: `z ^ Q.card ≤ N` (since `∏_{p ∈ Q} p ∣ N` and each `p ≥ z`!) AND
   `((Finset.Icc 1 (N / 2)).filter (fun k => ∃ p ∈ Q, p ∣ P N k)).card ≤ Q.card * (N / z + 2)` (using our already verified `card_dvd_P_le_interval_bound` in `Covering.lean`!).
End with a 3-line summary.