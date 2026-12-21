Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete, zero-`sorry`, zero-`native_decide` Lean 4 blueprints (Mathlib v4.36.0) for:
1. **`gcd_P_shift_dvd`**: exact resultant divisibility theorem (Wave 27 A1)!
   `∀ {N k d : ℕ}, k + d ≤ N → Nat.gcd (P N k) (P N (k + d)) ∣ d ^ 2 * (N ^ 2 + 4 - d ^ 2)`
   (Note: handle `d^2 ≤ N^2 + 4` explicitly, OR state in `ℤ`: `∀ {N k d : ℕ}, k + d ≤ N → (Nat.gcd (P N k) (P N (k + d)) : ℤ) ∣ (d : ℤ) ^ 2 * ((N : ℤ) ^ 2 + 4 - (d : ℤ) ^ 2)` — cleaner, zero truncated-subtraction edge case at `d > N`!!).
   Also state the gorgeous corollary **`coprime_P_add_two_of_even_survivor`**:
   `∀ {N k : ℕ}, Even N → k + 2 ≤ N → Nat.Coprime (P N k) N → Nat.Coprime (P N k) (P N (k + 2))`!
   (Wait: check `2 ∤ P N k` from `Nat.Coprime (P N k) N` and `Even N`! Then `gcd(P N k, P N (k+2))` divides `4 * N^2` and is coprime to `2` AND to `N`, hence `= 1`!!)
2. **`odd_P_of_odd_n`**: `∀ {N k : ℕ}, Odd N → k ≤ N → Odd (P N k)`.
3. **`squarefree_of_card_S_eq_zero`**: using our Lean-verified `card_S_lift_of_rad`:
   `∀ {n : ℕ}, 2 ≤ n → ((Finset.Icc 1 (n / 2)).filter fun k => ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k).card = 0 → Squarefree n`!
   (Proof check: from `card_S_lift_of_rad`, `q = n / rad n` satisfies `q / 2 = 0` if `4 ∣ n` — impossible since `4 ∣ n ⇒ q` even `≥ 2`! — and `(q - 1) / 2 = 0` if `¬ 4 ∣ n`, with `q` odd so `q = 1`, hence `n = rad n`, which is squarefree!)
End with a 3-line summary.