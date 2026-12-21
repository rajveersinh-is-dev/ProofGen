Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO `sorry`, NO `native_decide`) for:
1. `surv_card_prime_pow`: for any prime `p`, `e ≥ 1`, and `n` with `p ∣ n`, prove that the cardinality of `{k : ZMod (p ^ e) | ¬ (p : ZMod (p ^ e)) ∣ (k * (n - k) + 1)}` (or cleanly in `ℕ`: `((Finset.range (p ^ e)).filter (fun k => ¬ p ∣ (k * (n - k) + 1))).card`) equals `if p = 2 then 2 ^ (e - 1) else p ^ (e - 1) * (p - 2)`.
   (Simplify `p ∣ k * (n - k) + 1 ↔ p ∣ k ^ 2 - 1` or via `(k : ZMod p) ^ 2 = 1`! For `p = 2`: `k % 2 = 0`; for `p ≥ 3`: `k % p ≠ 1 ∧ k % p ≠ p - 1`, then lift from `range p` to `range (p ^ e)` via `k ↦ (k / p, k % p)`!)
2. `survFactor_eq_card_survivors`: using `Nat.chineseRemainder` / CRT induction over `n.primeFactors` (or `ZMod.prodEquivPi`!), prove `survFactor n = ((Finset.range n).filter (fun k => ∀ p ∈ n.primeFactors, ¬ p ∣ (k * (n - k) + 1))).card` (for `n ≥ 1`).
3. `two_mul_three_pow_odd_ram_five`: for all `t : ℕ`, prove:
   `5 ∣ (2 * 3 ^ (2 * t + 1)) ^ 2 + 4`
   and `73 ∣ (2 * 3 ^ (6 * t + 3)) ^ 2 + 4`!
   (Both are 2-line modular arithmetic proofs via `pow_succ` / `pow_mul` + `omega` or `ZMod`!)
4. `two_mul_three_pow_odd_ram_five_j`: for all `t j : ℕ` with `j ≤ 3 ^ (2 * t)`, prove:
   `5 ∣ P (2 * 3 ^ (2 * t + 1)) (6 * j) ↔ j % 5 = 3 ^ (2 * t) % 5` (Wait: verify `P_{2*3^{2t+1}}(6j) = 36 j (3^{2t} - j) + 1 == j(3^{2t} - j) + 1 == -(j - 3^{2t}/2)^2 (mod 5)` — since `2^{-1} == 3 (mod 5)`, check `t = 0: j = 3*1 = 3`; `t = 1: 3^2 = 9 == 4 (5), 3*4 = 12 == 2 (5)` — check `P_54(6*2) = P_54(12) = 12*42+1 = 505`, `5 | 505`!! **EXACT: `j % 5 = (3 * 3 ^ (2 * t)) % 5`!!**).
Conclude with a 3-line summary.