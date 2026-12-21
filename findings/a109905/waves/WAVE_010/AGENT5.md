A109905 blueprints (Mathlib v4.36.0).

```lean
import Mathlib

namespace A109905

theorem shifted_prime_centered_iff
    {n p u v : Nat} (hu : 1 ≤ u) (huv : u ≤ v) (hp : 1 ≤ p) :
    (u + v = n ∧ u * v = p - 1) ↔
      (u + v = n ∧ 4 * p = n ^ 2 + 4 - (v - u) ^ 2) := by
  constructor
  · rintro ⟨hn, hmul⟩
    have hp_eq : p = u * v + 1 := by omega
    have hdiff : (v - u) ^ 2 + 4 * (u * v) = (u + v) ^ 2 := by
      nlinarith [Nat.sub_add_cancel huv]
    have hsub : (u + v) ^ 2 + 4 - (v - u) ^ 2 = 4 * (u * v) + 4 := by
      omega
    refine ⟨hn, ?_⟩
    rw [hp_eq, hn, hsub]
    ring
  · rintro ⟨hn, hfour⟩
    have hdiff : (v - u) ^ 2 + 4 * (u * v) = (u + v) ^ 2 := by
      nlinarith [Nat.sub_add_cancel huv]
    have hsub : (u + v) ^ 2 + 4 - (v - u) ^ 2 = 4 * (u * v) + 4 := by
      omega
    rw [hn, hsub] at hfour
    have hp_eq : p = u * v + 1 := by omega
    refine ⟨hn, ?_⟩
    omega

theorem brun_s0_bound_rational {e_val : ℚ}
    (he : (41 : ℚ) / 32 ≤ e_val) :
    (2 * 2 - 1 : ℚ) + 2 / (e_val - 1) < 11 := by
  have he' : (9 : ℚ) / 32 ≤ e_val - 1 := by linarith
  have hpos : (0 : ℚ) < e_val - 1 := by linarith
  have hle : 2 / (e_val - 1) ≤ 2 / ((9 : ℚ) / 32) := by
    gcongr
    · norm_num
    · linarith
  have hcalc : (3 : ℚ) + 2 / ((9 : ℚ) / 32) = (91 : ℚ) / 9 := by
    norm_num
  calc
    (2 * 2 - 1 : ℚ) + 2 / (e_val - 1)
        = 3 + 2 / (e_val - 1) := by norm_num
    _ ≤ 3 + 2 / ((9 : ℚ) / 32) := by linarith
    _ = (91 : ℚ) / 9 := hcalc
    _ < 11 := by norm_num

theorem tau_eq_two_pow_card_primeFactors_of_squarefree
    {d : Nat} (hd : Squarefree d) :
    (Nat.divisors d).card = 2 ^ d.primeFactors.card := by
  classical
  rw [Nat.card_divisors]
  have hfac : ∀ p ∈ d.primeFactors, d.factorization p = 1 := by
    intro p hp
    exact Nat.factorization_eq_one_of_squarefree hd
      (Nat.mem_primeFactors.mp hp).1
  simp [hfac]

theorem Q_disjoint_partition (N : Nat) (Q : Finset Nat) :
    let Q_in := Q.filter (· ∣ N)
    let Q_ram := Q.filter (fun q => q ∣ N ^ 2 + 4 ∧ ¬ q ∣ N)
    let Q_out := Q.filter (fun q => ¬ q ∣ N ∧ ¬ q ∣ N ^ 2 + 4)
    Disjoint Q_in Q_ram ∧ Disjoint Q_in Q_out ∧
      Disjoint Q_ram Q_out ∧ Q_in ∪ (Q_ram ∪ Q_out) = Q := by
  classical
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_filter] at hq hq'
    exact hq'.2.2 hq.2
  · rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_filter] at hq hq'
    exact hq'.2.1 hq.2
  · rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_filter] at hq hq'
    exact hq'.2.2 hq.2.1
  · ext q
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h | h)
      · exact h.1
      · exact h.1
      · exact h.1
    · intro hq
      by_cases h1 : q ∣ N
      · exact Or.inl ⟨hq, h1⟩
      · by_cases h2 : q ∣ N ^ 2 + 4
        · exact Or.inr (Or.inl ⟨hq, h2, h1⟩)
        · exact Or.inr (Or.inr ⟨hq, h1, h2⟩)

variable {P : Nat → Nat → Nat}

theorem P_two_mul_three_pow_four_mul_le
    {b k : Nat} (hb : 1 ≤ b) (hk1 : 1 ≤ k) (hk3 : k ≤ 3 ^ b)
    (hP : P (2 * 3 ^ b) k ≤ 9 ^ b + 1) :
    4 * P (2 * 3 ^ b) k ≤ 4 * 9 ^ b + 4 := by
  nlinarith

end A109905
```

Summary
1. Items 1–2 are closed by arithmetic: the Nat identity `(v-u)^2 + 4uv = (u+v)^2`, then `omega`/`ring`; the rational bound uses `41/32 = 1 + 1/4 + (1/4)^2/2` and no `Real.exp`.
2. Items 3–4 use Mathlib’s squarefree divisor count and a `by_cases` partition of `Q` by the two divisibility predicates.
3. Item 5 is the A109905 `P` interface: once `P (2*3^b) k ≤ 9^b + 1` is supplied, `nlinarith` gives the stated `4 * P ... ≤ 4 * 9^b + 4`.