import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# OEIS A182750 — Statement and Analytic Prime-Gap Hypotheses

OEIS A182750 defines:
`a(n) = the largest multiple of n with n digits and exactly n divisors; a(n) = 0 if no such number exists.`

Conjecture (Jon E. Schoenfield, Jun 01 2024):
`a(n) > 0 for all nonsquarefree n except for n = 4.`

This module states the exact formal definitions and the two classical explicit
prime-gap theorems used in the proof (as explicit `Prop` hypotheses rather than
custom axioms, to maintain zero-axiom integrity):
- `NaguraHypothesis`: Nagura (1952), for `x ≥ 25` there is a prime in `(x, 6x/5)`.
- `DusartHypothesis`: Dusart (2018, Prop. 6.8), for `x ≥ 396738` there is a prime in
  `(x, x (1 + 1 / (25 log² x))]`.
-/

namespace ProofGen.A182750

open Nat Real

/-- Predicate: `m` is an `n`-digit positive multiple of `n` with exactly `n` positive divisors. -/
def isValid (n m : ℕ) : Prop :=
  10 ^ (n - 1) ≤ m ∧ m < 10 ^ n ∧ n ∣ m ∧ m.divisors.card = n

/-- Finite set of all valid `n`-digit multiples of `n` with exactly `n` divisors. -/
noncomputable def validSet (n : ℕ) : Finset ℕ :=
  open Classical in
  (Finset.range (10 ^ n)).filter (fun m => isValid n m)

/-- `a n`: the largest `n`-digit multiple of `n` with exactly `n` divisors, or `0` if none exists. -/
noncomputable def a (n : ℕ) : ℕ :=
  open Classical in
  if h : (validSet n).Nonempty then (validSet n).max' h else 0

/-- `0 < a n` iff there exists an `n`-digit multiple of `n` with exactly `n` divisors. -/
theorem a_pos_iff (n : ℕ) : 0 < a n ↔ ∃ m : ℕ, isValid n m := by
  classical
  unfold a validSet
  constructor
  · intro hpos
    split_ifs at hpos with hne
    · obtain ⟨m, hm⟩ := hne
      exact ⟨m, (Finset.mem_filter.mp hm).2⟩
    · exact absurd hpos (lt_irrefl 0)
  · rintro ⟨m, hm⟩
    have hmem : m ∈ (Finset.range (10 ^ n)).filter (fun m => isValid n m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm.2.1, hm⟩
    have hne : ((Finset.range (10 ^ n)).filter (fun m => isValid n m)).Nonempty := ⟨m, hmem⟩
    rw [dif_pos hne]
    have hm_pos : 0 < m := lt_of_lt_of_le (Nat.pow_pos (by norm_num : 0 < 10)) hm.1
    exact lt_of_lt_of_le hm_pos (Finset.le_max' _ m hmem)

/-- Jon E. Schoenfield's conjecture (OEIS A182750, Jun 01 2024):
`a n > 0` for every nonsquarefree positive integer `n ≠ 4`. -/
def A182750Conjecture : Prop :=
  ∀ n : ℕ, 0 < n → ¬ Squarefree n → n ≠ 4 → 0 < a n

/-- Nagura's prime-gap theorem (1952): for every real `x ≥ 25`,
there exists a prime `p` with `x < p < (6/5) * x`. -/
def NaguraHypothesis : Prop :=
  ∀ x : ℝ, 25 ≤ x → ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) < (6 / 5 : ℝ) * x

/-- Dusart's explicit prime-gap theorem (2018, Prop. 6.8): for every real `x ≥ 396738`,
there exists a prime `p` with `x < p ≤ x * (1 + 1 / (25 * (log x)^2))`. -/
def DusartHypothesis : Prop :=
  ∀ x : ℝ, 396738 ≤ x →
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧
      (p : ℝ) ≤ x * (1 + 1 / (25 * (Real.log x) ^ 2))

/-- Every nonsquarefree positive integer `n` is divisible by `q ^ 2` for some prime `q`. -/
theorem exists_prime_sq_dvd_of_not_squarefree {n : ℕ} (hn : ¬ Squarefree n) :
    ∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ n := by
  by_contra hall
  push_neg at hall
  have hsq : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    exact hall p hp (by rwa [sq])
  exact hn hsq

/-- Every nonsquarefree positive integer `n ≠ 4` satisfies `8 ≤ n`. -/
theorem eight_le_of_not_squarefree_ne_four {n : ℕ} (hn0 : 0 < n)
    (hnsq : ¬ Squarefree n) (hn4 : n ≠ 4) : 8 ≤ n := by
  obtain ⟨q, hq, hq2⟩ := exists_prime_sq_dvd_of_not_squarefree hnsq
  have hq2_le : q ^ 2 ≤ n := Nat.le_of_dvd hn0 hq2
  by_cases hq2_eq : q = 2
  · subst hq2_eq
    obtain ⟨k, hk⟩ := hq2
    have hk_ge2 : 2 ≤ k := by
      have hk0 : 0 < k := by omega
      have hk1 : k ≠ 1 := fun h => hn4 (by omega)
      omega
    omega
  · have hq_ge3 : 3 ≤ q := by
      have := hq.two_le; omega
    have : 9 ≤ q ^ 2 := by nlinarith
    omega

end ProofGen.A182750
