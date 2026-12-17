module

public import ProofGen.Erdos479.TwoPrimeStructure
public import ProofGen.Erdos479.MultiPrimeExtensions
public import ProofGen.Erdos479.StructuralBarriers
public import ProofGen.Erdos479.SpecialCases
public import ProofGen.Erdos479.NegTwoPow

/-!
# Erdős Problem 479: Phase 3 Track D — Exact Multi-Prime Reductions to Closure

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module connects the Phase 3 structural theorems into exact conditional
reductions toward `Erdos479Statement`:

1. `adjoin_two_primes_iff`: Exact iff characterization of two-prime simultaneous
   adjoining `n * (p₁ * p₂) ∈ A k` from `n ∈ A k` using `orderOf (k : ZMod (oddPart n))`.
2. `H_pair_implies_infinite`: Gap-free reduction from coupled two-prime congruence
   solutions `2^a * p * q ∈ A k` (with `p, q > B` arbitrarily large) to `(solutionSet k).Infinite`.
3. `erdos_479_reduced_to_remaining`: Exact reduction of `Erdos479Statement` to
   proving `H_adjoin(k) ∨ H_pair(k)` for every `k ∈ K_remaining`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- Exact iff characterization of simultaneous two-prime adjoining `n * (p₁ * p₂) ∈ A k`
from `n ∈ A k` when `p₁, p₂` are distinct primes not dividing `n`. -/
theorem adjoin_two_primes_iff {k : ℤ} {n p₁ p₂ : ℕ}
    (hn : n ∈ A k) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (hp₁_ndvd : ¬ p₁ ∣ n) (hp₂_ndvd : ¬ p₂ ∣ n) :
    n * (p₁ * p₂) ∈ A k ↔
      orderOf (k : ZMod (oddPart n)) ∣ p₁ * p₂ - 1 ∧
        (p₁ : ℤ) ∣ (2 : ℤ) ^ (n * p₂) - k ∧
        (p₂ : ℤ) ∣ (2 : ℤ) ^ (n * p₁) - k := by
  let P : Finset ℕ := {p₁, p₂}
  have hP_prime : ∀ p ∈ P, p.Prime := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hP_disj : ∀ p ∈ P, ¬ p ∣ n := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hprod : ∏ p ∈ P, p = p₁ * p₂ := Finset.prod_pair hne
  have hiff := adjoin_squarefree_finset_iff hn hP_prime hP_disj
  rw [hprod] at hiff
  have hp1_pos : 1 ≤ p₁ * p₂ := Nat.mul_pos hp₁.pos hp₂.pos
  rw [hiff, pow_modEq_self_mem_A_iff_orderOf hn hp1_pos]
  refine and_congr_right fun _ => ?_
  have hdiv1 : p₁ * p₂ / p₁ = p₂ := Nat.mul_div_right p₂ hp₁.pos
  have hdiv2 : p₁ * p₂ / p₂ = p₁ := Nat.mul_div_left p₁ hp₂.pos
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · have h1 := hall p₁ (by simp [P])
      rwa [hdiv1] at h1
    · have h2 := hall p₂ (by simp [P])
      rwa [hdiv2] at h2
  · rintro ⟨h1, h2⟩ p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rwa [hdiv1]
    · rwa [hdiv2]

/-- Coupled two-prime existence (`H_pair(k)`) implies `(solutionSet k).Infinite`:
if for every bound `B` there exist `a : ℕ` and distinct odd primes `p, q > B` such that
`2^a ∣ k`, `p ∣ 2^(2^a * q) - k`, and `q ∣ 2^(2^a * p) - k`, then `solutionSet k` is infinite. -/
theorem H_pair_implies_infinite {k : ℤ} (hk : k ≠ 1)
    (hpair : ∀ B : ℕ, ∃ a p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧
      B < p ∧ B < q ∧ ((2 ^ a : ℕ) : ℤ) ∣ k ∧
      (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * q) - k ∧
      (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p) - k) :
    (solutionSet k).Infinite := by
  rw [solutionSet_eq_A hk]
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  obtain ⟨a, p, q, hp, hq, hp2, hq2, hpq, hMp, _, h2ak, hp_dvd, hq_dvd⟩ := hpair M
  have ha_pos : 0 < 2 ^ a := by positivity
  have h2ap_cop_q : Nat.Coprime (2 ^ a) q :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm).pow_left a
  have h2ap_cop_p : Nat.Coprime (2 ^ a) p :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm).pow_left a
  have hpq_cop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hmem : 2 ^ a * (p * q) ∈ A k := by
    refine ⟨Nat.mul_pos ha_pos (Nat.mul_pos hp.pos hq.pos), ?_⟩
    have hcop1 : IsCoprime ((2 ^ a : ℕ) : ℤ) (p : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr h2ap_cop_p
    have hcop2 : IsCoprime (((2 ^ a : ℕ) : ℤ) * (p : ℤ)) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (h2ap_cop_q.mul_left hpq_cop)
    have hcast : ((2 ^ a * (p * q) : ℕ) : ℤ) = ((2 ^ a : ℕ) : ℤ) * (p : ℤ) * (q : ℤ) := by
      push_cast; ring
    rw [hcast]
    refine hcop2.mul_dvd (hcop1.mul_dvd ?_ ?_) ?_
    · have ha_le : a ≤ 2 ^ a * (p * q) := by
        have h1 : a ≤ 2 ^ a := Nat.lt_two_pow_self.le
        have h2 : 2 ^ a ≤ 2 ^ a * (p * q) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hp.pos hq.pos)
        exact h1.trans h2
      have h2_pow : ((2 ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * (p * q)) := by
        push_cast
        exact pow_dvd_pow (2 : ℤ) ha_le
      exact dvd_sub h2_pow h2ak
    · have : Fact p.Prime := ⟨hp⟩
      have hpow : (2 : ZMod p) ^ (2 ^ a * (p * q)) = (2 : ZMod p) ^ (2 ^ a * q) := by
        have hexp : 2 ^ a * (p * q) = (2 ^ a * q) * p := by ring
        rw [hexp, pow_mul, ZMod.pow_card]
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd
      push_cast at hz
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hpow]
      exact hz
    · have : Fact q.Prime := ⟨hq⟩
      have hpow : (2 : ZMod q) ^ (2 ^ a * (p * q)) = (2 : ZMod q) ^ (2 ^ a * p) := by
        have hexp : 2 ^ a * (p * q) = (2 ^ a * p) * q := by ring
        rw [hexp, pow_mul, ZMod.pow_card]
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hq_dvd
      push_cast at hz
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hpow]
      exact hz
  have hlt : M < 2 ^ a * (p * q) := by
    have h1 : p ≤ 2 ^ a * (p * q) := by
      calc p ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
        _ = 1 * (p * q) := (one_mul _).symm
        _ ≤ 2 ^ a * (p * q) := Nat.mul_le_mul_right _ ha_pos
    exact lt_of_lt_of_le hMp h1
  exact ⟨2 ^ a * (p * q), hmem, hlt⟩

/-- Reduction of the exact `Erdos479Statement` to `K_remaining`:
if every `k ∉ {0, -1, 1} ∪ {±2^i : i ≥ 1}` satisfies either `H_adjoin(k)` or `H_pair(k)`,
then `Erdos479Statement` holds. -/
theorem erdos_479_reduced_to_remaining
    (hrem : ∀ k : ℤ, k ≠ 0 → k ≠ 1 → k ≠ -1 →
      (∀ i : ℕ, 1 ≤ i → k ≠ (2 : ℤ) ^ i) →
      (∀ i : ℕ, 1 ≤ i → k ≠ -((2 : ℤ) ^ i)) →
      (∀ n ∈ A k, ∃ Q : ℕ, 1 < Q ∧ Nat.Coprime n Q ∧
        k ^ Q ≡ k [ZMOD (n : ℤ)] ∧ (Q : ℤ) ∣ (2 : ℤ) ^ (n * Q) - k) ∨
      (∀ B : ℕ, ∃ a p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧
        B < p ∧ B < q ∧ ((2 ^ a : ℕ) : ℤ) ∣ k ∧
        (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * q) - k ∧
        (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p) - k)) :
    Erdos479Statement := by
  rw [erdos479Statement_iff]
  intro k hk1
  by_cases hk0 : k = 0
  · subst hk0; exact erdos_479_zero
  by_cases hkm1 : k = -1
  · subst hkm1; exact erdos_479_neg_one
  by_cases hk2p : ∃ i : ℕ, 1 ≤ i ∧ k = (2 : ℤ) ^ i
  · obtain ⟨i, hi, rfl⟩ := hk2p
    exact erdos_479_two_pow hi
  by_cases hk2n : ∃ i : ℕ, 1 ≤ i ∧ k = -((2 : ℤ) ^ i)
  · obtain ⟨i, hi, rfl⟩ := hk2n
    exact erdos_479_neg_two_pow hi
  push Not at hk2p hk2n
  rcases hrem k hk0 hk1 hkm1 hk2p hk2n with hadj | hpair
  · exact H_adjoin_implies_infinite hk1 hadj
  · exact H_pair_implies_infinite hk1 hpair

end ProofGen.Erdos479
