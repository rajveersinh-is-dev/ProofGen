module

public import ProofGen.Erdos479.WeakenedReductions

/-!
# Phase 305: the anchored-pair condition follows from the coupled pair condition

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module records a bookkeeping implication between two sufficient criteria for
infinitude of `A k`:

* the inline coupled two-prime hypothesis `H_pair` used by
  `ClosingReductions.H_pair_implies_infinite` (there exist arbitrarily large
  distinct odd primes `p, q` and `a` with `2 ^ a ∣ k`,
  `p ∣ 2 ^ (2 ^ a * q) - k` and `q ∣ 2 ^ (2 ^ a * p) - k`), and
* the anchored variant `H_anchor_pair` of `WeakenedReductions`: a fixed seed
  `n₀ ∈ A k` such that arbitrarily large distinct primes `p, q` (not dividing
  `n₀`) can be adjoined.

The proof uses that `2 ^ a ∣ k` forces `a ≤ k.natAbs` (for `k ≠ 0`), a finite
pigeonhole argument to fix one exponent `a₀`, and the seed `n₀ = 2 ^ a₀`, whose
odd part is `1`, so that the order condition of `adjoin_two_primes_iff` is
automatic.

This is an interface lemma only: it proves neither `H_pair` nor `H_anchor_pair`
for any `k`, and no infinitude of `A k`. Erdős Problem 479 remains OPEN.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- The inline coupled two-prime condition `H_pair` of
`ClosingReductions.H_pair_implies_infinite` implies the anchored pair condition
`H_anchor_pair` of `WeakenedReductions`. Bookkeeping only: neither hypothesis is
proved for any `k`, and no infinitude is claimed. -/
theorem H_pair_implies_H_anchor_pair {k : ℤ} (hk : k ≠ 1)
    (hpair : ∀ B : ℕ, ∃ a p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧
      B < p ∧ B < q ∧ ((2 ^ a : ℕ) : ℤ) ∣ k ∧
      (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * q) - k ∧
      (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p) - k) :
    H_anchor_pair k := by
  unfold H_anchor_pair
  by_cases hk0 : k = 0
  · -- `H_pair 0` is refuted by `WeakenedReductions.not_H_pair_zero`.
    subst hk0
    exact (not_H_pair_zero hpair).elim
  -- Any admissible exponent satisfies `a ≤ k.natAbs`, since `2 ^ a ∣ k`.
  have hbound : ∀ a : ℕ, ((2 ^ a : ℕ) : ℤ) ∣ k → a ≤ k.natAbs := by
    intro a ha
    have hnat : 2 ^ a ∣ k.natAbs := Int.natCast_dvd.mp ha
    have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
    exact Nat.lt_two_pow_self.le.trans (Nat.le_of_dvd hpos hnat)
  -- The pair part of the hypothesis, with `2 ^ a ∣ k` factored out.
  let Q : ℕ → ℕ → Prop := fun a B =>
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ B < p ∧ B < q ∧
      (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * q) - k ∧
      (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p) - k
  have hQ_mono : ∀ a B B' : ℕ, B ≤ B' → Q a B' → Q a B := by
    rintro a B B' hBB ⟨p, q, hp, hq, hp2, hq2, hpq, hBp, hBq, hpd, hqd⟩
    exact ⟨p, q, hp, hq, hp2, hq2, hpq, lt_of_le_of_lt hBB hBp,
      lt_of_le_of_lt hBB hBq, hpd, hqd⟩
  -- Pigeonhole over the finitely many admissible exponents: some `a₀` works for
  -- every bound `B`.
  have hex : ∃ a₀ : ℕ, ((2 ^ a₀ : ℕ) : ℤ) ∣ k ∧ ∀ B : ℕ, Q a₀ B := by
    by_contra hcon
    -- Failure of the pigeonhole conclusion: each admissible exponent has a bound
    -- beyond which no witness exists.
    have hcon' : ∀ a : ℕ, ((2 ^ a : ℕ) : ℤ) ∣ k → ∃ B : ℕ, ¬ Q a B := by
      intro a ha
      by_contra hB
      rw [not_exists] at hB
      exact hcon ⟨a, ha, fun B => Classical.not_not.mp (hB B)⟩
    let I : Finset ℕ := (Finset.range (k.natAbs + 1)).filter (fun a => ((2 ^ a : ℕ) : ℤ) ∣ k)
    have hmemI : ∀ a : ℕ, ((2 ^ a : ℕ) : ℤ) ∣ k → a ∈ I := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound a ha)), ha⟩
    -- A failure bound for each admissible exponent.
    choose Ba hBa using fun a : {a : ℕ // a ∈ I} =>
      hcon' a.1 (by
        have ha := a.2
        simp only [I, Finset.mem_filter] at ha
        exact ha.2)
    let Bmax : ℕ := I.attach.sup Ba
    obtain ⟨a, p, q, hp, hq, hp2, hq2, hpq, hBp, hBq, ha, hpd, hqd⟩ := hpair Bmax
    have haI : a ∈ I := hmemI a ha
    have hle : Ba ⟨a, haI⟩ ≤ Bmax := Finset.le_sup (Finset.mem_attach I ⟨a, haI⟩)
    exact hBa ⟨a, haI⟩
      (hQ_mono a _ _ hle ⟨p, q, hp, hq, hp2, hq2, hpq, hBp, hBq, hpd, hqd⟩)
  obtain ⟨a₀, ha₀_dvd, ha₀_all⟩ := hex
  -- The seed `n₀ = 2 ^ a₀` lies in `A k`.
  have hn₀ : 2 ^ a₀ ∈ A k := by
    refine ⟨by positivity, ?_⟩
    have ha_le : a₀ ≤ 2 ^ a₀ := Nat.lt_two_pow_self.le
    have h2pow : ((2 ^ a₀ : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ a₀) := by
      push_cast
      exact pow_dvd_pow (2 : ℤ) ha_le
    exact dvd_sub h2pow ha₀_dvd
  -- The odd part of the seed is `1`, so the order condition is trivial.
  have hodd1 : oddPart (2 ^ a₀) = 1 := by
    have hmul := two_pow_mul_oddPart (n := 2 ^ a₀)
    have hfac2 : (2 ^ a₀).factorization 2 = a₀ := by
      rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    rw [hfac2] at hmul
    exact Nat.mul_left_cancel (by positivity : 0 < 2 ^ a₀) (by simpa using hmul)
  have hord1 : orderOf (k : ZMod (oddPart (2 ^ a₀))) = 1 := by
    rw [hodd1]
    simp [Subsingleton.elim (k : ZMod 1) 1]
  refine ⟨2 ^ a₀, hn₀, fun B => ?_⟩
  obtain ⟨p, q, hp, hq, hp2, hq2, hpq, hBp, hBq, hpd, hqd⟩ := ha₀_all B
  -- The odd primes `p, q` cannot divide the power-of-two seed.
  have hp_ndvd : ¬ p ∣ 2 ^ a₀ := fun hd =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
  have hq_ndvd : ¬ q ∣ 2 ^ a₀ := fun hd =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd))
  refine ⟨p, q, hp, hq, hpq, hBp, hBq, hp_ndvd, hq_ndvd, ?_⟩
  have hord : orderOf (k : ZMod (oddPart (2 ^ a₀))) ∣ p * q - 1 := by
    rw [hord1]
    exact one_dvd _
  exact (adjoin_two_primes_iff hn₀ hp hq hpq hp_ndvd hq_ndvd).mpr ⟨hord, hpd, hqd⟩

end ProofGen.Erdos479
