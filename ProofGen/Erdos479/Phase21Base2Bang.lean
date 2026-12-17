module

public import ProofGen.Erdos479.Phase16HDBridgeTwo
public import ProofGen.Erdos479.NegTwoPow

/-!
# Erdős Problem 479: Phase 21 (continued) — Unconditional Base-2 Non-Smoothness for Bang Classes

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Phase 20 proved abc + primorials cannot give eventual `ω₂ ≥ 1` at base 2.
Phase 21 S2 identified the classes where Bang's theorem (already in
`NegTwoPow.lean`) does it unconditionally. Formalized here:

- `exists_prime_gt_dvd_two_pow_sub_neg_two_pow` (F2): for `k = −2^m`,
  every prime `p` with `m < p`, `2m ≤ p`, `p ≠ m+3` has a prime divisor
  `q > p` of `2^p − k` (via `exists_prime_dvd_two_pow_add_one`).
- `exists_prime_gt_dvd_two_pow_sub_two_pow_of_even` (F3): for `k = 2^m`,
  `m` even, every odd prime `p ≥ 2m` has such a divisor (via
  `exists_prime_orderOf_two_eq` with `N = p − m` odd).
- Corollaries: eventual `0 < omegaTwo k p` on admissible primes for these
  classes — **unconditional** (no abc), feeding the Phase 21 base-2 chain.

Honest scope: these `k` are already in the solved families
(`k = ±2^i`); the value is a proved unconditional non-smoothness template
and a precise barrier map (m odd needs Stewart-strength input, F8).
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- **F2 (Bang, negative powers of two).** For `k = −2^m` and prime `p` with
`m < p`, `2m ≤ p`, `p ≠ m + 3`, some prime `q > p` divides `2^p − k`. -/
theorem exists_prime_gt_dvd_two_pow_sub_neg_two_pow {m p : ℕ}
    (_hp : p.Prime) (hm : m < p) (hpm : 2 * m ≤ p) (h3 : p ≠ m + 3) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℤ) ∣ (2 : ℤ) ^ p - (-(2 : ℤ) ^ m) := by
  obtain ⟨q, hqprime, hqdvd, hqcong⟩ :=
    exists_prime_dvd_two_pow_add_one (X := p - m) (by omega) (by omega)
  have hqge : 2 * (p - m) + 1 ≤ q := by
    have hq1 : 1 < q := hqprime.one_lt
    have hle : 2 * (p - m) ≤ q - 1 := Nat.le_of_dvd (by omega) hqcong
    omega
  refine ⟨q, hqprime, by omega, ?_⟩
  have hfactor : (2 : ℤ) ^ p - (-(2 : ℤ) ^ m) = (2 : ℤ) ^ m * ((2 : ℤ) ^ (p - m) + 1) := by
    have hpow : (2 : ℤ) ^ p = (2 : ℤ) ^ m * (2 : ℤ) ^ (p - m) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  rw [hfactor]
  exact dvd_mul_of_dvd_right hqdvd _

/-- **F3 (Bang, positive even powers of two).** For `k = 2^m` with `m` even
and odd prime `p ≥ 2m`, some prime `q > p` divides `2^p − k`. -/
theorem exists_prime_gt_dvd_two_pow_sub_two_pow_of_even {m p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hm : Even m) (hpm : 2 * m ≤ p) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℤ) ∣ (2 : ℤ) ^ p - (2 : ℤ) ^ m := by
  obtain ⟨j, rfl⟩ := hm
  have ht2 : 2 ≤ p - 2 * j := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; simp; omega
    · omega
  have htodd : Odd (p - 2 * j) := by
    have hpodd : Odd p := hp.odd_of_ne_two (by omega)
    obtain ⟨s, hs⟩ := hpodd
    have hjs : j ≤ s := by omega
    refine ⟨s - j, by omega⟩
  obtain ⟨q, hqprime, hqord⟩ := exists_prime_orderOf_two_eq ht2 (by
    obtain ⟨s, hs⟩ := htodd
    omega)
  have hqne2 : q ≠ 2 := by
    intro hq2
    subst hq2
    have h1 := pow_orderOf_eq_one (2 : ZMod 2)
    have hz : (2 : ZMod 2) = 0 := by decide
    rw [hqord, hz, zero_pow (show p - 2 * j ≠ 0 by omega)] at h1
    exact zero_ne_one h1
  have hqodd : Odd q := hqprime.odd_of_ne_two hqne2
  have h2ne : (2 : ZMod q) ≠ 0 := by
    have : Fact q.Prime := ⟨hqprime⟩
    intro hz
    have hh := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using hz)
    exact hqne2 ((Nat.prime_dvd_prime_iff_eq hqprime Nat.prime_two).mp hh)
  have hqdvd_t : p - 2 * j ∣ q - 1 := by
    have : Fact q.Prime := ⟨hqprime⟩
    rw [← hqord]
    exact ZMod.orderOf_dvd_card_sub_one h2ne
  have hqge : 2 * (p - 2 * j) + 1 ≤ q := by
    have hq1 : 1 < q := hqprime.one_lt
    have hle1 : p - 2 * j ≤ q - 1 := Nat.le_of_dvd (by omega) hqdvd_t
    -- q-1 is even and p-2j is odd, so the quotient is ≥2 unless q-1 = p-2j (odd), impossible.
    obtain ⟨s, hs⟩ := hqodd
    obtain ⟨t, ht⟩ := htodd
    have hge : 2 * (p - 2 * j) ≤ q - 1 := by
      obtain ⟨n, hn⟩ := hqdvd_t
      have hq1' : q - 1 = (p - 2 * j) * n := hn
      rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · subst hn0; simp at hq1'; omega
      · by_cases hn2 : 2 ≤ n
        · have hge2 : 2 * (p - 2 * j) ≤ (p - 2 * j) * n := by
            rw [mul_comm 2 _]
            exact Nat.mul_le_mul_left _ hn2
          omega
        · have hn1 : n = 1 := by omega
          subst hn1
          simp at hq1'
          omega
    omega
  refine ⟨q, hqprime, by omega, ?_⟩
  have hqdvdZ : (q : ℤ) ∣ (2 : ℤ) ^ (p - 2 * j) - 1 := by
    have h1 : (2 : ZMod q) ^ (p - 2 * j) = 1 := by
      rw [← hqord]; exact pow_orderOf_eq_one _
    have hle : 1 ≤ 2 ^ (p - 2 * j) := Nat.one_le_two_pow
    have hnat : q ∣ 2 ^ (p - 2 * j) - 1 := by
      have h3 : ((2 ^ (p - 2 * j) - 1 : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_sub hle]
        push_cast
        rw [h1]; simp
      exact (ZMod.natCast_eq_zero_iff _ _).mp h3
    have h4 : ((2 ^ (p - 2 * j) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (p - 2 * j) - 1 := by
      rw [Nat.cast_sub hle]
      push_cast; ring
    have h5 : (q : ℤ) ∣ ((2 ^ (p - 2 * j) - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hnat
    rwa [h4] at h5
  have hfactor : (2 : ℤ) ^ p - (2 : ℤ) ^ (2 * j) =
      (2 : ℤ) ^ (2 * j) * ((2 : ℤ) ^ (p - 2 * j) - 1) := by
    have hpow : (2 : ℤ) ^ p = (2 : ℤ) ^ (2 * j) * (2 : ℤ) ^ (p - 2 * j) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  rw [show j + j = 2 * j from by ring, hfactor]
  exact dvd_mul_of_dvd_right hqdvdZ _

/-- **Eventual ω₂ ≥ 1 for `k = −2^m` (unconditional).** -/
theorem omegaTwo_pos_eventually_neg_two_pow (m : ℕ) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p ∈ admissibleTwoPrimes (-(2 : ℤ) ^ m) →
      0 < omegaTwo (-(2 : ℤ) ^ m) p := by
  refine ⟨2 * m + 4, fun p hp_le hpAdm => ?_⟩
  have hpAdm' := hpAdm
  obtain ⟨hprime, -, -, -⟩ := hpAdm
  have hm : m < p := by omega
  have hN : (2 : ℤ) ^ p - (-(2 : ℤ) ^ m) ≠ 0 := by
    have h1 : (0 : ℤ) < (2 : ℤ) ^ p := by positivity
    have h2 : (0 : ℤ) ≤ (2 : ℤ) ^ m := by positivity
    intro hz; linarith
  obtain ⟨q, hqprime, hqgt, hqdvd⟩ :=
    exists_prime_gt_dvd_two_pow_sub_neg_two_pow hprime hm (by omega) (by omega)
  by_contra hcon
  push Not at hcon
  have hω0 : omegaTwo (-(2 : ℤ) ^ m) p = 0 := by omega
  have hsmooth := (omegaTwo_eq_zero_iff_smooth hpAdm' hN).mp hω0
  exact absurd (hsmooth q hqprime hqdvd) (by omega)

/-- **Eventual ω₂ ≥ 1 for `k = 2^m`, m even (unconditional).** -/
theorem omegaTwo_pos_eventually_two_pow_even {m : ℕ} (hm : Even m) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p ∈ admissibleTwoPrimes ((2 : ℤ) ^ m) →
      0 < omegaTwo ((2 : ℤ) ^ m) p := by
  refine ⟨2 * m + 3, fun p hp_le hpAdm => ?_⟩
  have hpAdm' := hpAdm
  obtain ⟨hprime, hpgt, -, -⟩ := hpAdm
  have hN : (2 : ℤ) ^ p - (2 : ℤ) ^ m ≠ 0 := by
    have hlt : (2 : ℤ) ^ m < (2 : ℤ) ^ p :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    exact sub_ne_zero.mpr hlt.ne'
  obtain ⟨q, hqprime, hqgt, hqdvd⟩ :=
    exists_prime_gt_dvd_two_pow_sub_two_pow_of_even hprime hpgt hm (by omega)
  by_contra hcon
  push Not at hcon
  have hω0 : omegaTwo ((2 : ℤ) ^ m) p = 0 := by omega
  have hsmooth := (omegaTwo_eq_zero_iff_smooth hpAdm' hN).mp hω0
  exact absurd (hsmooth q hqprime hqdvd) (by omega)

end ProofGen.Erdos479
