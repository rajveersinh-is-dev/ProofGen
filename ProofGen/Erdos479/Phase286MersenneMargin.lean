module

public import ProofGen.Erdos479.Phase269MersenneTwoBang

/-!
# Erdős Problem 479: Phase 286 — the AP margin closes the Mersenne barrier

## Context

`MersenneMaxPrimeFacHyp` (`Phase240PPowTwo.lean:248`) is the statement that the
greatest prime factor of `2 ^ m - 1` eventually beats `m + i` for every fixed
`i`.  Bang's theorem alone gives a prime `≡ 1 (mod m)`, i.e. only `m + 1`; the
remaining content is concentrated on the residual set `R`
(`MersenneResidual m`: `m` even, `m + 1` prime, `2` primitive mod `m + 1`),
where `m + 1` is the tight Bang prime.

## The margin

On the surviving class `m ∈ R`, `m ≡ 4 (mod 8)`, `m ≥ 20`, the two-Bang AP
dichotomy (`prime_and_orders_of_residual_failure_mod_eight_four`) produces the
prime `q = 3m/2 + 1` with `orderOf (2) ∣ m`, hence `q ∣ 2 ^ m - 1`.  Under a
barrier failure `P(2 ^ m - 1) ≤ m + i` this forces `q ≤ m + i`, i.e.

`m / 2 + 1 ≤ i`  (`half_add_one_le_of_residual_failure_mod_eight_four`).

For fixed `i` and `m > 2 i` this is impossible.  Together with the `m ≡ 2
(mod 8)` class (V1: no failure at all, `add_lt_maxPrimeFac_of_mersenneResidual_mod_eight_two`)
and the non-residual class (`2m + 1 ≤ P`,
`two_mul_add_one_le_maxPrimeFac_of_not_residual`) this closes the barrier:
`mersenneMaxPrimeFacHyp_proved` proves `MersenneMaxPrimeFacHyp` unconditionally.

Erdős 479 itself remains **OPEN**: this removes the Mersenne barrier input, not
the analytic PIT/abc-type inputs of the terminal chain.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- **AP margin.**  Let `m ∈ R` with `m ≡ 4 (mod 8)` and `m ≥ 20`.  If the
Mersenne barrier fails at `m` with margin `i < m`, then `i ≥ m / 2 + 1`.

Indeed `q = 3m/2 + 1` is prime with `orderOf (2 : ZMod q) ∈ {m/4, m/2}`
(Phase 269, V2), both divisors of `m`, so `q ∣ 2 ^ m - 1` and hence
`q ≤ P(2 ^ m - 1) ≤ m + i`; since `m = 2 (m/2)`, this reads `m/2 + 1 ≤ i`. -/
theorem half_add_one_le_of_residual_failure_mod_eight_four {m i : ℕ}
    (hm : 20 ≤ m) (hres : MersenneResidual m) (h8 : m % 8 = 4)
    (hfail : Nat.maxPrimeFac (2 ^ m - 1) ≤ m + i) (him : i < m) :
    m / 2 + 1 ≤ i := by
  have hEven : Even m := hres.1
  have hm2 : m = 2 * (m / 2) := by
    have h := Nat.div_mul_cancel (even_iff_two_dvd.mp hEven)
    omega
  -- `4 ∣ m` because `m ≡ 4 (mod 8)`.
  have hm4 : 4 ∣ m := by
    have h : m % 4 = (m % 8) % 4 := by
      rw [Nat.mod_mod_of_dvd m (by norm_num : 4 ∣ 8)]
    have h0 : m % 4 = 0 := by rw [h, h8]
    exact Nat.dvd_of_mod_eq_zero h0
  obtain ⟨-, hp3, hdich⟩ :=
    prime_and_orders_of_residual_failure_mod_eight_four hm hres h8 hfail him
  -- The prime `q = 3m/2 + 1` and its order of `2`.
  set q := 3 * (m / 2) + 1 with hq_def
  have hqprime : q.Prime := hp3
  have hord : orderOf (2 : ZMod q) = m / 4 ∨ orderOf (2 : ZMod q) = m / 2 := by
    rcases hdich with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  -- Both possible orders divide `m`.
  have hdm : orderOf (2 : ZMod q) ∣ m := by
    rcases hord with h | h
    · rw [h]
      exact ⟨4, (Nat.div_mul_cancel hm4).symm⟩
    · rw [h]
      exact ⟨2, by rw [mul_comm]; exact hm2⟩
  -- Hence `q ∣ 2 ^ m - 1`.
  have hdvdq : q ∣ 2 ^ m - 1 := by
    have hpow : (2 : ZMod q) ^ m = 1 := by
      have h1 := pow_orderOf_eq_one (2 : ZMod q)
      obtain ⟨t, ht⟩ := hdm
      rw [ht, pow_mul, h1, one_pow]
    have hmodeq : 2 ^ m ≡ 1 [MOD q] := by
      have hcast : ((2 ^ m : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
        push_cast
        exact hpow
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow m 2 (by norm_num))).mp hmodeq.symm
  have hmne : 2 ^ m - 1 ≠ 0 := mersenne_two_pow_sub_one_ne_zero (by omega)
  have hle : q ≤ Nat.maxPrimeFac (2 ^ m - 1) := Nat.le_maxPrimeFac hmne hqprime hdvdq
  omega

/-- **The Mersenne barrier, proved.**  `MersenneMaxPrimeFacHyp` holds: for every
fixed `i`, `P(2 ^ m - 1) > m + i` for all `m ≥ max (2i + 2) 20`.

Case analysis on `m ≥ max (2i+2) 20`:
* `m ∉ R`: Bang gives `2m + 1 ≤ P`, and `2m + 1 > m + i` since `i < m`.
* `m ∈ R`, `m ≡ 2 (mod 8)`: V1 gives `m + i < P` directly.
* `m ∈ R`, `m ≡ 4 (mod 8)`: the AP margin gives `m/2 + 1 ≤ i`, impossible as
  `m ≥ 2i + 2`. -/
theorem mersenneMaxPrimeFacHyp_proved : MersenneMaxPrimeFacHyp := by
  intro i
  refine ⟨max (max (2 * i + 2) 20) 7, fun m hm hm3 => ?_⟩
  by_contra hcon
  push Not at hcon
  have hm20 : 20 ≤ m := by omega
  have hm7 : 7 ≤ m := by omega
  have hm2i : 2 * i + 2 ≤ m := by omega
  have him : i < m := by omega
  by_cases hres : MersenneResidual m
  · rcases mersenneResidual_mod_eight hres with h2 | h4
    · have hlt :=
        add_lt_maxPrimeFac_of_mersenneResidual_mod_eight_two (by omega) hres h2 him
      omega
    · have hhalf :=
        half_add_one_le_of_residual_failure_mod_eight_four hm20 hres h4 hcon him
      omega
  · have h2m := two_mul_add_one_le_maxPrimeFac_of_not_residual hm3 (by omega) hres
    omega

end ProofGen.Erdos479
