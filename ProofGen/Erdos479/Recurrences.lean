module

public import ProofGen.Erdos479.Statement
public import Mathlib.Data.ZMod.Units

/-!
# Erdős Problem 479: Track C — Coupled Recurrences and Alekseyev's Shift Identity

We formalize two structural results explaining the known recurrence constructions:

1. `ngai_lam_wong_step` (Ngai–Lam–Wong, *Math. Excalibur* 14(2), 2009):
   For `k = -2`, the coupled invariant `Even n ∧ n ∈ A (-2) ∧ ((n - 1 : ℕ) : ℤ) ∣ 2 ^ n + 1`
   is preserved by `n ↦ 2 ^ n + 2` (yielding an infinite strictly increasing sequence from `n = 2`).
2. `alekseyev_map_mem_A` (Max Alekseyev, OEIS Wiki, boundary-corrected):
   If `n ∈ A c` with `1 ≤ c` and `(2 ≤ c ∨ r = 0)`, then
   `2 ^ r * (2 ^ n - 1) ∈ A ((2 : ℤ) ^ (2 ^ r * (c - 1).toNat))`.
   (Note: `c = 1, r ≥ 1` fails because `2^r ∤ 2^(2^r) - 1`; for `c ≥ 2`, the output target
   is always a power of `2`.)
-/

@[expose] public section

namespace ProofGen.Erdos479

private lemma odd_add_one_dvd_pow_add_one {s : ℕ} (hs : Odd s) (x : ℤ) :
    x + 1 ∣ x ^ s + 1 := by
  obtain ⟨u, hu⟩ := hs
  subst hu
  induction u with
  | zero => simp
  | succ u ih =>
    have hstep : x ^ (2 * (u + 1) + 1) + 1 =
        x ^ 2 * (x ^ (2 * u + 1) + 1) - (x + 1) * (x - 1) := by
      ring
    rw [hstep]
    exact dvd_sub (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

/-- Coupled invariant step for `k = -2` (Problem 323, *Mathematical Excalibur* 2009):
`n ↦ 2 ^ n + 2` preserves `Even n ∧ n ∈ A (-2) ∧ ((n - 1 : ℕ) : ℤ) ∣ 2 ^ n + 1`. -/
theorem ngai_lam_wong_step {n : ℕ} (hn2 : 2 ≤ n) (heven : Even n)
    (hnA : n ∈ A (-2)) (hn1 : ((n - 1 : ℕ) : ℤ) ∣ (2 : ℤ) ^ n + 1) :
    let m := 2 ^ n + 2
    Even m ∧ m ∈ A (-2) ∧ ((m - 1 : ℕ) : ℤ) ∣ (2 : ℤ) ^ m + 1 ∧ n < m := by
  intro m
  have hm_even : Even m := by
    refine ⟨2 ^ (n - 1) + 1, ?_⟩
    have hn1_ge : 1 ≤ n := by omega
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    omega
  have hm_lt : n < m := by
    have : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  have hm_sub1 : (m - 1 : ℕ) = 2 ^ n + 1 := by omega
  have hm1_odd : Odd (m - 1) := by
    rw [hm_sub1]
    exact (Nat.even_iff.mpr (by
      have : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      omega)).add_one
  have hn1_pos : 0 < n - 1 := by omega
  obtain ⟨tZ, htZ⟩ := hn1
  have hm1_eq_nat : 2 ^ n + 1 = (n - 1) * tZ.natAbs := by
    have h1 : (2 : ℤ) ^ n + 1 = ((n - 1 : ℕ) : ℤ) * tZ := htZ
    have ht_nonneg : 0 ≤ tZ := by nlinarith [show (0 : ℤ) < (2 : ℤ) ^ n + 1 by positivity,
      show (0 : ℤ) < ((n - 1 : ℕ) : ℤ) by exact_mod_cast hn1_pos]
    have hnat : ((2 ^ n + 1 : ℕ) : ℤ) = (((n - 1) * tZ.natAbs : ℕ) : ℤ) := by
      push_cast
      rw [abs_of_nonneg ht_nonneg]
      exact h1
    exact_mod_cast hnat
  have ht_odd : Odd tZ.natAbs := by
    have hodd : Odd ((n - 1) * tZ.natAbs) := by
      rw [← hm1_eq_nat, ← hm_sub1]
      exact hm1_odd
    exact (Nat.odd_mul.mp hodd).2
  have hn_dvd_m : n ∣ m := by
    have h2 : (n : ℤ) ∣ ((m : ℕ) : ℤ) := by
      change (n : ℤ) ∣ ((2 ^ n + 2 : ℕ) : ℤ)
      push_cast
      simpa [sub_neg_eq_add] using hnA.2
    exact Int.natCast_dvd_natCast.mp h2
  obtain ⟨j, hj⟩ := hn_dvd_m
  have hj_odd : Odd j := by
    have h4 : ¬ 4 ∣ m := by
      have h2div : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
      have h2n : 2 ^ n = 4 * 2 ^ (n - 2) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        rw [h2div]
        ring
      change ¬ 4 ∣ 2 ^ n + 2
      omega
    obtain ⟨u, hu⟩ := heven
    rw [Nat.odd_iff]
    by_contra hj_even
    have hj2 : 2 ∣ j := by omega
    obtain ⟨v, hv⟩ := hj2
    apply h4
    rw [hj, hu, hv]
    exact ⟨u * v, by ring⟩
  refine ⟨hm_even, ⟨by omega, ?_⟩, ?_, hm_lt⟩
  · -- Prove `(m : ℤ) ∣ 2 ^ m + 2`
    have hm_sub : (2 : ℤ) ^ m - (-2) = 2 * ((2 : ℤ) ^ (m - 1) + 1) := by
      have hm1_pos : 1 ≤ m := by omega
      have hpow : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      rw [sub_neg_eq_add, hpow]
      ring
    rw [hm_sub]
    have hm_cast : (m : ℤ) = 2 * ((2 : ℤ) ^ (n - 1) + 1) := by
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      change ((2 ^ n + 2 : ℕ) : ℤ) = _
      push_cast
      rw [show (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) by exact_mod_cast hpow]
      ring
    rw [hm_cast]
    refine mul_dvd_mul_left 2 ?_
    have hexp : m - 1 = (n - 1) * tZ.natAbs := hm_sub1.trans hm1_eq_nat
    rw [hexp, pow_mul]
    exact odd_add_one_dvd_pow_add_one ht_odd ((2 : ℤ) ^ (n - 1))
  · -- Prove `((m - 1 : ℕ) : ℤ) ∣ 2 ^ m + 1`
    rw [hm_sub1, hj, pow_mul]
    push_cast
    exact odd_add_one_dvd_pow_add_one hj_odd ((2 : ℤ) ^ n)

/-- Max Alekseyev's shift identity (OEIS Wiki, with exact boundary `2 ≤ c ∨ r = 0`):
If `n ∈ A c`, `1 ≤ c`, and `2 ≤ c ∨ r = 0`, then
`2 ^ r * (2 ^ n - 1) ∈ A (2 ^ (2 ^ r * (c - 1).toNat))`. -/
theorem alekseyev_map_mem_A {c : ℤ} {n r : ℕ}
    (hc1 : 1 ≤ c) (hcr : 2 ≤ c ∨ r = 0) (hn : n ∈ A c) :
    2 ^ r * (2 ^ n - 1) ∈ A ((2 : ℤ) ^ (2 ^ r * (c - 1).toNat)) := by
  have hn_pos : 1 ≤ n := hn.1
  have h2n_ge2 : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
  set M := 2 ^ n - 1
  have hM_pos : 0 < M := by omega
  have hm_pos : 0 < 2 ^ r * M := Nat.mul_pos (by positivity) hM_pos
  refine ⟨hm_pos, ?_⟩
  have hM_odd : M % 2 = 1 := by
    have h2dvd : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    omega
  have hcop : IsCoprime ((2 ^ r : ℕ) : ℤ) (M : ℤ) := by
    refine Nat.isCoprime_iff_coprime.mpr ?_
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left r
  push_cast
  refine hcop.mul_dvd ?_ ?_
  · -- Divisibility by `2 ^ r`
    rcases hcr with hc2 | rfl
    · have hr_le_exp1 : r ≤ 2 ^ r * M :=
        Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hM_pos)
      have hc_nat : 1 ≤ (c - 1).toNat := by omega
      have hr_le_exp2 : r ≤ 2 ^ r * (c - 1).toNat :=
        Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hc_nat)
      have hdvd1 : ((2 : ℤ) ^ r) ∣ (2 : ℤ) ^ (2 ^ r * M) := pow_dvd_pow 2 hr_le_exp1
      have hdvd2 : ((2 : ℤ) ^ r) ∣ (2 : ℤ) ^ (2 ^ r * (c - 1).toNat) := pow_dvd_pow 2 hr_le_exp2
      simpa using dvd_sub hdvd1 hdvd2
    · simp
  · -- Divisibility by `M = 2 ^ n - 1` using `(ZMod M)ˣ` so `c > 2 ^ n` is handled uniformly
    by_cases hM1 : M = 1
    · rw [hM1]
      exact one_dvd _
    have hM_gt1 : 1 < M := by omega
    have : NeZero M := ⟨hM_pos.ne'⟩
    have hcop2M : Nat.Coprime 2 M := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    let u : (ZMod M)ˣ := ZMod.unitOfCoprime 2 hcop2M
    have hu_val : (u : ZMod M) = 2 := by simp [u]
    have hu_n : u ^ n = 1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, hu_val, Units.val_one]
      have hzero : ((M : ℕ) : ZMod M) = 0 := ZMod.natCast_self M
      have hcast : ((2 ^ n - 1 : ℕ) : ZMod M) = (2 : ZMod M) ^ n - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        rfl
      exact sub_eq_zero.mp (by rw [← hcast]; simp [M])
    obtain ⟨t, ht⟩ := hn.2
    have hdiff_exp : ((2 ^ r * M : ℕ) : ℤ) - ((2 ^ r * (c - 1).toNat : ℕ) : ℤ) =
        (n : ℤ) * ((2 : ℤ) ^ r * t) := by
      have hM_z : (M : ℤ) = (2 : ℤ) ^ n - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        rfl
      have hc_z : ((c - 1).toNat : ℤ) = c - 1 := Int.toNat_of_nonneg (by omega)
      push_cast
      rw [hM_z, hc_z]
      calc (2 : ℤ) ^ r * ((2 : ℤ) ^ n - 1) - (2 : ℤ) ^ r * (c - 1)
          = (2 : ℤ) ^ r * ((2 : ℤ) ^ n - c) := by ring
        _ = (2 : ℤ) ^ r * ((n : ℤ) * t) := by rw [ht]
        _ = (n : ℤ) * ((2 : ℤ) ^ r * t) := by ring
    have hu_eq : u ^ ((2 ^ r * M : ℕ) : ℤ) = u ^ ((2 ^ r * (c - 1).toNat : ℕ) : ℤ) := by
      have hadd : ((2 ^ r * M : ℕ) : ℤ) =
          ((2 ^ r * (c - 1).toNat : ℕ) : ℤ) + (n : ℤ) * ((2 : ℤ) ^ r * t) := by
        rw [← hdiff_exp]
        ring
      calc u ^ ((2 ^ r * M : ℕ) : ℤ)
          = u ^ (((2 ^ r * (c - 1).toNat : ℕ) : ℤ) + (n : ℤ) * ((2 : ℤ) ^ r * t)) := by
              rw [hadd]
        _ = u ^ ((2 ^ r * (c - 1).toNat : ℕ) : ℤ) * (u ^ (n : ℤ)) ^ ((2 : ℤ) ^ r * t) := by
              rw [zpow_add, zpow_mul]
        _ = u ^ ((2 ^ r * (c - 1).toNat : ℕ) : ℤ) := by
              simp only [zpow_natCast, hu_n, one_zpow, mul_one]
    have hmod_z : (2 : ZMod M) ^ (2 ^ r * M) = (2 : ZMod M) ^ (2 ^ r * (c - 1).toNat) := by
      have hu_eq_nat : (u ^ (2 ^ r * M) : (ZMod M)ˣ) = u ^ (2 ^ r * (c - 1).toNat) := by
        exact_mod_cast hu_eq
      have hval := congrArg Units.val hu_eq_nat
      simpa [hu_val] using hval
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hmod_z, sub_self]

end ProofGen.Erdos479
