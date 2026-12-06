module

public import ProofGen.Erdos479.LocalObstructions
public import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# Erdős Problem 479: Verified Infinite Families (`k = 0, 2, -1, 2^i`)

We formalize complete, axiom-clean Lean 4 proofs of infinitude of `solutionSet k`
for all elementary and Dirichlet/cyclotomic-based families:

1. `erdos_479_zero`: `k = 0` via `n = 2 ^ (m + 1)`.
2. `erdos_479_two`: `k = 2` via all odd primes.
3. `erdos_479_neg_one`: `k = -1` (Novák numbers) via `n = 3 ^ m` and `3^(m+1) ∣ 2^(3^m) + 1`.
4. `erdos_479_two_pow`: `k = 2 ^ i` (`i ≥ 1`) via `n = i * p` with
   `p ≡ 1 [MOD orderOf (2 : ZMod m)]` using `Nat.exists_prime_gt_modEq_one`
   (elementary cyclotomic proof in Mathlib).
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- Case `k = 0`: `solutionSet 0` is infinite (`n = 2 ^ (m + 1)`). -/
theorem erdos_479_zero : (solutionSet 0).Infinite := by
  rw [solutionSet_eq_A (by norm_num)]
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  refine ⟨2 ^ (a + 1), ⟨by positivity, ?_⟩, ?_⟩
  · have hle : a + 1 ≤ 2 ^ (a + 1) := Nat.lt_two_pow_self.le
    have hdiv : ((2 ^ (a + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ (a + 1)) := by
      push_cast
      exact pow_dvd_pow (2 : ℤ) hle
    simpa using hdiv
  · exact lt_of_lt_of_le (Nat.lt_succ_self a) Nat.lt_two_pow_self.le

/-- Case `k = 2`: `solutionSet 2` is infinite (every prime lies in `A 2`). -/
theorem erdos_479_two : (solutionSet 2).Infinite := by
  rw [solutionSet_eq_A (by norm_num)]
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨p, hap, hp⟩ := Nat.exists_infinite_primes (a + 1)
  refine ⟨p, ?_, by omega⟩
  rw [prime_mem_A_iff hp]
  simp

/-- Inductive valuation bound for Novák numbers: `3 ^ (m + 1) ∣ 2 ^ (3 ^ m) + 1`. -/
lemma three_pow_succ_dvd_two_pow_three_pow_add_one (m : ℕ) :
    ((3 ^ (m + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (3 ^ m) + 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    set x : ℤ := (2 : ℤ) ^ (3 ^ m)
    have hx_pow : (2 : ℤ) ^ (3 ^ (m + 1)) + 1 = (x + 1) * (x ^ 2 - x + 1) := by
      rw [pow_succ, pow_mul]
      ring
    have h3_dvd_x1 : (3 : ℤ) ∣ x + 1 := by
      have h3 : ((3 : ℕ) : ℤ) ∣ ((3 ^ (m + 1) : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (dvd_pow_self 3 (Nat.succ_ne_zero m))
      exact h3.trans ih
    have h3_dvd_fac : (3 : ℤ) ∣ x ^ 2 - x + 1 := by
      have hdiff : x ^ 2 - x + 1 = (x + 1) * (x - 2) + 3 := by ring
      rw [hdiff]
      exact dvd_add (dvd_mul_of_dvd_left h3_dvd_x1 _) dvd_rfl
    have hmul : ((3 ^ (m + 1) : ℕ) : ℤ) * 3 ∣ (x + 1) * (x ^ 2 - x + 1) :=
      mul_dvd_mul ih h3_dvd_fac
    rw [hx_pow]
    push_cast at hmul ⊢
    simpa [pow_succ] using hmul

/-- Case `k = -1` (Novák numbers): `solutionSet (-1)` is infinite via `n = 3 ^ m`. -/
theorem erdos_479_neg_one : (solutionSet (-1)).Infinite := by
  rw [solutionSet_eq_A (by norm_num)]
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  have hlt : a < 3 ^ (a + 1) := by
    have h1 : a + 1 ≤ 2 ^ (a + 1) := Nat.lt_two_pow_self.le
    have h2 : 2 ^ (a + 1) ≤ 3 ^ (a + 1) := Nat.pow_le_pow_left (by norm_num) _
    omega
  refine ⟨3 ^ (a + 1), ⟨by positivity, ?_⟩, hlt⟩
  have h3 := three_pow_succ_dvd_two_pow_three_pow_add_one (a + 1)
  have hdiv : ((3 ^ (a + 1) : ℕ) : ℤ) ∣ ((3 ^ (a + 2) : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (pow_dvd_pow 3 (Nat.le_succ _))
  simpa [sub_neg_eq_add] using hdiv.trans h3

/-- Case `k = 2 ^ i` (`i ≥ 1`, Quanyu Tang 2025 / Graham–Lehmer–Lehmer):
`solutionSet ((2 : ℤ) ^ i)` is infinite. Proved using `n = i * p` where
`p ≡ 1 [MOD orderOf (2 : ZMod m)]` via `Nat.exists_prime_gt_modEq_one`. -/
theorem erdos_479_two_pow {i : ℕ} (hi : 1 ≤ i) :
    (solutionSet ((2 : ℤ) ^ i)).Infinite := by
  have hk_ne : ((2 : ℤ) ^ i) ≠ 1 := by
    have : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ i := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hi
    omega
  rw [solutionSet_eq_A hk_ne]
  obtain ⟨s, m, hm_odd, hi_eq⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (by omega : i ≠ 0) 2 (by norm_num)
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    simp at hi_eq
    omega
  have hm_cop2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd
  have : NeZero m := ⟨hm_pos.ne'⟩
  let d : ℕ := orderOf (2 : ZMod m)
  have hd_dvd_tot : d ∣ m.totient := by
    have hpow_tot : (2 : ZMod m) ^ m.totient = 1 := by
      have hmod_tot : (2 : ℕ) ^ m.totient ≡ 1 [MOD m] := Nat.ModEq.pow_totient hm_cop2
      rw [← ZMod.natCast_eq_natCast_iff] at hmod_tot
      simpa using hmod_tot
    exact orderOf_dvd_iff_pow_eq_one.mpr hpow_tot
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_tot (Nat.totient_pos.2 hm_pos)
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨p, hp, hgt, hmod⟩ := Nat.exists_prime_gt_modEq_one (max a i) hd_pos.ne'
  have hpi : i < p := lt_of_le_of_lt (le_max_right a i) hgt
  have hpa : a < i * p := by
    have h1 : a < p := lt_of_le_of_lt (le_max_left a i) hgt
    exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_left p hi)
  have hcop_ip : Nat.Coprime i p :=
    (hp.coprime_iff_not_dvd.mpr fun hdiv => absurd (Nat.le_of_dvd (by omega) hdiv) (by omega)).symm
  refine ⟨i * p, ⟨Nat.mul_pos hi hp.pos, ?_⟩, hpa⟩
  have hcopZ : IsCoprime (i : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_ip
  push_cast
  refine hcopZ.mul_dvd ?_ ?_
  · -- Divisibility by `i = 2 ^ s * m`
    have hsub : (2 : ℤ) ^ (i * p) - (2 : ℤ) ^ i = (2 : ℤ) ^ i * ((2 : ℤ) ^ (i * (p - 1)) - 1) := by
      have hp1 : i * p = i + i * (p - 1) := by
        have hpos_p : 1 ≤ p := hp.one_lt.le
        calc i * p = i * (1 + (p - 1)) := by congr 1; omega
          _ = i + i * (p - 1) := by ring
      rw [hp1, pow_add]
      ring
    rw [hsub]
    have hcop_sm : Nat.Coprime (2 ^ s) m := hm_cop2.pow_left s
    have hcop_smZ : IsCoprime ((2 ^ s : ℕ) : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_sm
    have hiZ : (i : ℤ) = ((2 ^ s : ℕ) : ℤ) * (m : ℤ) := by exact_mod_cast hi_eq
    rw [hiZ]
    refine hcop_smZ.mul_dvd ?_ ?_
    · refine dvd_mul_of_dvd_left ?_ _
      have hs_le_i : s ≤ i := by
        have hs2 : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
        have h2s_le : 2 ^ s ≤ i := by
          rw [hi_eq]
          exact Nat.le_mul_of_pos_right _ hm_pos
        exact hs2.trans h2s_le
      push_cast
      exact pow_dvd_pow (2 : ℤ) hs_le_i
    · refine dvd_mul_of_dvd_right ?_ _
      have hd_dvd_p1 : d ∣ p - 1 := (Nat.modEq_iff_dvd' hp.pos).mp hmod.symm
      have hd_dvd_ip1 : d ∣ i * (p - 1) := dvd_mul_of_dvd_right hd_dvd_p1 i
      have hpow1 : (2 : ZMod m) ^ (i * (p - 1)) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp hd_dvd_ip1
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hpow1, sub_self]
  · -- Divisibility by `p` via Fermat's Little Theorem
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [mul_comm, pow_mul, ZMod.pow_card, sub_self]

end ProofGen.Erdos479
