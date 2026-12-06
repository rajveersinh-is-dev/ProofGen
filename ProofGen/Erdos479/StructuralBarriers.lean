module

public import ProofGen.Erdos479.TwoPrimeStructure
public import ProofGen.Erdos479.MultiPrimeExtensions

/-!
# Erdős Problem 479: Phase 3 Structural Obstructions & Cyclotomic Barriers

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module formalizes four sharp structural obstructions discovered in Phase 3 Cycle 3:

1. `two_adic_descent_neg_two_pow_empty`: For `i = 2 ^ a`, there is no `n ∈ A (-(2 ^ i))`
   of the form `2 ^ a * p ^ b * q ^ c` with `p, q` distinct odd primes and `b, c ≥ 1`.
2. `gcd_orderOf_dvd_of_mem_A_two_pow` & `gcd_orderOf_dvd_of_mem_A_neg_two_pow`:
   Exact `gcd(ord_p(2), ord_q(2))` divisibility bounds ruling out equal-order /
   unbounded-`gcd` two-prime constructions for `k = 2^i` (`ω_o(i) ≥ 1`) and `k = -2^i`.
3. `finite_mem_A_of_linear_order_dvd`: For `k ∉ {0} ∪ {±2^i : i ≥ 0}`, `A ≥ 1`, and `B : ℤ`,
   only finitely many `n ∈ A k` satisfy `orderOf (2 : ZMod (oddPart n)) ∣ A * n + B`,
   ruling out linear-period cyclotomic bridges (`k = ±2^i` style) on `K_remaining`.
4. `finite_mem_A_of_bounded_order_exponent`: For `k ∉ {0, -1} ∪ {2^i : i ≥ 0}` and any
   fixed `L ≥ 1`, `{n ∈ A k | ∀ p ∈ n.primeFactors \ {2}, orderOf (2 : ZMod p) ∣ L}` is
   finite (ruling out any fixed-`L` Carmichael / AGP prime pool regardless of residue `R mod L`).
-/

@[expose] public section

namespace ProofGen.Erdos479

private lemma zmod_two_pow_triple_eq {a p b q c : ℕ} [Fact p.Prime] :
    (2 : ZMod p) ^ (2 ^ a * p ^ b * q ^ c) = (2 : ZMod p) ^ (2 ^ a * q ^ c) := by
  have hexp : 2 ^ a * p ^ b * q ^ c = p ^ b * (2 ^ a * q ^ c) := by ring
  rw [hexp, pow_mul, pow_prime_pow_two_zmod]

private lemma factorization_two_eq_succ_of_dvd_two_mul_not_dvd {d x : ℕ}
    (hd : 0 < d) (hx : 0 < x) (h2 : d ∣ 2 * x) (hnot : ¬ d ∣ x) :
    d.factorization 2 = x.factorization 2 + 1 := by
  have hle_mul : d.factorization 2 ≤ (2 * x).factorization 2 :=
    (Nat.factorization_le_iff_dvd hd.ne' (by omega)).mpr h2 2
  have h2_fac : (2 * x).factorization 2 = x.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by decide) hx.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
    ring
  rw [h2_fac] at hle_mul
  by_contra hne
  have hle_x : d.factorization 2 ≤ x.factorization 2 := by omega
  apply hnot
  refine (Nat.factorization_le_iff_dvd hd.ne' hx.ne').mp fun r => ?_
  by_cases hr2 : r = 2
  · subst hr2; exact hle_x
  · have hle_r := (Nat.factorization_le_iff_dvd hd.ne' (by omega)).mpr h2 r
    rw [Nat.factorization_mul (by decide) hx.ne', Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hr2, zero_add] at hle_r
    exact hle_r

private lemma orderOf_two_dvd_pred_and_pow_sub_one {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (_hc : 1 ≤ c) :
    orderOf (2 : ZMod p) ∣ p - 1 ∧ orderOf (2 : ZMod p) ∣ p ^ c - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 (by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have hd_p1 : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hmod1 : p ≡ 1 [MOD p - 1] := ((Nat.modEq_iff_dvd' hp1).mpr dvd_rfl).symm
  have hpow1 : p ^ c ≡ 1 [MOD p - 1] := by simpa [one_pow] using hmod1.pow c
  have hp1_pc : p - 1 ∣ p ^ c - 1 := (Nat.modEq_iff_dvd' (pow_pos hp.pos c)).mp hpow1.symm
  exact ⟨hd_p1, hd_p1.trans hp1_pc⟩

private lemma mod_neg_two_pow_factorization_two {a p b q c : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (_hq2 : q ≠ 2)
    (_hb : 1 ≤ b) (hc : 1 ≤ c)
    (hdvd : (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p ^ b * q ^ c) - (-((2 : ℤ) ^ (2 ^ a)))) :
    (orderOf (2 : ZMod p)).factorization 2 = a + (q ^ c - 1).factorization 2 + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hqc_pos : 0 < q ^ c := pow_pos hq.pos c
  have hqc_gt1 : 1 < q ^ c := by
    have : 3 ≤ q := by have := hq.two_le; omega
    calc 1 < q := by omega
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ c := Nat.pow_le_pow_right hq.pos hc
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 (by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have h2i_unit : IsUnit ((2 : ZMod p) ^ (2 ^ a)) := (Ne.isUnit h2ne0).pow (2 ^ a)
  have hz : (2 : ZMod p) ^ (2 ^ a * q ^ c) + (2 : ZMod p) ^ (2 ^ a) = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdvd
    push_cast at h0
    rw [sub_neg_eq_add, zmod_two_pow_triple_eq] at h0
    exact h0
  have hsplit : 2 ^ a * q ^ c = 2 ^ a + 2 ^ a * (q ^ c - 1) := by
    calc 2 ^ a * q ^ c = 2 ^ a * (1 + (q ^ c - 1)) := by congr 1; omega
      _ = 2 ^ a + 2 ^ a * (q ^ c - 1) := by ring
  have hneg1 : (2 : ZMod p) ^ (2 ^ a * (q ^ c - 1)) = -1 := by
    rw [hsplit, pow_add] at hz
    have hfac : ((2 : ZMod p) ^ (2 ^ a * (q ^ c - 1)) + 1) * (2 : ZMod p) ^ (2 ^ a) = 0 := by
      calc ((2 : ZMod p) ^ (2 ^ a * (q ^ c - 1)) + 1) * (2 : ZMod p) ^ (2 ^ a)
          = (2 : ZMod p) ^ (2 ^ a) * (2 : ZMod p) ^ (2 ^ a * (q ^ c - 1)) +
              (2 : ZMod p) ^ (2 ^ a) := by ring
        _ = 0 := hz
    exact eq_neg_of_add_eq_zero_left (h2i_unit.mul_left_eq_zero.mp hfac)
  have h1 : (2 : ZMod p) ^ (2 * (2 ^ a * (q ^ c - 1))) = 1 := by
    rw [mul_comm, pow_mul, hneg1]
    norm_num
  have hord_dvd : orderOf (2 : ZMod p) ∣ 2 * (2 ^ a * (q ^ c - 1)) :=
    orderOf_dvd_iff_pow_eq_one.mpr h1
  have hord_ndvd : ¬ orderOf (2 : ZMod p) ∣ 2 ^ a * (q ^ c - 1) := by
    intro h
    have hpow1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hneg1] at hpow1
    have h20 : (2 : ZMod p) = 0 := by linear_combination -hpow1
    exact h2ne0 h20
  have hx_pos : 0 < 2 ^ a * (q ^ c - 1) := Nat.mul_pos (by positivity) (by omega)
  have hord_pos : 0 < orderOf (2 : ZMod p) :=
    Nat.pos_of_dvd_of_pos hord_dvd (Nat.mul_pos (by decide) hx_pos)
  have hfac2 := factorization_two_eq_succ_of_dvd_two_mul_not_dvd hord_pos hx_pos hord_dvd hord_ndvd
  have h2a_fac : (2 ^ a * (q ^ c - 1)).factorization 2 = a + (q ^ c - 1).factorization 2 := by
    rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_two, mul_one]
  omega

/-- Track A2 (`k = -2^(2^a)`): there is NO `n = 2^a * p^b * q^c ∈ A (-(2^(2^a)))`
with `p, q` odd primes and `b, c ≥ 1`. (2-adic descent obstruction.) -/
theorem two_adic_descent_neg_two_pow_empty {a p b q c : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hb : 1 ≤ b) (hc : 1 ≤ c) :
    2 ^ a * p ^ b * q ^ c ∉ A (-((2 : ℤ) ^ (2 ^ a))) := by
  intro hn
  have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p ^ b * q ^ c) - (-((2 : ℤ) ^ (2 ^ a))) :=
    (Int.natCast_dvd_natCast.mpr (by
      have hp_pb : p ∣ p ^ b := dvd_pow_self p (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp_pb _) _)).trans hn.2
  have hq_dvd : (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * q ^ c * p ^ b) - (-((2 : ℤ) ^ (2 ^ a))) := by
    have heq : 2 ^ a * q ^ c * p ^ b = 2 ^ a * p ^ b * q ^ c := by ring
    rw [heq]
    exact (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right
      (dvd_pow_self q (by omega)) _)).trans hn.2
  have hvp := mod_neg_two_pow_factorization_two hp hp2 hq hq2 hb hc hp_dvd
  have hvq := mod_neg_two_pow_factorization_two hq hq2 hp hp2 hc hb hq_dvd
  have hdp_dvd := (orderOf_two_dvd_pred_and_pow_sub_one hp hp2 hb).2
  have hdq_dvd := (orderOf_two_dvd_pred_and_pow_sub_one hq hq2 hc).2
  have hp_pos : 0 < p ^ b - 1 := by
    have : 3 ≤ p := by have := hp.two_le; omega
    have : p ≤ p ^ b := Nat.le_self_pow (by omega) p
    omega
  have hq_pos : 0 < q ^ c - 1 := by
    have : 3 ≤ q := by have := hq.two_le; omega
    have : q ≤ q ^ c := Nat.le_self_pow (by omega) q
    omega
  have hdp_pos : 0 < orderOf (2 : ZMod p) := Nat.pos_of_dvd_of_pos hdp_dvd hp_pos
  have hdq_pos : 0 < orderOf (2 : ZMod q) := Nat.pos_of_dvd_of_pos hdq_dvd hq_pos
  have hle_p : (orderOf (2 : ZMod p)).factorization 2 ≤ (p ^ b - 1).factorization 2 :=
    (Nat.factorization_le_iff_dvd hdp_pos.ne' hp_pos.ne').mpr hdp_dvd 2
  have hle_q : (orderOf (2 : ZMod q)).factorization 2 ≤ (q ^ c - 1).factorization 2 :=
    (Nat.factorization_le_iff_dvd hdq_pos.ne' hq_pos.ne').mpr hdq_dvd 2
  omega

/-- Exact `gcd(ord_p(2), ord_q(2))` divisibility bound for `A (2^i)`:
if `2^a * p^b * q^c ∈ A (2^i)` with `b, c ≥ 1` and `i ≤ 2^a * q^c`, then
`gcd (orderOf (2 : ZMod p)) (orderOf (2 : ZMod q)) ∣ (2^a : ℤ) - i`. -/
theorem gcd_orderOf_dvd_of_mem_A_two_pow {i a p b q c : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hi_le : i ≤ 2 ^ a * q ^ c)
    (hn : 2 ^ a * p ^ b * q ^ c ∈ A ((2 : ℤ) ^ i)) :
    ((Nat.gcd (orderOf (2 : ZMod p)) (orderOf (2 : ZMod q)) : ℕ) : ℤ) ∣ (2 : ℤ) ^ a - i := by
  have : Fact p.Prime := ⟨hp⟩
  let g := Nat.gcd (orderOf (2 : ZMod p)) (orderOf (2 : ZMod q))
  have hg_dp : g ∣ orderOf (2 : ZMod p) := Nat.gcd_dvd_left _ _
  have hg_dq : g ∣ orderOf (2 : ZMod q) := Nat.gcd_dvd_right _ _
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 (by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have h2i_unit : IsUnit ((2 : ZMod p) ^ i) := (Ne.isUnit h2ne0).pow i
  have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p ^ b * q ^ c) - (2 : ℤ) ^ i :=
    (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _) _)).trans hn.2
  have hz : (2 : ZMod p) ^ (2 ^ a * q ^ c) = (2 : ZMod p) ^ i := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd
    push_cast at h0
    rw [zmod_two_pow_triple_eq] at h0
    exact sub_eq_zero.mp h0
  have hsplit : 2 ^ a * q ^ c = i + (2 ^ a * q ^ c - i) := (Nat.add_sub_cancel' hi_le).symm
  have h1 : (2 : ZMod p) ^ (2 ^ a * q ^ c - i) = 1 := by
    rw [hsplit, pow_add] at hz
    exact h2i_unit.mul_left_cancel (by simpa [mul_one] using hz)
  have hdp_dvd : orderOf (2 : ZMod p) ∣ 2 ^ a * q ^ c - i :=
    orderOf_dvd_iff_pow_eq_one.mpr h1
  have hg_dvd_diff : (g : ℤ) ∣ ((2 ^ a * q ^ c - i : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (hg_dp.trans hdp_dvd)
  have hg_qc : (g : ℤ) ∣ ((q ^ c - 1 : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (hg_dq.trans (orderOf_two_dvd_pred_and_pow_sub_one hq hq2 hc).2)
  have hqc1 : 1 ≤ q ^ c := pow_pos hq.pos c
  have hid : ((2 ^ a * q ^ c - i : ℕ) : ℤ) =
      ((2 : ℤ) ^ a - i) + (2 : ℤ) ^ a * ((q ^ c - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hi_le, Nat.cast_sub hqc1]
    push_cast
    ring
  rw [hid] at hg_dvd_diff
  have hsub := dvd_sub hg_dvd_diff (dvd_mul_of_dvd_right hg_qc ((2 : ℤ) ^ a))
  simpa using hsub

/-- Exact `gcd(ord_p(2), ord_q(2))` divisibility bound for `A (-2^i)`:
if `2^a * p^b * q^c ∈ A (-(2^i))` with `b, c ≥ 1` and `i ≤ 2^a * q^c`, then
`gcd (orderOf (2 : ZMod p)) (orderOf (2 : ZMod q)) ∣ 2 * ((2^a : ℤ) - i)`. -/
theorem gcd_orderOf_dvd_of_mem_A_neg_two_pow {i a p b q c : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hi_le : i ≤ 2 ^ a * q ^ c)
    (hn : 2 ^ a * p ^ b * q ^ c ∈ A (-((2 : ℤ) ^ i))) :
    ((Nat.gcd (orderOf (2 : ZMod p)) (orderOf (2 : ZMod q)) : ℕ) : ℤ) ∣
      2 * ((2 : ℤ) ^ a - i) := by
  have : Fact p.Prime := ⟨hp⟩
  let g := Nat.gcd (orderOf (2 : ZMod p)) (orderOf (2 : ZMod q))
  have hg_dp : g ∣ orderOf (2 : ZMod p) := Nat.gcd_dvd_left _ _
  have hg_dq : g ∣ orderOf (2 : ZMod q) := Nat.gcd_dvd_right _ _
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 (by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have h2i_unit : IsUnit ((2 : ZMod p) ^ i) := (Ne.isUnit h2ne0).pow i
  have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p ^ b * q ^ c) - (-((2 : ℤ) ^ i)) :=
    (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _) _)).trans hn.2
  have hz : (2 : ZMod p) ^ (2 ^ a * q ^ c) + (2 : ZMod p) ^ i = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd
    push_cast at h0
    rw [sub_neg_eq_add, zmod_two_pow_triple_eq] at h0
    exact h0
  have hsplit : 2 ^ a * q ^ c = i + (2 ^ a * q ^ c - i) := (Nat.add_sub_cancel' hi_le).symm
  have hneg1 : (2 : ZMod p) ^ (2 ^ a * q ^ c - i) = -1 := by
    rw [hsplit, pow_add] at hz
    have hfac : ((2 : ZMod p) ^ (2 ^ a * q ^ c - i) + 1) * (2 : ZMod p) ^ i = 0 := by
      calc ((2 : ZMod p) ^ (2 ^ a * q ^ c - i) + 1) * (2 : ZMod p) ^ i
          = (2 : ZMod p) ^ i * (2 : ZMod p) ^ (2 ^ a * q ^ c - i) + (2 : ZMod p) ^ i := by ring
        _ = 0 := hz
    exact eq_neg_of_add_eq_zero_left (h2i_unit.mul_left_eq_zero.mp hfac)
  have h1 : (2 : ZMod p) ^ (2 * (2 ^ a * q ^ c - i)) = 1 := by
    rw [mul_comm, pow_mul, hneg1]
    norm_num
  have hdp_dvd : orderOf (2 : ZMod p) ∣ 2 * (2 ^ a * q ^ c - i) :=
    orderOf_dvd_iff_pow_eq_one.mpr h1
  have hg_dvd_diff : (g : ℤ) ∣ 2 * ((2 ^ a * q ^ c - i : ℕ) : ℤ) := by
    exact_mod_cast (hg_dp.trans hdp_dvd)
  have hg_qc : (g : ℤ) ∣ ((q ^ c - 1 : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (hg_dq.trans (orderOf_two_dvd_pred_and_pow_sub_one hq hq2 hc).2)
  have hqc1 : 1 ≤ q ^ c := pow_pos hq.pos c
  have hid : 2 * ((2 ^ a * q ^ c - i : ℕ) : ℤ) =
      2 * ((2 : ℤ) ^ a - i) + (2 * (2 : ℤ) ^ a) * ((q ^ c - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hi_le, Nat.cast_sub hqc1]
    push_cast
    ring
  rw [hid] at hg_dvd_diff
  have hsub := dvd_sub hg_dvd_diff (dvd_mul_of_dvd_right hg_qc (2 * (2 : ℤ) ^ a))
  simpa using hsub

/-- No linear-exponent cyclotomic bridge on `K_remaining`:
for any `k ∉ {0} ∪ {±2^i : i ≥ 0}`, `A_coeff ≥ 1`, and `B : ℤ`, only finitely many
`n ∈ A k` satisfy `orderOf (2 : ZMod (oddPart n)) ∣ A_coeff * n + B`. -/
theorem finite_mem_A_of_linear_order_dvd {k : ℤ}
    (hk0 : k ≠ 0) (hk_pos : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (hk_neg : ∀ i : ℕ, k ≠ -((2 : ℤ) ^ i))
    {A_coeff : ℕ} (hA : 1 ≤ A_coeff) (B : ℤ) :
    { n : ℕ | n ∈ A k ∧
      (orderOf (2 : ZMod (oddPart n)) : ℤ) ∣ (A_coeff : ℤ) * n + B }.Finite := by
  let Bminus : ℕ := B.natAbs
  let Bplus : ℕ := (B + B.natAbs).toNat
  let D : ℤ := k ^ A_coeff * (2 : ℤ) ^ Bplus - (2 : ℤ) ^ Bminus
  have hD_ne0 : D ≠ 0 := by
    intro h0
    have heq : k ^ A_coeff * (2 : ℤ) ^ Bplus = (2 : ℤ) ^ Bminus := sub_eq_zero.mp h0
    have habs : k.natAbs ^ A_coeff * 2 ^ Bplus = 2 ^ Bminus := by
      have h := congrArg Int.natAbs heq
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_pow] at h
      simpa using h
    have hdvd_pow : k.natAbs ∣ 2 ^ Bminus :=
      (dvd_pow_self k.natAbs (by omega)).trans ⟨2 ^ Bplus, habs.symm⟩
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_pow
    rcases Int.natAbs_eq k with hpos | hneg
    · apply hk_pos i
      rw [hpos, hi]
      push_cast
      rfl
    · apply hk_neg i
      rw [hneg, hi]
      push_cast
      rfl
  refine (Set.finite_Iic (max B.natAbs (k.natAbs * D.natAbs))).subset ?_
  intro n ⟨hn, hord⟩
  change n ≤ max B.natAbs (k.natAbs * D.natAbs)
  by_cases hneg : (A_coeff : ℤ) * n + B < 0
  · have hAn : (n : ℤ) ≤ (A_coeff : ℤ) * n := by
      have hA1 : (1 : ℤ) ≤ (A_coeff : ℤ) := by exact_mod_cast hA
      nlinarith
    have hB : -B ≤ (B.natAbs : ℤ) := by omega
    have hn_le : n ≤ B.natAbs := by omega
    exact le_max_of_le_left hn_le
  · have hnonneg : 0 ≤ (A_coeff : ℤ) * n + B := not_lt.mp hneg
    let e : ℕ := ((A_coeff : ℤ) * n + B).toNat
    have he_cast : (e : ℤ) = (A_coeff : ℤ) * n + B := Int.toNat_of_nonneg hnonneg
    have hord_nat : orderOf (2 : ZMod (oddPart n)) ∣ e := by
      rw [← Int.natCast_dvd_natCast, he_cast]
      exact hord
    have ho_pos : 0 < oddPart n := oddPart_pos hn.1
    have : NeZero (oddPart n) := ⟨ho_pos.ne'⟩
    have h2e : (2 : ZMod (oddPart n)) ^ e = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_nat
    have h2n : (2 : ZMod (oddPart n)) ^ n = k := by
      have ho_dvd : ((oddPart n : ℕ) : ℤ) ∣ (2 : ℤ) ^ n - k :=
        (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))).trans hn.2
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (oddPart n)).2 ho_dvd
      push_cast at hz
      exact sub_eq_zero.mp hz
    have hexp_eq : e + Bminus = A_coeff * n + Bplus := by
      have hB_nonneg : 0 ≤ B + (B.natAbs : ℤ) := by omega
      have hBp : (Bplus : ℤ) = B + (B.natAbs : ℤ) := Int.toNat_of_nonneg hB_nonneg
      have hBm : (Bminus : ℤ) = (B.natAbs : ℤ) := rfl
      zify
      linarith
    have hpow_zmod : (2 : ZMod (oddPart n)) ^ (e + Bminus) =
        (2 : ZMod (oddPart n)) ^ (A_coeff * n + Bplus) := by
      rw [hexp_eq]
    rw [pow_add, h2e, one_mul, pow_add, pow_mul', h2n] at hpow_zmod
    have hD_dvd : ((oddPart n : ℕ) : ℤ) ∣ D := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast [D]
      exact sub_eq_zero.mpr hpow_zmod.symm
    have ho_le : oddPart n ≤ D.natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hD_ne0))
        (Int.natCast_dvd.mp (by simpa using hD_dvd))
    have h2_dvd_k : ((2 ^ (n.factorization 2) : ℕ) : ℤ) ∣ k :=
      two_pow_dvd_k_of_mem_A hn (Nat.ordProj_dvd n 2)
    have h2_le : 2 ^ (n.factorization 2) ≤ k.natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0))
        (Int.natCast_dvd.mp (by simpa using h2_dvd_k))
    have hn_le : n ≤ k.natAbs * D.natAbs := by
      rw [← two_pow_mul_oddPart (n := n)]
      exact Nat.mul_le_mul h2_le ho_le
    exact le_max_of_le_right hn_le

/-- General Residue-Class Pool Collapse:
for `k ∉ {0, -1} ∪ {2^i : i ≥ 0}` and any fixed `L ≥ 1`,
`{n ∈ A k | ∀ p ∈ n.primeFactors \ {2}, orderOf (2 : ZMod p) ∣ L}` is finite
(ruling out fixed-`L` Carmichael / AGP prime pools regardless of residue `R mod L`). -/
theorem finite_mem_A_of_bounded_order_exponent {k : ℤ}
    (hk0 : k ≠ 0) (hkm1 : k ≠ -1) (hk2pow : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i)
    {L : ℕ} (hL : 0 < L) :
    { n : ℕ | n ∈ A k ∧
      ∀ p ∈ n.primeFactors \ {2}, orderOf (2 : ZMod p) ∣ L }.Finite := by
  have hk1 : k ≠ 1 := by simpa using hk2pow 0
  let S : Finset ℕ := insert 2 (Finset.range (2 ^ L + k.natAbs + 1))
  refine (finite_mem_A_of_primeFactors_subset hk0 hk1 hkm1 S).subset ?_
  intro n ⟨hn, hord⟩
  refine ⟨hn, fun p hp_pf => ?_⟩
  by_cases hp2 : p = 2
  · subst hp2; simp [S]
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have : Fact p.Prime := ⟨hp⟩
    have hp_diff : p ∈ n.primeFactors \ {2} := Finset.mem_sdiff.mpr ⟨hp_pf, by simp [hp2]⟩
    have hord_L : orderOf (2 : ZMod p) ∣ L := hord p hp_diff
    let r := n % L
    have hr_lt : r < L := Nat.mod_lt n hL
    have h2r_eq : (2 : ZMod p) ^ n = (2 : ZMod p) ^ r := by
      have hsplit : n = L * (n / L) + r := (Nat.div_add_mod n L).symm
      have h1 : (2 : ZMod p) ^ L = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_L
      conv_lhs => rw [hsplit, pow_add, pow_mul, h1, one_pow, one_mul]
    have hp_dvd_n : (p : ℤ) ∣ (2 : ℤ) ^ n - k :=
      (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp_pf)).trans hn.2
    have hp_dvd_r : (p : ℤ) ∣ (2 : ℤ) ^ r - k := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd_n
      push_cast at hz
      rw [h2r_eq] at hz
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by push_cast; exact hz)
    have hne0 : (2 : ℤ) ^ r - k ≠ 0 := sub_ne_zero.mpr (hk2pow r).symm
    have hp_le : p ≤ ((2 : ℤ) ^ r - k).natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne0))
        (Int.natCast_dvd.mp (by simpa using hp_dvd_r))
    have hp_bound : p ≤ 2 ^ L + k.natAbs := by
      have htri : ((2 : ℤ) ^ r - k).natAbs ≤ ((2 : ℤ) ^ r).natAbs + k.natAbs := by
        simpa [sub_eq_add_neg, Int.natAbs_neg] using Int.natAbs_add_le ((2 : ℤ) ^ r) (-k)
      have h2r : ((2 : ℤ) ^ r).natAbs = 2 ^ r := by rw [Int.natAbs_pow]; simp
      have h2_le : 2 ^ r ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hr_lt.le
      omega
    simp only [S, Finset.mem_insert, Finset.mem_range]
    exact Or.inr (Nat.lt_succ_of_le hp_bound)

end ProofGen.Erdos479
