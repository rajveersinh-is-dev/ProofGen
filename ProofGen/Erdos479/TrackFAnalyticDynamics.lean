module

public import ProofGen.Erdos479.Statement
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Units

/-!
# Erdős Problem 479: Track F — Analytic NT & dynamical systems modulo composite integers

Independent Track F formalization. This module intentionally imports only the
basic statement file (`Statement.lean`), not any Phase 5 reduction module.

Contents, separating elementary algebra (proved here) from analytic input
(isolated as explicit hypotheses):

1. `trackF_prime_dvd_two_sub_k`: a prime solution `p ∈ A k` forces `p ∣ 2 - k`;
   hence prime solutions are finite unless `k = 2`.
2. `trackF_tk_mem_iff_pow_eq_one`: for `m = 2 ^ n - k` with `gcd(2, m) = 1`,
   `m ∈ A k ↔ (2 : ZMod m) ^ (m - n) = 1`. This is the exact one-step dynamical
   (fixed-exponent) criterion for the orbit map `T_k(n) = 2 ^ n - k`.
3. `trackF_orderOf_two_dvd_sub_of_prime_dvd`: necessary condition
   `ord_p(2) ∣ m - n` for every odd prime `p ∣ m`.
4. `trackF_tk_prime_image_not_mem`: a large prime image `m = 2 ^ n - k`
   (with `|k - 2| < m`, `k ≠ 2`) can never lie in `A k`.
5. `TrackFPairHypothesis` and `trackF_infinite_of_pairHypothesis`: an exact
   conditional reduction. Arbitrarily large distinct prime pairs `(p, q)` with
   `q ∣ 2 ^ p - k` and `p ∣ 2 ^ q - k` imply `(A k).Infinite`. The remaining
   analytic bottleneck (producing such pairs, cf. the accompanying report)
   is not asserted here.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- Cast form of `(m : ℤ) ∣ 2 ^ n - k` in `ZMod m`. -/
private lemma trackF_zmod_pow_eq_of_dvd {k : ℤ} {m n : ℕ}
    (h : (m : ℤ) ∣ (2 : ℤ) ^ n - k) : (2 : ZMod m) ^ n = (k : ZMod m) := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).2 h
  push_cast at hz
  exact sub_eq_zero.mp hz

/-- Reverse cast form: `(2 : ZMod m) ^ n = k` gives `(m : ℤ) ∣ 2 ^ n - k`. -/
private lemma trackF_dvd_of_zmod_pow_eq {k : ℤ} {m n : ℕ}
    (h : (2 : ZMod m) ^ n = (k : ZMod m)) : (m : ℤ) ∣ (2 : ℤ) ^ n - k := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [h, sub_self]

/-- A prime solution `p ∈ A k` forces `p ∣ 2 - k` (Fermat's little theorem). -/
theorem trackF_prime_dvd_two_sub_k {k : ℤ} {p : ℕ} (hp : p.Prime) (h : p ∈ A k) :
    (p : ℤ) ∣ (2 : ℤ) - k := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpow : (2 : ZMod p) ^ p = (k : ZMod p) := trackF_zmod_pow_eq_of_dvd h.2
  rw [ZMod.pow_card] at hpow
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hpow, sub_self]

/-- For `k ≠ 2`, there are only finitely many prime solutions in `A k`. -/
theorem trackF_finite_prime_mem_A {k : ℤ} (hk : k ≠ 2) :
    {p : ℕ | p.Prime ∧ p ∈ A k}.Finite := by
  refine (Set.finite_Iic ((2 : ℤ) - k).natAbs).subset ?_
  rintro p ⟨hp, hA⟩
  have hdvd : (p : ℤ) ∣ (2 : ℤ) - k := trackF_prime_dvd_two_sub_k hp hA
  have hne : (2 : ℤ) - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
  have hnat : p ∣ (2 - k).natAbs := Int.natCast_dvd.mp hdvd
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hnat

/-- Exact one-step criterion for the dynamical map `T_k(n) = 2 ^ n - k`:
if `(m : ℤ) = 2 ^ n - k`, `n ≤ m` and `gcd(2, m) = 1`, then
`m ∈ A k ↔ (2 : ZMod m) ^ (m - n) = 1`. -/
theorem trackF_tk_mem_iff_pow_eq_one {k : ℤ} {n m : ℕ}
    (hm : (m : ℤ) = (2 : ℤ) ^ n - k) (hnm : n ≤ m)
    (hcop : Nat.Coprime 2 m) (hmpos : 0 < m) :
    m ∈ A k ↔ (2 : ZMod m) ^ (m - n) = 1 := by
  have hmn_dvd : (m : ℤ) ∣ (2 : ℤ) ^ n - k := by rw [← hm]
  have h2n : (2 : ZMod m) ^ n = (k : ZMod m) := trackF_zmod_pow_eq_of_dvd hmn_dvd
  have hu : IsUnit (2 : ZMod m) := by
    have h := (ZMod.isUnit_iff_coprime 2 m).mpr hcop
    simpa using h
  constructor
  · intro hmA
    have h2m : (2 : ZMod m) ^ m = (k : ZMod m) := trackF_zmod_pow_eq_of_dvd hmA.2
    have heq : (2 : ZMod m) ^ n * (2 : ZMod m) ^ (m - n) = (2 : ZMod m) ^ n * 1 := by
      have hsplit : (2 : ZMod m) ^ m = (2 : ZMod m) ^ n * (2 : ZMod m) ^ (m - n) := by
        rw [← pow_add, Nat.add_sub_cancel' hnm]
      rw [mul_one, ← hsplit, h2m, h2n]
    exact hu.pow n |>.mul_left_cancel heq
  · intro hpow
    have h2m : (2 : ZMod m) ^ m = (k : ZMod m) := by
      have hsplit : (2 : ZMod m) ^ m = (2 : ZMod m) ^ n * (2 : ZMod m) ^ (m - n) := by
        rw [← pow_add, Nat.add_sub_cancel' hnm]
      rw [hsplit, hpow, mul_one, h2n]
    exact ⟨hmpos, trackF_dvd_of_zmod_pow_eq h2m⟩

/-- Necessary order condition: if `m = 2 ^ n - k` lies in `A k` and `p` is an
odd prime dividing `m`, then `ord_p(2) ∣ m - n`. -/
theorem trackF_orderOf_two_dvd_sub_of_prime_dvd {k : ℤ} {n m p : ℕ}
    (hm : (m : ℤ) = (2 : ℤ) ^ n - k) (hmA : m ∈ A k)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpdvd : p ∣ m) (hnm : n ≤ m) :
    orderOf (2 : ZMod p) ∣ m - n := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpm : (p : ℤ) ∣ (2 : ℤ) ^ m - k :=
    (Int.natCast_dvd_natCast.mpr hpdvd).trans hmA.2
  have hpn : (p : ℤ) ∣ (2 : ℤ) ^ n - k :=
    (Int.natCast_dvd_natCast.mpr hpdvd).trans (by rw [← hm])
  have h2m : (2 : ZMod p) ^ m = (k : ZMod p) := trackF_zmod_pow_eq_of_dvd hpm
  have h2n : (2 : ZMod p) ^ n = (k : ZMod p) := trackF_zmod_pow_eq_of_dvd hpn
  have h2ne : (2 : ZMod p) ≠ 0 := by
    have hcop : Nat.Coprime 2 p := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    have hu : IsUnit (2 : ZMod p) := by simpa using (ZMod.isUnit_iff_coprime 2 p).mpr hcop
    exact hu.ne_zero
  have hpow1 : (2 : ZMod p) ^ (m - n) = 1 := by
    have heq : (2 : ZMod p) ^ n * (2 : ZMod p) ^ (m - n) = (2 : ZMod p) ^ n * 1 := by
      have hsplit : (2 : ZMod p) ^ m = (2 : ZMod p) ^ n * (2 : ZMod p) ^ (m - n) := by
        rw [← pow_add, Nat.add_sub_cancel' hnm]
      rw [mul_one, ← hsplit, h2m, h2n]
    exact mul_left_cancel₀ (pow_ne_zero n h2ne) heq
  exact orderOf_dvd_iff_pow_eq_one.mpr hpow1

/-- Prime-image obstruction: a prime value `m = 2 ^ n - k` with `m ≠ 2`,
`k ≠ 2` and `|k - 2| < m` cannot belong to `A k`. In particular, a `T_k`-orbit
in `A k` cannot pass through a large prime image. -/
theorem trackF_tk_prime_image_not_mem {k : ℤ} {n m : ℕ}
    (hm : (m : ℤ) = (2 : ℤ) ^ n - k) (hmprime : m.Prime) (hm2 : m ≠ 2)
    (hn1 : 1 ≤ n) (hnm : n ≤ m) (hk2 : k ≠ 2) (hlt : (k - 2).natAbs < m) :
    m ∉ A k := by
  intro hmA
  haveI : Fact m.Prime := ⟨hmprime⟩
  have hord_sub : orderOf (2 : ZMod m) ∣ m - n :=
    trackF_orderOf_two_dvd_sub_of_prime_dvd hm hmA hmprime hm2 (dvd_refl m) hnm
  have h2ne : (2 : ZMod m) ≠ 0 := by
    have hcop : Nat.Coprime 2 m := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd hmprime).mpr
        (fun h => hm2 ((Nat.prime_dvd_prime_iff_eq hmprime Nat.prime_two).mp h))
    have hu : IsUnit (2 : ZMod m) := by simpa using (ZMod.isUnit_iff_coprime 2 m).mpr hcop
    exact hu.ne_zero
  have hord_pred : orderOf (2 : ZMod m) ∣ m - 1 :=
    ZMod.orderOf_dvd_card_sub_one h2ne
  have hord_npred : orderOf (2 : ZMod m) ∣ n - 1 := by
    have hsub := Nat.dvd_sub hord_pred hord_sub
    have heq : (m - 1) - (m - n) = n - 1 := by omega
    rwa [heq] at hsub
  have hpow_npred : (2 : ZMod m) ^ (n - 1) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp hord_npred
  have h2n_eq : (2 : ZMod m) ^ n = 2 := by
    conv_lhs => rw [show n = 1 + (n - 1) by omega]
    rw [pow_add, hpow_npred, mul_one, pow_one]
  have hmn_dvd : (m : ℤ) ∣ (2 : ℤ) ^ n - k := by rw [← hm]
  have h2n : (2 : ZMod m) ^ n = (k : ZMod m) := trackF_zmod_pow_eq_of_dvd hmn_dvd
  have hkcast : (k : ZMod m) = (2 : ZMod m) := by rw [← h2n, h2n_eq]
  have hdvd : (m : ℤ) ∣ k - 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hkcast, sub_self]
  have hnat : m ∣ (k - 2).natAbs := Int.natCast_dvd.mp hdvd
  have hle : m ≤ (k - 2).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hk2)) hnat
  exact (not_le_of_gt hlt) hle

/-- Analytic pair hypothesis (Track F): arbitrarily large distinct prime pairs
`(p, q)` with `q ∣ 2 ^ p - k` and `p ∣ 2 ^ q - k`. This is a statement purely
about prime divisors of exponential values; it does not mention `A k`. -/
def TrackFPairHypothesis (k : ℤ) : Prop :=
  ∀ B : ℕ, ∃ p q : ℕ, B < p ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧
    (q : ℤ) ∣ (2 : ℤ) ^ p - k ∧ (p : ℤ) ∣ (2 : ℤ) ^ q - k

/-- Elementary algebra: a pair satisfying the two displayed divisibilities
gives `p * q ∈ A k` (Fermat's little theorem at each prime). -/
theorem trackF_pair_mem_A {k : ℤ} {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hqdvd : (q : ℤ) ∣ (2 : ℤ) ^ p - k) (hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ q - k) :
    p * q ∈ A k := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  refine ⟨Nat.mul_pos hp.pos hq.pos, ?_⟩
  have hcop_nat : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hcopZ : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_nat
  have hcast : ((p * q : ℕ) : ℤ) = (p : ℤ) * (q : ℤ) := by push_cast; ring
  rw [hcast]
  refine hcopZ.mul_dvd ?_ ?_
  · -- divisibility by `p`, using `p ∣ 2 ^ q - k`
    have h2q : (2 : ZMod p) ^ q = (k : ZMod p) := trackF_zmod_pow_eq_of_dvd hpdvd
    have hpow : (2 : ZMod p) ^ (p * q) = (k : ZMod p) := by
      calc (2 : ZMod p) ^ (p * q) = (2 : ZMod p) ^ (q * p) := by rw [mul_comm]
        _ = ((2 : ZMod p) ^ q) ^ p := by rw [pow_mul]
        _ = (k : ZMod p) ^ p := by rw [h2q]
        _ = (k : ZMod p) := ZMod.pow_card _
    exact trackF_dvd_of_zmod_pow_eq hpow
  · -- divisibility by `q`, using `q ∣ 2 ^ p - k`
    have h2p : (2 : ZMod q) ^ p = (k : ZMod q) := trackF_zmod_pow_eq_of_dvd hqdvd
    have hpow : (2 : ZMod q) ^ (p * q) = (k : ZMod q) := by
      calc (2 : ZMod q) ^ (p * q) = ((2 : ZMod q) ^ p) ^ q := by rw [pow_mul]
        _ = (k : ZMod q) ^ q := by rw [h2p]
        _ = (k : ZMod q) := ZMod.pow_card _
    exact trackF_dvd_of_zmod_pow_eq hpow

/-- Exact conditional reduction: the analytic pair hypothesis implies
`(A k).Infinite`. No analytic assertion is proved here; all prime-pair
existence is isolated in `TrackFPairHypothesis`. -/
theorem trackF_infinite_of_pairHypothesis {k : ℤ}
    (H : TrackFPairHypothesis k) : (A k).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  obtain ⟨p, q, hBp, hp, hq, hne, hqdvd, hpdvd⟩ := H B
  refine ⟨p * q, trackF_pair_mem_A hp hq hne hqdvd hpdvd, ?_⟩
  exact lt_of_lt_of_le hBp (Nat.le_mul_of_pos_right p hq.pos)

/-- The pair reduction in the original `solutionSet` formulation. -/
theorem trackF_solutionSet_infinite_of_pairHypothesis {k : ℤ} (hk : k ≠ 1)
    (H : TrackFPairHypothesis k) : (solutionSet k).Infinite := by
  rw [solutionSet_eq_A hk]
  exact trackF_infinite_of_pairHypothesis H

end ProofGen.Erdos479
