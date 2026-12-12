module

public import ProofGen.Erdos479.Statement
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.PrimeFin

/-!
# Erdős Problem 479: Phase 187 — The Squarefree Criterion

For a squarefree `n`, divisibility `n ∣ 2^n - k` decomposes over the primes `p ∣ n`:
since `n` is a product of pairwise coprime primes it suffices to solve the congruence
modulo each prime, and modulo a prime `p ∣ n` Fermat's little theorem
(`ZMod.pow_card : x ^ p = x`) reduces the exponent `n` to `n / p`:

`n ∣ 2^n - k ↔ ∀ p ∈ n.primeFactors, 2^(n/p) ≡ k (mod p)`.

This is the exact squarefree criterion, with the `p = 2` case included: for even `n` the
condition at `p = 2` is precisely that `k` is even (both `2^(n/2)` and `2^n` vanish mod 2).

Specializations:

* two-prime `n = p * q` (distinct primes): `n ∣ 2^n - k ↔ 2^q ≡ k (mod p) ∧ 2^p ≡ k (mod q)`
  (the classical odd two-prime form when `p, q` are odd);
* even `n = 2 * p * q` (`p, q` odd distinct primes):
  `n ∣ 2^n - k ↔ k even ∧ 4^q ≡ k (mod p) ∧ 4^p ≡ k (mod q)`.

As a parity-sharp illustration, `341 = 11 * 31` satisfies `341 ∈ solutionSet 2`
(a Poulet number), while `682 = 2 * 341` does not: its `p = 11` component fails.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- Membership in `solutionSet k` is exactly divisibility `n ∣ 2^n - k`
(the `n = 0` case is consistent: both sides mean `2^0 = k`). -/
lemma mem_solutionSet_iff_dvd {k : ℤ} {n : ℕ} :
    n ∈ solutionSet k ↔ (n : ℤ) ∣ (2 : ℤ) ^ n - k := by
  rw [solutionSet, Set.mem_ofPred_eq, Int.modEq_iff_dvd]
  have h : k - (2 : ℤ) ^ n = -((2 : ℤ) ^ n - k) := by ring
  rw [h, dvd_neg]

/-- **The squarefree criterion.** For squarefree `n`,
`n ∣ 2^n - k` iff for every prime `p ∣ n` we have `2^(n/p) ≡ k (mod p)`
(formulated in `ZMod p`). -/
theorem squarefree_dvd_two_pow_sub_iff (k : ℤ) {n : ℕ} (hn : Squarefree n) :
    ((n : ℤ) ∣ (2 : ℤ) ^ n - k) ↔
      ∀ p ∈ n.primeFactors, (2 : ZMod p) ^ (n / p) = (k : ZMod p) := by
  have hn0 : n ≠ 0 := hn.ne_zero
  constructor
  · -- Forward: reduce `2^n ≡ k (mod p)` to `2^(n/p) ≡ k (mod p)` by Fermat.
    intro hdvd p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hpz : (p : ℤ) ∣ (2 : ℤ) ^ n - k :=
      (Int.natCast_dvd_natCast.mpr hpn).trans hdvd
    have hz : (2 : ZMod p) ^ n = (k : ZMod p) := by
      have h0 : (((2 : ℤ) ^ n - k : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpz
      push_cast at h0
      exact sub_eq_zero.mp h0
    have hfermat : ∀ x : ZMod p, x ^ p = x := fun x => @ZMod.pow_card p ⟨hpp⟩ x
    calc (2 : ZMod p) ^ (n / p)
        = ((2 : ZMod p) ^ (n / p)) ^ p := (hfermat _).symm
      _ = (2 : ZMod p) ^ (n / p * p) := by rw [pow_mul]
      _ = (2 : ZMod p) ^ n := by rw [Nat.div_mul_cancel hpn]
      _ = (k : ZMod p) := hz
  · -- Backward: each prime divides `2^n - k`; squarefree `n` is their product.
    intro hall
    rcases eq_or_ne ((2 : ℤ) ^ n - k) 0 with hz0 | hz0
    · rw [hz0]; exact dvd_zero _
    · have hzn : ((2 : ℤ) ^ n - k).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz0
      rw [Int.natCast_dvd]
      refine (Nat.factorization_le_iff_dvd hn0 hzn).mp fun r => ?_
      by_cases hr : r ∈ n.primeFactors
      · have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hrdvd : r ∣ n := Nat.dvd_of_mem_primeFactors hr
        have hfacn : n.factorization r = 1 :=
          Nat.factorization_eq_one_of_squarefree hn hrp hrdvd
        have hrz : (r : ℤ) ∣ (2 : ℤ) ^ n - k := by
          have h2n : (2 : ZMod r) ^ n = (k : ZMod r) := by
            have hfermat : ∀ x : ZMod r, x ^ r = x := fun x => @ZMod.pow_card r ⟨hrp⟩ x
            calc (2 : ZMod r) ^ n
                = (2 : ZMod r) ^ (n / r * r) := by rw [Nat.div_mul_cancel hrdvd]
              _ = ((2 : ZMod r) ^ (n / r)) ^ r := by rw [pow_mul]
              _ = (k : ZMod r) ^ r := by rw [hall r hr]
              _ = (k : ZMod r) := hfermat _
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [h2n, sub_self]
        have hfacz : 1 ≤ ((2 : ℤ) ^ n - k).natAbs.factorization r :=
          (hrp.dvd_iff_one_le_factorization hzn).mp (Int.natCast_dvd.mp hrz)
        omega
      · have hfacn : n.factorization r = 0 := by
          by_cases hrp : r.Prime
          · rw [Nat.factorization_eq_zero_of_not_dvd]
            intro hrdvd
            exact hr (Nat.mem_primeFactors.mpr ⟨hrp, hrdvd, hn0⟩)
          · exact Nat.factorization_eq_zero_of_not_prime n hrp
        omega

/-- Two-prime specialization: for distinct primes `p, q`,
`p * q ∣ 2^(p*q) - k ↔ 2^q ≡ k (mod p) ∧ 2^p ≡ k (mod q)`.
For odd `p, q` this is the classical odd two-prime form; it also covers `p = 2`
(where the condition at `2` is the parity of `k`). -/
theorem two_prime_dvd_iff {k : ℤ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (((p * q : ℕ) : ℤ) ∣ (2 : ℤ) ^ (p * q) - k) ↔
      (2 : ZMod p) ^ q = (k : ZMod p) ∧ (2 : ZMod q) ^ p = (k : ZMod q) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hsq : Squarefree (p * q) :=
    (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hq.squarefree⟩
  rw [squarefree_dvd_two_pow_sub_iff k hsq]
  have hpf : (p * q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  have hpdiv : p * q / p = q := Nat.mul_div_right q hp.pos
  have hqdiv : p * q / q = p := Nat.mul_div_left p hq.pos
  rw [hpf]
  constructor
  · intro hall
    exact ⟨by simpa only [hpdiv] using hall p (by simp),
      by simpa only [hqdiv] using hall q (by simp)⟩
  · rintro ⟨h1, h2⟩ r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · simpa only [hpdiv] using h1
    · simpa only [hqdiv] using h2

/-- An integer `k` is even iff it vanishes in `ZMod 2`. -/
lemma even_iff_zmod_two_eq_zero {k : ℤ} : (k : ZMod 2) = 0 ↔ Even k := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
  norm_num

/-- Even specialization `n = 2 * p * q` with `p, q` odd distinct primes:
`n ∣ 2^n - k ↔ k even ∧ 4^q ≡ k (mod p) ∧ 4^p ≡ k (mod q)`.
The `p = 2` component is exactly the parity condition on `k` (derived, not assumed). -/
theorem two_mul_odd_two_prime_dvd_iff {k : ℤ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    (((2 * p * q : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * p * q) - k) ↔
      Even k ∧ (4 : ZMod p) ^ q = (k : ZMod p) ∧ (4 : ZMod q) ^ p = (k : ZMod q) := by
  have h2p : Nat.Coprime 2 p :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 =>
      hp2 (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp |>.mp h2).symm
  have h2q : Nat.Coprime 2 q :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 =>
      hq2 (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq |>.mp h2).symm
  have hsq : Squarefree (2 * p * q) := by
    rw [show 2 * p * q = 2 * (p * q) by ring]
    refine (Nat.squarefree_mul (h2p.mul_right h2q)).mpr ⟨Nat.prime_two.squarefree, ?_⟩
    exact (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr hpq)).mpr
      ⟨hp.squarefree, hq.squarefree⟩
  rw [squarefree_dvd_two_pow_sub_iff k hsq]
  have hpf : (2 * p * q).primeFactors = {2, p, q} := by
    have h2p0 : 2 * p ≠ 0 := Nat.mul_ne_zero (by norm_num) hp.ne_zero
    rw [show 2 * p * q = (2 * p) * q by ring,
      Nat.primeFactors_mul h2p0 hq.ne_zero, Nat.primeFactors_mul (by norm_num) hp.ne_zero,
      Nat.prime_two.primeFactors, hp.primeFactors, hq.primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hdiv2 : 2 * p * q / 2 = p * q := by
    rw [show 2 * p * q = 2 * (p * q) by ring]
    exact Nat.mul_div_right (p * q) (by norm_num)
  have hdivp : 2 * p * q / p = 2 * q := by
    rw [show 2 * p * q = (2 * q) * p by ring]
    exact Nat.mul_div_left (2 * q) hp.pos
  have hdivq : 2 * p * q / q = 2 * p := by
    exact Nat.mul_div_left (2 * p) hq.pos
  have h2base : (2 : ZMod 2) = 0 := by decide
  rw [hpf]
  constructor
  · rintro hall
    refine ⟨?_, ?_, ?_⟩
    · have h2 := hall 2 (by simp)
      rw [hdiv2, h2base,
        zero_pow (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)] at h2
      exact even_iff_zmod_two_eq_zero.mp h2.symm
    · have hpcond := hall p (by simp)
      rw [hdivp, pow_mul, show (2 : ZMod p) ^ 2 = (4 : ZMod p) by norm_num] at hpcond
      exact hpcond
    · have hqcond := hall q (by simp)
      rw [hdivq, pow_mul, show (2 : ZMod q) ^ 2 = (4 : ZMod q) by norm_num] at hqcond
      exact hqcond
  · rintro ⟨hpar, h1, h2⟩ r hr
    have hk0 : (k : ZMod 2) = 0 := even_iff_zmod_two_eq_zero.mpr hpar
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with h | h | h
    · rw [h, hdiv2, h2base, zero_pow (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)]
      exact hk0.symm
    · rw [h, hdivp, pow_mul, show (2 : ZMod p) ^ 2 = (4 : ZMod p) by norm_num]
      exact h1
    · rw [h, hdivq, pow_mul, show (2 : ZMod q) ^ 2 = (4 : ZMod q) by norm_num]
      exact h2

/-- `341 = 11 * 31` is a Poulet number: `2^341 ≡ 2 (mod 341)`. -/
theorem three_hundred_forty_one_mem_solutionSet_two : 341 ∈ solutionSet 2 := by
  rw [mem_solutionSet_iff_dvd]
  have h341 : (341 : ℕ) = 11 * 31 := by norm_num
  rw [h341, two_prime_dvd_iff (k := 2) (p := 11) (q := 31)
    (by decide) (by decide) (by norm_num)]
  exact ⟨by decide, by decide⟩

/-- `682 = 2 * 341` is NOT a solution for `k = 2`: the component at `p = 11` fails
(`4^31 ≢ 2 (mod 11)`), although `682` passes the parity condition. -/
theorem six_hundred_eighty_two_not_mem_solutionSet_two : 682 ∉ solutionSet 2 := by
  rw [mem_solutionSet_iff_dvd]
  have h682 : (682 : ℕ) = 2 * 11 * 31 := by norm_num
  rw [h682, two_mul_odd_two_prime_dvd_iff (k := 2) (p := 11) (q := 31)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)]
  rintro ⟨-, h11, -⟩
  exact absurd h11 (by decide)

end ProofGen.Erdos479

