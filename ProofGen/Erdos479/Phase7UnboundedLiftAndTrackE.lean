module

public import ProofGen.Erdos479.Phase6LiftingDichotomy
public import ProofGen.Erdos479.TrackFAnalyticDynamics

/-!
# Erdős Problem 479: Phase 7 — Lifting Bounds & Independent Track E Attacks

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module formalizes Phase 7 Track A and Track E theorems:

1. **Quadratic Character Obstructions (`odd` `k` and reciprocal prime pairs):**
   - `legendre_two_mul_k_eq_one_of_odd_dvd_mem_A`: for odd `k` (`k % 2 = 1`), any odd prime
     `p ∣ n ∈ A k` satisfies `((2 * k : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1`, excluding all
     primes with Legendre symbol `(2k / p) = -1`.
   - `legendre_two_mul_k_eq_one_of_reciprocal_pair`: for ANY `k : ℤ` and any distinct odd
     primes `(p, q)` with `(q : ℤ) ∣ 2^p - k` and `(p : ℤ) ∣ 2^q - k`, both `p` and `q`
     satisfy `((2 * k : ℤ) : ZMod r) ^ ((r - 1) / 2) = 1`.
2. **Outside-Order-Index Prime Divisibility Bound:**
   - `orderOf_k_dvd_outsideOrderIndex`: for `n ∈ A k` and odd prime `p ∣ n`,
     `orderOf (k : ZMod p) ∣ outsideOrderIndex n` (and hence `≤ outsideOrderIndex n`).
3. **Independent Carmichael-Exponent Alignment Criterion (Track E2):**
   - `carmichael_alignment_mem_A`: odd `n` dividing `2^s - k` with `orderOf (2 : ZMod (p^e)) ∣
     Int.natAbs (n - s)` for all `p^e ∣ n` lies in `A k`.
   - `finite_carmichael_alignment_s_one`: for `k ≠ 2`, fixed `s = 1` admits only finitely many
     such `n`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Quadratic Character Obstructions (Tracks A & E) -/

private lemma zmod_two_mul_k_half_pow_eq_one {k : ℤ} {p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he_odd : Odd e)
    (hdvd : (p : ℤ) ∣ (2 : ℤ) ^ e - k) :
    ((2 * k : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdvd
  push_cast at hz
  have h2e_k : (2 : ZMod p) ^ e = (k : ZMod p) := sub_eq_zero.mp hz
  obtain ⟨m, rfl⟩ := he_odd
  have h2k : ((2 * k : ℤ) : ZMod p) = ((2 : ZMod p) ^ (m + 1)) ^ 2 := by
    push_cast
    rw [← h2e_k]
    ring
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h0 => hp2 (by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have hbase_ne0 : (2 : ZMod p) ^ (m + 1) ≠ 0 := pow_ne_zero _ h2ne0
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp_sub : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨t, ht⟩ := hp_odd
    omega
  rw [h2k, ← pow_mul, hp_sub]
  exact ZMod.pow_card_sub_one_eq_one hbase_ne0

/-- **Quadratic Character Obstruction for Odd `k`:**
For every odd `k : ℤ` (`k % 2 = 1`), every odd prime `p ∣ n ∈ A k` satisfies
`((2 * k : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1` (so `(2k / p) = +1`). -/
theorem legendre_two_mul_k_eq_one_of_odd_dvd_mem_A {k : ℤ} (hkodd : k % 2 = 1)
    {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hn : n ∈ A k) :
    ((2 * k : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1 := by
  have hn_odd : Odd n := odd_of_mem_A_of_odd hkodd hn
  have hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ n - k := (Int.natCast_dvd_natCast.mpr hpn).trans hn.2
  exact zmod_two_mul_k_half_pow_eq_one hp hp2 hn_odd hpdvd

/-- **Quadratic Character Obstruction for Reciprocal Prime Pairs (Any `k : ℤ`):**
For ANY `k : ℤ` (even or odd) and any odd primes `p, q` with `(q : ℤ) ∣ 2^p - k` and
`(p : ℤ) ∣ 2^q - k`, both primes satisfy `((2 * k : ℤ) : ZMod r) ^ ((r - 1) / 2) = 1`. -/
theorem legendre_two_mul_k_eq_one_of_reciprocal_pair {k : ℤ} {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hqdvd : (q : ℤ) ∣ (2 : ℤ) ^ p - k) (hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ q - k) :
    ((2 * k : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1 ∧
      ((2 * k : ℤ) : ZMod q) ^ ((q - 1) / 2) = 1 :=
  ⟨zmod_two_mul_k_half_pow_eq_one hp hp2 (hq.odd_of_ne_two hq2) hpdvd,
   zmod_two_mul_k_half_pow_eq_one hq hq2 (hp.odd_of_ne_two hp2) hqdvd⟩

/-! ## 2. Outside-Order-Index Prime Divisibility Bound -/

/-- For every `n ∈ A k` and odd prime `p ∣ n`, `orderOf (k : ZMod p) ∣ outsideOrderIndex n`. -/
theorem orderOf_k_dvd_outsideOrderIndex {k : ℤ} {n p : ℕ}
    (hn : n ∈ A k) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) :
    orderOf (k : ZMod p) ∣ outsideOrderIndex n := by
  rw [← orderOf_k_mod_oddPart_eq_outsideOrderIndex hn]
  have ho_pos : 0 < oddPart n := oddPart_pos hn.1
  have : NeZero (oddPart n) := ⟨ho_pos.ne'⟩
  have hcop : Nat.Coprime (2 ^ n.factorization 2) p :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm).pow_left _
  have hpo : p ∣ oddPart n :=
    hcop.symm.dvd_of_dvd_mul_left (by rw [two_pow_mul_oddPart]; exact hpn)
  have : Fact p.Prime := ⟨hp⟩
  let φ := ZMod.castHom hpo (ZMod p)
  rw [orderOf_dvd_iff_pow_eq_one]
  have h1 : (k : ZMod (oddPart n)) ^ orderOf (k : ZMod (oddPart n)) = 1 := pow_orderOf_eq_one _
  have h2 : φ ((k : ZMod (oddPart n)) ^ orderOf (k : ZMod (oddPart n))) = φ 1 := by rw [h1]
  rw [map_pow, map_one, map_intCast] at h2
  exact h2

/-! ## 3. Independent Carmichael-Exponent Alignment Criterion (Track E2) -/

/-- **Carmichael-Order Alignment Criterion (Track E2):**
If `n` is odd, `(n : ℤ) ∣ 2 ^ s - k`, and for every odd prime power `p ^ e ∣ n` (`1 ≤ e`),
`orderOf (2 : ZMod (p ^ e)) ∣ Int.natAbs ((n : ℤ) - s)`, then `n ∈ A k`. -/
theorem carmichael_alignment_mem_A {k : ℤ} {s n : ℕ} (hn_odd : Odd n)
    (hdvd : (n : ℤ) ∣ (2 : ℤ) ^ s - k)
    (hcar : ∀ p e : ℕ, p.Prime → p ≠ 2 → 1 ≤ e → p ^ e ∣ n →
      orderOf (2 : ZMod (p ^ e)) ∣ Int.natAbs ((n : ℤ) - s)) :
    n ∈ A k := by
  have hn_pos : 0 < n := hn_odd.pos
  refine ⟨hn_pos, ?_⟩
  have hprod_dvd : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, ((p ^ n.factorization p : ℕ) : ℤ) ∣ (2 : ℤ) ^ n - k) →
      ((∏ p ∈ P, p ^ n.factorization p : ℕ) : ℤ) ∣ (2 : ℤ) ^ n - k := by
    intro P
    induction P using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert r u hru ih =>
      intro hPr hall
      have hr := hPr r (Finset.mem_insert_self r u)
      have hu : ∀ p ∈ u, p.Prime := fun p hp => hPr p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime (r ^ n.factorization r) (∏ p ∈ u, p ^ n.factorization p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hne : r ≠ p := by rintro rfl; exact hru hp
        exact ((Nat.coprime_primes hr (hu p hp)).mpr hne).pow _ _
      rw [Finset.prod_insert hru, Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd
        (hall r (Finset.mem_insert_self r u))
        (ih hu fun p hp => hall p (Finset.mem_insert_of_mem hp))
  have hn_eq := Nat.prod_primeFactors_pow_factorization hn_pos.ne'
  conv_lhs => rw [hn_eq]
  refine hprod_dvd n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2n : 2 ∣ n := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨u, hu⟩ := hn_odd; omega
  have he_pos : 1 ≤ n.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hpr hn_pos.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hpe_dvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hord_dvd := hcar p (n.factorization p) hpr hp2 he_pos hpe_dvd
  have hmod : n ≡ s [MOD orderOf (2 : ZMod (p ^ n.factorization p))] := by
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
    have h1 : ((orderOf (2 : ZMod (p ^ n.factorization p)) : ℕ) : ℤ) ∣
        ((Int.natAbs ((n : ℤ) - s) : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hord_dvd
    have h2 : ((Int.natAbs ((n : ℤ) - s) : ℕ) : ℤ) ∣ (s : ℤ) - n := by
      rw [← neg_sub (n : ℤ) s]
      exact dvd_neg.mpr (Int.natAbs_dvd.mpr (dvd_refl _))
    exact h1.trans h2
  have : NeZero (p ^ n.factorization p) := ⟨(pow_pos hpr.pos _).ne'⟩
  have hcop2p : Nat.Coprime 2 (p ^ n.factorization p) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2p).symm).pow_right
      (n.factorization p)
  have h2_eq : (2 : ZMod (p ^ n.factorization p)) ^ n =
      (2 : ZMod (p ^ n.factorization p)) ^ s := by
    let d := orderOf (2 : ZMod (p ^ n.factorization p))
    have hd_pos : 0 < d := by
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime 2 (p ^ n.factorization p)).mpr hcop2p
      have hu2 : (u : ZMod (p ^ n.factorization p)) = 2 := by simpa using hu
      dsimp [d]
      rw [← hu2, orderOf_units]
      exact orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
    have hpow_d : (2 : ZMod (p ^ n.factorization p)) ^ d = 1 := pow_orderOf_eq_one _
    have hred : ∀ m : ℕ, (2 : ZMod (p ^ n.factorization p)) ^ m =
        (2 : ZMod (p ^ n.factorization p)) ^ (m % d) := by
      intro m
      conv_lhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, hpow_d, one_pow, one_mul]
    rw [hred n, show n % d = s % d from hmod, ← hred]
  have hpe_dvd_s : ((p ^ n.factorization p : ℕ) : ℤ) ∣ (2 : ℤ) ^ s - k :=
    (Int.natCast_dvd_natCast.mpr hpe_dvd).trans hdvd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ n.factorization p)).2 hpe_dvd_s
  push_cast at hz
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rwa [h2_eq]

/-- Fixed-`s = 1` Carmichael pseudoprimes dividing `2 - k` are finite whenever `k ≠ 2`. -/
theorem finite_carmichael_alignment_s_one {k : ℤ} (hk2 : k ≠ 2) :
    { n : ℕ | Odd n ∧ (n : ℤ) ∣ (2 : ℤ) - k }.Finite := by
  refine (Set.finite_Iic (2 - k).natAbs).subset ?_
  intro n ⟨hn_odd, hdvd⟩
  change n ≤ (2 - k).natAbs
  have hne : (2 : ℤ) - k ≠ 0 := sub_ne_zero.mpr hk2.symm
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp (by simpa using hdvd))

end ProofGen.Erdos479
