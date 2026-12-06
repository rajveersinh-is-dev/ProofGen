module

public import ProofGen.Erdos479.PrimeAdjoining
public import ProofGen.Erdos479.SpecialCases
public import ProofGen.Erdos479.NegTwoPow
public import ProofGen.Erdos479.StructuralTheorems

/-!
# Erdős Problem 479: Tracks A1–A3 — Bounded Odd-Prime Support and Two-Prime Growth Barrier

Let `omegaO n = #{ p ∈ n.primeFactors | p ≠ 2 }` denote the number of distinct odd prime
divisors of `n`. We establish and machine-verify:

1. **Complete One-Odd-Prime Classification (`A_le_one_infinite_iff`):**
   For EVERY integer `k : ℤ`,
   `(A k ∩ { n | omegaO n ≤ 1 }).Infinite ↔ k = 0 ∨ k = -1 ∨ ∃ a : ℕ, k = (2 : ℤ) ^ (2 ^ a)`.
   Moreover, `{ n ∈ A (-1) | omegaO n ≤ 1 }` consists precisely of powers `3 ^ m`
   (`mem_A_neg_one_omegaO_le_one_iff`), and for every Fermat-exponent power `k = 2^(2^a)`
   every `2^a * p` (odd prime `p`) lies in `A k` (`two_pow_two_pow_mul_prime_mem_A`).

2. **Exact Track A2 Infinitude Families:**
   - `A_neg_one_omegaO_eq_infinite`: For every `r ≥ 1`, `(A (-1) ∩ { n | omegaO n = r }).Infinite`
     via `3^m * ∏_{j=2}^r p_j` where `orderOf (2 : ZMod p_j) = 2 * 3^j` (from Bang's theorem).
   - `A_two_omegaO_eq_two_infinite`: `(A 2 ∩ { n | omegaO n = 2 }).Infinite` via elementary
     Aurifeuillean factorization `2^(2l) + 1 = L * R` for odd primes `l ≥ 7` (requiring neither
     Bang's theorem nor Dirichlet's theorem).

3. **Track A3 — Finite-Support-Plus-One-Prime-Power & Two-Prime-Growth Barriers:**
   - `finite_mem_A_of_primeFactors_sdiff_card_le_one`: For `k ∉ {0, -1} ∪ {2^i : i ≥ 0}` and
     any finite set `S : Finset ℕ`, `{ n ∈ A k | (n.primeFactors \ S).card ≤ 1 }.Finite`.
   - `two_primes_gt_of_infinite_subset_A`: Consequently, for every `k ∉ {0, -1} ∪ {2^i : i ≥ 1}`
     (including `k = 1` vacuously), any infinite subset `T ⊆ A k` has unbounded second-largest
     prime factor.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- The finite set of odd prime factors of `n`. -/
def oddPrimeSupport (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p ≠ 2)

/-- The number `ω_o(n)` of distinct odd prime divisors of `n`. -/
def omegaO (n : ℕ) : ℕ :=
  (oddPrimeSupport n).card

lemma mem_oddPrimeSupport {n p : ℕ} :
    p ∈ oddPrimeSupport n ↔ p ∈ n.primeFactors ∧ p ≠ 2 := by
  simp [oddPrimeSupport]

lemma omegaO_two_pow (a : ℕ) : omegaO (2 ^ a) = 0 := by
  rw [omegaO, Finset.card_eq_zero]
  ext p
  simp only [mem_oddPrimeSupport, Finset.notMem_empty, iff_false, not_and, not_not]
  intro hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ 2 ^ a := Nat.dvd_of_mem_primeFactors hp
  exact (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow hdvd)

lemma omegaO_prime_pow {p b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hb : 1 ≤ b) :
    omegaO (p ^ b) = 1 := by
  have hb0 : b ≠ 0 := by omega
  have hpf : (p ^ b).primeFactors = {p} := by
    rw [Nat.primeFactors_pow _ hb0, hp.primeFactors]
  have hsupp : oddPrimeSupport (p ^ b) = {p} := by
    ext q
    simp only [mem_oddPrimeSupport, hpf, Finset.mem_singleton]
    exact ⟨fun ⟨hq, _⟩ => hq, fun hq => ⟨hq, hq.symm ▸ hp2⟩⟩
  simp [omegaO, hsupp]

lemma omegaO_two_pow_mul_prime {a p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    omegaO (2 ^ a * p) = 1 := by
  have hmul : (2 ^ a * p).primeFactors = (2 ^ a).primeFactors ∪ p.primeFactors :=
    Nat.primeFactors_mul (by positivity) hp.ne_zero
  have hsupp : oddPrimeSupport (2 ^ a * p) = {p} := by
    ext q
    simp only [mem_oddPrimeSupport, hmul, Finset.mem_union, hp.primeFactors,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hq2 | rfl, hne2⟩
      · exfalso
        have hq_pr := Nat.prime_of_mem_primeFactors hq2
        have hq_dvd : q ∣ 2 ^ a := Nat.dvd_of_mem_primeFactors hq2
        have hq_two := (Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp
          (hq_pr.dvd_of_dvd_pow hq_dvd)
        exact hne2 hq_two
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, hp2⟩
  simp [omegaO, hsupp]

lemma pow_prime_pow_two_zmod {p b : ℕ} [Fact p.Prime] :
    (2 : ZMod p) ^ (p ^ b) = 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, pow_mul, ih, ZMod.pow_card]

/-- Exact characterization of `{ n ∈ A (-1) | omegaO n ≤ 1 }`: precisely powers of `3`. -/
theorem mem_A_neg_one_omegaO_le_one_iff {n : ℕ} :
    n ∈ A (-1) ∧ omegaO n ≤ 1 ↔ ∃ m : ℕ, n = 3 ^ m := by
  constructor
  · rintro ⟨hn, hw⟩
    rcases Nat.eq_or_lt_of_le hn.1 with rfl | hgt1
    · exact ⟨0, by norm_num⟩
    have hodd : Odd n := odd_of_mem_A_of_odd (k := -1) (by omega) hn
    have h2ndvd : ¬ 2 ∣ n := by
      intro h2
      obtain ⟨t, ht⟩ := h2
      obtain ⟨s, hs⟩ := hodd
      omega
    have h2nmem : 2 ∉ n.primeFactors := fun hmem => h2ndvd (Nat.dvd_of_mem_primeFactors hmem)
    have hsupp_eq : oddPrimeSupport n = n.primeFactors := by
      ext q
      simp only [mem_oddPrimeSupport, and_iff_left_iff_imp]
      intro hq hq2
      subst hq2
      exact h2nmem hq
    have hcard_le : n.primeFactors.card ≤ 1 := by
      simpa [omegaO, hsupp_eq] using hw
    have hnonempty : n.primeFactors.Nonempty :=
      ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩⟩
    have hcard_eq : n.primeFactors.card = 1 := by
      have hpos : 0 < n.primeFactors.card := Finset.Nonempty.card_pos hnonempty
      omega
    obtain ⟨p, hpf⟩ := Finset.card_eq_one.mp hcard_eq
    have hp_mem : p ∈ n.primeFactors := by rw [hpf]; simp
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    have hn_eq : n = p ^ n.factorization p := by
      have h := Nat.prod_primeFactors_pow_factorization hn.1.ne'
      rw [hpf, Finset.prod_singleton] at h
      exact h
    have hpow2 : (2 : ZMod p) ^ n = 2 := by
      conv_lhs => rw [hn_eq]
      exact pow_prime_pow_two_zmod
    have hdiv : (p : ℤ) ∣ (2 : ℤ) ^ n - (-1) :=
      (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp_mem)).trans hn.2
    have hz : ((2 : ZMod p) ^ n - (-1 : ℤ) : ZMod p) = 0 := by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdiv
      simpa [Int.cast_sub, Int.cast_pow, Int.cast_ofNat] using h0
    rw [hpow2] at hz
    have hp3 : ((3 : ℤ) : ZMod p) = 0 := by
      push_cast at hz ⊢
      linear_combination hz
    have hpdvd3 : (p : ℤ) ∣ 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).1 hp3
    have hp_eq3 : p = 3 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (Int.natCast_dvd_natCast.mp hpdvd3)
    subst hp_eq3
    exact ⟨n.factorization 3, hn_eq⟩
  · rintro ⟨m, rfl⟩
    refine ⟨?_, ?_⟩
    · refine ⟨by positivity, ?_⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · norm_num
      have h3 := three_pow_succ_dvd_two_pow_three_pow_add_one m
      have hdiv : ((3 ^ m : ℕ) : ℤ) ∣ ((3 ^ (m + 1) : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (pow_dvd_pow 3 (Nat.le_succ _))
      simpa [sub_neg_eq_add] using hdiv.trans h3
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [omegaO, oddPrimeSupport]
      · exact (omegaO_prime_pow Nat.prime_three (by decide) hm).le

/-- Every Fermat-exponent power `2 ^ (2 ^ a)` has `2 ^ a * p ∈ A (2 ^ (2 ^ a))`
for EVERY odd prime `p`. -/
theorem two_pow_two_pow_mul_prime_mem_A {a p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ^ a * p ∈ A ((2 : ℤ) ^ (2 ^ a)) := by
  refine ⟨Nat.mul_pos (by positivity) hp.pos, ?_⟩
  have hcop : IsCoprime ((2 ^ a : ℕ) : ℤ) (p : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr
      ((hp.coprime_iff_not_dvd.mpr fun hdiv => hp2 (by
        have := hp.dvd_of_dvd_pow hdiv
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)).symm)
  push_cast
  refine hcop.mul_dvd ?_ ?_
  · have ha_le : a ≤ 2 ^ a := Nat.lt_two_pow_self.le
    have h2a_le : 2 ^ a ≤ 2 ^ a * p := Nat.le_mul_of_pos_right _ hp.pos
    have hdvd1 : ((2 : ℤ) ^ a) ∣ (2 : ℤ) ^ (2 ^ a * p) := pow_dvd_pow 2 (ha_le.trans h2a_le)
    have hdvd2 : ((2 : ℤ) ^ a) ∣ (2 : ℤ) ^ (2 ^ a) := pow_dvd_pow 2 ha_le
    simpa using dvd_sub hdvd1 hdvd2
  · have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [mul_comm, pow_mul, ZMod.pow_card, sub_self]

/-- Complete Track A1 classification:
`A(k) ∩ {n | ω_o(n) ≤ 1}` is infinite iff `k ∈ {0, -1} ∪ {2^(2^a) : a ≥ 0}`. -/
theorem A_le_one_infinite_iff (k : ℤ) :
    (A k ∩ { n : ℕ | omegaO n ≤ 1 }).Infinite ↔
      k = 0 ∨ k = -1 ∨ ∃ a : ℕ, k = (2 : ℤ) ^ (2 ^ a) := by
  constructor
  · intro hInf
    by_contra hnot
    have hk0 : k ≠ 0 := fun h => hnot (Or.inl h)
    have hkm1 : k ≠ -1 := fun h => hnot (Or.inr (Or.inl h))
    have hkferm : ∀ a : ℕ, k ≠ (2 : ℤ) ^ (2 ^ a) := fun a h => hnot (Or.inr (Or.inr ⟨a, h⟩))
    by_cases hk1 : k = 1
    · subst hk1
      have hsub : A 1 ∩ { n : ℕ | omegaO n ≤ 1 } ⊆ ({1} : Set ℕ) :=
        fun n hn => mem_A_one_iff.mp hn.1
      exact hInf ((Set.finite_singleton 1).subset hsub)
    let S : Finset ℕ :=
      insert 2 ((Finset.range (k.natAbs + 1)).biUnion fun a =>
        ((2 : ℤ) ^ (2 ^ a) - k).natAbs.primeFactors)
    have hfin := finite_mem_A_of_primeFactors_subset hk0 hk1 hkm1 S
    have hsub : A k ∩ { n : ℕ | omegaO n ≤ 1 } ⊆ { n : ℕ | n ∈ A k ∧ n.primeFactors ⊆ S } := by
      rintro n ⟨hn, hw⟩
      refine ⟨hn, fun q hq => ?_⟩
      by_cases hq2 : q = 2
      · subst hq2; simp [S]
      have hq_supp : q ∈ oddPrimeSupport n := mem_oddPrimeSupport.mpr ⟨hq, hq2⟩
      have hcard_supp : (oddPrimeSupport n).card = 1 :=
        Nat.le_antisymm hw (Finset.card_pos.mpr ⟨q, hq_supp⟩)
      have hsupp_eq : oddPrimeSupport n = {q} := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard_supp
        have hqx : q = x := by
          have : q ∈ ({x} : Finset ℕ) := hx ▸ hq_supp
          exact Finset.mem_singleton.mp this
        rwa [← hqx] at hx
      let a := n.factorization 2
      let b := n.factorization q
      have hpf_sub : n.primeFactors ⊆ {2, q} := by
        intro r hr
        by_cases hr2 : r = 2
        · simp [hr2]
        · have : r ∈ oddPrimeSupport n := mem_oddPrimeSupport.mpr ⟨hr, hr2⟩
          rw [hsupp_eq, Finset.mem_singleton] at this
          simp [this]
      have hn_eq : n = 2 ^ a * q ^ b := by
        have hprod := Nat.prod_primeFactors_pow_factorization hn.1.ne'
        by_cases h2mem : 2 ∈ n.primeFactors
        · have hset : n.primeFactors = {2, q} := by
            refine Finset.Subset.antisymm hpf_sub fun r hr => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl <;> assumption
          have h2q : (2 : ℕ) ∉ ({q} : Finset ℕ) := by simp [Ne.symm hq2]
          rw [hset, Finset.prod_insert h2q, Finset.prod_singleton] at hprod
          exact hprod
        · have hset : n.primeFactors = {q} := by
            refine Finset.Subset.antisymm (fun r hr => ?_) (fun r hr => ?_)
            · have := hpf_sub hr
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl
              · exact absurd hr h2mem
              · simp
            · simp only [Finset.mem_singleton] at hr; rwa [hr]
          have ha0 : a = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h2dvd =>
            h2mem (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.1.ne'⟩))
          rw [ha0, pow_zero, one_mul]
          rw [hset, Finset.prod_singleton] at hprod
          exact hprod
      have h2a_dvd : 2 ^ a ∣ n := by rw [hn_eq]; exact dvd_mul_right _ _
      have h2a_k : ((2 ^ a : ℕ) : ℤ) ∣ k := two_pow_dvd_k_of_mem_A hn h2a_dvd
      have ha_lt : a < k.natAbs + 1 := by
        have hnat : 2 ^ a ∣ k.natAbs := Int.natCast_dvd.mp (by simpa using h2a_k)
        have hle : 2 ^ a ≤ k.natAbs :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)) hnat
        have ha2 : a < 2 ^ a := Nat.lt_two_pow_self
        omega
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have : Fact q.Prime := ⟨hqp⟩
      have hq_pow : (2 : ZMod q) ^ n = (2 : ZMod q) ^ (2 ^ a) := by
        conv_lhs => rw [hn_eq, mul_comm, pow_mul, pow_prime_pow_two_zmod]
      have hq_diff : (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a) - k := by
        have hdiv : (q : ℤ) ∣ (2 : ℤ) ^ n - k :=
          (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hq)).trans hn.2
        have hz : ((2 : ZMod q) ^ n - k : ZMod q) = 0 := by
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hdiv
          simpa [Int.cast_sub, Int.cast_pow] using h0
        rw [hq_pow] at hz
        have hz' : (((2 : ℤ) ^ (2 ^ a) - k : ℤ) : ZMod q) = 0 := by
          simpa [Int.cast_sub, Int.cast_pow] using hz
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 hz'
      have hne0 : ((2 : ℤ) ^ (2 ^ a) - k).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (hkferm a).symm)
      have hq_mem : q ∈ ((2 : ℤ) ^ (2 ^ a) - k).natAbs.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hqp, Int.natCast_dvd.mp (by simpa using hq_diff), hne0⟩
      simp only [S, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range]
      exact Or.inr ⟨a, ha_lt, hq_mem⟩
    exact hInf (hfin.subset hsub)
  · rintro (rfl | rfl | ⟨a, rfl⟩)
    · refine Set.infinite_of_forall_exists_gt fun m => ?_
      refine ⟨2 ^ (m + 1), ⟨⟨by positivity, ?_⟩, ?_⟩, ?_⟩
      · have hdvd : ((2 ^ (m + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ (m + 1)) := by
          push_cast
          exact pow_dvd_pow 2 Nat.lt_two_pow_self.le
        simpa using hdvd
      · simp [omegaO_two_pow]
      · exact lt_of_lt_of_le (Nat.lt_succ_self m) Nat.lt_two_pow_self.le
    · refine Set.infinite_of_forall_exists_gt fun m => ?_
      refine ⟨3 ^ (m + 1), ?_, ?_⟩
      · exact mem_A_neg_one_omegaO_le_one_iff.mpr ⟨m + 1, rfl⟩
      · have h1 : m + 1 ≤ 2 ^ (m + 1) := Nat.lt_two_pow_self.le
        have h2 : 2 ^ (m + 1) ≤ 3 ^ (m + 1) := Nat.pow_le_pow_left (by norm_num) _
        omega
    · refine Set.infinite_of_forall_exists_gt fun m => ?_
      obtain ⟨p, hpm, hp⟩ := Nat.exists_infinite_primes (max m 2 + 1)
      have hp2 : p ≠ 2 := by omega
      have hm_lt : m < 2 ^ a * p := by
        have hp_gt : m < p := by omega
        exact lt_of_lt_of_le hp_gt (Nat.le_mul_of_pos_left p (by positivity))
      refine ⟨2 ^ a * p, ⟨two_pow_two_pow_mul_prime_mem_A hp hp2, ?_⟩, hm_lt⟩
      change omegaO (2 ^ a * p) ≤ 1
      rw [omegaO_two_pow_mul_prime hp hp2]

/-- Track A2 (`k = -1`, arbitrary `r ≥ 1`):
For every `r ≥ 1`, `{ n ∈ A (-1) | omegaO n = r }` is infinite.
Constructed explicitly as `3 ^ m * ∏_{j=2}^r p_j` (`m ≥ r`), where `p_j` is a Bang
prime with `orderOf (2 : ZMod p_j) = 2 * 3 ^ j`. -/
theorem A_neg_one_omegaO_eq_infinite {r : ℕ} (hr : 1 ≤ r) :
    (A (-1) ∩ { n : ℕ | omegaO n = r }).Infinite := by
  have hbang : ∀ j : ℕ, 2 ≤ j → ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧
      orderOf (2 : ZMod p) = 2 * 3 ^ j ∧ (p : ℤ) ∣ (2 : ℤ) ^ (3 ^ j) + 1 := by
    intro j hj
    have hpow9 : 9 ≤ 3 ^ j := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    obtain ⟨p, hp, hord⟩ := exists_prime_orderOf_two_eq (N := 2 * 3 ^ j) (by omega) (by omega)
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h0 := pow_orderOf_eq_one (2 : ZMod 2)
      rw [hord] at h0
      have hz : (2 : ZMod 2) = 0 := rfl
      rw [hz, zero_pow (by positivity)] at h0
      exact zero_ne_one h0
    have hp3 : p ≠ 3 := by
      rintro rfl
      have h20 : (2 : ZMod 3) ≠ 0 := by decide
      have hdiv := ZMod.orderOf_dvd_card_sub_one h20
      rw [hord] at hdiv
      have := Nat.le_of_dvd (by decide) hdiv
      omega
    have : Fact p.Prime := ⟨hp⟩
    have hsq : (2 : ZMod p) ^ (3 ^ j) * (2 : ZMod p) ^ (3 ^ j) = 1 := by
      rw [← pow_add, ← two_mul, ← hord, pow_orderOf_eq_one]
    have hne1 : (2 : ZMod p) ^ (3 ^ j) ≠ 1 :=
      pow_ne_one_of_lt_orderOf (by positivity) (by omega)
    have hneg1 : (2 : ZMod p) ^ (3 ^ j) = -1 :=
      (mul_self_eq_one_iff.mp hsq).resolve_left hne1
    have hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ (3 ^ j) + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hneg1, neg_add_cancel]
    exact ⟨p, hp, hp2, hp3, hord, hpdvd⟩
  choose pf hpf_prime hpf2 hpf3 hpf_ord hpf_dvd using fun j : { j : ℕ // 2 ≤ j } =>
    hbang j.1 j.2
  let I : Finset { j : ℕ // 2 ≤ j } := (Finset.Icc 2 r).attach.map
    ⟨fun x => ⟨x.1, (Finset.mem_Icc.mp x.2).1⟩, fun a b h => by
      cases a; cases b; simp only [Subtype.mk.injEq] at h; subst h; rfl⟩
  let P : Finset ℕ := I.image pf
  have hinj : ∀ j₁ j₂ : { j : ℕ // 2 ≤ j }, pf j₁ = pf j₂ → j₁ = j₂ := by
    intro j₁ j₂ heq
    have hord_eq : 2 * 3 ^ j₁.1 = 2 * 3 ^ j₂.1 := by
      rw [← hpf_ord j₁, ← hpf_ord j₂, heq]
    have h3eq : 3 ^ j₁.1 = 3 ^ j₂.1 := by omega
    ext
    exact Nat.pow_right_injective (by norm_num) h3eq
  let Q := ∏ p ∈ P, p
  have hP_prime : ∀ p ∈ P, p.Prime := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
    exact hpf_prime j
  have hP2 : ∀ p ∈ P, p ≠ 2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
    exact hpf2 j
  have hP3 : ∀ p ∈ P, p ≠ 3 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
    exact hpf3 j
  have prime_dvd_prod : ∀ {p : ℕ} {S : Finset ℕ}, p.Prime → p ∣ ∏ q ∈ S, q → ∃ q ∈ S, p ∣ q := by
    intro p S hp hdiv
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty] at hdiv
      exact absurd hdiv hp.not_dvd_one
    | @insert a s has ih =>
      rw [Finset.prod_insert has] at hdiv
      rcases hp.dvd_mul.mp hdiv with ha | hs
      · exact ⟨a, Finset.mem_insert_self a s, ha⟩
      · obtain ⟨q, hqs, hq⟩ := ih hs
        exact ⟨q, Finset.mem_insert_of_mem hqs, hq⟩
  have hQ_odd : Odd Q := by
    have h2ndvdQ : ¬ 2 ∣ Q := by
      intro h2Q
      obtain ⟨p, hpP, h2p⟩ := prime_dvd_prod Nat.prime_two h2Q
      exact hP2 p hpP ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP_prime p hpP)).mp h2p).symm
    exact Nat.odd_iff.mpr (by omega)
  have h3_not_mem_P : 3 ∉ P := fun h3 => hP3 3 h3 rfl
  have hP_card : P.card = r - 1 := by
    rw [Finset.card_image_of_injective I hinj, Finset.card_map, Finset.card_attach]
    simp [Nat.card_Icc]
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  let m := max M r + 1
  have hm_r : r ≤ m := by omega
  have h3m_mem : 3 ^ m ∈ A (-1) := (mem_A_neg_one_omegaO_le_one_iff.mpr ⟨m, rfl⟩).1
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => (hP_prime p hp).pos
  have h3_ndvd_Q : ¬ 3 ∣ Q := by
    intro h3Q
    obtain ⟨p, hpP, h3p⟩ := prime_dvd_prod Nat.prime_three h3Q
    exact hP3 p hpP ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP_prime p hpP)).mp h3p).symm
  have hcop : Nat.Coprime (3 ^ m) Q :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3_ndvd_Q).pow_left m
  have hnQ_mem : 3 ^ m * Q ∈ A (-1) := by
    refine adjoin_coprime_of_dvd h3m_mem hQ_pos hcop ?_ ?_
    · have hprod_dvd : ∀ p ∈ P, (p : ℤ) ∣ (2 : ℤ) ^ (3 ^ m * Q) - (-1) := by
        intro p hpP
        rcases Finset.mem_image.mp hpP with ⟨j, hjI, rfl⟩
        have hj_le_r : j.1 ≤ r := by
          rcases Finset.mem_map.mp hjI with ⟨x, _, hEq⟩
          have hx_le := (Finset.mem_Icc.mp x.2).2
          cases hEq
          exact hx_le
        have hj_le_m : j.1 ≤ m := hj_le_r.trans hm_r
        have h3jm : 3 ^ j.1 ∣ 3 ^ m := Nat.pow_dvd_pow 3 hj_le_m
        have h3jmQ : 3 ^ j.1 ∣ 3 ^ m * Q := dvd_mul_of_dvd_left h3jm Q
        obtain ⟨t, ht⟩ := h3jmQ
        have ht_odd : Odd t := by
          have hpow_odd : Odd (3 ^ m * Q) :=
            (Nat.odd_iff.mpr (by
              have : 3 % 2 = 1 := rfl
              simp [Nat.pow_mod, this])).mul hQ_odd
          rw [ht] at hpow_odd
          exact (Nat.odd_mul.mp hpow_odd).2
        have hdvd_odd : (2 : ℤ) ^ (3 ^ j.1) + 1 ∣ (2 : ℤ) ^ (3 ^ m * Q) + 1 := by
          have odd_pow_dvd : ∀ s : ℕ, Odd s → ∀ x : ℤ, x + 1 ∣ x ^ s + 1 := by
            intro s hs x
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
          rw [ht, pow_mul]
          exact odd_pow_dvd t ht_odd ((2 : ℤ) ^ (3 ^ j.1))
        simpa [sub_neg_eq_add] using (hpf_dvd j).trans hdvd_odd
      rw [Int.natCast_dvd]
      have hnat : ∀ p ∈ P, p ∣ ((2 : ℤ) ^ (3 ^ m * Q) - (-1)).natAbs := fun p hp =>
        Int.natCast_dvd.mp (by simpa using hprod_dvd p hp)
      clear hprod_dvd
      suffices ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
          (∀ p ∈ S, p ∣ ((2 : ℤ) ^ (3 ^ m * Q) - (-1)).natAbs) →
          (∏ p ∈ S, p) ∣ ((2 : ℤ) ^ (3 ^ m * Q) - (-1)).natAbs from
        this P hP_prime hnat
      intro S hS_prime hS_dvd
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        have ha : a.Prime := hS_prime a (Finset.mem_insert_self a s)
        have hcop_as : Nat.Coprime a (∏ p ∈ s, p) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          have hp_prime := hS_prime p (Finset.mem_insert_of_mem hp)
          exact (Nat.coprime_primes ha hp_prime).mpr fun heq => has (heq ▸ hp)
        rw [Finset.prod_insert has]
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_as
          (hS_dvd a (Finset.mem_insert_self a s))
          (ih (fun p hp => hS_prime p (Finset.mem_insert_of_mem hp))
              (fun p hp => hS_dvd p (Finset.mem_insert_of_mem hp)))
    · rw [hQ_odd.neg_one_pow]
  have hsupp_eq : oddPrimeSupport (3 ^ m * Q) = insert 3 P := by
    have hmul : (3 ^ m * Q).primeFactors = (3 ^ m).primeFactors ∪ Q.primeFactors :=
      Nat.primeFactors_mul (by positivity) hQ_pos.ne'
    have hQ_pf : Q.primeFactors = P := by
      ext q
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hqQ, -⟩
        obtain ⟨p, hpP, hqp⟩ := prime_dvd_prod hq hqQ
        rwa [(Nat.prime_dvd_prime_iff_eq hq (hP_prime p hpP)).mp hqp]
      · intro hqP
        exact ⟨hP_prime q hqP, Finset.dvd_prod_of_mem _ hqP, hQ_pos.ne'⟩
    have h3_pf : (3 ^ m).primeFactors = {3} := by
      rw [Nat.primeFactors_pow _ (by omega), Nat.prime_three.primeFactors]
    ext q
    simp only [mem_oddPrimeSupport, hmul, h3_pf, hQ_pf, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hqP, _⟩
      · exact Or.inl rfl
      · exact Or.inr hqP
    · rintro (rfl | hqP)
      · exact ⟨Or.inl rfl, by decide⟩
      · exact ⟨Or.inr hqP, hP2 q hqP⟩
  have hw_eq : omegaO (3 ^ m * Q) = r := by
    rw [omegaO, hsupp_eq, Finset.card_insert_of_notMem h3_not_mem_P, hP_card]
    omega
  have hlt : M < 3 ^ m * Q := by
    have hm_lt : M < 3 ^ m := by
      have h1 : M < m := by omega
      have h2 : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
      have h3 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by norm_num) m
      omega
    exact lt_of_lt_of_le hm_lt (Nat.le_mul_of_pos_right _ hQ_pos)
  exact ⟨3 ^ m * Q, ⟨hnQ_mem, hw_eq⟩, hlt⟩

/-- Elementary helper for Aurifeuillean `k = 2` theorem:
for every prime `l ≥ 7`, `¬ 25 ∣ 2 ^ (2 * l) + 1`. -/
private lemma not_dvd_25_two_pow_two_mul_add_one {l : ℕ} (hl : l.Prime) (hl7 : 7 ≤ l) :
    ¬ 25 ∣ 2 ^ (2 * l) + 1 := by
  intro hdvd
  have hz : ((2 ^ (2 * l) + 1 : ℕ) : ZMod 25) = 0 := (ZMod.natCast_eq_zero_iff _ 25).2 hdvd
  have h2pow : (2 : ZMod 25) ^ (2 * l) = (4 : ZMod 25) ^ l := by
    rw [pow_mul]
    norm_num
  push_cast at hz
  rw [h2pow] at hz
  have h4_10 : (4 : ZMod 25) ^ 10 = 1 := by decide
  have hsplit : l = 10 * (l / 10) + l % 10 := (Nat.div_add_mod l 10).symm
  have hmod_pow : (4 : ZMod 25) ^ l = (4 : ZMod 25) ^ (l % 10) := by
    conv_lhs => rw [hsplit, pow_add, pow_mul, h4_10, one_pow, one_mul]
  rw [hmod_pow] at hz
  have h5 : l % 10 = 5 := by
    have hlt10 : l % 10 < 10 := Nat.mod_lt l (by norm_num)
    clear hdvd h2pow h4_10 hsplit hmod_pow hl hl7
    interval_cases hmod : l % 10
    · exfalso; revert hz; decide
    · exfalso; revert hz; decide
    · exfalso; revert hz; decide
    · exfalso; revert hz; decide
    · exfalso; revert hz; decide
    · rfl
    · exfalso; revert hz; decide
    · exfalso; revert hz; decide
    · exfalso; revert hz; decide
    · exfalso; revert hz; decide
  have h5dvd : 5 ∣ l := by omega
  have hl5 : l = 5 := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hl).mp h5dvd |>.symm
  omega

/-- Reusable Aurifeuillean prime-pair generator from `2^(2l) + 1 = L * R`:
for every `M : ℕ`, there exist a prime `l ≥ 7` and distinct odd primes `p, q > M`
with `orderOf (2 : ZMod p) = 4 * l`, `orderOf (2 : ZMod q) = 4 * l`,
`4 * l ∣ p - 1`, and `4 * l ∣ q - 1`. -/
lemma exists_aurifeuillean_primes_gt (M : ℕ) :
    ∃ l p q : ℕ, l.Prime ∧ 7 ≤ l ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ≠ 2 ∧ q ≠ 2 ∧
      orderOf (2 : ZMod p) = 4 * l ∧ orderOf (2 : ZMod q) = 4 * l ∧
      4 * l ∣ p - 1 ∧ 4 * l ∣ q - 1 ∧ M < p ∧ M < q := by
  obtain ⟨l, hlM, hl⟩ := Nat.exists_infinite_primes (max M 7)
  have hl7 : 7 ≤ l := (le_max_right M 7).trans hlM
  have hl_odd : l % 2 = 1 := by
    have := hl.eq_two_or_odd
    omega
  let t := (l + 1) / 2
  have ht2 : 2 * t = l + 1 := by omega
  have ht_lt : t < l := by omega
  have hpow_le : 2 ^ t < 2 ^ l := Nat.pow_lt_pow_right (by norm_num) ht_lt
  let L := 2 ^ l + 1 - 2 ^ t
  let R := 2 ^ l + 1 + 2 ^ t
  have hLR : L * R = 2 ^ (2 * l) + 1 := by
    have hpow_le' : 2 ^ t ≤ 2 ^ l + 1 := hpow_le.le.trans (Nat.le_succ _)
    have hL_z : (L : ℤ) = (2 : ℤ) ^ l + 1 - 2 ^ t := by
      change ((2 ^ l + 1 - 2 ^ t : ℕ) : ℤ) = _
      rw [Nat.cast_sub hpow_le']
      push_cast; rfl
    have hR_z : (R : ℤ) = (2 : ℤ) ^ l + 1 + 2 ^ t := rfl
    have hz : ((L * R : ℕ) : ℤ) = (2 : ℤ) ^ (2 * l) + 1 := by
      push_cast [hL_z, hR_z]
      calc ((2 : ℤ) ^ l + 1 - 2 ^ t) * ((2 : ℤ) ^ l + 1 + 2 ^ t)
          = ((2 : ℤ) ^ l + 1) ^ 2 - (2 ^ t) ^ 2 := by ring
        _ = (2 : ℤ) ^ (2 * l) + 2 * 2 ^ l + 1 - 2 ^ (2 * t) := by
            rw [← pow_mul, mul_comm t 2]
            ring
        _ = (2 : ℤ) ^ (2 * l) + 2 * 2 ^ l + 1 - 2 ^ (l + 1) := by rw [ht2]
        _ = (2 : ℤ) ^ (2 * l) + 1 := by rw [pow_succ]; ring
    exact_mod_cast hz
  have h2l1_odd : (2 ^ (2 * l) + 1) % 2 = 1 := by
    have h4 : 2 ∣ 2 ^ (2 * l) := dvd_pow_self 2 (by omega)
    omega
  have hL_odd : L % 2 = 1 := by
    by_contra h
    have : 2 ∣ L := by omega
    have : 2 ∣ L * R := dvd_mul_of_dvd_left this R
    rw [hLR] at this
    omega
  have hcopLR : Nat.Coprime L R := by
    refine Nat.coprime_of_dvd fun d hd hdL hdR => ?_
    have hd_sub : d ∣ R - L := Nat.dvd_sub hdR hdL
    have hRL : R - L = 2 * 2 ^ t := by
      change (2 ^ l + 1 + 2 ^ t) - (2 ^ l + 1 - 2 ^ t) = 2 * 2 ^ t
      omega
    rw [hRL, ← pow_succ'] at hd_sub
    have hd2 : d = 2 := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow hd_sub)
    rw [hd2] at hdL
    omega
  have hv5 : ¬ 25 ∣ 2 ^ (2 * l) + 1 := not_dvd_25_two_pow_two_mul_add_one hl hl7
  have extract_ne5 : ∀ X : ℕ, 5 < X → X ∣ L * R → ¬ 25 ∣ L * R →
      ∃ p : ℕ, p.Prime ∧ p ≠ 5 ∧ p ∣ X := by
    intro X hX5 hXdvd h25
    by_cases h5X : 5 ∣ X
    · have h525 : ¬ 25 ∣ X := fun h25X => h25 (h25X.trans hXdvd)
      have hdiv5_gt1 : 1 < X / 5 := by omega
      let p := (X / 5).minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_div : p ∣ X / 5 := Nat.minFac_dvd _
      have hpX : p ∣ X := hp_div.trans (Nat.div_dvd_of_dvd h5X)
      have hp5 : p ≠ 5 := by
        intro heq
        rw [heq] at hp_div
        exact h525 (Nat.mul_dvd_of_dvd_div h5X hp_div)
      exact ⟨p, hp, hp5, hpX⟩
    · let p := X.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpX : p ∣ X := Nat.minFac_dvd X
      have hp5 : p ≠ 5 := fun heq => h5X (heq ▸ hpX)
      exact ⟨p, hp, hp5, hpX⟩
  have h2t_ge16 : 16 ≤ 2 ^ t := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2l_ge : 2 * 2 ^ t ≤ 2 ^ l := by
    calc 2 * 2 ^ t = 2 ^ (t + 1) := by rw [pow_succ']
      _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL_gt5 : 5 < L := by
    change 5 < 2 ^ l + 1 - 2 ^ t
    have : 2 ^ t + 5 < 2 ^ l + 1 := by omega
    omega
  have hR_gt5 : 5 < R := by
    change 5 < 2 ^ l + 1 + 2 ^ t
    omega
  obtain ⟨p, hp, hp5, hpL⟩ :=
    extract_ne5 L hL_gt5 (dvd_mul_right L R) (by simpa [hLR] using hv5)
  obtain ⟨q, hq, hq5, hqR⟩ :=
    extract_ne5 R hR_gt5 (dvd_mul_left R L) (by simpa [hLR] using hv5)
  have hpq : p ≠ q := by
    rintro rfl
    exact hp.ne_one (Nat.dvd_one.mp (hcopLR ▸ Nat.dvd_gcd hpL hqR))
  have h3_2 : (2 : ZMod 3) ^ 2 = 1 := by decide
  have h3_neg1_ne1 : (-1 : ZMod 3) ≠ 1 := by decide
  have ord_eq_4l : ∀ r : ℕ, r.Prime → r ≠ 5 → r ∣ 2 ^ (2 * l) + 1 →
      r ≠ 2 ∧ orderOf (2 : ZMod r) = 4 * l ∧ 4 * l ∣ r - 1 ∧ M < r := by
    intro r hr hr5 hr_dvd
    have : Fact r.Prime := ⟨hr⟩
    have hr2 : r ≠ 2 := by
      rintro rfl
      omega
    have h2l_neg1 : (2 : ZMod r) ^ (2 * l) = -1 := by
      have hz := (ZMod.natCast_eq_zero_iff _ r).2 hr_dvd
      push_cast at hz
      exact eq_neg_of_add_eq_zero_left hz
    have h4l_1 : (2 : ZMod r) ^ (4 * l) = 1 := by
      rw [show 4 * l = 2 * l * 2 by ring, pow_mul, h2l_neg1]
      norm_num
    have hord_dvd : orderOf (2 : ZMod r) ∣ 4 * l := orderOf_dvd_iff_pow_eq_one.mpr h4l_1
    have hord_ndvd : ¬ orderOf (2 : ZMod r) ∣ 2 * l := by
      intro hd
      have h1 : (2 : ZMod r) ^ (2 * l) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
      rw [h2l_neg1] at h1
      have h20 : (2 : ZMod r) = 0 := by linear_combination -h1
      have : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).1 (by simpa using h20)
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp this)
    have hv4 : 4 ∣ orderOf (2 : ZMod r) := by
      have hord_pos : 0 < orderOf (2 : ZMod r) :=
        Nat.pos_of_dvd_of_pos hord_dvd (by positivity)
      by_cases hldvd : l ∣ orderOf (2 : ZMod r)
      · obtain ⟨v, hv⟩ := hldvd
        have hv_pos : 0 < v := by
          by_contra hv0
          have hv0' : v = 0 := by omega
          rw [hv0', mul_zero] at hv
          omega
        have hv_dvd4 : v ∣ 4 := by
          have : l * v ∣ l * 4 := by rw [← hv, mul_comm l 4]; exact hord_dvd
          exact (Nat.mul_dvd_mul_iff_left hl.pos).mp this
        have hv_ndvd2 : ¬ v ∣ 2 := fun hv2 => hord_ndvd (by
          rw [hv, mul_comm]; exact mul_dvd_mul_right hv2 l)
        have hv4 : v = 4 := by
          have hle := Nat.le_of_dvd (by decide) hv_dvd4
          interval_cases v
          · exact absurd (by decide : 1 ∣ 2) hv_ndvd2
          · exact absurd (by decide : 2 ∣ 2) hv_ndvd2
          · exfalso; norm_num at hv_dvd4
          · rfl
        rw [hv, hv4]
        exact dvd_mul_left 4 l
      · have hlcop : Nat.Coprime (orderOf (2 : ZMod r)) l :=
          (hl.coprime_iff_not_dvd.mpr hldvd).symm
        have hord_dvd4 : orderOf (2 : ZMod r) ∣ 4 :=
          hlcop.dvd_of_dvd_mul_right hord_dvd
        have hord_ndvd2 : ¬ orderOf (2 : ZMod r) ∣ 2 := fun h =>
          hord_ndvd (h.trans (dvd_mul_right 2 l))
        have hord_eq4 : orderOf (2 : ZMod r) = 4 := by
          have hle := Nat.le_of_dvd (by decide) hord_dvd4
          interval_cases hm : orderOf (2 : ZMod r)
          · exact absurd (by decide : 1 ∣ 2) hord_ndvd2
          · exact absurd (by decide : 2 ∣ 2) hord_ndvd2
          · exfalso; norm_num at hord_dvd4
          · rfl
        rw [hord_eq4]
    have h4_eq_or_l : orderOf (2 : ZMod r) = 4 ∨ orderOf (2 : ZMod r) = 4 * l := by
      obtain ⟨k, hk⟩ := hv4
      rw [hk] at hord_dvd
      have hk_dvd_l : k ∣ l := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp hord_dvd
      rcases (Nat.dvd_prime hl).mp hk_dvd_l with rfl | rfl
      · exact Or.inl (by omega)
      · exact Or.inr hk
    have hord_eq : orderOf (2 : ZMod r) = 4 * l := by
      refine h4_eq_or_l.resolve_left fun h4 => ?_
      have hpow4 : (2 : ZMod r) ^ 4 = 1 := h4 ▸ pow_orderOf_eq_one (2 : ZMod r)
      have hz15 : ((15 : ℕ) : ZMod r) = 0 := by
        have hsub : (2 : ZMod r) ^ 4 - 1 = 0 := sub_eq_zero.mpr hpow4
        norm_num at hsub ⊢
        exact hsub
      have hr15 : r ∣ 15 := (ZMod.natCast_eq_zero_iff 15 r).1 hz15
      have hr3_or_5 : r = 3 ∨ r = 5 := by
        rcases hr.dvd_mul.mp (show r ∣ 3 * 5 by simpa using hr15) with hr3 | hr5'
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hr3)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).mp hr5')
      rcases hr3_or_5 with rfl | rfl
      · have h3_2l : (2 : ZMod 3) ^ (2 * l) = 1 := by rw [pow_mul, h3_2, one_pow]
        rw [h2l_neg1] at h3_2l
        exact absurd h3_2l h3_neg1_ne1
      · exact hr5 rfl
    have hr_dvd_p1 : 4 * l ∣ r - 1 := by
      have h2ne0 : (2 : ZMod r) ≠ 0 := fun h => hr2 (by
        have := (ZMod.natCast_eq_zero_iff 2 r).1 (by simpa using h)
        exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp this)
      exact hord_eq ▸ ZMod.orderOf_dvd_card_sub_one h2ne0
    have hMr : M < r := by
      have := Nat.le_of_dvd (by have := hr.two_le; omega) hr_dvd_p1
      omega
    exact ⟨hr2, hord_eq, hr_dvd_p1, hMr⟩
  have hp_dvd_pow : p ∣ 2 ^ (2 * l) + 1 := hLR ▸ hpL.trans (dvd_mul_right L R)
  have hq_dvd_pow : q ∣ 2 ^ (2 * l) + 1 := hLR ▸ hqR.trans (dvd_mul_left R L)
  obtain ⟨hp2, hp_ord, hp_p1, hMp⟩ := ord_eq_4l p hp hp5 hp_dvd_pow
  obtain ⟨hq2, hq_ord, hq_p1, hMq⟩ := ord_eq_4l q hq hq5 hq_dvd_pow
  exact ⟨l, p, q, hl, hl7, hp, hq, hpq, hp2, hq2, hp_ord, hq_ord, hp_p1, hq_p1, hMp, hMq⟩

/-- Track A2 (`k = 2`): Infinitely many 2-odd-prime pseudoprimes `{n ∈ A 2 | omegaO n = 2}`,
proved elementarily via Aurifeuillean factorization `2^(2l) + 1 = L * R` for primes `l ≥ 7`. -/
theorem A_two_omegaO_eq_two_infinite :
    (A 2 ∩ { n : ℕ | omegaO n = 2 }).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  obtain ⟨l, p, q, _, _, hp, hq, hpq, hp2, hq2, hp_ord, hq_ord, hp_p1, hq_p1, hMp, _⟩ :=
    exists_aurifeuillean_primes_gt M
  have hmod_step : ∀ u v : ℕ, u.Prime → v.Prime → orderOf (2 : ZMod u) = 4 * l →
      4 * l ∣ v - 1 → (u : ℤ) ∣ (2 : ℤ) ^ (u * v) - 2 := by
    intro u v hu hv hu_ord hv_p1
    have : Fact u.Prime := ⟨hu⟩
    have hv1 : 1 ≤ v := hv.one_lt.le
    have huv : (2 : ZMod u) ^ (u * v) = 2 := by
      rw [pow_mul, ZMod.pow_card]
      have hv_split : v = (v - 1) + 1 := (Nat.sub_add_cancel hv1).symm
      conv_lhs => rw [hv_split, pow_add, pow_one]
      have h1 : (2 : ZMod u) ^ (v - 1) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (hu_ord ▸ hv_p1)
      rw [h1, one_mul]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [huv, sub_self]
  have hpq_mem : p * q ∈ A 2 := by
    refine ⟨Nat.mul_pos hp.pos hq.pos, ?_⟩
    have hcop : IsCoprime (p : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hq).mpr hpq)
    push_cast
    refine hcop.mul_dvd (hmod_step p q hp hq hp_ord hq_p1) ?_
    rw [mul_comm p q]
    exact hmod_step q p hq hp hq_ord hp_p1
  have hw_eq : omegaO (p * q) = 2 := by
    have hmul : (p * q).primeFactors = {p, q} := by
      rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
      simp
    have hsupp : oddPrimeSupport (p * q) = {p, q} := by
      ext r
      simp only [mem_oddPrimeSupport, hmul, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hr, _⟩; exact hr
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hp2⟩
        · exact ⟨Or.inr rfl, hq2⟩
    rw [omegaO, hsupp, Finset.card_pair hpq]
  have hMlt : M < p * q := lt_of_lt_of_le hMp (Nat.le_mul_of_pos_right p hq.pos)
  exact ⟨p * q, ⟨hpq_mem, hw_eq⟩, hMlt⟩

/-- Track A3 (Finite-Support-Plus-One-Prime-Power Barrier):
For any `k ∉ {0, -1} ∪ {2^i : i ≥ 0}` and any finite set `S : Finset ℕ`,
there are only finitely many `n ∈ A k` having at most one prime factor outside `S`
(even allowing arbitrary prime powers `q ^ c` outside `S`). -/
theorem finite_mem_A_of_primeFactors_sdiff_card_le_one {k : ℤ}
    (hk0 : k ≠ 0) (hkm1 : k ≠ -1) (hk2pow : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (S : Finset ℕ) :
    { n : ℕ | n ∈ A k ∧ (n.primeFactors \ S).card ≤ 1 }.Finite := by
  have hk1 : k ≠ 1 := by simpa using hk2pow 0
  let B : ℕ → ℕ := fun p =>
    if p = 2 then k.natAbs
    else if p.Prime then (k ^ (p - 1) - 1).natAbs
    else 1
  have hkp1_ne0 : ∀ p : ℕ, p.Prime → k ^ (p - 1) - 1 ≠ 0 := by
    intro p hp h0
    have h1 : k ^ (p - 1) = 1 := sub_eq_zero.mp h0
    have habs : k.natAbs ^ (p - 1) = 1 := by rw [← Int.natAbs_pow, h1]; rfl
    have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
    have habs1 : k.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right hp1
    rcases Int.natAbs_eq k with hpos | hneg
    · exact hk1 (by omega)
    · exact hkm1 (by omega)
  have hB_pos : ∀ p, 1 ≤ B p := by
    intro p
    dsimp only [B]
    split_ifs with h2 hp
    · exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)
    · exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hkp1_ne0 p hp))
    · exact le_rfl
  let Mmax : ℕ := ∏ p ∈ S, B p
  let S' : Finset ℕ := insert 2 (S ∪ Finset.range (2 ^ Mmax + k.natAbs + 1))
  have hfin := finite_mem_A_of_primeFactors_subset hk0 hk1 hkm1 S'
  refine hfin.subset ?_
  intro n ⟨hn, hdiff⟩
  refine ⟨hn, fun q hq => ?_⟩
  by_cases hq2 : q = 2
  · subst hq2; simp [S']
  by_cases hqS : q ∈ S
  · simp [S', hqS]
  have hq_diff : q ∈ n.primeFactors \ S := Finset.mem_sdiff.mpr ⟨hq, hqS⟩
  have hdiff_eq : n.primeFactors \ S = {q} := by
    have hcard : (n.primeFactors \ S).card = 1 :=
      Nat.le_antisymm hdiff (Finset.card_pos.mpr ⟨q, hq_diff⟩)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hqx : q = x := Finset.mem_singleton.mp (hx ▸ hq_diff)
    rwa [← hqx] at hx
  let M : ℕ := ∏ p ∈ n.primeFactors ∩ S, p ^ n.factorization p
  let c : ℕ := n.factorization q
  have hdisj : Disjoint (n.primeFactors ∩ S) (n.primeFactors \ S) := disjoint_inf_sdiff
  have hunion : (n.primeFactors ∩ S) ∪ (n.primeFactors \ S) = n.primeFactors := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hn_split : n = M * q ^ c := by
    have hprod := Nat.prod_primeFactors_pow_factorization hn.1.ne'
    calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hprod
      _ = ∏ p ∈ (n.primeFactors ∩ S) ∪ (n.primeFactors \ S), p ^ n.factorization p := by rw [hunion]
      _ = (∏ p ∈ n.primeFactors ∩ S, p ^ n.factorization p) *
            ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p := Finset.prod_union hdisj
      _ = M * q ^ c := by rw [hdiff_eq, Finset.prod_singleton]
  have hM_le : M ≤ Mmax := by
    have hterm : ∀ p ∈ n.primeFactors ∩ S, p ^ n.factorization p ≤ B p := by
      intro p hp_mem
      have hp_pf : p ∈ n.primeFactors := (Finset.mem_inter.mp hp_mem).1
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
      have hpow_dvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
      dsimp only [B]
      by_cases hp2 : p = 2
      · subst hp2; simp only [↓reduceIte]
        have hnat : 2 ^ n.factorization 2 ∣ k.natAbs :=
          Int.natCast_dvd.mp (by simpa using two_pow_dvd_k_of_mem_A hn hpow_dvd)
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)) hnat
      · simp only [hp2, ↓reduceIte, hp]
        have hnat : p ^ n.factorization p ∣ (k ^ (p - 1) - 1).natAbs :=
          Int.natCast_dvd.mp (by
            simpa using odd_prime_pow_dvd_k_pow_pred_sub_one hn hp hp2 hpow_dvd)
        exact Nat.le_of_dvd
          (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hkp1_ne0 p hp))) hnat
    calc M ≤ ∏ p ∈ n.primeFactors ∩ S, B p := Finset.prod_le_prod hterm
      _ ≤ ∏ p ∈ S, B p := Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
          (fun p _ _ => hB_pos p)
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hqp⟩
  have hq_pow : (2 : ZMod q) ^ n = (2 : ZMod q) ^ M := by
    conv_lhs => rw [hn_split, mul_comm, pow_mul, pow_prime_pow_two_zmod]
  have hq_dvd_diff : (q : ℤ) ∣ (2 : ℤ) ^ M - k := by
    have hdiv : (q : ℤ) ∣ (2 : ℤ) ^ n - k :=
      (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hq)).trans hn.2
    have hz : ((2 : ZMod q) ^ n - k : ZMod q) = 0 := by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hdiv
      simpa [Int.cast_sub, Int.cast_pow] using h0
    rw [hq_pow] at hz
    have hz' : (((2 : ℤ) ^ M - k : ℤ) : ZMod q) = 0 := by
      simpa [Int.cast_sub, Int.cast_pow] using hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 hz'
  have hne0 : (2 : ℤ) ^ M - k ≠ 0 := sub_ne_zero.mpr (hk2pow M).symm
  have hq_le : q ≤ ((2 : ℤ) ^ M - k).natAbs :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne0))
      (Int.natCast_dvd.mp (by simpa using hq_dvd_diff))
  have hq_bound : q ≤ 2 ^ Mmax + k.natAbs := by
    have htri : ((2 : ℤ) ^ M - k).natAbs ≤ ((2 : ℤ) ^ M).natAbs + k.natAbs := by
      simpa [sub_eq_add_neg, Int.natAbs_neg] using Int.natAbs_add_le ((2 : ℤ) ^ M) (-k)
    have h2M : ((2 : ℤ) ^ M).natAbs = 2 ^ M := by
      rw [Int.natAbs_pow]
      simp
    have h2_le : 2 ^ M ≤ 2 ^ Mmax := Nat.pow_le_pow_right (by norm_num) hM_le
    omega
  simp only [S', Finset.mem_insert, Finset.mem_union, Finset.mem_range]
  exact Or.inr (Or.inr (Nat.lt_succ_of_le hq_bound))

/-- Two-Prime Growth Corollary:
For every `k ∉ {0, -1} ∪ {2^i : i ≥ 1}` (including `k = 1` vacuously), any infinite subset
`T ⊆ A k` has unbounded second-largest prime factor (for every `B`, some `n ∈ T` has two
distinct prime factors strictly greater than `B`). -/
theorem two_primes_gt_of_infinite_subset_A {k : ℤ}
    (hk0 : k ≠ 0) (hkm1 : k ≠ -1) (hk2pow : ∀ i : ℕ, 1 ≤ i → k ≠ (2 : ℤ) ^ i)
    {T : Set ℕ} (hTA : T ⊆ A k) (hTinf : T.Infinite) (B : ℕ) :
    ∃ n ∈ T, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ B < p ∧ B < q ∧ p ∣ n ∧ q ∣ n := by
  by_cases hk1 : k = 1
  · subst hk1
    exfalso
    exact hTinf ((Set.finite_singleton 1).subset (fun n hn => mem_A_one_iff.mp (hTA hn)))
  have hk2pow0 : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa using hk1
    · exact hk2pow i hi
  let S : Finset ℕ := Finset.Iic B
  have hfin := finite_mem_A_of_primeFactors_sdiff_card_le_one hk0 hkm1 hk2pow0 S
  have hnot_sub : ¬ T ⊆ { n : ℕ | n ∈ A k ∧ (n.primeFactors \ S).card ≤ 1 } :=
    fun hsub => hTinf (hfin.subset hsub)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨n, hnT, hnNot⟩ := hnot_sub
  have hnA : n ∈ A k := hTA hnT
  have hgt1 : 1 < (n.primeFactors \ S).card := by
    by_contra hle
    exact hnNot ⟨hnA, by omega⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt1
  rw [Finset.mem_sdiff, Finset.mem_Iic] at hp hq
  exact ⟨n, hnT, p, q, Nat.prime_of_mem_primeFactors hp.1, Nat.prime_of_mem_primeFactors hq.1,
    hpq, by omega, by omega, Nat.dvd_of_mem_primeFactors hp.1, Nat.dvd_of_mem_primeFactors hq.1⟩

/-- Track A2 (`k = 2^(2^s * p^e)` for odd prime `p`, `e ≥ 1`):
`(A ((2 : ℤ) ^ (2 ^ s * p ^ e)) ∩ {n | omegaO n = 2}).Infinite` via `n = (2^s * p^e) * q`
with `q ≡ 1 [MOD orderOf (2 : ZMod (p ^ e))]`. -/
theorem A_two_pow_mul_odd_prime_pow_omegaO_eq_two {s p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    (A ((2 : ℤ) ^ (2 ^ s * p ^ e)) ∩ { n : ℕ | omegaO n = 2 }).Infinite := by
  let i := 2 ^ s * p ^ e
  have hi_pos : 1 ≤ i := Nat.mul_pos (by positivity) (pow_pos hp.pos e)
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hpe_cop2 : Nat.Coprime 2 (p ^ e) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2).symm).pow_right e
  have : NeZero (p ^ e) := ⟨hpe_pos.ne'⟩
  let d : ℕ := orderOf (2 : ZMod (p ^ e))
  have hd_dvd_tot : d ∣ (p ^ e).totient := by
    have hmod_tot : (2 : ℕ) ^ (p ^ e).totient ≡ 1 [MOD p ^ e] := Nat.ModEq.pow_totient hpe_cop2
    rw [← ZMod.natCast_eq_natCast_iff] at hmod_tot
    exact orderOf_dvd_iff_pow_eq_one.mpr (by simpa using hmod_tot)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_tot (Nat.totient_pos.2 hpe_pos)
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  obtain ⟨q, hq, hgt, hmod⟩ := Nat.exists_prime_gt_modEq_one (max M i) hd_pos.ne'
  have hqi : i < q := lt_of_le_of_lt (le_max_right M i) hgt
  have hqM : M < i * q :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_left M i) hgt) (Nat.le_mul_of_pos_left q hi_pos)
  have hq_ne_2 : q ≠ 2 := by
    have : 2 ≤ p := hp.two_le
    have : p ≤ i := (Nat.le_self_pow (by omega) p).trans (Nat.le_mul_of_pos_left _ (by positivity))
    omega
  have hq_ne_p : q ≠ p := by
    have : p ≤ i := (Nat.le_self_pow (by omega) p).trans (Nat.le_mul_of_pos_left _ (by positivity))
    omega
  have hcop_iq : Nat.Coprime i q :=
    (hq.coprime_iff_not_dvd.mpr fun hdiv => absurd (Nat.le_of_dvd hi_pos hdiv) (by omega)).symm
  have hiq_mem : i * q ∈ A ((2 : ℤ) ^ i) := by
    refine ⟨Nat.mul_pos hi_pos hq.pos, ?_⟩
    have hcopZ : IsCoprime (i : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_iq
    push_cast
    refine hcopZ.mul_dvd ?_ ?_
    · have hsub : (2 : ℤ) ^ (i * q) - (2 : ℤ) ^ i =
          (2 : ℤ) ^ i * ((2 : ℤ) ^ (i * (q - 1)) - 1) := by
        have hq1 : i * q = i + i * (q - 1) := by
          have : 1 ≤ q := hq.one_lt.le
          calc i * q = i * (1 + (q - 1)) := by congr 1; omega
            _ = i + i * (q - 1) := by ring
        rw [hq1, pow_add]; ring
      rw [hsub]
      have hcop_spe : Nat.Coprime (2 ^ s) (p ^ e) := hpe_cop2.pow_left s
      have hcop_speZ : IsCoprime ((2 ^ s : ℕ) : ℤ) ((p ^ e : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr hcop_spe
      change ((i : ℕ) : ℤ) ∣ _
      have hiZ : (i : ℤ) = ((2 ^ s : ℕ) : ℤ) * ((p ^ e : ℕ) : ℤ) := by push_cast; rfl
      rw [hiZ]
      refine hcop_speZ.mul_dvd ?_ ?_
      · refine dvd_mul_of_dvd_left ?_ _
        have hs_le_i : s ≤ i :=
          Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hpe_pos)
        push_cast
        exact pow_dvd_pow (2 : ℤ) hs_le_i
      · refine dvd_mul_of_dvd_right ?_ _
        have hd_dvd_q1 : d ∣ q - 1 := (Nat.modEq_iff_dvd' hq.pos).mp hmod.symm
        have hd_dvd_iq1 : d ∣ i * (q - 1) := dvd_mul_of_dvd_right hd_dvd_q1 i
        have hpow1 : (2 : ZMod (p ^ e)) ^ (i * (q - 1)) = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp hd_dvd_iq1
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hpow1, sub_self]
    · have : Fact q.Prime := ⟨hq⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_comm, pow_mul, ZMod.pow_card, sub_self]
  have hsupp : oddPrimeSupport (i * q) = {p, q} := by
    have hmul : (i * q).primeFactors = i.primeFactors ∪ q.primeFactors :=
      Nat.primeFactors_mul (by omega) hq.ne_zero
    have himul : i.primeFactors = (2 ^ s).primeFactors ∪ (p ^ e).primeFactors :=
      Nat.primeFactors_mul (by positivity) hpe_pos.ne'
    have hpe_pf : (p ^ e).primeFactors = {p} := by
      rw [Nat.primeFactors_pow _ (by omega), hp.primeFactors]
    ext r
    simp only [mem_oddPrimeSupport, hmul, himul, hpe_pf,
      Finset.mem_union, Finset.mem_singleton, hq.primeFactors, Finset.mem_insert]
    constructor
    · rintro ⟨(hr2 | rfl) | rfl, hne2⟩
      · exfalso
        have hr_pr := Nat.prime_of_mem_primeFactors hr2
        have hr_dvd : r ∣ 2 ^ s := Nat.dvd_of_mem_primeFactors hr2
        have := (Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_two).mp (hr_pr.dvd_of_dvd_pow hr_dvd)
        exact hne2 this
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl (Or.inr rfl), hp2⟩
      · exact ⟨Or.inr rfl, hq_ne_2⟩
  have hw2 : omegaO (i * q) = 2 := by
    rw [omegaO, hsupp, Finset.card_pair hq_ne_p.symm]
  exact ⟨i * q, ⟨hiq_mem, hw2⟩, hqM⟩

end ProofGen.Erdos479
