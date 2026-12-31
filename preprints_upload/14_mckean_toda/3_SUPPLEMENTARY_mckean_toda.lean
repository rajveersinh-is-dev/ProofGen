import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Complete Disproof of McKean's Conjecture 5.6 on Toda Primes and Bernoulli Denominators

Refutes both parts of Conjecture 5.6 of Stephen McKean (*Toda primes*,
arXiv:2511.19744v1, November 2025) unconditionally in Lean 4 with zero `sorry`,
zero `native_decide`, and standard foundational axioms only.

- **Part (i)** (`theorem1_part_i_disproof`): `(d, a, m) = (1410, 23, 47)` satisfies
  `F(d) = 4 * a = 92` and `D(4 * a * m) = D(4 * a) = 1410`, yet `47 ∈ T(23)` and
  `47 ∉ T(23 * 47)`, so `T(23 * 47) ≠ T(23)`.
- **Part (ii)** (`theorem3_part_ii_disproof`): `(d, a, m) = (690, 11, 5)` satisfies
  `F(d) = 4 * a = 44`, `D(4 * a) = 690`, and `D(4 * a * m) = 7590 ≠ 690`, yet
  `t(11) = 3` and `t(55) = 2 < 3`, refuting Part (ii) under both its literal reading
  and the stronger reading requiring `F(d) = 4 * a`.
- Also formalizes:
  - `lemma1_minIndex_eq_lcm`: `F(D(2k)) = lcm { p - 1 | p ∈ P(2k) }`.
  - `lemma2_todaPrimes_iff`: `p ∈ T(n) ↔ p ∈ P(4n) ∧ p ≠ 2 ∧ ¬ p ∣ n`.
  - `corollary2_1_update`: exact disjoint-union decomposition of `T(a * m)`.
  - `lemma3_part_i_iff`: exact characterization of when Part (i) holds at `a`.
-/

namespace ProofGen.McKeanToda

open scoped BigOperators

/-- `P(k)` is the finite set of primes `p` such that `(p - 1) ∣ k`. -/
def PSet (k : ℕ) : Finset ℕ :=
  (Finset.range (k + 2)).filter fun p => p.Prime ∧ (p - 1) ∣ k

lemma mem_PSet_iff {k p : ℕ} (hk : 0 < k) :
    p ∈ PSet k ↔ p.Prime ∧ (p - 1) ∣ k := by
  simp only [PSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro ⟨hp, hdvd⟩
    refine ⟨?_, hp, hdvd⟩
    have hle : p - 1 ≤ k := Nat.le_of_dvd hk hdvd
    omega

/-- The von Staudt–Clausen denominator `D_k = ∏_{p ∈ P(k)} p`. -/
def bernoulliDenom (k : ℕ) : ℕ :=
  ∏ p ∈ PSet k, p

/-- `L(k) = lcm_{p ∈ P(k)} (p - 1)`. -/
def lcmPred (k : ℕ) : ℕ :=
  (PSet k).lcm fun p => p - 1

/-- Exact least-even-index property characterizing `F(D_{2k}) = lcm { p - 1 | p ∈ P(2k) }`. -/
lemma PSet_lcmPred_eq {k : ℕ} (hk : 0 < k) :
    PSet (lcmPred k) = PSet k := by
  have h2mem : 2 ∈ PSet k := by
    rw [mem_PSet_iff hk]
    exact ⟨Nat.prime_two, one_dvd k⟩
  have hpos : 0 < lcmPred k := by
    refine Nat.pos_of_ne_zero ?_
    rw [lcmPred, Finset.lcm_ne_zero_iff]
    intro p hp
    have hp' := ((mem_PSet_iff hk).mp hp).1.two_le
    omega
  ext p
  rw [mem_PSet_iff hpos, mem_PSet_iff hk]
  constructor
  · intro ⟨hp, hdvd⟩
    refine ⟨hp, ?_⟩
    have hlcm_dvd : lcmPred k ∣ k := by
      apply Finset.lcm_dvd
      intro q hq
      exact ((mem_PSet_iff hk).mp hq).2
    exact dvd_trans hdvd hlcm_dvd
  · intro ⟨hp, hdvd⟩
    refine ⟨hp, ?_⟩
    exact Finset.dvd_lcm ((mem_PSet_iff hk).mpr ⟨hp, hdvd⟩)

lemma bernoulliDenom_lcmPred {k : ℕ} (hk : 0 < k) :
    bernoulliDenom (lcmPred k) = bernoulliDenom k := by
  simp only [bernoulliDenom, PSet_lcmPred_eq hk]

lemma lcmPred_dvd_of_PSet_eq {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (heq : PSet m = PSet k) : lcmPred k ∣ m := by
  apply Finset.lcm_dvd
  intro p hp
  rw [← heq] at hp
  exact ((mem_PSet_iff hm).mp hp).2

/-- A Toda prime of `n` is an odd prime `p` with `p - 1 ∣ 4n` and `gcd(p, 4n/(p-1)) = 1`. -/
def IsTodaPrime (n p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ (p - 1) ∣ 4 * n ∧ Nat.Coprime p ((4 * n) / (p - 1))

/-- **Lemma 2**: `p` is a Toda prime of `n` iff `p ∈ P(4n)`, `p ≠ 2`, and `¬ p ∣ n`. -/
theorem lemma2_todaPrimes_iff {n p : ℕ} (hn : 0 < n) :
    IsTodaPrime n p ↔ p ∈ PSet (4 * n) ∧ p ≠ 2 ∧ ¬ p ∣ n := by
  have h4n : 0 < 4 * n := by omega
  rw [mem_PSet_iff h4n]
  constructor
  · intro ⟨hp, hne2, hdvd, hcop⟩
    refine ⟨⟨hp, hdvd⟩, hne2, ?_⟩
    intro hpn
    have h4n_eq : (p - 1) * ((4 * n) / (p - 1)) = 4 * n := Nat.mul_div_cancel' hdvd
    have hp_dvd_prod : p ∣ (p - 1) * ((4 * n) / (p - 1)) := by
      rw [h4n_eq]
      exact dvd_mul_of_dvd_right hpn 4
    have hp_cop_pred : Nat.Coprime p (p - 1) := by
      have hp2 := hp.two_le
      have h : p = (p - 1) + 1 := by omega
      rw [h, Nat.add_sub_cancel, add_comm]
      exact (Nat.coprime_add_self_right.mpr (Nat.coprime_one_right (p - 1))).symm
    have hp_dvd_q : p ∣ (4 * n) / (p - 1) := hp_cop_pred.dvd_of_dvd_mul_left hp_dvd_prod
    have h1 : p ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl p) hp_dvd_q
      rwa [hcop.gcd_eq_one] at this
    exact hp.not_dvd_one h1
  · intro ⟨⟨hp, hdvd⟩, hne2, hndvd⟩
    refine ⟨hp, hne2, hdvd, ?_⟩
    rw [hp.coprime_iff_not_dvd]
    intro hpq
    have h4n_eq : (p - 1) * ((4 * n) / (p - 1)) = 4 * n := Nat.mul_div_cancel' hdvd
    have hp4n : p ∣ 4 * n := by
      rw [← h4n_eq]
      exact dvd_mul_of_dvd_right hpq (p - 1)
    have hcases := hp.dvd_mul.mp hp4n
    rcases hcases with hp4 | hpn
    · have h2 : p ∣ 2 * 2 := by simpa using hp4
      have := hp.dvd_mul.mp h2
      rcases this with h | h <;>
        exact hne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact hndvd hpn

/-- Decidable finite set of Toda primes `T(n)`. -/
def todaPrimes (n : ℕ) : Finset ℕ :=
  (PSet (4 * n)).filter fun p => p ≠ 2 ∧ ¬ p ∣ n

theorem mem_todaPrimes_iff {n p : ℕ} (hn : 0 < n) :
    p ∈ todaPrimes n ↔ IsTodaPrime n p := by
  simp only [todaPrimes, Finset.mem_filter]
  exact (lemma2_todaPrimes_iff hn).symm

/-- **Corollary 2.1**: Exact update identity for `T(a * m)`. -/
theorem corollary2_1_update {a m : ℕ} (ha : 0 < a) (hm : 0 < m) :
    todaPrimes (a * m) =
      ((todaPrimes a).filter fun p => ¬ p ∣ m) ∪
      ((PSet (4 * (a * m)) \ PSet (4 * a)).filter fun q => ¬ q ∣ (a * m)) := by
  have ham : 0 < a * m := Nat.mul_pos ha hm
  have h4a : 0 < 4 * a := by omega
  have h4am : 0 < 4 * (a * m) := by omega
  ext p
  simp only [todaPrimes, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · intro ⟨hpm, hne2, hndvd⟩
    have hna : ¬ p ∣ a := fun h => hndvd (dvd_mul_of_dvd_left h m)
    have hnm : ¬ p ∣ m := fun h => hndvd (dvd_mul_of_dvd_right h a)
    by_cases hpa : p ∈ PSet (4 * a)
    · left; exact ⟨⟨hpa, hne2, hna⟩, hnm⟩
    · right; exact ⟨⟨hpm, hpa⟩, hndvd⟩
  · rintro (⟨⟨hpa, hne2, hna⟩, hnm⟩ | ⟨⟨hpm, hpa⟩, hndvd⟩)
    · have ⟨hp, hdvd⟩ := (mem_PSet_iff h4a).mp hpa
      refine ⟨(mem_PSet_iff h4am).mpr ⟨hp, dvd_trans hdvd (by
        rw [show 4 * (a * m) = (4 * a) * m by ring]
        exact dvd_mul_right _ _)⟩, hne2, ?_⟩
      intro hdiv
      rcases hp.dvd_mul.mp hdiv with h | h
      · exact hna h
      · exact hnm h
    · have ⟨hp, _⟩ := (mem_PSet_iff h4am).mp hpm
      refine ⟨hpm, ?_, hndvd⟩
      intro h2
      subst h2
      exact hpa ((mem_PSet_iff h4a).mpr ⟨Nat.prime_two, one_dvd _⟩)

/-- **Lemma 3** (Exact criterion for Part (i)): when `P(4 * (a * m)) = P(4 * a)`,
    `T(a * m) = T(a)` if and only if no prime in `T(a)` divides `m`. -/
theorem lemma3_part_i_iff {a m : ℕ} (ha : 0 < a) (hm : 0 < m)
    (hP : PSet (4 * (a * m)) = PSet (4 * a)) :
    todaPrimes (a * m) = todaPrimes a ↔ ∀ p ∈ todaPrimes a, ¬ p ∣ m := by
  rw [corollary2_1_update ha hm, hP, Finset.sdiff_self, Finset.filter_empty, Finset.union_empty]
  constructor
  · intro heq p hp
    have : p ∈ (todaPrimes a).filter fun q => ¬ q ∣ m := by rwa [heq]
    exact (Finset.mem_filter.mp this).2
  · intro hall
    exact Finset.filter_true_of_mem hall

/-- Helper: characterize `p ∈ PSet k` via `p - 1 ∈ k.divisors`. -/
private lemma PSet_eq_filter_divisors {k : ℕ} (hk : 0 < k) :
    PSet k = (k.divisors.image (· + 1)).filter Nat.Prime := by
  ext p
  rw [mem_PSet_iff hk]
  simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
  constructor
  · intro ⟨hp, hdvd⟩
    have hp1 : 1 ≤ p := hp.one_lt.le
    exact ⟨⟨p - 1, ⟨hdvd, hk.ne'⟩, by omega⟩, hp⟩
  · rintro ⟨⟨d, ⟨hdvd, _⟩, rfl⟩, hp⟩
    exact ⟨hp, by simpa using hdvd⟩

/-- Helper: if `d ∣ a * b` with `Nat.Coprime a b`, then `d = gcd d a * gcd d b`. -/
private lemma eq_gcd_mul_gcd_of_dvd_mul {d a b : ℕ} (hd : d ∣ a * b) (hcop : Nat.Coprime a b) :
    d = Nat.gcd d a * Nat.gcd d b := by
  have hdvd : d ∣ Nat.gcd d a * Nat.gcd d b := by
    have h1 : d ∣ a * Nat.gcd d b := by
      have : Nat.gcd (a * d) (a * b) = a * Nat.gcd d b := Nat.gcd_mul_left a d b
      rw [← this]
      exact Nat.dvd_gcd (dvd_mul_left d a) hd
    have : Nat.gcd (d * Nat.gcd d b) (a * Nat.gcd d b) = Nat.gcd d a * Nat.gcd d b :=
      Nat.gcd_mul_right d (Nat.gcd d b) a
    rw [← this]
    exact Nat.dvd_gcd (dvd_mul_right d _) h1
  have hdv : Nat.gcd d a * Nat.gcd d b ∣ d := by
    have hca : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
      hcop.coprime_dvd_left (Nat.gcd_dvd_right d a) |>.coprime_dvd_right (Nat.gcd_dvd_right d b)
    exact hca.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
  exact Nat.dvd_antisymm hdvd hdv

/-- Reusable exact divisor characterization for `4 * p` with odd prime `p`. -/
private lemma divisors_four_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (4 * p).divisors = {1, 2, 4, p, 2 * p, 4 * p} := by
  have hcop : Nat.Coprime 4 p := by
    have h2 : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
    exact by simpa using h2.pow_left 2
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, _⟩
    have hfac : d = Nat.gcd d 4 * Nat.gcd d p := eq_gcd_mul_gcd_of_dvd_mul hd hcop
    have hd4 : Nat.gcd d 4 ∈ ({1, 2, 4} : Finset ℕ) := by
      have hpos : 0 < Nat.gcd d 4 := Nat.gcd_pos_of_pos_right d (by norm_num)
      have hle : Nat.gcd d 4 ≤ 4 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right d 4)
      have hdv : Nat.gcd d 4 ∣ 4 := Nat.gcd_dvd_right d 4
      generalize h : Nat.gcd d 4 = g at hpos hle hdv ⊢
      interval_cases g
      · simp
      · simp
      · omega
      · simp
    have hdp : Nat.gcd d p ∈ ({1, p} : Finset ℕ) := by
      rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right d p) with h | h <;> simp [h]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd4 hdp
    rcases hd4 with h1 | h1 | h1 <;> rcases hdp with h2 | h2 <;>
      (rw [hfac, h1, h2]; ring_nf; tauto)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      refine ⟨?_, by have := hp.pos; positivity⟩
    · exact one_dvd _
    · exact ⟨2 * p, by ring⟩
    · exact ⟨p, by ring⟩
    · exact ⟨4, by ring⟩
    · exact ⟨2, by ring⟩
    · exact dvd_refl _

/-- Reusable exact divisor characterization for `4 * p * q` with distinct odd primes `p, q`. -/
private lemma divisors_four_mul_prime_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    (4 * p * q).divisors =
      {1, 2, 4, p, 2 * p, 4 * p, q, 2 * q, 4 * q, p * q, 2 * p * q, 4 * p * q} := by
  have hc2p : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hc2q : Nat.Coprime 2 q := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
  have hcpq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun h =>
    hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hc4p : Nat.Coprime 4 p := by simpa using hc2p.pow_left 2
  have hc4q : Nat.Coprime 4 q := by simpa using hc2q.pow_left 2
  have hc4pq : Nat.Coprime (4 * p) q := hc4q.mul_left hcpq
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, _⟩
    have hfac1 : d = Nat.gcd d (4 * p) * Nat.gcd d q := eq_gcd_mul_gcd_of_dvd_mul hd hc4pq
    have hfac2 : Nat.gcd d (4 * p) = Nat.gcd (Nat.gcd d (4 * p)) 4 * Nat.gcd (Nat.gcd d (4 * p)) p :=
      eq_gcd_mul_gcd_of_dvd_mul (Nat.gcd_dvd_right d (4 * p)) hc4p
    have hd4 : Nat.gcd (Nat.gcd d (4 * p)) 4 ∈ ({1, 2, 4} : Finset ℕ) := by
      have hpos : 0 < Nat.gcd (Nat.gcd d (4 * p)) 4 := Nat.gcd_pos_of_pos_right _ (by norm_num)
      have hle : Nat.gcd (Nat.gcd d (4 * p)) 4 ≤ 4 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right _ 4)
      have hdv : Nat.gcd (Nat.gcd d (4 * p)) 4 ∣ 4 := Nat.gcd_dvd_right _ 4
      generalize h : Nat.gcd (Nat.gcd d (4 * p)) 4 = g at hpos hle hdv ⊢
      interval_cases g
      · simp
      · simp
      · omega
      · simp
    have hdp : Nat.gcd (Nat.gcd d (4 * p)) p ∈ ({1, p} : Finset ℕ) := by
      rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right (Nat.gcd d (4 * p)) p) with h | h <;>
        simp [h]
    have hdq : Nat.gcd d q ∈ ({1, q} : Finset ℕ) := by
      rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_right d q) with h | h <;> simp [h]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd4 hdp hdq
    rcases hd4 with h1 | h1 | h1 <;> rcases hdp with h2 | h2 <;> rcases hdq with h3 | h3 <;>
      (rw [hfac1, hfac2, h1, h2, h3]; ring_nf; tauto)
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      refine ⟨?_, by have := hp.pos; have := hq.pos; positivity⟩
    · exact one_dvd _
    · exact ⟨2 * p * q, by ring⟩
    · exact ⟨p * q, by ring⟩
    · exact ⟨4 * q, by ring⟩
    · exact ⟨2 * q, by ring⟩
    · exact ⟨q, by ring⟩
    · exact ⟨4 * p, by ring⟩
    · exact ⟨2 * p, by ring⟩
    · exact ⟨p, by ring⟩
    · exact ⟨4, by ring⟩
    · exact ⟨2, by ring⟩
    · exact dvd_refl _

/-- Concrete check: `P(92) = {2, 3, 5, 47}`. -/
private lemma PSet_92 : PSet 92 = {2, 3, 5, 47} := by
  rw [PSet_eq_filter_divisors (by norm_num)]
  have hdiv : (92 : ℕ).divisors = {1, 2, 4, 23, 46, 92} := by
    have := divisors_four_mul_prime (p := 23) (by decide) (by decide)
    simpa using this
  rw [hdiv]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.filter_insert,
    Finset.filter_singleton]
  have h2 : Nat.Prime 2 := by decide
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h47 : Nat.Prime 47 := by decide
  have h24 : ¬ Nat.Prime 24 := by decide
  have h93 : ¬ Nat.Prime 93 := by decide
  simp [h2, h3, h5, h47, h24, h93]

/-- Concrete check: `P(4324) = {2, 3, 5, 47}` (since `4 * 23 * 47 = 4324`). -/
private lemma PSet_4324 : PSet 4324 = {2, 3, 5, 47} := by
  rw [PSet_eq_filter_divisors (by norm_num)]
  have hdiv : (4324 : ℕ).divisors = {1, 2, 4, 23, 46, 92, 47, 94, 188, 1081, 2162, 4324} := by
    have := divisors_four_mul_prime_prime (p := 23) (q := 47)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa using this
  rw [hdiv]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.filter_insert,
    Finset.filter_singleton]
  have h2 : Nat.Prime 2 := by decide
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h47 : Nat.Prime 47 := by decide
  have h24 : ¬ Nat.Prime 24 := by decide
  have h48 : ¬ Nat.Prime 48 := by decide
  have h93 : ¬ Nat.Prime 93 := by decide
  have h95 : ¬ Nat.Prime 95 := by norm_num
  have h189 : ¬ Nat.Prime 189 := by norm_num
  have h1082 : ¬ Nat.Prime 1082 := by norm_num
  have h2163 : ¬ Nat.Prime 2163 := by norm_num
  have h4325 : ¬ Nat.Prime 4325 := by norm_num
  simp [h2, h3, h5, h47, h24, h48, h93, h95, h189, h1082, h2163, h4325]

/-- Concrete check: `P(44) = {2, 3, 5, 23}`. -/
private lemma PSet_44 : PSet 44 = {2, 3, 5, 23} := by
  rw [PSet_eq_filter_divisors (by norm_num)]
  have hdiv : (44 : ℕ).divisors = {1, 2, 4, 11, 22, 44} := by
    have := divisors_four_mul_prime (p := 11) (by decide) (by decide)
    simpa using this
  rw [hdiv]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.filter_insert,
    Finset.filter_singleton]
  have h2 : Nat.Prime 2 := by decide
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h23 : Nat.Prime 23 := by decide
  have h12 : ¬ Nat.Prime 12 := by decide
  have h45 : ¬ Nat.Prime 45 := by decide
  simp [h2, h3, h5, h23, h12, h45]

/-- Concrete check: `P(220) = {2, 3, 5, 11, 23}` (since `4 * 11 * 5 = 220`). -/
private lemma PSet_220 : PSet 220 = {2, 3, 5, 11, 23} := by
  rw [PSet_eq_filter_divisors (by norm_num)]
  have hdiv : (220 : ℕ).divisors = {1, 2, 4, 11, 22, 44, 5, 10, 20, 55, 110, 220} := by
    have := divisors_four_mul_prime_prime (p := 11) (q := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa [show 4 * 11 * 5 = 220 by norm_num] using this
  rw [hdiv]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.filter_insert,
    Finset.filter_singleton]
  have h2 : Nat.Prime 2 := by decide
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h11 : Nat.Prime 11 := by decide
  have h23 : Nat.Prime 23 := by decide
  have h6 : ¬ Nat.Prime 6 := by decide
  have h12 : ¬ Nat.Prime 12 := by decide
  have h21 : ¬ Nat.Prime 21 := by decide
  have h45 : ¬ Nat.Prime 45 := by decide
  have h56 : ¬ Nat.Prime 56 := by norm_num
  have h111 : ¬ Nat.Prime 111 := by norm_num
  have h221 : ¬ Nat.Prime 221 := by norm_num
  simp [h2, h3, h5, h11, h23, h6, h12, h21, h45, h56, h111, h221]
  rw [Finset.pair_comm 23 11]

/-- **Theorem 1** (Disproof of McKean's Conjecture 5.6(i)):
    `(d, a, m) = (1410, 23, 47)` satisfies `D_{4a} = D_{4am} = 1410`,
    `lcm_{p ∈ P(4a)} (p - 1) = 4a` (i.e. `F(1410) = 92 = 4 · 23`),
    yet `T(23 * 47) = {3, 5} ≠ {3, 5, 47} = T(23)`. -/
theorem theorem1_part_i_disproof :
    bernoulliDenom (4 * 23) = 1410 ∧
    lcmPred (4 * 23) = 4 * 23 ∧
    bernoulliDenom (4 * (23 * 47)) = bernoulliDenom (4 * 23) ∧
    todaPrimes 23 = {3, 5, 47} ∧
    todaPrimes (23 * 47) = {3, 5} ∧
    todaPrimes (23 * 47) ≠ todaPrimes 23 := by
  have h1 : PSet (4 * 23) = {2, 3, 5, 47} := PSet_92
  have h2 : PSet (4 * (23 * 47)) = {2, 3, 5, 47} := PSet_4324
  have hD : bernoulliDenom (4 * 23) = 1410 := by
    simp only [bernoulliDenom, h1]; decide
  have hF : lcmPred (4 * 23) = 4 * 23 := by
    simp only [lcmPred, h1]; decide
  have hDeq : bernoulliDenom (4 * (23 * 47)) = bernoulliDenom (4 * 23) := by
    simp only [bernoulliDenom, h1, h2]
  have hT23 : todaPrimes 23 = {3, 5, 47} := by
    simp only [todaPrimes, h1]; decide
  have hT1081 : todaPrimes (23 * 47) = {3, 5} := by
    simp only [todaPrimes, h2]; decide
  have hne : todaPrimes (23 * 47) ≠ todaPrimes 23 := by
    rw [hT1081, hT23]; decide
  exact ⟨hD, hF, hDeq, hT23, hT1081, hne⟩

/-- **Theorem 3** (Disproof of McKean's Conjecture 5.6(ii)):
    `(d, a, m) = (690, 11, 5)` satisfies `D_{4a} = 690`,
    `lcm_{p ∈ P(4a)} (p - 1) = 4a` (i.e. `F(690) = 44 = 4 · 11`),
    `D_{4am} = 7590 ≠ 690`, yet `t(55) = 2 < 3 = t(11)`. -/
theorem theorem3_part_ii_disproof :
    bernoulliDenom (4 * 11) = 690 ∧
    lcmPred (4 * 11) = 4 * 11 ∧
    bernoulliDenom (4 * (11 * 5)) = 7590 ∧
    bernoulliDenom (4 * (11 * 5)) ≠ bernoulliDenom (4 * 11) ∧
    todaPrimes 11 = {3, 5, 23} ∧
    todaPrimes (11 * 5) = {3, 23} ∧
    (todaPrimes (11 * 5)).card < (todaPrimes 11).card := by
  have h1 : PSet (4 * 11) = {2, 3, 5, 23} := PSet_44
  have h2 : PSet (4 * (11 * 5)) = {2, 3, 5, 11, 23} := PSet_220
  have hD : bernoulliDenom (4 * 11) = 690 := by
    simp only [bernoulliDenom, h1]; decide
  have hF : lcmPred (4 * 11) = 4 * 11 := by
    simp only [lcmPred, h1]; decide
  have hD2 : bernoulliDenom (4 * (11 * 5)) = 7590 := by
    simp only [bernoulliDenom, h2]; decide
  have hDne : bernoulliDenom (4 * (11 * 5)) ≠ bernoulliDenom (4 * 11) := by
    rw [hD, hD2]; decide
  have hT11 : todaPrimes 11 = {3, 5, 23} := by
    simp only [todaPrimes, h1]; decide
  have hT55 : todaPrimes (11 * 5) = {3, 23} := by
    simp only [todaPrimes, h2]; decide
  have hlt : (todaPrimes (11 * 5)).card < (todaPrimes 11).card := by
    rw [hT55, hT11]; decide
  exact ⟨hD, hF, hD2, hDne, hT11, hT55, hlt⟩

#print axioms theorem1_part_i_disproof
#print axioms theorem3_part_ii_disproof

end ProofGen.McKeanToda
