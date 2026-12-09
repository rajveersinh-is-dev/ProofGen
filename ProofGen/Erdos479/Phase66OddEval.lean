module

public import ProofGen.Erdos479.Phase65Assembly2

/-!
# Erdős Problem 479: Phase 66 — Odd Evaluation Bridge

`q`-th powers in `ℚ` are detected by `padicValRat` divisibility
at all primes (odd `q`), and dependence over `Fcyc` descends to
`ℚ` by G6 (Phase 62): the odd-part degree evaluation over `Fcyc`
reduces to rational valuations.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-- A natural whose factorization is everywhere divisible by `q`
is a `q`-th power. -/
theorem exists_pow_eq_of_forall_prime_dvd_factorization {q n : ℕ} (hq : 0 < q)
    (hn : n ≠ 0) (h : ∀ p : ℕ, p.Prime → q ∣ n.factorization p) :
    ∃ m : ℕ, m ^ q = n := by
  classical
  have hprime : ∀ x ∈ n.factorization.support, x.Prime := by
    intro x hx
    rw [Nat.support_factorization] at hx
    exact Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hx)
  refine ⟨∏ p ∈ n.factorization.support, p ^ (n.factorization p / q), ?_⟩
  have hm0 : (∏ p ∈ n.factorization.support, p ^ (n.factorization p / q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _
      (Nat.Prime.ne_zero (hprime p hp)))
  apply Nat.eq_of_factorization_eq (pow_ne_zero q hm0) hn
  intro p
  by_cases hp : p.Prime
  · have hfact : (∏ x ∈ n.factorization.support, x ^ (n.factorization x / q)).factorization p =
        n.factorization p / q := by
      rw [Nat.factorization_prod (fun x hx => pow_ne_zero _
        (Nat.Prime.ne_zero (hprime x hx)))]
      simp only [Finsupp.finsetSum_apply]
      by_cases hp0 : n.factorization p = 0
      · rw [Finset.sum_eq_zero]
        · rw [hp0]
          simp
        · intro x hx
          have hxp : x.Prime := hprime x hx
          by_cases hxp_eq : x = p
          · subst hxp_eq
            rw [hp0]
            simp
          · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              Nat.Prime.factorization hxp, Finsupp.single_apply,
              if_neg hxp_eq, mul_zero]
      · have hpmem : p ∈ n.factorization.support :=
          Finsupp.mem_support_iff.mpr hp0
        rw [Finset.sum_eq_single p]
        · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.Prime.factorization hp, Finsupp.single_apply, if_pos rfl, mul_one]
        · intro x _ hxp
          have hxp_prime : x.Prime := hprime x (by assumption)
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.Prime.factorization hxp_prime, Finsupp.single_apply,
            if_neg hxp, mul_zero]
        · intro hcon
          exact absurd hpmem hcon
    rw [Nat.factorization_pow, Finsupp.smul_apply, hfact, smul_eq_mul,
      Nat.mul_div_cancel' (h p hp)]
  · have h1 : n.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_prime n hp
    have h2 : (∏ x ∈ n.factorization.support, x ^ (n.factorization x / q)).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_prime _ hp
    rw [Nat.factorization_pow, Finsupp.smul_apply, h2, h1, smul_eq_mul, mul_zero]

/-- `padicValRat` as a difference of `Nat.factorization` values. -/
theorem padicValRat_eq_factorization_sub {r : ℕ} (hr : r.Prime) (a : ℚ) :
    padicValRat r a =
      (a.num.natAbs.factorization r : ℤ) - (a.den.factorization r : ℤ) := by
  rw [padicValRat_def]
  simp only [padicValInt, Nat.factorization_def _ hr]

/-- `q`-th powers in `ℚ` (odd prime `q`) via `padicValRat`. -/
theorem exists_pow_rat_iff_forall_dvd {q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2)
    {a : ℚ} (ha : a ≠ 0) :
    (∃ c : ℚ, c ^ q = a) ↔ ∀ r : ℕ, r.Prime → (q : ℤ) ∣ padicValRat r a := by
  constructor
  · rintro ⟨c, rfl⟩ r hr
    haveI : Fact r.Prime := ⟨hr⟩
    rw [padicValRat.pow]
    exact dvd_mul_right (q : ℤ) _
  · intro hval
    have hnumden : ∀ r : ℕ, r.Prime →
        q ∣ a.num.natAbs.factorization r ∧ q ∣ a.den.factorization r := by
      intro r hr
      have h := hval r hr
      rw [padicValRat_eq_factorization_sub hr] at h
      have hcop : Nat.Coprime a.num.natAbs a.den := a.reduced
      by_cases hden0 : a.den.factorization r = 0
      · refine ⟨?_, by simp [hden0]⟩
        rw [hden0] at h
        simp only [Nat.cast_zero, sub_zero] at h
        exact Int.natCast_dvd_natCast.mp h
      · have hrden_dvd : r ∣ a.den := by
          have hmem : r ∈ a.den.factorization.support :=
            Finsupp.mem_support_iff.mpr hden0
          rw [Nat.support_factorization] at hmem
          exact (Nat.mem_primeFactors.mp (Finset.mem_coe.mp hmem)).2.1
        have hrnum_ndvd : ¬ r ∣ a.num.natAbs := by
          intro hrdvd
          have hgcd : r ∣ Nat.gcd a.num.natAbs a.den := Nat.dvd_gcd hrdvd hrden_dvd
          rw [hcop] at hgcd
          have hle := Nat.le_of_dvd one_pos hgcd
          have hq2 : 2 ≤ r := hr.two_le
          omega
        have hnum0 : a.num.natAbs.factorization r = 0 := by
          by_contra hne
          have hmem : r ∈ a.num.natAbs.factorization.support :=
            Finsupp.mem_support_iff.mpr hne
          rw [Nat.support_factorization] at hmem
          exact hrnum_ndvd (Nat.mem_primeFactors.mp (Finset.mem_coe.mp hmem)).2.1
        refine ⟨by simp [hnum0], ?_⟩
        rw [hnum0] at h
        exact Int.natCast_dvd_natCast.mp (by simpa using h)
    obtain ⟨m, hm⟩ := exists_pow_eq_of_forall_prime_dvd_factorization hq.pos
      (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr ha)) (fun r hr => (hnumden r hr).1)
    obtain ⟨n, hn⟩ := exists_pow_eq_of_forall_prime_dvd_factorization hq.pos
      a.den_ne_zero (fun r hr => (hnumden r hr).2)
    have hoddq : Odd q := hq.odd_of_ne_two hqodd
    by_cases hsign : 0 ≤ a
    · have hnum_nn : 0 ≤ a.num := Rat.num_nonneg.mpr hsign
      refine ⟨(m : ℚ) / (n : ℚ), ?_⟩
      rw [div_pow, ← Rat.num_div_den a]
      have h1 : ((m : ℚ)) ^ q = (a.num : ℚ) := by
        have e1 : ((m ^ q : ℕ) : ℚ) = (a.num.natAbs : ℚ) := by exact_mod_cast hm
        rw [Nat.cast_pow] at e1
        rw [e1, ← Int.cast_natCast, Int.natAbs_of_nonneg hnum_nn]
      have h2 : ((n : ℚ)) ^ q = (a.den : ℚ) := by
        have e2 : ((n ^ q : ℕ) : ℚ) = (a.den : ℚ) := by exact_mod_cast hn
        rwa [Nat.cast_pow] at e2
      rw [h1, h2]
    · have hnum_neg : a.num < 0 := by
        by_contra hcon
        have : 0 ≤ a.num := by omega
        exact hsign (Rat.num_nonneg.mp this)
      have hoddq' : Odd q := hoddq
      refine ⟨-((m : ℚ) / (n : ℚ)), ?_⟩
      rw [hoddq'.neg_pow, div_pow]
      have h1 : ((m : ℚ)) ^ q = -(a.num : ℚ) := by
        have e1 : ((m ^ q : ℕ) : ℚ) = (a.num.natAbs : ℚ) := by exact_mod_cast hm
        rw [Nat.cast_pow] at e1
        rw [e1, ← Int.cast_natCast,
          show (a.num.natAbs : ℤ) = -a.num from by
            rw [← Int.natAbs_neg]
            exact Int.natAbs_of_nonneg (by omega), Int.cast_neg]
      have h2 : ((n : ℚ)) ^ q = (a.den : ℚ) := by
        have e2 : ((n ^ q : ℕ) : ℚ) = (a.den : ℚ) := by exact_mod_cast hn
        rwa [Nat.cast_pow] at e2
      rw [h1, h2, ← Rat.num_div_den a]
      have h3 : (a.num : ℚ) = -(a.num.natAbs : ℚ) := by
        rw [← Int.cast_natCast,
          show (a.num.natAbs : ℤ) = -a.num from by
            rw [← Int.natAbs_neg]
            exact Int.natAbs_of_nonneg (by omega), Int.cast_neg, neg_neg]
      rw [h3, neg_div, neg_neg]
      exact Rat.num_div_den _

/-- Powers descend from `ℚ(ζ_N)` to `ℚ` (G6 restated as iff). -/
theorem exists_pow_cyclotomic_iff {N q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2)
    (hqdvd : q ∣ N) (hNpos : 0 < N) {F : Type*} [Field F] [NumberField F]
    [IsCyclotomicExtension {N} ℚ F] {a : ℚ} (ha : a ≠ 0) :
    (∃ x : F, x ^ q = algebraMap ℚ F a) ↔ (∃ y : ℚ, y ^ q = a) :=
  ⟨fun h => exists_pow_eq_of_cyclotomic hq hqodd hqdvd hNpos ha h,
   fun ⟨y, hy⟩ => ⟨algebraMap ℚ F y, by rw [← map_pow, hy]⟩⟩

/-- Dependence descends from `ℚ(ζ_N)` to `ℚ` (G6 bridge). -/
theorem depends_cyclotomic_iff {N q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2)
    (hqdvd : q ∣ N) (hNpos : 0 < N) {F : Type*} [Field F] [NumberField F]
    [IsCyclotomicExtension {N} ℚ F] {a1 a2 : ℚ} (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) :
    (∃ i : ℕ, i < q ∧ ∃ c : F, algebraMap ℚ F a2 = c ^ q * (algebraMap ℚ F a1) ^ i) ↔
    (∃ i : ℕ, i < q ∧ ∃ c : ℚ, a2 = c ^ q * a1 ^ i) := by
  constructor
  · rintro ⟨i, hiq, c, hc⟩
    have h1 : ∃ x : F, x ^ q = algebraMap ℚ F (a2 / a1 ^ i) := by
      refine ⟨c, ?_⟩
      rw [map_div₀, map_pow, hc]
      field_simp [(map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ F)).mpr ha1]
    obtain ⟨c', hc'⟩ := exists_pow_eq_of_cyclotomic hq hqodd hqdvd hNpos
      (div_ne_zero ha2 (pow_ne_zero i ha1)) h1
    refine ⟨i, hiq, c', ?_⟩
    rw [eq_div_iff (pow_ne_zero i ha1)] at hc'
    exact hc'.symm
  · rintro ⟨i, hiq, c, hc⟩
    refine ⟨i, hiq, algebraMap ℚ F c, ?_⟩
    rw [← map_pow, ← map_pow, ← map_mul, ← hc]

end ProofGen.Erdos479
