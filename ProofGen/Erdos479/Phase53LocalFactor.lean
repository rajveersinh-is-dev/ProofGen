module

public import ProofGen.Erdos479.Phase46Euler
public import ProofGen.Erdos479.Phase45Isolation
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# Erdős Problem 479: Phase 53 — Prime-Ideal Local Factor of `dedekindZeta`

Phase 46 proved the rational-prime Euler product
`ζ_K(s) = ∏'_p ∑'_e a(p^e)·(p^e)^{-s}`. This module proves the
**prime-ideal local factor identity**: for each rational prime `p`,
`∑'_e a(p^e)·(p^e)^{-s} = ∏_{𝔭∣p} (1 − N𝔭^{-s})^{-1}`,
by counting ideals of norm `p^e` via exponent functions on the
finite set of primes over `p` (weighted by inertia degrees), and
then assembles the global Euler product over prime ideals.

Chunk 1 (this section): factorization helpers and the support lemma
(every prime factor of an ideal of norm `p^e` lies over `p`).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

variable (K : Type*) [Field K] [NumberField K]

/-- Factorization of a prime ideal is the singleton finsupp. -/
theorem factorization_prime_single {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) :
    _root_.factorization 𝔭 = Finsupp.single 𝔭 1 := by
  have hirr : Irreducible 𝔭 := (Ideal.prime_of_isPrime hne h𝔭).irreducible
  simp [_root_.factorization,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hirr]

/-- Factorization of a finite product of nonzero ideals. -/
theorem factorization_prod_finset {ι : Type*} (s : Finset ι) (f : ι → Ideal (𝓞 K))
    (hf : ∀ i ∈ s, f i ≠ ⊥) :
    _root_.factorization (∏ i ∈ s, f i) =
      ∑ i ∈ s, _root_.factorization (f i) := by
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact factorization_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 : f a ≠ ⊥ := hf a (Finset.mem_insert_self a s)
    have h2 : (∏ i ∈ s, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h1' : f a ≠ 0 := h1
    rw [_root_.factorization_mul h1' h2, ih (fun i hi =>
      hf i (Finset.mem_insert_of_mem hi))]

/-- Multiset product as a finset product of powers. -/
theorem multiset_prod_eq_prod_toFinset_pow {α : Type*} [DecidableEq α] [CommMonoid α]
    (s : Multiset α) :
    s.prod = ∏ a ∈ s.toFinset, a ^ (Multiset.count a s) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.prod_cons, ih, Multiset.toFinset_cons]
    by_cases hx : x ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem hx]
      have hterm : ∀ a ∈ s.toFinset, a ^ (Multiset.count a (x ::ₘ s)) =
          a ^ (Multiset.count a s) * (if a = x then x else 1) := by
        intro a ha
        by_cases hax : a = x
        · subst hax
          rw [Multiset.count_cons_self, pow_succ, if_pos rfl]
        · rw [Multiset.count_cons_of_ne hax, if_neg hax, mul_one]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq',
        if_pos hx, mul_comm]
    · have hxs : x ∉ s := by
        rwa [Multiset.mem_toFinset] at hx
      rw [Finset.prod_insert hx, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr hxs]
      simp only [zero_add, pow_one]
      congr 1
      apply Finset.prod_congr rfl
      intro a ha
      rw [Multiset.count_cons_of_ne]
      · intro hax
        subst hax
        exact hx ha

/-- The finite set of prime ideals over a rational prime `p`
(as a finset of ideals), with the maximality instance supplied. -/
noncomputable def primesOverFinsetP (p : ℕ) (hp : p.Prime) :
    Finset (Ideal (𝓞 K)) :=
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hp.pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.pos.ne'])
  IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)

theorem mem_primesOverFinsetP_iff {p : ℕ} (hp : p.Prime) {𝔭 : Ideal (𝓞 K)} :
    𝔭 ∈ primesOverFinsetP K p hp ↔
      𝔭 ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) := by
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hp.pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.pos.ne'])
  have hpb : (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    simp [hp.pos.ne']
  exact IsDedekindDomain.mem_primesOverFinset_iff hpb (𝓞 K)

/-- Support lemma: every prime factor of an ideal of norm `p^e` lies
over `p`, with norm `p ^ inertiaDeg`. -/
theorem mem_primesOverFinset_of_factorization_ne_zero {p e : ℕ} (hp : p.Prime)
    {I : Ideal (𝓞 K)} (hnorm : Ideal.absNorm I = p ^ e)
    {𝔮 : Ideal (𝓞 K)} (h𝔮 : _root_.factorization I 𝔮 ≠ 0) :
    𝔮 ∈ primesOverFinsetP K p hp ∧
      Ideal.absNorm 𝔮 = p ^ (𝔮.inertiaDeg ℤ) := by
  have hIne : I ≠ ⊥ := by
    intro hbot
    have h0 : Ideal.absNorm I = 0 := Ideal.absNorm_eq_zero_iff.mpr hbot
    rw [h0] at hnorm
    exact (pow_pos hp.pos e).ne' hnorm.symm
  have hmem : 𝔮 ∈ UniqueFactorizationMonoid.normalizedFactors I := by
    rw [← Multiset.count_pos, ← factorization_eq_count]
    exact Nat.pos_of_ne_zero h𝔮
  haveI : Subsingleton (Ideal (𝓞 K))ˣ :=
    ⟨fun a b => Units.ext (by rw [Ideal.isUnit_iff.mp a.isUnit,
      Ideal.isUnit_iff.mp b.isUnit])⟩
  have hmem' : 𝔮 ∈ UniqueFactorizationMonoid.factors I := by
    rw [UniqueFactorizationMonoid.factors_eq_normalizedFactors]
    exact hmem
  obtain ⟨h𝔭prime, h𝔭ne⟩ := factors_prime K hmem'
  have hdvd : 𝔮 ∣ I := by
    have h := Multiset.dvd_prod hmem'
    rwa [prod_factors_eq K hIne] at h
  have habs_dvd : Ideal.absNorm 𝔮 ∣ p ^ e := by
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨Ideal.absNorm c, ?_⟩
    rw [← hnorm, hc, map_mul]
  obtain ⟨j, -, hjabs⟩ := (Nat.dvd_prime_pow hp).mp habs_dvd
  have hjpos : 0 < j := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      simp only [pow_zero] at hjabs
      have : 𝔮 = ⊤ := Ideal.absNorm_eq_one_iff.mp hjabs
      exact absurd this h𝔭prime.ne_top
    · exact hj
  haveI : 𝔮.IsMaximal := h𝔭prime.isMaximal h𝔭ne
  obtain ⟨p0, j0, hj0pos, hmem0, hp0prime, hnorm0⟩ :=
    Ideal.exists_prime_and_absNorm_eq_pow 𝔮
  have hp0dvd : p0 ∣ p ^ j := by
    rw [← hjabs, hnorm0]
    exact dvd_pow_self p0 (Nat.pos_iff_ne_zero.mp hj0pos)
  have hp0p : p0 ∣ p := hp0prime.dvd_of_dvd_pow hp0dvd
  have hp0eq : p0 = p := (Nat.prime_dvd_prime_iff_eq hp0prime hp).mp hp0p
  rw [hp0eq] at hmem0
  have hlies : 𝔮.LiesOver (Ideal.span {(p : ℤ)}) :=
    (mem_liesOver_span_iff K hp h𝔭prime).mpr hmem0
  haveI := hlies
  haveI := h𝔭prime
  refine ⟨(mem_primesOverFinsetP_iff K hp).mpr ⟨h𝔭prime, hlies⟩, ?_⟩
  exact (Ideal.pow_inertiaDeg p 𝔮).symm

/-- Norm of a prime over `p` is the corresponding prime power. -/
theorem absNorm_eq_pow_inertiaDeg_of_mem {p : ℕ} (hp : p.Prime)
    {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭 ∈ primesOverFinsetP K p hp) :
    Ideal.absNorm 𝔭 = p ^ (𝔭.inertiaDeg ℤ) := by
  have hmem := (mem_primesOverFinsetP_iff K hp).mp h𝔭
  haveI := hmem.2
  haveI := hmem.1
  exact (Ideal.pow_inertiaDeg p 𝔭).symm

/-- An ideal is the product of prime powers over its factorization
support. -/
theorem prod_factorization_support {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∏ 𝔮 ∈ (_root_.factorization I).support, 𝔮 ^ (_root_.factorization I 𝔮) = I := by
  haveI : Subsingleton (Ideal (𝓞 K))ˣ :=
    ⟨fun a b => Units.ext (by rw [Ideal.isUnit_iff.mp a.isUnit,
      Ideal.isUnit_iff.mp b.isUnit])⟩
  calc ∏ 𝔮 ∈ (_root_.factorization I).support, 𝔮 ^ (_root_.factorization I 𝔮)
      = ∏ 𝔮 ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset,
          𝔮 ^ (Multiset.count 𝔮 (UniqueFactorizationMonoid.normalizedFactors I)) := by
        rw [support_factorization]
        refine Finset.prod_congr rfl (fun 𝔮 _ => ?_)
        rw [factorization_eq_count]
    _ = (UniqueFactorizationMonoid.normalizedFactors I).prod :=
        (multiset_prod_eq_prod_toFinset_pow _).symm
    _ = (UniqueFactorizationMonoid.factors I).prod := by
        rw [UniqueFactorizationMonoid.factors_eq_normalizedFactors]
    _ = I := prod_factors_eq K hI

/-- Forward map: an ideal recorded by its factorization exponents
on the primes over `p`. -/
noncomputable def idealEquivExpToFun {p e : ℕ} (hp : p.Prime)
    (I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ Ideal.absNorm I = p ^ e}) :
    {g : (primesOverFinsetP K p hp) → ℕ //
      ∑ 𝔭 : (primesOverFinsetP K p hp), g 𝔭 * 𝔭.1.inertiaDeg ℤ = e} :=
  ⟨fun 𝔭 => _root_.factorization I.1 𝔭.1, by
    have hsupp : ∀ 𝔮 ∈ (_root_.factorization I.1).support,
        𝔮 ∈ primesOverFinsetP K p hp ∧ Ideal.absNorm 𝔮 = p ^ (𝔮.inertiaDeg ℤ) :=
      fun 𝔮 h𝔮 => mem_primesOverFinset_of_factorization_ne_zero K hp I.2.2
        (Finsupp.mem_support_iff.mp h𝔮)
    have hpeq : p ^ e = p ^ (∑ 𝔭 : (primesOverFinsetP K p hp),
        𝔭.1.inertiaDeg ℤ * _root_.factorization I.1 𝔭.1) := by
      calc p ^ e = Ideal.absNorm I.1 := I.2.2.symm
        _ = ∏ 𝔮 ∈ (_root_.factorization I.1).support,
              (Ideal.absNorm 𝔮) ^ (_root_.factorization I.1 𝔮) := by
            conv_lhs => rw [← prod_factorization_support K I.2.1]
            rw [map_prod]
            exact Finset.prod_congr rfl (fun 𝔮 _ => by rw [map_pow])
        _ = ∏ 𝔮 ∈ primesOverFinsetP K p hp,
              (Ideal.absNorm 𝔮) ^ (_root_.factorization I.1 𝔮) := by
            apply Finset.prod_subset
            · intro 𝔮 h𝔮
              exact (hsupp 𝔮 h𝔮).1
            · intro 𝔮 _ h𝔮
              rw [Finsupp.notMem_support_iff.mp h𝔮, pow_zero]
        _ = ∏ 𝔭 : (primesOverFinsetP K p hp),
              (p ^ (𝔭.1.inertiaDeg ℤ)) ^ (_root_.factorization I.1 𝔭.1) := by
            rw [← Finset.prod_attach]
            refine Finset.prod_congr rfl (fun 𝔭 _ => ?_)
            rw [absNorm_eq_pow_inertiaDeg_of_mem K hp 𝔭.2]
        _ = p ^ (∑ 𝔭 : (primesOverFinsetP K p hp),
              𝔭.1.inertiaDeg ℤ * _root_.factorization I.1 𝔭.1) := by
            rw [← Finset.prod_pow_eq_pow_sum]
            refine Finset.prod_congr rfl (fun 𝔭 _ => ?_)
            rw [← pow_mul]
    have heq := Nat.pow_right_injective hp.two_le hpeq
    exact (Finset.sum_congr rfl (fun 𝔭 _ => mul_comm _ _)).trans heq.symm⟩

/-- Backward map: an exponent function recorded as a product of
prime powers. -/
noncomputable def idealEquivExpInvFun {p e : ℕ} (hp : p.Prime)
    (g : {g : (primesOverFinsetP K p hp) → ℕ //
      ∑ 𝔭 : (primesOverFinsetP K p hp), g 𝔭 * 𝔭.1.inertiaDeg ℤ = e}) :
    {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ Ideal.absNorm I = p ^ e} :=
  ⟨∏ 𝔭 : (primesOverFinsetP K p hp), 𝔭.1 ^ (g.1 𝔭), by
    have hnorm : Ideal.absNorm (∏ 𝔭 : (primesOverFinsetP K p hp), 𝔭.1 ^ (g.1 𝔭)) =
        p ^ e := by
      calc Ideal.absNorm (∏ 𝔭 : (primesOverFinsetP K p hp), 𝔭.1 ^ (g.1 𝔭))
          = ∏ 𝔭 : (primesOverFinsetP K p hp),
              (p ^ (𝔭.1.inertiaDeg ℤ)) ^ (g.1 𝔭) := by
            rw [map_prod]
            refine Finset.prod_congr rfl (fun 𝔭 _ => ?_)
            rw [map_pow, absNorm_eq_pow_inertiaDeg_of_mem K hp 𝔭.2]
        _ = p ^ (∑ 𝔭 : (primesOverFinsetP K p hp),
              𝔭.1.inertiaDeg ℤ * g.1 𝔭) := by
            rw [← Finset.prod_pow_eq_pow_sum]
            refine Finset.prod_congr rfl (fun 𝔭 _ => ?_)
            rw [← pow_mul]
        _ = p ^ e := by
            congr 1
            exact (Finset.sum_congr rfl (fun 𝔭 _ => mul_comm _ _)).trans g.2
    refine ⟨fun hbot => ?_, hnorm⟩
    rw [hbot] at hnorm
    have h0 : Ideal.absNorm (⊥ : Ideal (𝓞 K)) = 0 := by simp
    rw [h0] at hnorm
    exact (pow_pos hp.pos e).ne' hnorm.symm⟩

/-- Counting ideals of norm `p^e` by exponent functions on the primes
over `p`: the subtype of ideals of norm `p^e` is equivalent to the
subtype of exponent functions of weighted degree `e`. -/
noncomputable def idealEquivExp {p e : ℕ} (hp : p.Prime) :
    {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ Ideal.absNorm I = p ^ e} ≃
      {g : (primesOverFinsetP K p hp) → ℕ //
        ∑ 𝔭 : (primesOverFinsetP K p hp), g 𝔭 * 𝔭.1.inertiaDeg ℤ = e} where
  toFun := idealEquivExpToFun K hp
  invFun := idealEquivExpInvFun K hp
  left_inv I := by
    apply Subtype.ext
    show (∏ 𝔭 : (primesOverFinsetP K p hp),
        𝔭.1 ^ (_root_.factorization I.1 𝔭.1)) = I.1
    have hsupp : ∀ 𝔮 ∈ (_root_.factorization I.1).support,
        𝔮 ∈ primesOverFinsetP K p hp :=
      fun 𝔮 h𝔮 => (mem_primesOverFinset_of_factorization_ne_zero K hp I.2.2
        (Finsupp.mem_support_iff.mp h𝔮)).1
    calc (∏ 𝔭 : (primesOverFinsetP K p hp),
          𝔭.1 ^ (_root_.factorization I.1 𝔭.1))
        = ∏ 𝔮 ∈ primesOverFinsetP K p hp, 𝔮 ^ (_root_.factorization I.1 𝔮) := by
          conv_lhs => rw [Finset.univ_eq_attach]
          exact Finset.prod_attach (primesOverFinsetP K p hp)
            (fun 𝔮 : Ideal (𝓞 K) => 𝔮 ^ (_root_.factorization I.1 𝔮))
      _ = ∏ 𝔮 ∈ (_root_.factorization I.1).support,
            𝔮 ^ (_root_.factorization I.1 𝔮) :=
          (Finset.prod_subset (fun 𝔮 h𝔮 => hsupp 𝔮 h𝔮) (fun 𝔮 _ h𝔮 => by
            rw [Finsupp.notMem_support_iff.mp h𝔮, pow_zero])).symm
      _ = I.1 := prod_factorization_support K I.2.1
  right_inv g := by
    apply Subtype.ext
    funext 𝔭0
    show _root_.factorization
        (∏ 𝔭 : (primesOverFinsetP K p hp), 𝔭.1 ^ (g.1 𝔭)) 𝔭0.1 = g.1 𝔭0
    have hne : ∀ 𝔭 ∈ (Finset.univ : Finset (primesOverFinsetP K p hp)),
        𝔭.1 ^ (g.1 𝔭) ≠ ⊥ := by
      intro 𝔭 _
      apply pow_ne_zero
      have hmem := (mem_primesOverFinsetP_iff K hp).mp 𝔭.2
      intro hbot
      haveI := hmem.2
      rw [hbot] at hmem
      have h2 := hmem.2.over
      simp [hp.pos.ne'] at h2
    have hfact : _root_.factorization
        (∏ 𝔭 : (primesOverFinsetP K p hp), 𝔭.1 ^ (g.1 𝔭)) =
        ∑ 𝔭 : (primesOverFinsetP K p hp),
          _root_.factorization (𝔭.1 ^ (g.1 𝔭)) :=
      factorization_prod_finset K Finset.univ
        (fun 𝔭 : (primesOverFinsetP K p hp) => 𝔭.1 ^ (g.1 𝔭)) hne
    rw [hfact, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single 𝔭0]
    · have hmem := (mem_primesOverFinsetP_iff K hp).mp 𝔭0.2
      have hne0 : 𝔭0.1 ≠ ⊥ := by
        intro hbot
        haveI := hmem.2
        rw [hbot] at hmem
        have h2 := hmem.2.over
        simp [hp.pos.ne'] at h2
      rw [factorization_pow, factorization_prime_single K hmem.1 hne0]
      simp
    · intro 𝔭 _ hne'
      have hmem := (mem_primesOverFinsetP_iff K hp).mp 𝔭.2
      have hne1 : 𝔭.1 ≠ ⊥ := by
        intro hbot
        haveI := hmem.2
        rw [hbot] at hmem
        have h2 := hmem.2.over
        simp [hp.pos.ne'] at h2
      rw [factorization_pow, factorization_prime_single K hmem.1 hne1]
      have hval : (𝔭.1 : Ideal (𝓞 K)) ≠ 𝔭0.1 := fun h => hne' (Subtype.ext h)
      simp [Finsupp.smul_apply, Finsupp.single_apply, hval]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- Ideal count at prime powers equals the number of exponent
functions of weighted degree `e`. -/
theorem idealCount_prime_pow {p e : ℕ} (hp : p.Prime) :
    idealCount K (p ^ e) =
      (Nat.card {g : (primesOverFinsetP K p hp) → ℕ //
        ∑ 𝔭 : (primesOverFinsetP K p hp), g 𝔭 * 𝔭.1.inertiaDeg ℤ = e} : ℂ) := by
  unfold idealCount
  congr 1
  apply Nat.card_congr
  exact (Equiv.subtypeEquivRight (p := fun I : Ideal (𝓞 K) => Ideal.absNorm I = p ^ e)
    (q := fun I : Ideal (𝓞 K) => I ≠ ⊥ ∧ Ideal.absNorm I = p ^ e) (fun I => by
    constructor
    · intro h
      refine ⟨fun hbot => ?_, h⟩
      rw [hbot] at h
      have h0 : Ideal.absNorm (⊥ : Ideal (𝓞 K)) = 0 := by simp
      rw [h0] at h
      exact (pow_pos hp.pos e).ne' h.symm
    · exact fun h => h.2)).trans (idealEquivExp K hp)

/-- Splitting functions on an inserted finset subtype. -/
def piInsertEquiv {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s) :
    ((↥(insert a s)) → ℕ) ≃ ℕ × (↥s → ℕ) where
  toFun g := (g ⟨a, Finset.mem_insert_self a s⟩,
    fun i => g ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
  invFun z := fun j => if h : j.1 = a then z.1
    else z.2 ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩
  left_inv g := by
    funext j
    dsimp only []
    by_cases hj : j.1 = a
    · rw [dif_pos hj]
      congr 1
      exact Subtype.ext hj.symm
    · rw [dif_neg hj]
  right_inv z := by
    apply Prod.ext
    · exact dif_pos rfl
    · funext i
      have hia : ¬ (i.1 = a) := fun h => ha (by rw [← h]; exact i.2)
      show (if h : i.1 = a then z.1
        else z.2 ⟨i.1, (Finset.mem_insert.mp (Finset.mem_insert_of_mem i.2)).resolve_left h⟩) =
        z.2 i
      rw [dif_neg hia]

/-- Product over an inserted finset subtype splits as head times rest. -/
theorem prod_pi_insert {ι α : Type*} [DecidableEq ι] [CommMonoid α]
    {a : ι} {s : Finset ι} (ha : a ∉ s) (F : (↥(insert a s)) → α) :
    ∏ i : (↥(insert a s)), F i =
      F ⟨a, Finset.mem_insert_self a s⟩ *
        ∏ i : (↥s), F ⟨i.1, Finset.mem_insert_of_mem i.2⟩ := by
  classical
  set F' : ι → α := fun 𝔭 => if h : 𝔭 ∈ insert a s then F ⟨𝔭, h⟩ else 1 with hF'def
  have hF' : ∀ i : (↥(insert a s)), F i = F' i.1 := by
    intro i
    rw [hF'def]
    simp only []
    rw [dif_pos i.2]
  calc ∏ i : (↥(insert a s)), F i
      = ∏ i : (↥(insert a s)), F' i.1 :=
        Finset.prod_congr rfl (fun i _ => hF' i)
    _ = ∏ 𝔭 ∈ insert a s, F' 𝔭 := by
        rw [show (Finset.univ : Finset (↥(insert a s))) = (insert a s).attach from rfl]
        exact Finset.prod_attach _ _
    _ = F' a * ∏ 𝔭 ∈ s, F' 𝔭 := Finset.prod_insert ha
    _ = F ⟨a, Finset.mem_insert_self a s⟩ *
          ∏ i : (↥s), F ⟨i.1, Finset.mem_insert_of_mem i.2⟩ := by
        congr 1
        · rw [hF'def]
          simp only []
          rw [dif_pos (Finset.mem_insert_self a s)]
        · rw [← Finset.prod_attach s F']
          rw [show (Finset.univ : Finset (↥s)) = s.attach from rfl]
          refine Finset.prod_congr rfl (fun i _ => ?_)
          rw [hF'def]
          simp only []
          rw [dif_pos (Finset.mem_insert_of_mem i.2)]

/-- Summability of the normed pi-type geometric family over a finset. -/
theorem summable_norm_pi_pow {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℂ)
    (hx : ∀ i ∈ s, ‖x i‖ < 1) :
    Summable (fun g : (↥s) → ℕ => ∏ i : (↥s), ‖x i.1‖ ^ (g i)) := by
  induction s using Finset.induction with
  | empty =>
    have : (fun g : (↥(∅ : Finset ι)) → ℕ => ∏ i : (↥(∅ : Finset ι)), ‖x i.1‖ ^ (g i)) =
        fun _ => 1 := funext fun g => by simp
    rw [this]
    refine summable_of_sum_le (c := (1 : ℝ)) (fun _ => zero_le_one) (fun u => ?_)
    have hcard : u.card ≤ 1 := by
      have h := Finset.card_le_univ u
      rwa [Fintype.card_unique] at h
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  | insert a s ha ih =>
    have hx' : ∀ i ∈ s, ‖x i‖ < 1 := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have ih' := ih hx'
    have hF : (fun g : (↥(insert a s)) → ℕ => ∏ i : (↥(insert a s)), ‖x i.1‖ ^ (g i)) =
        (fun z : ℕ × ((↥s) → ℕ) => ‖x a‖ ^ z.1 * ∏ i : (↥s), ‖x i.1‖ ^ (z.2 i)) ∘
          piInsertEquiv ha := by
      funext g
      rw [prod_pi_insert ha (fun i => ‖x i.1‖ ^ (g i))]
      rfl
    rw [hF]
    refine (Equiv.summable_iff (piInsertEquiv ha)).mpr ?_
    rw [summable_prod_of_nonneg (f := fun z : ℕ × ((↥s) → ℕ) =>
      ‖x a‖ ^ z.1 * ∏ i : (↥s), ‖x i.1‖ ^ (z.2 i))
      (fun z => mul_nonneg (pow_nonneg (norm_nonneg _) _)
        (Finset.prod_nonneg (fun i _ => pow_nonneg (norm_nonneg _) _)))]
    constructor
    · intro t
      simpa using ih'.mul_left (‖x a‖ ^ t)
    · have h2 : (fun t : ℕ => ∑' (g : (↥s) → ℕ),
          ‖x a‖ ^ t * ∏ i : (↥s), ‖x i.1‖ ^ (g i)) =
          fun t => ‖x a‖ ^ t * (∑' (g : (↥s) → ℕ), ∏ i : (↥s), ‖x i.1‖ ^ (g i)) :=
        funext fun t => tsum_mul_left
      rw [h2]
      exact (summable_geometric_of_lt_one (norm_nonneg _)
        (hx a (Finset.mem_insert_self a s))).mul_right _

/-- HasSum of the pi-type geometric family over a finset. -/
theorem hasSum_pi_pow {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℂ)
    (hx : ∀ i ∈ s, ‖x i‖ < 1) :
    HasSum (fun g : (↥s) → ℕ => ∏ i : (↥s), (x i.1) ^ (g i))
      (∏ i ∈ s, (1 - x i)⁻¹) := by
  induction s using Finset.induction with
  | empty =>
    have hfun : (fun g : (↥(∅ : Finset ι)) → ℕ =>
        ∏ i : (↥(∅ : Finset ι)), (x i.1) ^ (g i)) = fun _ => 1 :=
      funext fun g => by simp
    rw [hfun]
    have hs : Summable (fun _ : (↥(∅ : Finset ι)) → ℕ => (1 : ℂ)) := by
      apply Summable.of_norm
      simp only [norm_one]
      refine summable_of_sum_le (c := (1 : ℝ)) (fun _ => zero_le_one) (fun u => ?_)
      have hcard : u.card ≤ 1 := by
        have h := Finset.card_le_univ u
        rwa [Fintype.card_unique] at h
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard
    have hval : HasSum (fun _ : (↥(∅ : Finset ι)) → ℕ => (1 : ℂ)) 1 :=
      hasSum_unique _
    simpa only [Finset.prod_empty] using hval
  | insert a s ha ih =>
    have hx' : ∀ i ∈ s, ‖x i‖ < 1 := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have ih' := ih hx'
    have hxa : ‖x a‖ < 1 := hx a (Finset.mem_insert_self a s)
    have hgeom : HasSum (fun t : ℕ => (x a) ^ t) ((1 - x a)⁻¹) :=
      hasSum_geometric_of_norm_lt_one hxa
    have hsum_norm_insert := summable_norm_pi_pow (insert a s) x hx
    have hprod_norm : Summable (fun z : ℕ × ((↥s) → ℕ) =>
        ‖(x a) ^ z.1 * ∏ i : (↥s), (x i.1) ^ (z.2 i)‖) := by
      have h1 : ∀ z : ℕ × ((↥s) → ℕ),
          (piInsertEquiv ha).symm z ⟨a, Finset.mem_insert_self a s⟩ = z.1 :=
        fun z => dif_pos rfl
      have h2 : ∀ (z : ℕ × ((↥s) → ℕ)) (i : (↥s)),
          (piInsertEquiv ha).symm z ⟨i.1, Finset.mem_insert_of_mem i.2⟩ = z.2 i :=
        fun z i => dif_neg (fun h => ha (by rw [← h]; exact i.2))
      have heq : (fun z : ℕ × ((↥s) → ℕ) =>
            ‖(x a) ^ z.1 * ∏ i : (↥s), (x i.1) ^ (z.2 i)‖) =
          (fun g : (↥(insert a s)) → ℕ =>
            ∏ i : (↥(insert a s)), ‖x i.1‖ ^ (g i)) ∘ (piInsertEquiv ha).symm := by
        funext z
        simp only [Function.comp_apply, norm_mul, norm_prod, norm_pow]
        rw [prod_pi_insert ha (fun i => ‖x i.1‖ ^ ((piInsertEquiv ha).symm z i)), h1 z]
        congr 1
        exact Finset.prod_congr rfl (fun i _ => by rw [h2 z i])
      rw [heq]
      exact (Equiv.summable_iff _).mpr hsum_norm_insert
    have hprod_has := hgeom.mul ih' hprod_norm.of_norm
    have hF : (fun g : (↥(insert a s)) → ℕ =>
          ∏ i : (↥(insert a s)), (x i.1) ^ (g i)) =
        (fun z : ℕ × ((↥s) → ℕ) => (x a) ^ z.1 *
          ∏ i : (↥s), (x i.1) ^ (z.2 i)) ∘ piInsertEquiv ha := by
      funext g
      simp only [Function.comp_apply]
      exact prod_pi_insert ha (fun i => (x i.1) ^ (g i))
    rw [hF, Finset.prod_insert ha]
    exact (Equiv.hasSum_iff (piInsertEquiv ha)).mpr hprod_has

/-- Cast of a finite product to a complex power splits over the factors. -/
theorem cast_prod_cpow {ι : Type*} (t : Finset ι) (a : ι → ℕ) (s : ℂ) :
    ((∏ i ∈ t, (a i : ℕ) : ℂ)) ^ (-s) = ∏ i ∈ t, ((a i : ℕ) : ℂ) ^ (-s) := by
  induction t using Finset.induction with
  | empty => simp
  | insert i t hi ih =>
    rw [← Nat.cast_prod, Finset.prod_insert hi, Finset.prod_insert hi, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, Nat.cast_prod, ih]

set_option maxHeartbeats 1600000 in
/-- The local factor at a rational prime `p`: the Dirichlet series
over prime powers of `p` equals the product over primes over `p` of
geometric local factors. -/
theorem localFactor_eq {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    (∑' e : ℕ, idealCount K (p ^ e) * ((p ^ e : ℕ) : ℂ) ^ (-s)) =
      ∏ 𝔭 : (primesOverFinsetP K p hp),
        (1 - ((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) ^ (-s))⁻¹ := by
  classical
  have hxnorm : ∀ 𝔭 : (primesOverFinsetP K p hp),
      ‖(((Ideal.absNorm 𝔭.1 : ℕ) : ℂ)) ^ (-s)‖ < 1 := by
    intro 𝔭
    have hmem := (mem_primesOverFinsetP_iff K hp).mp 𝔭.2
    have hmem_p : (p : 𝓞 K) ∈ 𝔭.1 := (mem_liesOver_span_iff K hp hmem.1).mp hmem.2
    have hne : 𝔭.1 ≠ ⊥ := fun hbot => by
      rw [hbot] at hmem_p
      exact (Nat.cast_ne_zero.mpr hp.pos.ne') (Ideal.mem_bot.mp hmem_p)
    have hge : 1 < Ideal.absNorm 𝔭.1 := by
      have h1 : Ideal.absNorm 𝔭.1 ≠ 1 :=
        fun h1 => hmem.1.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
      have hi : 0 < 𝔭.1.inertiaDeg ℤ := by
        by_contra hc
        push_neg at hc
        have h0 : 𝔭.1.inertiaDeg ℤ = 0 := by omega
        rw [absNorm_eq_pow_inertiaDeg_of_mem K hp 𝔭.2, h0, pow_zero] at h1
        exact h1 rfl
      rw [absNorm_eq_pow_inertiaDeg_of_mem K hp 𝔭.2]
      exact Nat.one_lt_pow hi.ne' hp.one_lt
    have hcast : (((Ideal.absNorm 𝔭.1 : ℕ)) : ℂ) =
        ((Ideal.absNorm 𝔭.1 : ℝ) : ℂ) := by norm_cast
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast (by omega : 0 < Ideal.absNorm 𝔭.1)),
      Complex.neg_re, Real.rpow_neg (by positivity)]
    refine inv_lt_one_of_one_lt₀ ?_
    exact Real.one_lt_rpow (by exact_mod_cast hge) (by linarith)
  have hHas := hasSum_pi_pow (primesOverFinsetP K p hp)
    (fun 𝔭 : Ideal (𝓞 K) => ((Ideal.absNorm 𝔭 : ℕ) : ℂ) ^ (-s))
    (fun 𝔭 h𝔭 => hxnorm ⟨𝔭, h𝔭⟩)
  have hterm : ∀ g : (primesOverFinsetP K p hp) → ℕ,
      (∏ 𝔭 : (primesOverFinsetP K p hp),
        (((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) ^ (-s)) ^ (g 𝔭)) =
        ((p ^ (∑ 𝔭 : (primesOverFinsetP K p hp), g 𝔭 * 𝔭.1.inertiaDeg ℤ) : ℕ) : ℂ) ^ (-s) := by
    intro g
    calc (∏ 𝔭 : (primesOverFinsetP K p hp),
          (((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) ^ (-s)) ^ (g 𝔭))
        = ∏ 𝔭 : (primesOverFinsetP K p hp),
            (((Ideal.absNorm 𝔭.1) ^ (g 𝔭) : ℕ) : ℂ) ^ (-s) := by
          refine Finset.prod_congr rfl (fun 𝔭 _ => ?_)
          rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
            ← Complex.cpow_nat_mul]
      _ = (((∏ 𝔭 : (primesOverFinsetP K p hp),
            (Ideal.absNorm 𝔭.1) ^ (g 𝔭)) : ℕ) : ℂ) ^ (-s) := by
          rw [Nat.cast_prod]
          exact (cast_prod_cpow Finset.univ _ s).symm
      _ = ((p ^ (∑ 𝔭 : (primesOverFinsetP K p hp), g 𝔭 * 𝔭.1.inertiaDeg ℤ) : ℕ) : ℂ) ^ (-s) := by
          congr 2
          calc (∏ 𝔭 : (primesOverFinsetP K p hp), (Ideal.absNorm 𝔭.1) ^ (g 𝔭))
              = ∏ 𝔭 : (primesOverFinsetP K p hp),
                  (p ^ (𝔭.1.inertiaDeg ℤ)) ^ (g 𝔭) :=
                Finset.prod_congr rfl (fun 𝔭 _ =>
                  by rw [absNorm_eq_pow_inertiaDeg_of_mem K hp 𝔭.2])
            _ = p ^ (∑ 𝔭 : (primesOverFinsetP K p hp), g 𝔭 * 𝔭.1.inertiaDeg ℤ) := by
                rw [← Finset.prod_pow_eq_pow_sum]
                refine Finset.prod_congr rfl (fun 𝔭 _ => ?_)
                rw [← pow_mul, mul_comm]
  have hfib : ∀ e : ℕ, Summable
      (fun g : {g : (primesOverFinsetP K p hp) → ℕ //
          ∑ 𝔭 : (primesOverFinsetP K p hp), g 𝔭 * 𝔭.1.inertiaDeg ℤ = e} =>
        ∏ 𝔭 : (primesOverFinsetP K p hp),
          (((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) ^ (-s)) ^ (g.1 𝔭)) := by
    intro e
    exact hHas.summable.comp_injective Subtype.val_injective
  have hsigma : Summable
      (fun x : (Σ e : ℕ, {g : (primesOverFinsetP K p hp) → ℕ //
          ∑ 𝔭 : (primesOverFinsetP K p hp), g 𝔭 * 𝔭.1.inertiaDeg ℤ = e}) =>
        ∏ 𝔭 : (primesOverFinsetP K p hp),
          (((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) ^ (-s)) ^ (x.2.1 𝔭)) := by
    have h := (Equiv.summable_iff (Equiv.sigmaFiberEquiv
      (fun g : (primesOverFinsetP K p hp) → ℕ =>
        ∑ 𝔭 : (primesOverFinsetP K p hp), g 𝔭 * 𝔭.1.inertiaDeg ℤ))).mpr hHas.summable
    exact h
  calc (∑' e : ℕ, idealCount K (p ^ e) * ((p ^ e : ℕ) : ℂ) ^ (-s))
      = ∑' e : ℕ, ∑' (g : {g : (primesOverFinsetP K p hp) → ℕ //
            ∑ 𝔭 : (primesOverFinsetP K p hp), g 𝔭 * 𝔭.1.inertiaDeg ℤ = e}),
          ∏ 𝔭 : (primesOverFinsetP K p hp),
            (((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) ^ (-s)) ^ (g.1 𝔭) := by
        refine tsum_congr (fun e => ?_)
        have hinertia : ∀ 𝔭 : (primesOverFinsetP K p hp), 0 < 𝔭.1.inertiaDeg ℤ := by
          intro 𝔭
          have hmem := (mem_primesOverFinsetP_iff K hp).mp 𝔭.2
          have h1 : Ideal.absNorm 𝔭.1 ≠ 1 :=
            fun h1 => hmem.1.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
          by_contra hc
          push_neg at hc
          have h0 : 𝔭.1.inertiaDeg ℤ = 0 := by omega
          rw [absNorm_eq_pow_inertiaDeg_of_mem K hp 𝔭.2, h0, pow_zero] at h1
          exact h1 rfl
        haveI : Finite {g : (primesOverFinsetP K p hp) → ℕ //
            ∑ 𝔭 : (primesOverFinsetP K p hp), g 𝔭 * 𝔭.1.inertiaDeg ℤ = e} := by
          refine Finite.of_injective
            (f := fun (g : {g : (primesOverFinsetP K p hp) → ℕ //
                ∑ 𝔭 : (primesOverFinsetP K p hp), g 𝔭 * 𝔭.1.inertiaDeg ℤ = e})
              (i : (primesOverFinsetP K p hp)) =>
              (⟨g.1 i, Nat.lt_succ_of_le (by
                have hle : g.1 i * i.1.inertiaDeg ℤ ≤ e := by
                  have h := Finset.single_le_sum
                    (f := fun 𝔭 : (primesOverFinsetP K p hp) =>
                      g.1 𝔭 * 𝔭.1.inertiaDeg ℤ) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
                  rwa [g.2] at h
                exact le_trans (Nat.le_mul_of_pos_right _ (hinertia i)) hle)⟩ : Fin (e + 1))) ?_
          intro g1 g2 h
          apply Subtype.ext
          funext i
          have hci := congr_fun h i
          exact Fin.ext_iff.mp hci
        haveI : Fintype {g : (primesOverFinsetP K p hp) → ℕ //
            ∑ 𝔭 : (primesOverFinsetP K p hp), g 𝔭 * 𝔭.1.inertiaDeg ℤ = e} :=
          Fintype.ofFinite _
        rw [idealCount_prime_pow K hp, tsum_fintype]
        have hconst : ∀ g : {g : (primesOverFinsetP K p hp) → ℕ //
            ∑ 𝔭 : (primesOverFinsetP K p hp), g 𝔭 * 𝔭.1.inertiaDeg ℤ = e},
            (∏ 𝔭 : (primesOverFinsetP K p hp),
              (((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) ^ (-s)) ^ (g.1 𝔭)) =
              ((p ^ e : ℕ) : ℂ) ^ (-s) := by
          intro g
          rw [hterm g.1, g.2]
        rw [Finset.sum_congr rfl (fun g _ => hconst g), Finset.sum_const, nsmul_eq_mul,
          Nat.card_eq_fintype_card, Finset.card_univ]
    _ = ∑' (x : (Σ e : ℕ, {g : (primesOverFinsetP K p hp) → ℕ //
            ∑ 𝔭 : (primesOverFinsetP K p hp), g 𝔭 * 𝔭.1.inertiaDeg ℤ = e})),
          ∏ 𝔭 : (primesOverFinsetP K p hp),
            (((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) ^ (-s)) ^ (x.2.1 𝔭) :=
        (Summable.tsum_sigma' hfib hsigma).symm
    _ = ∑' (g : (primesOverFinsetP K p hp) → ℕ),
          ∏ 𝔭 : (primesOverFinsetP K p hp),
            (((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) ^ (-s)) ^ (g 𝔭) := by
        rw [← Equiv.tsum_eq (Equiv.sigmaFiberEquiv
          (fun g : (primesOverFinsetP K p hp) → ℕ =>
            ∑ 𝔭 : (primesOverFinsetP K p hp), g 𝔭 * 𝔭.1.inertiaDeg ℤ))
          (fun g : (primesOverFinsetP K p hp) → ℕ =>
            ∏ 𝔭 : (primesOverFinsetP K p hp),
              (((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) ^ (-s)) ^ (g 𝔭))]
        refine tsum_congr (fun c => ?_)
        rfl
    _ = ∏ 𝔭 : (primesOverFinsetP K p hp),
          (1 - ((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) ^ (-s))⁻¹ := by
        rw [hHas.tsum_eq]
        rw [← Finset.prod_attach (primesOverFinsetP K p hp)
          (fun 𝔭 : Ideal (𝓞 K) => (1 - ((Ideal.absNorm 𝔭 : ℕ) : ℂ) ^ (-s))⁻¹)]
        refine Finset.prod_congr rfl (fun 𝔭 _ => ?_)
        rfl

/-- Norm summability over nonzero ideals, grouped by norm
(comparison with the Phase 46 ideal-count series). -/
theorem summable_norm_ideal_subtype {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} =>
      ((Ideal.absNorm I.1 : ℕ) : ℝ) ^ (-s.re)) := by
  classical
  have hP46 := summable_norm_idealCount_term K hs
  have hnormeq : ∀ n : ℕ,
      ‖(if n = 0 then (0 : ℂ) else idealCount K n * ((n : ℕ) : ℂ) ^ (-s))‖ =
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * ((n : ℕ) : ℝ) ^ (-s.re) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow (show (-s.re) ≠ 0 by linarith)]
    · rw [if_neg (Nat.pos_iff_ne_zero.mp hn)]
      have hcast : (((n : ℕ)) : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
      unfold idealCount
      rw [Complex.norm_mul, Complex.norm_natCast, hcast,
        Complex.norm_cpow_eq_rpow_re_of_pos (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn),
        Complex.neg_re]
  have hsum46 : Summable (fun n : ℕ =>
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * ((n : ℕ) : ℝ) ^ (-s.re)) :=
    hP46.congr hnormeq
  have hfin : ∀ n : ℕ, Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
    intro n
    haveI : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ n} :=
      (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) n).fintype
    haveI : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
      refine Finite.of_injective
        (f := fun x : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =>
          (⟨x.1, le_of_eq x.2⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ n})) ?_
      intro a b h
      exact Subtype.ext (congrArg (fun x : {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ n} => x.1) h)
    exact Fintype.ofFinite _
  have hsigma : Summable
      (fun x : (Σ n : ℕ, {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // Ideal.absNorm I.1 = n}) =>
        ((Ideal.absNorm x.2.1.1 : ℕ) : ℝ) ^ (-s.re)) := by
    rw [summable_sigma_of_nonneg (fun x => Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    constructor
    · intro n
      haveI : Fintype {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // Ideal.absNorm I.1 = n} := by
        haveI : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := hfin n
        haveI : Finite {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // Ideal.absNorm I.1 = n} := by
          refine Finite.of_injective
            (f := fun x : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // Ideal.absNorm I.1 = n} =>
              (⟨x.1.1, x.2⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I = n})) ?_
          intro a b h
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun x : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} => x.1) h
        exact Fintype.ofFinite _
      refine summable_of_sum_le (c := (Fintype.card
        {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // Ideal.absNorm I.1 = n} : ℝ) *
        ((n : ℕ) : ℝ) ^ (-s.re)) (fun x => Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (fun u => ?_)
      calc ∑ x ∈ u, ((Ideal.absNorm x.1.1 : ℕ) : ℝ) ^ (-s.re)
          = ∑ x ∈ u, ((n : ℕ) : ℝ) ^ (-s.re) :=
            Finset.sum_congr rfl (fun x _ => by rw [x.2])
        _ ≤ (Fintype.card {I : {I : Ideal (𝓞 K) // I ≠ ⊥} //
              Ideal.absNorm I.1 = n} : ℝ) * ((n : ℕ) : ℝ) ^ (-s.re) := by
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ u)
              (s := u) (t := Finset.univ)
              (f := fun _ : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // Ideal.absNorm I.1 = n} =>
                ((n : ℕ) : ℝ) ^ (-s.re))
              (fun x _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
            refine hle.trans_eq ?_
            simp [Finset.sum_const, nsmul_eq_mul]
    · refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsum46
      · haveI : Fintype {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // Ideal.absNorm I.1 = n} := by
          haveI : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := hfin n
          haveI : Finite {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // Ideal.absNorm I.1 = n} := by
            refine Finite.of_injective
              (f := fun x : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // Ideal.absNorm I.1 = n} =>
                (⟨x.1.1, x.2⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I = n})) ?_
            intro a b h
            apply Subtype.ext
            apply Subtype.ext
            exact congrArg (fun x : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} => x.1) h
          exact Fintype.ofFinite _
        rw [tsum_fintype, Finset.sum_congr rfl (g := fun _ : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} //
            Ideal.absNorm I.1 = n} => ((n : ℕ) : ℝ) ^ (-s.re))
          (fun x _ => by rw [x.2])]
        simp [Finset.sum_const, nsmul_eq_mul, mul_nonneg, Real.rpow_nonneg]
      · haveI : Fintype {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // Ideal.absNorm I.1 = n} := by
          haveI : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := hfin n
          haveI : Finite {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // Ideal.absNorm I.1 = n} := by
            refine Finite.of_injective
              (f := fun x : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // Ideal.absNorm I.1 = n} =>
                (⟨x.1.1, x.2⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I = n})) ?_
            intro a b h
            apply Subtype.ext
            apply Subtype.ext
            exact congrArg (fun x : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} => x.1) h
          exact Fintype.ofFinite _
        haveI : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := hfin n
        have hcard : Nat.card {I : {I : Ideal (𝓞 K) // I ≠ ⊥} //
            Ideal.absNorm I.1 = n} ≤
            Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_le_of_injective
            (fun x : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // Ideal.absNorm I.1 = n} =>
              (⟨x.1.1, x.2⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}))
            (by intro a b h
                apply Subtype.ext
                apply Subtype.ext
                exact congrArg (fun x : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} => x.1) h)
        have hinner : (∑' (x : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} //
              Ideal.absNorm I.1 = n}), ((Ideal.absNorm x.1.1 : ℕ) : ℝ) ^ (-s.re)) =
            (Nat.card {I : {I : Ideal (𝓞 K) // I ≠ ⊥} //
              Ideal.absNorm I.1 = n} : ℝ) * ((n : ℕ) : ℝ) ^ (-s.re) := by
          rw [tsum_fintype, Finset.sum_congr rfl
            (g := fun _ : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} //
              Ideal.absNorm I.1 = n} => ((n : ℕ) : ℝ) ^ (-s.re))
            (fun x _ => by rw [x.2])]
          simp [Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card]
        rw [hinner]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact (Equiv.summable_iff (Equiv.sigmaFiberEquiv
    (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} => Ideal.absNorm I.1))).mp hsigma

/-- The rational prime below a height-one prime: the absolute norm
of its contraction to `ℤ`. -/
noncomputable def primeBelow (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : ℕ :=
  Ideal.absNorm (v.asIdeal.under ℤ)

theorem primeBelow_prime (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (primeBelow K v).Prime :=
  (under_prime_and_dvd K v.ne_bot).1

theorem liesOver_primeBelow (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.LiesOver (Ideal.span {((primeBelow K v : ℕ) : ℤ)}) := by
  have hmem : ((primeBelow K v : ℕ) : ℤ) ∈ v.asIdeal.under ℤ := by
    show ((Ideal.absNorm (v.asIdeal.under ℤ) : ℕ) : ℤ) ∈ v.asIdeal.under ℤ
    exact Ideal.absNorm_mem _
  have hle : Ideal.span {((primeBelow K v : ℕ) : ℤ)} ≤ v.asIdeal.under ℤ :=
    (Ideal.span_singleton_le_iff_mem _).mpr hmem
  have hmax : (Ideal.span {((primeBelow K v : ℕ) : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast (primeBelow_prime K v).pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp (primeBelow_prime K v))).isMaximal
      (by simp [(primeBelow_prime K v).pos.ne'])
  have hne_top : v.asIdeal.under ℤ ≠ ⊤ := by
    intro htop
    have h2 : Ideal.absNorm (v.asIdeal.under ℤ) = primeBelow K v := rfl
    rw [htop] at h2
    simp at h2
    have hge := (primeBelow_prime K v).two_le
    omega
  exact ⟨hmax.eq_of_le hne_top hle⟩

theorem primeBelow_mem (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ((primeBelow K v : ℕ) : 𝓞 K) ∈ v.asIdeal := by
  have hle : Ideal.span {((primeBelow K v : ℕ) : ℤ)} ≤ v.asIdeal.under ℤ :=
    le_of_eq (liesOver_primeBelow K v).over
  have hmem : ((primeBelow K v : ℕ) : ℤ) ∈ v.asIdeal.under ℤ :=
    hle (Ideal.mem_span_singleton_self _)
  simpa [Ideal.under] using hmem

/-- Primes over rational primes are exactly the height-one primes. -/
noncomputable def primeIdealsEquiv :
    (Σ p : Nat.Primes, (primesOverFinsetP K p.1 p.2)) ≃
      IsDedekindDomain.HeightOneSpectrum (𝓞 K) where
  toFun x := ⟨x.2.1, ((mem_primesOverFinsetP_iff K x.1.2).mp x.2.2).1, by
    have hmem := (mem_primesOverFinsetP_iff K x.1.2).mp x.2.2
    have hmem_p : (x.1.1 : 𝓞 K) ∈ x.2.1 :=
      (mem_liesOver_span_iff K x.1.2 hmem.1).mp hmem.2
    intro hbot
    rw [hbot] at hmem_p
    exact (Nat.cast_ne_zero.mpr x.1.2.pos.ne') (Ideal.mem_bot.mp hmem_p)⟩
  invFun v := ⟨⟨primeBelow K v, primeBelow_prime K v⟩,
    ⟨v.asIdeal, (mem_primesOverFinsetP_iff K (primeBelow_prime K v)).mpr
      ⟨v.isPrime, liesOver_primeBelow K v⟩⟩⟩
  left_inv x := by
    obtain ⟨p, 𝔭⟩ := x
    have hmem := (mem_primesOverFinsetP_iff K p.2).mp 𝔭.2
    set v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨𝔭.1, hmem.1, by
        intro hbot
        have hmem_p : (p.1 : 𝓞 K) ∈ 𝔭.1 :=
          (mem_liesOver_span_iff K p.2 hmem.1).mp hmem.2
        rw [hbot] at hmem_p
        exact (Nat.cast_ne_zero.mpr p.2.pos.ne') (Ideal.mem_bot.mp hmem_p)⟩ with hv
    have h1 : primeBelow K v = p.1 := by
      show Ideal.absNorm (𝔭.1.under ℤ) = p.1
      have hover : Ideal.span {((p.1 : ℕ) : ℤ)} = 𝔭.1.under ℤ := hmem.2.over
      rw [← hover, Ideal.absNorm_span_singleton]
      simp
    have hp_eq : (⟨primeBelow K v, primeBelow_prime K v⟩ : Nat.Primes) = p :=
      Subtype.ext h1
    refine Sigma.ext_iff.mpr ⟨hp_eq, ?_⟩
    refine (Subtype.heq_iff_coe_eq (fun x => by
      show x ∈ primesOverFinsetP K (primeBelow K v) (primeBelow_prime K v) ↔
        x ∈ primesOverFinsetP K p.1 p.2
      simp only [h1])).mpr rfl
  right_inv v := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    rfl

set_option maxHeartbeats 800000 in
/-- Norm summability over the height-one spectrum. -/
theorem summable_norm_heightOne {s : ℂ} (hs : 1 < s.re) :
    Summable (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
      ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re)) := by
  refine summable_of_sum_le
    (c := ∑' (I : {I : Ideal (𝓞 K) // I ≠ ⊥}),
      ((Ideal.absNorm I.1 : ℕ) : ℝ) ^ (-s.re))
    (fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun T => ?_)
  have hinj : Function.Injective
      (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
        (⟨v.asIdeal, v.ne_bot⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥})) :=
    fun a b h => IsDedekindDomain.HeightOneSpectrum.ext (Subtype.ext_iff.mp h)
  calc ∑ v ∈ T, ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re)
      = ∑ I ∈ T.image (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
          (⟨v.asIdeal, v.ne_bot⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥})),
          ((Ideal.absNorm I.1 : ℕ) : ℝ) ^ (-s.re) := by
        rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    _ ≤ ∑' (I : {I : Ideal (𝓞 K) // I ≠ ⊥}),
          ((Ideal.absNorm I.1 : ℕ) : ℝ) ^ (-s.re) :=
        Summable.sum_le_tsum _ (fun I _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (summable_norm_ideal_subtype K hs)

/-- Norm summability over the sigma type of primes over rational primes. -/
theorem summable_norm_sigma {s : ℂ} (hs : 1 < s.re) :
    Summable (fun x : (Σ p : Nat.Primes, (primesOverFinsetP K p.1 p.2)) =>
      ((Ideal.absNorm x.2.1 : ℕ) : ℝ) ^ (-s.re)) :=
  (Equiv.summable_iff (primeIdealsEquiv K)).mpr (summable_norm_heightOne K hs)

/-- Multipliability of the prime-ideal local factors over the sigma type. -/
theorem multipliable_sigma_local {s : ℂ} (hs : 1 < s.re) :
    Multipliable (fun x : (Σ p : Nat.Primes, (primesOverFinsetP K p.1 p.2)) =>
      (1 - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s))⁻¹) := by
  classical
  have hge2 : ∀ x : (Σ p : Nat.Primes, (primesOverFinsetP K p.1 p.2)),
      2 ≤ Ideal.absNorm x.2.1 := by
    intro x
    have hmem := (mem_primesOverFinsetP_iff K x.1.2).mp x.2.2
    have hmem_p : (x.1.1 : 𝓞 K) ∈ x.2.1 :=
      (mem_liesOver_span_iff K x.1.2 hmem.1).mp hmem.2
    have hne : x.2.1 ≠ ⊥ := fun hbot => by
      rw [hbot] at hmem_p
      exact (Nat.cast_ne_zero.mpr x.1.2.pos.ne') (Ideal.mem_bot.mp hmem_p)
    have h0 : Ideal.absNorm x.2.1 ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact hne
    have h1 : Ideal.absNorm x.2.1 ≠ 1 :=
      fun h1 => hmem.1.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
    omega
  have hnormx : ∀ x : (Σ p : Nat.Primes, (primesOverFinsetP K p.1 p.2)),
      ‖(((Ideal.absNorm x.2.1 : ℕ)) : ℂ) ^ (-s)‖ =
        ((Ideal.absNorm x.2.1 : ℕ) : ℝ) ^ (-s.re) := by
    intro x
    have hcast : (((Ideal.absNorm x.2.1 : ℕ)) : ℂ) =
        ((Ideal.absNorm x.2.1 : ℝ) : ℂ) := by norm_cast
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos
      (show (0 : ℝ) < ((Ideal.absNorm x.2.1 : ℕ) : ℝ) by
        exact_mod_cast (show 0 < Ideal.absNorm x.2.1 by have h := hge2 x; omega)),
      Complex.neg_re]
  have hhalf : ∀ x : (Σ p : Nat.Primes, (primesOverFinsetP K p.1 p.2)),
      ‖(((Ideal.absNorm x.2.1 : ℕ)) : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
    intro x
    rw [hnormx x]
    calc ((Ideal.absNorm x.2.1 : ℕ) : ℝ) ^ (-s.re)
        ≤ ((2 : ℕ) : ℝ) ^ (-s.re) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num)]
          apply inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
          exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hge2 x) (by linarith)
      _ ≤ ((2 : ℕ) : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num [Real.rpow_neg_one]
  have heq : ∀ x : (Σ p : Nat.Primes, (primesOverFinsetP K p.1 p.2)),
      (1 - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s))⁻¹ =
        1 + ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s) *
          (1 - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s))⁻¹ := by
    intro x
    have hz1 : ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s) ≠ 1 := by
      intro h
      have hlt := hhalf x
      rw [h] at hlt
      simp at hlt
      linarith
    have h1z : (1 : ℂ) - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s) ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm hz1)
    calc (1 - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s))⁻¹
        = (((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s) +
            (1 - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s))) *
          (1 - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s))⁻¹ := by
          rw [show ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s) +
              (1 - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s)) = (1 : ℂ) by ring, one_mul]
      _ = 1 + ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s) *
            (1 - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s))⁻¹ := by
          rw [add_mul, mul_inv_cancel₀ h1z, add_comm]
  have hbound : ∀ x : (Σ p : Nat.Primes, (primesOverFinsetP K p.1 p.2)),
      ‖((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s) *
        (1 - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s))⁻¹‖ ≤
        2 * ((Ideal.absNorm x.2.1 : ℕ) : ℝ) ^ (-s.re) := by
    intro x
    have hinv : ‖(1 - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s))⁻¹‖ ≤ 2 := by
      have h1 : (0 : ℝ) < 1 - ‖((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s)‖ := by
        have := hhalf x
        linarith
      have h2 : (1 : ℝ) - ‖((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s)‖ ≤
          ‖(1 : ℂ) - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s)‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s))
        simpa using h
      calc ‖(1 - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s))⁻¹‖
          = ‖(1 : ℂ) - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s)‖⁻¹ := norm_inv _
        _ ≤ (1 - ‖((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s)‖)⁻¹ :=
          inv_anti₀ h1 h2
        _ ≤ 2 := by
          rw [inv_le_iff_one_le_mul₀ h1]
          have := hhalf x
          linarith
    calc ‖((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s) *
          (1 - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s))⁻¹‖
        = ‖((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s)‖ *
            ‖(1 - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s))⁻¹‖ := norm_mul _ _
      _ ≤ ‖((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s)‖ * 2 :=
          mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
      _ = 2 * ((Ideal.absNorm x.2.1 : ℕ) : ℝ) ^ (-s.re) := by
          rw [hnormx x]; ring
  have hsumm : Summable (fun x : (Σ p : Nat.Primes, (primesOverFinsetP K p.1 p.2)) =>
      ‖((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s) *
        (1 - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s))⁻¹‖) :=
    Summable.of_nonneg_of_le (fun x => norm_nonneg _) hbound
      ((summable_norm_sigma K hs).mul_left 2)
  have hmul := multipliable_one_add_of_summable hsumm
  have hfun : (fun x : (Σ p : Nat.Primes, (primesOverFinsetP K p.1 p.2)) =>
        (1 - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s))⁻¹) =
      (fun x : (Σ p : Nat.Primes, (primesOverFinsetP K p.1 p.2)) =>
        1 + ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s) *
          (1 - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s))⁻¹) :=
    funext heq
  rw [hfun]
  exact hmul

/-- **Prime-ideal Euler product for `dedekindZeta`** (Re `s` > 1):
`ζ_K(s) = ∏'_{𝔭} (1 − N𝔭^{-s})^{-1}` over the height-one spectrum,
assembled from the rational Euler product (Phase 46) and the local
factor identity (this module). -/
theorem dedekindZeta_eq_eulerProduct_primeIdeals {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K s =
      ∏' (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
        (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹ := by
  classical
  have hfiber : ∀ p : Nat.Primes, Multipliable
      (fun 𝔭 : (primesOverFinsetP K p.1 p.2) =>
        (1 - ((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) ^ (-s))⁻¹) :=
    fun p => (hasProd_fintype _).multipliable
  calc NumberField.dedekindZeta K s
      = ∏' (p : Nat.Primes), ∑' e : ℕ,
          idealCount K ((p.1) ^ e) * (((p.1) ^ e : ℕ) : ℂ) ^ (-s) :=
        dedekindZeta_eq_eulerProduct K hs
    _ = ∏' (p : Nat.Primes), ∏ 𝔭 : (primesOverFinsetP K p.1 p.2),
          (1 - ((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) ^ (-s))⁻¹ :=
        tprod_congr (fun p => localFactor_eq K p.2 hs)
    _ = ∏' (p : Nat.Primes) (𝔭 : (primesOverFinsetP K p.1 p.2)),
          (1 - ((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) ^ (-s))⁻¹ :=
        tprod_congr (fun p => (tprod_fintype _).symm)
    _ = ∏' (x : (Σ p : Nat.Primes, (primesOverFinsetP K p.1 p.2))),
          (1 - ((Ideal.absNorm x.2.1 : ℕ) : ℂ) ^ (-s))⁻¹ :=
        (Multipliable.tprod_sigma' hfiber (multipliable_sigma_local K hs)).symm
    _ = ∏' (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
          (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹ :=
        Equiv.tprod_eq (primeIdealsEquiv K)
          (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
            (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹)

/-! ## Phase 54 — `K_{m,n}` construction (ℂ-adjoin route)

`K_{m,n} = ℚ(ζ_{2l}, 4^{1/(2m)}, k^{1/(2n}))` inside `ℂ`,
`l = lcm(m,n)`, following the Phase 46 S1 audit route (a):
explicit exp/log generators, `NumberField` instance, internal
tower packaging, and `IsGalois ℚ K_{m,n}`. -/

/-- The canonical primitive `2l`-th root of unity in `ℂ`. -/
noncomputable def zetaC (l : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (2 * l))

/-- The canonical `(2m)`-th root of `4` in `ℂ`. -/
noncomputable def alphaC (m : ℕ) : ℂ :=
  Complex.exp (Complex.log (4 : ℂ) / (((2 * m : ℕ)) : ℂ))

/-- The canonical `(2n)`-th root of `k` in `ℂ`. -/
noncomputable def betaC (n : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (Complex.log (k : ℂ) / (((2 * n : ℕ)) : ℂ))

/-- `K_{m,n} = ℚ(ζ_{2l}, 4^{1/(2m)}, k^{1/(2n}))` as an intermediate
field of `ℂ`, `l = lcm(m, n)`. -/
noncomputable def KMN (m n : ℕ) (k : ℤ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {zetaC (Nat.lcm m n), alphaC m, betaC n k}

/-- Uniform root power law in `ℂ`. -/
theorem exp_log_div_pow {a : ℂ} (ha : a ≠ 0) {N : ℕ} (hN : N ≠ 0) :
    (Complex.exp (Complex.log a / (N : ℂ))) ^ N = a := by
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hN),
    Complex.exp_log ha]

theorem zetaC_prim {l : ℕ} (hl : l ≠ 0) : IsPrimitiveRoot (zetaC l) (2 * l) := by
  have h := Complex.isPrimitiveRoot_exp (2 * l) (by positivity)
  simpa [zetaC] using h

theorem alphaC_pow {m : ℕ} (hm : m ≠ 0) : (alphaC m) ^ (2 * m) = 4 := by
  have h := exp_log_div_pow (a := (4 : ℂ)) (by norm_num) (N := 2 * m) (by positivity)
  exact h

theorem betaC_pow {n : ℕ} (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    (betaC n k) ^ (2 * n) = (k : ℂ) := by
  have h := exp_log_div_pow (a := (k : ℂ)) (by exact_mod_cast hk) (N := 2 * n)
    (by positivity)
  exact h

theorem isIntegral_zetaC {l : ℕ} (hl : l ≠ 0) : IsIntegral ℚ (zetaC l) :=
  ((zetaC_prim hl).isIntegral (by positivity)).tower_top

theorem isIntegral_alphaC {m : ℕ} (hm : m ≠ 0) : IsIntegral ℚ (alphaC m) := by
  refine ⟨Polynomial.X ^ (2 * m) - Polynomial.C (4 : ℚ),
    Polynomial.monic_X_pow_sub_C _ (by positivity), ?_⟩
  simp [alphaC_pow hm]

theorem isIntegral_betaC {n : ℕ} (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    IsIntegral ℚ (betaC n k) := by
  refine ⟨Polynomial.X ^ (2 * n) - Polynomial.C ((k : ℤ) : ℚ),
    Polynomial.monic_X_pow_sub_C _ (by positivity), ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, betaC_pow hn hk]
  simp

/-- `K_{m,n}` is a number field. -/
theorem numberField_KMN {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    NumberField (KMN m n k) := by
  have hl : Nat.lcm m n ≠ 0 := by
    rw [Ne, Nat.lcm_eq_zero_iff]
    push_neg
    exact ⟨hm, hn⟩
  have hfin : FiniteDimensional ℚ (KMN m n k) :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => by
      simp only [KMN, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact isIntegral_zetaC hl
      · exact isIntegral_alphaC hm
      · exact isIntegral_betaC hn hk)
  haveI := hfin
  exact NumberField.of_module_finite ℚ _

/-- `ζ_{2l}` as an element of `K_{m,n}` (internal packaging). -/
noncomputable def zetaK (m n : ℕ) (k : ℤ) : (KMN m n k) :=
  ⟨zetaC (Nat.lcm m n), IntermediateField.subset_adjoin ℚ _ (by simp)⟩

/-- `4^{1/(2m)}` as an element of `K_{m,n}`. -/
noncomputable def alphaK (m n : ℕ) (k : ℤ) : (KMN m n k) :=
  ⟨alphaC m, IntermediateField.subset_adjoin ℚ _ (by simp)⟩

/-- `k^{1/(2n)}` as an element of `K_{m,n}`. -/
noncomputable def betaK (m n : ℕ) (k : ℤ) : (KMN m n k) :=
  ⟨betaC n k, IntermediateField.subset_adjoin ℚ _ (by simp)⟩

/-- The cyclotomic subfield `ℚ(ζ_{2l})` inside `K_{m,n}`. -/
noncomputable def Fcyc (m n : ℕ) (k : ℤ) : IntermediateField ℚ (KMN m n k) :=
  IntermediateField.adjoin ℚ {zetaK m n k}

theorem zetaK_prim {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (k : ℤ) :
    IsPrimitiveRoot (zetaK m n k) (2 * Nat.lcm m n) := by
  have hl : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hC := zetaC_prim hl
  refine ⟨?_, ?_⟩
  · apply Subtype.ext
    simp [zetaK, hC.pow_eq_one]
  · intro l hlpow
    apply hC.dvd_of_pow_eq_one
    have h := congrArg Subtype.val hlpow
    simpa [zetaK] using h

theorem isCyclotomicExtension_fcyc {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (k : ℤ) :
    IsCyclotomicExtension {2 * Nat.lcm m n} ℚ (Fcyc m n k) := by
  haveI : NeZero (2 * Nat.lcm m n) := by
    have h1 : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
    exact ⟨by omega⟩
  exact (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
    (2 * Nat.lcm m n) ℚ (KMN m n k) (Fcyc m n k) (zetaK_prim hm hn k)).mpr rfl

theorem finrank_fcyc {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (k : ℤ) :
    Module.finrank ℚ (Fcyc m n k) = (2 * Nat.lcm m n).totient := by
  haveI : IsCyclotomicExtension {2 * Nat.lcm m n} ℚ (Fcyc m n k) :=
    isCyclotomicExtension_fcyc hm hn k
  haveI : NeZero (2 * Nat.lcm m n) := by
    have h1 : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
    exact ⟨by omega⟩
  exact IsCyclotomicExtension.Rat.finrank (2 * Nat.lcm m n) (Fcyc m n k)

/-- Tower formula: `[K_{m,n} : ℚ] = φ(2l) · [K_{m,n} : ℚ(ζ_{2l})]`. -/
theorem finrank_KMN_eq {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (k : ℤ)
    [NumberField (KMN m n k)] :
    Module.finrank ℚ (KMN m n k) =
      (2 * Nat.lcm m n).totient * Module.finrank (Fcyc m n k) (KMN m n k) := by
  rw [← Module.finrank_mul_finrank ℚ (Fcyc m n k) (KMN m n k), finrank_fcyc hm hn k]

/-- (S1) The minimal polynomial of a radical generator splits over
any intermediate field containing the generator and a primitive
`N`-th root of unity. -/
theorem splits_minpoly_radical {E : IntermediateField ℚ ℂ} {r η : ℂ} {N : ℕ}
    (hN : N ≠ 0) (hη : IsPrimitiveRoot η N) (a : ℚ) (ha : a ≠ 0)
    (hrpow : r ^ N = algebraMap ℚ ℂ a) (hrE : r ∈ E) (hηE : η ∈ E) :
    ((minpoly ℚ r).map (algebraMap ℚ E)).Splits := by
  haveI : NeZero N := ⟨hN⟩
  have hr0 : r ≠ 0 := by
    intro hr
    have h1 : algebraMap ℚ ℂ a = 0 := by rw [← hrpow, hr, zero_pow hN]
    exact ha (FaithfulSMul.algebraMap_injective ℚ ℂ (by rw [h1, map_zero]))
  have hsplitC : ((Polynomial.X ^ N - Polynomial.C a).map (algebraMap ℚ ℂ)).Splits :=
    IsAlgClosed.splits _
  have hsplitE : ((Polynomial.X ^ N - Polynomial.C a).map (algebraMap ℚ E)).Splits := by
    refine IntermediateField.splits_of_splits hsplitC (fun x hx => ?_)
    have hxpow : x ^ N = algebraMap ℚ ℂ a := by
      have h0 := (Polynomial.mem_rootSet.mp hx).2
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h0
      exact sub_eq_zero.mp h0
    have h1 : (x / r) ^ N = 1 := by
      rw [div_pow, hxpow, hrpow,
        div_self ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ ℂ)).mpr ha)]
    obtain ⟨j, -, hj⟩ := hη.eq_pow_of_pow_eq_one h1
    have hxE : x = r * η ^ j := by
      rw [hj, mul_div_cancel₀ x hr0]
    rw [hxE]
    exact E.mul_mem hrE (E.pow_mem hηE j)
  have hdvd : (minpoly ℚ r) ∣ Polynomial.X ^ N - Polynomial.C a := by
    refine minpoly.dvd ℚ r ?_
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hrpow, sub_self]
  have hr_int : IsIntegral ℚ r :=
    ⟨Polynomial.X ^ N - Polynomial.C a,
      Polynomial.monic_X_pow_sub_C _ hN, by simp [hrpow]⟩
  refine Polynomial.Splits.of_dvd hsplitE ?_ ?_
  · exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℚ E)).mpr
      (Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hN) a)
  · exact (Polynomial.map_dvd_map (algebraMap ℚ E)
      (FaithfulSMul.algebraMap_injective ℚ E) (minpoly.monic hr_int)).mpr hdvd

/-- (S2) An intermediate field generated by integral elements whose
minimal polynomials split is Galois. -/
theorem isGalois_of_splits {E : IntermediateField ℚ ℂ} {S : Set ℂ}
    (hE : E = IntermediateField.adjoin ℚ S)
    (hS : ∀ x ∈ S, IsIntegral ℚ x ∧ ((minpoly ℚ x).map (algebraMap ℚ E)).Splits)
    [FiniteDimensional ℚ E] : IsGalois ℚ E := by
  rw [isGalois_iff]
  refine ⟨inferInstance, ?_⟩
  rw [normal_iff]
  intro x
  refine ⟨Algebra.IsIntegral.isIntegral x, ?_⟩
  rw [IntermediateField.minpoly_eq]
  have hxE : (x : ℂ) ∈ IntermediateField.adjoin ℚ S := by
    rw [← hE]
    exact x.2
  exact IntermediateField.splits_of_mem_adjoin (F := ℚ) (K := ℂ) (L := E) hS hxE

/-- `K_{m,n}` is Galois over `ℚ`. -/
theorem isGalois_KMN {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0)
    [NumberField (KMN m n k)] : IsGalois ℚ (KMN m n k) := by
  have hl0 : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hz_mem : zetaC (Nat.lcm m n) ∈ KMN m n k :=
    IntermediateField.subset_adjoin ℚ _ (by simp)
  have hα_mem : alphaC m ∈ KMN m n k :=
    IntermediateField.subset_adjoin ℚ _ (by simp)
  have hβ_mem : betaC n k ∈ KMN m n k :=
    IntermediateField.subset_adjoin ℚ _ (by simp)
  refine isGalois_of_splits rfl (fun x hx => ?_)
  simp only [KMN, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · refine ⟨isIntegral_zetaC hl0, splits_minpoly_radical (r := zetaC (Nat.lcm m n))
      (η := zetaC (Nat.lcm m n)) (N := 2 * Nat.lcm m n)
      (by omega) (zetaC_prim hl0) 1 one_ne_zero ?_
      (IntermediateField.subset_adjoin ℚ _ (by simp))
      (IntermediateField.subset_adjoin ℚ _ (by simp))⟩
    simp [(zetaC_prim hl0).pow_eq_one]
  · refine ⟨isIntegral_alphaC hm, splits_minpoly_radical (r := alphaC m)
      (η := (zetaC (Nat.lcm m n)) ^ (Nat.lcm m n / m)) (N := 2 * m)
      (by omega) ?_ 4 (by norm_num) ?_
      hα_mem
      ((KMN m n k).pow_mem hz_mem (Nat.lcm m n / m))⟩
    · exact (zetaC_prim hl0).pow (by omega) (by
        rw [show (Nat.lcm m n / m) * (2 * m) = (Nat.lcm m n / m) * m * 2 from by ring,
          Nat.div_mul_cancel (Nat.dvd_lcm_left m n)]; ring)
    · simp [alphaC_pow hm]
  · refine ⟨isIntegral_betaC hn hk, splits_minpoly_radical (r := betaC n k)
      (η := (zetaC (Nat.lcm m n)) ^ (Nat.lcm m n / n)) (N := 2 * n)
      (by omega) ?_ ((k : ℤ) : ℚ) (by exact_mod_cast hk) ?_
      hβ_mem
      ((KMN m n k).pow_mem hz_mem (Nat.lcm m n / n))⟩
    · exact (zetaC_prim hl0).pow (by omega) (by
        rw [show (Nat.lcm m n / n) * (2 * n) = (Nat.lcm m n / n) * n * 2 from by ring,
          Nat.div_mul_cancel (Nat.dvd_lcm_right m n)]; ring)
    · simp [betaC_pow hn hk]

end ProofGen.Erdos479
