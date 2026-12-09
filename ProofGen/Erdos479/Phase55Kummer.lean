module

public import ProofGen.Erdos479.Phase53LocalFactor

/-!
# Erdős Problem 479: Phase 55 — Conductor Lemma C1 and ℤ/p Power Criterion

Towards the relative Kummer–Dedekind splitting lemma for `K_{m,n}`
(Phase 46 audit §3.5–3.6, gaps G1–G3):
- the `ℤ/p` power criterion `(∃x, x^N = a) ↔ a^{(p-1)/N} = 1`
  (adapted from Mathlib's `FiniteField.unit_isSquare_iff`),
- existence of primitive `N`-th roots in `ℤ/p` when `N ∣ p-1`,
- residue-field glue: `𝓞F/𝔓 ≃+* ℤ/p` when `inertiaDeg = 1`,
- conductor denominator existence (Lemma C1): some nonzero
  `d ∈ 𝓞F` clears denominators of `𝓞E` into `𝓞F[x]`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open scoped NumberField Topology

variable (K : Type*) [Field K] [NumberField K]

/-- The `ℤ/p` power criterion: for prime `p`, `N ∣ p-1`, `N ≠ 0`,
and `a ≠ 0` in `ℤ/p`, an `N`-th root of `a` exists iff
`a^{(p-1)/N} = 1`. -/
theorem exists_pow_zmod_iff {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) (hdvd : N ∣ p - 1)
    {a : ZMod p} (ha : a ≠ 0) :
    (∃ x : ZMod p, x ^ N = a) ↔ a ^ ((p - 1) / N) = 1 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  set k := (p - 1) / N with hk
  have hkpos : 0 < k :=
    Nat.div_pos (Nat.le_of_dvd (by have h2p := hp.two_le; omega) hdvd) (Nat.pos_of_ne_zero hN)
  have hpk : N * k = p - 1 := by
    rw [hk, mul_comm]
    exact Nat.div_mul_cancel hdvd
  have hcard : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg]
    simp [Nat.card_units, Nat.totient_prime hp]
  constructor
  · rintro ⟨y, rfl⟩
    have hy : y ≠ 0 := fun hy0 => ha (by rw [hy0, zero_pow hN])
    rw [← pow_mul, hpk]
    simpa using FiniteField.pow_card_sub_one_eq_one y hy
  · intro h
    obtain ⟨n, hn⟩ : (Units.mk0 a ha) ∈ Submonoid.powers g := by
      rw [mem_powers_iff_mem_zpowers]
      exact hg _
    have h1 : (Units.mk0 a ha) ^ k = 1 := by
      apply Units.ext
      simp [h]
    have key : p - 1 ∣ n * k := by
      rw [← hn, ← pow_mul] at h1
      rw [← hcard]
      exact orderOf_dvd_iff_pow_eq_one.mpr h1
    have key2 : k * N ∣ k * n := by
      have h := key
      rw [← hpk] at h
      rwa [mul_comm k N, mul_comm k n]
    obtain ⟨mi, hmi⟩ := Nat.dvd_of_mul_dvd_mul_left hkpos key2
    refine ⟨((g ^ mi : (ZMod p)ˣ) : ZMod p), ?_⟩
    have hunit : ((g ^ mi) ^ N : (ZMod p)ˣ) = Units.mk0 a ha := by
      rw [← pow_mul, mul_comm mi N, ← hmi]
      exact hn
    have hval := congrArg Units.val hunit
    simpa [Units.val_pow_eq_pow_val] using hval

/-- A primitive `N`-th root of unity exists in `ℤ/p` when `N ∣ p-1`. -/
theorem exists_primitive_root_zmod {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0)
    (hdvd : N ∣ p - 1) :
    ∃ η : ZMod p, IsPrimitiveRoot η N := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  set k := (p - 1) / N with hk
  have hkpos : 0 < k :=
    Nat.div_pos (Nat.le_of_dvd (by have h2p := hp.two_le; omega) hdvd) (Nat.pos_of_ne_zero hN)
  have hcard : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg]
    simp [Nat.card_units, Nat.totient_prime hp]
  refine ⟨((g ^ k : (ZMod p)ˣ) : ZMod p), ⟨?_, ?_⟩⟩
  · rw [← Units.val_pow_eq_pow_val, hk, ← pow_mul, Nat.div_mul_cancel hdvd,
      ← hcard, pow_orderOf_eq_one, Units.val_one]
  · intro l hl
    have h1 : (g ^ k) ^ l = 1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      exact hl
    rw [← pow_mul] at h1
    have hdvd2 : p - 1 ∣ k * l := by
      rw [← hcard]
      exact orderOf_dvd_iff_pow_eq_one.mpr h1
    obtain ⟨c, hc⟩ := hdvd2
    have hpk : N * k = p - 1 := by
      rw [hk, mul_comm]
      exact Nat.div_mul_cancel hdvd
    have h2 : k * l = k * (N * c) := by
      rw [hc, ← hpk]
      ring
    exact ⟨c, Nat.mul_left_cancel hkpos h2⟩

/-- Residue-field glue: a prime of `𝓞F` over `p` with inertia
degree `1` has residue field `ℤ/p`. -/
theorem quotientEquivZModOfInertiaDegEqOne {F : Type*} [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 F)} [P.IsPrime]
    (hP : P.LiesOver (Ideal.span {(p : ℤ)})) (hf : P.inertiaDeg ℤ = 1) :
    Nonempty ((𝓞 F ⧸ P) ≃+* ZMod p) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI := hP
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hp.pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.pos.ne'])
  have hne : P ≠ ⊥ := by
    have hmem_p : ((p : ℕ) : 𝓞 F) ∈ P :=
      (mem_liesOver_span_iff F hp (inferInstance : P.IsPrime)).mp hP
    intro hbot
    rw [hbot] at hmem_p
    exact (Nat.cast_ne_zero.mpr hp.pos.ne') (Ideal.mem_bot.mp hmem_p)
  haveI : P.IsMaximal := (inferInstance : P.IsPrime).isMaximal hne
  have hmem_p : ((p : ℕ) : 𝓞 F) ∈ P :=
    (mem_liesOver_span_iff F hp (inferInstance : P.IsPrime)).mp hP
  haveI : CharP (𝓞 F ⧸ P) p := ⟨fun x => by
    constructor
    · intro hx
      have hxP : ((x : ℕ) : 𝓞 F) ∈ P :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by exact_mod_cast hx)
      have hxU : ((x : ℕ) : ℤ) ∈ P.under ℤ := by
        show algebraMap ℤ (𝓞 F) ((x : ℕ) : ℤ) ∈ P
        exact_mod_cast hxP
      rw [← hP.over] at hxU
      exact Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hxU)
    · intro hdvd
      obtain ⟨c, hc⟩ := hdvd
      have hxP : ((x : ℕ) : 𝓞 F) ∈ P := by
        rw [hc, Nat.cast_mul]
        exact P.mul_mem_right _ hmem_p
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hxP⟩
  haveI : Algebra (ZMod p) (𝓞 F ⧸ P) :=
    (ZMod.castHom (ringChar.eq (R := 𝓞 F ⧸ P) p ▸ dvd_rfl) (𝓞 F ⧸ P)).toAlgebra
  have hfr : Module.finrank (ZMod p) (𝓞 F ⧸ P) = 1 := by
    have h1 : P.inertiaDeg ℤ =
        Module.finrank (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 F ⧸ P) :=
      Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {(p : ℤ)}) P
    rw [← hf, h1]
    exact Algebra.finrank_eq_of_equiv_equiv (Int.quotientSpanNatEquivZMod p).symm
      (RingEquiv.refl _) (by
        ext x
        obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
        simp [Int.quotientSpanNatEquivZMod_comp_castRingHom])
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId (ZMod p) (𝓞 F ⧸ P))
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hfr)).toRingEquiv.symm⟩

/-- Denominators in a number field: every element is a quotient of
ring-of-integers elements. -/
theorem exists_denom_ringOfIntegers {F : Type*} [Field F] [NumberField F] (c : F) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ ∃ c' : 𝓞 F,
      algebraMap (𝓞 F) F c' = algebraMap (𝓞 F) F d * c := by
  obtain ⟨a, b, hb, hba⟩ := IsFractionRing.div_surjective (𝓞 F) c
  refine ⟨b, mem_nonZeroDivisors_iff_ne_zero.mp hb, a, ?_⟩
  have hne : algebraMap (𝓞 F) F b ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  rw [div_eq_iff hne] at hba
  rw [hba]
  ring

/-- **Lemma C1 (conductor denominators).** If `x ∈ 𝓞E` generates `E`
over `F`, some nonzero `d ∈ 𝓞F` clears denominators of all of `𝓞E`
into `𝓞F[x]`: Phase 46 audit §3.6. -/
theorem exists_conductor_denom {F E : Type*} [Field F] [Field E] [NumberField F]
    [NumberField E] [Algebra F E] (x : 𝓞 E)
    (hEgen : IntermediateField.adjoin F {x.1} = ⊤) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ ∀ y : 𝓞 E,
      algebraMap (𝓞 F) (𝓞 E) d * y ∈ Algebra.adjoin (𝓞 F) {x} := by
  classical
  haveI : Module.Finite (𝓞 F) (𝓞 E) := inferInstance
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := 𝓞 F) (M := 𝓞 E))
  have hx_int : IsIntegral F x.1 := x.2.tower_top
  have hrep : ∀ y ∈ s, ∃ p : F[X], Polynomial.aeval x.1 p = y.1 := by
    intro y hy
    have hyE : y.1 ∈ IntermediateField.adjoin F {x.1} := by
      rw [hEgen]
      exact IntermediateField.mem_top
    have hyE' : y.1 ∈ (Polynomial.aeval (R := F) x.1).range := by
      have h : y.1 ∈ Algebra.adjoin F {x.1} := by
        rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
          (fun z hz => by
            rw [Set.mem_singleton_iff] at hz
            rw [hz]
            exact hx_int.isAlgebraic)]
        exact hyE
      rwa [Algebra.adjoin_singleton_eq_range_aeval] at h
    obtain ⟨p, hp⟩ := hyE'
    exact ⟨p, hp⟩
  have hrep' : ∀ y : 𝓞 E, ∃ p : F[X], y ∈ s → Polynomial.aeval x.1 p = y.1 := by
    intro y
    by_cases hy : y ∈ s
    · obtain ⟨p, hp⟩ := hrep y hy
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose p hp using hrep'
  set C : Finset F := s.biUnion (fun y => (p y).coeffs) with hCdef
  choose dn hdn using fun c : F => exists_denom_ringOfIntegers (F := F) c
  choose cf hcf using fun c => (hdn c).2
  have hd0 : (∏ c ∈ C, dn c) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun c _ => (hdn c).1)
  have hcf' : ∀ y ∈ s, ∀ j : ℕ, ∃ c' : 𝓞 F,
      (p y).coeff j ∈ C →
        algebraMap (𝓞 F) F c' =
          algebraMap (𝓞 F) F (∏ c ∈ C, dn c) * (p y).coeff j := by
    intro y hy j
    by_cases hj : (p y).coeff j ∈ C
    · refine ⟨(∏ c ∈ C.erase ((p y).coeff j), dn c) * cf ((p y).coeff j), fun _ => ?_⟩
      have hdc : algebraMap (𝓞 F) F (∏ c ∈ C, dn c) =
          algebraMap (𝓞 F) F (dn ((p y).coeff j)) *
            algebraMap (𝓞 F) F (∏ c ∈ C.erase ((p y).coeff j), dn c) := by
        rw [← map_mul]
        congr 1
        exact (Finset.mul_prod_erase C dn hj).symm
      rw [map_mul, hcf ((p y).coeff j), hdc]
      ring
    · have hcoeff0 : (p y).coeff j = 0 := by
        by_contra hc0
        exact hj (hCdef ▸ Finset.mem_biUnion.mpr ⟨y, hy,
          Finset.mem_image.mpr ⟨j, Polynomial.mem_support_iff.mpr hc0, rfl⟩⟩)
      exact ⟨0, fun _ => by rw [hcoeff0]; simp⟩
  choose cf' hcf' using hcf'
  have hkey : ∀ y ∈ s, algebraMap (𝓞 F) (𝓞 E) (∏ c ∈ C, dn c) * y ∈
      Algebra.adjoin (𝓞 F) {x} := by
    intro y hy
    set qy : (𝓞 F)[X] :=
      ∑ j ∈ (p y).support, Polynomial.monomial j (cf' y hy j) with hqydef
    have hcoeffC : ∀ j ∈ (p y).support, (p y).coeff j ∈ C :=
      fun j hj => hCdef ▸ Finset.mem_biUnion.mpr ⟨y, hy,
        Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
    have hmapq : qy.map (algebraMap (𝓞 F) F) =
        (algebraMap (𝓞 F) F (∏ c ∈ C, dn c)) • (p y) := by
      ext j
      by_cases hj : j ∈ (p y).support
      · have hc := hcf' y hy j (hcoeffC j hj)
        have hcoeff : (qy.map (algebraMap (𝓞 F) F)).coeff j =
            algebraMap (𝓞 F) F (cf' y hy j) := by
          rw [hqydef, Polynomial.coeff_map, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single j]
          · simp [Polynomial.coeff_monomial]
          · intro b _ hb
            simp [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hb)]
          · intro hcon
            exact absurd hj hcon
        rw [hcoeff, hc]
        simp [Polynomial.coeff_smul]
      · have hcoeff0 : (p y).coeff j = 0 := Polynomial.notMem_support_iff.mp hj
        have hcoeff : (qy.map (algebraMap (𝓞 F) F)).coeff j = 0 := by
          rw [hqydef, Polynomial.coeff_map, Polynomial.finsetSum_coeff, map_sum]
          apply Finset.sum_eq_zero
          intro b hb
          have hbne : b ≠ j := by
            rintro rfl
            exact hj hb
          simp [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hbne)]
        rw [hcoeff]
        simp [Polynomial.coeff_smul, hcoeff0]
    have htw : algebraMap (𝓞 F) E (∏ c ∈ C, dn c) =
        algebraMap F E (algebraMap (𝓞 F) F (∏ c ∈ C, dn c)) :=
      IsScalarTower.algebraMap_apply (𝓞 F) F E (∏ c ∈ C, dn c)
    have heqE : algebraMap (𝓞 F) E (∏ c ∈ C, dn c) * y.1 =
        Polynomial.aeval x.1 (qy.map (algebraMap (𝓞 F) F)) := by
      rw [hmapq, map_smul, hp y hy, Algebra.smul_def, ← htw]
    have heq𝓞 : algebraMap (𝓞 F) (𝓞 E) (∏ c ∈ C, dn c) * y =
        Polynomial.aeval x qy := by
      apply Subtype.ext
      calc ((algebraMap (𝓞 F) (𝓞 E) (∏ c ∈ C, dn c) * y : 𝓞 E) : E)
          = algebraMap (𝓞 F) E (∏ c ∈ C, dn c) * y.1 := by
            show algebraMap (𝓞 E) E
                (algebraMap (𝓞 F) (𝓞 E) (∏ c ∈ C, dn c) * y) =
              algebraMap (𝓞 F) E (∏ c ∈ C, dn c) * algebraMap (𝓞 E) E y
            rw [map_mul, IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E]
        _ = Polynomial.aeval x.1 (qy.map (algebraMap (𝓞 F) F)) := heqE
        _ = ((Polynomial.aeval x qy : 𝓞 E) : E) := by
            rw [Polynomial.aeval_map_algebraMap,
              NumberField.RingOfIntegers.coe_eq_algebraMap,
              ← Polynomial.aeval_algebraMap_apply]
            rfl
    rw [heq𝓞, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨qy, rfl⟩
  refine ⟨∏ c ∈ C, dn c, hd0, fun y => ?_⟩
  have hy : y ∈ Submodule.span (𝓞 F) (↑s) := by
    rw [hs]
    exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy => exact hkey y hy
  | zero => simp
  | add y₁ y₂ _ _ ih1 ih2 =>
    rw [mul_add]
    exact Subalgebra.add_mem _ ih1 ih2
  | smul a y _ ih =>
    rw [Algebra.smul_def, ← mul_assoc,
      mul_comm (algebraMap (𝓞 F) (𝓞 E) (∏ c ∈ C, dn c)) (algebraMap (𝓞 F) (𝓞 E) a),
      mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) ih

end ProofGen.Erdos479
