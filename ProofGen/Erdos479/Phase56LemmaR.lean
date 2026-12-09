module

public import ProofGen.Erdos479.Phase55Kummer
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.FieldTheory.KummerExtension

/-!
# Erdős Problem 479: Phase 56 — Relative Kummer–Dedekind Lemma R

Relativization over `R = 𝓞F`, `S = 𝓞E` of Mathlib's ℤ-templates
(`NumberField/Ideal/KummerDedekind.lean`), toward the splitting
characterization for `K_{m,n}` (Phase 46 audit §3.5, gap G1):
- double-quotient equiv for a factor of `minpoly` mod `𝔓`,
- relativized `f`/`e` formulas,
- Lemma R: `(∀ 𝔭 ∣ 𝔓, e = f = 1) ↔` root of `X^N - ā` in `𝓞F/𝔓`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

attribute [local instance] Ideal.Quotient.field

section RelativeKD

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [IsDomain R] [IsIntegrallyClosed R] [IsDedekindDomain S]
  [Module.IsTorsionFree R S] {x : S} {I : Ideal R}

/-- Relativized double-quotient equiv: for a lift `Q` of a normalized
factor of `minpoly R x` mod `I`,
`(R/I)[X]/(Q mod I) ≃+* S/(I·S, Q(x))`. -/
noncomputable def quotSpanFactorEquiv (hI : I.IsMaximal) (hI' : I ≠ ⊥)
    (hx : (conductor R x).comap (algebraMap R S) ⊔ I = ⊤) (hx' : IsIntegral R x)
    {Q : R[X]} (hQ : Q.map (Ideal.Quotient.mk I) ∈
      normalizedFactors ((minpoly R x).map (Ideal.Quotient.mk I))) :
    (R ⧸ I)[X] ⧸ span {Q.map (Ideal.Quotient.mk I)} ≃+*
      S ⧸ span (I.map (algebraMap R S) ∪ {Polynomial.aeval x Q}) := by
  classical
  have hPne : (minpoly R x).map (Ideal.Quotient.mk I) ≠ 0 :=
    Polynomial.map_monic_ne_zero (minpoly.monic hx')
  have hdvd : Q.map (Ideal.Quotient.mk I) ∣ (minpoly R x).map (Ideal.Quotient.mk I) :=
    ((Polynomial.mem_normalizedFactors_iff hPne).mp hQ).2.2
  have h_eq₁ : span {Q.map (Ideal.Quotient.mk I)} =
      span {(minpoly R x).map (Ideal.Quotient.mk I)} ⊔
        span {Q.map (Ideal.Quotient.mk I)} := by
    rw [← span_insert, span_pair_comm, span_pair_eq_span_left_iff_dvd.mpr hdvd]
  have h_eq₂ : I.map (algebraMap R S) ⊔ span {Polynomial.aeval x Q} =
      span (I.map (algebraMap R S) ∪ {Polynomial.aeval x Q}) := by
    rw [Ideal.span_union, Ideal.span_eq]
  refine (((Ideal.quotEquivOfEq h_eq₁).trans
      (DoubleQuot.quotQuotEquivQuotSup _ _).symm).trans <|
    (Ideal.quotientEquiv
      (Ideal.map (Ideal.Quotient.mk _) (span {Q.map (Ideal.Quotient.mk I)}))
      (Ideal.map (Ideal.Quotient.mk _) (span {Polynomial.aeval x Q}))
      (KummerDedekind.quotMapEquivQuotQuotMap hx hx').symm (by
        simp [Ideal.map_span,
          KummerDedekind.quotMapEquivQuotQuotMap_symm_apply hx hx'])).trans <|
    (DoubleQuot.quotQuotEquivQuotSup _ _).trans (Ideal.quotEquivOfEq h_eq₂))

/-- The prime `𝔭 = span (I.map ∪ {Q(x)})` is maximal and lies over `I`
when `Q mod I` is a normalized factor of `minpoly R x`. -/
theorem span_map_aeval_isMaximal_liesOver (hI : I.IsMaximal) (hI' : I ≠ ⊥)
    (hx : (conductor R x).comap (algebraMap R S) ⊔ I = ⊤) (hx' : IsIntegral R x)
    {Q : R[X]} (hQ : Q.map (Ideal.Quotient.mk I) ∈
      normalizedFactors ((minpoly R x).map (Ideal.Quotient.mk I))) :
    (span (I.map (algebraMap R S) ∪ {Polynomial.aeval x Q})).IsMaximal ∧
      (span (I.map (algebraMap R S) ∪ {Polynomial.aeval x Q})).LiesOver I := by
  classical
  haveI := hI
  have h𝔭eq := KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk_symm_apply_eq_span
    hI hQ hI' hx hx'
  have h𝔭mem : span (I.map (algebraMap R S) ∪ {Polynomial.aeval x Q}) ∈
      normalizedFactors (I.map (algebraMap R S)) := by
    rw [← h𝔭eq]
    exact ((KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk
      hI hI' hx hx').symm ⟨Q.map (Ideal.Quotient.mk I), hQ⟩).2
  have hImap : I.map (algebraMap R S) ≠ ⊥ := map_ne_bot_of_ne_bot hI'
  have hle : I ≤ (span (I.map (algebraMap R S) ∪ {Polynomial.aeval x Q})).comap
      (algebraMap R S) := by
    intro y hy
    rw [Ideal.mem_comap]
    exact Ideal.subset_span (Set.mem_union_left _
      (Ideal.mem_map_of_mem (algebraMap R S) hy))
  have hne : span (I.map (algebraMap R S) ∪ {Polynomial.aeval x Q}) ≠ ⊥ :=
    ne_bot_of_le_ne_bot hImap (Ideal.map_le_iff_le_comap.mpr hle)
  have hprime : (span (I.map (algebraMap R S) ∪ {Polynomial.aeval x Q})).IsPrime :=
    ((Ideal.mem_normalizedFactors_iff hImap).mp h𝔭mem).1
  refine ⟨hprime.isMaximal hne, ?_⟩
  have hmem : span (I.map (algebraMap R S) ∪ {Polynomial.aeval x Q}) ∈ I.primesOver S :=
    (mem_primesOver_iff_mem_normalizedFactors S hI').mpr h𝔭mem
  exact hmem.2

/-- **Relativized `f` formula:** the inertia degree over `R` of the
prime corresponding to a factor `Q mod I` is `natDegree (Q mod I)`. -/
theorem inertiaDeg_span_aeval_eq_natDegree (hI : I.IsMaximal) (hI' : I ≠ ⊥)
    (hx : (conductor R x).comap (algebraMap R S) ⊔ I = ⊤) (hx' : IsIntegral R x)
    {Q : R[X]} (hQ : Q.map (Ideal.Quotient.mk I) ∈
      normalizedFactors ((minpoly R x).map (Ideal.Quotient.mk I))) :
    (span (I.map (algebraMap R S) ∪ {Polynomial.aeval x Q})).inertiaDeg R =
      (Q.map (Ideal.Quotient.mk I)).natDegree := by
  classical
  obtain ⟨hmax, hlie⟩ := span_map_aeval_isMaximal_liesOver hI hI' hx hx' hQ
  haveI := hI
  haveI := hmax
  haveI := hlie
  rw [inertiaDeg_eq_of_isMaximal I, ← finrank_quotient_span_eq_natDegree]
  refine Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl _)
    (quotSpanFactorEquiv hI hI' hx hx' hQ).symm ?_
  apply RingHom.ext
  intro a
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hC : KummerDedekind.quotMapEquivQuotQuotMap hx hx'
        (Ideal.Quotient.mk _ (algebraMap R S r)) =
      Ideal.Quotient.mk _ (C (Ideal.Quotient.mk I r)) := by
    apply (KummerDedekind.quotMapEquivQuotQuotMap hx hx').symm.injective
    simp [KummerDedekind.quotMapEquivQuotQuotMap_symm_apply hx hx' (C r),
      ← Polynomial.map_C]
  simp [quotSpanFactorEquiv, hC, Ideal.quotientMap_mk, DoubleQuot.quotQuotMk,
    DoubleQuot.quotQuotEquivQuotSup_quotQuotMk,
    DoubleQuot.quotQuotEquivQuotSup_symm_quotQuotMk,
    ← Ideal.Quotient.mk_algebraMap]
  rfl

/-- **Relativized `e` formula:** the ramification index over `R` of the
prime corresponding to a factor `Q mod I` is the multiplicity of
`Q mod I` in `minpoly R x mod I`. -/
theorem ramificationIdx_span_aeval_eq_multiplicity (hI : I.IsMaximal) (hI' : I ≠ ⊥)
    (hx : (conductor R x).comap (algebraMap R S) ⊔ I = ⊤) (hx' : IsIntegral R x)
    {Q : R[X]} (hQ : Q.map (Ideal.Quotient.mk I) ∈
      normalizedFactors ((minpoly R x).map (Ideal.Quotient.mk I))) :
    (span (I.map (algebraMap R S) ∪ {Polynomial.aeval x Q})).ramificationIdx R =
      multiplicity (Q.map (Ideal.Quotient.mk I))
        ((minpoly R x).map (Ideal.Quotient.mk I)) := by
  classical
  obtain ⟨hmax, hlie⟩ := span_map_aeval_isMaximal_liesOver hI hI' hx hx' hQ
  haveI := hI
  haveI := hmax
  haveI := hlie
  have h𝔭eq := KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk_symm_apply_eq_span
    hI hQ hI' hx hx'
  have h𝔭mem : span (I.map (algebraMap R S) ∪ {Polynomial.aeval x Q}) ∈
      normalizedFactors (I.map (algebraMap R S)) := by
    rw [← h𝔭eq]
    exact ((KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk
      hI hI' hx hx').symm ⟨Q.map (Ideal.Quotient.mk I), hQ⟩).2
  have hsub : (KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk
        hI hI' hx hx').symm ⟨Q.map (Ideal.Quotient.mk I), hQ⟩ =
      ⟨span (I.map (algebraMap R S) ∪ {Polynomial.aeval x Q}), h𝔭mem⟩ :=
    Subtype.ext h𝔭eq
  have happ : KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk
        hI hI' hx hx' ⟨span (I.map (algebraMap R S) ∪ {Polynomial.aeval x Q}), h𝔭mem⟩ =
      ⟨Q.map (Ideal.Quotient.mk I), hQ⟩ := by
    rw [← hsub]
    exact Equiv.apply_symm_apply _ _
  rw [IsDedekindDomain.ramificationIdx_eq_multiplicity I _ (map_ne_bot_of_ne_bot hI')]
  apply multiplicity_eq_of_emultiplicity_eq
  rw [KummerDedekind.emultiplicity_factors_map_eq_emultiplicity hI hI' hx hx' h𝔭mem]
  simp only [happ]

/-- Key conversion: for a prime `𝔭` over `I` corresponding to a
polynomial lift `Q` of a normalized factor, `e`/`f` are read off by
the relativized formulas. -/
theorem forall_eq_one_iff_forall_factors (hI : I.IsMaximal) (hI' : I ≠ ⊥)
    (hx : (conductor R x).comap (algebraMap R S) ⊔ I = ⊤) (hx' : IsIntegral R x) :
    (∀ 𝔭 : Ideal S, 𝔭.IsPrime → 𝔭.LiesOver I →
        𝔭.ramificationIdx R = 1 ∧ 𝔭.inertiaDeg R = 1) ↔
      ∀ d ∈ normalizedFactors ((minpoly R x).map (Ideal.Quotient.mk I)),
        d.natDegree = 1 ∧
          multiplicity d ((minpoly R x).map (Ideal.Quotient.mk I)) = 1 := by
  classical
  haveI := hI
  set E := KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk
    hI hI' hx hx' with hEdef
  -- For a prime over `I`, produce a lift `Q` with `𝔭 = span (I.map ∪ {Q(x)})`.
  have key : ∀ 𝔭 : Ideal S, 𝔭.IsPrime → 𝔭.LiesOver I →
      ∃ Q : R[X], Q.map (Ideal.Quotient.mk I) ∈
          normalizedFactors ((minpoly R x).map (Ideal.Quotient.mk I)) ∧
        𝔭 = span (I.map (algebraMap R S) ∪ {Polynomial.aeval x Q}) := by
    intro 𝔭 hprime hlie
    have h𝔭mem : 𝔭 ∈ normalizedFactors (I.map (algebraMap R S)) :=
      (mem_primesOver_iff_mem_normalizedFactors S hI').mp ⟨hprime, hlie⟩
    obtain ⟨Q, hQmap⟩ := Polynomial.map_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective (E ⟨𝔭, h𝔭mem⟩ : (R ⧸ I)[X])
    have hQ : Q.map (Ideal.Quotient.mk I) ∈
        normalizedFactors ((minpoly R x).map (Ideal.Quotient.mk I)) := by
      rw [hQmap]
      exact (E ⟨𝔭, h𝔭mem⟩).2
    have hspan := KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk_symm_apply_eq_span
      hI hQ hI' hx hx'
    refine ⟨Q, hQ, ?_⟩
    have hsub : E.symm ⟨Q.map (Ideal.Quotient.mk I), hQ⟩ = ⟨𝔭, h𝔭mem⟩ := by
      apply (Equiv.symm_apply_eq E).mpr
      apply Subtype.ext
      exact hQmap
    rw [← hspan, hsub]
  constructor
  · intro hall d hd
    obtain ⟨Q, rfl⟩ := Polynomial.map_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective d
    have hQ : Q.map (Ideal.Quotient.mk I) ∈
        normalizedFactors ((minpoly R x).map (Ideal.Quotient.mk I)) := hd
    obtain ⟨hmax, hlie⟩ := span_map_aeval_isMaximal_liesOver hI hI' hx hx' hQ
    have h𝔭 := hall _ hmax.isPrime hlie
    rw [inertiaDeg_span_aeval_eq_natDegree hI hI' hx hx' hQ,
      ramificationIdx_span_aeval_eq_multiplicity hI hI' hx hx' hQ] at h𝔭
    exact ⟨h𝔭.2, h𝔭.1⟩
  · intro hall 𝔭 hprime hlie
    obtain ⟨Q, hQ, h𝔭eq⟩ := key 𝔭 hprime hlie
    obtain ⟨hdeg, hmult⟩ := hall _ hQ
    rw [h𝔭eq,
      ramificationIdx_span_aeval_eq_multiplicity hI hI' hx hx' hQ,
      inertiaDeg_span_aeval_eq_natDegree hI hI' hx hx' hQ]
    exact ⟨hmult, hdeg⟩

/-- **Root step:** under separability of `X^N - ā` and existence of a
primitive `N`-th root in `R/I`, all normalized factors of
`minpoly R x mod I` have degree and multiplicity `1` iff `ā` is an
`N`-th power in `R/I`. -/
theorem forall_factors_eq_one_iff_exists_root (hI : I.IsMaximal)
    (hx' : IsIntegral R x) {N : ℕ} {a : R} (hαN : x ^ N = algebraMap R S a)
    (hN : 0 < N)
    (hζ : ∃ ζ : R ⧸ I, IsPrimitiveRoot ζ N)
    (hsep : ((X ^ N - C (Ideal.Quotient.mk I a)) : (R ⧸ I)[X]).Separable) :
    (∀ d ∈ normalizedFactors ((minpoly R x).map (Ideal.Quotient.mk I)),
        d.natDegree = 1 ∧
          multiplicity d ((minpoly R x).map (Ideal.Quotient.mk I)) = 1) ↔
      ∃ r : R ⧸ I, r ^ N = Ideal.Quotient.mk I a := by
  classical
  haveI := hI
  have hPne : (minpoly R x).map (Ideal.Quotient.mk I) ≠ 0 :=
    Polynomial.map_monic_ne_zero (minpoly.monic hx')
  have hdvd₀ : minpoly R x ∣ X ^ N - C a :=
    minpoly.isIntegrallyClosed_dvd hx' (by
      simp only [map_sub, Polynomial.aeval_X_pow, aeval_C, hαN, sub_self])
  have hdvdP : (minpoly R x).map (Ideal.Quotient.mk I) ∣
      X ^ N - C (Ideal.Quotient.mk I a) := by
    have h : (minpoly R x).map (Ideal.Quotient.mk I) ∣
        (X ^ N - C a).map (Ideal.Quotient.mk I) := by
      obtain ⟨g, hg⟩ := hdvd₀
      exact ⟨g.map (Ideal.Quotient.mk I), by rw [hg, Polynomial.map_mul]⟩
    simpa [Polynomial.map_sub, Polynomial.map_pow] using h
  constructor
  · intro hall
    have hdegP : 0 < ((minpoly R x).map (Ideal.Quotient.mk I)).natDegree := by
      rw [(minpoly.monic hx').natDegree_map]
      exact minpoly.natDegree_pos hx'
    have hunit : ¬ IsUnit ((minpoly R x).map (Ideal.Quotient.mk I)) := by
      intro hu
      rw [Polynomial.isUnit_iff] at hu
      obtain ⟨r, -, hr⟩ := hu
      rw [← hr] at hdegP
      simp at hdegP
    obtain ⟨d, hd⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors hPne hunit
    have hdfac := (Polynomial.mem_normalizedFactors_iff hPne).mp hd
    obtain ⟨hdeg1, -⟩ := hall d hd
    refine ⟨-d.coeff 0, ?_⟩
    have hdroot : (d).IsRoot (-d.coeff 0) := by
      rw [hdfac.2.1.eq_X_add_C hdeg1]
      simp
    have hdvd : d ∣ X ^ N - C (Ideal.Quotient.mk I a) := dvd_trans hdfac.2.2 hdvdP
    obtain ⟨g, hg⟩ := hdvd
    have hdroot' : (d).eval (-d.coeff 0) = 0 := hdroot
    have hev : (X ^ N - C (Ideal.Quotient.mk I a) : (R ⧸ I)[X]).eval (-d.coeff 0) = 0 := by
      rw [hg]
      simp [hdroot']
    simp only [eval_sub, eval_pow, eval_X, eval_C] at hev
    exact sub_eq_zero.mp hev
  · rintro ⟨r, hrroot⟩ d hd
    obtain ⟨ζ, hζ⟩ := hζ
    have hdfac := (Polynomial.mem_normalizedFactors_iff hPne).mp hd
    have hdvd : d ∣ X ^ N - C (Ideal.Quotient.mk I a) := dvd_trans hdfac.2.2 hdvdP
    have hprod : (X ^ N - C (Ideal.Quotient.mk I a) : (R ⧸ I)[X]) =
        ∏ i ∈ Finset.range N, (X - C (ζ ^ i * r)) :=
      X_pow_sub_C_eq_prod hζ hN hrroot
    have hprime : Prime d :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hdfac.1
    obtain ⟨i, -, hdvdlin⟩ := hprime.exists_mem_finset_dvd (hprod ▸ hdvd)
    have hdeg1 : d.natDegree = 1 := by
      have hle : d.natDegree ≤ (X - C (ζ ^ i * r) : (R ⧸ I)[X]).natDegree :=
        natDegree_le_of_dvd hdvdlin (X_sub_C_ne_zero _)
      have hpos : 0 < d.natDegree := hdfac.1.natDegree_pos
      rw [natDegree_X_sub_C] at hle
      omega
    refine ⟨hdeg1, ?_⟩
    have hPsep : ((minpoly R x).map (Ideal.Quotient.mk I)).Separable :=
      Polynomial.Separable.of_dvd hsep hdvdP
    rw [multiplicity_eq_of_emultiplicity_eq_some]
    apply le_antisymm
    · exact Polynomial.emultiplicity_le_one_of_separable hdfac.1.not_isUnit hPsep
    · rw [UniqueFactorizationMonoid.le_emultiplicity_iff_replicate_le_normalizedFactors
        hdfac.1 hPne]
      simp [UniqueFactorizationMonoid.normalize_normalized_factor d hd, hd]

/-- **Lemma R (generic form).** For `α^N = a` with `a ∉ I`, conductor
coprime to `I`, separable `X^N - ā`, and a primitive `N`-th root in
`R/I`: every prime over `I` has `e = f = 1` iff `ā` is an `N`-th
power in `R/I`. -/
theorem lemmaR_generic (hI : I.IsMaximal) (hI' : I ≠ ⊥)
    (hx : (conductor R x).comap (algebraMap R S) ⊔ I = ⊤) (hx' : IsIntegral R x)
    {N : ℕ} {a : R} (hαN : x ^ N = algebraMap R S a) (hN : 0 < N)
    (hζ : ∃ ζ : R ⧸ I, IsPrimitiveRoot ζ N)
    (hsep : ((X ^ N - C (Ideal.Quotient.mk I a)) : (R ⧸ I)[X]).Separable) :
    (∀ 𝔭 : Ideal S, 𝔭.IsPrime → 𝔭.LiesOver I →
        𝔭.ramificationIdx R = 1 ∧ 𝔭.inertiaDeg R = 1) ↔
      ∃ r : R ⧸ I, r ^ N = Ideal.Quotient.mk I a :=
  (forall_eq_one_iff_forall_factors hI hI' hx hx').trans
    (forall_factors_eq_one_iff_exists_root hI hx' hαN hN hζ hsep)

end RelativeKD

/-- **Lemma R for `K_{m,n}` steps (number-field form).** Let
`α ∈ 𝓞E` with `α^N = a ∈ 𝓞F`, `𝔓` over `p` with inertia degree `1`,
`p ∤ N`, `N ∣ p - 1`, conductor coprime to `𝔓`, and `a ∉ 𝔓`. Then
every prime of `𝓞E` over `𝔓` has `e = f = 1` over `𝓞F` iff `ā` is
an `N`-th power in `𝓞F/𝔓`. -/
theorem lemmaR {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] {α : 𝓞 E} {a : 𝓞 F} {N p : ℕ} (hp : p.Prime)
    (hαN : α ^ N = algebraMap (𝓞 F) (𝓞 E) a)
    (hN : 0 < N) (hpN : ¬ p ∣ N) (hdvd : N ∣ p - 1)
    {P : Ideal (𝓞 F)} [P.IsPrime] (hP : P.LiesOver (Ideal.span {(p : ℤ)}))
    (hfP : P.inertiaDeg ℤ = 1)
    (hcond : (conductor (𝓞 F) α).comap (algebraMap (𝓞 F) (𝓞 E)) ⊔ P = ⊤)
    (haP : a ∉ P) :
    (∀ 𝔭 : Ideal (𝓞 E), 𝔭.IsPrime → 𝔭.LiesOver P →
        𝔭.ramificationIdx (𝓞 F) = 1 ∧ 𝔭.inertiaDeg (𝓞 F) = 1) ↔
      ∃ r : 𝓞 F ⧸ P, r ^ N = Ideal.Quotient.mk P a := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI := hP
  have hmem_p : ((p : ℕ) : 𝓞 F) ∈ P :=
    (mem_liesOver_span_iff F hp (inferInstance : P.IsPrime)).mp hP
  have hPne : P ≠ ⊥ := by
    intro hbot
    rw [hbot] at hmem_p
    exact (Nat.cast_ne_zero.mpr hp.pos.ne') (Ideal.mem_bot.mp hmem_p)
  haveI hPmax : P.IsMaximal := (inferInstance : P.IsPrime).isMaximal hPne
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hp.pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.pos.ne'])
  obtain ⟨e⟩ := quotientEquivZModOfInertiaDegEqOne hp hP hfP
  obtain ⟨ζ₀, hζ₀⟩ := exists_primitive_root_zmod hp hN.ne' hdvd
  have hζ : ∃ ζ : 𝓞 F ⧸ P, IsPrimitiveRoot ζ N :=
    ⟨e.symm ζ₀, hζ₀.map_of_injective e.symm.injective⟩
  have hNcast : (N : 𝓞 F ⧸ P) ≠ 0 := by
    intro h0
    have h0' : (N : ZMod p) = 0 := by
      have h := congrArg e h0
      simpa using h
    exact hpN ((ZMod.natCast_eq_zero_iff N p).mp h0')
  have ha0 : Ideal.Quotient.mk P a ≠ 0 :=
    fun h => haP (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hsep : ((X ^ N - C (Ideal.Quotient.mk P a)) : (𝓞 F ⧸ P)[X]).Separable :=
    Polynomial.separable_X_pow_sub_C _ hNcast ha0
  have hαZ : IsIntegral ℤ α := by
    obtain ⟨p, hpmonic, hp⟩ := α.2
    refine ⟨p, hpmonic, ?_⟩
    apply Subtype.ext
    change algebraMap (𝓞 E) E (Polynomial.aeval α p) =
      algebraMap (𝓞 E) E (0 : 𝓞 E)
    simp only [← Polynomial.aeval_algebraMap_apply,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap, map_zero]
    exact hp
  have hαint : IsIntegral (𝓞 F) α := hαZ.tower_top
  exact lemmaR_generic hPmax hPne hcond hαint hαN hN hζ hsep

end ProofGen.Erdos479
