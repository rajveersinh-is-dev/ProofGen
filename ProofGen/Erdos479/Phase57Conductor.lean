module

public import ProofGen.Erdos479.Phase56LemmaR

/-!
# Erdős Problem 479: Phase 57 — Conductor Bound (Gap G2 Bridge)

Bridges Lemma C1 (Phase 55) to Lemma R's conductor hypothesis
(Phase 56), per Phase 46 audit §3.6: there is a single nonzero
`d ∈ 𝓞F` such that for every prime `𝔓` over `p` with
`p ∤ |Norm_{F/ℚ}(d)|`, the conductor of a primitive generator is
coprime to `𝔓`. The exceptional primes then divide the fixed
nonzero integer `Norm(d)` — a finite, explicitly bounded set.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-- From Lemma C1: some nonzero `d ∈ 𝓞F` lies in the comap of the
conductor of a primitive generator `x`. -/
theorem exists_mem_comap_conductor {F E : Type*} [Field F] [Field E]
    [NumberField F] [NumberField E] [Algebra F E] {x : 𝓞 E}
    (hEgen : IntermediateField.adjoin F {x.1} = ⊤) :
    ∃ d : 𝓞 F, d ≠ 0 ∧
      d ∈ (conductor (𝓞 F) x).comap (algebraMap (𝓞 F) (𝓞 E)) := by
  obtain ⟨d, hd0, hd⟩ := exists_conductor_denom x hEgen
  refine ⟨d, hd0, ?_⟩
  rw [Ideal.mem_comap, mem_conductor_iff]
  exact hd

/-- If `d` lies in the conductor comap and `d ∉ 𝔓` for a maximal
`𝔓`, the conductor is coprime to `𝔓`. -/
theorem conductor_sup_eq_top_of_mem_not_mem {F E : Type*} [Field F] [Field E]
    [NumberField F] [NumberField E] [Algebra F E] {x : 𝓞 E} {d : 𝓞 F}
    (hd : d ∈ (conductor (𝓞 F) x).comap (algebraMap (𝓞 F) (𝓞 E)))
    {P : Ideal (𝓞 F)} [P.IsMaximal] (hdP : d ∉ P) :
    (conductor (𝓞 F) x).comap (algebraMap (𝓞 F) (𝓞 E)) ⊔ P = ⊤ := by
  have hspan : Ideal.span {d} ≤
      (conductor (𝓞 F) x).comap (algebraMap (𝓞 F) (𝓞 E)) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hd)
  have hsup : Ideal.span {d} ⊔ P = ⊤ := by
    have hcod : Codisjoint P (Ideal.span {d}) :=
      (IsCoatom.not_le_iff_codisjoint
        (isMaximal_def.mp (inferInstance : P.IsMaximal))).mp (by
        rw [Ideal.span_singleton_le_iff_mem]
        exact hdP)
    rw [sup_comm]
    exact codisjoint_iff.mp hcod
  exact eq_top_iff.mpr (hsup.ge.trans (sup_le_sup hspan le_rfl))

/-- If `d ∈ 𝔓` for `𝔓` over `p`, then `p` divides `|Norm(d)|`. -/
theorem dvd_norm_natAbs_of_mem_liesOver {F : Type*} [Field F] [NumberField F]
    {d : 𝓞 F} {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 F)} [P.IsPrime]
    (hP : P.LiesOver (Ideal.span {(p : ℤ)})) (hd : d ∈ P) :
    p ∣ (Algebra.norm ℤ d).natAbs := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI := hP
  have hnorm := Ideal.absNorm_dvd_norm_of_mem hd
  have hmem : P ∈ primesOverFinsetP F p hp :=
    (mem_primesOverFinsetP_iff F hp).mpr ⟨inferInstance, hP⟩
  have hpow := absNorm_eq_pow_inertiaDeg_of_mem F hp hmem
  have hf : P.inertiaDeg ℤ ≠ 0 := by
    intro hf0
    rw [hf0, pow_zero] at hpow
    exact (inferInstance : P.IsPrime).ne_top (Ideal.absNorm_eq_one_iff.mp hpow)
  have hpdvd : (p : ℤ) ∣ (Ideal.absNorm P : ℤ) := by
    rw [hpow]
    exact Int.natCast_dvd_natCast.mpr (dvd_pow_self p hf)
  have hdvd : (p : ℤ) ∣ Algebra.norm ℤ d := dvd_trans hpdvd hnorm
  simpa using (Int.natAbs_dvd_natAbs.mpr hdvd)

/-- **Conductor bound (G2 bridge).** For a primitive generator `x`,
some nonzero `d ∈ 𝓞F` has coprime conductor at every prime `𝔓`
over `p` with `p ∤ |Norm(d)|` — the exceptional primes are among
the finitely many prime divisors of `Norm(d)`. -/
theorem exists_conductor_bound {F E : Type*} [Field F] [Field E]
    [NumberField F] [NumberField E] [Algebra F E] {x : 𝓞 E}
    (hEgen : IntermediateField.adjoin F {x.1} = ⊤) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ ∀ {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 F)} [P.IsPrime]
      (hP : P.LiesOver (Ideal.span {(p : ℤ)})),
      ¬ p ∣ (Algebra.norm ℤ d).natAbs →
      (conductor (𝓞 F) x).comap (algebraMap (𝓞 F) (𝓞 E)) ⊔ P = ⊤ := by
  classical
  obtain ⟨d, hd0, hdmem⟩ := exists_mem_comap_conductor hEgen
  refine ⟨d, hd0, fun {p} hp {P} _ hP hpnorm => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  haveI := hP
  have hmem_p : ((p : ℕ) : 𝓞 F) ∈ P :=
    (mem_liesOver_span_iff F hp (inferInstance : P.IsPrime)).mp hP
  have hPne : P ≠ ⊥ := by
    intro hbot
    rw [hbot] at hmem_p
    exact (Nat.cast_ne_zero.mpr hp.pos.ne') (Ideal.mem_bot.mp hmem_p)
  haveI : P.IsMaximal := (inferInstance : P.IsPrime).isMaximal hPne
  have hdP : d ∉ P := fun hdmemP =>
    hpnorm (dvd_norm_natAbs_of_mem_liesOver hp hP hdmemP)
  exact conductor_sup_eq_top_of_mem_not_mem hdmem hdP

end ProofGen.Erdos479
