module

public import ProofGen.Erdos479.Phase89TubeBound
public import ProofGen.Erdos479.Phase88LatticeCount
public import ProofGen.Erdos479.Phase79Continuation
public import ProofGen.Erdos479.Phase80AvgUB

/-! # Erdős Problem 479: Phase 90 — unconditional ideal counting

Assembly discharging Phase 79's named hypothesis `IdealCountingHyp K θ`
at `θ = 1 - (finrank ℚ K)⁻¹`, for every number field `K`, following the
skeleton of Mathlib's `NumberField/Ideal/Asymptotics.lean` but replacing
the qualitative `ZLattice.covolume.tendsto_card_le_div'` step by the
quantitative Phase 88 sandwich and the Phase 89 frontier-tube bound.

Route (mixed-space direct; no `realSpace`/`toMixed` comap transport):
for each ideal class `C`, fix `J` with `ClassGroup.mk0 J = C⁻¹`.  The
class count equals, via the replicated aux₁ bijection and
`card_isPrincipal_dvd_norm_le`, `(1/torsionOrder)` times the number of
`idealSet K J` points of norm `≤ x · absNorm J`.  But `idealSet K J` is
`fundamentalCone K ∩ idealLattice K (mk0 J)`, i.e. lattice points of the
`ℤ`-lattice `idealLattice` in `mixedSpace K` inside `t • normLeOne K`
with `t^d = x · absNorm J`, `d = finrank ℚ K`.  Phase 88 bounds the
lattice count against the volume main term with error the Phase 89 tube
`O(t^(d-1)) = O(x^(1-1/d))`.  Summing over the finitely many classes
gives `idealSummatory K x = κx + O(x^(1-1/d))` with explicit
`κ = Σ_C absNorm(J_C) · vol(normLeOne) / (torsionOrder · covolume) > 0`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology Pointwise nonZeroDivisors NNReal ENNReal
open Filter MeasureTheory
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Ideal

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

/-- Real-power helper: `(u^{1/d})^d = u` for `u ≥ 0`, `d ≠ 0` (nat pow). -/
theorem rpow_inv_natCast_pow {d : ℕ} {u : ℝ} (hu : 0 ≤ u) (hd : d ≠ 0) :
    (u ^ ((d : ℝ)⁻¹)) ^ d = u := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
  simp [hd]

/-- Replication of Mathlib's private aux₁
(`Asymptotics.lean:43-55`): ideals of norm `≤ s` in class `C` biject with
principal ideals divisible by `J` of norm `≤ s · absNorm J`, when
`mk0 J = C⁻¹`. -/
theorem card_mk_eq_card_principal_dvd {C : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰}
    (hJ : ClassGroup.mk0 J = C⁻¹) (s : ℝ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ s ∧ ClassGroup.mk0 I = C}
      = Nat.card {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧
          Submodule.IsPrincipal (I : Ideal (𝓞 K)) ∧
          absNorm (I : Ideal (𝓞 K)) ≤ s * absNorm (J : Ideal (𝓞 K))} := by
  simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
  refine Nat.card_congr ?_
  refine ((Equiv.dvd J).subtypeEquiv fun I ↦ ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : (Ideal (𝓞 K))⁰ ↦ J ∣ I) _)
  rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
  simp_rw [Equiv.dvd_apply, Submonoid.coe_mul, ← Submonoid.mul_def, _root_.map_mul, hJ,
    inv_mul_eq_one, Nat.cast_mul, mul_comm s, eq_comm, and_comm, and_congr_left_iff]
  exact fun _ ↦
    (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J))).symm

/-- Fiberwise decomposition of a finite type's cardinal over a finset of
values (real-cast form). -/
theorem natCard_eq_sum_fiber {α β : Type*} [Fintype α] [DecidableEq β] {f : α → β}
    {t : Finset β} (h : ∀ a, f a ∈ t) :
    (Nat.card α : ℝ) = ∑ b ∈ t, (Nat.card {a : α // f a = b} : ℝ) := by
  have hnat : Nat.card α = ∑ b ∈ t, Nat.card {a : α // f a = b} := by
    rw [Nat.card_eq_fintype_card, Fintype.card]
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := t)
      (fun a _ => Finset.mem_coe.mpr (h a))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact_mod_cast hnat

set_option linter.style.haveILetI false in
/-- **Summatory identification (Step 1 + class decomposition).** For
`x ≥ 1`, `idealSummatory K x` is the sum over ideal classes of the
(class-restricted) counts of nonzero ideals of norm `≤ x`. -/
theorem idealSummatory_eq_sum_class {x : ℝ} (hx : 1 ≤ x) :
    idealSummatory K x = ∑ C ∈ Finset.univ,
      (Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ x ∧
        ClassGroup.mk0 I = C} : ℝ) := by
  have hx0 : (0 : ℝ) ≤ x := zero_le_one.trans hx
  -- finiteness of the bounded-norm subtype
  have hfinI : Finite {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} := by
    have h := Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) ⌊x⌋₊
    have h' : Finite {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ ⌊x⌋₊} := h
    exact Finite.of_equiv _
      (Equiv.subtypeEquivRight fun I => Nat.le_floor_iff hx0)
  haveI : Fintype {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} :=
    @Fintype.ofFinite _ hfinI
  -- decomposition over ideal classes
  have hclass : (Nat.card {I : (Ideal (𝓞 K))⁰ //
        (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ)
      = ∑ C ∈ Finset.univ, (Nat.card {I : (Ideal (𝓞 K))⁰ //
          absNorm (I : Ideal (𝓞 K)) ≤ x ∧ ClassGroup.mk0 I = C} : ℝ) := by
    rw [natCard_eq_sum_fiber (f := fun I : {I : (Ideal (𝓞 K))⁰ //
      (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} => ClassGroup.mk0 I.1)
      (t := Finset.univ) (fun _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun C _ => ?_
    have e : {I : {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} //
          ClassGroup.mk0 I.1 = C}
        ≃ {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x ∧
            ClassGroup.mk0 I = C} := {
      toFun := fun I => ⟨I.1.1, I.1.2, I.2⟩
      invFun := fun I => ⟨⟨I.1, I.2.1⟩, I.2.2⟩
      left_inv := fun I => rfl
      right_inv := fun I => rfl }
    exact_mod_cast Nat.card_congr e
  -- decomposition over norms
  have hnorm : (Nat.card {I : (Ideal (𝓞 K))⁰ //
        (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) := by
    have hmaps : ∀ I : {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x},
        absNorm (I.1 : Ideal (𝓞 K)) ∈ Finset.Icc 1 ⌊x⌋₊ := by
      intro I
      refine Finset.mem_Icc.mpr ⟨absNorm_pos_of_nonZeroDivisors I.1, ?_⟩
      exact (Nat.le_floor_iff hx0).mpr I.2
    rw [natCard_eq_sum_fiber hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnle : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
    have e : {I : {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} //
          absNorm (I.1 : Ideal (𝓞 K)) = n}
        ≃ {I : Ideal (𝓞 K) // absNorm I = n} := {
      toFun := fun I => ⟨I.1.1.1, I.2⟩
      invFun := fun I => ⟨⟨⟨I.1, mem_nonZeroDivisors_iff_ne_zero.mpr (fun h0 => by
        have hn0 : n = 0 := by
          rw [← I.2, h0]
          exact map_zero _
        omega)⟩, by
        show (absNorm I.1 : ℝ) ≤ x
        rw [I.2]
        exact (Nat.le_floor_iff hx0).mp hnle⟩, I.2⟩
      left_inv := fun I => rfl
      right_inv := fun I => rfl }
    exact_mod_cast Nat.card_congr e
  calc idealSummatory K x
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) := rfl
    _ = (Nat.card {I : (Ideal (𝓞 K))⁰ //
          (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ) := hnorm.symm
    _ = ∑ C ∈ Finset.univ, (Nat.card {I : (Ideal (𝓞 K))⁰ //
          absNorm (I : Ideal (𝓞 K)) ≤ x ∧ ClassGroup.mk0 I = C} : ℝ) := hclass

/-- The real volume of `normLeOne K` is positive (from
`volume_normLeOne` and positivity of the regulator). -/
theorem volumeReal_normLeOne_pos : 0 < volume.real (normLeOne K) := by
  have hvol : volume.real (normLeOne K)
      = 2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K * Units.regulator K := by
    rw [measureReal_def, volume_normLeOne]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal
      (Units.regulator_pos K).le, ENNReal.toReal_ofNat, ENNReal.coe_toReal,
      NNReal.coe_real_pi]
  rw [hvol]
  exact mul_pos (mul_pos (pow_pos (by norm_num) _) (pow_pos Real.pi_pos _))
    (Units.regulator_pos K)

/-- Per-class main-term coefficient for a representative ideal `J`:
`absNorm J · vol(normLeOne) / (torsionOrder · covolume L_J)`. -/
noncomputable def classCoeff (J : (Ideal (𝓞 K))⁰) : ℝ :=
  (absNorm (J : Ideal (𝓞 K)) : ℝ) * volume.real (normLeOne K) /
    ((Units.torsionOrder K : ℝ) * ZLattice.covolume
      (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume)

/-- Each per-class coefficient is positive. -/
theorem classCoeff_pos (J : (Ideal (𝓞 K))⁰) : 0 < classCoeff K J := by
  unfold classCoeff
  refine div_pos (mul_pos ?_ (volumeReal_normLeOne_pos K)) (mul_pos ?_ ?_)
  · exact_mod_cast absNorm_pos_of_nonZeroDivisors J
  · exact_mod_cast Units.torsionOrder_pos K
  · exact ZLattice.covolume_pos _ volume

/-- Mixed-space lattice identification: `idealSet` points of norm
`≤ t^d` are the lattice points of `t • normLeOne K` in `idealLattice`. -/
theorem card_idealSet_le_eq_ncard_smul_inter (J : (Ideal (𝓞 K))⁰) {t : ℝ} (ht : 0 < t) :
    Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤
        t ^ (Module.finrank ℚ K)}
      = ((t • normLeOne K) ∩ (mixedEmbedding.idealLattice K
          (FractionalIdeal.mk0 K J) : Set (mixedSpace K))).ncard := by
  have hset : (t • normLeOne K) ∩ (mixedEmbedding.idealLattice K
        (FractionalIdeal.mk0 K J) : Set (mixedSpace K))
      = {x ∈ idealSet K J | mixedEmbedding.norm x ≤ t ^ (Module.finrank ℚ K)} := by
    rw [Phase89.smul_normLeOne ht]
    ext x
    simp only [fundamentalCone.idealSet, Set.mem_inter_iff, Set.mem_ofPred_eq,
      SetLike.mem_coe]
    tauto
  calc Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤
          t ^ (Module.finrank ℚ K)}
      = Nat.card ↥{x ∈ idealSet K J | mixedEmbedding.norm x ≤
          t ^ (Module.finrank ℚ K)} := Nat.card_congr {
        toFun := fun a => ⟨a.1.1, a.1.2, a.2⟩
        invFun := fun a => ⟨⟨a.1, a.2.1⟩, a.2.2⟩
        left_inv := fun a => rfl
        right_inv := fun a => rfl }
    _ = Nat.card ↥((t • normLeOne K) ∩ (mixedEmbedding.idealLattice K
          (FractionalIdeal.mk0 K J) : Set (mixedSpace K))) := by rw [hset]
    _ = ((t • normLeOne K) ∩ (mixedEmbedding.idealLattice K
          (FractionalIdeal.mk0 K J) : Set (mixedSpace K))).ncard :=
        Nat.card_coe_set_eq _

/-- **Per-class quantitative bound.** For a representative `J` of the
inverse class `C⁻¹`, the class count is
`classCoeff K J · x + O(x^(1-1/d))`, via aux₁ +
`card_isPrincipal_dvd_norm_le` (reducing to `idealSet` lattice points),
the Phase 88 sandwich at scale `t = (x·absNorm J)^{1/d}`, and the
Phase 89 tube bound. -/
theorem class_abs_sub_le {C : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰}
    (hJ : ClassGroup.mk0 J = C⁻¹) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ x : ℝ, 1 ≤ x →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ x ∧
          ClassGroup.mk0 I = C} : ℝ) - classCoeff K J * x|
        ≤ Cc * x ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  set d := Module.finrank ℚ K with hddef
  set θ : ℝ := 1 - (d : ℝ)⁻¹ with hθdef
  have hdpos : 0 < d := Module.finrank_pos
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hNJpos : 0 < absNorm (J : Ideal (𝓞 K)) := absNorm_pos_of_nonZeroDivisors J
  have hNJ1 : (1 : ℝ) ≤ (absNorm (J : Ideal (𝓞 K)) : ℝ) := by exact_mod_cast hNJpos
  have htorspos : (0 : ℝ) < (Units.torsionOrder K : ℝ) := by
    exact_mod_cast Units.torsionOrder_pos K
  have hcovpos : 0 < ZLattice.covolume
      (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume :=
    ZLattice.covolume_pos _ volume
  obtain ⟨Ctube, hCtube0, htube⟩ := Phase89.normLeOne_frontier_tube_bound (K := K)
    (B := ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ
        (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))).ofZLatticeBasis ℝ
        (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))) -
      ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ
        (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))).ofZLatticeBasis ℝ
        (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))))
    ((ZSpan.fundamentalDomain_isBounded _).sub (ZSpan.fundamentalDomain_isBounded _))
  have hdenpos : (0 : ℝ) < (Units.torsionOrder K : ℝ) * ZLattice.covolume
      (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume :=
    mul_pos htorspos hcovpos
  refine ⟨Ctube / ((Units.torsionOrder K : ℝ) * ZLattice.covolume
      (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume) *
      (absNorm (J : Ideal (𝓞 K)) : ℝ) ^ θ, ?_, ?_⟩
  · exact mul_nonneg (div_nonneg hCtube0 hdenpos.le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) θ)
  · intro x hx
    have hx0 : (0 : ℝ) ≤ x := zero_le_one.trans hx
    have hu1 : (1 : ℝ) ≤ x * (absNorm (J : Ideal (𝓞 K)) : ℝ) := by
      have h := mul_le_mul hx hNJ1 zero_le_one hx0
      simpa using h
    set t := (x * (absNorm (J : Ideal (𝓞 K)) : ℝ)) ^ ((d : ℝ)⁻¹) with htdef
    have ht1 : 1 ≤ t := Real.one_le_rpow hu1 (inv_nonneg.mpr (Nat.cast_nonneg d))
    have htpos : 0 < t := zero_lt_one.trans_le ht1
    have htd : t ^ d = x * (absNorm (J : Ideal (𝓞 K)) : ℝ) := by
      rw [htdef]
      exact rpow_inv_natCast_pow (mul_nonneg hx0 (Nat.cast_nonneg _)) hdpos.ne'
    -- cardinal identity: class count = (lattice points)/torsion
    have hcard1 := card_mk_eq_card_principal_dvd K hJ x
    have hcard2 := card_isPrincipal_dvd_norm_le K J
      (x * (absNorm (J : Ideal (𝓞 K)) : ℝ))
    have hlat := card_idealSet_le_eq_ncard_smul_inter K J htpos
    rw [htd] at hlat
    have hcard_real : (Nat.card {I : (Ideal (𝓞 K))⁰ //
          absNorm (I : Ideal (𝓞 K)) ≤ x ∧ ClassGroup.mk0 I = C} : ℝ)
        = (((t • normLeOne K) ∩ (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J) : Set (mixedSpace K))).ncard : ℝ) /
          (Units.torsionOrder K : ℝ) := by
      rw [hcard1, eq_div_iff htorspos.ne', ← hlat]
      exact_mod_cast hcard2
    -- Phase 88 sandwich at scale t
    have hbd : Bornology.IsBounded (t • normLeOne K) :=
      (isBounded_normLeOne K).smul₀ t
    have h88 := Phase88.zlat_abs_ncard_smul_mul_covolume_sub_le (μ := volume)
      (S := normLeOne K)
      (L := mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))
      (b := Module.Free.chooseBasis ℤ
        (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)))
      (t := t) hbd
    have hvolscale : volume.real (t • normLeOne K)
        = (x * (absNorm (J : Ideal (𝓞 K)) : ℝ)) * volume.real (normLeOne K) := by
      rw [Phase89.measureReal_smul_set htpos.le (normLeOne K),
        mixedEmbedding.finrank, ← hddef, htd]
    rw [hvolscale] at h88
    have htube_t := htube t ht1
    rw [← hddef] at htube_t
    -- error exponent conversion: t^(d-1) = x^θ · (absNorm J)^θ
    have hexp : t ^ (d - 1) = x ^ θ * (absNorm (J : Ideal (𝓞 K)) : ℝ) ^ θ := by
      have he : (d : ℝ)⁻¹ * (((d - 1 : ℕ) : ℝ)) = θ := by
        rw [hθdef]
        have h1 : (((d - 1 : ℕ)) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d)]
          simp
        rw [h1]
        field_simp [hdR]
      calc t ^ (d - 1) = (x * (absNorm (J : Ideal (𝓞 K)) : ℝ)) ^ θ := by
            rw [← Real.rpow_natCast t (d - 1), htdef,
              ← Real.rpow_mul (mul_nonneg hx0 (Nat.cast_nonneg _)), he]
        _ = x ^ θ * (absNorm (J : Ideal (𝓞 K)) : ℝ) ^ θ :=
            Real.mul_rpow hx0 (Nat.cast_nonneg _)
    have hmain : classCoeff K J * x
        = ((x * (absNorm (J : Ideal (𝓞 K)) : ℝ)) * volume.real (normLeOne K)) /
          ((Units.torsionOrder K : ℝ) * ZLattice.covolume
            (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume) := by
      unfold classCoeff
      field_simp [htorspos.ne', hcovpos.ne']
    have hinside : (Nat.card {I : (Ideal (𝓞 K))⁰ //
          absNorm (I : Ideal (𝓞 K)) ≤ x ∧ ClassGroup.mk0 I = C} : ℝ) -
          classCoeff K J * x
        = ((((t • normLeOne K) ∩ (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J) : Set (mixedSpace K))).ncard : ℝ) *
            ZLattice.covolume
              (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume -
            (x * (absNorm (J : Ideal (𝓞 K)) : ℝ)) *
              volume.real (normLeOne K)) /
            ((Units.torsionOrder K : ℝ) * ZLattice.covolume
              (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume) := by
      rw [hcard_real, hmain, eq_div_iff hdenpos.ne']
      field_simp [htorspos.ne']
    calc |(Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ x ∧
            ClassGroup.mk0 I = C} : ℝ) - classCoeff K J * x|
        = |(((t • normLeOne K) ∩ (mixedEmbedding.idealLattice K
              (FractionalIdeal.mk0 K J) : Set (mixedSpace K))).ncard : ℝ) *
            ZLattice.covolume
              (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume -
            (x * (absNorm (J : Ideal (𝓞 K)) : ℝ)) *
              volume.real (normLeOne K)| /
            ((Units.torsionOrder K : ℝ) * ZLattice.covolume
              (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume) := by
          rw [hinside, abs_div, abs_of_pos hdenpos]
      _ ≤ volume.real (frontier (t • normLeOne K) +
            (ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ
                (mixedEmbedding.idealLattice K
                  (FractionalIdeal.mk0 K J))).ofZLatticeBasis ℝ
                (mixedEmbedding.idealLattice K
                  (FractionalIdeal.mk0 K J))) -
              ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ
                (mixedEmbedding.idealLattice K
                  (FractionalIdeal.mk0 K J))).ofZLatticeBasis ℝ
                (mixedEmbedding.idealLattice K
                  (FractionalIdeal.mk0 K J))))) /
            ((Units.torsionOrder K : ℝ) * ZLattice.covolume
              (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume) :=
          (div_le_div_iff_of_pos_right hdenpos).mpr h88
      _ ≤ (Ctube * t ^ (d - 1)) /
            ((Units.torsionOrder K : ℝ) * ZLattice.covolume
              (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume) :=
          (div_le_div_iff_of_pos_right hdenpos).mpr htube_t
      _ = (Ctube / ((Units.torsionOrder K : ℝ) * ZLattice.covolume
              (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume) *
            (absNorm (J : Ideal (𝓞 K)) : ℝ) ^ θ) * x ^ θ := by
          rw [hexp]
          field_simp [hdenpos.ne']

/-- **Headline (Phase 90): unconditional ideal counting.** For every
number field `K`, `IdealCountingHyp K (1 - (finrank ℚ K)⁻¹)` holds, with
`κ = Σ_C classCoeff K (J_C)` over chosen class representatives and
error constant the sum of the per-class tube constants.  This
discharges Phase 79's named hypothesis with `θ = 1 - 1/d < 1`. -/
theorem idealCountingHyp_proved :
    IdealCountingHyp K (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  have hex : ∀ C : ClassGroup (𝓞 K), ∃ J : (Ideal (𝓞 K))⁰,
      ClassGroup.mk0 J = C⁻¹ :=
    fun C => ClassGroup.mk0_surjective C⁻¹
  choose JC hJC using hex
  have hper : ∀ C : ClassGroup (𝓞 K), ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ x : ℝ, 1 ≤ x →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ x ∧
          ClassGroup.mk0 I = C} : ℝ) - classCoeff K (JC C) * x|
        ≤ Cc * x ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) :=
    fun C => class_abs_sub_le K (hJC C)
  choose CC hCC0 hCC using hper
  refine ⟨∑ C ∈ Finset.univ, classCoeff K (JC C), ?_,
    ∑ C ∈ Finset.univ, CC C,
    Finset.sum_nonneg fun C _ => hCC0 C, ?_⟩
  · exact Finset.sum_pos (fun C _ => classCoeff_pos K (JC C))
      ⟨1, Finset.mem_univ 1⟩
  · intro x hx
    rw [idealSummatory_eq_sum_class K hx]
    have hsum : (∑ C ∈ Finset.univ, (Nat.card {I : (Ideal (𝓞 K))⁰ //
          absNorm (I : Ideal (𝓞 K)) ≤ x ∧ ClassGroup.mk0 I = C} : ℝ)) -
          (∑ C ∈ Finset.univ, classCoeff K (JC C)) * x
        = ∑ C ∈ Finset.univ, ((Nat.card {I : (Ideal (𝓞 K))⁰ //
            absNorm (I : Ideal (𝓞 K)) ≤ x ∧ ClassGroup.mk0 I = C} : ℝ) -
            classCoeff K (JC C) * x) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [hsum]
    calc |∑ C ∈ Finset.univ, ((Nat.card {I : (Ideal (𝓞 K))⁰ //
            absNorm (I : Ideal (𝓞 K)) ≤ x ∧ ClassGroup.mk0 I = C} : ℝ) -
            classCoeff K (JC C) * x)|
        ≤ ∑ C ∈ Finset.univ, |(Nat.card {I : (Ideal (𝓞 K))⁰ //
            absNorm (I : Ideal (𝓞 K)) ≤ x ∧ ClassGroup.mk0 I = C} : ℝ) -
            classCoeff K (JC C) * x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ C ∈ Finset.univ, CC C * x ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) :=
          Finset.sum_le_sum fun C _ => hCC C x hx
      _ = (∑ C ∈ Finset.univ, CC C) * x ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) :=
          (Finset.sum_mul _ _ _).symm

set_option linter.style.haveILetI false in
/-- **KMN corollary**: per-field ideal counting with exponent
`θ = 1 - (finrank ℚ (KMN m n k))⁻¹ < 1`, in the exact
`@IdealCountingHyp … (numberField_KMN hm hn hk) θ` binder form consumed
by Phase 80's capstones. -/
theorem idealCountingHyp_KMN {k : ℤ} (hk : k ≠ 0) :
    ∀ m n (hm : m ≠ 0) (hn : n ≠ 0), ∃ θ : ℝ, θ < 1 ∧
      @IdealCountingHyp (KMN m n k) _ (numberField_KMN hm hn hk) θ := by
  intro m n hm hn
  haveI : NumberField (KMN m n k) := numberField_KMN hm hn hk
  have hdpos : 0 < Module.finrank ℚ (KMN m n k) := Module.finrank_pos
  have hinv : (0 : ℝ) < ((Module.finrank ℚ (KMN m n k) : ℝ))⁻¹ :=
    inv_pos.mpr (by exact_mod_cast hdpos)
  refine ⟨1 - ((Module.finrank ℚ (KMN m n k) : ℝ))⁻¹, by linarith, ?_⟩
  exact @idealCountingHyp_proved (KMN m n k) _ (numberField_KMN hm hn hk)

/-- **Bonus capstone at `k = 6` with counting discharged**: Phase 80's
`A_six_infinite_of_idealCountingHyp_UBAvg_abc` with the counting
hypothesis supplied by `idealCountingHyp_KMN`; remaining named
hypotheses are the averaged UB, ABC, and the error `IsLittleO`. -/
theorem A_six_infinite_of_UBAvg_abc
    (hUBAvg : UBAveragedHypFour (6 : ℤ))
    (habc : AbcConjecture)
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumFour (6 : ℤ)) (mainFour (6 : ℤ))) :
    (A (6 : ℤ)).Infinite :=
  A_six_infinite_of_idealCountingHyp_UBAvg_abc
    (idealCountingHyp_KMN (by norm_num)) hUBAvg habc herr

/-- **Bonus capstone at `k = 10` with counting discharged**: Phase 80's
`A_ten_infinite_of_idealCountingHyp_UBAvg_abc` with the counting
hypothesis supplied by `idealCountingHyp_KMN`; remaining named
hypotheses are the averaged UB, ABC, and the error `IsLittleO`. -/
theorem A_ten_infinite_of_UBAvg_abc
    (hUBAvg : UBAveragedHypFour (10 : ℤ))
    (habc : AbcConjecture)
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumFour (10 : ℤ)) (mainFour (10 : ℤ))) :
    (A (10 : ℤ)).Infinite :=
  A_ten_infinite_of_idealCountingHyp_UBAvg_abc
    (idealCountingHyp_KMN (by norm_num)) hUBAvg habc herr

end
