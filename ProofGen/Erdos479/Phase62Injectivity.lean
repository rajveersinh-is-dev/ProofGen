module

public import ProofGen.Erdos479.Phase61Degree
public import Mathlib.FieldTheory.Galois.Abelian

/-!
# Erdős Problem 479: Phase 62 — Odd Injectivity (G6)

If `q` is an odd prime dividing `N` and `a ∈ ℚˣ` is a `q`-th power
in `F = ℚ(ζ_N)`, then it is already a `q`-th power in `ℚ`
(Phase 46 audit §4.5). Proof: otherwise `E = ℚ(x)` (`x^q = a` in
`F`) has `[E:ℚ] = q` by Lemma D1, `E/ℚ` is Galois (abelian
cyclotomic), so `ζ_q ∈ E`, forcing `q - 1 ∣ q` — impossible.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

set_option synthInstance.maxHeartbeats 200000 in
/-- **Odd injectivity (G6).** -/
theorem exists_pow_eq_of_cyclotomic {N q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2)
    (hqdvd : q ∣ N) (hNpos : 0 < N) {F : Type*} [Field F] [NumberField F]
    [IsCyclotomicExtension {N} ℚ F] {a : ℚ} (ha : a ≠ 0)
    (h : ∃ x : F, x ^ q = algebraMap ℚ F a) :
    ∃ y : ℚ, y ^ q = a := by
  classical
  by_contra hnot
  push_neg at hnot
  haveI : NeZero N := ⟨hNpos.ne'⟩
  haveI : NeZero q := ⟨hq.pos.ne'⟩
  obtain ⟨x, hx⟩ := h
  have hx0 : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow hq.pos.ne'] at hx
    exact ha ((FaithfulSMul.algebraMap_injective ℚ F) (by
      rw [← hx, map_zero]))
  set η := IsCyclotomicExtension.zeta N ℚ F with hηdef
  have hη : IsPrimitiveRoot η N := IsCyclotomicExtension.zeta_spec N ℚ F
  set ζq : F := η ^ (N / q) with hζdef
  have hζ : IsPrimitiveRoot ζq q := hη.pow hNpos (Nat.div_mul_cancel hqdvd).symm
  set E := IntermediateField.adjoin ℚ {x} with hEdef
  have hxint : IsIntegral ℚ x := by
    refine ⟨X ^ q - C a, Polynomial.monic_X_pow_sub_C a hq.pos.ne', ?_⟩
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hx, sub_self]
  -- `[E:ℚ] = q`: minpoly degree argument (D1 over `ℚ` would need
  -- `ζq ∈ ℚ`; instead bound the degree by `q` and show `q ∣` degree
  -- pattern via `sInf`).
  have hfinE : Module.finrank ℚ E = q := by
    have hdvd0 : minpoly ℚ x ∣ X ^ q - C a := by
      apply minpoly.dvd ℚ x
      rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, hx, sub_self]
    have hd_le : (minpoly ℚ x).natDegree ≤ q := by
      have hle := Polynomial.natDegree_le_of_dvd hdvd0
        (Polynomial.monic_X_pow_sub_C a hq.pos.ne').ne_zero
      rwa [Polynomial.natDegree_X_pow_sub_C] at hle
    have hd_mem : (minpoly ℚ x).natDegree ∈
        {t : ℕ | 0 < t ∧ ∃ y : ℚ, y ^ q = a ^ t} := by
      refine ⟨minpoly.natDegree_pos hxint, ?_⟩
      -- coeff argument over `F` (roots `x·ζq^i`).
      have hsplits : ((minpoly ℚ x).map (algebraMap ℚ F)).Splits := by
        apply Splits.of_dvd (X_pow_sub_C_splits_of_isPrimitiveRoot hζ hx)
          (Polynomial.monic_X_pow_sub_C _ hq.pos.ne').ne_zero
        obtain ⟨g, hg⟩ := hdvd0
        exact ⟨g.map (algebraMap ℚ F), by
          simp only [← Polynomial.map_mul, ← hg, Polynomial.map_sub, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_C]⟩
      have hmonic : ((minpoly ℚ x).map (algebraMap ℚ F)).Monic :=
        (minpoly.monic hxint).map _
      have hroot : ∀ r ∈ ((minpoly ℚ x).map (algebraMap ℚ F)).roots,
          ∃ i, r = x * ζq ^ i := by
        intro r hr
        have hrroot : ((minpoly ℚ x).map (algebraMap ℚ F)).IsRoot r :=
          (Polynomial.mem_roots hmonic.ne_zero).mp hr
        have hrN : r ^ q = algebraMap ℚ F a := by
          have hdvdF : (minpoly ℚ x).map (algebraMap ℚ F) ∣
              (X ^ q - C (algebraMap ℚ F a) : F[X]) := by
            obtain ⟨g, hg⟩ := hdvd0
            exact ⟨g.map (algebraMap ℚ F), by
              simp only [← Polynomial.map_mul, ← hg, Polynomial.map_sub,
                Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]⟩
          obtain ⟨g, hg⟩ := hdvdF
          have hrroot' : ((minpoly ℚ x).map (algebraMap ℚ F)).eval r = 0 := hrroot
          have hev : (X ^ q - C (algebraMap ℚ F a) : F[X]).eval r = 0 := by
            rw [hg]
            simp [Polynomial.eval_mul, hrroot']
          simp only [eval_sub, eval_pow, eval_X, eval_C] at hev
          exact sub_eq_zero.mp hev
        have hζpow : (r / x) ^ q = 1 := by
          rw [div_pow, hrN, ← hx]
          exact div_self (pow_ne_zero q hx0)
        obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hζpow
        refine ⟨i, ?_⟩
        rw [hi]
        field_simp
      have key : ∀ s : Multiset F, (∀ r ∈ s, ∃ i, r = x * ζq ^ i) →
          ∃ t, s.prod = x ^ s.card * ζq ^ t := by
        intro s
        induction s using Multiset.induction with
        | empty => intro _; exact ⟨0, by simp⟩
        | cons r s ih =>
          intro hs
          obtain ⟨i, hi⟩ := hs r (by simp)
          obtain ⟨t, ht⟩ := ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
          refine ⟨t + i, ?_⟩
          simp only [Multiset.prod_cons, Multiset.card_cons, hi, ht, pow_succ, pow_add]
          ring
      obtain ⟨s, hs⟩ := key _ hroot
      have hcard : ((minpoly ℚ x).map (algebraMap ℚ F)).roots.card =
          (minpoly ℚ x).natDegree := by
        have h1 := hsplits.natDegree_eq_card_roots
        rw [(minpoly.monic hxint).natDegree_map] at h1
        exact h1.symm
      have hcoeff : algebraMap ℚ F ((minpoly ℚ x).coeff 0) =
          (-1) ^ (minpoly ℚ x).natDegree *
            (x ^ (minpoly ℚ x).natDegree * ζq ^ s) := by
        have h := hsplits.coeff_zero_eq_prod_roots_of_monic hmonic
        rw [Polynomial.coeff_map, (minpoly.monic hxint).natDegree_map, hs, hcard] at h
        exact h
      refine ⟨(-1) ^ (minpoly ℚ x).natDegree * (minpoly ℚ x).coeff 0, ?_⟩
      apply FaithfulSMul.algebraMap_injective ℚ F
      rw [map_pow, map_mul, map_pow, map_neg, map_one, hcoeff]
      have hneg : (-1 : F) ^ (minpoly ℚ x).natDegree * (-1) ^ (minpoly ℚ x).natDegree = 1 := by
        rw [← mul_pow]
        simp
      calc ((-1) ^ (minpoly ℚ x).natDegree *
            ((-1) ^ (minpoly ℚ x).natDegree *
              (x ^ (minpoly ℚ x).natDegree * ζq ^ s))) ^ q
          = (((-1) ^ (minpoly ℚ x).natDegree * (-1) ^ (minpoly ℚ x).natDegree) ^ q) *
              ((x ^ (minpoly ℚ x).natDegree) ^ q * (ζq ^ s) ^ q) := by ring
        _ = (x ^ (minpoly ℚ x).natDegree) ^ q * (ζq ^ s) ^ q := by
            rw [hneg]
            simp
        _ = algebraMap ℚ F (a ^ (minpoly ℚ x).natDegree) := by
            have e1 : (x ^ (minpoly ℚ x).natDegree) ^ q =
                (algebraMap ℚ F a) ^ (minpoly ℚ x).natDegree := by
              rw [← pow_mul, mul_comm, pow_mul, hx]
            have e2 : (ζq ^ s) ^ q = 1 := by
              rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
            rw [e1, e2, mul_one, ← map_pow]
    have hsInf_eq : sInf {t : ℕ | 0 < t ∧ ∃ y : ℚ, y ^ q = a ^ t} = q := by
      set d := sInf {t : ℕ | 0 < t ∧ ∃ y : ℚ, y ^ q = a ^ t} with hddef
      have hq_mem : q ∈ {t : ℕ | 0 < t ∧ ∃ y : ℚ, y ^ q = a ^ t} := ⟨hq.pos, a, rfl⟩
      have hdmem : d ∈ {t : ℕ | 0 < t ∧ ∃ y : ℚ, y ^ q = a ^ t} :=
        Nat.sInf_mem ⟨q, hq_mem⟩
      have hdvdq : d ∣ q := by
        by_contra hdvdq
        obtain ⟨hdpos, b, hb⟩ := hdmem
        have hb0 : b ≠ 0 := by
          intro hb0
          rw [hb0, zero_pow hq.pos.ne'] at hb
          exact pow_ne_zero d ha hb.symm
        have hrpos : 0 < q % d := by
          by_contra hcon
          have hzz : q % d = 0 := by omega
          exact hdvdq (Nat.dvd_of_mod_eq_zero hzz)
        have hpow : (a / b ^ (q / d)) ^ q = a ^ (q % d) := by
          have hdecomp : q = d * (q / d) + q % d := (Nat.div_add_mod q d).symm
          calc (a / b ^ (q / d)) ^ q = a ^ q / (b ^ q) ^ (q / d) := by
                rw [div_pow, ← pow_mul, mul_comm (q / d) q, pow_mul]
            _ = a ^ (q % d) := by
                rw [hb, ← pow_mul, div_eq_mul_inv, ← pow_sub₀ a ha (by omega)]
                congr 1
                omega
        have hmem : q % d ∈ {t : ℕ | 0 < t ∧ ∃ y : ℚ, y ^ q = a ^ t} :=
          ⟨hrpos, a / b ^ (q / d), hpow⟩
        exact absurd (Nat.sInf_le hmem) (not_le.mpr (Nat.mod_lt q hdpos))
      have hd1 : d ≠ 1 := by
        intro hd1
        rw [hd1] at hdmem
        obtain ⟨-, y, hy⟩ := hdmem
        rw [pow_one] at hy
        exact hnot y hy
      exact (Nat.dvd_prime hq).mp hdvdq |>.resolve_left hd1
    have hle : q ≤ (minpoly ℚ x).natDegree := by
      rw [← hsInf_eq]
      exact Nat.sInf_le hd_mem
    rw [hEdef, IntermediateField.adjoin.finrank hxint]
    exact le_antisymm hd_le hle
  -- `E/ℚ` is Galois (abelian cyclotomic).
  haveI : IsAbelianGalois ℚ F :=
    IsCyclotomicExtension.isAbelianGalois (S := {N}) (K := ℚ) (L := F)
  haveI : IsAbelianGalois ℚ E := IsAbelianGalois.tower_bot ℚ E F
  haveI : IsGalois ℚ E := inferInstance
  -- `ζq ∈ E` by normality (minpoly of `x` splits in `E`, degree `q`).
  have hζmem : ζq ∈ E := by
    set xE : E := ⟨x, IntermediateField.subset_adjoin ℚ {x} (Set.mem_singleton x)⟩ with hxEdef
    have hxEint : IsIntegral ℚ xE := IsIntegral.of_finite ℚ xE
    have hsplits := (inferInstance : Normal ℚ E).splits xE
    have hmonic : ((minpoly ℚ xE).map (algebraMap ℚ E)).Monic :=
      (minpoly.monic hxEint).map _
    have hdvdE : minpoly ℚ xE ∣ X ^ q - C a := by
      apply minpoly.dvd ℚ xE
      apply Subtype.ext
      show algebraMap E F (Polynomial.aeval xE (X ^ q - C a)) = algebraMap E F 0
      rw [← Polynomial.aeval_algebraMap_apply]
      show Polynomial.aeval x (X ^ q - C a) = 0
      simp [hx]
    have hadjtop : IntermediateField.adjoin ℚ {xE} = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy : (y : F) ∈ Algebra.adjoin ℚ {x} := by
        have h2 : (y : F) ∈ IntermediateField.adjoin ℚ {x} := y.2
        have h3 : (y : F) ∈ (IntermediateField.adjoin ℚ {x}).toSubalgebra :=
          (IntermediateField.mem_toSubalgebra _ _).mpr h2
        rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
          (fun z hz => by
            rw [Set.mem_singleton_iff] at hz
            rw [hz]
            exact hxint.isAlgebraic)] at h3
      have key : ∀ z ∈ Algebra.adjoin ℚ {x},
          ∃ w ∈ Algebra.adjoin ℚ {xE}, (w : F) = z := by
        intro z hz
        induction hz using Algebra.adjoin_induction with
        | mem z hz =>
          rw [Set.mem_singleton_iff] at hz
          exact ⟨xE, Algebra.subset_adjoin (Set.mem_singleton _), by
            cases hz
            rfl⟩
        | algebraMap r =>
          exact ⟨algebraMap ℚ E r, Subalgebra.algebraMap_mem _ r, by
            simp [IsScalarTower.algebraMap_apply]⟩
        | add x y _ _ ihx ihy =>
          obtain ⟨wx, hwx, hx⟩ := ihx
          obtain ⟨wy, hwy, hy⟩ := ihy
          exact ⟨wx + wy, add_mem hwx hwy, by simp [hx, hy]⟩
        | mul x y _ _ ihx ihy =>
          obtain ⟨wx, hwx, hx⟩ := ihx
          obtain ⟨wy, hwy, hy⟩ := ihy
          exact ⟨wx * wy, mul_mem hwx hwy, by simp [hx, hy]⟩
      obtain ⟨w, hw, hwz⟩ := key _ hy
      have hwy : w = y := Subtype.ext hwz
      rw [← hwy]
      rw [← IntermediateField.mem_toSubalgebra]
      show w ∈ (IntermediateField.adjoin ℚ {xE}).toSubalgebra
      rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun z hz => by
        rw [Set.mem_singleton_iff] at hz
        rw [hz]
        exact hxEint.isAlgebraic)]
      exact hw
    have hdegE : (minpoly ℚ xE).natDegree = q := by
      have h1 : Module.finrank ℚ (IntermediateField.adjoin ℚ {xE}) =
          (minpoly ℚ xE).natDegree :=
        IntermediateField.adjoin.finrank hxEint
      rw [hadjtop, IntermediateField.finrank_top', hfinE] at h1
      exact h1.symm
    have hminEeq : (minpoly ℚ xE).map (algebraMap ℚ E) =
        X ^ q - C (algebraMap ℚ E a) := by
      apply Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff
      · obtain ⟨g, hg⟩ := hdvdE
        refine ⟨g.map (algebraMap ℚ E), ?_⟩
        simp only [← Polynomial.map_mul, ← hg, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C]
      · rw [Polynomial.natDegree_X_pow_sub_C, (minpoly.monic hxEint).natDegree_map, hdegE]
      · rw [((minpoly.monic hxEint).map (algebraMap ℚ E)).leadingCoeff,
          (Polynomial.monic_X_pow_sub_C _ hq.pos.ne').leadingCoeff]
    have hev : (((minpoly ℚ xE).map (algebraMap ℚ E)).map (algebraMap E F)).eval
        (x * ζq) = 0 := by
      rw [hminEeq]
      simp only [Polynomial.eval_map, eval_sub, eval_pow, eval_X, eval_C]
      simp [mul_pow, hζ.pow_eq_one, hx, IsScalarTower.algebraMap_apply]
    have hrootF : x * ζq ∈
        (((minpoly ℚ xE).map (algebraMap ℚ E)).map (algebraMap E F)).roots :=
      (Polynomial.mem_roots (hmonic.map _).ne_zero).mpr hev
    have hroots_map : (((minpoly ℚ xE).map (algebraMap ℚ E))).roots.map
          (algebraMap E F) =
        (((minpoly ℚ xE).map (algebraMap ℚ E)).map (algebraMap E F)).roots :=
      hmonic.roots_map_of_card_eq_natDegree _
        (hsplits.natDegree_eq_card_roots).symm
    rw [← hroots_map] at hrootF
    obtain ⟨r, -, hrval⟩ := Multiset.mem_map.mp hrootF
    have hζval : ((r / xE : E) : F) = ζq := by
      show (r : F) / x = ζq
      have hrval' : (r : F) = x * ζq := hrval
      rw [hrval']
      field_simp
    rw [← hζval]
    exact (r / xE).2
  -- Degree divisibility contradiction.
  have hζint : IsIntegral ℚ ζq := (hζ.isIntegral hq.pos).tower_top
  have hζdeg : Module.finrank ℚ (IntermediateField.adjoin ℚ {ζq}) = q - 1 := by
    have hmin : minpoly ℚ ζq = Polynomial.cyclotomic q ℚ :=
      (Polynomial.cyclotomic_eq_minpoly_rat hζ hq.pos).symm
    rw [IntermediateField.adjoin.finrank hζint, hmin,
      Polynomial.natDegree_cyclotomic, Nat.totient_prime hq]
  have hle : IntermediateField.adjoin ℚ {ζq} ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    exact Set.singleton_subset_iff.mpr hζmem
  have hdvd_fin : q - 1 ∣ q := by
    haveI : Algebra (IntermediateField.adjoin ℚ {ζq}) E :=
      (IntermediateField.inclusion hle).toRingHom.toAlgebra
    haveI : IsScalarTower ℚ (IntermediateField.adjoin ℚ {ζq}) E :=
      IsScalarTower.of_algebraMap_eq' (by
        ext y
        simp [IntermediateField.inclusion, IsScalarTower.algebraMap_apply])
    have hmul := Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ {ζq}) E
    rw [hζdeg, hfinE] at hmul
    exact ⟨_, hmul.symm⟩
  have hdvd1 : q - 1 ∣ 1 := by
    obtain ⟨c, hc⟩ := hdvd_fin
    have hc1 : 1 ≤ c := by
      by_contra hcon
      have : c = 0 := by omega
      rw [this, mul_zero] at hc
      exact (hq.pos.ne') hc
    refine ⟨c - 1, ?_⟩
    rw [mul_tsub, mul_one, ← hc]
    have hq2 : 2 ≤ q := hq.two_le
    omega
  have hq1 : q - 1 = 1 := Nat.dvd_one.mp hdvd1
  exact hqodd (by omega)

end ProofGen.Erdos479
