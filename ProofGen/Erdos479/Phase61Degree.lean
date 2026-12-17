module

public import ProofGen.Erdos479.Phase60Assembly

/-!
# Erdős Problem 479: Phase 61 — Lemma D1 (Single-Generator Degree)

`[F⟮α⟯ : F] = min {t > 0 : ∃ x ∈ F, x^N = a^t}` for `α^N = a`
(Phase 46 audit §4.3, gap G4): the degree is the order of `[a]` in
`Fˣ/(Fˣ)ᴺ`. Foundation for the degree closed form.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-- Key identification: `x^N = a^t` in `F` iff `α^t ∈ F` (one direction). -/
theorem exists_algebraMap_eq_pow_of_exists_pow {F E : Type*} [Field F] [Field E]
    [Algebra F E] {α : E} {N : ℕ} {a : F} (hαN : α ^ N = algebraMap F E a)
    (ha : a ≠ 0) (hN : 0 < N) (η : F) (hη : IsPrimitiveRoot η N) {t : ℕ}
    (ht : ∃ x : F, x ^ N = a ^ t) :
    ∃ y : F, algebraMap F E y = α ^ t := by
  obtain ⟨x, hx⟩ := ht
  have hx0 : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow hN.ne'] at hx
    exact pow_ne_zero t ha hx.symm
  have hxne : algebraMap F E x ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F E)).mpr hx0
  have hηE : IsPrimitiveRoot (algebraMap F E η) N :=
    hη.map_of_injective (FaithfulSMul.algebraMap_injective F E)
  have hζpow : (α ^ t / algebraMap F E x) ^ N = 1 := by
    rw [div_pow, ← pow_mul, mul_comm t N, pow_mul, hαN, ← map_pow, ← hx, map_pow]
    exact div_self (pow_ne_zero N hxne)
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨i, -, hi⟩ := hηE.eq_pow_of_pow_eq_one hζpow
  refine ⟨x * η ^ i, ?_⟩
  rw [map_mul, map_pow, hi]
  field_simp

/-- `α^(minpoly degree)` lies in `F` (coefficient-of-product-of-roots). -/
theorem exists_algebraMap_eq_pow_minpoly {F E : Type*} [Field F] [Field E]
    [Algebra F E] {α : E} (hα : IsIntegral F α) {N : ℕ} {a : F}
    (hαN : α ^ N = algebraMap F E a) (hN : 0 < N) (ha : a ≠ 0)
    (η : F) (hη : IsPrimitiveRoot η N) :
    ∃ x : F, algebraMap F E x = α ^ (minpoly F α).natDegree := by
  classical
  have hαne : α ≠ 0 := by
    intro h
    apply ha
    apply FaithfulSMul.algebraMap_injective F E
    rw [← hαN, h, zero_pow hN.ne', map_zero]
  set L := IntermediateField.adjoin F {α} with hLdef
  set αL : L := ⟨α, IntermediateField.subset_adjoin F {α} (Set.mem_singleton α)⟩ with hαLdef
  have hαLne : αL ≠ 0 := fun h => hαne (congrArg Subtype.val h)
  have hηL : IsPrimitiveRoot (algebraMap F L η) N :=
    hη.map_of_injective (FaithfulSMul.algebraMap_injective F L)
  haveI : NeZero N := ⟨hN.ne'⟩
  set P : L[X] := (minpoly F α).map (algebraMap F L) with hPdef
  have hPmonic : P.Monic := (minpoly.monic hα).map _
  have hαLN : αL ^ N = algebraMap F L a := by
    apply Subtype.ext
    show α ^ N = algebraMap F E a
    exact hαN
  have hdvd : P ∣ X ^ N - C (algebraMap F L a) := by
    have h0 : minpoly F α ∣ X ^ N - C a := by
      apply minpoly.dvd F α
      rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, hαN, sub_self]
    obtain ⟨g, hg⟩ := h0
    refine ⟨g.map (algebraMap F L), ?_⟩
    rw [hPdef]
    simp only [← Polynomial.map_mul, ← hg, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
  have hsplits : P.Splits :=
    Splits.of_dvd (X_pow_sub_C_splits_of_isPrimitiveRoot hηL hαLN)
      (Polynomial.monic_X_pow_sub_C _ hN.ne').ne_zero hdvd
  have hroot : ∀ r ∈ P.roots, ∃ i, r = αL * (algebraMap F L η) ^ i := by
    intro r hr
    have hrroot : P.IsRoot r := (Polynomial.mem_roots hPmonic.ne_zero).mp hr
    have hrN : r ^ N = algebraMap F L a := by
      obtain ⟨g, hg⟩ := hdvd
      have hrroot' : P.eval r = 0 := hrroot
      have hev : (X ^ N - C (algebraMap F L a) : L[X]).eval r = 0 := by
        rw [hg]
        simp [Polynomial.eval_mul, hrroot']
      simp only [eval_sub, eval_pow, eval_X, eval_C] at hev
      exact sub_eq_zero.mp hev
    have hζpow : (r / αL) ^ N = 1 := by
      rw [div_pow, hrN, ← hαLN]
      exact div_self (pow_ne_zero N hαLne)
    obtain ⟨i, -, hi⟩ := hηL.eq_pow_of_pow_eq_one hζpow
    refine ⟨i, ?_⟩
    rw [hi]
    field_simp
  have key : ∀ s : Multiset L, (∀ r ∈ s, ∃ i, r = αL * (algebraMap F L η) ^ i) →
      ∃ t, s.prod = αL ^ s.card * (algebraMap F L η) ^ t := by
    intro s
    induction s using Multiset.induction with
    | empty => intro _; exact ⟨0, by simp⟩
    | cons r s ih =>
      intro hs
      obtain ⟨i, hi⟩ := hs r (by simp)
      obtain ⟨t, ht⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      refine ⟨t + i, ?_⟩
      simp only [Multiset.prod_cons, Multiset.card_cons, hi, ht, pow_succ, pow_add]
      ring
  obtain ⟨s, hs⟩ := key P.roots hroot
  have hcard : P.roots.card = (minpoly F α).natDegree := by
    have h1 := hsplits.natDegree_eq_card_roots
    rw [hPdef, (minpoly.monic hα).natDegree_map] at h1
    exact h1.symm
  have hPd : P.natDegree = (minpoly F α).natDegree := by
    rw [hPdef, (minpoly.monic hα).natDegree_map]
  have hcoeff : algebraMap F L ((minpoly F α).coeff 0) =
      (-1) ^ (minpoly F α).natDegree *
        (αL ^ (minpoly F α).natDegree * (algebraMap F L η) ^ s) := by
    have h := hsplits.coeff_zero_eq_prod_roots_of_monic hPmonic
    rw [hPdef, Polynomial.coeff_map, hPd, hs, hcard] at h
    exact h
  have hηLne : (algebraMap F L η) ^ s ≠ 0 :=
    pow_ne_zero s (hηL.ne_zero hN.ne')
  refine ⟨(-1) ^ (minpoly F α).natDegree * (minpoly F α).coeff 0 * (η ^ s)⁻¹, ?_⟩
  have h1 : algebraMap F E ((-1) ^ (minpoly F α).natDegree * (minpoly F α).coeff 0 *
      (η ^ s)⁻¹) = ((algebraMap F L ((-1) ^ (minpoly F α).natDegree *
        (minpoly F α).coeff 0 * (η ^ s)⁻¹) : L) : E) := by
    rw [IsScalarTower.algebraMap_apply F L E]
    rfl
  rw [h1]
  have h2 : algebraMap F L ((-1) ^ (minpoly F α).natDegree * (minpoly F α).coeff 0 *
      (η ^ s)⁻¹) = αL ^ (minpoly F α).natDegree := by
    simp only [map_mul, map_pow, map_neg, map_one, map_inv₀]
    rw [hcoeff]
    have hneg : (-1 : L) ^ (minpoly F α).natDegree * (-1) ^ (minpoly F α).natDegree = 1 := by
      rw [← mul_pow]
      simp
    calc (-1) ^ (minpoly F α).natDegree *
          ((-1) ^ (minpoly F α).natDegree *
            (αL ^ (minpoly F α).natDegree * (algebraMap F L η) ^ s)) *
          ((algebraMap F L η) ^ s)⁻¹
        = ((-1) ^ (minpoly F α).natDegree * (-1) ^ (minpoly F α).natDegree) *
            (αL ^ (minpoly F α).natDegree *
              ((algebraMap F L η) ^ s * ((algebraMap F L η) ^ s)⁻¹)) := by ring
      _ = αL ^ (minpoly F α).natDegree := by
          rw [hneg, mul_inv_cancel₀ hηLne, mul_one, one_mul]
  rw [h2]
  rfl

/-- **Lemma D1.** `[F⟮α⟯ : F]` is the least `t > 0` with `a^t` an
`N`-th power in `F` (the order of `[a]` in `Fˣ/(Fˣ)ᴺ`). -/
theorem finrank_adjoin_radical {F E : Type*} [Field F] [Field E] [Algebra F E]
    {α : E} (hα : IsIntegral F α) {N : ℕ} {a : F}
    (hαN : α ^ N = algebraMap F E a) (hN : 0 < N) (ha : a ≠ 0)
    (η : F) (hη : IsPrimitiveRoot η N) :
    Module.finrank F (IntermediateField.adjoin F {α}) =
      sInf {t : ℕ | 0 < t ∧ ∃ x : F, x ^ N = a ^ t} := by
  classical
  set d := (minpoly F α).natDegree with hddef
  have hdmem : d ∈ {t : ℕ | 0 < t ∧ ∃ x : F, x ^ N = a ^ t} := by
    refine ⟨minpoly.natDegree_pos hα, ?_⟩
    obtain ⟨x, hx⟩ := exists_algebraMap_eq_pow_minpoly hα hαN hN ha η hη
    refine ⟨x, ?_⟩
    apply FaithfulSMul.algebraMap_injective F E
    rw [map_pow, hx, ← pow_mul, mul_comm, pow_mul, hαN, ← map_pow]
  rw [IntermediateField.adjoin.finrank hα, ← hddef]
  apply le_antisymm
  · apply le_csInf ⟨d, hdmem⟩
    intro t ht
    obtain ⟨htpos, x, hx⟩ := ht
    obtain ⟨y, hy⟩ := exists_algebraMap_eq_pow_of_exists_pow hαN ha hN η hη ⟨x, hx⟩
    have hdvd : minpoly F α ∣ X ^ t - C y := by
      apply minpoly.dvd F α
      rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, hy, sub_self]
    have hle := Polynomial.natDegree_le_of_dvd hdvd
      (Polynomial.monic_X_pow_sub_C y htpos.ne').ne_zero
    rwa [Polynomial.natDegree_X_pow_sub_C] at hle
  · exact Nat.sInf_le hdmem

end ProofGen.Erdos479
