module

public import ProofGen.Erdos479.Phase62Injectivity

/-!
# Erdős Problem 479: Phase 63 — G5 Infrastructure (Bézout Compositum)

Prime-power decomposition infrastructure for the degree closed
form (Phase 46 audit §4.4): if `gcd` of exponents `e i` is `1`
(Bézout), then `F⟮α,β⟯` is the compositum (sup) of the prime-power
steps `F⟮α^(e i), β^(e i)⟯`; with pairwise coprime step degrees,
`[F⟮α,β⟯ : F] = ∏ d i` by iterated linear disjointness
(`LinearDisjoint.finrank_sup` + `of_finrank_coprime`). The pairing
count computing each `d i` (G5 proper) and the 2-part (G7–G8)
remain open. No infinitude claim.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-- Coprime-degree compositum: finrank of a finite sup of
subfields with pairwise coprime finranks is the product. -/
theorem finrank_sup_finset_eq_prod {F E : Type*} [Field F] [Field E] [Algebra F E]
    {ι : Type*} (s : Finset ι) (L : ι → IntermediateField F E) (d : ι → ℕ)
    (hd : ∀ i ∈ s, Module.finrank F (L i) = d i)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (d i) (d j)) :
    Module.finrank F ↥(s.sup L) = ∏ i ∈ s, d i := by
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sup_empty, Finset.prod_empty]
    exact (IntermediateField.botEquiv F E).toLinearEquiv.finrank_eq.trans
      (Module.finrank_self F)
  | insert a s has ih =>
    rw [Finset.sup_insert, Finset.prod_insert has]
    have ih' := ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi)
        j (Finset.mem_insert_of_mem hj) hij)
    have hdisj : IntermediateField.LinearDisjoint (L a)
        (s.sup L : IntermediateField F E) := by
      apply IntermediateField.LinearDisjoint.of_finrank_coprime
      rw [hd a (Finset.mem_insert_self a s), ih']
      exact (Nat.coprime_prod_left_iff.mpr (fun i hi =>
        hcop i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a s)
          (fun h => has (h ▸ hi)))).symm
    rw [hdisj.finrank_sup, hd a (Finset.mem_insert_self a s), ih']

/-- Bézout compositum: `F⟮α,β⟯` is the sup of the power steps when
the exponents `e i` have a Bézout combination `1`. -/
theorem adjoin_pair_eq_sup_pow {F E : Type*} [Field F] [Field E] [Algebra F E]
    {α β : E} (hα0 : α ≠ 0) (hβ0 : β ≠ 0) {ι : Type*} {s : Finset ι} {e : ι → ℕ}
    (hbez : ∃ u : ι → ℤ, ∑ i ∈ s, u i * (e i : ℤ) = 1) :
    IntermediateField.adjoin F {α, β} =
      s.sup (fun i => IntermediateField.adjoin F {α ^ (e i), β ^ (e i)}) := by
  obtain ⟨u, hu⟩ := hbez
  have prod_zpow_aux : ∀ {γ : E} (hγ : γ ≠ 0) (f : ι → ℤ),
      ∏ i ∈ s, γ ^ (f i) = γ ^ (∑ i ∈ s, f i) := by
    intro γ hγ f
    clear hu
    induction s using Finset.induction with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has, ih, zpow_add₀ hγ]
  have hαeq : α = ∏ i ∈ s, (α ^ (e i)) ^ (u i) := by
    have h1 : ∏ i ∈ s, (α ^ (e i)) ^ (u i) = α ^ (∑ i ∈ s, u i * (e i : ℤ)) := by
      rw [← prod_zpow_aux hα0 (fun i => u i * (e i : ℤ))]
      apply Finset.prod_congr rfl
      intro i _
      rw [← zpow_natCast, ← zpow_mul, mul_comm]
    rw [hu, zpow_one] at h1
    exact h1.symm
  have hβeq : β = ∏ i ∈ s, (β ^ (e i)) ^ (u i) := by
    have h1 : ∏ i ∈ s, (β ^ (e i)) ^ (u i) = β ^ (∑ i ∈ s, u i * (e i : ℤ)) := by
      rw [← prod_zpow_aux hβ0 (fun i => u i * (e i : ℤ))]
      apply Finset.prod_congr rfl
      intro i _
      rw [← zpow_natCast, ← zpow_mul, mul_comm]
    rw [hu, zpow_one] at h1
    exact h1.symm
  have hprod_mem : ∀ {t : Finset ι} {f : ι → E} {S : IntermediateField F E},
      (∀ i ∈ t, f i ∈ S) → ∏ i ∈ t, f i ∈ S := by
    intro t f S hf
    induction t using Finset.induction with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.prod_insert hat]
      exact mul_mem (hf a (Finset.mem_insert_self a t))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hmem : ∀ (γ : E), γ = ∏ i ∈ s, (γ ^ (e i)) ^ (u i) →
        γ ∈ s.sup (fun i => IntermediateField.adjoin F {γ ^ (e i), β ^ (e i)}) := by
      intro γ hγ
      have hprod : (∏ i ∈ s, (γ ^ (e i)) ^ (u i)) ∈
          s.sup (fun i => IntermediateField.adjoin F {γ ^ (e i), β ^ (e i)}) := by
        apply hprod_mem
        intro i hi
        apply zpow_mem
        exact SetLike.le_def.mp (Finset.le_sup hi)
          (IntermediateField.subset_adjoin F _ (by simp))
      rwa [← hγ] at hprod
    have hmemβ : ∀ (γ : E), γ = ∏ i ∈ s, (γ ^ (e i)) ^ (u i) →
        γ ∈ s.sup (fun i => IntermediateField.adjoin F {α ^ (e i), γ ^ (e i)}) := by
      intro γ hγ
      have hprod : (∏ i ∈ s, (γ ^ (e i)) ^ (u i)) ∈
          s.sup (fun i => IntermediateField.adjoin F {α ^ (e i), γ ^ (e i)}) := by
        apply hprod_mem
        intro i hi
        apply zpow_mem
        exact SetLike.le_def.mp (Finset.le_sup hi)
          (IntermediateField.subset_adjoin F _ (by simp))
      rwa [← hγ] at hprod
    rcases hx with hx | hx
    · rw [hx]
      exact hmem α hαeq
    · rw [hx]
      exact hmemβ β hβeq
  · apply Finset.sup_le
    intro i _
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx
    · rw [hx]
      exact pow_mem (IntermediateField.subset_adjoin F _
        (show α ∈ ({α, β} : Set E) by simp)) (e i)
    · rw [hx]
      exact pow_mem (IntermediateField.subset_adjoin F _
        (show β ∈ ({α, β} : Set E) by simp)) (e i)

/-- Combined: with Bézout exponents and pairwise coprime step
degrees, `[F⟮α,β⟯ : F]` is the product of the step degrees. -/
theorem finrank_adjoin_pair_eq_prod {F E : Type*} [Field F] [Field E] [Algebra F E]
    {α β : E} (hα0 : α ≠ 0) (hβ0 : β ≠ 0) {s : Finset ℕ} {e d : ℕ → ℕ}
    (hbez : ∃ u : ℕ → ℤ, ∑ i ∈ s, u i * (e i : ℤ) = 1)
    (hd : ∀ i ∈ s,
      Module.finrank F (IntermediateField.adjoin F {α ^ (e i), β ^ (e i)}) = d i)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (d i) (d j)) :
    Module.finrank F (IntermediateField.adjoin F {α, β}) = ∏ i ∈ s, d i := by
  rw [adjoin_pair_eq_sup_pow hα0 hβ0 hbez]
  exact finrank_sup_finset_eq_prod s _ d hd hcop

end ProofGen.Erdos479
