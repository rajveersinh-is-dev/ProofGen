module

public import ProofGen.Erdos479.Phase63Pairing

/-!
# Erdős Problem 479: Phase 64 — G5 Descent (Dependence over F(α))

Hard direction of the prime pairing count (Phase 46 audit §4.4):
if `[F⟮α⟯:F] = q` (odd prime `q`, `α^q = a₁`, `ζq ∈ F`) and
`a₂` becomes a `q`-th power in `F⟮α⟯`, then `[a₂]` lies in the
`𝔽_q`-span of `[a₁]` in `Fˣ/(Fˣ)^q`: `a₂ = c^q · a₁^i`. Proof:
the Galois automorphism `σ(α) = ζq·α` (via `PowerBasis.lift`)
satisfies `σ(y) = ζq^i·y` for `y^q = a₂`; comparing power-basis
coefficients forces `y = c·α^i`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-- **Descent:** if `a₂` is a `q`-th power in `F⟮α⟯` (with
`[F⟮α⟯:F] = q`), then `a₂ = c^q · a₁^i` in `F`. -/
theorem exists_pow_eq_mul_pow_of_mem_adjoin {F E : Type*} [Field F] [Field E]
    [Algebra F E] {q : ℕ} (hq : q.Prime) {a1 a2 : F} (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0)
    (η : F) (hη : IsPrimitiveRoot η q)
    {α : E} (hαint : IsIntegral F α) (hαN : α ^ q = algebraMap F E a1)
    (hdeg : (minpoly F α).natDegree = q)
    {y : IntermediateField.adjoin F {α}}
    (hy : y ^ q = algebraMap F (IntermediateField.adjoin F {α}) a2) :
    ∃ i : ℕ, i < q ∧ ∃ c : F, a2 = c ^ q * a1 ^ i := by
  classical
  haveI : NeZero q := ⟨hq.pos.ne'⟩
  let αE : IntermediateField.adjoin F {α} :=
    ⟨α, IntermediateField.subset_adjoin F {α} (Set.mem_singleton α)⟩
  haveI : FiniteDimensional F (IntermediateField.adjoin F {α}) :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hαint)
  have hαEint : IsIntegral F αE := IsIntegral.of_finite F αE
  have hηE : IsPrimitiveRoot (algebraMap F (IntermediateField.adjoin F {α}) η) q :=
    hη.map_of_injective (FaithfulSMul.algebraMap_injective F (IntermediateField.adjoin F {α}))
  have hαEpow : αE ^ q = algebraMap F (IntermediateField.adjoin F {α}) a1 := by
    apply Subtype.ext
    show α ^ q = algebraMap F E a1
    exact hαN
  have hy' : y ^ q = algebraMap F (IntermediateField.adjoin F {α}) a2 := hy
  have hfin : Module.finrank F (IntermediateField.adjoin F {α}) = q := by
    rw [IntermediateField.adjoin.finrank hαint, hdeg]
  have hαEdeg : (minpoly F αE).natDegree = q := by
    have hadjtop : IntermediateField.adjoin F {αE} = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : (z : E) ∈ Algebra.adjoin F {α} := by
        have h2 : (z : E) ∈ (IntermediateField.adjoin F {α}).toSubalgebra :=
          (IntermediateField.mem_toSubalgebra _ _).mpr z.2
        rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
          (fun w hw => by
            rw [Set.mem_singleton_iff] at hw
            rw [hw]
            exact hαint.isAlgebraic)] at h2
      have key : ∀ w ∈ Algebra.adjoin F {α},
          ∃ v ∈ Algebra.adjoin F {αE}, (v : E) = w := by
        intro w hw
        induction hw using Algebra.adjoin_induction with
        | mem w hw =>
          rw [Set.mem_singleton_iff] at hw
          exact ⟨αE, Algebra.subset_adjoin (Set.mem_singleton _), by
            cases hw
            rfl⟩
        | algebraMap r =>
          exact ⟨algebraMap F (IntermediateField.adjoin F {α}) r, Subalgebra.algebraMap_mem _ r, by
            simp [IsScalarTower.algebraMap_apply]⟩
        | add x y _ _ ihx ihy =>
          obtain ⟨vx, hvx, hx⟩ := ihx
          obtain ⟨vy, hvy, hy⟩ := ihy
          exact ⟨vx + vy, add_mem hvx hvy, by simp [hx, hy]⟩
        | mul x y _ _ ihx ihy =>
          obtain ⟨vx, hvx, hx⟩ := ihx
          obtain ⟨vy, hvy, hy⟩ := ihy
          exact ⟨vx * vy, mul_mem hvx hvy, by simp [hx, hy]⟩
      obtain ⟨v, hv, hvz⟩ := key _ hz
      have hvz' : v = z := Subtype.ext hvz
      rw [← hvz']
      rw [← IntermediateField.mem_toSubalgebra]
      show v ∈ (IntermediateField.adjoin F {αE}).toSubalgebra
      rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun w hw => by
        rw [Set.mem_singleton_iff] at hw
        rw [hw]
        exact hαEint.isAlgebraic)]
      exact hv
    have h3 : Module.finrank F (IntermediateField.adjoin F {αE}) =
        (minpoly F αE).natDegree :=
      IntermediateField.adjoin.finrank hαEint
    rw [hadjtop, IntermediateField.finrank_top', hfin] at h3
    exact h3.symm
  have hminEeq : minpoly F αE = X ^ q - C a1 := by
    apply Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff
    · apply minpoly.dvd F αE
      rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, hαEpow, sub_self]
    · rw [Polynomial.natDegree_X_pow_sub_C, hαEdeg]
    · rw [(minpoly.monic hαEint).leadingCoeff,
        (Polynomial.monic_X_pow_sub_C _ hq.pos.ne').leadingCoeff]
  have hroot : Polynomial.aeval (algebraMap F (IntermediateField.adjoin F {α}) η * αE) (minpoly F αE) = 0 := by
    rw [hminEeq]
    simp [mul_pow, hηE.pow_eq_one, hαEpow]
  let pb := IntermediateField.adjoin.powerBasis hαint
  have hpbgen : pb.gen = αE := by
    apply Subtype.ext
    show ((IntermediateField.adjoin.powerBasis hαint).gen : E) = α
    simp
  have hdim : pb.dim = q := by
    rw [← pb.finrank]
    exact hfin
  let σ : (IntermediateField.adjoin F {α}) →ₐ[F] (IntermediateField.adjoin F {α}) := pb.lift (algebraMap F (IntermediateField.adjoin F {α}) η * pb.gen)
    (by rw [hpbgen]; exact hroot)
  have hσgen : σ pb.gen = algebraMap F (IntermediateField.adjoin F {α}) η * pb.gen :=
    pb.lift_gen _ _
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hq.pos.ne'] at hy'
    exact ha2 ((FaithfulSMul.algebraMap_injective F (IntermediateField.adjoin F {α})) (by
      rw [← hy', map_zero]))
  have hσy_pow : (σ y / y) ^ q = 1 := by
    have hs1 : (σ y) ^ q = y ^ q := by
      rw [← map_pow, hy', AlgHom.commutes, ← hy']
    rw [div_pow, hs1]
    exact div_self (pow_ne_zero q hy0)
  obtain ⟨i, hiq, hi⟩ := hηE.eq_pow_of_pow_eq_one hσy_pow
  have hσy : σ y = algebraMap F (IntermediateField.adjoin F {α}) (η ^ i) * y := by
    rw [map_pow, hi]
    exact (div_mul_cancel₀ (σ y) hy0).symm
  have hsum : σ y = ∑ k : Fin pb.dim,
      (pb.basis.repr y k * η ^ (k : ℕ)) • pb.basis k := by
    conv_lhs => rw [← pb.basis.sum_repr y]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [PowerBasis.basis_eq_pow, map_smul, map_pow, hσgen]
    simp only [smul_pow, Algebra.smul_def, map_pow, smul_smul, map_mul]
    ring
  have hrepr : ∀ j : Fin pb.dim,
      pb.basis.repr (σ y) j = η ^ (j : ℕ) * pb.basis.repr y j := by
    intro j
    rw [hsum]
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl, mul_one, mul_comm]
    · intro b _ hb
      rw [if_neg hb, mul_zero]
    · simp
  have hcoeff : ∀ j : Fin pb.dim, η ^ (j : ℕ) * pb.basis.repr y j =
      η ^ i * pb.basis.repr y j := by
    intro j
    have e1 := congrArg (fun z => pb.basis.repr z j) hσy
    rw [hrepr j] at e1
    rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul] at e1
    exact e1
  have hvanish : ∀ j : Fin pb.dim, (j : ℕ) ≠ i → pb.basis.repr y j = 0 := by
    intro j hj
    by_contra hne
    have hηji : η ^ (j : ℕ) = η ^ i := by
      have h0 : (η ^ (j : ℕ) - η ^ i) * pb.basis.repr y j = 0 := by
        rw [sub_mul, hcoeff j, sub_self]
      rcases mul_eq_zero.mp h0 with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hne
    have hjq : (j : ℕ) < q := hdim ▸ j.2
    exact hj (hη.pow_inj hjq hiq hηji)
  have hy_eq : y = pb.basis.repr y ⟨i, by rw [hdim]; exact hiq⟩ •
      pb.gen ^ i := by
    conv_lhs => rw [← pb.basis.sum_repr y]
    rw [Finset.sum_eq_single ⟨i, by rw [hdim]; exact hiq⟩]
    · rw [PowerBasis.basis_eq_pow]
    · intro j _ hjne
      rw [hvanish j (fun h => hjne (Fin.ext h))]
      simp
    · simp
  refine ⟨i, hiq, pb.basis.repr y ⟨i, by rw [hdim]; exact hiq⟩, ?_⟩
  apply FaithfulSMul.algebraMap_injective F (IntermediateField.adjoin F {α})
  calc algebraMap F (IntermediateField.adjoin F {α}) a2
      = y ^ q := hy'.symm
    _ = (pb.basis.repr y ⟨i, by rw [hdim]; exact hiq⟩ • pb.gen ^ i) ^ q := by
        nth_rewrite 1 [hy_eq]
        rfl
    _ = (algebraMap F (IntermediateField.adjoin F {α})
          (pb.basis.repr y ⟨i, by rw [hdim]; exact hiq⟩)) ^ q *
          (algebraMap F (IntermediateField.adjoin F {α}) a1) ^ i := by
        rw [hpbgen, smul_pow, Algebra.smul_def, ← hαEpow, ← pow_mul, mul_comm i q,
          pow_mul, map_pow]
    _ = algebraMap F (IntermediateField.adjoin F {α})
          (pb.basis.repr y ⟨i, by rw [hdim]; exact hiq⟩ ^ q * a1 ^ i) := by
        simp [map_mul, map_pow]

end ProofGen.Erdos479
