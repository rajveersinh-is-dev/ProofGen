import ProofGen.MiraAlbanes.Defs
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Prod

/-!
# Lemma 2: Master Tensor-Derivative Identity

We first prove the principal-minor expansion:
```
det (diagonal d + A) = ∑ S : Finset ι, (∏ i ∈ Sᶜ, d i) * det (A[S])
```
and then deduce Lemma 2:
```
((M!)⁻¹)^n • F_{M, (M-1, ..., M-1)}(W, K)
  = (M⁻¹)^n • ∑ u : Fin n → Fin M, det (diag(X) + (H_u).map C).
```
-/

noncomputable section

namespace ProofGen.MiraAlbanes

open scoped Matrix Kronecker BigOperators
open Matrix MvPolynomial

/-- **Principal-minor expansion** of `det (diagonal d + A)`. -/
theorem det_diagonal_add {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (d : ι → R) (A : Matrix ι ι R) :
    (Matrix.diagonal d + A).det =
      ∑ S : Finset ι, (∏ i ∈ Sᶜ, d i) *
        (A.submatrix (Subtype.val : S → ι) Subtype.val).det := by
  classical
  rw [Matrix.det_apply]
  have hexpand : ∀ σ : Equiv.Perm ι,
      (∏ i : ι, (Matrix.diagonal d + A) (σ i) i) =
        ∑ S : Finset ι,
          (∏ i ∈ Sᶜ, Matrix.diagonal d (σ i) i) * (∏ i ∈ S, A (σ i) i) := by
    intro σ
    have h1 : ∀ i : ι, (Matrix.diagonal d + A) (σ i) i =
        A (σ i) i + Matrix.diagonal d (σ i) i := fun i => by
      simp [Matrix.add_apply, add_comm]
    simp_rw [h1]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_comm, Finset.compl_eq_univ_sdiff]
  simp_rw [hexpand]
  have hsmul : ∀ (σ : Equiv.Perm ι) (x : R), Equiv.Perm.sign σ • x = (Equiv.Perm.sign σ : R) * x :=
    fun σ x => by rw [Units.smul_def, zsmul_eq_mul]
  simp_rw [hsmul]
  have hswap :
      (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : R) *
        ∑ S : Finset ι, (∏ i ∈ Sᶜ, Matrix.diagonal d (σ i) i) * ∏ i ∈ S, A (σ i) i) =
      ∑ S : Finset ι, ∑ σ : Equiv.Perm ι,
        (Equiv.Perm.sign σ : R) * ((∏ i ∈ Sᶜ, Matrix.diagonal d (σ i) i) * ∏ i ∈ S, A (σ i) i) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hkill : ∀ σ : Equiv.Perm ι,
      (∏ i ∈ Sᶜ, Matrix.diagonal d (σ i) i) =
        if ∀ i, i ∉ S → σ i = i then ∏ i ∈ Sᶜ, d i else 0 := by
    intro σ
    split_ifs with h
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hi' : σ i = i := h i (Finset.mem_compl.mp hi)
      rw [Matrix.diagonal_apply, ite_eq_left hi', hi']
    · push Not at h
      obtain ⟨i, hi, hne⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_compl.mpr hi)
        (by rw [Matrix.diagonal_apply, ite_eq_right hne])
  simp_rw [hkill]
  have hinner :
      (∑ σ : Equiv.Perm ι,
        (Equiv.Perm.sign σ : R) *
          ((if ∀ i, i ∉ S → σ i = i then ∏ i ∈ Sᶜ, d i else 0) *
            ∏ i ∈ S, A (σ i) i)) =
      (∏ i ∈ Sᶜ, d i) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι => ∀ i, i ∉ S → σ i = i),
          (Equiv.Perm.sign σ : R) * ∏ i ∈ S, A (σ i) i := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> ring
  rw [hinner]
  congr 1
  rw [Matrix.det_apply]
  have hpres : ∀ (σ : Equiv.Perm ι), (∀ i, i ∉ S → σ i = i) →
      ∀ i, σ i ∈ S ↔ i ∈ S := by
    intro σ hfix i
    constructor
    · intro hi
      by_contra hns
      have heq : σ i = i := hfix i hns
      exact hns (heq ▸ hi)
    · intro hi
      by_contra hns
      have heq : σ (σ i) = σ i := hfix (σ i) hns
      have hi_eq : σ i = i := σ.injective heq
      exact hns (hi_eq.symm ▸ hi)
  refine Finset.sum_bij
    (fun σ hσ => σ.subtypePerm (hpres σ (Finset.mem_filter.mp hσ).2))
    (fun _ _ => Finset.mem_univ _)
    (by
      intro σ₁ hσ₁ σ₂ hσ₂ h
      ext i
      by_cases hi : i ∈ S
      · have := Equiv.Perm.ext_iff.mp h ⟨i, hi⟩
        simpa [Equiv.Perm.subtypePerm_apply] using this
      · rw [(Finset.mem_filter.mp hσ₁).2 i hi, (Finset.mem_filter.mp hσ₂).2 i hi])
    (by
      intro τ _
      refine ⟨Equiv.Perm.ofSubtype τ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi
        exact Equiv.Perm.ofSubtype_apply_of_not_mem τ hi
      · ext ⟨i, hi⟩
        change (Equiv.Perm.ofSubtype τ i) = (τ ⟨i, hi⟩).1
        exact Equiv.Perm.ofSubtype_apply_of_mem τ hi)
    (by
      intro σ hσ
      have hfix : ∀ i, i ∉ S → σ i = i := (Finset.mem_filter.mp hσ).2
      have hsub : Equiv.Perm.ofSubtype (σ.subtypePerm (hpres σ hfix)) = σ := by
        ext i
        by_cases hi : i ∈ S
        · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hi]
          rfl
        · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi, hfix i hi]
      have hsign : Equiv.Perm.sign (σ.subtypePerm (hpres σ hfix)) = Equiv.Perm.sign σ := by
        have h := Equiv.Perm.sign_ofSubtype (σ.subtypePerm (hpres σ hfix))
        rw [hsub] at h
        exact h.symm
      rw [Units.smul_def, zsmul_eq_mul, hsign]
      congr 1
      rw [← Finset.prod_coe_sort S (fun i => A (σ i) i)]
      rfl)

/-- `multiPDerivAux` preserves addition. -/
lemma multiPDerivAux_add {n : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin n → ℕ) (js : List (Fin n)) (p q : MvPolynomial (Fin n) R) :
    multiPDerivAux α js (p + q) = multiPDerivAux α js p + multiPDerivAux α js q := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [multiPDerivAux, ih, iterPDeriv_add]

/-- `multiPDerivAux` commutes with finite sums. -/
lemma multiPDerivAux_sum {n : ℕ} {R ι : Type*} [CommSemiring R]
    (α : Fin n → ℕ) (js : List (Fin n)) (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    multiPDerivAux α js (∑ i ∈ s, f i) = ∑ i ∈ s, multiPDerivAux α js (f i) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [multiPDerivAux, ih, iterPDeriv_sum]

/-- `multiPDerivAux` commutes with scalar multiplication by constants. -/
lemma multiPDerivAux_mul_C {n : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin n → ℕ) (js : List (Fin n)) (p : MvPolynomial (Fin n) R) (c : R) :
    multiPDerivAux α js (p * C c) = multiPDerivAux α js p * C c := by
  have : ∀ q : MvPolynomial (Fin n) R, q * C c = C c * q := fun q => mul_comm _ _
  simp_rw [this]
  induction js with
  | nil => rfl
  | cons j js ih => simp [multiPDerivAux, ih, iterPDeriv_C_mul]

/-- `multiPDerivAux` commutes with `iterPDeriv` in a variable not in the list. -/
lemma iterPDeriv_mul_of_not_in {n : ℕ} {R : Type*} [CommSemiring R]
    (j : Fin n) (k : ℕ) (m : ℕ) (q : MvPolynomial (Fin n) R)
    (hq : MvPolynomial.pderiv j q = 0) :
    iterPDeriv j k ((X j : MvPolynomial (Fin n) R) ^ m * q) =
      iterPDeriv j k ((X j : MvPolynomial (Fin n) R) ^ m) * q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterPDeriv, ih, MvPolynomial.pderiv_mul, hq, mul_zero, add_zero]

/-- If `pderiv i (f j) = 0` for all `j ∈ s`, then `pderiv i (∏ j ∈ s, f j) = 0`. -/
lemma pderiv_prod_eq_zero {σ R ι : Type*} [DecidableEq σ] [CommSemiring R]
    (i : σ) (s : Finset ι) (f : ι → MvPolynomial σ R)
    (hf : ∀ j ∈ s, MvPolynomial.pderiv i (f j) = 0) :
    MvPolynomial.pderiv i (∏ j ∈ s, f j) = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, MvPolynomial.pderiv_mul,
      hf a (Finset.mem_cons_self a s),
      ih (fun j hj => hf j (Finset.mem_cons_of_mem hj))]
    simp

/-- Derivative of a monomial `∏ j, X j ^ e j` under `multiPDerivAux`. -/
lemma multiPDerivAux_prod_X_pow {n : ℕ} {R : Type*} [CommSemiring R]
    (α e : Fin n → ℕ) (js : List (Fin n)) (hnd : js.Nodup) :
    multiPDerivAux α js (∏ j : Fin n, (X j : MvPolynomial (Fin n) R) ^ e j) =
      (∏ j ∈ js.toFinset, C ((e j).descFactorial (α j) : R) * (X j : MvPolynomial (Fin n) R) ^ (e j - α j)) *
      (∏ j ∈ Finset.univ \ js.toFinset, (X j : MvPolynomial (Fin n) R) ^ e j) := by
  induction js with
  | nil => simp [multiPDerivAux]
  | cons i js ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hi_not_mem, hnd_js⟩
    simp only [multiPDerivAux]
    rw [ih hnd_js]
    have hi_notin : i ∉ js.toFinset := by simpa using hi_not_mem
    have hi_in_diff : i ∈ Finset.univ \ js.toFinset :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_notin⟩
    rw [← Finset.mul_prod_erase (Finset.univ \ js.toFinset) _ hi_in_diff]
    have hconst : MvPolynomial.pderiv i
        ((∏ j ∈ js.toFinset, C ((e j).descFactorial (α j) : R) * (X j : MvPolynomial (Fin n) R) ^ (e j - α j)) *
          ∏ j ∈ (Finset.univ \ js.toFinset).erase i, (X j : MvPolynomial (Fin n) R) ^ e j) = 0 := by
      rw [MvPolynomial.pderiv_mul]
      have h1 : MvPolynomial.pderiv i
          (∏ j ∈ js.toFinset, C ((e j).descFactorial (α j) : R) * (X j : MvPolynomial (Fin n) R) ^ (e j - α j)) = 0 :=
        pderiv_prod_eq_zero i _ _ fun j hj => by
          have hne : i ≠ j := fun h => hi_notin (h ▸ hj)
          rw [MvPolynomial.pderiv_C_mul, pderiv_X_pow_of_ne' hne, mul_zero]
      have h2 : MvPolynomial.pderiv i
          (∏ j ∈ (Finset.univ \ js.toFinset).erase i, (X j : MvPolynomial (Fin n) R) ^ e j) = 0 :=
        pderiv_prod_eq_zero i _ _ fun j hj => by
          have hne : i ≠ j := ((Finset.mem_erase.mp hj).1).symm
          exact pderiv_X_pow_of_ne' hne _
      rw [h1, h2, zero_mul, mul_zero, add_zero]
    have hrearr :
        (∏ j ∈ js.toFinset, C ((e j).descFactorial (α j) : R) * (X j : MvPolynomial (Fin n) R) ^ (e j - α j)) *
          ((X i : MvPolynomial (Fin n) R) ^ e i *
            ∏ j ∈ (Finset.univ \ js.toFinset).erase i, (X j : MvPolynomial (Fin n) R) ^ e j) =
        (X i : MvPolynomial (Fin n) R) ^ e i *
          ((∏ j ∈ js.toFinset, C ((e j).descFactorial (α j) : R) * (X j : MvPolynomial (Fin n) R) ^ (e j - α j)) *
            ∏ j ∈ (Finset.univ \ js.toFinset).erase i, (X j : MvPolynomial (Fin n) R) ^ e j) := by ring
    rw [hrearr, iterPDeriv_mul_of_not_in i (α i) (e i) _ hconst, iterPDeriv_X_pow]
    have hset1 : (i :: js).toFinset = insert i js.toFinset := by simp
    have hset2 : Finset.univ \ insert i js.toFinset = (Finset.univ \ js.toFinset).erase i := by
      ext j; simp
    rw [hset1, hset2, Finset.prod_insert hi_notin]
    ring

/-- Derivative of a full monomial `∏ j, X j ^ e j` under `multiPDeriv α`. -/
lemma multiPDeriv_prod_X_pow {n : ℕ} {R : Type*} [CommSemiring R]
    (α e : Fin n → ℕ) :
    multiPDeriv α (∏ j : Fin n, (X j : MvPolynomial (Fin n) R) ^ e j) =
      C (∏ j : Fin n, ((e j).descFactorial (α j) : R)) *
        ∏ j : Fin n, (X j : MvPolynomial (Fin n) R) ^ (e j - α j) := by
  unfold multiPDeriv
  rw [multiPDerivAux_prod_X_pow α e (List.finRange n) (List.nodup_finRange n)]
  have hfin : (List.finRange n).toFinset = Finset.univ := by
    ext j; simp
  rw [hfin, Finset.sdiff_self, Finset.prod_empty, mul_one, Finset.prod_mul_distrib, map_prod]

/-- `multiPDeriv` commutes with finite sums. -/
lemma multiPDeriv_sum {n : ℕ} {R ι : Type*} [CommSemiring R]
    (α : Fin n → ℕ) (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    multiPDeriv α (∑ i ∈ s, f i) = ∑ i ∈ s, multiPDeriv α (f i) :=
  multiPDerivAux_sum α (List.finRange n) s f

/-- `multiPDeriv` commutes with right multiplication by constants. -/
lemma multiPDeriv_mul_C {n : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin n → ℕ) (p : MvPolynomial (Fin n) R) (c : R) :
    multiPDeriv α (p * C c) = multiPDeriv α p * C c :=
  multiPDerivAux_mul_C α (List.finRange n) p c

/-- For `S : Finset (Fin n × Fin M)`, the slice `S_j = {r : Fin M | (j, r) ∈ S}`. -/
def sliceFinset {n M : ℕ} (S : Finset (Fin n × Fin M)) (j : Fin n) : Finset (Fin M) :=
  Finset.univ.filter fun r => (j, r) ∈ S

/-- **Master product decomposition**:
`∏ p ∈ Sᶜ, X p.1 = ∏ j, X j ^ (M - (sliceFinset S j).card)`. -/
lemma prod_compl_X_eq_prod_slice {n M : ℕ} (S : Finset (Fin n × Fin M)) :
    (∏ p ∈ Sᶜ, (MvPolynomial.X p.1 : MvPolynomial (Fin n) ℂ)) =
      ∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℂ) ^ (M - (sliceFinset S j).card) := by
  have h1 : (∏ p ∈ Sᶜ, (MvPolynomial.X p.1 : MvPolynomial (Fin n) ℂ)) =
      ∏ j : Fin n, ∏ r ∈ (sliceFinset S j)ᶜ, (MvPolynomial.X j : MvPolynomial (Fin n) ℂ) := by
    rw [show (∏ j : Fin n, ∏ r ∈ (sliceFinset S j)ᶜ, (MvPolynomial.X j : MvPolynomial (Fin n) ℂ)) =
        ∏ p ∈ (Finset.univ : Finset (Fin n)).sigma (fun j => (sliceFinset S j)ᶜ),
          (MvPolynomial.X p.1 : MvPolynomial (Fin n) ℂ) from
      (Finset.prod_sigma (Finset.univ : Finset (Fin n)) (fun j => (sliceFinset S j)ᶜ)
        (fun p => (MvPolynomial.X p.1 : MvPolynomial (Fin n) ℂ))).symm]
    refine Finset.prod_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨j, r⟩ hp
      simp [sliceFinset, Finset.mem_sigma, Finset.mem_compl] at hp ⊢
      exact hp
    · intro ⟨j₁, r₁⟩ _ ⟨j₂, r₂⟩ _ h
      exact Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    · intro ⟨j, r⟩ hp
      refine ⟨(j, r), ?_, rfl⟩
      simp [sliceFinset, Finset.mem_sigma, Finset.mem_compl] at hp ⊢
      exact hp
    · intro _ _; rfl
  rw [h1]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_const, Finset.card_compl, Fintype.card_fin]

/-- For a subset `J : Finset (Fin n)` and a function `v : J → Fin M`, the graph subset
`{(j, v j) | j ∈ J} ⊆ Fin n × Fin M`. -/
def graphFinset {n M : ℕ} (J : Finset (Fin n)) (v : J → Fin M) : Finset (Fin n × Fin M) :=
  J.attach.image fun j => (j.1, v j)

lemma mem_graphFinset_iff {n M : ℕ} (J : Finset (Fin n)) (v : J → Fin M) (j : Fin n) (r : Fin M) :
    (j, r) ∈ graphFinset J v ↔ ∃ hj : j ∈ J, v ⟨j, hj⟩ = r := by
  simp only [graphFinset, Finset.mem_image, Finset.mem_attach, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨j', hj'⟩, rfl, rfl⟩
    exact ⟨hj', rfl⟩
  · rintro ⟨hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl, rfl⟩

lemma sliceFinset_graphFinset_of_mem {n M : ℕ} {J : Finset (Fin n)} (v : J → Fin M)
    {j : Fin n} (hj : j ∈ J) :
    sliceFinset (graphFinset J v) j = {v ⟨j, hj⟩} := by
  ext r
  simp [sliceFinset, mem_graphFinset_iff, hj, eq_comm]

lemma sliceFinset_graphFinset_of_not_mem {n M : ℕ} {J : Finset (Fin n)} (v : J → Fin M)
    {j : Fin n} (hj : j ∉ J) :
    sliceFinset (graphFinset J v) j = ∅ := by
  ext r
  simp [sliceFinset, mem_graphFinset_iff, hj]

lemma det_submatrix_graphFinset {n M : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin M) (Fin M) ℂ) (J : Finset (Fin n)) (u : Fin n → Fin M) :
    ((ofRealMat W ⊗ₖ K).submatrix
      (Subtype.val : graphFinset J (fun j => u j.1) → Fin n × Fin M) Subtype.val).det =
    ((sampledMat W K u).submatrix (Subtype.val : J → Fin n) Subtype.val).det := by
  let e : J ≃ graphFinset J (fun j => u j.1) :=
    { toFun := fun j => ⟨(j.1, u j.1), (mem_graphFinset_iff J (fun j => u j.1) j.1 (u j.1)).mpr ⟨j.2, rfl⟩⟩
      invFun := fun p => ⟨p.1.1, by
        exact ((mem_graphFinset_iff J (fun j => u j.1) p.1.1 p.1.2).mp p.2).1⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun p => by
        have hp := (mem_graphFinset_iff J (fun j => u j.1) p.1.1 p.1.2).mp p.2
        exact Subtype.ext (Prod.ext rfl hp.2) }
  rw [← Matrix.det_reindex_self e.symm]
  rfl

/-- Number of extensions of `v : J → Fin M` to `u : Fin n → Fin M` is `M ^ (n - J.card)`. -/
lemma sum_extensions_eq {n M : ℕ} (J : Finset (Fin n)) (v : J → Fin M) (c : ℂ) :
    (∑ u ∈ Finset.univ.filter (fun u : Fin n → Fin M => ∀ j : J, u j.1 = v j), c) =
      (M : ℂ) ^ (n - J.card) * c := by
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  norm_cast
  let e : {u : Fin n → Fin M // ∀ j : J, u j.1 = v j} ≃ ({j : Fin n // j ∉ J} → Fin M) :=
    { toFun := fun u j => u.1 j.1
      invFun := fun w => ⟨fun j => if hj : j ∈ J then v ⟨j, hj⟩ else w ⟨j, hj⟩, fun j => by simp [j.2]⟩
      left_inv := fun u => by
        apply Subtype.ext
        funext j
        by_cases hj : j ∈ J
        · simp [hj, (u.2 ⟨j, hj⟩).symm]
        · simp [hj]
      right_inv := fun _ => by
        funext ⟨j, hj⟩
        simp [hj] }
  have hcard : (Finset.univ.filter (fun u : Fin n → Fin M => ∀ j : J, u j.1 = v j)).card =
      Fintype.card {u : Fin n → Fin M // ∀ j : J, u j.1 = v j} := by
    rw [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_coe]

/-- Determinant of a principal submatrix depends only on the `Finset` (proof-irrelevant equality). -/
lemma det_submatrix_congr {ι R : Type*} [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) {S₁ S₂ : Finset ι} (h : S₁ = S₂) :
    (A.submatrix (Subtype.val : S₁ → ι) Subtype.val).det =
      (A.submatrix (Subtype.val : S₂ → ι) Subtype.val).det := by
  subst h; rfl

set_option maxHeartbeats 800000 in
/-- **Lemma 2 (Master Tensor-Derivative Identity)**.
For all `n : ℕ`, `M ≥ 1`, and arbitrary matrices `W` (real) and `K` (complex):
```
((M!)⁻¹)^n • F_{M, (M-1, ..., M-1)}(W, K)
  = (M⁻¹)^n • ∑ u : Fin n → Fin M, det (diag(X) + (H_u).map C).
``` -/
theorem lemma2_master_tensor_derivative {n M : ℕ} (hM : 1 ≤ M)
    (W : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin M) (Fin M) ℂ) :
    ((Nat.factorial M : ℂ)⁻¹) ^ n • liftedDeriv W K (fun _ => M - 1) =
      ((M : ℂ)⁻¹) ^ n • ∑ u : Fin n → Fin M,
        (Matrix.diagonal (fun j : Fin n => MvPolynomial.X j) +
          (sampledMat W K u).map MvPolynomial.C).det := by
  -- Step 1: Expand liftedPoly via principal minors and apply multiPDeriv
  unfold liftedDeriv liftedPoly
  rw [det_diagonal_add]
  have hmap_det : ∀ S : Finset (Fin n × Fin M),
      (((ofRealMat W ⊗ₖ K).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ)).submatrix
        (Subtype.val : S → Fin n × Fin M) Subtype.val).det =
      MvPolynomial.C (((ofRealMat W ⊗ₖ K).submatrix
        (Subtype.val : S → Fin n × Fin M) Subtype.val).det) := by
    intro S
    change _ = (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ) _
    rw [RingHom.map_det]
    congr 1
  simp_rw [hmap_det, prod_compl_X_eq_prod_slice]
  rw [multiPDeriv_sum]
  simp_rw [multiPDeriv_mul_C, multiPDeriv_prod_X_pow]
  -- Step 2: Restrict sum to subsets S with ∀ j, (sliceFinset S j).card ≤ 1
  have hsurv :
      (∑ S : Finset (Fin n × Fin M),
        C (∏ j : Fin n, ((M - (sliceFinset S j).card).descFactorial (M - 1) : ℂ)) *
          (∏ j : Fin n, (X j : MvPolynomial (Fin n) ℂ) ^ (M - (sliceFinset S j).card - (M - 1))) *
          C (((ofRealMat W ⊗ₖ K).submatrix (Subtype.val : S → Fin n × Fin M) Subtype.val).det)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n × Fin M) => ∀ j, (sliceFinset S j).card ≤ 1),
        C (∏ j : Fin n, ((M - (sliceFinset S j).card).descFactorial (M - 1) : ℂ)) *
          (∏ j : Fin n, (X j : MvPolynomial (Fin n) ℂ) ^ (M - (sliceFinset S j).card - (M - 1))) *
          C (((ofRealMat W ⊗ₖ K).submatrix (Subtype.val : S → Fin n × Fin M) Subtype.val).det) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro S _ hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hS
    obtain ⟨j, hj⟩ := hS
    have hlt : M - (sliceFinset S j).card < M - 1 := by
      have : 2 ≤ (sliceFinset S j).card := hj
      by_cases hM1 : M = 1
      · subst hM1
        exfalso
        have hle : (sliceFinset S j).card ≤ 1 := by
          simpa using Finset.card_le_univ (sliceFinset S j)
        omega
      · omega
    have hzero : (M - (sliceFinset S j).card).descFactorial (M - 1) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr hlt
    have hprod_zero : (∏ k : Fin n, ((M - (sliceFinset S k).card).descFactorial (M - 1) : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hzero])
    simp [hprod_zero]
  rw [hsurv]
  -- Step 3: Expand RHS via principal minors and swap sums
  have hrhs :
      (∑ u : Fin n → Fin M,
        (Matrix.diagonal (fun j : Fin n => MvPolynomial.X j) +
          (sampledMat W K u).map MvPolynomial.C).det) =
      ∑ J : Finset (Fin n),
        (∏ j ∈ Jᶜ, (X j : MvPolynomial (Fin n) ℂ)) *
          ∑ u : Fin n → Fin M,
            C (((sampledMat W K u).submatrix (Subtype.val : J → Fin n) Subtype.val).det) := by
    simp_rw [det_diagonal_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    change _ = (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ) _
    rw [RingHom.map_det]
    congr 1
  rw [hrhs]
  -- Step 4: Match the surviving LHS sum with the RHS sum by grouping over support J
  have hfact_ne : (Nat.factorial M : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero M
  have hM_ne : (M : ℂ) ≠ 0 := by
    exact_mod_cast (show M ≠ 0 by omega)
  have hM_fact : (M : ℂ) * (Nat.factorial (M - 1) : ℂ) = (Nat.factorial M : ℂ) := by
    norm_cast
    cases M with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  -- Group surviving S by their support J = {j | (sliceFinset S j).card = 1}
  have hlhs_group :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n × Fin M) => ∀ j, (sliceFinset S j).card ≤ 1),
        C (∏ j : Fin n, ((M - (sliceFinset S j).card).descFactorial (M - 1) : ℂ)) *
          (∏ j : Fin n, (X j : MvPolynomial (Fin n) ℂ) ^ (M - (sliceFinset S j).card - (M - 1))) *
          C (((ofRealMat W ⊗ₖ K).submatrix (Subtype.val : S → Fin n × Fin M) Subtype.val).det)) =
      ∑ J : Finset (Fin n),
        C ((Nat.factorial (M - 1) : ℂ) ^ n * (M : ℂ) ^ (n - J.card)) *
          (∏ j ∈ Jᶜ, (X j : MvPolynomial (Fin n) ℂ)) *
          ∑ v : J → Fin M,
            C (((ofRealMat W ⊗ₖ K).submatrix
              (Subtype.val : graphFinset J v → Fin n × Fin M) Subtype.val).det) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun S : Finset (Fin n × Fin M) => Finset.univ.filter fun j => (sliceFinset S j).card = 1)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun S hS => fun j : J =>
        have h1 : (sliceFinset S j.1).card = 1 := by
          have := (Finset.mem_filter.mp hS).2
          have hj : j.1 ∈ Finset.univ.filter (fun k => (sliceFinset S k).card = 1) := this ▸ j.2
          exact (Finset.mem_filter.mp hj).2
        (Finset.card_eq_one.mp h1).choose)
      (fun _ _ => Finset.mem_univ _)
      (by
        intro S₁ hS₁ S₂ hS₂ h
        ext ⟨j, r⟩
        have hle₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hS₁).1).2 j
        have hle₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hS₂).1).2 j
        have hsupp₁ := (Finset.mem_filter.mp hS₁).2
        have hsupp₂ := (Finset.mem_filter.mp hS₂).2
        by_cases hj : j ∈ J
        · have hc₁ : (sliceFinset S₁ j).card = 1 := by
            have : j ∈ Finset.univ.filter (fun k => (sliceFinset S₁ k).card = 1) := hsupp₁ ▸ hj
            exact (Finset.mem_filter.mp this).2
          have hc₂ : (sliceFinset S₂ j).card = 1 := by
            have : j ∈ Finset.univ.filter (fun k => (sliceFinset S₂ k).card = 1) := hsupp₂ ▸ hj
            exact (Finset.mem_filter.mp this).2
          have hs₁ := (Finset.card_eq_one.mp hc₁).choose_spec
          have hs₂ := (Finset.card_eq_one.mp hc₂).choose_spec
          have hv : (Finset.card_eq_one.mp hc₁).choose = (Finset.card_eq_one.mp hc₂).choose :=
            congrFun h ⟨j, hj⟩
          have hr₁ : (j, r) ∈ S₁ ↔ r = (Finset.card_eq_one.mp hc₁).choose := by
            have : r ∈ sliceFinset S₁ j ↔ r = (Finset.card_eq_one.mp hc₁).choose := by
              rw [Finset.ext_iff.mp hs₁ r, Finset.mem_singleton]
            simpa [sliceFinset] using this
          have hr₂ : (j, r) ∈ S₂ ↔ r = (Finset.card_eq_one.mp hc₂).choose := by
            have : r ∈ sliceFinset S₂ j ↔ r = (Finset.card_eq_one.mp hc₂).choose := by
              rw [Finset.ext_iff.mp hs₂ r, Finset.mem_singleton]
            simpa [sliceFinset] using this
          rw [hr₁, hr₂, hv]
        · have hc₁ : (sliceFinset S₁ j).card = 0 := by
            have : (sliceFinset S₁ j).card ≠ 1 := by
              intro h1
              exact hj (hsupp₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
            omega
          have hc₂ : (sliceFinset S₂ j).card = 0 := by
            have : (sliceFinset S₂ j).card ≠ 1 := by
              intro h1
              exact hj (hsupp₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
            omega
          have he₁ : sliceFinset S₁ j = ∅ := Finset.card_eq_zero.mp hc₁
          have he₂ : sliceFinset S₂ j = ∅ := Finset.card_eq_zero.mp hc₂
          have hm₁ : (j, r) ∉ S₁ := by
            intro hmem
            have : r ∈ sliceFinset S₁ j := by simpa [sliceFinset] using hmem
            rw [he₁] at this; simp at this
          have hm₂ : (j, r) ∉ S₂ := by
            intro hmem
            have : r ∈ sliceFinset S₂ j := by simpa [sliceFinset] using hmem
            rw [he₂] at this; simp at this
          simp [hm₁, hm₂])
      (by
        intro v _
        refine ⟨graphFinset J v, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro j
            by_cases hj : j ∈ J
            · simp [sliceFinset_graphFinset_of_mem v hj]
            · simp [sliceFinset_graphFinset_of_not_mem v hj]
          · ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hj : j ∈ J
            · simp [sliceFinset_graphFinset_of_mem v hj, hj]
            · simp [sliceFinset_graphFinset_of_not_mem v hj, hj]
        · funext j
          have hs := sliceFinset_graphFinset_of_mem v j.2
          have hc : (sliceFinset (graphFinset J v) j.1).card = 1 := by simp [hs]
          have hch := (Finset.card_eq_one.mp hc).choose_spec
          have : ({(Finset.card_eq_one.mp hc).choose} : Finset (Fin M)) = {v j} :=
            hch.symm.trans hs
          exact Finset.singleton_injective this)
      (by
        intro S hS
        have hle := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
        have hsupp := (Finset.mem_filter.mp hS).2
        have hcard : ∀ j : Fin n, (sliceFinset S j).card = if j ∈ J then 1 else 0 := by
          intro j
          by_cases hj : j ∈ J
          · simp [hj]
            have : j ∈ Finset.univ.filter (fun k => (sliceFinset S k).card = 1) := hsupp ▸ hj
            exact (Finset.mem_filter.mp this).2
          · simp [hj]
            have hne : (sliceFinset S j).card ≠ 1 := by
              intro h1
              exact hj (hsupp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
            exact Finset.card_eq_zero.mp (Nat.le_zero.mp (Nat.le_of_lt_succ (lt_of_le_of_ne (hle j) hne)))
        have hcoeff :
            (∏ j : Fin n, ((M - (sliceFinset S j).card).descFactorial (M - 1) : ℂ)) =
              (Nat.factorial (M - 1) : ℂ) ^ n * (M : ℂ) ^ (n - J.card) := by
          have hterm : ∀ j : Fin n,
              ((M - (sliceFinset S j).card).descFactorial (M - 1) : ℂ) =
                (Nat.factorial (M - 1) : ℂ) * if j ∈ J then 1 else (M : ℂ) := by
            intro j
            rw [hcard j]
            split_ifs
            · simp [Nat.descFactorial_self]
            · simp only [Nat.sub_zero]
              norm_cast
              cases M with
              | zero => omega
              | succ k =>
                change (k + 1).descFactorial k = k.factorial * (k + 1)
                rw [Nat.descFactorial_eq_div (Nat.le_succ k)]
                simp [Nat.factorial_succ, mul_comm]
          simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
          rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
          have : (Finset.univ.filter (fun j : Fin n => j ∉ J)).card = n - J.card := by
            have heq : Finset.univ.filter (fun j : Fin n => j ∉ J) = Jᶜ := by ext j; simp
            rw [heq, Finset.card_compl, Fintype.card_fin]
          rw [this]
        have hmon :
            (∏ j : Fin n, (X j : MvPolynomial (Fin n) ℂ) ^ (M - (sliceFinset S j).card - (M - 1))) =
              ∏ j ∈ Jᶜ, (X j : MvPolynomial (Fin n) ℂ) := by
          have hterm : ∀ j : Fin n,
              (X j : MvPolynomial (Fin n) ℂ) ^ (M - (sliceFinset S j).card - (M - 1)) =
                if j ∈ J then 1 else (X j : MvPolynomial (Fin n) ℂ) := by
            intro j
            rw [hcard j]
            split_ifs
            · simp
            · simp only [Nat.sub_zero]
              have hsub : M - (M - 1) = 1 := by omega
              rw [hsub, pow_one]
          simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, one_mul]
          refine Finset.prod_congr (by ext j; simp) (fun _ _ => rfl)
        have hSeq : S = graphFinset J (fun j : J =>
            have h1 : (sliceFinset S j.1).card = 1 := by
              have : j.1 ∈ Finset.univ.filter (fun k => (sliceFinset S k).card = 1) := hsupp ▸ j.2
              exact (Finset.mem_filter.mp this).2
            (Finset.card_eq_one.mp h1).choose) := by
          ext ⟨j, r⟩
          rw [mem_graphFinset_iff]
          by_cases hj : j ∈ J
          · simp only [hj, exists_true_left]
            have h1 : (sliceFinset S j).card = 1 := by
              have : j ∈ Finset.univ.filter (fun k => (sliceFinset S k).card = 1) := hsupp ▸ hj
              exact (Finset.mem_filter.mp this).2
            have hs := (Finset.card_eq_one.mp h1).choose_spec
            have hr : r ∈ sliceFinset S j ↔ r = (Finset.card_eq_one.mp h1).choose := by
              rw [Finset.ext_iff.mp hs r, Finset.mem_singleton]
            simpa [sliceFinset, eq_comm] using hr
          · have hc0 : (sliceFinset S j).card = 0 := by rw [hcard j]; simp [hj]
            have he : sliceFinset S j = ∅ := Finset.card_eq_zero.mp hc0
            have hnot : (j, r) ∉ S := by
              intro hmem
              have : r ∈ sliceFinset S j := by simpa [sliceFinset] using hmem
              rw [he] at this; simp at this
            simp [hj, hnot]
        rw [hcoeff, hmon]
        congr 1
        congr 1
        exact det_submatrix_congr (ofRealMat W ⊗ₖ K) hSeq)
  rw [hlhs_group]
  -- Step 5: Rewrite the multiplicity M^(n - |J|) as a sum over extensions u
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hscalar :
      ((Nat.factorial M : ℂ)⁻¹) ^ n * ((Nat.factorial (M - 1) : ℂ) ^ n * (M : ℂ) ^ (n - J.card)) =
        ((M : ℂ)⁻¹) ^ n * (M : ℂ) ^ (n - J.card) := by
    have : ((Nat.factorial M : ℂ)⁻¹) ^ n * (Nat.factorial (M - 1) : ℂ) ^ n = ((M : ℂ)⁻¹) ^ n := by
      rw [← mul_pow]
      congr 1
      rw [← hM_fact]
      have hfm : (Nat.factorial (M - 1) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (M - 1)
      field_simp [hM_ne, hfm]
    rw [← mul_assoc, this]
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
  rw [← mul_assoc, ← mul_assoc, ← MvPolynomial.C_mul, hscalar, MvPolynomial.C_mul]
  have hrearr :
      C (((M : ℂ)⁻¹) ^ n) * C ((M : ℂ) ^ (n - J.card)) * (∏ j ∈ Jᶜ, (X j : MvPolynomial (Fin n) ℂ)) *
        (∑ v : J → Fin M, C (((ofRealMat W ⊗ₖ K).submatrix
          (Subtype.val : graphFinset J v → Fin n × Fin M) Subtype.val).det)) =
      C (((M : ℂ)⁻¹) ^ n) * ((∏ j ∈ Jᶜ, (X j : MvPolynomial (Fin n) ℂ)) *
        (C ((M : ℂ) ^ (n - J.card)) * ∑ v : J → Fin M,
          C (((ofRealMat W ⊗ₖ K).submatrix
            (Subtype.val : graphFinset J v → Fin n × Fin M) Subtype.val).det))) := by ring
  rw [hrearr]
  congr 1
  congr 1
  -- Match M^(n-|J|) * ∑ v, C(det((W⊗K)[S_{J,v}])) = ∑ u, C(det(H_u[J]))
  rw [Finset.mul_sum]
  have hsplit_u :
      (∑ u : Fin n → Fin M,
        (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ)
          (((sampledMat W K u).submatrix (Subtype.val : J → Fin n) Subtype.val).det)) =
      ∑ v : J → Fin M,
        ∑ u ∈ Finset.univ.filter (fun u : Fin n → Fin M => (fun j : J => u j.1) = v),
          (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ)
            (((sampledMat W K u).submatrix (Subtype.val : J → Fin n) Subtype.val).det) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun (u : Fin n → Fin M) (j : J) => u j.1)
      (t := (Finset.univ : Finset (J → Fin M)))
      (f := fun u => (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ)
        (((sampledMat W K u).submatrix (Subtype.val : J → Fin n) Subtype.val).det))
      (fun _ _ => Finset.mem_univ _)
  rw [hsplit_u]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hconst : ∀ u ∈ Finset.univ.filter (fun u : Fin n → Fin M => (fun j : J => u j.1) = v),
      (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ)
        (((sampledMat W K u).submatrix (Subtype.val : J → Fin n) Subtype.val).det) =
      (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ)
        (((ofRealMat W ⊗ₖ K).submatrix
          (Subtype.val : graphFinset J v → Fin n × Fin M) Subtype.val).det) := by
    intro u hu
    have hfun : (fun j : J => u j.1) = v := (Finset.mem_filter.mp hu).2
    have := det_submatrix_graphFinset W K J u
    rw [hfun] at this
    exact congrArg MvPolynomial.C this.symm
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hfilt_eq :
      Finset.univ.filter (fun u : Fin n → Fin M => (fun j : J => u j.1) = v) =
      Finset.univ.filter (fun u : Fin n → Fin M => ∀ j : J, u j.1 = v j) := by
    ext u; simp [funext_iff]
  rw [hfilt_eq]
  rw [← map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ), ← MvPolynomial.C_mul]
  congr 1
  have hcard : ((Finset.univ.filter (fun u : Fin n → Fin M => ∀ j : J, u j.1 = v j)).card : ℂ) =
      (M : ℂ) ^ (n - J.card) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using sum_extensions_eq J v (1 : ℂ)
  rw [hcard]
  exact map_mul _ _ _

/-- Evaluation form of Lemma 2: `approxEval W M t` equals `((M!)⁻¹)^n * eval t (F_{M, (M-1,...,M-1)}(W, K_M))`. -/
theorem lemma2_approxEval_eq_liftedDeriv {n M : ℕ} (hM : 1 ≤ M)
    (W : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℂ) :
    approxEval W M t =
      ((Nat.factorial M : ℂ)⁻¹) ^ n *
        MvPolynomial.eval t (liftedDeriv W (signKernel M) (fun _ => M - 1)) := by
  have h := congrArg (MvPolynomial.eval t) (lemma2_master_tensor_derivative hM W (signKernel M))
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    map_sum] at h
  rw [h]
  unfold approxEval
  rw [inv_pow]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [RingHom.map_det]
  congr 1
  ext j k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, map_add, MvPolynomial.eval_C]
  split_ifs <;> simp

end ProofGen.MiraAlbanes
