import ProofGen.MiraAlbanes.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Lemma 1: Hermitian Pencil Nonvanishing on `ℍ^n`

For all `n, M : ℕ`, every real symmetric matrix `W : Matrix (Fin n) (Fin n) ℝ`,
every Hermitian matrix `K : Matrix (Fin M) (Fin M) ℂ`, and every `t : Fin n → ℂ`
with `∀ j, 0 < (t j).im`, the lifted matrix `diag(t) ⊗ I_M + W ⊗ K` has nonzero determinant.
-/

noncomputable section

namespace ProofGen.MiraAlbanes

open scoped Matrix Kronecker BigOperators ComplexConjugate
open Matrix

/-- The Kronecker product of a real symmetric matrix (cast to `ℂ`) and a Hermitian matrix
is Hermitian. -/
lemma ofRealMat_kronecker_isHermitian {n M : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    {K : Matrix (Fin M) (Fin M) ℂ} (hK : K.IsHermitian) :
    (ofRealMat W ⊗ₖ K).IsHermitian := by
  ext ⟨j, r⟩ ⟨k, s⟩
  have hjk : W k j = W j k := congrFun (congrFun hW j) k
  have hKrs : star (K s r) = K r s := by
    have := congrFun (congrFun hK r) s
    simpa [Matrix.conjTranspose_apply] using this
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, ofRealMat, hjk, hKrs]

/-- For a Hermitian matrix `H` and any vector `v`, the quadratic form `star v ⬝ᵥ H *ᵥ v`
is real (has zero imaginary part). -/
lemma isHermitian_quadForm_im {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (v : ι → ℂ) : (star v ⬝ᵥ H.mulVec v).im = 0 := by
  have hself : star (star v ⬝ᵥ H.mulVec v) = star v ⬝ᵥ H.mulVec v := by
    calc star (star v ⬝ᵥ H.mulVec v)
        = star (H.mulVec v) ⬝ᵥ v := (star_dotProduct (H.mulVec v) v).symm
      _ = (star v ᵥ* Hᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
      _ = (star v ᵥ* H) ⬝ᵥ v := by rw [hH.eq]
      _ = star v ⬝ᵥ H.mulVec v := (Matrix.dotProduct_mulVec (star v) H v).symm
  exact Complex.conj_eq_iff_im.mp hself

/-- **Lemma 1 (Hermitian Pencil Nonvanishing on `ℍ^n`)**.
For all `n, M : ℕ`, every real symmetric `W`, every Hermitian `K`, and every `t ∈ ℍ^n`,
`det (diag(t) ⊗ I_M + W ⊗ K) ≠ 0`. -/
theorem lemma1_liftedMat_det_ne_zero {n M : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    {K : Matrix (Fin M) (Fin M) ℂ} (hK : K.IsHermitian)
    {t : Fin n → ℂ} (ht : InUpperHalfVec t) :
    (liftedMat W K t).det ≠ 0 := by
  intro hdet
  have hv_exists : ∃ v : Fin n × Fin M → ℂ, v ≠ 0 ∧ (liftedMat W K t).mulVec v = 0 := by
    let e := (liftedMat W K t).mulVecLin
    have hnotinj : ¬ Function.Injective e := by
      intro hinj
      have hsurj : Function.Surjective e := LinearMap.injective_iff_surjective.mp hinj
      let leq := LinearEquiv.ofBijective e ⟨hinj, hsurj⟩
      let B : Matrix (Fin n × Fin M) (Fin n × Fin M) ℂ := LinearMap.toMatrix' leq.symm.toLinearMap
      have hAB : liftedMat W K t * B = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one]
        apply LinearMap.ext
        intro w
        change e (Matrix.toLin' B w) = w
        rw [show Matrix.toLin' B = leq.symm.toLinearMap from LinearMap.toMatrix'.symm_apply_apply _]
        exact leq.apply_symm_apply w
      have hdet1 : (liftedMat W K t).det * B.det = 1 := by
        rw [← Matrix.det_mul, hAB, Matrix.det_one]
      rw [hdet, zero_mul] at hdet1
      exact zero_ne_one hdet1
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨v₁, v₂, heq, hne⟩ := hnotinj
    refine ⟨v₁ - v₂, sub_ne_zero.mpr hne, ?_⟩
    change e (v₁ - v₂) = 0
    rw [map_sub, heq, sub_self]
  obtain ⟨v, hv_ne, hv_ker⟩ := hv_exists
  have hquad : star v ⬝ᵥ (liftedMat W K t).mulVec v = 0 := by
    rw [hv_ker, dotProduct_zero]
  have hsplit : star v ⬝ᵥ (liftedMat W K t).mulVec v =
      (star v ⬝ᵥ (Matrix.diagonal (fun p : Fin n × Fin M => t p.1)).mulVec v) +
      (star v ⬝ᵥ (ofRealMat W ⊗ₖ K).mulVec v) := by
    simp [liftedMat, Matrix.add_mulVec, dotProduct_add]
  have hHim : (star v ⬝ᵥ (ofRealMat W ⊗ₖ K).mulVec v).im = 0 :=
    isHermitian_quadForm_im (ofRealMat_kronecker_isHermitian hW hK) v
  have him_zero : (star v ⬝ᵥ (Matrix.diagonal (fun p : Fin n × Fin M => t p.1)).mulVec v).im = 0 := by
    have := congrArg Complex.im hquad
    rw [hsplit, Complex.add_im, hHim, add_zero, Complex.zero_im] at this
    exact this
  have hdiag_im :
      (star v ⬝ᵥ (Matrix.diagonal (fun p : Fin n × Fin M => t p.1)).mulVec v).im =
      ∑ p : Fin n × Fin M, (t p.1).im * Complex.normSq (v p) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    have him_finset : ∀ (s : Finset (Fin n × Fin M)) (f : Fin n × Fin M → ℂ),
        (∑ p ∈ s, f p).im = ∑ p ∈ s, (f p).im := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp [Finset.sum_insert ha, Complex.add_im, ih]
    rw [him_finset]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : (conj (v p)) * (t p.1 * v p) = t p.1 * (Complex.normSq (v p) : ℂ) := by
      rw [← mul_assoc, mul_comm (conj (v p)) (t p.1), mul_assoc, mul_comm (conj (v p)) (v p)]
      simp [Complex.mul_conj]
    rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  rw [hdiag_im] at him_zero
  have hall_zero : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin M)),
      (t p.1).im * Complex.normSq (v p) = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun p _ =>
      mul_nonneg (le_of_lt (ht p.1)) (Complex.normSq_nonneg _))).mp him_zero
  apply hv_ne
  funext p
  have hp := hall_zero p (Finset.mem_univ p)
  have hns : Complex.normSq (v p) = 0 :=
    (mul_eq_zero.mp hp).resolve_left (ne_of_gt (ht p.1))
  exact Complex.normSq_eq_zero.mp hns

/-- Evaluation form of Lemma 1 for `liftedPoly`. -/
theorem lemma1_eval_liftedPoly_ne_zero {n M : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    {K : Matrix (Fin M) (Fin M) ℂ} (hK : K.IsHermitian)
    {t : Fin n → ℂ} (ht : InUpperHalfVec t) :
    MvPolynomial.eval t (liftedPoly W K) ≠ 0 := by
  rw [eval_liftedPoly]
  exact lemma1_liftedMat_det_ne_zero hW hK ht

end ProofGen.MiraAlbanes
