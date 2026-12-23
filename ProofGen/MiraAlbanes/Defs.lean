import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Definitions for Mira-Albanés Conjecture 6.6

This file defines:
- The upper half-plane predicate `InUpperHalf` (`0 < z.im`).
- The sign-kernel Hermitian matrix `signKernel M` (`K_M`).
- The skew-adjacency matrix `skewAdj W σ` (`B_σ(W)`).
- The multivariate labelling-averaged determinant polynomial `labellingAvgEval` / `labellingAvgPoly`.
- The lifted tensor pencil polynomial `liftedPoly` (`F_M(W, K)`) and its mixed partial derivatives
  `liftedDeriv` (`F_{M, α}(W, K)`).
- The finite-`M` approximant `avgApproxCoeff` and `avgApproxEval`.
- The graph polynomial `graphAvgPoly` (`Ā(G; x, -1)`).
-/

noncomputable section

namespace ProofGen.MiraAlbanes

open scoped Matrix Kronecker BigOperators ComplexConjugate
open Matrix MvPolynomial

/-- A complex number lies in the open upper half-plane `ℍ`. -/
def InUpperHalf (z : ℂ) : Prop := 0 < z.im

/-- A vector `t : Fin n → ℂ` lies in `ℍ^n`. -/
def InUpperHalfVec {n : ℕ} (t : Fin n → ℂ) : Prop := ∀ j, InUpperHalf (t j)

/-- The `M × M` Hermitian sign-kernel matrix `K_M` with entries `i` above the diagonal,
`-i` below the diagonal, and `0` on the diagonal. -/
def signKernel (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun r s =>
    if r < s then Complex.I
    else if s < r then -Complex.I
    else 0

lemma signKernel_isHermitian (M : ℕ) : (signKernel M).IsHermitian := by
  ext r s
  simp only [Matrix.conjTranspose_apply, signKernel, Matrix.of_apply, Complex.star_def]
  split_ifs with h1 h2 h3 <;> simp_all
  · exact absurd (lt_trans h1 h2) (lt_irrefl _)

/-- The real skew-symmetric matrix `B_σ(W)` induced by a vertex labelling `σ : Equiv.Perm (Fin n)`
and a matrix `W : Matrix (Fin n) (Fin n) ℝ`. -/
def skewAdj {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k =>
    if σ j < σ k then W j k
    else if σ k < σ j then -W j k
    else 0

lemma skewAdj_transpose {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (σ : Equiv.Perm (Fin n)) : (skewAdj W σ)ᵀ = -skewAdj W σ := by
  ext j k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewAdj, Matrix.of_apply]
  have hjk : W k j = W j k := congrFun (congrFun hW j) k
  split_ifs with h1 h2 h3
  · exfalso; exact lt_asymm h1 h2
  · simp [hjk]
  · simp [hjk]
  · simp

/-- `i • B_σ(W)` (cast to `ℂ`) is Hermitian whenever `W` is real symmetric. -/
lemma I_smul_skewAdj_isHermitian {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (σ : Equiv.Perm (Fin n)) :
    (Complex.I • (skewAdj W σ).map (Complex.ofRealHom)).IsHermitian := by
  ext j k
  have ht : skewAdj W σ k j = -skewAdj W σ j k := by
    have := congrFun (congrFun (skewAdj_transpose hW σ) j) k
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  simp [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply, Complex.star_def, ht]

/-- A real matrix `W` mapped to `ℂ` via `ofReal` gives a complex matrix `W_ℂ`. -/
def ofRealMat {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  W.map Complex.ofRealHom

/-- The lifted matrix `diag(t) ⊗ I_M + W ⊗ K` over `ℂ`, indexed by `Fin n × Fin M`. -/
def liftedMat {n M : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin M) (Fin M) ℂ)
    (t : Fin n → ℂ) : Matrix (Fin n × Fin M) (Fin n × Fin M) ℂ :=
  Matrix.diagonal (fun p => t p.1) + ofRealMat W ⊗ₖ K

/-- The lifted determinantal polynomial `F_M(W, K; t_1, ..., t_n) ∈ ℂ[t_1, ..., t_n]`. -/
def liftedPoly {n M : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin M) (Fin M) ℂ) :
    MvPolynomial (Fin n) ℂ :=
  (Matrix.diagonal (fun p : Fin n × Fin M => MvPolynomial.X p.1) +
    (ofRealMat W ⊗ₖ K).map MvPolynomial.C).det

lemma eval_liftedPoly {n M : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin M) (Fin M) ℂ)
    (t : Fin n → ℂ) :
    MvPolynomial.eval t (liftedPoly W K) = (liftedMat W K t).det := by
  unfold liftedPoly liftedMat
  rw [RingHom.map_det]
  congr 1
  ext p q
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, map_add, MvPolynomial.eval_C]
  split_ifs <;> simp

/-- Apply the partial derivative `∂_{j}^{k}` to a multivariate polynomial. -/
def iterPDeriv {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (j : σ) : ℕ → MvPolynomial σ R → MvPolynomial σ R
  | 0, p => p
  | k + 1, p => MvPolynomial.pderiv j (iterPDeriv j k p)

lemma iterPDeriv_add {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (j : σ) (k : ℕ) (p q : MvPolynomial σ R) :
    iterPDeriv j k (p + q) = iterPDeriv j k p + iterPDeriv j k q := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterPDeriv, ih, map_add]

lemma iterPDeriv_sum {σ R ι : Type*} [DecidableEq σ] [CommSemiring R]
    (j : σ) (k : ℕ) (s : Finset ι) (f : ι → MvPolynomial σ R) :
    iterPDeriv j k (∑ i ∈ s, f i) = ∑ i ∈ s, iterPDeriv j k (f i) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterPDeriv, ih, map_sum]

lemma iterPDeriv_C_mul {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (j : σ) (k : ℕ) (c : R) (p : MvPolynomial σ R) :
    iterPDeriv j k (C c * p) = C c * iterPDeriv j k p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [iterPDeriv, ih]

lemma pderiv_iterPDeriv_comm {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (i j : σ) (b : ℕ) (p : MvPolynomial σ R) :
    MvPolynomial.pderiv i (iterPDeriv j b p) = iterPDeriv j b (MvPolynomial.pderiv i p) := by
  induction b generalizing p with
  | zero => rfl
  | succ b ih =>
    simp only [iterPDeriv]
    rw [MvPolynomial.pderiv_comm, ih]

lemma iterPDeriv_comm_ne {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    {i j : σ} (a b : ℕ) (p : MvPolynomial σ R) :
    iterPDeriv i a (iterPDeriv j b p) = iterPDeriv j b (iterPDeriv i a p) := by
  induction a generalizing p with
  | zero => rfl
  | succ a ih =>
    simp only [iterPDeriv]
    rw [ih, pderiv_iterPDeriv_comm]

lemma pderiv_X_pow' {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (j : σ) (m : ℕ) :
    MvPolynomial.pderiv j ((X j : MvPolynomial σ R) ^ m) =
      C (m : R) * (X j : MvPolynomial σ R) ^ (m - 1) := by
  rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one,
    nsmul_eq_mul, map_natCast]

lemma pderiv_X_pow_of_ne' {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    {i j : σ} (hij : i ≠ j) (m : ℕ) :
    MvPolynomial.pderiv i ((X j : MvPolynomial σ R) ^ m) = 0 := by
  rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X_of_ne hij.symm, smul_eq_mul,
    mul_zero, smul_zero]

lemma iterPDeriv_X_pow {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (j : σ) (k m : ℕ) :
    iterPDeriv j k ((X j : MvPolynomial σ R) ^ m) =
      C (m.descFactorial k : R) * (X j : MvPolynomial σ R) ^ (m - k) := by
  induction k with
  | zero => simp [iterPDeriv]
  | succ k ih =>
    simp only [iterPDeriv, ih]
    rw [MvPolynomial.pderiv_C_mul, pderiv_X_pow']
    simp only [Nat.descFactorial_succ]
    by_cases h : m - k = 0
    · simp [h]
    · push_cast
      rw [← mul_assoc, ← C_mul, mul_comm (m - k : R), Nat.sub_sub]

/-- Apply the mixed partial differential operator `∏ j ∈ s, ∂_j^{α j}` to a polynomial. -/
def multiPDerivAux {n : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin n → ℕ) : List (Fin n) → MvPolynomial (Fin n) R → MvPolynomial (Fin n) R
  | [], p => p
  | j :: js, p => iterPDeriv j (α j) (multiPDerivAux α js p)

/-- Apply the mixed partial differential operator `∂^{α}` to a polynomial in `n` variables. -/
def multiPDeriv {n : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin n → ℕ) (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  multiPDerivAux α (List.finRange n) p

/-- The mixed partial derivative `F_{M, α}(W, K)` of the lifted polynomial `F_M(W, K)`. -/
def liftedDeriv {n M : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin M) (Fin M) ℂ)
    (α : Fin n → ℕ) : MvPolynomial (Fin n) ℂ :=
  multiPDeriv α (liftedPoly W K)

/-- For a tuple `u : Fin n → Fin M`, the matrix `H_u` with entries `(H_u)_{jk} = w_{jk} K_{u_j, u_k}`. -/
def sampledMat {n M : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin M) (Fin M) ℂ)
    (u : Fin n → Fin M) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k => (W j k : ℂ) * K (u j) (u k)

lemma sampledMat_isHermitian {n M : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    {K : Matrix (Fin M) (Fin M) ℂ} (hK : K.IsHermitian) (u : Fin n → Fin M) :
    (sampledMat W K u).IsHermitian := by
  ext j k
  have hjk : W k j = W j k := congrFun (congrFun hW j) k
  have hKjk : star (K (u k) (u j)) = K (u j) (u k) := by
    have := congrFun (congrFun hK (u j)) (u k)
    simpa [Matrix.conjTranspose_apply] using this
  simp [Matrix.conjTranspose_apply, sampledMat, Matrix.of_apply, hjk, hKjk]

/-- The principal-minor coefficient `c_{M, J}` of `P_M(W; t)`. -/
def approxCoeff {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (M : ℕ) (J : Finset (Fin n)) : ℂ :=
  ((M : ℂ) ^ n)⁻¹ * ∑ u : Fin n → Fin M,
    ((sampledMat W (signKernel M) u).submatrix (Subtype.val : J → Fin n) Subtype.val).det

/-- The principal-minor coefficient `c_J` of `P(W; t)`. -/
def targetCoeff {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (J : Finset (Fin n)) : ℂ :=
  ((Nat.factorial n : ℂ))⁻¹ * ∑ σ : Equiv.Perm (Fin n),
    ((Complex.I • (skewAdj W σ).map Complex.ofRealHom).submatrix
      (Subtype.val : J → Fin n) Subtype.val).det

/-- The multivariate labelling-averaged determinant polynomial `P(W; t_1, ..., t_n)` evaluated at `t`. -/
def labellingAvgEval {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℂ) : ℂ :=
  ((Nat.factorial n : ℂ))⁻¹ * ∑ σ : Equiv.Perm (Fin n),
    (Matrix.diagonal t + Complex.I • (skewAdj W σ).map Complex.ofRealHom).det

/-- The finite-`M` approximant `P_M(W; t_1, ..., t_n)` evaluated at `t`. -/
def approxEval {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (M : ℕ) (t : Fin n → ℂ) : ℂ :=
  ((M : ℂ) ^ n)⁻¹ * ∑ u : Fin n → Fin M,
    (Matrix.diagonal t + sampledMat W (signKernel M) u).det

/-- The real adjacency matrix of a finite simple graph on `Fin n`. -/
def realAdjMat {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  G.adjMatrix ℝ

lemma realAdjMat_isSymm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (realAdjMat G).IsSymm :=
  G.isSymm_adjMatrix

lemma realAdjMat_diag_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (j : Fin n) :
    realAdjMat G j j = 0 := by
  simp [realAdjMat, SimpleGraph.adjMatrix_apply]

/-- The univariate labelling-averaged matching polynomial `Ā(G; x, -1) ∈ ℂ[x]`, defined as
`P(A(G); x, ..., x)`. Its coefficients are real by `targetCoeff_im_zero`. -/
def graphAvgPolyC {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Polynomial ℂ :=
  ((Nat.factorial n : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin n),
    (Matrix.diagonal (fun _ : Fin n => Polynomial.X) +
      (Complex.I • (skewAdj (realAdjMat G) σ).map Complex.ofRealHom).map Polynomial.C).det

lemma eval_graphAvgPolyC {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (z : ℂ) :
    (graphAvgPolyC G).eval z = labellingAvgEval (realAdjMat G) (fun _ => z) := by
  unfold graphAvgPolyC labellingAvgEval
  rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  rw [show Polynomial.eval z (∑ σ : Equiv.Perm (Fin n), _) =
      (Polynomial.evalRingHom z) (∑ σ : Equiv.Perm (Fin n), _) from rfl]
  rw [map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [RingHom.map_det]
  congr 1
  ext j k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, map_add, Polynomial.coe_evalRingHom, Polynomial.eval_C]
  split_ifs <;> simp

end ProofGen.MiraAlbanes
