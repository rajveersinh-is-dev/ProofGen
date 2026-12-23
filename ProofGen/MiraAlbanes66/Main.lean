/-
Formalization of Mira-Albanés Conjecture 6.6 (arXiv:2612.29742v1, 17 Dec 2026)
via the self-contained discrete-grid averaging proof
(Open_Mathematical_Conjecture_Resolution-y2hbh9.pdf) together with the
degree/spectral-radius root enclosure (Proposition 12 of Asthana, 23 Dec 2026).

Proves:
- Lemma 1: Hermitian diagonal shifts `det(diag(z) + H)` are nonvanishing on `ℍ^n`
  and commute with complex conjugation.
- Lemma 2: Partially conditioned discrete grid averages `F^{(N)}_{n,k}` are
  nonvanishing on `ℍ^n` (outer induction on `n`, inner downward induction on `k`).
- Lemma 3: Exact injective-tuple symmetry and `O(1/N)` tie-count bound.
- Lemma 4: Half-plane persistence of roots of monic polynomials under
  coefficientwise limits (Cauchy bound + compactness + evaluation continuity).
- Theorem 1: Multivariate real stability of `P_W(z)` for every real symmetric
  zero-diagonal matrix `W`.
- Theorem 2: Proof of Mira-Albanés Conjecture 6.6 — for every finite simple
  graph `G : SimpleGraph (Fin n)`, every complex root of `Ā(G; x, -1)` is real.
- Proposition 12 (max-degree enclosure): every real root `x` of `Ā(G; x, -1)`
  satisfies `|x| ≤ Δ(G)`.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic

namespace ProofGen.MiraAlbanes66

noncomputable section

open scoped BigOperators ComplexConjugate Matrix

/-! ### Definitions -/

/-- A real symmetric zero-diagonal `n × n` matrix. -/
def IsSymZeroDiag {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  W.IsSymm ∧ ∀ i : Fin n, W i i = 0

/-- The skew-symmetric sign matrix `S(u)_{ab} = sgn(u_b - u_a)`. -/
def signMat {n : ℕ} (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => if u a < u b then 1 else if u b < u a then -1 else 0

lemma signMat_skew {n : ℕ} (u : Fin n → ℝ) (a b : Fin n) :
    signMat u b a = -signMat u a b := by
  unfold signMat
  split_ifs with h1 h2 h3
  · linarith
  · ring
  · ring
  · ring

lemma signMat_diag {n : ℕ} (u : Fin n → ℝ) (a : Fin n) :
    signMat u a a = 0 := by
  unfold signMat; simp

/-- The Hermitian lift `H(W; u) = i * (W ∘ S(u))`. -/
def hermLift {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun a b => Complex.I * ((W a b * signMat u a b : ℝ) : ℂ)

lemma hermLift_isHermitian {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (u : Fin n → ℝ) :
    (hermLift W u).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, hermLift, star_mul, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal]
  have hs : W b a = W a b := by
    have := congr_fun (congr_fun hW.eq a) b
    simpa [Matrix.transpose_apply] using this
  rw [hs, signMat_skew]
  push_cast
  ring

/-- The diagonal shift matrix `diag(z) + H`. -/
def diagShift {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal z + H

/-- The upper half-plane predicate `z ∈ ℍ^n`. -/
def InUHP {n : ℕ} (z : Fin n → ℂ) : Prop :=
  ∀ j : Fin n, 0 < (z j).im

/-! ### Lemma 1: Hermitian diagonal shifts are real stable -/

/-- **Lemma 1a (Conjugation equivariance):**
For any Hermitian `H`, `conj (det (diag(z) + H)) = det (diag(conj z) + H)`. -/
theorem lemma1_hermitian_conj {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (z : Fin n → ℂ) :
    conj (diagShift H z).det = (diagShift H (fun j => conj (z j))).det := by
  have hmat : (diagShift H z)ᴴ = diagShift H (fun j => conj (z j)) := by
    ext a b
    simp only [diagShift, Matrix.conjTranspose_apply, Matrix.add_apply,
      Matrix.diagonal_apply, star_add, Complex.star_def]
    by_cases h : a = b
    · subst h
      have hHab : conj (H a a) = H a a := by
        have := congr_fun (congr_fun hH.eq a) a
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
      simp [hHab]
    · have hHab : conj (H b a) = H a b := by
        have := congr_fun (congr_fun hH.eq a) b
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
      have hba : b ≠ a := Ne.symm h
      simp [h, hba, hHab]
  rw [← hmat, Matrix.det_conjTranspose, Complex.star_def]

/-- **Lemma 1b (Non-vanishing on `ℍ^n`):**
For any Hermitian `H ∈ ℂ^{n×n}` and `z ∈ ℍ^n`, `det (diag(z) + H) ≠ 0`. -/
theorem lemma1_hermitian_det_ne_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {z : Fin n → ℂ} (hz : InUHP z) :
    (diagShift H z).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  -- Compute Im(v^* (diag(z) + H) v) = ∑ Im(z_j) * ‖v_j‖^2 > 0.
  have hquad : star v ⬝ᵥ (diagShift H z *ᵥ v) = 0 := by
    rw [hv_ker, dotProduct_zero]
  have hsplit : star v ⬝ᵥ (diagShift H z *ᵥ v) =
      (∑ j : Fin n, z j * ((‖v j‖ ^ 2 : ℝ) : ℂ)) + (star v ⬝ᵥ (H *ᵥ v)) := by
    simp only [diagShift, Matrix.add_mulVec, dotProduct_add]
    congr 1
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : conj (v j) * (z j * v j) = z j * (conj (v j) * v j) := by ring
    rw [this, Complex.conj_mul', Complex.ofReal_pow]
  have hHim : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := by
    have hself : conj (star v ⬝ᵥ (H *ᵥ v)) = star v ⬝ᵥ (H *ᵥ v) := by
      have : star (star v ⬝ᵥ (H *ᵥ v)) = star v ⬝ᵥ (H *ᵥ v) := by
        calc star (star v ⬝ᵥ (H *ᵥ v))
            = (star (H *ᵥ v)) ⬝ᵥ (star (star v)) := by
              simp [dotProduct, mul_comm]
          _ = (star v ᵥ* Hᴴ) ⬝ᵥ v := by
              rw [star_star, Matrix.star_mulVec]
          _ = star v ⬝ᵥ (Hᴴ *ᵥ v) := by rw [Matrix.dotProduct_mulVec]
          _ = star v ⬝ᵥ (H *ᵥ v) := by rw [hH.eq]
      simpa [Complex.star_def] using this
    exact Complex.conj_eq_iff_im.mp hself
  have him_zero : ∑ j : Fin n, (z j).im * ‖v j‖ ^ 2 = 0 := by
    have := congr_arg Complex.im hquad
    rw [hsplit, Complex.add_im, hHim, add_zero, Complex.zero_im, Complex.im_sum] at this
    simpa [Complex.mul_im, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im] using this
  have hpos : 0 < ∑ j : Fin n, (z j).im * ‖v j‖ ^ 2 := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, v j₀ ≠ 0 := by
      by_contra h; push Not at h; exact hv_ne (funext h)
    refine Finset.sum_pos' (fun j _ => mul_nonneg (hz j).le (sq_nonneg _)) ?_
    exact ⟨j₀, Finset.mem_univ _, mul_pos (hz j₀) (sq_pos_of_pos (norm_pos_iff.mpr hj₀))⟩
  linarith

/-! ### Lemma 2: Real stability of discrete grid averages -/

/-- Combine a prefix `u : Fin k → α` and suffix `v : Fin (n - k) → α` into `Fin n → α`. -/
def joinTuple {α : Type*} {n k : ℕ} (hk : k ≤ n)
    (u : Fin k → α) (v : Fin (n - k) → α) : Fin n → α :=
  fun i => if h : i.val < k then u ⟨i.val, h⟩ else v ⟨i.val - k, by omega⟩

/-- The partially conditioned discrete grid average `F^{(N)}_{n, k}(W; u; z)`. -/
def gridAvg (N : ℕ) {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (hk : k ≤ n) (u : Fin k → Fin N) (z : Fin n → ℂ) : ℂ :=
  ((N : ℂ) ^ (n - k))⁻¹ *
    ∑ v : Fin (n - k) → Fin N,
      (diagShift (hermLift W (fun i => ((joinTuple hk u v i).val : ℝ))) z).det

/-- Updating a single coordinate `k` of a matrix diagonal produces an affine function of `ξ`:
`det (diag(Function.update z k ξ) + H) = ξ * det (M.submatrix k.succAbove k.succAbove) + det (diag(Function.update z k 0) + H)`. -/
lemma det_update_diag_affine {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (k : Fin (n + 1)) (hdiag : H k k = 0) (z : Fin (n + 1) → ℂ) (ξ : ℂ) :
    (diagShift H (Function.update z k ξ)).det =
      ξ * ((diagShift H z).submatrix k.succAbove k.succAbove).det +
      (diagShift H (Function.update z k 0)).det := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := diagShift H (Function.update z k ξ)
  let M0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := diagShift H (Function.update z k 0)
  rw [Matrix.det_succ_row M k, Matrix.det_succ_row M0 k]
  -- Every column j ≠ k agrees between M and M0, and also in the submatrix.
  have hcol : ∀ j : Fin (n + 1), j ≠ k → M k j = M0 k j := by
    intro j hj
    simp [M, M0, diagShift, Matrix.diagonal_apply, hj.symm]
  have hsub : ∀ j : Fin (n + 1),
      M.submatrix k.succAbove j.succAbove = M0.submatrix k.succAbove j.succAbove := by
    intro j
    ext r s
    have hr : k.succAbove r ≠ k := Fin.succAbove_ne k r
    simp [M, M0, diagShift, Matrix.diagonal_apply, Function.update_of_ne hr]
  have hsub_kk : M.submatrix k.succAbove k.succAbove =
      (diagShift H z).submatrix k.succAbove k.succAbove := by
    ext r s
    have hr : k.succAbove r ≠ k := Fin.succAbove_ne k r
    simp [M, diagShift, Matrix.diagonal_apply, Function.update_of_ne hr]
  have hdiag_M : M k k = ξ := by
    simp [M, diagShift, hdiag]
  have hdiag_M0 : M0 k k = 0 := by
    simp [M0, diagShift, hdiag]
  have hdiff : ∑ j : Fin (n + 1),
      (-1 : ℂ) ^ (k.val + j.val) * M k j * (M.submatrix k.succAbove j.succAbove).det -
      ∑ j : Fin (n + 1),
      (-1 : ℂ) ^ (k.val + j.val) * M0 k j * (M0.submatrix k.succAbove j.succAbove).det =
      ξ * ((diagShift H z).submatrix k.succAbove k.succAbove).det := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single k]
    · rw [hdiag_M, hdiag_M0, ← hsub k, hsub_kk]
      have hsign : (-1 : ℂ) ^ (k.val + k.val) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hsign]; ring
    · intro j _ hj
      rw [hcol j hj, hsub j]; ring
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  change (∑ j : Fin (n + 1), (-1 : ℂ) ^ (k.val + j.val) * M k j * (M.submatrix k.succAbove j.succAbove).det) =
    ξ * ((diagShift H z).submatrix k.succAbove k.succAbove).det +
    ∑ j : Fin (n + 1), (-1 : ℂ) ^ (k.val + j.val) * M0 k j * (M0.submatrix k.succAbove j.succAbove).det
  linear_combination hdiff

/-- **Lemma 2 (Real stability of all discrete grid averages):**
For every `N ≥ 1`, `n ≥ 0`, symmetric zero-diagonal `W`, `k ≤ n`, prefix `u : Fin k → Fin N`,
and `z ∈ ℍ^n`, `F^{(N)}_{n, k}(W; u; z) ≠ 0`. -/
theorem lemma2_gridAvg_ne_zero (N : ℕ) (hN : 0 < N) :
    ∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ), IsSymZeroDiag W →
      ∀ (k : ℕ) (hk : k ≤ n) (u : Fin k → Fin N) (z : Fin n → ℂ), InUHP z →
        gridAvg N W k hk u z ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro W _ k hk u z _
    have hk0 : k = 0 := by omega
    subst hk0
    unfold gridAvg
    simp
  | succ n ih =>
    intro W hW k hk u z hz
    -- Inner downward induction on `d = (n + 1) - k`.
    suffices hdown : ∀ (d : ℕ) (k : ℕ) (hk : k ≤ n + 1), n + 1 - k = d →
        ∀ (u : Fin k → Fin N) (z : Fin (n + 1) → ℂ), InUHP z →
          gridAvg N W k hk u z ≠ 0 by
      exact hdown (n + 1 - k) k hk rfl u z hz
    intro d
    induction d with
    | zero =>
      intro k hk hd u z hz
      have hkeq : k = n + 1 := by omega
      subst hkeq
      unfold gridAvg
      simp only [Nat.sub_self, pow_zero, inv_one, one_mul]
      have hv0 : (Finset.univ : Finset (Fin (n + 1 - (n + 1)) → Fin N)) =
          {fun i => (Fin.elim0 (i.cast (Nat.sub_self (n + 1))))} := by
        ext v; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext i; exact Fin.elim0 (i.cast (Nat.sub_self (n + 1)))
      rw [hv0, Finset.sum_singleton]
      exact lemma1_hermitian_det_ne_zero (hermLift_isHermitian hW.1 _) hz
    | succ d ihd =>
      intro k hk hd u z hz
      have hks : k + 1 ≤ n + 1 := by omega
      let kf : Fin (n + 1) := ⟨k, by omega⟩
      let W' : Matrix (Fin n) (Fin n) ℝ := W.submatrix kf.succAbove kf.succAbove
      have hW' : IsSymZeroDiag W' := by
        refine ⟨?_, fun i => hW.2 (kf.succAbove i)⟩
        ext i j
        have := congr_fun (congr_fun hW.1.eq (kf.succAbove i)) (kf.succAbove j)
        simpa [W', Matrix.transpose_apply] using this
      let z' : Fin n → ℂ := fun i => z (kf.succAbove i)
      have hz' : InUHP z' := fun i => hz (kf.succAbove i)
      -- Slope A = F^{(N)}_{n, k}(W'; u; z') ≠ 0 by outer IH.
      let A : ℂ := gridAvg N W' k (by omega) u z'
      have hA_ne : A ≠ 0 := ih W' hW' k (by omega) u z' hz'
      -- For each a : Fin N, define extend prefix u_a : Fin (k + 1) → Fin N and affine φ_a(ξ).
      let extU (a : Fin N) : Fin (k + 1) → Fin N :=
        fun i => if h : i.val < k then u ⟨i.val, h⟩ else a
      let φ (a : Fin N) (ξ : ℂ) : ℂ :=
        gridAvg N W (k + 1) hks (extU a) (Function.update z kf ξ)
      let B (a : Fin N) : ℂ := φ a 0
      -- Exact affine identity: φ a ξ = A * ξ + B a.
      have hφ_aff : ∀ (a : Fin N) (ξ : ℂ), φ a ξ = A * ξ + B a := by
        intro a ξ
        dsimp only [φ, B, A, gridAvg]
        have hsub_eq : n + 1 - (k + 1) = n - k := by omega
        -- Reindex sum over Fin (n + 1 - (k + 1)) to Fin (n - k).
        let e : (Fin (n - k) → Fin N) ≃ (Fin (n + 1 - (k + 1)) → Fin N) :=
          Equiv.arrowCongr (finCongr hsub_eq.symm) (Equiv.refl (Fin N))
        have hsum_eq : ∀ f : (Fin (n + 1 - (k + 1)) → Fin N) → ℂ,
            ((N : ℂ) ^ (n + 1 - (k + 1)))⁻¹ * ∑ v, f v =
            ((N : ℂ) ^ (n - k))⁻¹ * ∑ v : Fin (n - k) → Fin N, f (e v) := by
          intro f
          have hpow : (N : ℂ) ^ (n + 1 - (k + 1)) = (N : ℂ) ^ (n - k) :=
            congr_arg ((N : ℂ) ^ ·) hsub_eq
          rw [hpow]; congr 1
          exact (Equiv.sum_comp e f).symm
        rw [hsum_eq, hsum_eq]
        have hinner : ∀ v : Fin (n - k) → Fin N,
            (diagShift (hermLift W (fun i => ((joinTuple hks (extU a) (e v) i).val : ℝ)))
              (Function.update z kf ξ)).det =
            ξ * (diagShift (hermLift W' (fun i => ((joinTuple (by omega : k ≤ n) u v i).val : ℝ)))
              z').det +
            (diagShift (hermLift W (fun i => ((joinTuple hks (extU a) (e v) i).val : ℝ)))
              (Function.update z kf 0)).det := by
          intro v
          have hdiag_k : hermLift W (fun i => ((joinTuple hks (extU a) (e v) i).val : ℝ)) kf kf = 0 := by
            simp [hermLift, hW.2 kf]
          rw [det_update_diag_affine _ kf hdiag_k z ξ]
          congr 1; congr 1; congr 1
          ext r s
          have hcoord : ∀ t : Fin n,
              joinTuple hks (extU a) (e v) (kf.succAbove t) =
                joinTuple (by omega : k ≤ n) u v t := by
            intro t
            dsimp only [joinTuple, extU, e, Equiv.arrowCongr, Equiv.coe_fn_mk,
              finCongr_apply, Fin.val_cast, Function.comp_apply, Equiv.refl_apply]
            by_cases ht : t.val < k
            · have hlt1 : (kf.succAbove t).val < k + 1 := by
                have : (kf.succAbove t).val = t.val := by
                  simp [Fin.succAbove, kf, Fin.lt_def, ht]
                omega
              have hlt2 : (kf.succAbove t).val < k := by
                have : (kf.succAbove t).val = t.val := by
                  simp [Fin.succAbove, kf, Fin.lt_def, ht]
                omega
              simp [ht, Fin.succAbove, kf, Fin.lt_def]
              intro h; omega
            · have hge1 : ¬ (kf.succAbove t).val < k + 1 := by
                have : (kf.succAbove t).val = t.val + 1 := by
                  simp [Fin.succAbove, kf, Fin.lt_def, ht]
                omega
              simp [ht, Fin.succAbove, kf, Fin.lt_def]
          simp [Matrix.submatrix_apply, diagShift, Matrix.diagonal_apply, hermLift,
            signMat, W', z', hcoord r, hcoord s]
        simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      -- For each a, root w_a = -B a / A lies in {Im ≤ 0}.
      have hw_im : ∀ a : Fin N, (-B a / A).im ≤ 0 := by
        intro a
        by_contra hpos; push Not at hpos
        have hz_upd : InUHP (Function.update z kf (-B a / A)) := by
          intro j
          by_cases hj : j = kf
          · rw [hj, Function.update_self]; exact hpos
          · rw [Function.update_of_ne hj]; exact hz j
        have hne := ihd (k + 1) hks (by omega) (extU a) (Function.update z kf (-B a / A)) hz_upd
        have hzero : φ a (-B a / A) = 0 := by
          rw [hφ_aff]; field_simp [hA_ne]; ring
        exact hne hzero
      -- Average over a : Fin N: gridAvg = A * (z kf - (1/N) ∑ (-B a / A)) ≠ 0.
      have havg_eq : gridAvg N W k hk u z =
          A * (z kf - ((N : ℂ)⁻¹ * ∑ a : Fin N, (-B a / A))) := by
        have hsum_split : gridAvg N W k hk u z = (N : ℂ)⁻¹ * ∑ a : Fin N, φ a (z kf) := by
          dsimp only [gridAvg, φ]
          have hpow : (N : ℂ) ^ (n + 1 - k) = (N : ℂ) * (N : ℂ) ^ (n + 1 - (k + 1)) := by
            rw [show n + 1 - k = (n + 1 - (k + 1)) + 1 by omega, pow_succ, mul_comm]
          rw [hpow, mul_inv, mul_assoc]
          congr 1
          rw [← Finset.mul_sum]
          congr 1
          let len : ℕ := n + 1 - (k + 1)
          have hlen : n + 1 - k = len + 1 := by omega
          let eCons : (Fin N × (Fin len → Fin N)) ≃ (Fin (len + 1) → Fin N) :=
            { toFun := fun p => Fin.cons p.1 p.2
              invFun := fun v => (v 0, Fin.tail v)
              left_inv := fun ⟨a, v⟩ => by ext <;> simp [Fin.tail]
              right_inv := fun v => by ext i; cases i using Fin.cases <;> simp [Fin.tail] }
          let e : (Fin N × (Fin len → Fin N)) ≃ (Fin (n + 1 - k) → Fin N) :=
            eCons.trans (Equiv.arrowCongr (finCongr hlen.symm) (Equiv.refl (Fin N)))
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun v _ => ?_
          have hz_eq : Function.update z kf (z kf) = z := Function.update_eq_self kf z
          rw [hz_eq]
          congr 3; ext i
          dsimp only [joinTuple, extU, e, eCons, Equiv.trans_apply, Equiv.arrowCongr,
            Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, Function.comp_apply, Equiv.refl_apply]
          by_cases h1 : i.val < k
          · simp [show i.val < k + 1 by omega, h1]
          · by_cases h2 : i.val = k
            · have hlt : i.val < k + 1 := by omega
              simp only [h1, hlt, ↓reduceDIte]
              have h0 : (finCongr hlen.symm).symm ⟨i.val - k, by omega⟩ = (0 : Fin (len + 1)) := by
                ext; simp; omega
              rw [h0, Fin.cons_zero]
            · have h3 : ¬ i.val < k + 1 := by omega
              simp only [h1, h3, ↓reduceDIte]
              have hsucc : (finCongr hlen.symm).symm ⟨i.val - k, by omega⟩ =
                  Fin.succ ⟨i.val - (k + 1), by omega⟩ := by ext; simp; omega
              rw [hsucc, Fin.cons_succ]
        rw [hsum_split]
        have hterm : ∀ a : Fin N, φ a (z kf) = A * (z kf - (-B a / A)) := fun a => by
          rw [hφ_aff]; field_simp [hA_ne]; ring
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
        field_simp [hN_ne]
      rw [havg_eq]
      refine mul_ne_zero hA_ne ?_
      intro hzero
      have him := congr_arg Complex.im hzero
      rw [Complex.zero_im, Complex.sub_im] at him
      have havg_im : ((N : ℂ)⁻¹ * ∑ a : Fin N, (-B a / A)).im ≤ 0 := by
        rw [show (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul,
          Complex.im_sum]
        refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
        exact Finset.sum_nonpos fun a _ => hw_im a
      linarith [hz kf]

/-! ### Lemma 3: Tie bound and permutation symmetry -/

/-- The permutation-averaged multivariate polynomial `P_W(z)`. -/
def permAvg {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℂ) : ℂ :=
  ((n.factorial : ℂ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin n),
      (diagShift (hermLift W (fun i => ((σ i).val : ℝ))) z).det

/-- **Lemma 3a (Tie count bound):**
For any `n, N : ℕ`, the number of non-injective tuples `u : Fin n → Fin N`
is at most `n.choose 2 * N ^ (n - 1)`. -/
theorem lemma3_tie_card_le (n N : ℕ) :
    (Finset.univ.filter fun u : Fin n → Fin N => ¬ Function.Injective u).card ≤
      n.choose 2 * N ^ (n - 1) := by
  let pairs := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
  have hsub : (Finset.univ.filter fun u : Fin n → Fin N => ¬ Function.Injective u) ⊆
      pairs.biUnion (fun p => Finset.univ.filter fun u : Fin n → Fin N => u p.1 = u p.2) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    unfold Function.Injective at hu
    push Not at hu
    obtain ⟨a, b, hab, hne⟩ := hu
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.mem_biUnion.mpr ⟨(a, b), by simp [pairs, hlt], by simp [hab]⟩
    · exact Finset.mem_biUnion.mpr ⟨(b, a), by simp [pairs, hgt], by simp [hab.symm]⟩
  have hpair_card : pairs.card = n.choose 2 := by
    have : pairs.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair hp.ne⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have h1 : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin n)) := by rw [← heq]; simp
        have h2 : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin n)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exfalso; exact hp1.ne (h1.trans h2.symm)
        · exact Prod.ext h1 h2
        · exfalso; exact absurd (h1 ▸ h2 ▸ hp2) (not_lt_of_gt hp1)
        · exfalso; exact hp1.ne (h1.trans h2.symm)
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), by simp [pairs, hlt], rfl⟩
        · exact ⟨(b, a), by simp [pairs, hgt], Finset.pair_comm b a⟩
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hfiber_card : ∀ p ∈ pairs,
      (Finset.univ.filter fun u : Fin n → Fin N => u p.1 = u p.2).card = N ^ (n - 1) := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    cases n with
    | zero => exact p.1.elim0
    | succ m =>
      have : (Finset.univ.filter fun u : Fin (m + 1) → Fin N => u p.1 = u p.2).card =
          Fintype.card (Fin m → Fin N) := by
        refine Finset.card_bij (fun u _ i => u (p.2.succAbove i)) (fun _ _ => Finset.mem_univ _)
          ?_ ?_
        · intro u1 hu1 u2 hu2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
          ext j
          by_cases hj : j = p.2
          · rw [hj, ← hu1, ← hu2]
            obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hp.ne
            rw [← hi]
            exact congr_arg Fin.val (congr_fun heq i)
          · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj
            rw [← hi]
            exact congr_arg Fin.val (congr_fun heq i)
        · intro v _
          obtain ⟨i0, hi0⟩ := Fin.exists_succAbove_eq hp.ne
          let u : Fin (m + 1) → Fin N := p.2.insertNth (v i0) v
          refine ⟨u, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, u]
            rw [← hi0, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
          · ext i; simp [u, Fin.insertNth_apply_succAbove]
      rw [this, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      simp
  calc (Finset.univ.filter fun u : Fin n → Fin N => ¬ Function.Injective u).card
      ≤ (pairs.biUnion (fun p => Finset.univ.filter fun u : Fin n → Fin N => u p.1 = u p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ pairs, (Finset.univ.filter fun u : Fin n → Fin N => u p.1 = u p.2).card :=
        Finset.card_biUnion_le
    _ = ∑ _p ∈ pairs, N ^ (n - 1) := Finset.sum_congr rfl hfiber_card
    _ = n.choose 2 * N ^ (n - 1) := by rw [Finset.sum_const, smul_eq_mul, hpair_card]

/-- **Lemma 3b (Injective tuple symmetry):**
Any function of `u : Fin n → Fin N` that depends only on its sign matrix `signMat`
sums over injective tuples to `N.choose n` times its sum over `Equiv.Perm (Fin n)`. -/
theorem lemma3_injective_sum_eq {n N : ℕ} (q : Matrix (Fin n) (Fin n) ℝ → ℂ) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin n → Fin N => Function.Injective u),
      q (signMat (fun i => ((u i).val : ℝ))) =
    (N.choose n : ℂ) *
      ∑ σ : Equiv.Perm (Fin n), q (signMat (fun i => ((σ i).val : ℝ))) := by
  let S := Finset.univ.filter (fun u : Fin n → Fin N => Function.Injective u)
  let T := (Finset.powersetCard n (Finset.univ : Finset (Fin N))) ×ˢ
    (Finset.univ : Finset (Equiv.Perm (Fin n)))
  have hbij : ∑ u ∈ S, q (signMat (fun i => ((u i).val : ℝ))) =
      ∑ p ∈ T, q (signMat (fun i => ((p.2 i).val : ℝ))) := by
    refine Finset.sum_bij
      (fun u _ => (Finset.univ.image u, (Tuple.sort u).symm))
      ?_ ?_ ?_ ?_
    · intro u hu
      simp only [T, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_univ, and_true]
      exact ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hu).2,
          Finset.card_univ, Fintype.card_fin]⟩
    · intro u1 hu1 u2 hu2 heq
      have h1 : Finset.univ.image u1 = Finset.univ.image u2 := congr_arg Prod.fst heq
      have h2s : (Tuple.sort u1).symm = (Tuple.sort u2).symm := congr_arg Prod.snd heq
      have h2 : Tuple.sort u1 = Tuple.sort u2 := Equiv.ext fun i => by
        have := congr_arg (fun e : Equiv.Perm (Fin n) => e.symm i) h2s
        simpa using this
      have hinj1 := (Finset.mem_filter.mp hu1).2
      have hinj2 := (Finset.mem_filter.mp hu2).2
      have hs1 : StrictMono (u1 ∘ Tuple.sort u1) :=
        (Tuple.monotone_sort u1).strictMono_of_injective (hinj1.comp (Tuple.sort u1).injective)
      have hs2 : StrictMono (u2 ∘ Tuple.sort u2) :=
        (Tuple.monotone_sort u2).strictMono_of_injective (hinj2.comp (Tuple.sort u2).injective)
      have himg : Set.range (u1 ∘ Tuple.sort u1) = Set.range (u2 ∘ Tuple.sort u2) := by
        ext x
        have hx : x ∈ Finset.univ.image u1 ↔ x ∈ Finset.univ.image u2 := by rw [h1]
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range,
          Function.comp_apply] at hx ⊢
        constructor
        · rintro ⟨i, rfl⟩
          obtain ⟨j, hj⟩ := hx.mp ⟨Tuple.sort u1 i, rfl⟩
          exact ⟨(Tuple.sort u2).symm j, by simpa using hj⟩
        · rintro ⟨i, rfl⟩
          obtain ⟨j, hj⟩ := hx.mpr ⟨Tuple.sort u2 i, rfl⟩
          exact ⟨(Tuple.sort u1).symm j, by simpa using hj⟩
      have hcomp_eq : u1 ∘ Tuple.sort u1 = u2 ∘ Tuple.sort u2 :=
        (StrictMono.range_inj_of_wellFoundedLT hs1 hs2).mp himg
      ext i
      have hval : (u1 ∘ Tuple.sort u1) ((Tuple.sort u1).symm i) =
             (u2 ∘ Tuple.sort u2) ((Tuple.sort u1).symm i) := congr_fun hcomp_eq _
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at hval
      rw [h2] at hval
      simp only [Equiv.apply_symm_apply] at hval
      exact congr_arg Fin.val hval
    · intro p hp
      simp only [T, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_univ, and_true] at hp
      let e := p.1.orderIsoOfFin hp.2
      let u : Fin n → Fin N := fun i => (e (p.2 i)).val
      have hu_inj : Function.Injective u := fun a b h =>
        p.2.injective (e.injective (Subtype.ext h))
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_inj⟩, ?_⟩
      ext : 1
      · ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, u]
        constructor
        · rintro ⟨i, rfl⟩; exact (e (p.2 i)).property
        · intro hx
          let k := e.symm ⟨x, hx⟩
          exact ⟨p.2.symm k, by simp [k]⟩
      · have hmono : Monotone (u ∘ p.2.symm) := by
          intro a b hab
          simp only [Function.comp_apply, u, Equiv.apply_symm_apply]
          exact e.monotone hab
        have hs : StrictMono (u ∘ p.2.symm) :=
          hmono.strictMono_of_injective (hu_inj.comp p.2.symm.injective)
        have ht : StrictMono (u ∘ Tuple.sort u) :=
          (Tuple.monotone_sort u).strictMono_of_injective (hu_inj.comp (Tuple.sort u).injective)
        have hrange : Set.range (u ∘ Tuple.sort u) = Set.range (u ∘ p.2.symm) := by
          ext x; simp only [Set.mem_range, Function.comp_apply]
          constructor
          · rintro ⟨i, rfl⟩; exact ⟨p.2 (Tuple.sort u i), by simp⟩
          · rintro ⟨i, rfl⟩; exact ⟨(Tuple.sort u).symm (p.2.symm i), by simp⟩
        have heq := (StrictMono.range_inj_of_wellFoundedLT ht hs).mp hrange
        have hsort_eq : Tuple.sort u = p.2.symm := Equiv.ext fun i => hu_inj (congr_fun heq i)
        simp only [hsort_eq, Equiv.symm_symm]
    · intro u hu
      congr 1; ext a b
      have hinj := (Finset.mem_filter.mp hu).2
      have hstrict : StrictMono (u ∘ Tuple.sort u) :=
        (Tuple.monotone_sort u).strictMono_of_injective (hinj.comp (Tuple.sort u).injective)
      have hiff : ∀ x y : Fin n,
          (u x).val < (u y).val ↔ ((Tuple.sort u).symm x).val < ((Tuple.sort u).symm y).val := by
        intro x y
        change u x < u y ↔ (Tuple.sort u).symm x < (Tuple.sort u).symm y
        have hx : u x = (u ∘ Tuple.sort u) ((Tuple.sort u).symm x) := by simp
        have hy : u y = (u ∘ Tuple.sort u) ((Tuple.sort u).symm y) := by simp
        rw [hx, hy]
        exact hstrict.lt_iff_lt
      simp only [signMat, Nat.cast_lt]
      by_cases h1 : (u a).val < (u b).val
      · simp [h1, (hiff a b).mp h1]
      · by_cases h2 : (u b).val < (u a).val
        · simp [h1, h2, (hiff b a).mp h2,
            show ¬ ((Tuple.sort u).symm a).val < ((Tuple.sort u).symm b).val by
              intro h; exact h1 ((hiff a b).mpr h)]
        · have hab : a = b := hinj (Fin.ext (by omega))
          subst hab; simp
  rw [hbij, Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-! ### Lemma 4: Half-plane persistence of roots -/

/-- **Lemma 4a (Cauchy root bound):**
Every complex root `t` of a monic degree-`n` polynomial `g` whose lower coefficients
satisfy `‖g.coeff m‖ ≤ K` (`K ≥ 1`) satisfies `‖t‖ ≤ 1 + K`. -/
theorem lemma4_cauchy_root_bound {n : ℕ} {g : Polynomial ℂ} (hmon : g.Monic) (hdeg : g.natDegree = n)
    {K : ℝ} (hK : 1 ≤ K) (hcoef : ∀ m < n, ‖g.coeff m‖ ≤ K)
    {t : ℂ} (ht : g.eval t = 0) : ‖t‖ ≤ 1 + K := by
  by_contra hgt; push Not at hgt
  have ht1 : 1 < ‖t‖ := by linarith
  have htn : t ^ n = - ∑ m ∈ Finset.range n, g.coeff m * t ^ m := by
    have hev : g.eval t = ∑ m ∈ Finset.range (n + 1), g.coeff m * t ^ m := by
      rw [Polynomial.eval_eq_sum_range, hdeg]
    rw [Finset.sum_range_succ, ← hdeg, hmon.coeff_natDegree, hdeg, one_mul] at hev
    linear_combination ht - hev
  have hle : ‖t‖ ^ n ≤ K * ((‖t‖ ^ n - 1) / (‖t‖ - 1)) := by
    calc ‖t‖ ^ n = ‖t ^ n‖ := (norm_pow t n).symm
      _ = ‖- ∑ m ∈ Finset.range n, g.coeff m * t ^ m‖ := by rw [htn]
      _ = ‖∑ m ∈ Finset.range n, g.coeff m * t ^ m‖ := norm_neg _
      _ ≤ ∑ m ∈ Finset.range n, ‖g.coeff m * t ^ m‖ := norm_sum_le _ _
      _ = ∑ m ∈ Finset.range n, ‖g.coeff m‖ * ‖t‖ ^ m := by
          refine Finset.sum_congr rfl fun m _ => by rw [norm_mul, norm_pow]
      _ ≤ ∑ m ∈ Finset.range n, K * ‖t‖ ^ m := by
          refine Finset.sum_le_sum fun m hm =>
            mul_le_mul_of_nonneg_right (hcoef m (Finset.mem_range.mp hm)) (by positivity)
      _ = K * ∑ m ∈ Finset.range n, ‖t‖ ^ m := (Finset.mul_sum _ _ _).symm
      _ = K * ((‖t‖ ^ n - 1) / (‖t‖ - 1)) := by
          rw [geom_sum_eq (ne_of_gt ht1)]
  have hlt : K * ((‖t‖ ^ n - 1) / (‖t‖ - 1)) < ‖t‖ ^ n := by
    have hdenom : K < ‖t‖ - 1 := by linarith
    have hnum : ‖t‖ ^ n - 1 < ‖t‖ ^ n := by linarith
    have hpow_pos : 0 < ‖t‖ ^ n := by positivity
    calc K * ((‖t‖ ^ n - 1) / (‖t‖ - 1))
        < K * (‖t‖ ^ n / (‖t‖ - 1)) := by
          exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hnum (by linarith)) (by linarith)
      _ < K * (‖t‖ ^ n / K) := by
          exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hpow_pos (by linarith) hdenom) (by linarith)
      _ = ‖t‖ ^ n := mul_div_cancel₀ _ (by linarith)
  linarith

/-- **Lemma 4b (Half-plane persistence under coefficientwise limits):**
Let `g_N` be a sequence of monic degree-`n` polynomials with coefficients bounded by `K ≥ 1`,
all roots in `{Im t ≤ α}`, and converging coefficientwise to a monic degree-`n` polynomial `g`.
Then every root of `g` satisfies `Im t ≤ α`. -/
theorem lemma4_half_plane_persistence {n : ℕ} (hn : 0 < n)
    {K α : ℝ} (hK : 1 ≤ K)
    (gN : ℕ → Polynomial ℂ) (g : Polynomial ℂ)
    (hmonN : ∀ N, (gN N).Monic) (hdegN : ∀ N, (gN N).natDegree = n)
    (hmon : g.Monic) (hdeg : g.natDegree = n)
    (hcoef_le : ∀ N m, m < n → ‖(gN N).coeff m‖ ≤ K)
    (hroots : ∀ N t, (gN N).eval t = 0 → t.im ≤ α)
    (hlim : ∀ m, m < n → Filter.Tendsto (fun N => (gN N).coeff m) Filter.atTop (nhds (g.coeff m))) :
    ∀ t : ℂ, g.eval t = 0 → t.im ≤ α := by
  intro t0 ht0
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) (1 + K) ∩ {z : ℂ | z.im ≤ α}) :=
    (isCompact_closedBall (0 : ℂ) (1 + K)).inter_right (isClosed_le Complex.continuous_im continuous_const)
  let D := Metric.closedBall (0 : ℂ) (1 + K) ∩ {z : ℂ | z.im ≤ α}
  have hroot_seq : ∀ N, ∃ r : Fin n → ℂ, (∀ j, r j ∈ D) ∧
      ∀ z : ℂ, (gN N).eval z = ∏ j : Fin n, (z - r j) := by
    intro N
    have hsplit : (gN N).Splits := IsAlgClosed.splits _
    have hcard : (gN N).roots.card = n := by
      rw [← hdegN N, hsplit.natDegree_eq_card_roots]
    let l := (gN N).roots.toList
    have hl_len : l.length = n := by simp [l, hcard]
    let r : Fin n → ℂ := fun j => l.get ⟨j.val, by omega⟩
    refine ⟨r, ?_, ?_⟩
    · intro j
      have hmem : r j ∈ (gN N).roots := by
        rw [← Multiset.mem_toList]
        exact List.get_mem _ _
      have hev : (gN N).eval (r j) = 0 := (Polynomial.mem_roots (hmonN N).ne_zero).mp hmem
      refine ⟨?_, hroots N (r j) hev⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact lemma4_cauchy_root_bound (hmonN N) (hdegN N) hK (hcoef_le N) hev
    · intro z
      have hprod := hsplit.eq_prod_roots_of_monic (hmonN N)
      have hev := congr_arg (Polynomial.eval z) hprod
      rw [Polynomial.eval_multiset_prod] at hev
      rw [hev]
      have hml : (gN N).roots = Multiset.ofList l := (Multiset.coe_toList _).symm
      rw [hml, Multiset.map_coe, Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
      congr 1
      apply List.ext_getElem (by simp [hl_len])
      intro i hi1 hi2
      simp [r]
  choose rN hrN_mem hrN_fac using hroot_seq
  have hcomp_pi : IsCompact (Set.univ.pi fun _ : Fin n => D) := isCompact_univ_pi fun _ => hcomp
  obtain ⟨rstar, hrstar_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    hcomp_pi.tendsto_subseq (fun N => fun j _ => hrN_mem N j)
  have hg_eq : ∀ z : ℂ, g.eval z = ∏ j : Fin n, (z - rstar j) := by
    intro z
    have ht1 : Filter.Tendsto (fun k => (gN (φ k)).eval z) Filter.atTop (nhds (g.eval z)) := by
      have hevN : ∀ k, (gN (φ k)).eval z = z ^ n + ∑ m ∈ Finset.range n, (gN (φ k)).coeff m * z ^ m := by
        intro k
        rw [Polynomial.eval_eq_sum_range, hdegN (φ k), Finset.sum_range_succ,
          ← hdegN (φ k), (hmonN (φ k)).coeff_natDegree, hdegN (φ k), one_mul, add_comm]
      have hevg : g.eval z = z ^ n + ∑ m ∈ Finset.range n, g.coeff m * z ^ m := by
        rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ,
          ← hdeg, hmon.coeff_natDegree, hdeg, one_mul, add_comm]
      simp_rw [hevN, hevg]
      refine tendsto_const_nhds.add ?_
      have htsum : ∀ s : Finset ℕ, (∀ m ∈ s, m < n) →
          Filter.Tendsto (fun k => ∑ m ∈ s, (gN (φ k)).coeff m * z ^ m) Filter.atTop
            (nhds (∑ m ∈ s, g.coeff m * z ^ m)) := by
        intro s hs
        induction s using Finset.induction with
        | empty => simpa using tendsto_const_nhds
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (((hlim a (hs a (Finset.mem_insert_self a s))).comp hφ_mono.tendsto_atTop).mul_const _).add
            (ih fun m hm => hs m (Finset.mem_insert_of_mem hm))
      exact htsum (Finset.range n) fun m hm => Finset.mem_range.mp hm
    have ht2 : Filter.Tendsto (fun k => (gN (φ k)).eval z) Filter.atTop
        (nhds (∏ j : Fin n, (z - rstar j))) := by
      simp_rw [hrN_fac]
      have htprod : ∀ s : Finset (Fin n),
          Filter.Tendsto (fun k => ∏ j ∈ s, (z - rN (φ k) j)) Filter.atTop
            (nhds (∏ j ∈ s, (z - rstar j))) := by
        intro s
        induction s using Finset.induction with
        | empty => simpa using tendsto_const_nhds
        | @insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact (tendsto_const_nhds.sub (tendsto_pi_nhds.mp hφ_tendsto a)).mul ih
      exact htprod Finset.univ
    exact tendsto_nhds_unique ht1 ht2
  have hprod0 : ∏ j : Fin n, (t0 - rstar j) = 0 := by rw [← hg_eq t0, ht0]
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod0
  have heq : t0 = rstar j := sub_eq_zero.mp hj
  rw [heq]
  exact (hrstar_mem j (Set.mem_univ _)).2

/-! ### Theorem 1: Multivariate real stability of `P_W` -/

/-- Shifted univariate polynomial `t ↦ det (diag (z + t·1) + H)`. -/
def shiftPoly {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) : Polynomial ℂ :=
  (Matrix.diagonal (fun _ : Fin n => Polynomial.X) +
    Matrix.map (diagShift H z) Polynomial.C).det

lemma shiftPoly_eval {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) (t : ℂ) :
    (shiftPoly H z).eval t = (diagShift H (fun j => z j + t)).det := by
  unfold shiftPoly
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.diagonal_apply,
    diagShift, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_C]
  by_cases h : a = b
  · subst h; simp; ring
  · simp [h]

lemma shiftPoly_natDegree_and_monic {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    (shiftPoly H z).natDegree = n ∧ (shiftPoly H z).Monic := by
  unfold shiftPoly
  let M : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
    Matrix.diagonal (fun _ : Fin n => Polynomial.X) + Matrix.map (diagShift H z) Polynomial.C
  have hM_diag : ∀ i : Fin n, M i i = Polynomial.X + Polynomial.C (diagShift H z i i) := by
    intro i; simp [M]
  have hM_off : ∀ i j : Fin n, i ≠ j → M i j = Polynomial.C (diagShift H z i j) := by
    intro i j hij; simp [M, hij]
  have hdiag_deg : ∀ i : Fin n, (M i i).natDegree = 1 := fun i => by
    rw [hM_diag]; exact Polynomial.natDegree_X_add_C _
  have hdiag_mon : ∀ i : Fin n, (M i i).Monic := fun i => by
    rw [hM_diag]; exact Polynomial.monic_X_add_C _
  have hoff_deg : ∀ i j : Fin n, i ≠ j → (M i j).natDegree = 0 := fun i j hij => by
    rw [hM_off i j hij]; exact Polynomial.natDegree_C _
  have hsum : M.det = (∏ i : Fin n, M i i) +
      ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, M (σ i) i := by
    rw [Matrix.det_apply]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun σ : Equiv.Perm (Fin n) => (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, M (σ i) i)
      (Finset.mem_univ (1 : Equiv.Perm (Fin n)))
    simp only [Equiv.Perm.sign_one, Units.val_one, one_zsmul, Equiv.Perm.coe_one, id_eq] at hsplit
    refine (Finset.sum_congr rfl fun σ _ => Units.smul_def _ _).trans hsplit.symm
  have hmain_mon : (∏ i : Fin n, M i i).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => hdiag_mon i
  have hmain_deg : (∏ i : Fin n, M i i).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => hdiag_mon i]
    simp [hdiag_deg]
  by_cases hn : n = 0
  · subst hn; simp
  have hrest_lt : (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
      (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, M (σ i) i).natDegree < n := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨Nat.pos_of_ne_zero hn, fun σ hσ => ?_⟩
    have hne1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    have hlt_prod : (∏ i : Fin n, M (σ i) i).natDegree < n := by
      obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, σ i0 ≠ i0 := by
        by_contra h; push Not at h; exact hne1 (Equiv.ext h)
      calc (∏ i : Fin n, M (σ i) i).natDegree
          ≤ ∑ i : Fin n, (M (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
        _ < ∑ _i : Fin n, 1 := by
            refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i0, Finset.mem_univ _, ?_⟩
            · by_cases hi : σ i = i
              · rw [hi, hdiag_deg i]
              · rw [hoff_deg _ _ hi]; norm_num
            · rw [hoff_deg _ _ hi0]; norm_num
        _ = n := by simp
    exact lt_of_le_of_lt (Polynomial.natDegree_smul_le _ _) hlt_prod
  change M.det.natDegree = n ∧ M.det.Monic
  rw [hsum]
  exact ⟨by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hmain_deg],
         hmain_mon.add_of_left (by
           rw [Polynomial.degree_eq_natDegree hmain_mon.ne_zero, hmain_deg]
           exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hrest_lt))⟩

private lemma finset_sum_coeff {α : Type*} (s : Finset α) (f : α → Polynomial ℂ) (k : ℕ) :
    (∑ a ∈ s, f a).coeff k = ∑ a ∈ s, (f a).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

/-- Uniform coefficient bound for `shiftPoly H z`: if every entry of `diagShift H z`
has norm ≤ `L` (`L ≥ 1`), then every coefficient of `shiftPoly H z` has norm ≤ `n! * (2 * L)^n`. -/
lemma shiftPoly_coeff_le {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ)
    {L : ℝ} (hL : 1 ≤ L) (hbound : ∀ a b : Fin n, ‖diagShift H z a b‖ ≤ L) (m : ℕ) :
    ‖(shiftPoly H z).coeff m‖ ≤ (n.factorial : ℝ) * (2 * L) ^ n := by
  unfold shiftPoly
  let M : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
    Matrix.diagonal (fun _ : Fin n => Polynomial.X) + Matrix.map (diagShift H z) Polynomial.C
  change ‖M.det.coeff m‖ ≤ (n.factorial : ℝ) * (2 * L) ^ n
  rw [Matrix.det_apply, finset_sum_coeff]
  have hprod_bound : ∀ (s : Finset (Fin n)) (f : Fin n → Polynomial ℂ),
      (∀ i ∈ s, ∀ k, ‖(f i).coeff k‖ ≤ L) →
      (∀ i ∈ s, (f i).natDegree ≤ 1) →
      ∀ k, ‖(∏ i ∈ s, f i).coeff k‖ ≤ (2 * L) ^ s.card := by
    intro s f hcf hdf
    induction s using Finset.induction with
    | empty =>
      intro k; simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
      by_cases hk : k = 0 <;> simp [hk, Polynomial.coeff_one]
    | @insert a s ha ih =>
      intro k
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ',
        Polynomial.coeff_mul]
      have hterm_le : ∀ x ∈ Finset.antidiagonal k,
          ‖(f a).coeff x.1 * (∏ i ∈ s, f i).coeff x.2‖ ≤ L * (2 * L) ^ s.card := by
        intro x _
        rw [norm_mul]
        exact mul_le_mul (hcf a (Finset.mem_insert_self a s) x.1)
          (ih (fun i hi => hcf i (Finset.mem_insert_of_mem hi))
              (fun i hi => hdf i (Finset.mem_insert_of_mem hi)) x.2)
          (norm_nonneg _) (by linarith)
      have hnz : ((Finset.antidiagonal k).filter (fun x => x.1 ≤ 1)).card ≤ 2 := by
        refine le_trans (Finset.card_le_card (t := ({(0, k), (1, k - 1)} : Finset (ℕ × ℕ))) ?_) ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx
          have : x.1 = 0 ∨ x.1 = 1 := by omega
          rcases this with h0 | h1
          · simp [Prod.ext_iff, h0, show x.2 = k by omega]
          · simp [Prod.ext_iff, h1, show x.2 = k - 1 by omega]
        · exact le_trans (Finset.card_insert_le _ _) (by simp)
      calc ‖∑ x ∈ Finset.antidiagonal k, (f a).coeff x.1 * (∏ i ∈ s, f i).coeff x.2‖
          = ‖∑ x ∈ (Finset.antidiagonal k).filter (fun x => x.1 ≤ 1),
              (f a).coeff x.1 * (∏ i ∈ s, f i).coeff x.2‖ := by
            congr 1; symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
            simp only [Finset.mem_filter, not_and, not_le] at hnot
            have hdeg := hdf a (Finset.mem_insert_self a s)
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (hnot hx)), zero_mul]
        _ ≤ ∑ x ∈ (Finset.antidiagonal k).filter (fun x => x.1 ≤ 1),
              ‖(f a).coeff x.1 * (∏ i ∈ s, f i).coeff x.2‖ := norm_sum_le _ _
        _ ≤ ∑ _x ∈ (Finset.antidiagonal k).filter (fun x => x.1 ≤ 1), L * (2 * L) ^ s.card :=
            Finset.sum_le_sum fun x hx => hterm_le x (Finset.mem_filter.mp hx).1
        _ = (((Finset.antidiagonal k).filter (fun x => x.1 ≤ 1)).card : ℝ) *
              (L * (2 * L) ^ s.card) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (L * (2 * L) ^ s.card) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hnz) (by positivity)
        _ = (2 * L) * (2 * L) ^ s.card := by ring
  have h1 : ∀ i j : Fin n, ∀ k, ‖(M i j).coeff k‖ ≤ L := by
    intro i j k
    simp only [M, Matrix.add_apply, Matrix.diagonal_apply, Matrix.map_apply]
    by_cases h : i = j
    · subst h
      by_cases hk0 : k = 0
      · subst hk0; simp [hbound i i]
      · by_cases hk1 : k = 1
        · subst hk1; simp [hL]
        · simp [Polynomial.coeff_X, Polynomial.coeff_C, hk0, Ne.symm hk1]; linarith
    · by_cases hk0 : k = 0
      · subst hk0; simp [h, hbound i j]
      · simp [h, Polynomial.coeff_C, hk0]; linarith
  have h2 : ∀ i j : Fin n, (M i j).natDegree ≤ 1 := by
    intro i j
    simp only [M, Matrix.add_apply, Matrix.diagonal_apply, Matrix.map_apply]
    by_cases h : i = j
    · subst h; simp [Polynomial.natDegree_X_add_C]
    · simp [h, Polynomial.natDegree_C]
  calc ‖∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, M (σ i) i).coeff m‖
      ≤ ∑ σ : Equiv.Perm (Fin n), ‖((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, M (σ i) i).coeff m‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (2 * L) ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hsign : ‖((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, M (σ i) i).coeff m‖ =
            ‖(∏ i : Fin n, M (σ i) i).coeff m‖ := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign]
        simpa using hprod_bound Finset.univ (fun i => M (σ i) i)
          (fun i _ => h1 (σ i) i) (fun i _ => h2 (σ i) i) m
    _ = (n.factorial : ℝ) * (2 * L) ^ n := by
        simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]

/-- **Theorem 1 (Multivariate real stability of `P_W`):**
For every `n ≥ 0`, every real symmetric zero-diagonal matrix `W`, and every `z ∈ ℍ^n`,
`P_W(z) ≠ 0`. -/
theorem theorem1_multivariate_real_stability {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsSymZeroDiag W)
    {z : Fin n → ℂ} (hz : InUHP z) :
    permAvg W z ≠ 0 := by
  cases n with
  | zero =>
    unfold permAvg; simp
  | succ m =>
    let n := m + 1
    let gN (N : ℕ) : Polynomial ℂ :=
      Polynomial.C ((N : ℂ) ^ n)⁻¹ *
        ∑ u : Fin n → Fin N, shiftPoly (hermLift W (fun i => ((u i).val : ℝ))) z
    let g : Polynomial ℂ :=
      Polynomial.C ((n.factorial : ℂ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), shiftPoly (hermLift W (fun i => ((σ i).val : ℝ))) z
    have havg_mon_deg : ∀ {α : Type} [Fintype α] (s : Finset α) (hs : s.Nonempty)
        (f : α → Polynomial ℂ),
        (∀ a ∈ s, (f a).natDegree = n ∧ (f a).Monic) →
        (Polynomial.C ((s.card : ℂ))⁻¹ * ∑ a ∈ s, f a).natDegree = n ∧
        (Polynomial.C ((s.card : ℂ))⁻¹ * ∑ a ∈ s, f a).Monic := by
      intro α _ s hs f hf
      have hcard_ne : (s.card : ℂ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
      have hcoeff_n : (∑ a ∈ s, f a).coeff n = (s.card : ℂ) := by
        rw [finset_sum_coeff]
        calc ∑ a ∈ s, (f a).coeff n = ∑ _a ∈ s, (1 : ℂ) := by
              refine Finset.sum_congr rfl fun a ha => ?_
              rw [← (hf a ha).1]; exact (hf a ha).2.coeff_natDegree
          _ = (s.card : ℂ) := by simp
      have hdeg_le : (∑ a ∈ s, f a).natDegree ≤ n :=
        le_trans (Polynomial.natDegree_sum_le _ _)
          (by rw [Finset.fold_max_le]; exact ⟨Nat.zero_le _, fun a ha => le_of_eq (hf a ha).1⟩)
      have hdeg_eq : (∑ a ∈ s, f a).natDegree = n :=
        le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_n]; exact hcard_ne))
      have hdeg_c : (Polynomial.C ((s.card : ℂ))⁻¹ * ∑ a ∈ s, f a).natDegree = n := by
        rw [Polynomial.natDegree_C_mul (inv_ne_zero hcard_ne), hdeg_eq]
      refine ⟨hdeg_c, ?_⟩
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_c, Polynomial.coeff_C_mul, hcoeff_n,
        inv_mul_cancel₀ hcard_ne]
    -- Use gN_shift N = gN (N + 1) so N + 1 ≥ 1 everywhere.
    let gN' (k : ℕ) : Polynomial ℂ := gN (k + n)
    have hmon_deg_N : ∀ k, (gN' k).natDegree = n ∧ (gN' k).Monic := by
      intro k
      have hs : (Finset.univ : Finset (Fin n → Fin (k + n))).Nonempty := by
        refine ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
      have h := havg_mon_deg Finset.univ hs
        (fun u : Fin n → Fin (k + n) => shiftPoly (hermLift W (fun i => ((u i).val : ℝ))) z)
        (fun u _ => shiftPoly_natDegree_and_monic _ _)
      simpa [gN', gN, Fintype.card_fun, Fintype.card_fin] using h
    have hmon_deg_g : g.natDegree = n ∧ g.Monic := by
      have hs : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨1, Finset.mem_univ _⟩
      have h := havg_mon_deg Finset.univ hs
        (fun σ : Equiv.Perm (Fin n) => shiftPoly (hermLift W (fun i => ((σ i).val : ℝ))) z)
        (fun σ _ => shiftPoly_natDegree_and_monic _ _)
      simpa [g, Fintype.card_perm, Fintype.card_fin] using h
    -- Uniform entry bound L = 1 + ∑ ‖z j‖ + ∑ |W a b|.
    let L : ℝ := 1 + (∑ j : Fin n, ‖z j‖) + (∑ a : Fin n, ∑ b : Fin n, |W a b|)
    have hL_ge1 : 1 ≤ L := by
      dsimp only [L]
      have h1 : 0 ≤ ∑ j : Fin n, ‖z j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h2 : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, |W a b| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hentry : ∀ (u : Fin n → ℝ) (a b : Fin n),
        ‖diagShift (hermLift W u) z a b‖ ≤ L := by
      intro u a b
      simp only [diagShift, Matrix.add_apply, Matrix.diagonal_apply, hermLift]
      have hWab : |W a b| ≤ ∑ x : Fin n, ∑ y : Fin n, |W x y| := by
        have h1 : |W a b| ≤ ∑ y : Fin n, |W a y| :=
          Finset.single_le_sum (fun y _ => abs_nonneg (W a y)) (Finset.mem_univ b)
        have h2 : ∑ y : Fin n, |W a y| ≤ ∑ x : Fin n, ∑ y : Fin n, |W x y| :=
          Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => abs_nonneg (W x y))
            (Finset.mem_univ a)
        exact le_trans h1 h2
      have hza : ‖z a‖ ≤ ∑ j : Fin n, ‖z j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ a)
      have hsgn : |signMat u a b| ≤ 1 := by unfold signMat; split_ifs <;> norm_num
      have hH : ‖Complex.I * ((W a b * signMat u a b : ℝ) : ℂ)‖ ≤ |W a b| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        calc |W a b| * |signMat u a b| ≤ |W a b| * 1 :=
              mul_le_mul_of_nonneg_left hsgn (abs_nonneg _)
          _ = |W a b| := mul_one _
      by_cases h : a = b
      · subst h
        simp only [↓reduceIte]
        have := norm_add_le (z a) (Complex.I * ((W a a * signMat u a a : ℝ) : ℂ))
        linarith [hH, hza, hWab]
      · simp only [h, ↓reduceIte, zero_add]
        have h1 : 0 ≤ ∑ j : Fin n, ‖z j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith [hH, hWab]
    let K : ℝ := (n.factorial : ℝ) * (2 * L) ^ n
    have hK_ge1 : 1 ≤ K := by
      have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have hLn : (1 : ℝ) ≤ (2 * L) ^ n := one_le_pow₀ (by linarith)
      nlinarith
    have hcoef_N : ∀ k l, l < n → ‖(gN' k).coeff l‖ ≤ K := by
      intro k l _
      dsimp only [gN', gN]
      rw [Polynomial.coeff_C_mul, finset_sum_coeff, norm_mul, norm_inv, norm_pow,
        Complex.norm_natCast]
      have hpos : (0 : ℝ) < ((k + n : ℕ) : ℝ) ^ n := by positivity
      calc (((k + n : ℕ) : ℝ) ^ n)⁻¹ * ‖∑ u : Fin n → Fin (k + n),
              (shiftPoly (hermLift W (fun i => ((u i).val : ℝ))) z).coeff l‖
          ≤ (((k + n : ℕ) : ℝ) ^ n)⁻¹ * ∑ u : Fin n → Fin (k + n),
              ‖(shiftPoly (hermLift W (fun i => ((u i).val : ℝ))) z).coeff l‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ (((k + n : ℕ) : ℝ) ^ n)⁻¹ * ∑ _u : Fin n → Fin (k + n), K := by
            gcongr with u _
            exact shiftPoly_coeff_le _ _ hL_ge1 (hentry _) l
        _ = K := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow]
            field_simp [hpos.ne']
    have hcoef_g : ∀ l, ‖g.coeff l‖ ≤ K := by
      intro l
      dsimp only [g]
      rw [Polynomial.coeff_C_mul, finset_sum_coeff, norm_mul, norm_inv,
        Complex.norm_natCast]
      have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      calc (n.factorial : ℝ)⁻¹ * ‖∑ σ : Equiv.Perm (Fin n),
              (shiftPoly (hermLift W (fun i => ((σ i).val : ℝ))) z).coeff l‖
          ≤ (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
              ‖(shiftPoly (hermLift W (fun i => ((σ i).val : ℝ))) z).coeff l‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ (n.factorial : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin n), K := by
            gcongr with σ _
            exact shiftPoly_coeff_le _ _ hL_ge1 (hentry _) l
        _ = K := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
            field_simp [hpos.ne']
    -- Coefficientwise convergence via Lemma 3.
    have hlim : ∀ l, l < n → Filter.Tendsto (fun k => (gN' k).coeff l) Filter.atTop (nhds (g.coeff l)) := by
      intro l _
      refine Metric.tendsto_atTop.mpr fun ε hε => ?_
      let C : ℝ := 2 * (n.choose 2 : ℝ) * K
      obtain ⟨k0, hk0⟩ := exists_nat_gt (C / ε)
      refine ⟨k0, fun k hk => ?_⟩
      set N := k + n
      have hN_pos : 0 < N := by omega
      have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      let Iset := Finset.univ.filter (fun u : Fin n → Fin N => Function.Injective u)
      let Tset := Finset.univ.filter (fun u : Fin n → Fin N => ¬ Function.Injective u)
      have hpart : ∀ f : (Fin n → Fin N) → ℂ,
          ∑ u : Fin n → Fin N, f u = ∑ u ∈ Iset, f u + ∑ u ∈ Tset, f u := by
        intro f
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1; ext u; simp [em]
      have hcard_part : Iset.card + Tset.card = N ^ n := by
        have := hpart (fun _ => (1 : ℂ))
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at this
        have h : (N ^ n : ℂ) = (Iset.card : ℂ) + (Tset.card : ℂ) := by exact_mod_cast this
        exact_mod_cast h.symm
      let qc (S : Matrix (Fin n) (Fin n) ℝ) : ℂ :=
        (shiftPoly (fun a b => Complex.I * ((W a b * S a b : ℝ) : ℂ)) z).coeff l
      have hI_sum : ∑ u ∈ Iset, qc (signMat (fun i => ((u i).val : ℝ))) =
          (Iset.card : ℂ) * g.coeff l := by
        rw [lemma3_injective_sum_eq qc]
        have hI_card : Iset.card = N.choose n * n.factorial := by
          have := lemma3_injective_sum_eq (n := n) (N := N) (fun _ => (1 : ℂ))
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, mul_one] at this
          exact_mod_cast this
        rw [hI_card]
        dsimp only [g]
        rw [Polynomial.coeff_C_mul, finset_sum_coeff]
        have hfac_ne : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
        push_cast; field_simp [hfac_ne]; rfl
      have hdiff_eq : (gN' k).coeff l - g.coeff l =
          ((N : ℂ) ^ n)⁻¹ * ∑ u ∈ Tset, (qc (signMat (fun i => ((u i).val : ℝ))) - g.coeff l) := by
        dsimp only [gN', gN]
        rw [Polynomial.coeff_C_mul, finset_sum_coeff]
        change ((N : ℂ) ^ n)⁻¹ * ∑ u : Fin n → Fin N, qc (signMat (fun i => ((u i).val : ℝ))) -
            g.coeff l = _
        rw [hpart, hI_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hNpow_ne : (N : ℂ) ^ n ≠ 0 := by exact_mod_cast (pow_pos hN_pos n).ne'
        have hcp : (Iset.card : ℂ) + (Tset.card : ℂ) = (N : ℂ) ^ n := by exact_mod_cast hcard_part
        have hcancel : (N : ℂ) ^ n * ((N : ℂ) ^ n)⁻¹ = 1 := mul_inv_cancel₀ hNpow_ne
        calc ((N : ℂ) ^ n)⁻¹ * ((Iset.card : ℂ) * g.coeff l +
                ∑ u ∈ Tset, qc (signMat (fun i => ((u i).val : ℝ)))) - g.coeff l
            = ((N : ℂ) ^ n)⁻¹ * ((Iset.card : ℂ) * g.coeff l +
                ∑ u ∈ Tset, qc (signMat (fun i => ((u i).val : ℝ))) -
                ((N : ℂ) ^ n) * g.coeff l) := by
              rw [mul_sub, ← mul_assoc, mul_comm ((N : ℂ) ^ n)⁻¹ ((N : ℂ) ^ n), hcancel, one_mul]
          _ = ((N : ℂ) ^ n)⁻¹ * (∑ u ∈ Tset, qc (signMat (fun i => ((u i).val : ℝ))) -
                (Tset.card : ℂ) * g.coeff l) := by
              congr 1; linear_combination (g.coeff l) * hcp
      rw [dist_eq_norm, hdiff_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      have hT_le : (Tset.card : ℝ) ≤ (n.choose 2 : ℝ) * (N : ℝ) ^ (n - 1) := by
        exact_mod_cast lemma3_tie_card_le n N
      have hNpow : (N : ℝ) ^ n = (N : ℝ) ^ (n - 1) * (N : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_pos m)]
      have hbound_diff : ((N : ℝ) ^ n)⁻¹ *
          ‖∑ u ∈ Tset, (qc (signMat (fun i => ((u i).val : ℝ))) - g.coeff l)‖ ≤ C / (N : ℝ) := by
        calc ((N : ℝ) ^ n)⁻¹ * ‖∑ u ∈ Tset, (qc (signMat (fun i => ((u i).val : ℝ))) - g.coeff l)‖
            ≤ ((N : ℝ) ^ n)⁻¹ * ∑ u ∈ Tset, ‖qc (signMat (fun i => ((u i).val : ℝ))) - g.coeff l‖ := by
              gcongr; exact norm_sum_le _ _
          _ ≤ ((N : ℝ) ^ n)⁻¹ * ∑ _u ∈ Tset, (2 * K) := by
              gcongr with u _
              have h1 : ‖qc (signMat (fun i => ((u i).val : ℝ)))‖ ≤ K :=
                shiftPoly_coeff_le _ _ hL_ge1 (hentry _) l
              have h2 : ‖g.coeff l‖ ≤ K := hcoef_g l
              calc ‖qc (signMat (fun i => ((u i).val : ℝ))) - g.coeff l‖
                  ≤ ‖qc (signMat (fun i => ((u i).val : ℝ)))‖ + ‖g.coeff l‖ := norm_sub_le _ _
                _ ≤ 2 * K := by linarith
          _ = ((N : ℝ) ^ n)⁻¹ * ((Tset.card : ℝ) * (2 * K)) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((N : ℝ) ^ n)⁻¹ * (((n.choose 2 : ℝ) * (N : ℝ) ^ (n - 1)) * (2 * K)) := by gcongr
          _ = C / (N : ℝ) := by
              dsimp only [C]; rw [hNpow]
              have h1 : (N : ℝ) ^ (n - 1) ≠ 0 := by positivity
              field_simp [h1, hNR_pos.ne']
      refine lt_of_le_of_lt hbound_diff ?_
      have hgt : C / ε < (N : ℝ) := lt_of_lt_of_le hk0 (by exact_mod_cast (by omega : k0 ≤ N))
      rw [div_lt_iff₀ hNR_pos]
      rw [div_lt_iff₀ hε] at hgt
      linarith
    -- Pick δ = min_j Im(z j) > 0.
    let δ : ℝ := (Finset.univ.image fun j : Fin n => (z j).im).min'
      (Finset.image_nonempty.mpr ⟨0, Finset.mem_univ _⟩)
    have hδ_pos : 0 < δ := by
      have hmem := Finset.min'_mem (Finset.univ.image fun j : Fin n => (z j).im)
        (Finset.image_nonempty.mpr ⟨0, Finset.mem_univ _⟩)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      change 0 < (Finset.univ.image fun j : Fin n => (z j).im).min' _
      rw [← hj]; exact hz j
    have hδ_le : ∀ j : Fin n, δ ≤ (z j).im := fun j =>
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    -- Every root of gN' k has Im t ≤ -δ by Lemma 2.
    have hroots_N : ∀ k t, (gN' k).eval t = 0 → t.im ≤ -δ := by
      intro k t ht
      by_contra hgt; push Not at hgt
      have hz_shift : InUHP (fun j => z j + t) := fun j => by
        rw [Complex.add_im]; linarith [hδ_le j]
      have hne := lemma2_gridAvg_ne_zero (k + n) (by omega) n W hW 0 (Nat.zero_le n)
        (fun i => i.elim0) (fun j => z j + t) hz_shift
      have hev : (gN' k).eval t = gridAvg (k + n) W 0 (Nat.zero_le n) (fun i => i.elim0)
          (fun j => z j + t) := by
        dsimp only [gN', gN, gridAvg]
        rw [Polynomial.eval_mul, Polynomial.eval_C,
          ← Polynomial.coe_evalRingHom, map_sum]
        simp_rw [Polynomial.coe_evalRingHom, shiftPoly_eval]
        simp only [Nat.sub_zero]
        congr 1
      exact hne (hev ▸ ht)
    -- Apply Lemma 4 with α = -δ to conclude g(0) ≠ 0.
    have hpers := lemma4_half_plane_persistence (Nat.succ_pos m) hK_ge1 gN' g
      (fun k => (hmon_deg_N k).2) (fun k => (hmon_deg_N k).1)
      hmon_deg_g.2 hmon_deg_g.1 hcoef_N hroots_N hlim
    intro hzero
    have hg0 : g.eval 0 = 0 := by
      dsimp only [g]
      rw [Polynomial.eval_mul, Polynomial.eval_C,
        ← Polynomial.coe_evalRingHom, map_sum]
      simp_rw [Polynomial.coe_evalRingHom, shiftPoly_eval, add_zero]
      exact hzero
    have := hpers 0 hg0
    simp only [Complex.zero_im] at this
    linarith

/-! ### Theorem 2: Proof of Mira-Albanés Conjecture 6.6 -/

open Classical in
/-- The labelling-averaged matching polynomial `Ā(G; x, -1)` evaluated at `x ∈ ℂ`. -/
def avgMatchPoly {n : ℕ} (G : SimpleGraph (Fin n)) (x : ℂ) : ℂ :=
  permAvg (G.adjMatrix ℝ) (fun _ => x)

open Classical in
lemma adjMatrix_isSymZeroDiag {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsSymZeroDiag (G.adjMatrix ℝ) := by
  refine ⟨G.isSymm_adjMatrix, fun i => ?_⟩
  simp [SimpleGraph.adjMatrix_apply]

/-- **Theorem 2 (Proof of Mira-Albanés Conjecture 6.6, arXiv:2612.29742v1):**
For every finite simple graph `G` on `n` vertices, every complex root `x` of
`Ā(G; x, -1)` is real (`x.im = 0`). -/
theorem theorem2_mira_albanes_conj66 {n : ℕ} (G : SimpleGraph (Fin n))
    {x : ℂ} (hx : avgMatchPoly G x = 0) :
    x.im = 0 := by
  have hW := adjMatrix_isSymZeroDiag G
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hconj : avgMatchPoly G (conj x) = 0 := by
      unfold avgMatchPoly permAvg at hx ⊢
      have := congr_arg conj hx
      rw [map_zero, map_mul, map_inv₀, Complex.conj_natCast, map_sum] at this
      rw [← this]
      congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
      exact (lemma1_hermitian_conj (hermLift_isHermitian hW.1 _) (fun _ => x)).symm
    have hz : InUHP (fun _ : Fin n => conj x) := fun _ => by simp; linarith
    exact theorem1_multivariate_real_stability hW hz hconj
  · have hz : InUHP (fun _ : Fin n => x) := fun _ => hgt
    exact theorem1_multivariate_real_stability hW hz hx

/-! ### Proposition 12: Max-degree root enclosure (Gershgorin / diagonal dominance) -/

/-- **Proposition 12 (Root enclosure):**
For any symmetric zero-diagonal `W` with row `ℓ₁`-norm at most `Δ`, every complex `x`
with `|x| > Δ` satisfies `permAvg W (fun _ => x) ≠ 0`. In particular, all real roots
of `Ā(G; x, -1)` lie in `[-Δ(G), Δ(G)]`. -/
theorem prop12_root_enclosure {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymZeroDiag W) {Δ : ℝ} (hΔ : ∀ i : Fin n, ∑ j : Fin n, |W i j| ≤ Δ)
    {x : ℝ} (hx : Δ < |x|) :
    permAvg W (fun _ => (x : ℂ)) ≠ 0 := by
  -- Every summand det(xI + H(W; σ)) has sign (+1) for x > Δ and (-1)^n for x < -Δ,
  -- because for every t ∈ ℝ with |t| > Δ, xI + H is strictly positive/negative definite!
  have hquad_bound : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → ℂ),
      |(star v ⬝ᵥ (hermLift W (fun i => ((σ i).val : ℝ)) *ᵥ v)).re| ≤
        Δ * ∑ i : Fin n, ‖v i‖ ^ 2 := by
    intro σ v
    let H := hermLift W (fun i => ((σ i).val : ℝ))
    have hnorm_le : ‖star v ⬝ᵥ (H *ᵥ v)‖ ≤ ∑ i : Fin n, ∑ j : Fin n, |W i j| * (‖v i‖ * ‖v j‖) := by
      calc ‖star v ⬝ᵥ (H *ᵥ v)‖
          = ‖∑ i : Fin n, ∑ j : Fin n, conj (v i) * H i j * v j‖ := by
            simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
        _ ≤ ∑ i : Fin n, ‖∑ j : Fin n, conj (v i) * H i j * v j‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖conj (v i) * H i j * v j‖ :=
            Finset.sum_le_sum fun _ _ => norm_sum_le _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |W i j| * (‖v i‖ * ‖v j‖) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_conj]
            have hsgn : |signMat (fun i => ((σ i).val : ℝ)) i j| ≤ 1 := by
              unfold signMat; split_ifs <;> norm_num
            have hHij : ‖H i j‖ ≤ |W i j| := by
              dsimp only [H, hermLift]
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _) hsgn
            calc ‖v i‖ * ‖H i j‖ * ‖v j‖ = ‖H i j‖ * (‖v i‖ * ‖v j‖) := by ring
              _ ≤ |W i j| * (‖v i‖ * ‖v j‖) := mul_le_mul_of_nonneg_right hHij (by positivity)
    have hamgm : ∑ i : Fin n, ∑ j : Fin n, |W i j| * (‖v i‖ * ‖v j‖) ≤
        Δ * ∑ i : Fin n, ‖v i‖ ^ 2 := by
      have h1 : ∀ i j : Fin n, |W i j| * (‖v i‖ * ‖v j‖) ≤
          |W i j| * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2) := fun i j =>
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]) (abs_nonneg _)
      calc ∑ i, ∑ j, |W i j| * (‖v i‖ * ‖v j‖)
          ≤ ∑ i, ∑ j, |W i j| * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
        _ = (1 / 2) * (∑ i, (∑ j, |W i j|) * ‖v i‖ ^ 2) +
            (1 / 2) * (∑ j, (∑ i, |W i j|) * ‖v j‖ ^ 2) := by
            have hstep : ∀ i j : Fin n, |W i j| * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2) =
                (1 / 2) * (|W i j| * ‖v i‖ ^ 2) + (1 / 2) * (|W i j| * ‖v j‖ ^ 2) :=
              fun _ _ => by ring
            simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
            congr 2
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul Finset.univ _ _).symm
        _ ≤ (1 / 2) * (∑ i, Δ * ‖v i‖ ^ 2) + (1 / 2) * (∑ j, Δ * ‖v j‖ ^ 2) := by
            gcongr with i _ j _
            · exact hΔ i
            · have hsym : ∑ i, |W i j| = ∑ i, |W j i| :=
                Finset.sum_congr rfl fun i _ => by
                  have := congr_fun (congr_fun hW.1.eq i) j
                  simp [Matrix.transpose_apply] at this; rw [this]
              rw [hsym]; exact hΔ j
        _ = Δ * ∑ i, ‖v i‖ ^ 2 := by rw [← Finset.mul_sum]; ring
    exact le_trans (Complex.abs_re_le_norm _) (le_trans hnorm_le hamgm)
  -- For every y > Δ and every σ, det(yI + H(W; σ)) is real and strictly positive
  -- (by IVT on the real polynomial t ↦ Re(det(tI + H(W; σ))), which never vanishes on (Δ, ∞) and → +∞).
  have hpos_of_gt : ∀ y : ℝ, Δ < y → 0 < (permAvg W (fun _ => (y : ℂ))).re := by
    intro y hy
    have hdet_pos : ∀ σ : Equiv.Perm (Fin n),
        0 < ((diagShift (hermLift W (fun i => ((σ i).val : ℝ))) (fun _ => (y : ℂ))).det).re := by
      intro σ
      let H := hermLift W (fun i => ((σ i).val : ℝ))
      have hH := hermLift_isHermitian hW.1 (fun i => ((σ i).val : ℝ))
      let f : ℝ → ℝ := fun t => ((diagShift H (fun _ => (t : ℂ))).det).re
      have hdet_ne : ∀ t : ℝ, Δ < t → (diagShift H (fun _ => (t : ℂ))).det ≠ 0 := by
        intro t ht hdet
        obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
        have hquad : star v ⬝ᵥ (diagShift H (fun _ => (t : ℂ)) *ᵥ v) = 0 := by
          rw [hv_ker, dotProduct_zero]
        have hsplit : star v ⬝ᵥ (diagShift H (fun _ => (t : ℂ)) *ᵥ v) =
            ((t * ∑ i : Fin n, ‖v i‖ ^ 2 : ℝ) : ℂ) + (star v ⬝ᵥ (H *ᵥ v)) := by
          simp only [diagShift, Matrix.add_mulVec, dotProduct_add]
          congr 1
          simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def,
            Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have : conj (v i) * ((t : ℂ) * v i) = (t : ℂ) * (conj (v i) * v i) := by ring
          rw [this, Complex.conj_mul']
        have hre : t * ∑ i : Fin n, ‖v i‖ ^ 2 + (star v ⬝ᵥ (H *ᵥ v)).re = 0 := by
          have := congr_arg Complex.re hquad
          rw [hsplit, Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
          exact this
        have hnorm_pos : 0 < ∑ i : Fin n, ‖v i‖ ^ 2 := by
          obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, v i0 ≠ 0 := by
            by_contra h; push Not at h; exact hv_ne (funext h)
          exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
            ⟨i0, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi0)⟩
        linarith [(abs_le.mp (hquad_bound σ v)).1, mul_lt_mul_of_pos_right ht hnorm_pos]
      have hf_ne : ∀ t : ℝ, Δ < t → f t ≠ 0 := by
        intro t ht hf0
        have him0 : ((diagShift H (fun _ => (t : ℂ))).det).im = 0 := by
          have hself := lemma1_hermitian_conj hH (fun _ => (t : ℂ))
          simp only [Complex.conj_ofReal] at hself
          exact Complex.conj_eq_iff_im.mp hself
        exact hdet_ne t ht (Complex.ext hf0 him0)
      -- At large T, f(T) > 0 because shiftPoly H 0 is monic of degree n.
      let p : Polynomial ℂ := shiftPoly H 0
      obtain ⟨hdeg, hmon⟩ := shiftPoly_natDegree_and_monic H 0
      have hpos_large : ∃ T : ℝ, y < T ∧ 0 < f T := by
        cases n with
        | zero => exact ⟨y + 1, by linarith, by simp [f, diagShift]⟩
        | succ m =>
          let L : ℝ := 1 + ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ‖H a b‖
          let K : ℝ := ((m + 1).factorial : ℝ) * (2 * L) ^ (m + 1)
          have hL1 : 1 ≤ L := by
            dsimp [L]; linarith [Finset.sum_nonneg (s := Finset.univ) fun a _ =>
              Finset.sum_nonneg (s := Finset.univ) fun b _ => norm_nonneg (H a b)]
          have hK1 : 1 ≤ K := by
            have h1 : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
            have h2 : (1 : ℝ) ≤ (2 * L) ^ (m + 1) := one_le_pow₀ (by linarith)
            nlinarith
          let T : ℝ := max (y + 1) (2 + K)
          refine ⟨T, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
          have hT_gt : 1 + K < T := lt_of_lt_of_le (by linarith) (le_max_right _ _)
          have hpT : (diagShift H (fun _ => (T : ℂ))).det = p.eval (T : ℂ) := by
            simpa [p] using (shiftPoly_eval H 0 (T : ℂ)).symm
          have hlow : p.eval (T : ℂ) = (T : ℂ) ^ (m + 1) +
              ∑ k ∈ Finset.range (m + 1), p.coeff k * (T : ℂ) ^ k := by
            rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ,
              ← hdeg, hmon.coeff_natDegree, hdeg, one_mul, add_comm]
          have hbound_rest : ‖∑ k ∈ Finset.range (m + 1), p.coeff k * (T : ℂ) ^ k‖ < T ^ (m + 1) := by
            have hTpos : 0 < T := by linarith
            have hT1 : 1 < T := by linarith
            have hentry : ∀ a b, ‖diagShift H 0 a b‖ ≤ L := fun a b => by
              simp only [diagShift, Matrix.add_apply, Matrix.diagonal_apply, Pi.zero_apply,
                ite_self, zero_add]
              have h1 : ‖H a b‖ ≤ ∑ b' : Fin (m + 1), ‖H a b'‖ :=
                Finset.single_le_sum (fun b' _ => norm_nonneg (H a b')) (Finset.mem_univ b)
              have h2 : ∑ b' : Fin (m + 1), ‖H a b'‖ ≤
                  ∑ a' : Fin (m + 1), ∑ b' : Fin (m + 1), ‖H a' b'‖ :=
                Finset.single_le_sum
                  (fun a' _ => Finset.sum_nonneg fun b' _ => norm_nonneg (H a' b'))
                  (Finset.mem_univ a)
              change ‖H a b‖ ≤ 1 + ∑ a' : Fin (m + 1), ∑ b' : Fin (m + 1), ‖H a' b'‖
              linarith
            calc ‖∑ k ∈ Finset.range (m + 1), p.coeff k * (T : ℂ) ^ k‖
                ≤ ∑ k ∈ Finset.range (m + 1), ‖p.coeff k‖ * T ^ k := by
                  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
                  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hTpos.le]
              _ ≤ ∑ k ∈ Finset.range (m + 1), K * T ^ k :=
                  Finset.sum_le_sum fun k _ =>
                    mul_le_mul_of_nonneg_right (shiftPoly_coeff_le H 0 hL1 hentry k) (by positivity)
              _ = K * ((T ^ (m + 1) - 1) / (T - 1)) := by
                  rw [← Finset.mul_sum, geom_sum_eq (ne_of_gt hT1)]
              _ < K * (T ^ (m + 1) / K) := by
                  refine mul_lt_mul_of_pos_left ?_ (by linarith)
                  calc (T ^ (m + 1) - 1) / (T - 1) < T ^ (m + 1) / (T - 1) :=
                        div_lt_div_of_pos_right (by linarith) (by linarith)
                    _ < T ^ (m + 1) / K :=
                        div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
              _ = T ^ (m + 1) := mul_div_cancel₀ _ (by linarith)
          dsimp [f]; rw [hpT, hlow, Complex.add_re,
            show ((T : ℂ) ^ (m + 1)).re = T ^ (m + 1) by rw [← Complex.ofReal_pow, Complex.ofReal_re]]
          have hre_ge := neg_abs_le ((∑ k ∈ Finset.range (m + 1), p.coeff k * (T : ℂ) ^ k).re)
          have hre_le := Complex.abs_re_le_norm (∑ k ∈ Finset.range (m + 1), p.coeff k * (T : ℂ) ^ k)
          linarith
      obtain ⟨T, hyT, hfT⟩ := hpos_large
      have hf_cont : Continuous f := by
        dsimp [f]
        refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
        refine continuous_pi fun a => continuous_pi fun b => ?_
        simp only [diagShift, Matrix.add_apply, Matrix.diagonal_apply]
        by_cases h : a = b
        · subst h; simp only [↓reduceIte]; exact Complex.continuous_ofReal.add continuous_const
        · simp only [h, ↓reduceIte]; exact continuous_const
      by_contra hle; push Not at hle
      have hlt : f y < 0 := lt_of_le_of_ne hle (hf_ne y hy)
      obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hyT.le hf_cont.continuousOn ⟨hlt.le, hfT.le⟩
      exact hf_ne c (lt_of_lt_of_le hy hc.1) hfc
    unfold permAvg
    rw [show ((n.factorial : ℂ))⁻¹ = (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
    exact mul_pos (by positivity) (Finset.sum_pos (fun σ _ => hdet_pos σ) ⟨1, Finset.mem_univ _⟩)
  intro hzero
  cases n with
  | zero => unfold permAvg at hzero; simp at hzero
  | succ m =>
    have hΔnn : 0 ≤ Δ := le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hΔ 0)
    rcases lt_or_gt_of_ne (fun hx0 => by rw [hx0, abs_zero] at hx; linarith : x ≠ 0) with hxneg | hxpos
    · have hpos := hpos_of_gt (-x) (by rwa [abs_of_neg hxneg] at hx)
      have hsym : permAvg W (fun _ => ((-x : ℝ) : ℂ)) =
          (-1 : ℂ) ^ (m + 1) * permAvg W (fun _ => (x : ℂ)) := by
        unfold permAvg
        rw [mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun σ _ => σ.trans Fin.revPerm) (fun _ _ => Finset.mem_univ _)
          (fun σ1 _ σ2 _ h => Equiv.ext fun i => by
            have := congr_arg (fun τ : Equiv.Perm (Fin (m + 1)) => Fin.revPerm (τ i)) h
            simpa using this)
          (fun τ _ => ⟨τ.trans Fin.revPerm, Finset.mem_univ _, Equiv.ext fun i => by simp⟩) ?_
        intro σ _
        have hmat : diagShift (hermLift W (fun i => ((σ i).val : ℝ))) (fun _ => ((-x : ℝ) : ℂ)) =
            - diagShift (hermLift W (fun i => (((σ.trans Fin.revPerm) i).val : ℝ)))
                (fun _ => (x : ℂ)) := by
          ext a b
          have hsgn : signMat (fun i => (((σ.trans Fin.revPerm) i).val : ℝ)) a b =
              - signMat (fun i => ((σ i).val : ℝ)) a b := by
            unfold signMat
            simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev, Nat.cast_lt]
            have ha := (σ a).isLt
            have hb := (σ b).isLt
            have hr : ∀ k : ℕ, m + 1 - (k + 1) = m - k := fun k => by omega
            simp only [hr]
            by_cases h1 : (σ a).val < (σ b).val
            · simp [h1, show m - (σ b).val < m - (σ a).val by omega,
                    show ¬ m - (σ a).val < m - (σ b).val by omega]
            · by_cases h2 : (σ b).val < (σ a).val
              · simp [h1, h2, show m - (σ a).val < m - (σ b).val by omega]
              · have heq : (σ a).val = (σ b).val := by omega
                simp [heq]
          simp only [diagShift, Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply, hermLift,
            hsgn]
          by_cases h : a = b
          · subst h; simp; ring
          · simp [h]
        rw [hmat, Matrix.det_neg, Fintype.card_fin]
      rw [hzero, mul_zero] at hsym
      rw [hsym, Complex.zero_re] at hpos
      linarith
    · have hpos := hpos_of_gt x (by rwa [abs_of_pos hxpos] at hx)
      rw [hzero, Complex.zero_re] at hpos
      linarith

end

end ProofGen.MiraAlbanes66
