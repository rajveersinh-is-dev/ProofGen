import ProofGen.MiraAlbanes.Defs
import ProofGen.MiraAlbanes.HermitianLift
import ProofGen.MiraAlbanes.TensorDerivative
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots

/-!
# Lemma 3: Preservation of Nonvanishing on `ℍ^n` Under Mixed Partial Differentiation

We prove:
1. The one-variable Gauss-Lucas theorem on the open upper half-plane `ℍ`:
   if `q : Polynomial ℂ` has `natDegree ≥ 2` and no roots in `ℍ`, then `q.derivative` has no roots in `ℍ`.
2. The exact principal-minor expansion of `liftedDeriv W K α`, showing that in any variable `j`,
   the polynomial has degree at most `M - α j` and its coefficient of `X j ^ (M - α j)` is
   `M.descFactorial (α j) * liftedDeriv W^{(j)} K (α ∘ j.succAbove)`.
3. **Lemma 3**: For all `n, M : ℕ` (`1 ≤ M`), real symmetric `W`, Hermitian `K`, and
   `α : Fin n → ℕ` with `∀ j, α j ≤ M - 1`, `eval t (liftedDeriv W K α) ≠ 0` for all `t ∈ ℍ^n`.
-/

noncomputable section

namespace ProofGen.MiraAlbanes

open scoped Matrix Kronecker BigOperators
open Matrix MvPolynomial Polynomial

/-! ### Part 1: One-variable Gauss-Lucas on `ℍ` -/

private lemma derivative_eval_multiset_prod (s : Multiset ℂ) (z : ℂ)
    (hz : ∀ r ∈ s, z - r ≠ 0) :
    ((s.map (fun r => Polynomial.X - Polynomial.C r)).prod).derivative.eval z =
      ((s.map (fun r => Polynomial.X - Polynomial.C r)).prod).eval z *
        (s.map (fun r => (z - r)⁻¹)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : z - a ≠ 0 := hz a (Multiset.mem_cons_self a t)
    have ht : ∀ r ∈ t, z - r ≠ 0 := fun r hr => hz r (Multiset.mem_cons_of_mem hr)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [ih ht]
    field_simp [ha]

private lemma complex_im_multiset_sum (s : Multiset ℂ) :
    s.sum.im = (s.map Complex.im).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [Complex.add_im, ih]

private lemma multiset_sum_neg_of_nonempty {s : Multiset ℝ} (hs : s ≠ 0)
    (hneg : ∀ x ∈ s, x < 0) : s.sum < 0 := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    rw [Multiset.sum_cons]
    have ha : a < 0 := hneg a (Multiset.mem_cons_self a t)
    by_cases ht : t = 0
    · simp [ht, ha]
    · have := ih ht (fun x hx => hneg x (Multiset.mem_cons_of_mem hx))
      linarith

/-- **One-variable Gauss-Lucas on `ℍ`**:
If `q : Polynomial ℂ` has `natDegree ≥ 2` and no zeros in `ℍ`, then `q.derivative`
has no zeros in `ℍ`. -/
theorem derivative_eval_ne_zero_of_upperHalf
    (q : Polynomial ℂ) (hd : 2 ≤ q.natDegree)
    (hq : ∀ z : ℂ, InUpperHalf z → q.eval z ≠ 0) :
    ∀ z : ℂ, InUpperHalf z → q.derivative.eval z ≠ 0 := by
  intro z hz
  have hq_ne : q ≠ 0 := by
    intro h0
    simp [h0] at hd
  have hsplits : q.Splits := IsAlgClosed.splits q
  have hfactor : q = Polynomial.C q.leadingCoeff *
      (q.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
    exact hsplits.eq_prod_roots
  have hroot_im : ∀ r ∈ q.roots, r.im ≤ 0 := by
    intro r hr
    by_contra hpos
    push_neg at hpos
    have hmem : q.IsRoot r := (Polynomial.mem_roots hq_ne).mp hr
    exact hq r hpos hmem
  have hz_sub_ne : ∀ r ∈ q.roots, z - r ≠ 0 := by
    intro r hr heq
    have hzr : z = r := sub_eq_zero.mp heq
    have : 0 < r.im := hzr ▸ hz
    linarith [hroot_im r hr]
  have hderiv : q.derivative.eval z =
      q.eval z * (q.roots.map (fun r => (z - r)⁻¹)).sum := by
    have h1 := derivative_eval_multiset_prod q.roots z hz_sub_ne
    conv_lhs => rw [hfactor]
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, h1]
    have h2 : q.eval z = q.leadingCoeff *
        Polynomial.eval z (q.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
      conv_lhs => rw [hfactor]
      rw [Polynomial.eval_mul, Polynomial.eval_C]
    rw [h2]
    ring
  rw [hderiv]
  apply mul_ne_zero (hq z hz)
  intro hsum_zero
  have him_zero : ((q.roots.map (fun r => (z - r)⁻¹)).sum).im = 0 := by
    rw [hsum_zero, Complex.zero_im]
  have him_sum : ((q.roots.map (fun r => (z - r)⁻¹)).sum).im =
      (q.roots.map (fun r => ((z - r)⁻¹).im)).sum := by
    rw [complex_im_multiset_sum, Multiset.map_map]
    rfl
  rw [him_sum] at him_zero
  have hroots_ne : q.roots ≠ 0 := by
    intro h0
    have hcard : q.roots.card = q.natDegree := hsplits.natDegree_eq_card_roots.symm
    rw [h0] at hcard
    simp at hcard
    omega
  have hneg : ∀ x ∈ q.roots.map (fun r => ((z - r)⁻¹).im), x < 0 := by
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    rw [Complex.inv_im]
    have him_pos : 0 < (z - r).im := by
      simp only [Complex.sub_im]
      have h1 : 0 < z.im := hz
      linarith [hroot_im r hr]
    have hns_pos : 0 < Complex.normSq (z - r) :=
      Complex.normSq_pos.mpr (hz_sub_ne r hr)
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr him_pos) hns_pos
  have hlt := multiset_sum_neg_of_nonempty (by simpa using hroots_ne) hneg
  linarith

/-! ### Part 2: Univariate slice polynomial and principal-minor expansion of `liftedDeriv` -/

/-- Fix all variables except `j` to `t`, producing a univariate polynomial in `X_j`. -/
def slicePoly {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (j : Fin n) (t : Fin n → ℂ) : Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun k => if k = j then Polynomial.X else Polynomial.C (t k)) p

lemma eval_slicePoly {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (j : Fin n) (t : Fin n → ℂ) (z : ℂ) :
    (slicePoly p j t).eval z = MvPolynomial.eval (Function.update t j z) p := by
  unfold slicePoly
  have : (Polynomial.evalRingHom z).comp
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun k => if k = j then Polynomial.X else Polynomial.C (t k))) =
      MvPolynomial.eval (Function.update t j z) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
  exact congrFun (congrArg DFunLike.coe this) p

lemma slicePoly_pderiv_self {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (j : Fin n) (t : Fin n → ℂ) :
    slicePoly (MvPolynomial.pderiv j p) j t = (slicePoly p j t).derivative := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [slicePoly]
  | add p q ihp ihq =>
    have h1 : slicePoly (MvPolynomial.pderiv j (p + q)) j t =
        slicePoly (MvPolynomial.pderiv j p) j t + slicePoly (MvPolynomial.pderiv j q) j t := by
      unfold slicePoly; rw [map_add, map_add]
    have h2 : slicePoly (p + q) j t = slicePoly p j t + slicePoly q j t := by
      unfold slicePoly; rw [map_add]
    rw [h1, h2, ihp, ihq, Polynomial.derivative_add]
  | mul_X p k ih =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, slicePoly,
      MvPolynomial.eval₂Hom_X', Polynomial.derivative_mul] at ih ⊢
    by_cases hk : k = j
    · subst hk
      simp [ih]
    · simp [MvPolynomial.pderiv_X_of_ne hk, hk, ih]

/-- Explicit principal-minor expansion of `liftedDeriv W K α`. -/
lemma liftedDeriv_eq_sum {n M : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin M) (Fin M) ℂ)
    (α : Fin n → ℕ) :
    liftedDeriv W K α =
      ∑ S : Finset (Fin n × Fin M),
        MvPolynomial.C (∏ k : Fin n, ((M - (sliceFinset S k).card).descFactorial (α k) : ℂ)) *
          (∏ k : Fin n, (MvPolynomial.X k : MvPolynomial (Fin n) ℂ) ^ (M - (sliceFinset S k).card - α k)) *
          MvPolynomial.C (((ofRealMat W ⊗ₖ K).submatrix
            (Subtype.val : S → Fin n × Fin M) Subtype.val).det) := by
  unfold liftedDeriv liftedPoly
  rw [det_diagonal_add]
  have hmap_det : ∀ S : Finset (Fin n × Fin M),
      (((ofRealMat W ⊗ₖ K).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ)).submatrix
        (Subtype.val : S → Fin n × Fin M) Subtype.val).det =
      MvPolynomial.C (((ofRealMat W ⊗ₖ K).submatrix
        (Subtype.val : S → Fin n × Fin M) Subtype.val).det) := by
    intro S
    rw [RingHom.map_det]
    congr 1
  simp_rw [hmap_det, prod_compl_X_eq_prod_slice]
  rw [multiPDeriv_sum]
  simp_rw [multiPDeriv_mul_C, multiPDeriv_prod_X_pow]

/-- Deleting row and column `j` from a matrix on `Fin (n + 1)`. -/
def delRowCol {n : ℕ} (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (j : Fin (n + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  W.submatrix j.succAbove j.succAbove

lemma delRowCol_isSymm {n : ℕ} {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hW : W.IsSymm)
    (j : Fin (n + 1)) : (delRowCol W j).IsSymm := by
  ext a b
  exact congrFun (congrFun hW (j.succAbove a)) (j.succAbove b)

/-- `multiPDerivAux` with the zero multi-index is the identity. -/
lemma multiPDerivAux_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (js : List (Fin n)) (p : MvPolynomial (Fin n) R) :
    multiPDerivAux (0 : Fin n → ℕ) js p = p := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [multiPDerivAux, iterPDeriv, ih]

lemma multiPDeriv_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin n) R) :
    multiPDeriv (0 : Fin n → ℕ) p = p :=
  multiPDerivAux_zero (List.finRange n) p

/-- `pderiv j` commutes with `multiPDerivAux α js`. -/
lemma pderiv_multiPDerivAux_comm {n : ℕ} {R : Type*} [CommSemiring R]
    (j : Fin n) (α : Fin n → ℕ) (js : List (Fin n)) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv j (multiPDerivAux α js p) = multiPDerivAux α js (MvPolynomial.pderiv j p) := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [multiPDerivAux]
    rw [pderiv_iterPDeriv_comm, ih]

/-- Increasing a single entry `j` of `β` by `1` applies one extra `pderiv j`. -/
lemma pderiv_multiPDerivAux_update {n : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin n → ℕ) (j : Fin n) (hj_pos : 1 ≤ α j) (js : List (Fin n)) (hnd : js.Nodup)
    (hmem : j ∈ js) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv j (multiPDerivAux (Function.update α j (α j - 1)) js p) =
      multiPDerivAux α js p := by
  induction js with
  | nil => cases hmem
  | cons i js ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hi_not, hnd_js⟩
    simp only [multiPDerivAux]
    by_cases hij : i = j
    · subst hij
      have hrest : multiPDerivAux (Function.update α i (α i - 1)) js p = multiPDerivAux α js p := by
        clear ih hmem
        induction js with
        | nil => rfl
        | cons k ks ihk =>
          have hik : k ≠ i := fun h => hi_not (h ▸ List.mem_cons_self)
          have hnot' : i ∉ ks := fun h => hi_not (List.mem_cons_of_mem _ h)
          simp only [multiPDerivAux, Function.update_of_ne hik, ihk hnot' (List.nodup_cons.mp hnd_js).2]
      rw [hrest, Function.update_self]
      have hsucc : α i - 1 + 1 = α i := Nat.sub_add_cancel hj_pos
      conv_rhs => rw [← hsucc]
      rfl
    · have hmem' : j ∈ js := (List.mem_cons.mp hmem).resolve_left (Ne.symm hij)
      rw [Function.update_of_ne hij]
      rw [pderiv_iterPDeriv_comm, ih hnd_js hmem']

lemma pderiv_liftedDeriv_update {n M : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin M) (Fin M) ℂ) (α : Fin n → ℕ) (j : Fin n) (hj_pos : 1 ≤ α j) :
    MvPolynomial.pderiv j (liftedDeriv W K (Function.update α j (α j - 1))) =
      liftedDeriv W K α := by
  unfold liftedDeriv multiPDeriv
  exact pderiv_multiPDerivAux_update α j hj_pos (List.finRange n)
    (List.nodup_finRange n) (List.mem_finRange j) (liftedPoly W K)

private lemma poly_coeff_sum {ι R : Type*} [DecidableEq ι] [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (d : ℕ) : (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, Polynomial.coeff_add, ih]

/-- The slice polynomial of `liftedDeriv W K α` in variable `j` has all coefficients above
`M - α j` equal to `0`, and (when `α j < M`) its coefficient of `X ^ (M - α j)` equals
`(M.descFactorial (α j) : ℂ) * eval (t ∘ j.succAbove) (liftedDeriv (delRowCol W j) K (α ∘ j.succAbove))`. -/
lemma slicePoly_liftedDeriv_coeff {n M : ℕ} (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (K : Matrix (Fin M) (Fin M) ℂ) (α : Fin (n + 1) → ℕ) (j : Fin (n + 1))
    (hαj : α j < M) (t : Fin (n + 1) → ℂ) :
    (∀ d, M - α j < d → (slicePoly (liftedDeriv W K α) j t).coeff d = 0) ∧
    (slicePoly (liftedDeriv W K α) j t).coeff (M - α j) =
      (M.descFactorial (α j) : ℂ) *
        MvPolynomial.eval (t ∘ j.succAbove)
          (liftedDeriv (delRowCol W j) K (α ∘ j.succAbove)) := by
  rw [liftedDeriv_eq_sum]
  have hterm : ∀ S : Finset (Fin (n + 1) × Fin M),
      slicePoly
        (MvPolynomial.C (∏ k : Fin (n + 1), ((M - (sliceFinset S k).card).descFactorial (α k) : ℂ)) *
          (∏ k : Fin (n + 1), (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) ℂ) ^
            (M - (sliceFinset S k).card - α k)) *
          MvPolynomial.C (((ofRealMat W ⊗ₖ K).submatrix
            (Subtype.val : S → Fin (n + 1) × Fin M) Subtype.val).det)) j t =
      Polynomial.C
        ((∏ k : Fin (n + 1), ((M - (sliceFinset S k).card).descFactorial (α k) : ℂ)) *
          (∏ k ∈ Finset.univ.erase j, t k ^ (M - (sliceFinset S k).card - α k)) *
          ((ofRealMat W ⊗ₖ K).submatrix
            (Subtype.val : S → Fin (n + 1) × Fin M) Subtype.val).det) *
        Polynomial.X ^ (M - (sliceFinset S j).card - α j) := by
    intro S
    unfold slicePoly
    simp only [map_mul, map_prod, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    have hprod_split :
        (∏ k : Fin (n + 1),
          (if k = j then Polynomial.X else Polynomial.C (t k)) ^ (M - (sliceFinset S k).card - α k)) =
        Polynomial.X ^ (M - (sliceFinset S j).card - α j) *
          Polynomial.C (∏ k ∈ Finset.univ.erase j, t k ^ (M - (sliceFinset S k).card - α k)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl]
      congr 1
      rw [map_prod]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ j := (Finset.mem_erase.mp hk).1
      rw [ite_eq_right hne, map_pow]
    rw [hprod_split]
    simp only [map_prod, map_pow]
    ring
  simp only [slicePoly, map_sum] at *
  constructor
  · intro d hd
    rw [poly_coeff_sum]
    refine Finset.sum_eq_zero fun S _ => ?_
    have := hterm S
    unfold slicePoly at this
    rw [this, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exfalso; omega
    · rfl
  · rw [poly_coeff_sum]
    have hsum_eq :
        (∑ S : Finset (Fin (n + 1) × Fin M),
          (MvPolynomial.eval₂Hom Polynomial.C
            (fun k => if k = j then Polynomial.X else Polynomial.C (t k))
            (MvPolynomial.C (∏ k : Fin (n + 1), ((M - (sliceFinset S k).card).descFactorial (α k) : ℂ)) *
              (∏ k : Fin (n + 1), (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) ℂ) ^
                (M - (sliceFinset S k).card - α k)) *
              MvPolynomial.C (((ofRealMat W ⊗ₖ K).submatrix
                (Subtype.val : S → Fin (n + 1) × Fin M) Subtype.val).det))).coeff (M - α j)) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1) × Fin M) => sliceFinset S j = ∅),
          (∏ k : Fin (n + 1), ((M - (sliceFinset S k).card).descFactorial (α k) : ℂ)) *
            (∏ k ∈ Finset.univ.erase j, t k ^ (M - (sliceFinset S k).card - α k)) *
            ((ofRealMat W ⊗ₖ K).submatrix
              (Subtype.val : S → Fin (n + 1) × Fin M) Subtype.val).det := by
      rw [← Finset.sum_subset
        (Finset.filter_subset (fun S : Finset (Fin (n + 1) × Fin M) => sliceFinset S j = ∅)
          (Finset.univ : Finset (Finset (Fin (n + 1) × Fin M))))]
      · refine Finset.sum_congr rfl fun S hS => ?_
        have h := hterm S
        unfold slicePoly at h
        rw [h, Polynomial.coeff_C_mul_X_pow]
        have hemp : sliceFinset S j = ∅ := (Finset.mem_filter.mp hS).2
        simp [hemp]
      · intro S _ hS
        have h := hterm S
        unfold slicePoly at h
        rw [h, Polynomial.coeff_C_mul_X_pow]
        have hne : sliceFinset S j ≠ ∅ := by simpa using hS
        have hpos : 0 < (sliceFinset S j).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        split_ifs with heq
        · exfalso; omega
        · rfl
    rw [hsum_eq, liftedDeriv_eq_sum]
    simp only [map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Function.comp_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun S _ => Finset.univ.filter fun p : Fin n × Fin M => (j.succAbove p.1, p.2) ∈ S)
      (fun _ _ => Finset.mem_univ _)
      (by
        intro S₁ hS₁ S₂ hS₂ h
        have he₁ : sliceFinset S₁ j = ∅ := (Finset.mem_filter.mp hS₁).2
        have he₂ : sliceFinset S₂ j = ∅ := (Finset.mem_filter.mp hS₂).2
        ext ⟨k, r⟩
        by_cases hk : k = j
        · subst hk
          have hm₁ : (k, r) ∉ S₁ := by
            intro hm; have : r ∈ sliceFinset S₁ k := by simpa [sliceFinset] using hm
            rw [he₁] at this; simp at this
          have hm₂ : (k, r) ∉ S₂ := by
            intro hm; have : r ∈ sliceFinset S₂ k := by simpa [sliceFinset] using hm
            rw [he₂] at this; simp at this
          simp [hm₁, hm₂]
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
          have := Finset.ext_iff.mp h (i, r)
          simpa using this)
      (by
        intro T _
        refine ⟨T.image (fun p => (j.succAbove p.1, p.2)), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          ext r
          simp only [sliceFinset, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, Prod.mk.injEq, Finset.notMem_empty, iff_false, not_exists, not_and]
          intro p _ hne _
          exact Fin.succAbove_ne j p.1 hne
        · ext ⟨i, r⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨i', r'⟩, hm, heq, rfl⟩
            have : i' = i := Fin.succAbove_right_injective heq
            subst this; exact hm
          · intro hm; exact ⟨(i, r), hm, rfl, rfl⟩)
      (by
        intro S hS
        have hemp : sliceFinset S j = ∅ := (Finset.mem_filter.mp hS).2
        let T : Finset (Fin n × Fin M) :=
          Finset.univ.filter fun p => (j.succAbove p.1, p.2) ∈ S
        have hslice : ∀ i : Fin n, sliceFinset S (j.succAbove i) = sliceFinset T i := by
          intro i; ext r; simp [sliceFinset, T]
        have hprod1 :
            (∏ k : Fin (n + 1), ((M - (sliceFinset S k).card).descFactorial (α k) : ℂ)) =
              (M.descFactorial (α j) : ℂ) *
                ∏ i : Fin n, ((M - (sliceFinset T i).card).descFactorial (α (j.succAbove i)) : ℂ) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hemp]
          simp only [Finset.card_empty, Nat.sub_zero]
          congr 1
          refine Finset.prod_bij
            (fun k hk => (Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1).choose)
            (fun _ _ => Finset.mem_univ _)
            (fun k₁ hk₁ k₂ hk₂ heq => by
              have h1 := (Fin.exists_succAbove_eq (Finset.mem_erase.mp hk₁).1).choose_spec
              have h2 := (Fin.exists_succAbove_eq (Finset.mem_erase.mp hk₂).1).choose_spec
              rw [← h1, ← h2, heq])
            (fun i _ => ⟨j.succAbove i, Finset.mem_erase.mpr ⟨Fin.succAbove_ne j i, Finset.mem_univ _⟩,
              Fin.succAbove_right_injective
                ((Fin.exists_succAbove_eq (Fin.succAbove_ne j i)).choose_spec)⟩)
            (fun k hk => by
              have h1 := (Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1).choose_spec
              have hsk : sliceFinset S k = sliceFinset T
                  (Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1).choose := by
                rw [← hslice, h1]
              rw [hsk, h1])
        have hprod2 :
            (∏ k ∈ Finset.univ.erase j, t k ^ (M - (sliceFinset S k).card - α k)) =
              ∏ i : Fin n, t (j.succAbove i) ^ (M - (sliceFinset T i).card - α (j.succAbove i)) := by
          refine Finset.prod_bij (fun k hk => (Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1).choose)
            (fun _ _ => Finset.mem_univ _)
            (fun k₁ hk₁ k₂ hk₂ heq => by
              have h1 := (Fin.exists_succAbove_eq (Finset.mem_erase.mp hk₁).1).choose_spec
              have h2 := (Fin.exists_succAbove_eq (Finset.mem_erase.mp hk₂).1).choose_spec
              rw [← h1, ← h2, heq])
            (fun i _ => ⟨j.succAbove i, Finset.mem_erase.mpr ⟨Fin.succAbove_ne j i, Finset.mem_univ _⟩,
              Fin.succAbove_right_injective
                ((Fin.exists_succAbove_eq (Fin.succAbove_ne j i)).choose_spec)⟩)
            (fun k hk => by
              rw [← hslice]
              congr 1
              · congr 1
                rw [(Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1).choose_spec]
              · congr 2
                · congr 2
                  rw [(Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1).choose_spec]
                · rw [(Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1).choose_spec])
        have hdet_eq :
            ((ofRealMat W ⊗ₖ K).submatrix
              (Subtype.val : S → Fin (n + 1) × Fin M) Subtype.val).det =
            ((ofRealMat (delRowCol W j) ⊗ₖ K).submatrix
              (Subtype.val : T → Fin n × Fin M) Subtype.val).det := by
          let e : T ≃ S :=
            { toFun := fun p => ⟨(j.succAbove p.1.1, p.1.2), (Finset.mem_filter.mp p.2).2⟩
              invFun := fun q =>
                have hne : q.1.1 ≠ j := by
                  intro heq
                  have hm : q.1.2 ∈ sliceFinset S j := by
                    simp [sliceFinset, ← heq, q.2]
                  rw [hemp] at hm; simp at hm
                ⟨((Fin.exists_succAbove_eq hne).choose, q.1.2),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    rw [(Fin.exists_succAbove_eq hne).choose_spec]
                    exact q.2⟩⟩
              left_inv := fun p => by
                apply Subtype.ext
                apply Prod.ext
                · exact Fin.succAbove_right_injective
                    ((Fin.exists_succAbove_eq (Fin.succAbove_ne j p.1.1)).choose_spec)
                · rfl
              right_inv := fun q => by
                have hne : q.1.1 ≠ j := by
                  intro heq
                  have hm : q.1.2 ∈ sliceFinset S j := by
                    simp [sliceFinset, ← heq, q.2]
                  rw [hemp] at hm; simp at hm
                apply Subtype.ext
                apply Prod.ext
                · exact (Fin.exists_succAbove_eq hne).choose_spec
                · rfl }
          rw [← Matrix.det_reindex_self e.symm]
          rfl
        change (∏ k : Fin (n + 1), ((M - (sliceFinset S k).card).descFactorial (α k) : ℂ)) *
            (∏ k ∈ Finset.univ.erase j, t k ^ (M - (sliceFinset S k).card - α k)) *
            ((ofRealMat W ⊗ₖ K).submatrix (Subtype.val : S → Fin (n + 1) × Fin M) Subtype.val).det =
          (M.descFactorial (α j) : ℂ) *
            ((∏ i : Fin n, ((M - (sliceFinset T i).card).descFactorial (α (j.succAbove i)) : ℂ)) *
              (∏ i : Fin n, t (j.succAbove i) ^ (M - (sliceFinset T i).card - α (j.succAbove i))) *
              ((ofRealMat (delRowCol W j) ⊗ₖ K).submatrix
                (Subtype.val : T → Fin n × Fin M) Subtype.val).det)
        rw [hprod1, hprod2, hdet_eq]
        ring)

/-! ### Part 3: Lemma 3 (Double Induction) -/

/-- **Lemma 3 (Preservation of Nonvanishing on `ℍ^n` Under Mixed Partial Differentiation)**.
For all `n : ℕ`, `M ≥ 1`, real symmetric `W`, Hermitian `K`, and `α : Fin n → ℕ`
with `∀ j, α j ≤ M - 1`, `eval t (liftedDeriv W K α) ≠ 0` for all `t ∈ ℍ^n`. -/
theorem lemma3_liftedDeriv_ne_zero :
    ∀ (n M : ℕ), 1 ≤ M →
      ∀ (W : Matrix (Fin n) (Fin n) ℝ), W.IsSymm →
      ∀ (K : Matrix (Fin M) (Fin M) ℂ), K.IsHermitian →
      ∀ (α : Fin n → ℕ), (∀ j, α j ≤ M - 1) →
      ∀ (t : Fin n → ℂ), InUpperHalfVec t →
      MvPolynomial.eval t (liftedDeriv W K α) ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro M hM W hW K hK α hα t ht
    have h0 : α = 0 := by funext j; exact j.elim0
    subst h0
    have hl : liftedDeriv W K 0 = liftedPoly W K := by
      unfold liftedDeriv multiPDeriv multiPDerivAux
      simp
    rw [hl]
    exact lemma1_eval_liftedPoly_ne_zero hW hK ht
  | succ n ih_n =>
    intro M hM W hW K hK α hα t ht
    -- Inner induction on k = ∑ j, α j
    have inner : ∀ (k : ℕ) (α : Fin (n + 1) → ℕ), (∑ j, α j = k) →
        (∀ j, α j ≤ M - 1) →
        ∀ (t : Fin (n + 1) → ℂ), InUpperHalfVec t →
        MvPolynomial.eval t (liftedDeriv W K α) ≠ 0 := by
      intro k
      induction k with
      | zero =>
        intro α hsum hα t ht
        have hzero : α = 0 := by
          funext j
          exact (Finset.sum_eq_zero_iff.mp hsum) j (Finset.mem_univ j)
        subst hzero
        have hl : liftedDeriv W K 0 = liftedPoly W K := multiPDeriv_zero (liftedPoly W K)
        rw [hl]
        exact lemma1_eval_liftedPoly_ne_zero hW hK ht
      | succ k ih_k =>
        intro α hsum hα t ht
        have hex : ∃ j : Fin (n + 1), 1 ≤ α j := by
          by_contra hall
          push Not at hall
          have h0 : ∑ j, α j = 0 := Finset.sum_eq_zero fun j _ => Nat.lt_one_iff.mp (hall j)
          omega
        obtain ⟨j, hj⟩ := hex
        let β : Fin (n + 1) → ℕ := Function.update α j (α j - 1)
        have hβ_le : ∀ i, β i ≤ M - 1 := by
          intro i
          by_cases hi : i = j
          · subst hi; simp [β]; have := hα i; omega
          · simp [β, hi, hα i]
        have hβ_j : β j ≤ M - 2 := by
          simp [β]; have := hα j; omega
        have hβ_sum : ∑ i, β i = k := by
          have := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)
          have h2 := Finset.add_sum_erase Finset.univ β (Finset.mem_univ j)
          have heq : ∑ i ∈ Finset.univ.erase j, β i = ∑ i ∈ Finset.univ.erase j, α i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp [β, (Finset.mem_erase.mp hi).1]
          have hbj : β j = α j - 1 := by simp [β]
          omega
        let q : Polynomial ℂ := slicePoly (liftedDeriv W K β) j t
        have hcoeff := slicePoly_liftedDeriv_coeff W K β j (by omega) t
        have houter :
            MvPolynomial.eval (t ∘ j.succAbove)
              (liftedDeriv (delRowCol W j) K (β ∘ j.succAbove)) ≠ 0 :=
          ih_n M hM (delRowCol W j) (delRowCol_isSymm hW j) K hK
            (β ∘ j.succAbove) (fun i => hβ_le (j.succAbove i))
            (t ∘ j.succAbove) (fun i => ht (j.succAbove i))
        have hdesc_ne : (M.descFactorial (β j) : ℂ) ≠ 0 := by
          norm_cast
          exact Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega))
        have hlead_ne : q.coeff (M - β j) ≠ 0 := by
          rw [hcoeff.2]
          exact mul_ne_zero hdesc_ne houter
        have hdeg : q.natDegree = M - β j := by
          apply le_antisymm
          · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff.1
          · exact Polynomial.le_natDegree_of_ne_zero hlead_ne
        have hdeg_ge : 2 ≤ q.natDegree := by
          rw [hdeg]
          have := hα j
          have hbj : β j = α j - 1 := by simp [β]
          omega
        have hq_nz : ∀ z : ℂ, InUpperHalf z → q.eval z ≠ 0 := by
          intro z hz
          rw [show q = slicePoly (liftedDeriv W K β) j t from rfl, eval_slicePoly]
          refine ih_k β hβ_sum hβ_le (Function.update t j z) ?_
          intro i
          by_cases hi : i = j
          · subst hi; simp [hz]
          · simp [hi, ht i]
        have hderiv_ne := derivative_eval_ne_zero_of_upperHalf q hdeg_ge hq_nz (t j) (ht j)
        have hpd : MvPolynomial.pderiv j (liftedDeriv W K β) = liftedDeriv W K α :=
          pderiv_liftedDeriv_update W K α j hj
        rw [← hpd, ← Function.update_eq_self j t, ← eval_slicePoly, slicePoly_pderiv_self]
        exact hderiv_ne
    exact inner (∑ j, α j) α rfl hα t ht

end ProofGen.MiraAlbanes
