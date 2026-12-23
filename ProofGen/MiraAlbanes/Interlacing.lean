import ProofGen.MiraAlbanes.Defs
import ProofGen.MiraAlbanes.StabilityPreservation
import ProofGen.MiraAlbanes.Convergence
import ProofGen.MiraAlbanes.MainTheorem
import Mathlib.Data.List.Interleave
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Lemma 6 & Corollary 2: Vertex-Deletion Root Interlacing

We define the counting-function interlacing predicate `InterlacesCounts A B` for real multisets
`A` and `B` (`∀ x : ℝ, rootCount B x ≤ rootCount A x ∧ rootCount A x ≤ rootCount B x + 1`),
and prove:
- **Herglotz property** for vertex deletion:
  for every real symmetric zero-diagonal `W` on `Fin (n + 1)` and vertex `j`,
  letting `p(x) = P(W; x, ..., x)` and `q(x) = P(W^{(j)}; x, ..., x)`,
  we have `0 < (p(z) / q(z)).im` for all `z ∈ ℍ`.
- **Lemma 6** (counting equivalence & common-root cancellation).
- **Corollary 2** (vertex-deletion root interlacing for `Ā(G; x, -1)`).
-/

noncomputable section

namespace ProofGen.MiraAlbanes

open scoped Matrix BigOperators ComplexConjugate Topology
open Matrix Polynomial Filter

/-- Count of elements in a real multiset `s` that are `≤ x`. -/
def rootCount (s : Multiset ℝ) (x : ℝ) : ℕ :=
  (s.filter (fun a => a ≤ x)).card

/-- A real multiset `B` interlaces a real multiset `A` in the sense of cumulative counts:
`0 ≤ N_A(x) - N_B(x) ≤ 1` for all `x : ℝ`. -/
def InterlacesCounts (A B : Multiset ℝ) : Prop :=
  ∀ x : ℝ, rootCount B x ≤ rootCount A x ∧ rootCount A x ≤ rootCount B x + 1

/-- Adding a common multiset of real roots preserves `InterlacesCounts`. -/
lemma interlacesCounts_add_left {A B g : Multiset ℝ} (h : InterlacesCounts A B) :
    InterlacesCounts (g + A) (g + B) := by
  intro x
  have hA : rootCount (g + A) x = rootCount g x + rootCount A x := by
    simp [rootCount, Multiset.filter_add, Multiset.card_add]
  have hB : rootCount (g + B) x = rootCount g x + rootCount B x := by
    simp [rootCount, Multiset.filter_add, Multiset.card_add]
  rw [hA, hB]
  obtain ⟨h1, h2⟩ := h x
  omega

/-- The real-root multiset of a complex polynomial all of whose roots are real. -/
def realRoots (p : Polynomial ℂ) : Multiset ℝ :=
  p.roots.map Complex.re

/-- For any `W` on `Fin (n + 1)` and vertex `j`, `P(W; x, ..., w, ..., x)` is linear in `w`:
its slope is `P(W^{(j)}; x, ..., x)`. -/
lemma labellingAvgEval_update_linear {n : ℕ}
    (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (j : Fin (n + 1)) (z w : ℂ) :
    labellingAvgEval W (Function.update (fun _ => z) j w) =
      w * labellingAvgEval (delRowCol W j) (fun _ => z) +
        (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (n + 1)) => j ∈ J),
          targetCoeff W J * z ^ Jᶜ.card) := by
  rw [labellingAvgEval_eq_sum_coeffs]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun J : Finset (Fin (n + 1)) => j ∈ J)
    (fun J => targetCoeff W J * ∏ k ∈ Jᶜ, Function.update (fun _ : Fin (n + 1) => z) j w k)
  rw [← hsplit, add_comm]
  congr 1
  · -- Terms with j ∉ J: factor out w
    rw [labellingAvgEval_eq_sum_coeffs, Finset.mul_sum]
    refine Finset.sum_bij
      (fun J _ => Finset.univ.filter fun i : Fin n => j.succAbove i ∈ J)
      (fun _ _ => Finset.mem_univ _)
      (by
        intro J₁ hJ₁ J₂ hJ₂ h
        have hj₁ : j ∉ J₁ := (Finset.mem_filter.mp hJ₁).2
        have hj₂ : j ∉ J₂ := (Finset.mem_filter.mp hJ₂).2
        ext k
        by_cases hk : k = j
        · subst hk; simp [hj₁, hj₂]
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
          have := Finset.ext_iff.mp h i
          simpa using this)
      (by
        intro J' _
        refine ⟨J'.image j.succAbove, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            not_exists, not_and]
          intro i _ hne
          exact Fin.succAbove_ne j i hne
        · ext i
          simp [Fin.succAbove_right_injective.eq_iff])
      (by
        intro J hJ
        have hj : j ∉ J := (Finset.mem_filter.mp hJ).2
        let J' : Finset (Fin n) := Finset.univ.filter fun i => j.succAbove i ∈ J
        have hprod :
            (∏ k ∈ Jᶜ, Function.update (fun _ : Fin (n + 1) => z) j w k) =
              w * ∏ i ∈ J'ᶜ, z := by
          have hjc : j ∈ Jᶜ := Finset.mem_compl.mpr hj
          rw [← Finset.mul_prod_erase Jᶜ _ hjc, Function.update_self]
          congr 1
          refine Finset.prod_bij
            (fun k hk => (Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1).choose)
            (fun k hk => by
              have hspec := (Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1).choose_spec
              have hmem : k ∈ Jᶜ := (Finset.mem_erase.mp hk).2
              simp [J', Finset.mem_compl, hspec, Finset.mem_compl.mp hmem])
            (fun k₁ hk₁ k₂ hk₂ heq => by
              have h1 := (Fin.exists_succAbove_eq (Finset.mem_erase.mp hk₁).1).choose_spec
              have h2 := (Fin.exists_succAbove_eq (Finset.mem_erase.mp hk₂).1).choose_spec
              rw [← h1, ← h2, heq])
            (fun i hi => ⟨j.succAbove i,
              Finset.mem_erase.mpr ⟨Fin.succAbove_ne j i,
                Finset.mem_compl.mpr (by simpa [J'] using hi)⟩,
              Fin.succAbove_right_injective
                ((Fin.exists_succAbove_eq (Fin.succAbove_ne j i)).choose_spec)⟩)
            (fun k hk => by
              have hne : k ≠ j := (Finset.mem_erase.mp hk).1
              simp [hne])
        have hcoeff_eq : targetCoeff W J = targetCoeff (delRowCol W j) J' := by
          -- Every σ' ∈ S_n extends to exactly (n + 1) permutations σ ∈ S_{n+1}
          -- with identical induced minor (B_σ(W))[J] = (B_{σ'}(W^{(j)}))[J'].
          unfold targetCoeff
          have hfact : (Nat.factorial (n + 1) : ℂ) = ((n + 1 : ℕ) : ℂ) * (Nat.factorial n : ℂ) := by
            norm_cast
          rw [hfact, mul_inv]
          have hsum_eq :
              (∑ σ : Equiv.Perm (Fin (n + 1)),
                ((Complex.I • (skewAdj W σ).map Complex.ofRealHom).submatrix
                  (Subtype.val : J → Fin (n + 1)) Subtype.val).det) =
              ((n + 1 : ℕ) : ℂ) *
                ∑ σ' : Equiv.Perm (Fin n),
                  ((Complex.I • (skewAdj (delRowCol W j) σ').map Complex.ofRealHom).submatrix
                    (Subtype.val : J' → Fin n) Subtype.val).det := by
            -- Group σ ∈ S_{n+1} by the value m = σ j ∈ Fin (n + 1)
            have hfib := Finset.sum_fiberwise_of_maps_to
              (s := (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))))
              (t := (Finset.univ : Finset (Fin (n + 1))))
              (g := fun σ : Equiv.Perm (Fin (n + 1)) => σ j)
              (f := fun σ =>
                ((Complex.I • (skewAdj W σ).map Complex.ofRealHom).submatrix
                  (Subtype.val : J → Fin (n + 1)) Subtype.val).det)
              (fun _ _ => Finset.mem_univ _)
            rw [← hfib]
            rw [show ((n + 1 : ℕ) : ℂ) * _ = ∑ _m : Fin (n + 1), _ by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]]
            refine Finset.sum_congr rfl fun m _ => ?_
            -- For fixed m, σ with σ j = m are in bijection with σ' ∈ S_n via
            -- m.succAbove (σ' i) = σ (j.succAbove i).
            refine Finset.sum_bij
              (fun σ hσ =>
                let hm : σ j = m := (Finset.mem_filter.mp hσ).2
                let f : Fin n → Fin n := fun i =>
                  have hne : σ (j.succAbove i) ≠ m := fun heq =>
                    Fin.succAbove_ne j i (σ.injective (heq.trans hm.symm))
                  (Fin.exists_succAbove_eq hne).choose
                have hinj : Function.Injective f := fun i₁ i₂ heq => by
                  have h1 := (Fin.exists_succAbove_eq (fun heq1 =>
                    Fin.succAbove_ne j i₁ (σ.injective (heq1.trans hm.symm)))).choose_spec
                  have h2 := (Fin.exists_succAbove_eq (fun heq2 =>
                    Fin.succAbove_ne j i₂ (σ.injective (heq2.trans hm.symm)))).choose_spec
                  have hσeq : σ (j.succAbove i₁) = σ (j.succAbove i₂) := by
                    rw [← h1, ← h2]
                    exact congrArg m.succAbove heq
                  exact Fin.succAbove_right_injective (σ.injective hσeq)
                Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj))
              (fun _ _ => Finset.mem_univ _)
              (by
                intro σ₁ hσ₁ σ₂ hσ₂ h
                have hm₁ : σ₁ j = m := (Finset.mem_filter.mp hσ₁).2
                have hm₂ : σ₂ j = m := (Finset.mem_filter.mp hσ₂).2
                ext k
                by_cases hk : k = j
                · subst hk; rw [hm₁, hm₂]
                · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
                  have hi := Equiv.Perm.ext_iff.mp h i
                  dsimp only at hi
                  have h1 := (Fin.exists_succAbove_eq (fun heq1 =>
                    Fin.succAbove_ne j i (σ₁.injective (heq1.trans hm₁.symm)))).choose_spec
                  have h2 := (Fin.exists_succAbove_eq (fun heq2 =>
                    Fin.succAbove_ne j i (σ₂.injective (heq2.trans hm₂.symm)))).choose_spec
                  rw [← h1, ← h2]
                  exact congrArg (fun x : Fin n => (m.succAbove x).val) hi)
              (by
                intro σ' _
                let g : Fin (n + 1) → Fin (n + 1) := fun k =>
                  if hk : k = j then m else m.succAbove (σ' (Fin.exists_succAbove_eq hk).choose)
                have hginj : Function.Injective g := by
                  intro k₁ k₂ heq
                  by_cases h1 : k₁ = j <;> by_cases h2 : k₂ = j
                  · rw [h1, h2]
                  · exfalso; simp [g, h1, h2] at heq
                  · exfalso; simp [g, h1, h2] at heq
                  · simp [g, h1, h2] at heq
                    have hσ' : (Fin.exists_succAbove_eq h1).choose = (Fin.exists_succAbove_eq h2).choose :=
                      heq
                    rw [← (Fin.exists_succAbove_eq h1).choose_spec,
                        ← (Fin.exists_succAbove_eq h2).choose_spec, hσ']
                let σ : Equiv.Perm (Fin (n + 1)) :=
                  Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
                refine ⟨σ, ?_, ?_⟩
                · simp [Finset.mem_filter, σ, g]
                · ext i
                  have hm : σ j = m := by simp [σ, g]
                  have h1 := (Fin.exists_succAbove_eq (fun heq1 =>
                    Fin.succAbove_ne j i (σ.injective (heq1.trans hm.symm)))).choose_spec
                  have h2 : σ (j.succAbove i) = m.succAbove (σ' i) := by
                    change g (j.succAbove i) = m.succAbove (σ' i)
                    simp only [g, Fin.succAbove_ne j i, ↓reduceDIte]
                    congr 2
                    exact Fin.succAbove_right_injective
                      (Fin.exists_succAbove_eq (Fin.succAbove_ne j i)).choose_spec
                  exact congrArg Fin.val (Fin.succAbove_right_injective (h1.trans h2)))
              (by
                intro σ hσ
                have hm : σ j = m := (Finset.mem_filter.mp hσ).2
                let e : J' ≃ J :=
                  { toFun := fun i =>
                      ⟨j.succAbove i.1, by
                        have hiJ' : j.succAbove i.1 ∈ J := by
                          simpa only [J', Finset.mem_filter, Finset.mem_univ, true_and] using i.2
                        exact hiJ'⟩
                    invFun := fun k =>
                      have hne : k.1 ≠ j := fun heq => hj (heq ▸ k.2)
                      ⟨(Fin.exists_succAbove_eq hne).choose, by
                        simp only [J', Finset.mem_filter, Finset.mem_univ, true_and]
                        rw [(Fin.exists_succAbove_eq hne).choose_spec]
                        exact k.2⟩
                    left_inv := fun i => Subtype.ext (Fin.succAbove_right_injective
                      (Fin.exists_succAbove_eq (Fin.succAbove_ne j i.1)).choose_spec)
                    right_inv := fun k => by
                      have hne : k.1 ≠ j := fun heq => hj (heq ▸ k.2)
                      exact Subtype.ext (Fin.exists_succAbove_eq hne).choose_spec }
                rw [← Matrix.det_reindex_self e.symm]
                congr 1
                ext a b
                simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
                  Matrix.map_apply, skewAdj, Matrix.of_apply, delRowCol, e, smul_eq_mul,
                  Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Equiv.ofBijective_apply,
                  Equiv.symm_symm_apply]
                let ca : Fin n := (Fin.exists_succAbove_eq (fun heq =>
                  Fin.succAbove_ne j a.1 (σ.injective (heq.trans hm.symm)))).choose
                let cb : Fin n := (Fin.exists_succAbove_eq (fun heq =>
                  Fin.succAbove_ne j b.1 (σ.injective (heq.trans hm.symm)))).choose
                have hca : m.succAbove ca = σ (j.succAbove a.1) :=
                  (Fin.exists_succAbove_eq (fun heq =>
                    Fin.succAbove_ne j a.1 (σ.injective (heq.trans hm.symm)))).choose_spec
                have hcb : m.succAbove cb = σ (j.succAbove b.1) :=
                  (Fin.exists_succAbove_eq (fun heq =>
                    Fin.succAbove_ne j b.1 (σ.injective (heq.trans hm.symm)))).choose_spec
                have hlt1 : σ (j.succAbove a.1) < σ (j.succAbove b.1) ↔ ca < cb := by
                  constructor
                  · intro h
                    have h' : m.succAbove ca < m.succAbove cb := by
                      rw [hca, hcb]; exact h
                    exact (Fin.succAbove_lt_succAbove_iff).1 h'
                  · intro h
                    have h' : m.succAbove ca < m.succAbove cb :=
                      (Fin.succAbove_lt_succAbove_iff).2 h
                    rwa [hca, hcb] at h'
                have hlt2 : σ (j.succAbove b.1) < σ (j.succAbove a.1) ↔ cb < ca := by
                  constructor
                  · intro h
                    have h' : m.succAbove cb < m.succAbove ca := by
                      rw [hcb, hca]; exact h
                    exact (Fin.succAbove_lt_succAbove_iff).1 h'
                  · intro h
                    have h' : m.succAbove cb < m.succAbove ca :=
                      (Fin.succAbove_lt_succAbove_iff).2 h
                    rwa [hcb, hca] at h'
                simp only [hlt1, hlt2, ca, cb])
          rw [hsum_eq]
          have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
          field_simp [hn1]
        rw [hprod, hcoeff_eq]
        ring)
  · -- Terms with j ∈ J: independent of w
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hj : j ∈ J := (Finset.mem_filter.mp hJ).2
    congr 1
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hne : k ≠ j := fun heq => (Finset.mem_compl.mp hk) (heq ▸ hj)
    simp [hne]

/-- **Herglotz property for vertex deletion**:
For every real symmetric zero-diagonal `W` on `Fin (n + 1)`, every vertex `j : Fin (n + 1)`,
and every `z ∈ ℍ`:
`0 < (P(W; z, ..., z) / P(W^{(j)}; z, ..., z)).im`. -/
theorem vertex_deletion_herglotz {n : ℕ}
    {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hW : W.IsSymm) (hdiag : ∀ k, W k k = 0)
    (j : Fin (n + 1)) {z : ℂ} (hz : InUpperHalf z) :
    0 < (labellingAvgEval W (fun _ => z) / labellingAvgEval (delRowCol W j) (fun _ => z)).im := by
  let qz : ℂ := labellingAvgEval (delRowCol W j) (fun _ => z)
  let rz : ℂ := ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (n + 1)) => j ∈ J),
    targetCoeff W J * z ^ Jᶜ.card
  have hqz_ne : qz ≠ 0 :=
    theorem1_multivariate_real_stability (delRowCol_isSymm hW j)
      (fun i => hdiag (j.succAbove i)) (fun _ => hz)
  have hpz : labellingAvgEval W (fun _ => z) = z * qz + rz := by
    have := labellingAvgEval_update_linear W j z z
    simpa [Function.update_eq_self] using this
  have hdiv : labellingAvgEval W (fun _ => z) / qz = z + rz / qz := by
    rw [hpz]; field_simp [hqz_ne]
  have hrim : 0 ≤ (rz / qz).im := by
    by_contra hneg
    push_neg at hneg
    let w₀ : ℂ := -(rz / qz)
    have hw₀ : InUpperHalf w₀ := by
      simp [InUpperHalf, w₀, Complex.neg_im]; linarith
    have hnz := theorem1_multivariate_real_stability hW hdiag
      (t := Function.update (fun _ : Fin (n + 1) => z) j w₀) (fun k => by
        by_cases hk : k = j
        · subst hk; simpa using hw₀
        · simp [hk, hz])
    apply hnz
    rw [labellingAvgEval_update_linear W j z w₀]
    change -(rz / qz) * qz + rz = 0
    field_simp [hqz_ne]
    ring
  have hz' : 0 < z.im := hz
  rw [show labellingAvgEval (delRowCol W j) (fun _ => z) = qz from rfl, hdiv, Complex.add_im]
  linarith

lemma aeval_ne_zero_of_im_pos {r : ℝ[X]} (hr : r.Splits) (hr0 : r ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    r.aeval z ≠ 0 := by
  have hfac : r.aeval z = (algebraMap ℝ ℂ r.leadingCoeff) *
      (r.roots.map (fun x : ℝ => z - (x : ℂ))).prod := by
    conv_lhs => rw [hr.eq_prod_roots]
    simp [Polynomial.aeval_def, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_multiset_prod, Polynomial.eval₂_sub, Polynomial.eval₂_X]
  intro h0
  rw [hfac] at h0
  have hlc : (algebraMap ℝ ℂ r.leadingCoeff) ≠ 0 := by
    simp [Polynomial.leadingCoeff_ne_zero.mpr hr0]
  have hprod0 : (r.roots.map (fun x : ℝ => z - (x : ℂ))).prod = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hlc
    · exact h
  have hmem := Multiset.prod_eq_zero_iff.mp hprod0
  simp only [Multiset.mem_map] at hmem
  obtain ⟨a, ha, ha0⟩ := hmem
  have hza : z = (a : ℂ) := sub_eq_zero.mp ha0
  have : z.im = 0 := by rw [hza]; simp
  linarith

set_option maxHeartbeats 1000000 in
lemma herglotz_asymptotic_ineq
    {P Q : ℝ[X]} {γ : ℝ}
    (hQ : Q ≠ 0) (hQsplits : Q.Splits) (hQγ : Q.IsRoot γ)
    (hH : ∀ z : ℂ, 0 < z.im → 0 < (P.aeval z / Q.aeval z).im)
    {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    0 ≤ -((P.eval γ / (Q /ₘ (X - C γ) ^ Q.rootMultiplicity γ).eval γ) *
      Real.sin (Q.rootMultiplicity γ * θ)) := by
  set m := Q.rootMultiplicity γ with hm_def
  set U : ℝ[X] := Q /ₘ (X - C γ) ^ m with hU_def
  have hmpos : 0 < m := by
    rw [hm_def]
    exact (Polynomial.rootMultiplicity_pos hQ).mpr hQγ
  have hQfac : Q = (X - C γ) ^ m * U := by
    rw [hm_def, hU_def]
    exact (Polynomial.pow_mul_divByMonic_rootMultiplicity_eq Q γ).symm
  have hUγ : U.eval γ ≠ 0 := by
    rw [hU_def, hm_def]
    exact Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero γ hQ
  have hUne : U ≠ 0 := by
    intro hU0
    have : Q = 0 := by rw [hQfac, hU0, mul_zero]
    exact hQ this
  have hUsplits : U.Splits := hQsplits.of_dvd hQ (by
    refine ⟨(X - C γ) ^ m, ?_⟩
    rw [hQfac, mul_comm])
  set c : ℝ := P.eval γ / U.eval γ with hc_def
  have hrootV : (P - C c * U).IsRoot γ := by
    rw [Polynomial.IsRoot.def]
    simp [hc_def, hUγ]
  obtain ⟨V, hV⟩ := (Polynomial.dvd_iff_isRoot).mpr hrootV
  let E : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I
  have hEim : E.im = Real.sin θ := by
    simp [E, Complex.add_im, Complex.mul_im, Complex.sin_ofReal_re]
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hEim_pos : 0 < E.im := by simpa [hEim] using hsinθ
  have hE_ne : E ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  let zR : ℝ → ℂ := fun ρ => (γ : ℂ) + (ρ : ℂ) * E
  have hzR_im (ρ : ℝ) : (zR ρ).im = ρ * Real.sin θ := by
    simp [zR, Complex.add_im, Complex.mul_im, hEim]
  have hzR_sub (ρ : ℝ) : zR ρ - (γ : ℂ) = (ρ : ℂ) * E := by
    simp [zR]
  have hzR_sub_alg (ρ : ℝ) : zR ρ - algebraMap ℝ ℂ γ = (ρ : ℂ) * E := by
    have hγeq : algebraMap ℝ ℂ γ = (γ : ℂ) := by
      rw [RCLike.algebraMap_eq_ofReal]; rfl
    rw [hγeq, hzR_sub ρ]
  have hHpos (ρ : ℝ) (hρ : 0 < ρ) : 0 < (P.aeval (zR ρ) / Q.aeval (zR ρ)).im := by
    apply hH
    rw [hzR_im]
    exact mul_pos hρ hsinθ
  have hQaeval_z (ρ : ℝ) : Q.aeval (zR ρ) = ((ρ : ℂ) * E) ^ m * U.aeval (zR ρ) := by
    rw [hQfac]
    simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [hzR_sub_alg ρ]
  have hPaeval_z (ρ : ℝ) : P.aeval (zR ρ) =
      (c : ℂ) * U.aeval (zR ρ) + ((ρ : ℂ) * E) * V.aeval (zR ρ) := by
    have h' : P.aeval (zR ρ) - (c : ℂ) * U.aeval (zR ρ) =
        (zR ρ - (γ : ℂ)) * V.aeval (zR ρ) := by
      have h := congrArg (fun p : ℝ[X] => p.aeval (zR ρ)) hV
      simpa [RCLike.algebraMap_eq_ofReal] using h
    rw [hzR_sub ρ] at h'
    exact sub_eq_iff_eq_add'.mp h'
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hmpos).symm
  have hmain (ρ : ℝ) (hρ : 0 < ρ) :
      (ρ : ℂ) ^ m * (P.aeval (zR ρ) / Q.aeval (zR ρ)) =
        (c : ℂ) * (E ^ m)⁻¹ +
          (ρ : ℂ) * (V.aeval (zR ρ) / (E ^ (m - 1) * U.aeval (zR ρ))) := by
    rw [hPaeval_z ρ, hQaeval_z ρ]
    have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have hzpos : 0 < (zR ρ).im := by
      rw [hzR_im]
      exact mul_pos hρ hsinθ
    have hUz_ne : U.aeval (zR ρ) ≠ 0 :=
      aeval_ne_zero_of_im_pos hUsplits hUne hzpos
    have hpow : ((ρ : ℂ) * E) ^ m = (ρ : ℂ) ^ m * E ^ m := mul_pow _ _ _
    rw [hpow]
    have hEp : E ^ m = E ^ (m - 1) * E := by
      conv_lhs => rw [hm_eq]
      rw [pow_succ]
    rw [hEp]
    field_simp [hρC, hE_ne, hUz_ne]
  let Rfun : ℝ → ℂ := fun ρ => V.aeval (zR ρ) / (E ^ (m - 1) * U.aeval (zR ρ))
  have hzR_cont : Continuous zR := by
    unfold zR
    fun_prop
  have hVcont : Continuous (fun ρ : ℝ => V.aeval (zR ρ)) :=
    (Polynomial.continuous_aeval V).comp hzR_cont
  have hUcont : Continuous (fun ρ : ℝ => U.aeval (zR ρ)) :=
    (Polynomial.continuous_aeval U).comp hzR_cont
  have hzR0 : zR 0 = (γ : ℂ) := by simp [zR]
  have hUγC : U.aeval (γ : ℂ) = Complex.ofReal (U.eval γ) := by
    have h := @Polynomial.aeval_ofReal ℂ _ U γ
    simpa using h
  have hden0 : E ^ (m - 1) * U.aeval (zR 0) ≠ 0 := by
    rw [hzR0, hUγC]
    exact mul_ne_zero (pow_ne_zero _ hE_ne) (by simp [hUγ])
  have hRcont0 : ContinuousAt Rfun 0 := by
    change ContinuousAt (fun ρ => V.aeval (zR ρ) /
      (E ^ (m - 1) * U.aeval (zR ρ))) 0
    exact hVcont.continuousAt.div (continuousAt_const.mul hUcont.continuousAt) hden0
  have hlimR0 : Tendsto Rfun (𝓝 0) (𝓝 (Rfun 0)) := hRcont0.tendsto
  have hlimR : Tendsto Rfun (𝓝[>] (0 : ℝ)) (𝓝 (Rfun 0)) :=
    hlimR0.mono_left nhdsWithin_le_nhds
  have hρtend : Tendsto (fun ρ : ℝ => (ρ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have h : Tendsto (fun ρ : ℝ => (ρ : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) :=
      Complex.continuous_ofReal.tendsto 0
    exact h.mono_left nhdsWithin_le_nhds
  have hlimProd : Tendsto (fun ρ : ℝ => (ρ : ℂ) * Rfun ρ) (𝓝[>] (0 : ℝ))
      (𝓝 ((0 : ℂ) * Rfun 0)) := hρtend.mul hlimR
  have hlimG : Tendsto (fun ρ : ℝ => (c : ℂ) * (E ^ m)⁻¹ + (ρ : ℂ) * Rfun ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 ((c : ℂ) * (E ^ m)⁻¹ + (0 : ℂ) * Rfun 0)) :=
    tendsto_const_nhds.add hlimProd
  have hlimF_eq : (fun ρ : ℝ => (ρ : ℂ) ^ m * (P.aeval (zR ρ) / Q.aeval (zR ρ)))
      =ᶠ[𝓝[>] (0 : ℝ)] fun ρ : ℝ => (c : ℂ) * (E ^ m)⁻¹ + (ρ : ℂ) * Rfun ρ := by
    filter_upwards [self_mem_nhdsWithin] with (ρ : ℝ) hρ
    exact hmain ρ hρ
  have hlimF : Tendsto (fun ρ : ℝ => (ρ : ℂ) ^ m * (P.aeval (zR ρ) / Q.aeval (zR ρ)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((c : ℂ) * (E ^ m)⁻¹ + (0 : ℂ) * Rfun 0)) :=
    Filter.Tendsto.congr' hlimF_eq.symm hlimG
  have hlimIm : Tendsto (fun ρ : ℝ =>
      ((ρ : ℂ) ^ m * (P.aeval (zR ρ) / Q.aeval (zR ρ))).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (((c : ℂ) * (E ^ m)⁻¹ + (0 : ℂ) * Rfun 0).im)) :=
    (Complex.continuous_im.continuousAt.tendsto).comp hlimF
  have hev : ∀ᶠ (ρ : ℝ) in 𝓝[>] (0 : ℝ),
      0 ≤ ((ρ : ℂ) ^ m * (P.aeval (zR ρ) / Q.aeval (zR ρ))).im := by
    filter_upwards [self_mem_nhdsWithin] with (ρ : ℝ) hρ
    have hρ0 : 0 < ρ := hρ
    have hp := hHpos ρ hρ0
    have hpow_re : (((ρ : ℂ) ^ m)).re = ρ ^ m := by
      rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
    have hpow_im : (((ρ : ℂ) ^ m)).im = 0 := by
      rw [← Complex.ofReal_pow]; exact Complex.ofReal_im _
    rw [Complex.mul_im, hpow_re, hpow_im, zero_mul, add_zero]
    exact mul_nonneg (pow_nonneg hρ0.le m) hp.le
  have hnonneg : 0 ≤ (((c : ℂ) * (E ^ m)⁻¹ + (0 : ℂ) * Rfun 0).im) :=
    ge_of_tendsto hlimIm hev
  have hEm : E ^ m = (Real.cos (m * θ) : ℂ) + (Real.sin (m * θ) : ℂ) * Complex.I := by
    have h := Complex.cos_add_sin_mul_I_pow m (θ : ℂ)
    simpa [E] using h
  have hEm_inv : (E ^ m)⁻¹ =
      (Real.cos (m * θ) : ℂ) - (Real.sin (m * θ) : ℂ) * Complex.I := by
    have hsq : (Real.cos (m * θ) : ℂ) ^ 2 + (Real.sin (m * θ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast (Real.cos_sq_add_sin_sq (m * θ))
    have hmul : E ^ m * ((Real.cos (m * θ) : ℂ) - (Real.sin (m * θ) : ℂ) * Complex.I) = 1 := by
      rw [hEm]
      calc ((Real.cos (m * θ) : ℂ) + (Real.sin (m * θ) : ℂ) * Complex.I) *
            ((Real.cos (m * θ) : ℂ) - (Real.sin (m * θ) : ℂ) * Complex.I)
          = (Real.cos (m * θ) : ℂ) ^ 2 - ((Real.sin (m * θ) : ℂ) * Complex.I) ^ 2 := by ring
        _ = (Real.cos (m * θ) : ℂ) ^ 2 + (Real.sin (m * θ) : ℂ) ^ 2 := by
            rw [mul_pow, Complex.I_sq]; ring
        _ = 1 := hsq
    exact inv_eq_of_mul_eq_one_right hmul
  have him : (((c : ℂ) * (E ^ m)⁻¹).im) = -(c * Real.sin (m * θ)) := by
    rw [hEm_inv]
    simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp only [zero_mul, add_zero] at hnonneg
  rw [him] at hnonneg
  exact hnonneg

noncomputable def listLeCount (l : List ℝ) (x : ℝ) : ℕ :=
  (l.filter (fun a => a ≤ x)).length

lemma listLeCount_cons (a : ℝ) (l : List ℝ) (x : ℝ) :
    listLeCount (a :: l) x = (if a ≤ x then 1 else 0) + listLeCount l x := by
  unfold listLeCount
  by_cases h : a ≤ x <;> simp [h, Nat.add_comm]

lemma listLeCount_le_of_interleaves {l₁ l₂ : List ℝ}
    (h : l₁.Interleaves (· < ·) l₂)
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) :
    ∀ x : ℝ, listLeCount l₁ x ≤ listLeCount l₂ x ∧
      listLeCount l₂ x ≤ listLeCount l₁ x + 1 := by
  induction h with
  | nil_nil =>
      intro x
      simp [listLeCount]
  | nil_singleton a =>
      intro x
      rw [listLeCount_cons]
      simp only [listLeCount, List.filter_nil, List.length_nil]
      split_ifs <;> omega
  | @cons_symm a b hab l₁ l₂ hl ih =>
      -- Result lists: (b :: l₂) and (a :: l₁), with a < b and
      -- premise Interleaves l₁ (b :: l₂).
      have h_l₁ : l₁.Pairwise (· < ·) := by
        exact (List.pairwise_cons.mp h₂).2
      have h_bl₂ : (b :: l₂).Pairwise (· < ·) := h₁
      have h_l₂ : l₂.Pairwise (· < ·) := (List.pairwise_cons.mp h₁).2
      have h_a_lt_l₁ : ∀ y ∈ l₁, a < y := by
        intro y hy
        exact (List.pairwise_cons.mp h₂).1 y hy
      have h_b_lt_l₂ : ∀ y ∈ l₂, b < y := by
        intro y hy
        exact (List.pairwise_cons.mp h₁).1 y hy
      have hrec := ih h_l₁ h_bl₂
      intro x
      rw [listLeCount_cons b l₂ x, listLeCount_cons a l₁ x]
      by_cases hbx : b ≤ x
      · have hax : a ≤ x := le_trans hab.le hbx
        simp only [hax, hbx, ite_true]
        have h1 : listLeCount l₁ x ≤ 1 + listLeCount l₂ x := by
          have := (hrec x).1
          simpa [listLeCount_cons, hbx] using this
        have h2 : 1 + listLeCount l₂ x ≤ listLeCount l₁ x + 1 := by
          have := (hrec x).2
          simpa [listLeCount_cons, hbx] using this
        constructor <;> omega
      · simp only [hbx, ite_false, Nat.zero_add]
        by_cases hax : a ≤ x
        · simp only [hax, ite_true, Nat.zero_add]
          have h1 : listLeCount l₁ x ≤ listLeCount l₂ x := by
            have := (hrec x).1
            simpa [listLeCount_cons, hbx] using this
          have h2 : listLeCount l₂ x ≤ listLeCount l₁ x + 1 := by
            have := (hrec x).2
            simpa [listLeCount_cons, hbx] using this
          constructor <;> omega
        · simp only [hax, ite_false, Nat.zero_add]
          have h_l₁_zero : listLeCount l₁ x = 0 := by
            unfold listLeCount
            rw [List.length_eq_zero_iff]
            have hfilter : l₁.filter (fun y => y ≤ x) = [] := by
              apply List.eq_nil_iff_forall_not_mem.mpr
              intro y hy
              have hy' := (List.mem_filter.mp hy).1
              have hy'' := (List.mem_filter.mp hy).2
              have hyx : y ≤ x := of_decide_eq_true hy''
              have : a < y := h_a_lt_l₁ y hy'
              linarith
            exact hfilter
          have h_l₂_zero : listLeCount l₂ x = 0 := by
            unfold listLeCount
            rw [List.length_eq_zero_iff]
            have hfilter : l₂.filter (fun y => y ≤ x) = [] := by
              apply List.eq_nil_iff_forall_not_mem.mpr
              intro y hy
              have hy' := (List.mem_filter.mp hy).1
              have hy'' := (List.mem_filter.mp hy).2
              have hyx : y ≤ x := of_decide_eq_true hy''
              have : b < y := h_b_lt_l₂ y hy'
              linarith
            exact hfilter
          rw [h_l₁_zero, h_l₂_zero]
          omega

lemma eraseIdx_eq_take_append_drop {α : Type*} (l : List α) (i : ℕ) (hi : i < l.length) :
    l.eraseIdx i = l.take i ++ l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
      cases i with
      | zero => simp
      | succ j =>
          have hj : j < t.length := by simpa using hi
          simp [List.eraseIdx, ih j hj, List.take, List.drop]

lemma negOnePow_mul_prod_map_sub_pos_of_lt {l : List ℝ} {x : ℝ}
    (h : ∀ y ∈ l, x < y) :
    0 < ((-1 : ℝ) ^ l.length) * (l.map (fun y => x - y)).prod := by
  induction l with
  | nil => norm_num
  | cons a t ih =>
      have ha : x < a := h a (by simp)
      have ht : ∀ y ∈ t, x < y := fun y hy => h y (by simp [hy])
      have ih' := ih ht
      rw [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
      have hmul : ((-1 : ℝ) ^ t.length * -1) * ((x - a) * (t.map (fun y => x - y)).prod)
          = ((-1 : ℝ) ^ t.length * (t.map (fun y => x - y)).prod) * (a - x) := by ring
      rw [hmul]
      exact mul_pos ih' (sub_pos.mpr ha)

lemma list_derivative_product_sign {l : List ℝ} (hl : l.SortedLT)
    {i : ℕ} (hi : i < l.length) :
    0 < ((-1 : ℝ) ^ (l.length - 1 - i)) *
      ((l.erase l[i]).map (fun y => l[i] - y)).prod := by
  let x : ℝ := l[i]
  let f : ℝ → ℝ := fun y => x - y
  have hperm : (l.erase x).Perm (l.eraseIdx i) := List.erase_getElem hi
  have hmapPerm : ((l.erase x).map f).Perm ((l.eraseIdx i).map f) := hperm.map f
  rw [hmapPerm.prod_eq]
  rw [eraseIdx_eq_take_append_drop l i hi]
  rw [List.map_append, List.prod_append]
  have hApos : 0 < ((l.take i).map f).prod := by
    apply List.prod_pos
    intro z hz
    rw [List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [List.mem_take_iff_getElem] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    have hji : j < i := by
      simpa [Nat.min_eq_left hi.le] using hj
    have hjlen : j < l.length := by omega
    have hlt : l[j] < l[i] :=
      hl.getElem_lt_getElem_of_lt (i := j) (j := i) (hi := hjlen) (hj := hi) hji
    exact sub_pos.mpr hlt
  have hBsign : 0 < ((-1 : ℝ) ^ (l.drop (i + 1)).length) *
      ((l.drop (i + 1)).map f).prod := by
    apply negOnePow_mul_prod_map_sub_pos_of_lt
    intro y hy
    rw [List.mem_drop_iff_getElem] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    have hjlen : i + 1 + j < l.length := by omega
    change l[i] < l[i + 1 + j]
    exact hl.getElem_lt_getElem_of_lt (i := i) (j := i + 1 + j) (hi := hi) (hj := hjlen) (by omega)
  have hlenB : (l.drop (i + 1)).length = l.length - 1 - i := by
    rw [List.length_drop]
    omega
  rw [← hlenB]
  calc
    ((-1 : ℝ) ^ (l.drop (i + 1)).length) *
        (((l.take i).map f).prod * ((l.drop (i + 1)).map f).prod)
        = ((l.take i).map f).prod *
          (((-1 : ℝ) ^ (l.drop (i + 1)).length) * ((l.drop (i + 1)).map f).prod) := by ring
    _ > 0 := mul_pos hApos hBsign

lemma eval_derivative_sign_sorted
    {Q : ℝ[X]} (hQmonic : Q.Monic) (hQsplits : Q.Splits)
    (hQnodup : Q.roots.Nodup)
    {i : ℕ} (hi : i < (Q.roots.sort (· ≤ ·)).length) :
    0 < ((-1 : ℝ) ^ (Q.natDegree - 1 - i)) *
      Q.derivative.eval ((Q.roots.sort (· ≤ ·))[i]) := by
  let l : List ℝ := Q.roots.sort (· ≤ ·)
  have hi' : i < l.length := hi
  have hsort_eq : (↑l : Multiset ℝ) = Q.roots := Multiset.sort_eq _ _
  have hlnodup : l.Nodup := by
    exact Multiset.coe_nodup.mp (by rw [hsort_eq]; exact hQnodup)
  have hl_le : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort Q.roots (· ≤ ·)
  have hl_sorted : l.SortedLT :=
    (List.sortedLE_iff_pairwise.mpr hl_le).sortedLT_of_nodup hlnodup
  have hxroots : l[i] ∈ Q.roots := by
    rw [← hsort_eq]
    exact Multiset.mem_coe.mpr (List.getElem_mem hi')
  have hder := hQsplits.eval_root_derivative hQmonic hxroots
  rw [hder]
  have hprod_eq :
      (Multiset.map (fun y : ℝ => l[i] - y) (Q.roots.erase l[i])).prod =
        ((l.erase l[i]).map (fun y : ℝ => l[i] - y)).prod := by
    rw [← hsort_eq, Multiset.coe_erase, Multiset.map_coe, Multiset.prod_coe]
  rw [hprod_eq]
  have hlen : l.length = Q.natDegree := by
    dsimp [l]
    rw [Multiset.length_sort]
    exact hQsplits.natDegree_eq_card_roots.symm
  rw [← hlen]
  exact list_derivative_product_sign hl_sorted hi'

lemma eval_derivative_eq_divByMonic_of_simple_root
    {Q : ℝ[X]} {x : ℝ} (hroot : Q.IsRoot x)
    (hsimple : Q.rootMultiplicity x = 1) :
    Q.derivative.eval x = (Q /ₘ (X - C x)).eval x := by
  have hfac : Q = (X - C x) * (Q /ₘ (X - C x)) := by
    have h := Polynomial.pow_mul_divByMonic_rootMultiplicity_eq Q x
    rw [hsimple, pow_one] at h
    exact h.symm
  conv_lhs => rw [hfac]
  simp [Polynomial.derivative_mul]

lemma eval_P_sign_sorted
    {P Q : ℝ[X]} (hQmonic : Q.Monic) (hQsplits : Q.Splits)
    (hQnodup : Q.roots.Nodup)
    (hQsimple : ∀ x : ℝ, Q.IsRoot x → Q.rootMultiplicity x = 1)
    (hres : ∀ x : ℝ, Q.IsRoot x →
      P.eval x / (Q /ₘ (X - C x)).eval x < 0)
    {i : ℕ} (hi : i < (Q.roots.sort (· ≤ ·)).length) :
    0 < ((-1 : ℝ) ^ (Q.natDegree - i)) *
      P.eval ((Q.roots.sort (· ≤ ·))[i]) := by
  let l : List ℝ := Q.roots.sort (· ≤ ·)
  let x : ℝ := l[i]
  have hi' : i < l.length := hi
  have hxroots : x ∈ Q.roots := by
    have hsort_eq : (↑l : Multiset ℝ) = Q.roots := Multiset.sort_eq _ _
    rw [← hsort_eq]
    exact Multiset.mem_coe.mpr (List.getElem_mem hi')
  have hxroot : Q.IsRoot x := (Polynomial.mem_roots hQmonic.ne_zero).mp hxroots
  have hsimple := hQsimple x hxroot
  have hderquot : Q.derivative.eval x = (Q /ₘ (X - C x)).eval x :=
    eval_derivative_eq_divByMonic_of_simple_root hxroot hsimple
  have hresx := hres x hxroot
  rw [← hderquot] at hresx
  have hder_ne : Q.derivative.eval x ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hresx
    exact lt_irrefl (0 : ℝ) hresx
  have hnegc : 0 < -(P.eval x / Q.derivative.eval x) := by linarith
  have hderSign : 0 < ((-1 : ℝ) ^ (Q.natDegree - 1 - i)) *
      Q.derivative.eval x := by
    simpa [l, x] using eval_derivative_sign_sorted hQmonic hQsplits hQnodup (Q := Q) hi
  have hlen : l.length = Q.natDegree := by
    dsimp [l]
    rw [Multiset.length_sort]
    exact hQsplits.natDegree_eq_card_roots.symm
  have hi_deg : i < Q.natDegree := by omega
  have hpow : (-1 : ℝ) ^ (Q.natDegree - i) =
      - ((-1 : ℝ) ^ (Q.natDegree - 1 - i)) := by
    have hd : Q.natDegree - i = (Q.natDegree - 1 - i) + 1 := by omega
    rw [hd, pow_succ]
    ring
  have hP_eq : P.eval x = (P.eval x / Q.derivative.eval x) * Q.derivative.eval x := by
    field_simp [hder_ne]
  rw [hP_eq, hpow]
  have hmul : (-((-1 : ℝ) ^ (Q.natDegree - 1 - i))) *
      ((P.eval x / Q.derivative.eval x) * Q.derivative.eval x) =
      (-(P.eval x / Q.derivative.eval x)) *
      (((-1 : ℝ) ^ (Q.natDegree - 1 - i)) * Q.derivative.eval x) := by ring
  rw [hmul]
  exact mul_pos hnegc hderSign

lemma exists_root_between {P : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hsign : P.eval a * P.eval b < 0) :
    ∃ x : ℝ, a < x ∧ x < b ∧ P.IsRoot x := by
  have hcases : (P.eval a < 0 ∧ 0 < P.eval b) ∨ (P.eval b < 0 ∧ 0 < P.eval a) := by
    rcases mul_neg_iff.mp hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
    · exact Or.inl ⟨ha, hb⟩
  rcases hcases with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · have hmem : (0 : ℝ) ∈ Set.Ioo (P.eval a) (P.eval b) := ⟨ha, hb⟩
    have himg := intermediate_value_Ioo hab.le (P.continuous.continuousOn) hmem
    rcases himg with ⟨x, hxab, hx0⟩
    refine ⟨x, hxab.1, hxab.2, ?_⟩
    exact hx0
  · have hmem : (0 : ℝ) ∈ Set.Ioo (P.eval b) (P.eval a) := ⟨hb, ha⟩
    have himg := intermediate_value_Ioo' hab.le (P.continuous.continuousOn) hmem
    rcases himg with ⟨x, hxab, hx0⟩
    refine ⟨x, hxab.1, hxab.2, ?_⟩
    exact hx0

lemma sign_opposite_of_negOnePow_mul_pos {a b : ℝ} {i j : ℕ}
    (hi : 0 < (-1 : ℝ) ^ i * a) (hj : 0 < (-1 : ℝ) ^ j * b)
    (hij : j = i + 1) :
    a * b < 0 := by
  have hpow : (-1 : ℝ) ^ j = - (-1 : ℝ) ^ i := by rw [hij, pow_succ]; ring
  have hj' : 0 < -(((-1 : ℝ) ^ i) * b) := by
    have := hj
    rw [hpow, neg_mul] at this
    exact this
  have hs : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
    rcases neg_one_pow_eq_or ℝ i with h | h <;> simp [h]
  have hprod : 0 < ((-1 : ℝ) ^ i * a) * (-(((-1 : ℝ) ^ i) * b)) := mul_pos hi hj'
  have hrw : ((-1 : ℝ) ^ i * a) * (-(((-1 : ℝ) ^ i) * b)) = -(a * b) := by
    calc
      ((-1 : ℝ) ^ i * a) * (-(((-1 : ℝ) ^ i) * b))
          = -(((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) * (a * b)) := by ring
      _ = -(a * b) := by rw [hs, one_mul]
  linarith


set_option maxHeartbeats 400000 in
lemma herglotz_root_simple_and_residue_neg
    {P Q : ℝ[X]} {γ : ℝ}
    (hQ : Q ≠ 0) (hQsplits : Q.Splits) (hQγ : Q.IsRoot γ)
    (hcop : IsCoprime P Q)
    (hH : ∀ z : ℂ, 0 < z.im → 0 < (P.aeval z / Q.aeval z).im) :
    Q.rootMultiplicity γ = 1 ∧
      P.eval γ / (Q /ₘ (X - C γ)).eval γ < 0 := by
  set m : ℕ := Q.rootMultiplicity γ with hm_def
  set U : ℝ[X] := Q /ₘ (X - C γ) ^ m with hU_def
  have hmpos : 0 < m := by
    rw [hm_def]
    exact (Polynomial.rootMultiplicity_pos hQ).mpr hQγ
  have hUγ : U.eval γ ≠ 0 := by
    rw [hU_def, hm_def]
    exact Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero γ hQ
  set c : ℝ := P.eval γ / U.eval γ with hc_def
  have hPγ : P.eval γ ≠ 0 := by
    obtain ⟨a, b, hbez⟩ := hcop
    intro hroot
    have h := congrArg (Polynomial.eval γ) hbez
    simp [Polynomial.IsRoot.def.mp hQγ, hroot] at h
  have hc_ne : c ≠ 0 := by
    rw [hc_def]
    exact div_ne_zero hPγ hUγ
  have hasymp : ∀ θ : ℝ, 0 < θ → θ < Real.pi →
      0 ≤ -(c * Real.sin ((m : ℝ) * θ)) := by
    intro θ hθ0 hθπ
    have hp := herglotz_asymptotic_ineq hQ hQsplits hQγ hH hθ0 hθπ
    simpa [c, U, m, hm_def, hU_def, hc_def] using hp
  have hm_le_one : m ≤ 1 := by
    by_contra hle
    have hm2 : 2 ≤ m := by omega
    have hmRpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
    let θ₁ : ℝ := Real.pi / (2 * (m : ℝ))
    have hθ₁_pos : 0 < θ₁ := by
      unfold θ₁
      positivity
    have hθ₁_lt_pi : θ₁ < Real.pi := by
      unfold θ₁
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
      have hmR2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      nlinarith [Real.pi_pos]
    have hmθ₁ : (m : ℝ) * θ₁ = Real.pi / 2 := by
      unfold θ₁
      field_simp [ne_of_gt hmRpos]
    have hsin₁ : Real.sin ((m : ℝ) * θ₁) = 1 := by
      rw [hmθ₁, Real.sin_pi_div_two]
    have hi₁ := hasymp θ₁ hθ₁_pos hθ₁_lt_pi
    rw [hsin₁, mul_one] at hi₁
    have hc_nonpos : c ≤ 0 := by linarith
    let θ₂ : ℝ := 3 * Real.pi / (2 * (m : ℝ))
    have hθ₂_pos : 0 < θ₂ := by
      unfold θ₂
      positivity
    have hθ₂_lt_pi : θ₂ < Real.pi := by
      unfold θ₂
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
      have hmR2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      nlinarith [Real.pi_pos]
    have hmθ₂ : (m : ℝ) * θ₂ = 3 * Real.pi / 2 := by
      unfold θ₂
      field_simp [ne_of_gt hmRpos]
    have hsin₂ : Real.sin ((m : ℝ) * θ₂) = -1 := by
      rw [hmθ₂]
      have hrew : (3 : ℝ) * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [hrew, Real.sin_add_pi, Real.sin_pi_div_two]
    have hi₂ := hasymp θ₂ hθ₂_pos hθ₂_lt_pi
    rw [hsin₂, mul_neg, mul_one, neg_neg] at hi₂
    have hc_nonneg : 0 ≤ c := by linarith
    have hc0 : c = 0 := le_antisymm hc_nonpos hc_nonneg
    exact hc_ne hc0
  have hm_one : m = 1 := by omega
  have hc_nonpos : c ≤ 0 := by
    have hθ0 : (0 : ℝ) < Real.pi / 2 := by positivity
    have hθπ : Real.pi / 2 < Real.pi := by nlinarith [Real.pi_pos]
    have hi := hasymp (Real.pi / 2) hθ0 hθπ
    have hsin : Real.sin ((m : ℝ) * (Real.pi / 2)) = 1 := by
      rw [hm_one]
      norm_num
    rw [hsin, mul_one] at hi
    linarith
  have hc_neg : c < 0 := lt_of_le_of_ne hc_nonpos hc_ne
  have hU1 : U = Q /ₘ (X - C γ) := by
    rw [hU_def, hm_one, pow_one]
  constructor
  · exact hm_one
  · rw [← hU1, ← hc_def]
    exact hc_neg

set_option maxHeartbeats 1000000 in
lemma strict_interlaces_of_residue_neg
    {m : ℕ} (hm : 1 ≤ m)
    {P Q : ℝ[X]}
    (hPmonic : P.Monic) (hQmonic : Q.Monic)
    (hPdeg : P.natDegree = m + 1) (hQdeg : Q.natDegree = m)
    (hPsplits : P.Splits) (hQsplits : Q.Splits)
    (hQsimple : ∀ x : ℝ, Q.IsRoot x → Q.rootMultiplicity x = 1)
    (hres : ∀ x : ℝ, Q.IsRoot x →
      P.eval x / (Q /ₘ (X - C x)).eval x < 0) :
    InterlacesCounts P.roots Q.roots := by
  have hQnodup : Q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_eq_one]
    intro x hx
    rw [Polynomial.count_roots]
    exact hQsimple x ((Polynomial.mem_roots hQmonic.ne_zero).mp hx)
  let lQ : List ℝ := Q.roots.sort (· ≤ ·)
  have hsortQ : (↑lQ : Multiset ℝ) = Q.roots := Multiset.sort_eq _ _
  have hlenQ : lQ.length = m := by
    dsimp [lQ]
    rw [Multiset.length_sort, ← hQsplits.natDegree_eq_card_roots, hQdeg]
  have hQ_le : lQ.Pairwise (· ≤ ·) := Multiset.pairwise_sort Q.roots (· ≤ ·)
  have hQ_l_nodup : lQ.Nodup := by
    exact Multiset.coe_nodup.mp (by rw [hsortQ]; exact hQnodup)
  have hQ_sorted : lQ.SortedLT :=
    (List.sortedLE_iff_pairwise.mpr hQ_le).sortedLT_of_nodup hQ_l_nodup
  let beta : Fin m → ℝ := fun i => lQ[i.val]'(by rw [hlenQ]; exact i.isLt)
  have beta_mem (i : Fin m) : beta i ∈ Q.roots := by
    rw [← hsortQ]
    exact Multiset.mem_coe.mpr (List.getElem_mem (by rw [hlenQ]; exact i.isLt))
  have beta_root (i : Fin m) : Q.IsRoot (beta i) :=
    (Polynomial.mem_roots hQmonic.ne_zero).mp (beta_mem i)
  have beta_lt_beta {i j : Fin m} (hij : i < j) : beta i < beta j := by
    have hi : i.val < lQ.length := by rw [hlenQ]; exact i.isLt
    have hj : j.val < lQ.length := by rw [hlenQ]; exact j.isLt
    have hlt := hQ_sorted.getElem_lt_getElem_of_lt
      (i := i.val) (j := j.val) (hi := hi) (hj := hj) hij
    simpa [beta] using hlt
  have hbeta_pair : (List.ofFn beta).Pairwise (· < ·) := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact beta_lt_beta hij
  have hofn_beta : List.ofFn beta = lQ := by
    apply List.ext_getElem
    · simp [hlenQ]
    · intro k hk1 hk2
      simp [beta, List.getElem_ofFn]
  have hofn_beta_roots : (↑(List.ofFn beta) : Multiset ℝ) = Q.roots := by
    rw [hofn_beta]
    exact hsortQ
  have hPbeta_sign (i : Fin m) :
      0 < (-1 : ℝ) ^ (Q.natDegree - i.val) * P.eval (beta i) := by
    have hi : i.val < (Q.roots.sort (· ≤ ·)).length := by
      have : i.val < lQ.length := by rw [hlenQ]; exact i.isLt
      simpa [lQ] using this
    have hs := eval_P_sign_sorted hQmonic hQsplits hQnodup hQsimple hres hi
    simpa [beta, lQ] using hs
  -- Choose points outside the roots of P, using sign at infinity.
  let S : ℝ := ∑ r ∈ P.roots.toFinset, |r|
  have hP_le_abs (y : ℝ) (hy : P.IsRoot y) : |y| ≤ S := by
    apply Finset.single_le_sum (f := fun r : ℝ => |r|) (fun z _ => abs_nonneg z)
    rw [Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hPmonic.ne_zero).mpr hy
  have hL0_lt_roots (y : ℝ) (hy : P.IsRoot y) : -(S + 1) < y := by
    have h1 : |y| ≤ S := hP_le_abs y hy
    have h2 : -S ≤ -|y| := neg_le_neg h1
    have h3 : -|y| ≤ y := neg_abs_le y
    linarith
  have hR0_gt_roots (y : ℝ) (hy : P.IsRoot y) : y < S + 1 := by
    have h1 : |y| ≤ S := hP_le_abs y hy
    have h2 : y ≤ |y| := le_abs_self y
    linarith
  have hL0_sign : 0 < (-1 : ℝ) ^ P.natDegree * P.eval (-(S + 1)) := by
    have h := Polynomial.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
      (P := P) (x := -(S + 1)) (fun y hy => hL0_lt_roots y hy)
      (by simp [hPmonic.leadingCoeff])
    simpa using h
  have hR0_pos : 0 < P.eval (S + 1) := by
    apply Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      (P := P) (x := S + 1) (fun y hy => hR0_gt_roots y hy)
    simp [hPmonic.leadingCoeff]
  let b0 : ℝ := beta ⟨0, hm⟩
  let bLast : ℝ := beta ⟨m - 1, by omega⟩
  let L : ℝ := min (-(S + 1)) (b0 - 1)
  let R : ℝ := max (S + 1) (bLast + 1)
  have hL_lt_b0 : L < b0 := by
    have h1 : L ≤ b0 - 1 := min_le_right _ _
    linarith
  have hL_lt_roots (y : ℝ) (hy : P.IsRoot y) : L < y := by
    have h1 : L ≤ -(S + 1) := min_le_left _ _
    have h2 : -(S + 1) < y := hL0_lt_roots y hy
    linarith
  have hL_sign : 0 < (-1 : ℝ) ^ P.natDegree * P.eval L := by
    have h := Polynomial.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
      (P := P) (x := L) (fun y hy => hL_lt_roots y hy)
      (by simp [hPmonic.leadingCoeff])
    simpa using h
  have hbLast_lt_R : bLast < R := by
    have h1 : bLast < bLast + 1 := by linarith
    have h2 : bLast + 1 ≤ R := le_max_right _ _
    linarith
  have hR_gt_roots (y : ℝ) (hy : P.IsRoot y) : y < R := by
    have h1 : y < S + 1 := hR0_gt_roots y hy
    have h2 : S + 1 ≤ R := le_max_left _ _
    linarith
  have hR_pos : 0 < P.eval R := by
    apply Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      (P := P) (x := R) (fun y hy => hR_gt_roots y hy)
    simp [hPmonic.leadingCoeff]
  have hb0_sign := hPbeta_sign ⟨0, hm⟩
  have hL_b0_sign : P.eval L * P.eval b0 < 0 := by
    have h := sign_opposite_of_negOnePow_mul_pos
      (a := P.eval b0) (b := P.eval L)
      (i := Q.natDegree) (j := P.natDegree)
      (by simpa [b0] using hb0_sign) hL_sign (by omega)
    simpa [mul_comm] using h
  have hbefore : ∃ x : ℝ, P.IsRoot x ∧ x < b0 := by
    obtain ⟨x, hLx, hxb0, hxroot⟩ := exists_root_between hL_lt_b0 hL_b0_sign
    exact ⟨x, hxroot, hxb0⟩
  have hbLast_sign := hPbeta_sign ⟨m - 1, by omega⟩
  have hbLast_neg : P.eval bLast < 0 := by
    have hexp : Q.natDegree - (m - 1) = 1 := by omega
    rw [hexp] at hbLast_sign
    norm_num at hbLast_sign
    dsimp [bLast]
    linarith
  have hbLast_R_sign : P.eval bLast * P.eval R < 0 :=
    mul_neg_of_neg_of_pos hbLast_neg hR_pos
  have hafter : ∃ x : ℝ, P.IsRoot x ∧ bLast < x := by
    obtain ⟨x, hbx, hxR, hxroot⟩ := exists_root_between hbLast_lt_R hbLast_R_sign
    exact ⟨x, hxroot, hbx⟩
  have hbetween : ∀ (k : ℕ) (hk0 : 1 ≤ k) (hkm : k < m),
      ∃ x : ℝ, P.IsRoot x ∧ beta ⟨k - 1, by omega⟩ < x ∧ x < beta ⟨k, hkm⟩ := by
    intro k hk0 hkm
    have hlt : beta ⟨k - 1, by omega⟩ < beta ⟨k, hkm⟩ := by
      apply beta_lt_beta
      exact Fin.mk_lt_mk.mpr (by omega)
    have hprev_sign := hPbeta_sign ⟨k - 1, by omega⟩
    have hnext_sign := hPbeta_sign ⟨k, hkm⟩
    have hsign : beta ⟨k - 1, by omega⟩ < beta ⟨k, hkm⟩ := hlt
    have hprod : P.eval (beta ⟨k - 1, by omega⟩) * P.eval (beta ⟨k, hkm⟩) < 0 := by
      have h := sign_opposite_of_negOnePow_mul_pos
        (a := P.eval (beta ⟨k, hkm⟩)) (b := P.eval (beta ⟨k - 1, by omega⟩))
        (i := Q.natDegree - k) (j := Q.natDegree - (k - 1))
        hnext_sign hprev_sign (by omega)
      simpa [mul_comm] using h
    obtain ⟨x, hx1, hx2, hxroot⟩ := exists_root_between hlt hprod
    exact ⟨x, hxroot, hx1, hx2⟩
  let alpha : Fin (m + 1) → ℝ := fun i =>
    if h0 : i.val = 0 then Classical.choose hbefore
    else if hlast : i.val = m then Classical.choose hafter
    else Classical.choose (hbetween i.val (by omega) (by omega))
  have alpha_eq_before : alpha ⟨0, by omega⟩ = Classical.choose hbefore := by
    simp [alpha]
  have alpha_eq_after : alpha ⟨m, by omega⟩ = Classical.choose hafter := by
    have hm0 : m ≠ 0 := by omega
    simp [alpha, hm0]
  have alpha_eq_between (k : ℕ) (hk0 : 1 ≤ k) (hkm : k < m) :
      alpha ⟨k, by omega⟩ = Classical.choose (hbetween k hk0 hkm) := by
    have hk0' : k ≠ 0 := by omega
    have hkm' : k ≠ m := by omega
    simp [alpha, hk0', hkm']
  have alpha_root (i : Fin (m + 1)) : P.IsRoot (alpha i) := by
    by_cases h0 : i.val = 0
    · have hieq : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hieq, alpha_eq_before]
      exact (Classical.choose_spec hbefore).1
    · by_cases hlast : i.val = m
      · have hieq : i = ⟨m, by omega⟩ := Fin.ext hlast
        rw [hieq, alpha_eq_after]
        exact (Classical.choose_spec hafter).1
      · have hkm : i.val < m := by have := i.isLt; omega
        have hk0 : 1 ≤ i.val := by omega
        have hieq : i = ⟨i.val, by omega⟩ := Fin.ext rfl
        rw [hieq, alpha_eq_between i.val hk0 hkm]
        exact (Classical.choose_spec (hbetween i.val hk0 hkm)).1
  have alpha_lt_beta (i : Fin m) : alpha i.castSucc < beta i := by
    by_cases h0 : i.val = 0
    · have hieq : i = ⟨0, hm⟩ := Fin.ext h0
      have hcast : i.castSucc = ⟨0, by omega⟩ := Fin.ext (by simpa using h0)
      rw [hcast, alpha_eq_before, hieq]
      exact (Classical.choose_spec hbefore).2
    · have hk0 : 1 ≤ i.val := by omega
      have hcast : i.castSucc = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hcast, alpha_eq_between i.val hk0 i.isLt]
      exact (Classical.choose_spec (hbetween i.val hk0 i.isLt)).2.2
  have beta_lt_alpha_succ (i : Fin m) : beta i < alpha i.succ := by
    by_cases hlast : i.val + 1 = m
    · have hi_eq : i = ⟨m - 1, by omega⟩ := by
        apply Fin.ext
        dsimp
        omega
      have hsucc : i.succ = ⟨m, by omega⟩ := by
        apply Fin.ext
        simpa using hlast
      rw [hsucc, alpha_eq_after, hi_eq]
      exact (Classical.choose_spec hafter).2
    · have hklt : i.val + 1 < m := by have := i.isLt; omega
      have hk0 : 1 ≤ i.val + 1 := by omega
      have hsucc : i.succ = ⟨i.val + 1, by omega⟩ := by
        apply Fin.ext
        rfl
      rw [hsucc, alpha_eq_between (i.val + 1) hk0 hklt]
      have hspec := (Classical.choose_spec (hbetween (i.val + 1) hk0 hklt)).2.1
      exact hspec
  have halpha_mono : StrictMono alpha := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    exact lt_trans (alpha_lt_beta i) (beta_lt_alpha_succ i)
  have halpha_pair : (List.ofFn alpha).Pairwise (· < ·) := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact halpha_mono hij
  have halpha_nodup : (List.ofFn alpha).Nodup := halpha_pair.nodup
  have hPle : (↑(List.ofFn alpha) : Multiset ℝ) ≤ P.roots := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ List.ofFn alpha
    · have hcountL : Multiset.count a (↑(List.ofFn alpha) : Multiset ℝ) = 1 := by
        apply Multiset.count_eq_one_of_mem
        exact Multiset.coe_nodup.mpr halpha_nodup
        exact Multiset.mem_coe.mpr ha
      rw [hcountL]
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      have hroot := alpha_root i
      have hmem : alpha i ∈ P.roots := (Polynomial.mem_roots hPmonic.ne_zero).mpr hroot
      exact Multiset.count_pos.mpr hmem
    · have hcountL : Multiset.count a (↑(List.ofFn alpha) : Multiset ℝ) = 0 := by
        apply Multiset.count_eq_zero.mpr
        simpa using ha
      rw [hcountL]
      exact Nat.zero_le _
  have hPcard_le : P.roots.card ≤ (↑(List.ofFn alpha) : Multiset ℝ).card := by
    have hcardP : P.roots.card = m + 1 := by
      rw [← hPsplits.natDegree_eq_card_roots, hPdeg]
    simp [hcardP]
  have hProots_eq : P.roots = ↑(List.ofFn alpha) :=
    (Multiset.eq_of_le_of_card_le hPle hPcard_le).symm
  have hI : List.Interleaves (· < ·) (List.ofFn beta) (List.ofFn alpha) := by
    rw [List.interleaves_ofFn_odd]
    constructor
    · intro i
      exact beta_lt_alpha_succ i
    · intro i
      exact alpha_lt_beta i
  have hcounts := listLeCount_le_of_interleaves hI hbeta_pair halpha_pair
  intro x
  have hQcount : rootCount Q.roots x = listLeCount (List.ofFn beta) x := by
    rw [← hofn_beta_roots]
    simp [rootCount, listLeCount]
  have hPcount : rootCount P.roots x = listLeCount (List.ofFn alpha) x := by
    rw [hProots_eq]
    simp [rootCount, listLeCount]
  rw [hQcount, hPcount]
  exact hcounts x


lemma lemma6_aux_deg_one
    {P Q : ℝ[X]} (hQmonic : Q.Monic)
    (hPdeg : P.natDegree = 1) (hQdeg : Q.natDegree = 0)
    (hPsplits : P.Splits) :
    InterlacesCounts P.roots Q.roots := by
  have hQ1 : Q = 1 := (hQmonic.natDegree_eq_zero).mp hQdeg
  subst hQ1
  intro x
  rw [Polynomial.roots_one]
  have hPcard : P.roots.card = 1 := by
    rw [← hPsplits.natDegree_eq_card_roots, hPdeg]
  have h0 : rootCount (∅ : Multiset ℝ) x = 0 := by simp [rootCount]
  rw [h0]
  have hle : rootCount P.roots x ≤ 1 := by
    unfold rootCount
    have h := Multiset.card_le_card (Multiset.filter_le (fun a => a ≤ x) P.roots)
    omega
  omega

set_option maxHeartbeats 400000 in
theorem lemma6_interlacing
    {p q : ℝ[X]} (hpmonic : p.Monic) (hqmonic : q.Monic)
    {n : ℕ} (hn : 2 ≤ n)
    (hpdeg : p.natDegree = n) (hqdeg : q.natDegree = n - 1)
    (hpsplits : p.Splits) (hqsplits : q.Splits)
    (hH : ∀ z : ℂ, 0 < z.im → 0 < (p.aeval z / q.aeval z).im) :
    InterlacesCounts p.roots q.roots := by
  have hp_ne : p ≠ 0 := hpmonic.ne_zero
  have hq_ne : q ≠ 0 := hqmonic.ne_zero
  let g : ℝ[X] := gcd p q
  let P : ℝ[X] := p / g
  let Q : ℝ[X] := q / g
  have hg_ne : g ≠ 0 := gcd_ne_zero_of_left hp_ne
  have hg_dvd_p : g ∣ p := gcd_dvd_left p q
  have hg_dvd_q : g ∣ q := gcd_dvd_right p q
  have hg_monic : g.Monic := by
    have hnorm : normalize g = g := normalize_gcd p q
    rw [← hnorm]
    exact Polynomial.monic_normalize hg_ne
  have hp_eq : g * P = p := EuclideanDomain.mul_div_cancel' hg_ne hg_dvd_p
  have hq_eq : g * Q = q := EuclideanDomain.mul_div_cancel' hg_ne hg_dvd_q
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hp0 : p = 0 := by rw [← hp_eq, hP0, mul_zero]
    exact hp_ne hp0
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hq0 : q = 0 := by rw [← hq_eq, hQ0, mul_zero]
    exact hq_ne hq0
  have hP_monic : P.Monic :=
    Polynomial.Monic.of_mul_monic_left hg_monic (by rw [hp_eq]; exact hpmonic)
  have hQ_monic : Q.Monic :=
    Polynomial.Monic.of_mul_monic_left hg_monic (by rw [hq_eq]; exact hqmonic)
  have hP_splits : P.Splits :=
    hpsplits.of_dvd hp_ne ⟨g, by rw [mul_comm, hp_eq]⟩
  have hQ_splits : Q.Splits :=
    hqsplits.of_dvd hq_ne ⟨g, by rw [mul_comm, hq_eq]⟩
  have hg_splits : g.Splits := hpsplits.of_dvd hp_ne hg_dvd_p
  have hdeg_p : g.natDegree + P.natDegree = n := by
    have h := Polynomial.natDegree_mul hg_ne hP_ne
    rw [hp_eq, hpdeg] at h
    exact h.symm
  have hdeg_q : g.natDegree + Q.natDegree = n - 1 := by
    have h := Polynomial.natDegree_mul hg_ne hQ_ne
    rw [hq_eq, hqdeg] at h
    exact h.symm
  have hk_le : g.natDegree ≤ n - 1 := by omega
  let d : ℕ := n - g.natDegree
  have hd_pos : 1 ≤ d := by omega
  have hP_deg : P.natDegree = d := by omega
  have hQ_deg : Q.natDegree = d - 1 := by omega
  have hroots_p : p.roots = g.roots + P.roots := by
    rw [← hp_eq]
    exact Polynomial.roots_mul (mul_ne_zero hg_ne hP_ne)
  have hroots_q : q.roots = g.roots + Q.roots := by
    rw [← hq_eq]
    exact Polynomial.roots_mul (mul_ne_zero hg_ne hQ_ne)
  have hH_PQ : ∀ z : ℂ, 0 < z.im → 0 < (P.aeval z / Q.aeval z).im := by
    intro z hz
    have hgz : g.aeval z ≠ 0 := aeval_ne_zero_of_im_pos hg_splits hg_ne hz
    have hQz : Q.aeval z ≠ 0 := aeval_ne_zero_of_im_pos hQ_splits hQ_ne hz
    have hp_aeval : p.aeval z = g.aeval z * P.aeval z := by
      rw [← hp_eq]; simp
    have hq_aeval : q.aeval z = g.aeval z * Q.aeval z := by
      rw [← hq_eq]; simp
    have heq : P.aeval z / Q.aeval z = p.aeval z / q.aeval z := by
      rw [hp_aeval, hq_aeval]
      field_simp [hgz, hQz]
    rw [heq]
    exact hH z hz
  have hcop : IsCoprime P Q := by
    have h := isCoprime_div_gcd_div_gcd (p := p) (q := q) hq_ne
    simpa [P, Q, g] using h
  have hadd : ∀ {A B : Multiset ℝ}, InterlacesCounts A B →
      InterlacesCounts (g.roots + A) (g.roots + B) :=
    fun h => interlacesCounts_add_left h
  by_cases hd1 : d = 1
  · have hQ_deg0 : Q.natDegree = 0 := by omega
    have hP_deg1 : P.natDegree = 1 := by omega
    have hstrict : InterlacesCounts P.roots Q.roots :=
      lemma6_aux_deg_one hQ_monic hP_deg1 hQ_deg0 hP_splits
    have hsum := hadd (A := P.roots) (B := Q.roots) hstrict
    rw [hroots_p, hroots_q]
    exact hsum
  · have hd2 : 2 ≤ d := by omega
    have hsimple_res : ∀ γ : ℝ, Q.IsRoot γ →
        Q.rootMultiplicity γ = 1 ∧
          P.eval γ / (Q /ₘ (X - C γ)).eval γ < 0 := by
      intro γ hγ
      exact herglotz_root_simple_and_residue_neg hQ_ne hQ_splits hγ hcop hH_PQ
    have hQsimple : ∀ x : ℝ, Q.IsRoot x → Q.rootMultiplicity x = 1 :=
      fun x hx => (hsimple_res x hx).1
    have hres : ∀ x : ℝ, Q.IsRoot x →
        P.eval x / (Q /ₘ (X - C x)).eval x < 0 :=
      fun x hx => (hsimple_res x hx).2
    have hP_deg' : P.natDegree = (d - 1) + 1 := by omega
    have hstrict : InterlacesCounts P.roots Q.roots :=
      strict_interlaces_of_residue_neg (m := d - 1) (by omega)
        hP_monic hQ_monic hP_deg' hQ_deg hP_splits hQ_splits hQsimple hres
    have hsum := hadd (A := P.roots) (B := Q.roots) hstrict
    rw [hroots_p, hroots_q]
    exact hsum

noncomputable def targetCoeffR {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (J : Finset (Fin m)) : ℝ :=
  (targetCoeff W J).re

noncomputable def targetPolyR {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) : ℝ[X] :=
  ∑ J : Finset (Fin m),
    Polynomial.C (targetCoeffR W J) * Polynomial.X ^ Jᶜ.card

lemma aeval_targetPolyR {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.IsSymm) (z : ℂ) :
    (targetPolyR W).aeval z = labellingAvgEval W (fun _ => z) := by
  rw [labellingAvgEval_eq_sum_coeffs]
  change (Polynomial.aeval z) (∑ J : Finset (Fin m),
    Polynomial.C (targetCoeffR W J) * Polynomial.X ^ Jᶜ.card) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  have hc : algebraMap ℝ ℂ (targetCoeffR W J) = targetCoeff W J := by
    apply Complex.ext <;> simp [targetCoeffR, targetCoeff_im_zero hW J]
  rw [hc]
  simp [Finset.prod_const]

lemma targetPolyR_monic_and_natDegree {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    (targetPolyR W).Monic ∧ (targetPolyR W).natDegree = m := by
  have hterm : ∀ (J : Finset (Fin m)) (d : ℕ),
      (Polynomial.C (targetCoeffR W J) * Polynomial.X ^ Jᶜ.card).coeff d =
        if d = Jᶜ.card then targetCoeffR W J else 0 := by
    intro J d
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : d = Jᶜ.card <;> simp [h]
  have hcard_le : ∀ J : Finset (Fin m), Jᶜ.card ≤ m := by
    intro J
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hcoeff_gt : ∀ d : ℕ, m < d → (targetPolyR W).coeff d = 0 := by
    intro d hd
    change (Polynomial.lcoeff ℝ d) (targetPolyR W) = 0
    unfold targetPolyR
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro J _
    rw [Polynomial.lcoeff_apply, hterm]
    have hne : d ≠ Jᶜ.card := by
      have := hcard_le J
      omega
    simp [hne]
  have hcoeff_m : (targetPolyR W).coeff m = 1 := by
    change (Polynomial.lcoeff ℝ m) (targetPolyR W) = 1
    unfold targetPolyR
    rw [map_sum]
    rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
    · rw [Polynomial.lcoeff_apply, hterm]
      have hm : m = (∅ : Finset (Fin m))ᶜ.card := by simp
      simp only [hm, ite_true]
      simp [targetCoeffR, targetCoeff_empty W]
    · intro J _ hJne
      rw [Polynomial.lcoeff_apply, hterm]
      have hlt : Jᶜ.card < m := by
        rw [Finset.card_compl, Fintype.card_fin]
        have hpos : 0 < J.card := Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr hJne)
        have hle : J.card ≤ m := by simpa using Finset.card_le_univ J
        omega
      have hne : m ≠ Jᶜ.card := by omega
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hnat : (targetPolyR W).natDegree = m := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro d hd
      exact hcoeff_gt d hd
    · rw [hcoeff_m]
      norm_num
  have hmonic : (targetPolyR W).Monic :=
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one m (le_of_eq hnat) hcoeff_m
  exact ⟨hmonic, hnat⟩

lemma targetPolyR_splits {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.IsSymm)
    (hdiag : ∀ k, W k k = 0) :
    (targetPolyR W).Splits := by
  apply Polynomial.Splits.of_splits_map_of_injective
    (i := algebraMap ℝ ℂ) (FaithfulSMul.algebraMap_injective ℝ ℂ)
  · exact IsAlgClosed.splits _
  · intro a ha
    have hmap_monic : ((targetPolyR W).map (algebraMap ℝ ℂ)).Monic :=
      (targetPolyR_monic_and_natDegree W).1.map (algebraMap ℝ ℂ)
    have hroot : ((targetPolyR W).map (algebraMap ℝ ℂ)).eval a = 0 :=
      (Polynomial.mem_roots hmap_monic.ne_zero).mp ha
    have haeval : labellingAvgEval W (fun _ => a) = 0 := by
      rw [← aeval_targetPolyR hW a, ← Polynomial.eval_map_algebraMap]
      exact hroot
    have haim : a.im = 0 := by
      rcases lt_trichotomy a.im 0 with hneg | hzero | hpos
      · exfalso
        have hconj_pos : InUpperHalfVec (fun _ : Fin m => conj a) := fun _ => by
          simp [InUpperHalf, Complex.conj_im]
          linarith
        have hconj_zero : labellingAvgEval W (fun _ : Fin m => conj a) = 0 := by
          rw [← conj_labellingAvgEval hW (fun _ : Fin m => a)]
          rw [haeval, map_zero]
        exact theorem1_multivariate_real_stability hW hdiag hconj_pos hconj_zero
      · exact hzero
      · exfalso
        exact theorem1_multivariate_real_stability hW hdiag (fun _ => hpos) haeval
    refine ⟨a.re, ?_⟩
    apply Complex.ext <;> simp [haim]

theorem corollary2_vertex_deletion_interlacing
    {n : ℕ} (hn : 1 ≤ n)
    {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hW : W.IsSymm)
    (hdiag : ∀ k, W k k = 0) (j : Fin (n + 1)) :
    InterlacesCounts (targetPolyR W).roots (targetPolyR (delRowCol W j)).roots := by
  have hWq : (delRowCol W j).IsSymm := delRowCol_isSymm hW j
  have hdiag_q : ∀ k, delRowCol W j k k = 0 := fun k => hdiag (j.succAbove k)
  have hpmonic : (targetPolyR W).Monic := (targetPolyR_monic_and_natDegree W).1
  have hpdeg : (targetPolyR W).natDegree = n + 1 :=
    (targetPolyR_monic_and_natDegree W).2
  have hqmonic : (targetPolyR (delRowCol W j)).Monic :=
    (targetPolyR_monic_and_natDegree (delRowCol W j)).1
  have hqdeg : (targetPolyR (delRowCol W j)).natDegree = n :=
    (targetPolyR_monic_and_natDegree (delRowCol W j)).2
  have hpsplits : (targetPolyR W).Splits := targetPolyR_splits hW hdiag
  have hqsplits : (targetPolyR (delRowCol W j)).Splits := targetPolyR_splits hWq hdiag_q
  have hH : ∀ z : ℂ, 0 < z.im →
      0 < ((targetPolyR W).aeval z / (targetPolyR (delRowCol W j)).aeval z).im := by
    intro z hz
    rw [aeval_targetPolyR hW z, aeval_targetPolyR hWq z]
    exact vertex_deletion_herglotz hW hdiag j hz
  apply lemma6_interlacing hpmonic hqmonic (by omega) hpdeg ?_ hpsplits hqsplits hH
  omega

/-- **Corollary 2 (vertex-deletion root interlacing, graph form)**:
for a finite simple graph on `Fin (n + 1)` with `n ≥ 1` and any vertex `j`, the roots of the
deletion polynomial interlace the roots of the graph polynomial. -/
theorem corollary2_graph_vertex_deletion_interlacing
    {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (j : Fin (n + 1)) :
    InterlacesCounts (targetPolyR (realAdjMat G)).roots
      (targetPolyR (delRowCol (realAdjMat G) j)).roots :=
  corollary2_vertex_deletion_interlacing hn (realAdjMat_isSymm G) (realAdjMat_diag_zero G) j

end ProofGen.MiraAlbanes
