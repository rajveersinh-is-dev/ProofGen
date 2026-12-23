import ProofGen.MiraAlbanes.Defs
import ProofGen.MiraAlbanes.HermitianLift
import ProofGen.MiraAlbanes.TensorDerivative
import ProofGen.MiraAlbanes.StabilityPreservation
import ProofGen.MiraAlbanes.Convergence

/-!
# Theorem 1 & Corollary 1: Unconditional Proof of Mira-Albanés Conjecture 6.6

- **Theorem 1 (Strict Multivariate Real Stability)**:
  For every `n : ℕ`, every real symmetric matrix `W : Matrix (Fin n) (Fin n) ℝ` with zero diagonal,
  and every `t : Fin n → ℂ` with `∀ j, 0 < (t j).im`, we have `labellingAvgEval W t ≠ 0`.
  Moreover, all principal-minor coefficients `targetCoeff W J` are real.

- **Corollary 1 (Unconditional Proof of Mira-Albanés Conjecture 6.6)**:
  For every finite simple graph `G : SimpleGraph (Fin n)`, every complex root `z : ℂ` of
  the labelling-averaged matching polynomial `graphAvgPolyC G` (`Ā(G; x, -1)`) satisfies `z.im = 0`.
-/

noncomputable section

namespace ProofGen.MiraAlbanes

open scoped Matrix BigOperators ComplexConjugate
open Matrix

/-- **Theorem 1 (Main Theorem — Strict Multivariate Real Stability)**.
For every `n : ℕ`, every real symmetric zero-diagonal matrix `W : Matrix (Fin n) (Fin n) ℝ`,
and every `t ∈ ℍ^n`, `P(W; t_1, ..., t_n) ≠ 0`. -/
theorem theorem1_multivariate_real_stability {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (hdiag : ∀ j, W j j = 0)
    {t : Fin n → ℂ} (ht : InUpperHalfVec t) :
    labellingAvgEval W t ≠ 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    unfold labellingAvgEval
    simp [Matrix.det_isEmpty]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  rw [labellingAvgEval_eq_sum_coeffs]
  refine lemma5_closure_upperHalf hn
    (fun M => approxCoeff W (M + 1))
    (targetCoeff W)
    (fun M => approxCoeff_empty (Nat.succ_pos M) W)
    (targetCoeff_empty W)
    (fun J => (lemma4_tendsto_approxCoeff hdiag J).comp (Filter.tendsto_add_atTop_nat 1))
    (fun M s hs => ?_)
    t ht
  rw [← approxEval_eq_sum_coeffs]
  rw [lemma2_approxEval_eq_liftedDeriv (Nat.succ_pos M) W s]
  apply mul_ne_zero
  · apply pow_ne_zero
    exact inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (M + 1))
  · exact lemma3_liftedDeriv_ne_zero n (M + 1) (Nat.succ_pos M)
      W hW (signKernel (M + 1)) (signKernel_isHermitian (M + 1))
      (fun _ => M) (fun _ => by omega) s hs

/-- Complex conjugation symmetry of `labellingAvgEval`: for real symmetric `W`,
`conj (P(W; t)) = P(W; conj t)`. -/
lemma conj_labellingAvgEval {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (t : Fin n → ℂ) :
    conj (labellingAvgEval W t) = labellingAvgEval W (fun j => conj (t j)) := by
  rw [labellingAvgEval_eq_sum_coeffs, labellingAvgEval_eq_sum_coeffs, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_mul, map_prod]
  congr 1
  exact Complex.conj_eq_iff_im.mpr (targetCoeff_im_zero hW J)

/-- **Corollary 1 (Unconditional Proof of Mira-Albanés Conjecture 6.6)**.
For every finite simple graph `G` on `Fin n` (including `n = 0`), every complex root `z : ℂ`
of `Ā(G; x, -1)` is real (`z.im = 0`). -/
theorem corollary1_mira_albanes_conjecture_6_6 {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : ℂ) (hroot : (graphAvgPolyC G).eval z = 0) :
    z.im = 0 := by
  rw [eval_graphAvgPolyC] at hroot
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · exfalso
    have hconj_pos : InUpperHalfVec (fun _ : Fin n => conj z) := fun _ => by
      simp [InUpperHalf, Complex.conj_im]
      linarith
    have hconj_zero : labellingAvgEval (realAdjMat G) (fun _ : Fin n => conj z) = 0 := by
      rw [← conj_labellingAvgEval (realAdjMat_isSymm G) (fun _ => z), hroot, map_zero]
    exact theorem1_multivariate_real_stability (realAdjMat_isSymm G) (realAdjMat_diag_zero G)
      hconj_pos hconj_zero
  · exact hzero
  · exfalso
    exact theorem1_multivariate_real_stability (realAdjMat_isSymm G) (realAdjMat_diag_zero G)
      (fun _ => hpos) hroot

end ProofGen.MiraAlbanes
