module

public import ProofGen.Erdos479.Phase232StripL

/-!
# Phase 340: a polynomial disc upper bound for `L(s, χ₃)`

## Goal

This file supplies **one** Borel–Carathéodory ingredient for the `χ₃`
strip-log lower route of Phase 251: a polynomial upper bound

`‖L(z, χ₃)‖ ≤ C · (‖z‖ + 2) ^ 8`  for  `1/2 ≤ Re z ≤ 2`  and  `1 ≤ |Im z|`

(with `C = 3`).  It is the `L(χ₃)` analogue of the `ζ` disc bound
`exists_norm_riemannZeta_le_ball235` (`Phase235LogDeriv177.lean:115`).

## Route (honest note)

On the whole assigned range `1/2 ≤ Re z ≤ 2` the strip bound
`norm_LFunction_chi3_le_strip232` already gives `‖L(z, χ₃)‖ ≤ 3(|Im z| + 2)`;
since `|Im z| + 2 ≤ (‖z‖ + 2) ^ 8` for `‖z‖ + 2 ≥ 1`, the polynomial form
follows with `C = 3`.  No three-lines interpolation is needed for this exact
range (the Hadamard boundary at `Re = -1/2`,
`exists_norm_LFunction_chi3_neg_half_le232`, is not consumed here).

## Scope

This is a single bounded ingredient.  It does **not** prove
`ChiStripLogLower251`, does not supply a χ good-height selection, and gives
**no** infinitude statement.  Erdős 479 remains **OPEN**.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Metric

noncomputable section

/-- **Polynomial disc upper bound for `L(·, χ₃)` (Phase 340).**  There is
`C > 0` with `‖L(z, χ₃)‖ ≤ C·(‖z‖ + 2)⁸` for `1/2 ≤ Re z ≤ 2` and
`1 ≤ |Im z|`.  Immediate from the strip bound
`norm_LFunction_chi3_le_strip232` (`‖L‖ ≤ 3(|Im z|+2)`) and
`|Im z| + 2 ≤ (‖z‖ + 2)⁸`. -/
theorem exists_norm_LFunction_chi3_le_disc232 :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
      ‖DirichletCharacter.LFunction chi3Dir226 z‖ ≤ C * (‖z‖ + 2) ^ 8 := by
  refine ⟨3, by norm_num, fun z h1 h2 _ht => ?_⟩
  have hstrip : ‖DirichletCharacter.LFunction chi3Dir226 z‖ ≤ 3 * (|z.im| + 2) :=
    norm_LFunction_chi3_le_strip232 (s := z) h1 h2
  have hnorm0 : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
  have hX : (|z.im| + 2) ≤ (‖z‖ + 2) ^ 8 := by
    have hle : (|z.im| + 2) ≤ ‖z‖ + 2 := by
      have := Complex.abs_im_le_norm z
      linarith
    have h1' : (1 : ℝ) ≤ ‖z‖ + 2 := by linarith
    have h8 : (‖z‖ + 2) ≤ (‖z‖ + 2) ^ 8 := by
      calc (‖z‖ + 2) = (‖z‖ + 2) * 1 := by ring
        _ ≤ (‖z‖ + 2) * (‖z‖ + 2) ^ 7 := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            exact one_le_pow₀ h1' (n := 7)
        _ = (‖z‖ + 2) ^ 8 := by ring
    linarith
  calc ‖DirichletCharacter.LFunction chi3Dir226 z‖ ≤ 3 * (|z.im| + 2) := hstrip
    _ ≤ 3 * (‖z‖ + 2) ^ 8 := by
        exact mul_le_mul_of_nonneg_left hX (by norm_num)

end

end ProofGen.Erdos479
