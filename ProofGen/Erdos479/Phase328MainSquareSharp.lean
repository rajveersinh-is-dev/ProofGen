module

public import ProofGen.Erdos479.Phase255SignedLinearL2
public import ProofGen.Erdos479.Phase267SignedTail

/-!
# Erdős Problem 479: Phase 328 — sharpened L²-to-signed reduction (`C ≤ 4`)

Phase 255 reduced the open linear L² main bound `MainSquareLinearFour255`
to `SignedEquidPositive237 4` by choosing the weak constant
`c = 1/(√C + 1)`, for which `c·√C ≤ 1` holds for *every* `C ≥ 0`.  That
wastes the slack: to reach the sharp constant `c = 1/2` of
`SignedEquidHypFour` one only needs `(1/2)·√C ≤ 1`, i.e. `√C ≤ 2`, i.e.
`C ≤ 4`.

This file proves exactly that sharpening: from the L²-linear main bound
with constant `C ≤ 4` (and `C ≥ 0`) we conclude `SignedEquidHypFour 4`.

Route (all steps verified against the in-tree sources):

* Cauchy–Schwarz (`mainFour_sq_le_card_mul_mainSquareSum255`, Phase 255:34)
  plus the assumed L² bound gives `mainFour^2 ≤ C · #adm^2`;
* taking square roots (`Real.sqrt_sq`, `Real.sqrt_mul`) gives
  `mainFour ≤ √C · #adm`;
* `C ≤ 4` gives `√C ≤ 2`, hence `(1/2)·mainFour ≤ #adm`;
* `#adm ≤ nuSumFour` (`card_admLeFour_le_nuSumFour267`, Phase 267:275);
* conclude with `signedEquidHypFour_iff_weakHalf168` (Phase 168:149).

Scope: this only *weakens the needed constant* from `C ≤ 1` (the implicit
threshold of the Phase 255 choice) to `C ≤ 4`.  It does **not** prove
`MainSquareLinearFour255`, and it gives no infinitude: `SignedEquidHypFour`
stays an open named hypothesis.  Erdős 479 remains OPEN.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **Sharpened N1 reduction.** If the squared per-prime main terms satisfy an
eventual linear bound `mainSquareSumFour 4 X ≤ C · #admLeFour 4 X` with
`0 ≤ C ≤ 4`, then the signed equidistribution hypothesis `SignedEquidHypFour 4`
holds.

The threshold `C ≤ 4` is sharp for this route: it is exactly
`(1/2)·√C ≤ 1`, the condition needed to reach the fixed constant `1/2`. -/
theorem signedEquidHypFour_of_mainSquareLinear_le_four
    {C : ℝ} (hC0 : 0 ≤ C) (hC4 : C ≤ 4)
    (h : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      mainSquareSumFour (4 : ℤ) X ≤ C * ((admLeFour (4 : ℤ) X).card : ℝ)) :
    SignedEquidHypFour (4 : ℤ) := by
  obtain ⟨X₀, hX⟩ := h
  -- Step 1: square the Cauchy–Schwarz bound and insert the assumed L² bound.
  have hsq : ∀ X : ℕ, X₀ ≤ X →
      (mainFour (4 : ℤ) X) ^ 2 ≤
        C * ((admLeFour (4 : ℤ) X).card : ℝ) ^ 2 := by
    intro X hX0
    have hcs := mainFour_sq_le_card_mul_mainSquareSum255 (4 : ℤ) X
    have hN0 : (0 : ℝ) ≤ ((admLeFour (4 : ℤ) X).card : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hX X hX0) hN0
    calc (mainFour (4 : ℤ) X) ^ 2
        ≤ ((admLeFour (4 : ℤ) X).card : ℝ) *
            mainSquareSumFour (4 : ℤ) X := hcs
      _ ≤ ((admLeFour (4 : ℤ) X).card : ℝ) *
            (C * ((admLeFour (4 : ℤ) X).card : ℝ)) := hmul
      _ = C * ((admLeFour (4 : ℤ) X).card : ℝ) ^ 2 := by ring
  -- Step 2: take square roots: `mainFour ≤ √C · #adm`.
  have hmain_le : ∀ X : ℕ, X₀ ≤ X →
      mainFour (4 : ℤ) X ≤
        Real.sqrt C * ((admLeFour (4 : ℤ) X).card : ℝ) := by
    intro X hX0
    have hN0 : (0 : ℝ) ≤ ((admLeFour (4 : ℤ) X).card : ℝ) := by positivity
    have hmain0 : (0 : ℝ) ≤ mainFour (4 : ℤ) X := mainFour_nonneg
    have hroot := Real.sqrt_le_sqrt (hsq X hX0)
    rw [Real.sqrt_sq hmain0] at hroot
    have hrhs : Real.sqrt
        (C * ((admLeFour (4 : ℤ) X).card : ℝ) ^ 2) =
        Real.sqrt C * ((admLeFour (4 : ℤ) X).card : ℝ) := by
      rw [Real.sqrt_mul hC0, Real.sqrt_sq hN0]
    rwa [hrhs] at hroot
  -- Step 3: `√C ≤ 2` from `C ≤ 4`.
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt2 : Real.sqrt C ≤ 2 := by
    have h4 : Real.sqrt C ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hC4
    rwa [hsqrt4] at h4
  -- Step 4: assemble `(1/2)·mainFour ≤ nuSumFour`, i.e. the weak half form.
  have hweak : WeakSignedEquidFour168 (4 : ℤ) (1 / 2) := by
    refine ⟨X₀, fun X hX0 => ?_⟩
    have hN0 : (0 : ℝ) ≤ ((admLeFour (4 : ℤ) X).card : ℝ) := by positivity
    have hhalf_sqrt : (1 / 2) * Real.sqrt C ≤ 1 := by linarith
    have h1 : (1 / 2) * mainFour (4 : ℤ) X ≤
        (1 / 2) * (Real.sqrt C * ((admLeFour (4 : ℤ) X).card : ℝ)) :=
      mul_le_mul_of_nonneg_left (hmain_le X hX0) (by norm_num)
    have h2 : (1 / 2) * (Real.sqrt C * ((admLeFour (4 : ℤ) X).card : ℝ)) ≤
        ((admLeFour (4 : ℤ) X).card : ℝ) := by
      calc (1 / 2) * (Real.sqrt C * ((admLeFour (4 : ℤ) X).card : ℝ))
          = ((1 / 2) * Real.sqrt C) * ((admLeFour (4 : ℤ) X).card : ℝ) := by ring
        _ ≤ 1 * ((admLeFour (4 : ℤ) X).card : ℝ) :=
            mul_le_mul_of_nonneg_right hhalf_sqrt hN0
        _ = ((admLeFour (4 : ℤ) X).card : ℝ) := one_mul _
    exact le_trans h1 (le_trans h2 (card_admLeFour_le_nuSumFour267 X))
  -- Step 5: the weak half form is exactly `SignedEquidHypFour`.
  exact (signedEquidHypFour_iff_weakHalf168 (4 : ℤ)).mpr hweak

end ProofGen.Erdos479
