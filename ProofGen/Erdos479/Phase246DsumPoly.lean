module

public import ProofGen.Erdos479.Phase244SigmaCore

/-!
# Erdős Problem 479: Phase 246 — the polynomial core of the σ-generic `Dsum` inequality

## Scope

This file is subtarget T3 of `research/wave6/DSUM_PROOF_PLAN.md` (§4.2, §5): the
pure polynomial inequality `Dsum244_poly` stated in
`ProofGen/Erdos479/Phase244SigmaCore.lean`.  It is the long pole of the σ-generic
`D_1 + D_3 ≥ -15/64` bound (`Dsum232_lower` at `σ = 1/2`, Phase 232).

## Statement

For `θ ∈ [0, 1.3863]`, `A ∈ [1/2, 1/√2]`, `B ∈ [1/3, 1/√3]`, `E ∈ [1/5, 1/√5]` with
the four links `B² ≤ A³`, `B³ ≥ A⁵`, `E ≤ A²`, `E³ ≥ A⁷`:

`-15/64 ≤ 1 - 2A·cU(θ) + 2A²(1 - 2cU(θ)²) + 2B·p3(θ) + E·p5(θ)`

where `cU`, `p3`, `p5` are the Taylor polynomials of Phase 244.  The exact relaxed
minimum is `2^{1/6} + 2^{-7/6} - √2 = 0.1536978…` (plan §3.4), so the constant
`-15/64 = -0.2344` has a large margin; Erdős 479 stays **OPEN**.

## Proof strategy

1. **Sign split** on `p3(θ)` and `p5(θ)` (no root ordering is needed, plan §3.5).
2. In each case replace the fractional-power links by *rational monomial proxies*
   `ℓ₁(A) = (8/9)A² ≤ A^{5/3}`, `ℓ₂(A) = (79/100)A² ≤ A^{7/3}`, `ℓ₃(A) = (6/7)A ≥ A^{3/2}`
   (valid on `[1/2, 1/√2]`), each proved in pure polynomial form
   (`ℓ₁³ ≤ A⁵`, `ℓ₂³ ≤ A⁷`, `A³ ≤ ℓ₃²`).
3. Each case is then a bivariate polynomial inequality in `(θ, A)`, closed by
   `nlinarith` after reducing the monomials with `θ² ≤ 2` and `A² ∈ [1/4, 1/2]`.

The proxies are chosen to be *monomials* in `A` (no constant term in the `B`, `E`
multipliers): the worst proxy chain value is `-0.1303…` at `(θ,A) = (0, 1/√2)`,
still `0.104` above `-15/64` (the plan's mixed proxies give `0.145`; both suffice).

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

noncomputable section

/-! ## 1. Rational monomial proxies for the fractional-power links

`A = 2^{-σ}` with `σ ∈ [1/2, 1]`, so `A ∈ [1/2, 1/√2]`.  On this range

* `(8/9)A² ≤ A^{5/3}` because `(8/9)³ ≤ 1/A` (indeed `A ≤ 1 ≤ 729/512`),
* `(79/100)A² ≤ A^{7/3}` because `(79/100)³ ≤ 1/2 ≤ A`,
* `(6/7)A ≥ A^{3/2}` because `A ≤ 36/49` (indeed `A² ≤ 1/2 < (36/49)²`).

Each is stated only in polynomial form (cubes and squares), so `nlinarith` can use it. -/

/-- `ℓ₁(A) = (8/9)A²`, a monomial lower-bound proxy for `A^{5/3}`. -/
def l1P (A : ℝ) : ℝ := 8 / 9 * A ^ 2

/-- `ℓ₂(A) = (79/100)A²`, a monomial lower-bound proxy for `A^{7/3}`. -/
def l2P (A : ℝ) : ℝ := 79 / 100 * A ^ 2

/-- `ℓ₃(A) = (6/7)A`, a monomial upper-bound proxy for `A^{3/2}`. -/
def l3P (A : ℝ) : ℝ := 6 / 7 * A

theorem l1P_nonneg (A : ℝ) : 0 ≤ l1P A := by
  rw [l1P]
  positivity

theorem l2P_nonneg (A : ℝ) : 0 ≤ l2P A := by
  rw [l2P]
  positivity

theorem l3P_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ l3P A := by
  rw [l3P]
  positivity

/-- `ℓ₁(A)³ ≤ A⁵`, the polynomial form of `ℓ₁(A) ≤ A^{5/3}`. -/
theorem l1P_cube_le {A : ℝ} (hA : 1 / 2 ≤ A) (hA2 : A ^ 2 ≤ 1 / 2) : l1P A ^ 3 ≤ A ^ 5 := by
  have hA0 : 0 ≤ A := by linarith
  have hA5 : (0 : ℝ) ≤ A ^ 5 := by positivity
  have hA1 : A ≤ 729 / 512 := by
    have h1 : A ≤ 1 := by nlinarith [hA, hA2, mul_nonneg hA0 (sub_nonneg.mpr hA)]
    linarith
  have h6 : A ^ 6 ≤ (729 / 512) * A ^ 5 := by
    nlinarith [mul_le_mul_of_nonneg_left hA1 hA5]
  rw [l1P]
  nlinarith [h6]

/-- `ℓ₂(A)³ ≤ A⁷`, the polynomial form of `ℓ₂(A) ≤ A^{7/3}`. -/
theorem l2P_cube_le {A : ℝ} (hA : 1 / 2 ≤ A) : l2P A ^ 3 ≤ A ^ 7 := by
  have hA0 : 0 < A := by linarith
  have hA6 : (0 : ℝ) < A ^ 6 := pow_pos hA0 6
  have hc : (79 / 100 : ℝ) ^ 3 ≤ A := by norm_num; linarith
  have h : ((79 / 100 : ℝ) ^ 3) * A ^ 6 ≤ A * A ^ 6 :=
    mul_le_mul_of_nonneg_right hc hA6.le
  calc l2P A ^ 3 = ((79 / 100 : ℝ) ^ 3) * A ^ 6 := by
        rw [l2P]; ring
    _ ≤ A * A ^ 6 := h
    _ = A ^ 7 := by ring

/-- `A³ ≤ ℓ₃(A)²`, the polynomial form of `A^{3/2} ≤ ℓ₃(A)`. -/
theorem l3P_sq_ge {A : ℝ} (hA : 1 / 2 ≤ A) (hA2 : A ^ 2 ≤ 1 / 2) : A ^ 3 ≤ l3P A ^ 2 := by
  have hA0 : 0 ≤ A := by linarith
  have hA1 : A ≤ 36 / 49 := by
    nlinarith [hA, hA2, mul_nonneg hA0 (sub_nonneg.mpr hA0)]
  rw [l3P]
  nlinarith [mul_le_mul_of_nonneg_left hA1 (sq_nonneg A)]

/-! ## 2. The four sign cases of the polynomial core

Each case is the bivariate polynomial inequality in `(θ, A)` obtained from
`Dsum244_poly` after replacing `B`, `E` by the proxies of the corresponding signs
of `p3Poly θ`, `p5Poly θ`.  `θ² ≤ 2` and `A² ∈ [1/4, 1/2]` reduce the monomials. -/

set_option maxHeartbeats 4000000 in -- degree-10 bivariate `nlinarith` goal (cf. Phase 232)
/-- Case `p3 ≥ 0`, `p5 ≥ 0`: `B ≥ ℓ₁`, `E ≥ ℓ₂`. -/
theorem Dsum244_poly_case_pp (θ A : ℝ) (hθ2 : θ ^ 2 ≤ 2)
    (hA : 1 / 2 ≤ A) (hA2 : A ^ 2 ≤ 1 / 2) :
    -(15 / 64 : ℝ) ≤
      1 - 2 * A * cUPoly θ + 2 * A ^ 2 * (1 - 2 * cUPoly θ ^ 2)
        + 2 * l1P A * p3Poly θ + l2P A * p5Poly θ := by
  have hv0 : 0 ≤ θ ^ 2 := sq_nonneg θ
  have h22 : (θ ^ 2) ^ 2 ≤ 2 * θ ^ 2 := by nlinarith
  have h23 : (θ ^ 2) ^ 3 ≤ 2 * (θ ^ 2) ^ 2 := by nlinarith
  have h24 : (θ ^ 2) ^ 4 ≤ 4 * (θ ^ 2) ^ 2 := by nlinarith
  have hA0 : 0 ≤ A := by linarith
  have hw1 : 1 / 4 ≤ A ^ 2 := by nlinarith
  have hw4 : A ^ 4 ≤ 3 / 4 * A ^ 2 - 1 / 8 := by nlinarith
  simp only [cUPoly, p3Poly, p5Poly, l1P, l2P]
  nlinarith [hv0, hθ2, h22, h23, h24, hA, hA2, hA0, hw1, hw4]

/-- Case `p3 ≥ 0`, `p5 ≤ 0`: `B ≥ ℓ₁`, `E ≤ A²`. -/
theorem Dsum244_poly_case_pm (θ A : ℝ) (hθ2 : θ ^ 2 ≤ 2)
    (hA : 1 / 2 ≤ A) (hA2 : A ^ 2 ≤ 1 / 2) :
    -(15 / 64 : ℝ) ≤
      1 - 2 * A * cUPoly θ + 2 * A ^ 2 * (1 - 2 * cUPoly θ ^ 2)
        + 2 * l1P A * p3Poly θ + A ^ 2 * p5Poly θ := by
  have hv0 : 0 ≤ θ ^ 2 := sq_nonneg θ
  have h22 : (θ ^ 2) ^ 2 ≤ 2 * θ ^ 2 := by nlinarith
  have h23 : (θ ^ 2) ^ 3 ≤ 2 * (θ ^ 2) ^ 2 := by nlinarith
  have h24 : (θ ^ 2) ^ 4 ≤ 4 * (θ ^ 2) ^ 2 := by nlinarith
  have hA0 : 0 ≤ A := by linarith
  have hw1 : 1 / 4 ≤ A ^ 2 := by nlinarith
  have hw4 : A ^ 4 ≤ 3 / 4 * A ^ 2 - 1 / 8 := by nlinarith
  simp only [cUPoly, p3Poly, p5Poly, l1P]
  nlinarith [hv0, hθ2, h22, h23, h24, hA, hA2, hA0, hw1, hw4]

/-- Case `p3 ≤ 0`, `p5 ≥ 0`: `B ≤ ℓ₃`, `E ≥ ℓ₂`. -/
theorem Dsum244_poly_case_mp (θ A : ℝ) (hθ2 : θ ^ 2 ≤ 2)
    (hA : 1 / 2 ≤ A) (hA2 : A ^ 2 ≤ 1 / 2) :
    -(15 / 64 : ℝ) ≤
      1 - 2 * A * cUPoly θ + 2 * A ^ 2 * (1 - 2 * cUPoly θ ^ 2)
        + 2 * l3P A * p3Poly θ + l2P A * p5Poly θ := by
  have hv0 : 0 ≤ θ ^ 2 := sq_nonneg θ
  have h22 : (θ ^ 2) ^ 2 ≤ 2 * θ ^ 2 := by nlinarith
  have h23 : (θ ^ 2) ^ 3 ≤ 2 * (θ ^ 2) ^ 2 := by nlinarith
  have h24 : (θ ^ 2) ^ 4 ≤ 4 * (θ ^ 2) ^ 2 := by nlinarith
  have hA0 : 0 ≤ A := by linarith
  have hw1 : 1 / 4 ≤ A ^ 2 := by nlinarith
  have hw4 : A ^ 4 ≤ 3 / 4 * A ^ 2 - 1 / 8 := by nlinarith
  have hA3u : A ^ 3 ≤ A / 2 := by nlinarith
  have hA3l : A / 4 ≤ A ^ 3 := by nlinarith
  simp only [cUPoly, p3Poly, p5Poly, l2P, l3P]
  nlinarith [hv0, hθ2, h22, h23, h24, hA, hA2, hA0, hw1, hw4, hA3u, hA3l]

/-- Case `p3 ≤ 0`, `p5 ≤ 0`: `B ≤ ℓ₃`, `E ≤ A²`. -/
theorem Dsum244_poly_case_mm (θ A : ℝ) (hθ2 : θ ^ 2 ≤ 2)
    (hA : 1 / 2 ≤ A) (hA2 : A ^ 2 ≤ 1 / 2) :
    -(15 / 64 : ℝ) ≤
      1 - 2 * A * cUPoly θ + 2 * A ^ 2 * (1 - 2 * cUPoly θ ^ 2)
        + 2 * l3P A * p3Poly θ + A ^ 2 * p5Poly θ := by
  have hv0 : 0 ≤ θ ^ 2 := sq_nonneg θ
  have h22 : (θ ^ 2) ^ 2 ≤ 2 * θ ^ 2 := by nlinarith
  have h23 : (θ ^ 2) ^ 3 ≤ 2 * (θ ^ 2) ^ 2 := by nlinarith
  have h24 : (θ ^ 2) ^ 4 ≤ 4 * (θ ^ 2) ^ 2 := by nlinarith
  have hA0 : 0 ≤ A := by linarith
  have hw1 : 1 / 4 ≤ A ^ 2 := by nlinarith
  have hw4 : A ^ 4 ≤ 3 / 4 * A ^ 2 - 1 / 8 := by nlinarith
  have hA3u : A ^ 3 ≤ A / 2 := by nlinarith
  have hA3l : A / 4 ≤ A ^ 3 := by nlinarith
  simp only [cUPoly, p3Poly, p5Poly, l3P]
  nlinarith [hv0, hθ2, h22, h23, h24, hA, hA2, hA0, hw1, hw4, hA3u, hA3l]

/-! ## 3. The polynomial core `Dsum244_poly`

Four-way sign split on `p3(θ)`, `p5(θ)`; in each branch the links are converted to
the proxy bounds of §1 and the corresponding case lemma of §2 is applied. -/

/-- **The polynomial core, proved:** `Dsum244_poly` of Phase 244 (plan §4.2). -/
theorem Dsum244_poly_proved246 : Dsum244_poly := by
  intro θ A B E hθ0 hθu hA hA2 hB hB2 hBsq hB3 hE hE2 hEA hE3
  have hθ2 : θ ^ 2 ≤ 2 := by nlinarith
  have hA0 : 0 ≤ A := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hE0 : 0 ≤ E := by linarith
  by_cases hp3 : 0 ≤ p3Poly θ
  · by_cases hp5 : 0 ≤ p5Poly θ
    · -- `p3 ≥ 0`, `p5 ≥ 0`
      have hl1 : l1P A ≤ B :=
        (pow_le_pow_iff_left₀ (l1P_nonneg A) hB0 (by norm_num : (3 : ℕ) ≠ 0)).mp
          (le_trans (l1P_cube_le hA hA2) hB3)
      have hl2 : l2P A ≤ E :=
        (pow_le_pow_iff_left₀ (l2P_nonneg A) hE0 (by norm_num : (3 : ℕ) ≠ 0)).mp
          (le_trans (l2P_cube_le hA) hE3)
      have h2 : 2 * l1P A * p3Poly θ ≤ 2 * B * p3Poly θ := by nlinarith
      have h5 : l2P A * p5Poly θ ≤ E * p5Poly θ := by nlinarith
      have hc := Dsum244_poly_case_pp θ A hθ2 hA hA2
      linarith
    · -- `p3 ≥ 0`, `p5 ≤ 0`
      have hp5' : p5Poly θ ≤ 0 := le_of_not_ge hp5
      have hl1 : l1P A ≤ B :=
        (pow_le_pow_iff_left₀ (l1P_nonneg A) hB0 (by norm_num : (3 : ℕ) ≠ 0)).mp
          (le_trans (l1P_cube_le hA hA2) hB3)
      have h2 : 2 * l1P A * p3Poly θ ≤ 2 * B * p3Poly θ := by nlinarith
      have h5 : A ^ 2 * p5Poly θ ≤ E * p5Poly θ := by nlinarith
      have hc := Dsum244_poly_case_pm θ A hθ2 hA hA2
      linarith
  · -- `p3 ≤ 0`
    have hp3' : p3Poly θ ≤ 0 := le_of_not_ge hp3
    have hl3 : B ≤ l3P A :=
      (pow_le_pow_iff_left₀ hB0 (l3P_nonneg hA0) (by norm_num : (2 : ℕ) ≠ 0)).mp
        (le_trans hBsq (l3P_sq_ge hA hA2))
    have h2 : 2 * l3P A * p3Poly θ ≤ 2 * B * p3Poly θ := by nlinarith
    by_cases hp5 : 0 ≤ p5Poly θ
    · -- `p3 ≤ 0`, `p5 ≥ 0`
      have hl2 : l2P A ≤ E :=
        (pow_le_pow_iff_left₀ (l2P_nonneg A) hE0 (by norm_num : (3 : ℕ) ≠ 0)).mp
          (le_trans (l2P_cube_le hA) hE3)
      have h5 : l2P A * p5Poly θ ≤ E * p5Poly θ := by nlinarith
      have hc := Dsum244_poly_case_mp θ A hθ2 hA hA2
      linarith
    · -- `p3 ≤ 0`, `p5 ≤ 0`
      have hp5' : p5Poly θ ≤ 0 := le_of_not_ge hp5
      have h5 : A ^ 2 * p5Poly θ ≤ E * p5Poly θ := by nlinarith
      have hc := Dsum244_poly_case_mm θ A hθ2 hA hA2
      linarith

/-! ## 4. Assembly: the σ-generic `Dsum` bound on `σ ∈ [1/2,1]`, `t ∈ [3/4,2]` -/

/-- **The σ-generic `Dsum` bound:** `DsumSigmaCore σ t ≥ -15/64` for
`σ ∈ [1/2,1]` and `t ∈ [3/4,2]`, by Phase 244's `DsumSigmaCore_lower_of_poly` fed with
the polynomial core proved above. -/
theorem DsumSigmaCore_lower246 :
    ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ t ∈ Set.Icc (3 / 4 : ℝ) 2,
      -(15 / 64 : ℝ) ≤ DsumSigmaCore σ t :=
  DsumSigmaCore_lower_of_poly Dsum244_poly_proved246

end

end ProofGen.Erdos479
