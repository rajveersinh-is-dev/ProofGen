module

public import ProofGen.Erdos479.Phase232PartialReHalf

/-!
# Erdős Problem 479: Phase 244 — the σ-generic core of the `Dsum` inequality

## Scope

This file is subtarget T1 of `research/wave6/DSUM_PROOF_PLAN.md` (§5): the
σ-generic core of the `D_1 + D_3 ≥ -15/64` inequality proved at `σ = 1/2` in
Phase 232 (`Dsum232_lower`, `Phase232PartialReHalf.lean:765`).

## Contents

* `theta244`, `y3_244`, `y5_244` : the angles `θ = t log 2`, `y₃ = t log 3`,
  `y₅ = t log 5` of `Dsum232_eq` (`Phase232PartialReHalf.lean:570`).
* `DsumSigmaCore σ t = 1 - 2·2^{-σ}cos θ + 2·3^{-σ}cos y₃ - 2·(2^{-σ})²cos 2θ
  + 5^{-σ}cos y₅` : the σ-generic core (`4^{-σ} = (2^{-σ})²`).
* `DsumSigmaCore_eq_Dsum232` : the anchor to the proved `σ = 1/2` case. Note
  `Dsum232 : ℝ → ℝ` is the `σ = 1/2` object, so the σ-generic object can only
  agree with it at `σ = 1/2` (there is no σ slot in `Dsum232`).
* `four_rpow_eq_A_sq`, `rpow_neg_pow244`, `B_sq_le_A_cube`,
  `B_cube_ge_A_fifth`, `E_le_A_sq`, `E_cube_ge_A_seventh`, `coeff_bounds` :
  the four coefficient links and the coefficient ranges for `σ ∈ [1/2,1]`.
* `cUPoly`, `p3Poly`, `p5Poly`, `Dsum244_poly` : the polynomial core interface
  (exact statement of plan §4.2) as a named `Prop`.
* `DsumSigmaCore_ge_poly` : the Taylor reduction
  `Q(θ,A,B,E) ≤ DsumSigmaCore σ t` for `0 ≤ t ≤ 2`.
* `DsumSigmaCore_lower_of_poly` : `Dsum244_poly → DsumSigmaCore σ t ≥ -15/64`
  for `σ ∈ [1/2,1]`, `t ∈ [3/4,2]`.

The polynomial core `Dsum244_poly` itself (T3, plan §4.2) is **not** proved
here: it is a separate diff-5 target (`Phase246DsumPoly.lean` in the plan).
This file proves everything around it, keeping it as an explicit hypothesis.

Erdős 479 stays **OPEN**: this file proves no zero-free statement and no
infinitude.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

noncomputable section

/-! ## 1. The σ-generic angles and the σ-generic core

The angles are exactly the ones appearing in `Dsum232_eq`; the core is the
σ-generic version of the expansion, with `4^{-σ}` written as `(2^{-σ})²`
(valid by `four_rpow_eq_A_sq`). -/

/-- `θ = t log 2`, the angle at `x = 2` (as in `Dsum232_eq`). -/
def theta244 (t : ℝ) : ℝ := t * Real.log 2

/-- `y₃ = t log 3`, the angle at `x = 3` (as in `Dsum232_eq`). -/
def y3_244 (t : ℝ) : ℝ := t * Real.log 3

/-- `y₅ = t log 5`, the angle at `x = 5` (as in `Dsum232_eq`). -/
def y5_244 (t : ℝ) : ℝ := t * Real.log 5

/-- The σ-generic core of the two initial second differences:
`D_σ(t) = 1 - 2A cos θ + 2B cos y₃ - 2A² cos 2θ + E cos y₅`
with `A = 2^{-σ}`, `B = 3^{-σ}`, `E = 5^{-σ}`. -/
def DsumSigmaCore (σ t : ℝ) : ℝ :=
  1 - 2 * (2 : ℝ) ^ (-σ) * Real.cos (theta244 t)
    + 2 * (3 : ℝ) ^ (-σ) * Real.cos (y3_244 t)
    - 2 * ((2 : ℝ) ^ (-σ)) ^ 2 * Real.cos (2 * theta244 t)
    + (5 : ℝ) ^ (-σ) * Real.cos (y5_244 t)

/-- **Anchor to Phase 232:** at `σ = 1/2` the σ-generic core is the proved
`Dsum232`. (`Dsum232 : ℝ → ℝ` has no σ slot, so `σ = 1/2` is the only
meaningful comparison point.) -/
theorem DsumSigmaCore_eq_Dsum232 (t : ℝ) : DsumSigmaCore (1 / 2) t = Dsum232 t := by
  rw [Dsum232_eq]
  simp only [DsumSigmaCore, theta244, y3_244, y5_244]
  have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 / 2 := rpow_two_neg_half232
  have h3 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 3 / 3 := rpow_three_neg_half232
  have h5 : (5 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 5 / 5 := rpow_five_neg_half232
  have h4 : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by
    rw [h2]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rw [h4, h2, h3, h5]
  ring

/-- `DsumSigmaCore` is even in `t` (port of `Dsum232_neg`). -/
theorem DsumSigmaCore_neg (σ t : ℝ) : DsumSigmaCore σ (-t) = DsumSigmaCore σ t := by
  simp only [DsumSigmaCore, theta244, y3_244, y5_244]
  have h2 : -t * Real.log 2 = -(t * Real.log 2) := by ring
  have h3 : -t * Real.log 3 = -(t * Real.log 3) := by ring
  have h5 : -t * Real.log 5 = -(t * Real.log 5) := by ring
  rw [h2, h3, h5, Real.cos_neg, Real.cos_neg, Real.cos_neg]
  have h22 : 2 * (-(t * Real.log 2)) = -(2 * (t * Real.log 2)) := by ring
  rw [h22, Real.cos_neg]

/-! ## 2. The four coefficient links

With `A = 2^{-σ}`, `B = 3^{-σ}`, `E = 5^{-σ}` and `σ ≥ 0`, each link is a base
comparison routed through `Real.rpow_le_rpow_of_nonpos` (antitonicity in the
base for a nonpositive exponent):

* `B² ≤ A³`  from `8 ≤ 9`   (`9^{-σ} ≤ 8^{-σ}`),
* `B³ ≥ A⁵`  from `27 ≤ 32` (`32^{-σ} ≤ 27^{-σ}`),
* `E ≤ A²`   from `4 ≤ 5`   (`5^{-σ} ≤ 4^{-σ}`),
* `E³ ≥ A⁷`  from `125 ≤ 128` (`128^{-σ} ≤ 125^{-σ}`). -/

/-- `(a^{-σ})^n = (a^n)^{-σ}`: move a natural power inside an `rpow`. -/
theorem rpow_neg_pow244 (a : ℝ) (ha : 0 ≤ a) (n : ℕ) (σ : ℝ) :
    (a ^ (-σ)) ^ n = (a ^ n) ^ (-σ) := by
  rw [← Real.rpow_natCast (a ^ (-σ)) n, ← Real.rpow_mul ha, mul_comm ((-σ)) (n : ℝ),
    Real.rpow_mul ha, Real.rpow_natCast]

/-- From `0 < a ≤ b` and `σ ≥ 0`: `b^{-σ} ≤ a^{-σ}`. -/
theorem rpow_neg_anti244 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {σ : ℝ} (hσ : 0 ≤ σ) :
    b ^ (-σ) ≤ a ^ (-σ) :=
  Real.rpow_le_rpow_of_nonpos ha hab (by linarith)

/-- `4^{-σ} = A²` with `A = 2^{-σ}`. -/
theorem four_rpow_eq_A_sq (σ : ℝ) : (4 : ℝ) ^ (-σ) = ((2 : ℝ) ^ (-σ)) ^ 2 := by
  have h : ((2 : ℝ) ^ (-σ)) ^ 2 = (4 : ℝ) ^ (-σ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-σ)) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (-σ) * ((2 : ℕ) : ℝ) = 2 * (-σ) by push_cast; ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) ^ (2 : ℝ) = 4 by rw [Real.rpow_ofNat]; norm_num]
  exact h.symm

/-- `B² ≤ A³`: `9^{-σ} ≤ 8^{-σ}` since `8 ≤ 9`. -/
theorem B_sq_le_A_cube (σ : ℝ) (hσ : 0 ≤ σ) :
    ((3 : ℝ) ^ (-σ)) ^ 2 ≤ ((2 : ℝ) ^ (-σ)) ^ 3 := by
  have h : (9 : ℝ) ^ (-σ) ≤ (8 : ℝ) ^ (-σ) :=
    rpow_neg_anti244 (by norm_num) (by norm_num) hσ
  calc ((3 : ℝ) ^ (-σ)) ^ 2 = (9 : ℝ) ^ (-σ) := by
        rw [rpow_neg_pow244 3 (by norm_num) 2 σ, show ((3 : ℝ) ^ 2) = 9 by norm_num]
    _ ≤ (8 : ℝ) ^ (-σ) := h
    _ = ((2 : ℝ) ^ (-σ)) ^ 3 := by
        rw [rpow_neg_pow244 2 (by norm_num) 3 σ, show ((2 : ℝ) ^ 3) = 8 by norm_num]

/-- `B³ ≥ A⁵`: `27^{-σ} ≥ 32^{-σ}` since `27 ≤ 32`. -/
theorem B_cube_ge_A_fifth (σ : ℝ) (hσ : 0 ≤ σ) :
    ((2 : ℝ) ^ (-σ)) ^ 5 ≤ ((3 : ℝ) ^ (-σ)) ^ 3 := by
  have h : (32 : ℝ) ^ (-σ) ≤ (27 : ℝ) ^ (-σ) :=
    rpow_neg_anti244 (by norm_num) (by norm_num) hσ
  calc ((2 : ℝ) ^ (-σ)) ^ 5 = (32 : ℝ) ^ (-σ) := by
        rw [rpow_neg_pow244 2 (by norm_num) 5 σ, show ((2 : ℝ) ^ 5) = 32 by norm_num]
    _ ≤ (27 : ℝ) ^ (-σ) := h
    _ = ((3 : ℝ) ^ (-σ)) ^ 3 := by
        rw [rpow_neg_pow244 3 (by norm_num) 3 σ, show ((3 : ℝ) ^ 3) = 27 by norm_num]

/-- `E ≤ A²`: `5^{-σ} ≤ 4^{-σ}` since `4 ≤ 5`. -/
theorem E_le_A_sq (σ : ℝ) (hσ : 0 ≤ σ) :
    (5 : ℝ) ^ (-σ) ≤ ((2 : ℝ) ^ (-σ)) ^ 2 := by
  have h : (5 : ℝ) ^ (-σ) ≤ (4 : ℝ) ^ (-σ) :=
    rpow_neg_anti244 (by norm_num) (by norm_num) hσ
  rwa [four_rpow_eq_A_sq] at h

/-- `E³ ≥ A⁷`: `125^{-σ} ≥ 128^{-σ}` since `125 ≤ 128`. -/
theorem E_cube_ge_A_seventh (σ : ℝ) (hσ : 0 ≤ σ) :
    ((2 : ℝ) ^ (-σ)) ^ 7 ≤ ((5 : ℝ) ^ (-σ)) ^ 3 := by
  have h : (128 : ℝ) ^ (-σ) ≤ (125 : ℝ) ^ (-σ) :=
    rpow_neg_anti244 (by norm_num) (by norm_num) hσ
  calc ((2 : ℝ) ^ (-σ)) ^ 7 = (128 : ℝ) ^ (-σ) := by
        rw [rpow_neg_pow244 2 (by norm_num) 7 σ, show ((2 : ℝ) ^ 7) = 128 by norm_num]
    _ ≤ (125 : ℝ) ^ (-σ) := h
    _ = ((5 : ℝ) ^ (-σ)) ^ 3 := by
        rw [rpow_neg_pow244 5 (by norm_num) 3 σ, show ((5 : ℝ) ^ 3) = 125 by norm_num]

/-! ## 3. Coefficient ranges for `σ ∈ [1/2,1]`

Each range reduces to a rational comparison of bases:
`1/2 ≤ A`, `A² ≤ 1/2`, `1/3 ≤ B`, `B² ≤ 1/3`, `1/5 ≤ E`, `E² ≤ 1/5`. -/

/-- `(n²)^{-1/2} = 1/n` for positive natural `n` written as `n * n`. -/
theorem sq_rpow_neg_half244 {n : ℝ} (hn : 0 < n) : (n * n) ^ (-(1 / 2 : ℝ)) = 1 / n := by
  have hn0 : (0 : ℝ) ≤ n := hn.le
  rw [← pow_two, ← Real.rpow_natCast n 2, ← Real.rpow_mul hn0,
    show ((2 : ℕ) : ℝ) * (-(1 / 2)) = -1 by push_cast; ring, Real.rpow_neg_one,
    inv_eq_one_div]

/-- The coefficient ranges: `A = 2^{-σ} ∈ [1/2, 1/√2]` (stated as `A² ≤ 1/2`),
`B = 3^{-σ} ∈ [1/3, 1/√3]` (as `B² ≤ 1/3`), `E = 5^{-σ} ∈ [1/5, 1/√5]`
(as `E² ≤ 1/5`). -/
theorem coeff_bounds (σ : ℝ) (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
    (1 / 2 ≤ (2 : ℝ) ^ (-σ) ∧ ((2 : ℝ) ^ (-σ)) ^ 2 ≤ 1 / 2) ∧
    (1 / 3 ≤ (3 : ℝ) ^ (-σ) ∧ ((3 : ℝ) ^ (-σ)) ^ 2 ≤ 1 / 3) ∧
    (1 / 5 ≤ (5 : ℝ) ^ (-σ) ∧ ((5 : ℝ) ^ (-σ)) ^ 2 ≤ 1 / 5) := by
  have h21 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have h31 : (3 : ℝ) ^ (-1 : ℝ) = 1 / 3 := by rw [Real.rpow_neg_one]; norm_num
  have h51 : (5 : ℝ) ^ (-1 : ℝ) = 1 / 5 := by rw [Real.rpow_neg_one]; norm_num
  have hA1 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-σ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show (-1 : ℝ) ≤ -σ by linarith)
    rwa [h21] at h
  have hA2 : ((2 : ℝ) ^ (-σ)) ^ 2 ≤ 1 / 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num)
      (show (-σ : ℝ) ≤ -(1 / 2) by linarith)
    rw [show (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 by
      rw [show (4 : ℝ) = 2 * 2 by norm_num]; exact sq_rpow_neg_half244 (by norm_num)] at h
    calc ((2 : ℝ) ^ (-σ)) ^ 2 = (4 : ℝ) ^ (-σ) := (four_rpow_eq_A_sq σ).symm
      _ ≤ 1 / 2 := h
  have hB1 : (1 / 3 : ℝ) ≤ (3 : ℝ) ^ (-σ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num)
      (show (-1 : ℝ) ≤ -σ by linarith)
    rwa [h31] at h
  have hB2 : ((3 : ℝ) ^ (-σ)) ^ 2 ≤ 1 / 3 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 9 by norm_num)
      (show (-σ : ℝ) ≤ -(1 / 2) by linarith)
    rw [show (9 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 3 by
      rw [show (9 : ℝ) = 3 * 3 by norm_num]; exact sq_rpow_neg_half244 (by norm_num)] at h
    calc ((3 : ℝ) ^ (-σ)) ^ 2 = (9 : ℝ) ^ (-σ) := by
          rw [rpow_neg_pow244 3 (by norm_num) 2 σ, show ((3 : ℝ) ^ 2) = 9 by norm_num]
      _ ≤ 1 / 3 := h
  have hE1 : (1 / 5 : ℝ) ≤ (5 : ℝ) ^ (-σ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 5 by norm_num)
      (show (-1 : ℝ) ≤ -σ by linarith)
    rwa [h51] at h
  have hE2 : ((5 : ℝ) ^ (-σ)) ^ 2 ≤ 1 / 5 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 25 by norm_num)
      (show (-σ : ℝ) ≤ -(1 / 2) by linarith)
    rw [show (25 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 5 by
      rw [show (25 : ℝ) = 5 * 5 by norm_num]; exact sq_rpow_neg_half244 (by norm_num)] at h
    calc ((5 : ℝ) ^ (-σ)) ^ 2 = (25 : ℝ) ^ (-σ) := by
          rw [rpow_neg_pow244 5 (by norm_num) 2 σ, show ((5 : ℝ) ^ 2) = 25 by norm_num]
      _ ≤ 1 / 5 := h
  exact ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩, ⟨hE1, hE2⟩⟩

/-! ## 4. The polynomial core interface and the Taylor reduction -/

/-- `cU(θ) = 1 - θ²/2 + (2/45)θ⁴`: the order-4 upper Taylor polynomial of `cos`
(`cos_upper232`, Phase 232). -/
def cUPoly (θ : ℝ) : ℝ := 1 - θ ^ 2 / 2 + (2 / 45) * θ ^ 4

/-- `p3(θ)`: lower order-6 Taylor polynomial for `cos(t log 3)`, where the mixed
argument satisfies `t log 3 ∈ [(19/12)θ, (8/5)θ]`. -/
def p3Poly (θ : ℝ) : ℝ :=
  1 - (8 / 5 * θ) ^ 2 / 2 + (19 / 12 * θ) ^ 4 / 24 - (8 / 5 * θ) ^ 6 / 720

/-- `p5(θ)`: lower order-6 Taylor polynomial for `cos(t log 5)`, where the mixed
argument satisfies `t log 5 ∈ [(58/25)θ, (7/3)θ]`. -/
def p5Poly (θ : ℝ) : ℝ :=
  1 - (7 / 3 * θ) ^ 2 / 2 + (58 / 25 * θ) ^ 4 / 24 - (7 / 3 * θ) ^ 6 / 720

/-- **The polynomial core** of the σ-extension of the `Dsum` inequality: the exact
statement of `research/wave6/DSUM_PROOF_PLAN.md` §4.2.

`A = 2^{-σ}`, `B = 3^{-σ}`, `E = 5^{-σ}`, `θ = t log 2`; all four links are used.
This is the remaining diff-5 target (T3, plan `Phase246DsumPoly.lean`). It is stated
here as a `Prop` and consumed as an explicit hypothesis: it is **not** proved in
this file. -/
def Dsum244_poly : Prop :=
  ∀ θ A B E : ℝ,
    0 ≤ θ → θ ≤ 1.3863 →
    1 / 2 ≤ A → A ^ 2 ≤ 1 / 2 →
    1 / 3 ≤ B → B ^ 2 ≤ 1 / 3 →
    B ^ 2 ≤ A ^ 3 → A ^ 5 ≤ B ^ 3 →
    1 / 5 ≤ E → E ^ 2 ≤ 1 / 5 →
    E ≤ A ^ 2 → A ^ 7 ≤ E ^ 3 →
    -(15 / 64 : ℝ) ≤
      1 - 2 * A * cUPoly θ + 2 * A ^ 2 * (1 - 2 * cUPoly θ ^ 2)
        + 2 * B * p3Poly θ + E * p5Poly θ

/-- **Taylor reduction** (interface T2 of the plan, §3.1): for `0 ≤ t ≤ 2`, with
`θ = t log 2`, `A = 2^{-σ}`, `B = 3^{-σ}`, `E = 5^{-σ}`, the σ-generic core dominates
`Q(θ,A,B,E) = 1 - 2A cU(θ) + 2A²(1 - 2cU(θ)²) + 2B p3(θ) + E p5(θ)`.

This is the σ-generic port of the Taylor chain inside `Dsum232_lower_nonneg`
(`Phase232PartialReHalf.lean:659`), with the reusable Taylor lemmas
`cos_upper232`, `cos_lower232`, `taylor6_mixed232`. -/
theorem DsumSigmaCore_ge_poly (σ t : ℝ) (h0 : 0 ≤ t) (ht : t ≤ 2) :
    1 - 2 * (2 : ℝ) ^ (-σ) * cUPoly (theta244 t) +
        2 * ((2 : ℝ) ^ (-σ)) ^ 2 * (1 - 2 * cUPoly (theta244 t) ^ 2) +
        2 * (3 : ℝ) ^ (-σ) * p3Poly (theta244 t) +
        (5 : ℝ) ^ (-σ) * p5Poly (theta244 t) ≤ DsumSigmaCore σ t := by
  simp only [DsumSigmaCore, theta244, y3_244, y5_244]
  set θ : ℝ := t * Real.log 2 with hθ
  have hθ0 : 0 ≤ θ := mul_nonneg h0 (Real.log_pos (by norm_num)).le
  have hθu : θ ≤ 1.3863 := by
    rw [hθ]
    nlinarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0]
  have hθ2 : θ ^ 2 ≤ 2 := by nlinarith [hθ0, hθu]
  have hθpi : θ ≤ Real.pi / 2 := by
    have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  have hy3u : t * Real.log 3 ≤ (8 / 5) * θ := by
    have h1 : t * Real.log 3 ≤ t * 1.0986122888 :=
      mul_le_mul_of_nonneg_left Real.log_three_lt_d9.le h0
    have h2 : t * 0.6931471803 ≤ θ := by
      rw [hθ]
      exact mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le h0
    nlinarith [h1, h2]
  have hy3l : (19 / 12) * θ ≤ t * Real.log 3 := by
    have h1 : t * 1.0986122885 ≤ t * Real.log 3 :=
      mul_le_mul_of_nonneg_left Real.log_three_gt_d9.le h0
    have h2 : θ ≤ t * 0.6931471808 := by
      rw [hθ]
      exact mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0
    nlinarith [h1, h2]
  have hy5u : t * Real.log 5 ≤ (7 / 3) * θ := by
    have h1 : t * Real.log 5 ≤ t * 1.6094379126 :=
      mul_le_mul_of_nonneg_left Real.log_five_lt_d9.le h0
    have h2 : t * 0.6931471803 ≤ θ := by
      rw [hθ]
      exact mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le h0
    nlinarith [h1, h2]
  have hy5l : (58 / 25) * θ ≤ t * Real.log 5 := by
    have h1 : t * 1.6094379123 ≤ t * Real.log 5 :=
      mul_le_mul_of_nonneg_left Real.log_five_gt_d9.le h0
    have h2 : θ ≤ t * 0.6931471808 := by
      rw [hθ]
      exact mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0
    nlinarith [h1, h2]
  have hcU : Real.cos θ ≤ cUPoly θ := by
    rw [cUPoly]
    exact cos_upper232 hθ2
  have hcosθ0 : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hθpi
  have hp3 : p3Poly θ ≤ Real.cos (t * Real.log 3) := by
    rw [p3Poly]
    exact (taylor6_mixed232 (by positivity : (0 : ℝ) ≤ 19 / 12 * θ) hy3l hy3u).trans
      (cos_lower232 _)
  have hp5 : p5Poly θ ≤ Real.cos (t * Real.log 5) := by
    rw [p5Poly]
    exact (taylor6_mixed232 (by positivity : (0 : ℝ) ≤ 58 / 25 * θ) hy5l hy5u).trans
      (cos_lower232 _)
  have hE0 : (0 : ℝ) ≤ (5 : ℝ) ^ (-σ) := Real.rpow_nonneg (by norm_num) _
  have hmul2 : 2 * (2 : ℝ) ^ (-σ) * Real.cos θ ≤ 2 * (2 : ℝ) ^ (-σ) * cUPoly θ :=
    mul_le_mul_of_nonneg_left hcU (by positivity)
  have hsq : Real.cos θ ^ 2 ≤ cUPoly θ ^ 2 := pow_le_pow_left₀ hcosθ0 hcU 2
  have hcos2 : 2 * ((2 : ℝ) ^ (-σ)) ^ 2 * (1 - 2 * cUPoly θ ^ 2) ≤
      - 2 * ((2 : ℝ) ^ (-σ)) ^ 2 * Real.cos (2 * θ) := by
    have h := mul_le_mul_of_nonneg_left hsq (sq_nonneg ((2 : ℝ) ^ (-σ)))
    rw [Real.cos_two_mul]
    nlinarith [h]
  have h3c : 2 * (3 : ℝ) ^ (-σ) * p3Poly θ ≤
      2 * (3 : ℝ) ^ (-σ) * Real.cos (t * Real.log 3) :=
    mul_le_mul_of_nonneg_left hp3 (by positivity)
  have h5c : (5 : ℝ) ^ (-σ) * p5Poly θ ≤ (5 : ℝ) ^ (-σ) * Real.cos (t * Real.log 5) :=
    mul_le_mul_of_nonneg_left hp5 hE0
  linarith [hmul2, hcos2, h3c, h5c]

/-- **T1 assembly:** assuming the polynomial core `Dsum244_poly`, the σ-generic `Dsum`
bound `-15/64` holds for `σ ∈ [1/2,1]` and `t ∈ [3/4,2]`.

The four coefficient links enter as the hypotheses of `Dsum244_poly`; the ranges
`σ ∈ [1/2,1]` give `1/2 ≤ A`, `A² ≤ 1/2`, `1/3 ≤ B`, `B² ≤ 1/3`, `1/5 ≤ E`,
`E² ≤ 1/5` (`coeff_bounds`). -/
theorem DsumSigmaCore_lower_of_poly (h : Dsum244_poly) :
    ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ t ∈ Set.Icc (3 / 4 : ℝ) 2,
      -(15 / 64 : ℝ) ≤ DsumSigmaCore σ t := by
  intro σ hσ t ht
  obtain ⟨hσ1, hσ2⟩ := hσ
  obtain ⟨ht1, ht2⟩ := ht
  have h0 : 0 ≤ t := by linarith
  have hθ0 : 0 ≤ theta244 t := by
    rw [theta244]
    exact mul_nonneg h0 (Real.log_pos (by norm_num)).le
  have hθu : theta244 t ≤ 1.3863 := by
    rw [theta244]
    nlinarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0, ht2]
  obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩, ⟨hE1, hE2⟩⟩ := coeff_bounds σ hσ1 hσ2
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hlink1 : ((3 : ℝ) ^ (-σ)) ^ 2 ≤ ((2 : ℝ) ^ (-σ)) ^ 3 := B_sq_le_A_cube σ hσ0
  have hlink2 : ((2 : ℝ) ^ (-σ)) ^ 5 ≤ ((3 : ℝ) ^ (-σ)) ^ 3 := B_cube_ge_A_fifth σ hσ0
  have hlink3 : (5 : ℝ) ^ (-σ) ≤ ((2 : ℝ) ^ (-σ)) ^ 2 := E_le_A_sq σ hσ0
  have hlink4 : ((2 : ℝ) ^ (-σ)) ^ 7 ≤ ((5 : ℝ) ^ (-σ)) ^ 3 := E_cube_ge_A_seventh σ hσ0
  have hpoly := h (theta244 t) ((2 : ℝ) ^ (-σ)) ((3 : ℝ) ^ (-σ)) ((5 : ℝ) ^ (-σ))
    hθ0 hθu hA1 hA2 hB1 hB2 hlink1 hlink2 hE1 hE2 hlink3 hlink4
  have hQ := DsumSigmaCore_ge_poly σ t h0 ht2
  linarith

end

end ProofGen.Erdos479
