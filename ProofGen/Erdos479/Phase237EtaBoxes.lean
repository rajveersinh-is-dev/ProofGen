module

public import ProofGen.Erdos479.Phase218BoxesC
public import ProofGen.Erdos479.Phase218BoxesD
public import ProofGen.Erdos479.Phase232PartialReHalf
public import ProofGen.Erdos479.Phase231EtaHalf

/-!
# Erdős Problem 479: Phase 237 — assembling the Phase 218C/218D eta boxes

## Content

Phase 218C certifies three `1/64` boxes at low `σ` (`eta_box218C_1..3`,
`eta_lower_certified_region218C`: `‖η‖ ≥ 1/200` on their union) and Phase 218D
three boxes at high `σ` (`eta_box218D_1..3`,
`eta_lower_certified_region218D`: `‖η‖ ≥ 1/10` on their union).  This file:

1. **Bridges the boxes to the critical line** `Re s = 1/2`.  Only Phase 218C
   box 1 has `1/2` in its `σ`-range (boxes 2-3 start at `σ = 33/64`, Phase 218D
   at `σ = 3/4`), so the line shadow of the Phase 218C region is
   `t ∈ [13/16, 53/64]`, where `‖η(1/2+it)‖ ≥ 1/50` (`eta_half_lower218C`) and
   `≥ 1/200` from the region theorem (`eta_half_lower218C_region`); with the
   conjugation symmetry `‖η(conj s)‖ = ‖η s‖` (`norm_dirichletEta_conj237`)
   this mirrors to `13/16 ≤ |t| ≤ 53/64` (`eta_half_lower218C_abs`).  The
   `∃ c > 0` bridge on the union `[13/16, 27/32]` of the Phase 218C `t`-ranges
   is `exists_eta_half_lower218C_union`; the sub-interval `[53/64, 27/32]`
   there is not covered by the boxes on the line (its boxes sit at
   `σ ≥ 33/64`) but by Phase 232's unconditional `|t| ≤ 2` bound.
2. **Adds the Phase 218D region**: it is entirely off the critical line
   (`region218D_off_critical_line237`) and the union of the two region
   theorems is `eta_lower_region218CD` (`≥ 1/200 = min (1/200) (1/10)`).
3. **Extends `CertifiedRegion231`**: `CertifiedRegion237` adds the six boxes to
   Phase 231's region, with `‖η‖ ≥ 1/200` (`eta_lower_certified_region237`);
   on `CertifiedRegion231 ∪ Region218D` the Phase 231 constant `1/100` is kept
   (`eta_lower_certified_region237_sharp`) and Phase 218D improves it to `1/10`
   on its own boxes (`eta_lower_region218D237`).  The extension is genuine:
   the boxes have `|im| > 3/4` while `CertifiedRegion231` has `|im| ≤ 3/4` at
   `re < 1`, `|im| ≥ 1/2` (`certifiedRegion231_im_le_of_im_ge`,
   `not_certifiedRegion231_of_box218C_1`).
4. **Books the band `3/4 < |t| < 2`**: on the critical line the boxes cover
   `13/16 ≤ |t| ≤ 53/64`, and the rest of the band is exactly
   `(3/4, 13/16) ∪ (53/64, 2)` in `|t|` (`band218C_covered`).  (Phase 232
   already covers the whole band on the line at `1/10`; the boxes are
   independent finer-scale certificates.)  What is still open on the line is
   `|t| > 2`.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

/-! ## 1. The critical line and conjugation symmetry -/

/-- The critical-line point `1/2 + it` in the shape of the Phase 218 statements. -/
theorem halfLine231_eq_form (t : ℝ) :
    halfLine231 t = ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := rfl

/-- **Conjugation of a `cpow` with natural base:** for `n ≥ 0`,
`(n+1)^{-conj s} = conj ((n+1)^{-s})`.  From `Complex.cpow_conj` together with
`conj (n+1) = n+1` and `conj (-s) = -conj s`. -/
theorem natCast_cpow_conj237 (s : ℂ) (n : ℕ) :
    (((n + 1 : ℕ)) : ℂ) ^ (-star s) = star ((((n + 1 : ℕ)) : ℂ) ^ (-s)) := by
  have harg : (((n + 1 : ℕ)) : ℂ).arg ≠ Real.pi := by
    rw [show (((n + 1 : ℕ)) : ℂ) = ((((n + 1 : ℕ)) : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_ne_zero.symm
  have h := Complex.cpow_conj (((n + 1 : ℕ)) : ℂ) (-s) harg
  rw [map_neg, Complex.conj_natCast] at h
  rwa [Complex.star_def]

/-- **Conjugation of a paired eta term:** `P_k(conj s) = conj (P_k(s))`. -/
theorem etaPair_conj237 (s : ℂ) (k : ℕ) :
    etaPair203 (star s) k = star (etaPair203 s k) := by
  simp only [etaPair203, star_sub, natCast_cpow_conj237 s (2 * k),
    natCast_cpow_conj237 s (2 * k + 1)]

/-- **Conjugation symmetry of `η` in the half-plane `Re s > 0`:**
`η(conj s) = conj (η s)`, from the paired series `η(s) = ∑' k, P_k(s)`
(`dirichletEta_eq_tsum_etaPair203`, whose terms conjugate pairwise) and
`conj_tsum`. -/
theorem dirichletEta_conj237 {s : ℂ} (hs : 0 < s.re) :
    dirichletEta (star s) = star (dirichletEta s) := by
  have hs' : 0 < (star s).re := by
    rw [Complex.star_def]
    simpa using hs
  rw [dirichletEta_eq_tsum_etaPair203 hs, dirichletEta_eq_tsum_etaPair203 hs']
  have h1 : (∑' k : ℕ, star (etaPair203 s k)) = star (∑' k : ℕ, etaPair203 s k) :=
    (Complex.conj_tsum (fun k => etaPair203 s k)).symm
  rw [← h1]
  exact tsum_congr fun k => etaPair_conj237 s k

/-- **Norm symmetry:** `‖η(conj s)‖ = ‖η(s)‖` for `Re s > 0`. -/
theorem norm_dirichletEta_conj237 {s : ℂ} (hs : 0 < s.re) :
    ‖dirichletEta (star s)‖ = ‖dirichletEta s‖ := by
  rw [dirichletEta_conj237 hs, norm_star]

/-- `conj (1/2 + it) = 1/2 - it`, i.e. `halfLine (-t) = conj (halfLine t)`. -/
theorem halfLine231_neg237 (t : ℝ) : halfLine231 (-t) = star (halfLine231 t) := by
  apply Complex.ext
  · simp [halfLine231]
  · simp [halfLine231]

/-- **Mirror symmetry on the critical line:**
`‖η(1/2 - it)‖ = ‖η(1/2 + it)‖`. -/
theorem norm_halfLine_neg237 (t : ℝ) :
    ‖dirichletEta (halfLine231 (-t))‖ = ‖dirichletEta (halfLine231 t)‖ := by
  rw [halfLine231_neg237]
  exact norm_dirichletEta_conj237 (by rw [halfLine231_re]; norm_num)

/-! ## 2. The Phase 218C boxes on the critical line -/

/-- **Phase 218C box 1 on the critical line:** `‖η(1/2 + it)‖ ≥ 1/50` for
`13/16 ≤ t ≤ 53/64`.  This is the only Phase 218C box whose `σ`-range
contains `1/2` (boxes 2 and 3 start at `σ = 33/64`). -/
theorem eta_half_lower218C (t : ℝ) (h1 : (13 / 16 : ℝ) ≤ t) (h2 : t ≤ 53 / 64) :
    (1 / 50 : ℝ) ≤ ‖dirichletEta (halfLine231 t)‖ := by
  have hre : (halfLine231 t).re = 1 / 2 := halfLine231_re t
  have him : (halfLine231 t).im = t := halfLine231_im t
  exact eta_box218C_1 (halfLine231 t) (by linarith) (by linarith)
    (by linarith) (by linarith)

/-- **Mirrored Phase 218C box 1:** `‖η(1/2 + it)‖ ≥ 1/50` for
`-53/64 ≤ t ≤ -13/16` (conjugation symmetry `‖η(conj s)‖ = ‖η s‖`). -/
theorem eta_half_lower218C_neg (t : ℝ) (h1 : -(53 / 64 : ℝ) ≤ t)
    (h2 : t ≤ -(13 / 16 : ℝ)) :
    (1 / 50 : ℝ) ≤ ‖dirichletEta (halfLine231 t)‖ := by
  have hconj : halfLine231 t = star (halfLine231 (-t)) := by
    simpa only [neg_neg] using halfLine231_neg237 (-t)
  rw [hconj]
  have hnorm := norm_dirichletEta_conj237 (s := halfLine231 (-t))
    (by rw [halfLine231_re]; norm_num)
  rw [hnorm]
  exact eta_half_lower218C (-t) (by linarith) (by linarith)

/-- **Phase 218C box 1 on the critical line, absolute value:**
`‖η(1/2 + it)‖ ≥ 1/50` for `13/16 ≤ |t| ≤ 53/64`. -/
theorem eta_half_lower218C_abs (t : ℝ) (h1 : (13 / 16 : ℝ) ≤ |t|)
    (h2 : |t| ≤ 53 / 64) :
    (1 / 50 : ℝ) ≤ ‖dirichletEta (halfLine231 t)‖ := by
  rcases abs_choice t with h | h
  · rw [h] at h1 h2
    exact eta_half_lower218C t h1 h2
  · rw [h] at h1 h2
    exact eta_half_lower218C_neg t (by linarith) (by linarith)

/-- **Phase 218C region on the critical line:** the region theorem
`eta_lower_certified_region218C` at `s = 1/2 + it` gives `‖η‖ ≥ 1/200` for
`13/16 ≤ t ≤ 53/64` (only its first box has `1/2` in the `σ`-range). -/
theorem eta_half_lower218C_region (t : ℝ) (h1 : (13 / 16 : ℝ) ≤ t) (h2 : t ≤ 53 / 64) :
    (1 / 200 : ℝ) ≤ ‖dirichletEta (halfLine231 t)‖ := by
  have hre : (halfLine231 t).re = 1 / 2 := halfLine231_re t
  have him : (halfLine231 t).im = t := halfLine231_im t
  exact eta_lower_certified_region218C (halfLine231 t)
    (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)

/-- **Bridge (Tier A):** there is `c > 0` with `‖η(1/2 + it)‖ ≥ c` for all `t`
in the critical-line shadow `[13/16, 53/64]` of the Phase 218C region
(`c = 1/50`, Phase 218C box 1). -/
theorem exists_eta_half_lower218C :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, t ∈ Set.Icc (13 / 16 : ℝ) (53 / 64) →
      c ≤ ‖dirichletEta (halfLine231 t)‖ :=
  ⟨1 / 50, by norm_num, fun t ht => eta_half_lower218C t ht.1 ht.2⟩

/-- **On the union of the Phase 218C `t`-ranges** `[13/16, 27/32]`:
`‖η(1/2 + it)‖ ≥ 1/200`.  For `t ≤ 53/64` this is the boxes (via the region
theorem); for `t ∈ [53/64, 27/32]` the boxes at that `t` lie at `σ ≥ 33/64` and
do not reach the critical line, so that sub-interval is covered by Phase 232's
unconditional `|t| ≤ 2` bound (`c = 1/10`). -/
theorem exists_eta_half_lower218C_union :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, t ∈ Set.Icc (13 / 16 : ℝ) (27 / 32) →
      c ≤ ‖dirichletEta (halfLine231 t)‖ := by
  refine ⟨1 / 200, by norm_num, fun t ht => ?_⟩
  rcases le_or_gt t (53 / 64) with h | h
  · exact eta_half_lower218C_region t ht.1 h
  · have h2 : |t| ≤ 2 := by
      rw [abs_of_pos (by linarith [ht.1])]
      linarith [ht.2]
    exact (by norm_num : (1 / 200 : ℝ) ≤ 1 / 10).trans (eta_half_lower232 t h2)

/-! ## 3. The Phase 218D boxes (off the critical line) -/

/-- The Phase 218C box region: the union of the three `1/64` boxes. -/
def Region218C237 (s : ℂ) : Prop :=
  ((1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ 33 / 64 ∧ (13 / 16 : ℝ) ≤ s.im ∧ s.im ≤ 53 / 64) ∨
    ((33 / 64 : ℝ) ≤ s.re ∧ s.re ≤ 17 / 32 ∧ (13 / 16 : ℝ) ≤ s.im ∧ s.im ≤ 53 / 64) ∨
    ((33 / 64 : ℝ) ≤ s.re ∧ s.re ≤ 17 / 32 ∧ (53 / 64 : ℝ) ≤ s.im ∧ s.im ≤ 27 / 32)

/-- The Phase 218D box region: the union of the three `1/64` boxes at
`σ ∈ [3/4, 49/64]`. -/
def Region218D237 (s : ℂ) : Prop :=
  ((3 / 4 : ℝ) ≤ s.re ∧ s.re ≤ 49 / 64 ∧ (27 / 32 : ℝ) ≤ s.im ∧ s.im ≤ 55 / 64) ∨
    ((3 / 4 : ℝ) ≤ s.re ∧ s.re ≤ 49 / 64 ∧ (55 / 64 : ℝ) ≤ s.im ∧ s.im ≤ 7 / 8) ∨
    ((3 / 4 : ℝ) ≤ s.re ∧ s.re ≤ 49 / 64 ∧ (7 / 8 : ℝ) ≤ s.im ∧ s.im ≤ 57 / 64)

/-- The Phase 218C region gives `‖η(s)‖ ≥ 1/200` (Phase 218C assembly). -/
theorem eta_lower_region218C237 {s : ℂ} (h : Region218C237 s) :
    (1 / 200 : ℝ) ≤ ‖dirichletEta s‖ :=
  eta_lower_certified_region218C s h

/-- The Phase 218D region gives `‖η(s)‖ ≥ 1/10` (Phase 218D assembly). -/
theorem eta_lower_region218D237 {s : ℂ} (h : Region218D237 s) :
    (1 / 10 : ℝ) ≤ ‖dirichletEta s‖ :=
  eta_lower_certified_region218D s h

/-- The Phase 218D region lies at `σ ∈ [3/4, 49/64]`, hence off the critical
line `σ = 1/2`. -/
theorem region218D_off_critical_line237 {s : ℂ} (h : Region218D237 s) :
    s.re ≠ 1 / 2 := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    · intro he
      rw [he] at h1
      norm_num at h1

/-- **Union of the Phase 218C and Phase 218D region theorems:**
`‖η(s)‖ ≥ 1/200` on the union (`min (1/200) (1/10) = 1/200`). -/
theorem eta_lower_region218CD (s : ℂ) (h : Region218C237 s ∨ Region218D237 s) :
    (1 / 200 : ℝ) ≤ ‖dirichletEta s‖ := by
  rcases h with h | h
  · exact eta_lower_region218C237 h
  · exact (by norm_num : (1 / 200 : ℝ) ≤ 1 / 10).trans (eta_lower_region218D237 h)

/-! ## 4. Extending `CertifiedRegion231` with the boxes -/

/-- The extended certified region of Phase 237: Phase 231's certified region
together with the Phase 218C and Phase 218D boxes. -/
def CertifiedRegion237 (s : ℂ) : Prop :=
  CertifiedRegion231 s ∨ Region218C237 s ∨ Region218D237 s

/-- **Extended certified region:** `‖η(s)‖ ≥ 1/200` on
`CertifiedRegion231 ∪ Region218C ∪ Region218D`
(`min (1/100) (1/200) (1/10) = 1/200`). -/
theorem eta_lower_certified_region237 {s : ℂ} (hs : CertifiedRegion237 s) :
    (1 / 200 : ℝ) ≤ ‖dirichletEta s‖ := by
  rcases hs with h | h | h
  · exact (by norm_num : (1 / 200 : ℝ) ≤ 1 / 100).trans (eta_lower_certified_region231 h)
  · exact eta_lower_region218C237 h
  · exact (by norm_num : (1 / 200 : ℝ) ≤ 1 / 10).trans (eta_lower_region218D237 h)

/-- **The `1/100` of Phase 231 is preserved** on `CertifiedRegion231 ∪
Region218D` (the Phase 218D boxes only improve the constant to `1/10`). -/
theorem eta_lower_certified_region237_sharp {s : ℂ}
    (h : CertifiedRegion231 s ∨ Region218D237 s) : (1 / 100 : ℝ) ≤ ‖dirichletEta s‖ := by
  rcases h with h | h
  · exact eta_lower_certified_region231 h
  · exact (by norm_num : (1 / 100 : ℝ) ≤ 1 / 10).trans (eta_lower_region218D237 h)

/-- Phase 231's certified region has `|im| ≤ 3/4` at every point with
`re < 1` and `|im| ≥ 1/2` (only its third disjunct can apply there). -/
theorem certifiedRegion231_im_le_of_im_ge {s : ℂ} (hs : CertifiedRegion231 s)
    (hre : s.re < 1) (him : (1 / 2 : ℝ) ≤ |s.im|) : |s.im| ≤ 3 / 4 := by
  rcases hs with h | h | h | h | h
  · linarith [h.2.2]
  · linarith [h.2.2]
  · exact h.2.2.2
  · linarith [h.1]
  · linarith [h.1]

/-- The Phase 218C box 1 is **not** contained in Phase 231's certified region:
`13/16 ≤ |im|` exceeds `3/4` while `re ≤ 33/64 < 1`. -/
theorem not_certifiedRegion231_of_box218C_1 {s : ℂ}
    (h : (1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ 33 / 64 ∧ (13 / 16 : ℝ) ≤ s.im ∧ s.im ≤ 53 / 64) :
    ¬ CertifiedRegion231 s := by
  intro hc
  have him : (1 / 2 : ℝ) ≤ |s.im| := by
    rw [abs_of_pos (by linarith [h.2.2.1])]
    linarith [h.2.2.1]
  have h1 := certifiedRegion231_im_le_of_im_ge hc (by linarith [h.2.1]) him
  rw [abs_of_pos (by linarith [h.2.2.1])] at h1
  linarith [h.2.2.1]

/-- The Phase 218D box 1 is **not** contained in Phase 231's certified region:
`27/32 ≤ |im|` exceeds `3/4` while `re ≤ 49/64 < 1`. -/
theorem not_certifiedRegion231_of_box218D_1 {s : ℂ}
    (h : (3 / 4 : ℝ) ≤ s.re ∧ s.re ≤ 49 / 64 ∧ (27 / 32 : ℝ) ≤ s.im ∧ s.im ≤ 55 / 64) :
    ¬ CertifiedRegion231 s := by
  intro hc
  have him : (1 / 2 : ℝ) ≤ |s.im| := by
    rw [abs_of_pos (by linarith [h.2.2.1])]
    linarith [h.2.2.1]
  have h1 := certifiedRegion231_im_le_of_im_ge hc (by linarith [h.2.1]) him
  rw [abs_of_pos (by linarith [h.2.2.1])] at h1
  linarith [h.2.2.1]

/-! ## 5. Bookkeeping on the band `3/4 < |t| < 2` -/

/-- **Coverage on the critical line inside the band `3/4 < |t| < 2`:**
the Phase 218C boxes cover `13/16 ≤ |t| ≤ 53/64` (with `‖η‖ ≥ 1/50`), and every
other point of the band lies in `(3/4, 13/16) ∪ (53/64, 2)` in `|t|`. -/
theorem band218C_covered :
    (∀ t : ℝ, (13 / 16 : ℝ) ≤ |t| → |t| ≤ 53 / 64 →
      (1 / 50 : ℝ) ≤ ‖dirichletEta (halfLine231 t)‖) ∧
    (∀ t : ℝ, 3 / 4 < |t| → |t| < 2 →
      ¬ ((13 / 16 : ℝ) ≤ |t| ∧ |t| ≤ 53 / 64) →
      (3 / 4 < |t| ∧ |t| < 13 / 16) ∨ (53 / 64 < |t| ∧ |t| < 2)) := by
  refine ⟨fun t h1 h2 => eta_half_lower218C_abs t h1 h2, fun t h1 h2 h3 => ?_⟩
  rcases lt_or_ge |t| (13 / 16) with h | h
  · exact Or.inl ⟨h1, h⟩
  · have h53 : (53 / 64 : ℝ) < |t| := by
      rcases lt_or_ge (53 / 64 : ℝ) |t| with hlt | hle
      · exact hlt
      · exact absurd ⟨h, hle⟩ h3
    exact Or.inr ⟨h53, h2⟩

/-- **The union of all Phase 218C/218D box `t`-ranges is `[13/16, 57/64]`**,
inside the band `3/4 < t < 2`; the uncovered part of the band is
`(3/4, 13/16) ∪ (57/64, 2)`. -/
theorem band218CD_covered :
    Set.Icc (13 / 16 : ℝ) (57 / 64) ⊆ Set.Ioo (3 / 4) 2 ∧
      Set.Ioo (3 / 4 : ℝ) 2 \ Set.Icc (13 / 16 : ℝ) (57 / 64) =
        Set.Ioo (3 / 4 : ℝ) (13 / 16) ∪ Set.Ioo (57 / 64 : ℝ) 2 := by
  constructor
  · intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · ext t
    simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_Icc, Set.mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases lt_or_ge t (13 / 16) with h | h
      · exact Or.inl ⟨h1, h⟩
      · have h57 : (57 / 64 : ℝ) < t := by
          rcases lt_or_ge (57 / 64 : ℝ) t with hlt | hle
          · exact hlt
          · exact absurd ⟨h, hle⟩ h3
        exact Or.inr ⟨h57, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, by linarith⟩, fun hc => by linarith [hc.1]⟩
      · exact ⟨⟨by linarith, h2⟩, fun hc => by linarith [hc.2]⟩

end ProofGen.Erdos479
