module

public import ProofGen.Erdos479.Phase230PsiKPerron
public import ProofGen.Erdos479.Phase232StitchZetaOmega
public import ProofGen.Erdos479.Phase235HadamardRest
public import ProofGen.Erdos479.Phase232PartialReHalf
public import ProofGen.Erdos479.Phase200PsiRateWired
public import ProofGen.Erdos479.Phase237SmallStrip

/-!
# Erdős Problem 479: Phase 237 — `ZKRect230` at `K = ℚ(ω)` from two compact-strip inputs

## What this phase does

`ZKRect230 K κ σ₀ c T` (`Phase230PsiKPerron.lean`) is the named zero-free
rectangle for the continued `ζ_K`, the exact missing input of the Dedekind
Perron rectangle shift. At `K = ℚ(ω) = CyclotomicField 3 ℚ` the continuation
factorises (`zetaExtension_three_eq230`, Phase 230):
`H(s) = zetaExtension K κ s = ζ₁(s)·L(s,χ₃)` on `Re s > θ` (under the counting
package `(κ,θ,C)`), so `H(s) ≠ 0` is exactly `ζ₁(s) ≠ 0 ∧ L(s,χ₃) ≠ 0`.

Both factors have unconditional `1/log` zero-free regions for `|Im s| ≥ 2`:
* `ζ`: `SharpWidth173` (`exists_sharpWidth173_unconditional219`): `ζ(s) ≠ 0`
  for `|Im s| ≥ 2`, `Re s ≥ 1 − c₂/log(|Im s| + 2)`;
* `L(χ₃)`: `exists_Lchi3_zfr_log_width235`, the same shape with `c₃`.

Consequently, for `|Im s| ≥ 2` and `Re s ≥ 1 − c₀/log(|Im s|+2)` with
`c₀ ≤ min c₂ c₃`, the continuation does not vanish. The remaining region is the
compact strip `|Im s| ≤ 2`, where the tree has no zero-free region for either
factor on the whole box: `ζ` only on `[1,3/2]×[−2,2]` and small boxes
(`CertifiedRegion231`), and `L(χ₃)` only on `Re ≥ 1` (Mathlib). That gap is the
named `CompactStripZK237 c₀` (`SmallStripZeroFree200` for `ζ` together with
`SmallStripLChi3ZeroFree237` for `L(χ₃)`), a `Prop`, not an axiom. Both halves are now
proved at some `c₀ > 0`: the `ζ` half in `Phase237SmallStrip.lean`, the `L(χ₃)` half in
§8 of this file.

## Delivered

* `riemannZeta₁_ne_zero_iff237` / `riemannZeta₁_ne_zero_of_one_le_re237`:
  `ζ₁(s) ≠ 0 ↔ ζ(s) ≠ 0` off `s = 1`, and `ζ₁ ≠ 0` on `Re s ≥ 1`.
* `zetaExtension_three_ne_zero_iff237`: `H(s) ≠ 0 ↔ ζ₁(s) ≠ 0 ∧ L(s,χ₃) ≠ 0`
  on `Re s > θ`.
* `ZKRect230_mono237`: monotonicity of the rectangle in `σ₀`, `c`, `T`.
* `zKRect230_three237_of_compactStrip`: the main assembly. Given the counting
  package `(κ,θ,C)`, `κ > 0`, the two `1/log` widths at `c₀ ≥ 0`, the compact
  strip `CompactStripZK237 c₀`, `T ≥ 2`, `θ < σ₀` and
  `σ₀ ≥ 1 − c₀/log(T+2)`, the rectangle `ZKRect230 K κ σ₀ c T` holds.
* `exists_zKRect230_three237_of_compactStrip`: same with the widths
  discharged from Phases 219/235; only `∃ c₀ > 0, CompactStripZK237 c₀`
  remains as a hypothesis.
* `exists_zKRect230_three237_of_chiCompactStrip`: the sharpened reduction. Since
  `exists_smallStripZeroFree200_small237` (`Phase237SmallStrip.lean`) proves the
  `ζ` half at some `c₀ > 0`, only `∃ c₀ > 0, SmallStripLChi3ZeroFree237 c₀`
  remains as a hypothesis.
* `zKRect230_three237` (+ `exists_zKRect230_three237`): the unconditional
  part, `ZKRect230 K κ σ₀ c T` for `σ₀ ≥ 1` (the whole rectangle lies in
  `Re ≥ 1`, where both factors are nonzero).
* `riemannZeta_ne_zero_half_line237`: `ζ(1/2+it) ≠ 0` for `|t| ≤ 2`
  (the Phase 232 eta lower bound) — a proved piece of the compact strip.
* `exists_smallStripLChi3ZeroFree237_zkr237`: `SmallStripLChi3ZeroFree237` at
  some `c₀ > 0`, by the Phase237SmallStrip Lipschitz/compactness argument for
  the entire `L(·,χ₃)` (no pole, no numerics) — the remaining half of the
  compact strip.
* `exists_zKRect230_three237_uncond_zkr237`: the unconditional form of the
  reduction, both compact-strip halves having been discharged.

Erdős 479 remains open. No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

noncomputable section

/-! ## 1. `riemannZeta₁` and the factorisation `H = ζ₁·L(χ₃)` -/

/-- Off `s = 1`, `ζ₁` and `ζ` vanish together: `ζ = (s−1)⁻¹·ζ₁`. -/
theorem riemannZeta₁_ne_zero_iff237 {s : ℂ} (hs : s ≠ 1) :
    riemannZeta₁ s ≠ 0 ↔ riemannZeta s ≠ 0 := by
  have hinv : (s - 1)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hs)
  have hζ : riemannZeta s = (s - 1)⁻¹ * riemannZeta₁ s := riemannZeta_eq_inv_sub_mul hs
  constructor
  · intro h₁ h₂
    have h3 : (s - 1)⁻¹ * riemannZeta₁ s = 0 := by rw [← hζ]; exact h₂
    exact h₁ ((mul_eq_zero.mp h3).resolve_left hinv)
  · intro h₂ h₁
    exact h₂ (by rw [hζ, h₁, mul_zero])

/-- `ζ₁(s) ≠ 0` on `Re s ≥ 1`: at `s = 1` this is `ζ₁(1) = 1`, elsewhere
`ζ(s) ≠ 0` (Mathlib) and `ζ₁ = (s−1)ζ`. -/
theorem riemannZeta₁_ne_zero_of_one_le_re237 {s : ℂ} (hs : 1 ≤ s.re) :
    riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hne
  · simp
  · rw [riemannZeta₁_ne_zero_iff237 hne]
    exact riemannZeta_ne_zero_of_one_le_re hs

/-- **Nonvanishing criterion for the continued `ζ_{ℚ(ω)}` (Phase 237):** under
the counting package and on `Re s > θ`,
`zetaExtension ℚ(ω) κ s ≠ 0 ↔ ζ₁(s) ≠ 0 ∧ L(s,χ₃) ≠ 0` (the Phase 230
factorisation `H = ζ₁·L`). -/
theorem zetaExtension_three_ne_zero_iff237 {κ θ C : ℝ} (hθ : θ < 1) (hκ : 0 ≤ κ)
    (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (CyclotomicField 3 ℚ) x) - κ * x| ≤ C * x ^ θ)
    {s : ℂ} (hs : θ < s.re) :
    zetaExtension (CyclotomicField 3 ℚ) κ s ≠ 0 ↔
      riemannZeta₁ s ≠ 0 ∧ DirichletCharacter.LFunction chi3Dir226 s ≠ 0 := by
  rw [zetaExtension_three_eq230 hθ hκ hC hbound hs, mul_ne_zero_iff]

/-! ## 2. Monotonicity of the rectangle -/

/-- `ZKRect230` is monotone: enlarging `σ₀` and shrinking `c`, `T` preserves
the zero-free rectangle (the inner rectangle is contained in the outer one). -/
theorem ZKRect230_mono237 {κ σ₀ σ₀' c c' T T' : ℝ}
    (hσ : σ₀ ≤ σ₀') (hc : c' ≤ c) (hT : T' ≤ T)
    (h : ZKRect230 (CyclotomicField 3 ℚ) κ σ₀ c T) :
    ZKRect230 (CyclotomicField 3 ℚ) κ σ₀' c' T' := by
  intro s hs1 hs2 hsim
  exact h s (le_trans hσ hs1) (le_trans hs2 hc) (le_trans hsim hT)

/-! ## 3. The compact-strip input -/

/-- **Compact-strip input for the `L(χ₃)` factor (Phase 237, OPEN):**
`L(s,χ₃) ≠ 0` for `|Im s| ≤ 2`, `1 − c₀ ≤ Re s ≤ 1`. The range `Re s ≥ 1` is
Mathlib (`chi3Dir226_LFunction_ne_zero_of_one_le_re`); the content is `Re < 1`. -/
def SmallStripLChi3ZeroFree237 (c0 : ℝ) : Prop :=
  ∀ s : ℂ, |s.im| ≤ 2 → 1 - c0 ≤ s.re → s.re ≤ 1 →
    DirichletCharacter.LFunction chi3Dir226 s ≠ 0

/-- **Compact-strip input for `ζ_{ℚ(ω)}` (Phase 237, OPEN):** the Phase 200
`SmallStripZeroFree200` for the `ζ` factor together with
`SmallStripLChi3ZeroFree237` for the `L(χ₃)` factor. By
`zetaExtension_three_ne_zero_iff237` this controls the remaining box
`|Im s| ≤ 2` of `ZKRect230`. -/
def CompactStripZK237 (c0 : ℝ) : Prop :=
  SmallStripZeroFree200 c0 ∧ SmallStripLChi3ZeroFree237 c0

/-- `CompactStripZK237` weakens as `c₀` decreases. -/
theorem CompactStripZK237_mono237 {c0 c0' : ℝ} (hle : c0 ≤ c0')
    (h : CompactStripZK237 c0') : CompactStripZK237 c0 := by
  refine ⟨?_, ?_⟩
  · intro s him hre hne
    exact h.1 s him (by linarith) hne
  · intro s him hre hre1
    exact h.2 s him (by linarith) hre1

/-! ## 4. The main assembly: widths outside the compact strip, compact input inside -/

/-- **`ZKRect230` at `K = ℚ(ω)` from the two `1/log` widths and the compact
strip (Phase 237, Tier A assembly).** Let `(κ,θ,C)` be a counting package for
`ℚ(ω)` with `κ > 0`, `c₀ ≥ 0`, and suppose

* `ζ(s) ≠ 0` and `L(s,χ₃) ≠ 0` for `|Im s| ≥ 2`,
  `Re s ≥ 1 − c₀/log(|Im s|+2)` (the Phases 219/235 widths);
* `CompactStripZK237 c₀` (the compact-strip input);
* `T ≥ 2`, `θ < σ₀`, `σ₀ ≥ 1 − c₀/log(T+2)`.

Then `ZKRect230 ℚ(ω) κ σ₀ c T`: the continuation `H = ζ₁·L` does not vanish
on `[σ₀,c] × [−T,T]`. -/
theorem zKRect230_three237_of_compactStrip {κ θ C c0 σ₀ c T : ℝ}
    (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (CyclotomicField 3 ℚ) x) - κ * x| ≤ C * x ^ θ)
    (hc0 : 0 ≤ c0)
    (hζw : ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c0 / Real.log (|s.im| + 2) ≤ s.re → riemannZeta s ≠ 0)
    (hχw : ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c0 / Real.log (|s.im| + 2) ≤ s.re →
      DirichletCharacter.LFunction chi3Dir226 s ≠ 0)
    (hcomp : CompactStripZK237 c0)
    (hT : 2 ≤ T) (hσθ : θ < σ₀)
    (hσ₀ : 1 - c0 / Real.log (T + 2) ≤ σ₀) :
    ZKRect230 (CyclotomicField 3 ℚ) κ σ₀ c T := by
  have hlogT1 : 1 ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < T + 2)]
    have h := Real.exp_one_lt_d9
    linarith
  have hlogTpos : (0 : ℝ) < Real.log (T + 2) := by linarith
  have hσ₀c0 : 1 - c0 ≤ σ₀ := by
    have hdiv : c0 / Real.log (T + 2) ≤ c0 := by
      rw [div_le_iff₀ hlogTpos]
      nlinarith
    linarith
  intro s hs1 hs2 hsim
  have hsre : θ < s.re := lt_of_lt_of_le hσθ hs1
  rw [zetaExtension_three_eq230 hθ hκ.le hC hbound hsre]
  apply mul_ne_zero
  · -- `ζ₁ s ≠ 0`
    rcases eq_or_ne s 1 with rfl | hne
    · simp
    · rw [riemannZeta₁_ne_zero_iff237 hne]
      by_cases him2 : |s.im| ≤ 2
      · rcases lt_or_ge s.re 1 with hlt | hge
        · exact hcomp.1 s him2 (le_trans hσ₀c0 hs1) hne
        · exact riemannZeta_ne_zero_of_one_le_re hge
      · have h2 : 2 ≤ |s.im| := (not_le.mp him2).le
        exact hζw s h2 (by
          have hlog_le : Real.log (|s.im| + 2) ≤ Real.log (T + 2) :=
            Real.log_le_log (by positivity) (by
              have h := abs_le.mp hsim
              linarith [h.2])
          have hlogpos : (0 : ℝ) < Real.log (|s.im| + 2) := by
            apply Real.log_pos
            linarith
          have hdiv : c0 / Real.log (T + 2) ≤ c0 / Real.log (|s.im| + 2) :=
            div_le_div_of_nonneg_left hc0 hlogpos hlog_le
          linarith)
  · -- `L(s,χ₃) ≠ 0`
    by_cases him2 : |s.im| ≤ 2
    · rcases lt_or_ge s.re 1 with hlt | hge
      · exact hcomp.2 s him2 (le_trans hσ₀c0 hs1) hlt.le
      · exact chi3Dir226_LFunction_ne_zero_of_one_le_re hge
    · have h2 : 2 ≤ |s.im| := (not_le.mp him2).le
      exact hχw s h2 (by
        have hlog_le : Real.log (|s.im| + 2) ≤ Real.log (T + 2) :=
          Real.log_le_log (by positivity) (by
            have h := abs_le.mp hsim
            linarith [h.2])
        have hlogpos : (0 : ℝ) < Real.log (|s.im| + 2) := by
          apply Real.log_pos
          linarith
        have hdiv : c0 / Real.log (T + 2) ≤ c0 / Real.log (|s.im| + 2) :=
          div_le_div_of_nonneg_left hc0 hlogpos hlog_le
        linarith)

/-! ## 5. Unconditional part: the rectangle in `Re ≥ 1` -/

/-- **`ZKRect230` for `Re ≥ 1` (Phase 237, unconditional for `ℚ(ω)`):** for
every counting package `(κ,θ,C)` with `κ > 0`, `θ < 1` and every `σ₀ ≥ 1`,
the rectangle `ZKRect230 ℚ(ω) κ σ₀ c T` holds for all `c`, `T`.
On `Re ≥ 1`, `ζ₁ ≠ 0` and `L(χ₃) ≠ 0`, and on `Re > 1/2` the continuation is
their product. -/
theorem zKRect230_three237 {κ θ C : ℝ} {σ₀ c T : ℝ}
    (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (CyclotomicField 3 ℚ) x) - κ * x| ≤ C * x ^ θ)
    (hσ₀ : 1 ≤ σ₀) :
    ZKRect230 (CyclotomicField 3 ℚ) κ σ₀ c T := by
  intro s hs1 hs2 hsim
  have hsre : θ < s.re := lt_of_lt_of_le hθ (le_trans hσ₀ hs1)
  rw [zetaExtension_three_eq230 hθ hκ.le hC hbound hsre]
  exact mul_ne_zero (riemannZeta₁_ne_zero_of_one_le_re237 (le_trans hσ₀ hs1))
    (chi3Dir226_LFunction_ne_zero_of_one_le_re (le_trans hσ₀ hs1))

/-- **Existential form of `zKRect230_three237`:** there is `κ > 0` (the Phase 90
counting constant for `ℚ(ω)`) with `ZKRect230 ℚ(ω) κ σ₀ c T` for every
`σ₀ ≥ 1`. -/
theorem exists_zKRect230_three237 :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {σ₀ c T : ℝ}, 1 ≤ σ₀ →
      ZKRect230 (CyclotomicField 3 ℚ) κ σ₀ c T := by
  obtain ⟨κ, C, hκ, hC, hbound, _⟩ := zetaExtension_three_factor232
  exact ⟨κ, hκ, fun hσ₀ => zKRect230_three237 (θ := (1 : ℝ) / 2) (C := C)
    (by norm_num) hκ hC hbound hσ₀⟩

/-! ## 6. Discharging the widths from the tree -/

/-- **`ZKRect230` at `K = ℚ(ω)` from the compact strip alone (Phase 237).**
Assuming `∃ c₀ > 0, CompactStripZK237 c₀`, there are `κ > 0` and `c₀ > 0` with
`ZKRect230 ℚ(ω) κ σ₀ c T` for every `T ≥ 2`, `θ = 1/2 < σ₀` and
`σ₀ ≥ 1 − c₀/log(T+2)`. The `1/log` widths are the unconditional Phases 219
(`ζ`) and 235 (`L(χ₃)`); the compact strip is the only remaining input. -/
theorem exists_zKRect230_three237_of_compactStrip
    (hcomp : ∃ c0 : ℝ, 0 < c0 ∧ CompactStripZK237 c0) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ c0 : ℝ, 0 < c0 ∧
      ∀ {σ₀ c T : ℝ}, 2 ≤ T → (1 : ℝ) / 2 < σ₀ →
        1 - c0 / Real.log (T + 2) ≤ σ₀ →
        ZKRect230 (CyclotomicField 3 ℚ) κ σ₀ c T := by
  obtain ⟨κ, C, hκ, hC, hbound, _⟩ := zetaExtension_three_factor232
  obtain ⟨cζ, hcζ, hSW⟩ := exists_sharpWidth173_unconditional219
  obtain ⟨_, hζw⟩ := hSW
  obtain ⟨cχ, hcχ, hχw⟩ := exists_Lchi3_zfr_log_width235
  obtain ⟨c4, hc4, hcomp4⟩ := hcomp
  set c0 : ℝ := min cζ (min cχ c4) with hc0def
  have hc0 : 0 < c0 := lt_min hcζ (lt_min hcχ hc4)
  have hleζ : c0 ≤ cζ := min_le_left _ _
  have hleχ : c0 ≤ cχ := (min_le_right _ _).trans (min_le_left _ _)
  have hle4 : c0 ≤ c4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨κ, hκ, c0, hc0, ?_⟩
  intro σ₀ c T hT hσ₀half hσ₀
  refine zKRect230_three237_of_compactStrip (θ := (1 : ℝ) / 2) (C := C)
    (by norm_num) hκ hC hbound hc0.le ?_ ?_ (CompactStripZK237_mono237 hle4 hcomp4)
    hT (by linarith) hσ₀
  · intro s him hreg
    exact hζw s him (by
      have hlogpos : (0 : ℝ) < Real.log (|s.im| + 2) := by
        apply Real.log_pos
        linarith
      have hdiv : c0 / Real.log (|s.im| + 2) ≤ cζ / Real.log (|s.im| + 2) :=
        div_le_div_of_nonneg_right hleζ hlogpos.le
      linarith)
  · intro s him hreg
    exact hχw s him (by
      have hlogpos : (0 : ℝ) < Real.log (|s.im| + 2) := by
        apply Real.log_pos
        linarith
      have hdiv : c0 / Real.log (|s.im| + 2) ≤ cχ / Real.log (|s.im| + 2) :=
        div_le_div_of_nonneg_right hleχ hlogpos.le
      linarith)

/-- **`ZKRect230` at `K = ℚ(ω)` from the `L(χ₃)` compact strip alone (Phase 237).**
The `ζ` half of the compact strip is now proved for some `c₀ > 0`
(`exists_smallStripZeroFree200_small237`, `Phase237SmallStrip.lean`), so the only
remaining compact-strip input is `SmallStripLChi3ZeroFree237`. The conclusion is
identical to that of `exists_zKRect230_three237_of_compactStrip`. -/
theorem exists_zKRect230_three237_of_chiCompactStrip
    (hχ : ∃ c0 : ℝ, 0 < c0 ∧ SmallStripLChi3ZeroFree237 c0) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ c0 : ℝ, 0 < c0 ∧
      ∀ {σ₀ c T : ℝ}, 2 ≤ T → (1 : ℝ) / 2 < σ₀ →
        1 - c0 / Real.log (T + 2) ≤ σ₀ →
        ZKRect230 (CyclotomicField 3 ℚ) κ σ₀ c T := by
  obtain ⟨cζ, hcζ, hζ⟩ := exists_smallStripZeroFree200_small237
  obtain ⟨cχ, hcχ, hχ'⟩ := hχ
  refine exists_zKRect230_three237_of_compactStrip
    ⟨min cζ cχ, lt_min hcζ hcχ, ?_, ?_⟩
  · intro s him hre hne
    exact hζ s him (by have := min_le_left cζ cχ; linarith) hne
  · intro s him hre hre1
    exact hχ' s him (by have := min_le_right cζ cχ; linarith) hre1

/-! ## 7. A proved piece of the compact strip: `ζ ≠ 0` on `Re = 1/2`, `|Im| ≤ 2` -/

/-- **`ζ(1/2+it) ≠ 0` for `|t| ≤ 2` (Phase 237):** the Phase 232 eta lower bound
`‖η(1/2+it)‖ ≥ 1/10` and `η = (1 − 2^{1−s})·ζ` on the critical line (where
`1 − 2^{1−s} ≠ 0`). -/
theorem riemannZeta_ne_zero_half_line237 {t : ℝ} (ht : |t| ≤ 2) :
    riemannZeta (halfLine231 t) ≠ 0 := by
  intro hz
  have hη := eta_half_lower232 t ht
  have hre : 0 < (halfLine231 t).re := by
    rw [halfLine231_re t]
    norm_num
  have hne1 : halfLine231 t ≠ 1 := by
    intro h
    have h1 := congrArg Complex.re h
    rw [halfLine231_re t] at h1
    norm_num at h1
  rw [dirichletEta_eq hre hne1, hz, mul_zero, norm_zero] at hη
  norm_num at hη

/-! ## 8. The `L(χ₃)` compact strip at a small positive width

`L(·,χ₃)` is entire (no pole), so the Phase237SmallStrip argument for `ζ₁` applies
verbatim: Lipschitz on the box `[1/2, 3/2] × [-5/2, 5/2]` (mean value theorem), a positive
minimum of `‖L‖` on the anchor box `[1, 3/2] × [-2, 2]` (`Re ≥ 1` nonvanishing), hence a
zero-free strip `|Im s| ≤ 2`, `1 − δ ≤ Re s ≤ 1` for some `δ > 0`. This proves
`SmallStripLChi3ZeroFree237` at some `c₀ > 0`, i.e. the remaining half of the compact strip.
The names carry the suffix `zkr237` to stay file-distinctive. -/

/-- `L(·,χ₃)` is Lipschitz on `[1/2, 3/2] × [-5/2, 5/2]`: it is `C¹` (entire), and the
box is convex and compact. -/
theorem exists_lipschitzOnWith_LFunction_chi3_zkr237 :
    ∃ K : NNReal, LipschitzOnWith K (DirichletCharacter.LFunction chi3Dir226)
      (box237 (1 / 2) (3 / 2) (5 / 2)) := by
  have hCDℂ : ContDiffOn ℂ 1 (DirichletCharacter.LFunction chi3Dir226) Set.univ :=
    chi3Dir226_differentiable_LFunction.differentiableOn.contDiffOn isOpen_univ
  have hCD : ContDiffOn ℝ 1 (DirichletCharacter.LFunction chi3Dir226)
      (box237 (1 / 2) (3 / 2) (5 / 2)) :=
    (hCDℂ.mono (Set.subset_univ _)).restrict_scalars (𝕜 := ℝ)
  exact ContDiffOn.exists_lipschitzOnWith hCD one_ne_zero convex_box237 isCompact_box237

/-- `‖L(·,χ₃)‖` has a positive minimum on `[1, 3/2] × [-2, 2]`: `L` is continuous and
nowhere zero there (`Re z ≥ 1`, Mathlib nonvanishing), and the box is compact. -/
theorem exists_pos_le_norm_LFunction_chi3_zkr237 :
    ∃ m : ℝ, 0 < m ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 3 / 2 → |z.im| ≤ 2 →
      m ≤ ‖DirichletCharacter.LFunction chi3Dir226 z‖ := by
  have hne : (box237 1 (3 / 2) 2).Nonempty :=
    ⟨1, by simp only [box237, Set.mem_ofPred_eq]; norm_num⟩
  have hcont : ContinuousOn
      (fun z : ℂ => ‖DirichletCharacter.LFunction chi3Dir226 z‖) (box237 1 (3 / 2) 2) :=
    chi3Dir226_differentiable_LFunction.continuous.norm.continuousOn
  obtain ⟨x₀, hx₀, hmin⟩ :=
    (isCompact_box237 (a := 1) (b := 3 / 2) (c := 2)).exists_isMinOn hne hcont
  have hmem : 1 ≤ x₀.re ∧ x₀.re ≤ 3 / 2 ∧ |x₀.im| ≤ 2 := hx₀
  refine ⟨‖DirichletCharacter.LFunction chi3Dir226 x₀‖, ?_, ?_⟩
  · exact norm_pos_iff.mpr (chi3Dir226_LFunction_ne_zero_of_one_le_re hmem.1)
  · intro z h1 h2 h3
    exact hmin ⟨h1, h2, h3⟩

/-- If `L(·,χ₃)` is `K`-Lipschitz on the box and `‖L‖ ≥ m` on the anchor box, then
`L(·,χ₃)` is zero-free on `|Im s| ≤ 2`, `1 − δ ≤ Re s ≤ 1` for every `δ ∈ (0, 1/2]`
with `δ ≤ m/(4K+2)` (the `L` analogue of `smallStripZeroFree200_of_lipschitz237`). -/
theorem smallStripLChi3ZeroFree237_of_lipschitz_zkr237 {K m δ : ℝ} (hK0 : 0 ≤ K)
    (hm0 : 0 < m) (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hδm : δ ≤ m / (4 * K + 2))
    (hlip : ∀ x ∈ box237 (1 / 2) (3 / 2) (5 / 2),
      ∀ y ∈ box237 (1 / 2) (3 / 2) (5 / 2),
      ‖DirichletCharacter.LFunction chi3Dir226 x
        - DirichletCharacter.LFunction chi3Dir226 y‖ ≤ K * ‖x - y‖)
    (hmin : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 3 / 2 → |z.im| ≤ 2 →
      m ≤ ‖DirichletCharacter.LFunction chi3Dir226 z‖) :
    SmallStripLChi3ZeroFree237 δ := by
  intro s him hre hre1
  by_cases h1 : 1 ≤ s.re
  · exact chi3Dir226_LFunction_ne_zero_of_one_le_re h1
  intro hL
  have hs_mem : s ∈ box237 (1 / 2) (3 / 2) (5 / 2) :=
    ⟨by linarith, by linarith, by linarith⟩
  -- anchor at the same imaginary part, on the line `Re = 1 + δ`
  set a : ℂ := s + ((1 + δ - s.re : ℝ) : ℂ) with ha
  have ha_re : a.re = 1 + δ := by simp [ha]
  have ha_im : a.im = s.im := by simp [ha]
  have ha_mem : a ∈ box237 (1 / 2) (3 / 2) (5 / 2) :=
    ⟨by rw [ha_re]; linarith, by rw [ha_re]; linarith, by rw [ha_im]; linarith⟩
  have hm_a : m ≤ ‖DirichletCharacter.LFunction chi3Dir226 a‖ :=
    hmin a (by rw [ha_re]; linarith) (by rw [ha_re]; linarith) (by rw [ha_im]; exact him)
  have hlip' : ‖DirichletCharacter.LFunction chi3Dir226 s
      - DirichletCharacter.LFunction chi3Dir226 a‖ ≤ K * ‖s - a‖ := hlip s hs_mem a ha_mem
  have hdist : ‖s - a‖ ≤ 2 * δ := by
    have hsa : s - a = -(((1 + δ - s.re : ℝ)) : ℂ) := by
      rw [ha]
      ring
    rw [hsa, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hbound : m ≤ ‖DirichletCharacter.LFunction chi3Dir226 s‖ + K * (2 * δ) := by
    calc m ≤ ‖DirichletCharacter.LFunction chi3Dir226 a‖ := hm_a
      _ ≤ ‖DirichletCharacter.LFunction chi3Dir226 s‖
          + ‖DirichletCharacter.LFunction chi3Dir226 s
            - DirichletCharacter.LFunction chi3Dir226 a‖ := by
          have h := norm_add_le
            (DirichletCharacter.LFunction chi3Dir226 a - DirichletCharacter.LFunction chi3Dir226 s)
            (DirichletCharacter.LFunction chi3Dir226 s)
          rw [sub_add_cancel, norm_sub_rev] at h
          linarith
      _ ≤ ‖DirichletCharacter.LFunction chi3Dir226 s‖ + K * ‖s - a‖ := by
          have h := mul_le_mul_of_nonneg_left hlip' hK0
          linarith
      _ ≤ ‖DirichletCharacter.LFunction chi3Dir226 s‖ + K * (2 * δ) := by
          have h := mul_le_mul_of_nonneg_left hdist hK0
          linarith
  have h2Kδ : K * (2 * δ) < m := by
    have hden : (0 : ℝ) < 4 * K + 2 := by linarith
    have hA : K * (2 * δ) ≤ K * (2 * (m / (4 * K + 2))) := by
      refine mul_le_mul_of_nonneg_left ?_ hK0
      linarith
    have hB : K * (2 * (m / (4 * K + 2))) < m := by
      have heq : K * (2 * (m / (4 * K + 2))) = m * (2 * K / (4 * K + 2)) := by ring
      rw [heq]
      have h3 : 2 * K / (4 * K + 2) < 1 := by
        rw [div_lt_one hden]
        linarith
      calc m * (2 * K / (4 * K + 2)) < m * 1 := mul_lt_mul_of_pos_left h3 hm0
        _ = m := mul_one m
    linarith
  rw [hL, norm_zero] at hbound
  linarith

/-- **`SmallStripLChi3ZeroFree237` holds at some `c₀ > 0`:** `c₀ = min (1/2) (m/(4K+2))`
with `K` a Lipschitz constant of `L(·,χ₃)` on the box and `m` the minimum of `‖L‖` on the
anchor box (the `L` analogue of `exists_smallStripZeroFree200_small237`; no numerics). -/
theorem exists_smallStripLChi3ZeroFree237_zkr237 :
    ∃ c0 : ℝ, 0 < c0 ∧ SmallStripLChi3ZeroFree237 c0 := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_LFunction_chi3_zkr237
  obtain ⟨m, hm0, hmin⟩ := exists_pos_le_norm_LFunction_chi3_zkr237
  have hlip : ∀ x ∈ box237 (1 / 2) (3 / 2) (5 / 2),
      ∀ y ∈ box237 (1 / 2) (3 / 2) (5 / 2),
      ‖DirichletCharacter.LFunction chi3Dir226 x
        - DirichletCharacter.LFunction chi3Dir226 y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    have h := hK hx hy
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal (p := K)] at h
    rw [← ENNReal.ofReal_mul K.coe_nonneg] at h
    have h2 :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.coe_nonneg dist_nonneg)).mp h
    simpa [dist_eq_norm] using h2
  have hden : (0 : ℝ) < 4 * (K : ℝ) + 2 := by linarith [K.coe_nonneg]
  refine ⟨min (1 / 2) (m / (4 * (K : ℝ) + 2)), ?_, ?_⟩
  · exact lt_min (by norm_num) (div_pos hm0 hden)
  · exact smallStripLChi3ZeroFree237_of_lipschitz_zkr237 K.coe_nonneg hm0
      (lt_min (by norm_num) (div_pos hm0 hden)) (min_le_left _ _) (min_le_right _ _) hlip hmin

/-- **Unconditional `ZKRect230` for `K = ℚ(ω)` (Phase 237):** both halves of the compact
strip are proved at some `c₀ > 0`, so the hypothesis of
`exists_zKRect230_three237_of_chiCompactStrip` is discharged. -/
theorem exists_zKRect230_three237_uncond_zkr237 :
    ∃ κ : ℝ, 0 < κ ∧ ∃ c0 : ℝ, 0 < c0 ∧
      ∀ {σ₀ c T : ℝ}, 2 ≤ T → (1 : ℝ) / 2 < σ₀ →
        1 - c0 / Real.log (T + 2) ≤ σ₀ →
        ZKRect230 (CyclotomicField 3 ℚ) κ σ₀ c T :=
  exists_zKRect230_three237_of_chiCompactStrip exists_smallStripLChi3ZeroFree237_zkr237

end

end ProofGen.Erdos479
