module

public import ProofGen.Erdos479.Phase237DSqFourPart
public import ProofGen.Erdos479.Phase229DSq
public import ProofGen.Erdos479.Phase226FourPart
public import ProofGen.Erdos479.Phase133Hilbert

/-!
# Erdős 479: Phase 237 -- honest bounds on `|Im S₁|`

## Target

`S₁ = kummerCharSum169 X 3 4 (E4' 3 k) 1 = ∑_{p ∈ AP₃(X)} z_p` with
`z_p = powResidueVal169 p 3 4` a cube root of unity, so
`Im S₁ = (√3/2)·D`, `D = N_ω − N_{ω²}` (`im_kummerCharSum169_three225`).
Phase 237's four-part input `DsqFourScale237 k` asks for
`(Im S₁)² = O(X√X/(log X)⁶)`; the sharp effective amplitude sufficient
for it is `|Im S₁| ≤ ε·X^{3/4}/(log X)³` (`CubicTwoImError237` at
`√(X√X)/(log X)³`, `dsqFourScale237_of_imError_poly237`).

## What this file proves (nothing here closes the four-part scale)

The bounds this file proves for this object are:

1. **Trivial** (`abs_im_kummerCharSum169_le_card237`,
   `abs_im_kummerCharSum169_le_X237`): `|Im S₁| ≤ #AP₃(X) ≤ X`, from
   `‖S₁‖ ≤ #AP` (Phase 220) and `|Im z| ≤ ‖z‖`.
2. **AP density** (`eventually_abs_im_le_X_div_log237`): `|Im S₁| ≤ X/log X`
   eventually, from the unconditional `#AP·logX/X → 1/2`
   (`tendsto_apFinset169_three170`) and the trivial bound.  The best
   unconditional constant is `√3/6 + ε` for every `ε > 0`
   (`eventually_abs_im_le_sqrt3_div_six237`, §7), from `|D| ≤ #AP₃ − N₁`
   and the lumped fibre density `(#AP₃ − N₁)·logX/X → 1/3`
   (`tendsto_cubeNonprincipal225`).
3. **Weak square scale** (`cubicImSmall225_one237`): unconditionally
   `(Im S₁)² = O(X²/(log X)²)` -- Phase 225's `CubicImSmall225 1 k`.
4. **Conditional `o()`** (`cubicTwoImError_log_div_of_density237`): under
   Phase 229's fibre density `CubeFibreDensityHyp229 k` (OPEN),
   `|Im S₁| = o(X/log X)`, i.e. `CubicTwoImError237 k (x ↦ x/log x)`,
   and `(Im S₁)²·(logX)²/X² → 0`
   (`tendsto_imSq_scaled_zero_of_density237`).
5. **Reduction and monotonicity**
   (`cubicImSmall225_one_of_imError237`,
   `cubicImSmall225_one_of_density237`,
   `cubicImSmall225_one_of_dsqFourScale237`): the weak-scale analogue of
   `dsqFourScale237_of_imError237`, its instantiation at `x ↦ x/log x`,
   and the fact that the four-part scale implies the weak one.

## The exact gap (named Props, both proved)

`FourPartScaleGap237` states that for every constant `C` and threshold
`X₀` some `X ≥ X₀` has `C·X√X/(logX)⁶ < X²/(logX)²`: the weak scale is
**not** dominated by the four-part scale.  The ratio is exactly
`√X·(logX)⁴` (`xSq_logSq_gap229`).  `AmplitudeGap237` states the
amplitude form: `X/logX = (X^{1/4}(logX)²)·(X^{3/4}/(logX)³)`, i.e. the
achieved amplitude exceeds the sharp four-part amplitude by
`X^{1/4}·(logX)²` (the square root of `√X(logX)⁴`, `ampGap_sq237`).
Consequently `dsqFourScale237_of_imError237` **cannot** be instantiated
at `e X = X/log X` (`not_imErrorSq_log_div_fourPart237`).

## Why no better bound is available here

`powResidueVal169` is an opaque chosen value (`Classical.choose`); the
tree knows only its finite-order/root-of-unity spec.  `largeSieve_prim_sharp`
bounds `∑_χ ‖∑_n a_n χ(n)‖²` for a fixed modulus `q`; applying it to `S₁`
would require identifying `p ↦ (4/p)_3` with a Dirichlet character (or a
Hecke character evaluated at `p`) -- exactly the open reciprocity content
(`CubicReciprocityHyp224` and friends), not available here.

`DsqFourScale237` / `CubicTwoImError237` at the four-part amplitude
remain **OPEN**; Erdős 479 remains **OPEN** and no infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter
open scoped Topology

/-! ## 1. Trivial bounds -/

/-- **AP finset is within `[2, X]` (Phase 237):** so its cardinality is
`≤ X`. -/
theorem apFinset169_card_le_X237 (X ℓ : ℕ) (E : Finset ℕ) :
    (apFinset169 X ℓ E).card ≤ X := by
  have hsub : apFinset169 X ℓ E ⊆ Finset.Icc 2 X := by
    intro p hp
    obtain ⟨h2, hX, -⟩ := mem_apFinset169.mp hp
    exact Finset.mem_Icc.mpr ⟨h2, hX⟩
  calc (apFinset169 X ℓ E).card ≤ (Finset.Icc 2 X).card := Finset.card_le_card hsub
    _ = X + 1 - 2 := Nat.card_Icc 2 X
    _ ≤ X := by omega

/-- **Trivial norm bound at `ℓ = 3`, `a = 4` (Phase 237 restatement of
Phase 220):** `‖S₁‖ ≤ #AP₃(X)`.  All values are on the unit circle
(`powResidueVal169_spec`) and `4` is a unit mod every non-exceptional
prime (`four_intCast_ne_zero_of_not_mem_E4'`). -/
theorem norm_kummerCharSum169_three_four_one_le_card237 (X : ℕ) (k : ℤ) :
    ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1‖ ≤
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) :=
  norm_kummerCharSum169_le_card220 (by norm_num) (fun p hp => by
    obtain ⟨-, -, hpprime, hpE, -⟩ := mem_apFinset169.mp hp
    exact four_intCast_ne_zero_of_not_mem_E4' (by norm_num) k hpprime hpE) 1

/-- **Exact imaginary-part identity (Phase 237):**
`|Im S₁| = (√3/2)·|D|` with `D = N_ω − N_{ω²}`. -/
theorem abs_im_eq_sqrt3_div_two_abs_cubeDiff237 (X : ℕ) (k : ℤ) :
    |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im| =
      (Real.sqrt 3 / 2) * |cubeDiff225 X k| := by
  rw [im_kummerCharSum169_three225, abs_mul, abs_of_nonneg (by positivity)]

/-- **Trivial imaginary bound (Phase 237):** `|Im S₁| ≤ #AP₃(X)`, from
`|Im z| ≤ ‖z‖` and the trivial norm bound. -/
theorem abs_im_kummerCharSum169_le_card237 (X : ℕ) (k : ℤ) :
    |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im| ≤
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) :=
  (Complex.abs_im_le_norm _).trans
    (norm_kummerCharSum169_three_four_one_le_card237 X k)

/-- **Trivial imaginary bound in `X` (Phase 237):** `|Im S₁| ≤ X`. -/
theorem abs_im_kummerCharSum169_le_X237 (X : ℕ) (k : ℤ) :
    |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im| ≤ (X : ℝ) :=
  (abs_im_kummerCharSum169_le_card237 X k).trans
    (by exact_mod_cast apFinset169_card_le_X237 X 3 (E4' 3 k))

/-! ## 2. The AP-density amplitude `X/log X` -/

/-- **`|Im S₁|·logX/X` is eventually `≤ 1` (Phase 237):** from the trivial
bound and the unconditional AP density `#AP·logX/X → 1/2`
(`tendsto_apFinset169_three170`, `k ≠ 0`). -/
theorem eventually_abs_im_mul_log_div_le_one237 {k : ℤ} (hk : k ≠ 0) :
    ∀ᶠ X : ℕ in Filter.atTop,
      |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im| *
        Real.log (X : ℝ) / (X : ℝ) ≤ 1 := by
  have hlim := tendsto_apFinset169_three170 hk
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) * Real.log (X : ℝ) / (X : ℝ) ≤ 1 :=
    hlim.eventually (Iic_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with X hX hX1
  have hfac : 0 ≤ Real.log (X : ℝ) / (X : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hX1)) (Nat.cast_nonneg X)
  calc |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im| *
        Real.log (X : ℝ) / (X : ℝ)
      = |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im| *
          (Real.log (X : ℝ) / (X : ℝ)) := by ring
    _ ≤ ((apFinset169 X 3 (E4' 3 k)).card : ℝ) *
          (Real.log (X : ℝ) / (X : ℝ)) :=
        mul_le_mul_of_nonneg_right (abs_im_kummerCharSum169_le_card237 X k) hfac
    _ = ((apFinset169 X 3 (E4' 3 k)).card : ℝ) *
          Real.log (X : ℝ) / (X : ℝ) := by ring
    _ ≤ 1 := hX

/-- **Unconditional amplitude `X/log X` (Phase 237):**
`|Im S₁| ≤ X/log X` eventually (`k ≠ 0`), from the AP density and the
trivial bound.  This is short of the sharp four-part amplitude
`X^{3/4}/(logX)³` by `X^{1/4}(logX)²` (`AmplitudeGap237`). -/
theorem eventually_abs_im_le_X_div_log237 {k : ℤ} (hk : k ≠ 0) :
    ∀ᶠ X : ℕ in Filter.atTop,
      |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im| ≤
        (X : ℝ) / Real.log (X : ℝ) := by
  filter_upwards [eventually_abs_im_mul_log_div_le_one237 hk,
    Filter.eventually_ge_atTop 2] with X hX hX2
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have h1 : |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im| *
      Real.log (X : ℝ) ≤ (X : ℝ) := (div_le_one hXpos).mp hX
  exact (le_div_iff₀ hlogpos).mpr h1

/-! ## 3. The weak square scale `X²/(logX)²` (unconditional) -/

/-- **Weak scale `(Im S₁)² = O(X²/(logX)²)` (Phase 237):** Phase 225's
`CubicImSmall225 1 k`, unconditionally for `k ≠ 0`, from the
`X/log X` amplitude.  This is `√X·(logX)⁴` short of the four-part scale
(`xSq_logSq_gap229`). -/
theorem cubicImSmall225_one237 {k : ℤ} (hk : k ≠ 0) : CubicImSmall225 1 k := by
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (eventually_abs_im_le_X_div_log237 hk)
  refine ⟨1, one_pos, max X₀ 2, fun X hX => ?_⟩
  have hX₀' : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hb := hX₀ X hX₀'
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hsq : ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im) ^ 2 ≤
      ((X : ℝ) / Real.log (X : ℝ)) ^ 2 := by
    rw [← sq_abs ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im)]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [div_pow] at hsq
  simpa using hsq

/-! ## 4. Conditional `o(X/log X)` under the fibre-density hypothesis -/

/-- **`|Im S₁|·logX/X → 0` under `CubeFibreDensityHyp229` (Phase 237):**
`|Im S₁| = (√3/2)|D|` and `D·logX/X → 0` (Phase 229). -/
theorem tendsto_abs_im_scaled_zero_of_density237 {k : ℤ}
    (h : CubeFibreDensityHyp229 k) :
    Filter.Tendsto
      (fun X : ℕ =>
        |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im| *
          Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 0) := by
  have hD := tendsto_cubeDiff_scaled_of_density229 h
  have hDa : Filter.Tendsto
      (fun X : ℕ => |cubeDiff225 X k| * Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 0) := by
    have habs : Filter.Tendsto
        (fun X : ℕ => |cubeDiff225 X k * Real.log (X : ℝ) / (X : ℝ)|)
        Filter.atTop (𝓝 0) := by simpa using hD.abs
    have hev : (fun X : ℕ => |cubeDiff225 X k * Real.log (X : ℝ) / (X : ℝ)|)
        =ᶠ[Filter.atTop]
        (fun X : ℕ => |cubeDiff225 X k| * Real.log (X : ℝ) / (X : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
      have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX1)
      have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
      simp only [abs_div, abs_mul, abs_of_nonneg hlog, abs_of_nonneg hXnn]
    exact Filter.Tendsto.congr' hev habs
  have hc : Filter.Tendsto
      (fun X : ℕ => (Real.sqrt 3 / 2) *
        (|cubeDiff225 X k| * Real.log (X : ℝ) / (X : ℝ)))
      Filter.atTop (𝓝 0) := by
    have := hDa.const_mul (Real.sqrt 3 / 2)
    simpa using this
  have hev : (fun X : ℕ => (Real.sqrt 3 / 2) *
        (|cubeDiff225 X k| * Real.log (X : ℝ) / (X : ℝ)))
      =ᶠ[Filter.atTop]
      (fun X : ℕ =>
        |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im| *
          Real.log (X : ℝ) / (X : ℝ)) := by
    filter_upwards with X
    rw [abs_im_eq_sqrt3_div_two_abs_cubeDiff237]
    ring
  exact Filter.Tendsto.congr' hev hc

/-- **`|Im S₁| ≤ ε·X/logX` for every `ε > 0` under the fibre density
(Phase 237):** `CubicTwoImError237 k (x ↦ x/log x)` -- the best effective
amplitude the tree reaches.  It is *not* the four-part amplitude
`√(X√X)/(logX)³`; see `not_imErrorSq_log_div_fourPart237`. -/
theorem cubicTwoImError_log_div_of_density237 {k : ℤ}
    (h : CubeFibreDensityHyp229 k) :
    CubicTwoImError237 k (fun x => x / Real.log x) := by
  intro ε hε
  have hlim := tendsto_abs_im_scaled_zero_of_density237 h
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im| *
        Real.log (X : ℝ) / (X : ℝ) ≤ ε :=
    hlim.eventually (Iic_mem_nhds hε)
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with X hX hX2
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have h1 : |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im| *
      Real.log (X : ℝ) ≤ ε * (X : ℝ) := (div_le_iff₀ hXpos).mp hX
  rw [show ε * ((X : ℝ) / Real.log (X : ℝ)) = ε * (X : ℝ) / Real.log (X : ℝ) by ring,
    le_div_iff₀ hlogpos]
  exact h1

/-- **`(Im S₁)²·(logX)²/X² → 0` under the fibre density (Phase 237):**
the squared form of the previous limit, from Phase 229's `D²` version and
`(Im S₁)² = (3/4)D²`. -/
theorem tendsto_imSq_scaled_zero_of_density237 {k : ℤ}
    (h : CubeFibreDensityHyp229 k) :
    Filter.Tendsto
      (fun X : ℕ => ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im) ^ 2 *
        (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2)
      Filter.atTop (𝓝 0) := by
  have hDc : Filter.Tendsto
      (fun X : ℕ => (3 / 4) * ((cubeDiff225 X k) ^ 2 *
        (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2))
      Filter.atTop (𝓝 0) := by
    have := (tendsto_cubeDiffSq_scaled_of_density229 h).const_mul (3 / 4 : ℝ)
    simpa using this
  have hev : (fun X : ℕ => (3 / 4) * ((cubeDiff225 X k) ^ 2 *
        (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2))
      =ᶠ[Filter.atTop]
      (fun X : ℕ => ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im) ^ 2 *
        (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2) := by
    filter_upwards with X
    have h34 : ((Real.sqrt 3 / 2) * cubeDiff225 X k) ^ 2 =
        (3 / 4) * (cubeDiff225 X k) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [im_kummerCharSum169_three225, h34]
    ring
  exact Filter.Tendsto.congr' hev hDc

/-! ## 5. Weak-scale reduction and instantiation -/

/-- **Error amplitude at the weak scale gives `CubicImSmall225 1 k`
(Phase 237):** the weak-scale analogue of `dsqFourScale237_of_imError237`:
if `(e X)² = O(X²/(logX)²)` and `|Im S₁| ≤ ε·e X` eventually for every
`ε`, then `(Im S₁)² = O(X²/(logX)²)` (take `ε = 1`). -/
theorem cubicImSmall225_one_of_imError237 {k : ℤ} {e : ℝ → ℝ}
    (he : ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (e X) ^ 2 ≤ C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2)
    (h : CubicTwoImError237 k e) : CubicImSmall225 1 k := by
  obtain ⟨C, hC, X₁, hX₁⟩ := he
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp (h 1 one_pos)
  refine ⟨C, hC, max X₁ X₂, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX2 : X₂ ≤ X := (le_max_right _ _).trans hX
  have hb := hX₁ X hX1
  have hi : |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im| ≤ e X := by
    simpa using hX₂ X hX2
  have hsq : ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im) ^ 2 ≤ (e X) ^ 2 := by
    rw [← sq_abs ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im)]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  exact hsq.trans hb

/-- **Instantiation at the achieved amplitude `x/log x` (Phase 237):** under
`CubeFibreDensityHyp229 k`, `(Im S₁)² = O(X²/(logX)²)` via the weak-scale
reduction at `e X = X/log X`. -/
theorem cubicImSmall225_one_of_density237 {k : ℤ} (h : CubeFibreDensityHyp229 k) :
    CubicImSmall225 1 k := by
  refine cubicImSmall225_one_of_imError237
    (e := fun x => x / Real.log x) ?_ (cubicTwoImError_log_div_of_density237 h)
  refine ⟨1, one_pos, 2, fun X hX => ?_⟩
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  rw [div_pow, one_mul]

/-- **The four-part scale implies the weak scale (Phase 237):**
`X√X/(logX)⁶ ≤ X²/(logX)²` for `X ≥ 16` (ratio `1/(√X(logX)⁴)`), so
`DsqFourScale237 k → CubicImSmall225 1 k`. -/
theorem master_le_weakScale237 (X : ℕ) (hX : 16 ≤ X) :
    (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 ≤
      (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by
  have hlog1 : 1 ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX
  have hlogpos : 0 < Real.log (X : ℝ) := by linarith
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hsqrt1 : 1 ≤ Real.sqrt (X : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hX1
  have hfac : 1 ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 := by
    have h2 : 1 ≤ (Real.log (X : ℝ)) ^ 4 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog1 4
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 :=
          mul_le_mul hsqrt1 h2 (by norm_num) (Real.sqrt_nonneg _)
  have hgap := xSq_logSq_gap229 (X := X) hlogpos.ne'
  rw [hgap]
  calc (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6
      = 1 * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) :=
        (one_mul _).symm
    _ ≤ (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4) *
          ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) :=
        mul_le_mul_of_nonneg_right hfac (by positivity)

/-- **`DsqFourScale237 → CubicImSmall225 1 k` (Phase 237).** -/
theorem cubicImSmall225_one_of_dsqFourScale237 {k : ℤ} (h : DsqFourScale237 k) :
    CubicImSmall225 1 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, max X₀ 16, fun X hX => ?_⟩
  have hX0 : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
  have h1 := hb X hX0
  have h1' : ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im) ^ 2 ≤
      C * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := by
    rw [show C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 =
        C * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) by ring] at h1
    exact h1
  have h2 := master_le_weakScale237 X hX16
  have h3 : C * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) ≤
      C * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_left h2 hC.le
  have heq : C * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) =
      C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by ring
  calc ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im) ^ 2
      ≤ C * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := h1'
    _ ≤ C * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) := h3
    _ = C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := heq

/-! ## 6. The gap to the four-part scale -/

/-- **The documented scale gap (Phase 237; proved):** the weak scale
`X²/(logX)²` is not dominated by the four-part scale `X√X/(logX)⁶` --
for every `C` and `X₀` some `X ≥ X₀` (indeed `X ≥ 16`) violates it.  The
ratio is `√X·(logX)⁴` (`xSq_logSq_gap229`), which tends to infinity. -/
def FourPartScaleGap237 : Prop :=
  ∀ C : ℝ, ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧ 16 ≤ X ∧
    C * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) <
      (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2

/-- **The scale gap holds (Phase 237):** `FourPartScaleGap237`.  For
`X ≥ max X₀ 16 (⌈C²⌉+1)` one has `C < √X` and `1 ≤ logX`, hence
`C < √X(logX)⁴` and the ratio statement follows. -/
theorem fourPartScaleGap237 : FourPartScaleGap237 := by
  intro C X₀
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
  let X : ℕ := max X₀ (max 16 (n + 1))
  have hX₀ : X₀ ≤ X := le_max_left _ _
  have hX16 : 16 ≤ X := le_trans (le_max_left 16 (n + 1)) (le_max_right X₀ _)
  have hXn : n + 1 ≤ X := le_trans (le_max_right 16 (n + 1)) (le_max_right X₀ _)
  refine ⟨X, hX₀, hX16, ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 16) hX16)
  have hlog1 : 1 ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hlogpos : 0 < Real.log (X : ℝ) := by linarith
  have hC2 : C ^ 2 < (X : ℝ) := by
    have hn' : C ^ 2 < (n : ℝ) := hn
    have hn1 : (n : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast hXn
    linarith
  have hsqrt : C < Real.sqrt (X : ℝ) := by
    by_cases hC : C ≤ 0
    · exact lt_of_le_of_lt hC (Real.sqrt_pos.mpr hXpos)
    · have hCpos : 0 < C := not_le.mp hC
      calc C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hCpos.le).symm
        _ < Real.sqrt (X : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg C) hC2
  have hfac : C < Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 := by
    have h2 : 1 ≤ (Real.log (X : ℝ)) ^ 4 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog1 4
    calc C < Real.sqrt (X : ℝ) := hsqrt
      _ = Real.sqrt (X : ℝ) * 1 := (mul_one _).symm
      _ ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have hmaster : 0 < (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
    positivity
  have hgap := xSq_logSq_gap229 (X := X) hlogpos.ne'
  rw [hgap]
  exact mul_lt_mul_of_pos_right hfac hmaster

/-- **The documented amplitude gap (Phase 237; proved):** the achieved
amplitude `X/logX` equals `X^{1/4}(logX)² · X^{3/4}/(logX)³`, i.e. the
sharp four-part amplitude `√(X√X)/(logX)³` times
`√(√X)·(logX)²`. -/
def AmplitudeGap237 : Prop :=
  ∀ X : ℕ, 16 ≤ X →
    (X : ℝ) / Real.log (X : ℝ) =
      (Real.sqrt (Real.sqrt (X : ℝ)) * (Real.log (X : ℝ)) ^ 2) *
        (Real.sqrt ((X : ℝ) * Real.sqrt (X : ℝ)) / (Real.log (X : ℝ)) ^ 3)

/-- **The amplitude gap holds (Phase 237):** `AmplitudeGap237`, since
`√(√X)·√(X√X) = X` and `(logX)²/(logX)³ = 1/logX`. -/
theorem amplitudeGap237 : AmplitudeGap237 := by
  intro X hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogpos : 0 < Real.log (X : ℝ) := by
    linarith [one_le_log_of_ge_sixteen221 hX]
  have hsqrtprod : Real.sqrt (Real.sqrt (X : ℝ)) *
      Real.sqrt ((X : ℝ) * Real.sqrt (X : ℝ)) = (X : ℝ) := by
    rw [← Real.sqrt_mul' (Real.sqrt (X : ℝ)) (by positivity)]
    have hinner : Real.sqrt (X : ℝ) * ((X : ℝ) * Real.sqrt (X : ℝ)) =
        (X : ℝ) * (X : ℝ) := by
      rw [show Real.sqrt (X : ℝ) * ((X : ℝ) * Real.sqrt (X : ℝ)) =
          (X : ℝ) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) by ring,
        Real.mul_self_sqrt hXpos.le]
    rw [hinner, Real.sqrt_mul_self hXpos.le]
  have hratio : (Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ 3 =
      1 / Real.log (X : ℝ) := by
    field_simp
  rw [show (Real.sqrt (Real.sqrt (X : ℝ)) * (Real.log (X : ℝ)) ^ 2) *
        (Real.sqrt ((X : ℝ) * Real.sqrt (X : ℝ)) / (Real.log (X : ℝ)) ^ 3)
      = (Real.sqrt (Real.sqrt (X : ℝ)) * Real.sqrt ((X : ℝ) * Real.sqrt (X : ℝ))) *
          ((Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ 3) by ring,
    hsqrtprod, hratio]
  ring

/-- **Squaring the amplitude gap (Phase 237):**
`(√(√X)·(logX)²)² = √X·(logX)⁴` -- the amplitude gap is exactly the square
root of the scale gap `√X·(logX)⁴` (`xSq_logSq_gap229`). -/
theorem ampGap_sq237 (X : ℕ) :
    (Real.sqrt (Real.sqrt (X : ℝ)) * (Real.log (X : ℝ)) ^ 2) ^ 2 =
      Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 := by
  rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  congr 1
  ring

/-- **`dsqFourScale237_of_imError237` cannot be instantiated at
`e X = X/logX` (Phase 237):** the square-scale hypothesis
`(X/logX)² ≤ C·X√X/(logX)⁶` eventually fails for every `C`, by
`FourPartScaleGap237`.  So the achieved amplitude does **not** reach the
four-part scale through the Phase 237 reduction; `DsqFourScale237` stays
open. -/
theorem not_imErrorSq_log_div_fourPart237 :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ((X : ℝ) / Real.log (X : ℝ)) ^ 2 ≤
        C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
  rintro ⟨C, -, X₀, hb⟩
  obtain ⟨X, hX, hX16, hlt⟩ := fourPartScaleGap237 C X₀
  have hlogpos : 0 < Real.log (X : ℝ) := by
    linarith [one_le_log_of_ge_sixteen221 hX16]
  have h := hb X hX
  have heq : ((X : ℝ) / Real.log (X : ℝ)) ^ 2 =
      (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by
    rw [div_pow]
  rw [heq] at h
  have heq2 : C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 =
      C * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := by ring
  rw [heq2] at h
  linarith

/-- **The sharp four-part amplitude (Phase 237; named):**
`|Im S₁| ≤ ε·X^{3/4}/(logX)³` eventually for every `ε` -- the hypothesis of
`dsqFourScale237_of_imError_poly237`.  OPEN: nothing in the tree proves it
(the best available amplitude is `X/logX`, `AmplitudeGap237`). -/
def CubicTwoImErrorSharp237 (k : ℤ) : Prop :=
  CubicTwoImError237 k
    (fun x => Real.sqrt (x * Real.sqrt x) / (Real.log x) ^ 3)

/-- **The sharp amplitude suffices for the four-part scale (Phase 237
restatement):** `CubicTwoImErrorSharp237 k → DsqFourScale237 k`
(`dsqFourScale237_of_imError_poly237`).  The converse is not known; the
best proved amplitude is far from the sharp one. -/
theorem dsqFourScale237_of_cubicTwoImErrorSharp237 {k : ℤ}
    (h : CubicTwoImErrorSharp237 k) : DsqFourScale237 k :=
  dsqFourScale237_of_imError_poly237 h

/-! ## 7. The sharp unconditional constant `√3/6` -/

/-- **`|D|` is at most the nonprincipal count (Phase 237):**
`|D| = |N_ω − N_{ω²}| ≤ N_ω + N_{ω²} = #AP₃ − N₁`, since the three
fibres exhaust the AP finset (`apFinset169_three_card_cast225`). -/
theorem abs_cubeDiff_le_nonprincipal237 (X : ℕ) (k : ℤ) :
    |cubeDiff225 X k| ≤
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) - (cubeCount225 X k 1 : ℝ) := by
  have hsplit := apFinset169_three_card_cast225 (X := X) (k := k)
  have h1 : (0 : ℝ) ≤ (cubeCount225 X k omega220 : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (cubeCount225 X k (omega220 ^ 2) : ℝ) := Nat.cast_nonneg _
  have hsub : ((apFinset169 X 3 (E4' 3 k)).card : ℝ) - (cubeCount225 X k 1 : ℝ) =
      (cubeCount225 X k omega220 : ℝ) + (cubeCount225 X k (omega220 ^ 2) : ℝ) := by
    rw [hsplit]
    ring
  rw [hsub]
  unfold cubeDiff225
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- **Sharp-constant unconditional amplitude (Phase 237):** for every
`ε > 0`, eventually `|Im S₁| ≤ (√3/6 + ε)·X/logX`.  This is the best
constant available from the tree's unconditional lumped fibre density
`(#AP₃ − N₁)·logX/X → 1/3` (`tendsto_cubeNonprincipal225`) together with
`|D| ≤ #AP₃ − N₁`; the power of `X` is still `X/logX`, short of the sharp
four-part amplitude by `X^{1/4}(logX)²` (`AmplitudeGap237`). -/
theorem eventually_abs_im_le_sqrt3_div_six237 {k : ℤ} (hk : k ≠ 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop,
      |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im| ≤
        (Real.sqrt 3 / 6 + ε) * ((X : ℝ) / Real.log (X : ℝ)) := by
  have hlim := tendsto_cubeNonprincipal225 hk
  have hδ : 0 < ε / (Real.sqrt 3 / 2) := div_pos hε (by positivity)
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      (((apFinset169 X 3 (E4' 3 k)).card : ℝ) - (cubeCount225 X k 1 : ℝ)) *
        Real.log (X : ℝ) / (X : ℝ) ≤ 1 / 3 + ε / (Real.sqrt 3 / 2) :=
    hlim.eventually (Iic_mem_nhds (by linarith))
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with X hX hX2
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have h1 : (((apFinset169 X 3 (E4' 3 k)).card : ℝ) - (cubeCount225 X k 1 : ℝ)) *
      Real.log (X : ℝ) ≤ (1 / 3 + ε / (Real.sqrt 3 / 2)) * (X : ℝ) :=
    (div_le_iff₀ hXpos).mp hX
  have h2 : ((apFinset169 X 3 (E4' 3 k)).card : ℝ) - (cubeCount225 X k 1 : ℝ) ≤
      (1 / 3 + ε / (Real.sqrt 3 / 2)) * ((X : ℝ) / Real.log (X : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ hlogpos]
    exact h1
  have h3 : (Real.sqrt 3 / 2) * (1 / 3 + ε / (Real.sqrt 3 / 2)) =
      Real.sqrt 3 / 6 + ε := by
    have hne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp
    ring
  calc |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im|
      = (Real.sqrt 3 / 2) * |cubeDiff225 X k| :=
        abs_im_eq_sqrt3_div_two_abs_cubeDiff237 X k
    _ ≤ (Real.sqrt 3 / 2) *
          (((apFinset169 X 3 (E4' 3 k)).card : ℝ) - (cubeCount225 X k 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (abs_cubeDiff_le_nonprincipal237 X k) (by positivity)
    _ ≤ (Real.sqrt 3 / 2) *
          ((1 / 3 + ε / (Real.sqrt 3 / 2)) * ((X : ℝ) / Real.log (X : ℝ))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.sqrt 3 / 6 + ε) * ((X : ℝ) / Real.log (X : ℝ)) := by
        rw [← mul_assoc, h3]

end ProofGen.Erdos479
