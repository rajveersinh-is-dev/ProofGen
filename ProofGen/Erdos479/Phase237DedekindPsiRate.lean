module

public import ProofGen.Erdos479.Phase237ZKRect
public import ProofGen.Erdos479.Phase236VerticalL1Assembly
public import ProofGen.Erdos479.Phase237ChiVerticalL1
public import ProofGen.Erdos479.Phase230PsiKPerron
public import ProofGen.Erdos479.Phase90IdealCounting
public import ProofGen.Erdos479.Phase226HeckeRate
public import ProofGen.Erdos479.Phase199PsiRateAssembly
public import ProofGen.Erdos479.Phase200PsiRateWired

/-!
# Erdős Problem 479: Phase 237DedekindPsiRate — the Dedekind `ψ_K` bound/rate at `K = ℚ(ω)`

## Goal

`Phase230PsiKPerron.psiK_rect230` is the quantitative Perron-rectangle bound for the
Dedekind `ψ_K`, and it was conditional on the named zero-free rectangle
`ZKRect230 K κ σ₀ c T`.  `Phase237ZKRect.exists_zKRect230_three237_uncond_zkr237`
proved `ZKRect230` unconditionally at `K = ℚ(ω) = CyclotomicField 3 ℚ`.  This file
instantiates the Phase 230 statement at `K₃`, and reduces the asymptotic Dedekind
`ψ`-rate `DedekindPsiRate226` (Phase 226: `|ψ_{K₃}(X) − X| ≤ C·X/(log X)²`) to the
explicit edge-integral input `KEdgeBound237`.

## Delivered (all unconditional)

* `counting_three237`: the Phase 90 counting package at `K₃`, `θ = 1/2`
  (`idealCountingHyp_proved`, no hypothesis).
* `zKRect230_three237_of_counting`: for any counting package `(κ,θ,C)` of `K₃`
  with `θ < 1`, `κ > 0`, there is `c₀ > 0` with `ZKRect230 K₃ κ σ₀ c T` for
  `T ≥ 2`, `θ < σ₀` and `σ₀ ≥ 1 − c₀/log(T+2)`.  (The two `1/log` widths are
  Phases 219/235; the compact strip is `Phase237ZKRect` §8 together with
  `Phase237SmallStrip`.)
* `exists_psiK_rect230_three237`: the ℚ(ω) instance of `psiK_rect230` with every
  hypothesis discharged:
  `|ψ_{K₃}(X) − X| ≤ 400·X(1+log X)²/T + Λ_{K₃}(X)/2 + (2π)⁻¹·(edge integrals)`.

## The remaining input for the rate: `KEdgeBound237`

`KEdgeBound237 κ` states that the three Perron edge integrals (left vertical edge
at `σ₀ = 1 − c₀/log(T+2)`, bottom and top horizontal edges, `T = (log X)^4`) are
`O(X/(log X)²)`.  `dedekindPsiRate226_of_edge237` proves that it implies the
Dedekind `ψ`-rate.  `KEdgeBound237` is a `Prop` (`def`), not an axiom, and it is
not proved here.

What would prove it, precisely (the analytic content, all per factor already in
the tree but not assembled):

* a vertical `L¹` bound `∫_{−T}^{T} ‖H'/H(σ₀+it)‖ dt ≪ T·log²(T+2)` for the
  continued log-derivative `H = zetaExtension K₃ κ` on the Perron band.  For the
  two factors this is proved: `exists_verticalLogDerivBoundCorrected236` (`ζ`)
  and `exists_chiVerticalLogDerivBoundCorrected237` (`L(·,χ₃)`); combining them
  at one common abscissa requires comparing the two zero-free-region constants
  (not stated anywhere upstream), so the combined form is left inside
  `KEdgeBound237`;
* a pointwise horizontal-edge bound `‖H'/H(σ ± iT)‖ ≪ log²(T+2)` at a good height.
  For `ζ` this is Phase 235's corrected predicate, whose content
  `StripLogLowerGoodHeight237` is OPEN; for `L(·,χ₃)` the analogue is not in tree;
* separation of `σ₀` from the real parts of the zeros of both factors with
  `|Im| ≤ 2T` (`StripSeparation236` for `ζ`, `ChiStripSeparation237` for `L(χ₃)`).

Erdős 479 remains open; no infinitude is proved here.  No
`sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology ArithmeticFunction NumberField

noncomputable section

/-! ## 1. The counting package at `K₃ = ℚ(ω)`, `θ = 1/2` -/

/-- **Phase 90 counting at `K₃`, `θ = 1/2`:** `IdealCountingHyp ℚ(ω) (1/2)`, from
`idealCountingHyp_proved` (`θ = 1 − 1/[K:ℚ]`) and `[ℚ(ω):ℚ] = 2`. -/
theorem counting_three237 :
    IdealCountingHyp (CyclotomicField 3 ℚ) ((1 : ℝ) / 2) := by
  have h := idealCountingHyp_proved (K := CyclotomicField 3 ℚ)
  rw [finrank_three226] at h
  norm_num at h
  exact h

/-! ## 2. `ZKRect230` at `K₃` for a fixed counting package -/

/-- **Unconditional `ZKRect230` at `K = ℚ(ω)` for a fixed counting package.**
For `θ < 1`, `κ > 0`, `C ≥ 0` and a counting error bound at exponent `θ`, there is
`c₀ > 0` such that the continued `H = zetaExtension K₃ κ` does not vanish on
`[σ₀,c] × [−T,T]` whenever `T ≥ 2`, `θ < σ₀` and `σ₀ ≥ 1 − c₀/log(T+2)`.

Assembly: the two `1/log` zero-free widths (`ζ`: Phase 219; `L(χ₃)`: Phase 235),
the compact strip (`|Im| ≤ 2`: `Phase237SmallStrip` for `ζ`, §8 of
`Phase237ZKRect` for `L(χ₃)`), and `zKRect230_three237_of_compactStrip`. -/
theorem zKRect230_three237_of_counting {κ θ C : ℝ}
    (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (CyclotomicField 3 ℚ) x) - κ * x| ≤ C * x ^ θ) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ {σ₀ c T : ℝ}, 2 ≤ T → θ < σ₀ →
      1 - c0 / Real.log (T + 2) ≤ σ₀ →
      ZKRect230 (CyclotomicField 3 ℚ) κ σ₀ c T := by
  obtain ⟨cζ, hcζ, hSW⟩ := exists_sharpWidth173_unconditional219
  obtain ⟨_, hζw⟩ := hSW
  obtain ⟨cχ, hcχ, hχw⟩ := exists_Lchi3_zfr_log_width235
  obtain ⟨c4ζ, hc4ζ, hcompζ⟩ := exists_smallStripZeroFree200_small237
  obtain ⟨c4χ, hc4χ, hcompχ⟩ := exists_smallStripLChi3ZeroFree237_zkr237
  set c0 : ℝ := min cζ (min cχ (min c4ζ c4χ)) with hc0def
  have hc0 : 0 < c0 := lt_min hcζ (lt_min hcχ (lt_min hc4ζ hc4χ))
  have hleζ : c0 ≤ cζ := min_le_left _ _
  have hleχ : c0 ≤ cχ := (min_le_right _ _).trans (min_le_left _ _)
  have hle4ζ : c0 ≤ c4ζ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle4χ : c0 ≤ c4χ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c0, hc0, ?_⟩
  intro σ₀ c T hT hσθ hσ₀
  refine zKRect230_three237_of_compactStrip hθ hκ hC hbound hc0.le ?_ ?_ ?_ hT hσθ hσ₀
  · -- `ζ` `1/log` width at `c0`
    intro s him hre
    exact hζw s him (by
      have hlogpos : (0 : ℝ) < Real.log (|s.im| + 2) := by
        apply Real.log_pos
        linarith [abs_nonneg s.im]
      have hdiv : c0 / Real.log (|s.im| + 2) ≤ cζ / Real.log (|s.im| + 2) :=
        div_le_div_of_nonneg_right hleζ hlogpos.le
      linarith)
  · -- `L(χ₃)` `1/log` width at `c0`
    intro s him hre
    exact hχw s him (by
      have hlogpos : (0 : ℝ) < Real.log (|s.im| + 2) := by
        apply Real.log_pos
        linarith [abs_nonneg s.im]
      have hdiv : c0 / Real.log (|s.im| + 2) ≤ cχ / Real.log (|s.im| + 2) :=
        div_le_div_of_nonneg_right hleχ hlogpos.le
      linarith)
  · -- the compact strip at `c0`
    refine ⟨?_, ?_⟩
    · intro s him hre hne
      exact hcompζ s him (by linarith) hne
    · intro s him hre hre1
      exact hcompχ s him (by linarith) hre1

/-! ## 3. The unconditional Dedekind `ψ` rectangle bound at `K₃` -/

/-- **Unconditional Dedekind `ψ` rectangle bound at `K = ℚ(ω)` (Phase 237):** there
are `κ > 0` and `c₀ > 0` such that for `X ≥ 3`, `T ≥ 2`, `0 < σ₀ < 1`,
`1/2 < σ₀` and `σ₀ ≥ 1 − c₀/log(T+2)`,

`|ψ_{K₃}(X) − X| ≤ 400·X(1+log X)²/T + Λ_{K₃}(X)/2 + (2π)⁻¹·(∫_left + ∫_bottom + ∫_top ‖F‖)`

for the continued Perron integrand `F = perronIntegrandK230 K₃ κ X`.  This is
`Phase230PsiKPerron.psiK_rect230` with `ZKRect230` discharged by §2. -/
theorem exists_psiK_rect230_three237 :
    ∃ κ c0 : ℝ, 0 < κ ∧ 0 < c0 ∧ ∀ {X : ℕ} {T σ₀ : ℝ},
      3 ≤ X → 2 ≤ T → 0 < σ₀ → (1 : ℝ) / 2 < σ₀ → σ₀ < 1 →
      1 - c0 / Real.log (T + 2) ≤ σ₀ →
      |psiK (CyclotomicField 3 ℚ) X - (X : ℝ)| ≤
        400 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T)
          + LambdaK (CyclotomicField 3 ℚ) X / 2
          + (2 * Real.pi)⁻¹ *
            ((∫ t in (-T)..T,
                ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
                  ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
            + (∫ σ in σ₀..(1 + 1 / Real.log (X : ℝ)),
                ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
                  ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖)
            + (∫ σ in σ₀..(1 + 1 / Real.log (X : ℝ)),
                ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
                  ((σ : ℂ) + (T : ℂ) * Complex.I)‖)) := by
  obtain ⟨κ, C, hκ, hC, hbound, _⟩ := zetaExtension_three_factor232
  obtain ⟨c0, hc0, hZR⟩ :=
    zKRect230_three237_of_counting (θ := (1 : ℝ) / 2) (by norm_num) hκ hC hbound
  refine ⟨κ, c0, hκ, hc0, ?_⟩
  intro X T σ₀ hX hT hσ₀ hσθ hσ₀1 hσ₀c
  have hZF : ZKRect230 (CyclotomicField 3 ℚ) κ σ₀ (1 + 1 / Real.log (X : ℝ)) T :=
    hZR hT hσθ hσ₀c
  have h := psiK_rect230 (K := CyclotomicField 3 ℚ) (κ := κ) (θ := (1 : ℝ) / 2)
    (C := C) (by norm_num) hκ hC hbound hX hT hσ₀ hσθ hσ₀1 hZF
  have hcoef : (200 * (Module.finrank ℚ (CyclotomicField 3 ℚ) : ℝ)) = 400 := by
    rw [finrank_three226]
    norm_num
  rw [hcoef] at h
  exact h

/-! ## 4. The edge-integral input for the rate -/

/-- **Edge-integral input for the Dedekind `ψ`-rate at `K₃ = ℚ(ω)`** (named `Prop`,
not an axiom, not proved here). For the counting constant `κ` there is `Ke ≥ 0`
such that for every `c₀ > 0`, eventually in `X`, the three Perron edge integrals
(left vertical edge at `σ₀ = 1 − c₀/log(T+2)` with `T = (log X)^4`, and the bottom
and top horizontal edges over `[σ₀, 1 + 1/log X]`) are `≤ Ke·X/(log X)²`.

This is the exact analytic input `dedekindPsiRate226_of_edge237` consumes. Its
log-derivative content is described in the module header: a vertical `L¹` bound
for `H'/H` on the Perron band, a pointwise horizontal-edge bound at a good
height, and separation from the zeros of both factors. -/
def KEdgeBound237 (κ : ℝ) : Prop :=
  ∃ Ke : ℝ, 0 ≤ Ke ∧ ∀ c0 : ℝ, 0 < c0 → ∀ᶠ X : ℕ in atTop,
    (∫ t in (-(height199 X))..height199 X,
        ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
          (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
      + (∫ σ in (1 - c0 / Real.log (height199 X + 2))..(1 + 1 / Real.log (X : ℝ)),
          ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
            ((σ : ℂ) + ((-(height199 X) : ℝ) : ℂ) * Complex.I)‖)
      + (∫ σ in (1 - c0 / Real.log (height199 X + 2))..(1 + 1 / Real.log (X : ℝ)),
          ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
            ((σ : ℂ) + ((height199 X : ℝ) : ℂ) * Complex.I)‖)
      ≤ Ke * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-! ## 5. The Dedekind `ψ`-rate from the edge-integral input -/

/-- `1 ≤ log X` for `X ≥ 3` (local copy; the Phase 221 lemma is not imported). -/
theorem one_le_log_three237 {X : ℕ} (hX : 3 ≤ X) : (1 : ℝ) ≤ Real.log (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  refine (Real.le_log_iff_exp_le hXpos).mpr ?_
  have hexp : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
  have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  linarith

/-- **Dedekind `ψ`-rate at `ℚ(ω)` from the edge-integral input (Phase 237).** Let
`κ > 0`, `C ≥ 0` be a counting package for `K₃ = ℚ(ω)` at `θ = 1/2`
(`counting_three237`). If the three Perron edge integrals at
`T = (log X)^4`, `σ₀ = 1 − c₀/log(T+2)` are `O(X/(log X)²)` (`KEdgeBound237 κ`),
then `DedekindPsiRate226`: `|ψ_{K₃}(X) − X| ≤ C'·X/(log X)²` eventually.

Proof: `exists_psiK_rect230_three237`-style rectangle bound with `T = (log X)^4`;
the Perron term is `≤ 1600·X/(log X)²` (`perron_term_balance199`), the jump term
`Λ_{K₃}(X)/2 ≤ 2·Λ(X)/2 ≤ 2·X/(log X)²` (`Λ_K ≤ 2Λ`,
`exists_vonMangoldt_half_le200`), and the edge sum is the hypothesis. -/
theorem dedekindPsiRate226_of_edge237 {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (CyclotomicField 3 ℚ) x) - κ * x| ≤ C * x ^ ((1 : ℝ) / 2))
    (hedge : KEdgeBound237 κ) :
    DedekindPsiRate226 := by
  obtain ⟨Ke, hKe, hedge'⟩ := hedge
  obtain ⟨c0, hc0, hZR⟩ :=
    zKRect230_three237_of_counting (θ := (1 : ℝ) / 2) (by norm_num) hκ hC hbound
  obtain ⟨Xe, hXe⟩ := Filter.eventually_atTop.mp (hedge' c0 hc0)
  obtain ⟨XΛ, hXΛ⟩ := exists_vonMangoldt_half_le200
  obtain ⟨Xbig, hXbig⟩ := exists_nat_ge (Real.exp (Real.exp (2 * c0 + 2)))
  refine ⟨1602 + (2 * Real.pi)⁻¹ * Ke, by positivity,
    max (max Xe XΛ) (max Xbig 3), fun X hX => ?_⟩
  have hXe' : Xe ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXΛ' : XΛ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXbig' : Xbig ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX3 : 3 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hXbigR : Real.exp (Real.exp (2 * c0 + 2)) ≤ (X : ℝ) :=
    le_trans hXbig (by exact_mod_cast hXbig')
  have hXposR : (0 : ℝ) < (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    linarith
  set L : ℝ := Real.log (X : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := one_le_log_three237 hX3
  have hLpos : (0 : ℝ) < L := by linarith
  set T : ℝ := height199 X with hTdef
  have hT4 : T = L ^ 4 := by rw [hTdef, height199, ← hLdef]
  set σ₀ : ℝ := 1 - c0 / Real.log (T + 2) with hσdef
  -- `log L ≥ 2c₀ + 2`, hence `log(T+2) ≥ 2c₀ + 2`
  have hLge : 2 * c0 + 2 ≤ Real.log L := by
    have h1 : Real.exp (2 * c0 + 2) ≤ L := by
      have h := Real.log_le_log (Real.exp_pos (Real.exp (2 * c0 + 2))) hXbigR
      rwa [Real.log_exp, ← hLdef] at h
    have h2 := Real.log_le_log (Real.exp_pos (2 * c0 + 2)) h1
    rwa [Real.log_exp] at h2
  have hL2 : (2 : ℝ) ≤ L := by
    have h := Real.log_le_sub_one_of_pos hLpos
    linarith
  have hT2 : (2 : ℝ) ≤ T := by
    rw [hT4]
    have h : (2 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL2 4
    norm_num at h
    linarith
  have hlogT2 : 2 * c0 + 2 ≤ Real.log (T + 2) := by
    have hTL : L ≤ T + 2 := by
      rw [hT4]
      have h3 : (1 : ℝ) ≤ L ^ 3 := by
        have h := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hL1 3
        simpa using h
      calc L = L * 1 := (mul_one L).symm
        _ ≤ L * L ^ 3 := by nlinarith
        _ = L ^ 4 := by ring
        _ ≤ L ^ 4 + 2 := by linarith
    have h := Real.log_le_log hLpos hTL
    linarith
  have hlogTpos : (0 : ℝ) < Real.log (T + 2) := by linarith
  have hσ1 : σ₀ < 1 := by
    rw [hσdef]
    have h : 0 < c0 / Real.log (T + 2) := div_pos hc0 hlogTpos
    linarith
  have hσpos : 0 < σ₀ := by
    rw [hσdef]
    have hlt : c0 / Real.log (T + 2) < 1 := by
      rw [div_lt_one hlogTpos]
      linarith
    linarith
  have hσhalf : (1 : ℝ) / 2 < σ₀ := by
    rw [hσdef]
    have hle : c0 / Real.log (T + 2) ≤ c0 / (2 * c0 + 2) :=
      div_le_div_of_nonneg_left hc0.le (by linarith) hlogT2
    have hlt : c0 / (2 * c0 + 2) < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * c0 + 2)]
      linarith
    linarith
  have hZF : ZKRect230 (CyclotomicField 3 ℚ) κ σ₀ (1 + 1 / Real.log (X : ℝ)) T :=
    hZR hT2 (by linarith) (le_of_eq hσdef.symm)
  have hrect := psiK_rect230 (K := CyclotomicField 3 ℚ) (κ := κ) (θ := (1 : ℝ) / 2)
    (C := C) (by norm_num) hκ hC hbound hX3 hT2 hσpos hσhalf hσ1 hZF
  have hcoef : (200 * (Module.finrank ℚ (CyclotomicField 3 ℚ) : ℝ)) = 400 := by
    rw [finrank_three226]
    norm_num
  rw [hcoef] at hrect
  -- the edge sum is the hypothesis
  have hEdges : (∫ t in (-T)..T,
        ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
      + (∫ σ in σ₀..(1 + 1 / Real.log (X : ℝ)),
          ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
            ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖)
      + (∫ σ in σ₀..(1 + 1 / Real.log (X : ℝ)),
          ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
            ((σ : ℂ) + (T : ℂ) * Complex.I)‖)
      ≤ Ke * (X : ℝ) / L ^ 2 := by
    have h := hXe X hXe'
    rw [← hTdef, ← hσdef, ← hLdef] at h
    exact h
  have hmain : 400 * ((X : ℝ) * (1 + L) ^ 2 / T) ≤ 1600 * ((X : ℝ) / L ^ 2) := by
    have hpb := perron_term_balance199 hX3
    rw [← hTdef, ← hLdef] at hpb
    calc 400 * ((X : ℝ) * (1 + L) ^ 2 / T)
        = 2 * (200 * (X : ℝ) * (1 + L) ^ 2 / T) := by ring
      _ ≤ 2 * (800 * ((X : ℝ) / L ^ 2)) := by linarith
      _ = 1600 * ((X : ℝ) / L ^ 2) := by ring
  have hjump : LambdaK (CyclotomicField 3 ℚ) X / 2 ≤ 2 * ((X : ℝ) / L ^ 2) := by
    have hΛK : LambdaK (CyclotomicField 3 ℚ) X
        ≤ 2 * ArithmeticFunction.vonMangoldt X := by
      have h := LambdaK_le_finrank_mul_vonMangoldt (K := CyclotomicField 3 ℚ) X
      rw [finrank_three226] at h
      norm_num at h
      exact h
    have hΛ := hXΛ X hXΛ'
    rw [← hLdef] at hΛ
    have hnn : (0 : ℝ) ≤ LambdaK (CyclotomicField 3 ℚ) X := LambdaK_nonneg _ _
    nlinarith
  have hπ : (2 * Real.pi)⁻¹ *
      ((∫ t in (-T)..T,
          ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
            ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        + (∫ σ in σ₀..(1 + 1 / Real.log (X : ℝ)),
            ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
              ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖)
        + (∫ σ in σ₀..(1 + 1 / Real.log (X : ℝ)),
            ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
              ((σ : ℂ) + (T : ℂ) * Complex.I)‖))
      ≤ (2 * Real.pi)⁻¹ * (Ke * (X : ℝ) / L ^ 2) :=
    mul_le_mul_of_nonneg_left hEdges (by positivity)
  calc |psiK (CyclotomicField 3 ℚ) X - (X : ℝ)|
      ≤ 400 * ((X : ℝ) * (1 + L) ^ 2 / T)
          + LambdaK (CyclotomicField 3 ℚ) X / 2
          + (2 * Real.pi)⁻¹ *
            ((∫ t in (-T)..T,
                ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
                  ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
            + (∫ σ in σ₀..(1 + 1 / Real.log (X : ℝ)),
                ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
                  ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖)
            + (∫ σ in σ₀..(1 + 1 / Real.log (X : ℝ)),
                ‖perronIntegrandK230 (CyclotomicField 3 ℚ) κ X
                  ((σ : ℂ) + (T : ℂ) * Complex.I)‖)) := hrect
    _ ≤ 1600 * ((X : ℝ) / L ^ 2) + 2 * ((X : ℝ) / L ^ 2)
          + (2 * Real.pi)⁻¹ * (Ke * (X : ℝ) / L ^ 2) := by
        linarith [hmain, hjump, hπ]
    _ = (1602 + (2 * Real.pi)⁻¹ * Ke) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        rw [hLdef]
        ring

/-- **Dedekind `ψ`-rate at `ℚ(ω)` from the edge-integral input, counting discharged
(Phase 237).** The counting constant is the Phase 90 one
(`Classical.choose counting_three237`, whose defining bound is
`Classical.choose_spec`), so the only remaining input is `KEdgeBound237` at that
constant. -/
theorem dedekindPsiRate226_of_edge237_auto
    (hedge : KEdgeBound237 (Classical.choose counting_three237)) :
    DedekindPsiRate226 := by
  obtain ⟨hκ, C, hC, hbound⟩ := Classical.choose_spec (counting_three237)
  exact dedekindPsiRate226_of_edge237 hκ hC hbound hedge

/-! ## 6. The vertical half: combined `L¹` bound for `H'/H` at the common abscissa

`H = zetaExtension K₃ κ` factorises as `H = ζ₁·L(χ₃)` on `Re s > θ`
(`zetaExtension_three_eq230`), so `H'/H = (s−1)⁻¹ + ζ'/ζ + L'/L`.  Both vertical
`L¹` bounds (`ζ`: `exists_verticalLogDerivBoundCorrected236`;
`L(χ₃)`: `exists_chiVerticalLogDerivBoundCorrected237`) hold for *every* constant
`c > 0` (their integral conjuncts are `∀ c > 0, ∃ Cv, ...`), while their
zero-free-region conjuncts hold at specific constants `cζ`, `cχ`.  Taking
`c = min cζ cχ` thus gives both zero-free regions (monotonicity in `c`) and both
vertical integral bounds at one common abscissa
`σ₀ = 1 − c/(2 log²(T+2))` (the lower edge of the Perron band). -/

/-- **Log-derivative decomposition of the continued Dedekind zeta of `ℚ(ω)`.**
For `Re s > θ`, `s ≠ 1`, `ζ s ≠ 0` and `L(s, χ₃) ≠ 0`:
`H'/H(s) = (s−1)⁻¹ + ζ'/ζ(s) + L'/L(s)`, where `H = zetaExtension K₃ κ`. -/
theorem logDeriv_zetaExtension_three237 {κ θ C : ℝ} (hθ : θ < 1) (hκ : 0 ≤ κ)
    (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (CyclotomicField 3 ℚ) x) - κ * x| ≤ C * x ^ θ)
    {s : ℂ} (hs : θ < s.re) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0)
    (hL : DirichletCharacter.LFunction chi3Dir226 s ≠ 0) :
    logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ) s
      = (1 / (s - 1) + logDeriv riemannZeta s)
        + logDeriv (DirichletCharacter.LFunction chi3Dir226) s := by
  have hU : {z : ℂ | θ < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hevH : zetaExtension (CyclotomicField 3 ℚ) κ =ᶠ[𝓝 s]
      (fun z => riemannZeta₁ z * DirichletCharacter.LFunction chi3Dir226 z) := by
    filter_upwards [hU] with z hz
    exact zetaExtension_three_eq230 hθ hκ hC hbound hz
  have hζ₁ : riemannZeta₁ s ≠ 0 := by
    intro h
    apply hζ
    rw [riemannZeta_eq_inv_sub_mul hs1, h, mul_zero]
  have hevζ : riemannZeta₁ =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
    filter_upwards [compl_singleton_mem_nhds hs1] with z hz
    have hz' : z ≠ 1 := by simpa using hz
    rw [riemannZeta_eq_inv_sub_mul hz']
    field_simp
  have hζ₁eq : logDeriv riemannZeta₁ s = 1 / (s - 1) + logDeriv riemannZeta s := by
    calc logDeriv riemannZeta₁ s
        = logDeriv (fun z : ℂ => (z - 1) * riemannZeta z) s :=
          (logDeriv_congr_nhds hevζ).eq_of_nhds
      _ = logDeriv (fun z : ℂ => z - 1) s + logDeriv riemannZeta s :=
          logDeriv_mul s (sub_ne_zero.mpr hs1) hζ (by fun_prop)
            (differentiableAt_riemannZeta hs1)
      _ = 1 / (s - 1) + logDeriv riemannZeta s := by
          rw [logDeriv_apply]
          simp
  calc logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ) s
      = logDeriv (fun z : ℂ => riemannZeta₁ z
          * DirichletCharacter.LFunction chi3Dir226 z) s :=
        (logDeriv_congr_nhds hevH).eq_of_nhds
    _ = logDeriv riemannZeta₁ s
          + logDeriv (DirichletCharacter.LFunction chi3Dir226) s :=
        logDeriv_mul s hζ₁ hL differentiable_riemannZeta₁.differentiableAt
          chi3Dir226_differentiable_LFunction.differentiableAt
    _ = (1 / (s - 1) + logDeriv riemannZeta s)
          + logDeriv (DirichletCharacter.LFunction chi3Dir226) s := by
        rw [hζ₁eq]

/-- **The combined vertical `L¹` bound at the common abscissa (Phase 237).** There
are `Cv ≥ 0` and `c > 0` (the minimum of the corrected `ζ` and `L(χ₃)` constants)
such that:

* (zero-free region at `c`) for `|Im s| ≥ 2` and `Re s ≥ 1 − c/log²(|Im s|+2)`
  both `ζ s ≠ 0` and `L(s, χ₃) ≠ 0`;
* (vertical integral) for any counting package `(κ, θ, C)` of `ℚ(ω)`, any
  `σ₀` in the Perron band `1 − c/(2 log²(T+2)) ≤ σ₀ ≤ 1 − c/(4 log²(T+2))`
  (with `1/2 ≤ σ₀ < 1`), `T ≥ 3`, `θ < σ₀`, a zero-free segment for
  `H = zetaExtension K₃ κ` and the two separation conditions,
  `∫_{−T}^{T} ‖H'/H(σ₀+it)‖ dt ≤ Cv · T · log²(T+2)`.

This is the vertical half of the edge input `KEdgeBound237`; the horizontal half
is not assembled here (for `ζ` it is Phase 235's `HorizontalEdgeBoundGoodHeight235`,
conditional on the open `StripLogLowerGoodHeight237`, and no `L(χ₃)` analogue is
in tree). -/
theorem exists_verticalLogDerivBound_combined237 :
    ∃ Cv c : ℝ, 0 < c ∧ 0 ≤ Cv ∧
      (∀ s : ℂ, 2 ≤ |s.im| →
        1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re →
        riemannZeta s ≠ 0 ∧ DirichletCharacter.LFunction chi3Dir226 s ≠ 0) ∧
      (∀ (κ θ C : ℝ), θ < 1 → 0 ≤ κ → 0 ≤ C →
        (∀ x : ℝ, 1 ≤ x →
          |(idealSummatory (CyclotomicField 3 ℚ) x) - κ * x| ≤ C * x ^ θ) →
        ∀ (σ₀ T : ℝ), 1 / 2 ≤ σ₀ →
        1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ →
        σ₀ ≤ 1 - c / (4 * (Real.log (T + 2)) ^ 2) → σ₀ < 1 → 3 ≤ T → θ < σ₀ →
        (∀ t : ℝ, |t| ≤ T →
          zetaExtension (CyclotomicField 3 ℚ) κ
            ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) →
        StripSeparation236 c σ₀ T → ChiStripSeparation237 c σ₀ T →
        (∫ t in (-T)..T,
          ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
            ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
          ≤ Cv * T * (Real.log (T + 2)) ^ 2) := by
  obtain ⟨Cvζ, hCvζ0, cζ, hcζ, hZFRζ, _hζint⟩ :=
    exists_verticalLogDerivBoundCorrected236
  obtain ⟨Cvχ, hCvχ0, cχ, hcχ, hZFRχ, _hχint⟩ :=
    exists_chiVerticalLogDerivBoundCorrected237
  obtain ⟨a, b, hab⟩ := exists_affine_exp_mul_riemannProductWeighted194
  obtain ⟨A, B, _hmult, hfact⟩ := xiChiAffineFactorization232_proved234
  set c : ℝ := min cζ cχ with hcdef
  have hc : 0 < c := by rw [hcdef]; exact lt_min hcζ hcχ
  have hleζ : c ≤ cζ := by rw [hcdef]; exact min_le_left _ _
  have hleχ : c ≤ cχ := by rw [hcdef]; exact min_le_right _ _
  obtain ⟨Cf, hCf0, hIntζ⟩ := exists_integral_norm_logDeriv_le236 hab hc
  obtain ⟨Cg, hCg0, hIntχ⟩ :=
    exists_integral_norm_logDeriv_L3_le237 (A := A) (B := B) hfact hc
  refine ⟨Cf + Cg + (2 * Real.log (8 / c + 2) + 6), c, hc, ?_, ?_, ?_⟩
  · -- nonnegativity of the constant
    have h1 : (0 : ℝ) ≤ 2 * Real.log (8 / c + 2) + 6 := by
      have h8 : (0 : ℝ) ≤ Real.log (8 / c + 2) := by
        apply Real.log_nonneg
        have : (0 : ℝ) < 8 / c := by positivity
        linarith
      linarith
    linarith
  · -- zero-free region for both factors at the common `c`
    intro s him hre
    have hLpos : (0 : ℝ) < Real.log (|s.im| + 2) := by
      apply Real.log_pos
      linarith [abs_nonneg s.im]
    constructor
    · apply hZFRζ s him
      have hle : c / (Real.log (|s.im| + 2)) ^ 2
          ≤ cζ / (Real.log (|s.im| + 2)) ^ 2 :=
        div_le_div_of_nonneg_right hleζ (by positivity)
      linarith
    · apply hZFRχ s him
      have hle : c / (Real.log (|s.im| + 2)) ^ 2
          ≤ cχ / (Real.log (|s.im| + 2)) ^ 2 :=
        div_le_div_of_nonneg_right hleχ (by positivity)
      linarith
  · -- the vertical integral at the common `c`
    intro κ θ C hθ hκ hC hbound σ₀ T hσhalf hσlower hσupper hσ1 hT hθσ hH hsepζ hsepχ
    have hT0 : (0 : ℝ) ≤ T := by linarith
    have hL1 : (1 : ℝ) ≤ Real.log (T + 2) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hLpos : (0 : ℝ) < Real.log (T + 2) := by linarith
    have hLsq0 : (0 : ℝ) ≤ (Real.log (T + 2)) ^ 2 := by positivity
    -- zero-free segment for both factors, from the zero-free segment for `H`
    have hζL : ∀ t : ℝ, |t| ≤ T →
        riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 ∧
        DirichletCharacter.LFunction chi3Dir226
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro t ht
      have hne := hH t ht
      have hre : ((σ₀ : ℂ) + (t : ℂ) * Complex.I).re = σ₀ := by simp
      have hs1 : ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
        intro h
        have h' := congrArg Complex.re h
        simp at h'
        linarith
      have heq := zetaExtension_three_eq230 hθ hκ hC hbound (by rw [hre]; exact hθσ)
      rw [heq] at hne
      obtain ⟨hζ₁, hL⟩ := mul_ne_zero_iff.mp hne
      refine ⟨?_, hL⟩
      have hζ₁eq : riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)
          = (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)
            * riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) := by
        rw [riemannZeta_eq_inv_sub_mul hs1]
        field_simp
      intro hζ0
      apply hζ₁
      rw [hζ₁eq, hζ0, mul_zero]
    -- the log-derivative decomposition on the segment
    have hdec : ∀ t : ℝ, |t| ≤ T →
        logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
            ((σ₀ : ℂ) + (t : ℂ) * Complex.I)
          = (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)
              + logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I))
            + logDeriv (DirichletCharacter.LFunction chi3Dir226)
                ((σ₀ : ℂ) + (t : ℂ) * Complex.I) := by
      intro t ht
      have hre : ((σ₀ : ℂ) + (t : ℂ) * Complex.I).re = σ₀ := by simp
      have hs1 : ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
        intro h
        have h' := congrArg Complex.re h
        simp at h'
        linarith
      exact logDeriv_zetaExtension_three237 hθ hκ hC hbound (by rw [hre]; exact hθσ)
        hs1 (hζL t ht).1 (hζL t ht).2
    -- continuity of the three summands
    have hcont1 : Continuous (fun t : ℝ =>
        1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)) := by
      have hden : Continuous fun t : ℝ => ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1 := by
        fun_prop
      have hne : ∀ t : ℝ, ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0 := by
        intro t h
        have h' := congrArg Complex.re h
        simp at h'
        linarith
      exact Continuous.div continuous_const hden hne
    have hcont2 : ContinuousOn (fun t : ℝ =>
        logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I))
        (Set.uIcc (-T) T) := by
      intro t₀ ht₀
      have ht₀' : |t₀| ≤ T := by
        have h := ht₀
        rw [Set.uIcc_of_le (by linarith : (-T : ℝ) ≤ T)] at h
        exact abs_le.mpr ⟨h.1, h.2⟩
      have hs : riemannZeta ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) ≠ 0 :=
        (hζL t₀ ht₀').1
      have hs1 : ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) ≠ 1 := by
        intro h
        have h' := congrArg Complex.re h
        simp at h'
        linarith
      have han : AnalyticAt ℂ riemannZeta ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) :=
        analyticOn_riemannZeta _ (by
          rw [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact hs1)
      have hd : ContinuousAt (deriv riemannZeta)
          ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) := han.deriv.continuousAt
      have hζc : ContinuousAt riemannZeta
          ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) := han.continuousAt
      have hlog : ContinuousAt (fun z : ℂ => logDeriv riemannZeta z)
          ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) := hd.div hζc hs
      have hcont' : ContinuousAt (fun t : ℝ =>
          logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) t₀ := by fun_prop
      exact hcont'.continuousWithinAt
    have hcont3 : ContinuousOn (fun t : ℝ =>
        logDeriv (DirichletCharacter.LFunction chi3Dir226)
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) (Set.uIcc (-T) T) := by
      intro t₀ ht₀
      have ht₀' : |t₀| ≤ T := by
        have h := ht₀
        rw [Set.uIcc_of_le (by linarith : (-T : ℝ) ≤ T)] at h
        exact abs_le.mpr ⟨h.1, h.2⟩
      have hs : DirichletCharacter.LFunction chi3Dir226
          ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) ≠ 0 := (hζL t₀ ht₀').2
      have han : AnalyticAt ℂ (DirichletCharacter.LFunction chi3Dir226)
          ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) :=
        (chi3Dir226_differentiable_LFunction.differentiableOn.analyticOnNhd
          isOpen_univ) _ (Set.mem_univ _)
      have hd : ContinuousAt (deriv (DirichletCharacter.LFunction chi3Dir226))
          ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) := han.deriv.continuousAt
      have hLc : ContinuousAt (DirichletCharacter.LFunction chi3Dir226)
          ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) := han.continuousAt
      have hlog : ContinuousAt (fun z : ℂ =>
          logDeriv (DirichletCharacter.LFunction chi3Dir226) z)
          ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) := hd.div hLc hs
      have hcont' : ContinuousAt (fun t : ℝ =>
          logDeriv (DirichletCharacter.LFunction chi3Dir226)
            ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) t₀ := by fun_prop
      exact hcont'.continuousWithinAt
    -- interval integrability
    have hInt1 : IntervalIntegrable (fun t : ℝ =>
        ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)‖) MeasureTheory.volume (-T) T :=
      hcont1.norm.intervalIntegrable _ _
    have hInt2 : IntervalIntegrable (fun t : ℝ =>
        ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        MeasureTheory.volume (-T) T := hcont2.norm.intervalIntegrable
    have hInt3 : IntervalIntegrable (fun t : ℝ =>
        ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) MeasureTheory.volume (-T) T :=
      hcont3.norm.intervalIntegrable
    have hIntH : IntervalIntegrable (fun t : ℝ =>
        ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) MeasureTheory.volume (-T) T := by
      have hsum : ContinuousOn (fun t : ℝ =>
          (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)
            + logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I))
            + logDeriv (DirichletCharacter.LFunction chi3Dir226)
                ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) (Set.uIcc (-T) T) :=
        ((hcont1.continuousOn.add hcont2).add hcont3)
      refine (hsum.norm.intervalIntegrable).congr ?_
      intro t ht
      have ht' : |t| ≤ T := by
        have h := ht
        rw [Set.uIoc_of_le (by linarith : (-T : ℝ) ≤ T)] at h
        exact abs_le.mpr ⟨le_of_lt h.1, h.2⟩
      simp only [hdec t ht']
    -- pointwise bound and integration
    have hmono : (∫ t in (-T)..T,
          ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
            ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ ∫ t in (-T)..T,
            (‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)‖
              + ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
              + ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
                  ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) := by
      apply intervalIntegral.integral_mono_on (by linarith : (-T) ≤ T) hIntH
        ((hInt1.add hInt2).add hInt3)
      intro t ht
      rw [hdec t (abs_le.mpr ⟨ht.1, ht.2⟩)]
      have h1 := norm_add_le (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)
        + logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I))
        (logDeriv (DirichletCharacter.LFunction chi3Dir226)
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I))
      have h2 := norm_add_le (1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1))
        (logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I))
      linarith
    have hsplit : (∫ t in (-T)..T,
          (‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)‖
            + ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
            + ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
                ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖))
        = (∫ t in (-T)..T, ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)‖)
          + (∫ t in (-T)..T,
              ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
          + (∫ t in (-T)..T,
              ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
                ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) := by
      rw [intervalIntegral.integral_add (hInt1.add hInt2) hInt3,
        intervalIntegral.integral_add hInt1 hInt2]
    have hband : c / (4 * (Real.log (T + 2)) ^ 2) ≤ 1 - σ₀ := by
      have h := sub_le_sub_left hσupper 1
      rwa [show (1 : ℝ) - (1 - c / (4 * (Real.log (T + 2)) ^ 2))
        = c / (4 * (Real.log (T + 2)) ^ 2) from by ring] at h
    have hpole := integral_inv_norm_sub_one_le236 hc hT hband
    have hpole' : (∫ t in (-T)..T,
        ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)‖)
        ≤ (2 * Real.log (8 / c + 2) + 6) * T * (Real.log (T + 2)) ^ 2 := by
      simpa [one_div] using hpole
    have hζb := hIntζ σ₀ T hσhalf hσlower hσupper hσ1 hT
      (fun t ht => (hζL t ht).1) hsepζ
    have hχb := hIntχ σ₀ T hσhalf hσlower hσupper hσ1 hT
      (fun t ht => (hζL t ht).2) hsepχ
    calc (∫ t in (-T)..T,
          ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
            ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ ∫ t in (-T)..T,
            (‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)‖
              + ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
              + ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
                  ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) := hmono
      _ = (∫ t in (-T)..T, ‖1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)‖)
          + (∫ t in (-T)..T,
              ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
          + (∫ t in (-T)..T,
              ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
                ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) := hsplit
      _ ≤ (2 * Real.log (8 / c + 2) + 6) * T * (Real.log (T + 2)) ^ 2
          + Cf * T * (Real.log (T + 2)) ^ 2
          + Cg * T * (Real.log (T + 2)) ^ 2 := by linarith [hpole', hζb, hχb]
      _ = (Cf + Cg + (2 * Real.log (8 / c + 2) + 6)) * T
            * (Real.log (T + 2)) ^ 2 := by ring

/-! ## 7. The vertical edge in `X`-form (`T = (log X)^4`)

`KEdgeBound237` asks for the Perron edge integrals at `T = height199 X` and the
`c₀/log` abscissa.  The vertical `L¹` bound of §6 lives on the Perron band
`1 − c/(2 log²(T+2)) ≤ σ₀ ≤ 1 − c/(4 log²(T+2))`, whose lower edge is
`sigma199 c T = 1 − c/(2 log²(T+2))`.  The record below is the §6 bound at that
edge, written with the `X`-side `O(X/(log X)²)` of the height balance
`exists_height_mul_log_sq_le237`. -/

/-- **Height balance (Phase 237).** `T·log²(T+2) = O(X/(log X)²)` at
`T = height199 X = (log X)^4`. -/
theorem exists_height_mul_log_sq_le237 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop,
      height199 X * (Real.log (height199 X + 2)) ^ 2
        ≤ K * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  refine ⟨1, zero_le_one, ?_⟩
  have hLX : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend : Tendsto (fun L : ℝ => L ^ 14 * Real.exp (-L)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 14
  have hev14 : ∀ᶠ X : ℕ in atTop,
      (Real.log (X : ℝ)) ^ 14 * Real.exp (-(Real.log (X : ℝ))) ≤ 1 / 9 :=
    hLX.eventually (htend.eventually (eventually_le_nhds (by norm_num)))
  have hev1 : ∀ᶠ X : ℕ in atTop, 1 ≤ Real.log (X : ℝ) :=
    hLX.eventually (eventually_ge_atTop 1)
  have hev3 : ∀ᶠ X : ℕ in atTop, 3 ≤ X := eventually_ge_atTop 3
  filter_upwards [hev14, hev1, hev3] with X h14 h1 hX3
  set L : ℝ := Real.log (X : ℝ) with hLdef
  have hLpos : 0 < L := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have hexp : Real.exp L = (X : ℝ) := by
      rw [hLdef, Real.exp_log (Nat.cast_pos.mpr (by omega : 0 < X))]
    have hpos := Real.exp_pos L
    rwa [hexp] at hpos
  have hexp : Real.exp (-L) = (X : ℝ)⁻¹ := by
    rw [Real.exp_neg, hLdef, Real.exp_log hXpos]
  rw [hexp] at h14
  have h14' : L ^ 14 ≤ (X : ℝ) / 9 := by
    have h9 : L ^ 14 / (X : ℝ) ≤ (1 : ℝ) / 9 := by
      rw [div_eq_mul_inv]
      exact h14
    rw [div_le_iff₀ hXpos] at h9
    linarith
  have hT : height199 X = L ^ 4 := by rw [height199, ← hLdef]
  have hlogT : Real.log (height199 X + 2) ≤ 3 * L ^ 4 := by
    have hpos : (0 : ℝ) < L ^ 4 + 2 := by positivity
    have hle : Real.log (L ^ 4 + 2) ≤ L ^ 4 + 2 := by
      have h := Real.log_le_sub_one_of_pos hpos
      linarith
    rw [hT]
    have h1' : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ h1
    nlinarith [hle, h1', pow_pos hLpos 4]
  have hlogT0 : 0 ≤ Real.log (height199 X + 2) := by
    apply Real.log_nonneg
    rw [hT]
    nlinarith [pow_pos hLpos 4]
  have hsq : (Real.log (height199 X + 2)) ^ 2 ≤ 9 * L ^ 8 := by
    calc (Real.log (height199 X + 2)) ^ 2 ≤ (3 * L ^ 4) ^ 2 :=
          pow_le_pow_left₀ hlogT0 hlogT 2
      _ = 9 * L ^ 8 := by ring
  have hTL : height199 X * (Real.log (height199 X + 2)) ^ 2 ≤ 9 * L ^ 12 := by
    rw [hT]
    calc L ^ 4 * (Real.log (L ^ 4 + 2)) ^ 2
        ≤ L ^ 4 * (9 * L ^ 8) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 9 * L ^ 12 := by ring
  have hL2pos : 0 < L ^ 2 := by positivity
  calc height199 X * (Real.log (height199 X + 2)) ^ 2 ≤ 9 * L ^ 12 := hTL
    _ ≤ (X : ℝ) / L ^ 2 := by
        rw [le_div_iff₀ hL2pos]
        have h : 9 * L ^ 12 * L ^ 2 = 9 * L ^ 14 := by ring
        rw [h]
        linarith
    _ = 1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by rw [hLdef]; ring

/-- **The vertical edge bound in `X`-form (Phase 237).** There are `Cv ≥ 0` and
`c > 0` (the common abscissa constant) with the combined zero-free region for
`ζ` and `L(χ₃)`, such that for every counting package of `ℚ(ω)` and all large
`X`, at `T = height199 X = (log X)^4` and
`σ₀ = sigma199 c T = 1 − c/(2 log²(T+2))`, the vertical `L¹` integral of `H'/H`
(`H = zetaExtension K₃ κ`) is `O(X/(log X)²)`, provided the two separation
conditions and the zero-free segment for `H` hold.  This is
`exists_verticalLogDerivBound_combined237` at the band abscissa `sigma199`,
combined with the height balance. -/
theorem verticalEdgeBound237 :
    ∃ Cv c : ℝ, 0 < c ∧ 0 ≤ Cv ∧
      (∀ s : ℂ, 2 ≤ |s.im| →
        1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re →
        riemannZeta s ≠ 0 ∧ DirichletCharacter.LFunction chi3Dir226 s ≠ 0) ∧
      (∀ (κ θ C : ℝ), θ < 1 → 0 ≤ κ → 0 ≤ C →
        (∀ x : ℝ, 1 ≤ x →
          |(idealSummatory (CyclotomicField 3 ℚ) x) - κ * x| ≤ C * x ^ θ) →
        ∀ᶠ X : ℕ in atTop,
          StripSeparation236 c (sigma199 c (height199 X)) (height199 X) →
          ChiStripSeparation237 c (sigma199 c (height199 X)) (height199 X) →
          (∀ t : ℝ, |t| ≤ height199 X →
            zetaExtension (CyclotomicField 3 ℚ) κ
              (((sigma199 c (height199 X) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0) →
          (∫ t in (-(height199 X))..height199 X,
            ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
              (((sigma199 c (height199 X) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
          ≤ Cv * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
  obtain ⟨Cv0, c, hc, hCv0, hZFR, hvert⟩ :=
    exists_verticalLogDerivBound_combined237
  obtain ⟨K, hK, hKev⟩ := exists_height_mul_log_sq_le237
  refine ⟨Cv0 * K, c, hc, by positivity, hZFR, ?_⟩
  intro κ θ C hθ hκ hC hbound
  have hLX : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogLX : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hLX
  set A : ℝ := Real.sqrt c + Real.sqrt (c / (2 * (1 - θ))) + 2 with hAdef
  have hA2 : 2 ≤ A := by
    have h1 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.sqrt (c / (2 * (1 - θ))) := Real.sqrt_nonneg _
    rw [hAdef]
    linarith
  have h1θ : 0 < 1 - θ := by linarith
  have hevA : ∀ᶠ X : ℕ in atTop, A ≤ Real.log (Real.log (X : ℝ)) :=
    hlogLX.eventually (eventually_ge_atTop A)
  have hevL : ∀ᶠ X : ℕ in atTop, 2 ≤ Real.log (X : ℝ) :=
    hLX.eventually (eventually_ge_atTop 2)
  filter_upwards [hKev, hevA, hevL] with X hK hAlog hL2
  intro hsepζ hsepχ hH
  set L : ℝ := Real.log (X : ℝ) with hLdef
  have hL2' : 2 ≤ L := hL2
  have hLpos : 0 < L := by linarith
  have hlogL : A ≤ Real.log L := hAlog
  have hT : height199 X = L ^ 4 := by rw [height199, ← hLdef]
  have hT3 : 3 ≤ height199 X := by
    rw [hT]
    have h16 : (16 : ℝ) ≤ L ^ 4 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2' 4
      norm_num at h
      linarith
    linarith
  have hlogT : 4 * A ≤ Real.log (height199 X + 2) := by
    have h1 : Real.log (L ^ 4) ≤ Real.log (L ^ 4 + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (L ^ 4) = 4 * Real.log L := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [hT]
    rw [h2] at h1
    linarith
  have hlogTpos : 0 < Real.log (height199 X + 2) := by linarith
  have hLTsq : (4 * A) ^ 2 ≤ (Real.log (height199 X + 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hlogT 2
  have hσeq : sigma199 c (height199 X)
      = 1 - c / (2 * (Real.log (height199 X + 2)) ^ 2) := by
    rw [sigma199, delta199]
  have hσhalf : 1 / 2 ≤ sigma199 c (height199 X) := by
    rw [hσeq]
    have hcAsq : c ≤ (4 * A) ^ 2 := by
      have hsqrt : Real.sqrt c ≤ A := by
        rw [hAdef]
        linarith [Real.sqrt_nonneg (c / (2 * (1 - θ)))]
      nlinarith [Real.sq_sqrt hc.le, Real.sqrt_nonneg c, hA2]
    have hcsq : c ≤ (Real.log (height199 X + 2)) ^ 2 := le_trans hcAsq hLTsq
    have hdiv : c / (2 * (Real.log (height199 X + 2)) ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hσupper : sigma199 c (height199 X)
      ≤ 1 - c / (4 * (Real.log (height199 X + 2)) ^ 2) := by
    rw [hσeq]
    have h : c / (4 * (Real.log (height199 X + 2)) ^ 2)
        ≤ c / (2 * (Real.log (height199 X + 2)) ^ 2) :=
      div_le_div_of_nonneg_left hc.le (by positivity) (by nlinarith)
    linarith
  have hσ1 : sigma199 c (height199 X) < 1 := by
    rw [hσeq]
    have hpos : 0 < c / (2 * (Real.log (height199 X + 2)) ^ 2) :=
      div_pos hc (by positivity)
    linarith
  have hθσ : θ < sigma199 c (height199 X) := by
    rw [hσeq]
    have hsq : c / (2 * (1 - θ)) < (4 * A) ^ 2 := by
      have hAs : Real.sqrt (c / (2 * (1 - θ))) ≤ A := by
        rw [hAdef]
        linarith [Real.sqrt_nonneg c]
      have hAsq : (Real.sqrt (c / (2 * (1 - θ)))) ^ 2 ≤ A ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hAs 2
      have hs := Real.sq_sqrt (show 0 ≤ c / (2 * (1 - θ)) by positivity)
      nlinarith
    have hsq' : c / (2 * (1 - θ)) < (Real.log (height199 X + 2)) ^ 2 :=
      lt_of_lt_of_le hsq hLTsq
    have hdiv : c / (2 * (Real.log (height199 X + 2)) ^ 2) < 1 - θ := by
      rw [div_lt_iff₀ (by positivity)]
      have h := mul_lt_mul_of_pos_left hsq' (by linarith : (0 : ℝ) < 2 * (1 - θ))
      rw [mul_div_cancel₀ c (by linarith : 2 * (1 - θ) ≠ 0)] at h
      nlinarith [h]
    linarith
  have hmain := hvert κ θ C hθ hκ hC hbound
    (sigma199 c (height199 X)) (height199 X)
    hσhalf (le_of_eq hσeq.symm) hσupper hσ1 hT3 hθσ hH hsepζ hsepχ
  calc (∫ t in (-(height199 X))..height199 X,
        ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
          (((sigma199 c (height199 X) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ Cv0 * height199 X * (Real.log (height199 X + 2)) ^ 2 := hmain
    _ = Cv0 * (height199 X * (Real.log (height199 X + 2)) ^ 2) := by ring
    _ ≤ Cv0 * (K * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hK hCv0
    _ = Cv0 * K * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

end

end ProofGen.Erdos479
