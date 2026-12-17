module

public import ProofGen.Erdos479.Phase184IsolationRepair
public import ProofGen.Erdos479.Phase183ZeroPrincipal

/-!
# Erdős 479: Phase 185 (Wall-1) — sharp-width assembly from the Phase 184 near principal part

## Goal

`SharpWidth173 c'` for some `c' > 0` from the three named inputs
`LocalZeroCountHyp184`, `LeftLogDerivHyp182 c K`, `ReLogDerivBound183 B`.

## Outcome: tier C. The two obstructions are exact.

Phase 184 (`exists_zeroPrincipalPartNear182_of_localZeroCount184`) supplies the principal
part at a zero `ρ` with

* `log²` error `K'·log²(|Im ρ|+2)` (the constant `K' = 4K` is fixed), and
* radius `r` equal to the minimum of eight terms, one of which is `(1 - Re ρ)/4`.

Two exact obstructions stop the Phase 177/183 3-4-1 assembly from consuming it.

1. **Strip cap** (`near185_only_inside_strip`). Since `r ≤ (1 - Re ρ)/4`, any point
   `z = σ + i·Im ρ` with `σ - Re ρ ≤ r/2` satisfies `σ ≤ (7·Re ρ + 1)/8 < 1`. The
   assembly (`additive_three_four_one`) needs the principal part at `σ = 1 + δ/log`,
   where `σ - Re ρ ≥ 1 - Re ρ > r/2`; the radius can never be large enough there.
   The cap is a term of the Phase 184 minimum, not an artefact of this file.

2. **Quadratic error** (`quadratic_error_defeats_sharp185`). The assembly compares
   `δ·(4K'L² + BL + 3C₁)` with `(3/7)·L`, `L = log(|Im|+2)`; for every fixed `δ > 0`
   the quadratic term wins at large `L`, so no fixed width constant survives.

## What is delivered

* `exists_zeroPrincipalPart185_capped`: the Phase 184 principal part at a radius capped
  by the strip boundary, `r ≤ (1 - Re ρ)/4`.
* `near185_only_inside_strip` (and `near185_not_at_sigma`): obstruction 1.
* `quadratic_error_defeats_sharp185`: obstruction 2.
* `PrincipalPartAt185 K`: the exact restricted quantifier the 3-4-1 assembly consumes
  (only `σ - 1 ≤ 1/(2·log(|t|+2))`, which contains the Phase 177 choice
  `σ = 1 + delta177/log` because `delta177 ≤ 1/2`), with *linear* error.
* `principalPartAt185_of_177`: `ZeroPrincipalPartHyp177 K` gives it.
* `exists_sharpWidth185_of_principalPart185`: `PrincipalPartAt185 K` together with
  `ReLogDerivBound183 B` gives `∃ c₂ > 0, SharpWidth173 c₂` (the Phase 183 assembly
  re-run at the restricted quantifier).

So the assembly itself is complete at the exact quantifier
(`PrincipalPartAt185`), and the missing step is exactly
`the three inputs ⟹ PrincipalPartAt185 K`, which obstructions 1 and 2 block for the
Phase 184 principal part. `SharpWidth173` is **not** obtained from the three inputs here.

No `sorry`/`admit`/`native_decide`/`axiom` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset

open scoped Topology

noncomputable section

/-! ## 1. The principal part from the inputs, with the strip-boundary cap -/

/-- `ZeroPrincipalPartNear182` is monotone in the radius: a smaller radius only
quantifies over fewer points `z`. -/
theorem zeroPrincipalPartNear182_mono {K r r' : ℝ} {ρ : ℂ}
    (h : ZeroPrincipalPartNear182 K ρ r) (hr : r' ≤ r) :
    ZeroPrincipalPartNear182 K ρ r' := by
  intro z hz hre hd
  exact h z hz hre (hd.trans (by linarith))

/-- **Principal part from the three inputs, radius capped by the strip boundary.**
`LocalZeroCountHyp184` and `LeftLogDerivHyp182 c K` give `K' ≥ 0` such that every
zero `ρ` of `ζ` in the critical strip with `|Im ρ| > 2` and `Re ρ > 1/2 - c` has a
radius `r > 0` with

* `r ≤ (1 - Re ρ)/4` (the strip-boundary cap, a term of the Phase 184 minimum), and
* `ZeroPrincipalPartNear182 K' ρ r`, i.e.
  `Re(ζ'/ζ)(z) ≥ 1/(z.re - ρ.re) - K'·log²(|Im ρ|+2)` for `z.im = ρ.im`,
  `ρ.re < z.re`, `z.re - ρ.re ≤ r/2`.

The cap is obtained by shrinking Phase 184's radius to `min r ((1 - Re ρ)/4)`; the
near principal part is monotone in the radius. -/
theorem exists_zeroPrincipalPart185_capped (hcount : LocalZeroCountHyp184) {c K : ℝ}
    (hleft : LeftLogDerivHyp182 c K) (hK : 0 ≤ K) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (ρ : ℂ),
      riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 2 < |ρ.im| → 1 / 2 - c < ρ.re →
      ∃ r : ℝ, 0 < r ∧ r ≤ (1 - ρ.re) / 4 ∧ ZeroPrincipalPartNear182 K' ρ r := by
  obtain ⟨K', hK', h⟩ :=
    exists_zeroPrincipalPartNear182_of_localZeroCount184 hcount hleft hK
  refine ⟨K', hK', fun ρ hρ h0 h1 him hlo => ?_⟩
  obtain ⟨r, hr0, -, hnear⟩ := h ρ hρ h0 h1 him hlo
  have hpos : 0 < (1 - ρ.re) / 4 := by linarith
  exact ⟨min r ((1 - ρ.re) / 4), lt_min hr0 hpos, min_le_right _ _,
    zeroPrincipalPartNear182_mono hnear (min_le_left _ _)⟩

/-- **Obstruction 1 (strip cap).** If the radius is capped by `(1 - Re ρ)/4` (as in
`exists_zeroPrincipalPart185_capped`), then every point at which the near principal
part is available has real part `< 1`:

`z.re ≤ (7·ρ.re + 1)/8 < 1` whenever `ρ.re < z.re` and `z.re - ρ.re ≤ r/2`
(in particular at the height `z.im = ρ.im` of `ρ`; the hypothesis `Re ρ < 1` is not
even needed: for `Re ρ ≥ 1` the cap is `≤ 0` and there is no such `z`).

The 3-4-1 assembly needs the principal part at `σ = 1 + δ/log > 1`, so it can never be
supplied by this principal part. -/
theorem near185_only_inside_strip {r : ℝ} {ρ z : ℂ}
    (hr : r ≤ (1 - ρ.re) / 4)
    (hzre : ρ.re < z.re) (hzd : z.re - ρ.re ≤ r / 2) : z.re < 1 := by
  by_contra h
  push Not at h
  have h1 : z.re - ρ.re ≤ (1 - ρ.re) / 8 := by linarith
  nlinarith

/-- Contrapositive form of `near185_only_inside_strip`: at any point with
`1 ≤ z.re` the principal part is unavailable, `r/2 < z.re - ρ.re`. -/
theorem near185_not_at_sigma {r : ℝ} {ρ z : ℂ}
    (hr : r ≤ (1 - ρ.re) / 4)
    (hzre : ρ.re < z.re) (h1 : 1 ≤ z.re) : r / 2 < z.re - ρ.re := by
  by_contra hle
  push Not at hle
  have hlt := near185_only_inside_strip hr hzre hle
  linarith

/-! ## 2. The quadratic error cannot be absorbed by a fixed width -/

/-- **Obstruction 2 (quadratic error).** For every `K' > 0`, `δ > 0`, `B`, `C₁ ≥ 0`
there is a height parameter `L ≥ 1` at which the 3-4-1 comparison fails to give a
contradiction:

`(3/7)·L ≤ δ·(4K'L² + BL + 3C₁)`.

Indeed the quadratic term `4K'δL²` eventually dominates the linear left side. In the
assembly the inequality above is *derived* from the principal part, while a
contradiction needs its negation; a `log²` error therefore leaves only a bounded
range of heights in which a fixed `δ` can work. -/
theorem quadratic_error_defeats_sharp185 {K' δ B C₁ : ℝ} (hK' : 0 < K') (hδ : 0 < δ)
    (hB : 0 ≤ B) (hC₁ : 0 ≤ C₁) :
    ∃ L : ℝ, 1 ≤ L ∧ (3 / 7) * L ≤ δ * (4 * K' * L ^ 2 + B * L + 3 * C₁) := by
  have hpos : (0 : ℝ) < 4 * K' * δ := by positivity
  refine ⟨max 1 ((3 / 7 + B * δ + 3 * C₁ * δ) / (4 * K' * δ)), le_max_left _ _, ?_⟩
  set L : ℝ := max 1 ((3 / 7 + B * δ + 3 * C₁ * δ) / (4 * K' * δ)) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLq : (3 / 7 + B * δ + 3 * C₁ * δ) / (4 * K' * δ) ≤ L := le_max_right _ _
  have hkey : 3 / 7 + B * δ + 3 * C₁ * δ ≤ (4 * K' * δ) * L := by
    have hq : (4 * K' * δ) * ((3 / 7 + B * δ + 3 * C₁ * δ) / (4 * K' * δ))
        = 3 / 7 + B * δ + 3 * C₁ * δ := mul_div_cancel₀ _ (ne_of_gt hpos)
    rw [← hq]
    exact mul_le_mul_of_nonneg_left hLq hpos.le
  have hstep : (3 / 7 + B * δ + 3 * C₁ * δ) * L ≤ ((4 * K' * δ) * L) * L :=
    mul_le_mul_of_nonneg_right hkey (by linarith : (0 : ℝ) ≤ L)
  have hBδ : 0 ≤ B * δ := mul_nonneg hB hδ.le
  have hCδ : 0 ≤ 3 * C₁ * δ := mul_nonneg (by linarith) hδ.le
  have hCδL : 3 * C₁ * δ ≤ 3 * C₁ * δ * L := by
    have := mul_le_mul_of_nonneg_left hL1 hCδ
    linarith
  nlinarith [hstep, hCδL, hBδ, hCδ]

/-! ## 3. The exact restricted quantifier consumed by the 3-4-1 assembly -/

/-- **The restricted principal-part input the assembly consumes.** Near a zero
`β + it` of `ζ` with `|t| ≥ 2`, the principal part is needed only at `σ` with
`σ - 1 ≤ 1/(2·log(|t|+2))`: this is the range used by the Phase 177/183 assembly at
`σ = 1 + δ/log`, since `δ = delta177 C₁ K B ≤ 1/2`. The error is linear in
`log(|t|+2)`.

This is `ZeroPrincipalPartHyp177` with the `σ`-quantifier restricted to the single
range the assembly uses. It is the exact interface that the Phase 184 near principal
part would have to supply; obstructions 1 and 2 show it does not. -/
def PrincipalPartAt185 (K : ℝ) : Prop :=
  ∀ (β t σ : ℝ), 2 ≤ |t| →
    riemannZeta ((β : ℂ) + Complex.I * (t : ℂ)) = 0 → β < 1 → β < σ → σ ≤ 2 →
    σ - 1 ≤ 1 / (2 * Real.log (|t| + 2)) →
    (deriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))
      / riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))).re
      ≥ 1 / (σ - β) - K * Real.log (|t| + 2)

/-- Phase 177's full principal-part input gives the restricted one. -/
theorem principalPartAt185_of_177 {K : ℝ} (h : ZeroPrincipalPartHyp177 K) :
    PrincipalPartAt185 K :=
  fun β t σ ht hz hβ hβσ hσ2 _ => h β t σ ht hz hβ hβσ hσ2

/-- **Sharp width from the restricted principal part and the third-slot bound**
(the Phase 183 assembly re-run at `PrincipalPartAt185`). Assume

* `PrincipalPartAt185 K`,
* `ReLogDerivBound183 B`,
* the unconditional `σ`-term bound with constant `C₁` (`exists_neg_logDeriv_zeta_le`).

Then `ζ(s) ≠ 0` for `|Im s| ≥ 2` and
`Re s ≥ 1 - delta177 C₁ K B / (6·log(|Im s|+2))`. -/
theorem riemannZeta_ne_zero_of_principalPartAt185
    {B K C₁ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁)
    (hZ : PrincipalPartAt185 K) (hRT : ReLogDerivBound183 B)
    (hClog : ∀ σ : ℝ, 1 < σ → σ ≤ 3 / 2 →
      (-(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ))).re ≤ 1 / (σ - 1) + C₁)
    {s : ℂ} (ht : 2 ≤ |s.im|)
    (hreg : 1 - delta177 C₁ K B / 6 / Real.log (|s.im| + 2) ≤ s.re) :
    riemannZeta s ≠ 0 := by
  rcases lt_or_ge s.re 1 with hlt | hge
  · intro hz
    set β : ℝ := s.re with hβdef
    set t : ℝ := s.im with htdef
    set L : ℝ := Real.log (|t| + 2) with hLdef
    have hβlt : β < 1 := by rw [hβdef]; exact hlt
    have ht' : 2 ≤ |t| := by rw [htdef]; exact ht
    have hL1 : 1 < L := by
      rw [hLdef]
      rw [Real.lt_log_iff_exp_lt (by linarith [ht'] : (0 : ℝ) < |t| + 2)]
      have h1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
      linarith
    have hLpos : (0 : ℝ) < L := by linarith
    set δ : ℝ := delta177 C₁ K B with hδdef
    have hδpos : 0 < δ := delta177_pos hC₁ hK hB
    have hδhalf : δ ≤ 1 / 2 := delta177_le_half C₁ K B
    have hδ27 : (3 * C₁ + 4 * K + 2 * B) * δ < 3 / 7 := delta177_mul_lt hC₁ hK hB
    set σ : ℝ := 1 + δ / L with hσdef
    have hσ1 : 1 < σ := by
      have : 0 < δ / L := div_pos hδpos hLpos
      rw [hσdef]; linarith
    have hσ32 : σ ≤ 3 / 2 := by
      have hdiv : δ / L ≤ 1 / 2 := by
        rw [div_le_iff₀ hLpos]
        nlinarith [hδhalf, hL1.le]
      rw [hσdef]; linarith
    have hσ2 : σ ≤ 2 := by linarith
    have hη : 0 ≤ 1 - β := by linarith
    have hreg' : 1 - δ / (6 * L) ≤ β := by
      have e : δ / 6 / Real.log (|s.im| + 2) = δ / (6 * L) := by
        rw [hLdef, htdef]
        field_simp
      rw [hδdef] at hreg
      rwa [e] at hreg
    have hηsmall : 1 - β ≤ δ / (6 * L) := by linarith
    have hδ₁ : 0 ≤ (1 - β) * L := mul_nonneg hη hLpos.le
    have h6 : 6 * ((1 - β) * L) ≤ δ := by
      have h := mul_le_mul_of_nonneg_right hηsmall hLpos.le
      have e : δ / (6 * L) * L = δ / 6 := by field_simp
      rw [e] at h
      nlinarith
    have hs_eq : s = (β : ℂ) + Complex.I * (t : ℂ) := by
      rw [hβdef, htdef, mul_comm Complex.I (((s.im : ℝ)) : ℂ)]
      exact (Complex.re_add_im s).symm
    have hzβ : riemannZeta ((β : ℂ) + Complex.I * (t : ℂ)) = 0 := by
      rw [← hs_eq]; exact hz
    have hβσ : β < σ := by rw [hσdef]; linarith
    have hadd := additive_three_four_one hσ1 t
    have hA' : (-(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ))).re
        ≤ 1 / (σ - 1) + C₁ := hClog σ hσ1 hσ32
    have hσm1 : σ - 1 = δ / L := by rw [hσdef]; ring
    have hB' : (-(deriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))
          / riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)))).re
        ≤ -(1 / (σ - β)) + K * L := by
      have hZ' := hZ β t σ ht' hzβ hβlt hβσ hσ2 (by
        rw [hσm1, ← hLdef]
        have h2 : δ / L ≤ (1 / 2) / L := by gcongr
        have h3 : (1 : ℝ) / 2 / L = 1 / (2 * L) := by ring
        linarith)
      rw [← hLdef] at hZ'
      have h1 : -(deriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))
          / riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))).re
          ≤ -(1 / (σ - β) - K * L) := by linarith
      have h2 : -(1 / (σ - β) - K * L) = -(1 / (σ - β)) + K * L := by ring
      rw [Complex.neg_re]
      linarith
    have hC' : (-(deriv riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))
          / riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ)))).re ≤ B * L := by
      have h := hRT σ t hσ1 hσ2 ht'
      rwa [← hLdef] at h
    have hcomb : 4 * (1 / (σ - β)) ≤ 3 * (1 / (σ - 1) + C₁)
        + 4 * (K * L) + B * L := by
      nlinarith [hadd, hA', hB', hC']
    have hσmβ : σ - β = (δ + (1 - β) * L) / L := by
      rw [hσdef]; field_simp; ring
    have hCL : (3 * C₁ + 4 * K * L + B * L) * δ < (3 / 7) * L := by
      have h1 : (3 * C₁ + 4 * K * L + B * L) * δ
          ≤ ((3 * C₁ + 4 * K + 2 * B) * δ) * L := by
        nlinarith [hL1.le, mul_nonneg hC₁ hδpos.le, mul_nonneg hK hδpos.le,
          mul_nonneg hB hδpos.le]
      have h2 : ((3 * C₁ + 4 * K + 2 * B) * δ) * L < (3 / 7) * L :=
        mul_lt_mul_of_pos_right hδ27 hLpos
      linarith
    have hfinal : 4 * L / (δ + (1 - β) * L)
        ≤ 3 * L / δ + (3 * C₁ + 4 * K * L + B * L) := by
      have h2 : 4 * (1 / (σ - β))
          ≤ 3 * (1 / (σ - 1)) + (3 * C₁ + 4 * K * L + B * L) := by
        linarith [hcomb]
      rw [hσm1, hσmβ] at h2
      have e1 : (1 : ℝ) / ((δ + (1 - β) * L) / L) = L / (δ + (1 - β) * L) := by
        field_simp
      have e2 : (1 : ℝ) / (δ / L) = L / δ := by field_simp
      rw [e1, e2] at h2
      calc 4 * L / (δ + (1 - β) * L) = 4 * (L / (δ + (1 - β) * L)) := by ring
        _ ≤ 3 * (L / δ) + (3 * C₁ + 4 * K * L + B * L) := h2
        _ = 3 * L / δ + (3 * C₁ + 4 * K * L + B * L) := by ring
    exact four_div_lt_three_div_add hδpos hδ₁ h6 hL1.le hCL hfinal
  · exact riemannZeta_ne_zero_of_one_le_re hge

/-- **Sharp width from `PrincipalPartAt185`** (tier B interface, conditional input):
with `ReLogDerivBound183 B` and the restricted principal part, there is `c₂ > 0` with
the exact Phase 178 quantifiers `SharpWidth173 c₂`. -/
theorem exists_sharpWidth185_of_principalPart185 {K B : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hRT : ReLogDerivBound183 B) (hZ : PrincipalPartAt185 K) :
    ∃ c2 : ℝ, 0 < c2 ∧ SharpWidth173 c2 := by
  obtain ⟨C₁, hC₁, hClog⟩ := exists_neg_logDeriv_zeta_le
  have hδpos : 0 < delta177 C₁ K B := delta177_pos hC₁ hK hB
  refine ⟨delta177 C₁ K B / 6, div_pos hδpos (by norm_num), div_pos hδpos (by norm_num), ?_⟩
  intro s ht hreg
  exact riemannZeta_ne_zero_of_principalPartAt185 hB hK hC₁ hZ hRT hClog ht hreg

end

end ProofGen.Erdos479

