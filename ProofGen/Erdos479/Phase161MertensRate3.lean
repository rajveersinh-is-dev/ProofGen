module

public import ProofGen.Erdos479.Phase160StripLower

/-!
# Erdős Problem 479: Phase 161 — Mertens rate v3 under `PerronHyp157` + small-|Im| piece

**Gate outcome (read first). Tier (B).** Phase 160 discharged
`ZetaInvBoundHyp160 Cd2 K 4` for `|Im s| ≥ 2` with
`K = 96000·Cd2³` (reproved below as `zetaInvBoundHyp160_proved_four`
with the exponent `4` explicit, since Phase 160's existential form
hides the value of `A'`). This file mirrors Phase 159's assembly
(`mertensReal_abs_le_contourErr159`) and balance
(`exists_contourErr159_le_div_log_rpow`) with the Phase 160
polynomial bound, using

`KT161 K K0 T = max K0 (K·(T+2)^{15/32}·(4+log(T+2))⁴)`,

the `K0` branch covering the compact piece `|Im s| < 2`. At
`T = (log N)^{4/3}` one has `KT161 ≲ (log N)^{3/4}`
(`KT161_le`: `(T+2)^{15/32} ≲ T^{15/32} = (log N)^{5/8}`, the log
factor contributing `(log N)^{4/75}`), so
`T·KT161·(log N)^{1/3} ≲ (log N)^{29/12} ≤ (log N)³ ≲ (δ·log N)^{90}`
with `δ·log N ≳ (log N)^{1/30}` (Phase 159 `delta159_mul_log_ge`),
and the vertical squeeze closes with power `90` in place of
Phase 159's `60`. Headline
`exists_mertensReal_abs_le_div_log_rpow_v2`: under
`ZetaInvBoundHyp160 Cd2 K 4` (discharged, see
`zetaInvBoundHyp160_proved_four`), the named
`SmallImInvBoundHyp160 Cd2 K0`, and `PerronHyp157 Cp`, there are
`C, N0` with `|mertensReal N| ≤ C·N/(log N)^{1/3}` for `N ≥ N0`.
No unconditional claim: `PerronHyp157` remains open.

**Small-|Im| piece: what resists (honest).** For `σ ≥ 1`,
`|Im s| < 2` the bound *is* discharged below
(`exists_smallImInvBound_of_one_le_re`): `G = riemannZeta₁` is
entire with `G(1) = 1`, `G(s) = (s-1)ζ(s)` for `s ≠ 1`
(Phase 155 `riemannZeta₁_eq_sub_one_mul`), `ζ(s) ≠ 0` for
`Re s ≥ 1` (Mathlib `riemannZeta_ne_zero_of_one_le_re`), so
`G ≠ 0` on the compact rectangle `[1,2]×[-2,2]`, `‖G‖` attains a
positive minimum `c` there, and
`‖invZeta s‖ = ‖s-1‖/‖G s‖ ≤ 4/c`. The sub-piece that resists is
exactly `σ ∈ [1 - width159 Cd2 t, 1)`, `|t| < 2` (left of the
line `Re = 1` at low height): no Mathlib or Phase 151–160 lemma
gives nonvanishing there (all zero-free results require
`|t| ≥ 2`; Mathlib's `riemannZeta_ne_zero_of_one_le_re` stops at
`Re = 1`), and the compactness constants available — a lower
bound `c₁ > 0` for `‖G‖` on `σ ≥ 1` and a derivative bound `CG`
for `G` on `[1/2,2]×[-2,2]` — are mutually unrelated
existentials, so the transfer `‖G(σ+it)‖ ≥ c₁ - CG·width`
cannot be closed without explicit values satisfying
`CG·width159 Cd2 t < c₁`. Hence
`SmallImInvBoundHyp160` is kept named (with the conjunct
`ζ(s) ≠ 0`, since a bound on `‖invZeta s‖` alone is vacuous at
a zero of `ζ`, where `invZeta = 0`, and the contour shift needs
nonvanishing). Tier (A) (rate under `PerronHyp157` only) is
therefore *not* achieved; tier (B) is.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology

/-- **Named hypothesis (small-`|Im|` piece):** for `|Im s| < 2`,
`1 - width159 Cd2 (Im s) ≤ Re s ≤ 2`, `ζ(s) ≠ 0` and
`‖invZeta s‖ ≤ K0`. See the header: the case `Re s ≥ 1` is
discharged in `exists_smallImInvBound_of_one_le_re`; the
sub-piece `Re s < 1`, `|Im s| < 2` is the named open input. -/
def SmallImInvBoundHyp160 (Cd2 K0 : ℝ) : Prop :=
  ∀ s : ℂ, |s.im| < 2 → 1 - width159 Cd2 s.im ≤ s.re → s.re ≤ 2 →
    riemannZeta s ≠ 0 ∧ ‖invZeta s‖ ≤ K0

/-- The Phase 161 uniform bound on the shifted contour at height
`T`: `max K0 (K·(T+2)^{15/32}·(4+log(T+2))⁴)`, the `K0` branch
for `|Im s| < 2` and the Phase 160 polynomial branch for
`2 ≤ |Im s| ≤ T`. -/
noncomputable def KT161 (K K0 T : ℝ) : ℝ :=
  max K0 (K * ((T + 2) ^ ((15 : ℝ) / 32)) * (4 + Real.log (T + 2)) ^ ((4 : ℝ)))

theorem KT161_nonneg {K K0 T : ℝ} (hK0 : 0 ≤ K0) : 0 ≤ KT161 K K0 T :=
  le_trans hK0 (le_max_left _ _)

theorem le_KT161_left {K K0 T : ℝ} : K0 ≤ KT161 K K0 T := le_max_left _ _

theorem le_KT161_right {K K0 T : ℝ} :
    K * ((T + 2) ^ ((15 : ℝ) / 32)) * (4 + Real.log (T + 2)) ^ ((4 : ℝ))
      ≤ KT161 K K0 T := le_max_right _ _

/-- **`ZetaInvBoundHyp160` with exponent `4` explicit** (Phase 160's
proof, with `A' = 4` retained): there are `Cd2 ≥ 1`, `K > 0` with
`ZetaInvBoundHyp160 Cd2 K 4`. -/
theorem zetaInvBoundHyp160_proved_four :
    ∃ Cd2 K : ℝ, 1 ≤ Cd2 ∧ 0 < K ∧ ZetaInvBoundHyp160 Cd2 K 4 := by
  obtain ⟨Cd2, hCd1, hderiv⟩ := exists_norm_deriv_riemannZeta_le_interp01_v2
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd1
  refine ⟨Cd2, 96000 * Cd2 ^ 3, hCd1,
    mul_pos (by norm_num) (pow_pos hCd2pos 3), fun s hs hlo hhi => ?_⟩
  obtain ⟨hzne, hinv⟩ := invZeta_norm_le_Q160 hCd1 hderiv hs hlo hhi
  refine ⟨hzne, hinv.trans ?_⟩
  have hQle := Q160_le hs
  have hcoeffnn : (0 : ℝ) ≤ 6000 * Cd2 ^ 3 :=
    mul_nonneg (by norm_num) (pow_nonneg hCd2pos.le 3)
  calc (6000 * Cd2 ^ 3) * Q160 s.im
      ≤ (6000 * Cd2 ^ 3)
        * (16 * ((|s.im| + 2) ^ ((15 : ℝ) / 32))
          * (4 + Real.log (|s.im| + 2)) ^ ((4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hQle hcoeffnn
    _ = 96000 * Cd2 ^ 3 * ((|s.im| + 2) ^ ((15 : ℝ) / 32))
        * (4 + Real.log (|s.im| + 2)) ^ ((4 : ℝ)) := by ring

/-- **Partial small-|Im| discharge for `Re s ≥ 1`:** there is
`K0 > 0` such that for `|Im s| < 2`, `1 ≤ Re s ≤ 2`, `ζ(s) ≠ 0`
(Mathlib `riemannZeta_ne_zero_of_one_le_re`) and
`‖invZeta s‖ ≤ K0`. Via `G = riemannZeta₁`: `G ≠ 0` on the
compact rectangle `[1,2]×[-2,2]` (at `s = 1`, `G(1) = 1`; else
`G(s) = (s-1)ζ(s)` with both factors nonzero), so `‖G‖ ≥ c > 0`
there, and `‖invZeta s‖ = ‖s-1‖/‖G s‖ ≤ 4/c` for `s ≠ 1`
(`‖s-1‖ ≤ |Im s| + 2 ≤ 4`, Phase 155 `norm_sub_one_le`), while
`invZeta 1 = 0`. The strip `Re s < 1`, `|Im s| < 2` is *not*
covered (see header). -/
theorem exists_smallImInvBound_of_one_le_re :
    ∃ K0 : ℝ, 0 < K0 ∧ ∀ s : ℂ, |s.im| < 2 → 1 ≤ s.re → s.re ≤ 2 →
      riemannZeta s ≠ 0 ∧ ‖invZeta s‖ ≤ K0 := by
  set R : Set ℂ := (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) + Complex.I * ((p.2 : ℝ) : ℂ))
    '' (Set.Icc 1 2 ×ˢ Set.Icc (-2) 2) with hRdef
  have hcont : Continuous (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)
      + Complex.I * ((p.2 : ℝ) : ℂ)) := by fun_prop
  have hK : IsCompact R := (isCompact_Icc.prod isCompact_Icc).image hcont
  have hmem : ∀ z ∈ R, 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 2 := by
    intro z hz
    obtain ⟨p, hp, hpz⟩ := hz
    have hre : z.re = p.1 := by rw [← hpz]; simp
    have him : z.im = p.2 := by rw [← hpz]; simp
    refine ⟨by rw [hre]; exact hp.1.1, by rw [hre]; exact hp.1.2, ?_⟩
    rw [him]
    exact abs_le.mpr ⟨hp.2.1, hp.2.2⟩
  have hmem_of : ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 2 → s ∈ R := by
    intro s h1 h2 him
    have hz_eq : s = ((s.re : ℝ) : ℂ) + Complex.I * ((s.im : ℝ) : ℂ) := by
      rw [mul_comm Complex.I (((s.im : ℝ)) : ℂ)]
      exact (Complex.re_add_im s).symm
    rw [hRdef]
    exact ⟨(s.re, s.im), ⟨⟨h1, h2⟩, ⟨(abs_le.mp him).1, (abs_le.mp him).2⟩⟩,
      hz_eq.symm⟩
  have hGcont : Continuous (fun z : ℂ => ‖riemannZeta₁ z‖) :=
    differentiable_riemannZeta₁.continuous.norm
  have hRne : R.Nonempty := by
    refine ⟨1, ?_⟩
    have h := hmem_of 1 (by norm_num) (by norm_num) (by simp)
    exact h
  obtain ⟨x, hxR, hxmin⟩ := hK.exists_isMinOn hRne hGcont.continuousOn
  have hxmem := hmem x hxR
  have hGxne : riemannZeta₁ x ≠ 0 := by
    by_cases hx1 : x = 1
    · rw [hx1, riemannZeta₁_one]; exact one_ne_zero
    · rw [riemannZeta₁_eq_sub_one_mul hx1]
      exact mul_ne_zero (sub_ne_zero.mpr hx1)
        (riemannZeta_ne_zero_of_one_le_re hxmem.1)
  set c : ℝ := ‖riemannZeta₁ x‖ with hcdef
  have hcpos : 0 < c := norm_pos_iff.mpr hGxne
  refine ⟨4 / c, div_pos (by norm_num) hcpos, fun s him h1 h2 => ?_⟩
  have hzne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1
  have hsR : s ∈ R := hmem_of s h1 h2 him.le
  have hcle : c ≤ ‖riemannZeta₁ s‖ := hxmin hsR
  refine ⟨hzne, ?_⟩
  by_cases hs1 : s = 1
  · subst hs1
    rw [invZeta_one, norm_zero]
    exact div_nonneg (by norm_num) hcpos.le
  · have hnorm1 : ‖s - 1‖ ≤ 4 := by
      have h := norm_sub_one_le h1 h2
      linarith [h, him.le]
    have hζn : ‖riemannZeta s‖ ≠ 0 := norm_ne_zero_iff.mpr hzne
    have hs1n : ‖s - 1‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      exact sub_ne_zero.mpr hs1
    have hGeq : ‖riemannZeta₁ s‖ = ‖s - 1‖ * ‖riemannZeta s‖ :=
      norm_riemannZeta₁_eq hs1
    have heq : ‖invZeta s‖ = ‖s - 1‖ / ‖riemannZeta₁ s‖ := by
      rw [invZeta_of_ne hs1, norm_inv, hGeq]
      field_simp
    rw [heq]
    exact div_le_div₀ (by norm_num : (0 : ℝ) ≤ 4) hnorm1 hcpos hcle

/-- **`KT161` bound at `T = L^{4/3}`:** for `0 ≤ K`, `0 ≤ K0`,
`L ≥ 8`, `KT161 K K0 (L^{4/3}) ≤ (K0 + 4·104⁴·K)·L^{3/4}`.
Indeed `(T+2)^{15/32} ≤ 2·L^{5/8}` and
`(4+log(T+2))⁴ ≤ 2·104⁴·L^{4/75}` (via
`four_add_log_le_mul_rpow` at `ε = 1/100`), giving exponent
`5/8 + 4/75 = 407/600 ≤ 3/4`; the `K0` branch is absorbed since
`L^{3/4} ≥ 1`. -/
theorem KT161_le {K K0 L : ℝ} (hK : 0 ≤ K) (hK0 : 0 ≤ K0) (hL : 8 ≤ L) :
    KT161 K K0 (L ^ ((4 : ℝ) / 3)) ≤ (K0 + K * 4 * 104 ^ 4) * L ^ ((3 : ℝ) / 4) := by
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  set T : ℝ := L ^ ((4 : ℝ) / 3) with hTdef
  have hTgeL : L ≤ T := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ ((4 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = T := rfl
  have hT8 : (8 : ℝ) ≤ T := by linarith [hL, hTgeL]
  have hTpos : (0 : ℝ) < T := by linarith
  have h2T : T + 2 ≤ 2 * T := by linarith
  have hL34ge1 : (1 : ℝ) ≤ L ^ ((3 : ℝ) / 4) :=
    Real.one_le_rpow hL1 (by norm_num)
  have hCnn : (0 : ℝ) ≤ K * 4 * 104 ^ 4 := by positivity
  have hK0le : K0 ≤ (K0 + K * 4 * 104 ^ 4) * L ^ ((3 : ℝ) / 4) := by
    calc K0 = K0 * 1 := (mul_one K0).symm
      _ ≤ K0 * L ^ ((3 : ℝ) / 4) := mul_le_mul_of_nonneg_left hL34ge1 hK0
      _ ≤ (K0 + K * 4 * 104 ^ 4) * L ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right (by linarith [hCnn])
            (Real.rpow_nonneg hLpos.le _)
  have h2le : (2 : ℝ) ^ ((15 : ℝ) / 32) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show (15 : ℝ) / 32 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  have hTeq1532 : T ^ ((15 : ℝ) / 32) = L ^ ((5 : ℝ) / 8) := by
    rw [hTdef, ← Real.rpow_mul hLpos.le]
    congr 1
    norm_num
  have hclaimA : (T + 2) ^ ((15 : ℝ) / 32) ≤ 2 * L ^ ((5 : ℝ) / 8) := by
    calc (T + 2) ^ ((15 : ℝ) / 32) ≤ (2 * T) ^ ((15 : ℝ) / 32) :=
          Real.rpow_le_rpow (by linarith) h2T (by norm_num)
      _ = (2 : ℝ) ^ ((15 : ℝ) / 32) * T ^ ((15 : ℝ) / 32) :=
          Real.mul_rpow (by norm_num) hTpos.le
      _ ≤ 2 * L ^ ((5 : ℝ) / 8) := by
          rw [hTeq1532]
          exact mul_le_mul h2le le_rfl (Real.rpow_nonneg hLpos.le _)
            (by norm_num)
  have hfact : 4 + Real.log (T + 2) ≤ 104 * (T + 2) ^ ((1 : ℝ) / 100) := by
    have h := four_add_log_le_mul_rpow (x := T + 2) (ε := (1 : ℝ) / 100)
      (by linarith) (by norm_num)
    have hinv100 : ((1 : ℝ) / 100)⁻¹ = 100 := by norm_num
    rw [hinv100] at h
    have heq : (4 : ℝ) + 100 = 104 := by norm_num
    rwa [heq] at h
  have hfactnn : (0 : ℝ) ≤ 4 + Real.log (T + 2) := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ T + 2 by linarith)
    linarith
  have hTeq25 : T ^ ((1 : ℝ) / 25) = L ^ ((4 : ℝ) / 75) := by
    rw [hTdef, ← Real.rpow_mul hLpos.le]
    congr 1
    norm_num
  have h2le25 : (2 : ℝ) ^ ((1 : ℝ) / 25) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show (1 : ℝ) / 25 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  have hclaimB : (4 + Real.log (T + 2)) ^ ((4 : ℝ))
      ≤ (104 ^ 4 * 2) * L ^ ((4 : ℝ) / 75) := by
    have h4eq : (4 + Real.log (T + 2)) ^ ((4 : ℝ))
        = (4 + Real.log (T + 2)) ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h4eq]
    calc (4 + Real.log (T + 2)) ^ 4
        ≤ (104 * (T + 2) ^ ((1 : ℝ) / 100)) ^ 4 :=
          pow_le_pow_left₀ hfactnn hfact 4
      _ = 104 ^ 4 * (T + 2) ^ ((1 : ℝ) / 25) := by
          rw [mul_pow]
          congr 1
          rw [← Real.rpow_natCast ((T + 2) ^ ((1 : ℝ) / 100)) 4,
            ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ T + 2)]
          congr 1
          norm_num
      _ ≤ 104 ^ 4 * (2 * T) ^ ((1 : ℝ) / 25) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by linarith) h2T (by norm_num)) (by positivity)
      _ = 104 ^ 4 * ((2 : ℝ) ^ ((1 : ℝ) / 25) * T ^ ((1 : ℝ) / 25)) := by
          rw [Real.mul_rpow (by norm_num) hTpos.le]
      _ ≤ (104 ^ 4 * 2) * L ^ ((4 : ℝ) / 75) := by
          rw [hTeq25]
          calc 104 ^ 4 * ((2 : ℝ) ^ ((1 : ℝ) / 25) * L ^ ((4 : ℝ) / 75))
              = (104 ^ 4 * (2 : ℝ) ^ ((1 : ℝ) / 25)) * L ^ ((4 : ℝ) / 75) := by
                ring
            _ ≤ (104 ^ 4 * 2) * L ^ ((4 : ℝ) / 75) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h2le25 (by positivity))
                  (Real.rpow_nonneg hLpos.le _)
  have hlogbase_nn : (0 : ℝ) ≤ (4 + Real.log (T + 2)) ^ ((4 : ℝ)) :=
    Real.rpow_nonneg hfactnn _
  have hXle : K * ((T + 2) ^ ((15 : ℝ) / 32)) * (4 + Real.log (T + 2)) ^ ((4 : ℝ))
      ≤ (K * 4 * 104 ^ 4) * L ^ ((3 : ℝ) / 4) := by
    have hrp : L ^ ((5 : ℝ) / 8) * L ^ ((4 : ℝ) / 75)
        = L ^ ((407 : ℝ) / 600) := by
      rw [← Real.rpow_add hLpos]
      congr 1
      norm_num
    calc K * ((T + 2) ^ ((15 : ℝ) / 32)) * (4 + Real.log (T + 2)) ^ ((4 : ℝ))
        ≤ (K * (2 * L ^ ((5 : ℝ) / 8))) * ((104 ^ 4 * 2) * L ^ ((4 : ℝ) / 75)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hclaimA hK) hclaimB hlogbase_nn
            (mul_nonneg hK (mul_nonneg (by norm_num)
              (Real.rpow_nonneg hLpos.le _)))
      _ = (K * 4 * 104 ^ 4) * L ^ ((407 : ℝ) / 600) := by
          calc (K * (2 * L ^ ((5 : ℝ) / 8))) * ((104 ^ 4 * 2) * L ^ ((4 : ℝ) / 75))
              = (K * 4 * 104 ^ 4) * (L ^ ((5 : ℝ) / 8) * L ^ ((4 : ℝ) / 75)) := by
                ring
            _ = (K * 4 * 104 ^ 4) * L ^ ((407 : ℝ) / 600) := by rw [hrp]
      _ ≤ (K * 4 * 104 ^ 4) * L ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hL1
              (show (407 : ℝ) / 600 ≤ 3 / 4 by norm_num)) hCnn
  have hXle2 : K * ((T + 2) ^ ((15 : ℝ) / 32))
        * (4 + Real.log (T + 2)) ^ ((4 : ℝ))
      ≤ (K0 + K * 4 * 104 ^ 4) * L ^ ((3 : ℝ) / 4) :=
    hXle.trans (mul_le_mul_of_nonneg_right (by linarith [hK0])
      (Real.rpow_nonneg hLpos.le _))
  rw [KT161]
  exact max_le_iff.mpr ⟨hK0le, hXle2⟩

/-- The explicit three-term error expression at height `T` with
the Phase 161 bound `KT161`: Perron truncation
`Cp·N·(1+log N)/T`, shifted vertical segment
`(1/2π)·2T·N^{1-δ(T)}·KT161/(1-δ(T))`, and the two horizontal
segments `(1/2π)·4·e·N·KT161/T`, where
`δ(T) = delta159 Cd2 T`. -/
noncomputable def contourErr161 (Cd2 K K0 Cp : ℝ) (N : ℕ) (T : ℝ) : ℝ :=
  Cp * (N : ℝ) * (1 + Real.log (N : ℝ)) / T
    + (2 * Real.pi)⁻¹ * ((2 * T)
        * ((N : ℝ) ^ (1 - delta159 Cd2 T) * (KT161 K K0 T)
          / (1 - delta159 Cd2 T))
        + 4 * (Real.exp 1 * (N : ℝ) * (KT161 K K0 T) / T))

/-- **Conditional contour-shift assembly v3:** under
`ZetaInvBoundHyp160 Cd2 K 4` (discharged for `|Im s| ≥ 2` by
Phase 160, see `zetaInvBoundHyp160_proved_four`),
`SmallImInvBoundHyp160 Cd2 K0` (named; covers `|Im s| < 2`), and
`PerronHyp157 Cp`, `|M(N)| ≤ contourErr161 Cd2 K K0 Cp N T` for
all `N ≥ 3`, `T ≥ 2`. Mirrors
`mertensReal_abs_le_contourErr159`: on the rectangle the bound
`‖invZeta s‖ ≤ KT161 K K0 T` comes from the `|Im s| ≥ 2` branch
(monotonicity in `|Im s| ≤ T`) or the `K0` branch of the max. -/
theorem mertensReal_abs_le_contourErr161 {Cd2 K K0 Cp : ℝ} (hCd2 : 1 ≤ Cd2)
    (hK : 0 < K) (hK0 : 0 ≤ K0) (_hCp : 0 ≤ Cp)
    (hζ : ZetaInvBoundHyp160 Cd2 K 4) (hsmall : SmallImInvBoundHyp160 Cd2 K0)
    (hP : PerronHyp157 Cp)
    {N : ℕ} (hN : 3 ≤ N) {T : ℝ} (hT : 2 ≤ T) :
    |mertensReal N| ≤ contourErr161 Cd2 K K0 Cp N T := by
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd2
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h3 : (0 : ℝ) < 3 := by norm_num
    have h3N : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith [hN3r]
  have hexp28 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.le_log_iff_exp_le hNpos).mpr (by linarith [hexp28, hN3r])
  have hlogNpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith [hlogN1]
  have hc1 : (1 : ℝ) < 1 + 1 / Real.log (N : ℝ) := by
    have h : (0 : ℝ) < 1 / Real.log (N : ℝ) := by positivity
    linarith
  have hc2 : 1 + 1 / Real.log (N : ℝ) ≤ 2 := by
    have h1log : (1 : ℝ) / Real.log (N : ℝ) ≤ 1 := by
      rw [div_le_one hlogNpos]
      exact hlogN1
    linarith
  have hδle : delta159 Cd2 T ≤ 1 / 4 := delta159_le_quarter hCd2 hT
  have hδpos : 0 < delta159 Cd2 T := width159_pos hCd2pos
  have hσ0ge : (3 : ℝ) / 4 ≤ 1 - delta159 Cd2 T := by linarith [hδle]
  have hσ0pos : (0 : ℝ) < 1 - delta159 Cd2 T := by linarith [hσ0ge]
  have hσcle : 1 - delta159 Cd2 T ≤ 1 + 1 / Real.log (N : ℝ) := by linarith [hc1, hσ0ge]
  have hKTnn : (0 : ℝ) ≤ KT161 K K0 T := KT161_nonneg hK0
  -- Rectangle facts: split at `|Im s| = 2`.
  have hrectfacts : ∀ s : ℂ, 1 - delta159 Cd2 T ≤ s.re →
      s.re ≤ 1 + 1 / Real.log (N : ℝ) → |s.im| ≤ T →
      riemannZeta s ≠ 0 ∧ ‖invZeta s‖ ≤ KT161 K K0 T := by
    intro s hre1 hre2 him
    have hmono : delta159 Cd2 T ≤ width159 Cd2 s.im :=
      delta159_le_width159 hCd2pos (by linarith) him
    have hge : 1 - width159 Cd2 s.im ≤ s.re := by linarith [hmono, hre1]
    have hre2' : s.re ≤ 2 := by linarith [hre2, hc2]
    by_cases hs2 : 2 ≤ |s.im|
    · obtain ⟨hzne, hbound⟩ := hζ s hs2 hge hre2'
      refine ⟨hzne, hbound.trans ?_⟩
      have hpowle : (|s.im| + 2) ^ ((15 : ℝ) / 32) ≤ (T + 2) ^ ((15 : ℝ) / 32) :=
        Real.rpow_le_rpow (by linarith [abs_nonneg s.im]) (by linarith [him])
          (by norm_num)
      have hlogle : Real.log (|s.im| + 2) ≤ Real.log (T + 2) :=
        Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith [him])
      have hbase1 : (0 : ℝ) ≤ 4 + Real.log (|s.im| + 2) := by
        have h := Real.log_nonneg (show (1 : ℝ) ≤ |s.im| + 2 by
          linarith [abs_nonneg s.im])
        linarith
      have hbase2 : 4 + Real.log (|s.im| + 2) ≤ 4 + Real.log (T + 2) := by
        linarith [hlogle]
      have hlogpowle : (4 + Real.log (|s.im| + 2)) ^ ((4 : ℝ))
          ≤ (4 + Real.log (T + 2)) ^ ((4 : ℝ)) :=
        Real.rpow_le_rpow hbase1 hbase2 (by norm_num)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hpowle hK.le) hlogpowle
        (Real.rpow_nonneg hbase1 _) (mul_nonneg hK.le
          (Real.rpow_nonneg (by linarith [abs_nonneg s.im]) _))).trans
        le_KT161_right
    · obtain ⟨hzne, hbound⟩ := hsmall s (not_le.mp hs2) hge hre2'
      exact ⟨hzne, hbound.trans le_KT161_left⟩
  -- Rectangle contour identity.
  have hrectnorm := norm_integral_perronIntegrand157_c_le (x := (N : ℝ))
    (σ0 := 1 - delta159 Cd2 T) (c := 1 + 1 / Real.log (N : ℝ)) (T := T)
    hNpos hσ0pos hσcle (by linarith)
    (fun s h1 h2 h3 => (hrectfacts s h1 h2 h3).1)
  -- Vertical segment bound.
  have hvert := norm_integral_perronIntegrand157_vertical_le (x := (N : ℝ))
    (σ0 := 1 - delta159 Cd2 T) (T := T) (K := KT161 K K0 T)
    hNpos hσ0pos (by linarith) hKTnn (fun y hy => by
      have h := (hrectfacts (((1 - delta159 Cd2 T : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
          Complex.ofReal_im, neg_zero, add_zero]; exact le_rfl)
        (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
          Complex.ofReal_im, neg_zero, add_zero]; exact hσcle)
        (by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
          Complex.ofReal_re, zero_add]; exact hy))
      exact h.2)
  -- Horizontal segment bounds, converted with `N^{1+1/log N} = e·N`.
  have hNcval : (N : ℝ) ^ (1 + 1 / Real.log (N : ℝ)) = Real.exp 1 * (N : ℝ) := by
    have hNpow : (N : ℝ) ^ ((1 : ℝ) / Real.log (N : ℝ)) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hNpos, mul_one_div_cancel hlogNpos.ne']
    rw [Real.rpow_add hNpos, Real.rpow_one, hNpow, mul_comm]
  have hHbound : ∀ t0 : ℝ, |t0| = T →
      ‖∫ u in (1 - delta159 Cd2 T)..(1 + 1 / Real.log (N : ℝ)),
        perronIntegrand157 (N : ℝ) ((u : ℂ) + (t0 : ℂ) * Complex.I)‖
        ≤ 2 * (Real.exp 1 * (N : ℝ) * (KT161 K K0 T) / T) := by
    intro t0 ht0
    have h := norm_integral_perronIntegrand157_horizontal_le (x := (N : ℝ))
      (σ0 := 1 - delta159 Cd2 T) (c := 1 + 1 / Real.log (N : ℝ)) (T := T) (t0 := t0)
      (K := KT161 K K0 T)
      hN1 hσcle (by linarith) ht0 hKTnn (fun u hu => by
        have h := (hrectfacts ((u : ℂ) + (t0 : ℂ) * Complex.I)
          (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
            Complex.ofReal_im, neg_zero, add_zero]; exact hu.1)
          (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
            Complex.ofReal_im, neg_zero, add_zero]; exact hu.2)
          (by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
            Complex.ofReal_re, zero_add]; exact le_of_eq ht0))
        exact h.2)
    rw [hNcval] at h
    refine h.trans ?_
    have hlen : (1 + 1 / Real.log (N : ℝ)) - (1 - delta159 Cd2 T) ≤ 2 := by
      linarith [hc2, hσ0ge]
    have hnn : (0 : ℝ) ≤ Real.exp 1 * (N : ℝ) * (KT161 K K0 T) / T := by
      positivity
    calc ((1 + 1 / Real.log (N : ℝ)) - (1 - delta159 Cd2 T))
          * (Real.exp 1 * (N : ℝ) * (KT161 K K0 T) / T)
        ≤ 2 * (Real.exp 1 * (N : ℝ) * (KT161 K K0 T) / T) :=
          mul_le_mul_of_nonneg_right hlen hnn
      _ = 2 * (Real.exp 1 * (N : ℝ) * (KT161 K K0 T) / T) := rfl
  have hhlow := hHbound (-T) (by rw [abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)])
  have hhigh := hHbound T (abs_of_nonneg (by linarith : (0 : ℝ) ≤ T))
  -- Perron input and triangle inequality.
  have hPerron := hP N T hN hT
  have hnormP : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
        perronIntegrand157 (N : ℝ)
          (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
      = (2 * Real.pi)⁻¹ * ‖∫ y in (-T)..T,
        perronIntegrand157 (N : ℝ)
          (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)]
  have hMnorm : ‖(mertensReal N : ℂ)‖
      ≤ (2 * Real.pi)⁻¹ * ‖∫ y in (-T)..T,
          perronIntegrand157 (N : ℝ)
            (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
        + Cp * (N : ℝ) * (1 + Real.log (N : ℝ)) / T := by
    calc ‖(mertensReal N : ℂ)‖
        = ‖((mertensReal N : ℂ) - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I))
          + (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖(mertensReal N : ℂ) - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
          + ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖ :=
          norm_add_le _ _
      _ ≤ Cp * (N : ℝ) * (1 + Real.log (N : ℝ)) / T
          + (2 * Real.pi)⁻¹ * ‖∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖ := by
          rw [hnormP]
          exact add_le_add hPerron le_rfl
      _ = (2 * Real.pi)⁻¹ * ‖∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
          + Cp * (N : ℝ) * (1 + Real.log (N : ℝ)) / T := by ring
  have hMabs : ‖(mertensReal N : ℂ)‖ = |mertensReal N| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [contourErr161]
  rw [← hMabs]
  have hπnn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hscale1 := mul_le_mul_of_nonneg_left hrectnorm hπnn
  have hscaleV := mul_le_mul_of_nonneg_left hvert hπnn
  have hscaleHl := mul_le_mul_of_nonneg_left hhlow hπnn
  have hscaleHh := mul_le_mul_of_nonneg_left hhigh hπnn
  linarith [hMnorm, hscale1, hscaleV, hscaleHl, hscaleHh]

/-- **Balance at `T(N) = (log N)^{4/3}`:** there are `C, N0`
(depending on `Cd2, K, K0, Cp`) such that for all `N ≥ N0`,
`contourErr161 Cd2 K K0 Cp N ((log N)^{4/3}) ≤ C·N/(log N)^{1/3}`.
Termwise as in Phase 159, with `KT161_le` in place of
`KT159_le`: (a) Perron term unchanged; (b) vertical: with
`δ = delta159 Cd2 T`, `δ·log N ≥ c0·(log N)^{1/30}` and
`T·KT161·(log N)^{1/3} ≲ (log N)^{4/3+3/4+1/3} = (log N)^{29/12}
≤ (log N)³ ≲ (δ·log N)^{90}`, so the product with
`exp(-δ·log N)` tends to `0` (power `90` replacing Phase 159's
`60`); (c) horizontal: `KT161·(log N)^{1/3}/T ≲ (log N)^{-1/4}
≤ 1`. -/
theorem exists_contourErr161_le_div_log_rpow {Cd2 K K0 Cp : ℝ}
    (hCd2 : 1 ≤ Cd2) (hK : 0 < K) (hK0 : 0 ≤ K0) (hCp : 0 ≤ Cp) :
    ∃ C : ℝ, ∃ N0 : ℕ, ∀ N ≥ N0, 8 ≤ Real.log (N : ℝ) ∧
      contourErr161 Cd2 K K0 Cp N (Real.log (N : ℝ) ^ ((4 : ℝ) / 3))
        ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd2
  have hCdenpos : (0 : ℝ) < 1536 * 50 * 54 ^ 4 * Cd2 ^ 4 :=
    mul_pos (mul_pos (mul_pos (by norm_num) (by norm_num)) (by norm_num))
      (pow_pos hCd2pos 4)
  have hc0pos : (0 : ℝ) < (2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹ :=
    inv_pos.mpr (mul_pos (by norm_num) hCdenpos)
  have hC161pos : (0 : ℝ) < K0 + K * 4 * 104 ^ 4 := by
    have h1 : (0 : ℝ) < K * 4 * 104 ^ 4 := by positivity
    linarith [hK0, h1]
  have hlogtend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbase : ∀ᶠ N : ℕ in atTop, 8 ≤ Real.log (N : ℝ) :=
    hlogtend.eventually_ge_atTop 8
  have hδlow_ev : ∀ᶠ N : ℕ in atTop,
      (2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹ * Real.log (N : ℝ) ^ ((1 : ℝ) / 30)
        ≤ delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)) * Real.log (N : ℝ) :=
    hbase.mono fun N hN8 => delta159_mul_log_ge hCd2 hN8
  have hδtend0 : Tendsto
      (fun N : ℕ => (2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹
        * Real.log (N : ℝ) ^ ((1 : ℝ) / 30)) atTop atTop := by
    have h := (tendsto_rpow_atTop
      (show (0 : ℝ) < 1 / 30 by norm_num)).comp hlogtend
    exact h.const_mul_atTop hc0pos
  have hδtend : Tendsto
      (fun N : ℕ => delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3))
        * Real.log (N : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hδlow_ev hδtend0
  -- The vertical prefactor times `exp(-δ·log N)` tends to `0`.
  have hStend : Tendsto
      (fun N : ℕ => Real.log (N : ℝ) ^ ((4 : ℝ) / 3)
        * (KT161 K K0 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))
        * Real.log (N : ℝ) ^ ((1 : ℝ) / 3)
        * Real.exp (-(delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3))
          * Real.log (N : ℝ)))) atTop (𝓝 0) := by
    refine squeeze_zero'
      (g := fun N : ℕ => ((K0 + K * 4 * 104 ^ 4)
          * (((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) ^ 90)⁻¹)
        * ((delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3))
            * Real.log (N : ℝ)) ^ 90
          * Real.exp (-(delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3))
            * Real.log (N : ℝ))))) ?_ ?_ ?_
    · filter_upwards [hbase] with N hN8
      have hLpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith
      have hTnn : (0 : ℝ) ≤ Real.log (N : ℝ) ^ ((4 : ℝ) / 3) :=
        Real.rpow_nonneg hLpos.le _
      exact mul_nonneg
        (mul_nonneg (mul_nonneg hTnn (KT161_nonneg hK0)) (Real.rpow_nonneg hLpos.le _))
        (Real.exp_pos _).le
    · filter_upwards [hbase] with N hN8
      set L : ℝ := Real.log (N : ℝ) with hLdef
      have hLpos : (0 : ℝ) < L := by linarith
      have hL1 : (1 : ℝ) ≤ L := by linarith
      have hKT := KT161_le (K := K) (K0 := K0) (L := L) hK.le hK0 hN8
      have hδL := delta159_mul_log_ge (Cd2 := Cd2) (L := L) hCd2 hN8
      have hL3le : L ^ 3 ≤ ((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹ ^ 90)⁻¹
          * (delta159 Cd2 (L ^ ((4 : ℝ) / 3)) * L) ^ 90 := by
        have hpow := pow_le_pow_left₀
          (mul_nonneg hc0pos.le (Real.rpow_nonneg hLpos.le _)) hδL 90
        have heq : ((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹
            * L ^ ((1 : ℝ) / 30)) ^ 90
            = ((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) ^ 90 * L ^ 3 := by
          rw [mul_pow]
          congr 1
          rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 30)) 90,
            ← Real.rpow_mul hLpos.le,
            show (1 : ℝ) / 30 * ((90 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
        rw [heq] at hpow
        have hc90pos : (0 : ℝ)
            < ((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) ^ 90 :=
          pow_pos hc0pos 90
        calc L ^ 3 = (((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) ^ 90)⁻¹
              * (((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) ^ 90 * L ^ 3) := by
              have htmp : (((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) ^ 90)⁻¹
                  * (((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) ^ 90 * L ^ 3)
                  = L ^ 3 := by
                rw [← mul_assoc, inv_mul_cancel₀ hc90pos.ne', one_mul]
              exact htmp.symm
          _ ≤ (((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) ^ 90)⁻¹
              * (delta159 Cd2 (L ^ ((4 : ℝ) / 3)) * L) ^ 90 :=
              mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hc90pos.le)
      have hpre : L ^ ((4 : ℝ) / 3)
            * (KT161 K K0 (L ^ ((4 : ℝ) / 3)))
            * L ^ ((1 : ℝ) / 3)
          ≤ (K0 + K * 4 * 104 ^ 4) * L ^ 3 := by
        have hTnn : (0 : ℝ) ≤ L ^ ((4 : ℝ) / 3) :=
          Real.rpow_nonneg hLpos.le _
        have hL13nn : (0 : ℝ) ≤ L ^ ((1 : ℝ) / 3) :=
          Real.rpow_nonneg hLpos.le _
        calc L ^ ((4 : ℝ) / 3)
              * (KT161 K K0 (L ^ ((4 : ℝ) / 3)))
              * L ^ ((1 : ℝ) / 3)
            ≤ L ^ ((4 : ℝ) / 3)
              * ((K0 + K * 4 * 104 ^ 4) * L ^ ((3 : ℝ) / 4))
              * L ^ ((1 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hKT hTnn) hL13nn
          _ = (K0 + K * 4 * 104 ^ 4) * L ^ ((29 : ℝ) / 12) := by
              have hrp : L ^ ((4 : ℝ) / 3) * L ^ ((3 : ℝ) / 4)
                  * L ^ ((1 : ℝ) / 3) = L ^ ((29 : ℝ) / 12) := by
                rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
                congr 1
                norm_num
              calc L ^ ((4 : ℝ) / 3)
                    * ((K0 + K * 4 * 104 ^ 4) * L ^ ((3 : ℝ) / 4))
                    * L ^ ((1 : ℝ) / 3)
                  = (K0 + K * 4 * 104 ^ 4)
                    * (L ^ ((4 : ℝ) / 3) * L ^ ((3 : ℝ) / 4)
                      * L ^ ((1 : ℝ) / 3)) := by ring
                _ = (K0 + K * 4 * 104 ^ 4) * L ^ ((29 : ℝ) / 12) := by
                    rw [hrp]
          _ ≤ (K0 + K * 4 * 104 ^ 4) * L ^ 3 := by
              refine mul_le_mul_of_nonneg_left ?_ hC161pos.le
              have h := Real.rpow_le_rpow_of_exponent_le hL1
                (show (29 : ℝ) / 12 ≤ ((3 : ℕ) : ℝ) by norm_num)
              rwa [Real.rpow_natCast] at h
      calc L ^ ((4 : ℝ) / 3)
            * (KT161 K K0 (L ^ ((4 : ℝ) / 3)))
            * L ^ ((1 : ℝ) / 3)
            * Real.exp (-(delta159 Cd2 (L ^ ((4 : ℝ) / 3)) * L))
          ≤ ((K0 + K * 4 * 104 ^ 4) * L ^ 3)
            * Real.exp (-(delta159 Cd2 (L ^ ((4 : ℝ) / 3)) * L)) :=
            mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
        _ ≤ ((K0 + K * 4 * 104 ^ 4)
            * (((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹ ^ 90)⁻¹
              * (delta159 Cd2 (L ^ ((4 : ℝ) / 3)) * L) ^ 90))
            * Real.exp (-(delta159 Cd2 (L ^ ((4 : ℝ) / 3)) * L)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hL3le hC161pos.le) (Real.exp_pos _).le
        _ = ((K0 + K * 4 * 104 ^ 4)
            * (((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) ^ 90)⁻¹)
            * ((delta159 Cd2 (L ^ ((4 : ℝ) / 3)) * L) ^ 90
              * Real.exp (-(delta159 Cd2 (L ^ ((4 : ℝ) / 3)) * L))) := by ring
    · have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 90).comp hδtend
      have h2 := h.const_mul ((K0 + K * 4 * 104 ^ 4)
        * ((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹ ^ 90)⁻¹)
      simpa using h2
  have hSev : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) ^ ((4 : ℝ) / 3)
        * (KT161 K K0 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))
        * Real.log (N : ℝ) ^ ((1 : ℝ) / 3)
        * Real.exp (-(delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3))
          * Real.log (N : ℝ))) ≤ 1 := by
    have h := hStend.eventually (Iio_mem_nhds zero_lt_one)
    exact h.mono fun N hN => (Set.mem_Iio.mp hN).le
  -- (a) Perron term.
  have hPev : ∀ᶠ N : ℕ in atTop,
      Cp * (N : ℝ) * (1 + Real.log (N : ℝ))
          / Real.log (N : ℝ) ^ ((4 : ℝ) / 3)
        ≤ (2 * Cp) * (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) / 3) := by
    filter_upwards [hbase] with N hN8
    set L : ℝ := Real.log (N : ℝ) with hLdef
    have hLpos : (0 : ℝ) < L := by linarith
    have hTpos : (0 : ℝ) < L ^ ((4 : ℝ) / 3) :=
      Real.rpow_pos_of_pos hLpos _
    have hTsplit : L ^ ((4 : ℝ) / 3) = L * L ^ ((1 : ℝ) / 3) := by
      have hexp : (4 : ℝ) / 3 = 1 + 1 / 3 := by norm_num
      rw [hexp, Real.rpow_add hLpos, Real.rpow_one]
    calc Cp * (N : ℝ) * (1 + L) / L ^ ((4 : ℝ) / 3)
        ≤ Cp * (N : ℝ) * (2 * L) / L ^ ((4 : ℝ) / 3) :=
          (div_le_div_iff_of_pos_right hTpos).mpr
            (mul_le_mul_of_nonneg_left (by linarith)
              (mul_nonneg hCp (Nat.cast_nonneg N)))
      _ = (2 * Cp) * (N : ℝ) / L ^ ((1 : ℝ) / 3) := by
          rw [hTsplit]
          field_simp [hLpos.ne', (Real.rpow_pos_of_pos hLpos _).ne']
  -- (b) Vertical term.
  have hVev : ∀ᶠ N : ℕ in atTop,
      (2 * Real.pi)⁻¹ * ((2 * Real.log (N : ℝ) ^ ((4 : ℝ) / 3))
          * ((N : ℝ) ^ (1 - delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))
            * (KT161 K K0 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))
            / (1 - delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))))
        ≤ ((2 * Real.pi)⁻¹ * 4) * (N : ℝ)
          / Real.log (N : ℝ) ^ ((1 : ℝ) / 3) := by
    filter_upwards [hbase, hSev] with N hN8 hSle
    set L : ℝ := Real.log (N : ℝ) with hLdef
    set δ : ℝ := delta159 Cd2 (L ^ ((4 : ℝ) / 3)) with hδdef
    set Sval : ℝ := L ^ ((4 : ℝ) / 3)
      * (KT161 K K0 (L ^ ((4 : ℝ) / 3)))
      * L ^ ((1 : ℝ) / 3) * Real.exp (-(δ * L)) with hSdef
    have hLpos : (0 : ℝ) < L := by linarith
    have hL1 : (1 : ℝ) ≤ L := by linarith
    have hTge8 : (8 : ℝ) ≤ L ^ ((4 : ℝ) / 3) := by
      calc (8 : ℝ) ≤ L := hN8
        _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ ((4 : ℝ) / 3) :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hTpos : (0 : ℝ) < L ^ ((4 : ℝ) / 3) := by linarith
    have hδle : δ ≤ 1 / 4 := delta159_le_quarter hCd2 (by linarith)
    have hδpos : 0 < δ := width159_pos hCd2pos
    have h1δpos : (0 : ℝ) < 1 - δ := by linarith
    have hinvδ : (1 - δ)⁻¹ ≤ 2 := by
      rw [← one_div]
      exact (div_le_iff₀ h1δpos).mpr (by linarith)
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      rcases Nat.eq_zero_or_pos N with hNz | hNp
      · have hL0 : L = 0 := by rw [hLdef, hNz]; simp
        linarith
      · exact_mod_cast hNp
    have hNpow : (N : ℝ) ^ (1 - δ) = (N : ℝ) * Real.exp (-(δ * L)) := by
      rw [Real.rpow_sub hNpos, Real.rpow_one, Real.rpow_def_of_pos hNpos,
        show Real.log (N : ℝ) * δ = δ * L by rw [← hLdef, mul_comm],
        Real.exp_neg, div_eq_mul_inv]
    have hKTnn : (0 : ℝ) ≤ KT161 K K0 (L ^ ((4 : ℝ) / 3)) := KT161_nonneg hK0
    have hSnn : (0 : ℝ) ≤ Sval := by
      rw [hSdef]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hLpos.le _) hKTnn)
          (Real.rpow_nonneg hLpos.le _)) (Real.exp_pos _).le
    have hπnn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
    have hcoeff : (2 * Real.pi)⁻¹ * 2 * (1 - δ)⁻¹ * Sval
        ≤ (2 * Real.pi)⁻¹ * 2 * 2 * 1 := by
      have hstep : (2 * Real.pi)⁻¹ * 2 * (1 - δ)⁻¹ * Sval
          ≤ (2 * Real.pi)⁻¹ * 2 * 2 * Sval :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinvδ (mul_nonneg hπnn (by norm_num)))
          hSnn
      refine hstep.trans ?_
      exact mul_le_mul_of_nonneg_left hSle
        (mul_nonneg (mul_nonneg hπnn (by norm_num)) (by norm_num))
    have hExprEq : (2 * Real.pi)⁻¹ * ((2 * L ^ ((4 : ℝ) / 3))
          * ((N : ℝ) ^ (1 - δ)
            * (KT161 K K0 (L ^ ((4 : ℝ) / 3))) / (1 - δ)))
        = ((2 * Real.pi)⁻¹ * 2 * (1 - δ)⁻¹ * Sval)
          * ((N : ℝ) / L ^ ((1 : ℝ) / 3)) := by
      rw [hNpow, hSdef]
      field_simp [h1δpos.ne', (Real.rpow_pos_of_pos hLpos _).ne']
    calc (2 * Real.pi)⁻¹ * ((2 * L ^ ((4 : ℝ) / 3))
          * ((N : ℝ) ^ (1 - δ)
            * (KT161 K K0 (L ^ ((4 : ℝ) / 3))) / (1 - δ)))
        = ((2 * Real.pi)⁻¹ * 2 * (1 - δ)⁻¹ * Sval)
          * ((N : ℝ) / L ^ ((1 : ℝ) / 3)) := hExprEq
      _ ≤ ((2 * Real.pi)⁻¹ * 2 * 2 * 1) * ((N : ℝ) / L ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right hcoeff
            (div_nonneg (Nat.cast_nonneg N) (Real.rpow_nonneg hLpos.le _))
      _ = ((2 * Real.pi)⁻¹ * 4) * (N : ℝ) / L ^ ((1 : ℝ) / 3) := by ring
  -- (c) Horizontal terms.
  have hHev : ∀ᶠ N : ℕ in atTop,
      (2 * Real.pi)⁻¹ * (4 * (Real.exp 1 * (N : ℝ)
          * (KT161 K K0 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))
          / Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))
        ≤ ((2 * Real.pi)⁻¹ * 4 * Real.exp 1
            * (K0 + K * 4 * 104 ^ 4)) * (N : ℝ)
          / Real.log (N : ℝ) ^ ((1 : ℝ) / 3) := by
    filter_upwards [hbase] with N hN8
    set L : ℝ := Real.log (N : ℝ) with hLdef
    have hLpos : (0 : ℝ) < L := by linarith
    have hL1 : (1 : ℝ) ≤ L := by linarith
    have hTpos : (0 : ℝ) < L ^ ((4 : ℝ) / 3) :=
      Real.rpow_pos_of_pos hLpos _
    have hKT := KT161_le (K := K) (K0 := K0) (L := L) hK.le hK0 hN8
    have hfactor : (KT161 K K0 (L ^ ((4 : ℝ) / 3)))
          * L ^ ((1 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)
        ≤ K0 + K * 4 * 104 ^ 4 := by
      have hL13nn : (0 : ℝ) ≤ L ^ ((1 : ℝ) / 3) :=
        Real.rpow_nonneg hLpos.le _
      calc (KT161 K K0 (L ^ ((4 : ℝ) / 3)))
            * L ^ ((1 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)
          ≤ ((K0 + K * 4 * 104 ^ 4) * L ^ ((3 : ℝ) / 4))
            * L ^ ((1 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) :=
            (div_le_div_iff_of_pos_right hTpos).mpr
              (mul_le_mul_of_nonneg_right hKT hL13nn)
        _ = (K0 + K * 4 * 104 ^ 4) * L ^ ((-1 : ℝ) / 4) := by
            have hrp : L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 3)
                / L ^ ((4 : ℝ) / 3) = L ^ ((-1 : ℝ) / 4) := by
              rw [← Real.rpow_add hLpos, ← Real.rpow_sub hLpos]
              congr 1
              norm_num
            calc ((K0 + K * 4 * 104 ^ 4) * L ^ ((3 : ℝ) / 4))
                  * L ^ ((1 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)
                = (K0 + K * 4 * 104 ^ 4)
                  * (L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 3)
                    / L ^ ((4 : ℝ) / 3)) := by ring
              _ = (K0 + K * 4 * 104 ^ 4) * L ^ ((-1 : ℝ) / 4) := by
                  rw [hrp]
        _ ≤ (K0 + K * 4 * 104 ^ 4) * 1 :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num))
              hC161pos.le
        _ = K0 + K * 4 * 104 ^ 4 := mul_one _
    have hcoeffnn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ * 4 * Real.exp 1 := by positivity
    have hExprEq : (2 * Real.pi)⁻¹ * (4 * (Real.exp 1 * (N : ℝ)
          * (KT161 K K0 (L ^ ((4 : ℝ) / 3)))
          / L ^ ((4 : ℝ) / 3)))
        = (((2 * Real.pi)⁻¹ * 4 * Real.exp 1)
            * ((KT161 K K0 (L ^ ((4 : ℝ) / 3)))
              * L ^ ((1 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)))
          * ((N : ℝ) / L ^ ((1 : ℝ) / 3)) := by
      field_simp [hTpos.ne', (Real.rpow_pos_of_pos hLpos _).ne']
    calc (2 * Real.pi)⁻¹ * (4 * (Real.exp 1 * (N : ℝ)
          * (KT161 K K0 (L ^ ((4 : ℝ) / 3)))
          / L ^ ((4 : ℝ) / 3)))
        = (((2 * Real.pi)⁻¹ * 4 * Real.exp 1)
            * ((KT161 K K0 (L ^ ((4 : ℝ) / 3)))
              * L ^ ((1 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)))
          * ((N : ℝ) / L ^ ((1 : ℝ) / 3)) := hExprEq
      _ ≤ (((2 * Real.pi)⁻¹ * 4 * Real.exp 1)
            * (K0 + K * 4 * 104 ^ 4))
          * ((N : ℝ) / L ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfactor hcoeffnn)
            (div_nonneg (Nat.cast_nonneg N) (Real.rpow_nonneg hLpos.le _))
      _ = ((2 * Real.pi)⁻¹ * 4 * Real.exp 1
            * (K0 + K * 4 * 104 ^ 4)) * (N : ℝ)
          / L ^ ((1 : ℝ) / 3) := by ring
  -- Combine the three termwise bounds.
  have hev : ∀ᶠ N : ℕ in atTop, 8 ≤ Real.log (N : ℝ) ∧
      contourErr161 Cd2 K K0 Cp N (Real.log (N : ℝ) ^ ((4 : ℝ) / 3))
        ≤ (2 * Cp + (2 * Real.pi)⁻¹ * 4
            + (2 * Real.pi)⁻¹ * 4 * Real.exp 1
              * (K0 + K * 4 * 104 ^ 4))
          * (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) / 3) := by
    filter_upwards [hbase, hPev, hVev, hHev] with N h8 hP hV hH
    refine ⟨h8, ?_⟩
    rw [contourErr161]
    have hdecomp : Cp * (N : ℝ) * (1 + Real.log (N : ℝ))
          / Real.log (N : ℝ) ^ ((4 : ℝ) / 3)
          + (2 * Real.pi)⁻¹ * ((2 * Real.log (N : ℝ) ^ ((4 : ℝ) / 3))
            * ((N : ℝ) ^ (1 - delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))
              * (KT161 K K0 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))
              / (1 - delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3))))
            + 4 * (Real.exp 1 * (N : ℝ)
              * (KT161 K K0 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))
              / Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))
        = Cp * (N : ℝ) * (1 + Real.log (N : ℝ))
            / Real.log (N : ℝ) ^ ((4 : ℝ) / 3)
          + (2 * Real.pi)⁻¹ * ((2 * Real.log (N : ℝ) ^ ((4 : ℝ) / 3))
            * ((N : ℝ) ^ (1 - delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))
              * (KT161 K K0 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))
              / (1 - delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))))
          + (2 * Real.pi)⁻¹ * (4 * (Real.exp 1 * (N : ℝ)
              * (KT161 K K0 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))
              / Real.log (N : ℝ) ^ ((4 : ℝ) / 3))) := by ring
    rw [hdecomp]
    exact (add_le_add (add_le_add hP hV) hH).trans_eq (by ring)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  exact ⟨2 * Cp + (2 * Real.pi)⁻¹ * 4
      + (2 * Real.pi)⁻¹ * 4 * Real.exp 1
        * (K0 + K * 4 * 104 ^ 4), N0,
    fun N hN => hN0 N hN⟩

/-- **Headline Mertens rate v3 (tier B):** under
`ZetaInvBoundHyp160 Cd2 K 4` (discharged unconditionally for
`|Im s| ≥ 2` by Phase 160; see `zetaInvBoundHyp160_proved_four`),
the named `SmallImInvBoundHyp160 Cd2 K0`, and `PerronHyp157 Cp`,
there are `C` and `N0` such that for all `N ≥ N0`,
`|mertensReal N| ≤ C·N/(log N)^{1/3}` (real `rpow` exponent
`1/3`). No claim under `PerronHyp157` alone: the small-|Im|
sub-piece `Re s < 1`, `|Im s| < 2` remains a named hypothesis
(see header). -/
theorem exists_mertensReal_abs_le_div_log_rpow_v2 {Cd2 K K0 Cp : ℝ}
    (hCd2 : 1 ≤ Cd2) (hK : 0 < K) (hK0 : 0 ≤ K0) (hCp : 0 ≤ Cp)
    (hζ : ZetaInvBoundHyp160 Cd2 K 4) (hsmall : SmallImInvBoundHyp160 Cd2 K0)
    (hP : PerronHyp157 Cp) :
    ∃ C : ℝ, ∃ N0 : ℕ, ∀ N ≥ N0,
      |mertensReal N| ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨C, N0, hbal⟩ :=
    exists_contourErr161_le_div_log_rpow (Cd2 := Cd2) (K := K) (K0 := K0)
      (Cp := Cp) hCd2 hK hK0 hCp
  refine ⟨C, max N0 3, fun N hN => ?_⟩
  have hN0le : N0 ≤ N := le_trans (le_max_left N0 3) hN
  have hN3 : 3 ≤ N := le_trans (le_max_right N0 3) hN
  have hbalN := hbal N hN0le
  have hL8 : (8 : ℝ) ≤ Real.log (N : ℝ) := hbalN.1
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  have hT2 : (2 : ℝ) ≤ Real.log (N : ℝ) ^ ((4 : ℝ) / 3) := by
    calc (2 : ℝ) ≤ 8 := by norm_num
      _ ≤ Real.log (N : ℝ) := hL8
      _ = Real.log (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.log (N : ℝ) ^ ((4 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  exact (mertensReal_abs_le_contourErr161 hCd2 hK hK0 hCp hζ hsmall hP hN3 hT2).trans
    hbalN.2

/-- **Corollary: Phase 160 witnesses inserted.** Under
`PerronHyp157 Cp` and the small-|Im| hypothesis
`SmallImInvBoundHyp160 Cd2 K0` (for every `Cd2`, in particular
Phase 160's witness), there are `Cd2 ≥ 1`, `K > 0`, `C`, `N0`
with `|mertensReal N| ≤ C·N/(log N)^{1/3}` for `N ≥ N0`: the
strip bound is the proved `zetaInvBoundHyp160_proved_four`, so
the only remaining named inputs are `PerronHyp157` and
`SmallImInvBoundHyp160`. -/
theorem exists_mertensReal_abs_le_div_log_rpow_v2_of_perron {Cp K0 : ℝ}
    (hCp : 0 ≤ Cp) (hK0 : 0 ≤ K0)
    (hsmall : ∀ Cd2 : ℝ, SmallImInvBoundHyp160 Cd2 K0)
    (hP : PerronHyp157 Cp) :
    ∃ Cd2 K C : ℝ, ∃ N0 : ℕ, 1 ≤ Cd2 ∧ 0 < K ∧ ∀ N ≥ N0,
      |mertensReal N| ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨Cd2, K, hCd1, hKpos, hζ⟩ := zetaInvBoundHyp160_proved_four
  obtain ⟨C, N0, hrate⟩ :=
    exists_mertensReal_abs_le_div_log_rpow_v2 hCd1 hKpos hK0 hCp hζ
      (hsmall Cd2) hP
  exact ⟨Cd2, K, C, N0, hCd1, hKpos, hrate⟩

end ProofGen.Erdos479
