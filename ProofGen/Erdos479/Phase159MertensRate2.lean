module

public import ProofGen.Erdos479.Phase158SharpWidth
public import ProofGen.Erdos479.Phase157MertensRate
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Erdős Problem 479: Phase 159 — conditional quantitative Mertens rate at β=5/8

**Gate outcome (read first). Tier (A) conditional rate.**
Phase 157's obstruction used the Phase 156 width
`delta157(T) ≍ T^{-5/4}·polylog^{-1}` (`β = 5/4 > 1`): the Perron
truncation term `N·log N/T` and the shifted vertical term
`N·T·N^{-delta(T)}` cannot both be `o(N)`. Phase 158 sharpened the
width to `β = 5/8 < 1`. This file mirrors Phase 157 with the Phase 158
width `width159/delta159` (derivative exponent `5/32`, so
`delta159(T) ≍ T^{-5/8}·polylog^{-1}`) and proves, under the same two
named missing inputs (`ZetaInvBoundHyp159`, the Phase 158 analogue of
Phase 157's `ZetaInvBoundHyp157`, and `PerronHyp157 Cp` reused verbatim
since its statement is width-independent), the balance at
`T(N) = (log N)^{4/3}`:

* Perron term `Cp·N·(1+log N)/T ≲ N/(log N)^{1/3}`;
* vertical term: `delta159(T)·log N ≳ (log N)^{1/30}`, so
  `T·K_T·(log N)^{1/3}·exp(-delta159(T)·log N) → 0` and the term is
  `≲ N/(log N)^{1/3}` eventually;
* horizontal terms `≲ N/(log N)^{1/3}` eventually.

Headline (`exists_mertensReal_abs_le_div_log_rpow`): under
`ZetaInvBoundHyp159 Cd2 A K` and `PerronHyp157 Cp` there are `C, N0`
(depending on `Cd2, A, K, Cp`) with
`|mertensReal N| ≤ C·N/(log N)^{1/3}` for all `N ≥ N0`.
No unconditional rate is claimed; both named hypotheses remain open
missing Mathlib inputs (no Perron formula, no `1/ζ` lower bound in a
strip in Mathlib; see Phase 157 header inventory).

The rectangle contour-shift identity and segment bounds are reused
from Phase 157 (`norm_integral_perronIntegrand157_*`); the assembly
`mertensReal_abs_le_contourErr159` mirrors
`mertensReal_abs_le_contourErr157` with `sigma0 = 1 - delta159 Cd2 T`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology

/-- Phase 158 derivative-bound function `D2` `D t = Cd2·(|t|+3)^{5/32}
·(4+log(|t|+3))` (written with the same association as in Phase 158's
`exists_riemannZeta_ne_zero_interp01_v2`). -/
noncomputable def D159 (Cd t : ℝ) : ℝ :=
  Cd * (((|t| + 3) ^ ((5 : ℝ) / 32)) * (4 + Real.log (|t| + 3)))

/-- Phase 158 zero-free width (v2) at height `t`:
`1/(1536·log(|t|+2)·(D159 Cd t)⁴)`. -/
noncomputable def width159 (Cd t : ℝ) : ℝ :=
  1 / (1536 * Real.log (|t| + 2) * (D159 Cd t) ^ 4)

/-- Uniform width at heights `|t| ≤ T`: the Phase 158 width
evaluated at `T`. -/
noncomputable def delta159 (Cd T : ℝ) : ℝ := width159 Cd T

theorem D159_pos {Cd t : ℝ} (hCd : 0 < Cd) : 0 < D159 Cd t := by
  rw [D159]
  have h1 : (0 : ℝ) < (|t| + 3) ^ ((5 : ℝ) / 32) := by
    apply Real.rpow_pos_of_pos
    linarith [abs_nonneg t]
  have h2 : (0 : ℝ) < 4 + Real.log (|t| + 3) := by
    have hlog : (0 : ℝ) ≤ Real.log (|t| + 3) :=
      Real.log_nonneg (by linarith [abs_nonneg t])
    linarith
  positivity

theorem D159_nonneg {Cd t : ℝ} (hCd : 0 ≤ Cd) : 0 ≤ D159 Cd t := by
  rcases eq_or_lt_of_le hCd with h | h
  · rw [← h]; simp [D159]
  · exact (D159_pos h).le



theorem width159_pos {Cd t : ℝ} (hCd : 0 < Cd) : 0 < width159 Cd t := by
  rw [width159]
  have h1 := log_abs_add_two_pos t
  have h2 := D159_pos (Cd := Cd) (t := t) hCd
  positivity

/-- **Monotonicity of the width:** for `0 ≤ T` and `|t| ≤ T`,
`delta159 Cd T ≤ width159 Cd t` (the denominator is monotone in
`|t|`). -/
theorem delta159_le_width159 {Cd T t : ℝ} (hCd : 0 < Cd) (hT : 0 ≤ T)
    (ht : |t| ≤ T) : delta159 Cd T ≤ width159 Cd t := by
  have htabs : |T| = T := abs_of_nonneg hT
  have hDen_t_pos : 0 < 1536 * Real.log (|t| + 2) * (D159 Cd t) ^ 4 := by
    have h1 := log_abs_add_two_pos t
    have h2 := D159_pos (Cd := Cd) (t := t) hCd
    positivity
  have hlogle : Real.log (|t| + 2) ≤ Real.log (T + 2) :=
    Real.log_le_log (by linarith [abs_nonneg t]) (by linarith [ht])
  have hrpowle : (|t| + 3) ^ ((5 : ℝ) / 32) ≤ (T + 3) ^ ((5 : ℝ) / 32) :=
    Real.rpow_le_rpow (by linarith [abs_nonneg t]) (by linarith [ht]) (by norm_num)
  have hlog3le : 4 + Real.log (|t| + 3) ≤ 4 + Real.log (T + 3) := by
    have h := Real.log_le_log (by linarith [abs_nonneg t]) (show |t| + 3 ≤ T + 3 by linarith [ht])
    linarith [h]
  have hDle : D159 Cd t ≤ D159 Cd T := by
    rw [D159, D159, htabs]
    have hprod : (|t| + 3) ^ ((5 : ℝ) / 32) * (4 + Real.log (|t| + 3))
        ≤ (T + 3) ^ ((5 : ℝ) / 32) * (4 + Real.log (T + 3)) := by
      apply mul_le_mul hrpowle hlog3le _ (Real.rpow_nonneg (by linarith [hT]) _)
      have hlognn : (0 : ℝ) ≤ Real.log (|t| + 3) :=
        Real.log_nonneg (by linarith [abs_nonneg t])
      linarith
    exact mul_le_mul_of_nonneg_left hprod hCd.le
  have hD4 : (D159 Cd t) ^ 4 ≤ (D159 Cd T) ^ 4 :=
    pow_le_pow_left₀ (D159_nonneg hCd.le) hDle 4
  have hDen_le : 1536 * Real.log (|t| + 2) * (D159 Cd t) ^ 4
      ≤ 1536 * Real.log (|T| + 2) * (D159 Cd T) ^ 4 := by
    rw [htabs]
    have hlogTnn : (0 : ℝ) ≤ Real.log (T + 2) :=
      (Real.log_pos (by linarith)).le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlogle (by norm_num)) hD4
      (by positivity) (by positivity)
  rw [delta159, width159, width159]
  exact one_div_le_one_div_of_le hDen_t_pos hDen_le


/-- **Uniform ZFR at height `≤ T` (unconditional, Phase 158 v2):**
for the `Cd2` of `exists_riemannZeta_ne_zero_interp01_v2`,
`ζ(s) ≠ 0` whenever `2 ≤ |Im s| ≤ T` and
`Re s ≥ 1 - delta159 Cd2 T`. -/
theorem exists_riemannZeta_ne_zero_le_delta159 :
    ∃ Cd2 : ℝ, 1 ≤ Cd2 ∧ ∀ (T : ℝ) (s : ℂ), 2 ≤ T → 2 ≤ |s.im| → |s.im| ≤ T →
      1 - delta159 Cd2 T ≤ s.re → riemannZeta s ≠ 0 := by
  obtain ⟨Cd2, hCd1, hzone⟩ := exists_riemannZeta_ne_zero_interp01_v2
  refine ⟨Cd2, hCd1, fun T s hT ht2 htT hre => ?_⟩
  have hCdpos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd1
  have hwidth : delta159 Cd2 T ≤ width159 Cd2 s.im :=
    delta159_le_width159 hCdpos (by linarith) htT
  apply hzone s ht2
  have h1 : 1 - width159 Cd2 s.im ≤ 1 - delta159 Cd2 T := by linarith [hwidth]
  show 1 - width159 Cd2 s.im ≤ s.re
  exact h1.trans hre


/-- The Phase 158 width at height `T ≥ 2` is at most `1/4` (in fact
`≤ 1/1536`), so the shifted line `Re = 1 - delta159 Cd2 T` lies in
`[3/4, 1]`. -/
theorem delta159_le_quarter {Cd2 T : ℝ} (hCd2 : 1 ≤ Cd2) (hT : 2 ≤ T) :
    delta159 Cd2 T ≤ 1 / 4 := by
  have hCdpos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd2
  have hlog1 : (1 : ℝ) ≤ Real.log (|T| + 2) := by
    have habs : |T| = T := abs_of_nonneg (by linarith)
    rw [habs, Real.le_log_iff_exp_le (by linarith)]
    have h1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    linarith
  have hrpow1 : (1 : ℝ) ≤ (|T| + 3) ^ ((5 : ℝ) / 32) :=
    Real.one_le_rpow (by linarith [abs_nonneg T]) (by norm_num)
  have hlog3 : (1 : ℝ) ≤ 4 + Real.log (|T| + 3) := by
    have hlog : (0 : ℝ) ≤ Real.log (|T| + 3) :=
      Real.log_nonneg (by linarith [abs_nonneg T])
    linarith
  have hD1 : (1 : ℝ) ≤ D159 Cd2 T := by
    rw [D159]
    calc (1 : ℝ) = 1 * (1 * 1) := by norm_num
      _ ≤ Cd2 * (((|T| + 3) ^ ((5 : ℝ) / 32)) * (4 + Real.log (|T| + 3))) :=
          mul_le_mul hCd2 (mul_le_mul hrpow1 hlog3 (by norm_num)
            (Real.rpow_nonneg (by linarith [abs_nonneg T]) _))
            (by norm_num) (le_trans zero_le_one hCd2)
  have hDen : (1536 : ℝ) ≤ 1536 * Real.log (|T| + 2) * (D159 Cd2 T) ^ 4 := by
    have h4 : (1 : ℝ) ≤ (D159 Cd2 T) ^ 4 := one_le_pow₀ hD1
    calc (1536 : ℝ) = 1536 * 1 * 1 := by norm_num
      _ ≤ 1536 * Real.log (|T| + 2) * (D159 Cd2 T) ^ 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog1 (by norm_num)) h4
            zero_le_one (by
              have hlognn : (0 : ℝ) ≤ Real.log (|T| + 2) := by linarith [hlog1]
              positivity)
  rw [delta159, width159]
  calc 1 / (1536 * Real.log (|T| + 2) * (D159 Cd2 T) ^ 4)
      ≤ 1 / 1536 := one_div_le_one_div_of_le (by norm_num) hDen
    _ ≤ 1 / 4 := by norm_num

/-- **Named hypothesis (missing Mathlib input): lower bound for
`ζ` on the Phase 158 shifted contour.** There are `K > 0`, `A ≥ 0`
such that for every `s` with `1 - width159 Cd2 (Im s) ≤ Re s ≤ 2`,
`ζ(s) ≠ 0` and `‖invZeta s‖ ≤ K·(4+log(|Im s|+2))^A`. Classically
this follows from the zero-free region plus Borel–Carathéodory
applied to `log ζ` (Mathlib has `Complex.borelCaratheodory` but no
holomorphic-log lower-bound API for `ζ` in a strip; see header).
For `|Im s| < 2` this also covers the compact piece of the shifted
contour, where Phase 158 gives no information. -/
def ZetaInvBoundHyp159 (Cd2 A K : ℝ) : Prop :=
  ∀ s : ℂ, 1 - width159 Cd2 s.im ≤ s.re → s.re ≤ 2 →
    riemannZeta s ≠ 0 ∧ ‖invZeta s‖ ≤ K * (4 + Real.log (|s.im| + 2)) ^ A

/-- The explicit three-term error expression produced by the
contour shift at height `T`: Perron truncation
`Cp·N·(1+log N)/T`, shifted vertical segment
`(1/2π)·2T·N^{1-δ(T)}·K_T/(1-δ(T))`, and the two horizontal
segments `(1/2π)·4·e·N·K_T/T`, where `δ(T) = delta159 Cd2 T` and
`K_T = K·(4+log(T+2))^A`. -/
noncomputable def contourErr159 (Cd2 A K Cp : ℝ) (N : ℕ) (T : ℝ) : ℝ :=
  Cp * (N : ℝ) * (1 + Real.log (N : ℝ)) / T
    + (2 * Real.pi)⁻¹ * ((2 * T)
        * ((N : ℝ) ^ (1 - delta159 Cd2 T) * (K * (4 + Real.log (T + 2)) ^ A)
          / (1 - delta159 Cd2 T))
        + 4 * (Real.exp 1 * (N : ℝ) * (K * (4 + Real.log (T + 2)) ^ A) / T))

/-- **Conditional contour-shift assembly:** under
`ZetaInvBoundHyp159 Cd2 A K` and `PerronHyp157 Cp`,
`|M(N)| ≤ contourErr159 Cd2 A K Cp N T` for all `N ≥ 3`, `T ≥ 2`.
The proof is Phase 157's rectangle identity plus segment bounds with
`σ0 = 1 - delta159 Cd2 T`; the only unproved inputs are the two named
hypotheses. The balance at `T = (log N)^{4/3}` making this bound
`O(N/(log N)^{1/3})` is proved below (`exists_contourErr159_le_div_log_rpow`). -/
theorem mertensReal_abs_le_contourErr159 {Cd2 A K Cp : ℝ} (hCd2 : 1 ≤ Cd2)
    (hA : 0 ≤ A) (hK : 0 < K) (_hCp : 0 ≤ Cp)
    (hζ : ZetaInvBoundHyp159 Cd2 A K) (hP : PerronHyp157 Cp)
    {N : ℕ} (hN : 3 ≤ N) {T : ℝ} (hT : 2 ≤ T) :
    |mertensReal N| ≤ contourErr159 Cd2 A K Cp N T := by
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
  have hKTnn : (0 : ℝ) ≤ K * (4 + Real.log (T + 2)) ^ A := by
    have hlognn : (0 : ℝ) ≤ Real.log (T + 2) :=
      Real.log_nonneg (by linarith)
    positivity
  -- Rectangle facts from the named lower-bound hypothesis.
  have hrectfacts : ∀ s : ℂ, 1 - delta159 Cd2 T ≤ s.re →
      s.re ≤ 1 + 1 / Real.log (N : ℝ) → |s.im| ≤ T →
      riemannZeta s ≠ 0 ∧ ‖invZeta s‖ ≤ K * (4 + Real.log (T + 2)) ^ A := by
    intro s hre1 hre2 him
    have hmono : delta159 Cd2 T ≤ width159 Cd2 s.im :=
      delta159_le_width159 hCd2pos (by linarith) him
    have hge : 1 - width159 Cd2 s.im ≤ s.re := by linarith [hmono, hre1]
    obtain ⟨hzne, hbound⟩ := hζ s hge (by linarith [hre2, hc2])
    refine ⟨hzne, hbound.trans ?_⟩
    have hlogle : Real.log (|s.im| + 2) ≤ Real.log (T + 2) :=
      Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith [him])
    have hbase1 : (0 : ℝ) ≤ 4 + Real.log (|s.im| + 2) := by
      have h := Real.log_nonneg (show (1 : ℝ) ≤ |s.im| + 2 by linarith [abs_nonneg s.im])
      linarith
    have hbase2 : 4 + Real.log (|s.im| + 2) ≤ 4 + Real.log (T + 2) := by linarith [hlogle]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hbase1 hbase2 hA) hK.le
  -- Rectangle contour identity.
  have hrectnorm := norm_integral_perronIntegrand157_c_le (x := (N : ℝ))
    (σ0 := 1 - delta159 Cd2 T) (c := 1 + 1 / Real.log (N : ℝ)) (T := T)
    hNpos hσ0pos hσcle (by linarith)
    (fun s h1 h2 h3 => (hrectfacts s h1 h2 h3).1)
  -- Vertical segment bound.
  have hvert := norm_integral_perronIntegrand157_vertical_le (x := (N : ℝ))
    (σ0 := 1 - delta159 Cd2 T) (T := T) (K := K * (4 + Real.log (T + 2)) ^ A)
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
        ≤ 2 * (Real.exp 1 * (N : ℝ) * (K * (4 + Real.log (T + 2)) ^ A) / T) := by
    intro t0 ht0
    have h := norm_integral_perronIntegrand157_horizontal_le (x := (N : ℝ))
      (σ0 := 1 - delta159 Cd2 T) (c := 1 + 1 / Real.log (N : ℝ)) (T := T) (t0 := t0)
      (K := K * (4 + Real.log (T + 2)) ^ A)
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
    have hnn : (0 : ℝ) ≤ Real.exp 1 * (N : ℝ) * (K * (4 + Real.log (T + 2)) ^ A) / T := by
      positivity
    calc ((1 + 1 / Real.log (N : ℝ)) - (1 - delta159 Cd2 T))
          * (Real.exp 1 * (N : ℝ) * (K * (4 + Real.log (T + 2)) ^ A) / T)
        ≤ 2 * (Real.exp 1 * (N : ℝ) * (K * (4 + Real.log (T + 2)) ^ A) / T) :=
          mul_le_mul_of_nonneg_right hlen hnn
      _ = 2 * (Real.exp 1 * (N : ℝ) * (K * (4 + Real.log (T + 2)) ^ A) / T) := rfl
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
  rw [contourErr159]
  rw [← hMabs]
  have hπnn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hscale1 := mul_le_mul_of_nonneg_left hrectnorm hπnn
  have hscaleV := mul_le_mul_of_nonneg_left hvert hπnn
  have hscaleHl := mul_le_mul_of_nonneg_left hhlow hπnn
  have hscaleHh := mul_le_mul_of_nonneg_left hhigh hπnn
  linarith [hMnorm, hscale1, hscaleV, hscaleHl, hscaleHh]

/-- Crude explicit log bound: for `x ≥ 1`, `ε > 0`,
`log x ≤ ε⁻¹·x^ε` (from `log y ≤ y - 1` at `y = x^ε`). -/
theorem log_le_eps_inv_mul_rpow {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x ≤ ε⁻¹ * x ^ ε := by
  have hxpos : (0 : ℝ) < x := by linarith
  have h1 : ε * Real.log x ≤ x ^ ε := by
    have hlog := Real.log_rpow hxpos ε
    have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos ε)
    rw [hlog] at hle
    linarith [hle]
  have heq : Real.log x = ε⁻¹ * (ε * Real.log x) := by
    rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  rw [heq]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)

/-- Crude explicit bound: for `x ≥ 1`, `ε > 0`,
`4 + log x ≤ (4 + ε⁻¹)·x^ε`. -/
theorem four_add_log_le_mul_rpow {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    4 + Real.log x ≤ (4 + ε⁻¹) * x ^ ε := by
  have h1 := log_le_eps_inv_mul_rpow hx hε
  have h2 : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow hx hε.le
  have h4 : (4 : ℝ) ≤ 4 * x ^ ε := le_mul_of_one_le_right (by norm_num) h2
  calc 4 + Real.log x ≤ 4 * x ^ ε + ε⁻¹ * x ^ ε := add_le_add h4 h1
    _ = (4 + ε⁻¹) * x ^ ε := by ring

/-- **Explicit lower bound for `delta159`:** for `Cd2 ≥ 1`, `T ≥ 3`,
`delta159 Cd2 T ≥ 1/((1536·50·54⁴·Cd2⁴)·(T+3)^{29/40})`. The exponent
`29/40 = 5/8 + 1/50 + 4·(1/50)` comes from bounding
`log(T+2) ≤ 50·(T+3)^{1/50}` and `4+log(T+3) ≤ 54·(T+3)^{1/50}` in the
denominator `1536·log(T+2)·(D2 T)⁴`. -/
theorem delta159_ge {Cd2 T : ℝ} (hCd2 : 1 ≤ Cd2) (hT : 3 ≤ T) :
    1 / ((1536 * 50 * 54 ^ 4 * Cd2 ^ 4) * (T + 3) ^ ((29 : ℝ) / 40))
      ≤ delta159 Cd2 T := by
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd2
  have htabs : |T| = T := abs_of_nonneg (by linarith)
  have hT3pos : (0 : ℝ) < T + 3 := by linarith
  have hinv50 : ((1 : ℝ) / 50)⁻¹ = 50 := by norm_num
  have hlogT2 : Real.log (T + 2) ≤ 50 * (T + 3) ^ ((1 : ℝ) / 50) := by
    have h := log_le_eps_inv_mul_rpow (x := T + 2) (ε := (1 : ℝ) / 50)
      (by linarith) (by norm_num)
    rw [hinv50] at h
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)) (by norm_num)
  have hfact : 4 + Real.log (T + 3) ≤ 54 * (T + 3) ^ ((1 : ℝ) / 50) := by
    have h := four_add_log_le_mul_rpow (x := T + 3) (ε := (1 : ℝ) / 50)
      (by linarith) (by norm_num)
    rw [hinv50] at h
    have h54 : (4 : ℝ) + 50 = 54 := by norm_num
    rwa [h54] at h
  have hD24 : (D159 Cd2 T) ^ 4
      = Cd2 ^ 4 * (T + 3) ^ ((5 : ℝ) / 8) * (4 + Real.log (T + 3)) ^ 4 := by
    have hpow : ((T + 3) ^ ((5 : ℝ) / 32)) ^ 4 = (T + 3) ^ ((5 : ℝ) / 8) := by
      rw [← Real.rpow_natCast ((T + 3) ^ ((5 : ℝ) / 32)) 4,
        ← Real.rpow_mul hT3pos.le]
      congr 1
      norm_num
    rw [D159, htabs]
    calc (Cd2 * (((T + 3) ^ ((5 : ℝ) / 32)) * (4 + Real.log (T + 3)))) ^ 4
        = Cd2 ^ 4 * (((T + 3) ^ ((5 : ℝ) / 32))) ^ 4
          * (4 + Real.log (T + 3)) ^ 4 := by ring
      _ = Cd2 ^ 4 * (T + 3) ^ ((5 : ℝ) / 8) * (4 + Real.log (T + 3)) ^ 4 := by
          rw [hpow]
  have hfactnn : (0 : ℝ) ≤ 4 + Real.log (T + 3) := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ T + 3 by linarith)
    linarith
  have hfact4 : (4 + Real.log (T + 3)) ^ 4
      ≤ 54 ^ 4 * (T + 3) ^ ((2 : ℝ) / 25) := by
    have h := pow_le_pow_left₀ hfactnn hfact 4
    refine h.trans_eq ?_
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast ((T + 3) ^ ((1 : ℝ) / 50)) 4,
      ← Real.rpow_mul hT3pos.le]
    congr 1
    norm_num
  have hDenpos : 0 < 1536 * Real.log (|T| + 2) * (D159 Cd2 T) ^ 4 := by
    rw [htabs]
    exact mul_pos (mul_pos (by norm_num) (Real.log_pos (by linarith)))
      (pow_pos (D159_pos hCd2pos) 4)
  have hrpowprod : (T + 3) ^ ((1 : ℝ) / 50) * (T + 3) ^ ((5 : ℝ) / 8)
      * (T + 3) ^ ((2 : ℝ) / 25) = (T + 3) ^ ((29 : ℝ) / 40) := by
    rw [← Real.rpow_add hT3pos, ← Real.rpow_add hT3pos]
    congr 1
    norm_num
  have hDenle : 1536 * Real.log (|T| + 2) * (D159 Cd2 T) ^ 4
      ≤ (1536 * 50 * 54 ^ 4 * Cd2 ^ 4) * (T + 3) ^ ((29 : ℝ) / 40) := by
    rw [htabs, hD24]
    calc 1536 * Real.log (T + 2)
          * (Cd2 ^ 4 * (T + 3) ^ ((5 : ℝ) / 8) * (4 + Real.log (T + 3)) ^ 4)
        ≤ 1536 * (50 * (T + 3) ^ ((1 : ℝ) / 50))
          * (Cd2 ^ 4 * (T + 3) ^ ((5 : ℝ) / 8)
            * (54 ^ 4 * (T + 3) ^ ((2 : ℝ) / 25))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hlogT2 (by norm_num)) ?_ ?_ ?_
          · exact mul_le_mul_of_nonneg_left hfact4
              (mul_nonneg (pow_nonneg hCd2pos.le 4)
                (Real.rpow_nonneg hT3pos.le _))
          · exact mul_nonneg
              (mul_nonneg (pow_nonneg hCd2pos.le 4)
                (Real.rpow_nonneg hT3pos.le _)) (pow_nonneg hfactnn 4)
          · exact mul_nonneg (by norm_num)
              (mul_nonneg (by norm_num) (Real.rpow_nonneg hT3pos.le _))
      _ = (1536 * 50 * 54 ^ 4 * Cd2 ^ 4) * (T + 3) ^ ((29 : ℝ) / 40) := by
          have heq : 1536 * (50 * (T + 3) ^ ((1 : ℝ) / 50))
                * (Cd2 ^ 4 * (T + 3) ^ ((5 : ℝ) / 8)
                  * (54 ^ 4 * (T + 3) ^ ((2 : ℝ) / 25)))
              = (1536 * 50 * 54 ^ 4 * Cd2 ^ 4)
                * ((T + 3) ^ ((1 : ℝ) / 50) * (T + 3) ^ ((5 : ℝ) / 8)
                  * (T + 3) ^ ((2 : ℝ) / 25)) := by ring
          rw [heq, hrpowprod]
  rw [delta159, width159]
  exact one_div_le_one_div_of_le hDenpos hDenle

/-- **`delta159(T)·log N` lower bound at `T = (log N)^{4/3}`:** for
`Cd2 ≥ 1`, `L ≥ 8`,
`delta159 Cd2 (L^{4/3})·L ≥ c0·L^{1/30}` with
`c0 = (2·1536·50·54⁴·Cd2⁴)⁻¹`. Indeed `(T+3)^{29/40} ≤ 2·L^{29/30}`
for `T = L^{4/3} ≥ 3`, and `L/L^{29/30} = L^{1/30}`: the exponent
`1 - (4/3)·(29/40) = 1/30 > 0` is exactly where `β = 5/8 < 1` (with the
crude `29/40` in place of `5/8`) makes the balance possible. -/
theorem delta159_mul_log_ge {Cd2 L : ℝ} (hCd2 : 1 ≤ Cd2) (hL : 8 ≤ L) :
    ((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) * L ^ ((1 : ℝ) / 30)
      ≤ delta159 Cd2 (L ^ ((4 : ℝ) / 3)) * L := by
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd2
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  set T : ℝ := L ^ ((4 : ℝ) / 3) with hTdef
  have hTgeL : L ≤ T := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ ((4 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = T := rfl
  have hT3 : (3 : ℝ) ≤ T := by linarith [hL, hTgeL]
  have hTpos : (0 : ℝ) < T := by linarith
  have hδ := delta159_ge hCd2 hT3
  have hCdenpos : (0 : ℝ) < 1536 * 50 * 54 ^ 4 * Cd2 ^ 4 :=
    mul_pos (mul_pos (mul_pos (by norm_num) (by norm_num)) (by norm_num))
      (pow_pos hCd2pos 4)
  have hT3le : (T + 3) ^ ((29 : ℝ) / 40) ≤ 2 * L ^ ((29 : ℝ) / 30) := by
    have h2le : (2 : ℝ) ^ ((29 : ℝ) / 40) ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
        (show (29 : ℝ) / 40 ≤ 1 by norm_num)
      rwa [Real.rpow_one] at h
    have hTeq : T ^ ((29 : ℝ) / 40) = L ^ ((29 : ℝ) / 30) := by
      rw [hTdef, ← Real.rpow_mul hLpos.le]
      congr 1
      norm_num
    calc (T + 3) ^ ((29 : ℝ) / 40) ≤ (2 * T) ^ ((29 : ℝ) / 40) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ ((29 : ℝ) / 40) * T ^ ((29 : ℝ) / 40) :=
          Real.mul_rpow (by norm_num) hTpos.le
      _ ≤ 2 * L ^ ((29 : ℝ) / 30) := by
          rw [hTeq]
          exact mul_le_mul h2le le_rfl (Real.rpow_nonneg hLpos.le _)
            (by norm_num)
  have hDenle : (1536 * 50 * 54 ^ 4 * Cd2 ^ 4) * (T + 3) ^ ((29 : ℝ) / 40)
      ≤ (2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4)) * L ^ ((29 : ℝ) / 30) := by
    calc (1536 * 50 * 54 ^ 4 * Cd2 ^ 4) * (T + 3) ^ ((29 : ℝ) / 40)
        ≤ (1536 * 50 * 54 ^ 4 * Cd2 ^ 4) * (2 * L ^ ((29 : ℝ) / 30)) :=
          mul_le_mul_of_nonneg_left hT3le hCdenpos.le
      _ = (2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4)) * L ^ ((29 : ℝ) / 30) := by ring
  have hδ2 : 1 / ((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4)) * L ^ ((29 : ℝ) / 30))
      ≤ delta159 Cd2 T :=
    (one_div_le_one_div_of_le
      (mul_pos hCdenpos (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < T + 3) _))
      hDenle).trans hδ
  have hsplit : L ^ ((29 : ℝ) / 30) * L ^ ((1 : ℝ) / 30) = L := by
    rw [← Real.rpow_add hLpos, show (29 : ℝ) / 30 + 1 / 30 = 1 by norm_num,
      Real.rpow_one]
  calc ((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) * L ^ ((1 : ℝ) / 30)
      = (1 / ((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4)) * L ^ ((29 : ℝ) / 30)))
        * (L ^ ((29 : ℝ) / 30) * L ^ ((1 : ℝ) / 30)) := by
        field_simp [(mul_pos (by norm_num : (0 : ℝ) < 2) hCdenpos).ne',
          (Real.rpow_pos_of_pos hLpos ((29 : ℝ) / 30)).ne']
    _ = (1 / ((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4)) * L ^ ((29 : ℝ) / 30))) * L := by
        rw [hsplit]
    _ ≤ delta159 Cd2 T * L := mul_le_mul_of_nonneg_right hδ2 hLpos.le

/-- **`K_T` bound with fixed exponent:** for `0 ≤ K`, `0 ≤ A`, `L ≥ 8`,
writing `T = L^{4/3}`,
`K·(4+log(T+2))^A ≤ (K·(100·(A+1)+4)^A·2)·L^{1/75}`.
The log factor is bounded with the `A`-dependent exponent
`ε = (100·(A+1))⁻¹`, so `ε·A ≤ 1/100` and the resulting `L`-exponent
`1/75` is independent of `A` (all `A`-dependence is absorbed into the
constant). -/
theorem KT159_le {A K L : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hL : 8 ≤ L) :
    K * (4 + Real.log (L ^ ((4 : ℝ) / 3) + 2)) ^ A
      ≤ (K * (100 * (A + 1) + 4) ^ A * 2) * L ^ ((1 : ℝ) / 75) := by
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
  set ε : ℝ := (100 * (A + 1))⁻¹ with hεdef
  have hA1pos : (0 : ℝ) < A + 1 := by linarith
  have hεpos : 0 < ε := by rw [hεdef]; positivity
  have hεinv : ε⁻¹ = 100 * (A + 1) := by rw [hεdef, inv_inv]
  have hεA : ε * A ≤ 1 / 100 := by
    have h1 : A / (A + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) hA1pos.le
    have heq : ε * A = (A / (A + 1)) / 100 := by
      rw [hεdef]
      field_simp [hA1pos.ne']
    rw [heq]
    have h100 : (0 : ℝ) < 100 := by norm_num
    calc (A / (A + 1)) / 100 ≤ 1 / 100 := by
          exact div_le_div_of_nonneg_right h1 h100.le
      _ = 1 / 100 := rfl
  have hfact : 4 + Real.log (T + 2) ≤ (100 * (A + 1) + 4) * (T + 2) ^ ε := by
    have h := four_add_log_le_mul_rpow (x := T + 2) (ε := ε)
      (by linarith) hεpos
    rw [hεinv] at h
    have heq : (4 : ℝ) + 100 * (A + 1) = 100 * (A + 1) + 4 := by ring
    rwa [heq] at h
  have hfactnn : (0 : ℝ) ≤ 4 + Real.log (T + 2) := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ T + 2 by linarith)
    linarith
  have hCηnn : (0 : ℝ) ≤ 100 * (A + 1) + 4 := by linarith
  have hpowA : (4 + Real.log (T + 2)) ^ A
      ≤ (100 * (A + 1) + 4) ^ A * (2 * L ^ ((1 : ℝ) / 75)) := by
    have hstep1 : (4 + Real.log (T + 2)) ^ A
        ≤ ((100 * (A + 1) + 4) * (T + 2) ^ ε) ^ A :=
      Real.rpow_le_rpow hfactnn hfact hA
    refine hstep1.trans ?_
    rw [Real.mul_rpow hCηnn (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ T + 2) ε)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hCηnn A)
    have h2T1 : (1 : ℝ) ≤ 2 * T := by linarith
    have hTeq : T ^ ((1 : ℝ) / 100) = L ^ ((1 : ℝ) / 75) := by
      rw [hTdef, ← Real.rpow_mul hLpos.le]
      congr 1
      norm_num
    calc ((T + 2) ^ ε) ^ A = (T + 2) ^ (ε * A) := by
          rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ T + 2)]
      _ ≤ (2 * T) ^ (ε * A) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (mul_nonneg hεpos.le hA)
      _ ≤ (2 * T) ^ ((1 : ℝ) / 100) :=
          Real.rpow_le_rpow_of_exponent_le h2T1 hεA
      _ = (2 : ℝ) ^ ((1 : ℝ) / 100) * T ^ ((1 : ℝ) / 100) :=
          Real.mul_rpow (by norm_num) hTpos.le
      _ ≤ 2 * L ^ ((1 : ℝ) / 75) := by
          rw [hTeq]
          have h2le : (2 : ℝ) ^ ((1 : ℝ) / 100) ≤ 2 := by
            have h := Real.rpow_le_rpow_of_exponent_le
              (show (1 : ℝ) ≤ 2 by norm_num)
              (show (1 : ℝ) / 100 ≤ 1 by norm_num)
            rwa [Real.rpow_one] at h
          exact mul_le_mul h2le le_rfl (Real.rpow_nonneg hLpos.le _)
            (by norm_num)
  calc K * (4 + Real.log (T + 2)) ^ A
      ≤ K * ((100 * (A + 1) + 4) ^ A * (2 * L ^ ((1 : ℝ) / 75))) :=
        mul_le_mul_of_nonneg_left hpowA hK
    _ = (K * (100 * (A + 1) + 4) ^ A * 2) * L ^ ((1 : ℝ) / 75) := by ring

/-- **Balance at `T(N) = (log N)^{4/3}`:** there are `C, N0` (depending
on `Cd2, A, K, Cp`) such that for all `N ≥ N0`,
`contourErr159 Cd2 A K Cp N ((log N)^{4/3}) ≤ C·N/(log N)^{1/3}`.
Termwise: (a) Perron `Cp·N·(1+log N)/T ≤ 2·Cp·N/(log N)^{1/3}` for
`log N ≥ 1`; (b) vertical: with `δ = delta159 Cd2 T`,
`N^{1-δ} = N·exp(-δ·log N)`, `δ·log N ≥ c0·(log N)^{1/30} → ∞`
(`delta159_mul_log_ge`), and
`T·K_T·(log N)^{1/3} ≲ (log N)² ≲ (δ·log N)^{60}`, so
`T·K_T·(log N)^{1/3}·exp(-δ·log N) → 0` by
`Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero`, hence `≤ 1`
eventually; (c) horizontal: `K_T·(log N)^{1/3}/T ≲ (log N)^{-74/75} ≤ 1`
by `KT159_le`. This is where `β = 5/8 < 1` is used: at
`T = (log N)^{4/3}`, `δ(T)·log N ≍ (log N)^{1/6}/polylog → ∞`, unlike
Phase 157's `β = 5/4` where the analogous quantity tended to `0`. -/
theorem exists_contourErr159_le_div_log_rpow {Cd2 A K Cp : ℝ}
    (hCd2 : 1 ≤ Cd2) (hA : 0 ≤ A) (hK : 0 < K) (hCp : 0 ≤ Cp) :
    ∃ C : ℝ, ∃ N0 : ℕ, ∀ N ≥ N0, 8 ≤ Real.log (N : ℝ) ∧
      contourErr159 Cd2 A K Cp N (Real.log (N : ℝ) ^ ((4 : ℝ) / 3))
        ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd2
  have hCdenpos : (0 : ℝ) < 1536 * 50 * 54 ^ 4 * Cd2 ^ 4 :=
    mul_pos (mul_pos (mul_pos (by norm_num) (by norm_num)) (by norm_num))
      (pow_pos hCd2pos 4)
  have hc0pos : (0 : ℝ) < (2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹ :=
    inv_pos.mpr (mul_pos (by norm_num) hCdenpos)
  have hCkpos : (0 : ℝ) < K * (100 * (A + 1) + 4) ^ A * 2 :=
    mul_pos (mul_pos hK
      (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 100 * (A + 1) + 4) A))
      (by norm_num)
  have hlogtend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbase : ∀ᶠ N : ℕ in atTop, 8 ≤ Real.log (N : ℝ) :=
    hlogtend.eventually_ge_atTop 8
  -- `delta159(T)·log N → ∞`, via the explicit `c0·L^{1/30}` lower bound.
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
        * (K * (4 + Real.log (Real.log (N : ℝ) ^ ((4 : ℝ) / 3) + 2)) ^ A)
        * Real.log (N : ℝ) ^ ((1 : ℝ) / 3)
        * Real.exp (-(delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3))
          * Real.log (N : ℝ)))) atTop (𝓝 0) := by
    refine squeeze_zero'
      (g := fun N : ℕ => (K * (100 * (A + 1) + 4) ^ A * 2
          * (((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) ^ 60)⁻¹)
        * ((delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3))
            * Real.log (N : ℝ)) ^ 60
          * Real.exp (-(delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3))
            * Real.log (N : ℝ))))) ?_ ?_ ?_
    · filter_upwards [hbase] with N hN8
      have hLpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith
      have hTnn : (0 : ℝ) ≤ Real.log (N : ℝ) ^ ((4 : ℝ) / 3) :=
        Real.rpow_nonneg hLpos.le _
      have hKTnn : (0 : ℝ)
          ≤ K * (4 + Real.log (Real.log (N : ℝ) ^ ((4 : ℝ) / 3) + 2)) ^ A := by
        have hlognn : (0 : ℝ)
            ≤ Real.log (Real.log (N : ℝ) ^ ((4 : ℝ) / 3) + 2) :=
          Real.log_nonneg (by linarith [hTnn])
        exact mul_nonneg hK.le (Real.rpow_nonneg (by linarith) _)
      exact mul_nonneg
        (mul_nonneg (mul_nonneg hTnn hKTnn) (Real.rpow_nonneg hLpos.le _))
        (Real.exp_pos _).le
    · filter_upwards [hbase] with N hN8
      set L : ℝ := Real.log (N : ℝ) with hLdef
      have hLpos : (0 : ℝ) < L := by linarith
      have hL1 : (1 : ℝ) ≤ L := by linarith
      have hKT := KT159_le (A := A) (K := K) (L := L) hK.le hA hN8
      have hδL := delta159_mul_log_ge (Cd2 := Cd2) (L := L) hCd2 hN8
      have hL2le : L ^ 2 ≤ ((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹ ^ 60)⁻¹
          * (delta159 Cd2 (L ^ ((4 : ℝ) / 3)) * L) ^ 60 := by
        have hpow := pow_le_pow_left₀
          (mul_nonneg hc0pos.le (Real.rpow_nonneg hLpos.le _)) hδL 60
        have heq : ((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹
            * L ^ ((1 : ℝ) / 30)) ^ 60
            = ((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) ^ 60 * L ^ 2 := by
          rw [mul_pow]
          congr 1
          rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 30)) 60,
            ← Real.rpow_mul hLpos.le,
            show (1 : ℝ) / 30 * ((60 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
        rw [heq] at hpow
        have hc60pos : (0 : ℝ)
            < ((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) ^ 60 :=
          pow_pos hc0pos 60
        calc L ^ 2 = (((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) ^ 60)⁻¹
              * (((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) ^ 60 * L ^ 2) := by
              have htmp : (((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) ^ 60)⁻¹
                  * (((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) ^ 60 * L ^ 2)
                  = L ^ 2 := by
                rw [← mul_assoc, inv_mul_cancel₀ hc60pos.ne', one_mul]
              exact htmp.symm
          _ ≤ (((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) ^ 60)⁻¹
              * (delta159 Cd2 (L ^ ((4 : ℝ) / 3)) * L) ^ 60 :=
              mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hc60pos.le)
      have hpre : L ^ ((4 : ℝ) / 3)
            * (K * (4 + Real.log (L ^ ((4 : ℝ) / 3) + 2)) ^ A)
            * L ^ ((1 : ℝ) / 3)
          ≤ (K * (100 * (A + 1) + 4) ^ A * 2) * L ^ 2 := by
        have hTnn : (0 : ℝ) ≤ L ^ ((4 : ℝ) / 3) :=
          Real.rpow_nonneg hLpos.le _
        have hL13nn : (0 : ℝ) ≤ L ^ ((1 : ℝ) / 3) :=
          Real.rpow_nonneg hLpos.le _
        calc L ^ ((4 : ℝ) / 3)
              * (K * (4 + Real.log (L ^ ((4 : ℝ) / 3) + 2)) ^ A)
              * L ^ ((1 : ℝ) / 3)
            ≤ L ^ ((4 : ℝ) / 3)
              * ((K * (100 * (A + 1) + 4) ^ A * 2) * L ^ ((1 : ℝ) / 75))
              * L ^ ((1 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hKT hTnn) hL13nn
          _ = (K * (100 * (A + 1) + 4) ^ A * 2) * L ^ ((42 : ℝ) / 25) := by
              have hrp : L ^ ((4 : ℝ) / 3) * L ^ ((1 : ℝ) / 75)
                  * L ^ ((1 : ℝ) / 3) = L ^ ((42 : ℝ) / 25) := by
                rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
                congr 1
                norm_num
              calc L ^ ((4 : ℝ) / 3)
                    * ((K * (100 * (A + 1) + 4) ^ A * 2) * L ^ ((1 : ℝ) / 75))
                    * L ^ ((1 : ℝ) / 3)
                  = (K * (100 * (A + 1) + 4) ^ A * 2)
                    * (L ^ ((4 : ℝ) / 3) * L ^ ((1 : ℝ) / 75)
                      * L ^ ((1 : ℝ) / 3)) := by ring
                _ = (K * (100 * (A + 1) + 4) ^ A * 2) * L ^ ((42 : ℝ) / 25) := by
                    rw [hrp]
          _ ≤ (K * (100 * (A + 1) + 4) ^ A * 2) * L ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ hCkpos.le
              have h := Real.rpow_le_rpow_of_exponent_le hL1
                (show (42 : ℝ) / 25 ≤ ((2 : ℕ) : ℝ) by norm_num)
              rwa [Real.rpow_natCast] at h
      calc L ^ ((4 : ℝ) / 3)
            * (K * (4 + Real.log (L ^ ((4 : ℝ) / 3) + 2)) ^ A)
            * L ^ ((1 : ℝ) / 3)
            * Real.exp (-(delta159 Cd2 (L ^ ((4 : ℝ) / 3)) * L))
          ≤ ((K * (100 * (A + 1) + 4) ^ A * 2) * L ^ 2)
            * Real.exp (-(delta159 Cd2 (L ^ ((4 : ℝ) / 3)) * L)) :=
            mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
        _ ≤ ((K * (100 * (A + 1) + 4) ^ A * 2)
            * (((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹ ^ 60)⁻¹
              * (delta159 Cd2 (L ^ ((4 : ℝ) / 3)) * L) ^ 60))
            * Real.exp (-(delta159 Cd2 (L ^ ((4 : ℝ) / 3)) * L)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hL2le hCkpos.le) (Real.exp_pos _).le
        _ = (K * (100 * (A + 1) + 4) ^ A * 2
            * (((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹) ^ 60)⁻¹)
            * ((delta159 Cd2 (L ^ ((4 : ℝ) / 3)) * L) ^ 60
              * Real.exp (-(delta159 Cd2 (L ^ ((4 : ℝ) / 3)) * L))) := by ring
    · have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 60).comp hδtend
      have h2 := h.const_mul (K * (100 * (A + 1) + 4) ^ A * 2
        * ((2 * (1536 * 50 * 54 ^ 4 * Cd2 ^ 4))⁻¹ ^ 60)⁻¹)
      simpa using h2
  have hSev : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) ^ ((4 : ℝ) / 3)
        * (K * (4 + Real.log (Real.log (N : ℝ) ^ ((4 : ℝ) / 3) + 2)) ^ A)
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
            * (K * (4 + Real.log (Real.log (N : ℝ) ^ ((4 : ℝ) / 3) + 2)) ^ A)
            / (1 - delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))))
        ≤ ((2 * Real.pi)⁻¹ * 4) * (N : ℝ)
          / Real.log (N : ℝ) ^ ((1 : ℝ) / 3) := by
    filter_upwards [hbase, hSev] with N hN8 hSle
    set L : ℝ := Real.log (N : ℝ) with hLdef
    set δ : ℝ := delta159 Cd2 (L ^ ((4 : ℝ) / 3)) with hδdef
    set Sval : ℝ := L ^ ((4 : ℝ) / 3)
      * (K * (4 + Real.log (L ^ ((4 : ℝ) / 3) + 2)) ^ A)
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
    have hKTnn : (0 : ℝ)
        ≤ K * (4 + Real.log (L ^ ((4 : ℝ) / 3) + 2)) ^ A := by
      have hlognn : (0 : ℝ) ≤ Real.log (L ^ ((4 : ℝ) / 3) + 2) :=
        Real.log_nonneg (by linarith [hTpos])
      exact mul_nonneg hK.le (Real.rpow_nonneg (by linarith) _)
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
            * (K * (4 + Real.log (L ^ ((4 : ℝ) / 3) + 2)) ^ A) / (1 - δ)))
        = ((2 * Real.pi)⁻¹ * 2 * (1 - δ)⁻¹ * Sval)
          * ((N : ℝ) / L ^ ((1 : ℝ) / 3)) := by
      rw [hNpow, hSdef]
      field_simp [h1δpos.ne', (Real.rpow_pos_of_pos hLpos _).ne']
    calc (2 * Real.pi)⁻¹ * ((2 * L ^ ((4 : ℝ) / 3))
          * ((N : ℝ) ^ (1 - δ)
            * (K * (4 + Real.log (L ^ ((4 : ℝ) / 3) + 2)) ^ A) / (1 - δ)))
        = ((2 * Real.pi)⁻¹ * 2 * (1 - δ)⁻¹ * Sval)
          * ((N : ℝ) / L ^ ((1 : ℝ) / 3)) := hExprEq
      _ ≤ ((2 * Real.pi)⁻¹ * 2 * 2 * 1) * ((N : ℝ) / L ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right hcoeff
            (div_nonneg (Nat.cast_nonneg N) (Real.rpow_nonneg hLpos.le _))
      _ = ((2 * Real.pi)⁻¹ * 4) * (N : ℝ) / L ^ ((1 : ℝ) / 3) := by ring
  -- (c) Horizontal terms.
  have hHev : ∀ᶠ N : ℕ in atTop,
      (2 * Real.pi)⁻¹ * (4 * (Real.exp 1 * (N : ℝ)
          * (K * (4 + Real.log (Real.log (N : ℝ) ^ ((4 : ℝ) / 3) + 2)) ^ A)
          / Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))
        ≤ ((2 * Real.pi)⁻¹ * 4 * Real.exp 1
            * (K * (100 * (A + 1) + 4) ^ A * 2)) * (N : ℝ)
          / Real.log (N : ℝ) ^ ((1 : ℝ) / 3) := by
    filter_upwards [hbase] with N hN8
    set L : ℝ := Real.log (N : ℝ) with hLdef
    have hLpos : (0 : ℝ) < L := by linarith
    have hL1 : (1 : ℝ) ≤ L := by linarith
    have hTpos : (0 : ℝ) < L ^ ((4 : ℝ) / 3) :=
      Real.rpow_pos_of_pos hLpos _
    have hKT := KT159_le (A := A) (K := K) (L := L) hK.le hA hN8
    have hfactor : (K * (4 + Real.log (L ^ ((4 : ℝ) / 3) + 2)) ^ A)
          * L ^ ((1 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)
        ≤ K * (100 * (A + 1) + 4) ^ A * 2 := by
      have hL13nn : (0 : ℝ) ≤ L ^ ((1 : ℝ) / 3) :=
        Real.rpow_nonneg hLpos.le _
      calc (K * (4 + Real.log (L ^ ((4 : ℝ) / 3) + 2)) ^ A)
            * L ^ ((1 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)
          ≤ ((K * (100 * (A + 1) + 4) ^ A * 2) * L ^ ((1 : ℝ) / 75))
            * L ^ ((1 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) :=
            (div_le_div_iff_of_pos_right hTpos).mpr
              (mul_le_mul_of_nonneg_right hKT hL13nn)
        _ = (K * (100 * (A + 1) + 4) ^ A * 2) * L ^ ((-74 : ℝ) / 75) := by
            have hrp : L ^ ((1 : ℝ) / 75) * L ^ ((1 : ℝ) / 3)
                / L ^ ((4 : ℝ) / 3) = L ^ ((-74 : ℝ) / 75) := by
              rw [← Real.rpow_add hLpos, ← Real.rpow_sub hLpos]
              congr 1
              norm_num
            calc ((K * (100 * (A + 1) + 4) ^ A * 2) * L ^ ((1 : ℝ) / 75))
                  * L ^ ((1 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)
                = (K * (100 * (A + 1) + 4) ^ A * 2)
                  * (L ^ ((1 : ℝ) / 75) * L ^ ((1 : ℝ) / 3)
                    / L ^ ((4 : ℝ) / 3)) := by ring
              _ = (K * (100 * (A + 1) + 4) ^ A * 2) * L ^ ((-74 : ℝ) / 75) := by
                  rw [hrp]
        _ ≤ (K * (100 * (A + 1) + 4) ^ A * 2) * 1 :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num))
              hCkpos.le
        _ = K * (100 * (A + 1) + 4) ^ A * 2 := mul_one _
    have hcoeffnn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ * 4 * Real.exp 1 := by positivity
    have hExprEq : (2 * Real.pi)⁻¹ * (4 * (Real.exp 1 * (N : ℝ)
          * (K * (4 + Real.log (L ^ ((4 : ℝ) / 3) + 2)) ^ A)
          / L ^ ((4 : ℝ) / 3)))
        = (((2 * Real.pi)⁻¹ * 4 * Real.exp 1)
            * ((K * (4 + Real.log (L ^ ((4 : ℝ) / 3) + 2)) ^ A)
              * L ^ ((1 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)))
          * ((N : ℝ) / L ^ ((1 : ℝ) / 3)) := by
      field_simp [hTpos.ne', (Real.rpow_pos_of_pos hLpos _).ne']
    calc (2 * Real.pi)⁻¹ * (4 * (Real.exp 1 * (N : ℝ)
          * (K * (4 + Real.log (L ^ ((4 : ℝ) / 3) + 2)) ^ A)
          / L ^ ((4 : ℝ) / 3)))
        = (((2 * Real.pi)⁻¹ * 4 * Real.exp 1)
            * ((K * (4 + Real.log (L ^ ((4 : ℝ) / 3) + 2)) ^ A)
              * L ^ ((1 : ℝ) / 3) / L ^ ((4 : ℝ) / 3)))
          * ((N : ℝ) / L ^ ((1 : ℝ) / 3)) := hExprEq
      _ ≤ (((2 * Real.pi)⁻¹ * 4 * Real.exp 1)
            * (K * (100 * (A + 1) + 4) ^ A * 2))
          * ((N : ℝ) / L ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfactor hcoeffnn)
            (div_nonneg (Nat.cast_nonneg N) (Real.rpow_nonneg hLpos.le _))
      _ = ((2 * Real.pi)⁻¹ * 4 * Real.exp 1
            * (K * (100 * (A + 1) + 4) ^ A * 2)) * (N : ℝ)
          / L ^ ((1 : ℝ) / 3) := by ring
  -- Combine the three termwise bounds.
  have hev : ∀ᶠ N : ℕ in atTop, 8 ≤ Real.log (N : ℝ) ∧
      contourErr159 Cd2 A K Cp N (Real.log (N : ℝ) ^ ((4 : ℝ) / 3))
        ≤ (2 * Cp + (2 * Real.pi)⁻¹ * 4
            + (2 * Real.pi)⁻¹ * 4 * Real.exp 1
              * (K * (100 * (A + 1) + 4) ^ A * 2))
          * (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) / 3) := by
    filter_upwards [hbase, hPev, hVev, hHev] with N h8 hP hV hH
    refine ⟨h8, ?_⟩
    rw [contourErr159]
    have hdecomp : Cp * (N : ℝ) * (1 + Real.log (N : ℝ))
          / Real.log (N : ℝ) ^ ((4 : ℝ) / 3)
          + (2 * Real.pi)⁻¹ * ((2 * Real.log (N : ℝ) ^ ((4 : ℝ) / 3))
            * ((N : ℝ) ^ (1 - delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))
              * (K * (4 + Real.log (Real.log (N : ℝ) ^ ((4 : ℝ) / 3) + 2)) ^ A)
              / (1 - delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3))))
            + 4 * (Real.exp 1 * (N : ℝ)
              * (K * (4 + Real.log (Real.log (N : ℝ) ^ ((4 : ℝ) / 3) + 2)) ^ A)
              / Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))
        = Cp * (N : ℝ) * (1 + Real.log (N : ℝ))
            / Real.log (N : ℝ) ^ ((4 : ℝ) / 3)
          + (2 * Real.pi)⁻¹ * ((2 * Real.log (N : ℝ) ^ ((4 : ℝ) / 3))
            * ((N : ℝ) ^ (1 - delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))
              * (K * (4 + Real.log (Real.log (N : ℝ) ^ ((4 : ℝ) / 3) + 2)) ^ A)
              / (1 - delta159 Cd2 (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)))))
          + (2 * Real.pi)⁻¹ * (4 * (Real.exp 1 * (N : ℝ)
              * (K * (4 + Real.log (Real.log (N : ℝ) ^ ((4 : ℝ) / 3) + 2)) ^ A)
              / Real.log (N : ℝ) ^ ((4 : ℝ) / 3))) := by ring
    rw [hdecomp]
    exact (add_le_add (add_le_add hP hV) hH).trans_eq (by ring)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  exact ⟨2 * Cp + (2 * Real.pi)⁻¹ * 4
      + (2 * Real.pi)⁻¹ * 4 * Real.exp 1
        * (K * (100 * (A + 1) + 4) ^ A * 2), N0,
    fun N hN => hN0 N hN⟩

/-- **Headline conditional Mertens rate at `β = 5/8`:** under
`ZetaInvBoundHyp159 Cd2 A K` and `PerronHyp157 Cp` (both named, open
missing inputs), there are `C` and `N0` depending on
`Cd2, A, K, Cp` such that for all `N ≥ N0`,
`|mertensReal N| ≤ C·N/(log N)^{1/3}` (real `rpow` exponent `1/3`).
No unconditional rate is claimed. -/
theorem exists_mertensReal_abs_le_div_log_rpow {Cd2 A K Cp : ℝ}
    (hCd2 : 1 ≤ Cd2) (hA : 0 ≤ A) (hK : 0 < K) (hCp : 0 ≤ Cp)
    (hζ : ZetaInvBoundHyp159 Cd2 A K) (hP : PerronHyp157 Cp) :
    ∃ C : ℝ, ∃ N0 : ℕ, ∀ N ≥ N0,
      |mertensReal N| ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨C, N0, hbal⟩ :=
    exists_contourErr159_le_div_log_rpow hCd2 hA hK hCp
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
  exact (mertensReal_abs_le_contourErr159 hCd2 hA hK hCp hζ hP hN3 hT2).trans
    hbalN.2

end ProofGen.Erdos479
