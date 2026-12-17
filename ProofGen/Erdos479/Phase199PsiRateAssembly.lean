module

public import ProofGen.Erdos479.Phase198VerticalIntegral
public import ProofGen.Erdos479.Phase179PerronRect

/-!
# Erdős Problem 479: Phase 199 — ψ-rate assembly from the `c/(log T)²`
zero-free region

## Goal

Phase 173's target

`psiRate173 : ∃ C > 0, ∃ X₀, ∀ X ≥ X₀, |ψ(X) − X| ≤ C·X/(log X)²`

is attacked at the **unconditional** zero-free width of Phase 197
(`exists_riemannZeta_ne_zero_log_sq197`):

`ζ s ≠ 0` for `|Im s| ≥ 2` and `Re s ≥ 1 − c/(log(|Im s|+2))²`.

With `T = (log X)⁴` and the shifted abscissa
`σ₀(T) = 1 − c/(2·(log(T+2))²)` the balance is:

* `δ(T)·log X = c·log X / (32·(log log X)²) → ∞`, so `X^{1−δ}` decays faster
  than any fixed power of `log X` (this file's `exists_exp_neg_div_log_sq_mul_pow_le199`);
* the Perron term `200·X(1+log X)²/T` is `≤ 800·X/(log X)²`
  (`perron_term_balance199`);
* the left edge costs `X^{σ₀}` times the **vertical integral** of `‖ζ'/ζ‖`
  on the line (this file's `integral_norm_perronIntegrand_le199`), and the
  balance gives `≤ K·X/(log X)²` (`left_edge_balance199`).

## The single named input

`VerticalLogDerivBound199 Cv` (below) is the one input of this phase. It
bundles, with a **single** constant `c > 0`:

1. the Phase 197 zero-free region of width `c/(log)²` (for `|Im| ≥ 2`);
2. the vertical-integral bound for `‖ζ'/ζ‖` on the shifted line
   `Re = 1 − c/(2·(log(T+2))²)`, `3 ≤ T`, on a zero-free segment,
   `∫_{−T}^{T} ‖ζ'/ζ(σ₀+it)‖ dt ≤ Cv·T·(log(T+2))²` (mirroring Phase 198's
   `ZeroSumIntegralHyp198`, which is the analogous input one unit to the
   right).

The constant `c` is existential in Phase 197, so it is bound inside the
predicate; the line bound and the zero-free region then refer to the same
`c` (this is exactly what the balance uses).

## What is delivered here (Tier B)

Proved in this file:

* `VerticalLogDerivBound199` (named input), `delta199`, `sigma199`,
  `height199`;
* `sigma199_mem_zfr`: the shifted line lies in the Phase 197 zero-free
  region (`Re ≥ 1 − c/log²(|Im|+2)` is implied by `Re ≥ 1 − c/(2 log²(T+2))`
  for `|Im| ≤ T`);
* `sigma199_half`: `σ₀ ≥ 1/2` once `c ≤ log²(T+2)`;
* `exists_exp_neg_div_log_sq_mul_pow_le199`: the balance core
  `exp(−εL/(log L)²)·(1+L)^k ≤ C/L²`;
* `line199`/`continuousAt_line199`: the parametrized vertical line;
* `integral_norm_perronIntegrand_le199`: the vertical piece
  `∫ ‖X^s/s·(−ζ'/ζ)‖ ≤ 2·X^{σ₀}·Cv·T·log²(T+2)` on the left edge, from the
  named input;
* `left_edge_balance199`: combining the two,
  `2·X^{σ₀}·Cv·T·log²(T+2) ≤ K·X/(log X)²` at `T = (log X)⁴`;
* `perron_term_balance199`: `200·X(1+log X)²/T ≤ 800·X/(log X)²`;
* `zf_rect199`: the closed rectangle `[σ₀, c'] × [−T,T]` is zero-free away
  from `s = 1` (Phase 197 for `|Im| ≥ 2`, plus the compact-piece
  nonvanishing) — this discharges the `hZF` input of Phase 179's
  `norm_perron_edge179`;
* `contour_error_balance199`: the Perron term plus the left-edge term is
  `≤ K·X/(log X)²`, i.e. the two analytic pieces this file controls sum to
  the target rate.

## Remaining assembly gap (precisely)

To turn these pieces into `psiRate173` one still needs:

1. **Rectangle zero-freeness for `|Im| ≤ 2`.** Phase 197 only covers
   `|Im| ≥ 2`; on the compact piece `|Im| ≤ 2`, `Re ∈ [1/2, 2]` the
   nonvanishing of `ζ` is not formalized (the first nontrivial zero has
   `|Im| ≈ 14`). Phase 178 handled the same gap with its named
   `SmallLogDerivHyp178`.
2. **Pointwise strip bound on the horizontal edges.** The two horizontal
   edges need `‖ζ'/ζ(σ ± iT)‖ ≤ K·log²(T+2)` for `σ ∈ [σ₀, c]`; this is the
   local zero-count gap documented in Phase 198 (`ZeroSumIntegralHyp198`).
3. The contour assembly itself: `perron_corrected179` plus
   `norm_perron_edge179` (both in Phase 179, parametric in `σ₀`, `c`, `T`)
   wired to `σ₀ = sigma199 c T` and `T = height199 X`, then the final
   `Λ(X)/2` absorption exactly as in `psiRate_of_sharp179`.

Erdős 479 remains open; no unconditional rate is claimed. No `sorry`/
`admit`/`native_decide`/axioms are used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology ArithmeticFunction

noncomputable section

/-! ## 1. The single named input -/

/-- **Named input (Phase 199).** There is `c > 0` such that

1. (Phase 197 zero-free region) `ζ s ≠ 0` for `|Im s| ≥ 2` and
   `Re s ≥ 1 − c/(log(|Im s|+2))²`;
2. (vertical integral on the shifted line) for `3 ≤ T`, every
   `σ₀ ∈ [1 − c/(2·(log(T+2))²), 2]` whose segment `[σ₀−iT, σ₀+iT]` is
   zero-free satisfies
   `∫_{−T}^{T} ‖ζ'/ζ(σ₀+it)‖ dt ≤ Cv·T·(log(T+2))²`.

This mirrors Phase 198's `ZeroSumIntegralHyp198` (same integral, at
`σ₀ ≥ 3/2`); here the line is shifted by `c/(2 log² T)` instead. The
small-`|Im|` nonvanishing and the horizontal-edge pointwise bound are **not**
included (see the module docs, assembly gap 1–2). -/
def VerticalLogDerivBound199 (Cv : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    (∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re → riemannZeta s ≠ 0) ∧
    (∀ (σ₀ T : ℝ), 1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ → σ₀ ≤ 2 → 3 ≤ T →
      (∀ t : ℝ, |t| ≤ T → riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) →
      (∫ t in (-T)..T, ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ Cv * T * (Real.log (T + 2)) ^ 2)

/-! ## 2. Shifted abscissa and balance height -/

/-- Distance of the shifted line from `Re s = 1`: `δ(T) = c/(2·(log(T+2))²)`. -/
noncomputable def delta199 (c T : ℝ) : ℝ := c / (2 * (Real.log (T + 2)) ^ 2)

/-- Shifted abscissa `σ₀(T) = 1 − δ(T) = 1 − c/(2·(log(T+2))²)`. -/
noncomputable def sigma199 (c T : ℝ) : ℝ := 1 - delta199 c T

/-- Balance height `T(X) = (log X)^4`. -/
noncomputable def height199 (X : ℕ) : ℝ := (Real.log (X : ℝ)) ^ 4

theorem delta199_pos {c T : ℝ} (hc : 0 < c) (hT : -1 < T) : 0 < delta199 c T := by
  have hLpos : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  rw [delta199]
  positivity

theorem delta199_nonneg {c T : ℝ} (hc : 0 ≤ c) : 0 ≤ delta199 c T := by
  rw [delta199]
  have : 0 ≤ (Real.log (T + 2)) ^ 2 := sq_nonneg _
  positivity

theorem sigma199_lt_one {c T : ℝ} (hc : 0 < c) (hT : -1 < T) : sigma199 c T < 1 := by
  have h := delta199_pos hc hT
  rw [sigma199]
  linarith

theorem sigma199_le_one {c T : ℝ} (hc : 0 ≤ c) : sigma199 c T ≤ 1 := by
  have h := delta199_nonneg (T := T) hc
  rw [sigma199]
  linarith

/-- `σ₀ ≥ 1/2` as soon as `c ≤ log²(T+2)`. -/
theorem sigma199_half {c T : ℝ} (_hc : 0 < c) (hT : -1 < T)
    (hcT : c ≤ (Real.log (T + 2)) ^ 2) : 1 / 2 ≤ sigma199 c T := by
  have hLpos : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hL2pos : (0 : ℝ) < (Real.log (T + 2)) ^ 2 := by positivity
  have hden : (0 : ℝ) < 2 * (Real.log (T + 2)) ^ 2 := by positivity
  have hd : delta199 c T ≤ 1 / 2 := by
    rw [delta199, div_le_iff₀ hden]
    linarith
  rw [sigma199]
  linarith

/-- **Membership in the Phase 197 zero-free region.** For `|Im s| ≤ T` with
`Re s ≥ sigma199 c T` we have `Re s ≥ 1 − c₀/(log(|Im s|+2))²` whenever
`c ≤ 2·c₀`. -/
theorem sigma199_mem_zfr {c c₀ T : ℝ} (hcc : c ≤ 2 * c₀) (hT : -1 < T) :
    1 - c₀ / (Real.log (T + 2)) ^ 2 ≤ sigma199 c T := by
  have hLpos : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hL2pos : (0 : ℝ) < (Real.log (T + 2)) ^ 2 := by positivity
  have hden : (0 : ℝ) < 2 * (Real.log (T + 2)) ^ 2 := by positivity
  have h : delta199 c T ≤ c₀ / (Real.log (T + 2)) ^ 2 := by
    rw [delta199, div_le_iff₀ hden]
    have h2 : c₀ / (Real.log (T + 2)) ^ 2 * (2 * (Real.log (T + 2)) ^ 2) = 2 * c₀ := by
      field_simp
    rw [h2]
    exact hcc
  rw [sigma199]
  linarith

/-! ## 3. Balance core: `exp(−εL/log²L)` beats every power of `log` -/

/-- **Balance core.** For `ε > 0` and `k ≥ 0` there is `C > 0` with
`exp(−εL/(log L)²)·(1+L)^k ≤ C/L²` for all `L ≥ 2`.

Proof: `(log L)³ = o(L)`, so `(k+2)·log L ≤ εL/(log L)²` eventually;
then `exp(−εL/(log L)²) ≤ L^{−(k+2)}` and
`L^{−(k+2)}(1+L)^k ≤ 2^k/L²`. -/
theorem exists_exp_neg_div_log_sq_mul_pow_le199 {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 2 ≤ L →
      Real.exp (-(ε * L / (Real.log L) ^ 2)) * (1 + L) ^ k ≤ C / L ^ 2 := by
  have hlit : (fun x : ℝ => Real.log x ^ 3) =o[atTop] (fun x : ℝ => x) :=
    Real.isLittleO_pow_log_id_atTop
  rw [Asymptotics.isLittleO_iff] at hlit
  have hε' : 0 < ε / ((k : ℝ) + 2) := by positivity
  have hev : ∀ᶠ L : ℝ in atTop, (Real.log L) ^ 3 ≤ (ε / ((k : ℝ) + 2)) * L := by
    have h := hlit hε'
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hlog : (0 : ℝ) ≤ Real.log L := Real.log_nonneg hL1
    rw [Real.norm_of_nonneg (pow_nonneg hlog 3),
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ L)] at hL
    exact hL
  have hkey : ∀ᶠ L : ℝ in atTop, ((k : ℝ) + 2) * Real.log L ≤ ε * L / (Real.log L) ^ 2 := by
    filter_upwards [hev, eventually_ge_atTop (3 : ℝ)] with L hL hL2
    have hLpos : (0 : ℝ) < L := by linarith
    have hlogpos : (0 : ℝ) < Real.log L := Real.log_pos (by linarith)
    have hlog1 : (1 : ℝ) ≤ Real.log L := by
      rw [Real.le_log_iff_exp_le hLpos]
      have hexp : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
      linarith
    have hlog2 : (1 : ℝ) ≤ (Real.log L) ^ 2 := by nlinarith
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by linarith
    have h1 : ((k : ℝ) + 2) * (Real.log L) ^ 3 ≤ ((k : ℝ) + 2) * ((ε / ((k : ℝ) + 2)) * L) :=
      mul_le_mul_of_nonneg_left hL hk2.le
    have h2 : ((k : ℝ) + 2) * ((ε / ((k : ℝ) + 2)) * L) = ε * L := by
      field_simp
    have hmul : ((k : ℝ) + 2) * Real.log L ≤ ((k : ℝ) + 2) * (Real.log L) ^ 3 := by
      nlinarith [mul_nonneg hk2.le hlogpos.le]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Real.log L) ^ 2)]
    linarith
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hkey
  refine ⟨max (2 ^ k) ((1 + max L₀ 2) ^ k * (max L₀ 2) ^ 2), ?_, fun L hL => ?_⟩
  · have h1 : (0 : ℝ) < 2 ^ k := pow_pos (by norm_num) k
    have h2 : (0 : ℝ) < (1 + max L₀ 2) ^ k * (max L₀ 2) ^ 2 := by
      have h4 : (0 : ℝ) < max L₀ 2 := lt_of_lt_of_le (by norm_num) (le_max_right L₀ (2 : ℝ))
      have h3 : (0 : ℝ) < 1 + max L₀ 2 := by linarith
      exact mul_pos (pow_pos h3 k) (pow_pos h4 2)
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  · have hLpos : (0 : ℝ) < L := by linarith
    have hlogpos : (0 : ℝ) < Real.log L := Real.log_pos (by linarith)
    by_cases hcase : L₀ ≤ L
    · have hk' := hL₀ L hcase
      have hexp : Real.exp (-(ε * L / (Real.log L) ^ 2)) ≤ (L ^ ((k : ℝ) + 2))⁻¹ := by
        have hmono : Real.exp (-(ε * L / (Real.log L) ^ 2))
            ≤ Real.exp (-(((k : ℝ) + 2) * Real.log L)) :=
          Real.exp_le_exp.mpr (by linarith)
        refine hmono.trans_eq ?_
        rw [← Real.rpow_neg hLpos.le, Real.rpow_def_of_pos hLpos]
        ring
      have hstep : (L ^ ((k : ℝ) + 2))⁻¹ * (1 + L) ^ k ≤ 2 ^ k / L ^ 2 := by
        have h1 : (1 + L) ^ k ≤ (2 * L) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith) k
        have h2 : (0 : ℝ) ≤ (L ^ ((k : ℝ) + 2))⁻¹ := by positivity
        calc (L ^ ((k : ℝ) + 2))⁻¹ * (1 + L) ^ k
            ≤ (L ^ ((k : ℝ) + 2))⁻¹ * (2 * L) ^ k :=
              mul_le_mul_of_nonneg_left h1 h2
          _ = 2 ^ k / L ^ 2 := by
              rw [mul_pow, ← Real.rpow_neg hLpos.le]
              have hLk : L ^ k = L ^ (k : ℝ) := (Real.rpow_natCast L k).symm
              rw [hLk]
              calc L ^ (-((k : ℝ) + 2)) * (2 ^ k * L ^ (k : ℝ))
                  = 2 ^ k * (L ^ (-((k : ℝ) + 2)) * L ^ (k : ℝ)) := by ring
                _ = 2 ^ k * L ^ (-2 : ℝ) := by
                    rw [← Real.rpow_add hLpos]
                    congr 2
                    ring
                _ = 2 ^ k / L ^ 2 := by
                    rw [Real.rpow_neg hLpos.le]
                    congr 1
                    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc Real.exp (-(ε * L / (Real.log L) ^ 2)) * (1 + L) ^ k
          ≤ (L ^ ((k : ℝ) + 2))⁻¹ * (1 + L) ^ k :=
            mul_le_mul_of_nonneg_right hexp (by positivity)
        _ ≤ 2 ^ k / L ^ 2 := hstep
        _ ≤ max (2 ^ k) ((1 + max L₀ 2) ^ k * (max L₀ 2) ^ 2) / L ^ 2 := by
            apply div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hLL₀ : L ≤ max L₀ 2 :=
        (le_of_lt (lt_of_not_ge hcase)).trans (le_max_left _ _)
      have hexp1 : Real.exp (-(ε * L / (Real.log L) ^ 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hnn : 0 ≤ ε * L / (Real.log L) ^ 2 := by positivity
        linarith
      have hpow : (1 + L) ^ k ≤ (1 + max L₀ 2) ^ k :=
        pow_le_pow_left₀ (by linarith) (by linarith) k
      have hstep : Real.exp (-(ε * L / (Real.log L) ^ 2)) * (1 + L) ^ k
          ≤ (1 + max L₀ 2) ^ k := by
        calc Real.exp (-(ε * L / (Real.log L) ^ 2)) * (1 + L) ^ k
            ≤ 1 * (1 + max L₀ 2) ^ k :=
              mul_le_mul hexp1 hpow (by positivity) (by norm_num)
          _ = (1 + max L₀ 2) ^ k := one_mul _
      refine hstep.trans ?_
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 2)]
      have hmax2 : (2 : ℝ) ≤ max L₀ 2 := le_max_right _ _
      have hLmax : L ≤ max L₀ 2 := hLL₀
      have hpow2 : (1 + max L₀ 2) ^ k ≤
          (1 + max L₀ 2) ^ k * (max L₀ 2) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (max L₀ 2) ^ 2 := by nlinarith
        nlinarith [pow_pos (by linarith : (0 : ℝ) < 1 + max L₀ 2) k]
      have hL2 : L ^ 2 ≤ (max L₀ 2) ^ 2 := by
        exact pow_le_pow_left₀ (by linarith) hLmax 2
      calc (1 + max L₀ 2) ^ k * L ^ 2
          ≤ (1 + max L₀ 2) ^ k * (max L₀ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hL2 (by positivity)
        _ ≤ max (2 ^ k) ((1 + max L₀ 2) ^ k * (max L₀ 2) ^ 2) := le_max_right _ _

/-! ## 4. The vertical (left-edge) integral from the named input -/

/-- The vertical line `t ↦ σ + it` as a named function. It is used as an atom so
that `ContinuousAt.comp'` can unify the point `σ + it` with `line199 σ t`. -/
def line199 (σ : ℝ) : ℝ → ℂ := fun t => (σ : ℂ) + (t : ℂ) * Complex.I

theorem continuousAt_line199 (σ t : ℝ) : ContinuousAt (line199 σ) t := by
  unfold line199
  fun_prop

/-- **Vertical piece.** On the shifted line `Re s = sigma199 c T`, the left edge
of the Perron rectangle satisfies
`∫_{−T}^{T} ‖X^s/s·(−ζ'/ζ)(s)‖ dt ≤ 2·X^{σ₀}·Cv·T·(log(T+2))²`,
using `‖X^s‖ = X^{σ₀}`, `‖s‖ ≥ σ₀ ≥ 1/2` and the named input's integral bound. -/
theorem integral_norm_perronIntegrand_le199 {Cv c T : ℝ} {X : ℕ}
    (hc : 0 < c) (hT : 3 ≤ T) (hX : 1 ≤ X)
    (hcT : c ≤ (Real.log (T + 2)) ^ 2)
    (hline : ∀ (σ₀ : ℝ), 1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ → σ₀ ≤ 2 → 3 ≤ T →
      (∀ t : ℝ, |t| ≤ T → riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) →
      (∫ t in (-T)..T, ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ Cv * T * (Real.log (T + 2)) ^ 2)
    (hzero : ∀ t : ℝ, |t| ≤ T →
      riemannZeta ((sigma199 c T : ℂ) + (t : ℂ) * Complex.I) ≠ 0) :
    (∫ t in (-T)..T,
        ‖perronIntegrand178 X ((sigma199 c T : ℝ) + (t : ℂ) * Complex.I)‖)
      ≤ 2 * (X : ℝ) ^ sigma199 c T * (Cv * T * (Real.log (T + 2)) ^ 2) := by
  set σ : ℝ := sigma199 c T with hσ
  have hTpos : (0 : ℝ) < T := by linarith
  have hT1 : -1 < T := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hσhalf : 1 / 2 ≤ σ := by
    rw [hσ]
    exact sigma199_half hc hT1 hcT
  have hσle1 : σ ≤ 1 := by
    rw [hσ]
    exact sigma199_le_one hc.le
  have hσpos : (0 : ℝ) < σ := by linarith
  have hσlt1 : σ < 1 := by
    rw [hσ]
    exact sigma199_lt_one hc hT1
  have hne1 : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
    intro t h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one,
      Complex.one_re] at hre
    linarith
  -- integrability of the log-derivative on the segment
  have hcontζ : ContinuousOn
      (fun t : ℝ => ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      (Set.uIcc (-T) T) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
    have htabs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    have harg : ContinuousAt (fun t : ℝ => ((σ : ℂ) + (t : ℂ) * Complex.I)) t := by
      fun_prop
    have hcomp : ContinuousAt
        (fun t : ℝ => deriv riemannZeta (line199 σ t) / riemannZeta (line199 σ t)) t :=
      (continuousAt_logDeriv_zeta178 (by simpa [line199] using hne1 t)
        (by simpa [line199] using hzero t htabs)).comp' (continuousAt_line199 σ t)
    have h2 : ContinuousAt
        (fun t : ℝ => deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)
          / riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) t := by
      simpa [line199] using hcomp
    simpa [logDeriv_apply] using h2.norm.continuousWithinAt
  have hIntζ : IntervalIntegrable
      (fun t : ℝ => ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume (-T) T :=
    hcontζ.intervalIntegrable
  -- integrability of the Perron integrand
  have hIntP : IntervalIntegrable
      (fun t : ℝ => ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume (-T) T := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
    have htabs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    have hs0 : ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, mul_one,
        Complex.zero_re] at hre
      linarith
    have hs0' : line199 σ t ≠ 0 := by simpa [line199] using hs0
    have hζ : riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := hzero t htabs
    have hζ' : riemannZeta (line199 σ t) ≠ 0 := by simpa [line199] using hζ
    have hne1' : line199 σ t ≠ 1 := by simpa [line199] using hne1 t
    have hpow : ContinuousAt (fun t : ℝ => ((X : ℂ)) ^ (line199 σ t)) t :=
      (continuousAt_const_cpow' (a := (X : ℂ)) hs0').comp' (continuousAt_line199 σ t)
    have hinv : ContinuousAt (fun t : ℝ => (line199 σ t)⁻¹) t :=
      (continuousAt_line199 σ t).inv₀ hs0'
    have hlog : ContinuousAt
        (fun t : ℝ => -(deriv riemannZeta (line199 σ t) / riemannZeta (line199 σ t))) t :=
      ((continuousAt_logDeriv_zeta178 hne1' hζ').neg).comp' (continuousAt_line199 σ t)
    have hmain : ContinuousAt
        (fun t : ℝ => ((X : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)
          * (((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹
          * -(deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)
            / riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))) t := by
      simpa [line199, Pi.mul_def] using (hpow.mul hinv).mul hlog
    simpa [perronIntegrand178, div_eq_mul_inv] using hmain.norm.continuousWithinAt
  -- pointwise comparison
  have hpt : ∀ t ∈ Set.Icc (-T) T,
      ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ 2 * (X : ℝ) ^ σ *
          ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    intro t ht
    have htabs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs
    have hre : s.re = σ := by simp [hs]
    have hs0 : s ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      rw [hre] at h'
      simp at h'
      linarith
    have hs1 : s ≠ 1 := by
      intro h
      have h' := congrArg Complex.re h
      rw [hre] at h'
      simp at h'
      linarith
    have hpow : ‖(X : ℂ) ^ s‖ = (X : ℝ) ^ σ := by
      rw [show (X : ℂ) = ((X : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hXpos, hre]
    have hnorm_s : σ ≤ ‖s‖ := by
      have h := Complex.abs_re_le_norm s
      rw [hre, abs_of_pos hσpos] at h
      exact h
    have hinv : ‖s‖⁻¹ ≤ 2 := by
      calc (‖s‖)⁻¹ ≤ σ⁻¹ := inv_anti₀ hσpos hnorm_s
        _ ≤ 2 := by
            rw [show σ⁻¹ = 1 / σ by ring, div_le_iff₀ hσpos]
            linarith
    have hζeq : ‖deriv riemannZeta s / riemannZeta s‖ = ‖logDeriv riemannZeta s‖ := rfl
    rw [perronIntegrand178, div_eq_mul_inv, norm_mul, norm_mul, norm_inv, norm_neg, hpow]
    have h1 : ‖s‖⁻¹ * ‖deriv riemannZeta s / riemannZeta s‖ ≤ 2 * ‖logDeriv riemannZeta s‖ := by
      rw [hζeq]
      exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    calc (X : ℝ) ^ σ * ‖s‖⁻¹ * ‖deriv riemannZeta s / riemannZeta s‖
        = (X : ℝ) ^ σ * (‖s‖⁻¹ * ‖deriv riemannZeta s / riemannZeta s‖) := by ring
      _ ≤ (X : ℝ) ^ σ * (2 * ‖logDeriv riemannZeta s‖) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hXpos.le _)
      _ = 2 * (X : ℝ) ^ σ * ‖logDeriv riemannZeta s‖ := by ring
  have hmono := intervalIntegral.integral_mono_on (by linarith : (-T) ≤ T) hIntP
    (hIntζ.const_mul (2 * (X : ℝ) ^ σ)) hpt
  calc (∫ t in (-T)..T, ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ ∫ t in (-T)..T,
          2 * (X : ℝ) ^ σ *
            ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := hmono
    _ = 2 * (X : ℝ) ^ σ *
          (∫ t in (-T)..T,
            ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ 2 * (X : ℝ) ^ σ * (Cv * T * (Real.log (T + 2)) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hline σ (by rw [hσ, sigma199, delta199]) (by linarith) hT hzero

/-! ## 5. Balance: the vertical piece and the Perron term are `O(X/log²X)` -/

/-- **Left-edge balance.** With `T = height199 X = (log X)^4` and
`δ = delta199 c T`, the left-edge term
`2·X^{σ₀}·Cv·T·(log(T+2))²` is `≤ K·X/(log X)²` eventually:
`X^{σ₀} = X·exp(−δ·log X)` with `δ·log X ≥ (c/50)·log X/(log log X)²`, and
`T·(log(T+2))² ≤ 25·(1+log X)^6`. -/
theorem left_edge_balance199 {Cv c : ℝ} (hc : 0 < c) (hCv : 0 ≤ Cv) :
    ∃ K : ℝ, 0 < K ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      2 * (X : ℝ) ^ sigma199 c (height199 X)
          * (Cv * height199 X * (Real.log (height199 X + 2)) ^ 2)
        ≤ K * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨Cb, hCb0, hCb⟩ :=
    exists_exp_neg_div_log_sq_mul_pow_le199 (ε := c / 50) (k := 6) (by positivity)
  obtain ⟨X₀, hX₀⟩ := exists_nat_ge (Real.exp 3)
  refine ⟨50 * Cv * Cb + 1, by positivity, X₀, fun X hX => ?_⟩
  set L : ℝ := Real.log (X : ℝ) with hLdef
  have hXexp : Real.exp 3 ≤ (X : ℝ) :=
    le_trans hX₀ (by exact_mod_cast hX)
  have hXposR : (0 : ℝ) < (X : ℝ) := by
    have := Real.exp_pos 3
    linarith
  have hL3 : 3 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos 3) hXexp
    rwa [Real.log_exp] at h
  have hLpos : (0 : ℝ) < L := by linarith
  have hL2 : 2 ≤ L := by linarith
  have hT : height199 X = L ^ 4 := by rw [height199, hLdef]
  have hT3 : 3 ≤ height199 X := by
    rw [hT]
    have h34 : (3 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL3 4
    norm_num at h34
    linarith
  have hlogT : Real.log (height199 X + 2) ≤ 5 * Real.log L := by
    rw [hT]
    have h1 : L ^ 4 + 2 ≤ 2 * L ^ 4 := by nlinarith
    calc Real.log (L ^ 4 + 2) ≤ Real.log (2 * L ^ 4) := Real.log_le_log (by positivity) h1
      _ = Real.log 2 + Real.log (L ^ 4) := Real.log_mul (by norm_num) (by positivity)
      _ = Real.log 2 + 4 * Real.log L := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 5 * Real.log L := by
          have h2 : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) hL2
          linarith
  have hlogTpos : (0 : ℝ) < Real.log (height199 X + 2) := Real.log_pos (by linarith)
  -- `X^{σ₀} = X·exp(−δ·L)`
  have hXpow : (X : ℝ) ^ sigma199 c (height199 X)
      = (X : ℝ) * Real.exp (-(delta199 c (height199 X) * L)) := by
    have harg : Real.log (X : ℝ) * sigma199 c (height199 X)
        = Real.log (X : ℝ) + -(delta199 c (height199 X) * L) := by
      rw [sigma199, hLdef]
      ring
    rw [Real.rpow_def_of_pos hXposR, harg, Real.exp_add, Real.exp_log hXposR]
  -- `δ·L ≥ (c/50)·L/(log L)²`
  have hδL : (c / 50) * L / (Real.log L) ^ 2 ≤ delta199 c (height199 X) * L := by
    have hpos1 : (0 : ℝ) < 2 * (Real.log (height199 X + 2)) ^ 2 :=
      mul_pos (by norm_num) (pow_pos hlogTpos 2)
    have hpos2 : (0 : ℝ) < 2 * (5 * Real.log L) ^ 2 := by
      have h5 : (0 : ℝ) < 5 * Real.log L := by linarith
      exact mul_pos (by norm_num) (pow_pos h5 2)
    have hle : 2 * (Real.log (height199 X + 2)) ^ 2 ≤ 2 * (5 * Real.log L) ^ 2 := by
      have h0 : (0 : ℝ) ≤ Real.log (height199 X + 2) := hlogTpos.le
      have hsq : (Real.log (height199 X + 2)) ^ 2 ≤ (5 * Real.log L) ^ 2 :=
        pow_le_pow_left₀ h0 hlogT 2
      linarith
    have hdiv : c / (2 * (5 * Real.log L) ^ 2)
        ≤ c / (2 * (Real.log (height199 X + 2)) ^ 2) :=
      div_le_div_of_nonneg_left hc.le hpos1 hle
    rw [delta199]
    calc (c / 50) * L / (Real.log L) ^ 2
        = c / (2 * (5 * Real.log L) ^ 2) * L := by
          field_simp
          ring
      _ ≤ c / (2 * (Real.log (height199 X + 2)) ^ 2) * L :=
          mul_le_mul_of_nonneg_right hdiv hLpos.le
  -- `T·log²(T+2) ≤ 25·(1+L)^6`
  have hTlog : height199 X * (Real.log (height199 X + 2)) ^ 2 ≤ 25 * (1 + L) ^ 6 := by
    have hlogL0 : (0 : ℝ) ≤ Real.log L := Real.log_nonneg (by linarith)
    have hlogL1 : Real.log L ≤ 1 + L := by
      have h := Real.log_le_sub_one_of_pos hLpos
      linarith
    have hsq : (Real.log (height199 X + 2)) ^ 2 ≤ (5 * Real.log L) ^ 2 := by
      have h0 : (0 : ℝ) ≤ Real.log (height199 X + 2) := hlogTpos.le
      exact pow_le_pow_left₀ h0 hlogT 2
    have h1 : height199 X * (Real.log (height199 X + 2)) ^ 2
        ≤ L ^ 4 * (5 * Real.log L) ^ 2 := by
      rw [hT]
      exact mul_le_mul (le_refl _) hsq (by positivity) (by positivity)
    have h3 : L ^ 4 * (Real.log L) ^ 2 ≤ (1 + L) ^ 6 := by
      have h4 : L ^ 4 ≤ (1 + L) ^ 4 := pow_le_pow_left₀ hLpos.le (by linarith) 4
      have h5 : (Real.log L) ^ 2 ≤ (1 + L) ^ 2 :=
        pow_le_pow_left₀ hlogL0 hlogL1 2
      calc L ^ 4 * (Real.log L) ^ 2 ≤ (1 + L) ^ 4 * (1 + L) ^ 2 :=
            mul_le_mul h4 h5 (by positivity) (by positivity)
        _ = (1 + L) ^ 6 := by ring
    have h2 : L ^ 4 * (5 * Real.log L) ^ 2 ≤ 25 * (1 + L) ^ 6 := by
      calc L ^ 4 * (5 * Real.log L) ^ 2 = 25 * (L ^ 4 * (Real.log L) ^ 2) := by ring
        _ ≤ 25 * (1 + L) ^ 6 := by linarith [h3]
    linarith [h1, h2]
  calc 2 * (X : ℝ) ^ sigma199 c (height199 X)
        * (Cv * height199 X * (Real.log (height199 X + 2)) ^ 2)
      = (2 * (X : ℝ)) * (Real.exp (-(delta199 c (height199 X) * L))
          * (Cv * (height199 X * (Real.log (height199 X + 2)) ^ 2))) := by
        rw [hXpow]
        ring
    _ ≤ (2 * (X : ℝ)) * (Real.exp (-((c / 50) * L / (Real.log L) ^ 2))
          * (Cv * (25 * (1 + L) ^ 6))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hexp : Real.exp (-(delta199 c (height199 X) * L))
            ≤ Real.exp (-((c / 50) * L / (Real.log L) ^ 2)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Cv * (height199 X * (Real.log (height199 X + 2)) ^ 2)
            ≤ Cv * (25 * (1 + L) ^ 6) :=
          mul_le_mul_of_nonneg_left hTlog hCv
        exact mul_le_mul hexp h2
          (mul_nonneg hCv (mul_nonneg (by positivity) (by positivity)))
          (Real.exp_pos _).le
    _ = 50 * Cv * (X : ℝ) *
          (Real.exp (-((c / 50) * L / (Real.log L) ^ 2)) * (1 + L) ^ 6) := by
        ring
    _ ≤ 50 * Cv * (X : ℝ) * (Cb / L ^ 2) := by
        apply mul_le_mul_of_nonneg_left (hCb L hL2) (by positivity)
    _ = (50 * Cv * Cb) * ((X : ℝ) / L ^ 2) := by ring
    _ ≤ (50 * Cv * Cb + 1) * ((X : ℝ) / L ^ 2) := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (50 * Cv * Cb + 1) * (X : ℝ) / L ^ 2 := by ring

/-- **Perron-term balance.** At `T = height199 X = (log X)^4`,
`200·X(1+log X)²/T ≤ 800·X/(log X)²` (for `X ≥ 3`). -/
theorem perron_term_balance199 {X : ℕ} (hX : 3 ≤ X) :
    200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / height199 X
      ≤ 800 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
  have hXposR : (0 : ℝ) < (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hL1 : 1 ≤ Real.log (X : ℝ) := by
    rw [Real.le_log_iff_exp_le hXposR]
    have hexp : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  rw [height199, div_le_iff₀ (by positivity : (0 : ℝ) < (Real.log (X : ℝ)) ^ 4)]
  have h1 : (1 + Real.log (X : ℝ)) ^ 2 ≤ (2 * Real.log (X : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc 200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2
      ≤ 200 * (X : ℝ) * (2 * Real.log (X : ℝ)) ^ 2 := by
        apply mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 800 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * (Real.log (X : ℝ)) ^ 4 := by
        field_simp
        ring

/-! ## 6. The zero-free Perron rectangle -/

/-- **The Perron rectangle is zero-free.** Given the Phase 197 zero-free
region (for `|Im| ≥ 2`) and nonvanishing on the compact piece
`|Im| ≤ 2`, `1/2 ≤ Re ≤ 2` (the small-imaginary part that is not formalized
here, as in Phase 178's `SmallLogDerivHyp178`), the closed rectangle
`[σ₀, c'] × [−T,T]` with `σ₀ ≥ sigma199 c T` and `c' ≤ 2` is zero-free away
from the pole `s = 1`. This discharges the `hZF` input of Phase 179's
`norm_perron_edge179` at the new abscissa. -/
theorem zf_rect199 {c T σ₀ c' : ℝ} (hc : 0 < c) (hT : -1 < T)
    (hcT : c ≤ (Real.log (T + 2)) ^ 2)
    (hσ₀ : sigma199 c T ≤ σ₀) (hc' : c' ≤ 2)
    (hZFR : ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re → riemannZeta s ≠ 0)
    (hSmall : ∀ s : ℂ, |s.im| ≤ 2 → 1 / 2 ≤ s.re → s.re ≤ 2 → s ≠ 1 →
      riemannZeta s ≠ 0)
    {s : ℂ} (h1 : σ₀ ≤ s.re) (h2 : s.re ≤ c') (h3 : |s.im| ≤ T) (h4 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  have hhalf : 1 / 2 ≤ sigma199 c T := sigma199_half hc hT hcT
  by_cases h : |s.im| ≤ 2
  · exact hSmall s h (by linarith) (by linarith) h4
  · push Not at h
    apply hZFR s h.le
    have him0 : (0 : ℝ) ≤ |s.im| := abs_nonneg _
    have hLpos : (0 : ℝ) < Real.log (|s.im| + 2) := Real.log_pos (by linarith)
    have hLT : Real.log (|s.im| + 2) ≤ Real.log (T + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have hLTpos : (0 : ℝ) < Real.log (T + 2) := Real.log_pos (by linarith)
    have hsq : (Real.log (|s.im| + 2)) ^ 2 ≤ (Real.log (T + 2)) ^ 2 := by
      nlinarith
    have hdiv : c / (Real.log (T + 2)) ^ 2 ≤ c / (Real.log (|s.im| + 2)) ^ 2 :=
      div_le_div_of_nonneg_left hc.le (pow_pos hLpos 2) hsq
    have hmid : c / (2 * (Real.log (T + 2)) ^ 2) ≤ c / (Real.log (|s.im| + 2)) ^ 2 := by
      have h2 : c / (2 * (Real.log (T + 2)) ^ 2) ≤ c / (Real.log (T + 2)) ^ 2 := by
        apply div_le_div_of_nonneg_left hc.le (pow_pos hLTpos 2)
        linarith [sq_nonneg (Real.log (T + 2))]
      linarith [h2, hdiv]
    have h4' : 1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ s.re :=
      le_trans (le_of_eq rfl) (le_trans hσ₀ h1)
    linarith

/-! ## 7. Total contour error from the two proven pieces -/

/-- **Total contour error is `O(X/log²X)`.** Combining the Perron term
(`perron_term_balance199`) with the left-edge balance (`left_edge_balance199`)
at `T = height199 X`, the part of the Perron contour error that this file
controls is `≤ K·X/(log X)²`. -/
theorem contour_error_balance199 {Cv c : ℝ} (hc : 0 < c) (hCv : 0 ≤ Cv) :
    ∃ K : ℝ, 0 < K ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / height199 X
        + (2 * Real.pi)⁻¹ *
            (2 * (X : ℝ) ^ sigma199 c (height199 X)
              * (Cv * height199 X * (Real.log (height199 X + 2)) ^ 2))
      ≤ K * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨K1, hK1pos, X1, hX1⟩ := left_edge_balance199 hc hCv
  refine ⟨K1 + 801, by linarith, max X1 3, fun X hX => ?_⟩
  have hX1' : X1 ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have h1 := hX1 X hX1'
  have h2 := perron_term_balance199 hX3
  have hπ0 : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have hπ1 : (2 * Real.pi)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hT0 : (0 : ℝ) ≤ height199 X := by
    have h4 : (Real.log (X : ℝ)) ^ 4 = ((Real.log (X : ℝ)) ^ 2) ^ 2 := by ring
    rw [height199, h4]
    exact sq_nonneg _
  have h3 : (2 * Real.pi)⁻¹ *
        (2 * (X : ℝ) ^ sigma199 c (height199 X)
          * (Cv * height199 X * (Real.log (height199 X + 2)) ^ 2))
      ≤ K1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    calc (2 * Real.pi)⁻¹ *
          (2 * (X : ℝ) ^ sigma199 c (height199 X)
            * (Cv * height199 X * (Real.log (height199 X + 2)) ^ 2))
        ≤ 1 * (K1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul hπ1 h1
            (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg X) _))
              (mul_nonneg (mul_nonneg hCv hT0) (sq_nonneg _)))
            (by norm_num)
      _ = K1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := one_mul _
  have h4 : 800 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
      ≤ 800 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [mul_div_assoc]
  have h5 : 800 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
        + K1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
      ≤ (K1 + 801) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  linarith [h2, h3, h4, h5]

end

end ProofGen.Erdos479
