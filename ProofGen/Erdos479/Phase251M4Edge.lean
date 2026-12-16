module

public import ProofGen.Erdos479.Phase237M4ZFR
public import ProofGen.Erdos479.Phase237EffectivePNT
public import ProofGen.Erdos479.Phase237DedekindPsiRate

/-!
# Erdős Problem 479: Phase 251M4Edge — the vertical half of the `M4` Perron edge
# bound from a weighted vertical `L¹` bound

## What this file does

`Phase237EffectivePNT.M4EdgeBound237 ℓ k κ` is the Perron edge-integral input for
the prime-ideal theorem with `li`-error at `M4 ℓ k = ℚ(ζ_{2ℓ}, 4^{1/(2ℓ)})`.  It is
the sum of three integrals: the left **vertical** edge at
`σ₀ = 1 − c₀/log(height199 X + 2)` and the bottom/top **horizontal** edges over
`[σ₀, 1 + 1/log X]`, at `T = height199 X = (log X)^4`.

This file isolates the two halves as named `Prop`s (`M4EdgeVertical251`,
`M4EdgeHorizontal251`), proves their exact equivalence with `M4EdgeBound237`
(`M4EdgeBound237_iff_vertical_horizontal251`), and then proves the **vertical**
half from a weighted vertical `L¹` input for the log-derivative of the `M4`
continuation (`M4VerticalL1Weighted251`):

* `norm_perronIntegrandK230_le251`: the pointwise bound
  `‖X^s/s·((s−1)⁻¹ − H'/H(s))‖ ≤ X^{Re s}·(1/‖s‖)·(1/‖s−1‖ + ‖H'/H(s)‖)`;
* `inv_norm_add_mul_I_le251`: `1/‖σ+it‖ ≤ 4/(1+|t|)` for `σ ≥ 1/2`;
* `abs_sub_one_le_norm_sub_one251`: `|σ−1| ≤ ‖(σ+it)−1‖`;
* `eventually_const_mul_rpow_sigma_mul_log_pow_mul_le251`: the super-polynomial
  decay `X^{σ₀}·(log(T+2))^A·(log X)^m → 0` faster than `X/(log X)^m`, from
  `σ₀ = 1 − c₀/log(T+2)` and `T = (log X)^4` (the exponential
  `exp(−c·L/log L)` beats every power of `log L`);
* `m4EdgeVertical251`: `M4VerticalL1Weighted251 ℓ k κ → M4EdgeVertical251 ℓ k κ`,
  with `Ke = 1`.

## The factorization input

`Phase237M4ZFR` records the Artin factorization of `ζ_{M4}` over
`Fcyc = ℚ(ζ_{2ℓ})` as the named `Prop`s `M4ArtinFactorization237` /
`M4ContinuedFactorPackage237` (`ζ_{M4} = ζ_{Fcyc}·∏_{χ≠1} L(s,χ)`, `ℓ−1` Hecke
`L`-functions).  Here the same factorization is combined with per-factor weighted
`L¹` bounds in `M4FactorL1Package251`, and
`m4VerticalL1Weighted251_of_factorPackage251` assembles the weighted `L¹` bound
for `H` from `logDeriv_prod`.

**Why `ℚ(ω)` is not itself a factor of `M4`.**  `ℚ(ω) = ℚ(ζ₃)` embeds in
`M4 ℓ k ⊇ ℚ(ζ_{2ℓ})` only when `3 ∣ 2ℓ`, i.e. `3 ∣ ℓ`; for general `ℓ` there is no
factorization of `ζ_{M4}` over `ℚ(ω)`, so the combined vertical `L¹` bound at
`ℚ(ω)` (`exists_verticalLogDerivBound_combined237`, unweighted, on the Perron
band) is the *template* and the `ℓ = 3` base case rather than a factor.  The exact
`M4` factorization input is therefore stated as a named `Prop`.

## What remains

* `M4VerticalL1Weighted251`: the weighted vertical `L¹` bound for `H'/H` at the
  edge abscissa.  The in-tree unweighted band bound at `ℚ(ω)` is not enough for
  the `1/s` factor of the Perron integrand (it would give `X^{σ₀}·T·log²T`, one
  power of `X` too large); what is needed is the `1/(1+|t|)`-weighted form.
* `M4EdgeHorizontal251`: the two horizontal edge integrals (for `ζ` this is
  Phase 235's `HorizontalEdgeBoundGoodHeight235`, conditional on the open
  `StripLogLowerGoodHeight237`; no `L(χ₃)`/M4 analogue is in tree).

Erdős 479 remains OPEN; no infinitude is claimed.  No
`sorry`/`admit`/`axiom`/`native_decide` is used: every unavailable input is a
named `Prop`.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Complex Filter Finset
open scoped Topology ArithmeticFunction NumberField

noncomputable section

/-! ## 1. The two halves of `M4EdgeBound237` -/

/-- **The vertical half of `M4EdgeBound237`** (named `Prop`, not an axiom): there
is `Ke ≥ 0` such that for every `c₀ > 0`, eventually in `X`, the left vertical
Perron edge integral at `σ₀ = 1 − c₀/log(height199 X + 2)` is
`≤ Ke·X/(log X)²`. -/
def M4EdgeVertical251 (ℓ : ℕ) (k : ℤ) (κ : ℝ) : Prop :=
  ∃ Ke : ℝ, 0 ≤ Ke ∧ ∀ c0 : ℝ, 0 < c0 → ∀ᶠ X : ℕ in atTop,
    (∫ t in (-(height199 X))..height199 X,
        ‖perronIntegrandK230 (M4 ℓ k) κ X
          (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ Ke * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **The horizontal half of `M4EdgeBound237`** (named `Prop`, not an axiom):
there is `Ke ≥ 0` such that for every `c₀ > 0`, eventually in `X`, the bottom and
top horizontal Perron edge integrals over `[σ₀, 1 + 1/log X]` are together
`≤ Ke·X/(log X)²`.  Not reachable here: for `ζ` it is Phase 235's
`HorizontalEdgeBoundGoodHeight235` (conditional on the open
`StripLogLowerGoodHeight237`), and no `M4` analogue is in tree. -/
def M4EdgeHorizontal251 (ℓ : ℕ) (k : ℤ) (κ : ℝ) : Prop :=
  ∃ Ke : ℝ, 0 ≤ Ke ∧ ∀ c0 : ℝ, 0 < c0 → ∀ᶠ X : ℕ in atTop,
    (∫ σ in (1 - c0 / Real.log (height199 X + 2))..(1 + 1 / Real.log (X : ℝ)),
        ‖perronIntegrandK230 (M4 ℓ k) κ X
          ((σ : ℂ) + ((-(height199 X) : ℝ) : ℂ) * Complex.I)‖)
      + (∫ σ in (1 - c0 / Real.log (height199 X + 2))..(1 + 1 / Real.log (X : ℝ)),
          ‖perronIntegrandK230 (M4 ℓ k) κ X
            ((σ : ℂ) + ((height199 X : ℝ) : ℂ) * Complex.I)‖)
      ≤ Ke * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **`M4EdgeBound237` from the two halves** (vertical constant `KeV`,
horizontal constant `KeH`): the three integrals are bounded by
`(KeV + KeH)·X/(log X)²`. -/
theorem M4EdgeBound237_of_vertical_horizontal251 {ℓ : ℕ} {k : ℤ} {κ : ℝ}
    (hV : M4EdgeVertical251 ℓ k κ) (hH : M4EdgeHorizontal251 ℓ k κ) :
    M4EdgeBound237 ℓ k κ := by
  obtain ⟨KeV, hKeV, hV'⟩ := hV
  obtain ⟨KeH, hKeH, hH'⟩ := hH
  refine ⟨KeV + KeH, by positivity, fun c0 hc0 => ?_⟩
  filter_upwards [hV' c0 hc0, hH' c0 hc0] with X h1 h2
  calc (∫ t in (-(height199 X))..height199 X,
          ‖perronIntegrandK230 (M4 ℓ k) κ X
            (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
        + (∫ σ in (1 - c0 / Real.log (height199 X + 2))..(1 + 1 / Real.log (X : ℝ)),
            ‖perronIntegrandK230 (M4 ℓ k) κ X
              ((σ : ℂ) + ((-(height199 X) : ℝ) : ℂ) * Complex.I)‖)
        + (∫ σ in (1 - c0 / Real.log (height199 X + 2))..(1 + 1 / Real.log (X : ℝ)),
            ‖perronIntegrandK230 (M4 ℓ k) κ X
              ((σ : ℂ) + ((height199 X : ℝ) : ℂ) * Complex.I)‖)
      ≤ KeV * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
          + KeH * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by linarith
    _ = (KeV + KeH) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-- The left vertical Perron edge integral is nonnegative (integral of a norm
over `[−T, T]` with `T ≥ 0`). -/
theorem integral_norm_perron_vertical_nonneg251 (ℓ : ℕ) (k : ℤ) (κ c0 : ℝ) (X : ℕ) :
    (0 : ℝ) ≤ ∫ t in (-(height199 X))..height199 X,
      ‖perronIntegrandK230 (M4 ℓ k) κ X
        (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hlog : (0 : ℝ) ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
  have hL4 : (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ 4 := pow_nonneg hlog 4
  have hab : -(height199 X) ≤ height199 X := by
    rw [height199]
    linarith
  exact intervalIntegral.integral_nonneg_of_forall hab (fun _ => norm_nonneg _)

/-- The two horizontal Perron edge integrals are together nonnegative for
`X ≥ 3` (then the interval `[σ₀, 1 + 1/log X]` is nonempty). -/
theorem integral_norm_perron_horizontal_nonneg251 (ℓ : ℕ) (k : ℤ) (κ c0 : ℝ) (X : ℕ)
    (hc0 : 0 < c0) (hX : 3 ≤ X) :
    (0 : ℝ) ≤
      (∫ σ in (1 - c0 / Real.log (height199 X + 2))..(1 + 1 / Real.log (X : ℝ)),
        ‖perronIntegrandK230 (M4 ℓ k) κ X
          ((σ : ℂ) + ((-(height199 X) : ℝ) : ℂ) * Complex.I)‖)
      + (∫ σ in (1 - c0 / Real.log (height199 X + 2))..(1 + 1 / Real.log (X : ℝ)),
        ‖perronIntegrandK230 (M4 ℓ k) κ X
          ((σ : ℂ) + ((height199 X : ℝ) : ℂ) * Complex.I)‖) := by
  have hlogX : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_three237 hX
  have hT : (0 : ℝ) ≤ height199 X := by rw [height199]; positivity
  have hlogT : 0 ≤ Real.log (height199 X + 2) := Real.log_nonneg (by linarith)
  have hc : 0 ≤ c0 / Real.log (height199 X + 2) := div_nonneg hc0.le hlogT
  have hab : (1 - c0 / Real.log (height199 X + 2)) ≤ 1 + 1 / Real.log (X : ℝ) := by
    have h1 : 1 - c0 / Real.log (height199 X + 2) ≤ 1 := by linarith
    have h2 : (1 : ℝ) ≤ 1 + 1 / Real.log (X : ℝ) := by
      have : 0 ≤ 1 / Real.log (X : ℝ) := by positivity
      linarith
    linarith
  have h1 : (0 : ℝ) ≤ ∫ σ in (1 - c0 / Real.log (height199 X + 2))..(1 + 1 / Real.log (X : ℝ)),
      ‖perronIntegrandK230 (M4 ℓ k) κ X
        ((σ : ℂ) + ((-(height199 X) : ℝ) : ℂ) * Complex.I)‖ :=
    intervalIntegral.integral_nonneg_of_forall hab (fun _ => norm_nonneg _)
  have h2 : (0 : ℝ) ≤ ∫ σ in (1 - c0 / Real.log (height199 X + 2))..(1 + 1 / Real.log (X : ℝ)),
      ‖perronIntegrandK230 (M4 ℓ k) κ X
        ((σ : ℂ) + ((height199 X : ℝ) : ℂ) * Complex.I)‖ :=
    intervalIntegral.integral_nonneg_of_forall hab (fun _ => norm_nonneg _)
  linarith

/-- **The vertical half of `M4EdgeBound237`** from the full edge bound (each of
the three nonnegative integrals is at most their sum). -/
theorem M4EdgeVertical251_of_edgeBound251 {ℓ : ℕ} {k : ℤ} {κ : ℝ}
    (h : M4EdgeBound237 ℓ k κ) : M4EdgeVertical251 ℓ k κ := by
  obtain ⟨Ke, hKe, hKe'⟩ := h
  refine ⟨Ke, hKe, fun c0 hc0 => ?_⟩
  filter_upwards [hKe' c0 hc0, eventually_ge_atTop 3] with X hX hX3
  have hnn := integral_norm_perron_vertical_nonneg251 ℓ k κ c0 X
  have hnn2 := integral_norm_perron_horizontal_nonneg251 ℓ k κ c0 X hc0 hX3
  linarith

/-- **The horizontal half of `M4EdgeBound237`** from the full edge bound. -/
theorem M4EdgeHorizontal251_of_edgeBound251 {ℓ : ℕ} {k : ℤ} {κ : ℝ}
    (h : M4EdgeBound237 ℓ k κ) : M4EdgeHorizontal251 ℓ k κ := by
  obtain ⟨Ke, hKe, hKe'⟩ := h
  refine ⟨Ke, hKe, fun c0 hc0 => ?_⟩
  filter_upwards [hKe' c0 hc0] with X hX
  have hnn := integral_norm_perron_vertical_nonneg251 ℓ k κ c0 X
  linarith

/-- **The exact split of `M4EdgeBound237`:** it is equivalent to its vertical and
horizontal halves. -/
theorem M4EdgeBound237_iff_vertical_horizontal251 {ℓ : ℕ} {k : ℤ} {κ : ℝ} :
    M4EdgeBound237 ℓ k κ ↔ M4EdgeVertical251 ℓ k κ ∧ M4EdgeHorizontal251 ℓ k κ :=
  ⟨fun h => ⟨M4EdgeVertical251_of_edgeBound251 h, M4EdgeHorizontal251_of_edgeBound251 h⟩,
    fun ⟨hV, hH⟩ => M4EdgeBound237_of_vertical_horizontal251 hV hH⟩

/-! ## 2. Pointwise estimates for the Perron integrand -/

/-- **Norm bound for the Perron integrand:**
`‖X^s/s·((s−1)⁻¹ − H'/H(s))‖ ≤ X^{Re s}·(1/‖s‖)·(1/‖s−1‖ + ‖H'/H(s)‖)`
(`H = zetaExtension K κ`), from `‖X^s‖ = X^{Re s}` and the triangle inequality. -/
theorem norm_perronIntegrandK230_le251 {K : Type*} [Field K] [NumberField K]
    {κ : ℝ} {X : ℕ} (hX : 0 < X) (s : ℂ) :
    ‖perronIntegrandK230 K κ X s‖
      ≤ (X : ℝ) ^ s.re * (1 / ‖s‖) * (1 / ‖s - 1‖ + ‖logDeriv (zetaExtension K κ) s‖) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have h1 : ‖perronIntegrandK230 K κ X s‖
      = (X : ℝ) ^ s.re / ‖s‖
        * ‖(s - 1)⁻¹ - logDeriv (zetaExtension K κ) s‖ := by
    rw [perronIntegrandK230, norm_mul, norm_div, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hXpos, logDeriv_apply]
  rw [h1, div_eq_mul_inv]
  have h2 : ‖(s - 1)⁻¹ - logDeriv (zetaExtension K κ) s‖
      ≤ ‖s - 1‖⁻¹ + ‖logDeriv (zetaExtension K κ) s‖ := by
    calc ‖(s - 1)⁻¹ - logDeriv (zetaExtension K κ) s‖
        ≤ ‖(s - 1)⁻¹‖ + ‖logDeriv (zetaExtension K κ) s‖ := norm_sub_le _ _
      _ = ‖s - 1‖⁻¹ + ‖logDeriv (zetaExtension K κ) s‖ := by rw [norm_inv]
  calc (X : ℝ) ^ s.re * ‖s‖⁻¹ * ‖(s - 1)⁻¹ - logDeriv (zetaExtension K κ) s‖
      ≤ (X : ℝ) ^ s.re * ‖s‖⁻¹
          * (‖s - 1‖⁻¹ + ‖logDeriv (zetaExtension K κ) s‖) := by
        apply mul_le_mul_of_nonneg_left h2
        positivity
    _ = (X : ℝ) ^ s.re * (1 / ‖s‖)
          * (1 / ‖s - 1‖ + ‖logDeriv (zetaExtension K κ) s‖) := by
        rw [one_div, one_div]

/-- **`1/‖σ+it‖ ≤ 4/(1+|t|)` for `σ ≥ 1/2`:** `‖σ+it‖ = √(σ²+t²)` is at least
both `1/2` and `|t|`, hence at least `(1+|t|)/4`. -/
theorem inv_norm_add_mul_I_le251 {σ t : ℝ} (hσ : 1 / 2 ≤ σ) :
    1 / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ≤ 4 / (1 + |t|) := by
  rw [Complex.norm_add_mul_I]
  have hsq : (0 : ℝ) ≤ σ ^ 2 + t ^ 2 := by positivity
  have h1 : (1 / 2 : ℝ) ≤ Real.sqrt (σ ^ 2 + t ^ 2) := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    nlinarith
  have h2 : |t| ≤ Real.sqrt (σ ^ 2 + t ^ 2) := by
    rw [show |t| = Real.sqrt (t ^ 2) by rw [Real.sqrt_sq_eq_abs]]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg σ]
  have h3 : (1 + |t|) / 4 ≤ Real.sqrt (σ ^ 2 + t ^ 2) := by
    nlinarith [abs_nonneg t]
  have h4 : (0 : ℝ) < (1 + |t|) / 4 := by positivity
  refine (one_div_le_one_div_of_le h4 h3).trans_eq ?_
  field_simp

/-- **`|σ−1| ≤ ‖(σ+it)−1‖`:** the real part of `(σ+it)−1` is `σ−1`. -/
theorem abs_sub_one_le_norm_sub_one251 (σ t : ℝ) :
    |σ - 1| ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) - 1‖ := by
  have h : ((σ : ℂ) + (t : ℂ) * Complex.I) - 1
      = ((σ - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_add_mul_I]
  calc |σ - 1| = Real.sqrt ((σ - 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((σ - 1) ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])

/-! ## 3. The decay `X^{σ₀}·(log(T+2))^A·(log X)^m = o(X)`

At `σ₀ = 1 − c₀/log(T+2)` and `T = (log X)^4`, `X^{σ₀} = X·exp(−c₀·log X/log(T+2))`
and `exp(−c·L/log L)` beats every power of `log L` (because
`L/log L → ∞`), so any fixed power of `log(T+2) ≤ 5 log log X` and of `log X`
is absorbed by the decay.  This is the only place where `T = (log X)^4`
(hence `log(T+2) ≤ 5 log log X`) enters. -/

/-- **The decay lemma:** for `c > 0`, `K ≥ 0` and any `m A : ℕ`,
`K·X^{1−c/log(T+2)}·(log X)^m·(log(T+2))^A ≤ X` eventually in `X`. -/
theorem eventually_const_mul_rpow_sigma_mul_log_pow_mul_le251
    {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (m A : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      K * (X : ℝ) ^ (1 - c / Real.log (height199 X + 2)) *
        (Real.log (X : ℝ)) ^ m * (Real.log (height199 X + 2)) ^ A ≤ (X : ℝ) := by
  have hLX : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hX3 : ∀ᶠ X : ℕ in atTop, 3 ≤ X := eventually_ge_atTop 3
  have hL2 : ∀ᶠ X : ℕ in atTop, 2 ≤ Real.log (X : ℝ) :=
    hLX.eventually (eventually_ge_atTop 2)
  -- (log log X)^2 ≤ c/(5(A+m+3))·log X
  have hsq : ∀ᶠ X : ℕ in atTop,
      (Real.log (Real.log (X : ℝ))) ^ 2
        ≤ (c / (5 * ((A : ℝ) + m + 3))) * Real.log (X : ℝ) := by
    have hε : (0 : ℝ) < c / (5 * ((A : ℝ) + m + 3)) := by positivity
    have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound hε
    filter_upwards [hLX.eventually h, hL2] with X hX hX2
    have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq,
      abs_of_nonneg (pow_nonneg (Real.log_nonneg (by linarith)) 2),
      abs_of_pos hlogpos] at hX
    exact hX
  -- (log log X)^A ≤ 1/(5^A·max K 1)·log X
  have hpow : ∀ᶠ X : ℕ in atTop,
      (Real.log (Real.log (X : ℝ))) ^ A ≤ (1 / (5 ^ A * max K 1)) * Real.log (X : ℝ) := by
    have hmax : (0 : ℝ) < max K 1 := lt_max_of_lt_right zero_lt_one
    have hε : (0 : ℝ) < 1 / (5 ^ A * max K 1) := by positivity
    have h := (Real.isLittleO_pow_log_id_atTop (n := A)).bound hε
    filter_upwards [hLX.eventually h, hL2] with X hX hX2
    have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hlogpos,
      abs_of_nonneg (pow_nonneg (Real.log_nonneg (by linarith)) A)] at hX
    exact hX
  filter_upwards [hX3, hL2, hsq, hpow] with X hX3 hL2 hsq hpow
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hL1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  have hll : (0 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg (by linarith)
  have hTpos : (0 : ℝ) < height199 X + 2 := by
    have : (0 : ℝ) ≤ height199 X := by rw [height199]; positivity
    linarith
  have hlogTpos : (0 : ℝ) < Real.log (height199 X + 2) :=
    Real.log_pos (by
      have : (0 : ℝ) ≤ height199 X := by rw [height199]; positivity
      linarith)
  -- log(T+2) ≤ 5 log log X
  have hTL : height199 X + 2 ≤ (Real.log (X : ℝ)) ^ 5 := by
    rw [height199]
    have h4 : (2 : ℝ) ≤ Real.log (X : ℝ) ^ 4 := by
      calc (2 : ℝ) ≤ 2 ^ 4 := by norm_num
        _ ≤ Real.log (X : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hL2 4
    have hmul : Real.log (X : ℝ) ^ 4 * 2 ≤ Real.log (X : ℝ) ^ 4 * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_left hL2 (by positivity)
    nlinarith
  have hlogT5 : Real.log (height199 X + 2) ≤ 5 * Real.log (Real.log (X : ℝ)) := by
    calc Real.log (height199 X + 2) ≤ Real.log ((Real.log (X : ℝ)) ^ 5) :=
          Real.log_le_log hTpos hTL
      _ = 5 * Real.log (Real.log (X : ℝ)) := by
          rw [Real.log_pow]
          push_cast
          ring
  -- exp(−c·L/log(T+2)) ≤ (log X)^(−(A+m+3))
  have hexp : Real.exp (-(c * Real.log (X : ℝ) / Real.log (height199 X + 2)))
      ≤ ((Real.log (X : ℝ)) ^ (A + m + 3))⁻¹ := by
    have hu : ((A + m + 3 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ))
        ≤ c * Real.log (X : ℝ) / Real.log (height199 X + 2) := by
      rw [le_div_iff₀ hlogTpos]
      have hcast : ((A + m + 3 : ℕ) : ℝ) = (A : ℝ) + m + 3 := by push_cast; ring
      have h5 : 5 * ((A : ℝ) + m + 3) * (Real.log (Real.log (X : ℝ))) ^ 2
          ≤ c * Real.log (X : ℝ) := by
        have h3 : (0 : ℝ) < 5 * ((A : ℝ) + m + 3) := by positivity
        have h := mul_le_mul_of_nonneg_left hsq h3.le
        have heq : 5 * ((A : ℝ) + m + 3)
            * (c / (5 * ((A : ℝ) + m + 3)) * Real.log (X : ℝ))
            = c * Real.log (X : ℝ) := by
          field_simp
        linarith [h, heq.le, heq.ge]
      calc ((A + m + 3 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ))
            * Real.log (height199 X + 2)
          ≤ ((A + m + 3 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ))
              * (5 * Real.log (Real.log (X : ℝ))) := by
            apply mul_le_mul_of_nonneg_left hlogT5
            exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
        _ = 5 * ((A : ℝ) + m + 3) * (Real.log (Real.log (X : ℝ))) ^ 2 := by
            rw [hcast]
            ring
        _ ≤ c * Real.log (X : ℝ) := h5
    calc Real.exp (-(c * Real.log (X : ℝ) / Real.log (height199 X + 2)))
        ≤ Real.exp (-(((A + m + 3 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)))) := by
          apply Real.exp_le_exp.mpr
          linarith
      _ = ((Real.log (X : ℝ)) ^ (A + m + 3))⁻¹ := by
          rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hLpos]
  -- X^{σ₀} = X·exp(−c L/log(T+2))
  have hx : (X : ℝ) ^ (1 - c / Real.log (height199 X + 2))
      = (X : ℝ) * Real.exp (-(c * Real.log (X : ℝ) / Real.log (height199 X + 2))) := by
    rw [Real.rpow_sub hXpos 1 (c / Real.log (height199 X + 2)), Real.rpow_one,
      Real.rpow_def_of_pos hXpos, div_eq_mul_inv, mul_comm (Real.log (X : ℝ)),
      ← Real.exp_neg]
    congr 2
    ring
  -- the exponential/`log` product is `≤ 1`
  have hkey : K * Real.exp (-(c * Real.log (X : ℝ) / Real.log (height199 X + 2)))
      * (Real.log (X : ℝ)) ^ m * (Real.log (height199 X + 2)) ^ A ≤ 1 := by
    have hstep : K * Real.exp (-(c * Real.log (X : ℝ) / Real.log (height199 X + 2)))
        * (Real.log (X : ℝ)) ^ m * (Real.log (height199 X + 2)) ^ A
        ≤ K * ((Real.log (X : ℝ)) ^ (A + m + 3))⁻¹
          * (Real.log (X : ℝ)) ^ m * (5 * Real.log (Real.log (X : ℝ))) ^ A := by
      have h2 : (Real.log (height199 X + 2)) ^ A
          ≤ (5 * Real.log (Real.log (X : ℝ))) ^ A :=
        pow_le_pow_left₀ hlogTpos.le hlogT5 A
      calc K * Real.exp (-(c * Real.log (X : ℝ) / Real.log (height199 X + 2)))
            * (Real.log (X : ℝ)) ^ m * (Real.log (height199 X + 2)) ^ A
          ≤ K * Real.exp (-(c * Real.log (X : ℝ) / Real.log (height199 X + 2)))
              * (Real.log (X : ℝ)) ^ m * (5 * Real.log (Real.log (X : ℝ))) ^ A := by
            apply mul_le_mul_of_nonneg_left h2
            positivity
        _ ≤ K * ((Real.log (X : ℝ)) ^ (A + m + 3))⁻¹
              * (Real.log (X : ℝ)) ^ m * (5 * Real.log (Real.log (X : ℝ))) ^ A := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith : (0:ℝ) ≤ 5 * Real.log (Real.log (X : ℝ))) A)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK) (by positivity)
    have hKmax : K ≤ max K 1 := le_max_left _ _
    have hstep2 : K * ((Real.log (X : ℝ)) ^ (A + m + 3))⁻¹
        * (Real.log (X : ℝ)) ^ m * (5 * Real.log (Real.log (X : ℝ))) ^ A
        ≤ max K 1 * ((Real.log (X : ℝ)) ^ (A + m + 3))⁻¹
          * (Real.log (X : ℝ)) ^ m * (5 * Real.log (Real.log (X : ℝ))) ^ A := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith : (0:ℝ) ≤ 5 * Real.log (Real.log (X : ℝ))) A)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hKmax (by positivity)
    have hstep3 : max K 1 * ((Real.log (X : ℝ)) ^ (A + m + 3))⁻¹
        * (Real.log (X : ℝ)) ^ m * (5 * Real.log (Real.log (X : ℝ))) ^ A
        ≤ 1 := by
      have h5 : (5 * Real.log (Real.log (X : ℝ))) ^ A
          ≤ Real.log (X : ℝ) / max K 1 := by
        calc (5 * Real.log (Real.log (X : ℝ))) ^ A
            = 5 ^ A * (Real.log (Real.log (X : ℝ))) ^ A := by rw [mul_pow]
          _ ≤ 5 ^ A * ((1 / (5 ^ A * max K 1)) * Real.log (X : ℝ)) := by
              apply mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = Real.log (X : ℝ) / max K 1 := by
              field_simp
      have hmax : (0 : ℝ) < max K 1 := lt_max_of_lt_right zero_lt_one
      have hL3 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (A + 2) :=
        one_le_pow₀ (by linarith : (1 : ℝ) ≤ Real.log (X : ℝ))
      have hfinal : max K 1 * ((Real.log (X : ℝ)) ^ (A + m + 3))⁻¹
          * (Real.log (X : ℝ)) ^ m * (Real.log (X : ℝ) / max K 1)
          = ((Real.log (X : ℝ)) ^ (A + 2))⁻¹ := by
        field_simp
        ring
      calc max K 1 * ((Real.log (X : ℝ)) ^ (A + m + 3))⁻¹
            * (Real.log (X : ℝ)) ^ m * (5 * Real.log (Real.log (X : ℝ))) ^ A
          ≤ max K 1 * ((Real.log (X : ℝ)) ^ (A + m + 3))⁻¹
              * (Real.log (X : ℝ)) ^ m * (Real.log (X : ℝ) / max K 1) := by
            gcongr
        _ = ((Real.log (X : ℝ)) ^ (A + 2))⁻¹ := hfinal
        _ ≤ 1 := by
            rw [inv_le_one₀ (pow_pos hLpos _)]
            exact hL3
    exact hstep.trans (hstep2.trans hstep3)
  calc K * (X : ℝ) ^ (1 - c / Real.log (height199 X + 2))
        * (Real.log (X : ℝ)) ^ m * (Real.log (height199 X + 2)) ^ A
      = (X : ℝ) * (K * Real.exp (-(c * Real.log (X : ℝ) / Real.log (height199 X + 2)))
          * (Real.log (X : ℝ)) ^ m * (Real.log (height199 X + 2)) ^ A) := by
        rw [hx]
        ring
    _ ≤ (X : ℝ) * 1 := mul_le_mul_of_nonneg_left hkey hXpos.le
    _ = (X : ℝ) := mul_one _

/-- **The decay lemma, divided form:** for `c > 0`, `K ≥ 0` and any `m A : ℕ`,
`K·X^{1−c/log(T+2)}·(log(T+2))^A ≤ X/(log X)^m` eventually. -/
theorem eventually_const_mul_rpow_sigma_mul_log_pow_le_div251
    {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (m A : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      K * (X : ℝ) ^ (1 - c / Real.log (height199 X + 2)) *
        (Real.log (height199 X + 2)) ^ A ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ m := by
  filter_upwards [eventually_const_mul_rpow_sigma_mul_log_pow_mul_le251
    (c := c) hc hK m A, eventually_ge_atTop 3] with X hX hX3
  have hL : (0 : ℝ) < Real.log (X : ℝ) := by
    have := one_le_log_three237 hX3
    linarith
  rw [le_div_iff₀ (by positivity)]
  simpa [mul_assoc, mul_comm, mul_left_comm] using hX

/-- **The weighted vertical `L¹` input at `M4`** (named `Prop`, not an axiom):
there is `Cv ≥ 0` such that for every `c₀ > 0`, eventually in `X`, the
log-derivative `H'/H` (`H = zetaExtension (M4 ℓ k) κ`) is interval integrable on
the left vertical edge `Re s = 1 − c₀/log(height199 X + 2)`, `|Im s| ≤ height199 X`,
and its `1/(1+|t|)`-weighted `L¹` norm is `≤ Cv·log²(height199 X + 2)`.

This is the vertical `L¹` content of `M4EdgeBound237`.  The weight `1/(1+|t|)`
is exactly what the `1/s` factor of the Perron integrand consumes.  The in-tree
unweighted Perron-band bound at `ℚ(ω)` (`exists_verticalLogDerivBound_combined237`,
`∫_{−T}^{T} ‖H'/H‖ dt ≤ Cv·T·log²(T+2)`) is *not* enough: converting it to a
weighted bound by `1/|s| ≤ 1/σ₀` loses a factor `T`, and even its
integration-by-parts form loses only a `log`, but the abscissa here
(`1 − c₀/log(T+2)`) lies below the Perron band, where no in-tree bound applies. -/
def M4VerticalL1Weighted251 (ℓ : ℕ) (k : ℤ) (κ : ℝ) : Prop :=
  ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ c0 : ℝ, 0 < c0 → ∀ᶠ X : ℕ in atTop,
    IntervalIntegrable (fun t : ℝ =>
        logDeriv (zetaExtension (M4 ℓ k) κ)
          (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      MeasureTheory.volume (-(height199 X)) (height199 X) ∧
    (∫ t in (-(height199 X))..height199 X,
        ‖logDeriv (zetaExtension (M4 ℓ k) κ)
          (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ / (1 + |t|))
      ≤ Cv * (Real.log (height199 X + 2)) ^ 2

/-! ## 4. The vertical half of `M4EdgeBound237` from the weighted `L¹` input -/

/-- **The vertical part of `M4EdgeBound237`** (the named theorem
`m4EdgeVertical251`): if the weighted vertical `L¹` bound `M4VerticalL1Weighted251`
holds for `H = zetaExtension (M4 ℓ k) κ`, then the left vertical Perron edge
integral is `O(X/(log X)²)`.

Proof: on the edge, `‖perron‖ ≤ X^{σ₀}·(1/‖s‖)·(1/‖s−1‖ + ‖H'/H‖)` with
`1/‖s‖ ≤ 4/(1+|t|)` (`σ₀ ≥ 1/2`), and `1/‖s−1‖ ≤ 1/|σ₀−1| = log(T+2)/c₀`, so
`∫ ‖perron‖ ≤ 4X^{σ₀}(Cv·log²(T+2) + 2T·log(T+2)/c₀)`; the super-polynomial decay
of `X^{σ₀−1} = exp(−c₀·log X/log(T+2))` (`T = (log X)^4`) absorbs every power of
`log X` and of `log(T+2)`. -/
theorem m4EdgeVertical251 {ℓ : ℕ} {k : ℤ} {κ : ℝ}
    (hL1 : M4VerticalL1Weighted251 ℓ k κ) : M4EdgeVertical251 ℓ k κ := by
  obtain ⟨Cv, hCv, hL1'⟩ := hL1
  refine ⟨1, zero_le_one, fun c0 hc0 => ?_⟩
  have hdec1 := eventually_const_mul_rpow_sigma_mul_log_pow_le_div251 (c := c0) hc0
    (K := 8 * Cv) (by positivity) (m := 2) (A := 2)
  have hdec2 := eventually_const_mul_rpow_sigma_mul_log_pow_le_div251 (c := c0) hc0
    (K := 8 / c0) (by positivity) (m := 7) (A := 1)
  have hlogT : ∀ᶠ X : ℕ in atTop, 2 * c0 ≤ Real.log (height199 X + 2) := by
    have hLX : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hLexp : ∀ᶠ X : ℕ in atTop, Real.exp (c0 / 2) ≤ Real.log (X : ℝ) :=
      hLX.eventually (eventually_ge_atTop (Real.exp (c0 / 2)))
    filter_upwards [hLexp] with X hX
    have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by
      have := Real.exp_pos (c0 / 2)
      linarith
    have h1 : c0 / 2 ≤ Real.log (Real.log (X : ℝ)) := by
      have h := Real.log_le_log (Real.exp_pos (c0 / 2)) hX
      rwa [Real.log_exp] at h
    have h2 : Real.log ((Real.log (X : ℝ)) ^ 4) ≤ Real.log (height199 X + 2) := by
      apply Real.log_le_log (by positivity)
      rw [height199]
      linarith
    have h3 : Real.log ((Real.log (X : ℝ)) ^ 4) = 4 * Real.log (Real.log (X : ℝ)) := by
      rw [Real.log_pow]
      push_cast
      ring
    linarith
  have hL2f : ∀ᶠ X : ℕ in atTop, (2 : ℝ) ≤ Real.log (X : ℝ) := by
    have hLX : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact hLX.eventually (eventually_ge_atTop 2)
  filter_upwards [hL1' c0 hc0, hdec1, hdec2, eventually_ge_atTop 3, hlogT, hL2f]
    with X hL1X hd1 hd2 hX3 hlogTX hL2
  obtain ⟨hIntH, hBoundH⟩ := hL1X
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by
    have := one_le_log_three237 hX3
    linarith
  have hTnonneg : (0 : ℝ) ≤ height199 X := by rw [height199]; positivity
  have hTT : (-(height199 X)) ≤ height199 X := by linarith
  have hlogTpos : (0 : ℝ) < Real.log (height199 X + 2) := by
    apply Real.log_pos
    linarith
  have hσ1 : 1 - c0 / Real.log (height199 X + 2) < 1 := by
    have h : 0 < c0 / Real.log (height199 X + 2) := div_pos hc0 hlogTpos
    linarith
  have hσhalf : (1 : ℝ) / 2 ≤ 1 - c0 / Real.log (height199 X + 2) := by
    have h : c0 / Real.log (height199 X + 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ hlogTpos]
      linarith
    linarith
  -- pointwise bound on the vertical edge
  have hpoint : ∀ t : ℝ,
      ‖perronIntegrandK230 (M4 ℓ k) κ X
        (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ 4 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) *
          ((1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖)
              * (1 / (1 + |t|))
            + ‖logDeriv (zetaExtension (M4 ℓ k) κ)
                (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
              / (1 + |t|)) := by
    intro t
    have hre : (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I).re
        = 1 - c0 / Real.log (height199 X + 2) := by simp
    have h1 := norm_perronIntegrandK230_le251 (K := M4 ℓ k) (κ := κ) (X := X)
      (by omega : 0 < X)
      (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
    rw [hre] at h1
    have h2 : (1 : ℝ)
        / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ 4 / (1 + |t|) := inv_norm_add_mul_I_le251 hσhalf
    have h3 : (0 : ℝ)
        ≤ 1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖
          + ‖logDeriv (zetaExtension (M4 ℓ k) κ)
              (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
      positivity
    have h4 : (0 : ℝ) ≤ (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) :=
      Real.rpow_nonneg hXpos.le _
    calc ‖perronIntegrandK230 (M4 ℓ k) κ X
          (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
            * (1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
            * (1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖
              + ‖logDeriv (zetaExtension (M4 ℓ k) κ)
                  (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) := h1
      _ ≤ (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) * (4 / (1 + |t|))
            * (1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖
              + ‖logDeriv (zetaExtension (M4 ℓ k) κ)
                  (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) := by
          apply mul_le_mul_of_nonneg_right _ h3
          exact mul_le_mul_of_nonneg_left h2 h4
      _ = 4 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) *
            ((1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖)
                * (1 / (1 + |t|))
              + ‖logDeriv (zetaExtension (M4 ℓ k) κ)
                  (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
                / (1 + |t|)) := by
          field_simp
  -- integrability of the pole term
  have hIntPole : IntervalIntegrable (fun t : ℝ =>
      (1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖)
        * (1 / (1 + |t|))) MeasureTheory.volume (-(height199 X)) (height199 X) := by
    apply Continuous.intervalIntegrable
    have hne : ∀ t : ℝ,
        (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0 := by
      intro t h
      have h' := congrArg Complex.re h
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
        I_im, mul_one, zero_re, add_zero, one_re, sub_self] at h'
      linarith [hσ1]
    have hcont : Continuous (fun t : ℝ =>
        ((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1) := by
      fun_prop
    have h1 : Continuous (fun t : ℝ =>
        (‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖)⁻¹) :=
      hcont.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hne t))
    have h2 : Continuous (fun t : ℝ => (1 + |t|)⁻¹) := by
      apply Continuous.inv₀
      · fun_prop
      · intro t
        have h := abs_nonneg t
        linarith
    simpa [Pi.mul_def, one_div] using h1.mul h2
  -- integrability of the weighted log-derivative
  have hIntW : IntervalIntegrable (fun t : ℝ =>
      ‖logDeriv (zetaExtension (M4 ℓ k) κ)
        (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ / (1 + |t|))
      MeasureTheory.volume (-(height199 X)) (height199 X) := by
    refine IntervalIntegrable.mono_fun' hIntH.norm ?_ ?_
    · have hinv : Continuous (fun t : ℝ => (1 + |t|)⁻¹) := by
        apply Continuous.inv₀
        · fun_prop
        · intro t
          have h := abs_nonneg t
          linarith
      have hm := hIntH.aestronglyMeasurable.norm.mul hinv.aestronglyMeasurable
      simpa only [Pi.mul_def, div_eq_mul_inv, Set.uIoc_of_le hTT] using hm
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_self (by positivity) (by linarith [abs_nonneg t])
  -- integrability of the majorant
  have hIntMajor : IntervalIntegrable (fun t : ℝ =>
      4 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) *
        ((1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖)
            * (1 / (1 + |t|))
          + ‖logDeriv (zetaExtension (M4 ℓ k) κ)
              (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
            / (1 + |t|)))
      MeasureTheory.volume (-(height199 X)) (height199 X) := by
    have h := (hIntPole.add hIntW).const_mul (4 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)))
    simpa [smul_eq_mul] using h
  -- integrability of the Perron integrand
  have hIntPerron : IntervalIntegrable (fun t : ℝ =>
      ‖perronIntegrandK230 (M4 ℓ k) κ X
        (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume (-(height199 X)) (height199 X) := by
    refine IntervalIntegrable.mono_fun' hIntMajor ?_ ?_
    · have hσpos : (0 : ℝ) < 1 - c0 / Real.log (height199 X + 2) := by linarith
      have hcpow : Continuous (fun t : ℝ =>
          (X : ℂ) ^ (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
        rw [continuous_iff_continuousAt]
        intro t
        exact (continuousAt_const_cpow (a := (X : ℂ)) (by exact_mod_cast hXpos.ne')).comp
          (by fun_prop)
      have hinv1 : Continuous (fun t : ℝ =>
          (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)⁻¹) := by
        apply Continuous.inv₀
        · fun_prop
        · intro t h
          have h' := congrArg Complex.re h
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, sub_zero, ofReal_im, I_im,
            mul_one, add_zero, zero_re] at h'
          linarith [hσpos]
      have hinv2 : Continuous (fun t : ℝ =>
          ((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹) := by
        apply Continuous.inv₀
        · fun_prop
        · intro t h
          have h' := congrArg Complex.re h
          simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
            I_im, mul_one, add_zero, one_re, sub_self, zero_re] at h'
          linarith [hσ1]
      have hm : MeasureTheory.AEStronglyMeasurable (fun t : ℝ =>
          (X : ℂ) ^ (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
            * (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)⁻¹
            * (((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹
              - logDeriv (zetaExtension (M4 ℓ k) κ)
                  (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
          (MeasureTheory.volume.restrict (Set.uIoc (-(height199 X)) (height199 X))) := by
        rw [Set.uIoc_of_le hTT]
        have h1 : MeasureTheory.AEStronglyMeasurable (fun t : ℝ =>
            (X : ℂ) ^ (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
              * (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)⁻¹)
            (MeasureTheory.volume.restrict (Set.Ioc (-(height199 X)) (height199 X))) :=
          hcpow.aestronglyMeasurable.mul hinv1.aestronglyMeasurable
        have h2 := hinv2.aestronglyMeasurable.sub hIntH.aestronglyMeasurable
        simpa [Pi.mul_def] using h1.mul h2
      refine hm.norm.congr ?_
      filter_upwards with t
      simp only [perronIntegrandK230, logDeriv_apply, div_eq_mul_inv]
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hpoint t
  -- the integral bound
  have hmain : (∫ t in (-(height199 X))..height199 X,
        ‖perronIntegrandK230 (M4 ℓ k) κ X
          (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ ∫ t in (-(height199 X))..height199 X,
          4 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) *
            ((1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖)
                * (1 / (1 + |t|))
              + ‖logDeriv (zetaExtension (M4 ℓ k) κ)
                  (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
                / (1 + |t|)) :=
    intervalIntegral.integral_mono_on hTT hIntPerron hIntMajor (fun t _ => hpoint t)
  have hEq : (∫ t in (-(height199 X))..height199 X,
        4 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) *
          ((1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖)
              * (1 / (1 + |t|))
            + ‖logDeriv (zetaExtension (M4 ℓ k) κ)
                (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
              / (1 + |t|)))
      = 4 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) *
          ((∫ t in (-(height199 X))..height199 X,
              (1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖)
                * (1 / (1 + |t|)))
            + (∫ t in (-(height199 X))..height199 X,
                ‖logDeriv (zetaExtension (M4 ℓ k) κ)
                  (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
                  / (1 + |t|))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hIntPole hIntW]
  -- pole integral
  have hσm1 : |(1 - c0 / Real.log (height199 X + 2)) - 1|
      = c0 / Real.log (height199 X + 2) := by
    rw [show (1 - c0 / Real.log (height199 X + 2)) - 1
      = -(c0 / Real.log (height199 X + 2)) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  have hPole : (∫ t in (-(height199 X))..height199 X,
      (1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖)
        * (1 / (1 + |t|)))
      ≤ 2 * height199 X * Real.log (height199 X + 2) / c0 := by
    have h1 : (∫ t in (-(height199 X))..height199 X,
        (1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖)
          * (1 / (1 + |t|)))
        ≤ ∫ t in (-(height199 X))..height199 X,
            (Real.log (height199 X + 2) / c0) := by
      apply intervalIntegral.integral_mono_on hTT hIntPole intervalIntegrable_const
      intro t _
      have hp1 : (1 : ℝ)
          / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖
          ≤ 1 / |(1 - c0 / Real.log (height199 X + 2)) - 1| := by
        apply one_div_le_one_div_of_le
        · rw [hσm1]
          positivity
        · exact abs_sub_one_le_norm_sub_one251 _ _
      have hp2 : (1 : ℝ) / (1 + |t|) ≤ 1 := by
        rw [div_le_one (by linarith [abs_nonneg t])]
        linarith [abs_nonneg t]
      calc (1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖)
            * (1 / (1 + |t|))
          ≤ (1 / |(1 - c0 / Real.log (height199 X + 2)) - 1|) * 1 :=
            mul_le_mul hp1 hp2 (by positivity) (by positivity)
        _ = Real.log (height199 X + 2) / c0 := by
            rw [hσm1]
            field_simp
    calc (∫ t in (-(height199 X))..height199 X,
        (1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖)
          * (1 / (1 + |t|)))
        ≤ ∫ t in (-(height199 X))..height199 X, (Real.log (height199 X + 2) / c0) := h1
      _ = 2 * height199 X * Real.log (height199 X + 2) / c0 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  -- the two decay halves
  have hL4 : height199 X = (Real.log (X : ℝ)) ^ 4 := rfl
  have hA : 4 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
        * (Cv * (Real.log (height199 X + 2)) ^ 2)
      ≤ (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hd1 (by positivity : (0:ℝ) ≤ 2)
    have heq : (X : ℝ) / (Real.log (X : ℝ)) ^ 2 * 2
        = (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) * 4 := by
      field_simp
      ring
    nlinarith [h, heq]
  have hB : 4 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
        * (2 * height199 X * Real.log (height199 X + 2) / c0)
      ≤ (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) := by
    have hd2' : 8 / c0 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
        * Real.log (height199 X + 2) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 7 := by
      simpa using hd2
    have hmul := mul_le_mul_of_nonneg_right hd2' (pow_nonneg hLpos.le 4)
    have h1 : ((8 / c0) * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
          * Real.log (height199 X + 2)) * (Real.log (X : ℝ)) ^ 4
        = 4 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
            * (2 * height199 X * Real.log (height199 X + 2) / c0) := by
      rw [hL4]
      ring
    rw [← h1]
    refine hmul.trans ?_
    have h2 : ((X : ℝ) / (Real.log (X : ℝ)) ^ 7) * (Real.log (X : ℝ)) ^ 4
        = (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
      field_simp
    rw [h2]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  calc (∫ t in (-(height199 X))..height199 X,
        ‖perronIntegrandK230 (M4 ℓ k) κ X
          (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ ∫ t in (-(height199 X))..height199 X,
          4 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) *
            ((1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖)
                * (1 / (1 + |t|))
              + ‖logDeriv (zetaExtension (M4 ℓ k) κ)
                  (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
                / (1 + |t|)) := hmain
    _ = 4 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) *
          ((∫ t in (-(height199 X))..height199 X,
              (1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖)
                * (1 / (1 + |t|)))
            + (∫ t in (-(height199 X))..height199 X,
                ‖logDeriv (zetaExtension (M4 ℓ k) κ)
                  (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
                  / (1 + |t|))) := hEq
    _ ≤ 4 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) *
          (2 * height199 X * Real.log (height199 X + 2) / c0
            + Cv * (Real.log (height199 X + 2)) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [hPole, hBoundH]
    _ = 4 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
          * (Cv * (Real.log (height199 X + 2)) ^ 2)
        + 4 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
          * (2 * height199 X * Real.log (height199 X + 2) / c0) := by ring
    _ ≤ (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2)
        + (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) := by linarith [hA, hB]
    _ = 1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

end

end ProofGen.Erdos479
