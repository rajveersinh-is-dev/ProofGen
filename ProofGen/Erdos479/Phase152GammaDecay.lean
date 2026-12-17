module

public import ProofGen.Erdos479.Phase151ZeroFree
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Erdős Problem 479: Phase 152 — Γ decay in the strip

**Gate outcome (read first).** Tier (B) is proved at the *sharp* rate,
by the finite-shift product formula (no contour rotation):

* `norm_Gamma_le_realGamma_mul_prod`: for `Re s > 0` and every `N`,
  `‖Γ(s)‖ ≤ Γ(Re s) · ∏_{j<N} (Re s + j)/‖s+j‖`, from the exact shift
  identity `Γ(s+N) = (∏_{j<N}(s+j))·Γ(s)`, Phase 151's integral bound
  `‖Γ(s+N)‖ ≤ Γ(Re s + N)`, and the real shift identity
  `Γ(σ+N) = Γ(σ)·∏_{j<N}(σ+j)`.
* `norm_Gamma_le_sharp_decay`: for `1/4 ≤ Re s ≤ 2`,
  `‖Γ(s)‖ ≤ (4e³)·(|Im s|+2)⁴·exp(-(π/2)·|Im s|)`. Proof: the product
  bound at `N = ⌈|Im s|²⌉₊+1`, with
  `∏ (Re s+j)/‖s+j‖ = exp(-½∑log(1+(Im s)²/(Re s+j)²))` and the sharp
  integral comparison `sum_log_one_add_sq_ge`
  (`∑_{j<N} log(1+u²/(σ+j)²) ≥ πu - 8log(u+2) - 6`, via
  `AntitoneOn.integral_le_sum`, SumIntegralComparisons.lean:104, and
  the antiderivative `x·log(1+u²/x²) + 2u·arctan(x/u)`,
  `integral_log_one_add_sq_div_sq`). An elementary weaker rate
  `c = (log 2)/4` (`norm_Gamma_le_exp_decay`, `≤ 8·exp(-(log2/4)|Im s|)`)
  is also proved by the same product with `N = ⌊|Im s|/2⌋₊`.
* `norm_Gamma_mul_cos_le`: the polynomial bound
  `‖Γ(s)·cos(πs/2)‖ ≤ (4e³)·(|Im s|+2)⁴` for `1/4 ≤ Re s ≤ 2`, by
  sharp Γ decay cancelling the cos growth
  `‖cos(πs/2)‖ ≤ exp((π/2)|Im s|)` (`norm_cos_pi_div_two_le`). This is
  exactly the `Γ`-factor Phase 151 identified as missing.
* Downstream: `norm_riemannZeta_le_of_neg_one_le_re_le_zero` gives
  `‖ζ(s)‖ ≤ (8e³)(|Im s|+2)⁴(4+log(|Im s|+2))` for `-1 ≤ Re s ≤ 0`,
  `|Im s| ≥ 2`, by the functional equation from the line
  `Re w ∈ [1,2]` (Phase 151 `norm_riemannZeta_le_log_of_mem`).

**Mathlib inventory (searches over `.lake/packages/mathlib/Mathlib`).**

* Euler limit found: `Complex.GammaSeq_tendsto_Gamma`
  (Gamma/Beta.lean:335), with
  `Complex.GammaSeq s n = n^s·n! / ∏_{j≤n}(s+j)` (Beta.lean:230).
  The finite-shift product route used here needs only
  `Complex.Gamma_add_one` iterated, so the limit formula is not needed.
* No contour-rotation API for the Γ integral: greps for sector/ray
  contour integrals applied to `GammaIntegral` return nothing; the
  only integral input is `Complex.Gamma_eq_integral` (Re s > 0).
* Stirling in Mathlib is factorial-only
  (`Mathlib/Analysis/SpecialFunctions/Stirling.lean`:
  `Stirling.tendsto_stirlingSeq_sqrt_pi`, `Stirling.le_factorial_stirling`);
  there is no complex Stirling formula for `Γ(σ+it)`.
* Comparison with `Γ(s+1)`: only
  `Complex.norm_Gamma_le_norm_Gamma_add_one` (Beta.lean:461, `1 ≤ ‖s‖`).
* Sum–integral comparison used for the sharp rate:
  `AntitoneOn.integral_le_sum` (SumIntegralComparisons.lean:104);
  arctan FTC data: `Real.arctan_inv_of_pos` (Arctan.lean:261),
  `Real.arctan_le_self` (Bounds.lean:228),
  `Real.hasDerivAt_arctan` (ArctanDeriv.lean:82).

**Why the strip bound for ζ (tier A) still does not close (honest).**
The Γcos factor is now polynomial, but the functional equation
relates `ζ(s)` at `0 < Re s < 1` to `ζ(1-s)` in the same open middle
strip, so FE alone cannot bound the middle strip. What is missing
is exactly a localized three-lines/Phragmén–Lindelöf interpolation
between the proved boundary bounds (`Re s = 0`: Phase 151
`norm_riemannZeta_I_mul_le`; `Re s = 1`: Phase 150 log bound), which
needs an a priori growth bound for `ζ` in the middle strip (e.g. a
uniform bound for the completed `ζ` via its Mellin representation
plus a lower bound for `|Γ(s/2)|`, or an Euler–Maclaurin partial
summation bound). Mathlib's Hadamard theorem
(`Complex.norm_le_interp_of_mem_verticalClosedStrip'`,
Hadamard.lean:611) requires `BddAbove` on the whole infinite strip,
which `ζ` does not satisfy (unbounded as `|Im s| → ∞` polynomially,
and singular at `s = 1`); no localized version is in Mathlib.
Note also that Phase 151's `StripBoundHyp` as stated quantifies over
all `1/2 ≤ Re s ≤ 3/2` including points arbitrarily close to the
pole `s = 1` with bounded right-hand side, so it cannot hold
verbatim; the usable form restricts to `2 ≤ |Im s|` (as in all of
Phase 151's applications). In particular `StripBoundHyp` is **not**
discharged unconditionally here, and Phase 151's conditional
zero-free regions are not upgraded. Tier achieved: **(B) Γ decay
proper (sharp rate) + Γcos polynomial + ζ bound on `Re ≤ 0`**;
tier (A) strip bound for ζ in the middle strip remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology

/-- **Finite shift identity (complex):** for `s` not a nonpositive
integer, `Γ(s+N) = (∏_{j<N} (s+j))·Γ(s)`, by induction from
`Complex.Gamma_add_one`. -/
theorem gamma_add_nat_eq_mul_prod {s : ℂ} (hs : ∀ k : ℕ, s ≠ -k) (N : ℕ) :
    Complex.Gamma (s + (N : ℂ))
      = (∏ j ∈ Finset.range N, (s + (j : ℂ))) * Complex.Gamma s := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hne : s + (N : ℂ) ≠ 0 := by
      intro h
      apply hs N
      have : s = -(N : ℂ) := by linear_combination h
      exact this
    have hsucc : s + ((N + 1 : ℕ) : ℂ) = (s + (N : ℂ)) + 1 := by push_cast; ring
    rw [hsucc, Complex.Gamma_add_one _ hne, ih, Finset.prod_range_succ]
    ring

/-- **Finite shift identity (real):** for `σ > 0`,
`Γ(σ+N) = Γ(σ)·∏_{j<N}(σ+j)`, by induction from `Real.Gamma_add_one`. -/
theorem realGamma_add_nat_eq_mul_prod {σ : ℝ} (hσ : 0 < σ) (N : ℕ) :
    Real.Gamma (σ + (N : ℝ))
      = (∏ j ∈ Finset.range N, (σ + (j : ℝ))) * Real.Gamma σ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hne : σ + (N : ℝ) ≠ 0 := by positivity
    have hsucc : σ + ((N + 1 : ℕ) : ℝ) = (σ + (N : ℝ)) + 1 := by push_cast; ring
    rw [hsucc, Real.Gamma_add_one hne, ih, Finset.prod_range_succ]
    ring

/-- **Product upper bound for `‖Γ(s)‖`:** for `Re s > 0` and every `N`,
`‖Γ(s)‖ ≤ Γ(Re s)·∏_{j<N}(Re s+j)/‖s+j‖`. This is the exact finite
product behind the decay estimate: the numerator `Γ(Re s + N)` is
bounded by the integral bound (Phase 151
`norm_Gamma_le_realGamma`), and the real shift identity turns it into
`Γ(Re s)` times the product of the real parts. -/
theorem norm_Gamma_le_realGamma_mul_prod {s : ℂ} (hs : 0 < s.re) (N : ℕ) :
    ‖Complex.Gamma s‖
      ≤ Real.Gamma s.re * ∏ j ∈ Finset.range N, (s.re + (j : ℝ)) / ‖s + (j : ℂ)‖ := by
  have hsne : ∀ k : ℕ, s ≠ -k := fun k hk => by
    have hre := congrArg Complex.re hk
    simp at hre
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hshift := gamma_add_nat_eq_mul_prod hsne N
  have hreN : (s + (N : ℂ)).re = s.re + (N : ℝ) := by simp
  have hbound : ‖Complex.Gamma (s + (N : ℂ))‖ ≤ Real.Gamma (s.re + (N : ℝ)) := by
    rw [← hreN]
    exact norm_Gamma_le_realGamma (by rw [hreN]; positivity)
  rw [realGamma_add_nat_eq_mul_prod hs N] at hbound
  have hnormprod : ‖(∏ j ∈ Finset.range N, (s + (j : ℂ))) * Complex.Gamma s‖
      = (∏ j ∈ Finset.range N, ‖s + (j : ℂ)‖) * ‖Complex.Gamma s‖ := by
    rw [norm_mul, norm_prod]
  rw [hshift, hnormprod] at hbound
  have hDpos : (0 : ℝ) < ∏ j ∈ Finset.range N, ‖s + (j : ℂ)‖ := by
    apply Finset.prod_pos
    intro j _
    rw [norm_pos_iff]
    intro hzero
    have hre := congrArg Complex.re hzero
    simp at hre
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  rw [Finset.prod_div_distrib, ← mul_div_assoc, le_div_iff₀ hDpos]
  calc ‖Complex.Gamma s‖ * (∏ j ∈ Finset.range N, ‖s + (j : ℂ)‖)
      = (∏ j ∈ Finset.range N, ‖s + (j : ℂ)‖) * ‖Complex.Gamma s‖ := mul_comm _ _
    _ ≤ (∏ j ∈ Finset.range N, (s.re + (j : ℝ))) * Real.Gamma s.re := hbound
    _ = Real.Gamma s.re * (∏ j ∈ Finset.range N, (s.re + (j : ℝ))) := mul_comm _ _

/-- **Real Γ on an interval is at most the endpoint maximum**, by
log-convexity (`Real.convexOn_Gamma`, BohrMollerup.lean:122). -/
theorem realGamma_le_max_endpoint {a b σ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : a ≤ σ) (h2 : σ ≤ b) :
    Real.Gamma σ ≤ max (Real.Gamma a) (Real.Gamma b) := by
  rcases eq_or_lt_of_le h1 with hab | hlt
  · -- σ = a (after possibly swapping roles via hab and h2 antisymmetry is not
    -- needed: hab : σ = a is false direction; handle directly below)
    have hσa : σ = a := hab.symm
    rw [hσa]
    exact le_max_left _ _
  by_cases hσb : σ = b
  · rw [hσb]; exact le_max_right _ _
  have hab : a < b := lt_of_le_of_ne (h1.trans h2) (fun h => hσb (le_antisymm h2 (h ▸ h1)))
  set θ : ℝ := (σ - a) / (b - a) with hθdef
  have hθ0 : (0 : ℝ) ≤ θ := by rw [hθdef]; positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθdef, div_le_one (by linarith : (0 : ℝ) < b - a)]; linarith
  have hσeq : σ = (1 - θ) * a + θ * b := by
    rw [hθdef]; field_simp; ring
  have hmem1 : a ∈ Set.Ioi (0 : ℝ) := ha
  have hmem2 : b ∈ Set.Ioi (0 : ℝ) := hb
  have hconv := Real.convexOn_Gamma.2 hmem1 hmem2 (sub_nonneg.mpr hθ1) hθ0
    (by ring : (1 - θ) + θ = 1)
  simp only [smul_eq_mul] at hconv
  rw [hσeq]
  refine hconv.trans ?_
  have hM1 : (1 - θ) * Real.Gamma a ≤ (1 - θ) * max (Real.Gamma a) (Real.Gamma b) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hθ1)
  have hM2 : θ * Real.Gamma b ≤ θ * max (Real.Gamma a) (Real.Gamma b) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0
  have hsum : (1 - θ) * max (Real.Gamma a) (Real.Gamma b)
      + θ * max (Real.Gamma a) (Real.Gamma b)
      = max (Real.Gamma a) (Real.Gamma b) := by ring
  linarith [hM1, hM2, hsum]

/-- **Real Γ on `[1/4, 2]` is at most `4`:** by endpoint maximality,
`Γ(1/4) = 4·Γ(5/4) ≤ 4·max(Γ(1), Γ(2)) = 4` and `Γ(2) = 1`. -/
theorem realGamma_le_four_of_mem {σ : ℝ} (h1 : (1 : ℝ) / 4 ≤ σ) (h2 : σ ≤ 2) :
    Real.Gamma σ ≤ 4 := by
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    have h := Real.Gamma_nat_eq_factorial 1
    norm_num at h ⊢
  have hG54 : Real.Gamma (5 / 4 : ℝ) ≤ 1 := by
    have h := realGamma_le_max_endpoint (a := 1) (b := 2) (σ := 5 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [Real.Gamma_one, hG2, max_self] at h
    exact h
  have hG14 : Real.Gamma (1 / 4 : ℝ) ≤ 4 := by
    have h := Real.Gamma_add_one (s := (1 / 4 : ℝ)) (by norm_num)
    have heq : (1 / 4 : ℝ) + 1 = 5 / 4 := by norm_num
    rw [heq] at h
    linarith [h, hG54]
  have h := realGamma_le_max_endpoint (a := 1 / 4) (b := 2) (σ := σ)
    (by norm_num) (by norm_num) h1 h2
  rw [hG2] at h
  exact h.trans (max_le hG14 (by norm_num))

/-- `‖s+j‖² = (Re s + j)² + (Im s)²`. -/
theorem norm_add_natCast_sq (s : ℂ) (j : ℕ) :
    ‖s + (j : ℂ)‖ ^ 2 = (s.re + (j : ℝ)) ^ 2 + s.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

/-- Each product factor with `Re s + j ≤ |Im s|` is at most `1/√2`:
its square is `(Re s+j)²/((Re s+j)² + (Im s)²) ≤ 1/2`. -/
theorem div_norm_add_natCast_le_sqrt_half {s : ℂ} (hs : 0 < s.re) (j : ℕ)
    (hj : s.re + (j : ℝ) ≤ |s.im|) :
    (s.re + (j : ℝ)) / ‖s + (j : ℂ)‖ ≤ Real.sqrt (1 / 2) := by
  have hpos : (0 : ℝ) < s.re + (j : ℝ) := by
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hsq : ((s.re + (j : ℝ)) / ‖s + (j : ℂ)‖) ^ 2 ≤ 1 / 2 := by
    rw [div_pow, norm_add_natCast_sq]
    have hden : (0 : ℝ) < (s.re + (j : ℝ)) ^ 2 + s.im ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    have ht2 : (s.re + (j : ℝ)) ^ 2 ≤ s.im ^ 2 := by
      have h := pow_le_pow_left₀ hpos.le hj 2
      rwa [sq_abs] at h
    nlinarith [ht2]
  exact Real.le_sqrt_of_sq_le hsq

/-- **Exponential Γ decay in a strip (elementary rate):** for
`1/4 ≤ Re s ≤ 2`, `‖Γ(s)‖ ≤ 8·exp(-(log 2 / 4)·|Im s|)`, with the
explicit rate `c = (log 2)/4`. Proof: the product bound
`norm_Gamma_le_realGamma_mul_prod` at `N = ⌊|Im s|/2⌋₊`; for
`|Im s| ≥ 4` every factor is `≤ 1/√2`, giving
`(1/√2)^N ≤ 2·exp(-(log 2/4)·|Im s|)` since `N ≥ |Im s|/2 - 1`; for
`|Im s| ≤ 4` the bound `‖Γ(s)‖ ≤ Γ(Re s) ≤ 4 ≤ 8·exp(-(log 2/4)·|Im s|)`
closes. The rate is not sharp (sharp rate is `π/2`); see the header. -/
theorem norm_Gamma_le_exp_decay {s : ℂ} (h1 : (1 : ℝ) / 4 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖Complex.Gamma s‖ ≤ 8 * Real.exp (-(Real.log 2 / 4) * |s.im|) := by
  have hspos : 0 < s.re := by linarith
  have hΓσ : Real.Gamma s.re ≤ 4 := realGamma_le_four_of_mem h1 h2
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  by_cases ht : |s.im| ≤ 4
  · have hbound : ‖Complex.Gamma s‖ ≤ 4 :=
      (norm_Gamma_le_realGamma hspos).trans hΓσ
    have hexp : (1 : ℝ) / 2 ≤ Real.exp (-(Real.log 2 / 4) * |s.im|) := by
      have hle : (Real.log 2 / 4) * |s.im| ≤ Real.log 2 := by
        have h := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ Real.log 2 / 4)
        have heq : (Real.log 2 / 4) * (4 : ℝ) = Real.log 2 := by ring
        linarith [h, heq]
      have h1 : -(Real.log 2) ≤ -(Real.log 2 / 4) * |s.im| := by
        have : (Real.log 2 / 4) * |s.im| = (Real.log 2 / 4) * |s.im| := rfl
        linarith [hle]
      have h2' : Real.exp (-(Real.log 2)) ≤ Real.exp (-(Real.log 2 / 4) * |s.im|) :=
        Real.exp_le_exp.mpr h1
      have h3 : Real.exp (-(Real.log 2)) = 1 / 2 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
        norm_num
      linarith [h2', h3.le]
    calc ‖Complex.Gamma s‖ ≤ 4 := hbound
      _ = 8 * (1 / 2) := by ring
      _ ≤ 8 * Real.exp (-(Real.log 2 / 4) * |s.im|) :=
          mul_le_mul_of_nonneg_left hexp (by norm_num)
  · push Not at ht
    set N : ℕ := ⌊|s.im| / 2⌋₊ with hNdef
    have hprod := norm_Gamma_le_realGamma_mul_prod hspos N
    have hfactor : ∀ j ∈ Finset.range N,
        (s.re + (j : ℝ)) / ‖s + (j : ℂ)‖ ≤ Real.sqrt (1 / 2) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hjle : (j : ℝ) ≤ |s.im| / 2 := by
        have hfloor : ((N : ℝ)) ≤ |s.im| / 2 :=
          Nat.floor_le (by positivity : (0:ℝ) ≤ |s.im| / 2)
        have hjc : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj.le
        linarith [hfloor, hjc]
      apply div_norm_add_natCast_le_sqrt_half hspos j
      linarith [hjle, h2, ht]
    have hprodle : (∏ j ∈ Finset.range N, (s.re + (j : ℝ)) / ‖s + (j : ℂ)‖)
        ≤ (Real.sqrt (1 / 2)) ^ N := by
      calc (∏ j ∈ Finset.range N, (s.re + (j : ℝ)) / ‖s + (j : ℂ)‖)
          ≤ ∏ _j ∈ Finset.range N, Real.sqrt (1 / 2) :=
            Finset.prod_le_prod₀ (fun j _ => div_nonneg (by
              have hj0 : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
              linarith [hspos]) (norm_nonneg _)) hfactor
        _ = (Real.sqrt (1 / 2)) ^ N := by
            rw [Finset.prod_const, Finset.card_range]
    have hpow_eq : (Real.sqrt (1 / 2)) ^ N
        = Real.exp (-(Real.log 2 / 2) * (N : ℝ)) := by
      have hpos : (0 : ℝ) < (Real.sqrt (1 / 2)) ^ N := by positivity
      calc (Real.sqrt (1 / 2)) ^ N
          = Real.exp (Real.log ((Real.sqrt (1 / 2)) ^ N)) := (Real.exp_log hpos).symm
        _ = Real.exp (-(Real.log 2 / 2) * (N : ℝ)) := by
            congr 1
            rw [Real.log_pow, Real.log_sqrt (show (0:ℝ) ≤ 1 / 2 by norm_num)]
            have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
              rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
            rw [hloghalf]
            ring
    have hNge : |s.im| / 2 - 1 ≤ (N : ℝ) := by
      have hlt := Nat.lt_floor_add_one (|s.im| / 2)
      rw [← hNdef] at hlt
      linarith [hlt]
    have hexponent : -(Real.log 2 / 2) * (N : ℝ)
        ≤ -(Real.log 2 / 4) * |s.im| + Real.log 2 := by
      have hmul := mul_le_mul_of_nonneg_left hNge
        (show (0 : ℝ) ≤ Real.log 2 / 2 by linarith [hlog2])
      nlinarith [hmul, hlog2]
    have hpowle : (Real.sqrt (1 / 2)) ^ N
        ≤ 2 * Real.exp (-(Real.log 2 / 4) * |s.im|) := by
      rw [hpow_eq]
      calc Real.exp (-(Real.log 2 / 2) * (N : ℝ))
          ≤ Real.exp (-(Real.log 2 / 4) * |s.im| + Real.log 2) :=
            Real.exp_le_exp.mpr hexponent
        _ = Real.exp (-(Real.log 2 / 4) * |s.im|) * Real.exp (Real.log 2) :=
            Real.exp_add _ _
        _ = 2 * Real.exp (-(Real.log 2 / 4) * |s.im|) := by
            rw [Real.exp_log (by norm_num : (0:ℝ) < 2)]; ring
    refine hprod.trans ?_
    refine (mul_le_mul hΓσ (hprodle.trans hpowle)
      (Finset.prod_nonneg fun j _ => div_nonneg (by
        have hj0 : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
        linarith [hspos]) (norm_nonneg _)) (by norm_num)).trans_eq ?_
    ring

/-- **Existential form of the Γ decay bound (target statement):**
`∃ C c θ, 0 < c ∧ ∀ s, 1/2 ≤ Re s ≤ 2 → ‖Γ(s)‖ ≤ C·(1+|Im s|)^θ·e^{-c|Im s|}`,
with `C = 8`, `c = (log 2)/4`, `θ = 0`. -/
theorem exists_norm_Gamma_le_exp_decay :
    ∃ C c θ : ℝ, 0 < c ∧ ∀ s : ℂ, (1 : ℝ) / 2 ≤ s.re → s.re ≤ 2 →
      ‖Complex.Gamma s‖ ≤ C * (1 + |s.im|) ^ θ * Real.exp (-c * |s.im|) := by
  refine ⟨8, Real.log 2 / 4, 0, by positivity, fun s h1 h2 => ?_⟩
  have h := norm_Gamma_le_exp_decay (s := s) (by linarith) h2
  simpa using h

/-- Antiderivative for `log (1 + u²/x²)`: the derivative of
`x·log(1+u²/x²) + 2u·arctan(x/u)` is `log(1+u²/x²)` for `x, u > 0`. -/
theorem hasDerivAt_mul_log_add_arctan {u x : ℝ} (hu : 0 < u) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => y * Real.log (1 + u ^ 2 / y ^ 2)
      + 2 * u * Real.arctan (y / u)) (Real.log (1 + u ^ 2 / x ^ 2)) x := by
  have hxne : x ≠ 0 := ne_of_gt hx
  have hune : u ≠ 0 := ne_of_gt hu
  have hgpos : (0 : ℝ) < 1 + u ^ 2 / x ^ 2 := by positivity
  have hg : HasDerivAt (fun y : ℝ => (1 : ℝ) + u ^ 2 / y ^ 2)
      (-(2 * u ^ 2 / (x * (x ^ 2 + u ^ 2))) * (1 + u ^ 2 / x ^ 2)) x := by
    have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hinv : HasDerivAt (fun y : ℝ => (y ^ 2)⁻¹) (-(2 * x) / (x ^ 2) ^ 2) x :=
      hpow.inv (pow_ne_zero 2 hxne)
    have hdiv : HasDerivAt (fun y : ℝ => u ^ 2 / y ^ 2)
        (u ^ 2 * (-(2 * x) / (x ^ 2) ^ 2)) x := by
      have h := hinv.const_mul (u ^ 2)
      simpa [div_eq_mul_inv] using h
    have h := hdiv.const_add (1 : ℝ)
    convert h using 1
    field_simp
  have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + u ^ 2 / y ^ 2))
      (-(2 * u ^ 2 / (x * (x ^ 2 + u ^ 2)))) x := by
    have h := hg.log hgpos.ne'
    convert h using 1
    field_simp
  have hF1 : HasDerivAt (fun y : ℝ => y * Real.log (1 + u ^ 2 / y ^ 2))
      (Real.log (1 + u ^ 2 / x ^ 2) - 2 * u ^ 2 / (x ^ 2 + u ^ 2)) x := by
    have h := (hasDerivAt_id x).mul hlog
    convert h using 1
    · ext y; simp [Pi.mul_apply]
    · simp only [id_eq]
      field_simp
      ring
  have hF2 : HasDerivAt (fun y : ℝ => 2 * u * Real.arctan (y / u))
      (2 * u ^ 2 / (x ^ 2 + u ^ 2)) x := by
    have hid : HasDerivAt (fun y : ℝ => y / u) (1 / u) x := by
      simpa using (hasDerivAt_id x).div_const u
    have har : HasDerivAt (fun y : ℝ => Real.arctan (y / u))
        ((1 / (1 + (x / u) ^ 2)) * (1 / u)) x := hid.arctan
    have h := har.const_mul (2 * u)
    convert h using 1
    field_simp
    ring
  have h := hF1.add hF2
  convert h using 1
  ring

/-- FTC evaluation: `∫_a^b log(1+u²/x²) dx = F(b) - F(a)` with
`F(x) = x·log(1+u²/x²) + 2u·arctan(x/u)`. -/
theorem integral_log_one_add_sq_div_sq {u a b : ℝ} (hu : 0 < u) (ha : 0 < a)
    (hab : a ≤ b) :
    ∫ x in a..b, Real.log (1 + u ^ 2 / x ^ 2)
      = (b * Real.log (1 + u ^ 2 / b ^ 2) + 2 * u * Real.arctan (b / u))
        - (a * Real.log (1 + u ^ 2 / a ^ 2) + 2 * u * Real.arctan (a / u)) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => y * Real.log (1 + u ^ 2 / y ^ 2)
        + 2 * u * Real.arctan (y / u)) (Real.log (1 + u ^ 2 / x ^ 2)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hasDerivAt_mul_log_add_arctan hu (ha.trans_le hx.1)
  have hint : IntervalIntegrable (fun x : ℝ => Real.log (1 + u ^ 2 / x ^ 2))
      MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    intro x hx
    have hx0 : (0 : ℝ) < x := ha.trans_le hx.1
    apply ContinuousAt.continuousWithinAt
    refine ContinuousAt.log ?_ ?_
    · exact continuousAt_const.add
        (continuousAt_const.div (by fun_prop : ContinuousAt (fun y : ℝ => y ^ 2) x)
          (pow_ne_zero 2 (ne_of_gt hx0)))
    · positivity
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- The function `x ↦ log(1+u²/x²)` is antitone on `[σ, σ+N]`. -/
theorem antitoneOn_log_one_add_sq_div_sq {σ u : ℝ} (hσ : 0 < σ) (N : ℕ) :
    AntitoneOn (fun x : ℝ => Real.log (1 + u ^ 2 / x ^ 2))
      (Set.Icc σ (σ + (N : ℝ))) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) < x := hσ.trans_le hx.1
  have hy0 : (0 : ℝ) < y := hσ.trans_le hy.1
  apply Real.log_le_log (by positivity)
  have hdiv : u ^ 2 / y ^ 2 ≤ u ^ 2 / x ^ 2 := by
    rcases eq_or_lt_of_le (sq_nonneg u) with h0 | hpos
    · simp [← h0]
    · exact div_le_div_of_nonneg_left (sq_nonneg u) (pow_pos hx0 2)
        (pow_le_pow_left₀ hx0.le hxy 2)
  linarith

/-- **Sharp sum lower bound:** for `1/4 ≤ σ ≤ 2`, `u > 0`, and
`u² ≤ σ+N`,
`∑_{j<N} log(1+u²/(σ+j)²) ≥ πu - 8·log(u+2) - 6`.
By `AntitoneOn.integral_le_sum` the sum is at least
`∫_σ^{σ+N} log(1+u²/x²) dx = F(σ+N) - F(σ)` with
`F(x) = x·log(1+u²/x²) + 2u·arctan(x/u)`;
`F(σ+N) ≥ πu - 2u²/(σ+N) ≥ πu - 2` since `arctan(b/u) = π/2 - arctan(u/b)`
and `arctan ≤ id`, and `F(σ) ≤ 8·log(u+2) + 4`. -/
theorem sum_log_one_add_sq_ge {σ u : ℝ} (hσ1 : (1 : ℝ) / 4 ≤ σ) (hσ2 : σ ≤ 2)
    (hu : 0 < u) (N : ℕ) (hN : u ^ 2 ≤ σ + (N : ℝ)) :
    Real.pi * u - 8 * Real.log (u + 2) - 6
      ≤ ∑ j ∈ Finset.range N, Real.log (1 + u ^ 2 / (σ + (j : ℝ)) ^ 2) := by
  have hσ : (0 : ℝ) < σ := by linarith
  set b : ℝ := σ + (N : ℝ) with hbdef
  have hb : (0 : ℝ) < b := by rw [hbdef]; positivity
  have hanti := antitoneOn_log_one_add_sq_div_sq (u := u) hσ N
  have hsumge : (∫ x in σ..b, Real.log (1 + u ^ 2 / x ^ 2))
      ≤ ∑ j ∈ Finset.range N, Real.log (1 + u ^ 2 / (σ + (j : ℝ)) ^ 2) := by
    have h := hanti.integral_le_sum
    exact h
  have hint := integral_log_one_add_sq_div_sq (u := u) (a := σ) (b := b) hu hσ
    (by rw [hbdef]; simp [Nat.cast_nonneg])
  -- Lower bound for F(b).
  have hFb : Real.pi * u - 2
      ≤ b * Real.log (1 + u ^ 2 / b ^ 2) + 2 * u * Real.arctan (b / u) := by
    have hterm : (0 : ℝ) ≤ b * Real.log (1 + u ^ 2 / b ^ 2) :=
      mul_nonneg hb.le (Real.log_nonneg (by
        have : (0:ℝ) ≤ u ^ 2 / b ^ 2 := by positivity
        linarith))
    have harctan_eq : Real.arctan (b / u) = Real.pi / 2 - Real.arctan (u / b) := by
      have h := Real.arctan_inv_of_pos (show (0:ℝ) < b / u by positivity)
      rw [inv_div] at h
      linarith [h]
    have harctan_le : Real.arctan (u / b) ≤ u / b :=
      Real.arctan_le_self (by positivity)
    have hmul := mul_le_mul_of_nonneg_left harctan_le
      (show (0:ℝ) ≤ 2 * u by positivity)
    have hub : u ^ 2 / b ≤ 1 := by
      rw [div_le_one hb]
      rw [hbdef] at hN ⊢
      exact hN
    have heq1 : 2 * u * (u / b) = 2 * (u ^ 2 / b) := by field_simp
    have heq2 : 2 * u * Real.arctan (b / u)
        = Real.pi * u - 2 * u * Real.arctan (u / b) := by
      rw [harctan_eq]; ring
    linarith [hterm, hmul, heq1, heq2, hub, hu]
  -- Upper bound for F(σ).
  have hFσ : σ * Real.log (1 + u ^ 2 / σ ^ 2) + 2 * u * Real.arctan (σ / u)
      ≤ 8 * Real.log (u + 2) + 4 := by
    have hlognn : (0 : ℝ) ≤ Real.log (1 + u ^ 2 / σ ^ 2) :=
      Real.log_nonneg (by
        have hnn : (0:ℝ) ≤ u ^ 2 / σ ^ 2 := by positivity
        linarith)
    have hlogle : Real.log (1 + u ^ 2 / σ ^ 2) ≤ 4 * Real.log (u + 2) := by
      have hσ2sq : (1 : ℝ) / 16 ≤ σ ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 / 4) hσ1 2
        norm_num at h ⊢
        exact h
      have hdiv : u ^ 2 / σ ^ 2 ≤ 16 * u ^ 2 := by
        rw [div_le_iff₀ (by positivity : (0:ℝ) < σ ^ 2)]
        have h := mul_le_mul_of_nonneg_right hσ2sq (sq_nonneg u)
        nlinarith [h]
      have harg : 1 + u ^ 2 / σ ^ 2 ≤ (u + 2) ^ 4 := by
        have h4 : 1 + 16 * u ^ 2 ≤ (u + 2) ^ 4 := by
          nlinarith [pow_nonneg hu.le 4, mul_nonneg hu.le (sq_nonneg u),
            sq_nonneg u, hu.le, sq_nonneg (u + 1)]
        linarith [hdiv, h4]
      calc Real.log (1 + u ^ 2 / σ ^ 2) ≤ Real.log ((u + 2) ^ 4) :=
            Real.log_le_log (by positivity) harg
        _ = 4 * Real.log (u + 2) := by
            rw [Real.log_pow]; push_cast; ring
    have hterm1 : σ * Real.log (1 + u ^ 2 / σ ^ 2) ≤ 8 * Real.log (u + 2) := by
      have h := mul_le_mul hσ2 hlogle hlognn (by norm_num : (0:ℝ) ≤ 2)
      refine h.trans_eq (by ring)
    have hterm2 : 2 * u * Real.arctan (σ / u) ≤ 4 := by
      have har : Real.arctan (σ / u) ≤ σ / u :=
        Real.arctan_le_self (by positivity)
      have h := mul_le_mul_of_nonneg_left har (show (0:ℝ) ≤ 2 * u by positivity)
      have heq : 2 * u * (σ / u) = 2 * σ := by
        field_simp
      linarith [h, heq, hσ2]
    linarith [hterm1, hterm2]
  rw [hint] at hsumge
  linarith [hsumge, hFb, hFσ]

/-- **Sharp Γ decay in a strip:** for `1/4 ≤ Re s ≤ 2`,
`‖Γ(s)‖ ≤ (4·e³)·(|Im s|+2)⁴·exp(-(π/2)·|Im s|)`.
This is the product bound at `N = ⌈|Im s|²⌉₊+1` combined with
`sum_log_one_add_sq_ge`: the product of the factors
`(Re s+j)/‖s+j‖` is `exp(-½∑log(1+(Im s)²/(Re s+j)²))`, and the sharp
sum lower bound `π|Im s| - 8log(|Im s|+2) - 6` converts to the rate
`π/2` with polynomial loss `(|Im s|+2)⁴`. This is exactly the rate
needed to cancel `cos(πs/2)` growth (see `norm_cos_pi_div_two_le`). -/
theorem norm_Gamma_le_sharp_decay {s : ℂ} (h1 : (1 : ℝ) / 4 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖Complex.Gamma s‖ ≤ (4 * Real.exp 3) * (|s.im| + 2) ^ 4
      * Real.exp (-(Real.pi / 2) * |s.im|) := by
  have hspos : 0 < s.re := by linarith
  have hΓσ : Real.Gamma s.re ≤ 4 := realGamma_le_four_of_mem h1 h2
  rcases eq_or_ne s.im 0 with him0 | him0
  · -- Im s = 0: s is real, Γ(s) = Γ(Re s) ≤ 4.
    have hsreal : s = ((s.re : ℝ) : ℂ) := by
      rw [← Complex.re_add_im s, him0]
      simp
    have hnorm : ‖Complex.Gamma s‖ = Real.Gamma s.re := by
      rw [hsreal, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.Gamma_nonneg_of_nonneg hspos.le)]
      simp
    have hexp3 : (1 : ℝ) ≤ Real.exp 3 :=
      Real.one_le_exp_iff.mpr (by norm_num)
    rw [hnorm]
    refine hΓσ.trans ?_
    rw [him0]
    simp only [abs_zero, mul_zero, Real.exp_zero, mul_one]
    rw [show ((0 : ℝ) + 2) ^ 4 = (16 : ℝ) by norm_num]
    linarith [hexp3]
  · set u : ℝ := |s.im| with hudef
    have hu : 0 < u := abs_pos.mpr him0
    set N : ℕ := ⌈u ^ 2⌉₊ + 1 with hNdef
    have hN : u ^ 2 ≤ s.re + (N : ℝ) := by
      have hceil : u ^ 2 ≤ ((⌈u ^ 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
      have hNge : ((⌈u ^ 2⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by
        rw [hNdef]; push_cast
        have hnn : (0 : ℝ) ≤ ((⌈u ^ 2⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith [hnn]
      linarith [hceil, hNge, hspos]
    have hprod := norm_Gamma_le_realGamma_mul_prod hspos N
    have hfactorlog : ∀ j : ℕ,
        Real.log ((s.re + (j : ℝ)) / ‖s + (j : ℂ)‖)
          = -(1 / 2) * Real.log (1 + u ^ 2 / (s.re + (j : ℝ)) ^ 2) := by
      intro j
      have hσj : (0 : ℝ) < s.re + (j : ℝ) := by
        have : (0:ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      have hsq : ((s.re + (j : ℝ)) / ‖s + (j : ℂ)‖) ^ 2
          = (1 + u ^ 2 / (s.re + (j : ℝ)) ^ 2)⁻¹ := by
        rw [div_pow, norm_add_natCast_sq]
        have hnormsq : (s.re + (j : ℝ)) ^ 2 + s.im ^ 2
            = (s.re + (j : ℝ)) ^ 2 + u ^ 2 := by
          rw [hudef, sq_abs]
        rw [hnormsq]
        field_simp [ne_of_gt hσj]
      calc Real.log ((s.re + (j : ℝ)) / ‖s + (j : ℂ)‖)
          = (1 / 2) * Real.log (((s.re + (j : ℝ)) / ‖s + (j : ℂ)‖) ^ 2) := by
            rw [Real.log_pow]; push_cast; ring
        _ = -(1 / 2) * Real.log (1 + u ^ 2 / (s.re + (j : ℝ)) ^ 2) := by
            rw [hsq, Real.log_inv]; ring
    have hprod_eq : (∏ j ∈ Finset.range N, (s.re + (j : ℝ)) / ‖s + (j : ℂ)‖)
        = Real.exp (∑ j ∈ Finset.range N,
            Real.log ((s.re + (j : ℝ)) / ‖s + (j : ℂ)‖)) := by
      rw [Real.exp_sum]
      apply Finset.prod_congr rfl
      intro j _
      have hσj : (0 : ℝ) < s.re + (j : ℝ) := by
        have : (0:ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      have hne : s + (j : ℂ) ≠ 0 := by
        intro hzero
        have hre := congrArg Complex.re hzero
        simp at hre
        have : (0:ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith [hspos, hre]
      rw [Real.exp_log (div_pos hσj (norm_pos_iff.mpr hne))]
    have hsumlog : (∑ j ∈ Finset.range N,
          Real.log ((s.re + (j : ℝ)) / ‖s + (j : ℂ)‖))
        = -(1 / 2) * ∑ j ∈ Finset.range N,
            Real.log (1 + u ^ 2 / (s.re + (j : ℝ)) ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hfactorlog j
    have hsumge := sum_log_one_add_sq_ge (σ := s.re) (u := u) h1 h2 hu N hN
    have hprod_le : (∏ j ∈ Finset.range N, (s.re + (j : ℝ)) / ‖s + (j : ℂ)‖)
        ≤ Real.exp 3 * (u + 2) ^ 4 * Real.exp (-(Real.pi / 2) * u) := by
      have hexp_le : Real.exp (-(1 / 2) * ∑ j ∈ Finset.range N,
            Real.log (1 + u ^ 2 / (s.re + (j : ℝ)) ^ 2))
          ≤ Real.exp (-(1 / 2) * (Real.pi * u - 8 * Real.log (u + 2) - 6)) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left hsumge
          (show (0:ℝ) ≤ (1 : ℝ) / 2 by norm_num)
        linarith [h]
      have harg_eq : -(1 / 2) * (Real.pi * u - 8 * Real.log (u + 2) - 6)
          = (3 + 4 * Real.log (u + 2)) + (-(Real.pi / 2) * u) := by ring
      have h4 : Real.exp (4 * Real.log (u + 2)) = (u + 2) ^ 4 := by
        calc Real.exp (4 * Real.log (u + 2))
            = Real.exp (Real.log ((u + 2) ^ 4)) := by
              congr 1
              rw [Real.log_pow]; push_cast; ring
          _ = (u + 2) ^ 4 := Real.exp_log (by positivity)
      calc (∏ j ∈ Finset.range N, (s.re + (j : ℝ)) / ‖s + (j : ℂ)‖)
          = Real.exp (-(1 / 2) * ∑ j ∈ Finset.range N,
              Real.log (1 + u ^ 2 / (s.re + (j : ℝ)) ^ 2)) := by
            rw [hprod_eq, hsumlog]
        _ ≤ Real.exp (-(1 / 2) * (Real.pi * u - 8 * Real.log (u + 2) - 6)) := hexp_le
        _ = Real.exp 3 * (u + 2) ^ 4 * Real.exp (-(Real.pi / 2) * u) := by
            rw [harg_eq, Real.exp_add, Real.exp_add, h4]
    refine hprod.trans ?_
    refine (mul_le_mul hΓσ hprod_le
      (Finset.prod_nonneg fun j _ => div_nonneg (by
        have hj0 : (0:ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith [hspos]) (norm_nonneg _)) (by norm_num)).trans_eq ?_
    rw [hudef]
    ring

/-- **`cos` growth on vertical lines:** `‖cos(πs/2)‖ ≤ exp(π|Im s|/2)`,
from `cos z = (e^{iz}+e^{-iz})/2` and `‖e^w‖ = e^{Re w}` with
`Re(±iz) = ∓π Im s / 2`. -/
theorem norm_cos_pi_div_two_le (s : ℂ) :
    ‖Complex.cos (Real.pi * s / 2)‖ ≤ Real.exp (Real.pi * |s.im| / 2) := by
  set z : ℂ := (Real.pi : ℂ) * s / 2 with hzdef
  have hcos : Complex.cos z
      = (Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2 := rfl
  have hre1 : (z * Complex.I).re = -(Real.pi * s.im / 2) := by
    simp [hzdef]
  have hre2 : (-z * Complex.I).re = Real.pi * s.im / 2 := by
    have h : (-z * Complex.I) = -(z * Complex.I) := by ring
    rw [h]
    simp [hre1]
  have hπnn : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hle1 : -(Real.pi * s.im / 2) ≤ Real.pi * |s.im| / 2 := by
    have h := mul_nonneg hπnn (sub_nonneg.mpr (le_abs_self (-s.im)))
    rw [abs_neg] at h
    nlinarith [h]
  have hle2 : Real.pi * s.im / 2 ≤ Real.pi * |s.im| / 2 := by
    have h := mul_nonneg hπnn (sub_nonneg.mpr (le_abs_self s.im))
    nlinarith [h]
  have hexp1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp (Real.pi * |s.im| / 2) := by
    rw [Complex.norm_exp, hre1]
    exact Real.exp_le_exp.mpr hle1
  have hexp2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp (Real.pi * |s.im| / 2) := by
    rw [Complex.norm_exp, hre2]
    exact Real.exp_le_exp.mpr hle2
  rw [hcos, norm_div, Complex.norm_two]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hsum : ‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖
      ≤ Real.exp (Real.pi * |s.im| / 2) + Real.exp (Real.pi * |s.im| / 2) :=
    add_le_add hexp1 hexp2
  refine (div_le_div_of_nonneg_right hsum (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

/-- **Polynomial bound for `Γ(s)·cos(πs/2)` in the strip:** for
`1/4 ≤ Re s ≤ 2`, `‖Γ(s)·cos(πs/2)‖ ≤ (4e³)·(|Im s|+2)⁴`. This is
the sharp Γ decay `exp(-(π/2)|Im s|)` cancelling the cos growth
`exp((π/2)|Im s|)`; it is stronger than the exponential
`Γ·cos` bound the weaker rate `(log 2)/4` would give. This is the
`Γ`-factor input Phase 151 identified for the functional equation;
the remaining strip-bound gap is isolated in the file header. -/
theorem norm_Gamma_mul_cos_le {s : ℂ} (h1 : (1 : ℝ) / 4 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖Complex.Gamma s * Complex.cos (Real.pi * s / 2)‖
      ≤ (4 * Real.exp 3) * (|s.im| + 2) ^ 4 := by
  have hΓ := norm_Gamma_le_sharp_decay h1 h2
  have hcos := norm_cos_pi_div_two_le s
  have hexpprod : Real.exp (-(Real.pi / 2) * |s.im|)
      * Real.exp (Real.pi * |s.im| / 2) = 1 := by
    rw [← Real.exp_add]
    have : -(Real.pi / 2) * |s.im| + Real.pi * |s.im| / 2 = 0 := by ring
    rw [this, Real.exp_zero]
  rw [norm_mul]
  refine (mul_le_mul hΓ hcos (norm_nonneg _) (by positivity)).trans_eq ?_
  calc (4 * Real.exp 3) * (|s.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |s.im|)
        * Real.exp (Real.pi * |s.im| / 2)
      = ((4 * Real.exp 3) * (|s.im| + 2) ^ 4)
        * (Real.exp (-(Real.pi / 2) * |s.im|) * Real.exp (Real.pi * |s.im| / 2)) := by ring
    _ = (4 * Real.exp 3) * (|s.im| + 2) ^ 4 := by rw [hexpprod]; ring

/-- **Existential sharp form:** `∃ C θ, ∀ s, 1/2 ≤ Re s ≤ 2 →
‖Γ(s)‖ ≤ C·(1+|Im s|)^θ·exp(-(π/2)·|Im s|)`, with `C = 64·e³`,
`θ = 4` (since `|Im s|+2 ≤ 2(1+|Im s|)`). -/
theorem exists_norm_Gamma_le_sharp_decay :
    ∃ C θ : ℝ, ∀ s : ℂ, (1 : ℝ) / 2 ≤ s.re → s.re ≤ 2 →
      ‖Complex.Gamma s‖ ≤ C * (1 + |s.im|) ^ θ
        * Real.exp (-(Real.pi / 2) * |s.im|) := by
  refine ⟨64 * Real.exp 3, 4, fun s h1 h2 => ?_⟩
  have h := norm_Gamma_le_sharp_decay (s := s) (by linarith) h2
  have hfactor : (|s.im| + 2) ^ 4 ≤ 16 * (1 + |s.im|) ^ 4 := by
    have hle : (|s.im| + 2) ≤ 2 * (1 + |s.im|) := by
      have := abs_nonneg s.im
      linarith
    have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ |s.im| + 2) hle 4
    refine h.trans_eq (by ring)
  have hrpow : (1 + |s.im|) ^ (4 : ℝ) = (1 + |s.im|) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrpow]
  refine h.trans ?_
  have hnonneg : (0 : ℝ) ≤ (4 * Real.exp 3) * Real.exp (-(Real.pi / 2) * |s.im|) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_right hfactor hnonneg
  calc (4 * Real.exp 3) * (|s.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |s.im|)
      = (|s.im| + 2) ^ 4 * ((4 * Real.exp 3) * Real.exp (-(Real.pi / 2) * |s.im|)) := by ring
    _ ≤ (16 * (1 + |s.im|) ^ 4) * ((4 * Real.exp 3) * Real.exp (-(Real.pi / 2) * |s.im|)) := hmul
    _ = 64 * Real.exp 3 * (1 + |s.im|) ^ 4 * Real.exp (-(Real.pi / 2) * |s.im|) := by ring

/-- **ζ bound on `Re s ∈ [-1, 0]` for `|Im s| ≥ 2`** (downstream use of
the Γcos bound): by the functional equation at `w = 1-s`
(`Re w ∈ [1,2]`), `‖ζ(s)‖ = 2(2π)^{-Re w}‖Γ(w)cos(πw/2)‖‖ζ(w)‖`
(Phase 151 `riemannZeta_norm_one_sub`), the factor `(2π)^{-Re w} ≤ 1`,
`norm_Gamma_mul_cos_le` at `w`, and Phase 151's log bound at `w`:
`‖ζ(w)‖ ≤ 4 + log(|Im s|+2)`. Hence
`‖ζ(s)‖ ≤ (8e³)(|Im s|+2)⁴(4+log(|Im s|+2))` on `-1 ≤ Re s ≤ 0`.
Together with Phase 151's bounds on `Re s = 0` and `1 ≤ Re s ≤ 2`,
the only region in the strip `0 ≤ Re s ≤ 1` still missing a
polynomial bound is the open middle strip itself (see header). -/
theorem norm_riemannZeta_le_of_neg_one_le_re_le_zero {s : ℂ}
    (h1 : (-1 : ℝ) ≤ s.re) (h2 : s.re ≤ 0) (ht : 2 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ (8 * Real.exp 3) * (|s.im| + 2) ^ 4
      * (4 + Real.log (|s.im| + 2)) := by
  set w : ℂ := 1 - s with hwdef
  have hwr : w.re = 1 - s.re := by simp [hwdef]
  have hwi : w.im = -s.im := by simp [hwdef]
  have hw1 : (1 : ℝ) ≤ w.re := by rw [hwr]; linarith
  have hw2 : w.re ≤ 2 := by rw [hwr]; linarith
  have hwne : ∀ n : ℕ, w ≠ -n := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp at hre
    rw [hwr] at hre
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith [hre]
  have hwne1 : w ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp [hwi] at him
    rw [him] at ht
    norm_num at ht
  have hFE := riemannZeta_norm_one_sub (s := w) hwne hwne1
  have h1w : (1 - w) = s := by rw [hwdef]; ring
  rw [h1w] at hFE
  have hfactor : (2 * Real.pi) ^ (-w.re) ≤ 1 := by
    have hbase : (1 : ℝ) ≤ 2 * Real.pi := by
      have h := Real.pi_gt_three
      linarith
    have hwre0 : (0 : ℝ) ≤ w.re := by linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith [hwre0])
  have hΓcos : ‖Complex.Gamma w * Complex.cos (Real.pi * w / 2)‖
      ≤ (4 * Real.exp 3) * (|s.im| + 2) ^ 4 := by
    have h := norm_Gamma_mul_cos_le (s := w) (by linarith : (1:ℝ)/4 ≤ w.re) hw2
    rwa [hwi, abs_neg] at h
  have hζw : ‖riemannZeta w‖ ≤ 4 + Real.log (|s.im| + 2) := by
    have h := norm_riemannZeta_le_log_of_mem (s := w) hw1 hw2 (by
      rw [hwi, abs_neg]; exact ht)
    rwa [hwi, abs_neg] at h
  have hΓcos' : ‖Complex.Gamma w‖ * ‖Complex.cos (Real.pi * w / 2)‖
      ≤ (4 * Real.exp 3) * (|s.im| + 2) ^ 4 := by
    rwa [norm_mul] at hΓcos
  rw [hFE]
  have hlognn : (0 : ℝ) ≤ 4 + Real.log (|s.im| + 2) := by
    have : (0 : ℝ) ≤ Real.log (|s.im| + 2) :=
      Real.log_nonneg (by linarith [ht, abs_nonneg s.im])
    linarith
  have hstep : 2 * (2 * Real.pi) ^ (-w.re) * ‖Complex.Gamma w‖
        * ‖Complex.cos (Real.pi * w / 2)‖ * ‖riemannZeta w‖
      ≤ 2 * ((4 * Real.exp 3) * (|s.im| + 2) ^ 4) * (4 + Real.log (|s.im| + 2)) := by
    have hA : (0 : ℝ) ≤ ‖Complex.Gamma w‖ * ‖Complex.cos (Real.pi * w / 2)‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hB : (2 * (2 * Real.pi) ^ (-w.re)) ≤ 2 := by linarith [hfactor]
    have hC : (0 : ℝ) ≤ (4 * Real.exp 3) * (|s.im| + 2) ^ 4 * (4 + Real.log (|s.im| + 2)) := by
      positivity
    calc 2 * (2 * Real.pi) ^ (-w.re) * ‖Complex.Gamma w‖
          * ‖Complex.cos (Real.pi * w / 2)‖ * ‖riemannZeta w‖
        = (2 * (2 * Real.pi) ^ (-w.re))
          * ((‖Complex.Gamma w‖ * ‖Complex.cos (Real.pi * w / 2)‖) * ‖riemannZeta w‖) := by ring
      _ ≤ 2 * (((4 * Real.exp 3) * (|s.im| + 2) ^ 4) * (4 + Real.log (|s.im| + 2))) := by
          apply mul_le_mul hB _ (by positivity) (by norm_num)
          exact mul_le_mul hΓcos' hζw (norm_nonneg _) (by positivity)
      _ = 2 * ((4 * Real.exp 3) * (|s.im| + 2) ^ 4) * (4 + Real.log (|s.im| + 2)) := by ring
  refine hstep.trans_eq ?_
  ring

end ProofGen.Erdos479
