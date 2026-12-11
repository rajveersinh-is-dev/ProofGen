module

public import ProofGen.Erdos479.Phase149Mertens
public import ProofGen.Erdos479.Phase135BrunTitchmarsh
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Erdős Problem 479: Phase 150 — Quantitative Mertens rate attempt / BT boundary

**Gate outcome (read first).** Of the three tiers targeted in this phase,
**none of (A) quantitative Mertens, (B) uniform Brun–Titchmarsh from the
ε-Type-II bound, or (C) a full zero-free region for `ζ` is proved.** What
is proved, unconditionally, is:

* **(C) fragment — uniform bounds for `ζ` on and right of `Re s = 1`:**
  `tsum_nat_rpow_neg_le` (`∑' n, n^{-σ} ≤ 1 + 1/(σ-1)` for real `σ > 1`),
  `norm_riemannZeta_le_of_one_lt_re`
  (`‖ζ(s)‖ ≤ 1 + 1/(Re s − 1)`, uniform in `Im s`), the quantitative
  3-4-1 lower bound `le_norm_riemannZeta_of_one_lt_re_le_two`
  (`‖ζ(s)‖ ≥ (Re s − 1)/2` for `1 < Re s ≤ 2`, uniform in `Im s`), from
  Mathlib's `DirichletCharacter.norm_LFunction_product_ge_one` at modulus
  `1` (combined: `norm_riemannZeta_bounds`); and the classical line
  bound `norm_riemannZeta_one_add_I_le`: `‖ζ(1+it)‖ ≤ 4 + log(|t|+2)`
  for `|t| ≥ 2`, proved by partial summation at `σ ∈ (1,2]`
  (`norm_riemannZeta_le_log_of_one_lt_re_le_two`, via the per-interval
  sum–integral comparison `norm_cpow_neg_sub_integral_le`) followed by
  `σ → 1⁺`. A zero-free region is **not** deduced (see below).
* **(B) boundary — where the ε-form does and does not close:**
  `psiAP_le_fixed_prime` (for each *fixed* prime `q`, the ε-form
  `ψ(X;q,a) ≤ (1+ε)X/φ(q)` eventually, from Mathlib's PNT in arithmetic
  progressions) and `psiAP_le_prime_of_small_totient` /
  `psiAP_le_prime_of_sq_le` (Phase 135's bound
  `psiAP_le_prime` upgrades to `(12+ε)X/φ(q)` only when
  `96(X+q²)(log X)φ(q) ≤ ε²X`, in particular only for `φ(q) log X ≲ ε²`
  when `q² ≤ X` — i.e. only for `q` bounded in terms of `ε`).

**Mathlib search evidence (this phase; greps over
`.lake/packages/mathlib/Mathlib`).**

* *No PNT error term.* The only `ψ`/`θ` asymptotics are
  `Chebyshev.tendsto_psi_div_atTop`, `Chebyshev.isEquivalent_psi_id`,
  `Chebyshev.tendsto_theta_div_atTop`, `Nat.isEquivalent_primeCounting`
  (`Mathlib/NumberTheory/LSeries/WeakPNT.lean` lines 84, 90, 96, 143):
  `Tendsto`/`IsEquivalent` statements, no `IsBigO` bound on `ψ(x) − x`.
  The only quantitative `ψ` bound of error type is
  `Chebyshev.psi_sub_theta_le` (`ψ x − θ x ≤ 2√x log x`,
  `Mathlib/NumberTheory/Chebyshev.lean` line 533), which controls
  `ψ − θ`, not `ψ − x`.
* *No quantitative Wiener–Ikehara.* `WienerIkehara.tendsto_sum_div`
  (`Mathlib/NumberTheory/LSeries/WienerIkehara.lean` line 700) concludes
  only a `Tendsto`; there is no rate version, so Phase 149's
  `M(x) = o(x)` cannot be upgraded to `|M(x)| ≤ C·x/(log x)^A` from the
  Mathlib Tauberian theorem.
* *No zero-free region.* Greps for `zeroFree`, `ZeroFree`, `zero-free`
  over `Mathlib` return nothing. Nonvanishing is only on the closed
  half-plane `Re s ≥ 1`: `DirichletCharacter.LFunction_ne_zero_of_one_le_re`
  (`Nonvanishing.lean` line 404) and
  `riemannZeta_ne_zero_of_one_le_re` (line 417); the 3-4-1 input
  `norm_LFunction_product_ge_one` (line 314) is stated only for
  `Re s > 1`. The horizontal bound `LFunction_isBigO_horizontal`
  (line 340) is *local at a fixed* `y` (a `𝓝[>] 0` statement along one
  horizontal line), not uniform in `t`. Hadamard's three-lines theorem
  `Complex.norm_le_interp_of_mem_verticalClosedStrip'`
  (`Mathlib/Analysis/Complex/Hadamard.lean` line 611) exists, but there
  is no Mathlib bound for `‖ζ(σ+it)‖` in a vertical strip at all (grep
  for `norm_riemannZeta` bounds returns only the nonvanishing lemmas).
* *No summatory Möbius.* Greps for `summatory` / Mertens-over-`μ` /
  `tendsto.*moebius` return nothing (Phase 149's
  `tendsto_mertensReal_div_atTop` is, at present, the only source).

**Why (A) and (B) do not close here (honest arithmetic).**

* (A) `∀ A, ∃ C X₀, ∀ x ≥ X₀, |M(x)| ≤ C·x/(log x)^A` would follow from
  a quantitative PNT error term, hence from a zero-free region
  `ζ(σ+it) ≠ 0` for `σ ≥ 1 − c/log(|t|+2)` plus a contour shift. The
  (C) fragment proved here supplies the `σ ≥ 1` half of that argument:
  the line bound `‖ζ(1+it)‖ ≤ 4 + log(|t|+2)` is proved above (and is
  uniform for `σ ∈ [1,2]` by the same proof). What is still missing
  for a zero-free region is a polynomial bound for `ζ` in a strip
  *left* of `Re s = 1` (e.g. `σ ∈ [1/2, 2]`, via the functional
  equation), to feed Hadamard interpolation
  (`norm_le_interp_of_mem_verticalClosedStrip'`) together with the
  3-4-1 lower bound, and then a contour shift / quantitative
  Tauberian step to pass from the zero-free region to an error term
  for `ψ` and `M`. Neither the strip bound nor a quantitative
  Wiener–Ikehara/contour-shift is in Mathlib, and formalising them
  is beyond one phase. **(A) and the zero-free region are not claimed.**
* (B) Uniform BT `ψ(X;q,a) ≤ (C+ε)X/φ(q)` for prime `q ≤ X^{1/2}` does
  not follow from the ε-Type-II bound of Phase 149 through the
  Phase 135 assembly: the Cauchy–Schwarz error over `φ(q)` characters
  has size `√(φ(q) · Σ^*|ψ(X,χ)|²)/φ(q)`, and even with an
  `ε·Q·log Q`-improved Σ^* bound the ratio of error to main term
  `X/φ(q)` is `≫ 1` for large `q` (it grows like `√(φ(q) log X)` with
  the Phase 135 input, and like `ε^{1/2}√(φ(q)) log X` with the
  ε-input). The theorems proved here record precisely the region
  where the assembly *does* close (fixed `q`, resp. `φ(q) log X ≲ ε²`).
  **Uniform BT is not claimed.**

The (C) fragment is the quantitative form of Mathlib's 3-4-1
nonvanishing on `σ ≥ 1`: as `σ → 1⁺` the lower bound `(σ−1)/2` tends
to `0` uniformly in `t`, which is exactly the absence of a zero-free
region width — pushing nonvanishing to `σ < 1` requires the strip
bound left of the line plus three-lines interpolation (see above),
with the line bound `norm_riemannZeta_one_add_I_le` now in hand.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology

/-- **Real zeta bound:** for real `σ > 1`,
`∑' n : ℕ, (n : ℝ)^(-σ) ≤ 1 + 1/(σ − 1)`, by the integral test
(`AntitoneOn.tsum_comp_add_le_integral` at `N = 1`, then
`integral_Ioi_rpow_of_lt`): the `n = 0` term is `0`, the `n = 1` term
is `1`, and the tail from `n = 2` is at most `∫_1^∞ x^{-σ} dx`. -/
theorem tsum_nat_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, (n : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hσ0 : (0 : ℝ) < σ := by linarith
  have hfun : (fun n : ℕ => (n : ℝ) ^ (-σ)) = (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) := by
    funext n
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
    rw [hfun]
    exact Real.summable_nat_rpow_inv.mpr hσ
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Ici (((1 : ℕ) : ℝ))) := by
    intro a ha b hb hab
    simp only [Set.mem_Ici, Nat.cast_one] at ha hb
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hab (by linarith)
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-σ))
      (Set.Ioi (((1 : ℕ) : ℝ))) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by simp)
  have hnn : ∀ t ∈ Set.Ioi (((1 : ℕ) : ℝ)), 0 ≤ t ^ (-σ) := by
    intro t ht
    simp only [Set.mem_Ioi, Nat.cast_one] at ht
    exact Real.rpow_nonneg (by linarith) _
  have htail := AntitoneOn.tsum_comp_add_le_integral 1 hanti hint hnn
  rw [integral_Ioi_rpow_of_lt (a := -σ) (by linarith) (show (0 : ℝ) < ((1 : ℕ) : ℝ) by simp)] at htail
  have hinteq : - (((1 : ℕ) : ℝ)) ^ (-σ + 1) / (-σ + 1) = 1 / (σ - 1) := by
    simp only [Nat.cast_one, Real.one_rpow]
    rw [show (-σ + 1) = -(σ - 1) by ring, neg_div_neg_eq]
  rw [hinteq] at htail
  have hsum1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
    (summable_nat_add_iff 1).mpr hsum
  have h1 := hsum.tsum_eq_zero_add
  have h2 := hsum1.tsum_eq_zero_add
  have hf0 : ((0 : ℕ) : ℝ) ^ (-σ) = 0 := by
    simp only [Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr hσ0.ne')]
  have hf1 : (((0 + 1 : ℕ) : ℝ)) ^ (-σ) = 1 := by simp
  calc (∑' n : ℕ, (n : ℝ) ^ (-σ))
      = 1 + ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (-σ) := by
        rw [h1, h2, hf0, hf1]
        simp
    _ ≤ 1 + 1 / (σ - 1) := by linarith [htail]

/-- **Uniform upper bound for `ζ` off the line:** for `Re s > 1`,
`‖riemannZeta s‖ ≤ 1 + 1/(Re s − 1)`, uniform in `Im s`, by the triangle
inequality for the Dirichlet series (`tsum_riemannZetaSummand`,
`norm_tsum_le_tsum_norm`) and `tsum_nat_rpow_neg_le`. -/
theorem norm_riemannZeta_le_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ 1 + 1 / (s.re - 1) := by
  rw [← tsum_riemannZetaSummand hs]
  refine (norm_tsum_le_tsum_norm (summable_riemannZetaSummand hs)).trans ?_
  have heq : (∑' n : ℕ, ‖riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs) n‖)
      = ∑' n : ℕ, (n : ℝ) ^ (-s.re) := by
    apply tsum_congr
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have h1 : riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs) (0 : ℕ) = 0 :=
        map_zero _
      rw [h1, norm_zero]
      simp only [Nat.cast_zero,
        Real.zero_rpow (neg_ne_zero.mpr (ne_of_gt (by linarith : (0 : ℝ) < s.re)))]
    · simp only [riemannZetaSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
      rw [Complex.norm_natCast_cpow_of_re_ne_zero _
        (by rw [Complex.neg_re]; exact neg_ne_zero.mpr (by linarith : s.re ≠ 0) :
          (-s).re ≠ 0), Complex.neg_re]
  rw [heq]
  exact tsum_nat_rpow_neg_le hs

/-- **Quantitative 3-4-1 lower bound (uniform in `t`):** for
`1 < Re s ≤ 2`, `(Re s − 1)/2 ≤ ‖riemannZeta s‖`. From
`DirichletCharacter.norm_LFunction_product_ge_one` at modulus `1`
(all three L-functions are `ζ` by `LFunction_modOne_eq`) together with
the uniform upper bound
`norm_riemannZeta_le_of_one_lt_re` at `σ` and `σ + 2it`:
`1 ≤ ‖ζ(σ)‖³‖ζ(s)‖⁴‖ζ(σ+2it)‖ ≤ (2/(σ−1))⁴‖ζ(s)‖⁴`. As `σ → 1⁺`
the bound tends to `0` uniformly in `t`: this is the `σ > 1` shadow
of nonvanishing, *not* a zero-free region (see the file header). -/
theorem le_norm_riemannZeta_of_one_lt_re_le_two {s : ℂ} (hs1 : 1 < s.re)
    (hs2 : s.re ≤ 2) :
    (s.re - 1) / 2 ≤ ‖riemannZeta s‖ := by
  set σ : ℝ := s.re with hσdef
  have hx : (0 : ℝ) < σ - 1 := by linarith
  have hprod := DirichletCharacter.norm_LFunction_product_ge_one (N := 1)
    (χ := (1 : DirichletCharacter ℂ 1)) hx s.im
  have hpt1 : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) = (σ : ℂ) := by push_cast; ring
  have hpt2 : (σ : ℂ) + Complex.I * ((s.im : ℝ) : ℂ) = s := by
    rw [hσdef, mul_comm Complex.I (((s.im : ℝ)) : ℂ)]
    exact Complex.re_add_im s
  simp only [DirichletCharacter.LFunction_modOne_eq] at hprod
  rw [hpt1, hpt2, norm_mul, norm_mul, norm_pow, norm_pow] at hprod
  have hU : ∀ z : ℂ, z.re = σ → ‖riemannZeta z‖ ≤ 1 + 1 / (σ - 1) := by
    intro z hz
    have h := norm_riemannZeta_le_of_one_lt_re (show 1 < z.re by rw [hz]; linarith)
    rwa [hz] at h
  have hUle : 1 + 1 / (σ - 1) ≤ 2 / (σ - 1) := by
    have h1 : (1 : ℝ) ≤ 1 / (σ - 1) :=
      one_le_one_div hx (by linarith)
    have e : (2 : ℝ) / (σ - 1) = 1 / (σ - 1) + 1 / (σ - 1) := by ring
    rw [e]
    linarith [h1]
  have hUσ : ‖riemannZeta (σ : ℂ)‖ ≤ 2 / (σ - 1) :=
    (hU (σ : ℂ) (by simp)).trans hUle
  have hUs : ‖riemannZeta s‖ ≤ 2 / (σ - 1) := (hU s hσdef.symm).trans hUle
  have hz2re : ((σ : ℂ) + 2 * Complex.I * ((s.im : ℝ) : ℂ)).re = σ := by simp
  have hU2 : ‖riemannZeta ((σ : ℂ) + 2 * Complex.I * ((s.im : ℝ) : ℂ))‖
      ≤ 2 / (σ - 1) := (hU _ hz2re).trans hUle
  have hle1 : (1 : ℝ) ≤ (2 / (σ - 1)) ^ 3 * ‖riemannZeta s‖ ^ 4 * (2 / (σ - 1)) := by
    refine hprod.trans ?_
    exact mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hUσ 3) le_rfl
        (by positivity) (by positivity)) hU2 (by positivity) (by positivity)
  have h4 : ((σ - 1) / 2) ^ 4 ≤ ‖riemannZeta s‖ ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hle1
      (by positivity : (0 : ℝ) ≤ ((σ - 1) / 2) ^ 4)
    refine (le_trans (by rw [mul_one]) hmul).trans_eq ?_
    field_simp
  exact (pow_le_pow_iff_left₀ (by linarith : (0 : ℝ) ≤ (σ - 1) / 2)
    (norm_nonneg _) (by norm_num : (4 : ℕ) ≠ 0)).mp h4

/-- **Two-sided uniform bound:** for `1 < Re s ≤ 2`,
`(Re s − 1)/2 ≤ ‖riemannZeta s‖ ≤ 2/(Re s − 1)`, uniform in `Im s`.
The loss as `Re s → 1⁺` on both sides is exactly the missing
zero-free-region input (see the file header). -/
theorem norm_riemannZeta_bounds {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re ≤ 2) :
    (s.re - 1) / 2 ≤ ‖riemannZeta s‖ ∧ ‖riemannZeta s‖ ≤ 2 / (s.re - 1) := by
  refine ⟨le_norm_riemannZeta_of_one_lt_re_le_two hs1 hs2, ?_⟩
  have hx : (0 : ℝ) < s.re - 1 := by linarith
  refine (norm_riemannZeta_le_of_one_lt_re hs1).trans ?_
  have h1 : (1 : ℝ) ≤ 1 / (s.re - 1) := one_le_one_div hx (by linarith)
  have e : (2 : ℝ) / (s.re - 1) = 1 / (s.re - 1) + 1 / (s.re - 1) := by ring
  rw [e]
  linarith [h1]

/-- Auxiliary: Mathlib's AP-sum at integral points is `psiAP`. -/
theorem sum_modEq_Icc_zero_eq_psiAP {q a : ℕ} (X : ℕ) :
    (∑ n ∈ Finset.Icc 0 X with n ≡ a [MOD q], ArithmeticFunction.vonMangoldt n)
      = psiAP X q a := by
  unfold psiAP
  simp only [Finset.sum_filter]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) ?_).symm
  intro n hn0 hn1
  simp only [Finset.mem_Icc] at hn0 hn1
  have hn0' : n = 0 := by
    have h : ¬ 1 ≤ n := fun h1 => hn1 ⟨h1, hn0.2⟩
    omega
  subst hn0'
  by_cases h : (0 : ℕ) ≡ a [MOD q] <;> simp [h]

/-- **(B), fixed-modulus ε-form (non-uniform):** for each *fixed* prime
`q` and `(a, q) = 1`, `ψ(X;q,a) ≤ (1+ε)X/φ(q)` for all large `X`
(from Mathlib's PNT in arithmetic progressions,
`ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop`).
The threshold `X₀` depends on `q` and `ε`; uniformity in `q` is the
content of Brun–Titchmarsh and is *not* obtained (see header). -/
theorem psiAP_le_fixed_prime {q a : ℕ} (hq : q.Prime) (ha : a.Coprime q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      psiAP X q a ≤ (1 + ε) * (X : ℝ) / (q.totient : ℝ) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq.pos
  have htend := (ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop
    ha).comp tendsto_natCast_atTop_atTop
  have htend2 : Tendsto (fun X : ℕ => psiAP X q a / (X : ℝ)) atTop
      (𝓝 ((q.totient : ℝ))⁻¹) := by
    refine htend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X _hX
    simp only [Function.comp_apply]
    rw [Nat.floor_natCast, sum_modEq_Icc_zero_eq_psiAP]
  obtain ⟨X0, hX0⟩ := Metric.tendsto_atTop.mp htend2 (ε / (q.totient : ℝ))
    (by positivity)
  refine ⟨max X0 1, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_right X0 1) hX
  have hdist := hX0 X (le_trans (le_max_left X0 1) hX)
  rw [Real.dist_eq] at hdist
  have hlt : psiAP X q a / (X : ℝ) < (1 + ε) / (q.totient : ℝ) := by
    have h := (abs_lt.mp hdist).2
    have he : ((q.totient : ℝ))⁻¹ + ε / (q.totient : ℝ)
        = (1 + ε) / (q.totient : ℝ) := by
      field_simp
    linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hlt2 := (div_lt_iff₀ hXpos).mp hlt
  exact hlt2.le.trans_eq (by ring)

/-- **(B), closing region for the Phase 135 bound:** if
`96(X+q²)(log X)φ(q) ≤ ε²X` then Phase 135's prime-modulus bound
upgrades to `ψ(X;q,a) ≤ (12+ε)X/φ(q)`. The hypothesis forces
`φ(q) log X ≲ ε²` when `q² ≤ X` (see `psiAP_le_prime_of_sq_le`):
the assembly closes only for `q` bounded in terms of `ε`. -/
theorem psiAP_le_prime_of_small_totient {q X a : ℕ} (hq : q.Prime) (hX : 2 ≤ X)
    (ha : a.Coprime q) {ε : ℝ} (hε : 0 < ε)
    (hsmall : 96 * ((X : ℝ) + (q : ℝ) ^ 2) * Real.log (X : ℝ) * (q.totient : ℝ)
      ≤ ε ^ 2 * (X : ℝ)) :
    psiAP X q a ≤ (12 + ε) * (X : ℝ) / (q.totient : ℝ) := by
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq.pos
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hsqrt : Real.sqrt (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ)
        * Real.log (X : ℝ) / (q.totient : ℝ))
      ≤ ε * (X : ℝ) / (q.totient : ℝ) := by
    have harg : 96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ)
          / (q.totient : ℝ)
        ≤ (ε * (X : ℝ) / (q.totient : ℝ)) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hφpos (by positivity)]
      have hprod := mul_le_mul_of_nonneg_right hsmall
        (mul_nonneg hXpos.le hφpos.le)
      ring_nf at hprod ⊢
      linarith [hprod]
    calc Real.sqrt (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ)
          / (q.totient : ℝ))
        ≤ Real.sqrt ((ε * (X : ℝ) / (q.totient : ℝ)) ^ 2) := Real.sqrt_le_sqrt harg
      _ = ε * (X : ℝ) / (q.totient : ℝ) := by
          rw [Real.sqrt_sq (by positivity)]
  calc psiAP X q a ≤ 12 * (X : ℝ) / (q.totient : ℝ)
          + Real.sqrt (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ)
              / (q.totient : ℝ)) := psiAP_le_prime hq hX ha
    _ ≤ 12 * (X : ℝ) / (q.totient : ℝ) + ε * (X : ℝ) / (q.totient : ℝ) := by
        linarith [hsqrt]
    _ = (12 + ε) * (X : ℝ) / (q.totient : ℝ) := by ring

/-- **(B), closing region, usable form:** if `q² ≤ X` and
`φ(q) log X ≤ ε²/192`, then `ψ(X;q,a) ≤ (12+ε)X/φ(q)` for prime `q`,
`(a,q) = 1`, `X ≥ 2`. Since `log X ≥ log 2`, the hypothesis bounds
`φ(q)`, hence `q`, in terms of `ε` alone: this is a bounded-modulus
statement, not Brun–Titchmarsh (which needs uniformity up to
`q ≤ X^{1-δ}`). -/
theorem psiAP_le_prime_of_sq_le {q X a : ℕ} (hq : q.Prime) (hX : 2 ≤ X)
    (ha : a.Coprime q) {ε : ℝ} (hε : 0 < ε)
    (hqX : q ^ 2 ≤ X)
    (hsmall : (q.totient : ℝ) * Real.log (X : ℝ) ≤ ε ^ 2 / 192) :
    psiAP X q a ≤ (12 + ε) * (X : ℝ) / (q.totient : ℝ) := by
  apply psiAP_le_prime_of_small_totient hq hX ha hε
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq.pos
  have hlognn : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hqX' : (q : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast hqX
  have step1 : 96 * ((X : ℝ) + (q : ℝ) ^ 2) * Real.log (X : ℝ) * (q.totient : ℝ)
      ≤ 96 * (2 * (X : ℝ)) * (Real.log (X : ℝ) * (q.totient : ℝ)) := by
    have e1 : 96 * ((X : ℝ) + (q : ℝ) ^ 2) * Real.log (X : ℝ) * (q.totient : ℝ)
        = (96 * ((X : ℝ) + (q : ℝ) ^ 2)) * (Real.log (X : ℝ) * (q.totient : ℝ)) := by
      ring
    have e2 : 96 * (2 * (X : ℝ)) * (Real.log (X : ℝ) * (q.totient : ℝ))
        = (96 * (2 * (X : ℝ))) * (Real.log (X : ℝ) * (q.totient : ℝ)) := by ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hlognn hφpos.le)
    linarith [hqX']
  have step2 : 96 * (2 * (X : ℝ)) * (Real.log (X : ℝ) * (q.totient : ℝ))
      ≤ ε ^ 2 * (X : ℝ) := by
    have e : Real.log (X : ℝ) * (q.totient : ℝ)
        = (q.totient : ℝ) * Real.log (X : ℝ) := mul_comm _ _
    rw [e]
    have h := mul_le_mul_of_nonneg_left hsmall
      (by positivity : (0 : ℝ) ≤ 96 * (2 * (X : ℝ)))
    refine h.trans_eq (by ring)
  exact step1.trans step2

/-- Derivative of `y ↦ (y : ℂ)^(-s)` at a nonzero real point, from
`hasDerivAt_ofReal_cpow_const`. -/
theorem hasDerivAt_cpow_neg_ofReal {s : ℂ} (hs0 : s ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x :=
  hasDerivAt_ofReal_cpow_const hx (neg_ne_zero.mpr hs0)

/-- Antiderivative of `y ↦ (y : ℂ)^(-s)`: the derivative of
`y ↦ (y : ℂ)^(1-s)/(1-s)` is `(x : ℂ)^(-s)` at nonzero real `x`, from
`hasDerivAt_ofReal_cpow_const'`. -/
theorem hasDerivAt_cpow_one_sub_div {s : ℂ} (hs1 : s ≠ 1) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
  have h := hasDerivAt_ofReal_cpow_const' (r := -s) hx
    (fun h' => hs1 (neg_injective h'))
  simpa only [show (-s + 1 : ℂ) = 1 - s by ring] using h

/-- The integrand `y ↦ (y : ℂ)^(-s)` is interval-integrable on `[a, b]`
with `0 < a ≤ b` (continuous there, via its derivative). -/
theorem intervalIntegrable_cpow_neg {s : ℂ} (hs0 : s ≠ 0) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ (-s)) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  intro x hx
  exact (hasDerivAt_cpow_neg_ofReal hs0
    (ne_of_gt (lt_of_lt_of_le ha hx.1))).continuousAt.continuousWithinAt

/-- **Per-interval sum–integral comparison:** for `n ≥ 1`,
`‖n^{-s} − ∫_n^{n+1} y^{-s} dy‖ ≤ ‖s‖·n^{-(Re s)−1}`, by the segment
mean-value bound applied to `y ↦ y^{-s}` on `[n, n+1]` (derivative
`‖s‖·y^{-(Re s)−1} ≤ ‖s‖·n^{-(Re s)−1}`) and
`intervalIntegral.norm_integral_le_of_norm_le_const`. -/
theorem norm_cpow_neg_sub_integral_le {s : ℂ} (hs1 : 1 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖((n : ℂ)) ^ (-s) - ∫ y in (n : ℝ)..(((n + 1 : ℕ) : ℝ)), (y : ℂ) ^ (-s)‖
      ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_one_lt_re hs1
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hCnn : (0 : ℝ) ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by positivity
  have hMVT : ∀ x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
      ‖(x : ℂ) ^ (-s) - ((n : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
    intro x hx
    have hf : ∀ ξ ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
        HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-s)) ((-s) * (ξ : ℂ) ^ (-s - 1))
          (Set.Icc (n : ℝ) ((n : ℝ) + 1)) ξ := by
      intro ξ hξ
      exact (hasDerivAt_cpow_neg_ofReal hs0
        (ne_of_gt (by linarith [hξ.1, hnR]))).hasDerivWithinAt
    have hb : ∀ ξ ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1),
        ‖(-s) * (ξ : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
      intro ξ hξ
      have hξpos : (0 : ℝ) < ξ := by linarith [hξ.1, hnR]
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hξpos]
      have hre : (-s - 1).re = -s.re - 1 := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hnR hξ.1 (by linarith [hs1] : -s.re - 1 ≤ 0))
        (norm_nonneg s)
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hf hb x hx
    refine h.trans ?_
    have hx1 : x - (n : ℝ) ≤ 1 := by linarith [hx.2]
    calc ‖s‖ * (n : ℝ) ^ (-s.re - 1) * (x - (n : ℝ))
        ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) * 1 := mul_le_mul_of_nonneg_left hx1 hCnn
      _ = ‖s‖ * (n : ℝ) ^ (-s.re - 1) := mul_one _
  have hconst : ((n : ℂ)) ^ (-s)
      = ∫ _y in (n : ℝ)..((n : ℝ) + 1), ((n : ℂ)) ^ (-s) := by
    simp [intervalIntegral.integral_const]
  rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegrable_cpow_neg hs0 hnR (by linarith : (n : ℝ) ≤ (n : ℝ) + 1))]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖s‖ * (n : ℝ) ^ (-s.re - 1)) ?_).trans_eq ?_
  · intro x hx
    rw [Set.uIoc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)] at hx
    have hxcc : x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) := ⟨hx.1.le, hx.2⟩
    have h := hMVT x hxcc
    simp only [Complex.ofReal_natCast] at h
    rw [norm_sub_rev]
    exact h
  · simp

/-- **Finite tail comparison:** the difference between a finite sum
`∑_{i<M} (i+N)^{-s}` and the integral `∫_N^{N+M} y^{-s} dy` is at most
`∑_{i<M} ‖s‖(i+N)^{-(Re s)−1}`, by
`intervalIntegral.sum_integral_adjacent_intervals_Ico` and the
per-interval bound `norm_cpow_neg_sub_integral_le`. -/
theorem norm_sum_range_sub_integral_cpow_le {s : ℂ} (hs1 : 1 < s.re)
    {N M : ℕ} (hN : 1 ≤ N) :
    ‖(∑ i ∈ Finset.range M, (((i + N : ℕ)) : ℂ) ^ (-s))
      - ∫ y in (N : ℝ)..(((N + M : ℕ)) : ℝ), (y : ℂ) ^ (-s)‖
    ≤ ∑ i ∈ Finset.range M, ‖s‖ * (((i + N : ℕ)) : ℝ) ^ (-s.re - 1) := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_one_lt_re hs1
  have hint : ∀ k ∈ Set.Ico N (N + M),
      IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ (-s)) MeasureTheory.volume
        ((k : ℕ) : ℝ) (((k + 1 : ℕ)) : ℝ) := by
    intro k hk
    rw [Set.mem_Ico] at hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    refine intervalIntegrable_cpow_neg hs0 hkpos ?_
    push_cast
    linarith
  have hsumint := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun k : ℕ => (k : ℝ)) (f := fun y : ℝ => (y : ℂ) ^ (-s))
    (μ := MeasureTheory.volume) (m := N) (n := N + M) (Nat.le_add_right N M) hint
  have hsum_eq : (∑ i ∈ Finset.range M, (((i + N : ℕ)) : ℂ) ^ (-s))
      = ∑ k ∈ Finset.Ico N (N + M), ((k : ℂ)) ^ (-s) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm i N]
  rw [hsum_eq, ← hsumint, ← Finset.sum_sub_distrib, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [add_comm i N]
  exact norm_cpow_neg_sub_integral_le hs1 (n := N + i) (by omega)

/-- **Integral bound:** for `1 ≤ a ≤ b` and `Re s > 1`,
`‖∫_a^b y^{-s} dy‖ ≤ 2/‖s − 1‖`, by FTC-2 with antiderivative
`y^{1-s}/(1-s)` (each endpoint contributes at most `1/‖s−1‖`, since
`y^{1−Re s} ≤ 1` for `y ≥ 1`). -/
theorem norm_integral_cpow_neg_le {s : ℂ} (hs1 : 1 < s.re) {a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    ‖∫ y in a..b, (y : ℂ) ^ (-s)‖ ≤ 2 / ‖s - 1‖ := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_one_lt_re hs1
  have hsne1 : s ≠ 1 := by
    intro h
    rw [h] at hs1
    simp at hs1
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hasDerivAt_cpow_one_sub_div hsne1 (ne_of_gt (by linarith [hx.1, ha]))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_cpow_neg hs0 (by linarith) hab)
  have hΦ : ∀ x : ℝ, 1 ≤ x → ‖((x : ℂ)) ^ (1 - s) / (1 - s)‖ ≤ 1 / ‖s - 1‖ := by
    intro x hx
    have hpos : (0 : ℝ) < ‖s - 1‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hsne1)
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0 : ℝ) < x)]
    have hre : (1 - s).re = 1 - s.re := by simp
    rw [hre, show ‖(1 : ℂ) - s‖ = ‖s - 1‖ from norm_sub_rev 1 s]
    have hle : x ^ (1 - s.re) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < 1 by norm_num) hx
        (show 1 - s.re ≤ 0 by linarith [hs1])
      simpa using h
    exact (div_le_div_iff_of_pos_right hpos).mpr hle
  rw [hFTC]
  refine (norm_sub_le _ _).trans ?_
  have h := add_le_add (hΦ b (ha.trans hab)) (hΦ a ha)
  have e : (2 : ℝ) / ‖s - 1‖ = 1 / ‖s - 1‖ + 1 / ‖s - 1‖ := by ring
  rw [e]
  exact h

/-- **Real tail bound:** for `σ > 1` and `N ≥ 2`,
`∑' i, (i+N)^{-(σ+1)} ≤ (N−1)^{-σ}/σ`, by the integral test
(`AntitoneOn.tsum_comp_add_le_integral` at `N−1`). -/
theorem tsum_nat_add_rpow_neg_add_one_le {σ : ℝ} (hσ : 1 < σ) {N : ℕ} (hN : 2 ≤ N) :
    (∑' i : ℕ, (((i + N : ℕ)) : ℝ) ^ (-(σ + 1)))
      ≤ (((N - 1 : ℕ)) : ℝ) ^ (-σ) / σ := by
  have hN1pos : (0 : ℝ) < (((N - 1 : ℕ)) : ℝ) := by
    exact_mod_cast (by omega : 0 < N - 1)
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(σ + 1))) (Set.Ici (((N - 1 : ℕ)) : ℝ)) := by
    intro a ha b hb hab
    simp only [Set.mem_Ici] at ha hb
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hN1pos ha) hab (by linarith)
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-(σ + 1)))
      (Set.Ioi (((N - 1 : ℕ)) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hN1pos
  have hnn : ∀ t ∈ Set.Ioi (((N - 1 : ℕ)) : ℝ), 0 ≤ t ^ (-(σ + 1)) := by
    intro t ht
    simp only [Set.mem_Ioi] at ht
    exact Real.rpow_nonneg (by linarith [ht, hN1pos]) _
  have htail := AntitoneOn.tsum_comp_add_le_integral (N - 1) hanti hint hnn
  rw [integral_Ioi_rpow_of_lt (a := -(σ + 1)) (by linarith) hN1pos] at htail
  have hinteq : -(((N - 1 : ℕ)) : ℝ) ^ (-(σ + 1) + 1) / (-(σ + 1) + 1)
      = (((N - 1 : ℕ)) : ℝ) ^ (-σ) / σ := by
    rw [show (-(σ + 1) + 1 : ℝ) = -σ by ring, neg_div_neg_eq]
  rw [hinteq] at htail
  refine le_trans (le_of_eq ?_) htail
  apply tsum_congr
  intro i
  rw [show i + N = i + (N - 1) + 1 by omega]

/-- **Head bound:** for `σ ≥ 1` and `N ≥ 1`,
`∑_{1≤n≤N−1} n^{-σ} ≤ 1 + log N`, via `n^{-σ} ≤ n⁻¹` and
`harmonic_le_one_add_log`. -/
theorem sum_Icc_one_rpow_neg_le {σ : ℝ} (hσ : 1 ≤ σ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (-σ)) ≤ 1 + Real.log (N : ℝ) := by
  have hterm : ∀ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (-σ) ≤ (n : ℝ)⁻¹ := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have h := Real.rpow_le_rpow_of_exponent_le hn1 (show -σ ≤ -1 by linarith)
    rwa [Real.rpow_neg_one] at h
  calc (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (-σ))
      ≤ ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ)⁻¹ := Finset.sum_le_sum hterm
    _ = ((harmonic (N - 1) : ℚ) : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 1 + Real.log (((N - 1 : ℕ)) : ℝ) := harmonic_le_one_add_log _
    _ ≤ 1 + Real.log (N : ℝ) := by
        have hlog : Real.log (((N - 1 : ℕ)) : ℝ) ≤ Real.log (N : ℝ) := by
          rcases eq_or_ne (N - 1) 0 with h | h
          · simp only [h, Nat.cast_zero, Real.log_zero]
            exact Real.log_nonneg (by exact_mod_cast hN)
          · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h)
              (by exact_mod_cast Nat.sub_le N 1)
        linarith

/-- **Uniform `ζ` bound for `1 < Re s ≤ 2` with a free cutoff `N`:**
`‖ζ(s)‖ ≤ (1 + log N) + 2/‖s−1‖ + ‖s‖/(N−1)`. The head `∑_{n<N} n^{-s}`
is bounded by `1 + log N` (`sum_Icc_one_rpow_neg_le`), the tail by the
integral comparison
(`norm_sum_range_sub_integral_cpow_le`, `norm_integral_cpow_neg_le`)
plus the real tail `tsum_nat_add_rpow_neg_add_one_le`. This is the
classical partial-summation proof of `ζ(1+it) ≪ log |t|`, kept at
`Re s > 1`; the final theorem takes `σ → 1⁺`. -/
theorem norm_riemannZeta_le_log_of_one_lt_re_le_two {s : ℂ} (hs1 : 1 < s.re)
    (_hs2 : s.re ≤ 2) {N : ℕ} (hN : 2 ≤ N) :
    ‖riemannZeta s‖ ≤ (1 + Real.log (N : ℝ)) + 2 / ‖s - 1‖
      + ‖s‖ * (((N - 1 : ℕ)) : ℝ)⁻¹ := by
  have hsumf : Summable (riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1)) :=
    (summable_riemannZetaSummand hs1).of_norm
  have hsplit : (∑ i ∈ Finset.range N,
        riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) i)
      + ∑' i, riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) (i + N)
      = riemannZeta s :=
    (Summable.sum_add_tsum_nat_add N hsumf).trans (tsum_riemannZetaSummand hs1)
  have hnorm_eq : ∀ i : ℕ,
      ‖riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) i‖
        = (i : ℝ) ^ (-s.re) := by
    intro i
    rcases eq_or_ne i 0 with rfl | hi
    · have h0 : riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) 0 = 0 :=
        map_zero _
      rw [h0, norm_zero]
      simp only [Nat.cast_zero,
        Real.zero_rpow (neg_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one hs1)))]
    · simp only [riemannZetaSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
      have hre : (-s).re ≠ 0 := by
        rw [Complex.neg_re]
        exact neg_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one hs1))
      rw [Complex.norm_natCast_cpow_of_re_ne_zero _ hre, Complex.neg_re]
  have hhead : ‖∑ i ∈ Finset.range N,
        riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) i‖
      ≤ 1 + Real.log (N : ℝ) := by
    calc ‖∑ i ∈ Finset.range N,
          riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) i‖
        ≤ ∑ i ∈ Finset.range N,
          ‖riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) i‖ :=
          norm_sum_le _ _
      _ = ∑ i ∈ Finset.range N, (i : ℝ) ^ (-s.re) :=
          Finset.sum_congr rfl fun i _ => hnorm_eq i
      _ = ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (-s.re) := by
          have hN1 : N - 1 + 1 = N := by omega
          conv_lhs => rw [← hN1, Finset.sum_range_succ']
          simp only [Nat.cast_zero,
            Real.zero_rpow (neg_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one hs1))),
            add_zero]
          rw [← Finset.Ico_add_one_right_eq_Icc, Nat.sub_add_cancel (by omega : 1 ≤ N),
            Finset.sum_Ico_eq_sum_range]
          apply Finset.sum_congr rfl
          intro i _
          rw [add_comm i 1]
      _ ≤ 1 + Real.log (N : ℝ) := sum_Icc_one_rpow_neg_le hs1.le (by omega)
  have hsumreal : Summable (fun i : ℕ => (((i + N : ℕ)) : ℝ) ^ (-s.re - 1)) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(s.re + 1))) := by
      have e : (fun n : ℕ => (n : ℝ) ^ (-(s.re + 1)))
          = (fun n : ℕ => ((n : ℝ) ^ (s.re + 1))⁻¹) :=
        funext fun n => Real.rpow_neg (Nat.cast_nonneg n) _
      rw [e]
      exact Real.summable_nat_rpow_inv.mpr (by linarith)
    have h2 := (summable_nat_add_iff N).mpr h1
    have e2 : ∀ i : ℕ, (((i + N : ℕ)) : ℝ) ^ (-s.re - 1)
        = (((i + N : ℕ)) : ℝ) ^ (-(s.re + 1)) := by
      intro i
      rw [show (-s.re - 1 : ℝ) = -(s.re + 1) by ring]
    exact (summable_congr e2).mpr h2
  have htail : ‖∑' i, riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) (i + N)‖
      ≤ 2 / ‖s - 1‖ + ‖s‖ * (((N - 1 : ℕ)) : ℝ)⁻¹ := by
    have hsumtail : Summable (fun i =>
        riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) (i + N)) :=
      (summable_nat_add_iff N).mpr hsumf
    have htend : Tendsto (fun M => ∑ i ∈ Finset.range M,
        riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) (i + N)) atTop
        (𝓝 (∑' i, riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) (i + N))) :=
      hsumtail.hasSum.tendsto_sum_nat
    have htendnorm : Tendsto (fun M => ‖∑ i ∈ Finset.range M,
        riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) (i + N)‖) atTop
        (𝓝 ‖∑' i, riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) (i + N)‖) :=
      (continuous_norm.tendsto _).comp htend
    refine le_of_tendsto_of_tendsto htendnorm tendsto_const_nhds
      (Eventually.of_forall fun M => ?_)
    have hsum_eq : (∑ i ∈ Finset.range M,
          riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) (i + N))
        = ∑ i ∈ Finset.range M, (((i + N : ℕ)) : ℂ) ^ (-s) :=
      Finset.sum_congr rfl fun i _ => by
        simp only [riemannZetaSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
    have hfin := norm_sum_range_sub_integral_cpow_le hs1 (N := N) (M := M) (by omega)
    have hintb := norm_integral_cpow_neg_le hs1
      (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N))
      (show (N : ℝ) ≤ (((N + M : ℕ)) : ℝ) by exact_mod_cast Nat.le_add_right N M)
    have hsplitM : ‖∑ i ∈ Finset.range M,
          riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) (i + N)‖
        ≤ ‖∫ y in (N : ℝ)..(((N + M : ℕ)) : ℝ), (y : ℂ) ^ (-s)‖
          + ‖(∑ i ∈ Finset.range M,
              riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) (i + N))
            - ∫ y in (N : ℝ)..(((N + M : ℕ)) : ℝ), (y : ℂ) ^ (-s)‖ := by
      calc ‖∑ i ∈ Finset.range M,
            riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) (i + N)‖
          = ‖((∑ i ∈ Finset.range M,
              riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) (i + N))
            - ∫ y in (N : ℝ)..(((N + M : ℕ)) : ℝ), (y : ℂ) ^ (-s))
            + ∫ y in (N : ℝ)..(((N + M : ℕ)) : ℝ), (y : ℂ) ^ (-s)‖ := by
            rw [sub_add_cancel]
        _ ≤ ‖(∑ i ∈ Finset.range M,
              riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) (i + N))
            - ∫ y in (N : ℝ)..(((N + M : ℕ)) : ℝ), (y : ℂ) ^ (-s)‖
            + ‖∫ y in (N : ℝ)..(((N + M : ℕ)) : ℝ), (y : ℂ) ^ (-s)‖ :=
            norm_add_le _ _
        _ = ‖∫ y in (N : ℝ)..(((N + M : ℕ)) : ℝ), (y : ℂ) ^ (-s)‖
            + ‖(∑ i ∈ Finset.range M,
              riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) (i + N))
            - ∫ y in (N : ℝ)..(((N + M : ℕ)) : ℝ), (y : ℂ) ^ (-s)‖ := add_comm _ _
    refine hsplitM.trans (add_le_add hintb ?_)
    rw [hsum_eq]
    refine hfin.trans ?_
    calc (∑ i ∈ Finset.range M, ‖s‖ * (((i + N : ℕ)) : ℝ) ^ (-s.re - 1))
        = ‖s‖ * (∑ i ∈ Finset.range M, (((i + N : ℕ)) : ℝ) ^ (-s.re - 1)) := by
          rw [Finset.mul_sum]
      _ ≤ ‖s‖ * (∑' i, (((i + N : ℕ)) : ℝ) ^ (-s.re - 1)) :=
          mul_le_mul_of_nonneg_left
            (hsumreal.sum_le_tsum (Finset.range M)
              (fun i _ => Real.rpow_nonneg (by positivity) _)) (norm_nonneg s)
      _ ≤ ‖s‖ * ((((N - 1 : ℕ)) : ℝ) ^ (-s.re) / s.re) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
          have hexp : (∑' i, (((i + N : ℕ)) : ℝ) ^ (-s.re - 1))
              = ∑' i, (((i + N : ℕ)) : ℝ) ^ (-(s.re + 1)) :=
            tsum_congr fun i => by rw [show (-s.re - 1 : ℝ) = -(s.re + 1) by ring]
          rw [hexp]
          exact tsum_nat_add_rpow_neg_add_one_le hs1 hN
      _ ≤ ‖s‖ * (((N - 1 : ℕ)) : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
          have hbase : (1 : ℝ) ≤ (((N - 1 : ℕ)) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ N - 1)
          have hpow : (((N - 1 : ℕ)) : ℝ) ^ (-s.re) ≤ (((N - 1 : ℕ)) : ℝ)⁻¹ := by
            rw [← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le hbase
              (by linarith [hs1] : -s.re ≤ -1)
          exact (div_le_self (Real.rpow_nonneg (by positivity) _) hs1.le).trans hpow
  calc ‖riemannZeta s‖
      = ‖(∑ i ∈ Finset.range N,
          riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) i)
        + ∑' i, riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) (i + N)‖ := by
        rw [← hsplit]
    _ ≤ ‖∑ i ∈ Finset.range N,
          riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) i‖
        + ‖∑' i, riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs1) (i + N)‖ :=
        norm_add_le _ _
    _ ≤ (1 + Real.log (N : ℝ))
        + (2 / ‖s - 1‖ + ‖s‖ * (((N - 1 : ℕ)) : ℝ)⁻¹) := add_le_add hhead htail
    _ = (1 + Real.log (N : ℝ)) + 2 / ‖s - 1‖ + ‖s‖ * (((N - 1 : ℕ)) : ℝ)⁻¹ := by ring

/-- **Bound on the line `Re s = 1`:** for `|t| ≥ 2`,
`‖ζ(1 + it)‖ ≤ 4 + log(|t| + 2)`. This is the classical
`ζ(1+it) ≪ log |t|` estimate, proved by the uniform bound
`norm_riemannZeta_le_log_of_one_lt_re_le_two` at `σ ∈ (1, 2]` with
cutoff `N = ⌈|t|⌉ + 1`, followed by `σ → 1⁺` using continuity of `ζ`
at `1 + it ≠ 1`. It is the key missing input identified in the file
header for a zero-free region; a zero-free region itself would
additionally need a polynomial bound for `ζ` in a strip left of
`Re s = 1` (functional equation) and a contour-shift / quantitative
Tauberian argument, neither of which is in Mathlib. -/
theorem norm_riemannZeta_one_add_I_le {t : ℝ} (ht : 2 ≤ |t|) :
    ‖riemannZeta (1 + Complex.I * (t : ℂ))‖ ≤ 4 + Real.log (|t| + 2) := by
  set N : ℕ := ⌈|t|⌉₊ + 1 with hNdef
  have htpos : (0 : ℝ) < |t| := by linarith [ht]
  have hceil_ge : |t| ≤ ((⌈|t|⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hN2 : 2 ≤ N := by
    have h2 : (2 : ℝ) ≤ ((⌈|t|⌉₊ : ℕ) : ℝ) := le_trans ht hceil_ge
    have h3 : 2 ≤ ⌈|t|⌉₊ := by exact_mod_cast h2
    omega
  have hNlog : Real.log (N : ℝ) ≤ Real.log (|t| + 2) := by
    refine Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) ?_
    have hlt : ((⌈|t|⌉₊ : ℕ) : ℝ) < |t| + 1 := Nat.ceil_lt_add_one (abs_nonneg t)
    have hNcast : (N : ℝ) = ((⌈|t|⌉₊ : ℕ) : ℝ) + 1 := by
      rw [hNdef]; push_cast; ring
    rw [hNcast]; linarith
  have hNm1 : N - 1 = ⌈|t|⌉₊ := by simp [hNdef]
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ 4 + Real.log (|t| + 2) := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (show (1 : ℝ) < 2 by norm_num))] with σ hσ1 hσ2
    have hσ1' : (1 : ℝ) < σ := hσ1
    have hσpos : (0 : ℝ) < σ := by linarith
    have hre : ((σ : ℂ) + Complex.I * (t : ℂ)).re = σ := by simp
    have hs1 : 1 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by rw [hre]; exact hσ1'
    have hs2 : ((σ : ℂ) + Complex.I * (t : ℂ)).re ≤ 2 := by
      rw [hre]; linarith [hσ2.le]
    have hbound := norm_riemannZeta_le_log_of_one_lt_re_le_two hs1 hs2 hN2
    have hsne : ((σ : ℂ) + Complex.I * (t : ℂ)) - 1 ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
      rw [him] at ht
      norm_num at ht
    have hint_le : 2 / ‖((σ : ℂ) + Complex.I * (t : ℂ)) - 1‖ ≤ 1 := by
      have hnorm : |t| ≤ ‖((σ : ℂ) + Complex.I * (t : ℂ)) - 1‖ := by
        have h := Complex.abs_im_le_norm (((σ : ℂ) + Complex.I * (t : ℂ)) - 1)
        have him : (((σ : ℂ) + Complex.I * (t : ℂ)) - 1).im = t := by simp
        rwa [him] at h
      rw [div_le_iff₀ (norm_pos_iff.mpr hsne), one_mul]
      linarith [hnorm, ht]
    have hsle : ‖((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ 2 + |t| := by
      calc ‖((σ : ℂ) + Complex.I * (t : ℂ))‖
          ≤ ‖((σ : ℝ) : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_add_le _ _
        _ = σ + |t| := by
            rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hσpos, one_mul]
        _ ≤ 2 + |t| := by linarith [hσ2.le]
    have hrem_le : ‖((σ : ℂ) + Complex.I * (t : ℂ))‖ * (((N - 1 : ℕ)) : ℝ)⁻¹ ≤ 2 := by
      rw [hNm1, ← div_eq_mul_inv]
      have hceilpos : (0 : ℝ) < ((⌈|t|⌉₊ : ℕ) : ℝ) := lt_of_lt_of_le htpos hceil_ge
      calc ‖((σ : ℂ) + Complex.I * (t : ℂ))‖ / ((⌈|t|⌉₊ : ℕ) : ℝ)
          ≤ (2 + |t|) / |t| := by
            rw [div_le_div_iff₀ hceilpos htpos]
            exact mul_le_mul hsle hceil_ge (abs_nonneg t) (by linarith [ht])
        _ ≤ 2 := by
            rw [div_le_iff₀ htpos]; linarith [ht]
    linarith [hbound, hNlog, hint_le, hrem_le]
  have hne : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    rw [him] at ht
    norm_num at ht
  have hcont : ContinuousAt (fun σ : ℝ => ((σ : ℂ) + Complex.I * (t : ℂ))) 1 :=
    (Complex.continuous_ofReal.add_const _).continuousAt
  have htend1 : Tendsto (fun σ : ℝ => ((σ : ℂ) + Complex.I * (t : ℂ)))
      (𝓝[>] (1 : ℝ)) (𝓝 (1 + Complex.I * (t : ℂ))) := by
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    rwa [Complex.ofReal_one] at h
  have htend : Tendsto (fun σ : ℝ => riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)))
      (𝓝[>] (1 : ℝ)) (𝓝 (riemannZeta (1 + Complex.I * (t : ℂ)))) :=
    ((differentiableAt_riemannZeta hne).continuousAt.tendsto).comp htend1
  have htendnorm : Tendsto
      (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖)
      (𝓝[>] (1 : ℝ)) (𝓝 ‖riemannZeta (1 + Complex.I * (t : ℂ))‖) :=
    (continuous_norm.tendsto _).comp htend
  exact le_of_tendsto_of_tendsto htendnorm tendsto_const_nhds hev

end ProofGen.Erdos479
