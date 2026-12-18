module

public import ProofGen.Erdos479.Phase260TypeIISieve
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Sum

/-!
# Erdős Problem 479: Phase 315 — a no-go certificate for the large-sieve route to Type II

## Context

The Type-II Vaughan piece at the consumed parameters is `II(1,1) = Λ − log`
(`vaughanTypeII_one_one249`).  The large-sieve route to the Type-II bound compares the
sieve output `8(X+Q²)·∑‖II‖²` against the target `K·X²/Q/(log X)^{2A}`
(`boxRoute_shortfall238`).  This file records, machine-checked, that **the large-sieve
route cannot reach the Bombieri–Vinogradov range**:

* `∑_{n≤X} ‖II(1,1) n‖²` is genuinely of size `X log²X` (a *lower* bound, §1, proved by
  Cauchy–Schwarz from `∑ log n = log X!` and the Chebyshev bound `∑ Λ ≤ (log 4 + 4)X`),
  while
* `boxRoute_shortfall238` at `A = 2` forces `Q·log⁶X ≤ K/8` (`boxRoute_shortfall238_two`),
  hence on the BV range `Q ≥ √X/log³X` it forces `√X·log³X ≤ K/8`
  (`boxRoute_shortfall238_two_bv`): `K` is unbounded.

## Corrections to the scout's plan (verified against source)

* The brief's target `X log²X/16 ≤ ∑_{n≤X}‖II(1,1)n‖²` is **false for small `X`**
  (e.g. `X = 2, 3, 5`, where the sum is `0` or too small).  We prove the nearest true
  form: the same inequality under `16 ≤ log X`, plus the eventual version.
* The brief concluded `Q log⁶ X ≤ K/128`; the source `boxRoute_shortfall238` concludes
  `Q·log^{2A+2}X ≤ K/8`, i.e. `K/8` at `A = 2`, **not** `K/128`.

## Honest status

This is a **no-go certificate**: it does not prove the Type-II bound, no Bombieri–Vinogradov
estimate is proved, and no infinitude is claimed.  Erdős 479 remains **OPEN**.  No
`sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The coefficient mass is at least `X log²X / 16` for large `X`

We prove the lower bound by Cauchy–Schwarz on the centered coefficients
`b n = log n − Λ n = −II(1,1) n`.  The mean of `b` is
`log X! − ∑_{n≤X} Λ n ≥ X log X − X − (log 4 + 4)(X+1) ≥ X(log X − 9)`. -/

/-- The centered Vaughan coefficient `log n − Λ n = −II(1,1) n`. -/
noncomputable def centeredCoeff315 (n : ℕ) : ℝ :=
  Real.log (n : ℝ) - ArithmeticFunction.vonMangoldt n

/-- `centeredCoeff315 n = −II(1,1) n`, from `II(1,1) = Λ − log`. -/
theorem centeredCoeff315_eq_neg (n : ℕ) :
    centeredCoeff315 n = - vaughanTypeII 1 1 n := by
  rw [centeredCoeff315, vaughanTypeII_one_one249, ArithmeticFunction.log_apply]
  ring

/-- `∑_{n ∈ range (X+1)} log n = log X!` (the `n = 0` term vanishes). -/
theorem sum_log_range_succ315 (X : ℕ) :
    ∑ n ∈ Finset.range (X + 1), Real.log (n : ℝ) = Real.log (X.factorial : ℝ) := by
  rw [Finset.sum_range_succ', Nat.cast_zero, Real.log_zero, add_zero]
  simpa using Real.sum_log_add_one_eq_log_factorial X

/-- The mean of the centered coefficients: `∑ b n = log X! − ∑_{n≤X} Λ n`. -/
theorem sum_centered315 (X : ℕ) :
    ∑ n ∈ Finset.range (X + 1), centeredCoeff315 n
      = Real.log (X.factorial : ℝ)
        - ∑ n ∈ Finset.range (X + 1), ArithmeticFunction.vonMangoldt n := by
  rw [show (∑ n ∈ Finset.range (X + 1), centeredCoeff315 n)
      = (∑ n ∈ Finset.range (X + 1), Real.log (n : ℝ))
        - ∑ n ∈ Finset.range (X + 1), ArithmeticFunction.vonMangoldt n by
    simp only [centeredCoeff315, Finset.sum_sub_distrib]]
  rw [sum_log_range_succ315]

/-- **The centered mean is at least `X(log X − 9)`** for `log X ≥ 16`
(Stirling lower bound for `log X!` and Chebyshev's `∑ Λ ≤ (log 4 + 4)(X+1)`). -/
theorem sum_centered315_ge (X : ℕ) (hX : 16 ≤ Real.log (X : ℝ)) :
    (X : ℝ) * (Real.log (X : ℝ) - 9) ≤
      ∑ n ∈ Finset.range (X + 1), centeredCoeff315 n := by
  have hXne : X ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, Real.log_zero] at hX
    linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hXne
  have hX17 : (17 : ℝ) ≤ (X : ℝ) := by
    have hexp : Real.exp 16 ≤ (X : ℝ) := (Real.le_log_iff_exp_le hXpos).mp hX
    have h17 : (17 : ℝ) ≤ Real.exp 16 := by
      have := Real.add_one_le_exp 16
      linarith
    linarith
  rw [sum_centered315]
  -- Stirling lower bound for `log X!`
  have hlogfact : (X : ℝ) * Real.log (X : ℝ) - (X : ℝ) ≤ Real.log (X.factorial : ℝ) := by
    have hst := Stirling.le_log_factorial_stirling hXne
    have h1 : 0 ≤ Real.log (X : ℝ) / 2 := by
      apply div_nonneg _ (by norm_num)
      exact Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (2 * Real.pi) / 2 := by
      apply div_nonneg _ (by norm_num)
      exact Real.log_nonneg (by nlinarith [Real.pi_gt_three])
    linarith
  -- Chebyshev upper bound for `∑_{n≤X} Λ n`
  have hLam : ∑ n ∈ Finset.range (X + 1), ArithmeticFunction.vonMangoldt n
      ≤ (Real.log 4 + 4) * ((X : ℝ) + 1) := by
    have h := Chebyshev.sum_range_vonMangoldt_le (X + 1)
    push_cast at h ⊢
    linarith
  -- `(log 4 + 4)(X+1) ≤ 8X`
  have hc : (Real.log 4 + 4) * ((X : ℝ) + 1) ≤ 8 * (X : ℝ) := by
    have hlog4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      linarith
    have hc7 : Real.log 4 + 4 ≤ 7 := by linarith
    have hstep1 : (Real.log 4 + 4) * ((X : ℝ) + 1) ≤ 7 * ((X : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hc7 (by linarith)
    have hstep2 : 7 * ((X : ℝ) + 1) ≤ 8 * (X : ℝ) := by linarith
    linarith
  linarith

/-- **Cauchy–Schwarz mass lower bound:** `(X(log X − 9))²/(X+1) ≤ ∑_{n≤X}‖II(1,1)n‖²`
for `log X ≥ 16`. -/
theorem sum_sq_centered315_ge (X : ℕ) (hX : 16 ≤ Real.log (X : ℝ)) :
    ((X : ℝ) * (Real.log (X : ℝ) - 9)) ^ 2 / ((X : ℝ) + 1)
      ≤ ∑ n ∈ Finset.range (X + 1), ‖vaughanTypeII 1 1 n‖ ^ 2 := by
  have hT := sum_centered315_ge X hX
  have hTnn : 0 ≤ ∑ n ∈ Finset.range (X + 1), centeredCoeff315 n := by
    have h9 : 0 ≤ Real.log (X : ℝ) - 9 := by linarith
    exact (mul_nonneg (Nat.cast_nonneg X) h9).trans hT
  have hCS : (∑ n ∈ Finset.range (X + 1), centeredCoeff315 n) ^ 2
      ≤ ((X : ℝ) + 1) * ∑ n ∈ Finset.range (X + 1), (centeredCoeff315 n) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (X + 1))
      centeredCoeff315 (fun _ => (1 : ℝ))
    simpa [mul_comm] using h
  have hsq : ((X : ℝ) * (Real.log (X : ℝ) - 9)) ^ 2
      ≤ (∑ n ∈ Finset.range (X + 1), centeredCoeff315 n) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg X) (by linarith)) hT 2
  have hX1pos : (0 : ℝ) < (X : ℝ) + 1 := by positivity
  have hLS : ((X : ℝ) * (Real.log (X : ℝ) - 9)) ^ 2
      ≤ (∑ n ∈ Finset.range (X + 1), (centeredCoeff315 n) ^ 2) * ((X : ℝ) + 1) :=
    hsq.trans (hCS.trans (le_of_eq (mul_comm _ _)))
  have hconv : ∑ n ∈ Finset.range (X + 1), (centeredCoeff315 n) ^ 2
      = ∑ n ∈ Finset.range (X + 1), ‖vaughanTypeII 1 1 n‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro n _
    rw [centeredCoeff315_eq_neg, Real.norm_eq_abs, sq_abs]
    ring
  rw [hconv] at hLS
  rw [div_le_iff₀ hX1pos]
  exact hLS

/-- **Mass lower bound (Phase 315):** `X log²X/16 ≤ ∑_{n≤X}‖II(1,1)n‖²` for `log X ≥ 16`.

This is the nearest true form of the brief's target
`X log²X/16 ≤ ∑_{n∈range(X+1)}‖II(1,1)n‖²`, which fails for small `X` (e.g. `X = 2, 3, 5`). -/
theorem sum_sq_vaughanTypeII_one_one_ge260 (X : ℕ) (hX : 16 ≤ Real.log (X : ℝ)) :
    (X : ℝ) * Real.log (X : ℝ) ^ 2 / 16 ≤
      ∑ n ∈ Finset.range (X + 1), ‖vaughanTypeII 1 1 n‖ ^ 2 := by
  refine (?_ :
    (X : ℝ) * Real.log (X : ℝ) ^ 2 / 16
      ≤ ((X : ℝ) * (Real.log (X : ℝ) - 9)) ^ 2 / ((X : ℝ) + 1)).trans
    (sum_sq_centered315_ge X hX)
  have hXne : X ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, Real.log_zero] at hX
    linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hXne
  have hX1pos : (0 : ℝ) < (X : ℝ) + 1 := by linarith
  have hkey : (Real.log (X : ℝ)) ^ 2 ≤ 8 * (Real.log (X : ℝ) - 9) ^ 2 := by
    have ht : (0 : ℝ) ≤ Real.log (X : ℝ) - 16 := by linarith
    nlinarith [sq_nonneg (Real.log (X : ℝ) - 16), ht]
  have hXle : (X : ℝ) + 1 ≤ 2 * (X : ℝ) := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hXne
    linarith
  have hA : (X : ℝ) * (Real.log (X : ℝ)) ^ 2
      ≤ (X : ℝ) * (8 * (Real.log (X : ℝ) - 9) ^ 2) :=
    mul_le_mul_of_nonneg_left hkey hXpos.le
  have hB : (X : ℝ) * (8 * (Real.log (X : ℝ) - 9) ^ 2) * ((X : ℝ) + 1)
      ≤ (X : ℝ) * (8 * (Real.log (X : ℝ) - 9) ^ 2) * (2 * (X : ℝ)) :=
    mul_le_mul_of_nonneg_left hXle (by positivity)
  have hC : (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * ((X : ℝ) + 1)
      ≤ ((X : ℝ) * (Real.log (X : ℝ) - 9)) ^ 2 * 16 := by
    calc (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * ((X : ℝ) + 1)
        ≤ (X : ℝ) * (8 * (Real.log (X : ℝ) - 9) ^ 2) * ((X : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hA hX1pos.le
      _ ≤ (X : ℝ) * (8 * (Real.log (X : ℝ) - 9) ^ 2) * (2 * (X : ℝ)) := hB
      _ = ((X : ℝ) * (Real.log (X : ℝ) - 9)) ^ 2 * 16 := by ring
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) hX1pos]
  exact hC

/-- **Eventual mass lower bound (Phase 315):** there is an explicit threshold (namely
`⌈exp 16⌉`) beyond which `X log²X/16 ≤ ∑_{n≤X}‖II(1,1)n‖²`. -/
theorem sum_sq_vaughanTypeII_one_one_ge260_eventually :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (X : ℝ) * Real.log (X : ℝ) ^ 2 / 16 ≤
        ∑ n ∈ Finset.range (X + 1), ‖vaughanTypeII 1 1 n‖ ^ 2 := by
  refine ⟨Nat.ceil (Real.exp 16), ?_⟩
  intro X hX
  apply sum_sq_vaughanTypeII_one_one_ge260
  have h1 : Real.exp 16 ≤ ((Nat.ceil (Real.exp 16) : ℕ) : ℝ) := Nat.le_ceil _
  have h2 : ((Nat.ceil (Real.exp 16) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 16) (h1.trans h2)
  exact (Real.le_log_iff_exp_le hpos).mpr (h1.trans h2)

/-! ## 2. The large-sieve route is short by `log⁶X`: instantiating `boxRoute_shortfall238` -/

/-- **`A = 2` instantiation of `boxRoute_shortfall238`:** if the coefficient mass is at
least `X log²X` and the large-sieve requirement `8(X+Q²)L ≤ K·X²/Q/log⁴X` holds, then
`Q·log⁶X ≤ K/8`.

(Correction: the brief stated `K/128`; the source concludes `K/8`.) -/
theorem boxRoute_shortfall238_two {X Q : ℕ} {K L : ℝ}
    (hQ : 1 ≤ Q) (hX : 2 ≤ X)
    (hL : (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ L)
    (hreq : 8 * ((X : ℝ) + (Q : ℝ) ^ 2) * L ≤ K * vaughanScale238 X Q 2) :
    (Q : ℝ) * (Real.log (X : ℝ)) ^ 6 ≤ K / 8 := by
  have h := boxRoute_shortfall238 (A := 2) hQ hX hL hreq
  simpa using h

/-- **No-go on the Bombieri–Vinogradov range:** if additionally `Q ≥ √X/log³X`
(the BV range), the same hypotheses force `√X·log³X ≤ K/8`.  Since `√X·log³X` is
unbounded, no fixed `K` can make the large-sieve route reach the BV range. -/
theorem boxRoute_shortfall238_two_bv {X Q : ℕ} {K L : ℝ}
    (hQ : 1 ≤ Q) (hX : 2 ≤ X)
    (hQbv : Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 ≤ (Q : ℝ))
    (hL : (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ L)
    (hreq : 8 * ((X : ℝ) + (Q : ℝ) ^ 2) * L ≤ K * vaughanScale238 X Q 2) :
    Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤ K / 8 := by
  have h := boxRoute_shortfall238_two hQ hX hL hreq
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlog : 0 ≤ Real.log (X : ℝ) := hlogpos.le
  have hcube : 0 ≤ (Real.log (X : ℝ)) ^ 3 := pow_nonneg hlog 3
  have hsplit : Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3
      = (Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3) * (Real.log (X : ℝ)) ^ 6 := by
    have hne : (Real.log (X : ℝ)) ^ 3 ≠ 0 := pow_ne_zero 3 hlogpos.ne'
    field_simp
  rw [hsplit]
  exact (mul_le_mul_of_nonneg_right hQbv (pow_nonneg hlog 6)).trans h

end ProofGen.Erdos479
