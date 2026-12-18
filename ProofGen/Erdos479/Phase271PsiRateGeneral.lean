module

public import ProofGen.Erdos479.Phase249RectangleShift

/-!
# Erdős Problem 479: Phase 271 — the unsmoothing sandwich at an arbitrary exponent

## Target

Phase 238 proved the sandwich `PsiOneRate238 A → psiRate173` for `A ≥ 4`
(`psiRate173_of_psiOneRate238`), i.e. the `B = 2` case of

`ψ(x) = x + O(x / log^B x)` from `ψ₁(x) = x²/2 + O(x² / log^A x)`,

and Phase 249 proved the rectangle-shift identity unconditionally, hence
`psiRate173` (`psiRate173_proved249`).

Here the sandwich is generalised to every exponent: `PsiOneRate238 A` with
`2 * B ≤ A` implies `ψ(x) = x + O(x / log^B x)`.  Since
`psiOneRate238_of_rectangleZeroFree249` holds for **every** exponent `A`
(given the now-proved `rectangleShift_zeroFree249`), the `ψ`-rate at every
exponent `B` is unconditional.

## Proof

Take the smoothing step `h = x / (2 log^B x)`.  The two monotonicity halves
(`psiOne238_sub_self`, `psiOne238_sub_self_le`) give

`h·ψ(x) ≤ ψ₁(x+h) − ψ₁(x)` and `ψ₁(x) − ψ₁(x−h) ≤ h·ψ(x)`,

and `ψ₁(y) = y²/2 + O(y²/log^A y)` for `y ≥ x/2` (where `log y ≥ log x / 2`).
Dividing by `h`:

`ψ(x) ≤ x + h/2 + O(x log^B x / log^A x)` and
`ψ(x) ≥ x − h/2 − O(x log^B x / log^A x)`,

so with `A ≥ 2B` both errors are `O(x / log^B x)`.

## Results

* `psiRateGeneral271` (definition of the rate at exponent `B`),
* `psiRateGeneral271_two` (`B = 2` is Phase 173's `psiRate173`),
* `psiRate_general271` (the sandwich with `2 * B ≤ A`),
* `psiRate_of_psiOneRate_general271` (the requested `A = 2 * B` form),
* `psiRate_general_proved271` (unconditional at every `B`),
* `psiRate173_proved271` (the `B = 2` case, recovering `psiRate173_proved249`).

Erdős 479 remains open; no infinitude is claimed.  No `sorry`/`admit`/`axiom`/
`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset
open scoped Topology ArithmeticFunction

noncomputable section

/-! ## The general `ψ`-rate -/

/-- The `ψ`-rate at exponent `B`: `ψ(X) = X + O(X / log^B X)`.
The `B = 2` case is Phase 173's `psiRate173`. -/
def psiRateGeneral271 (B : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    |psiNat173 X - (X : ℝ)| ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ B

/-- At `B = 2` the general rate is exactly the Phase 173 target `psiRate173`. -/
theorem psiRateGeneral271_two : psiRateGeneral271 2 ↔ psiRate173 := Iff.rfl

/-! ## The unsmoothing sandwich at arbitrary exponents -/

/-- **The unsmoothing sandwich at arbitrary exponents:** if
`ψ₁(x) = x²/2 + O(x²/log^A x)` and `2 * B ≤ A`, then
`ψ(x) = x + O(x/log^B x)`.

With the step `d = x/(2 log^B x)` both halves of the sandwich
`d·ψ(x) ≤ ψ₁(x+d) − ψ₁(x)` and `ψ₁(x) − ψ₁(x−d) ≤ d·ψ(x)` are balanced: the
`ψ₁`-error at `x ± d` costs a factor `log^B x` after division by `d`, so
`A ≥ 2B` makes the error `O(x/log^B x)`. -/
theorem psiRate_general271 (A B : ℕ) (hBA : 2 * B ≤ A) (h : PsiOneRate238 A) :
    psiRateGeneral271 B := by
  obtain ⟨C, hC, x₀, hx₀⟩ := h
  -- eventual facts in `X : ℕ`
  have hev : ∀ᶠ X : ℕ in atTop,
      2 * max x₀ 1 + 4 ≤ (X : ℝ) ∧ 2 ≤ Real.log (X : ℝ) := by
    have h1 : ∀ᶠ X : ℕ in atTop, 2 * max x₀ 1 + 4 ≤ (X : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * max x₀ 1 + 4))
    have h2 : ∀ᶠ X : ℕ in atTop, (2 : ℝ) ≤ Real.log (X : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop 2)
    filter_upwards [h1, h2] with X h1 h2 using ⟨h1, h2⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨1 / 4 + (10 + 2 * ((2 : ℝ) ^ A + 1)) * C, by positivity, X₀ + 1,
    fun X hX => ?_⟩
  have hX' : X₀ ≤ X := by omega
  obtain ⟨hx1, hlog2⟩ := hX₀ X hX'
  set L : ℝ := Real.log (X : ℝ) with hLdef
  set d : ℝ := (X : ℝ) / (2 * L ^ B) with hddef
  set m : ℝ := C * (X : ℝ) ^ 2 / L ^ A with hmdef
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have h6 : (0 : ℝ) < 2 * max x₀ 1 + 4 := by linarith [le_max_right x₀ 1]
    exact lt_of_lt_of_le h6 hx1
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := hXpos.le
  have hLB1 : 1 ≤ L ^ B := one_le_pow₀ hL1
  have hBA' : B ≤ A := by omega
  have hLpow : L ^ (2 * B) ≤ L ^ A := pow_le_pow_right₀ hL1 hBA
  have hLBne : L ^ B ≠ 0 := pow_ne_zero B hLpos.ne'
  have hLAne : L ^ A ≠ 0 := pow_ne_zero A hLpos.ne'
  -- the step `d = X/(2 log^B X)`
  have hdpos : 0 < d := by rw [hddef]; positivity
  have hdX : d ≤ (X : ℝ) := by
    rw [hddef, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * L ^ B)]
    calc (X : ℝ) = (X : ℝ) * 1 := (mul_one _).symm
      _ ≤ (X : ℝ) * (2 * L ^ B) := mul_le_mul_of_nonneg_left (by linarith) hX0
  have hdX2 : d ≤ (X : ℝ) / 2 := by
    rw [hddef, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * L ^ B)]
    calc (X : ℝ) = (X : ℝ) * 1 := (mul_one _).symm
      _ ≤ (X : ℝ) * L ^ B := mul_le_mul_of_nonneg_left hLB1 hX0
      _ = (X : ℝ) / 2 * (2 * L ^ B) := by ring
  have hXdpos : 0 < (X : ℝ) - d := by linarith
  have hXdhalf : (X : ℝ) / 2 ≤ (X : ℝ) - d := by linarith
  have hx0X : x₀ ≤ (X : ℝ) := by
    have h1 : x₀ ≤ max x₀ 1 := le_max_left _ _
    linarith
  have hx0Xd : x₀ ≤ (X : ℝ) - d := by
    have h2 : max x₀ 1 ≤ (X : ℝ) / 2 := by linarith
    linarith [le_max_left x₀ 1]
  -- log comparisons
  have hlogXd : L / 2 ≤ Real.log ((X : ℝ) - d) := by
    have h1 : Real.log ((X : ℝ) / 2) ≤ Real.log ((X : ℝ) - d) :=
      Real.log_le_log (by linarith) hXdhalf
    have h2 : Real.log ((X : ℝ) / 2) = L - Real.log 2 := by
      rw [Real.log_div hXpos.ne' (by norm_num), hLdef]
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    rw [h2] at h1
    linarith
  have hlogXdp : L ≤ Real.log ((X : ℝ) + d) := by
    rw [hLdef]
    exact Real.log_le_log hXpos (by linarith)
  -- the three `ψ₁`-error bounds
  have hE0 : |psiOne238 (X : ℝ) - (X : ℝ) ^ 2 / 2| ≤ m := by
    have h1 := hx₀ (X : ℝ) hx0X
    simpa [hmdef, hLdef] using h1
  have hEplus : |psiOne238 ((X : ℝ) + d) - ((X : ℝ) + d) ^ 2 / 2| ≤ 4 * m := by
    have h1 := hx₀ ((X : ℝ) + d) (by linarith)
    have hpow : L ^ A ≤ (Real.log ((X : ℝ) + d)) ^ A :=
      pow_le_pow_left₀ hLpos.le hlogXdp A
    have hstep1 : C * ((X : ℝ) + d) ^ 2 / (Real.log ((X : ℝ) + d)) ^ A
        ≤ C * ((X : ℝ) + d) ^ 2 / L ^ A :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    have hstep2 : C * ((X : ℝ) + d) ^ 2 / L ^ A
        ≤ C * (2 * (X : ℝ)) ^ 2 / L ^ A :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith) (by linarith) 2) hC.le) (by positivity)
    have h4 : C * (2 * (X : ℝ)) ^ 2 / L ^ A = 4 * m := by
      rw [hmdef]
      ring
    linarith
  have hEmin : |psiOne238 ((X : ℝ) - d) - ((X : ℝ) - d) ^ 2 / 2| ≤ (2 : ℝ) ^ A * m := by
    have h1 := hx₀ ((X : ℝ) - d) hx0Xd
    have hpow : (L / 2) ^ A ≤ (Real.log ((X : ℝ) - d)) ^ A :=
      pow_le_pow_left₀ (by linarith) hlogXd A
    have hstep1 : C * ((X : ℝ) - d) ^ 2 / (Real.log ((X : ℝ) - d)) ^ A
        ≤ C * ((X : ℝ) - d) ^ 2 / (L / 2) ^ A :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    have hstep2 : C * ((X : ℝ) - d) ^ 2 / (L / 2) ^ A
        ≤ C * (X : ℝ) ^ 2 / (L / 2) ^ A :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith) (by linarith) 2) hC.le) (by positivity)
    have h2 : C * (X : ℝ) ^ 2 / (L / 2) ^ A = (2 : ℝ) ^ A * m := by
      rw [hmdef, div_pow]
      field_simp
    linarith
  -- upper bound
  have hup : Chebyshev.psi (X : ℝ) ≤
      (X : ℝ) + (X : ℝ) / (4 * L ^ B) + 10 * C * (X : ℝ) / L ^ B := by
    have hsand := psiOne238_sub_self hdpos hX0
    have h1 : psiOne238 ((X : ℝ) + d) ≤ ((X : ℝ) + d) ^ 2 / 2 + 4 * m := by
      have := (abs_le.mp hEplus).2
      linarith
    have h2 : (X : ℝ) ^ 2 / 2 - m ≤ psiOne238 (X : ℝ) := by
      have := (abs_le.mp hE0).1
      linarith
    have hnum : psiOne238 ((X : ℝ) + d) - psiOne238 (X : ℝ) ≤
        (X : ℝ) * d + d ^ 2 / 2 + 5 * m := by
      have hsq : ((X : ℝ) + d) ^ 2 / 2 = (X : ℝ) ^ 2 / 2 + (X : ℝ) * d + d ^ 2 / 2 := by
        ring
      rw [hsq] at h1
      linarith
    have hdiv : (psiOne238 ((X : ℝ) + d) - psiOne238 (X : ℝ)) / d ≤
        (X : ℝ) + (X : ℝ) / (4 * L ^ B) + 10 * C * (X : ℝ) / L ^ B := by
      rw [div_le_iff₀ hdpos]
      have hrhs : ((X : ℝ) + (X : ℝ) / (4 * L ^ B) + 10 * C * (X : ℝ) / L ^ B) * d =
          (X : ℝ) * d + d ^ 2 / 2 + 5 * (C * (X : ℝ) ^ 2 / L ^ (2 * B)) := by
        rw [hddef]
        field_simp
        ring
      rw [hrhs]
      have h5 : 5 * m ≤ 5 * (C * (X : ℝ) ^ 2 / L ^ (2 * B)) := by
        have hle : C * (X : ℝ) ^ 2 / L ^ A ≤ C * (X : ℝ) ^ 2 / L ^ (2 * B) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hLpow
        have hm : m = C * (X : ℝ) ^ 2 / L ^ A := hmdef
        linarith
      linarith
    have hle : Chebyshev.psi (X : ℝ) ≤
        (psiOne238 ((X : ℝ) + d) - psiOne238 (X : ℝ)) / d := by
      rw [le_div_iff₀ hdpos]
      linarith [hsand]
    linarith
  -- lower bound
  have hlow : (X : ℝ) - (X : ℝ) / (4 * L ^ B) - 2 * ((2 : ℝ) ^ A + 1) * C * (X : ℝ) / L ^ B
      ≤ Chebyshev.psi (X : ℝ) := by
    have hsand := psiOne238_sub_self_le hdpos hdX
    have h1 : (X : ℝ) ^ 2 / 2 - m ≤ psiOne238 (X : ℝ) := by
      have := (abs_le.mp hE0).1
      linarith
    have h2 : psiOne238 ((X : ℝ) - d) ≤ ((X : ℝ) - d) ^ 2 / 2 + (2 : ℝ) ^ A * m := by
      have := (abs_le.mp hEmin).2
      linarith
    have hnum : d * (X : ℝ) - d ^ 2 / 2 - ((2 : ℝ) ^ A + 1) * m ≤
        psiOne238 (X : ℝ) - psiOne238 ((X : ℝ) - d) := by
      have hsq : ((X : ℝ) - d) ^ 2 / 2 = (X : ℝ) ^ 2 / 2 - (X : ℝ) * d + d ^ 2 / 2 := by
        ring
      rw [hsq] at h2
      linarith
    have hdiv : (X : ℝ) - d / 2 - 2 * ((2 : ℝ) ^ A + 1) * C * (X : ℝ) / L ^ B ≤
        (psiOne238 (X : ℝ) - psiOne238 ((X : ℝ) - d)) / d := by
      rw [le_div_iff₀ hdpos]
      have hrhs : ((X : ℝ) - d / 2 - 2 * ((2 : ℝ) ^ A + 1) * C * (X : ℝ) / L ^ B) * d =
          d * (X : ℝ) - d ^ 2 / 2
            - ((2 : ℝ) ^ A + 1) * (C * (X : ℝ) ^ 2 / L ^ (2 * B)) := by
        rw [hddef]
        field_simp
        ring
      rw [hrhs]
      have hmono : ((2 : ℝ) ^ A + 1) * (C * (X : ℝ) ^ 2 / L ^ A) ≤
          ((2 : ℝ) ^ A + 1) * (C * (X : ℝ) ^ 2 / L ^ (2 * B)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hLpow
      have hm : m = C * (X : ℝ) ^ 2 / L ^ A := hmdef
      linarith
    have hle : (psiOne238 (X : ℝ) - psiOne238 ((X : ℝ) - d)) / d ≤ Chebyshev.psi (X : ℝ) := by
      rw [div_le_iff₀ hdpos]
      linarith [hsand]
    have hhalf : d / 2 = (X : ℝ) / (4 * L ^ B) := by
      rw [hddef]
      rw [div_div]
      ring_nf
    linarith
  -- assemble
  have hmain : |Chebyshev.psi (X : ℝ) - (X : ℝ)| ≤
      (1 / 4 + (10 + 2 * ((2 : ℝ) ^ A + 1)) * C) * (X : ℝ) / L ^ B := by
    have hK : (1 / 4 + (10 + 2 * ((2 : ℝ) ^ A + 1)) * C) * (X : ℝ) / L ^ B =
        (X : ℝ) / (4 * L ^ B) + 10 * C * (X : ℝ) / L ^ B
          + 2 * ((2 : ℝ) ^ A + 1) * C * (X : ℝ) / L ^ B := by
      field_simp
      ring
    have h10nn : (0 : ℝ) ≤ 10 * C * (X : ℝ) / L ^ B := by positivity
    have h2nn : (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ A + 1) * C * (X : ℝ) / L ^ B := by positivity
    rw [abs_le, hK]
    constructor <;> linarith [hup, hlow, h10nn, h2nn]
  rw [psiNat173_eq_Chebyshev_psi]
  exact hmain

/-- **The requested `A = 2B` form of the sandwich:** a `ψ₁`-rate at exponent
`2B` implies the `ψ`-rate at exponent `B`. -/
theorem psiRate_of_psiOneRate_general271 (A B : ℕ) (hAB : A = 2 * B)
    (h : PsiOneRate238 A) : psiRateGeneral271 B :=
  psiRate_general271 A B (le_of_eq hAB.symm) h

/-- **The `ψ`-rate at every exponent is unconditional.**  The `ψ₁`-rate
`PsiOneRate238 A` holds for every `A` from the zero-free rectangle-shift
identity (`psiOneRate238_of_rectangleZeroFree249`, `rectangleShift_zeroFree249`),
so the general sandwich gives `ψ(X) = X + O(X/log^B X)` for every `B`. -/
theorem psiRate_general_proved271 (B : ℕ) : psiRateGeneral271 B :=
  psiRate_general271 (2 * B) B (le_refl _)
    (psiOneRate238_of_rectangleZeroFree249 rectangleShift_zeroFree249 (2 * B))

/-- The `B = 2` case recovers Phase 173's `psiRate173`
(cf. Phase 249's `psiRate173_proved249`). -/
theorem psiRate173_proved271 : psiRate173 :=
  Iff.mp psiRateGeneral271_two (psiRate_general_proved271 2)

end

end ProofGen.Erdos479
