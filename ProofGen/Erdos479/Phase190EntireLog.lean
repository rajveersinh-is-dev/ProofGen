module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Wall 1 (Phase 190): an entire logarithm for a zero-free entire function

This file proves the first analytic input of the Hadamard factorization chain for
`riemannXi181`: a zero-free entire function on `ℂ` is the exponential of an entire
function. No order argument enters here; affinity of the logarithm is a later step.

## Main results

* `differentiable_logDeriv` : `logDeriv h = h'/h` is entire when `h` is entire and
  nowhere zero.
* `exists_entire_exp_eq_of_zeroFree` : a nowhere-zero entire `h : ℂ → ℂ` is `exp ∘ g`
  for some entire `g`.
* `exists_entire_exp_mul_of_div_zeroFree` : the shape `Ξ = e^g · P` used for the
  Hadamard product: if `F`, `P` are entire, `P` is nowhere zero and `F / P` is nowhere
  zero, then `F = exp ∘ g * P` with `g` entire.

## Strategy

`logDeriv h = h'/h` is entire, so it has a primitive `G` on `ℂ`
(`Differentiable.isExactOn_univ`), normalized at `0` so that `exp (G 0) = h 0`
(possible because `h 0 ≠ 0`, `Complex.range_exp`). Then `R z = exp (G z) / h z` has
vanishing derivative everywhere (chain and quotient rule, using `G' = h'/h`), hence is
constant (`is_const_of_deriv_eq_zero`), and `R 0 = 1`; therefore `exp ∘ G = h`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Complex

noncomputable section

/-- `logDeriv h = h'/h` is entire when `h` is entire and nowhere zero. -/
theorem differentiable_logDeriv {h : ℂ → ℂ} (hd : Differentiable ℂ h)
    (hne : ∀ z, h z ≠ 0) : Differentiable ℂ (logDeriv h) :=
  hd.deriv.div hd hne

/-- **Entire logarithm of a zero-free entire function.** A nowhere-zero entire `h` is
`exp ∘ g` for some entire `g`. -/
theorem exists_entire_exp_eq_of_zeroFree {h : ℂ → ℂ} (hd : Differentiable ℂ h)
    (hne : ∀ z, h z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, Complex.exp (g z) = h z := by
  -- `h'/h` is entire, hence has a primitive.
  have hlog : Differentiable ℂ (logDeriv h) := differentiable_logDeriv hd hne
  -- Normalize the primitive at `0`: choose `y` with `exp y = h 0`.
  obtain ⟨y, hy⟩ : ∃ y : ℂ, Complex.exp y = h 0 := by
    have hmem : h 0 ∈ Set.range Complex.exp := by
      rw [Complex.range_exp]
      simpa using hne 0
    exact hmem
  obtain ⟨G, hG0, hG⟩ := hlog.isExactOn_univ.with_val_at 0 y
  have hG' : ∀ z, HasDerivAt G (logDeriv h z) z := fun z => hG z (Set.mem_univ z)
  have hGdiff : Differentiable ℂ G := fun z => (hG' z).differentiableAt
  refine ⟨G, hGdiff, ?_⟩
  -- `R z = exp (G z) / h z` has derivative zero everywhere.
  have hRderiv : ∀ z, HasDerivAt (fun w => Complex.exp (G w) / h w) 0 z := by
    intro z
    have hexp : HasDerivAt (fun w => Complex.exp (G w))
        (Complex.exp (G z) * logDeriv h z) z :=
      (Complex.hasDerivAt_exp (G z)).comp z (hG' z)
    have hq := hexp.div (hd z).hasDerivAt (hne z)
    convert hq using 1
    rw [logDeriv_apply]
    field_simp [hne z]
    ring
  have hRdiff : Differentiable ℂ (fun w => Complex.exp (G w) / h w) :=
    fun z => (hRderiv z).differentiableAt
  -- Hence `R` is constant, with value `1` at `0`.
  have hRconst : ∀ z, Complex.exp (G z) / h z = 1 := by
    intro z
    have hzero : ∀ w, deriv (fun w => Complex.exp (G w) / h w) w = 0 :=
      fun w => (hRderiv w).deriv
    have hz0 : Complex.exp (G z) / h z = Complex.exp (G 0) / h 0 :=
      is_const_of_deriv_eq_zero hRdiff hzero z 0
    rw [hz0, hG0, hy]
    exact div_self (hne 0)
  intro z
  have hz := hRconst z
  calc Complex.exp (G z) = Complex.exp (G z) / h z * h z :=
        (div_mul_cancel₀ _ (hne z)).symm
    _ = 1 * h z := by rw [hz]
    _ = h z := one_mul _

/-- Hadamard step-2 shape `Ξ = e^g · P`: if `F` is entire, `P` is entire and nowhere
zero, and `F / P` is nowhere zero, then `F = exp ∘ g * P` with `g` entire. -/
theorem exists_entire_exp_mul_of_div_zeroFree {F P : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hP : Differentiable ℂ P) (hPne : ∀ z, P z ≠ 0) (hquotne : ∀ z, F z / P z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, F z = Complex.exp (g z) * P z := by
  have hquot : Differentiable ℂ (F / P) := hF.div hP hPne
  obtain ⟨g, hg, hge⟩ :=
    exists_entire_exp_eq_of_zeroFree hquot (fun z => hquotne z)
  refine ⟨g, hg, fun z => ?_⟩
  rw [hge z]
  exact (div_mul_cancel₀ _ (hPne z)).symm

end

end ProofGen.Erdos479
