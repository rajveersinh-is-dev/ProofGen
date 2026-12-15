module

public import ProofGen.Erdos479.Phase95SubfieldBridge
public import ProofGen.Erdos479.Phase230PsiKPerron
public import ProofGen.Erdos479.Phase90IdealCounting
public import ProofGen.Erdos479.Phase237DedekindPsiRate

/-!
# Erdős Problem 479: Phase 237EffectivePNT — effective PNT with error for `M4`

## Goal

The plan memo (`research/wave4/DISC_G_kummer.md`, ranked target 7) asks for an
effective prime ideal theorem with a power-saving error for
`M4 ℓ k = ℚ(ζ_{2ℓ}, 4^{1/(2ℓ)})` (`Phase95SubfieldBridge.M4`, an
`IntermediateField` of `K_{ℓ,1}(k)`), assembled from the Perron rectangle
identity (`Phase230PsiKPerron.psiK_rect230`), ideal counting
(`Phase90IdealCounting.idealCountingHyp_proved`) and a zero-free input.

## What is delivered here

* `PrimeIdealTheoremError237` / `PrimeIdealTheoremErrorLi237`: the error
  predicates for the prime-ideal counting function.
* `ZKRectM4Hyp237`: the **exact missing zero-free statement** for `M4`, as a
  named `Prop` (not an axiom, not proved).
* `M4EdgeBound237`: the Perron edge-integral input, again a named `Prop`.
* `counting_M4_lt_one_237`: the Phase 90 counting package for `M4` with
  exponent `θ = 1 − 1/[M4:ℚ] < 1` (unconditional).
* `psiK_M4_rect237`: the Perron rectangle bound for `ψ_{M4}` (unconditional
  except for the named `ZKRect230` hypothesis in the statement), the `M4`
  analogue of `exists_psiK_rect230_three237`.
* `psiK_M4_rate237_of_zkRect_edge`: `|ψ_{M4}(X) − X| ≤ C·X/(log X)²`
  eventually, from `ZKRectM4Hyp237` and `M4EdgeBound237`.
* `primeIdealTheoremErrorLi237_of_psiRate`: the `ψ → π` Abel/partial-summation
  conversion with error: `|ψ_K(X) − X| ≤ C·X/log²X` eventually implies the
  `li`-main-term prime-ideal theorem `PrimeIdealTheoremErrorLi237 K (x/log²x)`.
* `primeIdealTheoremErrorLi237_M4_237_of_zkRect_edge`: the `M4` combination of
  the two: the `li`-error prime-ideal theorem at `M4 ℓ k` from the same two
  named `Prop`s.

## Honest status

The zero-free strip for `ζ_{M4}` is **not** in the tree (the only unconditional
`ZKRect230` instance is `K = ℚ(ω)`, `Phase237DedekindPsiRate`). Hence the rate
theorem above is conditional on two named `Prop`s; the rectangle bound itself
is proved. Erdős 479 remains open; no infinitude is claimed.

The memo's literal error predicate compares the prime-ideal count with `x`
itself. Since `#{𝔭 : N𝔭 ≤ x} ~ x / log x` under PIT, `|# − x| ~ x`, so no
power-saving `e` with `e(x)/x → 0` can satisfy it; the predicate is recorded
verbatim for fidelity and `PrimeIdealTheoremErrorLi237` (main term
`∫₂ˣ dt/log t`) is the correct shape.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology ArithmeticFunction NumberField

noncomputable section

/-! ## 1. Prime-ideal counting error predicates

The prime-ideal counting function is `π_K(x) = #{𝔭 : N𝔭 ≤ x}`.  Two error
predicates are recorded: the memo's literal `|π_K(x) − x|` form (kept for
fidelity; see the module docstring for why it cannot hold with a power-saving
error), and the standard `|π_K(x) − li(x)|` form. -/

/-- The prime-ideal count of `K` at `x`, as the cardinality of the finite set
`primeIdealsLe K ⌊x⌋₊` of nonzero prime ideals of norm `≤ x`
(`Phase44SplitDensity.primeIdealsLe`). -/
noncomputable def primeIdealCount237 (K : Type*) [Field K] [NumberField K]
    (x : ℝ) : ℕ :=
  (primeIdealsLe K ⌊x⌋₊).card

/-- `li(x) = ∫₂ˣ dt/log t`, the main term of the prime-ideal theorem. -/
noncomputable def li237 (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- **The memo's literal effective-PIT error predicate** (ranked target 7):
`|π_K(x) − x| ≤ ε·e(x)` eventually, for every `ε > 0`.

Note: because `π_K(x) ~ x/log x`, the left side is asymptotic to `x`, so this
can only hold for error scales with `e(x)/x → ∞`; it is recorded verbatim from
the memo, and `PrimeIdealTheoremErrorLi237` is the correct `li`-main-term
form. -/
def PrimeIdealTheoremError237 (K : Type*) [Field K] [NumberField K]
    (e : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    |((primeIdealCount237 K x : ℕ) : ℝ) - x| ≤ ε * e x

/-- **The standard effective-PIT error predicate** with main term `li(x)`:
`|π_K(x) − li(x)| ≤ ε·e(x)` eventually, for every `ε > 0`. -/
def PrimeIdealTheoremErrorLi237 (K : Type*) [Field K] [NumberField K]
    (e : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    |((primeIdealCount237 K x : ℕ) : ℝ) - li237 x| ≤ ε * e x

/-! ## 2. The named missing inputs for `M4`

`ZKRectM4Hyp237` is the zero-free rectangle for the continued Dedekind zeta
`H = zetaExtension (M4 ℓ k) κ`; `M4EdgeBound237` is the Perron edge-integral
bound.  Both are `Prop`-valued `def`s: the exact missing statements, named and
not hidden. -/

/-- **Named missing zero-free rectangle for `M4 ℓ k`** (the `M4` analogue of
`Phase230PsiKPerron.ZKRect230`, packaged over the Perron band): for every
`0 < σ₀ < 1`, `1 ≤ c` and `T ≥ 2`, the continued `(s−1)ζ_{M4}(s)` does not
vanish on `[σ₀,c] × [−T,T]`.

This is exactly the input the rectangle identity consumes
(`psiK_rect230`); it is not proved in the tree (the only unconditional
instance is `K = ℚ(ω)`, `Phase237DedekindPsiRate`). -/
def ZKRectM4Hyp237 (ℓ : ℕ) (k : ℤ) (κ : ℝ) : Prop :=
  ∀ {σ₀ c T : ℝ}, 0 < σ₀ → σ₀ < 1 → 1 ≤ c → 2 ≤ T →
    ZKRect230 (M4 ℓ k) κ σ₀ c T

/-- **Named missing Perron edge-integral bound for `M4 ℓ k`** (the `M4`
analogue of `Phase237DedekindPsiRate.KEdgeBound237`): for the counting
constant `κ`, there is `Ke ≥ 0` such that for every `c₀ > 0`, at
`T = (log X)^4` and `σ₀ = 1 − c₀/log(T+2)`, the three Perron edge integrals
of `perronIntegrandK230 (M4 ℓ k) κ X` are `≤ Ke·X/(log X)²` eventually. -/
def M4EdgeBound237 (ℓ : ℕ) (k : ℤ) (κ : ℝ) : Prop :=
  ∃ Ke : ℝ, 0 ≤ Ke ∧ ∀ c0 : ℝ, 0 < c0 → ∀ᶠ X : ℕ in atTop,
    (∫ t in (-(height199 X))..height199 X,
        ‖perronIntegrandK230 (M4 ℓ k) κ X
          (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
      + (∫ σ in (1 - c0 / Real.log (height199 X + 2))..(1 + 1 / Real.log (X : ℝ)),
          ‖perronIntegrandK230 (M4 ℓ k) κ X
            ((σ : ℂ) + ((-(height199 X) : ℝ) : ℂ) * Complex.I)‖)
      + (∫ σ in (1 - c0 / Real.log (height199 X + 2))..(1 + 1 / Real.log (X : ℝ)),
          ‖perronIntegrandK230 (M4 ℓ k) κ X
            ((σ : ℂ) + ((height199 X : ℝ) : ℂ) * Complex.I)‖)
      ≤ Ke * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-! ## 3. The counting package at `M4`, `θ = 1 − 1/[M4:ℚ] < 1` -/

/-- **Counting package for `M4 ℓ k`** with the exact Phase 90 exponent
`θ = 1 − 1/[M4:ℚ] < 1` (`idealCountingHyp_proved`). -/
theorem counting_M4_lt_one_237 (ℓ : ℕ) (k : ℤ) :
    ∃ κ θ C : ℝ, θ < 1 ∧ 0 < κ ∧ 0 ≤ C ∧
      ∀ x : ℝ, 1 ≤ x →
        |(idealSummatory (M4 ℓ k) x) - κ * x| ≤ C * x ^ θ := by
  have hdpos : (0 : ℝ) < (Module.finrank ℚ (M4 ℓ k) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  obtain ⟨κ, hκ, C, hC, hbound⟩ := idealCountingHyp_proved (K := M4 ℓ k)
  refine ⟨κ, 1 - ((Module.finrank ℚ (M4 ℓ k) : ℝ))⁻¹, C, ?_, hκ, hC, hbound⟩
  have hinv : (0 : ℝ) < ((Module.finrank ℚ (M4 ℓ k) : ℝ))⁻¹ := inv_pos.mpr hdpos
  linarith

/-! ## 4. The Perron rectangle bound at `M4` -/

/-- **Perron rectangle bound for `ψ_{M4}`** (the `M4` analogue of
`exists_psiK_rect230_three237`, with the zero-free rectangle left as an
explicit hypothesis): there is a counting package `(κ,θ,C)` (`θ < 1`) such
that for `X ≥ 3`, `T ≥ 2`, `0 < σ₀ < 1`, `θ < σ₀` and
`ZKRect230 (M4 ℓ k) κ σ₀ (1 + 1/log X) T`,

`|ψ_{M4}(X) − X| ≤ 200·[M4:ℚ]·X(1+log X)²/T + Λ_{M4}(X)/2 + (2π)⁻¹·(edge integrals)`.

This is `Phase230PsiKPerron.psiK_rect230` with the counting package from
`counting_M4_lt_one_237`; only the zero-free hypothesis is not discharged. -/
theorem psiK_M4_rect237 (ℓ : ℕ) (k : ℤ) :
    ∃ κ θ C : ℝ, θ < 1 ∧ 0 < κ ∧ 0 ≤ C ∧
      (∀ x : ℝ, 1 ≤ x →
        |(idealSummatory (M4 ℓ k) x) - κ * x| ≤ C * x ^ θ) ∧
      ∀ {X : ℕ} {σ₀ T : ℝ},
        3 ≤ X → 2 ≤ T → 0 < σ₀ → θ < σ₀ → σ₀ < 1 →
        ZKRect230 (M4 ℓ k) κ σ₀ (1 + 1 / Real.log (X : ℝ)) T →
        |psiK (M4 ℓ k) X - (X : ℝ)| ≤
          (200 * (Module.finrank ℚ (M4 ℓ k) : ℝ))
              * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T)
            + LambdaK (M4 ℓ k) X / 2
            + (2 * Real.pi)⁻¹ *
              ((∫ t in (-T)..T,
                  ‖perronIntegrandK230 (M4 ℓ k) κ X
                    ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
              + (∫ σ in σ₀..(1 + 1 / Real.log (X : ℝ)),
                  ‖perronIntegrandK230 (M4 ℓ k) κ X
                    ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖)
              + (∫ σ in σ₀..(1 + 1 / Real.log (X : ℝ)),
                  ‖perronIntegrandK230 (M4 ℓ k) κ X
                    ((σ : ℂ) + (T : ℂ) * Complex.I)‖)) := by
  obtain ⟨κ, θ, C, hθ, hκ, hC, hbound⟩ := counting_M4_lt_one_237 ℓ k
  refine ⟨κ, θ, C, hθ, hκ, hC, hbound, ?_⟩
  intro X σ₀ T hX hT hσ₀ hσθ hσ₀1 hZF
  exact psiK_rect230 (K := M4 ℓ k) (κ := κ) (θ := θ) (C := C)
    hθ hκ hC hbound hX hT hσ₀ hσθ hσ₀1 hZF

/-! ## 5. The `ψ_{M4}` rate from the zero-free rectangle and the edge bound -/

/-- **Dedekind `ψ`-rate at `M4`** (the `M4` analogue of
`dedekindPsiRate226_of_edge237`): given a counting package `(κ,θ,C)` for
`M4 ℓ k` with `θ < 1`, the named zero-free rectangle `ZKRectM4Hyp237` and the
named edge bound `M4EdgeBound237`, one has
`|ψ_{M4}(X) − X| ≤ C'·X/(log X)²` eventually.

Proof: the rectangle bound of `psiK_M4_rect237` at `T = (log X)^4` and
`σ₀ = 1 − c₀/log(T+2)`; the Perron term is `O(X/(log X)²)`
(`perron_term_balance199`), the jump term is absorbed
(`exists_vonMangoldt_half_le200`, `Λ_{M4} ≤ [M4:ℚ]·Λ`), and the edge sum is
the hypothesis. -/
theorem psiK_M4_rate237_of_zkRect_edge {ℓ : ℕ} {k : ℤ} {κ θ C : ℝ}
    (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (M4 ℓ k) x) - κ * x| ≤ C * x ^ θ)
    (hZK : ZKRectM4Hyp237 ℓ k κ) (hedge : M4EdgeBound237 ℓ k κ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      |psiK (M4 ℓ k) X - (X : ℝ)| ≤
        C' * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨Ke, hKe, hedge'⟩ := hedge
  obtain ⟨Xe, hXe⟩ := Filter.eventually_atTop.mp (hedge' 1 one_pos)
  obtain ⟨XΛ, hXΛ⟩ := exists_vonMangoldt_half_le200
  -- `X` large enough that `log log X ≥ max 4 (1/(1−θ) + 1)`
  set A : ℝ := max 4 (1 / (1 - θ) + 1) with hAdef
  have hA4 : 4 ≤ A := le_max_left _ _
  have hAθ : 1 / (1 - θ) + 1 ≤ A := le_max_right _ _
  have h1θ : 0 < 1 - θ := by linarith
  obtain ⟨Xbig, hXbig⟩ := exists_nat_ge (Real.exp (Real.exp A))
  refine ⟨800 * (Module.finrank ℚ (M4 ℓ k) : ℝ)
      + (Module.finrank ℚ (M4 ℓ k) : ℝ)
      + (2 * Real.pi)⁻¹ * Ke, by positivity,
    max (max Xe XΛ) (max Xbig 3), fun X hX => ?_⟩
  have hXe' : Xe ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXΛ' : XΛ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXbig' : Xbig ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX3 : 3 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hXbigR : Real.exp (Real.exp A) ≤ (X : ℝ) :=
    le_trans hXbig (by exact_mod_cast hXbig')
  have hXposR : (0 : ℝ) < (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    linarith
  set L : ℝ := Real.log (X : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := one_le_log_three237 hX3
  have hLpos : (0 : ℝ) < L := by linarith
  set T : ℝ := height199 X with hTdef
  have hT4 : T = L ^ 4 := by rw [hTdef, height199, ← hLdef]
  set σ₀ : ℝ := 1 - 1 / Real.log (T + 2) with hσdef
  -- `log L ≥ A`
  have hLA : A ≤ Real.log L := by
    have h1 : Real.exp A ≤ L := by
      have h := Real.log_le_log (Real.exp_pos (Real.exp A)) hXbigR
      rwa [Real.log_exp, ← hLdef] at h
    have h2 := Real.log_le_log (Real.exp_pos A) h1
    rwa [Real.log_exp] at h2
  have hL4 : 4 ≤ Real.log L := le_trans hA4 hLA
  have hL2 : (2 : ℝ) ≤ L := by
    have h := Real.log_le_sub_one_of_pos hLpos
    linarith
  have hT2 : (2 : ℝ) ≤ T := by
    rw [hT4]
    have h : (2 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL2 4
    norm_num at h
    linarith
  have hTL : L ≤ T + 2 := by
    rw [hT4]
    have h3 : (1 : ℝ) ≤ L ^ 3 := by
      have h := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hL1 3
      simpa using h
    calc L = L * 1 := (mul_one L).symm
      _ ≤ L * L ^ 3 := by nlinarith
      _ = L ^ 4 := by ring
      _ ≤ L ^ 4 + 2 := by linarith
  have hlogTL : Real.log L ≤ Real.log (T + 2) := Real.log_le_log hLpos hTL
  have hlogT2 : 4 ≤ Real.log (T + 2) := le_trans hL4 hlogTL
  have hlogTpos : (0 : ℝ) < Real.log (T + 2) := by linarith
  have hσ1 : σ₀ < 1 := by
    rw [hσdef]
    have h : 0 < 1 / Real.log (T + 2) := by positivity
    linarith
  have hσpos : 0 < σ₀ := by
    rw [hσdef]
    have hlt : 1 / Real.log (T + 2) < 1 := by
      rw [div_lt_one hlogTpos]
      linarith
    linarith
  have hσθ : θ < σ₀ := by
    rw [hσdef]
    have hlog_gt : 1 / (1 - θ) < Real.log (T + 2) := by
      linarith [hAθ, hlogTL, hLA]
    have hmul : 1 < (1 - θ) * Real.log (T + 2) := by
      rw [div_lt_iff₀ h1θ] at hlog_gt
      linarith
    have hlt : 1 / Real.log (T + 2) < 1 - θ := by
      rw [div_lt_iff₀ hlogTpos]
      linarith
    linarith
  have hc1 : (1 : ℝ) ≤ 1 + 1 / L := by
    have : 0 ≤ 1 / L := by positivity
    linarith
  have hZF : ZKRect230 (M4 ℓ k) κ σ₀ (1 + 1 / L) T := hZK hσpos hσ1 hc1 hT2
  have hrect := psiK_rect230 (K := M4 ℓ k) (κ := κ) (θ := θ) (C := C)
    hθ hκ hC hbound hX3 hT2 hσpos hσθ hσ1 hZF
  -- the edge sum is the hypothesis
  have hEdges : (∫ t in (-T)..T,
        ‖perronIntegrandK230 (M4 ℓ k) κ X
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
      + (∫ σ in σ₀..(1 + 1 / L),
          ‖perronIntegrandK230 (M4 ℓ k) κ X
            ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖)
      + (∫ σ in σ₀..(1 + 1 / L),
          ‖perronIntegrandK230 (M4 ℓ k) κ X
            ((σ : ℂ) + (T : ℂ) * Complex.I)‖)
      ≤ Ke * (X : ℝ) / L ^ 2 := by
    have h := hXe X hXe'
    rw [← hTdef, ← hσdef, ← hLdef] at h
    exact h
  -- Perron term
  have hmain : (200 * (Module.finrank ℚ (M4 ℓ k) : ℝ))
      * ((X : ℝ) * (1 + L) ^ 2 / T)
      ≤ 800 * (Module.finrank ℚ (M4 ℓ k) : ℝ) * ((X : ℝ) / L ^ 2) := by
    have hpb := perron_term_balance199 hX3
    rw [← hTdef, ← hLdef] at hpb
    have hd0 : (0 : ℝ) ≤ (Module.finrank ℚ (M4 ℓ k) : ℝ) := by positivity
    calc (200 * (Module.finrank ℚ (M4 ℓ k) : ℝ))
          * ((X : ℝ) * (1 + L) ^ 2 / T)
        = (Module.finrank ℚ (M4 ℓ k) : ℝ)
            * (200 * (X : ℝ) * (1 + L) ^ 2 / T) := by ring
      _ ≤ (Module.finrank ℚ (M4 ℓ k) : ℝ)
            * (800 * ((X : ℝ) / L ^ 2)) := mul_le_mul_of_nonneg_left hpb hd0
      _ = 800 * (Module.finrank ℚ (M4 ℓ k) : ℝ) * ((X : ℝ) / L ^ 2) := by ring
  -- jump term
  have hjump : LambdaK (M4 ℓ k) X / 2
      ≤ (Module.finrank ℚ (M4 ℓ k) : ℝ) * ((X : ℝ) / L ^ 2) := by
    have hΛK := LambdaK_le_finrank_mul_vonMangoldt (K := M4 ℓ k) X
    have hΛ := hXΛ X hXΛ'
    rw [← hLdef] at hΛ
    have hnn : (0 : ℝ) ≤ LambdaK (M4 ℓ k) X := LambdaK_nonneg _ _
    have hd0 : (0 : ℝ) ≤ (Module.finrank ℚ (M4 ℓ k) : ℝ) := by positivity
    have h1 : LambdaK (M4 ℓ k) X / 2 ≤
        (Module.finrank ℚ (M4 ℓ k) : ℝ)
          * (ArithmeticFunction.vonMangoldt X / 2) := by
      calc LambdaK (M4 ℓ k) X / 2
          ≤ ((Module.finrank ℚ (M4 ℓ k) : ℝ)
              * ArithmeticFunction.vonMangoldt X) / 2 := by linarith
        _ = (Module.finrank ℚ (M4 ℓ k) : ℝ)
              * (ArithmeticFunction.vonMangoldt X / 2) := by ring
    calc LambdaK (M4 ℓ k) X / 2
        ≤ (Module.finrank ℚ (M4 ℓ k) : ℝ)
            * (ArithmeticFunction.vonMangoldt X / 2) := h1
      _ ≤ (Module.finrank ℚ (M4 ℓ k) : ℝ) * ((X : ℝ) / L ^ 2) :=
          mul_le_mul_of_nonneg_left hΛ hd0
  -- edge term
  have hπ : (2 * Real.pi)⁻¹ *
      ((∫ t in (-T)..T,
          ‖perronIntegrandK230 (M4 ℓ k) κ X
            ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        + (∫ σ in σ₀..(1 + 1 / L),
            ‖perronIntegrandK230 (M4 ℓ k) κ X
              ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖)
        + (∫ σ in σ₀..(1 + 1 / L),
            ‖perronIntegrandK230 (M4 ℓ k) κ X
              ((σ : ℂ) + (T : ℂ) * Complex.I)‖))
      ≤ (2 * Real.pi)⁻¹ * (Ke * (X : ℝ) / L ^ 2) :=
    mul_le_mul_of_nonneg_left hEdges (by positivity)
  calc |psiK (M4 ℓ k) X - (X : ℝ)|
      ≤ (200 * (Module.finrank ℚ (M4 ℓ k) : ℝ))
            * ((X : ℝ) * (1 + L) ^ 2 / T)
          + LambdaK (M4 ℓ k) X / 2
          + (2 * Real.pi)⁻¹ *
            ((∫ t in (-T)..T,
                ‖perronIntegrandK230 (M4 ℓ k) κ X
                  ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
              + (∫ σ in σ₀..(1 + 1 / L),
                  ‖perronIntegrandK230 (M4 ℓ k) κ X
                    ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖)
              + (∫ σ in σ₀..(1 + 1 / L),
                  ‖perronIntegrandK230 (M4 ℓ k) κ X
                    ((σ : ℂ) + (T : ℂ) * Complex.I)‖)) := hrect
    _ ≤ 800 * (Module.finrank ℚ (M4 ℓ k) : ℝ) * ((X : ℝ) / L ^ 2)
          + (Module.finrank ℚ (M4 ℓ k) : ℝ) * ((X : ℝ) / L ^ 2)
          + (2 * Real.pi)⁻¹ * (Ke * (X : ℝ) / L ^ 2) := by
        linarith [hmain, hjump, hπ]
    _ = (800 * (Module.finrank ℚ (M4 ℓ k) : ℝ)
          + (Module.finrank ℚ (M4 ℓ k) : ℝ)
          + (2 * Real.pi)⁻¹ * Ke) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        rw [hLdef]
        ring

/-! ## 6. Unconditional size bounds for the prime-ideal count

`card_fiber_le` (`Phase45Isolation`) gives `≤ [K:ℚ]` prime ideals over each
rational prime, hence `π_K(X) ≤ [K:ℚ]·π(X)` and `π_K(x)/x → 0`.  The last
limit is what refutes the memo's literal `|π_K(x) − x| ≤ ε·e(x)` predicate
for any power-saving `e`. -/

/-- `π(X)` as the cardinality of the primes in `(0, X]`. -/
theorem primeCounting_eq_filter_Ioc237 (X : ℕ) :
    Nat.primeCounting X = ((Finset.Ioc 0 X).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨hpX, hpp⟩
    exact ⟨⟨hpp.pos, by omega⟩, hpp⟩
  · rintro ⟨⟨hp0, hpX⟩, hpp⟩
    exact ⟨by omega, hpp⟩

/-- **Prime-ideal count vs rational prime count:** `π_K(X) ≤ [K:ℚ]·π(X)`,
by grouping the prime ideals of norm `≤ X` over the rational prime below
(`card_fiber_le`, `Phase45Isolation`). -/
theorem card_primeIdealsLe_le_finrank_mul_primeCounting237
    (K : Type*) [Field K] [NumberField K] (X : ℕ) :
    (primeIdealsLe K X).card ≤ Module.finrank ℚ K * Nat.primeCounting X := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := primeIdealsLe K X) (t := (Finset.Ioc 0 X).filter Nat.Prime)
    (f := fun 𝔭 : Ideal (𝓞 K) => Ideal.absNorm (𝔭.under ℤ))
    (fun 𝔭 h𝔭 => absNorm_under_mem K h𝔭)
  calc (primeIdealsLe K X).card
      = ∑ p ∈ (Finset.Ioc 0 X).filter Nat.Prime,
          ((primeIdealsLe K X).filter
            (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p)).card := hfib
    _ ≤ ∑ _p ∈ (Finset.Ioc 0 X).filter Nat.Prime, Module.finrank ℚ K := by
        apply Finset.sum_le_sum
        intro p hp
        exact card_fiber_le K (Finset.mem_filter.mp hp).2
    _ = ((Finset.Ioc 0 X).filter Nat.Prime).card * Module.finrank ℚ K := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = Module.finrank ℚ K * Nat.primeCounting X := by
        rw [primeCounting_eq_filter_Ioc237, mul_comm]

/-- **`π_K(x)/x → 0`** (unconditional): from `π_K(x) ≤ [K:ℚ]·π(x)` and
Chebyshev's upper bound `π(x) ≤ (log 4 + 1)·x/log x`. -/
theorem tendsto_primeIdealCount237_div_atTop
    (K : Type*) [Field K] [NumberField K] :
    Filter.Tendsto (fun x : ℝ => (primeIdealCount237 K x : ℝ) / x)
      Filter.atTop (nhds 0) := by
  have hcheb : ∀ᶠ x : ℝ in atTop,
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x :=
    Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have hupper : ∀ᶠ x : ℝ in atTop,
      (primeIdealCount237 K x : ℝ) / x
        ≤ (Module.finrank ℚ K : ℝ) * (Real.log 4 + 1) / Real.log x := by
    filter_upwards [hcheb, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (3 : ℝ)]
      with x hx hx0 hx3
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
    have hcard : (primeIdealCount237 K x : ℝ)
        ≤ (Module.finrank ℚ K : ℝ) * (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
      have h := card_primeIdealsLe_le_finrank_mul_primeCounting237 K ⌊x⌋₊
      exact_mod_cast h
    have hd0 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by positivity
    calc (primeIdealCount237 K x : ℝ) / x
        ≤ ((Module.finrank ℚ K : ℝ)
            * ((Real.log 4 + 1) * x / Real.log x)) / x := by
          apply div_le_div_of_nonneg_right _ hx0.le
          exact le_trans hcard (mul_le_mul_of_nonneg_left hx hd0)
      _ = (Module.finrank ℚ K : ℝ) * (Real.log 4 + 1) / Real.log x := by
          field_simp
  have hlim : Filter.Tendsto
      (fun x : ℝ => (Module.finrank ℚ K : ℝ) * (Real.log 4 + 1) / Real.log x)
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun x : ℝ => (Real.log x)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    have h := (tendsto_const_nhds
      (x := ((Module.finrank ℚ K : ℝ) * (Real.log 4 + 1)))
      (f := Filter.atTop)).mul hinv
    simpa [div_eq_mul_inv] using h
  exact squeeze_zero' (Filter.eventually_of_mem (eventually_gt_atTop (0 : ℝ))
    (fun x hx => div_nonneg (Nat.cast_nonneg _) hx.le)) hupper hlim

/-- **The memo's literal error predicate is impossible at power-saving scale.**
If `e x ≤ x` eventually, then `PrimeIdealTheoremError237 K e` fails: the
predicate would force `π_K(x)/x ≥ 1/2` eventually, contradicting
`π_K(x)/x → 0`. -/
theorem not_primeIdealTheoremError237_of_eventually_le
    (K : Type*) [Field K] [NumberField K] {e : ℝ → ℝ}
    (he : ∀ᶠ x : ℝ in atTop, e x ≤ x) :
    ¬ PrimeIdealTheoremError237 K e := by
  intro hE
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (hE (1 / 2) hhalf)
  have hsmall : ∀ᶠ x : ℝ in atTop,
      (primeIdealCount237 K x : ℝ) / x < 1 / 4 :=
    (tendsto_primeIdealCount237_div_atTop K).eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hbig : ∀ᶠ x : ℝ in atTop, X₁ ≤ x ∧ e x ≤ x
      ∧ (primeIdealCount237 K x : ℝ) / x < 1 / 4 ∧ 0 < x :=
    (Filter.eventually_ge_atTop X₁).and
      (he.and (hsmall.and (eventually_gt_atTop 0)))
  obtain ⟨x, hx1, hex, hxs, hxpos⟩ := hbig.exists
  have herr := hX₁ x hx1
  have habs := abs_le.mp herr
  have hratio : (1 : ℝ) / 2 ≤ (primeIdealCount237 K x : ℝ) / x := by
    rw [le_div_iff₀ hxpos]
    nlinarith [habs.1, hex]
  linarith

/-- **Refutation of the memo's target with the power-saving error
`e(x) = x·exp(−c√log x)`** (`c > 0`): since `e x ≤ x`, no number field can
satisfy `PrimeIdealTheoremError237 K e`.  This is why the memo's predicate
must be replaced by the `li`-main-term form `PrimeIdealTheoremErrorLi237`. -/
theorem not_primeIdealTheoremError237_powSaving
    (K : Type*) [Field K] [NumberField K] {c : ℝ} (hc : 0 < c) :
    ¬ PrimeIdealTheoremError237 K
      (fun x => x * Real.exp (-c * Real.sqrt (Real.log x))) := by
  apply not_primeIdealTheoremError237_of_eventually_le K
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hsqrt : 0 ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hexp : Real.exp (-c * Real.sqrt (Real.log x)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  nlinarith

/-! ## 7. The Perron formula and split-prime count at `M4` (unconditional) -/

/-- **Perron formula for `ψ_{M4}`** (unconditional per field): the `M4`
instance of `perron_corrected230_exists`. -/
theorem perron_M4_237 (ℓ : ℕ) (k : ℤ) {X : ℕ} {T : ℝ} (hX : 3 ≤ X) (hT : 2 ≤ T) :
    ∃ κ θ C : ℝ, θ < 1 ∧ 0 < κ ∧ 0 ≤ C ∧
      (∀ x : ℝ, 1 ≤ x →
        |(idealSummatory (M4 ℓ k) x) - κ * x| ≤ C * x ^ θ) ∧
      ‖(((psiK (M4 ℓ k) X - LambdaK (M4 ℓ k) X / 2 : ℝ)) : ℂ)
        - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ t in (-T)..T,
          perronIntegrandK230 (M4 ℓ k) κ X
            (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ (200 * (Module.finrank ℚ (M4 ℓ k) : ℝ))
            * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T) :=
  perron_corrected230_exists (K := M4 ℓ k) hX hT

/-- **Split-prime count at `M4`:** `#{p ≤ x split in M4}·[M4:ℚ] ≤ π_{M4}(x)`
(`card_splitPrimesLe_mul_finrank_le`, `Phase95SubfieldBridge`), re-expressed
through `primeIdealCount237`. -/
theorem splitPrimesLe_card_mul_finrank_le_primeIdealCount237
    (ℓ : ℕ) (k : ℤ) (x : ℝ) :
    (splitPrimesLe (M4 ℓ k) ⌊x⌋₊).card * Module.finrank ℚ (M4 ℓ k)
      ≤ primeIdealCount237 (M4 ℓ k) x :=
  card_splitPrimesLe_mul_finrank_le (K := M4 ℓ k) ⌊x⌋₊

/-! ## 8. `θ_K` coefficients and the exact Abel identity for `π_K`

`θ_K(N) = ψ¹_K(N) = ∑_{𝔭 : N𝔭 ≤ N} log N𝔭` is Phase 44's `psiK1`.  To run
Abel summation we exhibit it as the summatory function of a coefficient
sequence `thetaCoeffK237 K n = ∑_{𝔭 : N𝔭 = n} log n`: summing the coefficients
gives `θ_K` and weighting them by `1/log n` gives `π_K`.  Abel summation with
`f t = 1/log t` then yields the exact identity
`π_K(x) = θ_K(x)/log x + ∫_2^x θ_K(t)/(t log²t) dt`. -/

/-- The `θ_K` coefficient at `n`: `∑_{𝔭 : N𝔭 = n} log n`, i.e. the multiplicity
of the norm `n` among prime ideals times `log n`.  Summing over `n ≤ N` gives
`θ_K(N) = psiK1 K N` (`sum_Icc_thetaCoeffK237`), and weighting by `1/log n`
gives the prime-ideal count `π_K(N)` (`sum_Icc_mul_inv_log_thetaCoeffK237`). -/
noncomputable def thetaCoeffK237 (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ 𝔭 ∈ primeIdealsLe K n, if Ideal.absNorm 𝔭 = n then Real.log (n : ℝ) else 0

/-- No prime ideal has norm `0`, so the coefficient at `0` vanishes. -/
theorem thetaCoeffK237_zero (K : Type*) [Field K] [NumberField K] :
    thetaCoeffK237 K 0 = 0 := by
  unfold thetaCoeffK237
  have hempty : primeIdealsLe K 0 = ∅ := by
    apply Finset.subset_empty.mp
    intro 𝔭 h𝔭
    obtain ⟨hprime, hne, hnorm⟩ := (mem_primeIdealsLe K).mp h𝔭
    have h2 := absNorm_prime_ge_two K hprime hne
    omega
  rw [hempty, Finset.sum_empty]

/-- No prime ideal has norm `1`, so the coefficient at `1` vanishes. -/
theorem thetaCoeffK237_one (K : Type*) [Field K] [NumberField K] :
    thetaCoeffK237 K 1 = 0 := by
  unfold thetaCoeffK237
  have hempty : primeIdealsLe K 1 = ∅ := by
    apply Finset.subset_empty.mp
    intro 𝔭 h𝔭
    obtain ⟨hprime, hne, hnorm⟩ := (mem_primeIdealsLe K).mp h𝔭
    have h2 := absNorm_prime_ge_two K hprime hne
    omega
  rw [hempty, Finset.sum_empty]

/-- For `n ≤ N` the prime ideals of norm `n` are the same whether selected from
`primeIdealsLe K n` or from `primeIdealsLe K N`. -/
theorem filter_absNorm_eq_primeIdealsLe237 {K : Type*} [Field K] [NumberField K]
    {n N : ℕ} (hn : n ≤ N) :
    (primeIdealsLe K n).filter (fun 𝔭 => Ideal.absNorm 𝔭 = n) =
      (primeIdealsLe K N).filter (fun 𝔭 => Ideal.absNorm 𝔭 = n) := by
  ext 𝔭
  simp only [Finset.mem_filter, mem_primeIdealsLe]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨h1, h2, by omega⟩, h4⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨h1, h2, by omega⟩, h4⟩

/-- **`θ_K` as the summatory function of `thetaCoeffK237`:**
`∑_{n ≤ N} thetaCoeffK237 K n = psiK1 K N`. -/
theorem sum_Icc_thetaCoeffK237 (K : Type*) [Field K] [NumberField K] (N : ℕ) :
    ∑ n ∈ Finset.Icc 0 N, thetaCoeffK237 K n = psiK1 K N := by
  have hterm : ∀ n ∈ Finset.Icc 0 N,
      thetaCoeffK237 K n =
        ∑ 𝔭 ∈ primeIdealsLe K N,
          (if Ideal.absNorm 𝔭 = n then Real.log (n : ℝ) else 0) := by
    intro n hn
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    rw [thetaCoeffK237, ← Finset.sum_filter, filter_absNorm_eq_primeIdealsLe237 hnN,
      Finset.sum_filter]
  calc ∑ n ∈ Finset.Icc 0 N, thetaCoeffK237 K n
      = ∑ n ∈ Finset.Icc 0 N, ∑ 𝔭 ∈ primeIdealsLe K N,
          (if Ideal.absNorm 𝔭 = n then Real.log (n : ℝ) else 0) :=
        Finset.sum_congr rfl hterm
    _ = ∑ 𝔭 ∈ primeIdealsLe K N, ∑ n ∈ Finset.Icc 0 N,
          (if Ideal.absNorm 𝔭 = n then Real.log (n : ℝ) else 0) := Finset.sum_comm
    _ = ∑ 𝔭 ∈ primeIdealsLe K N, Real.log (Ideal.absNorm 𝔭) := by
        apply Finset.sum_congr rfl
        intro 𝔭 h𝔭
        obtain ⟨hprime, hne, hnorm⟩ := (mem_primeIdealsLe K).mp h𝔭
        have hN2 : 2 ≤ Ideal.absNorm 𝔭 := absNorm_prime_ge_two K hprime hne
        have hmem : Ideal.absNorm 𝔭 ∈ Finset.Icc 0 N :=
          Finset.mem_Icc.mpr ⟨by omega, hnorm⟩
        rw [Finset.sum_eq_single (Ideal.absNorm 𝔭)]
        · simp
        · intro m _ hne
          rw [if_neg (fun h => hne h.symm)]
        · intro hnot
          exact absurd hmem hnot
    _ = psiK1 K N := rfl

/-- **`π_K` from the coefficients:** `∑_{n ≤ N} (log n)⁻¹ · thetaCoeffK237 K n
= #(primeIdealsLe K N)`. -/
theorem sum_Icc_mul_inv_log_thetaCoeffK237 (K : Type*) [Field K] [NumberField K]
    (N : ℕ) :
    ∑ n ∈ Finset.Icc 0 N, (Real.log (n : ℝ))⁻¹ * thetaCoeffK237 K n
      = ((primeIdealsLe K N).card : ℝ) := by
  have hterm : ∀ n ∈ Finset.Icc 0 N,
      (Real.log (n : ℝ))⁻¹ * thetaCoeffK237 K n =
        ∑ 𝔭 ∈ primeIdealsLe K N, (if Ideal.absNorm 𝔭 = n then (1 : ℝ) else 0) := by
    intro n hn
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    rw [thetaCoeffK237, Finset.mul_sum]
    have hpt : ∀ i ∈ primeIdealsLe K n,
        (Real.log (n : ℝ))⁻¹ *
            (if Ideal.absNorm i = n then Real.log (n : ℝ) else 0)
          = if Ideal.absNorm i = n then (1 : ℝ) else 0 := by
      intro i hi
      by_cases h : Ideal.absNorm i = n
      · rw [if_pos h, if_pos h]
        obtain ⟨hprime, hne, -⟩ := (mem_primeIdealsLe K).mp hi
        have hN2 : 2 ≤ Ideal.absNorm i := absNorm_prime_ge_two K hprime hne
        have hlog : Real.log (n : ℝ) ≠ 0 := by
          rw [← h]
          apply Real.log_ne_zero_of_pos_of_ne_one
          · exact_mod_cast (by omega : 0 < Ideal.absNorm i)
          · exact_mod_cast (by omega : Ideal.absNorm i ≠ 1)
        exact inv_mul_cancel₀ hlog
      · rw [if_neg h, if_neg h, mul_zero]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter,
      filter_absNorm_eq_primeIdealsLe237 hnN, Finset.sum_filter]
  calc ∑ n ∈ Finset.Icc 0 N, (Real.log (n : ℝ))⁻¹ * thetaCoeffK237 K n
      = ∑ n ∈ Finset.Icc 0 N, ∑ 𝔭 ∈ primeIdealsLe K N,
          (if Ideal.absNorm 𝔭 = n then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl hterm
    _ = ∑ 𝔭 ∈ primeIdealsLe K N, ∑ n ∈ Finset.Icc 0 N,
          (if Ideal.absNorm 𝔭 = n then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ 𝔭 ∈ primeIdealsLe K N, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro 𝔭 h𝔭
        obtain ⟨hprime, hne, hnorm⟩ := (mem_primeIdealsLe K).mp h𝔭
        have hN2 : 2 ≤ Ideal.absNorm 𝔭 := absNorm_prime_ge_two K hprime hne
        have hmem : Ideal.absNorm 𝔭 ∈ Finset.Icc 0 N :=
          Finset.mem_Icc.mpr ⟨by omega, hnorm⟩
        rw [Finset.sum_eq_single (Ideal.absNorm 𝔭)]
        · simp
        · intro m _ hne
          rw [if_neg (fun h => hne h.symm)]
        · intro hnot
          exact absurd hmem hnot
    _ = ((primeIdealsLe K N).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ## 9. The exact Abel identity for `π_K` -/

/-- The Abel step function `t ↦ θ_K(t)/(t log² t)` is interval integrable on
`[2,b]`, from `locallyIntegrableOn_mul_sum_Icc` at the coefficient sequence
`thetaCoeffK237 K` and the sum identity `∑_{n ≤ ⌊t⌋} thetaCoeffK237 K n = θ_K(t)`. -/
theorem intervalIntegrable_thetaK237 (K : Type*) [Field K] [NumberField K]
    {b : ℝ} (hb : 2 ≤ b) :
    IntervalIntegrable
      (fun t : ℝ => psiK1 K ⌊t⌋₊ / (t * Real.log t ^ 2)) MeasureTheory.volume (2 : ℝ) b := by
  have hg : MeasureTheory.LocallyIntegrableOn
      (fun t : ℝ => 1 / (t * Real.log t ^ 2)) (Set.Ici (2 : ℝ)) := by
    apply ContinuousOn.locallyIntegrableOn
    · intro t ht
      have ht2 : (2 : ℝ) ≤ t := ht
      have htpos : (0 : ℝ) < t := by linarith
      have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith)
      have hden : t * Real.log t ^ 2 ≠ 0 :=
        mul_ne_zero htpos.ne' (pow_ne_zero _ hlog)
      exact ContinuousAt.continuousWithinAt <|
        ContinuousAt.div continuousAt_const
          (continuousAt_id.mul ((Real.continuousAt_log htpos.ne').pow 2)) hden
    · exact measurableSet_Ici
  have hloc := locallyIntegrableOn_mul_sum_Icc (c := thetaCoeffK237 K) (a := (2 : ℝ))
    (m := 0) (by norm_num) hg
  have hint' : MeasureTheory.IntegrableOn
      (fun t : ℝ => psiK1 K ⌊t⌋₊ / (t * Real.log t ^ 2))
      (Set.Icc (2 : ℝ) b) := by
    have hmem : Set.Icc (2 : ℝ) b ⊆ Set.Ici (2 : ℝ) := fun t ht => ht.1
    have h := hloc.integrableOn_compact_subset hmem isCompact_Icc
    refine h.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
    rw [sum_Icc_thetaCoeffK237]
    ring
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr hint'

/-- **Exact Abel identity for the prime-ideal count:** for `x ≥ 2`,
`π_K(x) = θ_K(x)/log x + ∫_2^x θ_K(t)/(t log² t) dt`, where
`θ_K(t) = psiK1 K ⌊t⌋₊ = ∑_{𝔭 : N𝔭 ≤ ⌊t⌋} log N𝔭`.

This is `sum_mul_eq_sub_integral_mul₁` (Mathlib Abel summation) applied to
`c n = thetaCoeffK237 K n` and `f t = 1/log t`, using
`∑_{n ≤ N} c n = θ_K(N)` and `∑_{n ≤ N} (log n)⁻¹ c n = π_K(N)`. -/
theorem primeIdealCount237_eq_theta_div_log_add_integral237
    (K : Type*) [Field K] [NumberField K] {b : ℝ} (hb : 2 ≤ b) :
    (primeIdealCount237 K b : ℝ)
      = psiK1 K ⌊b⌋₊ / Real.log b
        + ∫ t in (2 : ℝ)..b, psiK1 K ⌊t⌋₊ / (t * Real.log t ^ 2) := by
  set c : ℕ → ℝ := thetaCoeffK237 K with hcdef
  set f : ℝ → ℝ := fun t => (Real.log t)⁻¹ with hfdef
  have hc0 : c 0 = 0 := thetaCoeffK237_zero K
  have hc1 : c 1 = 0 := thetaCoeffK237_one K
  have hderiv_pt : ∀ t ∈ Set.Icc (2 : ℝ) b,
      deriv f t = -t⁻¹ / (Real.log t) ^ 2 := by
    intro t ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    rw [hfdef]
    exact ((Real.hasDerivAt_log htpos.ne').inv hlog).deriv
  have hf_diff : ∀ t ∈ Set.Icc (2 : ℝ) b, DifferentiableAt ℝ f t := by
    intro t ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    rw [hfdef]
    exact DifferentiableAt.inv (Real.differentiableAt_log htpos.ne') hlog
  have hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc (2 : ℝ) b) := by
    have hcont : ContinuousOn (fun t => -t⁻¹ / (Real.log t) ^ 2) (Set.Icc (2 : ℝ) b) := by
      intro t ht
      have htpos : (0 : ℝ) < t := by linarith [ht.1]
      have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
      have hlog2 : (Real.log t) ^ 2 ≠ 0 := pow_ne_zero _ hlog
      exact ContinuousAt.continuousWithinAt <|
        (ContinuousAt.div ((continuousAt_id.inv₀ htpos.ne').neg)
          ((Real.continuousAt_log htpos.ne').pow 2) hlog2)
    refine (hcont.integrableOn_Icc).congr_fun ?_ measurableSet_Icc
    intro t ht
    exact (hderiv_pt t ht).symm
  have habel := sum_mul_eq_sub_integral_mul₁ (c := c) (f := f) hc0 hc1 b hf_diff hf_int
  have hLHS : (∑ k ∈ Finset.Icc 0 ⌊b⌋₊, f k * c k)
      = ((primeIdealsLe K ⌊b⌋₊).card : ℝ) := by
    simpa [hfdef, hcdef] using sum_Icc_mul_inv_log_thetaCoeffK237 K ⌊b⌋₊
  have hsum : (∑ k ∈ Finset.Icc 0 ⌊b⌋₊, c k) = psiK1 K ⌊b⌋₊ := by
    simpa [hcdef] using sum_Icc_thetaCoeffK237 K ⌊b⌋₊
  have hint_eq : (∫ t in Set.Ioc (2 : ℝ) b,
        deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
      = -∫ t in (2 : ℝ)..b, psiK1 K ⌊t⌋₊ / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_of_le hb]
    rw [show (∫ t in (2 : ℝ)..b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
        = ∫ t in (2 : ℝ)..b, -(psiK1 K ⌊t⌋₊ / (t * Real.log t ^ 2)) from by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hb] at ht
      have htpos : (0 : ℝ) < t := by linarith [ht.1]
      have hlog : Real.log t ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
      show deriv f t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
        = -(psiK1 K ⌊t⌋₊ / (t * Real.log t ^ 2))
      rw [hderiv_pt t ht, sum_Icc_thetaCoeffK237]
      field_simp]
    rw [intervalIntegral.integral_neg]
  rw [hLHS, hsum, hint_eq] at habel
  have hpc : (primeIdealCount237 K b : ℝ) = ((primeIdealsLe K ⌊b⌋₊).card : ℝ) := rfl
  rw [hpc, habel]
  have hmul : (Real.log b)⁻¹ * psiK1 K ⌊b⌋₊ = psiK1 K ⌊b⌋₊ / Real.log b := by ring
  rw [hmul]
  ring

/-! ## 10. The `θ_K` rate from the `ψ_K` rate -/

/-- `(log X)^n ≤ ε'·√X` eventually for `X : ℕ`, any fixed `n ≥ 1`, `ε' > 0`
(via `isLittleO_log_rpow_atTop` at exponent `1/(2n)`). -/
theorem eventually_log_pow_le_sqrt237 {n : ℕ} (hn : 0 < n) {ε' : ℝ}
    (hε' : 0 < ε') :
    ∃ X₂ : ℕ, ∀ X ≥ X₂, (1 : ℝ) ≤ Real.log (X : ℝ) ∧
      (Real.log (X : ℝ)) ^ n ≤ ε' * Real.sqrt (X : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ho : (fun x : ℝ => (Real.log x) ^ n) =o[Filter.atTop]
      (fun x => Real.sqrt x) := by
    have h := (isLittleO_log_rpow_atTop
      (show (0 : ℝ) < 1 / (2 * (n : ℝ)) by positivity)).pow (n := n) hn
    refine h.congr' Filter.EventuallyEq.rfl
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun x hx => ?_)
    show (x ^ (1 / (2 * (n : ℝ)) : ℝ)) ^ n = Real.sqrt x
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Real.sqrt_eq_rpow]
    congr 1
    field_simp
  have hboundℕ : ∀ᶠ X : ℕ in Filter.atTop,
      ‖(Real.log (X : ℝ)) ^ n‖ ≤ ε' * ‖Real.sqrt (X : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually (ho.bound hε')
  have hev := hboundℕ.and ((Filter.eventually_ge_atTop 3).mono fun X hX =>
    one_le_log_of_three_le hX)
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp hev
  refine ⟨X₂, fun X hX => ?_⟩
  obtain ⟨hb, hlog1⟩ := hX₂ X hX
  refine ⟨hlog1, ?_⟩
  have hlognn : (0 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlognn n),
    abs_of_nonneg (Real.sqrt_nonneg _)] at hb
  exact hb

/-- `log₂ X ≤ log X / log 2` for `X ≥ 1`, from `2^(log₂ X) ≤ X`. -/
theorem natLog_two_cast_le237 {X : ℕ} (hX : 1 ≤ X) :
    (Nat.log 2 X : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := by
  have hpow : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega)
  have h1 : Real.log ((2 : ℝ) ^ Nat.log 2 X) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [Real.log_pow] at h1
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ h2]
  linarith

/-- **`θ_K` rate from the `ψ_K` rate:** if `|ψ_K(X) − X| ≤ C·X/log²X` for all
`X ≥ X₀`, then `|θ_K(X) − X| ≤ C₁·X/log²X` eventually, with
`C₁ = C + (1+C)/log 2`.  The loss is the prime-power correction
`ψ_K − θ_K ≤ log₂X · ψ_K(√X)` (Phase 44 `psiK_le_psiK1_add`). -/
theorem psiK1_rate237_of_psiK_rate (K : Type*) [Field K] [NumberField K]
    {C : ℝ} (hC : 0 ≤ C) {X₀ : ℕ}
    (hψ : ∀ X ≥ X₀, |psiK K X - (X : ℝ)|
      ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ X₁ : ℕ, ∀ X ≥ X₁,
      |psiK1 K X - (X : ℝ)| ≤ C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨X₂, hX₂⟩ := eventually_log_pow_le_sqrt237 (n := 3) (by norm_num) (ε' := 1) one_pos
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C + (1 + C) / Real.log 2, ?_, max (max (X₀ * X₀) X₀) (max X₂ 9), fun X hX => ?_⟩
  · have h1 : 0 ≤ (1 + C) / Real.log 2 := div_nonneg (by linarith) hlog2.le
    linarith
  have h1 : max (X₀ * X₀) X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX₀sq : X₀ * X₀ ≤ X := le_trans (le_max_left _ _) h1
  have hX₀ : X₀ ≤ X := le_trans (le_max_right _ _) h1
  have h2 : max X₂ 9 ≤ X := le_trans (le_max_right _ _) hX
  have hX₂' : X₂ ≤ X := le_trans (le_max_left _ _) h2
  have hX9 : 9 ≤ X := le_trans (le_max_right _ _) h2
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := (hX₂ X hX₂').1
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hlog3 : (Real.log (X : ℝ)) ^ 3 ≤ Real.sqrt (X : ℝ) := by
    have := (hX₂ X hX₂').2
    simpa using this
  have hψX := hψ X hX₀
  have hupper : psiK1 K X - (X : ℝ) ≤ C * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have hle : psiK1 K X ≤ psiK K X := psiK1_le_psiK K X
    have h := (abs_le.mp hψX).2
    rw [mul_div_assoc] at h
    linarith
  have hsqrt_ge : X₀ ≤ Nat.sqrt X :=
    Nat.le_sqrt'.mpr (by rw [Nat.pow_two]; exact hX₀sq)
  have hsqrt3 : 3 ≤ Nat.sqrt X := Nat.le_sqrt'.mpr (by omega)
  have hlogsqrt1 : (1 : ℝ) ≤ Real.log (Nat.sqrt X : ℝ) := one_le_log_of_three_le hsqrt3
  have hψsqrt := hψ (Nat.sqrt X) hsqrt_ge
  have hψsqrt_le : psiK K (Nat.sqrt X) ≤ (1 + C) * Real.sqrt (X : ℝ) := by
    have hs0 : (0 : ℝ) ≤ (Nat.sqrt X : ℝ) := by positivity
    have hlogsqrt_sq : (1 : ℝ) ≤ (Real.log (Nat.sqrt X : ℝ)) ^ 2 := by nlinarith
    have hCs : 0 ≤ C * (Nat.sqrt X : ℝ) := mul_nonneg hC hs0
    have hlogpos' : (0 : ℝ) < Real.log (Nat.sqrt X : ℝ) := by linarith
    have hle' : (Nat.sqrt X : ℝ) / (Real.log (Nat.sqrt X : ℝ)) ^ 2
        ≤ (Nat.sqrt X : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hle : C * ((Nat.sqrt X : ℝ) / (Real.log (Nat.sqrt X : ℝ)) ^ 2)
        ≤ C * (Nat.sqrt X : ℝ) := mul_le_mul_of_nonneg_left hle' hC
    have hψs := (abs_le.mp hψsqrt).2
    rw [mul_div_assoc] at hψs
    have h1 : psiK K (Nat.sqrt X) ≤ (Nat.sqrt X : ℝ) + C * (Nat.sqrt X : ℝ) := by
      linarith
    have h2 : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := Real.nat_sqrt_le_real_sqrt
    nlinarith
  have hlog2X : (Nat.log 2 X : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 :=
    natLog_two_cast_le237 (by omega)
  have hcorr : psiK K X - psiK1 K X ≤ (Nat.log 2 X : ℝ) * psiK K (Nat.sqrt X) := by
    have := psiK_le_psiK1_add K X
    linarith
  have hcorr_le : (Nat.log 2 X : ℝ) * psiK K (Nat.sqrt X)
      ≤ ((1 + C) / Real.log 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have hψ0 : 0 ≤ psiK K (Nat.sqrt X) := by
      rw [psiK_eq_sum_LambdaK]
      exact Finset.sum_nonneg fun n _ => LambdaK_nonneg K n
    have hstep1 : (Nat.log 2 X : ℝ) * psiK K (Nat.sqrt X)
        ≤ (Real.log (X : ℝ) / Real.log 2) * ((1 + C) * Real.sqrt (X : ℝ)) := by
      apply mul_le_mul hlog2X hψsqrt_le
      · exact hψ0
      · exact div_nonneg hlogpos.le hlog2.le
    have hkey : Real.log (X : ℝ) * Real.sqrt (X : ℝ)
        ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := by
        rw [← pow_two]
        exact Real.sq_sqrt hXpos.le
      have hs0 : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
      have hmul : (Real.log (X : ℝ)) ^ 3 * Real.sqrt (X : ℝ)
          ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
        mul_le_mul_of_nonneg_right hlog3 hs0
      rw [hsq] at hmul
      nlinarith [hmul]
    calc (Nat.log 2 X : ℝ) * psiK K (Nat.sqrt X)
        ≤ (Real.log (X : ℝ) / Real.log 2) * ((1 + C) * Real.sqrt (X : ℝ)) := hstep1
      _ = ((1 + C) / Real.log 2) * (Real.log (X : ℝ) * Real.sqrt (X : ℝ)) := by
          ring
      _ ≤ ((1 + C) / Real.log 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
          apply mul_le_mul_of_nonneg_left hkey
          positivity
  have hlower : (X : ℝ) - psiK1 K X
      ≤ (C + (1 + C) / Real.log 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have h1 : (X : ℝ) - psiK1 K X = ((X : ℝ) - psiK K X) + (psiK K X - psiK1 K X) := by
      ring
    have h2 : (X : ℝ) - psiK K X ≤ C * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      have h := (abs_le.mp hψX).1
      rw [mul_div_assoc] at h
      linarith
    have h3 : psiK K X - psiK1 K X
        ≤ ((1 + C) / Real.log 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
      le_trans hcorr hcorr_le
    have h4 : (C + (1 + C) / Real.log 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
        = C * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
          + ((1 + C) / Real.log 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      ring
    linarith
  rw [mul_div_assoc]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [hlower]
  · have hnn : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by positivity
    have hCC : C ≤ C + (1 + C) / Real.log 2 := by
      have hpos : 0 ≤ (1 + C) / Real.log 2 := div_nonneg (by linarith) hlog2.le
      linarith
    have hm := mul_le_mul_of_nonneg_right hCC hnn
    linarith [hupper]

/-! ## 11. The `θ_K` rate at real arguments -/

/-- `(log t)^2 ≤ t` eventually for real `t` (from `log^n = o(id)`). -/
theorem eventually_log_sq_le_self237 :
    ∀ᶠ t : ℝ in Filter.atTop, (Real.log t) ^ 2 ≤ t := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with t ht ht1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq,
    abs_of_nonneg (pow_nonneg (Real.log_nonneg ht1) 2),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ t), one_mul] at ht
  exact ht

/-- **`θ_K` rate at real arguments:** from `|θ_K(X) − X| ≤ C₁·X/log²X` for
`X ≥ X₁`, one gets `|θ_K(⌊t⌋) − t| ≤ (4C₁+1)·t/log²t` eventually.  The factor
`4` is `log⌊t⌋ ≥ log(t/2) ≥ (log t)/2` for `t ≥ 4`; the `+1` is `|⌊t⌋ − t| ≤ 1`
absorbed against `t/log²t ≥ 1`. -/
theorem psiK1_floor_rate237 (K : Type*) [Field K] [NumberField K]
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) {X₁ : ℕ}
    (hθ : ∀ X ≥ X₁, |psiK1 K X - (X : ℝ)| ≤ C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T,
      |psiK1 K ⌊t⌋₊ - t| ≤ C₂ * t / (Real.log t) ^ 2 := by
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp eventually_log_sq_le_self237
  refine ⟨4 * C₁ + 1, by positivity, max (max ((X₁ : ℝ) + 1) 16) (max T₀ 4),
    by positivity, fun t ht => ?_⟩
  have h1 : max ((X₁ : ℝ) + 1) 16 ≤ t := le_trans (le_max_left _ _) ht
  have hX₁t' : (X₁ : ℝ) + 1 ≤ t := le_trans (le_max_left _ _) h1
  have ht16 : (16 : ℝ) ≤ t := le_trans (le_max_right _ _) h1
  have h2 : max T₀ 4 ≤ t := le_trans (le_max_right _ _) ht
  have htT₀ : T₀ ≤ t := le_trans (le_max_left _ _) h2
  have ht4 : (4 : ℝ) ≤ t := le_trans (le_max_right _ _) h2
  have htpos : (0 : ℝ) < t := by linarith
  have hX₁t : X₁ ≤ ⌊t⌋₊ := (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ t)).mpr (by linarith)
  have hθf := hθ ⌊t⌋₊ hX₁t
  have hfloor_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hfloor_lt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  have hhalf : t / 2 ≤ (⌊t⌋₊ : ℝ) := by linarith
  have hlog_half : Real.log (t / 2) ≤ Real.log (⌊t⌋₊ : ℝ) :=
    Real.log_le_log (by linarith) hhalf
  have hlog_div : Real.log (t / 2) = Real.log t - Real.log 2 := by
    rw [Real.log_div (by linarith) (by norm_num)]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlogt_ge : 2 * Real.log 2 ≤ Real.log t := by
    rw [← hlog4]
    exact Real.log_le_log (by norm_num) ht4
  have hlog_floor : Real.log t / 2 ≤ Real.log (⌊t⌋₊ : ℝ) := by
    rw [hlog_div] at hlog_half
    linarith
  have hlogpos : (0 : ℝ) < Real.log t := by
    have h := Real.log_pos (by linarith : (1 : ℝ) < t)
    linarith
  have hlogfloorpos : (0 : ℝ) < Real.log (⌊t⌋₊ : ℝ) := by linarith
  have hratio : (⌊t⌋₊ : ℝ) / (Real.log (⌊t⌋₊ : ℝ)) ^ 2
      ≤ 4 * (t / (Real.log t) ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    have hl2 : (Real.log t) ^ 2 ≤ 4 * (Real.log (⌊t⌋₊ : ℝ)) ^ 2 := by nlinarith
    have hstep : t ≤ 4 * (t / (Real.log t) ^ 2) * (Real.log (⌊t⌋₊ : ℝ)) ^ 2 := by
      have hcoef : (1 : ℝ) ≤ 4 * ((Real.log (⌊t⌋₊ : ℝ)) ^ 2 / (Real.log t) ^ 2) := by
        rw [show (4 : ℝ) * ((Real.log (⌊t⌋₊ : ℝ)) ^ 2 / (Real.log t) ^ 2)
          = 4 * (Real.log (⌊t⌋₊ : ℝ)) ^ 2 / (Real.log t) ^ 2 by ring]
        rw [le_div_iff₀ (by positivity)]
        linarith
      calc t = t * 1 := (mul_one t).symm
        _ ≤ t * (4 * ((Real.log (⌊t⌋₊ : ℝ)) ^ 2 / (Real.log t) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcoef (by linarith)
        _ = 4 * (t / (Real.log t) ^ 2) * (Real.log (⌊t⌋₊ : ℝ)) ^ 2 := by ring
    linarith
  have hfloor_abs : |(⌊t⌋₊ : ℝ) - t| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hmain : |psiK1 K ⌊t⌋₊ - (⌊t⌋₊ : ℝ)|
      ≤ C₁ * ((⌊t⌋₊ : ℝ) / (Real.log (⌊t⌋₊ : ℝ)) ^ 2) := by
    rw [mul_div_assoc] at hθf
    exact hθf
  have hC₁ratio : C₁ * ((⌊t⌋₊ : ℝ) / (Real.log (⌊t⌋₊ : ℝ)) ^ 2)
      ≤ C₁ * (4 * (t / (Real.log t) ^ 2)) := mul_le_mul_of_nonneg_left hratio hC₁
  have h1le : (1 : ℝ) ≤ t / (Real.log t) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    simpa using hT₀ t htT₀
  have htdiv0 : (0 : ℝ) ≤ t / (Real.log t) ^ 2 := by positivity
  have htri := abs_add_le ((psiK1 K ⌊t⌋₊) - (⌊t⌋₊ : ℝ)) ((⌊t⌋₊ : ℝ) - t)
  have heq : psiK1 K ⌊t⌋₊ - t
      = (psiK1 K ⌊t⌋₊ - (⌊t⌋₊ : ℝ)) + ((⌊t⌋₊ : ℝ) - t) := by ring
  rw [mul_div_assoc]
  rw [heq]
  nlinarith [htri, hmain, hC₁ratio, hfloor_abs, h1le, htdiv0]

/-! ## 12. `li` and the `ψ → π` conversion with error -/

/-- **Integration by parts for `li`:** for `x ≥ 2`,
`∫_2^x dt/log t = x/log x − 2/log 2 + ∫_2^x dt/log²t`, since
`d/dt (t/log t) = 1/log t − 1/log²t`. -/
theorem integral_log_inv_eq237 {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / Real.log t
      = x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun t => t / Real.log t) (1 / Real.log t - 1 / (Real.log t) ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    have h := (hasDerivAt_id t).div (Real.hasDerivAt_log htpos.ne') hlog
    simp only [id_eq] at h
    have hval : (1 * Real.log t - t * t⁻¹) / Real.log t ^ 2
        = 1 / Real.log t - 1 / (Real.log t) ^ 2 := by
      have htinv : t * t⁻¹ = 1 := mul_inv_cancel₀ htpos.ne'
      rw [htinv]
      field_simp
    rw [hval] at h
    exact h
  have hint1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    intro t ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    exact ContinuousAt.continuousWithinAt <|
      ContinuousAt.div continuousAt_const (Real.continuousAt_log htpos.ne') hlog
  have hint2 : IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 2) MeasureTheory.volume 2 x :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)
  have hint : IntervalIntegrable
      (fun t : ℝ => 1 / Real.log t - 1 / (Real.log t) ^ 2) MeasureTheory.volume 2 x :=
    hint1.sub hint2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_sub hint1 hint2] at h
  linarith [h]

/-- The Abel deviation `(θ_K(t) − t)/(t log²t)` is locally integrable on `[2,∞)`,
as a difference of the locally integrable Abel step `θ_K(t)/(t log²t)` and
`t/(t log²t) = 1/log²t`. -/
theorem locallyIntegrableOn_abelDev237 (K : Type*) [Field K] [NumberField K] :
    MeasureTheory.LocallyIntegrableOn
      (fun t : ℝ => (psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2)) (Set.Ici (2 : ℝ)) := by
  have hg : MeasureTheory.LocallyIntegrableOn
      (fun t : ℝ => 1 / (t * Real.log t ^ 2)) (Set.Ici (2 : ℝ)) := by
    apply ContinuousOn.locallyIntegrableOn
    · intro t ht
      have ht2 : (2 : ℝ) ≤ t := ht
      have htpos : (0 : ℝ) < t := by linarith
      have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith)
      have hden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero htpos.ne' (pow_ne_zero _ hlog)
      exact ContinuousAt.continuousWithinAt <|
        ContinuousAt.div continuousAt_const
          (continuousAt_id.mul ((Real.continuousAt_log htpos.ne').pow 2)) hden
    · exact measurableSet_Ici
  have h1 := locallyIntegrableOn_mul_sum_Icc (c := thetaCoeffK237 K) (a := (2 : ℝ))
    (m := 0) (by norm_num) hg
  have h1' : MeasureTheory.LocallyIntegrableOn
      (fun t : ℝ => psiK1 K ⌊t⌋₊ / (t * Real.log t ^ 2)) (Set.Ici (2 : ℝ)) := by
    refine MeasureTheory.LocallyIntegrableOn.congr ?_ h1
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    rw [sum_Icc_thetaCoeffK237]
    ring
  have h2 : MeasureTheory.LocallyIntegrableOn
      (fun t : ℝ => t / (t * Real.log t ^ 2)) (Set.Ici (2 : ℝ)) := by
    have hg2 : MeasureTheory.LocallyIntegrableOn
        (fun t : ℝ => 1 / Real.log t ^ 2) (Set.Ici (2 : ℝ)) := by
      apply ContinuousOn.locallyIntegrableOn
      · intro t ht
        have ht2 : (2 : ℝ) ≤ t := ht
        have htpos : (0 : ℝ) < t := by linarith
        have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith)
        have hden : (Real.log t) ^ 2 ≠ 0 := pow_ne_zero _ hlog
        exact ContinuousAt.continuousWithinAt <|
          ContinuousAt.div continuousAt_const ((Real.continuousAt_log htpos.ne').pow 2) hden
      · exact measurableSet_Ici
    refine MeasureTheory.LocallyIntegrableOn.congr ?_ hg2
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    have ht2 : (2 : ℝ) ≤ t := ht
    have htpos : (0 : ℝ) < t := by linarith
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith)
    field_simp
  have h3 := h1'.sub h2
  refine MeasureTheory.LocallyIntegrableOn.congr ?_ h3
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
  have ht2 : (2 : ℝ) ≤ t := ht
  have htpos : (0 : ℝ) < t := by linarith
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith)
  show psiK1 K ⌊t⌋₊ / (t * Real.log t ^ 2) - t / (t * Real.log t ^ 2)
      = (psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2)
  field_simp

/-- The Abel deviation is interval integrable on any `[a,b] ⊆ [2,∞)`. -/
theorem intervalIntegrable_abelDev237 (K : Type*) [Field K] [NumberField K]
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2))
      MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact (locallyIntegrableOn_abelDev237 K).integrableOn_compact_subset
    (fun t ht => ha.trans ht.1) isCompact_Icc

/-- **Integral comparison:** for `3 ≤ B ≤ x`,
`∫_B^x dt/log⁴t ≤ (1/log²B)·∫_B^x dt/log²t`. -/
theorem integral_one_div_log_pow_four_le237 {B x : ℝ} (hB : 3 ≤ B) (hBx : B ≤ x) :
    ∫ t in B..x, 1 / (Real.log t) ^ 4
      ≤ (1 / (Real.log B) ^ 2) * ∫ t in B..x, 1 / (Real.log t) ^ 2 := by
  have hlogB : 0 < Real.log B := Real.log_pos (by linarith)
  have hf : IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 4)
      MeasureTheory.volume B x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hBx]
    intro t ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    have hden : (Real.log t) ^ 4 ≠ 0 := pow_ne_zero _ hlog
    exact ContinuousAt.continuousWithinAt <|
      ContinuousAt.div continuousAt_const ((Real.continuousAt_log htpos.ne').pow 4) hden
  have hg : IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 2)
      MeasureTheory.volume B x :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by linarith) (by linarith)
  have hmono := intervalIntegral.integral_mono_on hBx hf
    (hg.const_mul (1 / (Real.log B) ^ 2)) (fun t ht => ?_)
  · rwa [intervalIntegral.integral_const_mul] at hmono
  · have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlogt : Real.log B ≤ Real.log t := Real.log_le_log (by linarith) ht.1
    have hlogtpos : 0 < Real.log t := lt_of_lt_of_le hlogB hlogt
    have h1 : 1 / (Real.log t) ^ 2 ≤ 1 / (Real.log B) ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ hlogB.le hlogt 2
    have h2 : 0 ≤ 1 / (Real.log t) ^ 2 := by positivity
    have h3 : 1 / (Real.log t) ^ 4 = 1 / (Real.log t) ^ 2 * (1 / (Real.log t) ^ 2) := by
      ring
    rw [h3]
    exact mul_le_mul_of_nonneg_right h1 h2

/-- **Tail integral bound:** for `2 ≤ B ≤ x` and a `Big-O` constant `D` for
`∫_2^x dt/log²t`, the tail `∫_B^x dt/log²t` is `≤ D·x/log²x` (monotonicity of the
integral in the lower endpoint plus nonnegativity on `[2,B]`). -/
theorem integral_one_div_log_sq_tail_le237 {B x D : ℝ} (hB : 2 ≤ B) (hBx : B ≤ x)
    (hD : ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2 ≤ D * (x / (Real.log x) ^ 2)) :
    ∫ t in B..x, 1 / (Real.log t) ^ 2 ≤ D * (x / (Real.log x) ^ 2) := by
  have h2B : IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 2)
      MeasureTheory.volume 2 B :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)
  have hBx' : IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 2)
      MeasureTheory.volume B x :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by linarith) (by linarith)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h2B hBx'
  have hnonneg : 0 ≤ ∫ t in (2 : ℝ)..B, 1 / (Real.log t) ^ 2 :=
    intervalIntegral.integral_nonneg hB fun t ht => by
      have h1 : (1 : ℝ) < t := by linarith [ht.1]
      have := Real.log_pos h1
      positivity
  linarith

/-- **`ψ → π` conversion with error (general number field):** if
`|ψ_K(X) − X| ≤ C·X/log²X` for all `X ≥ X₀`, then
`|π_K(x) − li(x)| ≤ ε·x/log²x` eventually for every `ε > 0`.

Proof: the exact Abel identity, `θ_K` rate from the `ψ_K` rate, the `li`
integration by parts, and the bound `∫ dt/log⁴t` by comparison with `∫ dt/log²t`
on a sufficiently far-out interval. -/
theorem primeIdealTheoremErrorLi237_of_psiRate (K : Type*) [Field K] [NumberField K]
    {C : ℝ} (hC : 0 ≤ C) {X₀ : ℕ}
    (hψ : ∀ X ≥ X₀, |psiK K X - (X : ℝ)|
      ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) :
    PrimeIdealTheoremErrorLi237 K (fun x => x / (Real.log x) ^ 2) := by
  intro ε hε
  obtain ⟨C₁, hC₁, X₁, hθ⟩ := psiK1_rate237_of_psiK_rate K hC hψ
  obtain ⟨C₂, hC₂, T, hTpos, hθ'⟩ := psiK1_floor_rate237 K hC₁ hθ
  -- Big-O constant for the integral of `1/log²t`
  have hD₀ := Chebyshev.integral_one_div_log_sq_isBigO
  rw [Asymptotics.isBigO_iff] at hD₀
  obtain ⟨D₀, hD₀⟩ := hD₀
  obtain ⟨XD, hXD⟩ := Filter.eventually_atTop.mp hD₀
  set D : ℝ := max D₀ 1 with hDdef
  have hDpos : 0 < D := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hDle : D₀ ≤ D := le_max_left _ _
  set A : ℝ := max T 3 with hAdef
  have hA3 : 3 ≤ A := le_max_right _ _
  have hAT : T ≤ A := le_max_left _ _
  set c : ℝ := ε / (4 * (C₂ + 1)) with hcdef
  have hcpos : 0 < c := by rw [hcdef]; positivity
  have hCc : C₂ * c ≤ ε / 4 := by
    rw [hcdef]
    have h1 : C₂ * (ε / (4 * (C₂ + 1))) = ε / 4 * (C₂ / (C₂ + 1)) := by
      field_simp
    rw [h1]
    have h2 : C₂ / (C₂ + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    calc ε / 4 * (C₂ / (C₂ + 1)) ≤ ε / 4 * 1 := by
          apply mul_le_mul_of_nonneg_left h2
          linarith
      _ = ε / 4 := by ring
  set B : ℝ := max (max A (max XD 256)) (Real.exp (Real.sqrt (D / c))) with hBdef
  have hBA : A ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  have hBXD : XD ≤ B :=
    le_trans (le_max_left XD 256)
      (le_trans (le_max_right A (max XD 256)) (le_max_left _ _))
  have hB256 : 256 ≤ B :=
    le_trans (le_max_right XD 256)
      (le_trans (le_max_right A (max XD 256)) (le_max_left _ _))
  have hBexp : Real.exp (Real.sqrt (D / c)) ≤ B := le_max_right _ _
  have hB3 : 3 ≤ B := by linarith
  have hB4 : 4 ≤ B := by linarith
  have hB2 : 2 ≤ B := by linarith
  have hBpos : 0 < B := by linarith
  have hlogB_ge : Real.sqrt (D / c) ≤ Real.log B := by
    have h1 : Real.log (Real.exp (Real.sqrt (D / c))) ≤ Real.log B :=
      Real.log_le_log (Real.exp_pos _) hBexp
    rwa [Real.log_exp] at h1
  have hlogBpos : 0 < Real.log B := by
    have : 0 < Real.sqrt (D / c) := Real.sqrt_pos.mpr (div_pos hDpos hcpos)
    linarith
  have hlogBsq : D ≤ c * (Real.log B) ^ 2 := by
    have h1 : D / c ≤ (Real.log B) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlogB_ge 2
      rwa [Real.sq_sqrt (div_nonneg hDpos.le hcpos.le)] at this
    rw [div_le_iff₀ hcpos] at h1
    linarith
  have hDc : D / (Real.log B) ^ 2 ≤ c := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- `K₀ := ∫_2^B |g|`
  set K₀ : ℝ := ∫ t in (2 : ℝ)..B,
    |(psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2)| with hK₀def
  have hK₀0 : 0 ≤ K₀ := by
    rw [hK₀def]
    exact intervalIntegral.integral_nonneg (by linarith) fun t _ => abs_nonneg _
  set M : ℝ := 2 / Real.log 2 + K₀ with hMdef
  have hM0 : 0 ≤ M := by
    rw [hMdef]
    have : 0 < 2 / Real.log 2 := by positivity
    linarith
  -- eventually `M ≤ (ε/2)·x/log²x`
  have hlittle : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ 2 ≤ (ε / (2 * (M + 1))) * x := by
    have hc3 : 0 < ε / (2 * (M + 1)) := by positivity
    have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound hc3
    filter_upwards [h, Filter.eventually_ge_atTop (0 : ℝ)] with x hx hx0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq,
      abs_of_nonneg (sq_nonneg (Real.log x)),
      abs_of_nonneg hx0] at hx
    exact hx
  obtain ⟨X₃, hX₃⟩ := Filter.eventually_atTop.mp hlittle
  have hlog_ev : ∀ᶠ x : ℝ in atTop, (4 * C₂ + 1) / ε ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [Filter.eventually_ge_atTop B, Filter.eventually_ge_atTop X₃, hlog_ev]
    with x hxB hxX₃ hxLog
  have hMbound : M ≤ ε / 2 * (x / (Real.log x) ^ 2) := by
    have hlog2x : (Real.log x) ^ 2 ≤ (ε / (2 * (M + 1))) * x := hX₃ x hxX₃
    have hlogxpos : 0 < Real.log x := by
      have h1 : 0 < (4 * C₂ + 1) / ε := by positivity
      linarith
    have hlog2pos : 0 < (Real.log x) ^ 2 := pow_pos hlogxpos 2
    have hkey : M * (Real.log x) ^ 2 ≤ (ε / 2) * x := by
      have h1 : M * (Real.log x) ^ 2 ≤ M * ((ε / (2 * (M + 1))) * x) :=
        mul_le_mul_of_nonneg_left hlog2x hM0
      have h2 : M * ((ε / (2 * (M + 1))) * x) = (M / (M + 1)) * (ε / 2) * x := by
        field_simp
      have h3 : M / (M + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have hx0 : (0 : ℝ) ≤ x := by linarith
      have hε0 : (0 : ℝ) ≤ ε / 2 := by linarith
      calc M * (Real.log x) ^ 2 ≤ (M / (M + 1)) * (ε / 2) * x := by
            rw [← h2]; exact h1
        _ ≤ 1 * (ε / 2) * x := by
            have hstep : M / (M + 1) * (ε / 2) ≤ 1 * (ε / 2) :=
              mul_le_mul_of_nonneg_right h3 hε0
            exact mul_le_mul_of_nonneg_right hstep hx0
        _ = (ε / 2) * x := by ring
    calc M = M * (Real.log x) ^ 2 / (Real.log x) ^ 2 := by
          field_simp [hlog2pos.ne']
      _ ≤ ((ε / 2) * x) / (Real.log x) ^ 2 :=
          div_le_div_of_nonneg_right hkey hlog2pos.le
      _ = ε / 2 * (x / (Real.log x) ^ 2) := by ring
  have hxT : T ≤ x := le_trans hAT (le_trans hBA hxB)
  have hxXD : XD ≤ x := le_trans hBXD hxB
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hx4 : (4 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx1 : (1 : ℝ) ≤ Real.log x := by
    have h1 : (1 : ℝ) ≤ Real.log 4 :=
      (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [Real.exp_one_lt_three])
    exact h1.trans (Real.log_le_log (by norm_num) hx4)
  have hlogxpos : (0 : ℝ) < Real.log x := by linarith
  -- Big-O bound for `∫_2^x 1/log²t`
  have hDx : ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2 ≤ D * (x / (Real.log x) ^ 2) := by
    have h := hXD x hxXD
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (intervalIntegral.integral_nonneg hx2 fun t ht => by
        have h1 : (1 : ℝ) < t := by linarith [ht.1]
        have := Real.log_pos h1
        positivity),
      abs_of_nonneg (by positivity : 0 ≤ x / (Real.log x) ^ 2)] at h
    exact h.trans (mul_le_mul_of_nonneg_right hDle (by positivity))
  -- exact identity `π − li = (θ−x)/log x + 2/log2 + ∫ g`
  have hdiff : (primeIdealCount237 K x : ℝ) - li237 x
      = (psiK1 K ⌊x⌋₊ - x) / Real.log x + 2 / Real.log 2
        + ∫ t in (2 : ℝ)..x, (psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2) := by
    have hπ := primeIdealCount237_eq_theta_div_log_add_integral237 K hx2
    have hli := integral_log_inv_eq237 hx2
    have hsub : (∫ t in (2 : ℝ)..x, psiK1 K ⌊t⌋₊ / (t * Real.log t ^ 2))
        - ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2
        = ∫ t in (2 : ℝ)..x, (psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2) := by
      rw [← intervalIntegral.integral_sub (intervalIntegrable_thetaK237 K hx2)
        (Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith))]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hx2] at ht
      have htpos : (0 : ℝ) < t := by linarith [ht.1]
      have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
      field_simp
    rw [hπ, li237, hli]
    rw [← hsub]
    ring
  -- split the integral at `B`
  have hsplit : ∫ t in (2 : ℝ)..x,
        |(psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2)|
      = (∫ t in (2 : ℝ)..B, |(psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2)|)
        + ∫ t in B..x, |(psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2)| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_abelDev237 K (by linarith) (by linarith)).abs
      (intervalIntegrable_abelDev237 K (by linarith) hxB).abs]
  -- the tail comparison
  have htail : ∫ t in B..x, |(psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2)|
      ≤ C₂ * c * (x / (Real.log x) ^ 2) := by
    have hpoint : ∀ t ∈ Set.Icc B x,
        |(psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2)| ≤ C₂ * (1 / (Real.log t) ^ 4) := by
      intro t ht
      have htT : T ≤ t := le_trans hAT (le_trans hBA ht.1)
      have htpos : (0 : ℝ) < t := by linarith [ht.1]
      have hlogt : 0 < Real.log t := by
        have h1 : 1 ≤ Real.log t := by
          have h2 : (1 : ℝ) ≤ Real.log 4 :=
            (Real.le_log_iff_exp_le (by norm_num)).mpr
              (by linarith [Real.exp_one_lt_three])
          exact h2.trans (Real.log_le_log (by norm_num) (by linarith [ht.1]))
        linarith
      have hθt := hθ' t htT
      have h1 : |(psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2)|
          = |psiK1 K ⌊t⌋₊ - t| / (t * (Real.log t) ^ 2) := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < t * (Real.log t) ^ 2)]
      rw [h1]
      rw [div_le_iff₀ (by positivity)]
      have h2 : |psiK1 K ⌊t⌋₊ - t| ≤ C₂ * (t / (Real.log t) ^ 2) := by
        rw [← mul_div_assoc]
        exact hθt
      calc |psiK1 K ⌊t⌋₊ - t| ≤ C₂ * (t / (Real.log t) ^ 2) := h2
        _ = C₂ * (1 / (Real.log t) ^ 4) * (t * (Real.log t) ^ 2) := by
            field_simp
    have hintf : IntervalIntegrable
        (fun t : ℝ => |(psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2)|)
        MeasureTheory.volume B x :=
      (intervalIntegrable_abelDev237 K (by linarith) hxB).abs
    have hintg : IntervalIntegrable (fun t : ℝ => C₂ * (1 / (Real.log t) ^ 4))
        MeasureTheory.volume B x := by
      apply IntervalIntegrable.const_mul
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hxB]
      intro t ht
      have htpos : (0 : ℝ) < t := by linarith [ht.1]
      have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
      have hden : (Real.log t) ^ 4 ≠ 0 := pow_ne_zero _ hlog
      exact ContinuousAt.continuousWithinAt <|
        ContinuousAt.div continuousAt_const ((Real.continuousAt_log htpos.ne').pow 4) hden
    have hmono := intervalIntegral.integral_mono_on hxB hintf hintg hpoint
    have hcmp := integral_one_div_log_pow_four_le237 hB3 hxB
    have htail2 := integral_one_div_log_sq_tail_le237 hB2 hxB hDx
    calc ∫ t in B..x, |(psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2)|
        ≤ ∫ t in B..x, C₂ * (1 / (Real.log t) ^ 4) := hmono
      _ = C₂ * ∫ t in B..x, 1 / (Real.log t) ^ 4 :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ C₂ * ((1 / (Real.log B) ^ 2) * ∫ t in B..x, 1 / (Real.log t) ^ 2) := by
          apply mul_le_mul_of_nonneg_left hcmp
          linarith
      _ ≤ C₂ * ((1 / (Real.log B) ^ 2) * (D * (x / (Real.log x) ^ 2))) := by
          apply mul_le_mul_of_nonneg_left _ hC₂
          apply mul_le_mul_of_nonneg_left htail2
          positivity
      _ = C₂ * (D / (Real.log B) ^ 2) * (x / (Real.log x) ^ 2) := by ring
      _ ≤ C₂ * c * (x / (Real.log x) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hDc hC₂
  -- bound `C₂·x/log³x`
  have hboundary : C₂ * x / (Real.log x) ^ 3 ≤ ε / 4 * (x / (Real.log x) ^ 2) := by
    have hlogx_ge : (4 * C₂ + 1) / ε ≤ Real.log x := hxLog
    have h1 : C₂ / Real.log x ≤ ε / 4 := by
      rw [div_le_iff₀ hlogxpos]
      have h2 : (ε / 4) * ((4 * C₂ + 1) / ε) ≤ (ε / 4) * Real.log x :=
        mul_le_mul_of_nonneg_left hlogx_ge (by linarith)
      have h3 : (ε / 4) * ((4 * C₂ + 1) / ε) = (4 * C₂ + 1) / 4 := by
        field_simp
      rw [h3] at h2
      linarith
    calc C₂ * x / (Real.log x) ^ 3 = (C₂ / Real.log x) * (x / (Real.log x) ^ 2) := by
          field_simp
      _ ≤ ε / 4 * (x / (Real.log x) ^ 2) := by
          apply mul_le_mul_of_nonneg_right h1
          positivity
  -- assemble
  have htri : |(primeIdealCount237 K x : ℝ) - li237 x|
      ≤ |(psiK1 K ⌊x⌋₊ - x) / Real.log x| + 2 / Real.log 2
        + |∫ t in (2 : ℝ)..x, (psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2)| := by
    rw [hdiff]
    have h1 := abs_add_le ((psiK1 K ⌊x⌋₊ - x) / Real.log x + 2 / Real.log 2)
      (∫ t in (2 : ℝ)..x, (psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2))
    have h2 := abs_add_le ((psiK1 K ⌊x⌋₊ - x) / Real.log x) (2 / Real.log 2)
    have h3 : |2 / Real.log 2| = 2 / Real.log 2 :=
      abs_of_nonneg (by positivity)
    rw [h3] at h2
    linarith
  have hfirst : |(psiK1 K ⌊x⌋₊ - x) / Real.log x| ≤ C₂ * x / (Real.log x) ^ 3 := by
    rw [abs_div, abs_of_pos hlogxpos]
    have h := hθ' x hxT
    rw [mul_div_assoc] at h
    have h2 : |psiK1 K ⌊x⌋₊ - x| / Real.log x
        ≤ C₂ * (x / (Real.log x) ^ 2) / Real.log x :=
      div_le_div_of_nonneg_right h hlogxpos.le
    have h3 : C₂ * (x / (Real.log x) ^ 2) / Real.log x
        = C₂ * x / (Real.log x) ^ 3 := by
      field_simp
    linarith
  have hintabs : |∫ t in (2 : ℝ)..x,
        (psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2)|
      ≤ K₀ + C₂ * c * (x / (Real.log x) ^ 2) := by
    calc |∫ t in (2 : ℝ)..x, (psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2)|
        ≤ ∫ t in (2 : ℝ)..x,
            |(psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2)| :=
          intervalIntegral.abs_integral_le_integral_abs hx2
      _ = (∫ t in (2 : ℝ)..B, |(psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2)|)
            + ∫ t in B..x, |(psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2)| := hsplit
      _ = K₀ + ∫ t in B..x, |(psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2)| := by
          rw [hK₀def]
      _ ≤ K₀ + C₂ * c * (x / (Real.log x) ^ 2) := by
          linarith [htail]
  have hKM : K₀ ≤ M := by
    rw [hMdef]
    have : 0 < 2 / Real.log 2 := by positivity
    linarith
  calc |(primeIdealCount237 K x : ℝ) - li237 x|
      ≤ |(psiK1 K ⌊x⌋₊ - x) / Real.log x| + 2 / Real.log 2
          + |∫ t in (2 : ℝ)..x, (psiK1 K ⌊t⌋₊ - t) / (t * Real.log t ^ 2)| := htri
    _ ≤ C₂ * x / (Real.log x) ^ 3 + 2 / Real.log 2
          + (K₀ + C₂ * c * (x / (Real.log x) ^ 2)) := by
        linarith [hfirst, hintabs]
    _ = C₂ * x / (Real.log x) ^ 3 + M + C₂ * c * (x / (Real.log x) ^ 2) := by
        rw [hMdef]
        ring
    _ ≤ ε / 4 * (x / (Real.log x) ^ 2) + ε / 2 * (x / (Real.log x) ^ 2)
          + ε / 4 * (x / (Real.log x) ^ 2) := by
        have htail' : C₂ * c * (x / (Real.log x) ^ 2) ≤ ε / 4 * (x / (Real.log x) ^ 2) := by
          have : C₂ * c * (x / (Real.log x) ^ 2)
              = (C₂ * c) * (x / (Real.log x) ^ 2) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hCc (by positivity)
        linarith [hboundary, hMbound, htail']
    _ = ε * (x / (Real.log x) ^ 2) := by ring

/-! ## 13. The prime-ideal theorem with `li` error at `M4` -/

/-- **Prime-ideal theorem with `li` error at `M4 ℓ k`**, combining the `ψ` rate
`psiK_M4_rate237_of_zkRect_edge` (from the named zero-free rectangle and the
named Perron edge bound) with the `ψ → π` Abel conversion
`primeIdealTheoremErrorLi237_of_psiRate`.

Conditional on the two named `Prop`s `ZKRectM4Hyp237 ℓ k κ` and
`M4EdgeBound237 ℓ k κ` for the same counting constant `κ`; neither is proved in
the tree. -/
theorem primeIdealTheoremErrorLi237_M4_237_of_zkRect_edge
    {ℓ : ℕ} {k : ℤ} {κ θ C : ℝ}
    (hθ : θ < 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (M4 ℓ k) x) - κ * x| ≤ C * x ^ θ)
    (hZK : ZKRectM4Hyp237 ℓ k κ) (hedge : M4EdgeBound237 ℓ k κ) :
    PrimeIdealTheoremErrorLi237 (M4 ℓ k) (fun x => x / (Real.log x) ^ 2) := by
  obtain ⟨C', hC', X₀, hψ⟩ := psiK_M4_rate237_of_zkRect_edge hθ hκ hC hbound hZK hedge
  exact primeIdealTheoremErrorLi237_of_psiRate (M4 ℓ k) hC' hψ

end

end ProofGen.Erdos479
