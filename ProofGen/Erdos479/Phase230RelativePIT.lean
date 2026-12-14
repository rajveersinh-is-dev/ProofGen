module

public import ProofGen.Erdos479.Phase228Discover5
public import ProofGen.Erdos479.Phase226HeckeRate
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Erdős Problem 479: Phase 230 — a quantitative relative PIT at `ℓ = 3`:
# the additive 3-4-1 for `L(s, χ₃)` and the `1/log` width for `ζ_{ℚ(ω)}` modulo the principal part

## The two characters at `ℓ = 3` (do not conflate)

* `χ₃ = chi3Dir226` (`Phase226HeckeRate.lean:120`): the *quadratic* Dirichlet
  character mod `3` over `ℚ`. It gives the Dedekind factorisation
  `ζ_{K₃} = ζ · L(s, χ₃)` on `Re s > 1` (`dedekindZeta_three_factorization226`,
  `Phase226HeckeRate.lean:622`), `K₃ = CyclotomicField 3 ℚ = ℚ(ω)`.
* The *cubic* ray-class character over `K₃` (Phase 226 `cubicSymbol226`,
  Phase 227 `CubicThetaCorrespondence227` at `Phase227CubicPsiRate.lean:567`):
  a Grössencharacter of `ℚ(ω)` of order `3`, not a Dirichlet character over
  `ℚ`. There is no Hecke `L`-function for it in Mathlib or the tree, and no
  Hadamard product / zero count for one. A `1/log` zero-free region for *that*
  `L(s, ψ)` would need exactly the K1–K6 chain of Phase 228
  (`Phase228Discover5.lean:48-66`) replayed for a Hecke `L`-function: completed
  `Ξ_ψ`, Jensen count, Hadamard, partial fractions. **None of that is claimed
  here.** What is proved is the relative PIT for the *Dedekind* zeta of
  `ℚ(ω)` through its abelian factorisation `ζ · L(χ₃)`, which is the part of
  the `ℓ = 3` picture that the Riemann sharp width (Phase 219,
  `exists_sharpWidth173_unconditional219`) can actually reach today.

## What a `1/log` width for `L(s, χ₃)` requires, and what is discharged here

The Phase 219 sharp assembly for `ζ` consumes (Phase 228 table, Z1–Z8): a
Hadamard partial-fraction decomposition (principal part + third slot), the
`σ`-term, and the additive 3-4-1 on `Re s > 1`. For `L(s, χ₃)` the slots split
as follows (χ₃ is *real*, values in `{-1,0,1}`, and `χ₃² = 1` is the principal
character mod `3`, §1):

| Slot | For `L(s,χ₃)` | Status here |
|---|---|---|
| Additive 3-4-1, `3·(-L₀'/L₀)(σ) + 4·(-L'/L)(σ+it) + (-L₀'/L₀)(σ+2it) ≥ 0` (real parts, `σ>1`) | Euler-product coefficients `χ(n)Λ(n)`, `χ` real: per term `Λ(n)n^{-σ}(3 + 4Re z + Re z²)`, `z = χ(n)n^{-it}`, `= 2(1±cosθ)² ≥ 0` by `n % 3` | **PROVED (§2, Tier A)** `additive_three_four_one_chi3_230`, from Mathlib `DirichletCharacter.LSeries_twist_vonMangoldt_eq` (log-derivative series on `Re s > 1`) |
| `σ`-term for the principal companion `L₀` | `L₀(s) = (1-3^{-s})ζ(s)` (`DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta`): `-L₀'/L₀ = -ζ'/ζ - log3·3^{-s}/(1-3^{-s})`, correction `≤ 1` in norm for `Re s ≥ 1`; Phase 177 `σ`-term for `ζ` | **PROVED (§3, Tier A)** `sigmaTerm_principal3_230` |
| Third slot for the principal companion at `σ+2it` | same correction bound + Phase 219 `ReLogDerivBound183` for `ζ` at `σ+2it` (the *series* bound `ΣΛn^{-σ} ~ 1/(σ-1)` would lose the `3`-vs-`4` coefficient gap and cannot close the assembly — cf. Phase 228 §5 remark) | **PROVED (§3, Tier A)** `thirdSlot_principal3_230` |
| Principal part at a zero `β+it` of `L(s,χ₃)` | needs Hadamard partial fractions for the completed Dirichlet `L`-function. Mathlib has the completed `L`-function and functional equation (`DirichletContinuation.lean`) but **no Hadamard factorisation, zero count, or partial fractions for any Dirichlet `L`** (the tree's Phases 180–195 machinery is `riemannXi181`-specific) | **NAMED (§4, Tier B, OPEN)** `PrincipalPartChi230` — the exact analogue of Phase 228's K5 `ZeroPrincipalPart228`, now for `L(s,χ₃)` |

With the principal part named, the Phase 219 assembly arithmetic
(`delta177`, `four_div_lt_three_div_add`) replays verbatim (§4, Tier B):
`L(s,χ₃) ≠ 0` for `|Im s| ≥ 2`, `Re s ≥ 1 - c/log(|Im s|+2)`.

## Combined width for `ζ_{ℚ(ω)}` (§5, Tier B conditional on the same principal part)

The Phase 79 extension `zetaExtension K₃ κ` (from the unconditional Phase 90
ideal counting, `θ = 1 - 1/2 = 1/2`) agrees with
`riemannZeta₁(s)·L(s,χ₃)` on the whole half-plane `Re s > 1/2`
(`zetaExtension_three_eq230`, identity theorem; `riemannZeta₁` is the entire
completion of `(s-1)ζ(s)`, `Mathlib/.../ZetaAsymp.lean:566`). Hence a zero of
the extension in the strip is a zero of `ζ` or of `L(s,χ₃)`. The first is
excluded unconditionally by the Phase 219 sharp width; the second by §4.
Conclusion (`exists_zetaExtension_three_ne_zero_log_width230`):
there are `c > 0`, `κ > 0` with
`zetaExtension (CyclotomicField 3 ℚ) κ s ≠ 0` whenever `|Im s| ≥ 2` and
`Re s ≥ 1 - c/log(|Im s|+2)`, **assuming** `PrincipalPartChi230`.

Statement integrity: the conclusion is about `zetaExtension`, not Mathlib's
`NumberField.dedekindZeta` (the `LSeries` of ideal counts, junk off
`Re s > 1`); on `Re s > 1` the two agree up to the factor `s-1`
(Phase 79 `zetaExtension_eq`). The `1/log` (not `log²`) form comes from
Phase 219's removal of the final `log ≤ log²` relaxation; the Dedekind
width of Phase 228 was only conditional on *both* K5 and K6 for `ζ_K`
itself — here K6 (third slot) and the `σ`-term are discharged for the
`χ₃` factor through `ζ`, leaving the single named principal-part input.

## Tiers

* **Tier A (proved):** §1 (`χ₃² = 1`, real values), §2 (term formula,
  per-term 3-4-1, additive 3-4-1 for `L(s,χ₃)`; Mathlib log-form product
  `‖L₀³L(χ₃)⁴L(χ₃²)‖ ≥ 1` restated), §3 (principal-companion factorisation
  `-L₀'/L₀ = -ζ'/ζ - log 3·3^{-s}/(1-3^{-s})`, correction bound, `σ`-term,
  third slot), §5 identity `zetaExtension = ζ₁·L(χ₃)` on `Re s > 1/2`.
* **Tier B (named, OPEN):** §4 `PrincipalPartChi230` and the conditional
  `1/log` assemblies for `L(s,χ₃)` and for `zetaExtension K₃`.
* **Tier C (analysis):** this header. The cubic Hecke `L(s,ψ)` width and the
  `ψ`-rate for `DirichletL3Rate226`/`CubicHeckePsiRate226` (Phase 226 §5–6)
  remain open; a ZFR alone does not give a Perron rate (Phase 226:80-90).

No `sorry`/`admit`/`native_decide`/custom axiom is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter
open scoped NumberField Topology

/-! ## 1. The character `χ₃` is real and `χ₃² = 1` (principal mod 3) -/

/-- **Real values of `χ₃` on naturals (Phase 230):** the real function
`if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0`. -/
noncomputable def chi3Real230 (n : ℕ) : ℝ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- **Real values of the principal character mod 3 on naturals (Phase 230).** -/
noncomputable def princReal230 (n : ℕ) : ℝ :=
  if n % 3 = 0 then 0 else 1

/-- `χ₃ (n : ZMod 3) = (chi3Real230 n : ℂ)` (Phase 230, from Phase 226). -/
theorem chi3Dir226_natCast_real230 (n : ℕ) :
    chi3Dir226 (n : ZMod 3) = (chi3Real230 n : ℂ) := by
  rw [chi3Dir226_natCast]
  by_cases h1 : n % 3 = 1
  · simp [chi3Real230, h1]
  · by_cases h2 : n % 3 = 2
    · simp [chi3Real230, h2]
    · simp [chi3Real230, h1, h2]

/-- The principal character mod 3 on naturals (Phase 230). -/
theorem oneDir3_natCast_real230 (n : ℕ) :
    (1 : DirichletCharacter ℂ 3) (n : ZMod 3) = (princReal230 n : ℂ) := by
  have hcast : (n : ZMod 3) = ((n % 3 : ℕ) : ZMod 3) :=
    (ZMod.natCast_mod n 3).symm
  have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  rw [hcast]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> rw [h]
  · have hnu : ¬ IsUnit ((0 : ℕ) : ZMod 3) := by decide
    rw [MulChar.map_nonunit _ hnu]
    simp [princReal230, h]
  · have hu : IsUnit ((1 : ℕ) : ZMod 3) := by decide
    rw [MulChar.one_apply hu]
    simp [princReal230, h]
  · have hu : IsUnit ((2 : ℕ) : ZMod 3) := by decide
    rw [MulChar.one_apply hu]
    simp [princReal230, h]

/-- **`χ₃² = 1` as Dirichlet characters mod 3 (Phase 230):** `χ₃` is quadratic,
so its square is the principal character. Pointwise: `{-1,0,1}² = {1,0}` with
the zero pattern of the principal character. -/
theorem chi3Dir226_sq : chi3Dir226 ^ 2 = 1 := by
  apply MulChar.ext
  intro a
  have hne : (a : ZMod 3) ≠ 0 := a.isUnit.ne_zero
  have hu : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
  rcases zmod3_cases226 (a : ZMod 3) with h | h | h
  · exact absurd h hne
  · rw [h]
    simp [pow_two, chi3Dir226_one, MulChar.one_apply isUnit_one]
  · rw [h]
    simp [pow_two, chi3Dir226_two, MulChar.one_apply hu]

/-- `(χ₃²) n = (princReal230 n : ℂ)` (Phase 230). -/
theorem chi3Dir226_sq_natCast_real230 (n : ℕ) :
    (chi3Dir226 ^ 2) (n : ZMod 3) = (princReal230 n : ℂ) := by
  rw [chi3Dir226_sq]
  exact oneDir3_natCast_real230 n

/-- **Log-form 3-4-1 for `χ₃` (Phase 230 restatement of Mathlib):**
`‖L(s,χ₃)‖` product form `DirichletCharacter.norm_LFunction_product_ge_one`
at `chi3Dir226`: for `0 < x`, `‖L₀(1+x)³ · L(χ₃)(1+x+iy)⁴ · L(χ₃²)(1+x+2iy)‖ ≥ 1`,
where `L₀` is the principal-character `L`-function mod 3 (equal to the
`χ₃²` factor by `chi3Dir226_sq`). This alone gives only the weak width
(Phase 177 header); the sharp assembly uses the additive form in §2. -/
theorem norm_LFunction_product_chi3_230 {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖DirichletCharacter.LFunctionTrivChar 3 ((1 : ℂ) + (x : ℂ)) ^ 3 *
        DirichletCharacter.LFunction chi3Dir226
          ((1 : ℂ) + (x : ℂ) + Complex.I * (y : ℂ)) ^ 4 *
        DirichletCharacter.LFunction (chi3Dir226 ^ 2)
          ((1 : ℂ) + (x : ℂ) + 2 * Complex.I * (y : ℂ))‖ ≥ 1 :=
  DirichletCharacter.norm_LFunction_product_ge_one chi3Dir226 hx y

/-! ## 2. The additive 3-4-1 for `L(s, χ₃)` (Tier A)

For a Dirichlet character `ψ` mod 3 write `f_ψ n = ψ(n)·Λ(n)` (Mathlib's
`ArithmeticFunction.vonMangoldt`, cast to `ℂ`). On `Re s > 1`,
`LSeries f_ψ s = -(Lψ'/Lψ)(s)` (Mathlib
`DirichletCharacter.LSeries_twist_vonMangoldt_eq`, transferred to
`DirichletCharacter.LFunction`). Since `χ₃` and the principal character are
*real-valued*, the real part of the `n`-th term at `σ+iu` is
`Λ(n)·n^{-σ}·(real value)·cos(u·log n)`, and the per-term 3-4-1 bracket is
`3 + 4cosθ + cos2θ = 2(1+cosθ)²` (resp. `2(1-cosθ)²` when `χ₃(n) = -1`),
times `Λ(n) n^{-σ} ≥ 0`. -/

/-- The χ-twisted von Mangoldt sequence (Phase 230): `n ↦ ψ(n)·Λ(n)`. -/
noncomputable def twistSeq230 (ψ : DirichletCharacter ℂ 3) : ℕ → ℂ :=
  fun n => ψ (n : ZMod 3) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)

/-- **Log-derivative series for a mod-3 Dirichlet `L`-function (Phase 230):**
for `1 < Re s`, `LSeries (f_ψ) s = -(LFunction ψ)'(s)/(LFunction ψ)(s)`.
Transfer of Mathlib `DirichletCharacter.LSeries_twist_vonMangoldt_eq` via
`deriv_LFunction_eq_deriv_LSeries` and `LFunction_eq_LSeries`. -/
theorem lseries_twistSeq_eq230 (ψ : DirichletCharacter ℂ 3) {s : ℂ} (hs : 1 < s.re) :
    LSeries (twistSeq230 ψ) s =
      -deriv (DirichletCharacter.LFunction ψ) s /
        DirichletCharacter.LFunction ψ s := by
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries ψ hs,
    DirichletCharacter.LFunction_eq_LSeries ψ hs]
  exact DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ hs

/-- Absolute convergence of the twisted log-derivative series (Phase 230). -/
theorem lseriesSummable_twistSeq230 (ψ : DirichletCharacter ℂ 3) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable (twistSeq230 ψ) s :=
  DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hs

/-- Real part of a twisted term at `σ + iu` for a real-valued character
(Phase 230): `Λ(n)·n^{-σ}·r(n)·cos(u·log n)`. -/
theorem term_twistSeq_re230 {ψ : DirichletCharacter ℂ 3} {r : ℕ → ℝ}
    (hr : ∀ n : ℕ, ψ (n : ZMod 3) = ((r n : ℝ) : ℂ)) {n : ℕ} (hn : 2 ≤ n) (σ u : ℝ) :
    (LSeries.term (twistSeq230 ψ) ((σ : ℂ) + (u : ℂ) * Complex.I) n).re =
      (ArithmeticFunction.vonMangoldt n) * ((n : ℝ) ^ (-σ)) * (r n) *
        Real.cos (u * Real.log (n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ)) : ℂ) := by
    rw [show ((n : ℕ) : ℂ) = (((n : ℕ) : ℝ) : ℂ) by norm_cast,
      ← Complex.ofReal_log (show (0 : ℝ) ≤ (n : ℝ) by positivity)]
  set s : ℂ := (σ : ℂ) + (u : ℂ) * Complex.I with hsdef
  have hterm : LSeries.term (twistSeq230 ψ) s n =
      ((r n : ℝ) : ℂ) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        Complex.exp (((Real.log (n : ℝ)) : ℂ) * (-s)) := by
    rw [LSeries.term_of_ne_zero hn0, div_eq_mul_inv, ← Complex.cpow_neg,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0 : (n : ℂ) ≠ 0), hlog]
    rw [twistSeq230, hr n]
  rw [hterm]
  have hre : (((Real.log (n : ℝ)) : ℂ) * (-s)).re = Real.log (n : ℝ) * (-σ) := by
    simp only [hsdef, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im]
    ring
  have him : (((Real.log (n : ℝ)) : ℂ) * (-s)).im = -(Real.log (n : ℝ) * u) := by
    simp only [hsdef, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im, Complex.mul_re]
    ring
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, Complex.exp_re, hre, him]
  rw [Real.cos_neg, Real.rpow_def_of_pos hnR, mul_comm u (Real.log (n : ℝ))]
  ring

/-- Real part of a twisted term at the real point `σ` (Phase 230, `u = 0` case). -/
theorem term_twistSeq_re_real230 {ψ : DirichletCharacter ℂ 3} {r : ℕ → ℝ}
    (hr : ∀ n : ℕ, ψ (n : ZMod 3) = ((r n : ℝ) : ℂ)) {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    (LSeries.term (twistSeq230 ψ) (σ : ℂ) n).re =
      (ArithmeticFunction.vonMangoldt n) * ((n : ℝ) ^ (-σ)) * (r n) := by
  have h := term_twistSeq_re230 hr hn σ 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_mul, Real.cos_zero,
    mul_one] at h
  exact h

/-- **Per-term 3-4-1 for `L(s, χ₃)` (Phase 230, Tier A):** the combined real
part at `σ`, `σ+it`, `σ+2it` is nonnegative for every `n`. For `n % 3 = 1`
the bracket is `2(1+cos θ)²`, for `n % 3 = 2` it is `2(1-cos θ)²`
(`θ = t·log n`), and for `3 ∣ n` every term vanishes. -/
theorem three_four_one_term_twist230 (n : ℕ) (σ t : ℝ) :
    0 ≤ 3 * (LSeries.term (twistSeq230 (1 : DirichletCharacter ℂ 3)) (σ : ℂ) n).re +
      4 * (LSeries.term (twistSeq230 chi3Dir226)
          ((σ : ℂ) + (t : ℂ) * Complex.I) n).re +
      (LSeries.term (twistSeq230 (1 : DirichletCharacter ℂ 3))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re := by
  by_cases hn2 : 2 ≤ n
  · have hA : 0 ≤ (ArithmeticFunction.vonMangoldt n) * ((n : ℝ) ^ (-σ)) :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.rpow_nonneg (by positivity) _)
    rw [term_twistSeq_re_real230 oneDir3_natCast_real230 hn2,
      term_twistSeq_re230 chi3Dir226_natCast_real230 hn2,
      term_twistSeq_re230 oneDir3_natCast_real230 hn2]
    have hcos2 : Real.cos (2 * t * Real.log (n : ℝ)) =
        2 * (Real.cos (t * Real.log (n : ℝ))) ^ 2 - 1 := by
      rw [show 2 * t * Real.log (n : ℝ) = 2 * (t * Real.log (n : ℝ)) by ring,
        Real.cos_two_mul]
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
    · simp [princReal230, chi3Real230, h]
    · have heq : 3 * ((ArithmeticFunction.vonMangoldt n) * ((n : ℝ) ^ (-σ)) *
            princReal230 n) +
          4 * ((ArithmeticFunction.vonMangoldt n) * ((n : ℝ) ^ (-σ)) *
            chi3Real230 n * Real.cos (t * Real.log (n : ℝ))) +
          ((ArithmeticFunction.vonMangoldt n) * ((n : ℝ) ^ (-σ)) *
            princReal230 n * Real.cos (2 * t * Real.log (n : ℝ))) =
          ((ArithmeticFunction.vonMangoldt n) * ((n : ℝ) ^ (-σ))) *
            (2 * (1 + Real.cos (t * Real.log (n : ℝ))) ^ 2) := by
        have hp : princReal230 n = 1 := by simp [princReal230, h]
        have hc : chi3Real230 n = 1 := by simp [chi3Real230, h]
        rw [hp, hc, hcos2]
        ring
      rw [heq]
      exact mul_nonneg hA (by positivity)
    · have heq : 3 * ((ArithmeticFunction.vonMangoldt n) * ((n : ℝ) ^ (-σ)) *
            princReal230 n) +
          4 * ((ArithmeticFunction.vonMangoldt n) * ((n : ℝ) ^ (-σ)) *
            chi3Real230 n * Real.cos (t * Real.log (n : ℝ))) +
          ((ArithmeticFunction.vonMangoldt n) * ((n : ℝ) ^ (-σ)) *
            princReal230 n * Real.cos (2 * t * Real.log (n : ℝ))) =
          ((ArithmeticFunction.vonMangoldt n) * ((n : ℝ) ^ (-σ))) *
            (2 * (1 - Real.cos (t * Real.log (n : ℝ))) ^ 2) := by
        have hp : princReal230 n = 1 := by simp [princReal230, h]
        have hc : chi3Real230 n = -1 := by simp [chi3Real230, h]
        rw [hp, hc, hcos2]
        ring
      rw [heq]
      exact mul_nonneg hA (by positivity)
  · have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl
    · simp
    · have hf1 : ∀ ψ : DirichletCharacter ℂ 3, twistSeq230 ψ 1 = 0 := by
        intro ψ
        simp [twistSeq230]
      simp [hf1]

/-- **Additive (log-derivative) 3-4-1 for `L(s, χ₃)` (Phase 230, Tier A):**
for `σ > 1` and real `t`,
`0 ≤ 3·Re(-L₀'/L₀)(σ) + 4·Re(-L'/L)(σ+it) + Re(-L₀'/L₀)(σ+2it)`,
where `L₀ = LFunction (1 : DirichletCharacter ℂ 3)` is the principal-character
`L`-function mod 3 (the `χ₃²` companion, `χ₃² = 1` by §1) and
`L = LFunction chi3Dir226`. The analogue for `ζ_K` of this inequality is
Phase 228 `additive_three_four_one_dedekind228`; here the Euler coefficients
are `χ(n)Λ(n)` with `χ` real, proved termwise above. -/
theorem additive_three_four_one_chi3_230 {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 3))
          (σ : ℂ) /
          DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 3) (σ : ℂ))).re
      + 4 * (-(deriv (DirichletCharacter.LFunction chi3Dir226)
          ((σ : ℂ) + (t : ℂ) * Complex.I) /
          DirichletCharacter.LFunction chi3Dir226
          ((σ : ℂ) + (t : ℂ) * Complex.I))).re
      + (-(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 3))
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) /
          DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 3)
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I))).re := by
  have hs0 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hs1 : 1 < (((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
    have hre1 : (((σ : ℂ) + (t : ℂ) * Complex.I)).re = σ := by simp
    rw [hre1]; exact hσ
  have hs2 : 1 < (((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re := by
    have hre2 : (((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re = σ := by simp
    rw [hre2]; exact hσ
  have hlog0 : LSeries (twistSeq230 (1 : DirichletCharacter ℂ 3)) (σ : ℂ) =
      -deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 3)) (σ : ℂ) /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 3) (σ : ℂ) :=
    lseries_twistSeq_eq230 _ hs0
  have hlog1 : LSeries (twistSeq230 chi3Dir226)
        ((σ : ℂ) + (t : ℂ) * Complex.I) =
      -deriv (DirichletCharacter.LFunction chi3Dir226)
        ((σ : ℂ) + (t : ℂ) * Complex.I) /
        DirichletCharacter.LFunction chi3Dir226
        ((σ : ℂ) + (t : ℂ) * Complex.I) :=
    lseries_twistSeq_eq230 _ hs1
  have hlog2 : LSeries (twistSeq230 (1 : DirichletCharacter ℂ 3))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) =
      -deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 3))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 3)
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) :=
    lseries_twistSeq_eq230 _ hs2
  simp only [← neg_div]
  rw [← hlog0, ← hlog1, ← hlog2]
  have hsum0 := lseriesSummable_twistSeq230 (1 : DirichletCharacter ℂ 3) hs0
  have hsum1 := lseriesSummable_twistSeq230 chi3Dir226 hs1
  have hsum2 := lseriesSummable_twistSeq230 (1 : DirichletCharacter ℂ 3) hs2
  have hre0 : Summable (fun n : ℕ =>
      (LSeries.term (twistSeq230 (1 : DirichletCharacter ℂ 3)) (σ : ℂ) n).re) :=
    (Complex.hasSum_re hsum0.hasSum).summable
  have hre1 : Summable (fun n : ℕ =>
      (LSeries.term (twistSeq230 chi3Dir226)
        ((σ : ℂ) + (t : ℂ) * Complex.I) n).re) :=
    (Complex.hasSum_re hsum1.hasSum).summable
  have hre2 : Summable (fun n : ℕ =>
      (LSeries.term (twistSeq230 (1 : DirichletCharacter ℂ 3))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re) :=
    (Complex.hasSum_re hsum2.hasSum).summable
  have hcomb : 3 * (LSeries (twistSeq230 (1 : DirichletCharacter ℂ 3)) (σ : ℂ)).re +
        4 * (LSeries (twistSeq230 chi3Dir226)
          ((σ : ℂ) + (t : ℂ) * Complex.I)).re +
        (LSeries (twistSeq230 (1 : DirichletCharacter ℂ 3))
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re =
      ∑' n : ℕ, (3 * (LSeries.term (twistSeq230 (1 : DirichletCharacter ℂ 3))
            (σ : ℂ) n).re +
          4 * (LSeries.term (twistSeq230 chi3Dir226)
            ((σ : ℂ) + (t : ℂ) * Complex.I) n).re +
          (LSeries.term (twistSeq230 (1 : DirichletCharacter ℂ 3))
            ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re) := by
    have e0 : (LSeries (twistSeq230 (1 : DirichletCharacter ℂ 3)) (σ : ℂ)).re =
        ∑' n : ℕ, (LSeries.term (twistSeq230 (1 : DirichletCharacter ℂ 3))
          (σ : ℂ) n).re := by
      unfold LSeries
      exact Complex.re_tsum hsum0
    have e1 : (LSeries (twistSeq230 chi3Dir226)
          ((σ : ℂ) + (t : ℂ) * Complex.I)).re =
        ∑' n : ℕ, (LSeries.term (twistSeq230 chi3Dir226)
          ((σ : ℂ) + (t : ℂ) * Complex.I) n).re := by
      unfold LSeries
      exact Complex.re_tsum hsum1
    have e2 : (LSeries (twistSeq230 (1 : DirichletCharacter ℂ 3))
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re =
        ∑' n : ℕ, (LSeries.term (twistSeq230 (1 : DirichletCharacter ℂ 3))
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re := by
      unfold LSeries
      exact Complex.re_tsum hsum2
    rw [e0, e1, e2, ← tsum_mul_left, ← tsum_mul_left,
      ← (hre0.mul_left 3).tsum_add (hre1.mul_left 4),
      ← ((hre0.mul_left 3).add (hre1.mul_left 4)).tsum_add hre2]
  rw [hcomb]
  exact tsum_nonneg fun n => three_four_one_term_twist230 n σ t

/-! ## 3. The principal companion through `ζ` (Tier A)

`L₀(s) = (1-3^{-s})ζ(s)` on `Re s > 1`, so
`-L₀'/L₀ = -ζ'/ζ - log 3 · 3^{-s}/(1-3^{-s})` with correction of norm `≤ 1`
for `Re s ≥ 1`. The `σ`-term (Phase 177) and the third slot (Phase 219,
`ReLogDerivBound183`) for `ζ` therefore transfer to `L₀`. The third slot
*cannot* be obtained from the bare series bound `ΣΛ(n)n^{-σ} ~ 1/(σ-1)`:
that bound feeds a `4/(σ-1)` main term into the assembly, exactly cancelling
the `4/(σ-β)` principal term (Phase 183:200-201, Phase 228 §5). -/

/-- **Principal `L`-function mod 3 factored through `ζ` (Phase 230):**
`LFunctionTrivChar 3 s = (1-3^{-s})·ζ(s)` for `s ≠ 1`. From Mathlib
`LFunctionTrivChar_eq_mul_riemannZeta` with `(3).primeFactors = {3}`. -/
theorem LFunctionTrivChar_three_eq230 {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar 3 s =
      (1 - (3 : ℂ) ^ (-s)) * riemannZeta s := by
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs]
  have hpf : (3 : ℕ).primeFactors = {3} := by
    simp [Nat.primeFactors, Nat.primeFactorsList_prime (show Nat.Prime 3 by norm_num)]
  rw [hpf]
  simp

/-- `log 3 ≤ 2` (Phase 230). -/
theorem log_three_le_two230 : Real.log 3 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos 1]

/-- **The `3^{-s}` correction is `≤ 1` in norm for `Re s ≥ 1` (Phase 230):**
`‖log 3 · 3^{-s}/(1-3^{-s})‖ ≤ 2 · (1/3)/(2/3) = 1`. -/
theorem norm_corr_three230 {s : ℂ} (hs : 1 ≤ s.re) :
    ‖((Real.log 3 : ℝ) : ℂ) * ((3 : ℂ) ^ (-s) / (1 - (3 : ℂ) ^ (-s)))‖ ≤ 1 := by
  set w : ℂ := (3 : ℂ) ^ (-s) with hwdef
  have h3c : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_cast
  have hw_norm : ‖w‖ = (3 : ℝ) ^ (-s.re) := by
    rw [hwdef, h3c, Complex.norm_cpow_eq_rpow_re_of_pos (show (0 : ℝ) < 3 by norm_num)]
    simp
  have hw_le : ‖w‖ ≤ 1 / 3 := by
    have h2 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by
      rw [Real.rpow_neg_one]
      norm_num
    rw [hw_norm]
    calc (3 : ℝ) ^ (-s.re) ≤ (3 : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num)
            (show -s.re ≤ -(1 : ℝ) by linarith)
      _ = 1 / 3 := h2
  have hden : (2 : ℝ) / 3 ≤ ‖1 - w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) w
    simp only [norm_one] at h
    linarith
  have hfrac : ‖w‖ / ‖1 - w‖ ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖1 - w‖)]
    linarith
  calc ‖((Real.log 3 : ℝ) : ℂ) * ((3 : ℂ) ^ (-s) / (1 - (3 : ℂ) ^ (-s)))‖
      = Real.log 3 * (‖w‖ / ‖1 - w‖) := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)), ← hwdef]
    _ ≤ 2 * (1 / 2 : ℝ) :=
        mul_le_mul log_three_le_two230 hfrac (by positivity) (by norm_num)
    _ = 1 := by norm_num

/-- Real part of the correction is `≥ -1` (Phase 230). -/
theorem neg_one_le_corr_re230 {s : ℂ} (hs : 1 ≤ s.re) :
    -1 ≤ (((Real.log 3 : ℝ) : ℂ) * ((3 : ℂ) ^ (-s) / (1 - (3 : ℂ) ^ (-s)))).re := by
  have h := (Complex.abs_re_le_norm
    (((Real.log 3 : ℝ) : ℂ) * ((3 : ℂ) ^ (-s) / (1 - (3 : ℂ) ^ (-s))))).trans
    (norm_corr_three230 hs)
  linarith [abs_le.mp h |>.1]

/-- **Logarithmic derivative of the principal factor (Phase 230, Tier A):**
for `1 < Re s`,
`-L₀'/L₀ = -ζ'/ζ - log 3 · 3^{-s}/(1-3^{-s})`. -/
theorem neg_logDeriv_principal3_eq230 {s : ℂ} (hs : 1 < s.re) :
    -(deriv (DirichletCharacter.LFunctionTrivChar 3) s /
        DirichletCharacter.LFunctionTrivChar 3 s) =
      -(deriv riemannZeta s / riemannZeta s) -
        ((Real.log 3 : ℝ) : ℂ) * ((3 : ℂ) ^ (-s) / (1 - (3 : ℂ) ^ (-s))) := by
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hs
    simp at hs
  have hev : DirichletCharacter.LFunctionTrivChar 3 =ᶠ[𝓝 s]
      fun z : ℂ => (1 - (3 : ℂ) ^ (-z)) * riemannZeta z := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [hmem] with z hz using
      LFunctionTrivChar_three_eq230 (s := z) (by
        intro hzz
        rw [hzz] at hz
        simp at hz)
  have hlog3 : Complex.log (3 : ℂ) = ((Real.log 3 : ℝ) : ℂ) := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_cast,
      ← Complex.ofReal_log (show (0 : ℝ) ≤ 3 by norm_num)]
  have hu : HasDerivAt (fun z : ℂ => (3 : ℂ) ^ (-z))
      (-(((Real.log 3 : ℝ) : ℂ) * (3 : ℂ) ^ (-s))) s := by
    have hraw := (hasDerivAt_neg' s).const_cpow
      (Or.inl (show (3 : ℂ) ≠ 0 by norm_num))
    convert hraw using 1
    rw [hlog3]
    ring
  have hF : HasDerivAt (fun z : ℂ => (1 - (3 : ℂ) ^ (-z)) * riemannZeta z)
      ((((Real.log 3 : ℝ) : ℂ) * (3 : ℂ) ^ (-s)) * riemannZeta s +
        (1 - (3 : ℂ) ^ (-s)) * deriv riemannZeta s) s := by
    have hmul := ((hasDerivAt_const s (1 : ℂ)).sub hu).mul
      (differentiableAt_riemannZeta hs1).hasDerivAt
    convert hmul using 1
    simp only [Pi.sub_apply]
    ring
  have hderiv : deriv (DirichletCharacter.LFunctionTrivChar 3) s =
      (((Real.log 3 : ℝ) : ℂ) * (3 : ℂ) ^ (-s)) * riemannZeta s +
        (1 - (3 : ℂ) ^ (-s)) * deriv riemannZeta s := by
    rw [hev.deriv_eq]
    exact hF.deriv
  have hw_norm : ‖(3 : ℂ) ^ (-s)‖ = (3 : ℝ) ^ (-s.re) := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos (show (0 : ℝ) < 3 by norm_num)]
    simp
  have hw_lt : ‖(3 : ℂ) ^ (-s)‖ < 1 := by
    rw [hw_norm]
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num)
      (show -s.re ≤ -(1 : ℝ) by linarith)
    have h2 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by
      rw [Real.rpow_neg_one]
      norm_num
    rw [h2] at h
    linarith
  have hfacne : (1 : ℂ) - (3 : ℂ) ^ (-s) ≠ 0 := by
    intro h
    have hw1 : (3 : ℂ) ^ (-s) = 1 := by
      have := sub_eq_zero.mp h
      exact this.symm ▸ this
    rw [hw1, norm_one] at hw_lt
    exact lt_irrefl 1 hw_lt
  have hζne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  rw [hderiv, LFunctionTrivChar_three_eq230 hs1]
  field_simp
  ring

/-- **`σ`-term for the principal companion (Phase 230, Tier A):** there is
`C₁ ≥ 0` with `Re(-L₀'/L₀)(σ) ≤ 1/(σ-1) + C₁` for `1 < σ ≤ 3/2`, transferred
from Phase 177's `σ`-term for `ζ` via `neg_logDeriv_principal3_eq230`. -/
theorem sigmaTerm_principal3_230 :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 3 / 2 →
      (-(deriv (DirichletCharacter.LFunctionTrivChar 3) (σ : ℂ) /
          DirichletCharacter.LFunctionTrivChar 3 (σ : ℂ))).re ≤ 1 / (σ - 1) + C₁ := by
  obtain ⟨C₁, hC₁, hClog⟩ := exists_neg_logDeriv_zeta_le
  refine ⟨C₁ + 1, by linarith, fun σ hσ hσ2 => ?_⟩
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
  rw [neg_logDeriv_principal3_eq230 hs]
  have hcorr := neg_one_le_corr_re230 (s := (σ : ℂ)) (by simpa using hσ.le)
  have hζ := hClog σ hσ hσ2
  simp only [Complex.sub_re]
  linarith

/-- **Third slot for the principal companion (Phase 230, Tier A):** there is
`B ≥ 0` with `Re(-L₀'/L₀)(σ+2it) ≤ B·log(|t|+2)` for `1 < σ ≤ 2`, `|t| ≥ 2`,
transferred from Phase 219's `ReLogDerivBound183` for `ζ` via
`neg_logDeriv_principal3_eq230` (point written in the additive form
`σ + (2t)i`). -/
theorem thirdSlot_principal3_230 :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (σ t : ℝ), 1 < σ → σ ≤ 2 → 2 ≤ |t| →
      (-(deriv (DirichletCharacter.LFunctionTrivChar 3)
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) /
          DirichletCharacter.LFunctionTrivChar 3
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I))).re
        ≤ B * Real.log (|t| + 2) := by
  obtain ⟨B, hB0, hB⟩ := exists_reLogDerivBound183_219
  refine ⟨B + 1, by linarith, fun σ t hσ hσ2 ht => ?_⟩
  have hpt : ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) =
      (σ : ℂ) + 2 * Complex.I * (t : ℂ) := by push_cast; ring
  rw [hpt]
  have hs : 1 < (((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re := by simp; exact hσ
  rw [neg_logDeriv_principal3_eq230 hs]
  have hL1 : 1 ≤ Real.log (|t| + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg t])]
    linarith [Real.exp_one_lt_d9, ht]
  have hζ := hB σ t hσ hσ2 ht
  have hcorr := neg_one_le_corr_re230 (s := (σ : ℂ) + 2 * Complex.I * (t : ℂ))
    (by simp; linarith [hσ.le])
  have hBL : (B + 1) * Real.log (|t| + 2) = B * Real.log (|t| + 2) + Real.log (|t| + 2) := by
    ring
  simp only [Complex.sub_re]
  rw [hBL]
  linarith

/-! ## 4. The principal part for `L(s, χ₃)` (Tier B, OPEN) and the assembly

Everything else the Phase 219 assembly consumes for `L(s,χ₃)` is proved
above (§2 additive 3-4-1, §3 `σ`-term and third slot for the principal
companion). The remaining input is the principal part at a zero of
`L(s,χ₃)`: `Re(L'/L)(σ+it) ≥ 1/(σ-β) - K·log(|t|+2)`. For `ζ` this comes
from the Hadamard partial-fraction decomposition of `Ξ` (Phases 194–196);
for a Dirichlet `L`-function there is no Hadamard product, zero count, or
partial fractions in Mathlib or the tree (Phase 228, K1–K4). It is named
here, with the `σ-1 ≤ 1/(2log)` restriction of Phase 219's
`PrincipalPartAt219`, and the assembly is replayed from it. -/

/-- **Principal part for `L(s, χ₃)` (Phase 230; OPEN, named):** at a zero
`β+it` of `LFunction chi3Dir226` with `|t| ≥ 2`, `β < 1`, `σ ∈ (1,2]` with
`σ-1 ≤ 1/(2·log(|t|+2))`,
`Re(L'/L)(σ+it) ≥ 1/(σ-β) - Kc·log(|t|+2)`. The analogue for `ζ` is
Phase 219 `PrincipalPartAt219` (proved there via Hadamard); for `ζ_K` it is
Phase 228 `ZeroPrincipalPart228`. No proof is claimed: this is exactly the
partial-fraction output of a Hadamard factorisation of the completed
Dirichlet `L`-function, which is absent from Mathlib and the tree. -/
def PrincipalPartChi230 (Kc : ℝ) : Prop :=
  ∀ (β t σ : ℝ), 2 ≤ |t| →
    DirichletCharacter.LFunction chi3Dir226
      ((β : ℂ) + (t : ℂ) * Complex.I) = 0 → β < 1 → β < σ →
    1 < σ → σ ≤ 2 → σ - 1 ≤ 1 / (2 * Real.log (|t| + 2)) →
    (deriv (DirichletCharacter.LFunction chi3Dir226)
        ((σ : ℂ) + (t : ℂ) * Complex.I) /
      DirichletCharacter.LFunction chi3Dir226
        ((σ : ℂ) + (t : ℂ) * Complex.I)).re
      ≥ 1 / (σ - β) - Kc * Real.log (|t| + 2)

/-- **Conditional `1/log` zero-free region for `L(s, χ₃)` (Phase 230,
Tier B):** assume the principal part `PrincipalPartChi230 Kc` (OPEN, above),
the third slot for the principal companion with constant `B` (§3, proved),
and the `σ`-term with constant `C₁` (§3, proved). Then `L(s,χ₃) ≠ 0` for
`|Im s| ≥ 2` and `Re s ≥ 1 - delta177 C₁ Kc B/(6·log(|Im s|+2))`. The
`Re s ≥ 1` case is Mathlib nonvanishing (`chi3Dir226_LFunction_ne_zero_of_one_le_re`,
Phase 226); the `Re s < 1` case is the Phase 219 3-4-1 arithmetic with
`additive_three_four_one_chi3_230`. -/
theorem Lchi3_ne_zero_of_principal230
    {Kc B C₁ : ℝ} (hB : 0 ≤ B) (hKc : 0 ≤ Kc) (hC₁ : 0 ≤ C₁)
    (hZ : PrincipalPartChi230 Kc)
    (hthird : ∀ (σ t : ℝ), 1 < σ → σ ≤ 2 → 2 ≤ |t| →
      (-(deriv (DirichletCharacter.LFunctionTrivChar 3)
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) /
          DirichletCharacter.LFunctionTrivChar 3
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I))).re
        ≤ B * Real.log (|t| + 2))
    (hsigma : ∀ σ : ℝ, 1 < σ → σ ≤ 3 / 2 →
      (-(deriv (DirichletCharacter.LFunctionTrivChar 3) (σ : ℂ) /
          DirichletCharacter.LFunctionTrivChar 3 (σ : ℂ))).re ≤ 1 / (σ - 1) + C₁)
    {s : ℂ} (ht : 2 ≤ |s.im|)
    (hreg : 1 - delta177 C₁ Kc B / 6 / Real.log (|s.im| + 2) ≤ s.re) :
    DirichletCharacter.LFunction chi3Dir226 s ≠ 0 := by
  rcases lt_or_ge s.re 1 with hlt | hge
  · intro hz
    set β : ℝ := s.re with hβdef
    set t : ℝ := s.im with htdef
    set L : ℝ := Real.log (|t| + 2) with hLdef
    have hβlt : β < 1 := by rw [hβdef]; exact hlt
    have ht' : 2 ≤ |t| := by rw [htdef]; exact ht
    have hL1 : 1 < L := by
      rw [hLdef]
      rw [Real.lt_log_iff_exp_lt (by linarith [ht'] : (0 : ℝ) < |t| + 2)]
      have h1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
      linarith
    have hLpos : (0 : ℝ) < L := by linarith
    set δ : ℝ := delta177 C₁ Kc B with hδdef
    have hδpos : 0 < δ := delta177_pos hC₁ hKc hB
    have hδhalf : δ ≤ 1 / 2 := delta177_le_half C₁ Kc B
    have hδ27 : (3 * C₁ + 4 * Kc + 2 * B) * δ < 3 / 7 :=
      delta177_mul_lt hC₁ hKc hB
    set σ : ℝ := 1 + δ / L with hσdef
    have hσ1 : 1 < σ := by
      have : 0 < δ / L := div_pos hδpos hLpos
      rw [hσdef]; linarith
    have hσ32 : σ ≤ 3 / 2 := by
      have hdiv : δ / L ≤ 1 / 2 := by
        rw [div_le_iff₀ hLpos]
        nlinarith [hδhalf, hL1.le]
      rw [hσdef]; linarith
    have hσ2 : σ ≤ 2 := by linarith
    have hη : 0 ≤ 1 - β := by linarith
    have hreg' : 1 - δ / (6 * L) ≤ β := by
      have e : δ / 6 / Real.log (|s.im| + 2) = δ / (6 * L) := by
        rw [hLdef, htdef]
        field_simp
      rw [hδdef] at hreg
      rwa [e] at hreg
    have hηsmall : 1 - β ≤ δ / (6 * L) := by linarith
    have hδ₁ : 0 ≤ (1 - β) * L := mul_nonneg hη hLpos.le
    have h6 : 6 * ((1 - β) * L) ≤ δ := by
      have h := mul_le_mul_of_nonneg_right hηsmall hLpos.le
      have e : δ / (6 * L) * L = δ / 6 := by field_simp
      rw [e] at h
      nlinarith
    have hs_eq : s = (β : ℂ) + (t : ℂ) * Complex.I := by
      rw [hβdef, htdef]
      exact (Complex.re_add_im s).symm
    have hzβ : DirichletCharacter.LFunction chi3Dir226
        ((β : ℂ) + (t : ℂ) * Complex.I) = 0 := by
      rw [← hs_eq]; exact hz
    have hβσ : β < σ := by rw [hσdef]; linarith
    have hadd := additive_three_four_one_chi3_230 hσ1 t
    have hA' : (-(deriv (DirichletCharacter.LFunctionTrivChar 3) (σ : ℂ) /
          DirichletCharacter.LFunctionTrivChar 3 (σ : ℂ))).re
        ≤ 1 / (σ - 1) + C₁ := hsigma σ hσ1 hσ32
    have hσm1 : σ - 1 = δ / L := by rw [hσdef]; ring
    have hB' : (-(deriv (DirichletCharacter.LFunction chi3Dir226)
          ((σ : ℂ) + (t : ℂ) * Complex.I) /
          DirichletCharacter.LFunction chi3Dir226
          ((σ : ℂ) + (t : ℂ) * Complex.I))).re
        ≤ -(1 / (σ - β)) + Kc * L := by
      have hZ' := hZ β t σ ht' hzβ hβlt hβσ hσ1 hσ2 (by
        rw [hσm1, ← hLdef]
        have h2 : δ / L ≤ (1 / 2) / L := by gcongr
        have h3 : (1 : ℝ) / 2 / L = 1 / (2 * L) := by ring
        linarith)
      rw [← hLdef] at hZ'
      have h1 : -(deriv (DirichletCharacter.LFunction chi3Dir226)
            ((σ : ℂ) + (t : ℂ) * Complex.I) /
            DirichletCharacter.LFunction chi3Dir226
            ((σ : ℂ) + (t : ℂ) * Complex.I)).re
          ≤ -(1 / (σ - β) - Kc * L) := by linarith
      have h2 : -(1 / (σ - β) - Kc * L) = -(1 / (σ - β)) + Kc * L := by ring
      rw [Complex.neg_re]
      linarith
    have hC' : (-(deriv (DirichletCharacter.LFunctionTrivChar 3)
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) /
          DirichletCharacter.LFunctionTrivChar 3
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I))).re ≤ B * L := by
      have h := hthird σ t hσ1 hσ2 ht'
      rwa [← hLdef] at h
    have hcomb : 4 * (1 / (σ - β)) ≤ 3 * (1 / (σ - 1) + C₁)
        + 4 * (Kc * L) + B * L := by
      nlinarith [hadd, hA', hB', hC']
    have hσmβ : σ - β = (δ + (1 - β) * L) / L := by
      rw [hσdef]; field_simp; ring
    have hCL : (3 * C₁ + 4 * Kc * L + B * L) * δ < (3 / 7) * L := by
      have h1 : (3 * C₁ + 4 * Kc * L + B * L) * δ
          ≤ ((3 * C₁ + 4 * Kc + 2 * B) * δ) * L := by
        nlinarith [hL1.le, mul_nonneg hC₁ hδpos.le, mul_nonneg hKc hδpos.le,
          mul_nonneg hB hδpos.le]
      have h2 : ((3 * C₁ + 4 * Kc + 2 * B) * δ) * L < (3 / 7) * L :=
        mul_lt_mul_of_pos_right hδ27 hLpos
      linarith
    have hfinal : 4 * L / (δ + (1 - β) * L)
        ≤ 3 * L / δ + (3 * C₁ + 4 * Kc * L + B * L) := by
      have h2 : 4 * (1 / (σ - β))
          ≤ 3 * (1 / (σ - 1)) + (3 * C₁ + 4 * Kc * L + B * L) := by
        linarith [hcomb]
      rw [hσm1, hσmβ] at h2
      have e1 : (1 : ℝ) / ((δ + (1 - β) * L) / L) = L / (δ + (1 - β) * L) := by
        field_simp
      have e2 : (1 : ℝ) / (δ / L) = L / δ := by field_simp
      rw [e1, e2] at h2
      calc 4 * L / (δ + (1 - β) * L) = 4 * (L / (δ + (1 - β) * L)) := by ring
        _ ≤ 3 * (L / δ) + (3 * C₁ + 4 * Kc * L + B * L) := h2
        _ = 3 * L / δ + (3 * C₁ + 4 * Kc * L + B * L) := by ring
    exact four_div_lt_three_div_add hδpos hδ₁ h6 hL1.le hCL hfinal
  · exact chi3Dir226_LFunction_ne_zero_of_one_le_re hge

/-- **Existential conditional `1/log` width for `L(s, χ₃)` (Phase 230,
Tier B):** given `PrincipalPartChi230 Kc` for some `Kc ≥ 0` (OPEN), there is
`c > 0` with `L(s,χ₃) ≠ 0` for `|Im s| ≥ 2` and
`Re s ≥ 1 - c/log(|Im s|+2)`. The `σ`-term and third-slot constants are the
unconditional ones of §3. -/
theorem exists_Lchi3_zfr_of_principal230
    (hZ : ∃ Kc : ℝ, 0 ≤ Kc ∧ PrincipalPartChi230 Kc) :
    ∃ c : ℝ, 0 < c ∧ ∀ {s : ℂ}, 2 ≤ |s.im| →
      1 - c / Real.log (|s.im| + 2) ≤ s.re →
      DirichletCharacter.LFunction chi3Dir226 s ≠ 0 := by
  obtain ⟨Kc, hKc, hZ⟩ := hZ
  obtain ⟨C₁, hC₁, hsigma⟩ := sigmaTerm_principal3_230
  obtain ⟨B, hB, hthird⟩ := thirdSlot_principal3_230
  have hδpos : 0 < delta177 C₁ Kc B := delta177_pos hC₁ hKc hB
  refine ⟨delta177 C₁ Kc B / 6, div_pos hδpos (by norm_num), ?_⟩
  intro s ht hreg
  exact Lchi3_ne_zero_of_principal230 hB hKc hC₁ hZ hthird hsigma ht hreg

/-! ## 5. The continued `ζ_{ℚ(ω)}` factorises through `ζ₁·L(s,χ₃)` (Tier A)
and the combined `1/log` width (Tier B, conditional)

On `Re s > 1`, `zetaExtension K₃ κ s = (s-1)·ζ_{K₃}(s)
= (s-1)·ζ(s)·L(s,χ₃) = ζ₁(s)·L(s,χ₃)` (`riemannZeta₁` is entire). Both sides
are holomorphic on the connected half-plane `Re s > θ = 1/2`, so the identity
persists there by the identity theorem. A zero of the extension in the strip
is therefore a zero of `ζ` (excluded unconditionally by Phase 219) or of
`L(s,χ₃)` (excluded by §4 under the principal part). -/

/-- **`zetaExtension` for `ℚ(ω)` equals `ζ₁·L(s,χ₃)` on `Re s > θ`
(Phase 230, Tier A):** identity theorem from `Re s > 1`, where it is Phase 79
`zetaExtension_eq` composed with Phase 226
`dedekindZeta_three_factorization226`. -/
theorem zetaExtension_three_eq230 {κ θ C : ℝ} (hθ : θ < 1) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (CyclotomicField 3 ℚ) x) - κ * x| ≤ C * x ^ θ)
    {s : ℂ} (hs : θ < s.re) :
    zetaExtension (CyclotomicField 3 ℚ) κ s =
      riemannZeta₁ s * DirichletCharacter.LFunction chi3Dir226 s := by
  have hUopen : IsOpen {z : ℂ | θ < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hUconv : Convex ℝ {z : ℂ | θ < z.re} :=
    (convex_Ioi θ).linear_preimage Complex.reLm
  have hdiffU : DifferentiableOn ℂ (zetaExtension (CyclotomicField 3 ℚ) κ)
      {z : ℂ | θ < z.re} :=
    fun z hz => (differentiableAt_zetaExtension (CyclotomicField 3 ℚ)
      hC hbound hz).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ (zetaExtension (CyclotomicField 3 ℚ) κ)
      {z : ℂ | θ < z.re} :=
    hdiffU.analyticOnNhd hUopen
  have hg : AnalyticOnNhd ℂ
      (fun z : ℂ => riemannZeta₁ z * DirichletCharacter.LFunction chi3Dir226 z)
      {z : ℂ | θ < z.re} :=
    ((differentiable_riemannZeta₁.mul
      chi3Dir226_differentiable_LFunction).differentiableOn).analyticOnNhd hUopen
  have hev : zetaExtension (CyclotomicField 3 ℚ) κ =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => riemannZeta₁ z * DirichletCharacter.LFunction chi3Dir226 z) := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with z hz
    have hz1 : z ≠ 1 := by
      intro hzz
      rw [hzz] at hz
      simp at hz
    have hz1sub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hζ1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1]
      field_simp
    rw [zetaExtension_eq (CyclotomicField 3 ℚ) hθ hκ hC hbound hz,
      dedekindZeta_three_factorization226 hz, hζ1]
    ring
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf hg
    hUconv.isPreconnected (show (2 : ℂ) ∈ {z : ℂ | θ < z.re} by
      have h2re : ((2 : ℂ)).re = 2 := by simp
      show θ < ((2 : ℂ)).re
      rw [h2re]
      linarith) hev
  exact heq hs

/-- **Combined `1/log` width for the continued `ζ_{ℚ(ω)}` (Phase 230,
Tier B):** assuming `PrincipalPartChi230 Kc` for some `Kc ≥ 0` (the single
OPEN input of §4), there are `c > 0` and `κ > 0` (the Phase 90 counting
constant for `K₃`, `θ = 1/2`) such that
`zetaExtension (CyclotomicField 3 ℚ) κ s ≠ 0` whenever `|Im s| ≥ 2` and
`Re s ≥ 1 - c/log(|Im s|+2)`. The `ζ`-factor is excluded by the unconditional
Phase 219 sharp width; the `L(s,χ₃)`-factor by §4. The conclusion is about
the Phase 79 continuation, not Mathlib's `dedekindZeta` `LSeries`. -/
theorem exists_zetaExtension_three_ne_zero_log_width230
    (hZ : ∃ Kc : ℝ, 0 ≤ Kc ∧ PrincipalPartChi230 Kc) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ {s : ℂ}, 2 ≤ |s.im| →
      1 - c / Real.log (|s.im| + 2) ≤ s.re →
      zetaExtension (CyclotomicField 3 ℚ) κ s ≠ 0 := by
  obtain ⟨κ, hκ, C, hC, hbound⟩ :=
    idealCountingHyp_proved (K := CyclotomicField 3 ℚ)
  rw [finrank_three226] at hbound
  norm_num at hbound
  obtain ⟨c1, hc1, hL⟩ := exists_Lchi3_zfr_of_principal230 hZ
  obtain ⟨c2, hc2pos, hzeta⟩ := exists_sharpWidth173_unconditional219
  set c : ℝ := min (min c1 c2) (1 / 4) with hcdef
  have hcpos : 0 < c := lt_min (lt_min hc1 hc2pos) (by norm_num)
  have hc_le_c1 : c ≤ c1 := (min_le_left _ _).trans (min_le_left _ _)
  have hc_le_c2 : c ≤ c2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc14 : c ≤ 1 / 4 := min_le_right _ _
  refine ⟨c, κ, hcpos, hκ, ?_⟩
  intro s ht hreg
  have hlog1 : 1 < Real.log (|s.im| + 2) := by
    rw [Real.lt_log_iff_exp_lt (by linarith [abs_nonneg s.im])]
    linarith [Real.exp_one_lt_d9, ht]
  have hlogpos : (0 : ℝ) < Real.log (|s.im| + 2) := by linarith
  have hc_log_le : c / Real.log (|s.im| + 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ hlogpos]
    have h14 : (1 : ℝ) / 4 ≤ (1 / 4) * Real.log (|s.im| + 2) := by
      have h := mul_le_mul_of_nonneg_left hlog1.le (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      simpa using h
    linarith
  have hsθ : (1 : ℝ) / 2 < s.re := by linarith
  have hθ : (1 : ℝ) / 2 < 1 := by norm_num
  rw [zetaExtension_three_eq230 hθ hκ.le hC hbound hsθ]
  have hne1 : s ≠ 1 := by
    intro hzz
    rw [hzz] at ht
    simp only [Complex.one_im, abs_zero] at ht
    norm_num at ht
  have hregL : 1 - c1 / Real.log (|s.im| + 2) ≤ s.re := by
    have hle : c / Real.log (|s.im| + 2) ≤ c1 / Real.log (|s.im| + 2) := by
      have hmul := mul_le_mul_of_nonneg_right hc_le_c1
        (inv_nonneg.mpr hlogpos.le)
      simpa [div_eq_mul_inv] using hmul
    linarith
  have hregZ : 1 - c2 / Real.log (|s.im| + 2) ≤ s.re := by
    have hle : c / Real.log (|s.im| + 2) ≤ c2 / Real.log (|s.im| + 2) := by
      have hmul := mul_le_mul_of_nonneg_right hc_le_c2
        (inv_nonneg.mpr hlogpos.le)
      simpa [div_eq_mul_inv] using hmul
    linarith
  apply mul_ne_zero _ (hL ht hregL)
  intro hζ1zero
  have hζeq : riemannZeta s = (s - 1)⁻¹ * riemannZeta₁ s :=
    riemannZeta_eq_inv_sub_mul hne1
  rw [hζ1zero, mul_zero] at hζeq
  exact hzeta.2 s ht hregZ hζeq

/-- **The requested shape (Phase 230, Tier B):** `∃ c > 0`, the continued
`ζ_{ℚ(ω)}` (Phase 79 `zetaExtension` at the Phase 90 constant `κ`) does not
vanish for `|Im s| ≥ 2`, `Re s ≥ 1 - c/log(|Im s|+2)`, assuming the principal
part `PrincipalPartChi230` (§4, OPEN). This is
`exists_zetaExtension_three_ne_zero_log_width230` restated with the
quantifier order of the task deliverable. -/
theorem exists_zetaOmega_ne_zero_log_width230
    (hZ : ∃ Kc : ℝ, 0 ≤ Kc ∧ PrincipalPartChi230 Kc) :
    ∃ c : ℝ, 0 < c ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / Real.log (|s.im| + 2) ≤ s.re →
      zetaExtension (CyclotomicField 3 ℚ) κ s ≠ 0 := by
  obtain ⟨c, κ, hc, hκ, h⟩ := exists_zetaExtension_three_ne_zero_log_width230 hZ
  exact ⟨c, hc, κ, hκ, fun s ht hreg => h ht hreg⟩

end ProofGen.Erdos479
