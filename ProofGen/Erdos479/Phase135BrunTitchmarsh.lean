module

public import ProofGen.Erdos479.Phase133Hilbert
public import ProofGen.Erdos479.Phase131Parseval
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Erdős Problem 479: Phase 135 — Brun–Titchmarsh attempt (mean-value route)

**Gate outcome (read first — this is NOT the full Brun–Titchmarsh theorem).**
The target `π(X; q, a) ≪ X / (φ(q) log X)` uniform in `q ≤ X^{1-δ}` is
**not** proved here. What is proved, unconditionally and with explicit
constants, along the character-sum route (Route C of the phase plan):

1. **Mean-value bound for `ψ(X, χ)`** (`sum_prim_psiChi_norm_sq_le`):
   applying the sharp large sieve (`largeSieve_prim_sharp`, Phase 133,
   constant `8`) directly to the coefficients `a_n = Λ(n)`, using
   `Λ(n)² ≤ (log X) Λ(n)` and Chebyshev's `ψ(X) ≤ (log 4 + 4) X`:
   `∑_{q≤Q} ∑^*_χ ‖ψ(X, χ)‖² ≤ 96 (X + Q²) X log X`.
2. **Vaughan's identity** for `Λ`, in arithmetic-function form and
   pointwise (`vaughan_identity`, `vaughan_identity_apply`), with the
   usual truncation parameters `u, v`: `Λ` is the sum of a Type-I piece
   `μ_{≤u} * log`, a second Type-I piece `(μ − μ_{≤u}) * Λ_{≤v} * ζ`,
   and the bilinear Type-II piece `(μ − μ_{≤u}) * (Λ − Λ_{≤v}) * ζ`.
   For the first Type-I piece a weak explicit mean bound is proved
   (`vaughanTypeI1_abs_le`, `sum_prim_vaughanTypeI1_le`:
   `|a_n| ≤ u log X`, hence mean `≤ 8 (X + Q²) X (u log X)²`); the
   saving-strength Type-I₂/Type-II estimates are not formalised.
3. **Character decomposition** (`psiAP_eq_sum_char`): for `(a, q) = 1`,
   `ψ(X; q, a) = φ(q)⁻¹ ∑_χ conj(χ a) ψ(X, χ)`.
4. **Prime-modulus weak bound** (`psiAP_le_prime`): for prime `q`,
   `ψ(X; q, a) ≤ 12X/φ(q) + √(96 (X + q²) X log X / φ(q))`, by
   Cauchy–Schwarz over the non-principal characters (all primitive when
   `q` is prime, so the mean-value bound of item 1 applies at `Q = q`),
   and the resulting prime-counting bound `piAP_le_prime`.

**Why this is not Brun–Titchmarsh.** The classical proof needs the
Vaughan decomposition to estimate the *individual* pieces of
`ψ(X, χ)` in mean square with a logarithmic saving over the trivial
`∑ Λ(n)²` input used in item 1. Item 1 therefore gives an error term
of size `X √(log X / φ(q))`, which dominates the main term `X/φ(q)`
for large `q`: the final bound in item 4 has a `√φ(q)` and `√(log X)`
loss relative to Brun–Titchmarsh. It is a true uniform bound, strictly
stronger than the trivial `π(X; q, a) ≤ π(X)` when `φ(q) > log X`, but
it must not be cited as Brun–Titchmarsh. The remaining gap is exactly
the saving-strength Type-I₂/Type-II mean-value estimates for the
pieces of item 2 (Bombieri–Vinogradov-strength input), which is not
formalised here; the direct large-sieve application in item 1 shows
precisely where that saving would have to come from. The assembly in
items 3–4 is also restricted to prime modulus (for general `q` the
conductor-grouping step needs the prime-power correction
`∑_{(n,q)>1} Λ(n) ≪ ω(q) log X`, not formalised here), so the
`2ℓ`-modulus corollary for split-prime counting is not obtained.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

open scoped ArithmeticFunction

/-- `ψ(X, χ) = ∑_{n ≤ X} Λ(n) χ(n)`, as a complex number. -/
noncomputable def psiChi {q : ℕ} (X : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)

/-- `ψ(X; q, a) = ∑_{n ≤ X, n ≡ a (mod q)} Λ(n)`, as a real number. -/
noncomputable def psiAP (X q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => n ≡ a [MOD q]),
    ArithmeticFunction.vonMangoldt n

/-- `π(X; q, a) = #{p ≤ X : p prime, p ≡ a (mod q)}`, as a natural. -/
noncomputable def piAP (X q a : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD q])).card

/-- `log 4 ≤ 2` (via `log 2 ≤ 1`). -/
theorem log_four_le_two135 : Real.log 4 ≤ 2 := by
  have h2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have e : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [e, Real.log_pow]
    norm_num
  linarith

/-- Chebyshev's bound in the form `∑_{n ≤ X} Λ(n) ≤ 12 X` for `X ≥ 1`
(constant `log 4 + 4 ≤ 6`, and `X + 1 ≤ 2X`). -/
theorem sum_vonMangoldt_Icc_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n ≤ 12 * (X : ℝ) := by
  have hsub : Finset.Icc 1 X ⊆ Finset.range (X + 1) := by
    intro n hn
    simp only [Finset.mem_range]
    have h := (Finset.mem_Icc.mp hn).2
    omega
  have hle1 : ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n
      ≤ ∑ n ∈ Finset.range (X + 1), ArithmeticFunction.vonMangoldt n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hle2 := Chebyshev.sum_range_vonMangoldt_le (X + 1)
  have hc : Real.log 4 + 4 ≤ 6 := by linarith [log_four_le_two135]
  have hX1 : ((X + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
    have h : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    push_cast
    linarith
  calc ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n
      ≤ (Real.log 4 + 4) * ((X + 1 : ℕ) : ℝ) := hle1.trans hle2
    _ ≤ 6 * (2 * (X : ℝ)) := by
        apply mul_le_mul hc hX1 (by positivity) (by linarith [log_four_le_two135])
    _ = 12 * (X : ℝ) := by ring

/-- `∑_{n ≤ X} Λ(n)² ≤ 12 X log X` for `X ≥ 1`, from
`Λ(n) ≤ log n ≤ log X` on `n ≤ X` and Chebyshev's bound. -/
theorem sum_vonMangoldt_sq_Icc_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.vonMangoldt n) ^ 2
      ≤ 12 * (X : ℝ) * Real.log (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hterm : ∀ n ∈ Finset.Icc 1 X,
      (ArithmeticFunction.vonMangoldt n) ^ 2
        ≤ Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n := by
    intro n hn
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hle : ArithmeticFunction.vonMangoldt n ≤ Real.log (X : ℝ) := by
      calc ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log (X : ℝ) := by
            apply Real.log_le_log hnpos
            exact_mod_cast hnX
    have hnn := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    calc (ArithmeticFunction.vonMangoldt n) ^ 2
        = ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt n := by ring
      _ ≤ ArithmeticFunction.vonMangoldt n * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_left hle hnn
      _ = Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n := by ring
  calc ∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.vonMangoldt n) ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 X,
          Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum hterm
    _ = Real.log (X : ℝ) * ∑ n ∈ Finset.Icc 1 X,
          ArithmeticFunction.vonMangoldt n := by rw [Finset.mul_sum]
    _ ≤ Real.log (X : ℝ) * (12 * (X : ℝ)) := by
        apply mul_le_mul_of_nonneg_left (sum_vonMangoldt_Icc_le X hX)
        exact Real.log_nonneg (by exact_mod_cast hX)
    _ = 12 * (X : ℝ) * Real.log (X : ℝ) := by ring

/-- **Mean-value bound for `ψ(X, χ)` (direct sharp large sieve):**
`∑_{q≤Q} ∑^*_χ ‖ψ(X, χ)‖² ≤ 96 (X + Q²) X log X` for `X ≥ 1`.
This is `largeSieve_prim_sharp` (Phase 133, constant `8`) at
`a_n = Λ(n)`, with `∑ Λ(n)² ≤ 12 X log X`. See the header for why this
alone does not give Brun–Titchmarsh. -/
theorem sum_prim_psiChi_norm_sq_le (Q X : ℕ) (hX : 1 ≤ X) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then ‖psiChi X χ‖ ^ 2 else 0)
      ≤ 96 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ) := by
  have hnorm : ∀ n : ℕ, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ^ 2
      = (ArithmeticFunction.vonMangoldt n) ^ 2 := by
    intro n
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hsharp := largeSieve_prim_sharp Q X
    (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
  have hLHS : (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then ‖psiChi X χ‖ ^ 2 else 0)
      = ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ n ∈ Finset.Icc 1 X,
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)‖ ^ 2
        else 0 := rfl
  rw [hLHS]
  calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ n ∈ Finset.Icc 1 X,
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)‖ ^ 2
        else 0)
      ≤ 8 * ((X : ℝ) + (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Icc 1 X,
            ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ^ 2 := hsharp
    _ = 8 * ((X : ℝ) + (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.vonMangoldt n) ^ 2 := by
        congr 1
        exact Finset.sum_congr rfl fun n _ => hnorm n
    _ ≤ 8 * ((X : ℝ) + (Q : ℝ) ^ 2) * (12 * (X : ℝ) * Real.log (X : ℝ)) := by
        apply mul_le_mul_of_nonneg_left (sum_vonMangoldt_sq_Icc_le X hX)
        positivity
    _ = 96 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ) := by ring

/-- `ψ(X, χ)` for a general real coefficient sequence `a`. -/
noncomputable def psiChiOf {q : ℕ} (a : ℕ → ℝ) (X : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, ((a n : ℝ) : ℂ) * χ (n : ZMod q)

/-- The Möbius function as a real arithmetic function. -/
noncomputable def moebiusR : ArithmeticFunction ℝ :=
  (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

/-- `ζ` as a real arithmetic function. -/
noncomputable def zetaR : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

/-- Pointwise truncation of an arithmetic function at `T`:
`(truncAF T f) n = f n` if `n ≤ T`, else `0`. -/
noncomputable def truncAF (T : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ T then f n else 0, by
    show (if (0 : ℕ) ≤ T then f 0 else 0) = 0
    split_ifs with h
    · exact ArithmeticFunction.map_zero
    · rfl⟩

theorem truncAF_apply (T : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    truncAF T f n = if n ≤ T then f n else 0 := rfl

/-- Vaughan Type-I piece 1: `μ_{≤u} * log`. -/
noncomputable def vaughanTypeI1 (u : ℕ) : ArithmeticFunction ℝ :=
  truncAF u moebiusR * ArithmeticFunction.log

/-- Vaughan Type-I piece 2: `(μ − μ_{≤u}) * Λ_{≤v} * ζ`. -/
noncomputable def vaughanTypeI2 (u v : ℕ) : ArithmeticFunction ℝ :=
  (moebiusR - truncAF u moebiusR) * truncAF v ArithmeticFunction.vonMangoldt * zetaR

/-- Vaughan Type-II (bilinear) piece: `(μ − μ_{≤u}) * (Λ − Λ_{≤v}) * ζ`. -/
noncomputable def vaughanTypeII (u v : ℕ) : ArithmeticFunction ℝ :=
  (moebiusR - truncAF u moebiusR) *
    (ArithmeticFunction.vonMangoldt - truncAF v ArithmeticFunction.vonMangoldt) * zetaR

/-- **Vaughan's identity** (arithmetic-function form): for all truncation
parameters `u, v`,
`Λ = μ_{≤u} * log + (μ − μ_{≤u}) * Λ_{≤v} * ζ + (μ − μ_{≤u}) * (Λ − Λ_{≤v}) * ζ`.
Proof is ring algebra from `μ * log = Λ` and `log = Λ * ζ`. -/
theorem vaughan_identity (u v : ℕ) :
    ArithmeticFunction.vonMangoldt
      = vaughanTypeI1 u + vaughanTypeI2 u v + vaughanTypeII u v := by
  have hμlog : moebiusR * ArithmeticFunction.log
      = ArithmeticFunction.vonMangoldt :=
    ArithmeticFunction.moebius_mul_log_eq_vonMangoldt
  have hlog : ArithmeticFunction.log
      = ArithmeticFunction.vonMangoldt * zetaR :=
    ArithmeticFunction.vonMangoldt_mul_zeta.symm
  unfold vaughanTypeI1 vaughanTypeI2 vaughanTypeII
  calc ArithmeticFunction.vonMangoldt
      = moebiusR * ArithmeticFunction.log := hμlog.symm
    _ = truncAF u moebiusR * ArithmeticFunction.log
        + (moebiusR - truncAF u moebiusR) * ArithmeticFunction.log := by ring
    _ = truncAF u moebiusR * ArithmeticFunction.log
        + (moebiusR - truncAF u moebiusR) *
          (ArithmeticFunction.vonMangoldt * zetaR) := by rw [hlog]
    _ = truncAF u moebiusR * ArithmeticFunction.log
        + (moebiusR - truncAF u moebiusR) *
            truncAF v ArithmeticFunction.vonMangoldt * zetaR
        + (moebiusR - truncAF u moebiusR) *
            (ArithmeticFunction.vonMangoldt
              - truncAF v ArithmeticFunction.vonMangoldt) * zetaR := by ring

/-- Vaughan's identity, pointwise at `n`. -/
theorem vaughan_identity_apply (u v n : ℕ) :
    ArithmeticFunction.vonMangoldt n
      = vaughanTypeI1 u n + vaughanTypeI2 u v n + vaughanTypeII u v n := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (vaughan_identity u v)
  rw [add_apply, add_apply] at h
  exact h

/-- `ψ(X, χ)` split into its Vaughan Type-I/II pieces. -/
theorem psiChi_vaughan {q : ℕ} (u v X : ℕ) (χ : DirichletCharacter ℂ q) :
    psiChi X χ = psiChiOf (fun n => vaughanTypeI1 u n) X χ
      + psiChiOf (fun n => vaughanTypeI2 u v n) X χ
      + psiChiOf (fun n => vaughanTypeII u v n) X χ := by
  unfold psiChi psiChiOf
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [vaughan_identity_apply u v n]
  push_cast
  ring

/-- `ψ(X; q, a) ≥ 0` (sum of nonnegative terms). -/
theorem psiAP_nonneg (X q a : ℕ) : 0 ≤ psiAP X q a :=
  Finset.sum_nonneg fun _n _ => ArithmeticFunction.vonMangoldt_nonneg

/-- Triangle bound: `‖ψ(X, χ)‖ ≤ ∑_{n≤X} Λ(n)` for every character `χ`
(every character value has norm `≤ 1`). -/
theorem psiChi_norm_le {q : ℕ} (X : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖psiChi X χ‖ ≤ ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n := by
  unfold psiChi
  calc ‖∑ n ∈ Finset.Icc 1 X,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)‖
      ≤ ∑ n ∈ Finset.Icc 1 X,
          ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n := by
        apply Finset.sum_le_sum
        intro n _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have h1 : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
        have hnn := ArithmeticFunction.vonMangoldt_nonneg (n := n)
        calc ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod q)‖
            ≤ ArithmeticFunction.vonMangoldt n * 1 :=
              mul_le_mul_of_nonneg_left h1 hnn
          _ = ArithmeticFunction.vonMangoldt n := mul_one _

/-- **Character decomposition of `ψ(X; q, a)`:** for `(a, q) = 1` (as
`IsUnit (a : ZMod q)`),
`ψ(X; q, a) = φ(q)⁻¹ ∑_χ conj(χ a) ψ(X, χ)`. From Mathlib's
`residueClass_apply` and Phase 131's `conj_char_eq_inv_char`. -/
theorem psiAP_eq_sum_char {q : ℕ} [NeZero q] {a : ℕ}
    (ha : IsUnit (a : ZMod q)) (X : ℕ) :
    ((psiAP X q a : ℝ) : ℂ)
      = (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
          (starRingEnd ℂ) (χ (a : ZMod q)) * psiChi X χ := by
  have step1 : ((psiAP X q a : ℝ) : ℂ)
      = ∑ n ∈ Finset.Icc 1 X,
          ((ArithmeticFunction.vonMangoldt.residueClass (a : ZMod q) n : ℝ) : ℂ) := by
    unfold psiAP
    rw [Complex.ofReal_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n ≡ a [MOD q]
    · have hcast : (n : ZMod q) = (a : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff n a q).mpr hn
      rw [ite_eq_left hn]
      simp [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_of_mem, hcast]
    · have hcast : (n : ZMod q) ≠ (a : ZMod q) := by
        intro hh
        exact hn ((ZMod.natCast_eq_natCast_iff n a q).mp hh)
      rw [ite_eq_right hn]
      simp [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_of_notMem, hcast]
  rw [step1]
  simp_rw [ArithmeticFunction.vonMangoldt.residueClass_apply ha]
  calc (∑ n ∈ Finset.Icc 1 X, (q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          χ (a : ZMod q)⁻¹ * χ (n : ZMod q) *
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
      = (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
          ∑ n ∈ Finset.Icc 1 X,
            χ (a : ZMod q)⁻¹ * χ (n : ZMod q) *
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
    _ = (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
          (starRingEnd ℂ) (χ (a : ZMod q)) * psiChi X χ := by
        congr 1
        apply Finset.sum_congr rfl
        intro χ _
        rw [conj_char_eq_inv_char χ ha]
        unfold psiChi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring

/-- At a prime modulus, every non-principal character is primitive
(its conductor divides the prime `q`, and conductor `1` would force
`χ = 1`). -/
theorem isPrimitive_of_ne_one_prime {q : ℕ} [NeZero q] (hq : q.Prime)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : χ.IsPrimitive := by
  have hdvd := χ.conductor_dvd_level
  rcases (Nat.dvd_prime hq).mp hdvd with h1 | hqeq
  · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1) hχ
  · exact hqeq

/-- The primitive characters mod a prime `q` are exactly the
non-principal characters. -/
theorem filter_isPrimitive_prime {q : ℕ} [NeZero q] (hq : q.Prime) :
    Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
      = Finset.univ.erase (1 : DirichletCharacter ℂ q) := by
  ext χ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    ne_eq]
  constructor
  · intro hprim
    refine ⟨?_, trivial⟩
    intro hχ1
    subst hχ1
    rw [DirichletCharacter.isPrimitive_def,
      DirichletCharacter.conductor_one] at hprim
    have hq2 : 2 ≤ q := hq.two_le
    omega
  · intro hχ
    exact isPrimitive_of_ne_one_prime hq hχ.1

/-- **Prime-modulus weak Brun–Titchmarsh-type bound (with `√φ(q)` and
`√(log X)` losses — NOT Brun–Titchmarsh):** for prime `q`, `(a, q) = 1`,
`X ≥ 2`,
`ψ(X; q, a) ≤ 12X/φ(q) + √(96 (X + q²) X log X / φ(q))`.
The second term comes from Cauchy–Schwarz over the non-principal
characters and the mean-value bound `sum_prim_psiChi_norm_sq_le` at
`Q = q` (all non-principal characters mod a prime are primitive).
See the file header for the honest comparison with Brun–Titchmarsh. -/
theorem psiAP_le_prime {q X a : ℕ} (hq : q.Prime) (hX : 2 ≤ X)
    (ha : a.Coprime q) :
    psiAP X q a ≤ 12 * (X : ℝ) / (q.totient : ℝ)
      + Real.sqrt (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ)
          * Real.log (X : ℝ) / (q.totient : ℝ)) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have haunit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hφposℕ : 0 < q.totient := Nat.totient_pos.mpr hq.pos
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast hφposℕ
  have hX1 : 1 ≤ X := by omega
  -- cardinality of the character group
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [Fintype.card_eq_nat_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  -- principal term
  have hprinc : ‖psiChi X (1 : DirichletCharacter ℂ q)‖ ≤ 12 * (X : ℝ) :=
    (psiChi_norm_le X (1 : DirichletCharacter ℂ q)).trans
      (sum_vonMangoldt_Icc_le X hX1)
  -- mean bound at the single modulus q
  have hmean : (∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive), ‖psiChi X χ‖ ^ 2)
      ≤ 96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ) := by
    have hm := sum_prim_psiChi_norm_sq_le q X hX1
    have hsingle : (∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then ‖psiChi X χ‖ ^ 2 else 0)
        ≤ ∑ q' ∈ Finset.Icc 1 q, ∑ χ : DirichletCharacter ℂ q',
            if χ.IsPrimitive then ‖psiChi X χ‖ ^ 2 else 0 := by
      apply Finset.single_le_sum _ (Finset.mem_Icc.mpr ⟨hq.pos, le_refl q⟩)
      intro q' _
      apply Finset.sum_nonneg
      intro χ _
      split_ifs <;> positivity
    rw [← Finset.sum_filter] at hsingle
    exact hsingle.trans hm
  -- Cauchy–Schwarz over the non-principal characters
  have herase_eq : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖psiChi X χ‖ ^ 2)
      = ∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive), ‖psiChi X χ‖ ^ 2 := by
    rw [filter_isPrimitive_prime hq]
  have hcard_erase : ((Finset.univ.erase
        (1 : DirichletCharacter ℂ q)).card : ℝ) ≤ (q.totient : ℝ) := by
    have hc1 : (Finset.univ.erase (1 : DirichletCharacter ℂ q)).card
        = Fintype.card (DirichletCharacter ℂ q) - 1 :=
      Finset.card_erase_of_mem (Finset.mem_univ _)
    rw [hcard] at hc1
    rw [hc1]
    exact_mod_cast Nat.sub_le q.totient 1
  have hsq : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖psiChi X χ‖) ^ 2
      ≤ (q.totient : ℝ) * (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ)
          * Real.log (X : ℝ)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ.erase (1 : DirichletCharacter ℂ q))
      (fun _ => (1 : ℝ)) (fun χ => ‖psiChi X χ‖)
    have hsum_sq_le : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          ‖psiChi X χ‖ ^ 2)
        ≤ 96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ) :=
      herase_eq.symm ▸ hmean
    have hcard_sq : (∑ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          (1 : ℝ) ^ 2)
        ≤ (q.totient : ℝ) := by
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact hcard_erase
    calc (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            ‖psiChi X χ‖) ^ 2
        = (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            (1 : ℝ) * ‖psiChi X χ‖) ^ 2 := by simp
      _ ≤ (∑ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), (1 : ℝ) ^ 2)
            * (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
                ‖psiChi X χ‖ ^ 2) := hcs
      _ ≤ (q.totient : ℝ) * (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ)
            * Real.log (X : ℝ)) := by
          apply mul_le_mul hcard_sq hsum_sq_le
            (Finset.sum_nonneg fun χ _ => by positivity) hφpos.le
  have herase_sqrt : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖psiChi X χ‖)
      ≤ Real.sqrt ((q.totient : ℝ) * (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ)
          * Real.log (X : ℝ))) := by
    have hnn : 0 ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖psiChi X χ‖ :=
      Finset.sum_nonneg fun χ _ => norm_nonneg _
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hnn] at h
  -- total character sum bound
  have hsum_bound : ‖∑ χ : DirichletCharacter ℂ q,
        (starRingEnd ℂ) (χ (a : ZMod q)) * psiChi X χ‖
      ≤ 12 * (X : ℝ) + Real.sqrt ((q.totient : ℝ)
          * (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ))) := by
    have hsplit : (∑ χ : DirichletCharacter ℂ q, ‖psiChi X χ‖)
        = ‖psiChi X (1 : DirichletCharacter ℂ q)‖
          + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
              ‖psiChi X χ‖ :=
      (Finset.add_sum_erase Finset.univ (fun χ => ‖psiChi X χ‖)
        (Finset.mem_univ _)).symm
    calc ‖∑ χ : DirichletCharacter ℂ q,
            (starRingEnd ℂ) (χ (a : ZMod q)) * psiChi X χ‖
        ≤ ∑ χ : DirichletCharacter ℂ q,
            ‖(starRingEnd ℂ) (χ (a : ZMod q)) * psiChi X χ‖ := norm_sum_le _ _
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖psiChi X χ‖ := by
          apply Finset.sum_le_sum
          intro χ _
          rw [norm_mul, Complex.norm_conj]
          have h1 : ‖χ (a : ZMod q)‖ ≤ 1 := χ.norm_le_one _
          have hnn : 0 ≤ ‖psiChi X χ‖ := norm_nonneg _
          calc ‖χ (a : ZMod q)‖ * ‖psiChi X χ‖ ≤ 1 * ‖psiChi X χ‖ :=
                mul_le_mul_of_nonneg_right h1 hnn
            _ = ‖psiChi X χ‖ := one_mul _
      _ = ‖psiChi X (1 : DirichletCharacter ℂ q)‖
          + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
              ‖psiChi X χ‖ := hsplit
      _ ≤ 12 * (X : ℝ) + Real.sqrt ((q.totient : ℝ)
            * (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ)
              * Real.log (X : ℝ))) :=
          add_le_add hprinc herase_sqrt
  -- assemble
  have hMnn : 0 ≤ 96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ) := by
    have hlog : 0 ≤ Real.log (X : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    positivity
  have hsqrt_id : Real.sqrt ((q.totient : ℝ)
        * (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ)))
        / (q.totient : ℝ)
      = Real.sqrt (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ)
          * Real.log (X : ℝ) / (q.totient : ℝ)) := by
    rw [Real.sqrt_mul hφpos.le, Real.sqrt_div hMnn]
    rw [div_eq_div_iff hφpos.ne' (Real.sqrt_pos.mpr hφpos).ne']
    calc Real.sqrt (q.totient : ℝ)
          * Real.sqrt (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ))
          * Real.sqrt (q.totient : ℝ)
        = Real.sqrt (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ))
            * (Real.sqrt (q.totient : ℝ) * Real.sqrt (q.totient : ℝ)) := by ring
      _ = Real.sqrt (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ))
            * (q.totient : ℝ) := by
          rw [Real.mul_self_sqrt hφpos.le]
  calc psiAP X q a = ‖((psiAP X q a : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (psiAP_nonneg X q a)]
    _ = ‖(q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
          (starRingEnd ℂ) (χ (a : ZMod q)) * psiChi X χ‖ := by
        rw [psiAP_eq_sum_char haunit X]
    _ = (q.totient : ℝ)⁻¹ * ‖∑ χ : DirichletCharacter ℂ q,
          (starRingEnd ℂ) (χ (a : ZMod q)) * psiChi X χ‖ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ (q.totient : ℝ)⁻¹ * (12 * (X : ℝ) + Real.sqrt ((q.totient : ℝ)
          * (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ = 12 * (X : ℝ) / (q.totient : ℝ)
          + Real.sqrt (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ)
              * Real.log (X : ℝ) / (q.totient : ℝ)) := by
        rw [mul_add, div_eq_inv_mul, ← hsqrt_id]
        congr 1
        rw [div_eq_inv_mul]

/-- `ψ(X; q, a)` is at most the full `∑_{n≤X} Λ(n)` (nonnegative terms). -/
theorem psiAP_le_sum_vonMangoldt (X q a : ℕ) :
    psiAP X q a ≤ ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _n _ _ => ArithmeticFunction.vonMangoldt_nonneg)

/-- **From a `ψ(X; q, a)` bound to a `π(X; q, a)` bound** (split primes
at `√X`, where `log p ≥ (1/2) log X`): if `ψ(X; q, a) ≤ B` and `X ≥ 2`,
then `π(X; q, a) ≤ √X + B / ((1/2) log X)`. -/
theorem piAP_le_of_psiAP_le {X q a : ℕ} (hX : 2 ≤ X) {B : ℝ}
    (hB : psiAP X q a ≤ B) :
    (piAP X q a : ℝ) ≤ Real.sqrt (X : ℝ) + B / ((1 / 2) * Real.log (X : ℝ)) := by
  set P : Finset ℕ := (Finset.Icc 1 X).filter
    (fun p : ℕ => p.Prime ∧ p ≡ a [MOD q]) with hPdef
  have hcpos : (0 : ℝ) < (1 / 2) * Real.log (X : ℝ) := by
    have hlog : 0 < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    positivity
  -- θ(X; q, a) ≤ ψ(X; q, a)
  have hθ : (∑ p ∈ P, Real.log (p : ℝ)) ≤ psiAP X q a := by
    have hEq : (∑ p ∈ P, Real.log (p : ℝ))
        = ∑ p ∈ P, ArithmeticFunction.vonMangoldt p := by
      apply Finset.sum_congr rfl
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
      rw [← ArithmeticFunction.vonMangoldt_apply_prime hpp]
    rw [hEq]
    unfold psiAP
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp'.1, hp'.2.2⟩
    · intro p _ _
      exact ArithmeticFunction.vonMangoldt_nonneg
  -- √X < p for p > Nat.sqrt X, as reals
  have hsqrt_lt : ∀ p : ℕ, Nat.sqrt X < p → Real.sqrt (X : ℝ) ≤ (p : ℝ) := by
    intro p hp
    have h1 : (X : ℝ) < ((Nat.sqrt X : ℝ) + 1) ^ 2 := by
      have hnat : X < (Nat.sqrt X + 1) ^ 2 := by
        have h := Nat.lt_succ_sqrt X
        rw [Nat.succ_eq_add_one] at h
        rw [pow_two]
        exact h
      have hcast : ((Nat.sqrt X + 1 : ℕ) : ℝ) ^ 2 = ((Nat.sqrt X : ℝ) + 1) ^ 2 := by
        push_cast
        ring
      rw [← hcast]
      exact_mod_cast hnat
    have h2 : Real.sqrt (X : ℝ) < (Nat.sqrt X : ℝ) + 1 := by
      rw [Real.sqrt_lt (by positivity) (by positivity)]
      exact h1
    have h3 : (Nat.sqrt X : ℝ) + 1 ≤ (p : ℝ) := by
      have h4 : Nat.sqrt X + 1 ≤ p := hp
      have h5 : (((Nat.sqrt X + 1 : ℕ)) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h4
      push_cast at h5
      linarith [h5]
    exact h2.le.trans h3
  -- small primes: at most √X of them
  have hsmall_card : (P.filter (fun p : ℕ => p ≤ Nat.sqrt X)).card ≤ Nat.sqrt X := by
    have hsub : P.filter (fun p : ℕ => p ≤ Nat.sqrt X)
        ⊆ Finset.Icc 1 (Nat.sqrt X) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpP := Finset.mem_filter.mp hp'.1
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpP.1).1, hp'.2⟩
    calc (P.filter (fun p : ℕ => p ≤ Nat.sqrt X)).card
        ≤ (Finset.Icc 1 (Nat.sqrt X)).card := Finset.card_le_card hsub
      _ = Nat.sqrt X := by simp [Nat.card_Icc]
  have hsmall : ((P.filter (fun p : ℕ => p ≤ Nat.sqrt X)).card : ℝ)
      ≤ Real.sqrt (X : ℝ) := by
    have hsqle : ((Nat.sqrt X : ℝ)) ^ 2 ≤ (X : ℝ) := by
      have hnat : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
      have hcast : ((Nat.sqrt X * Nat.sqrt X : ℕ) : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      nlinarith [hcast, sq_nonneg (Nat.sqrt X : ℝ)]
    have hle : ((Nat.sqrt X : ℝ)) ≤ Real.sqrt (X : ℝ) := by
      have h := Real.sqrt_le_sqrt hsqle
      rwa [Real.sqrt_sq (by positivity)] at h
    exact (by exact_mod_cast hsmall_card : ((P.filter
      (fun p : ℕ => p ≤ Nat.sqrt X)).card : ℝ) ≤ ((Nat.sqrt X : ℕ) : ℝ)).trans hle
  -- large primes: each contributes ≥ (1/2) log X to θ
  have hlarge : ((P.filter (fun p : ℕ => Nat.sqrt X < p)).card : ℝ)
        * ((1 / 2) * Real.log (X : ℝ))
      ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
    calc ((P.filter (fun p : ℕ => Nat.sqrt X < p)).card : ℝ)
          * ((1 / 2) * Real.log (X : ℝ))
        = ∑ _p ∈ P.filter (fun p : ℕ => Nat.sqrt X < p),
            (1 / 2) * Real.log (X : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P.filter (fun p : ℕ => Nat.sqrt X < p), Real.log (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hlogsqrt : Real.log (Real.sqrt (X : ℝ))
              = (1 / 2) * Real.log (X : ℝ) := by
            rw [Real.log_sqrt (by positivity)]
            ring
          rw [← hlogsqrt]
          apply Real.log_le_log (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < X)))
          exact hsqrt_lt p hp'.2
      _ ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p hp _
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
          exact Real.log_nonneg (by exact_mod_cast hpp.pos)
  have hlarge_le : ((P.filter (fun p : ℕ => Nat.sqrt X < p)).card : ℝ)
      ≤ B / ((1 / 2) * Real.log (X : ℝ)) :=
    (le_div_iff₀ hcpos).mpr (hlarge.trans (hθ.trans hB))
  -- assemble the card split
  have hsplit : P.card = (P.filter (fun p : ℕ => p ≤ Nat.sqrt X)).card
      + (P.filter (fun p : ℕ => Nat.sqrt X < p)).card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := P) (p := fun p : ℕ => p ≤ Nat.sqrt X)
    rw [← h]
    congr 1
    congr 1
    apply Finset.filter_congr
    intro p _
    simp [not_le]
  have hpi : (piAP X q a : ℝ)
      = ((P.filter (fun p : ℕ => p ≤ Nat.sqrt X)).card : ℝ)
        + ((P.filter (fun p : ℕ => Nat.sqrt X < p)).card : ℝ) := by
    unfold piAP
    rw [← hPdef, hsplit]
    push_cast
    ring
  rw [hpi]
  exact add_le_add hsmall hlarge_le

/-- **Prime-modulus `π(X; q, a)` bound with `√φ(q)`, `√(log X)` losses**
(not Brun–Titchmarsh; see header): for prime `q`, `(a, q) = 1`, `X ≥ 2`,
`π(X; q, a) ≤ √X + (12X/φ(q) + √(96 (X + q²) X log X / φ(q))) / ((1/2) log X)`. -/
theorem piAP_le_prime {q X a : ℕ} (hq : q.Prime) (hX : 2 ≤ X)
    (ha : a.Coprime q) :
    (piAP X q a : ℝ) ≤ Real.sqrt (X : ℝ)
      + (12 * (X : ℝ) / (q.totient : ℝ)
        + Real.sqrt (96 * ((X : ℝ) + (q : ℝ) ^ 2) * (X : ℝ)
            * Real.log (X : ℝ) / (q.totient : ℝ)))
        / ((1 / 2) * Real.log (X : ℝ)) :=
  piAP_le_of_psiAP_le hX (psiAP_le_prime hq hX ha)

/-- Trivial uniform bound (baseline, all `q, a`): for `X ≥ 2`,
`π(X; q, a) ≤ √X + 12X / ((1/2) log X)`, from `ψ(X; q, a) ≤ ψ(X) ≤ 12X`.
The prime-modulus bound `piAP_le_prime` improves this exactly when
`φ(q)` is large. -/
theorem piAP_le_trivial {X q a : ℕ} (hX : 2 ≤ X) :
    (piAP X q a : ℝ) ≤ Real.sqrt (X : ℝ)
      + (12 * (X : ℝ)) / ((1 / 2) * Real.log (X : ℝ)) :=
  piAP_le_of_psiAP_le hX
    ((psiAP_le_sum_vonMangoldt X q a).trans
      (sum_vonMangoldt_Icc_le X (by omega)))

/-- Pointwise bound for the first Vaughan piece: for `n ≤ X`,
`|vaughanTypeI1 u n| ≤ u log X`. The convolution is a sum over the
divisors antidiagonal of `n`; only pairs with first component `≤ u`
survive the truncation, there are at most `u` of them, and each term
is at most `log X` in absolute value. -/
theorem vaughanTypeI1_abs_le (u : ℕ) {X n : ℕ} (hn : n ∈ Finset.Icc 1 X) :
    |vaughanTypeI1 u n| ≤ (u : ℝ) * Real.log (X : ℝ) := by
  obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
  have hXnn : (0 : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hterm : ∀ x ∈ n.divisorsAntidiagonal,
      |truncAF u moebiusR x.1 * ArithmeticFunction.log x.2|
        ≤ if x.1 ≤ u then Real.log (X : ℝ) else 0 := by
    intro x hx
    obtain ⟨hx1, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    by_cases hdu : x.1 ≤ u
    · rw [ite_eq_left hdu]
      have hdpos : 0 < x.1 := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0] at hx1
        simp at hx1
        omega)
      have hepos : 0 < x.2 := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0] at hx1
        simp at hx1
        omega)
      have he_le : x.2 ≤ X := by
        calc x.2 ≤ x.1 * x.2 := Nat.le_mul_of_pos_left x.2 hdpos
          _ = n := hx1
          _ ≤ X := hnX
      have htrunc : truncAF u moebiusR x.1 = moebiusR x.1 := by
        rw [truncAF_apply, ite_eq_left hdu]
      rw [htrunc, ArithmeticFunction.log_apply, abs_mul]
      have hμ : |moebiusR x.1| ≤ 1 := by
        have e : moebiusR x.1 = ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) := by
          unfold moebiusR
          rw [ArithmeticFunction.intCoe_apply]
        rw [e, ← Int.cast_abs]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hlog : |Real.log (x.2 : ℝ)| ≤ Real.log (X : ℝ) := by
        rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hepos))]
        exact Real.log_le_log (by exact_mod_cast hepos) (by exact_mod_cast he_le)
      calc |moebiusR x.1| * |Real.log (x.2 : ℝ)|
          ≤ 1 * Real.log (X : ℝ) :=
            mul_le_mul hμ hlog (abs_nonneg _) (by norm_num)
        _ = Real.log (X : ℝ) := one_mul _
    · rw [ite_eq_right hdu]
      have htrunc : truncAF u moebiusR x.1 = 0 := by
        rw [truncAF_apply, ite_eq_right hdu]
      rw [htrunc]
      simp
  have huniv : ∀ x ∈ n.divisorsAntidiagonal, x.1 ≤ u → x.1 ∈ Finset.Icc 1 u := by
    intro x hx hdu
    obtain ⟨hx1, hxn0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hdpos : 0 < x.1 := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0] at hx1
      simp at hx1
      omega)
    exact Finset.mem_Icc.mpr ⟨hdpos, hdu⟩
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1)
      ↑(n.divisorsAntidiagonal.filter (fun x => x.1 ≤ u)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    obtain ⟨hx1, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx.1
    obtain ⟨hy1, -⟩ := Nat.mem_divisorsAntidiagonal.mp hy.1
    have hxpos : 0 < x.1 := (Finset.mem_Icc.mp (huniv x hx.1 hx.2)).1
    have hxy' : x.1 = y.1 := hxy
    have e : x.1 * x.2 = x.1 * y.2 := by rw [hx1, ← hy1, ← hxy']
    have h2 : x.2 = y.2 := Nat.mul_left_cancel hxpos e
    exact Prod.ext hxy' h2
  have hcard_le : (n.divisorsAntidiagonal.filter (fun x => x.1 ≤ u)).card ≤ u := by
    have hle := Finset.card_le_card_of_injOn (fun x : ℕ × ℕ => x.1)
      (by
        intro x hx
        have hx' := Finset.mem_filter.mp hx
        exact huniv x hx'.1 hx'.2) hinj
    calc (n.divisorsAntidiagonal.filter (fun x => x.1 ≤ u)).card
        ≤ (Finset.Icc 1 u).card := hle
      _ = u := by simp [Nat.card_Icc]
  unfold vaughanTypeI1
  rw [ArithmeticFunction.mul_apply]
  calc |∑ x ∈ n.divisorsAntidiagonal,
          truncAF u moebiusR x.1 * ArithmeticFunction.log x.2|
      ≤ ∑ x ∈ n.divisorsAntidiagonal,
          |truncAF u moebiusR x.1 * ArithmeticFunction.log x.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ n.divisorsAntidiagonal,
          (if x.1 ≤ u then Real.log (X : ℝ) else 0) :=
        Finset.sum_le_sum hterm
    _ = ((n.divisorsAntidiagonal.filter (fun x => x.1 ≤ u)).card : ℝ)
          * Real.log (X : ℝ) := by
        rw [← Finset.sum_filter]
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (u : ℝ) * Real.log (X : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hXnn
        exact_mod_cast hcard_le

/-- **Weak Type-I₁ mean bound:** via `vaughanTypeI1_abs_le` and the sharp
large sieve,
`∑_{q≤Q} ∑^*_χ ‖ψ_{TypeI₁}(X, χ)‖² ≤ 8 (X + Q²) X (u log X)²`.
This is far weaker than the Type-I bounds used in the
Bombieri–Vinogradov proof (which exploit `∑_{d|n} log(n/d)` cancellation
in `d`); it is recorded as the explicit first step beyond the identity. -/
theorem sum_prim_vaughanTypeI1_le (Q u X : ℕ) (hX : 1 ≤ X) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then ‖psiChiOf (fun n => vaughanTypeI1 u n) X χ‖ ^ 2
      else 0)
      ≤ 8 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ)
          * ((u : ℝ) * Real.log (X : ℝ)) ^ 2 := by
  have hXnn : (0 : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hX)
  have hcoeff : ∑ n ∈ Finset.Icc 1 X, (vaughanTypeI1 u n) ^ 2
      ≤ (X : ℝ) * ((u : ℝ) * Real.log (X : ℝ)) ^ 2 := by
    calc ∑ n ∈ Finset.Icc 1 X, (vaughanTypeI1 u n) ^ 2
        ≤ ∑ _n ∈ Finset.Icc 1 X, ((u : ℝ) * Real.log (X : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum
          intro n hn
          have h := vaughanTypeI1_abs_le u hn
          have hcnn : (0 : ℝ) ≤ (u : ℝ) * Real.log (X : ℝ) := by positivity
          calc (vaughanTypeI1 u n) ^ 2 = |vaughanTypeI1 u n| ^ 2 := by
                rw [sq_abs]
            _ ≤ ((u : ℝ) * Real.log (X : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = (X : ℝ) * ((u : ℝ) * Real.log (X : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc]
          simp [nsmul_eq_mul]
  have hsharp := largeSieve_prim_sharp Q X
    (fun n => ((vaughanTypeI1 u n : ℝ) : ℂ))
  have hnorm : ∀ n : ℕ, ‖((vaughanTypeI1 u n : ℝ) : ℂ)‖ ^ 2
      = (vaughanTypeI1 u n) ^ 2 := by
    intro n
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then ‖psiChiOf (fun n => vaughanTypeI1 u n) X χ‖ ^ 2
        else 0)
      ≤ 8 * ((X : ℝ) + (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Icc 1 X, ‖((vaughanTypeI1 u n : ℝ) : ℂ)‖ ^ 2 := hsharp
    _ = 8 * ((X : ℝ) + (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Icc 1 X, (vaughanTypeI1 u n) ^ 2 := by
        congr 1
        exact Finset.sum_congr rfl fun n _ => hnorm n
    _ ≤ 8 * ((X : ℝ) + (Q : ℝ) ^ 2)
          * ((X : ℝ) * ((u : ℝ) * Real.log (X : ℝ)) ^ 2) := by
        apply mul_le_mul_of_nonneg_left hcoeff
        positivity
    _ = 8 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ)
          * ((u : ℝ) * Real.log (X : ℝ)) ^ 2 := by ring

end ProofGen.Erdos479
