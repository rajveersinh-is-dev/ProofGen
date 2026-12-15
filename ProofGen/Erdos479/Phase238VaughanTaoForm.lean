module

public import ProofGen.Erdos479.Phase237BVLevelSum
public import ProofGen.Erdos479.Phase166BV
public import ProofGen.Erdos479.Phase133Hilbert
public import ProofGen.Erdos479.Phase135BrunTitchmarsh

/-!
# Erdős Problem 479: Phase 238 — the Type II estimate in Tao (254A Notes 3, Thm 16) form

## Motivation (from the literature reassessment)

`research/accelerators/LITERATURE_FINDINGS.md`, Round 1B item 5: in the modern
Gallagher–Vaughan proof of Bombieri–Vinogradov (Tao, 254A Notes 3, Theorems 16–17)
the Type II estimate is an **`L²` large-sieve statement only** (the square of the
bilinear character sum is factorised, `χ(mn) = χ(m)χ(n)`, and the sharp large
sieve is applied to one factor at a time).  It is *weaker* than the tree's blocking
`UniformVaughanPieceMeanHyp166` (Phase 166), which demands Bombieri–Vinogradov
strength for each Vaughan piece separately.  The suggested unblocking step is to
reformulate our piece-mean target in that `L²` form.  This file does the
reformulation and proves exactly what the large sieve gives.

## What is proved here

1. **§1** `SharpLargeSieve238`: the Phase 133 sharp large sieve
   (`largeSieve_prim_sharp`, no logarithm) as a named Prop, and its proof
   `sharpLargeSieve238`.
2. **§2** `TypeIIL2Form238 K` (Tao Thm 16 shape, explicit constant):
   for all `Q, D, E`, boxes `S ⊆ [1,D]`, `T ⊆ [1,E]` and complex `α, β`,
   `∑_{q≤Q}∑^*_χ ‖∑_{m∈S}∑_{n∈T} α_mβ_nχ(mn)‖² ≤ K·D·(E+Q²)·∑_S‖α‖²·∑_T‖β‖²`,
   with `VaughanTypeII_L2_238 := TypeIIL2Form238 8`.  Proved from the sharp large
   sieve (`typeIIL2Form238_of_sieve`, `vaughanTypeII_L2_of_largeSieve238`) and hence
   unconditionally (`vaughanTypeII_L2_238_proved`).  The symmetric form
   (`E·(D+Q²)`) and the min form are also proved.
3. **§3** the `primMeanSq166` bridge: the Tao-Thm-16-form estimate
   `TypeIIL2Form238 K` bounds the weighted primitive mean square of a
   box-convolution coefficient sequence by `K·D·(E+Q²)·(∑_S‖α‖²)·(∑_T‖β‖²)`
   (`primMeanSq166_bilinCoeff_le238`), via the exact character-sum identity
   `psiChiOf_bilinCoeff238`; at `K = 8` this is
   `primMeanSq166_bilinCoeff_le_of_sieve238`.
4. **§4** the chain to the Phase 237 target: with the two Type I pieces left as the
   named input `TypeIPieceL2Hyp238` (Siegel–Walfisz strength, **open**) and the
   Type II piece at target scale `TypeIIPieceL2Hyp238`,
   `psiMeanSqHyp166_of_typeI_typeII238` proves
   `PsiMeanSqHyp166 (3·(2K₁ + K₂)) A`.
   The Type II piece estimate follows from a coefficient `ℓ²` input
   (`typeIIPieceL2Hyp238_of_coeffL2`), the box form meets the target scale for
   box convolutions under the explicit numeric condition of
   `primMeanSq166_bilinCoeff_target_of_largeSieve238`, and
   `boxRoute_shortfall238` records the honest constant comparison: with a
   coefficient `ℓ²` norm of size `X log²X` the box route can only reach
   `Q·(log X)^{2A+2} ≤ K/8`, i.e. it does **not** cover the
   Bombieri–Vinogradov range `Q ≤ √X/(log X)^{A+1}`.

## What remains open

`TypeIPieceL2Hyp238` (Siegel–Walfisz for the two Type I pieces) and the
coefficient `ℓ²` bound at the scale `X/Q` needed to turn the large sieve into
`TypeIIPieceL2Hyp238` at target scale.  Neither is proved here; no Bombieri–
Vinogradov estimate is claimed.  Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The sharp large sieve as an explicit input -/

/-- **Sharp large sieve (Phase 133 `largeSieve_prim_sharp`) as a named Prop:**
for every `Q, N` and every coefficient sequence `a`,
`∑_{q≤Q}∑^*_χ ‖∑_{n≤N} a_nχ(n)‖² ≤ 8(N+Q²)∑_{n≤N}‖a_n‖²` (no logarithm). -/
def SharpLargeSieve238 : Prop :=
  ∀ (Q N : ℕ) (a : ℕ → ℂ),
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q)‖ ^ 2
      else 0)
    ≤ 8 * ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2

/-- The sharp large sieve holds (Phase 133). -/
theorem sharpLargeSieve238 : SharpLargeSieve238 :=
  fun Q N a => largeSieve_prim_sharp Q N a

/-! ## 2. Tao Thm 16 form: the Type II `L²` estimate -/

/-- **Tao-Thm-16-form Type II `L²` estimate (constant `K`).** For all `Q, D, E`,
boxes `S ⊆ [1,D]`, `T ⊆ [1,E]` and coefficient sequences `α, β : ℕ → ℂ`:

`∑_{q≤Q}∑^*_χ ‖∑_{m∈S}∑_{n∈T} α_mβ_nχ(mn)‖² ≤ K·D·(E+Q²)·(∑_S‖α‖²)·(∑_T‖β‖²)`.

The bilinear character sum is the product `(∑_m α_mχ(m))(∑_n β_nχ(n))`
(factorised squares, `χ(mn) = χ(m)χ(n)`), and the `β`-factor is estimated by the
large sieve. -/
def TypeIIL2Form238 (K : ℝ) : Prop :=
  ∀ (Q D E : ℕ) (S T : Finset ℕ) (α β : ℕ → ℂ),
    S ⊆ Finset.Icc 1 D → T ⊆ Finset.Icc 1 E →
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
      else 0)
    ≤ K * (D : ℝ) * ((E : ℝ) + (Q : ℝ) ^ 2)
        * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2)

/-- **The Tao-Thm-16-form Type II input used below** (`K = 8`, the Phase 133
large-sieve constant): `VaughanTypeII_L2_238 = TypeIIL2Form238 8`. -/
abbrev VaughanTypeII_L2_238 : Prop := TypeIIL2Form238 8

/-- **Type II `L²` estimate from the sharp large sieve** (`K = 8`): the
`β`-character sum is estimated by the large sieve on `T ⊆ [1,E]`, the
`α`-character sum by Cauchy–Schwarz (`|S| ≤ D`), and `χ(mn) = χ(m)χ(n)`
factorises the square. -/
theorem typeIIL2Form238_of_sieve (h : SharpLargeSieve238) : TypeIIL2Form238 8 := by
  intro Q D E S T α β hS hT
  have hSαnn : 0 ≤ ∑ m ∈ S, ‖α m‖ ^ 2 :=
    Finset.sum_nonneg fun m _ => by positivity
  have hTβnn : 0 ≤ ∑ n ∈ T, ‖β n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  have hcard : (S.card : ℝ) ≤ (D : ℝ) := by
    have h1 : S.card ≤ (Finset.Icc 1 D).card := Finset.card_le_card hS
    have h2 : (Finset.Icc 1 D).card = D := by simp [Nat.card_Icc]
    have h3 : S.card ≤ D := by omega
    exact_mod_cast h3
  set β' : ℕ → ℂ := fun n => if n ∈ T then β n else 0 with hβ'def
  have hB_eq : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      (∑ n ∈ Finset.Icc 1 E, β' n * χ (n : ZMod q))
        = ∑ n ∈ T, β n * χ (n : ZMod q) := by
    intro q χ
    calc (∑ n ∈ Finset.Icc 1 E, β' n * χ (n : ZMod q))
        = ∑ n ∈ T, β' n * χ (n : ZMod q) :=
          (Finset.sum_subset hT (fun n _ hnT => by simp [hβ'def, hnT])).symm
      _ = ∑ n ∈ T, β n * χ (n : ZMod q) := by
          apply Finset.sum_congr rfl
          intro n hn
          simp [hβ'def, hn]
  have hβsq_eq : (∑ n ∈ Finset.Icc 1 E, ‖β' n‖ ^ 2)
      = ∑ n ∈ T, ‖β n‖ ^ 2 := by
    calc (∑ n ∈ Finset.Icc 1 E, ‖β' n‖ ^ 2)
        = ∑ n ∈ T, ‖β' n‖ ^ 2 :=
          (Finset.sum_subset hT (fun n _ hnT => by simp [hβ'def, hnT])).symm
      _ = ∑ n ∈ T, ‖β n‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro n hn
          simp [hβ'def, hn]
  have hBmean : (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then ‖∑ n ∈ T, β n * χ (n : ZMod q)‖ ^ 2 else 0)
      ≤ 8 * ((E : ℝ) + (Q : ℝ) ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) := by
    have hs := h Q E β'
    have heq : (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then
            ‖∑ n ∈ Finset.Icc 1 E, β' n * χ (n : ZMod q)‖ ^ 2 else 0)
        = ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then ‖∑ n ∈ T, β n * χ (n : ZMod q)‖ ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro χ _
      by_cases hp : χ.IsPrimitive <;> simp [hp, hB_eq χ]
    rw [heq, hβsq_eq] at hs
    exact hs
  have hterm : ∀ q ∈ Finset.Icc 1 Q, ∀ χ : DirichletCharacter ℂ q,
      (if χ.IsPrimitive then
        ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2 else 0)
      ≤ ((S.card : ℝ) * ∑ m ∈ S, ‖α m‖ ^ 2)
        * (if χ.IsPrimitive then ‖∑ n ∈ T, β n * χ (n : ZMod q)‖ ^ 2 else 0) := by
    intro q _ χ
    by_cases hp : χ.IsPrimitive
    · simp only [hp, ite_true]
      rw [bilinCharSum_eq_mul χ S T α β, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (norm_charSum_sq_le χ S α) (by positivity)
    · simp [hp]
  calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2 else 0)
      ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          ((S.card : ℝ) * ∑ m ∈ S, ‖α m‖ ^ 2)
            * (if χ.IsPrimitive then ‖∑ n ∈ T, β n * χ (n : ZMod q)‖ ^ 2 else 0) :=
        Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun χ _ => hterm q hq χ
    _ = ((S.card : ℝ) * ∑ m ∈ S, ‖α m‖ ^ 2)
          * (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
              if χ.IsPrimitive then ‖∑ n ∈ T, β n * χ (n : ZMod q)‖ ^ 2 else 0) := by
        simp only [← Finset.mul_sum]
    _ ≤ ((D : ℝ) * ∑ m ∈ S, ‖α m‖ ^ 2)
          * (8 * ((E : ℝ) + (Q : ℝ) ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right hcard hSαnn
        · exact hBmean
        · positivity
        · positivity
    _ = 8 * (D : ℝ) * ((E : ℝ) + (Q : ℝ) ^ 2)
          * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) := by ring

/-- **Target 2:** the sharp large sieve implies the Tao-Thm-16-form Type II
estimate `VaughanTypeII_L2_238`. -/
theorem vaughanTypeII_L2_of_largeSieve238 (h : SharpLargeSieve238) :
    VaughanTypeII_L2_238 :=
  typeIIL2Form238_of_sieve h

/-- The Type II `L²` estimate holds unconditionally (from the Phase 133 sharp
large sieve). -/
theorem vaughanTypeII_L2_238_proved : VaughanTypeII_L2_238 :=
  vaughanTypeII_L2_of_largeSieve238 sharpLargeSieve238

/-- **Symmetric Type II `L²` estimate:** the same mean square is at most
`8·E·(D+Q²)·(∑_S‖α‖²)·(∑_T‖β‖²)` (sup bound on the `α`-factor instead). -/
theorem typeIIL2Form238_symm (h : SharpLargeSieve238) :
    ∀ (Q D E : ℕ) (S T : Finset ℕ) (α β : ℕ → ℂ),
      S ⊆ Finset.Icc 1 D → T ⊆ Finset.Icc 1 E →
      (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
        else 0)
      ≤ 8 * (E : ℝ) * ((D : ℝ) + (Q : ℝ) ^ 2)
          * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) := by
  intro Q D E S T α β hS hT
  have hswap : (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
        else 0)
      = ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ n ∈ T, ∑ m ∈ S, β n * α m * χ ((n * m : ℕ) : ZMod q)‖ ^ 2
        else 0 := by
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro χ _
    by_cases hp : χ.IsPrimitive
    · simp only [hp, ite_true]
      congr 1
      have hinner : ∀ y ∈ T, (∑ x ∈ S, α x * β y * χ ((x * y : ℕ) : ZMod q))
          = ∑ m ∈ S, β y * α m * χ ((y * m : ℕ) : ZMod q) := by
        intro y _
        apply Finset.sum_congr rfl
        intro x _
        have hxy : ((x * y : ℕ) : ZMod q) = ((y * x : ℕ) : ZMod q) := by
          rw [Nat.mul_comm]
        rw [hxy]
        ring
      have hswap2 : (∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q))
          = ∑ n ∈ T, ∑ m ∈ S, β n * α m * χ ((n * m : ℕ) : ZMod q) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl hinner
      rw [hswap2]
    · simp [hp]
  rw [hswap]
  have h := typeIIL2Form238_of_sieve h Q E D T S β α hT hS
  calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ n ∈ T, ∑ m ∈ S, β n * α m * χ ((n * m : ℕ) : ZMod q)‖ ^ 2
        else 0)
      ≤ (8 * (E : ℝ) * ((D : ℝ) + (Q : ℝ) ^ 2)
          * (∑ m ∈ T, ‖β m‖ ^ 2)) * (∑ n ∈ S, ‖α n‖ ^ 2) := h
    _ = 8 * (E : ℝ) * ((D : ℝ) + (Q : ℝ) ^ 2)
          * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) := by ring

/-- **Type II `L²` estimate as a minimum of the two routes.** -/
theorem typeIIL2Form238_min (h : SharpLargeSieve238) :
    ∀ (Q D E : ℕ) (S T : Finset ℕ) (α β : ℕ → ℂ),
      S ⊆ Finset.Icc 1 D → T ⊆ Finset.Icc 1 E →
      (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
        else 0)
      ≤ min (8 * (D : ℝ) * ((E : ℝ) + (Q : ℝ) ^ 2)
            * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2))
          (8 * (E : ℝ) * ((D : ℝ) + (Q : ℝ) ^ 2)
            * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2)) :=
  fun Q D E S T α β hS hT =>
    le_min (typeIIL2Form238_of_sieve h Q D E S T α β hS hT)
      (typeIIL2Form238_symm h Q D E S T α β hS hT)

/-- **Clean subrange form:** if `Q² ≤ E`, the Type II mean square is at most
`24·D·E·(∑_S‖α‖²)·(∑_T‖β‖²)`. -/
theorem typeIIL2Form238_of_sq_le (h : SharpLargeSieve238) {Q D E : ℕ}
    {S T : Finset ℕ} {α β : ℕ → ℂ} (hS : S ⊆ Finset.Icc 1 D)
    (hT : T ⊆ Finset.Icc 1 E) (hQ : (Q : ℝ) ^ 2 ≤ (E : ℝ)) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
      else 0)
    ≤ 24 * (D : ℝ) * (E : ℝ)
        * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) := by
  have hA₂nn : (0 : ℝ) ≤ ∑ m ∈ S, ‖α m‖ ^ 2 :=
    Finset.sum_nonneg fun m _ => by positivity
  have hB₂nn : (0 : ℝ) ≤ ∑ n ∈ T, ‖β n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  have hfacnn : (0 : ℝ) ≤ 8 * (D : ℝ)
      * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) := by positivity
  calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
        else 0)
      ≤ 8 * (D : ℝ) * ((E : ℝ) + (Q : ℝ) ^ 2)
          * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) :=
        typeIIL2Form238_of_sieve h Q D E S T α β hS hT
    _ = (8 * (D : ℝ)
          * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2))
          * ((E : ℝ) + (Q : ℝ) ^ 2) := by ring
    _ ≤ (8 * (D : ℝ)
          * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2)) * (2 * (E : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith [hQ]) hfacnn
    _ = 16 * (D : ℝ) * (E : ℝ)
          * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) := by ring
    _ ≤ 24 * (D : ℝ) * (E : ℝ)
          * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hB₂nn
        apply mul_le_mul_of_nonneg_right _ hA₂nn
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg E)
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg D)
        norm_num

/-! ## 3. The `primMeanSq166` bridge -/

/-- Real bilinear convolution coefficient of a box `S × T`:
`n ↦ ∑_{m∈S, n'∈T, mn' = n} α_m β_{n'}`. -/
noncomputable def bilinCoeff238 (α β : ℕ → ℝ) (S T : Finset ℕ) : ℕ → ℝ :=
  fun n => ∑ p ∈ (S ×ˢ T).filter (fun p => p.1 * p.2 = n), α p.1 * β p.2

/-- **Character-sum identity for box convolutions:**
`ψ_c(X,χ) = ∑_{m∈S}∑_{n∈T, mn≤X} α_mβ_nχ(mn)` for the convolution coefficients
`c = bilinCoeff238 α β S T` (`1 ≤ m, n` on the box). -/
theorem psiChiOf_bilinCoeff238 {q : ℕ} (α β : ℕ → ℝ) (S T : Finset ℕ) (X : ℕ)
    (hS1 : ∀ m ∈ S, 1 ≤ m) (hT1 : ∀ n ∈ T, 1 ≤ n) (χ : DirichletCharacter ℂ q) :
    psiChiOf (bilinCoeff238 α β S T) X χ
      = ∑ m ∈ S, ∑ n ∈ T, if m * n ≤ X then
          ((α m : ℝ) : ℂ) * ((β n : ℝ) : ℂ) * χ ((m * n : ℕ) : ZMod q) else 0 := by
  have hterm : ∀ n : ℕ,
      (((∑ p ∈ (S ×ˢ T).filter (fun p => p.1 * p.2 = n), α p.1 * β p.2 : ℝ)) : ℂ)
          * χ (n : ZMod q)
        = ∑ p ∈ (S ×ˢ T).filter (fun p => p.1 * p.2 = n),
            ((α p.1 : ℝ) : ℂ) * ((β p.2 : ℝ) : ℂ) * χ (n : ZMod q) := by
    intro n
    have hcast : (((∑ p ∈ (S ×ˢ T).filter (fun p => p.1 * p.2 = n),
          α p.1 * β p.2 : ℝ)) : ℂ)
        = ∑ p ∈ (S ×ˢ T).filter (fun p => p.1 * p.2 = n),
            ((α p.1 : ℝ) : ℂ) * ((β p.2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro p _
      push_cast
      ring
    rw [hcast, Finset.sum_mul]
  unfold psiChiOf bilinCoeff238
  calc (∑ n ∈ Finset.Icc 1 X,
        (((∑ p ∈ (S ×ˢ T).filter (fun p => p.1 * p.2 = n),
          α p.1 * β p.2 : ℝ)) : ℂ) * χ (n : ZMod q))
      = ∑ n ∈ Finset.Icc 1 X, ∑ p ∈ (S ×ˢ T).filter (fun p => p.1 * p.2 = n),
          ((α p.1 : ℝ) : ℂ) * ((β p.2 : ℝ) : ℂ) * χ (n : ZMod q) :=
        Finset.sum_congr rfl fun n _ => hterm n
    _ = ∑ n ∈ Finset.Icc 1 X, ∑ p ∈ S ×ˢ T,
          if p.1 * p.2 = n then
            ((α p.1 : ℝ) : ℂ) * ((β p.2 : ℝ) : ℂ) * χ (n : ZMod q) else 0 := by
        apply Finset.sum_congr rfl
        intro n _
        rw [Finset.sum_filter]
    _ = ∑ p ∈ S ×ˢ T, ∑ n ∈ Finset.Icc 1 X,
          if p.1 * p.2 = n then
            ((α p.1 : ℝ) : ℂ) * ((β p.2 : ℝ) : ℂ) * χ (n : ZMod q) else 0 :=
        Finset.sum_comm
    _ = ∑ p ∈ S ×ˢ T, if p.1 * p.2 ∈ Finset.Icc 1 X then
          ((α p.1 : ℝ) : ℂ) * ((β p.2 : ℝ) : ℂ) * χ ((p.1 * p.2 : ℕ) : ZMod q) else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        exact Finset.sum_ite_eq (Finset.Icc 1 X) (p.1 * p.2)
          (fun n : ℕ => ((α p.1 : ℝ) : ℂ) * ((β p.2 : ℝ) : ℂ) * χ (n : ZMod q))
    _ = ∑ p ∈ S ×ˢ T, if p.1 * p.2 ≤ X then
          ((α p.1 : ℝ) : ℂ) * ((β p.2 : ℝ) : ℂ) * χ ((p.1 * p.2 : ℕ) : ZMod q) else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.mem_product] at hp
        have h1 : 1 ≤ p.1 * p.2 :=
          Nat.mul_pos (by have := hS1 p.1 hp.1; omega)
            (by have := hT1 p.2 hp.2; omega)
        by_cases hX : p.1 * p.2 ≤ X
        · rw [ite_eq_left (Finset.mem_Icc.mpr ⟨h1, hX⟩), ite_eq_left hX]
        · rw [ite_eq_right (fun h => hX (Finset.mem_Icc.mp h).2), ite_eq_right hX]
    _ = ∑ m ∈ S, ∑ n ∈ T, if m * n ≤ X then
          ((α m : ℝ) : ℂ) * ((β n : ℝ) : ℂ) * χ ((m * n : ℕ) : ZMod q) else 0 := by
        rw [Finset.sum_product]

/-- **Weighted primitive mean square from the sharp large sieve:**
`primMeanSq166 Q X a ≤ 8(X+Q²)∑_{n≤X}‖a_n‖²`. -/
theorem primMeanSq166_le_sieve238 (h : SharpLargeSieve238) (Q X : ℕ) (a : ℕ → ℝ) :
    primMeanSq166 Q X a
      ≤ 8 * ((X : ℝ) + (Q : ℝ) ^ 2)
          * ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 := by
  refine (primMeanSq166_le_unweighted166 Q X a).trans ?_
  have hs := h Q X (fun n => ((a n : ℝ) : ℂ))
  have hLHS : (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ n ∈ Finset.Icc 1 X, ((a n : ℝ) : ℂ) * χ (n : ZMod q)‖ ^ 2
        else 0)
      = ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then ‖psiChiOf a X χ‖ ^ 2 else 0 := rfl
  have hnorm : (∑ n ∈ Finset.Icc 1 X, ‖((a n : ℝ) : ℂ)‖ ^ 2)
      = ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro n _
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hLHS, hnorm] at hs
  exact hs

/-- **Type II `L²` estimate in `primMeanSq166` form:** if the Tao-Thm-16-form
estimate `TypeIIL2Form238 K` holds, then for real coefficients on a box
`S × T ⊆ [1,D] × [1,E]` with `D·E ≤ X`, the weighted primitive mean square of
the convolution coefficients is at most
`K·D·(E+Q²)·(∑_S‖α‖²)·(∑_T‖β‖²)`. -/
theorem primMeanSq166_bilinCoeff_le238 {K : ℝ} (h : TypeIIL2Form238 K) {Q X D E : ℕ}
    {S T : Finset ℕ} {α β : ℕ → ℝ} (hS : S ⊆ Finset.Icc 1 D)
    (hT : T ⊆ Finset.Icc 1 E) (hDE : D * E ≤ X) :
    primMeanSq166 Q X (bilinCoeff238 α β S T)
      ≤ K * (D : ℝ) * ((E : ℝ) + (Q : ℝ) ^ 2)
          * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) := by
  have hS1 : ∀ m ∈ S, 1 ≤ m := fun m hm => (Finset.mem_Icc.mp (hS hm)).1
  have hT1 : ∀ n ∈ T, 1 ≤ n := fun n hn => (Finset.mem_Icc.mp (hT hn)).1
  refine (primMeanSq166_le_unweighted166 Q X (bilinCoeff238 α β S T)).trans ?_
  have hLHS : (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then ‖psiChiOf (bilinCoeff238 α β S T) X χ‖ ^ 2 else 0)
      = ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖∑ m ∈ S, ∑ n ∈ T,
            ((α m : ℝ) : ℂ) * ((β n : ℝ) : ℂ) * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
        else 0 := by
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro χ _
    by_cases hp : χ.IsPrimitive
    · rw [ite_eq_left hp, ite_eq_left hp]
      have hsum : psiChiOf (bilinCoeff238 α β S T) X χ
          = ∑ m ∈ S, ∑ n ∈ T,
              ((α m : ℝ) : ℂ) * ((β n : ℝ) : ℂ) * χ ((m * n : ℕ) : ZMod q) := by
        rw [psiChiOf_bilinCoeff238 α β S T X hS1 hT1 χ]
        apply Finset.sum_congr rfl
        intro m hm
        apply Finset.sum_congr rfl
        intro n hn
        exact ite_eq_left ((Nat.mul_le_mul (Finset.mem_Icc.mp (hS hm)).2
          (Finset.mem_Icc.mp (hT hn)).2).trans hDE)
      rw [hsum]
    · rw [ite_eq_right hp, ite_eq_right hp]
  rw [hLHS]
  have hbox := h Q D E S T
    (fun m => ((α m : ℝ) : ℂ)) (fun n => ((β n : ℝ) : ℂ)) hS hT
  have hnormα : (∑ m ∈ S, ‖((α m : ℝ) : ℂ)‖ ^ 2) = ∑ m ∈ S, ‖α m‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro m _
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hnormβ : (∑ n ∈ T, ‖((β n : ℝ) : ℂ)‖ ^ 2) = ∑ n ∈ T, ‖β n‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro n _
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnormα, hnormβ] at hbox
  exact hbox

/-- **Type II `L²` estimate in `primMeanSq166` form, from the sharp large
sieve** (`K = 8`): the `VaughanTypeII_L2_238` instance of
`primMeanSq166_bilinCoeff_le238`. -/
theorem primMeanSq166_bilinCoeff_le_of_sieve238 (h : SharpLargeSieve238) {Q X D E : ℕ}
    {S T : Finset ℕ} {α β : ℕ → ℝ} (hS : S ⊆ Finset.Icc 1 D)
    (hT : T ⊆ Finset.Icc 1 E) (hDE : D * E ≤ X) :
    primMeanSq166 Q X (bilinCoeff238 α β S T)
      ≤ 8 * (D : ℝ) * ((E : ℝ) + (Q : ℝ) ^ 2)
          * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) :=
  primMeanSq166_bilinCoeff_le238 (typeIIL2Form238_of_sieve h) hS hT hDE

/-! ## 4. The chain to the Phase 237 target -/

/-- The scale `X²/Q/(log X)^{2A}` of the mean-square target. -/
noncomputable def vaughanScale238 (X Q : ℕ) (A : ℕ) : ℝ :=
  (X : ℝ) ^ 2 / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * A)

/-- **Constant comparison, positive side:** the box form `TypeIIL2Form238 K`
meets the target scale `K'·X²/Q/(log X)^{2A}` for box convolutions whenever the
explicit numeric condition
`K·D·(E+Q²)·(∑_S‖α‖²)·(∑_T‖β‖²) ≤ K'·X²/Q/(log X)^{2A}` holds. -/
theorem primMeanSq166_bilinCoeff_target238 {K K' : ℝ} {A : ℕ} {Q X D E : ℕ}
    {S T : Finset ℕ} {α β : ℕ → ℝ} (h : TypeIIL2Form238 K)
    (hS : S ⊆ Finset.Icc 1 D) (hT : T ⊆ Finset.Icc 1 E) (hDE : D * E ≤ X)
    (hK : K * (D : ℝ) * ((E : ℝ) + (Q : ℝ) ^ 2)
        * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2)
      ≤ K' * vaughanScale238 X Q A) :
    primMeanSq166 Q X (bilinCoeff238 α β S T) ≤ K' * vaughanScale238 X Q A :=
  (primMeanSq166_bilinCoeff_le238 h hS hT hDE).trans hK

/-- The `VaughanTypeII_L2_238` instance of
`primMeanSq166_bilinCoeff_target238`: the Tao-Thm-16-form estimate proved from
the sharp large sieve meets the target scale under the explicit numeric
condition. -/
theorem primMeanSq166_bilinCoeff_target_of_largeSieve238 {K' : ℝ} {A : ℕ}
    {Q X D E : ℕ} {S T : Finset ℕ} {α β : ℕ → ℝ} (hS : S ⊆ Finset.Icc 1 D)
    (hT : T ⊆ Finset.Icc 1 E) (hDE : D * E ≤ X)
    (hK : 8 * (D : ℝ) * ((E : ℝ) + (Q : ℝ) ^ 2)
        * (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2)
      ≤ K' * vaughanScale238 X Q A) :
    primMeanSq166 Q X (bilinCoeff238 α β S T) ≤ K' * vaughanScale238 X Q A :=
  primMeanSq166_bilinCoeff_target238 (K := 8) vaughanTypeII_L2_238_proved hS hT hDE hK

/-- **Type I input at target scale (named, open).** Both Type-I pieces of the
Vaughan decomposition satisfy the mean-square bound with constant `K`. This is
Siegel–Walfisz-strength content (it is the part of the Gallagher–Vaughan proof
that uses Siegel–Walfisz); it is **not** proved here. -/
def TypeIPieceL2Hyp238 (K : ℝ) (A : ℕ) : Prop :=
  (∀ X Q u : ℕ, 1 ≤ Q → 2 ≤ X →
      (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1) →
      primMeanSq166 Q X (fun n => vaughanTypeI1 u n) ≤ K * vaughanScale238 X Q A)
  ∧ (∀ X Q u v : ℕ, 1 ≤ Q → 2 ≤ X →
      (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1) →
      primMeanSq166 Q X (fun n => vaughanTypeI2 u v n) ≤ K * vaughanScale238 X Q A)

/-- **Type II piece at target scale (named).** -/
def TypeIIPieceL2Hyp238 (K : ℝ) (A : ℕ) : Prop :=
  ∀ X Q u v : ℕ, 1 ≤ Q → 2 ≤ X →
    (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1) →
    primMeanSq166 Q X (fun n => vaughanTypeII u v n) ≤ K * vaughanScale238 X Q A

/-- **The chain (proved):** Type I at target scale (`K₁`) and Type II at target
scale (`K₂`) give `PsiMeanSqHyp166 (3(2K₁+K₂)) A`, by the three-piece Vaughan
split `primMeanSq166_psi_le_three166` and `‖a+b+c‖² ≤ 3(‖a‖²+‖b‖²+‖c‖²)`. -/
theorem psiMeanSqHyp166_of_typeI_typeII238 {K₁ K₂ : ℝ} {A : ℕ}
    (hI : TypeIPieceL2Hyp238 K₁ A) (hII : TypeIIPieceL2Hyp238 K₂ A) :
    PsiMeanSqHyp166 (3 * (2 * K₁ + K₂)) A := by
  intro X Q hQ hX hrange
  have hψ := primMeanSq166_psi_le_three166 Q 1 1 X
  have hI1 := hI.1 X Q 1 hQ hX hrange
  have hI2 := hI.2 X Q 1 1 hQ hX hrange
  have hII' := hII X Q 1 1 hQ hX hrange
  have h3 : primMeanSq166 Q X (fun n => vaughanTypeI1 1 n)
        + primMeanSq166 Q X (fun n => vaughanTypeI2 1 1 n)
        + primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n)
      ≤ K₁ * vaughanScale238 X Q A + K₁ * vaughanScale238 X Q A
        + K₂ * vaughanScale238 X Q A :=
    add_le_add (add_le_add hI1 hI2) hII'
  have h4 : 3 * (primMeanSq166 Q X (fun n => vaughanTypeI1 1 n)
        + primMeanSq166 Q X (fun n => vaughanTypeI2 1 1 n)
        + primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n))
      ≤ 3 * (K₁ * vaughanScale238 X Q A + K₁ * vaughanScale238 X Q A
        + K₂ * vaughanScale238 X Q A) :=
    mul_le_mul_of_nonneg_left h3 (by norm_num)
  have h5 : primMeanSq166 Q X (fun n => ArithmeticFunction.vonMangoldt n)
      ≤ 3 * (K₁ * vaughanScale238 X Q A + K₁ * vaughanScale238 X Q A
        + K₂ * vaughanScale238 X Q A) := hψ.trans h4
  refine h5.trans ?_
  rw [vaughanScale238]
  exact le_of_eq (by ring)

/-- **Type II piece at target scale from a coefficient `ℓ²` input:** if
`∑_{n≤X}(ψ_II(n))² ≤ L(X,Q)` and `8(X+Q²)·L(X,Q) ≤ K·X²/Q/(log X)^{2A}`, then
`TypeIIPieceL2Hyp238 K A`. This is the exact place where the large sieve meets
the target; see `boxRoute_shortfall238` for why the box route cannot close it. -/
theorem typeIIPieceL2Hyp238_of_coeffL2 (h : SharpLargeSieve238) {K : ℝ} {A : ℕ}
    {L : ℕ → ℕ → ℝ}
    (hL : ∀ X Q u v : ℕ, 1 ≤ Q → 2 ≤ X →
      (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1) →
      (∑ n ∈ Finset.Icc 1 X, ‖vaughanTypeII u v n‖ ^ 2) ≤ L X Q)
    (hKL : ∀ X Q : ℕ, 1 ≤ Q → 2 ≤ X →
      (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1) →
      8 * ((X : ℝ) + (Q : ℝ) ^ 2) * L X Q ≤ K * vaughanScale238 X Q A) :
    TypeIIPieceL2Hyp238 K A := by
  intro X Q u v hQ hX hrange
  have h1 : primMeanSq166 Q X (fun n => vaughanTypeII u v n)
      ≤ 8 * ((X : ℝ) + (Q : ℝ) ^ 2) * L X Q :=
    (primMeanSq166_le_sieve238 h Q X _).trans
      (mul_le_mul_of_nonneg_left (hL X Q u v hQ hX hrange) (by positivity))
  exact h1.trans (hKL X Q hQ hX hrange)

/-- **Constant comparison (honest, proved).** Suppose the coefficient `ℓ²` norm
is at least `X(log X)²` (the typical size of `∑_{n≤X}ψ_II(n)²` for the Vaughan
Type-II coefficients). Then the large-sieve requirement
`8(X+Q²)L ≤ K·X²/Q/(log X)^{2A}` forces `Q(log X)^{2A+2} ≤ K/8`: the box route
only reaches `Q ≲ 1/(log X)^{2A+2}`, nowhere near the Bombieri–Vinogradov range
`Q ≤ √X/(log X)^{A+1}`. -/
theorem boxRoute_shortfall238 {X Q : ℕ} {K L : ℝ} {A : ℕ} (hQ : 1 ≤ Q) (hX : 2 ≤ X)
    (hL : (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ L)
    (hreq : 8 * ((X : ℝ) + (Q : ℝ) ^ 2) * L ≤ K * vaughanScale238 X Q A) :
    (Q : ℝ) * (Real.log (X : ℝ)) ^ (2 * A + 2) ≤ K / 8 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hLnn : 0 ≤ L := (mul_nonneg hXpos.le (pow_nonneg hlogpos.le 2)).trans hL
  have hXQ : (X : ℝ) ≤ (X : ℝ) + (Q : ℝ) ^ 2 := le_add_of_nonneg_right (by positivity)
  -- step 1: `8X²log² ≤ K·scale`
  have h1 : 8 * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2
      ≤ K * vaughanScale238 X Q A := by
    calc 8 * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2
        = 8 * (X : ℝ) * ((X : ℝ) * (Real.log (X : ℝ)) ^ 2) := by ring
      _ ≤ 8 * (X : ℝ) * L := by
          apply mul_le_mul_of_nonneg_left hL
          exact mul_nonneg (by norm_num) (Nat.cast_nonneg X)
      _ ≤ 8 * ((X : ℝ) + (Q : ℝ) ^ 2) * L := by
          apply mul_le_mul_of_nonneg_right _ hLnn
          apply mul_le_mul_of_nonneg_left hXQ (by norm_num : (0 : ℝ) ≤ 8)
      _ ≤ K * vaughanScale238 X Q A := hreq
  -- step 2: divide by `X²`
  have hXsq : (0 : ℝ) < (X : ℝ) ^ 2 := by positivity
  have h2 : 8 * (Real.log (X : ℝ)) ^ 2
      ≤ K / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * A) := by
    have e1 : 8 * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2
        = (8 * (Real.log (X : ℝ)) ^ 2) * (X : ℝ) ^ 2 := by ring
    have e2 : K * vaughanScale238 X Q A
        = (K / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * A)) * (X : ℝ) ^ 2 := by
      rw [vaughanScale238]
      ring
    rw [e1, e2] at h1
    exact le_of_mul_le_mul_right h1 hXsq
  -- step 3: multiply by `Q`
  have h3 : (8 * (Real.log (X : ℝ)) ^ 2) * (Q : ℝ)
      ≤ K / (Real.log (X : ℝ)) ^ (2 * A) := by
    have hmul := mul_le_mul_of_nonneg_right h2 hQpos.le
    have he : K / (Q : ℝ) / (Real.log (X : ℝ)) ^ (2 * A) * (Q : ℝ)
        = K / (Real.log (X : ℝ)) ^ (2 * A) := by
      have hQne : (Q : ℝ) ≠ 0 := hQpos.ne'
      have hLne : (Real.log (X : ℝ)) ^ (2 * A) ≠ 0 := pow_ne_zero _ hlogpos.ne'
      field_simp
    rwa [he] at hmul
  -- step 4: multiply by `log^{2A}`
  have h4 : (8 * (Real.log (X : ℝ)) ^ 2) * (Q : ℝ) * (Real.log (X : ℝ)) ^ (2 * A)
      ≤ K := by
    have hmul := mul_le_mul_of_nonneg_right h3 (pow_nonneg hlogpos.le (2 * A))
    rwa [div_mul_cancel₀ K (pow_ne_zero _ hlogpos.ne')] at hmul
  -- step 5: rearrange
  have h5 : (Q : ℝ) * (Real.log (X : ℝ)) ^ (2 * A + 2)
      = ((8 * (Real.log (X : ℝ)) ^ 2) * (Q : ℝ)
          * (Real.log (X : ℝ)) ^ (2 * A)) / 8 := by
    rw [pow_add]
    ring
  rw [h5]
  linarith

/-- **Headline chain with the Type II piece fed by the coefficient `ℓ²` route:**
`TypeIPieceL2Hyp238 K₁ A` plus the coefficient input `L` (with
`8(X+Q²)L ≤ K₂·X²/Q/(log X)^{2A}`) gives `PsiMeanSqHyp166 (3(2K₁+K₂)) A`. -/
theorem psiMeanSqHyp166_of_typeI_coeffL2_238 (h : SharpLargeSieve238) {K₁ K₂ : ℝ}
    {A : ℕ} {L : ℕ → ℕ → ℝ} (hI : TypeIPieceL2Hyp238 K₁ A)
    (hL : ∀ X Q u v : ℕ, 1 ≤ Q → 2 ≤ X →
      (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1) →
      (∑ n ∈ Finset.Icc 1 X, ‖vaughanTypeII u v n‖ ^ 2) ≤ L X Q)
    (hKL : ∀ X Q : ℕ, 1 ≤ Q → 2 ≤ X →
      (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 1) →
      8 * ((X : ℝ) + (Q : ℝ) ^ 2) * L X Q ≤ K₂ * vaughanScale238 X Q A) :
    PsiMeanSqHyp166 (3 * (2 * K₁ + K₂)) A :=
  psiMeanSqHyp166_of_typeI_typeII238 hI (typeIIPieceL2Hyp238_of_coeffL2 h hL hKL)

end ProofGen.Erdos479
