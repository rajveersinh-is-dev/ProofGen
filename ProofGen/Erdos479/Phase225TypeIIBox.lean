module

public import ProofGen.Erdos479.Phase224SingleDPieces

/-!
# Erdős Problem 479: Phase 225 — Type-II box decomposition (cut + non-coprime)

Phase 224 (`Phase224SingleDPieces.lean`) reduced the medium weighted sum to
`TypeIIBoxDecomp224 U V E` (its `:742`): the weighted full Vaughan Type-II
piece `wSingleD223 (medF223 X) (fun n => vaughanTypeII (U X) (V X) n) X
(qMed222 X) ≤ E X`. Its obstructions were exactly two: the `*ζ` hyperbola
cut `mk ≤ X` was never decomposed into independent dyadic boxes, and the
Phase 148/149 central bound needs coprime support, vacuous at `Q ≥ 2`
(`not_coprimeBox224`, Phase 224 `:722`). This file attacks both.

## 1. The cut decomposition (exact identity, proved)

For generic complex coefficients `α, β`, a box `S × T`, a character `χ` and
cut `X`, define the full box sum, the cut box sum (terms with `mn ≤ X`) and
the leftover (terms with `mn > X`) as `boxBil225`, `cutBil225`, `leftBil225`.
Then `boxBil225 = cutBil225 + leftBil225`
(`boxBil225_eq_cut_add_left225`), the dyadic partition identity
`psiCut225_eq_sum_dyadic225`

`∑_{m≤X}∑_{n≤X/m} α_mβ_nχ(mn) = ∑_{a,b ≤ log₂X} cutBil225 αβ (D a) (D b) X χ`,

with `D a = [2^a, 2^{a+1})` the `Nat.log 2` fibres, and the mean-square
estimate per box `Σ'‖cut‖² ≤ 2Σ'‖full‖² + 2Σ'‖leftover‖²`
(`cutBoxMean_le_of_bounds225`), where the full box is bounded by Phase 136's
`typeII_box_mean_le` (sup × sharp sieve, unconditional — no coprime support
needed) and the leftover by the trivial bound
`‖leftBil225‖ ≤ (Σ_S|α|)(Σ_T|β|)` (`leftBil_norm_le225`), summed over the
`≤ Q²` primitive characters (`primMeanSq_le225`). Boxes with `2^a2^b > X`
have empty cut part (`cutBil225_eq_zero_of_gt225`), which is what keeps the
summed bound at the `X²`-scale rather than `X⁴`.

## 2. Non-coprime classes (proved bound)

For the Phase 148 central route, write the box sum as a coprime-to-`Q!` part
plus a non-coprime remainder (`boxBil225_eq_cop_add_noncop225`): the
remainder is the sum over pairs with `gcd(m, d) > 1` or `gcd(n, d) > 1` for
some `d ≤ Q`. Since `¬coprime(m,d)` forces a prime `p ≤ Q` with `p ∣ m`, the
bad indices in `(M,2M]` are covered by union of divisor classes:
`#{m ∈ (M,2M] : ∃d≤Q, ¬coprime(m,d)} ≤ 2M(1+log Q) + Q`
(`badCard225`, via `card_filter_dvd_Icc_le224` and `harmonic_le221`). Hence
for the Vaughan factors `α = μ − μ_{≤u}`, `β = Λ − Λ_{≤v}`
(`noncopVaughan225`): the non-coprime remainder in one character is
`≤ (2M(1+logQ)+Q)·N·log(2N) + M·(2N(1+logQ)+Q)·log(2N)`, and its primitive
mean square is `≤ Q²·(that)²` (`noncopVaughanMean225`). This is the
`O(X log X)`-type non-coprime contribution requested: summed over `d` the
cost is `Σ_d (2M/d) ≍ 2M log Q`, not `Q·M`.

## 3. Assembly: `TypeIIBoxDecomp224` with explicit `E225` (Tier A, lossy)

Phase 224's bilinear identity (`psiChiOf_vaughanTypeII_eq_bilinear224`)
writes `ψ_II(X,χ)` as the generic cut sum with `α = core225 = (μ−μ_{≤u}) *
(Λ−Λ_{≤v})`, `β = 1` (`psiChiOf_vaughanTypeII_eq_psiCut225`). The generic
assembly (`wCut225_le225`, Cauchy–Schwarz over the `(log₂X+1)²` dyadic
boxes) plus the per-box bounds — Phase 136 for the full box with
`Σ_{D a}|core|² ≤ 576·(2^a)³` from the pointwise bound `|core d| ≤ 12d`
(`abs_typeIICore225_le`, Chebyshev over divisors), trivial leftover — gives
`TypeIIBoxDecomp224 U V E225` unconditionally
(`typeIIBoxDecomp224_proved225`), with `E225` the explicit finite sum in
`boxTerm225`/`E225`.

**Honest scale.** `E225` is *not* at target scale `C·X²/(log X)^B`: the
pointwise `|core d| ≤ 12d` bound (instead of a saving-strength `ℓ²` bound
for the convolution core) and the Phase 136 sup×sieve factor `8·|S|·(N₂+Q²)`
(each losing powers of the box size) make `E225` larger than target by a
power of `X` (see `boxTerm225`: the `576·(2^a)³` factor). What is proved is
the exact decomposition with every error term quantified; closing to target
scale needs exactly the Phase 136 core bound at medium `Q` in the sharpened
form isolated in `cutBoxMean_le_of_bounds225` (its `8|S|(N₂+Q²)(Σ|α|²)(Σ|β|²)`
with `Σ|core|²` at saving strength), which remains open. The same machinery
applied to the `μ × Λ` bilinear cut sum (Phase 136's own factors) gives the
cleaner `wCut225_vaughanMuΛ_le225` with `Σ|α|² ≤ 2^a`, `Σ|β|² ≤ 2^b(b+1)²`.

Nothing here proves `SingleDSumHyp222`, `TypeIIHyp223` at target scale, or
any infinitude.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 0. Vaughan factors, core, and dyadic intervals -/

/-- Type-II convolution core `(μ − μ_{≤u}) * (Λ − Λ_{≤v})` (before `*ζ`). -/
noncomputable def typeIICore225 (u v : ℕ) : ArithmeticFunction ℝ :=
  (moebiusR - truncAF u moebiusR) *
    (ArithmeticFunction.vonMangoldt - truncAF v ArithmeticFunction.vonMangoldt)

/-- First Vaughan factor as a complex coefficient: `α_m = (μ − μ_{≤u})(m)`. -/
noncomputable def alpha225 (u m : ℕ) : ℂ :=
  (((moebiusR - truncAF u moebiusR) m : ℝ) : ℂ)

/-- Second Vaughan factor as a complex coefficient: `β_n = (Λ − Λ_{≤v})(n)`. -/
noncomputable def beta225 (v n : ℕ) : ℂ :=
  (((ArithmeticFunction.vonMangoldt
    - truncAF v ArithmeticFunction.vonMangoldt) n : ℝ) : ℂ)

/-- Convolution core as a complex coefficient. -/
noncomputable def coreC225 (u v m : ℕ) : ℂ :=
  ((typeIICore225 u v m : ℝ) : ℂ)

/-- Dyadic interval `D a = [2^a, 2^{a+1})`, the fibre of `Nat.log 2` over `a`. -/
noncomputable def dyadic225 (a : ℕ) : Finset ℕ :=
  Finset.Icc (2 ^ a) (2 ^ (a + 1) - 1)

theorem mem_dyadic225 {m a : ℕ} :
    m ∈ dyadic225 a ↔ 2 ^ a ≤ m ∧ m < 2 ^ (a + 1) := by
  have hp : 0 < 2 ^ (a + 1) := (by positivity)
  rw [dyadic225, Finset.mem_Icc]
  constructor <;> intro h <;> exact ⟨h.1, by omega⟩

theorem card_dyadic225 (a : ℕ) : (dyadic225 a).card = 2 ^ a := by
  have h2 : (2 : ℕ) ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
  have hp : 0 < 2 ^ a := by positivity
  rw [dyadic225, Nat.card_Icc]
  omega

/-- `Nat.log 2 m = a ↔ m ∈ D a` for `m ≠ 0`. -/
theorem log_two_eq_iff_mem_dyadic225 {m a : ℕ} (hm : m ≠ 0) :
    Nat.log 2 m = a ↔ m ∈ dyadic225 a := by
  rw [mem_dyadic225,
    Nat.log_eq_iff (Or.inr ⟨by norm_num, hm⟩ : a ≠ 0 ∨ 1 < 2 ∧ m ≠ 0)]

theorem norm_alpha225_le (u m : ℕ) : ‖alpha225 u m‖ ≤ 1 := by
  rw [alpha225, Complex.norm_real, Real.norm_eq_abs]
  exact abs_moebiusDiff_le_one u m

/-- `|(Λ − Λ_{≤v})(n)| ≤ Λ(n)` (it is `0` for `n ≤ v`, else `Λ(n)`). -/
theorem abs_vonMangoldtDiff_le (v n : ℕ) :
    |(ArithmeticFunction.vonMangoldt
      - truncAF v ArithmeticFunction.vonMangoldt) n| ≤
      ArithmeticFunction.vonMangoldt n := by
  rw [sub_apply, truncAF_apply]
  by_cases h : n ≤ v
  · rw [ite_eq_left h, sub_self, abs_zero]
    exact ArithmeticFunction.vonMangoldt_nonneg
  · rw [ite_eq_right h, sub_zero, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

theorem norm_beta225_le (v n : ℕ) :
    ‖beta225 v n‖ ≤ ArithmeticFunction.vonMangoldt n := by
  rw [beta225, Complex.norm_real, Real.norm_eq_abs]
  exact abs_vonMangoldtDiff_le v n

/-- **Pointwise core bound (proved):** `|core_{u,v}(d)| ≤ 12d`, uniformly in
`u, v`: antidiagonal terms are `≤ Λ(second)`, the second component injects
into `[1, d]`, and Chebyshev (`sum_vonMangoldt_Icc_le12`, Phase 224) bounds
`∑_{b≤d} Λ(b) ≤ 12d`. This uniform bound is what makes `E225` independent
of `U, V`; its weakness (no `ℓ²` saving) is quantified in the header. -/
theorem abs_typeIICore225_le (u v d : ℕ) :
    |typeIICore225 u v d| ≤ 12 * (d : ℝ) := by
  have hterm : ∀ x ∈ d.divisorsAntidiagonal,
      |(moebiusR - truncAF u moebiusR) x.1 *
          (ArithmeticFunction.vonMangoldt
            - truncAF v ArithmeticFunction.vonMangoldt) x.2| ≤
        ArithmeticFunction.vonMangoldt x.2 := by
    intro x _
    rw [abs_mul]
    calc |(moebiusR - truncAF u moebiusR) x.1| *
          |(ArithmeticFunction.vonMangoldt
            - truncAF v ArithmeticFunction.vonMangoldt) x.2|
        ≤ 1 * ArithmeticFunction.vonMangoldt x.2 := by
          apply mul_le_mul (abs_moebiusDiff_le_one u x.1) (abs_vonMangoldtDiff_le v x.2)
            (abs_nonneg _) (by norm_num)
      _ = ArithmeticFunction.vonMangoldt x.2 := one_mul _
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.2) ↑d.divisorsAntidiagonal := by
    intro x hx y hy hxy
    obtain ⟨hx1, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    obtain ⟨hy1, hym⟩ := Nat.mem_divisorsAntidiagonal.mp hy
    have hxy' : x.2 = y.2 := hxy
    have hy2pos : 0 < y.2 := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0] at hy1; simp at hy1; omega)
    have e : y.1 * y.2 = x.1 * y.2 := by
      rw [← hxy'] at hy1 ⊢; exact hy1.trans hx1.symm
    have h1 : y.1 = x.1 := Nat.mul_right_cancel hy2pos e
    exact Prod.ext h1.symm hxy'
  have himg : d.divisorsAntidiagonal.image (fun x : ℕ × ℕ => x.2) ⊆
      Finset.Icc 1 d := by
    intro b hb
    obtain ⟨x, hx, hxb⟩ := Finset.mem_image.mp hb
    obtain ⟨hx1, hxd⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx1pos : 0 < x.1 := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0] at hx1; simp at hx1; omega)
    have hx2pos : 0 < x.2 := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0] at hx1; simp at hx1; omega)
    have hb2 : b = x.2 := hxb.symm
    refine Finset.mem_Icc.mpr ⟨by rw [hb2]; exact hx2pos, ?_⟩
    rw [hb2, ← hx1]
    exact Nat.le_mul_of_pos_left x.2 hx1pos
  have hsum : (∑ x ∈ d.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt x.2) ≤
      ∑ b ∈ Finset.Icc 1 d, ArithmeticFunction.vonMangoldt b := by
    calc (∑ x ∈ d.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt x.2)
        = ∑ b ∈ d.divisorsAntidiagonal.image (fun x : ℕ × ℕ => x.2),
            ArithmeticFunction.vonMangoldt b := by
          rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
      _ ≤ ∑ b ∈ Finset.Icc 1 d, ArithmeticFunction.vonMangoldt b :=
          Finset.sum_le_sum_of_subset_of_nonneg himg
            (fun b _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  unfold typeIICore225
  rw [ArithmeticFunction.mul_apply]
  calc |∑ x ∈ d.divisorsAntidiagonal,
          (moebiusR - truncAF u moebiusR) x.1 *
            (ArithmeticFunction.vonMangoldt
              - truncAF v ArithmeticFunction.vonMangoldt) x.2|
      ≤ ∑ x ∈ d.divisorsAntidiagonal,
          |(moebiusR - truncAF u moebiusR) x.1 *
            (ArithmeticFunction.vonMangoldt
              - truncAF v ArithmeticFunction.vonMangoldt) x.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ d.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt x.2 :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ b ∈ Finset.Icc 1 d, ArithmeticFunction.vonMangoldt b := hsum
    _ ≤ 12 * (d : ℝ) := sum_vonMangoldt_Icc_le12 d

theorem norm_coreC225_le (u v d : ℕ) :
    ‖coreC225 u v d‖ ≤ 12 * (d : ℝ) := by
  rw [coreC225, Complex.norm_real, Real.norm_eq_abs]
  exact abs_typeIICore225_le u v d

/-! ## 1. Box sums: full, cut, leftover, coprime split -/

/-- Full bilinear box character sum `∑_{m∈S}∑_{n∈T} α_mβ_nχ(mn)`. -/
noncomputable def boxBil225 {q : ℕ} (α β : ℕ → ℂ) (S T : Finset ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)

/-- Cut box sum: the part of the box with `mn ≤ X`. -/
noncomputable def cutBil225 {q : ℕ} (α β : ℕ → ℂ) (S T : Finset ℕ) (X : ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m ∈ S, ∑ n ∈ T.filter (fun n => m * n ≤ X),
    α m * β n * χ ((m * n : ℕ) : ZMod q)

/-- Hyperbolic leftover: the part of the box with `mn > X`. -/
noncomputable def leftBil225 {q : ℕ} (α β : ℕ → ℂ) (S T : Finset ℕ) (X : ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m ∈ S, ∑ n ∈ T.filter (fun n => ¬ m * n ≤ X),
    α m * β n * χ ((m * n : ℕ) : ZMod q)

/-- **Cut identity (proved):** `box = cut + leftover`, by splitting each
inner sum over `T` at `mn ≤ X`. -/
theorem boxBil225_eq_cut_add_left225 {q : ℕ} (α β : ℕ → ℂ) (S T : Finset ℕ)
    (X : ℕ) (χ : DirichletCharacter ℂ q) :
    boxBil225 α β S T χ = cutBil225 α β S T X χ + leftBil225 α β S T X χ := by
  unfold boxBil225 cutBil225 leftBil225
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  exact (Finset.sum_filter_add_sum_filter_not T (fun n => m * n ≤ X)
    (fun n => α m * β n * χ ((m * n : ℕ) : ZMod q))).symm

/-- `‖a − b‖² ≤ 2‖a‖² + 2‖b‖²` for complex `a, b`. -/
theorem norm_sub_sq_le225 (a b : ℂ) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have htri : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
  calc ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
        nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Term norm bound used repeatedly: `‖αβχ‖ ≤ ‖α‖‖β‖`. -/
theorem norm_mul_mul_char_le225 {q : ℕ} (a b : ℂ) (χ : DirichletCharacter ℂ q)
    (z : ZMod q) : ‖a * b * χ z‖ ≤ ‖a‖ * ‖b‖ := by
  rw [norm_mul, norm_mul]
  calc ‖a‖ * ‖b‖ * ‖χ z‖ ≤ ‖a‖ * ‖b‖ * 1 :=
        mul_le_mul_of_nonneg_left (χ.norm_le_one z) (by positivity)
    _ = ‖a‖ * ‖b‖ := mul_one _

/-- **Trivial leftover bound (proved):**
`‖leftBil225‖ ≤ (∑_{m∈S}‖α_m‖)(∑_{n∈T}‖β_n‖)`, independent of `χ`. -/
theorem leftBil225_norm_le225 {q : ℕ} (α β : ℕ → ℂ) (S T : Finset ℕ) (X : ℕ)
    (χ : DirichletCharacter ℂ q) :
    ‖leftBil225 α β S T X χ‖ ≤
      (∑ m ∈ S, ‖α m‖) * (∑ n ∈ T, ‖β n‖) := by
  unfold leftBil225
  calc ‖∑ m ∈ S, ∑ n ∈ T.filter (fun n => ¬ m * n ≤ X),
        α m * β n * χ ((m * n : ℕ) : ZMod q)‖
      ≤ ∑ m ∈ S, ∑ n ∈ T.filter (fun n => ¬ m * n ≤ X),
          ‖α m * β n * χ ((m * n : ℕ) : ZMod q)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_sum_le _ _)
    _ ≤ ∑ m ∈ S, ∑ n ∈ T.filter (fun n => ¬ m * n ≤ X), ‖α m‖ * ‖β n‖ :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ =>
          norm_mul_mul_char_le225 _ _ χ _
    _ ≤ ∑ m ∈ S, ∑ n ∈ T, ‖α m‖ * ‖β n‖ :=
        Finset.sum_le_sum fun m _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun n _ _ => by positivity)
    _ = (∑ m ∈ S, ‖α m‖) * (∑ n ∈ T, ‖β n‖) := (Finset.sum_mul_sum _ _ _ _).symm

/-- Coprime-to-`Q` condition at level `Q`: `∀ d ≤ Q, coprime(m, d)`. -/
def copcond225 (Q m : ℕ) : Prop :=
  ∀ d ∈ Finset.Icc 1 Q, m.Coprime d

/-- Coprime part of a box sum: pairs with both indices coprime to every `d ≤ Q`. -/
noncomputable def copBil225 {q : ℕ} (α β : ℕ → ℂ) (S T : Finset ℕ) (Q : ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ p ∈ (S ×ˢ T).filter (fun p => copcond225 Q p.1 ∧ copcond225 Q p.2),
    α p.1 * β p.2 * χ ((p.1 * p.2 : ℕ) : ZMod q)

/-- Non-coprime remainder of a box sum: pairs where some index shares a
factor `> 1` with some `d ≤ Q`. -/
noncomputable def noncopBil225 {q : ℕ} (α β : ℕ → ℂ) (S T : Finset ℕ) (Q : ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ p ∈ (S ×ˢ T).filter (fun p => ¬ (copcond225 Q p.1 ∧ copcond225 Q p.2)),
    α p.1 * β p.2 * χ ((p.1 * p.2 : ℕ) : ZMod q)

/-- **Coprime split (proved):** `box = coprime part + non-coprime remainder`. -/
theorem boxBil225_eq_cop_add_noncop225 {q : ℕ} (α β : ℕ → ℂ) (S T : Finset ℕ)
    (Q : ℕ) (χ : DirichletCharacter ℂ q) :
    boxBil225 α β S T χ = copBil225 α β S T Q χ + noncopBil225 α β S T Q χ := by
  have hprod : boxBil225 α β S T χ =
      ∑ p ∈ S ×ˢ T, α p.1 * β p.2 * χ ((p.1 * p.2 : ℕ) : ZMod q) := by
    unfold boxBil225
    rw [Finset.sum_product]
  rw [hprod]
  unfold copBil225 noncopBil225
  exact (Finset.sum_filter_add_sum_filter_not (S ×ˢ T)
    (fun p => copcond225 Q p.1 ∧ copcond225 Q p.2)
    (fun p => α p.1 * β p.2 * χ ((p.1 * p.2 : ℕ) : ZMod q))).symm

/-- **Non-coprime remainder bound (proved, generic):**
`‖noncop‖ ≤ (Σ_{bad S}|α|)(Σ_T|β|) + (Σ_S|α|)(Σ_{bad T}|β|)`, by the
union bound over the two bad index sets. The bad sums are estimated for
Vaughan coefficients in §4 (`badAlphaSum225`, `badBetaSum225`). -/
theorem noncopBil225_norm_le225 {q : ℕ} (α β : ℕ → ℂ) (S T : Finset ℕ) (Q : ℕ)
    (χ : DirichletCharacter ℂ q) :
    ‖noncopBil225 α β S T Q χ‖ ≤
      (∑ m ∈ S.filter (fun m => ¬ copcond225 Q m), ‖α m‖) * (∑ n ∈ T, ‖β n‖) +
      (∑ m ∈ S, ‖α m‖) * (∑ n ∈ T.filter (fun n => ¬ copcond225 Q n), ‖β n‖) := by
  have hterm : ∀ p : ℕ × ℕ,
      ‖α p.1 * β p.2 * χ ((p.1 * p.2 : ℕ) : ZMod q)‖ ≤ ‖α p.1‖ * ‖β p.2‖ :=
    fun p => norm_mul_mul_char_le225 _ _ χ _
  have hsplit : ∀ p : ℕ × ℕ,
      (if ¬ (copcond225 Q p.1 ∧ copcond225 Q p.2) then ‖α p.1‖ * ‖β p.2‖ else 0)
        ≤ (if ¬ copcond225 Q p.1 then ‖α p.1‖ * ‖β p.2‖ else 0) +
          (if ¬ copcond225 Q p.2 then ‖α p.1‖ * ‖β p.2‖ else 0) := by
    intro p
    by_cases h1 : copcond225 Q p.1 <;> by_cases h2 : copcond225 Q p.2
    · rw [ite_eq_right (fun h => h ⟨h1, h2⟩), ite_eq_right (not_not_intro h1),
        ite_eq_right (not_not_intro h2)]
      simp
    · rw [ite_eq_left (fun h => h2 h.2), ite_eq_right (not_not_intro h1), ite_eq_left h2]
      simp
    · rw [ite_eq_left (fun h => h1 h.1), ite_eq_left h1, ite_eq_right (not_not_intro h2)]
      simp
    · rw [ite_eq_left (fun h => h1 h.1), ite_eq_left h1, ite_eq_left h2]
      exact le_add_of_nonneg_right (by positivity)
  have hA : (∑ p ∈ S ×ˢ T,
        if ¬ copcond225 Q p.1 then ‖α p.1‖ * ‖β p.2‖ else 0) =
      (∑ m ∈ S.filter (fun m => ¬ copcond225 Q m), ‖α m‖) * (∑ n ∈ T, ‖β n‖) := by
    calc (∑ p ∈ S ×ˢ T,
          if ¬ copcond225 Q p.1 then ‖α p.1‖ * ‖β p.2‖ else 0)
        = ∑ m ∈ S, ∑ n ∈ T,
            if ¬ copcond225 Q m then ‖α m‖ * ‖β n‖ else 0 :=
          Finset.sum_product S T _
      _ = ∑ m ∈ S, (if ¬ copcond225 Q m then ‖α m‖ * (∑ n ∈ T, ‖β n‖) else 0) := by
          apply Finset.sum_congr rfl
          intro m _
          by_cases hm : ¬ copcond225 Q m
          · rw [ite_eq_left hm, Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => ite_eq_left hm
          · rw [ite_eq_right hm]
            exact Finset.sum_eq_zero fun n _ => ite_eq_right hm
      _ = ∑ m ∈ S, ((if ¬ copcond225 Q m then ‖α m‖ else 0) * (∑ n ∈ T, ‖β n‖)) := by
          apply Finset.sum_congr rfl
          intro m _
          by_cases hm : ¬ copcond225 Q m
          · rw [ite_eq_left hm, ite_eq_left hm]
          · rw [ite_eq_right hm, ite_eq_right hm, zero_mul]
      _ = (∑ m ∈ S.filter (fun m => ¬ copcond225 Q m), ‖α m‖) *
            (∑ n ∈ T, ‖β n‖) := by
          rw [← Finset.sum_mul, Finset.sum_filter]
  have hB : (∑ p ∈ S ×ˢ T,
        if ¬ copcond225 Q p.2 then ‖α p.1‖ * ‖β p.2‖ else 0) =
      (∑ m ∈ S, ‖α m‖) * (∑ n ∈ T.filter (fun n => ¬ copcond225 Q n), ‖β n‖) := by
    calc (∑ p ∈ S ×ˢ T,
          if ¬ copcond225 Q p.2 then ‖α p.1‖ * ‖β p.2‖ else 0)
        = ∑ m ∈ S, ∑ n ∈ T,
            if ¬ copcond225 Q n then ‖α m‖ * ‖β n‖ else 0 :=
          Finset.sum_product S T _
      _ = ∑ m ∈ S, ‖α m‖ *
            (∑ n ∈ T.filter (fun n => ¬ copcond225 Q n), ‖β n‖) := by
          apply Finset.sum_congr rfl
          intro m _
          rw [Finset.mul_sum, Finset.sum_filter]
      _ = (∑ m ∈ S, ‖α m‖) *
            (∑ n ∈ T.filter (fun n => ¬ copcond225 Q n), ‖β n‖) :=
          (Finset.sum_mul (s := S) (f := fun m => ‖α m‖)
            (a := ∑ n ∈ T.filter (fun n => ¬ copcond225 Q n), ‖β n‖)).symm
  unfold noncopBil225
  calc ‖∑ p ∈ (S ×ˢ T).filter (fun p => ¬ (copcond225 Q p.1 ∧ copcond225 Q p.2)),
        α p.1 * β p.2 * χ ((p.1 * p.2 : ℕ) : ZMod q)‖
      ≤ ∑ p ∈ (S ×ˢ T).filter (fun p => ¬ (copcond225 Q p.1 ∧ copcond225 Q p.2)),
          ‖α p.1 * β p.2 * χ ((p.1 * p.2 : ℕ) : ZMod q)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ (S ×ˢ T).filter (fun p => ¬ (copcond225 Q p.1 ∧ copcond225 Q p.2)),
          ‖α p.1‖ * ‖β p.2‖ :=
        Finset.sum_le_sum fun p _ => hterm p
    _ = ∑ p ∈ S ×ˢ T,
          if ¬ (copcond225 Q p.1 ∧ copcond225 Q p.2) then ‖α p.1‖ * ‖β p.2‖ else 0 :=
        Finset.sum_filter _ _
    _ ≤ ∑ p ∈ S ×ˢ T,
          ((if ¬ copcond225 Q p.1 then ‖α p.1‖ * ‖β p.2‖ else 0) +
            (if ¬ copcond225 Q p.2 then ‖α p.1‖ * ‖β p.2‖ else 0)) :=
        Finset.sum_le_sum fun p _ => hsplit p
    _ = (∑ p ∈ S ×ˢ T,
          if ¬ copcond225 Q p.1 then ‖α p.1‖ * ‖β p.2‖ else 0) +
        (∑ p ∈ S ×ˢ T,
          if ¬ copcond225 Q p.2 then ‖α p.1‖ * ‖β p.2‖ else 0) :=
        Finset.sum_add_distrib
    _ = (∑ m ∈ S.filter (fun m => ¬ copcond225 Q m), ‖α m‖) * (∑ n ∈ T, ‖β n‖) +
          (∑ m ∈ S, ‖α m‖) *
            (∑ n ∈ T.filter (fun n => ¬ copcond225 Q n), ‖β n‖) := by
        rw [hA, hB]

/-- **Primitive mean of a uniformly bounded family (proved):** if
`‖F q χ‖ ≤ B` for all primitive data, then
`∑_{q≤Q}∑^*_χ ‖F‖² ≤ Q²B²` (at most `φ(q) ≤ q ≤ Q` characters per modulus). -/
theorem primMeanSq_le225 {Q : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (F : ∀ q : ℕ, DirichletCharacter ℂ q → ℂ)
    (hF : ∀ q (χ : DirichletCharacter ℂ q), ‖F q χ‖ ≤ B) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then ‖F q χ‖ ^ 2 else 0) ≤ (Q : ℝ) ^ 2 * B ^ 2 := by
  have hinner : ∀ q ∈ Finset.Icc 1 Q,
      (∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then ‖F q χ‖ ^ 2 else 0) ≤ (Q : ℝ) * B ^ 2 := by
    intro q hq
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    haveI : NeZero q := ⟨by omega⟩
    have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      rw [Fintype.card_eq_nat_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    calc (∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then ‖F q χ‖ ^ 2 else 0)
        ≤ ∑ _χ : DirichletCharacter ℂ q, B ^ 2 := by
          apply Finset.sum_le_sum
          intro χ _
          by_cases hp : χ.IsPrimitive
          · rw [ite_eq_left hp]
            exact pow_le_pow_left₀ (norm_nonneg _) (hF q χ) 2
          · rw [ite_eq_right hp]; positivity
      _ = (q.totient : ℝ) * B ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      _ ≤ (Q : ℝ) * B ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hB 2)
          have hle : q.totient ≤ Q := (Nat.totient_le q).trans hqQ
          exact_mod_cast hle
  calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then ‖F q χ‖ ^ 2 else 0)
      ≤ ∑ _q ∈ Finset.Icc 1 Q, (Q : ℝ) * B ^ 2 :=
        Finset.sum_le_sum hinner
    _ = (Q : ℝ) ^ 2 * B ^ 2 := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp only [Nat.add_sub_cancel, nsmul_eq_mul]
        ring

/-! ## 2. Dyadic partition of the bilinear cut sum -/

/-- Bilinear cut character sum `∑_{m≤X}∑_{n≤X/m} α_mβ_nχ(mn)`. -/
noncomputable def psiCut225 {q : ℕ} (α β : ℕ → ℂ) (X : ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ (Finset.Icc 1 X).filter (fun n => m * n ≤ X),
    α m * β n * χ ((m * n : ℕ) : ZMod q)

/-- **Dyadic partition identity (proved):** the bilinear cut sum is the sum
of the cut dyadic box sums over `a, b ≤ log₂X`:
`ψ_{cut} = ∑_{a,b} cutBil225 αβ (D a) (D b) X χ`, by grouping the pair sum
over `{(m,n) : mn ≤ X}` by `(Nat.log 2 m, Nat.log 2 n)`. -/
theorem psiCut225_eq_sum_dyadic225 {q : ℕ} (α β : ℕ → ℂ) (X : ℕ)
    (χ : DirichletCharacter ℂ q) :
    psiCut225 α β X χ =
      ∑ a ∈ Finset.range (Nat.log 2 X + 1), ∑ b ∈ Finset.range (Nat.log 2 X + 1),
        cutBil225 α β (dyadic225 a) (dyadic225 b) X χ := by
  set L := Nat.log 2 X with hLdef
  set P : Finset (ℕ × ℕ) := (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
    (fun p => p.1 * p.2 ≤ X) with hPdef
  set term : ℕ × ℕ → ℂ := fun p => α p.1 * β p.2 * χ ((p.1 * p.2 : ℕ) : ZMod q) with htermdef
  have hpsiP : psiCut225 α β X χ = ∑ p ∈ P, term p := by
    unfold psiCut225
    rw [hPdef, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_filter]
  have hmaps : ∀ p ∈ P, (Nat.log 2 p.1, Nat.log 2 p.2) ∈
      Finset.range (L + 1) ×ˢ Finset.range (L + 1) := by
    intro p hp
    rw [hPdef, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hmI, hnI⟩, -⟩ := hp
    obtain ⟨-, hmX⟩ := Finset.mem_Icc.mp hmI
    obtain ⟨-, hnX⟩ := Finset.mem_Icc.mp hnI
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hmX),
      Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hnX)⟩
  have hfiber : ∀ a b : ℕ,
      (∑ p ∈ P.filter (fun p => (Nat.log 2 p.1, Nat.log 2 p.2) = (a, b)), term p) =
        cutBil225 α β (dyadic225 a) (dyadic225 b) X χ := by
    intro a b
    have hset : P.filter (fun p => (Nat.log 2 p.1, Nat.log 2 p.2) = (a, b)) =
        ((dyadic225 a) ×ˢ (dyadic225 b)).filter (fun p => p.1 * p.2 ≤ X) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, mem_dyadic225, Prod.mk.injEq]
      rw [hPdef]
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨⟨hm1, hmX⟩, ⟨hn1, hnX⟩⟩, hle⟩, hloga, hlogb⟩
        have hmpos : p.1 ≠ 0 := by omega
        have hnpos : p.2 ≠ 0 := by omega
        have hma := (log_two_eq_iff_mem_dyadic225 hmpos).mp hloga
        have hnb := (log_two_eq_iff_mem_dyadic225 hnpos).mp hlogb
        rw [mem_dyadic225] at hma hnb
        exact ⟨⟨hma, hnb⟩, hle⟩
      · rintro ⟨⟨hma, hnb⟩, hle⟩
        have hpa : 0 < 2 ^ a := (by positivity)
        have hpb : 0 < 2 ^ b := (by positivity)
        have hm1 : 1 ≤ p.1 := le_trans hpa hma.1
        have hn1 : 1 ≤ p.2 := le_trans hpb hnb.1
        have hmX : p.1 ≤ X :=
          (Nat.le_mul_of_pos_right p.1 (by omega : 0 < p.2)).trans hle
        have hnX : p.2 ≤ X :=
          (Nat.le_mul_of_pos_left p.2 (by omega : 0 < p.1)).trans hle
        have hloga : Nat.log 2 p.1 = a :=
          (log_two_eq_iff_mem_dyadic225 (by omega)).mpr
            (mem_dyadic225.mpr hma)
        have hlogb : Nat.log 2 p.2 = b :=
          (log_two_eq_iff_mem_dyadic225 (by omega)).mpr
            (mem_dyadic225.mpr hnb)
        exact ⟨⟨⟨⟨hm1, hmX⟩, ⟨hn1, hnX⟩⟩, hle⟩, hloga, hlogb⟩
    rw [hset]
    unfold cutBil225
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_filter]
  calc psiCut225 α β X χ
      = ∑ p ∈ P, term p := hpsiP
    _ = ∑ y ∈ Finset.range (L + 1) ×ˢ Finset.range (L + 1),
          ∑ p ∈ P.filter (fun p => (Nat.log 2 p.1, Nat.log 2 p.2) = y), term p :=
        (Finset.sum_fiberwise_of_maps_to hmaps term).symm
    _ = ∑ y ∈ Finset.range (L + 1) ×ˢ Finset.range (L + 1),
          cutBil225 α β (dyadic225 y.1) (dyadic225 y.2) X χ :=
        Finset.sum_congr rfl fun y _ => hfiber y.1 y.2
    _ = ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1),
          cutBil225 α β (dyadic225 a) (dyadic225 b) X χ :=
        Finset.sum_product _ _ _

/-- Weighted bilinear cut mean: `∑_{2≤d≤Q} (F/d)∑^*_χ ‖ψ_{cut}(X,χ)‖²`. -/
noncomputable def wCut225 (F : ℝ) (α β : ℕ → ℂ) (X Q : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 2 Q, (F / (d : ℝ)) *
    ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
      ‖psiCut225 α β X ψ‖ ^ 2

theorem wCut225_nonneg225 {F : ℝ} (hF : 0 ≤ F) (α β : ℕ → ℂ) (X Q : ℕ) :
    0 ≤ wCut225 F α β X Q := by
  unfold wCut225
  exact Finset.sum_nonneg fun d _ =>
    mul_nonneg (div_nonneg hF (Nat.cast_nonneg d))
      (Finset.sum_nonneg fun ψ _ => pow_nonneg (norm_nonneg _) 2)

/-- **Generic weighted assembly (proved):** for any coefficients `α, β` and
any per-box mean bounds `BoxB a b` for the dyadic cut boxes,
`wCut225 ≤ F·(log₂X+1)²·∑_{a,b} BoxB a b`. The `(log₂X+1)²` factor is
Cauchy–Schwarz over the dyadic boxes. -/
theorem wCut225_le225 {F : ℝ} (hF : 0 ≤ F) (α β : ℕ → ℂ) (X Q : ℕ)
    (BoxB : ℕ → ℕ → ℝ)
    (hBox : ∀ a b : ℕ,
      (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖cutBil225 α β (dyadic225 a) (dyadic225 b) X χ‖ ^ 2 else 0) ≤ BoxB a b) :
    wCut225 F α β X Q ≤
      F * (((Nat.log 2 X + 1 : ℕ) : ℝ)) ^ 2 *
        ∑ a ∈ Finset.range (Nat.log 2 X + 1), ∑ b ∈ Finset.range (Nat.log 2 X + 1),
          BoxB a b := by
  set L := Nat.log 2 X with hLdef
  set S1 : Finset (ℕ × ℕ) :=
    Finset.range (L + 1) ×ˢ Finset.range (L + 1) with hS1def
  set C : ℝ := (((L + 1 : ℕ) : ℝ)) ^ 2 with hCdef
  have hCnn : 0 ≤ C := by rw [hCdef]; positivity
  have hcard : ((S1.card : ℝ)) = C := by
    rw [hS1def, hCdef, Finset.card_product, Finset.card_range]
    push_cast
    ring
  have hCauchy : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ‖psiCut225 α β X χ‖ ^ 2 ≤
        C * ∑ p ∈ S1, ‖cutBil225 α β (dyadic225 p.1) (dyadic225 p.2) X χ‖ ^ 2 := by
    intro q χ
    have hdecomp : psiCut225 α β X χ =
        ∑ p ∈ S1, cutBil225 α β (dyadic225 p.1) (dyadic225 p.2) X χ := by
      rw [psiCut225_eq_sum_dyadic225 α β X χ, hS1def, Finset.sum_product]
    calc ‖psiCut225 α β X χ‖ ^ 2
        = ‖∑ p ∈ S1, cutBil225 α β (dyadic225 p.1) (dyadic225 p.2) X χ‖ ^ 2 := by
          rw [hdecomp]
      _ ≤ (∑ p ∈ S1, ‖cutBil225 α β (dyadic225 p.1) (dyadic225 p.2) X χ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (S1.card : ℝ) *
            ∑ p ∈ S1, ‖cutBil225 α β (dyadic225 p.1) (dyadic225 p.2) X χ‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = C * ∑ p ∈ S1, ‖cutBil225 α β (dyadic225 p.1) (dyadic225 p.2) X χ‖ ^ 2 := by
          rw [hcard]
  have hswap : ∀ (f : ℕ × ℕ → ∀ q : ℕ, DirichletCharacter ℂ q → ℝ),
      (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        ∑ p ∈ S1, f p q χ) =
      ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1),
        ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q, f (a, b) q χ := by
    intro f
    calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q, ∑ p ∈ S1, f p q χ)
        = ∑ q ∈ Finset.Icc 1 Q, ∑ p ∈ S1, ∑ χ : DirichletCharacter ℂ q, f p q χ :=
          Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ p ∈ S1, ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q, f p q χ :=
          Finset.sum_comm
      _ = ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1),
            ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q, f (a, b) q χ := by
          rw [hS1def, Finset.sum_product]
  have hmean : (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then ‖psiCut225 α β X χ‖ ^ 2 else 0) ≤
      C * ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1), BoxB a b := by
    have hstep : (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then ‖psiCut225 α β X χ‖ ^ 2 else 0) ≤
        ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          C * (∑ p ∈ S1,
            if χ.IsPrimitive then
              ‖cutBil225 α β (dyadic225 p.1) (dyadic225 p.2) X χ‖ ^ 2
            else 0) := by
      apply Finset.sum_le_sum
      intro q _
      apply Finset.sum_le_sum
      intro χ _
      by_cases hp : χ.IsPrimitive
      · rw [ite_eq_left hp]
        calc ‖psiCut225 α β X χ‖ ^ 2
            ≤ C * ∑ p ∈ S1,
                ‖cutBil225 α β (dyadic225 p.1) (dyadic225 p.2) X χ‖ ^ 2 :=
              hCauchy χ
          _ = C * (∑ p ∈ S1,
                if χ.IsPrimitive then
                  ‖cutBil225 α β (dyadic225 p.1) (dyadic225 p.2) X χ‖ ^ 2
                else 0) := by
              congr 1
              exact Finset.sum_congr rfl fun p _ => (ite_eq_left hp).symm
      · simp [hp]
    calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then ‖psiCut225 α β X χ‖ ^ 2 else 0)
        ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
            C * (∑ p ∈ S1,
              if χ.IsPrimitive then
                ‖cutBil225 α β (dyadic225 p.1) (dyadic225 p.2) X χ‖ ^ 2
              else 0) := hstep
      _ = C * (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q, ∑ p ∈ S1,
            if χ.IsPrimitive then
              ‖cutBil225 α β (dyadic225 p.1) (dyadic225 p.2) X χ‖ ^ 2
            else 0) := by
          simp only [← Finset.mul_sum]
      _ = C * ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1),
            (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
              if χ.IsPrimitive then
                ‖cutBil225 α β (dyadic225 a) (dyadic225 b) X χ‖ ^ 2 else 0) := by
          congr 1
          exact hswap (fun p q χ => if χ.IsPrimitive then
            ‖cutBil225 α β (dyadic225 p.1) (dyadic225 p.2) X χ‖ ^ 2 else 0)
      _ ≤ C * ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1), BoxB a b :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hBox a b) hCnn
  have hw1 : wCut225 F α β X Q ≤
      F * ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then ‖psiCut225 α β X χ‖ ^ 2 else 0 := by
    unfold wCut225
    refine (weighted_Icc_two_le223 hF
      (fun d => Finset.sum_nonneg fun ψ _ => pow_nonneg (norm_nonneg _) 2) Q).trans_eq ?_
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    exact Finset.sum_filter _ _
  calc wCut225 F α β X Q
      ≤ F * ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then ‖psiCut225 α β X χ‖ ^ 2 else 0 := hw1
    _ ≤ F * (C * ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1), BoxB a b) :=
        mul_le_mul_of_nonneg_left hmean hF
    _ = F * (((Nat.log 2 X + 1 : ℕ) : ℝ)) ^ 2 *
          ∑ a ∈ Finset.range (Nat.log 2 X + 1), ∑ b ∈ Finset.range (Nat.log 2 X + 1),
            BoxB a b := by
        rw [hCdef, hLdef]; ring

/-- **Generic per-box cut mean bound (proved):** for any `α, β` on boxes
`S × T` with `T ⊆ [1, N₂]` and coefficient bounds
`Σ|α|² ≤ A₂`, `Σ|β|² ≤ B₂`, `Σ|α| ≤ A₁`, `Σ|β| ≤ B₁`,
`Σ'‖cut box‖² ≤ 2·(8|S|(N₂+Q²)A₂B₂) + 2Q²(A₁B₁)²`.
The first term is Phase 136 (`typeII_box_mean_le`) on the full box; the
second is the trivial leftover (`primMeanSq_le225`). This is the exact
point where a sharpened Phase 136 core bound would improve the scale. -/
theorem cutBoxMean_le_of_bounds225 {Q X N₂ : ℕ} {S T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 N₂) {α β : ℕ → ℂ} {A₂ B₂ A₁ B₁ : ℝ}
    (hA₂ : (∑ m ∈ S, ‖α m‖ ^ 2) ≤ A₂) (hB₂ : (∑ n ∈ T, ‖β n‖ ^ 2) ≤ B₂)
    (hA₁ : (∑ m ∈ S, ‖α m‖) ≤ A₁) (hB₁ : (∑ n ∈ T, ‖β n‖) ≤ B₁) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then ‖cutBil225 α β S T X χ‖ ^ 2 else 0) ≤
      2 * (8 * (S.card : ℝ) * ((N₂ : ℝ) + (Q : ℝ) ^ 2) * A₂ * B₂) +
        2 * (Q : ℝ) ^ 2 * (A₁ * B₁) ^ 2 := by
  have hαnn : (0 : ℝ) ≤ ∑ m ∈ S, ‖α m‖ ^ 2 :=
    Finset.sum_nonneg fun m _ => by positivity
  have hβnn : (0 : ℝ) ≤ ∑ n ∈ T, ‖β n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  have hA₂nn : (0 : ℝ) ≤ A₂ := hαnn.trans hA₂
  have hKnn : (0 : ℝ) ≤ 8 * (S.card : ℝ) * ((N₂ : ℝ) + (Q : ℝ) ^ 2) := by positivity
  have hcut_eq : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      cutBil225 α β S T X χ = boxBil225 α β S T χ - leftBil225 α β S T X χ := by
    intro q χ
    rw [boxBil225_eq_cut_add_left225 α β S T X χ]
    abel
  have hper : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      (if χ.IsPrimitive then ‖cutBil225 α β S T X χ‖ ^ 2 else 0) ≤
        2 * (if χ.IsPrimitive then ‖boxBil225 α β S T χ‖ ^ 2 else 0) +
          2 * (if χ.IsPrimitive then ‖leftBil225 α β S T X χ‖ ^ 2 else 0) := by
    intro q χ
    by_cases hp : χ.IsPrimitive
    · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp, hcut_eq χ]
      exact norm_sub_sq_le225 _ _
    · simp [hp]
  have hsumle : (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then ‖cutBil225 α β S T X χ‖ ^ 2 else 0) ≤
      2 * (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then ‖boxBil225 α β S T χ‖ ^ 2 else 0) +
        2 * (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then ‖leftBil225 α β S T X χ‖ ^ 2 else 0) := by
    calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then ‖cutBil225 α β S T X χ‖ ^ 2 else 0)
        ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
            (2 * (if χ.IsPrimitive then ‖boxBil225 α β S T χ‖ ^ 2 else 0) +
              2 * (if χ.IsPrimitive then ‖leftBil225 α β S T X χ‖ ^ 2 else 0)) :=
          Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun χ _ => hper q χ
      _ = ∑ q ∈ Finset.Icc 1 Q,
            (2 * (∑ χ : DirichletCharacter ℂ q,
                if χ.IsPrimitive then ‖boxBil225 α β S T χ‖ ^ 2 else 0) +
              2 * (∑ χ : DirichletCharacter ℂ q,
                if χ.IsPrimitive then ‖leftBil225 α β S T X χ‖ ^ 2 else 0)) := by
          apply Finset.sum_congr rfl
          intro q _
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 2 * (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
            if χ.IsPrimitive then ‖boxBil225 α β S T χ‖ ^ 2 else 0) +
          2 * (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
            if χ.IsPrimitive then ‖leftBil225 α β S T X χ‖ ^ 2 else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hfull : (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then ‖boxBil225 α β S T χ‖ ^ 2 else 0) ≤
      8 * (S.card : ℝ) * ((N₂ : ℝ) + (Q : ℝ) ^ 2) * A₂ * B₂ := by
    calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then ‖boxBil225 α β S T χ‖ ^ 2 else 0)
        = ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
            if χ.IsPrimitive then
              ‖∑ m ∈ S, ∑ n ∈ T, α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
            else 0 := rfl
      _ ≤ 8 * (S.card : ℝ) * ((N₂ : ℝ) + (Q : ℝ) ^ 2) *
            (∑ m ∈ S, ‖α m‖ ^ 2) * (∑ n ∈ T, ‖β n‖ ^ 2) :=
          typeII_box_mean_le hT α β
      _ ≤ 8 * (S.card : ℝ) * ((N₂ : ℝ) + (Q : ℝ) ^ 2) * A₂ * B₂ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA₂ hKnn) hB₂ hβnn
            (mul_nonneg hKnn hA₂nn)
  have hleft : (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then ‖leftBil225 α β S T X χ‖ ^ 2 else 0) ≤
      (Q : ℝ) ^ 2 * (A₁ * B₁) ^ 2 := by
    have hA₁nn : (0 : ℝ) ≤ A₁ :=
      (Finset.sum_nonneg fun m _ => norm_nonneg _).trans hA₁
    have hB₁nn : (0 : ℝ) ≤ B₁ :=
      (Finset.sum_nonneg fun n _ => norm_nonneg _).trans hB₁
    exact primMeanSq_le225 (mul_nonneg hA₁nn hB₁nn)
      (fun q χ => leftBil225 α β S T X χ)
      (fun q χ => (leftBil225_norm_le225 α β S T X χ).trans
        (mul_le_mul hA₁ hB₁ (Finset.sum_nonneg fun n _ => norm_nonneg _) hA₁nn))
  calc (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then ‖cutBil225 α β S T X χ‖ ^ 2 else 0)
      ≤ 2 * (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
            if χ.IsPrimitive then ‖boxBil225 α β S T χ‖ ^ 2 else 0) +
          2 * (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
            if χ.IsPrimitive then ‖leftBil225 α β S T X χ‖ ^ 2 else 0) := hsumle
    _ ≤ 2 * (8 * (S.card : ℝ) * ((N₂ : ℝ) + (Q : ℝ) ^ 2) * A₂ * B₂) +
          2 * ((Q : ℝ) ^ 2 * (A₁ * B₁) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hfull (by norm_num))
          (mul_le_mul_of_nonneg_left hleft (by norm_num))
    _ = 2 * (8 * (S.card : ℝ) * ((N₂ : ℝ) + (Q : ℝ) ^ 2) * A₂ * B₂) +
          2 * (Q : ℝ) ^ 2 * (A₁ * B₁) ^ 2 := by ring

/-- Boxes with `2^a·2^b > X` have empty cut part (proved). -/
theorem cutBil225_eq_zero_of_gt225 {q : ℕ} (α β : ℕ → ℂ) {a b X : ℕ}
    (h : X < 2 ^ a * 2 ^ b) (χ : DirichletCharacter ℂ q) :
    cutBil225 α β (dyadic225 a) (dyadic225 b) X χ = 0 := by
  unfold cutBil225
  apply Finset.sum_eq_zero
  intro m hm
  rw [mem_dyadic225] at hm
  have hempty : (dyadic225 b).filter (fun n => m * n ≤ X) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro n hn
    rw [mem_dyadic225] at hn
    have hge : 2 ^ a * 2 ^ b ≤ m * n := Nat.mul_le_mul hm.1 hn.1
    omega
  rw [hempty]
  simp

/-! ## 3. Vaughan per-box bounds, `E225`, and the assembly -/

theorem dyadic225_subset_Icc225 (b : ℕ) :
    dyadic225 b ⊆ Finset.Icc 1 (2 ^ (b + 1)) := by
  intro n hn
  rw [mem_dyadic225] at hn
  have hpb : 0 < 2 ^ b := (by positivity)
  exact Finset.mem_Icc.mpr ⟨by omega, hn.2.le⟩

/-- `Σ_{m∈D a}|core_{u,v}(m)|² ≤ 576·(2^a)³`, from `|core d| ≤ 12d ≤ 24·2^a`
on `D a` and `|D a| = 2^a`. Uniform in `u, v`. -/
theorem sum_norm_sq_coreC225_dyadic_le (u v a : ℕ) :
    (∑ m ∈ dyadic225 a, ‖coreC225 u v m‖ ^ 2) ≤
      576 * (((2 ^ a : ℕ) : ℝ)) ^ 3 := by
  have hcast : (((2 ^ (a + 1) : ℕ) : ℝ)) = 2 * (((2 ^ a : ℕ) : ℝ)) := by
    push_cast
    rw [pow_succ]
    ring
  have hpt : ∀ m ∈ dyadic225 a, ‖coreC225 u v m‖ ^ 2 ≤
      (24 * (((2 ^ a : ℕ) : ℝ))) ^ 2 := by
    intro m hm
    rw [mem_dyadic225] at hm
    have hle : ‖coreC225 u v m‖ ≤ 24 * (((2 ^ a : ℕ) : ℝ)) := by
      calc ‖coreC225 u v m‖ ≤ 12 * (m : ℝ) := norm_coreC225_le u v m
        _ ≤ 12 * (((2 ^ (a + 1) : ℕ) : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            have h1 : m ≤ 2 ^ (a + 1) := hm.2.le
            exact_mod_cast h1
        _ = 24 * (((2 ^ a : ℕ) : ℝ)) := by rw [hcast]; ring
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  calc (∑ m ∈ dyadic225 a, ‖coreC225 u v m‖ ^ 2)
      ≤ ∑ _m ∈ dyadic225 a, (24 * (((2 ^ a : ℕ) : ℝ))) ^ 2 :=
        Finset.sum_le_sum hpt
    _ = 576 * (((2 ^ a : ℕ) : ℝ)) ^ 3 := by
        rw [Finset.sum_const, card_dyadic225, nsmul_eq_mul]
        ring

/-- `Σ_{m∈D a}|core_{u,v}(m)| ≤ 24·(2^a)²`, same pointwise bound. -/
theorem sum_norm_coreC225_dyadic_le (u v a : ℕ) :
    (∑ m ∈ dyadic225 a, ‖coreC225 u v m‖) ≤
      24 * (((2 ^ a : ℕ) : ℝ)) ^ 2 := by
  have hcast : (((2 ^ (a + 1) : ℕ) : ℝ)) = 2 * (((2 ^ a : ℕ) : ℝ)) := by
    push_cast
    rw [pow_succ]
    ring
  have hpt : ∀ m ∈ dyadic225 a, ‖coreC225 u v m‖ ≤ 24 * (((2 ^ a : ℕ) : ℝ)) := by
    intro m hm
    rw [mem_dyadic225] at hm
    calc ‖coreC225 u v m‖ ≤ 12 * (m : ℝ) := norm_coreC225_le u v m
      _ ≤ 12 * (((2 ^ (a + 1) : ℕ) : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact_mod_cast hm.2.le
      _ = 24 * (((2 ^ a : ℕ) : ℝ)) := by rw [hcast]; ring
  calc (∑ m ∈ dyadic225 a, ‖coreC225 u v m‖)
      ≤ ∑ _m ∈ dyadic225 a, (24 * (((2 ^ a : ℕ) : ℝ))) :=
        Finset.sum_le_sum hpt
    _ = 24 * (((2 ^ a : ℕ) : ℝ)) ^ 2 := by
        rw [Finset.sum_const, card_dyadic225, nsmul_eq_mul]
        ring

theorem sum_norm_sq_one_dyadic225 (b : ℕ) :
    (∑ n ∈ dyadic225 b, ‖(1 : ℂ)‖ ^ 2) = (((2 ^ b : ℕ) : ℝ)) := by
  rw [Finset.sum_const, card_dyadic225]
  simp

theorem sum_norm_one_dyadic225 (b : ℕ) :
    (∑ n ∈ dyadic225 b, ‖(1 : ℂ)‖) = (((2 ^ b : ℕ) : ℝ)) := by
  rw [Finset.sum_const, card_dyadic225]
  simp

/-- Explicit per-box term for the `(core, 1)` cut boxes: Phase 136 full term
with `576·(2^a)³`, plus trivial leftover; `0` when the cut box is empty. -/
noncomputable def boxTerm225 (Q X a b : ℕ) : ℝ :=
  if 2 ^ a * 2 ^ b ≤ X then
    2 * (8 * (((2 ^ a : ℕ) : ℝ)) * ((((2 ^ (b + 1) : ℕ) : ℝ)) + (Q : ℝ) ^ 2) *
      (576 * (((2 ^ a : ℕ) : ℝ)) ^ 3) * (((2 ^ b : ℕ) : ℝ))) +
    2 * (Q : ℝ) ^ 2 * ((24 * (((2 ^ a : ℕ) : ℝ)) ^ 2) * (((2 ^ b : ℕ) : ℝ))) ^ 2
  else 0

/-- **Per-box bound for the Vaughan core boxes (proved):**
`Σ'‖cutBil225 (core,1) (D a) (D b)‖² ≤ boxTerm225 Q X a b`. -/
theorem vaughanCoreCutBoxMean_le225 {Q X u v a b : ℕ} :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖cutBil225 (coreC225 u v) (fun _ => (1 : ℂ)) (dyadic225 a) (dyadic225 b) X χ‖ ^ 2
      else 0) ≤ boxTerm225 Q X a b := by
  by_cases hle : 2 ^ a * 2 ^ b ≤ X
  · rw [boxTerm225, ite_eq_left hle]
    have hgen := cutBoxMean_le_of_bounds225 (Q := Q) (X := X)
      (S := dyadic225 a) (T := dyadic225 b)
      (N₂ := 2 ^ (b + 1)) (dyadic225_subset_Icc225 b)
      (α := coreC225 u v) (β := fun _ => (1 : ℂ))
      (A₂ := 576 * (((2 ^ a : ℕ) : ℝ)) ^ 3) (B₂ := (((2 ^ b : ℕ) : ℝ)))
      (A₁ := 24 * (((2 ^ a : ℕ) : ℝ)) ^ 2) (B₁ := (((2 ^ b : ℕ) : ℝ)))
      (sum_norm_sq_coreC225_dyadic_le u v a)
      (le_of_eq (sum_norm_sq_one_dyadic225 b))
      (sum_norm_coreC225_dyadic_le u v a)
      (le_of_eq (sum_norm_one_dyadic225 b))
    rw [card_dyadic225] at hgen
    exact hgen
  · rw [boxTerm225, ite_eq_right hle]
    have hgt : X < 2 ^ a * 2 ^ b := not_le.mp hle
    have hz : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
        cutBil225 (coreC225 u v) (fun _ => (1 : ℂ)) (dyadic225 a) (dyadic225 b) X χ = 0 :=
      fun q χ => cutBil225_eq_zero_of_gt225 _ _ hgt χ
    have hz0 : (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖cutBil225 (coreC225 u v) (fun _ => (1 : ℂ)) (dyadic225 a) (dyadic225 b) X χ‖ ^ 2
        else 0) = 0 := by simp [hz]
    rw [hz0]

/-- The explicit error term for `TypeIIBoxDecomp224`: medium weight times
`(log₂X+1)²` (Cauchy over boxes) times the sum of per-box terms at
`Q = qMed222 X`. -/
noncomputable def E225 (X : ℕ) : ℝ :=
  medF223 X * (((Nat.log 2 X + 1 : ℕ) : ℝ)) ^ 2 *
    ∑ a ∈ Finset.range (Nat.log 2 X + 1), ∑ b ∈ Finset.range (Nat.log 2 X + 1),
      boxTerm225 (qMed222 X) X a b

/-- Phase 224's bilinear identity in `psiCut225` form (proved): the full
Type-II character sum is the generic cut sum with `α = core`, `β = 1`. -/
theorem psiChiOf_vaughanTypeII_eq_psiCut225 {q : ℕ} (u v X : ℕ)
    (χ : DirichletCharacter ℂ q) :
    psiChiOf (fun n => vaughanTypeII u v n) X χ =
      psiCut225 (coreC225 u v) (fun _ => (1 : ℂ)) X χ := by
  rw [psiChiOf_vaughanTypeII_eq_bilinear224 u v X χ]
  unfold psiCut225 coreC225 typeIICore225
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.cast_mul, map_mul]
  ring

theorem wSingleD_vaughanTypeII_eq_wCut225 (F : ℝ) (u v X Q : ℕ) :
    wSingleD223 F (fun n => vaughanTypeII u v n) X Q =
      wCut225 F (coreC225 u v) (fun _ => (1 : ℂ)) X Q := by
  unfold wSingleD223 wCut225 primPieceSq223
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  exact Finset.sum_congr rfl fun ψ _ => by
    rw [psiChiOf_vaughanTypeII_eq_psiCut225 u v X ψ]

/-- **Tier A (lossy): `TypeIIBoxDecomp224 U V E225` proved unconditionally**
for all `U, V`, with the explicit `E225` above. The decomposition (cut
identity, dyadic partition, Phase 136 full boxes, trivial leftover) is
exact; `E225` is *not* at target scale `X²/(log X)^B` — see header. -/
theorem typeIIBoxDecomp224_proved225 (U V : ℕ → ℕ) :
    TypeIIBoxDecomp224 U V E225 := by
  intro X hlog
  unfold E225
  rw [wSingleD_vaughanTypeII_eq_wCut225]
  exact wCut225_le225 (medF223_nonneg_of_one_le_log hlog) _ _ X (qMed222 X)
    (boxTerm225 (qMed222 X) X) (fun a b => vaughanCoreCutBoxMean_le225)

/-! ## 3b. The `μ × Λ` bilinear cut sum (Phase 136 factors, cleaner bound) -/

theorem sum_norm_sq_alpha225_dyadic_le (u a : ℕ) :
    (∑ m ∈ dyadic225 a, ‖alpha225 u m‖ ^ 2) ≤ (((2 ^ a : ℕ) : ℝ)) := by
  calc (∑ m ∈ dyadic225 a, ‖alpha225 u m‖ ^ 2)
      ≤ ∑ _m ∈ dyadic225 a, (1 : ℝ) :=
        Finset.sum_le_sum fun m _ =>
          pow_le_one₀ (norm_nonneg _) (norm_alpha225_le u m)
    _ = (((2 ^ a : ℕ) : ℝ)) := by
        rw [Finset.sum_const, card_dyadic225]
        simp

theorem sum_norm_alpha225_dyadic_le (u a : ℕ) :
    (∑ m ∈ dyadic225 a, ‖alpha225 u m‖) ≤ (((2 ^ a : ℕ) : ℝ)) := by
  calc (∑ m ∈ dyadic225 a, ‖alpha225 u m‖)
      ≤ ∑ _m ∈ dyadic225 a, (1 : ℝ) :=
        Finset.sum_le_sum fun m _ => norm_alpha225_le u m
    _ = (((2 ^ a : ℕ) : ℝ)) := by
        rw [Finset.sum_const, card_dyadic225]
        simp

/-- On `D b`, `‖β_n‖ ≤ b + 1`: `Λ(n) ≤ log n ≤ log(2^{b+1}) = (b+1)·log 2 ≤ b+1`. -/
theorem norm_beta225_le_succ (v b n : ℕ) (hn : n ∈ dyadic225 b) :
    ‖beta225 v n‖ ≤ (b : ℝ) + 1 := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  rw [mem_dyadic225] at hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have hpb : 0 < 2 ^ b := (by positivity)
    exact_mod_cast (by omega : 0 < n)
  have hle : (n : ℝ) ≤ (((2 ^ (b + 1) : ℕ) : ℝ)) := by exact_mod_cast hn.2.le
  calc ‖beta225 v n‖ ≤ ArithmeticFunction.vonMangoldt n := norm_beta225_le v n
    _ ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
    _ ≤ Real.log (((2 ^ (b + 1) : ℕ) : ℝ)) := Real.log_le_log hn0 hle
    _ = ((b : ℝ) + 1) * Real.log 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        push_cast
        ring
    _ ≤ ((b : ℝ) + 1) * 1 :=
        mul_le_mul_of_nonneg_left hlog2 (by positivity)
    _ = (b : ℝ) + 1 := mul_one _

theorem sum_norm_sq_beta225_dyadic_le (v b : ℕ) :
    (∑ n ∈ dyadic225 b, ‖beta225 v n‖ ^ 2) ≤
      (((2 ^ b : ℕ) : ℝ)) * ((b : ℝ) + 1) ^ 2 := by
  calc (∑ n ∈ dyadic225 b, ‖beta225 v n‖ ^ 2)
      ≤ ∑ _n ∈ dyadic225 b, ((b : ℝ) + 1) ^ 2 :=
        Finset.sum_le_sum fun n hn =>
          pow_le_pow_left₀ (norm_nonneg _) (norm_beta225_le_succ v b n hn) 2
    _ = (((2 ^ b : ℕ) : ℝ)) * ((b : ℝ) + 1) ^ 2 := by
        rw [Finset.sum_const, card_dyadic225, nsmul_eq_mul]

theorem sum_norm_beta225_dyadic_le (v b : ℕ) :
    (∑ n ∈ dyadic225 b, ‖beta225 v n‖) ≤
      (((2 ^ b : ℕ) : ℝ)) * ((b : ℝ) + 1) := by
  calc (∑ n ∈ dyadic225 b, ‖beta225 v n‖)
      ≤ ∑ _n ∈ dyadic225 b, ((b : ℝ) + 1) :=
        Finset.sum_le_sum fun n hn => norm_beta225_le_succ v b n hn
    _ = (((2 ^ b : ℕ) : ℝ)) * ((b : ℝ) + 1) := by
        rw [Finset.sum_const, card_dyadic225, nsmul_eq_mul]

/-- Explicit per-box term for the `(μdiff, Λdiff)` cut boxes. -/
noncomputable def muΛBoxTerm225 (Q X a b : ℕ) : ℝ :=
  if 2 ^ a * 2 ^ b ≤ X then
    2 * (8 * (((2 ^ a : ℕ) : ℝ)) * ((((2 ^ (b + 1) : ℕ) : ℝ)) + (Q : ℝ) ^ 2) *
      (((2 ^ a : ℕ) : ℝ)) * ((((2 ^ b : ℕ) : ℝ)) * ((b : ℝ) + 1) ^ 2)) +
    2 * (Q : ℝ) ^ 2 * ((((2 ^ a : ℕ) : ℝ)) *
      ((((2 ^ b : ℕ) : ℝ)) * ((b : ℝ) + 1))) ^ 2
  else 0

/-- **Per-box bound for the Phase 136 factors (proved):**
`Σ'‖cutBil225 (α225, β225) (D a) (D b)‖² ≤ muΛBoxTerm225 Q X a b`. -/
theorem vaughanMuΛCutBoxMean_le225 {Q X u v a b : ℕ} :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖cutBil225 (alpha225 u) (beta225 v) (dyadic225 a) (dyadic225 b) X χ‖ ^ 2
      else 0) ≤ muΛBoxTerm225 Q X a b := by
  by_cases hle : 2 ^ a * 2 ^ b ≤ X
  · rw [muΛBoxTerm225, ite_eq_left hle]
    have hgen := cutBoxMean_le_of_bounds225 (Q := Q) (X := X)
      (S := dyadic225 a) (T := dyadic225 b)
      (N₂ := 2 ^ (b + 1)) (dyadic225_subset_Icc225 b)
      (α := alpha225 u) (β := beta225 v)
      (A₂ := (((2 ^ a : ℕ) : ℝ))) (B₂ := (((2 ^ b : ℕ) : ℝ)) * ((b : ℝ) + 1) ^ 2)
      (A₁ := (((2 ^ a : ℕ) : ℝ))) (B₁ := (((2 ^ b : ℕ) : ℝ)) * ((b : ℝ) + 1))
      (sum_norm_sq_alpha225_dyadic_le u a)
      (sum_norm_sq_beta225_dyadic_le v b)
      (sum_norm_alpha225_dyadic_le u a)
      (sum_norm_beta225_dyadic_le v b)
    rw [card_dyadic225] at hgen
    exact hgen
  · rw [muΛBoxTerm225, ite_eq_right hle]
    have hgt : X < 2 ^ a * 2 ^ b := not_le.mp hle
    have hz : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
        cutBil225 (alpha225 u) (beta225 v) (dyadic225 a) (dyadic225 b) X χ = 0 :=
      fun q χ => cutBil225_eq_zero_of_gt225 _ _ hgt χ
    have hz0 : (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then
          ‖cutBil225 (alpha225 u) (beta225 v) (dyadic225 a) (dyadic225 b) X χ‖ ^ 2
        else 0) = 0 := by simp [hz]
    rw [hz0]

/-- **Weighted `μ × Λ` bilinear cut sum (proved):** the generic assembly at
Phase 136's own factors, with explicit per-box terms. This bounds
`∑_{mn≤X} μdiff(m)Λdiff(n)χ(m)χ(n)` in weighted mean square; it is not by
itself the full `*ζ` Vaughan piece (see header). -/
theorem wCut225_vaughanMuΛ_le225 {F : ℝ} (hF : 0 ≤ F) (u v X Q : ℕ) :
    wCut225 F (alpha225 u) (beta225 v) X Q ≤
      F * (((Nat.log 2 X + 1 : ℕ) : ℝ)) ^ 2 *
        ∑ a ∈ Finset.range (Nat.log 2 X + 1), ∑ b ∈ Finset.range (Nat.log 2 X + 1),
          muΛBoxTerm225 Q X a b :=
  wCut225_le225 hF _ _ X Q (muΛBoxTerm225 Q X)
    (fun a b => vaughanMuΛCutBoxMean_le225)

/-! ## 4. Non-coprime classes for Vaughan coefficients -/

/-- **Bad-index count (proved):** at most `2M(1 + log Q) + Q` indices in
`(M, 2M]` fail to be coprime to some `d ≤ Q`. Each such index is divisible
by a prime `p ≤ Q`, hence by some `d ∈ [2, Q]`; the multiples of `d` in the
interval number `≤ 2M/d + 1` (`card_filter_dvd_Icc_le224`), and
`∑_{d≤Q} 2M/d ≤ 2M(1 + log Q)` (`harmonic_le221`). -/
theorem badCard225 {M Q : ℕ} (hM : 1 ≤ M) (hQ : 1 ≤ Q) :
    (((Finset.Icc (M + 1) (2 * M)).filter
      (fun m => ¬ copcond225 Q m)).card : ℝ) ≤
      2 * (M : ℝ) * (1 + Real.log (Q : ℝ)) + (Q : ℝ) := by
  have hsub : (Finset.Icc (M + 1) (2 * M)).filter (fun m => ¬ copcond225 Q m) ⊆
      (Finset.Icc 2 Q).biUnion
        (fun d => (Finset.Icc (M + 1) (2 * M)).filter (fun m => d ∣ m)) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hmbox, hbad⟩ := hm
    rw [copcond225] at hbad
    push_neg at hbad
    obtain ⟨d, hd, hncop⟩ := hbad
    obtain ⟨hd1, hdQ⟩ := Finset.mem_Icc.mp hd
    have hgcd : Nat.gcd m d ≠ 1 := fun hg => hncop hg
    obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd hgcd
    have hp2 : 2 ≤ p := hpprime.two_le
    have hpm : p ∣ m := dvd_trans hpdvd (Nat.gcd_dvd_left m d)
    have hpd : p ∣ d := dvd_trans hpdvd (Nat.gcd_dvd_right m d)
    have hple : p ≤ Q := (Nat.le_of_dvd (by omega) hpd).trans hdQ
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp2, hple⟩,
      Finset.mem_filter.mpr ⟨hmbox, hpm⟩⟩
  have hcardnat : ((Finset.Icc (M + 1) (2 * M)).filter
        (fun m => ¬ copcond225 Q m)).card ≤
      ∑ d ∈ Finset.Icc 2 Q,
        ((Finset.Icc (M + 1) (2 * M)).filter (fun m => d ∣ m)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm : ∀ d ∈ Finset.Icc 2 Q,
      (((Finset.Icc (M + 1) (2 * M)).filter (fun m => d ∣ m)).card : ℝ) ≤
        2 * (M : ℝ) / (d : ℝ) + 1 := by
    intro d hd
    obtain ⟨hd2, -⟩ := Finset.mem_Icc.mp hd
    have hsub2 : (Finset.Icc (M + 1) (2 * M)).filter (fun m => d ∣ m) ⊆
        (Finset.Icc 1 (2 * M)).filter (fun m => d ∣ m) := by
      intro m hm
      rw [Finset.mem_filter] at hm ⊢
      obtain ⟨hmI, hmdvd⟩ := hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hmI
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, hm2⟩, hmdvd⟩
    calc (((Finset.Icc (M + 1) (2 * M)).filter (fun m => d ∣ m)).card : ℝ)
        ≤ (((Finset.Icc 1 (2 * M)).filter (fun m => d ∣ m)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub2
      _ ≤ ((2 * M : ℕ) : ℝ) / (d : ℝ) :=
          card_filter_dvd_Icc_le224 (by omega)
      _ = 2 * (M : ℝ) / (d : ℝ) := by push_cast; ring
      _ ≤ 2 * (M : ℝ) / (d : ℝ) + 1 :=
          le_add_of_nonneg_right (by positivity)
  have hlogQnn : (0 : ℝ) ≤ Real.log (Q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hQ)
  calc (((Finset.Icc (M + 1) (2 * M)).filter
        (fun m => ¬ copcond225 Q m)).card : ℝ)
      ≤ ∑ d ∈ Finset.Icc 2 Q,
          (((Finset.Icc (M + 1) (2 * M)).filter (fun m => d ∣ m)).card : ℝ) := by
        have h1 : (((Finset.Icc (M + 1) (2 * M)).filter
            (fun m => ¬ copcond225 Q m)).card : ℝ) ≤
            ((∑ d ∈ Finset.Icc 2 Q,
              ((Finset.Icc (M + 1) (2 * M)).filter (fun m => d ∣ m)).card : ℕ) : ℝ) := by
          exact_mod_cast hcardnat
        rwa [Nat.cast_sum] at h1
    _ ≤ ∑ d ∈ Finset.Icc 2 Q, (2 * (M : ℝ) / (d : ℝ) + 1) :=
        Finset.sum_le_sum hterm
    _ = 2 * (M : ℝ) * (∑ d ∈ Finset.Icc 2 Q, ((d : ℝ))⁻¹) +
          ∑ _d ∈ Finset.Icc 2 Q, (1 : ℝ) := by
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by rw [div_eq_mul_inv]
    _ ≤ 2 * (M : ℝ) * (1 + Real.log (Q : ℝ)) + (Q : ℝ) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine ((Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_left (by norm_num : 1 ≤ 2))
            (fun d _ _ => inv_nonneg.mpr (Nat.cast_nonneg d))).trans
            (harmonic_le221 Q))
        · rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          have hle : Q + 1 - 2 ≤ Q := by omega
          exact_mod_cast hle

/-- Bad `α`-sum in `(M, 2M]`: `≤ 2M(1 + log Q) + Q` (since `|α| ≤ 1`). -/
theorem badAlphaSum225 {u M Q : ℕ} (hM : 1 ≤ M) (hQ : 1 ≤ Q) :
    (∑ m ∈ (Finset.Icc (M + 1) (2 * M)).filter (fun m => ¬ copcond225 Q m),
      ‖alpha225 u m‖) ≤ 2 * (M : ℝ) * (1 + Real.log (Q : ℝ)) + (Q : ℝ) := by
  calc (∑ m ∈ (Finset.Icc (M + 1) (2 * M)).filter (fun m => ¬ copcond225 Q m),
        ‖alpha225 u m‖)
      ≤ ∑ _m ∈ (Finset.Icc (M + 1) (2 * M)).filter (fun m => ¬ copcond225 Q m),
          (1 : ℝ) :=
        Finset.sum_le_sum fun m _ => norm_alpha225_le u m
    _ = (((Finset.Icc (M + 1) (2 * M)).filter
          (fun m => ¬ copcond225 Q m)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ 2 * (M : ℝ) * (1 + Real.log (Q : ℝ)) + (Q : ℝ) := badCard225 hM hQ

theorem norm_beta225_le_log_two_mul (v N n : ℕ) (hn : n ∈ Finset.Icc (N + 1) (2 * N)) :
    ‖beta225 v n‖ ≤ Real.log (2 * (N : ℝ)) := by
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hle : (n : ℝ) ≤ 2 * (N : ℝ) := by
    have hcast : (n : ℝ) ≤ (((2 * N : ℕ)) : ℝ) := by exact_mod_cast hn2
    push_cast at hcast
    exact hcast
  calc ‖beta225 v n‖ ≤ ArithmeticFunction.vonMangoldt n := norm_beta225_le v n
    _ ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
    _ ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log hn0 hle

/-- Bad `β`-sum in `(N, 2N]`: `≤ (2N(1 + log Q) + Q)·log(2N)`. -/
theorem badBetaSum225 {v N Q : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Q) :
    (∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter (fun n => ¬ copcond225 Q n),
      ‖beta225 v n‖) ≤
      (2 * (N : ℝ) * (1 + Real.log (Q : ℝ)) + (Q : ℝ)) * Real.log (2 * (N : ℝ)) := by
  have hlognn : (0 : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_nonneg (by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith)
  calc (∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter (fun n => ¬ copcond225 Q n),
        ‖beta225 v n‖)
      ≤ ∑ _n ∈ (Finset.Icc (N + 1) (2 * N)).filter (fun n => ¬ copcond225 Q n),
          Real.log (2 * (N : ℝ)) :=
        Finset.sum_le_sum fun n hn =>
          norm_beta225_le_log_two_mul v N n (Finset.mem_Icc.mpr
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1))
    _ = (((Finset.Icc (N + 1) (2 * N)).filter
          (fun n => ¬ copcond225 Q n)).card : ℝ) * Real.log (2 * (N : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (N : ℝ) * (1 + Real.log (Q : ℝ)) + (Q : ℝ)) *
          Real.log (2 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (badCard225 hN hQ) hlognn

theorem sum_norm_alpha225_box_le (u M : ℕ) :
    (∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖alpha225 u m‖) ≤ (M : ℝ) := by
  calc (∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖alpha225 u m‖)
      ≤ ∑ _m ∈ Finset.Icc (M + 1) (2 * M), (1 : ℝ) :=
        Finset.sum_le_sum fun m _ => norm_alpha225_le u m
    _ = (M : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc]
        have hcard : 2 * M + 1 - (M + 1) = M := by omega
        rw [hcard]
        simp [nsmul_eq_mul]

theorem sum_norm_beta225_box_le (v N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖beta225 v n‖) ≤
      (N : ℝ) * Real.log (2 * (N : ℝ)) := by
  have hlognn : (0 : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_nonneg (by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith)
  calc (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖beta225 v n‖)
      ≤ ∑ _n ∈ Finset.Icc (N + 1) (2 * N), Real.log (2 * (N : ℝ)) :=
        Finset.sum_le_sum fun n hn => norm_beta225_le_log_two_mul v N n hn
    _ = (N : ℝ) * Real.log (2 * (N : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Icc]
        have hcard : 2 * N + 1 - (N + 1) = N := by omega
        rw [hcard]
        simp [nsmul_eq_mul]

/-- **Non-coprime Vaughan remainder (proved):** in one character,
`‖noncopBil225 (α225, β225)‖ ≤ (2M(1+log Q)+Q)·N·log(2N) + M·(2N(1+log Q)+Q)·log(2N)`
on `(M,2M] × (N,2N]`. This is the `O(X log X)`-type bound from summing
`M/d` over `d ≤ Q`; it handles exactly the classes Phase 148 excludes. -/
theorem noncopVaughan225 {u v M N Q : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖noncopBil225 (alpha225 u) (beta225 v) (Finset.Icc (M + 1) (2 * M))
      (Finset.Icc (N + 1) (2 * N)) Q χ‖ ≤
      (2 * (M : ℝ) * (1 + Real.log (Q : ℝ)) + (Q : ℝ)) *
        ((N : ℝ) * Real.log (2 * (N : ℝ))) +
      (M : ℝ) * ((2 * (N : ℝ) * (1 + Real.log (Q : ℝ)) + (Q : ℝ)) *
        Real.log (2 * (N : ℝ))) := by
  have hlogQnn : (0 : ℝ) ≤ Real.log (Q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hQ)
  have hboundMnn : (0 : ℝ) ≤ 2 * (M : ℝ) * (1 + Real.log (Q : ℝ)) + (Q : ℝ) := by
    have h1 : (0 : ℝ) ≤ 2 * (M : ℝ) * (1 + Real.log (Q : ℝ)) :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg M)) (by linarith)
    exact add_nonneg h1 (Nat.cast_nonneg Q)
  calc ‖noncopBil225 (alpha225 u) (beta225 v) (Finset.Icc (M + 1) (2 * M))
        (Finset.Icc (N + 1) (2 * N)) Q χ‖
      ≤ (∑ m ∈ (Finset.Icc (M + 1) (2 * M)).filter (fun m => ¬ copcond225 Q m),
            ‖alpha225 u m‖) *
          (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖beta225 v n‖) +
        (∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖alpha225 u m‖) *
          (∑ n ∈ (Finset.Icc (N + 1) (2 * N)).filter (fun n => ¬ copcond225 Q n),
            ‖beta225 v n‖) :=
        noncopBil225_norm_le225 _ _ _ _ _ χ
    _ ≤ (2 * (M : ℝ) * (1 + Real.log (Q : ℝ)) + (Q : ℝ)) *
          ((N : ℝ) * Real.log (2 * (N : ℝ))) +
        (M : ℝ) * ((2 * (N : ℝ) * (1 + Real.log (Q : ℝ)) + (Q : ℝ)) *
          Real.log (2 * (N : ℝ))) :=
        add_le_add
          (mul_le_mul (badAlphaSum225 hM hQ) (sum_norm_beta225_box_le v N hN)
            (Finset.sum_nonneg fun n _ => norm_nonneg _) hboundMnn)
          (mul_le_mul (sum_norm_alpha225_box_le u M) (badBetaSum225 hN hQ)
            (Finset.sum_nonneg fun n _ => norm_nonneg _) (Nat.cast_nonneg M))

/-- **Non-coprime mean bound (proved):** the primitive mean square of the
non-coprime remainder is `≤ Q²·(bound)²`, with the bound from
`noncopVaughan225`. -/
theorem noncopVaughanMean225 {u v M N Q : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hQ : 1 ≤ Q) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
      if χ.IsPrimitive then
        ‖noncopBil225 (alpha225 u) (beta225 v) (Finset.Icc (M + 1) (2 * M))
          (Finset.Icc (N + 1) (2 * N)) Q χ‖ ^ 2
      else 0) ≤
      (Q : ℝ) ^ 2 *
        ((2 * (M : ℝ) * (1 + Real.log (Q : ℝ)) + (Q : ℝ)) *
            ((N : ℝ) * Real.log (2 * (N : ℝ))) +
          (M : ℝ) * ((2 * (N : ℝ) * (1 + Real.log (Q : ℝ)) + (Q : ℝ)) *
            Real.log (2 * (N : ℝ)))) ^ 2 := by
  have hlogQnn : (0 : ℝ) ≤ Real.log (Q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hQ)
  have hlog2Nnn : (0 : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_nonneg (by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith)
  have hboundMnn : (0 : ℝ) ≤ 2 * (M : ℝ) * (1 + Real.log (Q : ℝ)) + (Q : ℝ) := by
    have h1 : (0 : ℝ) ≤ 2 * (M : ℝ) * (1 + Real.log (Q : ℝ)) :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg M)) (by linarith)
    exact add_nonneg h1 (Nat.cast_nonneg Q)
  have hboundNnn : (0 : ℝ) ≤ 2 * (N : ℝ) * (1 + Real.log (Q : ℝ)) + (Q : ℝ) := by
    have h1 : (0 : ℝ) ≤ 2 * (N : ℝ) * (1 + Real.log (Q : ℝ)) :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N)) (by linarith)
    exact add_nonneg h1 (Nat.cast_nonneg Q)
  have hBnn : (0 : ℝ) ≤ (2 * (M : ℝ) * (1 + Real.log (Q : ℝ)) + (Q : ℝ)) *
        ((N : ℝ) * Real.log (2 * (N : ℝ))) +
      (M : ℝ) * ((2 * (N : ℝ) * (1 + Real.log (Q : ℝ)) + (Q : ℝ)) *
        Real.log (2 * (N : ℝ))) :=
    add_nonneg (mul_nonneg hboundMnn (mul_nonneg (Nat.cast_nonneg N) hlog2Nnn))
      (mul_nonneg (Nat.cast_nonneg M) (mul_nonneg hboundNnn hlog2Nnn))
  exact primMeanSq_le225 hBnn
    (fun q χ => noncopBil225 (alpha225 u) (beta225 v) (Finset.Icc (M + 1) (2 * M))
      (Finset.Icc (N + 1) (2 * N)) Q χ)
    (fun q χ => noncopVaughan225 hM hN hQ χ)

end ProofGen.Erdos479
