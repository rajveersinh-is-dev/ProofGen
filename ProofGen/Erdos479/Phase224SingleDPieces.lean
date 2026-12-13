module

public import ProofGen.Erdos479.Phase223SingleD

/-!
# Erdős Problem 479: Phase 224 — the Type-I₂ weighted piece and Type-II reduction

Phase 223 reduced `SingleDSumHyp222` to three named weighted piece inputs
(`TypeI1Hyp223`, `TypeI2Hyp223`, `TypeIIHyp223`) at target scale
`C·X²/(log X)^B`, and proved the Type-I₁ piece only at a wrong-scale bound.
This file attacks the Type-I₂ piece `vaughanTypeI2 u v = (μ − μ_{≤u}) * Λ_{≤v} * ζ`
(Phase 135) and records the exact Type-II remainder.

## Type-I₂ (Tier B: proved bound with explicit loss, not target scale)

Write `α = μ − μ_{≤u}`, `β = Λ_{≤v}`, `h = α * β`, so `vaughanTypeI2 = h * ζ`.
Grouping the character sum by `m = ab` (the `h`-variable) and `k = c` (the
`ζ`-variable) gives the bilinear form `∑_{m,k : mk ≤ X} h(m) χ(m) χ(k)`, proved
as `psiChiOf_vaughanTypeI2_eq_bilinear224` (via the general
`psiChiOf_mul_zetaR_eq_bilinear224`); at the
coefficient level this is `a_n = ∑_{d|n} h(d)` (`mul_zetaR_apply_eq_sum_divisors224`,
`vaughanTypeI2_apply_eq_sum_divisors224` below). The proof here does **not** remove
the hyperbola cut `mk ≤ X`; instead it estimates `∑_{n≤X} a_n²` by a weighted
Cauchy–Schwarz over the divisors `d | n` (weights `1/d`), swaps the resulting
double sum (multiples of `d` up to `X` number `≤ X/d`), and applies the sharp
large sieve (`wSingleD223_le_sieve223`, Phase 223, constant `8`) per `d` with the
`1/d` weight absorbed into `F`. The outcome (proved) is

`∑_{n≤X} (I₂ coeff)² ≤ 144·v²·X²·(1 + log X)`,

hence for any `F ≥ 0`, `W_Q(F, I₂) ≤ F·1152·(X+Q²)·v²·X²·(1+log X)`, and at the
medium cutoff of `SingleDSumHyp222`

`W_med(I₂) ≤ 23040·v²·X³·(log X)²`   (`i2Loss224`).

Against the target `C₂·X²/(log X)^B` this proved bound loses exactly the factor
`23040·v²·X·(log X)^{B+2}/C₂` (`i2Loss224_div_target224`). So this is **Tier B**
(explicit loss), not Tier A: `TypeI2Hyp223` at target scale is *not* proved.
The loss has two quantified sources: (i) `|h| ≤ 12v` uses only `∑_{b≤v} Λ(b) ≤ 12v`
(Chebyshev, Phase 135) and `|α| ≤ 1` — no saving from `u` (the support `a > u`)
is used; (ii) the coefficient `ℓ²` route through the large sieve loses one power
of `X` against the character-sum cancellation that a genuine Bombieri–Vinogradov
Type-I estimate (inner `k`-sum with `mk ≤ X`) would exploit. Removing either loss
is exactly a saving-strength Type-I₂ input, still open. Edge case: `v = 0` gives
`I₂ ≡ 0` (proved).

## Type-II (Tier C: reduction only)

Phase 136's `ζ`-free dyadic box bound and Phase 149's coprime-support central
bound are converted to weighted form here in the subrange `Q² ≤ N`
(`wDyadic224_le_of_sq_le`, from `typeII_dyadic_mean_le_of_sq_le`) and for the
Vaughan core `(μ − μ_{≤u}) × (Λ − Λ_{≤v})` (`wDyadic224_vaughanCore_le`, from
`typeII_dyadic_vaughanCore_mean_le`). Two exact obstructions prevent these from
supplying `TypeIIHyp223`:

* **Coprime support is vacuous at medium `Q`.** The Phase 148/149 central bound
  needs every `m` in the dyadic box coprime to every `d ≤ Q`. For `Q ≥ 2` and
  `M ≥ 1` this never holds: `m = 2M` lies in `(M, 2M]` and `gcd(2M, 2) = 2`
  (`not_coprimeBox224`). The missing input must treat residue classes with
  `gcd(m, d) > 1` (Phase 148 header: the counting step is proved only on coprime
  support).
* **The `*ζ` cut.** The full piece is `core * ζ` with the `mk ≤ X` hyperbola cut
  (the grouping itself is proved: `psiChiOf_vaughanTypeII_eq_bilinear224`);
  no tree lemma decomposes it into independent dyadic boxes. The exact additional
  input needed is named `TypeIIBoxDecomp224`: the weighted full Type-II sum is
  bounded by an explicit error term `E X` obtained from such a decomposition
  (including the non-coprime classes). The ζ-free box bounds above bound the
  *boxes*; they do not bound `E`.

## Assembly (exact, with named remainders)

`wMed224_le_I1_I2loss_II224` replaces the I₂ summand in Phase 223's expansion by
the proved loss `i2Loss224`, keeping `TypeI1Hyp223` and `TypeIIHyp223` as named
inputs. `singleDSumHyp222_of_I1_II_I2target224` then closes
`SingleDSumHyp222 (3(C₁+C₂+C₃)) B` under the additional named remainder
`I2LossAtTarget224 C₂ B V` (the proved loss bound is at target scale), whose
strength is measured exactly by `i2Loss224_div_target224`.

Nothing here proves `SingleDSumHyp222`, `TypeI2Hyp223`, or `TypeIIHyp223`;
no infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 0. The `α * β` core of Type-I₂: `|α| ≤ 1`, `|h| ≤ 12v` -/

/-- `|μ(m)| ≤ 1` as a real number, for `moebiusR`. -/
theorem abs_moebiusR_le_one (m : ℕ) : |moebiusR m| ≤ 1 := by
  have e : moebiusR m = ((ArithmeticFunction.moebius m : ℤ) : ℝ) := by
    unfold moebiusR
    rw [ArithmeticFunction.intCoe_apply]
  rw [e, ← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

/-- `|(μ − μ_{≤u})(a)| ≤ 1` for all `a` (it is `0` for `a ≤ u`, else `μ(a)`). -/
theorem abs_moebiusDiff_le_one (u a : ℕ) :
    |(moebiusR - truncAF u moebiusR) a| ≤ 1 := by
  rw [sub_apply, truncAF_apply]
  by_cases h : a ≤ u
  · rw [ite_eq_left h, sub_self]
    norm_num
  · rw [ite_eq_right h, sub_zero]
    exact abs_moebiusR_le_one a

/-- `∑_{b≤v} Λ(b) ≤ 12v` for every `v` (Chebyshev, Phase 135; `v = 0` is empty). -/
theorem sum_vonMangoldt_Icc_le12 (v : ℕ) :
    ∑ b ∈ Finset.Icc 1 v, ArithmeticFunction.vonMangoldt b ≤ 12 * (v : ℝ) := by
  rcases Nat.eq_zero_or_pos v with hv | hv
  · subst hv
    simp
  · exact sum_vonMangoldt_Icc_le v hv

/-- Pointwise bound for the truncated von Mangoldt factor:
`|Λ_{≤v}(b)| ≤ Λ(b)`, with equality `Λ(b)` for `b ≤ v` and `0` for `b > v`. -/
theorem abs_truncVonMangoldt_le (v b : ℕ) :
    |truncAF v ArithmeticFunction.vonMangoldt b| ≤
      if b ≤ v then ArithmeticFunction.vonMangoldt b else 0 := by
  rw [truncAF_apply]
  by_cases h : b ≤ v
  · rw [ite_eq_left h, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  · rw [ite_eq_right h, abs_zero]

/-- **Core bound (proved):** `|(α * β)(m)| ≤ ∑_{b≤v} Λ(b) ≤ 12v`, where the sum
over the divisor antidiagonal is reindexed by the second component `b`
(injective on the antidiagonal, landing in `[1, v]`). -/
theorem abs_alphaBeta_mul_le (u v m : ℕ) :
    |((moebiusR - truncAF u moebiusR) *
        truncAF v ArithmeticFunction.vonMangoldt) m| ≤ 12 * (v : ℝ) := by
  have hterm : ∀ x ∈ m.divisorsAntidiagonal,
      |(moebiusR - truncAF u moebiusR) x.1 *
          truncAF v ArithmeticFunction.vonMangoldt x.2|
        ≤ if x.2 ≤ v then ArithmeticFunction.vonMangoldt x.2 else 0 := by
    intro x _
    rw [abs_mul]
    calc |(moebiusR - truncAF u moebiusR) x.1| *
          |truncAF v ArithmeticFunction.vonMangoldt x.2|
        ≤ 1 * (if x.2 ≤ v then ArithmeticFunction.vonMangoldt x.2 else 0) := by
          apply mul_le_mul (abs_moebiusDiff_le_one u x.1) (abs_truncVonMangoldt_le v x.2)
            (abs_nonneg _) (by norm_num)
      _ = if x.2 ≤ v then ArithmeticFunction.vonMangoldt x.2 else 0 := one_mul _
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.2) ↑m.divisorsAntidiagonal := by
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
  set S := m.divisorsAntidiagonal.filter (fun x : ℕ × ℕ => x.2 ≤ v) with hSdef
  have himg : S.image (fun x : ℕ × ℕ => x.2) ⊆ Finset.Icc 1 v := by
    intro b hb
    obtain ⟨x, hx, hxb⟩ := Finset.mem_image.mp hb
    have hx' := Finset.mem_filter.mp hx
    obtain ⟨hx1, hxm⟩ := Nat.mem_divisorsAntidiagonal.mp hx'.1
    have hx2pos : 0 < x.2 := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0] at hx1; simp at hx1; omega)
    have hb2 : b = x.2 := hxb.symm
    exact Finset.mem_Icc.mpr ⟨by rw [hb2]; exact hx2pos, by rw [hb2]; exact hx'.2⟩
  have hinjS : Set.InjOn (fun x : ℕ × ℕ => x.2) ↑S :=
    hinj.mono (Finset.filter_subset _ _)
  have hsumS : (∑ x ∈ S, ArithmeticFunction.vonMangoldt x.2) ≤
      ∑ b ∈ Finset.Icc 1 v, ArithmeticFunction.vonMangoldt b := by
    calc (∑ x ∈ S, ArithmeticFunction.vonMangoldt x.2)
        = ∑ b ∈ S.image (fun x : ℕ × ℕ => x.2),
            ArithmeticFunction.vonMangoldt b := by
          rw [Finset.sum_image (fun x hx y hy hxy => hinjS hx hy hxy)]
      _ ≤ ∑ b ∈ Finset.Icc 1 v, ArithmeticFunction.vonMangoldt b :=
          Finset.sum_le_sum_of_subset_of_nonneg himg
            (fun b _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  rw [ArithmeticFunction.mul_apply]
  calc |∑ x ∈ m.divisorsAntidiagonal,
          (moebiusR - truncAF u moebiusR) x.1 *
            truncAF v ArithmeticFunction.vonMangoldt x.2|
      ≤ ∑ x ∈ m.divisorsAntidiagonal,
          |(moebiusR - truncAF u moebiusR) x.1 *
            truncAF v ArithmeticFunction.vonMangoldt x.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ m.divisorsAntidiagonal,
          (if x.2 ≤ v then ArithmeticFunction.vonMangoldt x.2 else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ x ∈ S, ArithmeticFunction.vonMangoldt x.2 := by
        rw [hSdef, Finset.sum_filter]
    _ ≤ ∑ b ∈ Finset.Icc 1 v, ArithmeticFunction.vonMangoldt b := hsumS
    _ ≤ 12 * (v : ℝ) := sum_vonMangoldt_Icc_le12 v

/-- The Type-I₂ core `h = (μ − μ_{≤u}) * Λ_{≤v}` (before the final `* ζ`). -/
noncomputable def typeI2Core224 (u v : ℕ) : ArithmeticFunction ℝ :=
  (moebiusR - truncAF u moebiusR) * truncAF v ArithmeticFunction.vonMangoldt

theorem typeI2Core224_apply (u v m : ℕ) :
    typeI2Core224 u v m =
      ((moebiusR - truncAF u moebiusR) *
        truncAF v ArithmeticFunction.vonMangoldt) m := rfl

theorem abs_typeI2Core224_le (u v m : ℕ) :
    |typeI2Core224 u v m| ≤ 12 * (v : ℝ) :=
  abs_alphaBeta_mul_le u v m

/-! ## 1. Antidiagonal sums as divisor sums, and the `*ζ` grouping -/

/-- Sum over the divisor antidiagonal of a function of the first component
equals the sum over divisors (first projection is injective on the
antidiagonal and its image is `n.divisors`). -/
theorem sum_antidiag_fst_eq_sum_divisors224 (g : ℕ → ℝ) (n : ℕ) :
    (∑ p ∈ n.divisorsAntidiagonal, g p.1) =
      ∑ d ∈ n.divisors, g d := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [Nat.divisorsAntidiagonal_zero]
  · have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1) ↑n.divisorsAntidiagonal := by
      intro x hx y hy hxy
      obtain ⟨hx1, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      obtain ⟨hy1, -⟩ := Nat.mem_divisorsAntidiagonal.mp hy
      have hxy' : x.1 = y.1 := hxy
      have hx1pos : 0 < x.1 := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0] at hx1; simp at hx1; omega)
      have e : x.1 * x.2 = x.1 * y.2 := by
        rw [← hxy'] at hy1; exact hx1.trans hy1.symm
      have h2 : x.2 = y.2 := Nat.mul_left_cancel hx1pos e
      exact Prod.ext hxy' h2
    have himage : n.divisorsAntidiagonal.image (fun p : ℕ × ℕ => p.1) =
        n.divisors := by
      ext d
      constructor
      · intro hd
        obtain ⟨p, hp, hpd⟩ := Finset.mem_image.mp hd
        rw [← hpd]
        exact Nat.fst_mem_divisors_of_mem_antidiagonal hp
      · intro hd
        have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
        refine Finset.mem_image.mpr ⟨(d, n / d), ?_, rfl⟩
        rw [Nat.mem_divisorsAntidiagonal]
        exact ⟨Nat.mul_div_cancel' hdvd, hn.ne'⟩
    rw [← himage, Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]

/-- `ζ(c) = 1` for `c ≠ 0`, for `zetaR`. -/
theorem zetaR_apply_ne224 {c : ℕ} (hc : c ≠ 0) : zetaR c = 1 := by
  unfold zetaR
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hc,
    Nat.cast_one]

/-- **`*ζ` grouping (proved):** `(f * ζ)(n) = ∑_{d|n} f(d)`. This is the
bilinear grouping `m = d`, `k = n/d` at the coefficient level. -/
theorem mul_zetaR_apply_eq_sum_divisors224 (f : ArithmeticFunction ℝ) (n : ℕ) :
    (f * zetaR) n = ∑ d ∈ n.divisors, f d := by
  rw [ArithmeticFunction.mul_apply]
  rw [← sum_antidiag_fst_eq_sum_divisors224 (fun d => f d) n]
  apply Finset.sum_congr rfl
  intro p hp
  rw [zetaR_apply_ne224 (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp),
    mul_one]

/-- Type-I₂ coefficient as a divisor sum over its core: `a_n = ∑_{d|n} h(d)`. -/
theorem vaughanTypeI2_apply_eq_sum_divisors224 (u v n : ℕ) :
    vaughanTypeI2 u v n = ∑ d ∈ n.divisors, typeI2Core224 u v d := by
  unfold vaughanTypeI2 typeI2Core224
  exact mul_zetaR_apply_eq_sum_divisors224 _ n

/-- Antidiagonal sum of `1/first` is at most `1 + log n` (harmonic bound,
Phase 221), via the divisor-sum form. -/
theorem sum_antidiag_inv_fst_le224 {n : ℕ} (hn : 1 ≤ n) :
    (∑ p ∈ n.divisorsAntidiagonal, ((p.1 : ℝ))⁻¹) ≤ 1 + Real.log (n : ℝ) := by
  rw [sum_antidiag_fst_eq_sum_divisors224 (fun d => ((d : ℝ))⁻¹) n]
  calc (∑ d ∈ n.divisors, ((d : ℝ))⁻¹)
      ≤ ∑ d ∈ Finset.Icc 1 n, ((d : ℝ))⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => by positivity)
        intro d hd
        have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        exact Finset.mem_Icc.mpr
          ⟨Nat.pos_of_dvd_of_pos hdvd (by omega), Nat.le_of_dvd (by omega) hdvd⟩
    _ ≤ 1 + Real.log (n : ℝ) := harmonic_le221 n

/-! ## 2. Weighted Cauchy over divisors: `∑_{n≤X} (I₂ coeff)²` -/

/-- **Weighted Cauchy per `n` (proved):**
`(a_n)² ≤ (∑_{p∈antidiag(n)} 1/p₁)·(∑_{p} p₁·h(p₁)²)` for
`a_n = ∑_{d|n} h(d)`, by Cauchy–Schwarz with weights `√(1/d)`, `√d`. -/
theorem vaughanTypeI2_sq_le224 (u v n : ℕ) (_hn : 1 ≤ n) :
    (vaughanTypeI2 u v n) ^ 2 ≤
      (∑ p ∈ n.divisorsAntidiagonal, ((p.1 : ℝ))⁻¹) *
        (∑ p ∈ n.divisorsAntidiagonal,
          (p.1 : ℝ) * (typeI2Core224 u v p.1) ^ 2) := by
  have hval : vaughanTypeI2 u v n =
      ∑ p ∈ n.divisorsAntidiagonal, typeI2Core224 u v p.1 := by
    rw [vaughanTypeI2_apply_eq_sum_divisors224,
      ← sum_antidiag_fst_eq_sum_divisors224]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq n.divisorsAntidiagonal
    (fun p => Real.sqrt (((p.1 : ℝ))⁻¹))
    (fun p => Real.sqrt (p.1 : ℝ) * typeI2Core224 u v p.1)
  have hterm : ∀ p ∈ n.divisorsAntidiagonal,
      Real.sqrt (((p.1 : ℝ))⁻¹) *
          (Real.sqrt (p.1 : ℝ) * typeI2Core224 u v p.1) =
        typeI2Core224 u v p.1 := by
    intro p hp
    have hp1 : 1 ≤ p.1 :=
      Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
    have hsq0 : Real.sqrt (p.1 : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp1)
    rw [Real.sqrt_inv]
    calc (Real.sqrt (p.1 : ℝ))⁻¹ *
          (Real.sqrt (p.1 : ℝ) * typeI2Core224 u v p.1)
        = ((Real.sqrt (p.1 : ℝ))⁻¹ * Real.sqrt (p.1 : ℝ)) *
            typeI2Core224 u v p.1 := by ring
      _ = typeI2Core224 u v p.1 := by
          rw [inv_mul_cancel₀ hsq0, one_mul]
  have hf2 : ∀ p ∈ n.divisorsAntidiagonal,
      (Real.sqrt (((p.1 : ℝ))⁻¹)) ^ 2 = ((p.1 : ℝ))⁻¹ :=
    fun p _ => Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hg2 : ∀ p ∈ n.divisorsAntidiagonal,
      (Real.sqrt (p.1 : ℝ) * typeI2Core224 u v p.1) ^ 2 =
        (p.1 : ℝ) * (typeI2Core224 u v p.1) ^ 2 := by
    intro p _
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_congr rfl hf2,
    Finset.sum_congr rfl hg2, ← hval] at hcs
  exact hcs

/-- **Core `ℓ²` bound (proved):** `∑_{d≤X} h(d)² ≤ 144·v²·X`, from
`|h(d)| ≤ 12v` (so `h(d)² ≤ 12v·|h(d)|`) and `∑_{d≤X}|h(d)| ≤ 12v·X`. -/
theorem sum_sq_typeI2Core224_le (u v X : ℕ) :
    (∑ d ∈ Finset.Icc 1 X, (typeI2Core224 u v d) ^ 2) ≤
      144 * (v : ℝ) ^ 2 * (X : ℝ) := by
  have hterm : ∀ d ∈ Finset.Icc 1 X,
      (typeI2Core224 u v d) ^ 2 ≤ (12 * (v : ℝ)) * |typeI2Core224 u v d| := by
    intro d _
    have h := abs_typeI2Core224_le u v d
    calc (typeI2Core224 u v d) ^ 2 = |typeI2Core224 u v d| ^ 2 := by rw [sq_abs]
      _ = |typeI2Core224 u v d| * |typeI2Core224 u v d| := by ring
      _ ≤ (12 * (v : ℝ)) * |typeI2Core224 u v d| :=
          mul_le_mul_of_nonneg_right h (abs_nonneg _)
  calc (∑ d ∈ Finset.Icc 1 X, (typeI2Core224 u v d) ^ 2)
      ≤ ∑ d ∈ Finset.Icc 1 X, (12 * (v : ℝ)) * |typeI2Core224 u v d| :=
        Finset.sum_le_sum hterm
    _ = (12 * (v : ℝ)) * ∑ d ∈ Finset.Icc 1 X, |typeI2Core224 u v d| := by
        rw [Finset.mul_sum]
    _ ≤ (12 * (v : ℝ)) * ((X : ℝ) * (12 * (v : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc (∑ d ∈ Finset.Icc 1 X, |typeI2Core224 u v d|)
            ≤ ∑ _d ∈ Finset.Icc 1 X, (12 * (v : ℝ)) :=
              Finset.sum_le_sum fun d _ => abs_typeI2Core224_le u v d
          _ = (X : ℝ) * (12 * (v : ℝ)) := by
              rw [Finset.sum_const, Nat.card_Icc]
              simp [nsmul_eq_mul]
    _ = 144 * (v : ℝ) ^ 2 * (X : ℝ) := by ring

/-- Antidiagonal sum of `F(first)` as a filtered divisor sum over `[1, X]`. -/
theorem sum_antidiag_eq_sum_filter_dvd224 (F : ℕ → ℝ) {n X : ℕ}
    (hn : 1 ≤ n) (hnX : n ≤ X) :
    (∑ p ∈ n.divisorsAntidiagonal, F p.1) =
      ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ∣ n), F d := by
  rw [sum_antidiag_fst_eq_sum_divisors224]
  have hset : (Finset.Icc 1 X).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨-, -⟩, hdvd⟩
      exact ⟨hdvd, by omega⟩
    · rintro ⟨hdvd, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega),
        (Nat.le_of_dvd (by omega) hdvd).trans hnX⟩, hdvd⟩
  rw [hset]

/-- Multiples of `d` in `[1, X]` number at most `X/d` (as reals). -/
theorem card_filter_dvd_Icc_le224 {d X : ℕ} (hd : 1 ≤ d) :
    (((Finset.Icc 1 X).filter (fun n => d ∣ n)).card : ℝ) ≤
      (X : ℝ) / (d : ℝ) := by
  have hnat : ((Finset.Icc 1 X).filter (fun n => d ∣ n)).card ≤ X / d := by
    have hle := Finset.card_le_card_of_injOn (fun n => n / d)
      (s := (Finset.Icc 1 X).filter (fun n => d ∣ n)) (t := Finset.Icc 1 (X / d))
      (by
        intro n hn
        have hn' := Finset.mem_filter.mp hn
        obtain ⟨hnIcc, hdvd⟩ := hn'
        obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hnIcc
        exact Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdvd) (by omega),
            Nat.div_le_div_right hnX⟩)
      (by
        intro a ha b hb hab
        have ha' := Finset.mem_filter.mp ha
        have hb' := Finset.mem_filter.mp hb
        have hab' : a / d = b / d := hab
        calc a = d * (a / d) := (Nat.mul_div_cancel' ha'.2).symm
          _ = d * (b / d) := by rw [hab']
          _ = b := Nat.mul_div_cancel' hb'.2)
    simpa [Nat.card_Icc] using hle
  calc (((Finset.Icc 1 X).filter (fun n => d ∣ n)).card : ℝ)
      ≤ ((X / d : ℕ) : ℝ) := by exact_mod_cast hnat
    _ ≤ (X : ℝ) / (d : ℝ) := Nat.cast_div_le

/-- **Type-I₂ coefficient `ℓ²` bound (proved):**
`∑_{n≤X} (I₂ coeff)² ≤ 144·v²·X²·(1 + log X)`.
Proof: weighted Cauchy per `n` (`vaughanTypeI2_sq_le224`) with
`∑_{d|n} 1/d ≤ 1 + log X`; swap `∑_n ∑_{d|n}` to `∑_d` (# multiples `≤ X/d`
cancels the weight `d`); finish with `sum_sq_typeI2Core224_le`. -/
theorem sum_sq_vaughanTypeI2_le224 (u v X : ℕ) (hX : 1 ≤ X) :
    (∑ n ∈ Finset.Icc 1 X, (vaughanTypeI2 u v n) ^ 2) ≤
      144 * (v : ℝ) ^ 2 * (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) := by
  have hlognn : (0 : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hX)
  have hstep1 : ∀ n ∈ Finset.Icc 1 X,
      (vaughanTypeI2 u v n) ^ 2 ≤ (1 + Real.log (X : ℝ)) *
        (∑ p ∈ n.divisorsAntidiagonal,
          (p.1 : ℝ) * (typeI2Core224 u v p.1) ^ 2) := by
    intro n hnIcc
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hnIcc
    have hinv := sum_antidiag_inv_fst_le224 hn1
    have hlogle : 1 + Real.log (n : ℝ) ≤ 1 + Real.log (X : ℝ) := by
      have h := Real.log_le_log (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn1)
        (show (n : ℝ) ≤ (X : ℝ) by exact_mod_cast hnX)
      linarith
    have hFnn : 0 ≤ ∑ p ∈ n.divisorsAntidiagonal,
        (p.1 : ℝ) * (typeI2Core224 u v p.1) ^ 2 :=
      Finset.sum_nonneg fun p _ => by positivity
    calc (vaughanTypeI2 u v n) ^ 2
        ≤ (∑ p ∈ n.divisorsAntidiagonal, ((p.1 : ℝ))⁻¹) *
            (∑ p ∈ n.divisorsAntidiagonal,
              (p.1 : ℝ) * (typeI2Core224 u v p.1) ^ 2) :=
          vaughanTypeI2_sq_le224 u v n hn1
      _ ≤ (1 + Real.log (X : ℝ)) *
            (∑ p ∈ n.divisorsAntidiagonal,
              (p.1 : ℝ) * (typeI2Core224 u v p.1) ^ 2) :=
          mul_le_mul_of_nonneg_right (hinv.trans hlogle) hFnn
  have hswap : (∑ n ∈ Finset.Icc 1 X,
        ∑ p ∈ n.divisorsAntidiagonal,
          (p.1 : ℝ) * (typeI2Core224 u v p.1) ^ 2) ≤
      144 * (v : ℝ) ^ 2 * (X : ℝ) ^ 2 := by
    calc (∑ n ∈ Finset.Icc 1 X,
          ∑ p ∈ n.divisorsAntidiagonal,
            (p.1 : ℝ) * (typeI2Core224 u v p.1) ^ 2)
        = ∑ n ∈ Finset.Icc 1 X,
            ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ∣ n),
              (d : ℝ) * (typeI2Core224 u v d) ^ 2 := by
          apply Finset.sum_congr rfl
          intro n hn
          obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
          exact sum_antidiag_eq_sum_filter_dvd224
            (fun d => (d : ℝ) * (typeI2Core224 u v d) ^ 2) hn1 hnX
      _ = ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X,
            (if d ∣ n then (d : ℝ) * (typeI2Core224 u v d) ^ 2 else 0) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [Finset.sum_filter]
      _ = ∑ d ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
            (if d ∣ n then (d : ℝ) * (typeI2Core224 u v d) ^ 2 else 0) :=
          Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 X,
            (((Finset.Icc 1 X).filter (fun n => d ∣ n)).card : ℝ) *
              ((d : ℝ) * (typeI2Core224 u v d) ^ 2) := by
          apply Finset.sum_congr rfl
          intro d _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ Finset.Icc 1 X, (X : ℝ) * (typeI2Core224 u v d) ^ 2 := by
          apply Finset.sum_le_sum
          intro d hdIcc
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdIcc).1
          have hcard := card_filter_dvd_Icc_le224 (d := d) (X := X) hd1
          have hFnn : (0 : ℝ) ≤ (d : ℝ) * (typeI2Core224 u v d) ^ 2 := by
            positivity
          have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
          calc (((Finset.Icc 1 X).filter (fun n => d ∣ n)).card : ℝ) *
                ((d : ℝ) * (typeI2Core224 u v d) ^ 2)
              ≤ ((X : ℝ) / (d : ℝ)) *
                  ((d : ℝ) * (typeI2Core224 u v d) ^ 2) :=
                mul_le_mul_of_nonneg_right hcard hFnn
            _ = (X : ℝ) * (typeI2Core224 u v d) ^ 2 := by
                field_simp
      _ = (X : ℝ) * ∑ d ∈ Finset.Icc 1 X, (typeI2Core224 u v d) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (X : ℝ) * (144 * (v : ℝ) ^ 2 * (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_sq_typeI2Core224_le u v X)
            (Nat.cast_nonneg X)
      _ = 144 * (v : ℝ) ^ 2 * (X : ℝ) ^ 2 := by ring
  calc (∑ n ∈ Finset.Icc 1 X, (vaughanTypeI2 u v n) ^ 2)
      ≤ ∑ n ∈ Finset.Icc 1 X, (1 + Real.log (X : ℝ)) *
          (∑ p ∈ n.divisorsAntidiagonal,
            (p.1 : ℝ) * (typeI2Core224 u v p.1) ^ 2) :=
        Finset.sum_le_sum hstep1
    _ = (1 + Real.log (X : ℝ)) *
          (∑ n ∈ Finset.Icc 1 X,
            ∑ p ∈ n.divisorsAntidiagonal,
              (p.1 : ℝ) * (typeI2Core224 u v p.1) ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ (1 + Real.log (X : ℝ)) * (144 * (v : ℝ) ^ 2 * (X : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hswap (by linarith)
    _ = 144 * (v : ℝ) ^ 2 * (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) := by ring

/-! ## 3. Weighted Type-I₂ bound: large sieve on the coefficient `ℓ²` bound -/

/-- **Type-I₂ weighted bound (proved, Tier B explicit loss):** for `F ≥ 0`,
`W_Q(F, I₂) ≤ F·1152·(X+Q²)·v²·X²·(1+log X)`, from
`wSingleD223_le_sieve223` (sharp large sieve, Phase 223) applied to
`sum_sq_vaughanTypeI2_le224`. The `1/d` weight is absorbed into `F` there;
no saving from `u` is used. -/
theorem wSingleD_vaughanTypeI2_le224 {F : ℝ} (hF : 0 ≤ F)
    (Q u v X : ℕ) (hX : 1 ≤ X) :
    wSingleD223 F (fun n => vaughanTypeI2 u v n) X Q ≤
      F * (1152 * ((X : ℝ) + (Q : ℝ) ^ 2) * (v : ℝ) ^ 2 *
        (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ))) := by
  calc wSingleD223 F (fun n => vaughanTypeI2 u v n) X Q
      ≤ F * (8 * ((X : ℝ) + (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.Icc 1 X, (vaughanTypeI2 u v n) ^ 2) :=
        wSingleD223_le_sieve223 hF _ Q X
    _ ≤ F * (8 * ((X : ℝ) + (Q : ℝ) ^ 2) *
          (144 * (v : ℝ) ^ 2 * (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sum_sq_vaughanTypeI2_le224 u v X hX)
            (by positivity)) hF
    _ = F * (1152 * ((X : ℝ) + (Q : ℝ) ^ 2) * (v : ℝ) ^ 2 *
          (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ))) := by ring

/-- `(qMed222 X)² ≤ 4·log X` for `1 ≤ log X`. -/
theorem qMed222_sq_le224 {X : ℕ} (hlog : 1 ≤ Real.log (X : ℝ)) :
    ((qMed222 X : ℕ) : ℝ) ^ 2 ≤ 4 * Real.log (X : ℝ) := by
  have hLnn : (0 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  have hrpnn : (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) :=
    Real.rpow_nonneg hLnn _
  have hfloor : ((qMed222 X : ℕ) : ℝ) ≤
      2 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) := by
    unfold qMed222
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hrpnn) (by norm_num)
  have hsq : ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)) ^ 2 = Real.log (X : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLnn]
    norm_num
  calc ((qMed222 X : ℕ) : ℝ) ^ 2
      ≤ (2 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor 2
    _ = 4 * Real.log (X : ℝ) := by
        rw [mul_pow, hsq]
        norm_num

/-- Medium weight numerator `≤ 2·log X` for `1 ≤ log X`. -/
theorem medF223_le_two_log224 {X : ℕ} (hlog : 1 ≤ Real.log (X : ℝ)) :
    medF223 X ≤ 2 * Real.log (X : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log (X : ℝ) by linarith)
  unfold medF223
  linarith

/-- Weighted piece sums are nonnegative for `F ≥ 0`. -/
theorem wSingleD223_nonneg224 {F : ℝ} (hF : 0 ≤ F) (a : ℕ → ℝ) (X Q : ℕ) :
    0 ≤ wSingleD223 F a X Q := by
  unfold wSingleD223
  exact Finset.sum_nonneg fun d _ =>
    mul_nonneg (div_nonneg hF (Nat.cast_nonneg d)) (primPieceSq223_nonneg a X d)

/-- The proved Type-I₂ loss at the medium cutoff:
`23040·v²·X³·(log X)²`. -/
noncomputable def i2Loss224 (X v : ℕ) : ℝ :=
  23040 * (v : ℝ) ^ 2 * (X : ℝ) ^ 3 * (Real.log (X : ℝ)) ^ 2

/-- **Type-I₂ at the medium cutoff, clean form (proved, Tier B):**
`W_med(I₂) ≤ i2Loss224 X v = 23040·v²·X³·(log X)²` for `1 ≤ X`, `1 ≤ log X`.
This is one power of `X` and `(log X)^{B+2}` (times `v²`) above target scale;
see `i2Loss224_div_target224`. -/
theorem wSingleD_vaughanTypeI2_med_clean224 {u v X : ℕ}
    (hX : 1 ≤ X) (hlog : 1 ≤ Real.log (X : ℝ)) :
    wSingleD223 (medF223 X) (fun n => vaughanTypeI2 u v n) X (qMed222 X) ≤
      i2Loss224 X v := by
  have hmednn : 0 ≤ medF223 X := medF223_nonneg_of_one_le_log hlog
  have hmedle := medF223_le_two_log224 hlog
  have hQ2 := qMed222_sq_le224 hlog
  have hlogXleX : Real.log (X : ℝ) ≤ (X : ℝ) := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (X : ℝ) by exact_mod_cast hX)
    linarith
  have hsumle : (X : ℝ) + ((qMed222 X : ℕ) : ℝ) ^ 2 ≤ 5 * (X : ℝ) := by
    linarith
  have h1le : (1 : ℝ) + Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith
  calc wSingleD223 (medF223 X) (fun n => vaughanTypeI2 u v n) X (qMed222 X)
      ≤ medF223 X * (1152 * ((X : ℝ) + ((qMed222 X : ℕ) : ℝ) ^ 2) *
          (v : ℝ) ^ 2 * (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ))) :=
        wSingleD_vaughanTypeI2_le224 hmednn (qMed222 X) u v X hX
    _ ≤ (2 * Real.log (X : ℝ)) *
          ((1152 * (5 * (X : ℝ))) *
            ((v : ℝ) ^ 2 * (X : ℝ) ^ 2 * (2 * Real.log (X : ℝ)))) := by
        have hLnn : (0 : ℝ) ≤ Real.log (X : ℝ) := by linarith
        apply mul_le_mul hmedle _ (by positivity) (by linarith)
        calc 1152 * ((X : ℝ) + ((qMed222 X : ℕ) : ℝ) ^ 2) *
              (v : ℝ) ^ 2 * (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ))
            = (1152 * ((X : ℝ) + ((qMed222 X : ℕ) : ℝ) ^ 2)) *
                (((v : ℝ) ^ 2 * (X : ℝ) ^ 2) * (1 + Real.log (X : ℝ))) := by
              ring
          _ ≤ (1152 * (5 * (X : ℝ))) *
                ((v : ℝ) ^ 2 * (X : ℝ) ^ 2 * (2 * Real.log (X : ℝ))) := by
              apply mul_le_mul
                (mul_le_mul_of_nonneg_left hsumle (by norm_num))
                (mul_le_mul_of_nonneg_left h1le (by positivity))
                (by positivity) (by positivity)
    _ = i2Loss224 X v := by
        unfold i2Loss224
        ring

/-- Sharp medium form (proved): keep `medF` and `X + qMed²` unsimplified. -/
theorem wSingleD_vaughanTypeI2_med_le224 {u v X : ℕ}
    (hX : 1 ≤ X) (hlog : 1 ≤ Real.log (X : ℝ)) :
    wSingleD223 (medF223 X) (fun n => vaughanTypeI2 u v n) X (qMed222 X) ≤
      medF223 X * (1152 * ((X : ℝ) + ((qMed222 X : ℕ) : ℝ) ^ 2) *
        (v : ℝ) ^ 2 * (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ))) :=
  wSingleD_vaughanTypeI2_le224 (medF223_nonneg_of_one_le_log hlog)
    (qMed222 X) u v X hX

/-- Edge case `v = 0` (proved): the Type-I₂ piece vanishes (`Λ_{≤0} = 0`). -/
theorem wSingleD_vaughanTypeI2_med_eq_zero224 {u X : ℕ}
    (hX : 1 ≤ X) (hlog : 1 ≤ Real.log (X : ℝ)) :
    wSingleD223 (medF223 X) (fun n => vaughanTypeI2 u 0 n) X (qMed222 X) = 0 := by
  have hle := wSingleD_vaughanTypeI2_med_clean224 (u := u) (v := 0) hX hlog
  have hnn := wSingleD223_nonneg224 (medF223_nonneg_of_one_le_log hlog)
    (fun n => vaughanTypeI2 u 0 n) X (qMed222 X)
  simp [i2Loss224] at hle
  exact le_antisymm hle hnn

/-- **Exact loss factor (proved):** `i2Loss224 X v` divided by the target
`X²/(log X)^B` is `23040·v²·X·(log X)^{B+2}`. This is the quantified gap
between the proved Tier-B bound and `TypeI2Hyp223` (Tier A). -/
theorem i2Loss224_div_target224 {X v : ℕ} {B : ℕ}
    (hX : (0 : ℝ) < (X : ℝ)) (hlog : (0 : ℝ) < Real.log (X : ℝ)) :
    i2Loss224 X v / ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B) =
      23040 * (v : ℝ) ^ 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ (B + 2) := by
  have hX0 : (X : ℝ) ≠ 0 := ne_of_gt hX
  have hlog0 : Real.log (X : ℝ) ≠ 0 := ne_of_gt hlog
  unfold i2Loss224
  rw [div_div_eq_mul_div, pow_add]
  field_simp

/-! ## 4. Type-II: weighted dyadic boxes (Tier C) and the coprime obstruction -/

/-- **Weighted dyadic box, subrange `Q² ≤ N` (proved):** for `F ≥ 0`,
`W ≤ F·24·M·N·(∑|α|²)(∑|β|²)`, the weighted form of Phase 136
`typeII_dyadic_mean_le_of_sq_le`. This is a `ζ`-free independent box. -/
theorem wDyadic224_le_of_sq_le {F : ℝ} (hF : 0 ≤ F) {Q M N : ℕ}
    (hQ : (Q : ℝ) ^ 2 ≤ (N : ℝ)) (α β : ℕ → ℂ) :
    wDyadic223 F α β (Finset.Icc (M + 1) (2 * M)) (Finset.Icc (N + 1) (2 * N)) Q ≤
      F * (24 * (M : ℝ) * (N : ℝ) *
        (∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2) *
        (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2)) := by
  calc wDyadic223 F α β (Finset.Icc (M + 1) (2 * M))
        (Finset.Icc (N + 1) (2 * N)) Q
      ≤ F * ∑ d ∈ Finset.Icc 1 Q,
          dyadicBilSq223 α β (Finset.Icc (M + 1) (2 * M))
            (Finset.Icc (N + 1) (2 * N)) d :=
        wDyadic223_le_sum_one223 hF α β _ _ Q
    _ = F * (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then
            ‖∑ m ∈ Finset.Icc (M + 1) (2 * M),
              ∑ n ∈ Finset.Icc (N + 1) (2 * N),
              α m * β n * χ ((m * n : ℕ) : ZMod q)‖ ^ 2
          else 0) := by
        rw [sum_dyadicBilSq223_eq223]
    _ ≤ F * (24 * (M : ℝ) * (N : ℝ) *
          (∑ m ∈ Finset.Icc (M + 1) (2 * M), ‖α m‖ ^ 2) *
          (∑ n ∈ Finset.Icc (N + 1) (2 * N), ‖β n‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (typeII_dyadic_mean_le_of_sq_le α β hQ) hF

/-- **Weighted Vaughan-core dyadic box (proved, `ζ`-free):** for `F ≥ 0`,
`u ≤ M`, `v ≤ N`, `1 ≤ N`, the weighted bilinear core
`(μ − μ_{≤u}) × (Λ − Λ_{≤v})` on `(M,2M] × (N,2N]` is at most
`F·8·M²·N·(2N+Q²)·(log 2N)²`, the weighted form of Phase 136
`typeII_dyadic_vaughanCore_mean_le`. No `*ζ` convolution, no `mn ≤ X` cut. -/
theorem wDyadic224_vaughanCore_le {F : ℝ} (hF : 0 ≤ F) {Q M N u v : ℕ}
    (hu : u ≤ M) (hv : v ≤ N) (hN : 1 ≤ N) :
    wDyadic223 F
        (fun m => (((moebiusR - truncAF u moebiusR) m : ℝ) : ℂ))
        (fun n => (((ArithmeticFunction.vonMangoldt
          - truncAF v ArithmeticFunction.vonMangoldt) n : ℝ) : ℂ))
        (Finset.Icc (M + 1) (2 * M)) (Finset.Icc (N + 1) (2 * N)) Q ≤
      F * (8 * (M : ℝ) ^ 2 * (N : ℝ) * (2 * (N : ℝ) + (Q : ℝ) ^ 2) *
        (Real.log (2 * (N : ℝ))) ^ 2) := by
  calc wDyadic223 F
        (fun m => (((moebiusR - truncAF u moebiusR) m : ℝ) : ℂ))
        (fun n => (((ArithmeticFunction.vonMangoldt
          - truncAF v ArithmeticFunction.vonMangoldt) n : ℝ) : ℂ))
        (Finset.Icc (M + 1) (2 * M)) (Finset.Icc (N + 1) (2 * N)) Q
      ≤ F * ∑ d ∈ Finset.Icc 1 Q,
          dyadicBilSq223
            (fun m => (((moebiusR - truncAF u moebiusR) m : ℝ) : ℂ))
            (fun n => (((ArithmeticFunction.vonMangoldt
              - truncAF v ArithmeticFunction.vonMangoldt) n : ℝ) : ℂ))
            (Finset.Icc (M + 1) (2 * M)) (Finset.Icc (N + 1) (2 * N)) d :=
        wDyadic223_le_sum_one223 hF _ _ _ _ Q
    _ = F * (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then
            ‖∑ m ∈ Finset.Icc (M + 1) (2 * M),
              ∑ n ∈ Finset.Icc (N + 1) (2 * N),
              (((moebiusR - truncAF u moebiusR) m : ℝ) : ℂ) *
                (((ArithmeticFunction.vonMangoldt
                  - truncAF v ArithmeticFunction.vonMangoldt) n : ℝ) : ℂ) *
                χ ((m * n : ℕ) : ZMod q)‖ ^ 2
          else 0) := by
        rw [sum_dyadicBilSq223_eq223]
    _ ≤ F * (8 * (M : ℝ) ^ 2 * (N : ℝ) * (2 * (N : ℝ) + (Q : ℝ) ^ 2) *
          (Real.log (2 * (N : ℝ))) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (typeII_dyadic_vaughanCore_mean_le hu hv hN) hF

/-- Full Type-II coefficient as a divisor sum over its `ζ`-free core
(proved): `II(n) = ∑_{d|n} core(d)`. This is the exact `*ζ` grouping; the
missing step is decomposing the resulting `(d, n/d)` sum, with `d·(n/d) ≤ X`,
into independent dyadic boxes and summing the box bounds. -/
theorem vaughanTypeII_apply_eq_sum_divisors224 (u v n : ℕ) :
    vaughanTypeII u v n = ∑ d ∈ n.divisors,
      ((moebiusR - truncAF u moebiusR) *
        (ArithmeticFunction.vonMangoldt
          - truncAF v ArithmeticFunction.vonMangoldt)) d := by
  unfold vaughanTypeII
  exact mul_zetaR_apply_eq_sum_divisors224 _ n

/-- **Coprime support is vacuous at `Q ≥ 2` (proved):** there is no `M ≥ 1`
whose dyadic box `(M, 2M]` is termwise coprime to every `d ≤ Q`, since
`2M ∈ (M, 2M]` and `gcd(2M, 2) = 2`. Hence the Phase 148/149 central bound
(hypotheses `hScop`/`hTcop`) applies to no nonempty dyadic box in the medium
regime `Q = qMed222 X ≥ 2`; the missing Type-II input must treat classes with
`gcd(m, d) > 1`. -/
theorem not_coprimeBox224 {Q M : ℕ} (hQ : 2 ≤ Q) (hM : 1 ≤ M) :
    ¬ (∀ m ∈ Finset.Icc (M + 1) (2 * M), ∀ d ∈ Finset.Icc 1 Q,
        m.Coprime d) := by
  intro h
  have hcop := h (2 * M) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) 2
    (Finset.mem_Icc.mpr ⟨by norm_num, hQ⟩)
  have hgcd : Nat.gcd (2 * M) 2 = 1 := hcop
  have hdvd : 2 ∣ Nat.gcd (2 * M) 2 :=
    Nat.dvd_gcd ⟨M, rfl⟩ (dvd_refl 2)
  rw [hgcd] at hdvd
  have := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-- **Named Type-II decomposition input (OPEN, Tier C):** the weighted full
Type-II piece is bounded by an explicit error term `E X`. Such an `E` would
have to come from a dyadic decomposition of the `*ζ`-grouped sum
(`vaughanTypeII_apply_eq_sum_divisors224`) into independent boxes, including
the non-coprime residue classes (`not_coprimeBox224`) and the `mk ≤ X` cut.
The proved box bounds `wDyadic224_le_of_sq_le` /
`wDyadic224_vaughanCore_le` bound the boxes, not `E`. -/
def TypeIIBoxDecomp224 (U V : ℕ → ℕ) (E : ℕ → ℝ) : Prop :=
  ∀ X : ℕ, 1 ≤ Real.log (X : ℝ) →
    wSingleD223 (medF223 X) (fun n => vaughanTypeII (U X) (V X) n) X
        (qMed222 X) ≤ E X

/-- Divisor sum as a filtered sum over `[1, X]` (additive-monoid valued). -/
theorem sum_divisors_eq_sum_filter_dvd224 {β : Type*} [AddCommMonoid β]
    (F : ℕ → β) {n X : ℕ} (hn : 1 ≤ n) (hnX : n ≤ X) :
    (∑ d ∈ n.divisors, F d) =
      ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ∣ n), F d := by
  have hset : (Finset.Icc 1 X).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨-, -⟩, hdvd⟩
      exact ⟨hdvd, by omega⟩
    · rintro ⟨hdvd, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega),
        (Nat.le_of_dvd (by omega) hdvd).trans hnX⟩, hdvd⟩
  rw [hset]

/-- **Bilinear character-sum form of a `*ζ` piece (proved):** for any real
arithmetic function `f`,
`∑_{n≤X} (f*ζ)(n)χ(n) = ∑_{d≤X} ∑_{k : dk≤X} f(d)χ(d)χ(k)`.
The hyperbola cut `dk ≤ X` is retained; this identity is not used to remove
it (that removal is exactly the missing Type-II decomposition input). -/
theorem psiChiOf_mul_zetaR_eq_bilinear224 (f : ArithmeticFunction ℝ) {q : ℕ}
    (X : ℕ) (χ : DirichletCharacter ℂ q) :
    psiChiOf (fun n => (f * zetaR) n) X χ =
      ∑ d ∈ Finset.Icc 1 X,
        ∑ k ∈ (Finset.Icc 1 X).filter (fun k => d * k ≤ X),
          (((f d : ℝ)) : ℂ) * χ (d : ZMod q) * χ (k : ZMod q) := by
  have hswap : psiChiOf (fun n => (f * zetaR) n) X χ =
      ∑ d ∈ Finset.Icc 1 X,
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n),
          (((f d : ℝ)) : ℂ) * χ (n : ZMod q) := by
    unfold psiChiOf
    calc (∑ n ∈ Finset.Icc 1 X, (((f * zetaR) n : ℝ) : ℂ) * χ (n : ZMod q))
        = ∑ n ∈ Finset.Icc 1 X,
            ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ∣ n),
              (((f d : ℝ)) : ℂ) * χ (n : ZMod q) := by
          apply Finset.sum_congr rfl
          intro n hn
          obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
          rw [mul_zetaR_apply_eq_sum_divisors224, Complex.ofReal_sum,
            Finset.sum_mul]
          exact sum_divisors_eq_sum_filter_dvd224
            (fun d => (((f d : ℝ)) : ℂ) * χ (n : ZMod q)) hn1 hnX
      _ = ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X,
            (if d ∣ n then (((f d : ℝ)) : ℂ) * χ (n : ZMod q) else 0) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [Finset.sum_filter]
      _ = ∑ d ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
            (if d ∣ n then (((f d : ℝ)) : ℂ) * χ (n : ZMod q) else 0) :=
          Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 X,
            ∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n),
              (((f d : ℝ)) : ℂ) * χ (n : ZMod q) := by
          apply Finset.sum_congr rfl
          intro d _
          rw [← Finset.sum_filter]
  rw [hswap]
  apply Finset.sum_congr rfl
  intro d hdIcc
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdIcc).1
  refine (Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_).symm
  · intro k hk
    have hk' := Finset.mem_filter.mp hk
    obtain ⟨hkIcc, hdk⟩ := hk'
    obtain ⟨hk1, -⟩ := Finset.mem_Icc.mp hkIcc
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega), hdk⟩,
        dvd_mul_right d k⟩
  · intro a _ b _ hab
    have hab' : d * a = d * b := hab
    exact Nat.mul_left_cancel (by omega) hab'
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    obtain ⟨hnIcc, hdvd⟩ := hn'
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hnIcc
    refine ⟨n / d, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdvd) (by omega),
          (Nat.div_le_self n d).trans hnX⟩,
        by rw [Nat.mul_div_cancel' hdvd]; exact hnX⟩,
      Nat.mul_div_cancel' hdvd⟩
  · intro k _
    have hcast : ((d * k : ℕ) : ZMod q) =
        (d : ZMod q) * (k : ZMod q) := Nat.cast_mul d k
    rw [hcast, map_mul]
    ring

/-- Bilinear form of the Type-I₂ character sum (proved):
`ψ_{I₂}(X,χ) = ∑_{d≤X} ∑_{k : dk≤X} h(d)χ(d)χ(k)` with `h` the Type-I₂ core. -/
theorem psiChiOf_vaughanTypeI2_eq_bilinear224 {q : ℕ} (u v X : ℕ)
    (χ : DirichletCharacter ℂ q) :
    psiChiOf (fun n => vaughanTypeI2 u v n) X χ =
      ∑ d ∈ Finset.Icc 1 X,
        ∑ k ∈ (Finset.Icc 1 X).filter (fun k => d * k ≤ X),
          (((typeI2Core224 u v d : ℝ)) : ℂ) * χ (d : ZMod q) *
            χ (k : ZMod q) :=
  psiChiOf_mul_zetaR_eq_bilinear224 (typeI2Core224 u v) X χ

/-- Bilinear form of the full Type-II character sum (proved): same identity
with the Type-II core `(μ − μ_{≤u}) * (Λ − Λ_{≤v})`. The cut `dk ≤ X` is the
exact point where a dyadic-box decomposition would have to take over. -/
theorem psiChiOf_vaughanTypeII_eq_bilinear224 {q : ℕ} (u v X : ℕ)
    (χ : DirichletCharacter ℂ q) :
    psiChiOf (fun n => vaughanTypeII u v n) X χ =
      ∑ d ∈ Finset.Icc 1 X,
        ∑ k ∈ (Finset.Icc 1 X).filter (fun k => d * k ≤ X),
          ((((moebiusR - truncAF u moebiusR) *
              (ArithmeticFunction.vonMangoldt
                - truncAF v ArithmeticFunction.vonMangoldt)) d : ℝ) : ℂ) *
            χ (d : ZMod q) * χ (k : ZMod q) :=
  psiChiOf_mul_zetaR_eq_bilinear224 _ X χ

/-! ## 5. Assembly: proved I₂ loss plus named I₁ / Type-II remainders -/

/-- **Expansion with the proved I₂ loss (proved):**
`wMed ≤ 3·(W(I₁) + i2Loss224 X v + W(II))`, from Phase 223's
`wMed223_le_three_pieces223` and `wSingleD_vaughanTypeI2_med_clean224`. -/
theorem wMed224_le_I1_I2loss_II224 {X : ℕ} (hX : 1 ≤ X)
    (hlog : 1 ≤ Real.log (X : ℝ)) (u v : ℕ) :
    wMed223 X ≤
      3 * (wSingleD223 (medF223 X) (fun n => vaughanTypeI1 u n) X
            (qMed222 X) +
          i2Loss224 X v +
          wSingleD223 (medF223 X) (fun n => vaughanTypeII u v n) X
            (qMed222 X)) := by
  calc wMed223 X
      ≤ 3 * (wSingleD223 (medF223 X) (fun n => vaughanTypeI1 u n) X
              (qMed222 X) +
            wSingleD223 (medF223 X) (fun n => vaughanTypeI2 u v n) X
              (qMed222 X) +
            wSingleD223 (medF223 X) (fun n => vaughanTypeII u v n) X
              (qMed222 X)) :=
          wMed223_le_three_pieces223 hlog u v
    _ ≤ 3 * (wSingleD223 (medF223 X) (fun n => vaughanTypeI1 u n) X
              (qMed222 X) +
            i2Loss224 X v +
            wSingleD223 (medF223 X) (fun n => vaughanTypeII u v n) X
              (qMed222 X)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add le_rfl
            (wSingleD_vaughanTypeI2_med_clean224 hX hlog)) le_rfl)
          (by norm_num)

/-- **Named remainder (OPEN):** the proved loss `i2Loss224 X (V X)` is at
target scale `C·X²/(log X)^B`. By `i2Loss224_div_target224`, for `C > 0` this
is pointwise equivalent to `23040·(V X)²·X·(log X)^{B+2} ≤ C`; it is a
sufficient (and for this route, very strong) remainder, not a consequence of
the proved loss bound. A genuine Tier-A remainder would be `TypeI2Hyp223`
itself, which no proved bound here supplies. -/
def I2LossAtTarget224 (C : ℝ) (B : ℕ) (V : ℕ → ℕ) : Prop :=
  ∀ X : ℕ, 1 ≤ Real.log (X : ℝ) → 1 ≤ X →
    i2Loss224 X (V X) ≤ C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B

/-- `1 ≤ log X` forces `1 ≤ X`. -/
theorem one_le_of_one_le_log224 {X : ℕ} (hlog : 1 ≤ Real.log (X : ℝ)) :
    1 ≤ X := by
  rcases Nat.eq_zero_or_pos X with rfl | hpos
  · simp only [Nat.cast_zero, Real.log_zero] at hlog
    norm_num at hlog
  · exact hpos

/-- **Exact assembly at target scale modulo named remainders (Tier B/C):**
under `TypeI1Hyp223 C₁ B U` (Phase 223, open), `TypeIIHyp223 C₃ B U V`
(open; cf. the Tier-C `TypeIIBoxDecomp224` route below), and
`I2LossAtTarget224 C₂ B V` (open, strong; see its docstring), the medium
weighted sum is `≤ 3(C₁+C₂+C₃)·X²/(log X)^B`, i.e.
`SingleDSumHyp222 (3(C₁+C₂+C₃)) B`. The only proved piece input is the
I₂ loss bound feeding `I2LossAtTarget224`'s hypothesis. -/
theorem singleDSumHyp222_of_I1_II_I2target224 {C₁ C₂ C₃ : ℝ} {B : ℕ}
    {U V : ℕ → ℕ} (h₁ : TypeI1Hyp223 C₁ B U) (h₃ : TypeIIHyp223 C₃ B U V)
    (h₂ : I2LossAtTarget224 C₂ B V) :
    SingleDSumHyp222 (3 * (C₁ + C₂ + C₃)) B := by
  intro X hlog
  have hX : 1 ≤ X := one_le_of_one_le_log224 hlog
  calc (∑ d ∈ Finset.Icc 2 (qMed222 X),
        ((1 + Real.log (Real.log (X : ℝ)) / 2) / (d : ℝ)) *
          primPsiSq222 X d)
      = wMed223 X := (wMed223_eq222 X).symm
    _ ≤ 3 * (wSingleD223 (medF223 X) (fun n => vaughanTypeI1 (U X) n) X
            (qMed222 X) +
          i2Loss224 X (V X) +
          wSingleD223 (medF223 X) (fun n => vaughanTypeII (U X) (V X) n) X
            (qMed222 X)) :=
        wMed224_le_I1_I2loss_II224 hX hlog (U X) (V X)
    _ ≤ 3 * ((C₁ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B +
            C₂ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B) +
          C₃ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (h₁ X hlog) (h₂ X hlog hX)) (h₃ X hlog))
          (by norm_num)
    _ = (3 * (C₁ + C₂ + C₃)) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B := by ring

/-- **Tier-C Type-II reduction (proved implication):** the named decomposition
input `TypeIIBoxDecomp224 U V E` plus `E X ≤ C₃·X²/(log X)^B` supplies
`TypeIIHyp223 C₃ B U V`, and hence the assembly above. The decomposition
itself (dyadic boxes + non-coprime classes + cut) remains the open input. -/
theorem typeIIHyp223_of_boxDecomp224 {C₃ : ℝ} {B : ℕ} {U V : ℕ → ℕ} {E : ℕ → ℝ}
    (hdec : TypeIIBoxDecomp224 U V E)
    (hE : ∀ X : ℕ, 1 ≤ Real.log (X : ℝ) →
      E X ≤ C₃ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B) :
    TypeIIHyp223 C₃ B U V := by
  intro X hlog
  exact (hdec X hlog).trans (hE X hlog)

/-- Assembly via the Tier-C decomposition route: `TypeI1Hyp223` +
`I2LossAtTarget224` + (`TypeIIBoxDecomp224` with `E` at target scale) imply
`SingleDSumHyp222 (3(C₁+C₂+C₃)) B`. -/
theorem singleDSumHyp222_of_I1_I2target_IIdecomp224 {C₁ C₂ C₃ : ℝ} {B : ℕ}
    {U V : ℕ → ℕ} {E : ℕ → ℝ} (h₁ : TypeI1Hyp223 C₁ B U)
    (h₂ : I2LossAtTarget224 C₂ B V) (hdec : TypeIIBoxDecomp224 U V E)
    (hE : ∀ X : ℕ, 1 ≤ Real.log (X : ℝ) →
      E X ≤ C₃ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B) :
    SingleDSumHyp222 (3 * (C₁ + C₂ + C₃)) B :=
  singleDSumHyp222_of_I1_II_I2target224 h₁
    (typeIIHyp223_of_boxDecomp224 hdec hE) h₂

/-- **Unconditional loss form of the assembly (proved modulo the two named
Phase-223 inputs):** under `TypeI1Hyp223 C₁ B U` and `TypeIIHyp223 C₃ B U V`
only, the medium sum is at most the target-scale part
`3(C₁+C₃)·X²/(log X)^B` plus three times the proved I₂ loss. No target-scale
claim for I₂ is made. -/
theorem wMed224_le_target_I1II_loss224 {C₁ C₃ : ℝ} {B : ℕ} {U V : ℕ → ℕ}
    (h₁ : TypeI1Hyp223 C₁ B U) (h₃ : TypeIIHyp223 C₃ B U V)
    {X : ℕ} (hX : 1 ≤ X) (hlog : 1 ≤ Real.log (X : ℝ)) :
    wMed223 X ≤
      (3 * (C₁ + C₃)) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B +
        3 * i2Loss224 X (V X) := by
  calc wMed223 X
      ≤ 3 * (wSingleD223 (medF223 X) (fun n => vaughanTypeI1 (U X) n) X
            (qMed222 X) +
          i2Loss224 X (V X) +
          wSingleD223 (medF223 X) (fun n => vaughanTypeII (U X) (V X) n) X
            (qMed222 X)) :=
        wMed224_le_I1_I2loss_II224 hX hlog (U X) (V X)
    _ ≤ 3 * ((C₁ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B +
            i2Loss224 X (V X)) +
          C₃ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (h₁ X hlog) le_rfl) (h₃ X hlog))
          (by norm_num)
    _ = (3 * (C₁ + C₃)) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B +
          3 * i2Loss224 X (V X) := by ring

end ProofGen.Erdos479
