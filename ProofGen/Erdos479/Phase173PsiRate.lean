module

public import ProofGen.Erdos479.Phase172RemainderSplit
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.Analysis.SumIntegralComparisons

/-!
# Erdős Problem 479: Phase 173 — principal ψ-rate (G1): contour obstruction,
# μ-transfer insufficiency, and the conditional sharp-width route

## Exact G1 need (quoted from Phase 172)

Phase 172, gap **(G1)** (`Phase172RemainderSplit.lean:80-88`): "Principal
character / ψ-rate. `psiAP_eq_sum_char` (Phase 135) sums over **all**
characters mod `2ℓ`. The principal term contributes
`|ψ(X;2ℓ,1) − X|/φ(2ℓ)`; `ψ(X;2ℓ,1) = ψ(X) − O(log X)` (only the primes
`2, ℓ` removed), so this needs a quantitative prime-number-theorem rate
`ψ(X) = X + O(X/(logX)²)`."

The target of this phase is therefore the plain rate

`∃ C X₀, 0 < C ∧ ∀ X ≥ X₀, |ψ(X) − X| ≤ C·X/(log X)²`,

where `ψ(X) = ∑_{n≤X} Λ(n)` is `psiNat173` below — exactly the modulus-1
principal form of Phase 135's `psiChi` (`psiChi X (1 : DirichletCharacter ℂ
1)`). The `ψ(X;2ℓ,1)` variant differs by `O(log X)` (primes `2, ℓ`
removed) and is not needed separately.

## Outcome (Tier B)

**(A) Unconditional rate: NOT obtained** (and, by (1)–(2) below, not
obtainable from the named inputs at the proved width). **(B) Proved:**

1. **Λ-Perron kernel bound + contour obstruction at β=5/8.**
   `tsum_boundLam173_le`: the Λ-kernel error series (Phase 163's
   `kernel163` with `μ(n) → Λ(n)`, `|Λ(n)| ≤ log n`) is bounded by
   `200·X(1+log X)²/T`. Defining the closed-form contour error
   `psiContourErr173 Cd2 X T` (that Perron term plus the Phase 159-shape
   vertical/horizontal terms at width `delta159 Cd2 T`), the obstruction
   theorem `psiContourErr173_lower173` proves, for **every** `T ≥ 2` and
   all large `X`,
   `psiContourErr173 Cd2 X T ≥ c·X·(log X)^{2/5}`.
   Case split at `T = (log X)^{8/5}`: small `T` makes the Perron term
   `≥ X(logX)²/T ≥ X(logX)^{2/5}`; large `T` makes
   `δ(T)·log X ≤ 1` (from the proved upper bound
   `delta159_le173`: `δ(T) ≤ 1/(1536·log(T+2)·(T+3)^{5/8})`, using
   `D159 ≥ (T+3)^{5/32}`), hence `X^{1−δ(T)} ≥ X/3` and the vertical term
   is `≥ c·T·X ≥ c·X·(logX)^{8/5}`. This is an obstruction for **this**
   contour expression at the proved width `β=5/8` — not a disproof of
   the ψ-rate (which is true with much sharper zero-free input).
2. **μ-transfer identity (formalized) + insufficiency (analysis only).**
   `psiNat173_eq_sum_mu173`: `ψ(X) = ∑_{d≤X} μ(d)·∑_{m≤X/d} log m`
   (from Mathlib's `ArithmeticFunction.moebius_mul_log_eq_vonMangoldt`).
   The insufficiency computation below is documented analysis and is
   **not** formalized in this file (no Stirling bound, transfer-integral
   or ratio lemma is declared): with Stirling bounds for
   `S(y)=∑_{m≤y} log m` the rate-input integral
   `∫₂^X log(X/t)/(t·(log t)^{1/3}) dt` (shape produced by partial
   summation against the Phase 163 Mertens rate
   `|M(t)| ≲ t/(log t)^{1/3}`) is `≍ (log X)^{5/3}` on `[2, √X]`,
   so `X·integral` dominates `X/(log X)²` by `≍(log X)^{11/3}`:
   the μ-transfer from the `(log)^{-1/3}` Mertens rate is
   **insufficient** for the `(log)^{-2}` ψ-rate.
3. **Conditional sharp-width route (documented analysis, NOT
   formalized).** A hypothetical zero-free region
   `Re ≥ 1 − c/log(T+2)` for `|Im s| ≤ T` (`s ≠ 1`, rectangle form)
   together with `‖ζ'/ζ‖ ≤ B·(log(T+2))^A` on the shifted strip would
   imply the ψ-rate `psiRate173` by the Λ-Perron formula and the
   rectangle identity for the log-derivative integrand (single crossed
   pole at `s = 1`, residue `X`; zeros excluded by the hypothesis), at
   balance height `T = exp(η·(log X)^{1/2})`. **No Lean declarations
   for this route exist in this file** (it was cut short); the
   statement is planning documentation only. Both hypotheses are open
   (classical quality, far beyond the proved `β=5/8` width); no
   unconditional rate is claimed.

Erdős 479 remains open; no infinitude is claimed. No `sorry`/`admit`/
`native_decide`/axioms are used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology ArithmeticFunction

/-! ## Plain ψ and its complex Λ coefficients -/

/-- `ψ(X) = ∑_{n≤X} Λ(n)`, as a real number: the modulus-1 principal form
of Phase 135's `psiChi`. This is the `ψ` in the G1 target
`|ψ(X) − X| ≤ C·X/(log X)²`. -/
noncomputable def psiNat173 (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n

/-- The G1 target rate for the plain ψ function (Phase 172 gap G1). -/
def psiRate173 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    |psiNat173 X - (X : ℝ)| ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- Complex von Mangoldt coefficients `Λ(n)` as complex numbers. -/
noncomputable def lamC173 (n : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)

/-- `Λ(0) = 0`. -/
theorem lam_apply_zero173 : ArithmeticFunction.vonMangoldt 0 = 0 := by
  apply le_antisymm _ ArithmeticFunction.vonMangoldt_nonneg
  have h := ArithmeticFunction.vonMangoldt_le_log (n := 0)
  simpa using h

/-- `Λ(0)` as a complex number is `0`. -/
theorem lamC173_zero : lamC173 0 = 0 := by
  simp [lamC173, lam_apply_zero173]

theorem norm_lamC173 (n : ℕ) : ‖lamC173 n‖ = ArithmeticFunction.vonMangoldt n := by
  rw [lamC173, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

/-- `ψ(X)` as a complex number is Phase 135's principal `psiChi` at
modulus `1` (the character is `1` on all of `ZMod 1`). -/
theorem psiChi_one_mod_one173 (X : ℕ) :
    ((psiNat173 X : ℝ) : ℂ) =
      psiChi X (1 : DirichletCharacter ℂ 1) := by
  classical
  rw [psiNat173, psiChi]
  push_cast
  apply Finset.sum_congr rfl
  intro n _
  simp [lamC173]

/-- Target (main-term) coefficients for Λ: `Λ(n)` for `n < X`, `Λ(X)/2`
for `n = X`, else `0` (mirror of Phase 163's `target163`). -/
noncomputable def targetLam173 (X n : ℕ) : ℂ :=
  if n < X then lamC173 n else if n = X then lamC173 n / 2 else 0

theorem targetLam173_eq_zero_of_not_mem {X n : ℕ} (hn : n ∉ Finset.Icc 1 X) :
    targetLam173 X n = 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [targetLam173]
    split_ifs <;> simp [lamC173_zero]
  · have hnX : X < n := by
      by_contra hle
      push Not at hle
      exact hn (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0, hle⟩)
    simp only [targetLam173,
      ite_eq_right (show ¬n < X by omega), ite_eq_right (show n ≠ X by omega)]

theorem summable_targetLam173 (X : ℕ) : Summable (targetLam173 X) :=
  summable_of_ne_finset_zero (fun _n hn => targetLam173_eq_zero_of_not_mem hn)

/-- The target series sums to `ψ(X) − Λ(X)/2` (the `1/2` is the jump
contribution at `n = X`, as in Phase 163). -/
theorem tsum_targetLam173 {X : ℕ} (hX : 1 ≤ X) :
    (∑' n, targetLam173 X n)
      = (((psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 : ℝ)) : ℂ) := by
  rw [tsum_eq_sum (fun n hn => targetLam173_eq_zero_of_not_mem hn)]
  have hpoint : ∀ n ∈ Finset.Icc 1 X,
      targetLam173 X n = lamC173 n -
        (if n = X then lamC173 X / 2 else 0) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    by_cases hlt : n < X
    · have hne : n ≠ X := by omega
      simp [targetLam173, hlt, hne]
    · have heq : n = X := by omega
      subst heq
      simp [targetLam173]
      ring
  rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib]
  have hsum_if : (∑ n ∈ Finset.Icc 1 X,
        (if n = X then lamC173 X / 2 else 0)) = lamC173 X / 2 := by
    refine (Finset.sum_eq_single X ?_ ?_).trans ?_
    · intro b _ hb
      exact ite_eq_right hb
    · intro hXmem
      exact absurd (Finset.mem_Icc.mpr ⟨hX, le_refl X⟩) hXmem
    · simp
  have hpsi : (((psiNat173 X : ℝ)) : ℂ)
      = ∑ n ∈ Finset.Icc 1 X, lamC173 n := by
    rw [psiNat173]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rfl
  have hlamX : lamC173 X = ((ArithmeticFunction.vonMangoldt X : ℝ) : ℂ) := rfl
  rw [hsum_if, ← hpsi, hlamX]
  push_cast
  ring

/-! ## Λ kernel error bound (Phase 163 machinery with `μ → Λ`) -/

/-- Explicit pointwise bound for the Λ Perron error terms:
`Λ(n)·bound163 X c T n` (Phase 163's bound with the extra `Λ(n) ≤ log n`
factor). -/
noncomputable def boundLam173 (X : ℕ) (c T : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * bound163 X c T n

theorem boundLam173_nonneg {X : ℕ} {c T : ℝ} (hX : 3 ≤ X) (hc : 1 < c)
    (hT : 0 < T) (n : ℕ) : 0 ≤ boundLam173 X c T n :=
  mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (bound163_nonneg hX hc hT n)

/-- **Pointwise Λ kernel error bound:** for `3 ≤ X`, `1 < c ≤ 2`, `T ≥ 2`,
`‖Λ(n)·K_T(X/n) − target n‖ ≤ Λ(n)·bound163 X c T n` in all ranges of
`n` (same kernel bounds as Phase 163's `norm_err163_le`, with the
coefficient factored out). -/
theorem norm_lamErr173_le {X : ℕ} {c T : ℝ} (hX : 3 ≤ X) (hc1 : 1 < c)
    (hc2 : c ≤ 2) (hT : 2 ≤ T) (n : ℕ) :
    ‖lamC173 n * kernel163 ((X : ℝ) / (n : ℝ)) c T - targetLam173 X n‖
      ≤ boundLam173 X c T n := by
  have hXposR : (0 : ℝ) < (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hcpos : 0 < c := by linarith [hc1]
  have hTpos : (0 : ℝ) < T := by linarith [hT]
  by_cases hn0 : n = 0
  · subst hn0
    have h0X : (0 : ℕ) < X := by omega
    simp [targetLam173, boundLam173, lam_apply_zero173, lamC173_zero, h0X]
  · have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hΛnn := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    by_cases hlt : n < X
    · -- Case `n < X`: `y = X/n > 1`.
      have hy1 : (1 : ℝ) < (X : ℝ) / (n : ℝ) := by
        rw [one_lt_div hnposR]
        exact_mod_cast hlt
      have hK := norm_kernel163_sub_one_of_gt hy1 hcpos hTpos
      have herr : lamC173 n * kernel163 ((X : ℝ) / (n : ℝ)) c T
            - targetLam173 X n
          = lamC173 n * (kernel163 ((X : ℝ) / (n : ℝ)) c T - 1) := by
        simp [targetLam173, hlt]
        ring
      rw [herr, norm_mul, norm_lamC173]
      simp only [boundLam173, bound163, ite_eq_right hn0, ite_eq_left hlt]
      exact mul_le_mul_of_nonneg_left hK hΛnn
    · by_cases hnn : n = X
      · -- Case `n = X`: the jump term.
        rw [hnn]
        have hX0 : (X : ℕ) ≠ 0 := by omega
        have hy1eq : (X : ℝ) / (X : ℝ) = 1 := div_self hXposR.ne'
        have herr : lamC173 X * kernel163 ((X : ℝ) / (X : ℝ)) c T
              - targetLam173 X X
            = lamC173 X * (kernel163 1 c T - 1 / 2) := by
          rw [hy1eq]
          simp [targetLam173]
          ring
        have hK := norm_kernel163_one_sub_half hcpos hTpos
        have hclepi : c ≤ Real.pi :=
          le_trans hc2 (by linarith [Real.pi_gt_three])
        have hbound1 : c / (Real.pi * T) ≤ 1 / T := by
          calc c / (Real.pi * T) = (c / Real.pi) * (1 / T) := by
                field_simp [Real.pi_pos.ne', hTpos.ne']
            _ ≤ 1 * (1 / T) :=
                mul_le_mul_of_nonneg_right
                  ((div_le_one Real.pi_pos).mpr hclepi) (by positivity)
            _ = 1 / T := one_mul _
        rw [herr, norm_mul, norm_lamC173]
        simp only [boundLam173, bound163, ite_eq_right hX0,
          ite_eq_right (lt_irrefl X), ite_true]
        exact mul_le_mul_of_nonneg_left (hK.trans hbound1)
          (by rw [← hnn]; exact hΛnn)
      · -- Cases `n > X`: `y = X/n < 1`, target `0`.
        have hgt : X < n := by omega
        have hy0 : (0 : ℝ) < (X : ℝ) / (n : ℝ) := div_pos hXposR hnposR
        have hy1 : (X : ℝ) / (n : ℝ) < 1 := by
          rw [div_lt_one hnposR]
          exact_mod_cast hgt
        have hK := norm_kernel163_of_lt_one hy0 hy1 hcpos hTpos
        have herrnorm : ‖lamC173 n * kernel163 ((X : ℝ) / (n : ℝ)) c T
              - targetLam173 X n‖
            = ArithmeticFunction.vonMangoldt n
              * ‖kernel163 ((X : ℝ) / (n : ℝ)) c T‖ := by
          have ht0 : targetLam173 X n = 0 := by
            simp [targetLam173, ite_eq_right (show ¬n < X by omega),
              ite_eq_right hnn]
          rw [ht0, sub_zero, norm_mul, norm_lamC173]
        have hlogabs : |Real.log ((X : ℝ) / (n : ℝ))|
            = Real.log ((n : ℝ) / (X : ℝ)) := by
          have hneg : Real.log ((X : ℝ) / (n : ℝ)) < 0 :=
            Real.log_neg hy0 hy1
          rw [abs_of_neg hneg, Real.log_div hXposR.ne' hnposR.ne',
            Real.log_div hnposR.ne' hXposR.ne']
          ring
        by_cases hmid : n ≤ 2 * X
        · -- Middle range `X < n ≤ 2X`.
          have hstep1 : ‖kernel163 ((X : ℝ) / (n : ℝ)) c T‖
              ≤ (X : ℝ) / (T * ((n : ℝ) - (X : ℝ))) := by
            refine hK.trans ?_
            have hyrc : ((X : ℝ) / (n : ℝ)) ^ c ≤ (X : ℝ) / (n : ℝ) := by
              have hh := Real.rpow_le_rpow_of_exponent_ge hy0 hy1.le
                (show (1 : ℝ) ≤ c by linarith [hc1])
              simpa using hh
            have hlogge : ((n : ℝ) - (X : ℝ)) / (n : ℝ)
                ≤ |Real.log ((X : ℝ) / (n : ℝ))| := by
              rw [hlogabs]
              have hle := Real.log_le_sub_one_of_pos
                (show (0 : ℝ) < (X : ℝ) / (n : ℝ) by positivity)
              rw [Real.log_div hXposR.ne' hnposR.ne'] at hle
              have heq : ((n : ℝ) - (X : ℝ)) / (n : ℝ)
                  = 1 - (X : ℝ) / (n : ℝ) := by
                field_simp [hnposR.ne']
              rw [heq, Real.log_div hnposR.ne' hXposR.ne']
              linarith [hle]
            have hL0pos : (0 : ℝ) < ((n : ℝ) - (X : ℝ)) / (n : ℝ) := by
              apply div_pos _ hnposR
              have hcast : (X : ℝ) < (n : ℝ) := by exact_mod_cast hgt
              linarith
            calc ((X : ℝ) / (n : ℝ)) ^ c / (T * |Real.log ((X : ℝ) / (n : ℝ))|)
                ≤ ((X : ℝ) / (n : ℝ))
                    / (T * (((n : ℝ) - (X : ℝ)) / (n : ℝ))) :=
                  div_le_div₀ hy0.le hyrc
                    (mul_pos hTpos hL0pos)
                    (mul_le_mul_of_nonneg_left hlogge hTpos.le)
              _ = (X : ℝ) / (T * ((n : ℝ) - (X : ℝ))) := by
                  have hsub : ((n : ℝ) - (X : ℝ)) ≠ 0 := by
                    have hcast : (X : ℝ) < (n : ℝ) := by exact_mod_cast hgt
                    exact (sub_pos.mpr hcast).ne'
                  field_simp [hnposR.ne', hTpos.ne', hsub]
          have hstep2 : (X : ℝ) / (T * ((n : ℝ) - (X : ℝ)))
              ≤ bound163 X c T n := by
            simp only [bound163, ite_eq_right hn0,
              ite_eq_right (show ¬n < X by omega), ite_eq_right hnn,
              ite_eq_left hmid]
            have hnn2 : (0 : ℝ) ≤ (X : ℝ) / (T * ((n : ℝ) - (X : ℝ))) := by
              apply div_nonneg hXposR.le
              apply mul_nonneg hTpos.le
              have hcast : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt.le
              linarith
            exact le_mul_of_one_le_left hnn2 (by norm_num)
          rw [herrnorm]
          exact mul_le_mul_of_nonneg_left (hstep1.trans hstep2) hΛnn
        · -- Tail range `n > 2X`.
          have hstep1 : ‖kernel163 ((X : ℝ) / (n : ℝ)) c T‖
              ≤ ((X : ℝ) / (n : ℝ)) ^ c / (T * Real.log 2) := by
            refine hK.trans ?_
            have hlogge : Real.log 2 ≤ |Real.log ((X : ℝ) / (n : ℝ))| := by
              rw [hlogabs]
              apply Real.log_le_log (by norm_num)
              rw [le_div_iff₀ hXposR]
              have hcast : (2 : ℝ) * (X : ℝ) ≤ (n : ℝ) := by
                have hh : 2 * X ≤ n := by omega
                exact_mod_cast hh
              linarith [hcast]
            exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy0.le _)
              (by positivity)
              (mul_le_mul_of_nonneg_left hlogge hTpos.le)
          have hstep2 : ((X : ℝ) / (n : ℝ)) ^ c / (T * Real.log 2)
              ≤ bound163 X c T n := by
            have hnpos2 : ¬n ≤ 2 * X := hmid
            simp only [bound163, ite_eq_right hn0,
              ite_eq_right (show ¬n < X by omega), ite_eq_right hnn,
              ite_eq_right hnpos2]
            have hnn2 : (0 : ℝ)
                ≤ ((X : ℝ) / (n : ℝ)) ^ c / (T * Real.log 2) := by positivity
            exact le_mul_of_one_le_left hnn2 (by norm_num)
          rw [herrnorm]
          exact mul_le_mul_of_nonneg_left (hstep1.trans hstep2) hΛnn

/-! ## Summability and total Λ kernel bound -/

/-- `∑ Λ(n)·n^{−c}` is summable for `c > 1`, by comparison with
`∑ n^{−(c+1)/2}` via `Λ(n) ≤ log n ≤ ε⁻¹n^ε` at `ε = (c−1)/2`
(Phase 159's `log_le_eps_inv_mul_rpow`). -/
theorem summable_lam_div_rpow173 {c : ℝ} (hc : 1 < c) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n
      * (((n : ℝ) ^ c)⁻¹)) := by
  set ε : ℝ := (c - 1) / 2 with hεdef
  have hεpos : (0 : ℝ) < ε := by rw [hεdef]; linarith [hc]
  have hc' : (1 : ℝ) < (c + 1) / 2 := by linarith [hc]
  have hsumm : Summable (fun n : ℕ => ((n : ℝ) ^ ((c + 1) / 2))⁻¹) := by
    have h := (Real.summable_one_div_nat_rpow).mpr hc'
    simpa [one_div] using h
  have hdom := hsumm.mul_left ε⁻¹
  refine hdom.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _))
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [lam_apply_zero173, Real.zero_rpow (show ((c + 1) / 2) ≠ 0 by linarith [hc'])]
    · have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hΛle : ArithmeticFunction.vonMangoldt n
          ≤ ε⁻¹ * ((n : ℝ) ^ ε) :=
        (ArithmeticFunction.vonMangoldt_le_log).trans
          (log_le_eps_inv_mul_rpow hn1 hεpos)
      have hpow_eq : ((n : ℝ) ^ ε) * (((n : ℝ) ^ c)⁻¹)
          = (((n : ℝ) ^ ((c + 1) / 2))⁻¹) := by
        rw [← Real.rpow_neg hnposR.le, ← Real.rpow_add hnposR,
          ← Real.rpow_neg hnposR.le]
        congr 1
        rw [hεdef]
        ring
      calc ArithmeticFunction.vonMangoldt n * (((n : ℝ) ^ c)⁻¹)
          ≤ (ε⁻¹ * ((n : ℝ) ^ ε)) * (((n : ℝ) ^ c)⁻¹) :=
            mul_le_mul_of_nonneg_right hΛle
              (inv_nonneg.mpr (Real.rpow_nonneg hnposR.le _))
        _ = ε⁻¹ * (((n : ℝ) ^ ((c + 1) / 2))⁻¹) := by
            rw [mul_assoc, hpow_eq]

/-- The tail of `boundLam173` is summable, by comparison with
`∑ Λ(n)·n^{−c}`. -/
theorem summable_tail_boundLam173 {X : ℕ} {c T : ℝ} (hX : 3 ≤ X) (hc : 1 < c)
    (hT : 0 < T) :
    Summable (fun n : ℕ => if 2 * X < n then boundLam173 X c T n else 0) := by
  have hXposR : (0 : ℝ) < (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hKnn : (0 : ℝ) ≤ 2 * ((X : ℝ) ^ c / (T * Real.log 2)) := by positivity
  have hdom := (summable_lam_div_rpow173 hc).mul_left
    (2 * ((X : ℝ) ^ c / (T * Real.log 2)))
  refine hdom.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
  · split_ifs
    · exact boundLam173_nonneg hX hc hT n
    · exact le_refl 0
  · by_cases hn : 2 * X < n
    · have hnposR : (0 : ℝ) < (n : ℝ) := by
        have : (0 : ℕ) < n := by omega
        exact_mod_cast this
      have heq : boundLam173 X c T n
          = (2 * ((X : ℝ) ^ c / (T * Real.log 2)))
            * (ArithmeticFunction.vonMangoldt n * (((n : ℝ) ^ c)⁻¹)) := by
        simp only [boundLam173, bound163, ite_eq_right (by omega : n ≠ 0),
          ite_eq_right (show ¬n < X by omega), ite_eq_right (by omega : n ≠ X),
          ite_eq_right (show ¬n ≤ 2 * X by omega)]
        rw [Real.div_rpow hXposR.le hnposR.le, div_eq_mul_inv, div_eq_mul_inv,
          div_eq_mul_inv]
        ring
      rw [ite_eq_left hn, heq]
    · rw [ite_eq_right hn]
      exact mul_nonneg hKnn (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _)))

/-- `boundLam173` is summable: finite part plus tail. -/
theorem summable_boundLam173 {X : ℕ} {c T : ℝ} (hX : 3 ≤ X) (hc : 1 < c)
    (hT : 0 < T) : Summable (boundLam173 X c T) := by
  have hfin : Summable (fun n : ℕ =>
      if n ≤ 2 * X then boundLam173 X c T n else 0) := by
    apply summable_of_ne_finset_zero (s := Finset.Icc 0 (2 * X))
    intro n hn
    rw [ite_eq_right]
    simp only [Finset.mem_Icc] at hn
    omega
  have htail := summable_tail_boundLam173 hX hc hT
  have heq : boundLam173 X c T
      = (fun n : ℕ => (if n ≤ 2 * X then boundLam173 X c T n else 0)
        + (if 2 * X < n then boundLam173 X c T n else 0)) := by
    funext n
    by_cases h : n ≤ 2 * X
    · simp [h, show ¬2 * X < n by omega]
    · simp [h, show 2 * X < n by omega]
  rw [heq]
  exact hfin.add htail

/-- Finite-range Λ bound: `∑_{n≤2X} Λ(n)·bound163 ≤ 100·X(1+log X)²/T`
at `c = 1+1/log X`, from Phase 163's `sum_bound163_fin_le` and
`Λ(n) ≤ log(2X) ≤ 2(1+log X)` on the range. -/
theorem sum_boundLam173_fin_le {X : ℕ} {T : ℝ} (hX : 3 ≤ X) (hT : 2 ≤ T) :
    (∑ n ∈ Finset.Icc 0 (2 * X),
      boundLam173 X (1 + 1 / Real.log (X : ℝ)) T n)
      ≤ 100 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T) := by
  set L : ℝ := Real.log (X : ℝ) with hLdef
  set c : ℝ := 1 + 1 / L with hcdef
  have hXposR : (0 : ℝ) < (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hTpos : (0 : ℝ) < T := by linarith [hT]
  have hexp28 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
  have hlog1 : (1 : ℝ) ≤ L := by
    rw [hLdef]
    exact (Real.le_log_iff_exp_le hXposR).mpr (by
      have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith [hexp28, h3])
  have hLpos : (0 : ℝ) < L := by linarith [hlog1]
  have hc1 : 1 < c := by
    rw [hcdef]
    have h : (0 : ℝ) < 1 / L := by positivity
    linarith
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog2X : Real.log (2 * (X : ℝ)) ≤ 2 * (1 + L) := by
    rw [Real.log_mul (by norm_num) hXposR.ne']
    have hLnn : (0 : ℝ) ≤ 1 + L := by linarith [hlog1]
    linarith [hlog2le, hLdef]
  have hpt : ∀ n ∈ Finset.Icc 0 (2 * X), boundLam173 X c T n
      ≤ Real.log (2 * (X : ℝ)) * bound163 X c T n := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hΛle : ArithmeticFunction.vonMangoldt n ≤ Real.log (2 * (X : ℝ)) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [lam_apply_zero173]
        apply Real.log_nonneg
        have hh : (1 : ℝ) ≤ 2 * (X : ℝ) := by
          have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
          linarith
        exact hh
      · have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        calc ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
              ArithmeticFunction.vonMangoldt_le_log
          _ ≤ Real.log (2 * (X : ℝ)) := by
              apply Real.log_le_log hnposR
              have hh : (n : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast hn.2
              push_cast at hh
              linarith [hh]
    exact mul_le_mul_of_nonneg_right hΛle (bound163_nonneg hX hc1 hTpos n)
  have hfin163 := sum_bound163_fin_le hX hT
  rw [← hcdef, ← hLdef] at hfin163
  have hnn50 : (0 : ℝ) ≤ 50 * ((X : ℝ) * (1 + L) / T) := by positivity
  have hlognn : (0 : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
    Real.log_nonneg (by
      have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith)
  calc (∑ n ∈ Finset.Icc 0 (2 * X), boundLam173 X c T n)
      ≤ ∑ n ∈ Finset.Icc 0 (2 * X),
          Real.log (2 * (X : ℝ)) * bound163 X c T n :=
        Finset.sum_le_sum hpt
    _ = Real.log (2 * (X : ℝ))
          * ∑ n ∈ Finset.Icc 0 (2 * X), bound163 X c T n := by
        rw [Finset.mul_sum]
    _ ≤ Real.log (2 * (X : ℝ)) * (50 * ((X : ℝ) * (1 + L) / T)) :=
        mul_le_mul_of_nonneg_left hfin163 hlognn
    _ ≤ (2 * (1 + L)) * (50 * ((X : ℝ) * (1 + L) / T)) :=
        mul_le_mul_of_nonneg_right hlog2X hnn50
    _ = 100 * ((X : ℝ) * (1 + L) ^ 2 / T) := by
        field_simp [hTpos.ne']
        ring

/-- Integral-test bound: `∑_n n^{−e} ≤ 1 + 1/(e−1)` for `e > 1`
(the `n=0` term is `0`, the `n=1` term is `1`, and the tail from `n=2`
is bounded by `∫₁^∞ x^{−e}dx = 1/(e−1)`). -/
theorem tsum_rpow_inv173 {e : ℝ} (he : 1 < e) :
    (∑' n : ℕ, (((n : ℝ) ^ e)⁻¹)) ≤ 1 + 1 / (e - 1) := by
  have hsumm : Summable (fun n : ℕ => ((n : ℝ) ^ e)⁻¹) := by
    have h := (Real.summable_one_div_nat_rpow).mpr he
    simpa [one_div] using h
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-e)) (Set.Ici (((1 : ℕ) : ℝ))) := by
    intro x hx y hy hxy
    rw [Set.mem_Ici] at hx hy
    simp only [Nat.cast_one] at hx hy
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by linarith [he])
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-e))
      (Set.Ioi (((1 : ℕ) : ℝ))) :=
    integrableOn_Ioi_rpow_of_lt (by linarith [he]) (by simp)
  have hnonneg : ∀ t ∈ Set.Ioi (((1 : ℕ) : ℝ)), (0 : ℝ) ≤ t ^ (-e) := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    simp only [Nat.cast_one] at ht
    exact Real.rpow_nonneg (by linarith) _
  have hint_le := hanti.tsum_comp_add_le_integral 1 hint hnonneg
  have hintval : (∫ x : ℝ in Set.Ioi (((1 : ℕ) : ℝ)), x ^ (-e)) ≤ 1 / (e - 1) := by
    have hval := integral_Ioi_rpow_of_lt (a := (-e)) (c := (((1 : ℕ) : ℝ)))
      (by linarith [he]) (by simp)
    rw [hval]
    simp only [Nat.cast_one, Real.one_rpow]
    rw [show (-e + 1) = -(e - 1) by ring, neg_div_neg_eq, one_div]
  have hsplit := hsumm.sum_add_tsum_nat_add 2
  have hfin2 : (∑ i ∈ Finset.range 2, (((i : ℝ) ^ e)⁻¹)) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp [Real.zero_rpow (show e ≠ 0 by linarith [he])]
  have hterm : ∀ k : ℕ, (((k + 2 : ℕ) : ℝ) ^ e)⁻¹
      = (((k + 1 + 1 : ℕ) : ℝ)) ^ (-e) := by
    intro k
    have hcast : (((k + 2 : ℕ) : ℝ)) = (((k + 1 + 1 : ℕ) : ℝ)) := by norm_cast
    rw [hcast, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (((k + 1 + 1 : ℕ) : ℝ)))]
  calc (∑' n : ℕ, (((n : ℝ) ^ e)⁻¹))
      = 1 + ∑' k : ℕ, (((k + 2 : ℕ) : ℝ) ^ e)⁻¹ := by
        rw [← hsplit, hfin2]
    _ = 1 + ∑' k : ℕ, (((k + 1 + 1 : ℕ) : ℝ)) ^ (-e) := by
        rw [tsum_congr hterm]
    _ ≤ 1 + 1 / (e - 1) :=
        add_le_add le_rfl (hint_le.trans hintval)

/-- Tail Λ bound: `∑'_{n>2X} Λ(n)·bound163 ≤ 100·X(1+log X)²/T` at
`c = 1+1/log X`. Uses `log n ≤ log X + 2·log X·(n/X)^{1/(2log X)}` and
the integral-test bound at both exponents `c` and `c' = 1+1/(2log X)`. -/
theorem tsum_tail_boundLam173_le {X : ℕ} {T : ℝ} (hX : 3 ≤ X) (hT : 2 ≤ T) :
    (∑' n, (if 2 * X < n
      then boundLam173 X (1 + 1 / Real.log (X : ℝ)) T n else 0))
      ≤ 100 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T) := by
  set L : ℝ := Real.log (X : ℝ) with hLdef
  set c : ℝ := 1 + 1 / L with hcdef
  set c' : ℝ := 1 + 1 / (2 * L) with hc'def
  have hXposR : (0 : ℝ) < (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hTpos : (0 : ℝ) < T := by linarith [hT]
  have hexp28 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
  have hlog1 : (1 : ℝ) ≤ L := by
    rw [hLdef]
    exact (Real.le_log_iff_exp_le hXposR).mpr (by
      have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith [hexp28, h3])
  have hLpos : (0 : ℝ) < L := by linarith [hlog1]
  have hLnn : (0 : ℝ) ≤ L := hLpos.le
  have hc1 : 1 < c := by
    rw [hcdef]
    have h : (0 : ℝ) < 1 / L := by positivity
    linarith
  have hc'1 : 1 < c' := by
    rw [hc'def]
    have h : (0 : ℝ) < 1 / (2 * L) := by positivity
    linarith
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hinvlog2le : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hlog2pos]
    have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    linarith [h2]
  have hNc : (X : ℝ) ^ c = Real.exp 1 * (X : ℝ) := by
    have hNpow : (X : ℝ) ^ ((1 : ℝ) / L) = Real.exp 1 := by
      rw [hLdef, Real.rpow_def_of_pos hXposR, mul_one_div_cancel hLpos.ne']
    rw [hcdef, Real.rpow_add hXposR, Real.rpow_one, hNpow, mul_comm]
  have hXc'le : (X : ℝ) ^ c' ≤ 3 * (X : ℝ) := by
    have hXpow : (X : ℝ) ^ ((1 : ℝ) / (2 * L)) = Real.exp (1 / 2) := by
      rw [Real.rpow_def_of_pos hXposR, ← hLdef]
      congr 1
      field_simp [hLpos.ne']
    have hexp12le : Real.exp (1 / 2 : ℝ) ≤ 3 := by
      refine (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans ?_
      linarith [hexp28]
    rw [hc'def, Real.rpow_add hXposR, Real.rpow_one, hXpow, mul_comm]
    exact mul_le_mul_of_nonneg_right hexp12le hXposR.le
  have hcm1 : 1 / (c - 1) = L := by
    have h : c - 1 = L⁻¹ := by
      rw [hcdef, add_sub_cancel_left, one_div]
    rw [h, one_div, inv_inv]
  have hc'm1 : 1 / (c' - 1) = 2 * L := by
    have h : c' - 1 = (2 * L)⁻¹ := by
      rw [hc'def, add_sub_cancel_left, one_div]
    rw [h, one_div, inv_inv]
  -- Pointwise domination of the tail.
  have hpt : ∀ n : ℕ, (if 2 * X < n then boundLam173 X c T n else 0)
      ≤ (2 / (T * Real.log 2))
        * (L * (((X : ℝ) / (n : ℝ)) ^ c) + 2 * L * (((X : ℝ) / (n : ℝ)) ^ c')) := by
    intro n
    by_cases hn : 2 * X < n
    · rw [ite_eq_left hn]
      have hnposR : (0 : ℝ) < (n : ℝ) := by
        have : (0 : ℕ) < n := by omega
        exact_mod_cast this
      have hΛle : ArithmeticFunction.vonMangoldt n
          ≤ L + 2 * L * (((n : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / (2 * L))) := by
        have h1le : (1 : ℝ) ≤ (n : ℝ) / (X : ℝ) := by
          rw [le_div_iff₀ hXposR]
          have hh : (X : ℝ) ≤ (n : ℝ) := by
            have h : X ≤ n := by omega
            exact_mod_cast h
          simpa using hh
        have hlogeq : Real.log (n : ℝ)
            = L + Real.log ((n : ℝ) / (X : ℝ)) := by
          calc Real.log (n : ℝ)
              = Real.log ((n : ℝ) / (X : ℝ) * (X : ℝ)) := by
                rw [div_mul_cancel₀ _ hXposR.ne']
            _ = Real.log ((n : ℝ) / (X : ℝ)) + Real.log (X : ℝ) :=
                Real.log_mul (div_pos hnposR hXposR).ne' hXposR.ne'
            _ = L + Real.log ((n : ℝ) / (X : ℝ)) := by
                rw [hLdef, add_comm]
        have hlogle : Real.log ((n : ℝ) / (X : ℝ))
            ≤ 2 * L * (((n : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / (2 * L))) := by
          have h := log_le_eps_inv_mul_rpow (x := (n : ℝ) / (X : ℝ))
            (ε := (1 : ℝ) / (2 * L)) h1le (by positivity)
          have hinv : ((1 : ℝ) / (2 * L))⁻¹ = 2 * L := by
            rw [one_div, inv_inv]
          rwa [hinv] at h
        calc ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
              ArithmeticFunction.vonMangoldt_le_log
          _ = L + Real.log ((n : ℝ) / (X : ℝ)) := hlogeq
          _ ≤ L + 2 * L * (((n : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / (2 * L))) := by
              linarith [hlogle]
      have hpow : (((n : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / (2 * L)))
            * (((X : ℝ) / (n : ℝ)) ^ c)
          = ((X : ℝ) / (n : ℝ)) ^ c' := by
        have hypos : (0 : ℝ) < (X : ℝ) / (n : ℝ) := div_pos hXposR hnposR
        have hceq : (-(1 / (2 * L))) + c = c' := by
          rw [hcdef, hc'def]
          field_simp [hLpos.ne']
          ring
        calc (((n : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / (2 * L)))
              * (((X : ℝ) / (n : ℝ)) ^ c)
            = (((X : ℝ) / (n : ℝ)) ^ (-(1 / (2 * L))))
              * (((X : ℝ) / (n : ℝ)) ^ c) := by
              rw [show (n : ℝ) / (X : ℝ) = (((X : ℝ) / (n : ℝ))⁻¹) by rw [inv_div],
                Real.inv_rpow hypos.le, ← Real.rpow_neg hypos.le]
          _ = ((X : ℝ) / (n : ℝ)) ^ c' := by
              have hadd : ((X : ℝ) / (n : ℝ)) ^ (-(1 / (2 * L)))
                    * ((X : ℝ) / (n : ℝ)) ^ c
                  = ((X : ℝ) / (n : ℝ)) ^ ((-(1 / (2 * L))) + c) :=
                (Real.rpow_add hypos _ _).symm
              rw [hadd, hceq]
      have hbeq : boundLam173 X c T n
          = ArithmeticFunction.vonMangoldt n
            * (2 * ((((X : ℝ) / (n : ℝ)) ^ c) / (T * Real.log 2))) := by
        simp only [boundLam173, bound163, ite_eq_right (by omega : n ≠ 0),
          ite_eq_right (show ¬n < X by omega), ite_eq_right (by omega : n ≠ X),
          ite_eq_right (show ¬n ≤ 2 * X by omega)]
      have hfacnn : (0 : ℝ) ≤ 2 * ((((X : ℝ) / (n : ℝ)) ^ c) / (T * Real.log 2)) := by
        positivity
      calc boundLam173 X c T n
          = ArithmeticFunction.vonMangoldt n
              * (2 * ((((X : ℝ) / (n : ℝ)) ^ c) / (T * Real.log 2))) := hbeq
        _ ≤ (L + 2 * L * (((n : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / (2 * L))))
              * (2 * ((((X : ℝ) / (n : ℝ)) ^ c) / (T * Real.log 2))) :=
            mul_le_mul_of_nonneg_right hΛle hfacnn
        _ = (2 / (T * Real.log 2))
              * (L * (((X : ℝ) / (n : ℝ)) ^ c)
                + 2 * L * (((n : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / (2 * L)))
                    * (((X : ℝ) / (n : ℝ)) ^ c)) := by
            field_simp [hTpos.ne', hlog2pos.ne']
        _ = (2 / (T * Real.log 2))
              * (L * (((X : ℝ) / (n : ℝ)) ^ c)
                + 2 * L * (((X : ℝ) / (n : ℝ)) ^ c')) := by
            have hmul : 2 * L * (((n : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / (2 * L)))
                  * (((X : ℝ) / (n : ℝ)) ^ c)
                = 2 * L * (((X : ℝ) / (n : ℝ)) ^ c') := by
              rw [mul_assoc, hpow]
            rw [hmul]
    · rw [ite_eq_right hn]
      have hfacnn : (0 : ℝ) ≤ 2 / (T * Real.log 2) :=
        div_nonneg (by norm_num) (mul_nonneg hTpos.le hlog2pos.le)
      have h1nn : (0 : ℝ) ≤ L * (((X : ℝ) / (n : ℝ)) ^ c) :=
        mul_nonneg hLnn (Real.rpow_nonneg (by positivity) _)
      have h2nn : (0 : ℝ) ≤ 2 * L * (((X : ℝ) / (n : ℝ)) ^ c') :=
        mul_nonneg (mul_nonneg (by norm_num) hLnn)
          (Real.rpow_nonneg (by positivity) _)
      exact mul_nonneg hfacnn (add_nonneg h1nn h2nn)
  -- Summability of the dominating function.
  have hsumm_pow : ∀ e : ℝ, 1 < e →
      Summable (fun n : ℕ => (((X : ℝ) / (n : ℝ)) ^ e)) := by
    intro e he
    have hs : Summable (fun n : ℕ => ((n : ℝ) ^ e)⁻¹) := by
      have h := (Real.summable_one_div_nat_rpow).mpr he
      simpa [one_div] using h
    refine (hs.mul_left ((X : ℝ) ^ e)).congr (fun n => ?_)
    rw [Real.div_rpow hXposR.le (Nat.cast_nonneg n), div_eq_mul_inv]
  have hsumg : Summable (fun n : ℕ => (2 / (T * Real.log 2))
      * (L * (((X : ℝ) / (n : ℝ)) ^ c) + 2 * L * (((X : ℝ) / (n : ℝ)) ^ c'))) := by
    have h := ((hsumm_pow c hc1).mul_left L).add
      ((hsumm_pow c' hc'1).mul_left (2 * L))
    refine (h.mul_left (2 / (T * Real.log 2))).congr (fun n => ?_)
    ring
  have htsum_pow : ∀ e : ℝ, 1 < e →
      (∑' n : ℕ, (((X : ℝ) / (n : ℝ)) ^ e))
        ≤ (X : ℝ) ^ e * (1 + 1 / (e - 1)) := by
    intro e he
    have heq : (∑' n : ℕ, (((X : ℝ) / (n : ℝ)) ^ e))
        = (X : ℝ) ^ e * ∑' n : ℕ, (((n : ℝ) ^ e)⁻¹) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [Real.div_rpow hXposR.le (Nat.cast_nonneg n), div_eq_mul_inv]
    rw [heq]
    exact mul_le_mul_of_nonneg_left (tsum_rpow_inv173 he)
      (Real.rpow_nonneg hXposR.le _)
  have htsum_c : (∑' n : ℕ, (((X : ℝ) / (n : ℝ)) ^ c))
      ≤ 3 * (X : ℝ) * (1 + L) := by
    refine (htsum_pow c hc1).trans ?_
    rw [hcm1, hNc]
    have h1 : Real.exp 1 ≤ 3 := by linarith [hexp28]
    have h2 : Real.exp 1 * (X : ℝ) ≤ 3 * (X : ℝ) :=
      mul_le_mul_of_nonneg_right h1 hXposR.le
    calc Real.exp 1 * (X : ℝ) * (1 + L)
        = (Real.exp 1 * (X : ℝ)) * (1 + L) := by ring
      _ ≤ (3 * (X : ℝ)) * (1 + L) :=
          mul_le_mul_of_nonneg_right h2 (by linarith [hlog1])
      _ = 3 * (X : ℝ) * (1 + L) := by ring
  have htsum_c' : (∑' n : ℕ, (((X : ℝ) / (n : ℝ)) ^ c'))
      ≤ 3 * (X : ℝ) * (1 + 2 * L) := by
    refine (htsum_pow c' hc'1).trans ?_
    rw [hc'm1]
    calc (X : ℝ) ^ c' * (1 + 2 * L)
        ≤ (3 * (X : ℝ)) * (1 + 2 * L) :=
          mul_le_mul_of_nonneg_right hXc'le (by linarith [hLnn])
      _ = 3 * (X : ℝ) * (1 + 2 * L) := by ring
  have htsumg_eq : (∑' n : ℕ, (2 / (T * Real.log 2))
        * (L * (((X : ℝ) / (n : ℝ)) ^ c)
          + 2 * L * (((X : ℝ) / (n : ℝ)) ^ c')))
      = (2 / (T * Real.log 2))
        * (L * (∑' n : ℕ, (((X : ℝ) / (n : ℝ)) ^ c))
          + 2 * L * (∑' n : ℕ, (((X : ℝ) / (n : ℝ)) ^ c'))) := by
    rw [tsum_mul_left,
      ((hsumm_pow c hc1).mul_left L).tsum_add
        ((hsumm_pow c' hc'1).mul_left (2 * L)),
      tsum_mul_left, tsum_mul_left]
  have hfacnn : (0 : ℝ) ≤ 2 / (T * Real.log 2) :=
    div_nonneg (by norm_num) (mul_nonneg hTpos.le hlog2pos.le)
  have hinner : L * (∑' n : ℕ, (((X : ℝ) / (n : ℝ)) ^ c))
        + 2 * L * (∑' n : ℕ, (((X : ℝ) / (n : ℝ)) ^ c'))
      ≤ 24 * (X : ℝ) * L ^ 2 := by
    have h1 : L * (∑' n : ℕ, (((X : ℝ) / (n : ℝ)) ^ c))
        ≤ 6 * (X : ℝ) * L ^ 2 := by
      calc L * (∑' n : ℕ, (((X : ℝ) / (n : ℝ)) ^ c))
          ≤ L * (3 * (X : ℝ) * (1 + L)) :=
            mul_le_mul_of_nonneg_left htsum_c hLnn
        _ ≤ L * (3 * (X : ℝ) * (2 * L)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith [hlog1] : (1 + L) ≤ 2 * L)
                (by positivity : (0 : ℝ) ≤ 3 * (X : ℝ))) hLnn
        _ = 6 * (X : ℝ) * L ^ 2 := by ring
    have h2 : 2 * L * (∑' n : ℕ, (((X : ℝ) / (n : ℝ)) ^ c'))
        ≤ 18 * (X : ℝ) * L ^ 2 := by
      calc 2 * L * (∑' n : ℕ, (((X : ℝ) / (n : ℝ)) ^ c'))
          ≤ 2 * L * (3 * (X : ℝ) * (1 + 2 * L)) :=
            mul_le_mul_of_nonneg_left htsum_c' (by linarith [hLnn])
        _ ≤ 2 * L * (3 * (X : ℝ) * (3 * L)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith [hlog1] : (1 + 2 * L) ≤ 3 * L)
                (by positivity : (0 : ℝ) ≤ 3 * (X : ℝ))) (by linarith [hLnn])
        _ = 18 * (X : ℝ) * L ^ 2 := by ring
    refine (add_le_add h1 h2).trans_eq (by ring)
  have hfacle : 2 / (T * Real.log 2) ≤ 4 / T := by
    have heq : 2 / (T * Real.log 2) = (2 / T) * (Real.log 2)⁻¹ := by
      field_simp [hTpos.ne', hlog2pos.ne']
    rw [heq]
    calc (2 / T) * (Real.log 2)⁻¹ ≤ (2 / T) * 2 :=
          mul_le_mul_of_nonneg_left hinvlog2le (by positivity)
      _ = 4 / T := by field_simp [hTpos.ne']; norm_num
  have htail_le := (summable_tail_boundLam173 hX hc1 hTpos).tsum_le_tsum
    hpt hsumg
  refine htail_le.trans ?_
  rw [htsumg_eq]
  calc (2 / (T * Real.log 2))
        * (L * (∑' n : ℕ, (((X : ℝ) / (n : ℝ)) ^ c))
          + 2 * L * (∑' n : ℕ, (((X : ℝ) / (n : ℝ)) ^ c')))
      ≤ (4 / T) * (24 * (X : ℝ) * L ^ 2) := by
        refine mul_le_mul hfacle hinner ?_ ?_
        · exact add_nonneg (mul_nonneg hLnn (by
            exact tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)))
            (mul_nonneg (by linarith [hLnn]) (by
            exact tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)))
        · exact div_nonneg (by norm_num) hTpos.le
    _ ≤ 100 * ((X : ℝ) * (1 + L) ^ 2 / T) := by
        have hsq : L ^ 2 ≤ (1 + L) ^ 2 := by
          apply pow_le_pow_left₀ hLnn (by linarith [hlog1])
        have hfrac : (X : ℝ) * L ^ 2 / T ≤ (X : ℝ) * (1 + L) ^ 2 / T := by
          apply div_le_div_of_nonneg_right _ hTpos.le
          exact mul_le_mul_of_nonneg_left hsq hXposR.le
        have heq : (4 / T) * (24 * (X : ℝ) * L ^ 2)
            = 96 * ((X : ℝ) * L ^ 2 / T) := by
          field_simp [hTpos.ne']
          ring
        rw [heq]
        calc 96 * ((X : ℝ) * L ^ 2 / T)
            ≤ 96 * ((X : ℝ) * (1 + L) ^ 2 / T) :=
              mul_le_mul_of_nonneg_left hfrac (by norm_num)
          _ ≤ 100 * ((X : ℝ) * (1 + L) ^ 2 / T) :=
              mul_le_mul_of_nonneg_right (by norm_num)
                (div_nonneg (mul_nonneg hXposR.le
                  (pow_nonneg (by linarith [hlog1]) 2)) hTpos.le)

/-- **Total Λ kernel bound:** `∑' Λ(n)·bound163 ≤ 200·X(1+log X)²/T`
at `c = 1+1/log X` (finite part `sum_boundLam173_fin_le` plus tail
`tsum_tail_boundLam173_le`). -/
theorem tsum_boundLam173_le {X : ℕ} {T : ℝ} (hX : 3 ≤ X) (hT : 2 ≤ T) :
    (∑' n, boundLam173 X (1 + 1 / Real.log (X : ℝ)) T n)
      ≤ 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T) := by
  set L : ℝ := Real.log (X : ℝ) with hLdef
  set c : ℝ := 1 + 1 / L with hcdef
  have hXposR : (0 : ℝ) < (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hTpos : (0 : ℝ) < T := by linarith [hT]
  have hLpos : (0 : ℝ) < L := by
    rw [hLdef]
    apply Real.log_pos
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hc1 : 1 < c := by
    rw [hcdef]
    have h : (0 : ℝ) < 1 / L := by positivity
    linarith
  have hfin_summable : Summable (fun n : ℕ =>
      if n ≤ 2 * X then boundLam173 X c T n else 0) := by
    apply summable_of_ne_finset_zero (s := Finset.Icc 0 (2 * X))
    intro n hn
    rw [ite_eq_right]
    simp only [Finset.mem_Icc] at hn
    omega
  have htail_summable :
      Summable (fun n : ℕ => if 2 * X < n then boundLam173 X c T n else 0) :=
    summable_tail_boundLam173 hX hc1 hTpos
  have heq : boundLam173 X c T
      = (fun n : ℕ => (if n ≤ 2 * X then boundLam173 X c T n else 0)
        + (if 2 * X < n then boundLam173 X c T n else 0)) := by
    funext n
    by_cases h : n ≤ 2 * X
    · simp [h, show ¬2 * X < n by omega]
    · simp [h, show 2 * X < n by omega]
  have hfin_tsum : (∑' n, (if n ≤ 2 * X then boundLam173 X c T n else 0))
      = ∑ n ∈ Finset.Icc 0 (2 * X), boundLam173 X c T n := by
    rw [tsum_eq_sum]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mem_Icc] at hn
      rw [ite_eq_left hn.2]
    · intro n hn
      rw [ite_eq_right]
      simp only [Finset.mem_Icc] at hn
      omega
  have hfin_le : (∑' n, (if n ≤ 2 * X then boundLam173 X c T n else 0))
      ≤ 100 * ((X : ℝ) * (1 + L) ^ 2 / T) := by
    rw [hfin_tsum]
    have h := sum_boundLam173_fin_le hX hT
    rw [← hcdef, ← hLdef] at h
    exact h
  have htail_le : (∑' n, (if 2 * X < n then boundLam173 X c T n else 0))
      ≤ 100 * ((X : ℝ) * (1 + L) ^ 2 / T) := by
    have h := tsum_tail_boundLam173_le hX hT
    rw [← hcdef, ← hLdef] at h
    exact h
  calc (∑' n, boundLam173 X c T n)
      = ∑' n, ((if n ≤ 2 * X then boundLam173 X c T n else 0)
          + (if 2 * X < n then boundLam173 X c T n else 0)) :=
        tsum_congr (fun n => congrFun heq n)
    _ = (∑' n, (if n ≤ 2 * X then boundLam173 X c T n else 0))
        + (∑' n, (if 2 * X < n then boundLam173 X c T n else 0)) :=
        hfin_summable.tsum_add htail_summable
    _ ≤ 100 * ((X : ℝ) * (1 + L) ^ 2 / T)
        + 100 * ((X : ℝ) * (1 + L) ^ 2 / T) :=
        add_le_add hfin_le htail_le
    _ = 200 * ((X : ℝ) * (1 + L) ^ 2 / T) := by ring

/-! ## The β=5/8 contour obstruction -/

/-- **Upper bound for the Phase 158 width:** for `Cd2 ≥ 1`, `T ≥ 0`,
`delta159 Cd2 T ≤ 1/(1536·log(T+2)·(T+3)^{5/8})`, since
`D159 Cd2 T ≥ (T+3)^{5/32}` (so `(D159)^4 ≥ (T+3)^{5/8}`). -/
theorem delta159_le173 {Cd2 T : ℝ} (hCd2 : 1 ≤ Cd2) (hT : 0 ≤ T) :
    delta159 Cd2 T
      ≤ 1 / (1536 * Real.log (T + 2) * (T + 3) ^ ((5 : ℝ) / 8)) := by
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd2
  have htabs : |T| = T := abs_of_nonneg hT
  have hT3pos : (0 : ℝ) < T + 3 := by linarith
  have hlognn : (0 : ℝ) ≤ Real.log (T + 3) :=
    Real.log_nonneg (by linarith)
  have hfact1 : (1 : ℝ) ≤ 4 + Real.log (T + 3) := by linarith [hlognn]
  have hDge : (T + 3) ^ ((5 : ℝ) / 32) ≤ D159 Cd2 T := by
    rw [D159, htabs]
    have hstep : (T + 3) ^ ((5 : ℝ) / 32) * 1
        ≤ (T + 3) ^ ((5 : ℝ) / 32) * (4 + Real.log (T + 3)) :=
      mul_le_mul_of_nonneg_left hfact1 (Real.rpow_nonneg hT3pos.le _)
    have h := mul_le_mul hCd2 hstep (by positivity)
      (le_trans zero_le_one hCd2)
    simpa using h
  have hpow4 : ((T + 3) ^ ((5 : ℝ) / 32)) ^ 4 = (T + 3) ^ ((5 : ℝ) / 8) := by
    rw [← Real.rpow_natCast ((T + 3) ^ ((5 : ℝ) / 32)) 4,
      ← Real.rpow_mul hT3pos.le]
    congr 1
    push_cast
    norm_num
  have hD4ge : (T + 3) ^ ((5 : ℝ) / 8) ≤ (D159 Cd2 T) ^ 4 := by
    rw [← hpow4]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hT3pos.le _) hDge 4
  have hlogpos : (0 : ℝ) < Real.log (T + 2) :=
    Real.log_pos (by linarith)
  have hDenpos : (0 : ℝ) < 1536 * Real.log (T + 2) * (T + 3) ^ ((5 : ℝ) / 8) :=
    mul_pos (mul_pos (by norm_num) hlogpos) (Real.rpow_pos_of_pos hT3pos _)
  have hDenle : 1536 * Real.log (T + 2) * (T + 3) ^ ((5 : ℝ) / 8)
      ≤ 1536 * Real.log (T + 2) * (D159 Cd2 T) ^ 4 :=
    mul_le_mul_of_nonneg_left hD4ge (mul_nonneg (by norm_num) hlogpos.le)
  rw [delta159, width159, htabs]
  exact one_div_le_one_div_of_le hDenpos hDenle

/-- **Closed-form Λ contour error at the β=5/8 width:** the proved
Λ-Perron term `200·X(1+log X)²/T` (`tsum_boundLam173_le`) plus the
Phase 159-shape vertical/horizontal terms at `σ₀ = 1 − delta159 Cd2 T`
(with unit log-derivative bound factor). -/
noncomputable def psiContourErr173 (Cd2 : ℝ) (X : ℕ) (T : ℝ) : ℝ :=
  200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T
    + (2 * Real.pi)⁻¹ * ((2 * T)
        * (((X : ℝ) ^ (1 - delta159 Cd2 T)) / (1 - delta159 Cd2 T))
        + 4 * (Real.exp 1 * (X : ℝ) / T))

/-- The Perron term of `psiContourErr173` is nonnegative. -/
theorem psiContourPerron173_nonneg {X : ℕ} {T : ℝ} (hT : 0 < T) :
    (0 : ℝ) ≤ 200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg X))
    (sq_nonneg _)) hT.le

/-- The vertical+horizontal part of `psiContourErr173` is nonnegative
for `Cd2 ≥ 1`, `T ≥ 2` (using `delta159 ≤ 1/4`). -/
theorem psiContourVert173_nonneg {Cd2 : ℝ} (hCd2 : 1 ≤ Cd2) {X : ℕ} {T : ℝ}
    (hT : 2 ≤ T) :
    (0 : ℝ) ≤ (2 * Real.pi)⁻¹ * ((2 * T)
        * (((X : ℝ) ^ (1 - delta159 Cd2 T)) / (1 - delta159 Cd2 T))
        + 4 * (Real.exp 1 * (X : ℝ) / T)) := by
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd2
  have hδle : delta159 Cd2 T ≤ 1 / 4 := delta159_le_quarter hCd2 hT
  have h1δ : (0 : ℝ) < 1 - delta159 Cd2 T := by linarith [hδle]
  have hTpos : (0 : ℝ) < T := by linarith [hT]
  apply mul_nonneg (by positivity)
  apply add_nonneg
  · apply mul_nonneg (by linarith [hTpos.le])
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _) h1δ.le
  · apply mul_nonneg (by norm_num)
    exact div_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg X)) hTpos.le

/-- **Contour obstruction at β=5/8 (route-bound, proved):** for every
`Cd2 ≥ 1` there is `c > 0` such that for all large `X` and **every**
`T ≥ 2`, `psiContourErr173 Cd2 X T ≥ c·X·(log X)^{2/5}`. The Perron
term is too big for small `T` (`X(logX)²/T` with `T ≤ (logX)^{8/5}`),
and the vertical term is too big for large `T` (`δ(T)·log X ≤ 1` forces
`X^{1−δ(T)} ≥ X/3`, so the vertical term is `≥ c·T·X`). Hence this
contour expression at the proved width cannot yield
`|ψ(X) − X| ≲ X/(logX)²`. This is **not** a disproof of the ψ-rate. -/
theorem psiContourErr173_lower173 {Cd2 : ℝ} (hCd2 : 1 ≤ Cd2) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ T : ℝ, 2 ≤ T →
      c * (X : ℝ) * (Real.log (X : ℝ)) ^ ((2 : ℝ) / 5)
        ≤ psiContourErr173 Cd2 X T := by
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd2
  have hexp28 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
  have hcpos : (0 : ℝ) < (2 * Real.pi)⁻¹ * (2 / 3) := by positivity
  have hc200 : (2 * Real.pi)⁻¹ * (2 / 3) ≤ 200 := by
    have h1 : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.pi_gt_three])
    nlinarith [h1]
  have hlogtend : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp
    (hlogtend.eventually_ge_atTop (8 : ℝ))
  refine ⟨(2 * Real.pi)⁻¹ * (2 / 3), hcpos, max X0 3, fun X hX T hT => ?_⟩
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hL8 : (8 : ℝ) ≤ Real.log (X : ℝ) :=
    hX0 X (le_trans (le_max_left _ _) hX)
  set L : ℝ := Real.log (X : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := by linarith [hL8]
  have hLpos : (0 : ℝ) < L := by linarith [hL8]
  have hLnn : (0 : ℝ) ≤ L := hLpos.le
  have hXposR : (0 : ℝ) < (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    linarith
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := hXposR.le
  have hTpos : (0 : ℝ) < T := by linarith [hT]
  set δ : ℝ := delta159 Cd2 T with hδdef
  have hδle : δ ≤ 1 / 4 := delta159_le_quarter hCd2 hT
  have hδpos : (0 : ℝ) < δ := width159_pos hCd2pos
  have h1δpos : (0 : ℝ) < 1 - δ := by linarith [hδle]
  have hPnn := psiContourPerron173_nonneg (X := X) hTpos
  have hVnn := psiContourVert173_nonneg hCd2 (X := X) hT
  rw [psiContourErr173]
  by_cases hTsmall : T ≤ L ^ ((8 : ℝ) / 5)
  · -- Small `T`: the Perron term alone is `≥ c·X·(log X)^{2/5}`.
    have hL52 : L ^ ((2 : ℝ) / 5) ≤ (1 + L) ^ 2 / T := by
      have hL85pos : (0 : ℝ) < L ^ ((8 : ℝ) / 5) :=
        Real.rpow_pos_of_pos hLpos _
      have hsq : L ^ 2 ≤ (1 + L) ^ 2 :=
        pow_le_pow_left₀ hLnn (by linarith [hL1]) 2
      have heq : L ^ ((2 : ℝ) / 5) * L ^ ((8 : ℝ) / 5) = L ^ 2 := by
        rw [← Real.rpow_add hLpos,
          show (2 : ℝ) / 5 + 8 / 5 = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      have heq2 : L ^ ((2 : ℝ) / 5) = L ^ 2 / L ^ ((8 : ℝ) / 5) := by
        rw [eq_div_iff hL85pos.ne']
        exact heq
      calc L ^ ((2 : ℝ) / 5) = L ^ 2 / L ^ ((8 : ℝ) / 5) := heq2
        _ ≤ (1 + L) ^ 2 / L ^ ((8 : ℝ) / 5) :=
            div_le_div_of_nonneg_right hsq hL85pos.le
        _ ≤ (1 + L) ^ 2 / T :=
            div_le_div_of_nonneg_left (sq_nonneg _) hTpos hTsmall
    have hkey : ((2 * Real.pi)⁻¹ * (2 / 3)) * L ^ ((2 : ℝ) / 5)
        ≤ 200 * (1 + L) ^ 2 / T := by
      calc ((2 * Real.pi)⁻¹ * (2 / 3)) * L ^ ((2 : ℝ) / 5)
          ≤ 200 * L ^ ((2 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_right hc200 (Real.rpow_nonneg hLnn _)
        _ ≤ 200 * ((1 + L) ^ 2 / T) :=
            mul_le_mul_of_nonneg_left hL52 (by norm_num)
        _ = 200 * (1 + L) ^ 2 / T := by rw [mul_div_assoc]
    have hP : ((2 * Real.pi)⁻¹ * (2 / 3)) * (X : ℝ) * L ^ ((2 : ℝ) / 5)
        ≤ 200 * (X : ℝ) * (1 + L) ^ 2 / T := by
      calc ((2 * Real.pi)⁻¹ * (2 / 3)) * (X : ℝ) * L ^ ((2 : ℝ) / 5)
          = (((2 * Real.pi)⁻¹ * (2 / 3)) * L ^ ((2 : ℝ) / 5)) * (X : ℝ) := by ring
        _ ≤ (200 * (1 + L) ^ 2 / T) * (X : ℝ) :=
            mul_le_mul_of_nonneg_right hkey hXnn
        _ = 200 * (X : ℝ) * (1 + L) ^ 2 / T := by
            rw [div_mul_eq_mul_div]
            congr 1
            ring
    have hVnn' : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ * ((2 * T)
        * (((X : ℝ) ^ (1 - δ)) / (1 - δ)) + 4 * (Real.exp 1 * (X : ℝ) / T)) :=
      hVnn
    linarith [hP, hVnn']
  · -- Large `T`: `δ·L ≤ 1`, so the vertical term is `≥ c·X·(log X)^{8/5}`.
    have hTlarge : L ^ ((8 : ℝ) / 5) ≤ T := le_of_not_ge hTsmall
    have hδL : δ * L ≤ 1 := by
      have hδupper : δ ≤ 1 / (T ^ ((5 : ℝ) / 8)) := by
        have hlogTp : (1 : ℝ) ≤ Real.log (T + 2) := by
          rw [Real.le_log_iff_exp_le (by linarith [hTpos])]
          linarith [hexp28, hT]
        have hrpowge : T ^ ((5 : ℝ) / 8) ≤ (T + 3) ^ ((5 : ℝ) / 8) :=
          Real.rpow_le_rpow hTpos.le (by linarith) (by norm_num)
        have hDen : T ^ ((5 : ℝ) / 8)
            ≤ 1536 * Real.log (T + 2) * (T + 3) ^ ((5 : ℝ) / 8) := by
          calc T ^ ((5 : ℝ) / 8) = 1 * (1 * T ^ ((5 : ℝ) / 8)) := by ring
            _ ≤ 1536 * (Real.log (T + 2) * (T + 3) ^ ((5 : ℝ) / 8)) :=
                mul_le_mul (by norm_num)
                  (mul_le_mul hlogTp hrpowge (Real.rpow_nonneg hTpos.le _)
                    (zero_le_one.trans hlogTp)) (by positivity) (by norm_num)
            _ = 1536 * Real.log (T + 2) * (T + 3) ^ ((5 : ℝ) / 8) := by ring
        refine (delta159_le173 hCd2 hTpos.le).trans ?_
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hTpos _) hDen
      have hLT : L ≤ T ^ ((5 : ℝ) / 8) := by
        have heq : (L ^ ((8 : ℝ) / 5)) ^ ((5 : ℝ) / 8) = L := by
          rw [← Real.rpow_mul hLnn,
            show (8 : ℝ) / 5 * (5 / 8) = 1 by norm_num, Real.rpow_one]
        rw [← heq]
        exact Real.rpow_le_rpow (Real.rpow_nonneg hLnn _) hTlarge (by norm_num)
      have h1 : δ * L ≤ (1 / (T ^ ((5 : ℝ) / 8))) * L :=
        mul_le_mul_of_nonneg_right hδupper hLnn
      refine h1.trans ?_
      have heq : (T ^ ((5 : ℝ) / 8))⁻¹ * L = L / (T ^ ((5 : ℝ) / 8)) := by
        rw [div_eq_mul_inv L (T ^ ((5 : ℝ) / 8))]
        exact mul_comm _ _
      rw [one_div, heq, div_le_one (Real.rpow_pos_of_pos hTpos _)]
      exact hLT
    have hXpow : (X : ℝ) / 3 ≤ (X : ℝ) ^ (1 - δ) := by
      have hXδle : (X : ℝ) ^ δ ≤ 3 := by
        have h : (X : ℝ) ^ δ = Real.exp (L * δ) := by
          rw [Real.rpow_def_of_pos hXposR, hLdef]
        rw [h]
        have hLδ : L * δ ≤ 1 := by rw [mul_comm]; exact hδL
        refine (Real.exp_le_exp.mpr hLδ).trans ?_
        linarith [hexp28]
      have heq : (X : ℝ) ^ (1 - δ) = (X : ℝ) / (X : ℝ) ^ δ := by
        rw [Real.rpow_sub hXposR, Real.rpow_one]
      rw [heq]
      exact div_le_div_of_nonneg_left hXnn
        (Real.rpow_pos_of_pos hXposR _) hXδle
    have hVge : ((2 * Real.pi)⁻¹ * (2 / 3)) * (X : ℝ) * L ^ ((2 : ℝ) / 5)
        ≤ (2 * Real.pi)⁻¹ * ((2 * T)
          * (((X : ℝ) ^ (1 - δ)) / (1 - δ))
          + 4 * (Real.exp 1 * (X : ℝ) / T)) := by
      have hhoriznn : (0 : ℝ) ≤ 4 * (Real.exp 1 * (X : ℝ) / T) :=
        mul_nonneg (by norm_num)
          (div_nonneg (mul_nonneg (Real.exp_pos 1).le hXnn) hTpos.le)
      have hdivge : (X : ℝ) ^ (1 - δ) ≤ ((X : ℝ) ^ (1 - δ)) / (1 - δ) := by
        rw [le_div_iff₀ h1δpos]
        have h1 : (1 - δ) ≤ 1 := by linarith [hδpos]
        calc (X : ℝ) ^ (1 - δ) * (1 - δ)
            ≤ (X : ℝ) ^ (1 - δ) * 1 :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hXnn _)
          _ = (X : ℝ) ^ (1 - δ) := mul_one _
      have hstep1 : (X : ℝ) / 3 ≤ ((X : ℝ) ^ (1 - δ)) / (1 - δ) :=
        hXpow.trans hdivge
      have hstep2 : 2 * T * ((X : ℝ) / 3)
          ≤ 2 * T * (((X : ℝ) ^ (1 - δ)) / (1 - δ)) :=
        mul_le_mul_of_nonneg_left hstep1 (by linarith [hTpos.le])
      have hstep3 : (2 * Real.pi)⁻¹ * (2 * T * ((X : ℝ) / 3))
          ≤ (2 * Real.pi)⁻¹ * (2 * T
            * (((X : ℝ) ^ (1 - δ)) / (1 - δ))
            + 4 * (Real.exp 1 * (X : ℝ) / T)) := by
        have h := mul_le_mul_of_nonneg_left hstep2
          (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
        refine h.trans ?_
        have h2 : 2 * T * (((X : ℝ) ^ (1 - δ)) / (1 - δ))
            ≤ 2 * T * (((X : ℝ) ^ (1 - δ)) / (1 - δ))
              + 4 * (Real.exp 1 * (X : ℝ) / T) :=
          le_add_of_nonneg_right hhoriznn
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have h85ge : L ^ ((2 : ℝ) / 5) ≤ L ^ ((8 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      calc ((2 * Real.pi)⁻¹ * (2 / 3)) * (X : ℝ) * L ^ ((2 : ℝ) / 5)
          ≤ ((2 * Real.pi)⁻¹ * (2 / 3)) * (X : ℝ) * L ^ ((8 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_left h85ge (by positivity)
        _ ≤ ((2 * Real.pi)⁻¹ * (2 / 3)) * (X : ℝ) * T :=
            mul_le_mul_of_nonneg_left hTlarge (by positivity)
        _ = (2 * Real.pi)⁻¹ * (2 * T * ((X : ℝ) / 3)) := by ring
        _ ≤ (2 * Real.pi)⁻¹ * (2 * T
            * (((X : ℝ) ^ (1 - δ)) / (1 - δ))
            + 4 * (Real.exp 1 * (X : ℝ) / T)) := hstep3
    linarith [hVge, hPnn]

/-! ## μ-transfer identity and crude Stirling bounds -/

noncomputable def logSum173 (y : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, Real.log (m : ℝ)

theorem lam_eq_sum_log_mul_mu173 (n : ℕ) :
    ArithmeticFunction.vonMangoldt n
      = ∑ d ∈ n.divisors, Real.log (d : ℝ) * muReal (n / d) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ArithmeticFunction.vonMangoldt_apply, not_isPrimePow_zero]
  have h := ArithmeticFunction.log_mul_moebius_eq_vonMangoldt
  rw [← h, ArithmeticFunction.mul_apply]
  have hmu : ∀ m : ℕ, (ArithmeticFunction.moebius m : ℝ) = muReal m := fun m => rfl
  simp only [ArithmeticFunction.log_apply, hmu]
  have hdiv : ∀ x ∈ n.divisorsAntidiagonal, n / x.1 = x.2 := by
    intro x hx
    have hx' : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hx1 : 0 < x.1 := by
      rcases Nat.eq_zero_or_pos x.1 with h0 | h
      · rw [h0, zero_mul] at hx'
        exact absurd hx'.symm hn
      · exact h
    rw [← hx', Nat.mul_div_right _ hx1]
  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
  · intro x hx
    exact Nat.mem_divisors.mpr ⟨⟨x.2, (Nat.mem_divisorsAntidiagonal.mp hx).1.symm⟩, hn⟩
  · intro x hx y hy hxy
    have h1 : x.1 = y.1 := hxy
    have h2 : x.2 = y.2 := by
      rw [← hdiv x hx, ← hdiv y hy, h1]
    exact Prod.ext h1 h2
  · intro d hd
    exact ⟨(d, n / d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), hn⟩, rfl⟩
  · intro x hx
    exact congrArg (fun r => Real.log (x.1 : ℝ) * muReal r) (hdiv x hx).symm

theorem psiNat173_eq_sum_mu173 {X : ℕ} :
    psiNat173 X = ∑ e ∈ Finset.Icc 1 X,
      muReal e * logSum173 ((X : ℝ) / (e : ℝ)) := by
  classical
  have hfloor : ∀ e ∈ Finset.Icc 1 X,
      Finset.Icc 1 ⌊(X : ℝ) / (e : ℝ)⌋₊ = (Finset.Icc 1 X).filter (fun d => e * d ≤ X) := by
    intro e he
    rw [Finset.mem_Icc] at he
    have he0 : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he.1
    have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
    ext d
    simp only [Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨hd1, hd2⟩
      have hdR : (d : ℝ) ≤ (X : ℝ) / (e : ℝ) :=
        (by exact_mod_cast hd2 : (d : ℝ) ≤ ((⌊(X : ℝ) / (e : ℝ)⌋₊ : ℝ))).trans
          (Nat.floor_le (div_nonneg hXnn he0.le))
      have hdeR : (d : ℝ) * (e : ℝ) ≤ (X : ℝ) := by
        rwa [le_div_iff₀ he0] at hdR
      have hde : e * d ≤ X := by
        have hcast : ((e * d : ℕ) : ℝ) ≤ ((X : ℕ) : ℝ) := by
          push_cast
          rw [mul_comm]
          exact hdeR
        exact_mod_cast hcast
      have hdX : d ≤ X := by
        by_contra h
        rw [not_le] at h
        have h1 : (X : ℝ) < (d : ℝ) := by exact_mod_cast h
        have h2 : (d : ℝ) ≤ (X : ℝ) / (e : ℝ) :=
          (by exact_mod_cast hd2 : (d : ℝ) ≤ ((⌊(X : ℝ) / (e : ℝ)⌋₊ : ℝ))).trans
            (Nat.floor_le (div_nonneg hXnn he0.le))
        have h3 : (X : ℝ) / (e : ℝ) ≤ (X : ℝ) / 1 :=
          div_le_div_of_nonneg_left hXnn (by norm_num) (by exact_mod_cast he.1)
        linarith [h1, h2, h3]
      exact ⟨⟨hd1, hdX⟩, hde⟩
    · rintro ⟨⟨hd1, hdX⟩, hde⟩
      refine ⟨hd1, Nat.le_floor ?_⟩
      rw [le_div_iff₀ he0, mul_comm]
      have hcast : ((e * d : ℕ) : ℝ) ≤ ((X : ℕ) : ℝ) := by
        exact_mod_cast hde
      push_cast at hcast
      exact hcast
  have hinner : ∀ e ∈ Finset.Icc 1 X,
      muReal e * logSum173 ((X : ℝ) / (e : ℝ))
        = ∑ d ∈ Finset.Icc 1 X,
            (if e * d ≤ X then Real.log (d : ℝ) * muReal e else 0) := by
    intro e he
    rw [logSum173, hfloor e he, Finset.mul_sum, ← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    exact mul_comm _ _
  have hpair : ∀ n ∈ Finset.Icc 1 X,
      (∑ d ∈ n.divisors, Real.log (d : ℝ) * muReal (n / d))
        = ∑ p ∈ ((Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter (fun p => p.1 * p.2 ≤ X)).filter
              (fun p => p.1 * p.2 = n),
            Real.log (p.1 : ℝ) * muReal p.2 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn0 : 0 < n := hn.1
    refine Finset.sum_bij (fun d _ => (d, n / d)) ?_ ?_ ?_ ?_
    · intro d hd
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hdn : d ≤ n := Nat.le_of_dvd hn0 hdvd
      have hnd1 : 1 ≤ n / d := Nat.div_pos hdn hd1
      have hprod : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨⟨⟨hd1, le_trans hdn hn.2⟩, ⟨hnd1, le_trans (Nat.div_le_self n d) hn.2⟩⟩, by rw [hprod]; exact hn.2⟩, hprod⟩
    · intro a _ b _ hab
      exact congrArg Prod.fst hab
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hpP, heq⟩ := hp
      rw [Finset.mem_filter] at hpP
      obtain ⟨hpProd, -⟩ := hpP
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hpProd
      have hp10 : 0 < p.1 := hpProd.1.1
      have heq' : p.1 * p.2 = n := heq
      have hdvd : p.1 ∣ n := ⟨p.2, heq'.symm⟩
      have h2 : n / p.1 = p.2 := by
        rw [← heq', Nat.mul_div_right _ hp10]
      exact ⟨p.1, Nat.mem_divisors.mpr ⟨hdvd, hn0.ne'⟩, Prod.ext rfl h2⟩
    · intro d _
      rfl
  have hmaps : ∀ p ∈ (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter (fun p => p.1 * p.2 ≤ X),
      p.1 * p.2 ∈ Finset.Icc 1 X := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨h1, -⟩, ⟨h2, -⟩⟩, h3⟩ := hp
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos h1 h2, h3⟩
  calc psiNat173 X
      = ∑ n ∈ Finset.Icc 1 X,
          (∑ d ∈ n.divisors, Real.log (d : ℝ) * muReal (n / d)) := by
        rw [psiNat173]
        exact Finset.sum_congr rfl (fun n _ => lam_eq_sum_log_mul_mu173 n)
    _ = ∑ n ∈ Finset.Icc 1 X,
          ∑ p ∈ ((Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter (fun p => p.1 * p.2 ≤ X)).filter
            (fun p => p.1 * p.2 = n),
            Real.log (p.1 : ℝ) * muReal p.2 :=
        Finset.sum_congr rfl hpair
    _ = ∑ p ∈ (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter (fun p => p.1 * p.2 ≤ X),
          Real.log (p.1 : ℝ) * muReal p.2 := by
        exact Finset.sum_fiberwise_of_maps_to (s := (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
            (fun p => p.1 * p.2 ≤ X)) (t := Finset.Icc 1 X)
            (g := fun p => p.1 * p.2) (f := fun p => Real.log (p.1 : ℝ) * muReal p.2) hmaps
    _ = ∑ e ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X,
          (if e * d ≤ X then Real.log (d : ℝ) * muReal e else 0) := by
        rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        apply Finset.sum_congr rfl
        intro d _
        rw [mul_comm d e]
    _ = ∑ e ∈ Finset.Icc 1 X, muReal e * logSum173 ((X : ℝ) / (e : ℝ)) :=
        Finset.sum_congr rfl (fun e he => (hinner e he).symm)

end ProofGen.Erdos479
