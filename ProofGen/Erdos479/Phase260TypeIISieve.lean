module

public import ProofGen.Erdos479.Phase259TypeIRemoval
public import ProofGen.Erdos479.Phase238VaughanTaoForm

/-!
# Erdős Problem 479: Phase 260 — the sharpened Type-II L² sieve and the exact log³ gap

## Plan source and context

`research/wave16/WALL_bv_R2.md`, item M12 (companion to the M11 Type-I removal already
landed in `ProofGen/Erdos479/Phase259TypeIRemoval.lean`).  The Type-II level sum
`TypeIILevelSum183 C` (`Phase259TypeIRemoval.lean`) is the open BV-strength input; the
L² route to it has no slack (`typeIIPieceL2AtOne249_iff_psiMeanSq`), so the exact
sieve floor matters for calibration.

## What is proved here

1. **§1** the coefficient mass at the consumed parameters: at `u = v = 1` the Type-II
   piece is `Λ − log` (`vaughanTypeII_one_one249`), so `‖II(1,1) n‖ ≤ log n`
   (`abs_vaughanTypeII_one_one_le_log260`) and
   `∑_{n≤X}‖II(1,1) n‖² ≤ X log²X` (`sum_sq_vaughanTypeII_one_one_sharp260`), hence
   the planned `≤ 4X log²X` (`sum_sq_vaughanTypeII_one_one_le260`).  The in-tree
   `sum_sq_vaughanTypeII_le249` gives only `2X(X+1)log²X` for general `u v`.
2. **§2** the sharp-sieve weighted mean square
   `primMeanSq166 Q X II(1,1) ≤ 8(X+Q²)X log²X`
   (`primMeanSq166_vaughanTypeII_one_one_sharp260`), hence the planned
   `≤ 32(X+Q²)X log²X` (`primMeanSq166_vaughanTypeII_one_one_le260`); the in-tree
   `primMeanSq166_vaughanTypeII_le249` is `16(X+Q²)X(X+1)log²X`.
3. **§3** the L¹ sieve floor `∑_ℓ ℓ⁻¹ A_II(ℓ)/(ℓ−1) ≤ 8X logX`
   (`typeIILevelSum_le_sieve260`) with no level-sum input.
4. **§4** the exact log³ gap: `8X logX = 8 log³X · (X/log²X)`
   (`LogCubedGap260`), i.e. the sieve floor is the target `X/log²X` times `8 log³X`.

## Honest status

`TypeIILevelSum183` stays named/open: §3 is an unconditional upper bound of size
`X logX`, a factor `8 log³X` above the target `X/log²X`, so it does not prove it.
Erdős 479 remains OPEN.  No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The coefficient mass at `u = v = 1` -/

/-- **Pointwise at the consumed parameters (Phase 260):** `‖II(1,1) n‖ ≤ log n`,
because `II(1,1) = Λ − log` (`vaughanTypeII_one_one249`), `0 ≤ Λ n` and `Λ n ≤ log n`. -/
theorem abs_vaughanTypeII_one_one_le_log260 (n : ℕ) :
    ‖vaughanTypeII 1 1 n‖ ≤ Real.log n := by
  rw [vaughanTypeII_one_one249, ArithmeticFunction.log_apply, Real.norm_eq_abs]
  have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  have h2 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_of_nonpos (by linarith : ArithmeticFunction.vonMangoldt n - Real.log (n : ℝ) ≤ 0)]
  linarith

/-- **Sharp coefficient mass at the consumed parameters (Phase 260):**
`∑_{n≤X}‖II(1,1) n‖² ≤ X log²X` (`‖II(1,1) n‖ ≤ log n ≤ log X` and `#Icc 1 X = X`). -/
theorem sum_sq_vaughanTypeII_one_one_sharp260 (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, ‖vaughanTypeII 1 1 n‖ ^ 2
      ≤ (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  have hterm : ∀ n ∈ Finset.Icc 1 X, ‖vaughanTypeII 1 1 n‖ ^ 2
      ≤ (Real.log (X : ℝ)) ^ 2 := by
    intro n hn
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnX' : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnX
    have hb : ‖vaughanTypeII 1 1 n‖ ≤ Real.log (X : ℝ) :=
      (abs_vaughanTypeII_one_one_le_log260 n).trans (Real.log_le_log hnpos hnX')
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  calc ∑ n ∈ Finset.Icc 1 X, ‖vaughanTypeII 1 1 n‖ ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 X, (Real.log (X : ℝ)) ^ 2 := Finset.sum_le_sum hterm
    _ = (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.Icc 1 X).card = X := by
          rw [Nat.card_Icc]
          omega
        rw [hcard]

/-- **Coefficient mass at the consumed parameters (Phase 260, planned form):**
`∑_{n≤X}‖II(1,1) n‖² ≤ 4X log²X` (from the sharp `X log²X`). -/
theorem sum_sq_vaughanTypeII_one_one_le260 (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, ‖vaughanTypeII 1 1 n‖ ^ 2
      ≤ 4 * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  refine (sum_sq_vaughanTypeII_one_one_sharp260 X).trans ?_
  have h : (0 : ℝ) ≤ (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg X) (sq_nonneg _)
  linarith

/-! ## 2. The sharp-sieve weighted mean square at `u = v = 1` -/

/-- **Sharp-sieve weighted mean square at the consumed parameters (Phase 260):**
`primMeanSq166 Q X II(1,1) ≤ 8(X+Q²)X log²X`, the sharp large sieve
(`primMeanSq166_le_sieve238`) applied to the sharp mass `∑‖II(1,1)‖² ≤ X log²X`. -/
theorem primMeanSq166_vaughanTypeII_one_one_sharp260 (Q X : ℕ) :
    primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n)
      ≤ 8 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  have h := primMeanSq166_le_sieve238 sharpLargeSieve238 Q X (fun n => vaughanTypeII 1 1 n)
  have h2 := sum_sq_vaughanTypeII_one_one_sharp260 X
  have hfac : (0 : ℝ) ≤ 8 * ((X : ℝ) + (Q : ℝ) ^ 2) := by positivity
  calc primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n)
      ≤ 8 * ((X : ℝ) + (Q : ℝ) ^ 2)
          * ∑ n ∈ Finset.Icc 1 X, ‖vaughanTypeII 1 1 n‖ ^ 2 := h
    _ ≤ 8 * ((X : ℝ) + (Q : ℝ) ^ 2) * ((X : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hfac
    _ = 8 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring

/-- **Sharpened large-sieve mean square (Phase 260, planned form):**
`primMeanSq166 Q X II(1,1) ≤ 32(X+Q²)X log²X` (the memo's constant, from the sharp
`8`-version). -/
theorem primMeanSq166_vaughanTypeII_one_one_le260 (Q X : ℕ) :
    primMeanSq166 Q X (fun n => vaughanTypeII 1 1 n)
      ≤ 32 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  refine (primMeanSq166_vaughanTypeII_one_one_sharp260 Q X).trans ?_
  have hK : (0 : ℝ) ≤ ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg X)) (sq_nonneg _)
  calc 8 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2
      = 8 * (((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) := by ring
    _ ≤ 32 * (((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
        linarith
    _ = 32 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring

/-! ## 3. The L¹ sieve floor for the Type-II level sum

The per-level chain is: Cauchy–Schwarz over the `ℓ−2 ≤ ℓ−1` primitive characters,
then `ℓ⁻¹(ℓ−1)⁻¹A ≤ √(S/ℓ)·√(1/(ℓ(ℓ−1)))`, then Cauchy–Schwarz over the levels with
the telescoping weight `∑ 1/(ℓ(ℓ−1)) ≤ 1/2` (`sum_inv_mul_pred_le_half183`), and the
mass `∑ S/ℓ ≤ primMeanSq166 Q X II ≤ 64X²log²X` on `Q² ≤ X`. -/

/-- The primitive square mass of the Type-II piece at level `ℓ`. -/
noncomputable def primTypeIISq260 (X ℓ : ℕ) : ℝ :=
  ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
    ‖psiChiOf (fun n => vaughanTypeII 1 1 n) X ψ‖ ^ 2

theorem primTypeIISq260_nonneg (X ℓ : ℕ) : 0 ≤ primTypeIISq260 X ℓ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Character Cauchy–Schwarz at a prime level (Phase 260):**
`(A_II(ℓ))² ≤ (ℓ−1)·S_II(ℓ)`, since `#prim(ℓ) = ℓ−2 ≤ ℓ−1`. -/
theorem primCharSumII257_sq_le260 {X ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) :
    (primCharSumII257 X ℓ) ^ 2 ≤ ((ℓ : ℝ) - 1) * primTypeIISq260 X ℓ := by
  have hcard : ((Finset.univ.filter
      (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card : ℝ) ≤ (ℓ : ℝ) - 1 := by
    rw [card_primitive_prime219 hℓ, Nat.cast_sub hℓ.two_le]
    have h3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
    push_cast
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive))
    (fun ψ => ‖psiChiOf (fun n => vaughanTypeII 1 1 n) X ψ‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  unfold primCharSumII257 primTypeIISq260
  calc (∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
        ‖psiChiOf (fun n => vaughanTypeII 1 1 n) X ψ‖) ^ 2
      ≤ (∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
          ‖psiChiOf (fun n => vaughanTypeII 1 1 n) X ψ‖ ^ 2)
        * ((Finset.univ.filter
            (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card : ℝ) := hcs
    _ ≤ (∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
          ‖psiChiOf (fun n => vaughanTypeII 1 1 n) X ψ‖ ^ 2) * ((ℓ : ℝ) - 1) := by
        apply mul_le_mul_of_nonneg_left hcard
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ = ((ℓ : ℝ) - 1) * ∑ ψ ∈ Finset.univ.filter
          (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
          ‖psiChiOf (fun n => vaughanTypeII 1 1 n) X ψ‖ ^ 2 := by ring

/-- **Per-level sieve bound (Phase 260):**
`ℓ⁻¹·A_II(ℓ)/(ℓ−1) ≤ √(S_II(ℓ)/ℓ)·√(1/(ℓ(ℓ−1)))` at a prime level `ℓ ≥ 3`. -/
theorem level_term_le_sqrt260 {X ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) :
    (ℓ : ℝ)⁻¹ * (primCharSumII257 X ℓ / ((ℓ : ℝ) - 1))
      ≤ Real.sqrt (primTypeIISq260 X ℓ / (ℓ : ℝ))
        * Real.sqrt (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) := by
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have hT : 0 ≤ primTypeIISq260 X ℓ := primTypeIISq260_nonneg X ℓ
  have hA : 0 ≤ primCharSumII257 X ℓ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcs : (primCharSumII257 X ℓ) ^ 2 ≤ ((ℓ : ℝ) - 1) * primTypeIISq260 X ℓ :=
    primCharSumII257_sq_le260 hℓ hℓ3
  -- `A ≤ √(ℓ−1)·√T`
  have hA_le : primCharSumII257 X ℓ
      ≤ Real.sqrt ((ℓ : ℝ) - 1) * Real.sqrt (primTypeIISq260 X ℓ) := by
    have h := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq hA, Real.sqrt_mul hℓ1.le] at h
  -- divide by `ℓ−1`
  have hdiv : primCharSumII257 X ℓ / ((ℓ : ℝ) - 1)
      ≤ Real.sqrt (primTypeIISq260 X ℓ) / Real.sqrt ((ℓ : ℝ) - 1) := by
    calc primCharSumII257 X ℓ / ((ℓ : ℝ) - 1)
        ≤ (Real.sqrt ((ℓ : ℝ) - 1) * Real.sqrt (primTypeIISq260 X ℓ)) / ((ℓ : ℝ) - 1) :=
          div_le_div_of_nonneg_right hA_le hℓ1.le
      _ = Real.sqrt (primTypeIISq260 X ℓ) / Real.sqrt ((ℓ : ℝ) - 1) := by
          rw [div_eq_div_iff hℓ1.ne' (Real.sqrt_pos.mpr hℓ1).ne']
          calc Real.sqrt ((ℓ : ℝ) - 1) * Real.sqrt (primTypeIISq260 X ℓ)
                * Real.sqrt ((ℓ : ℝ) - 1)
              = Real.sqrt (primTypeIISq260 X ℓ)
                  * (Real.sqrt ((ℓ : ℝ) - 1) * Real.sqrt ((ℓ : ℝ) - 1)) := by ring
            _ = Real.sqrt (primTypeIISq260 X ℓ) * ((ℓ : ℝ) - 1) := by
                rw [Real.mul_self_sqrt hℓ1.le]
  -- the exact `√(S/ℓ)·√(1/(ℓ(ℓ−1)))` form
  have hsqrt : (ℓ : ℝ)⁻¹ * (Real.sqrt (primTypeIISq260 X ℓ) / Real.sqrt ((ℓ : ℝ) - 1))
      = Real.sqrt (primTypeIISq260 X ℓ / (ℓ : ℝ))
        * Real.sqrt (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) := by
    rw [← Real.sqrt_mul (show (0 : ℝ) ≤ primTypeIISq260 X ℓ / (ℓ : ℝ) from
      div_nonneg hT hℓ0.le)]
    have hmul : primTypeIISq260 X ℓ / (ℓ : ℝ) * (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)))
        = primTypeIISq260 X ℓ / ((ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 1)) := by
      have hℓne : (ℓ : ℝ) ≠ 0 := hℓ0.ne'
      have hℓ1ne : (ℓ : ℝ) - 1 ≠ 0 := hℓ1.ne'
      field_simp
    rw [hmul, Real.sqrt_div hT]
    have hsq : Real.sqrt ((ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 1))
        = (ℓ : ℝ) * Real.sqrt ((ℓ : ℝ) - 1) := by
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ (ℓ : ℝ) ^ 2 by positivity), Real.sqrt_sq hℓ0.le]
    rw [hsq]
    have hsqne : Real.sqrt ((ℓ : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hℓ1).ne'
    field_simp
  calc (ℓ : ℝ)⁻¹ * (primCharSumII257 X ℓ / ((ℓ : ℝ) - 1))
      ≤ (ℓ : ℝ)⁻¹ * (Real.sqrt (primTypeIISq260 X ℓ) / Real.sqrt ((ℓ : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = Real.sqrt (primTypeIISq260 X ℓ / (ℓ : ℝ))
        * Real.sqrt (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) := hsqrt

/-- **L¹ sieve floor for the Type-II level sum (Phase 260):**
`∑_{ℓ∈apLevels X} ℓ⁻¹·A_II(ℓ)/(ℓ−1) ≤ 8X logX` with no level-sum input. -/
theorem typeIILevelSum_le_sieve260 (X : ℕ) (hX : 2 ≤ X) :
    (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * (primCharSumII257 X ℓ / ((ℓ : ℝ) - 1)))
      ≤ 8 * (X : ℝ) * Real.log (X : ℝ) := by
  by_cases hne : (apLevels183 X).Nonempty
  · obtain ⟨ℓ₀, hℓ₀⟩ := hne
    have hX3 : 3 ≤ X :=
      le_trans (three_le_of_mem_apLevels183 hℓ₀) (mem_apLevels183.mp hℓ₀).2.1
    have hL1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
      rw [Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < X))]
      have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
      linarith [Real.exp_one_lt_three]
    have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
    have hQle : ((levelCut172 X : ℕ) : ℝ)
        ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 :=
      Nat.floor_le (by positivity)
    have hQle_sqrt : ((levelCut172 X : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
      calc ((levelCut172 X : ℕ) : ℝ)
          ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := hQle
        _ ≤ Real.sqrt (X : ℝ) := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Real.log (X : ℝ)) ^ 3)]
            have h1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 := by
              calc (1 : ℝ) = 1 ^ 3 := by norm_num
                _ ≤ (Real.log (X : ℝ)) ^ 3 := pow_le_pow_left₀ zero_le_one hL1 3
            calc Real.sqrt (X : ℝ) = Real.sqrt (X : ℝ) * 1 := by ring
              _ ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 :=
                  mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    have hQ2 : ((levelCut172 X : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) := by
      calc ((levelCut172 X : ℕ) : ℝ) ^ 2 ≤ (Real.sqrt (X : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hQle_sqrt 2
        _ = (X : ℝ) := Real.sq_sqrt (Nat.cast_nonneg X)
    -- the mass `∑ S_II/ℓ ≤ primMeanSq166 Q X II ≤ 64X²log²X`
    have hmass0 : ∑ ℓ ∈ apLevels183 X, primTypeIISq260 X ℓ / (ℓ : ℝ)
        ≤ primMeanSq166 (levelCut172 X) X (fun n => vaughanTypeII 1 1 n) := by
      have hsub : apLevels183 X ⊆ Finset.Icc 2 (levelCut172 X) := by
        intro ℓ hℓ
        obtain ⟨h3, -, -, -, hcut⟩ := mem_apLevels183.mp hℓ
        exact Finset.mem_Icc.mpr ⟨by omega, hcut⟩
      have h1 : ∑ ℓ ∈ apLevels183 X, primTypeIISq260 X ℓ / (ℓ : ℝ)
          ≤ ∑ ℓ ∈ apLevels183 X, primTypeIISq260 X ℓ / ((ℓ : ℝ) - 1) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        have h3 : (3 : ℝ) ≤ (ℓ : ℝ) := by
          exact_mod_cast three_le_of_mem_apLevels183 hℓ
        have h1pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
        exact div_le_div_of_nonneg_left (primTypeIISq260_nonneg X ℓ) h1pos (by linarith)
      have h2 : ∑ ℓ ∈ apLevels183 X, primTypeIISq260 X ℓ / ((ℓ : ℝ) - 1)
          = ∑ ℓ ∈ apLevels183 X,
              ∑ χ ∈ Finset.univ.filter
                (fun χ : DirichletCharacter ℂ ℓ => χ.IsPrimitive),
                ‖psiChiOf (fun n => vaughanTypeII 1 1 n) X χ‖ ^ 2 / (ℓ.totient : ℝ) := by
        apply Finset.sum_congr rfl
        intro ℓ hℓ
        have hℓp : ℓ.Prime := prime_of_mem_apLevels183 hℓ
        have hφ : (ℓ.totient : ℝ) = (ℓ : ℝ) - 1 := by
          rw [Nat.totient_prime hℓp, Nat.cast_sub hℓp.one_le]
          norm_num
        rw [← hφ, ← Finset.sum_div]
        rfl
      have h3 : ∑ ℓ ∈ apLevels183 X,
              ∑ χ ∈ Finset.univ.filter
                (fun χ : DirichletCharacter ℂ ℓ => χ.IsPrimitive),
                ‖psiChiOf (fun n => vaughanTypeII 1 1 n) X χ‖ ^ 2 / (ℓ.totient : ℝ)
          ≤ primMeanSq166 (levelCut172 X) X (fun n => vaughanTypeII 1 1 n) := by
        unfold primMeanSq166
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun q _ _ => Finset.sum_nonneg fun χ _ =>
            div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      calc ∑ ℓ ∈ apLevels183 X, primTypeIISq260 X ℓ / (ℓ : ℝ)
          ≤ ∑ ℓ ∈ apLevels183 X, primTypeIISq260 X ℓ / ((ℓ : ℝ) - 1) := h1
        _ = _ := h2
        _ ≤ primMeanSq166 (levelCut172 X) X (fun n => vaughanTypeII 1 1 n) := h3
    have hmass : ∑ ℓ ∈ apLevels183 X, primTypeIISq260 X ℓ / (ℓ : ℝ)
        ≤ 64 * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2 := by
      refine hmass0.trans ?_
      have h1 := primMeanSq166_vaughanTypeII_one_one_le260 (levelCut172 X) X
      have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
      have hlog2 : (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := sq_nonneg _
      have hXQ : (X : ℝ) + ((levelCut172 X : ℕ) : ℝ) ^ 2 ≤ 2 * (X : ℝ) := by
        linarith
      calc primMeanSq166 (levelCut172 X) X (fun n => vaughanTypeII 1 1 n)
          ≤ 32 * ((X : ℝ) + ((levelCut172 X : ℕ) : ℝ) ^ 2) * (X : ℝ)
              * (Real.log (X : ℝ)) ^ 2 := h1
        _ ≤ 32 * (2 * (X : ℝ)) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ hlog2
            apply mul_le_mul_of_nonneg_right _ hX0
            apply mul_le_mul_of_nonneg_left hXQ (by norm_num)
        _ = 64 * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2 := by ring
    have hweight : ∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹ ≤ 1 / 2 :=
      sum_inv_mul_pred_le_half183 X
    -- Cauchy–Schwarz over the levels
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (apLevels183 X)
      (fun ℓ => Real.sqrt (primTypeIISq260 X ℓ / (ℓ : ℝ)))
      (fun ℓ => Real.sqrt (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))))
    have hx2 : ∑ ℓ ∈ apLevels183 X, (Real.sqrt (primTypeIISq260 X ℓ / (ℓ : ℝ))) ^ 2
        = ∑ ℓ ∈ apLevels183 X, primTypeIISq260 X ℓ / (ℓ : ℝ) := by
      apply Finset.sum_congr rfl
      intro ℓ hℓ
      exact Real.sq_sqrt (div_nonneg (primTypeIISq260_nonneg X ℓ) (Nat.cast_nonneg ℓ))
    have hy2 : ∑ ℓ ∈ apLevels183 X, (Real.sqrt (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)))) ^ 2
        = ∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹ := by
      apply Finset.sum_congr rfl
      intro ℓ hℓ
      have h3 : (3 : ℝ) ≤ (ℓ : ℝ) := by
        exact_mod_cast three_le_of_mem_apLevels183 hℓ
      have hpos : (0 : ℝ) < (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by nlinarith
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))), one_div]
    rw [hx2, hy2] at hcs
    have hprod : (∑ ℓ ∈ apLevels183 X, primTypeIISq260 X ℓ / (ℓ : ℝ))
          * (∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹)
        ≤ (64 * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2) * (1 / 2) :=
      mul_le_mul hmass hweight
        (Finset.sum_nonneg fun ℓ hℓ => by
          have h3 : (3 : ℝ) ≤ (ℓ : ℝ) := by
            exact_mod_cast three_le_of_mem_apLevels183 hℓ
          exact inv_nonneg.mpr (by nlinarith))
        (by positivity)
    have hsquare : (∑ ℓ ∈ apLevels183 X,
          Real.sqrt (primTypeIISq260 X ℓ / (ℓ : ℝ))
            * Real.sqrt (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)))) ^ 2
        ≤ (8 * (X : ℝ) * Real.log (X : ℝ)) ^ 2 := by
      calc (∑ ℓ ∈ apLevels183 X, Real.sqrt (primTypeIISq260 X ℓ / (ℓ : ℝ))
            * Real.sqrt (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)))) ^ 2
          ≤ (∑ ℓ ∈ apLevels183 X, primTypeIISq260 X ℓ / (ℓ : ℝ))
              * (∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹) := hcs
        _ ≤ (64 * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2) * (1 / 2) := hprod
        _ = 32 * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2 := by ring
        _ ≤ (8 * (X : ℝ) * Real.log (X : ℝ)) ^ 2 := by
            have h : (0 : ℝ) ≤ (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2 :=
              mul_nonneg (sq_nonneg _) (sq_nonneg _)
            nlinarith
    have hsum_le : (∑ ℓ ∈ apLevels183 X,
          Real.sqrt (primTypeIISq260 X ℓ / (ℓ : ℝ))
            * Real.sqrt (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))))
        ≤ 8 * (X : ℝ) * Real.log (X : ℝ) :=
      le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0)
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg X)) hLpos.le) hsquare
    exact (Finset.sum_le_sum fun ℓ hℓ =>
      level_term_le_sqrt260 (prime_of_mem_apLevels183 hℓ)
        (three_le_of_mem_apLevels183 hℓ)).trans hsum_le
  · have hempty : apLevels183 X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty, Finset.sum_empty]
    have hlog0 : (0 : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg X)) hlog0

/-! ## 4. The exact log³ gap -/

/-- **The exact log³ gap (Phase 260):** the achieved L¹ sieve bound `8X logX` is
exactly `8 log³X` times the target scale `X/log²X`. -/
def LogCubedGap260 : Prop :=
  ∀ X : ℕ, 2 ≤ X →
    (8 * (X : ℝ) * Real.log (X : ℝ))
      = (8 * (Real.log (X : ℝ)) ^ 3) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)

theorem logCubedGap260 : LogCubedGap260 := by
  intro X hX
  have h1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hlog : Real.log (X : ℝ) ≠ 0 := (Real.log_pos h1).ne'
  have hX0 : (X : ℝ) ≠ 0 := by positivity
  field_simp

/-- **The sieve floor in target-scale form (Phase 260):** the level sum is at most
`8 log³X` times the target `X/log²X` (the `C` of `TypeIILevelSum183 C` would have to
beat `8 log³X`). -/
theorem typeIILevelSum_le_sieve_gap260 (X : ℕ) (hX : 2 ≤ X) :
    (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * (primCharSumII257 X ℓ / ((ℓ : ℝ) - 1)))
      ≤ (8 * (Real.log (X : ℝ)) ^ 3) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
  refine (typeIILevelSum_le_sieve260 X hX).trans ?_
  exact (logCubedGap260 X hX).le

end ProofGen.Erdos479
