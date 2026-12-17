module

public import ProofGen.Erdos479.Phase255WeightedPrimMass
public import ProofGen.Erdos479.Phase239BVTypeI
public import ProofGen.Erdos479.Phase239APDevSmallDirect
public import ProofGen.Erdos479.Phase249RectangleShift
public import ProofGen.Erdos479.Phase250TypeIIL2Collapse

/-!
# Erdős Problem 479: Phase 259 — the Type-I removal in L¹ (unconditional)

## Motivation

`research/wave16/WALL_bv_R2.md`, move M11.  The BV wall `BVLevelSum183 C primT219`
(`Phase183APDevSmall.lean:764`) is the `ℓ`-summed, `ℓ⁻¹`-weighted primitive character
term of the AP-deviation input `APDevSmallHyp172`.  Through the Vaughan split
`psiChi = A_I + A_{I2} + A_II` (`psiChi_vaughan`, `Phase135BrunTitchmarsh.lean:264`) with
`u = v = 1`, the second piece vanishes (`vaughanTypeI2_one239`, `Phase239BVTypeI.lean:87`)
and the first piece is the logarithmic weight (`vaughanTypeI1_one239`, `:82`).

## What is proved here

1. **§1** the L¹ sums `primCharSumI257`, `primCharSumII257` and the Type-I part
   `typeILevelSum257` of the level sum;
2. **§2** the elementary range sum `∑_{k<N} (√(k+1))⁻¹ ≤ 2√N` (`sum_inv_sqrt_range_le259`);
3. **§3** the **unconditional Type-I removal** `typeILevelSum257_le`:
   `typeILevelSum257 X ≤ 4X/log²X` for **all** `X`, from the logarithmic-weight
   Pólya–Vinogradov bound `norm_sum_log_mul_chi_le239` (`Phase239BVTypeI.lean:442`),
   the primitive-character count `card_primitive_prime219` and §2;
4. **§4** the Type-II residual `TypeIILevelSum183` and its **exact equivalence** with
   `BVLevelSum183` (`bvLevelSum183_of_typeIILevelSum259`,
   `typeIILevelSum183_of_bvLevelSum259`, `typeIILevelSum183_iff_bvLevelSum259`);
5. **§5** the weakening `typeIILevelSum183_of_primMassWeighted259` from Phase 255 and the
   headline `apDevSmallHyp172_of_typeIILevelSum183259`.

## Honest status

`TypeIILevelSum183 C` is **equivalent** to `BVLevelSum183 C primT219` (up to the
constant `4`), so it is not easier: it is the same open analytic input, renamed.
Erdős 479 remains OPEN.  No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

set_option linter.style.haveILetI false

/-! ## 1. L¹ character sums for the Type-I / Type-II Vaughan pieces -/

/-- L¹ norm of the Type-I (`log`) Vaughan piece at `u = v = 1`, prime level `ℓ`. -/
noncomputable def primCharSumI257 (X ℓ : ℕ) : ℝ :=
  ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
    ‖psiChiOf (fun n => vaughanTypeI1 1 n) X ψ‖

/-- L¹ norm of the Type-II (bilinear) Vaughan piece at `u = v = 1`, prime level `ℓ`. -/
noncomputable def primCharSumII257 (X ℓ : ℕ) : ℝ :=
  ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
    ‖psiChiOf (fun n => vaughanTypeII 1 1 n) X ψ‖

/-- Type-I part of the BV level sum. -/
noncomputable def typeILevelSum257 (X : ℕ) : ℝ :=
  ∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * (primCharSumI257 X ℓ / ((ℓ : ℝ) - 1))

/-! ## 2. The elementary `ℓ^{-1/2}` range sum -/

/-- **Range form of the `ℓ^{-1/2}` sum (Phase 259):**
`∑_{k<N} (√(k+1))⁻¹ ≤ 2√N`, by induction using
`(√(n+1))⁻¹ ≤ 2(√(n+1) − √n)` (from `(a−b)(a+b) = 1 ≤ 2a(a−b)`).

This is the reindexed form of `sum_Icc_inv_sqrt_le223`
(`Phase223SmallTranche.lean:74`); it is stated on `range` because the level sum
`∑_{ℓ ∈ apLevels} (√ℓ)⁻¹` is compared with `∑_{ℓ ∈ Icc 1 Q}` and then reindexed by
`sum_Icc_one_eq_sum_range239`. -/
theorem sum_inv_sqrt_range_le259 (N : ℕ) :
    (∑ k ∈ Finset.range N, (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹)
      ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep : (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ ≤
        2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
      set a : ℝ := Real.sqrt ((n + 1 : ℕ) : ℝ) with hadef
      set b : ℝ := Real.sqrt (n : ℝ) with hbdef
      have ha : 0 < a := by
        rw [hadef]
        exact Real.sqrt_pos.mpr (by positivity)
      have hba : b ≤ a := by
        rw [hbdef, hadef]
        apply Real.sqrt_le_sqrt
        exact_mod_cast Nat.le_succ n
      have hsq : (a - b) * (a + b) = 1 := by
        have ha2 : a ^ 2 = ((n + 1 : ℕ) : ℝ) := by
          rw [hadef]
          exact Real.sq_sqrt (by positivity)
        have hb2 : b ^ 2 = (n : ℝ) := by
          rw [hbdef]
          exact Real.sq_sqrt (by positivity)
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        nlinarith [ha2, hb2, hcast]
      have hle : (a - b) * (a + b) ≤ (a - b) * (2 * a) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [← one_div, div_le_iff₀ ha]
      have hcomm : (2 * (a - b)) * a = (a - b) * (2 * a) := by ring
      rw [hcomm, ← hsq]
      exact hle
    have hgoal : 2 * Real.sqrt (n : ℝ)
          + 2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ))
        = 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by ring
    exact le_trans (add_le_add ih hstep) hgoal.le

/-! ## 3. Type-I removal (unconditional) -/

/-- **Unconditional Type-I removal (Phase 259):** the Type-I part of the level sum is
`≤ 4X/log²X` for **all** `X`.

Per primitive character at a prime level `ℓ` the logarithmic-weight Pólya–Vinogradov
bound `norm_sum_log_mul_chi_le239` gives `‖A_I(ψ)‖ ≤ 2logX·√ℓ(1+logℓ)`; there are
`ℓ−2` primitive characters and `(ℓ−2)/(ℓ−1) ≤ 1`, so the level term is at most
`2logX(1+logℓ)/√ℓ`.  Summing: `2logX(1+logQ)·2√Q` with `Q = levelCut172 X`, and
`Q ≤ √X/log³X`, `logX ≥ 2` finish with `4log²X√Q ≤ 4X/log²X`. -/
theorem typeILevelSum257_le (X : ℕ) :
    typeILevelSum257 X ≤ 4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  by_cases hne : (apLevels183 X).Nonempty
  · obtain ⟨ℓ₀, hℓ₀⟩ := hne
    have hX3 : 3 ≤ X :=
      le_trans (three_le_of_mem_apLevels183 hℓ₀) (mem_apLevels183.mp hℓ₀).2.1
    have hQ3 : 3 ≤ levelCut172 X :=
      le_trans (three_le_of_mem_apLevels183 hℓ₀) (mem_apLevels183.mp hℓ₀).2.2.2.2
    have hL1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
      rw [Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < X))]
      have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
      linarith [Real.exp_one_lt_three]
    have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
    have hQle : ((levelCut172 X : ℕ) : ℝ)
        ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 :=
      Nat.floor_le (by positivity)
    -- `Q ≤ √X`
    have hQle_sqrt : ((levelCut172 X : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
      calc ((levelCut172 X : ℕ) : ℝ)
          ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := hQle
        _ ≤ Real.sqrt (X : ℝ) := by
            rw [div_le_iff₀ (by positivity : (0:ℝ) < (Real.log (X:ℝ)) ^ 3)]
            have h1 : (1:ℝ) ≤ (Real.log (X:ℝ)) ^ 3 := by
              calc (1:ℝ) = 1 ^ 3 := by norm_num
                _ ≤ (Real.log (X:ℝ)) ^ 3 := pow_le_pow_left₀ zero_le_one hL1 3
            calc Real.sqrt (X:ℝ) = Real.sqrt (X:ℝ) * 1 := by ring
              _ ≤ Real.sqrt (X:ℝ) * (Real.log (X:ℝ)) ^ 3 :=
                  mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    have hQpos : (0 : ℝ) < ((levelCut172 X : ℕ) : ℝ) := by
      have h0 : 0 < levelCut172 X := by omega
      exact_mod_cast h0
    have hlogQ : Real.log ((levelCut172 X : ℕ) : ℝ) ≤ Real.log (X : ℝ) / 2 := by
      calc Real.log ((levelCut172 X : ℕ) : ℝ)
          ≤ Real.log (Real.sqrt (X : ℝ)) := Real.log_le_log hQpos hQle_sqrt
        _ = Real.log (X : ℝ) / 2 := Real.log_sqrt (Nat.cast_nonneg X)
    -- `logX ≥ 2`
    have hL3sqrt : 3 * (Real.log (X : ℝ)) ^ 3 ≤ Real.sqrt (X : ℝ) := by
      have h3Q : (3 : ℝ) ≤ ((levelCut172 X : ℕ) : ℝ) := by exact_mod_cast hQ3
      have h1 : (3 : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := le_trans h3Q hQle
      rw [le_div_iff₀ (by positivity : (0:ℝ) < (Real.log (X:ℝ)) ^ 3)] at h1
      linarith
    have hL3le : (Real.log (X : ℝ)) ^ 3 ≤ Real.sqrt (X : ℝ) := by
      have h0 : (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 := by positivity
      linarith
    have hX9 : 9 ≤ X := by
      have hL3_1 : (1:ℝ) ≤ (Real.log (X:ℝ)) ^ 3 := by
        calc (1:ℝ) = 1 ^ 3 := by norm_num
          _ ≤ (Real.log (X:ℝ)) ^ 3 := pow_le_pow_left₀ zero_le_one hL1 3
      have hsqrt3 : (3:ℝ) ≤ Real.sqrt (X:ℝ) := by nlinarith
      have h9 : (9:ℝ) ≤ (X:ℝ) := by
        have h := Real.sq_sqrt (show (0:ℝ) ≤ (X:ℝ) by positivity)
        nlinarith
      exact_mod_cast h9
    have hL2 : (2 : ℝ) ≤ Real.log (X : ℝ) := by
      have hlog9 : (2:ℝ) ≤ Real.log 9 := by
        have h1 : (1:ℝ) < Real.log 3 :=
          (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
        have h9 : Real.log 9 = 2 * Real.log 3 := by
          have hsq : (9:ℝ) = 3 ^ 2 := by norm_num
          rw [hsq, Real.log_pow]
          push_cast
          ring
        rw [h9]
        linarith
      calc (2:ℝ) ≤ Real.log 9 := hlog9
        _ ≤ Real.log (X:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hX9)
    -- per-character bound
    have hchar : ∀ ℓ ∈ apLevels183 X,
        ∀ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
        ‖psiChiOf (fun n => vaughanTypeI1 1 n) X ψ‖
          ≤ 2 * Real.log (X:ℝ) * (Real.sqrt (ℓ:ℝ) * (1 + Real.log (ℓ:ℝ))) := by
      intro ℓ hℓ ψ hψ
      have hℓp : ℓ.Prime := prime_of_mem_apLevels183 hℓ
      have hℓ3 : 3 ≤ ℓ := three_le_of_mem_apLevels183 hℓ
      haveI : NeZero ℓ := ⟨hℓp.ne_zero⟩
      have hψp : ψ.IsPrimitive := (Finset.mem_filter.mp hψ).2
      have h2 : 2 ≤ ℓ := by omega
      have h := norm_sum_log_mul_chi_le239 h2 hψp X
      have hleft : psiChiOf (fun n => vaughanTypeI1 1 n) X ψ
          = ∑ n ∈ Finset.Icc 1 X, ((Real.log n : ℝ) : ℂ) * ψ (n : ZMod ℓ) := by
        rw [show (fun n => vaughanTypeI1 1 n) = (fun n => ArithmeticFunction.log n)
          from by rw [vaughanTypeI1_one239]]
        rfl
      rw [hleft]
      exact h
    -- per-level bound
    have hper : ∀ ℓ ∈ apLevels183 X,
        (ℓ : ℝ)⁻¹ * (primCharSumI257 X ℓ / ((ℓ : ℝ) - 1))
          ≤ 2 * Real.log (X:ℝ) * (1 + Real.log (ℓ:ℝ)) * (Real.sqrt (ℓ:ℝ))⁻¹ := by
      intro ℓ hℓ
      have hℓp : ℓ.Prime := prime_of_mem_apLevels183 hℓ
      have hℓ3 : 3 ≤ ℓ := three_le_of_mem_apLevels183 hℓ
      haveI : NeZero ℓ := ⟨hℓp.ne_zero⟩
      have hℓR : (3:ℝ) ≤ (ℓ:ℝ) := by exact_mod_cast hℓ3
      have hℓ1 : (0:ℝ) < (ℓ:ℝ) - 1 := by linarith
      have hcard : ((Finset.univ.filter
          (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card : ℝ) = (ℓ:ℝ) - 2 := by
        rw [card_primitive_prime219 hℓp, Nat.cast_sub hℓp.two_le]
        norm_num
      have hsum1 : primCharSumI257 X ℓ
          ≤ ((ℓ:ℝ) - 2) * (2 * Real.log (X:ℝ)
              * (Real.sqrt (ℓ:ℝ) * (1 + Real.log (ℓ:ℝ)))) := by
        unfold primCharSumI257
        calc ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
              ‖psiChiOf (fun n => vaughanTypeI1 1 n) X ψ‖
            ≤ ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
                2 * Real.log (X:ℝ) * (Real.sqrt (ℓ:ℝ) * (1 + Real.log (ℓ:ℝ))) :=
              Finset.sum_le_sum (hchar ℓ hℓ)
          _ = ((Finset.univ.filter
                (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card : ℝ)
                * (2 * Real.log (X:ℝ)
                  * (Real.sqrt (ℓ:ℝ) * (1 + Real.log (ℓ:ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((ℓ:ℝ) - 2) * (2 * Real.log (X:ℝ)
                * (Real.sqrt (ℓ:ℝ) * (1 + Real.log (ℓ:ℝ)))) := by
              rw [hcard]
      have hA : (0:ℝ) ≤ 2 * Real.log (X:ℝ)
          * (Real.sqrt (ℓ:ℝ) * (1 + Real.log (ℓ:ℝ))) := by
        have hL0 : (0:ℝ) ≤ Real.log (X:ℝ) := by linarith
        have hl0 : (0:ℝ) ≤ Real.log (ℓ:ℝ) :=
          Real.log_nonneg (by linarith)
        have hs0 : (0:ℝ) ≤ Real.sqrt (ℓ:ℝ) := Real.sqrt_nonneg _
        nlinarith [mul_nonneg hL0 hs0, mul_nonneg hL0 hl0,
          mul_nonneg (mul_nonneg hL0 hs0) hl0]
      have hstep : ((ℓ:ℝ) - 2) * (2 * Real.log (X:ℝ)
            * (Real.sqrt (ℓ:ℝ) * (1 + Real.log (ℓ:ℝ)))) / ((ℓ:ℝ) - 1)
          ≤ 2 * Real.log (X:ℝ) * (Real.sqrt (ℓ:ℝ) * (1 + Real.log (ℓ:ℝ))) := by
        rw [div_le_iff₀ hℓ1]
        calc ((ℓ:ℝ) - 2) * (2 * Real.log (X:ℝ)
              * (Real.sqrt (ℓ:ℝ) * (1 + Real.log (ℓ:ℝ))))
            ≤ ((ℓ:ℝ) - 1) * (2 * Real.log (X:ℝ)
              * (Real.sqrt (ℓ:ℝ) * (1 + Real.log (ℓ:ℝ)))) :=
              mul_le_mul_of_nonneg_right (by linarith) hA
          _ = 2 * Real.log (X:ℝ) * (Real.sqrt (ℓ:ℝ) * (1 + Real.log (ℓ:ℝ)))
              * ((ℓ:ℝ) - 1) := by ring
      have hinvsqrt : (ℓ:ℝ)⁻¹ * Real.sqrt (ℓ:ℝ) = (Real.sqrt (ℓ:ℝ))⁻¹ := by
        have hsq : Real.sqrt (ℓ:ℝ) * Real.sqrt (ℓ:ℝ) = (ℓ:ℝ) :=
          Real.mul_self_sqrt (by positivity)
        have hpos : (0:ℝ) < Real.sqrt (ℓ:ℝ) := Real.sqrt_pos.mpr (by linarith)
        calc (ℓ:ℝ)⁻¹ * Real.sqrt ℓ = (Real.sqrt ℓ * Real.sqrt ℓ)⁻¹ * Real.sqrt ℓ := by
              rw [hsq]
          _ = ((Real.sqrt ℓ)⁻¹ * (Real.sqrt ℓ)⁻¹) * Real.sqrt ℓ := by rw [mul_inv]
          _ = (Real.sqrt ℓ)⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
      calc (ℓ : ℝ)⁻¹ * (primCharSumI257 X ℓ / ((ℓ : ℝ) - 1))
          ≤ (ℓ : ℝ)⁻¹ * (((ℓ:ℝ) - 2) * (2 * Real.log (X:ℝ)
              * (Real.sqrt (ℓ:ℝ) * (1 + Real.log (ℓ:ℝ)))) / ((ℓ:ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum1 hℓ1.le) (by positivity)
        _ ≤ (ℓ : ℝ)⁻¹ * (2 * Real.log (X:ℝ)
              * (Real.sqrt (ℓ:ℝ) * (1 + Real.log (ℓ:ℝ)))) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = 2 * Real.log (X:ℝ) * (1 + Real.log (ℓ:ℝ))
              * ((ℓ:ℝ)⁻¹ * Real.sqrt (ℓ:ℝ)) := by ring
        _ = 2 * Real.log (X:ℝ) * (1 + Real.log (ℓ:ℝ)) * (Real.sqrt (ℓ:ℝ))⁻¹ := by
            rw [hinvsqrt]
    -- sum over the levels
    have hsum_le : typeILevelSum257 X
        ≤ 2 * Real.log (X:ℝ) * (1 + Real.log ((levelCut172 X : ℕ):ℝ))
          * (2 * Real.sqrt ((levelCut172 X:ℕ):ℝ)) := by
      unfold typeILevelSum257
      calc ∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * (primCharSumI257 X ℓ / ((ℓ : ℝ) - 1))
          ≤ ∑ ℓ ∈ apLevels183 X,
              2 * Real.log (X:ℝ) * (1 + Real.log (ℓ:ℝ)) * (Real.sqrt (ℓ:ℝ))⁻¹ :=
            Finset.sum_le_sum hper
        _ ≤ ∑ ℓ ∈ apLevels183 X,
              2 * Real.log (X:ℝ) * (1 + Real.log ((levelCut172 X : ℕ):ℝ))
                * (Real.sqrt (ℓ:ℝ))⁻¹ := by
            apply Finset.sum_le_sum
            intro ℓ hℓ
            have hℓQ : ℓ ≤ levelCut172 X := (mem_apLevels183.mp hℓ).2.2.2.2
            have hℓ0 : (0:ℝ) < (ℓ:ℝ) := by
              have h3 := three_le_of_mem_apLevels183 hℓ
              exact_mod_cast (by omega : 0 < ℓ)
            have hlog : Real.log (ℓ:ℝ) ≤ Real.log ((levelCut172 X : ℕ):ℝ) :=
              Real.log_le_log hℓ0 (by exact_mod_cast hℓQ)
            have h1 : 1 + Real.log (ℓ:ℝ)
                ≤ 1 + Real.log ((levelCut172 X : ℕ):ℝ) := by linarith
            have h2L : (0:ℝ) ≤ 2 * Real.log (X:ℝ) := by linarith
            have hsqrt : (0:ℝ) ≤ (Real.sqrt (ℓ:ℝ))⁻¹ :=
              inv_nonneg.mpr (Real.sqrt_nonneg _)
            calc 2 * Real.log (X:ℝ) * (1 + Real.log (ℓ:ℝ)) * (Real.sqrt (ℓ:ℝ))⁻¹
                = (2 * Real.log (X:ℝ) * (Real.sqrt (ℓ:ℝ))⁻¹)
                    * (1 + Real.log (ℓ:ℝ)) := by ring
              _ ≤ (2 * Real.log (X:ℝ) * (Real.sqrt (ℓ:ℝ))⁻¹)
                    * (1 + Real.log ((levelCut172 X : ℕ):ℝ)) :=
                  mul_le_mul_of_nonneg_left h1 (mul_nonneg h2L hsqrt)
              _ = 2 * Real.log (X:ℝ) * (1 + Real.log ((levelCut172 X : ℕ):ℝ))
                    * (Real.sqrt (ℓ:ℝ))⁻¹ := by ring
        _ = 2 * Real.log (X:ℝ) * (1 + Real.log ((levelCut172 X : ℕ):ℝ))
              * ∑ ℓ ∈ apLevels183 X, (Real.sqrt (ℓ:ℝ))⁻¹ := by
            rw [Finset.mul_sum]
        _ ≤ 2 * Real.log (X:ℝ) * (1 + Real.log ((levelCut172 X : ℕ):ℝ))
              * (2 * Real.sqrt ((levelCut172 X:ℕ):ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by
              have hL0 : (0:ℝ) ≤ Real.log (X:ℝ) := by linarith
              have hQ0 : (0:ℝ) ≤ Real.log ((levelCut172 X : ℕ):ℝ) :=
                Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ levelCut172 X))
              nlinarith)
            have hsub : apLevels183 X ⊆ Finset.Icc 1 (levelCut172 X) := by
              intro ℓ hℓ
              obtain ⟨h3, -, -, -, hcut⟩ := mem_apLevels183.mp hℓ
              exact Finset.mem_Icc.mpr ⟨by omega, hcut⟩
            have h1 : ∑ ℓ ∈ apLevels183 X, (Real.sqrt (ℓ:ℝ))⁻¹
                ≤ ∑ ℓ ∈ Finset.Icc 1 (levelCut172 X), (Real.sqrt (ℓ:ℝ))⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun i _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
            have h2 : ∑ ℓ ∈ Finset.Icc 1 (levelCut172 X), (Real.sqrt (ℓ:ℝ))⁻¹
                = ∑ k ∈ Finset.range (levelCut172 X), (Real.sqrt ((k+1:ℕ):ℝ))⁻¹ :=
              sum_Icc_one_eq_sum_range239 (fun n => (Real.sqrt (n:ℝ))⁻¹) (levelCut172 X)
            have h3 : ∑ k ∈ Finset.range (levelCut172 X), (Real.sqrt ((k+1:ℕ):ℝ))⁻¹
                ≤ 2 * Real.sqrt ((levelCut172 X:ℕ):ℝ) := sum_inv_sqrt_range_le259 _
            linarith
    -- final bookkeeping
    have hbook : 2 * Real.log (X:ℝ) * (1 + Real.log ((levelCut172 X : ℕ):ℝ))
          * (2 * Real.sqrt ((levelCut172 X:ℕ):ℝ))
        ≤ 4 * (X:ℝ) / (Real.log (X:ℝ)) ^ 2 := by
      have h1logQ : 1 + Real.log ((levelCut172 X : ℕ):ℝ) ≤ Real.log (X:ℝ) := by
        linarith
      have hL4sqrt : (Real.log (X:ℝ)) ^ 4 * Real.sqrt ((levelCut172 X:ℕ):ℝ)
          ≤ (X:ℝ) := by
        -- `log⁶X ≤ X`
        have hL6 : (Real.log (X:ℝ)) ^ 6 ≤ (X:ℝ) := by
          have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (Real.log (X:ℝ)) ^ 3)
            hL3le 2
          rwa [← pow_mul, Real.sq_sqrt (by positivity)] at h
        -- `log⁴X ≤ X²`
        have hL4 : (Real.log (X:ℝ)) ^ 4 ≤ (X:ℝ) ^ 2 := by
          have h46 : (Real.log (X:ℝ)) ^ 4 ≤ (Real.log (X:ℝ)) ^ 6 :=
            pow_le_pow_right₀ hL1 (by norm_num : 4 ≤ 6)
          have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
          have hXX2 : (X:ℝ) ≤ (X:ℝ) ^ 2 := by nlinarith
          linarith
        -- `log¹⁰X ≤ X³`
        have hL10 : (Real.log (X:ℝ)) ^ 10 ≤ (X:ℝ) ^ 3 := by
          have hsplit : (Real.log (X:ℝ)) ^ 10
              = (Real.log (X:ℝ)) ^ 6 * (Real.log (X:ℝ)) ^ 4 := by ring
          rw [hsplit]
          calc (Real.log (X:ℝ)) ^ 6 * (Real.log (X:ℝ)) ^ 4
              ≤ (X:ℝ) * (X:ℝ) ^ 2 :=
                mul_le_mul hL6 hL4 (by positivity) (by positivity)
            _ = (X:ℝ) ^ 3 := by ring
        -- `log⁸X · Q ≤ X²`
        have hL8Q : (Real.log (X:ℝ)) ^ 8 * ((levelCut172 X:ℕ):ℝ) ≤ (X:ℝ) ^ 2 := by
          have h1 : (Real.log (X:ℝ)) ^ 8 * ((levelCut172 X:ℕ):ℝ)
              ≤ (Real.log (X:ℝ)) ^ 8 * (Real.sqrt (X:ℝ) / (Real.log (X:ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left hQle (by positivity)
          have h2 : (Real.log (X:ℝ)) ^ 8 * (Real.sqrt (X:ℝ) / (Real.log (X:ℝ)) ^ 3)
              = (Real.log (X:ℝ)) ^ 5 * Real.sqrt (X:ℝ) := by
            field_simp
          have h3 : (Real.log (X:ℝ)) ^ 5 * Real.sqrt (X:ℝ) ≤ (X:ℝ) ^ 2 := by
            have hsq : ((Real.log (X:ℝ)) ^ 5 * Real.sqrt (X:ℝ)) ^ 2
                = (Real.log (X:ℝ)) ^ 10 * (X:ℝ) := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
              ring
            have htarget : ((Real.log (X:ℝ)) ^ 5 * Real.sqrt (X:ℝ)) ^ 2
                ≤ ((X:ℝ) ^ 2) ^ 2 := by
              rw [hsq]
              calc (Real.log (X:ℝ)) ^ 10 * (X:ℝ)
                  ≤ (X:ℝ) ^ 3 * (X:ℝ) := mul_le_mul_of_nonneg_right hL10 (by positivity)
                _ = ((X:ℝ) ^ 2) ^ 2 := by ring
            exact le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by positivity) htarget
          linarith
        have hsq : ((Real.log (X:ℝ)) ^ 4 * Real.sqrt ((levelCut172 X:ℕ):ℝ)) ^ 2
            = (Real.log (X:ℝ)) ^ 8 * ((levelCut172 X:ℕ):ℝ) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          ring
        have htarget : ((Real.log (X:ℝ)) ^ 4 * Real.sqrt ((levelCut172 X:ℕ):ℝ)) ^ 2
            ≤ (X:ℝ) ^ 2 := by
          rw [hsq]
          exact hL8Q
        exact le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by positivity) htarget
      calc 2 * Real.log (X:ℝ) * (1 + Real.log ((levelCut172 X : ℕ):ℝ))
            * (2 * Real.sqrt ((levelCut172 X:ℕ):ℝ))
          ≤ 2 * Real.log (X:ℝ) * Real.log (X:ℝ)
              * (2 * Real.sqrt ((levelCut172 X:ℕ):ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left h1logQ (by linarith)
        _ = 4 * ((Real.log (X:ℝ)) ^ 4 * Real.sqrt ((levelCut172 X:ℕ):ℝ))
              / (Real.log (X:ℝ)) ^ 2 := by
            field_simp
            ring
        _ ≤ 4 * (X:ℝ) / (Real.log (X:ℝ)) ^ 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            linarith
    exact hsum_le.trans hbook
  · have hempty : apLevels183 X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    unfold typeILevelSum257
    rw [hempty, Finset.sum_empty]
    exact div_nonneg (by positivity) (by positivity)

/-! ## 4. The Type-II residual and its equivalence with the BV level sum -/

/-- **Weakest named input on the BV branch (Phase 259; named, open).** The Type-II
part of the level sum is `O(X/log²X)`.

By `typeIILevelSum183_iff_bvLevelSum259` this is **equivalent** to
`BVLevelSum183 C primT219` up to the constant `4`: the Type-I part is removed
unconditionally by `typeILevelSum257_le`, so `TypeIILevelSum183` is the same open
analytic input renamed, not a weaker one. -/
def TypeIILevelSum183 (C : ℝ) : Prop :=
  ∀ X : ℕ, 2 ≤ X →
    (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * (primCharSumII257 X ℓ / ((ℓ : ℝ) - 1)))
      ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Main reduction (Phase 259):** `TypeIILevelSum183 C` implies
`BVLevelSum183 (C + 4) primT219`, by the Vaughan split
`ψ(X,ψ) = A_I(ψ) + 0 + A_II(ψ)` and the unconditional Type-I removal
`typeILevelSum257_le` (constant `4`).

No sign assumption on `C` is needed: for `X < 2` the level set is empty and the
right side `(C+4)X/log²X` vanishes (`X ∈ {0,1}`). -/
theorem bvLevelSum183_of_typeIILevelSum259 {C : ℝ} (h : TypeIILevelSum183 C) :
    BVLevelSum183 (C + 4) primT219 := by
  intro X
  by_cases hX : 2 ≤ X
  · have hII := h X hX
    have hI := typeILevelSum257_le X
    have hper : ∀ ℓ ∈ apLevels183 X,
        (ℓ : ℝ)⁻¹ * primT219 X ℓ
          ≤ (ℓ : ℝ)⁻¹ * (primCharSumI257 X ℓ / ((ℓ : ℝ) - 1))
            + (ℓ : ℝ)⁻¹ * (primCharSumII257 X ℓ / ((ℓ : ℝ) - 1)) := by
      intro ℓ hℓ
      have hℓp : ℓ.Prime := prime_of_mem_apLevels183 hℓ
      have hℓ3 : 3 ≤ ℓ := three_le_of_mem_apLevels183 hℓ
      haveI : NeZero ℓ := ⟨hℓp.ne_zero⟩
      have hℓ1 : (0:ℝ) ≤ (ℓ:ℝ) - 1 := by
        have h3 : (3:ℝ) ≤ (ℓ:ℝ) := by exact_mod_cast hℓ3
        linarith
      have htri : primCharSum219 X ℓ ≤ primCharSumI257 X ℓ + primCharSumII257 X ℓ := by
        have hchar : ∀ ψ ∈ Finset.univ.filter
            (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
            ‖psiChi X ψ‖ ≤ ‖psiChiOf (fun n => vaughanTypeI1 1 n) X ψ‖
              + ‖psiChiOf (fun n => vaughanTypeII 1 1 n) X ψ‖ := by
          intro ψ hψ
          have h := psiChi_vaughan 1 1 X ψ
          have h2 : psiChiOf (fun n => vaughanTypeI2 1 1 n) X ψ = 0 := by
            rw [vaughanTypeI2_one239]
            simp [psiChiOf]
          rw [h, h2, add_zero]
          exact norm_add_le _ _
        unfold primCharSum219 primCharSumI257 primCharSumII257
        calc ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
              ‖psiChi X ψ‖
            ≤ ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
                (‖psiChiOf (fun n => vaughanTypeI1 1 n) X ψ‖
                  + ‖psiChiOf (fun n => vaughanTypeII 1 1 n) X ψ‖) :=
              Finset.sum_le_sum hchar
          _ = (∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
                ‖psiChiOf (fun n => vaughanTypeI1 1 n) X ψ‖)
              + ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
                ‖psiChiOf (fun n => vaughanTypeII 1 1 n) X ψ‖ := Finset.sum_add_distrib
      have h1 : (ℓ:ℝ)⁻¹ * primT219 X ℓ
          ≤ (ℓ:ℝ)⁻¹ * ((primCharSumI257 X ℓ + primCharSumII257 X ℓ) / ((ℓ:ℝ) - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [show primT219 X ℓ = primCharSum219 X ℓ / ((ℓ:ℝ) - 1) from rfl]
        exact div_le_div_of_nonneg_right htri hℓ1
      calc (ℓ:ℝ)⁻¹ * primT219 X ℓ
          ≤ (ℓ:ℝ)⁻¹ * ((primCharSumI257 X ℓ + primCharSumII257 X ℓ) / ((ℓ:ℝ) - 1)) := h1
        _ = (ℓ:ℝ)⁻¹ * (primCharSumI257 X ℓ / ((ℓ:ℝ) - 1))
              + (ℓ:ℝ)⁻¹ * (primCharSumII257 X ℓ / ((ℓ:ℝ) - 1)) := by
            rw [add_div, mul_add]
    calc ∑ ℓ ∈ apLevels183 X, (ℓ:ℝ)⁻¹ * primT219 X ℓ
        ≤ ∑ ℓ ∈ apLevels183 X, ((ℓ:ℝ)⁻¹ * (primCharSumI257 X ℓ / ((ℓ:ℝ)-1))
            + (ℓ:ℝ)⁻¹ * (primCharSumII257 X ℓ / ((ℓ:ℝ)-1))) := Finset.sum_le_sum hper
      _ = typeILevelSum257 X
            + ∑ ℓ ∈ apLevels183 X,
                (ℓ:ℝ)⁻¹ * (primCharSumII257 X ℓ / ((ℓ:ℝ)-1)) := by
          rw [Finset.sum_add_distrib]
          rfl
      _ ≤ 4 * (X:ℝ) / (Real.log (X:ℝ)) ^ 2
            + C * (X:ℝ) / (Real.log (X:ℝ)) ^ 2 := by
          linarith
      _ = (C + 4) * (X:ℝ) / (Real.log (X:ℝ)) ^ 2 := by ring
  · have hempty : apLevels183 X = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ
      have h3 := three_le_of_mem_apLevels183 hℓ
      have hle := (mem_apLevels183.mp hℓ).2.1
      omega
    rw [hempty, Finset.sum_empty]
    have hX' : X = 0 ∨ X = 1 := by omega
    rcases hX' with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp [Real.log_one]

/-- **Converse (Phase 259):** `BVLevelSum183 C primT219` implies
`TypeIILevelSum183 (C + 4)`, by the same Vaughan split in the other triangle
direction `‖A_II(ψ)‖ ≤ ‖ψ(X,ψ)‖ + ‖A_I(ψ)‖`. -/
theorem typeIILevelSum183_of_bvLevelSum259 {C : ℝ} (h : BVLevelSum183 C primT219) :
    TypeIILevelSum183 (C + 4) := by
  intro X hX
  have hBV := h X
  have hI := typeILevelSum257_le X
  have hper : ∀ ℓ ∈ apLevels183 X,
      (ℓ : ℝ)⁻¹ * (primCharSumII257 X ℓ / ((ℓ : ℝ) - 1))
        ≤ (ℓ : ℝ)⁻¹ * primT219 X ℓ
          + (ℓ : ℝ)⁻¹ * (primCharSumI257 X ℓ / ((ℓ : ℝ) - 1)) := by
    intro ℓ hℓ
    have hℓp : ℓ.Prime := prime_of_mem_apLevels183 hℓ
    have hℓ3 : 3 ≤ ℓ := three_le_of_mem_apLevels183 hℓ
    haveI : NeZero ℓ := ⟨hℓp.ne_zero⟩
    have hℓ1 : (0:ℝ) ≤ (ℓ:ℝ) - 1 := by
      have h3 : (3:ℝ) ≤ (ℓ:ℝ) := by exact_mod_cast hℓ3
      linarith
    have htri : primCharSumII257 X ℓ ≤ primCharSum219 X ℓ + primCharSumI257 X ℓ := by
      have hchar : ∀ ψ ∈ Finset.univ.filter
          (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
          ‖psiChiOf (fun n => vaughanTypeII 1 1 n) X ψ‖
            ≤ ‖psiChi X ψ‖ + ‖psiChiOf (fun n => vaughanTypeI1 1 n) X ψ‖ := by
        intro ψ hψ
        have h := psiChi_vaughan 1 1 X ψ
        have h2 : psiChiOf (fun n => vaughanTypeI2 1 1 n) X ψ = 0 := by
          rw [vaughanTypeI2_one239]
          simp [psiChiOf]
        have hAB : psiChi X ψ = psiChiOf (fun n => vaughanTypeI1 1 n) X ψ
            + psiChiOf (fun n => vaughanTypeII 1 1 n) X ψ := by
          rw [h, h2, add_zero]
        calc ‖psiChiOf (fun n => vaughanTypeII 1 1 n) X ψ‖
            = ‖psiChi X ψ - psiChiOf (fun n => vaughanTypeI1 1 n) X ψ‖ := by
              rw [hAB]
              ring_nf
          _ ≤ ‖psiChi X ψ‖ + ‖psiChiOf (fun n => vaughanTypeI1 1 n) X ψ‖ :=
              norm_sub_le _ _
      unfold primCharSum219 primCharSumI257 primCharSumII257
      calc ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
            ‖psiChiOf (fun n => vaughanTypeII 1 1 n) X ψ‖
          ≤ ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
              (‖psiChi X ψ‖ + ‖psiChiOf (fun n => vaughanTypeI1 1 n) X ψ‖) :=
            Finset.sum_le_sum hchar
        _ = (∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
              ‖psiChi X ψ‖)
            + ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
              ‖psiChiOf (fun n => vaughanTypeI1 1 n) X ψ‖ := Finset.sum_add_distrib
    have h1 : (ℓ:ℝ)⁻¹ * (primCharSumII257 X ℓ / ((ℓ:ℝ) - 1))
        ≤ (ℓ:ℝ)⁻¹ * ((primCharSum219 X ℓ + primCharSumI257 X ℓ) / ((ℓ:ℝ) - 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_right htri hℓ1
    calc (ℓ:ℝ)⁻¹ * (primCharSumII257 X ℓ / ((ℓ:ℝ) - 1))
        ≤ (ℓ:ℝ)⁻¹ * ((primCharSum219 X ℓ + primCharSumI257 X ℓ) / ((ℓ:ℝ) - 1)) := h1
      _ = (ℓ:ℝ)⁻¹ * primT219 X ℓ
            + (ℓ:ℝ)⁻¹ * (primCharSumI257 X ℓ / ((ℓ:ℝ) - 1)) := by
          rw [add_div, mul_add]
          rfl
  calc ∑ ℓ ∈ apLevels183 X, (ℓ:ℝ)⁻¹ * (primCharSumII257 X ℓ / ((ℓ:ℝ)-1))
      ≤ ∑ ℓ ∈ apLevels183 X, ((ℓ:ℝ)⁻¹ * primT219 X ℓ
          + (ℓ:ℝ)⁻¹ * (primCharSumI257 X ℓ / ((ℓ:ℝ)-1))) := Finset.sum_le_sum hper
    _ = (∑ ℓ ∈ apLevels183 X, (ℓ:ℝ)⁻¹ * primT219 X ℓ) + typeILevelSum257 X := by
        rw [Finset.sum_add_distrib]
        rfl
    _ ≤ C * (X:ℝ) / (Real.log (X:ℝ))^2 + 4 * (X:ℝ) / (Real.log (X:ℝ))^2 := by
        linarith
    _ = (C + 4) * (X:ℝ) / (Real.log (X:ℝ))^2 := by ring

/-- **Calibration (Phase 259):** the two residuals are existentially equivalent. -/
theorem typeIILevelSum183_iff_bvLevelSum259 :
    (∃ C : ℝ, TypeIILevelSum183 C) ↔ (∃ C : ℝ, BVLevelSum183 C primT219) := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C + 4, bvLevelSum183_of_typeIILevelSum259 hC⟩
  · rintro ⟨C, hC⟩
    exact ⟨C + 4, typeIILevelSum183_of_bvLevelSum259 hC⟩

/-! ## 5. Composition with Phase 255 and the headline -/

/-- **Weakening (Phase 259):** the Phase-255 weighted primitive mass
`PrimMassWeightedHyp166 C` implies the Type-II L¹ sum, through
`bvLevelSum183_of_primMassWeighted` and the converse direction. -/
theorem typeIILevelSum183_of_primMassWeighted259 {C : ℝ} (hC : 0 ≤ C)
    (h : PrimMassWeightedHyp166 C) : TypeIILevelSum183 (Real.sqrt (C / 2) + 4) :=
  typeIILevelSum183_of_bvLevelSum259 (bvLevelSum183_of_primMassWeighted hC h)

/-- **Headline (Phase 259):** `APDevSmallHyp172 k` for every `k ≠ 0` from one L¹
Type-II average, using the unconditional `psiRate173` (`psiRate173_proved249`). -/
theorem apDevSmallHyp172_of_typeIILevelSum183259 {k : ℤ} (hk : k ≠ 0)
    (h : ∃ C : ℝ, 0 ≤ C ∧ TypeIILevelSum183 C) : APDevSmallHyp172 k := by
  obtain ⟨C, -, hT⟩ := h
  exact apDevSmallHyp172_of_psiRate_bvLevelSum239 hk psiRate173_proved249
    ⟨C + 4, bvLevelSum183_of_typeIILevelSum259 hT⟩

end ProofGen.Erdos479
