module

public import ProofGen.Erdos479.Phase176PiPsiConv
public import ProofGen.Erdos479.Phase173PsiRate
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Erdős Problem 479: Phase 183 — graded Abel deviation (miner lead L1)

## Miner claim L1 (verified)

In Phase 176's `piAP_sub_main_le176` the `4X/log²X` term is internally
`(1/φ(q))·∫_2^X dt/log²t`: its `hmain` first discards `1/φ(q) ≤ 1` and only then
applies `integral_log_sq_le176`. The `1/φ` is therefore lost in a `have`, not in
the mathematical argument; keeping it gives `piAP_sub_main_le_phi176`
(below), with `(4/φ(q))·X/log²X` instead of `4X/log²X`.

## What is proved in this file

1. `piAP_sub_main_le_phi176` — the `φ`-weighted conversion
   `|π(X;q,a) − X/(φ(q)logX)| ≤ E/logX + E/log2 + (4/φ(q))·X/log²X + 11√X`
   from `PsiAPDevBound175 X q a E`.
2. ℓ-summation bookkeeping over `apLevels183 X` (the exact range of
   `APDevSmallHyp172`): `∑ 1/ℓ ≤ 2 log X`
   (`sum_inv_apLevels_le183`), `∑ 1/(ℓ(ℓ−1)) ≤ 2`
   (`sum_inv_mul_pred_one183`, via `sum_inv_mul_pred_le183`), the main-term
   sum `∑ ℓ⁻¹·(4/(ℓ−1))·X/log²X ≤ 8X/log²X` (`sum_main_term_le183`) and the
   `√X` residual `∑ ℓ⁻¹·11√X ≤ X/log²X` eventually
   (`sum_sqrt_apLevels_le183`).
3. `psiAP_two_mul_prime_dev183` — the endpoint ψ-deviation at modulus `2ℓ`
   from the ψ-rate `psiRate173` (named input, Phase 173/179) and the
   principal-character comparison: `|ψ(X;2ℓ,1) − X/φ(2ℓ)| ≤
   C·X/((ℓ−1)log²X) + (non-principal character sum)/(ℓ−1) + 6logX`.
4. `apFinset169_eq_piAP_sdiff183`, `apFinset169_card_sub_piAP_le183` and
   `apDev172_le_conv183` — the `apDev172` summand is the `π(X;2ℓ,1)`
   deviation with the exception finsets removed (`#E4' ≤ 2`,
   `#Ek' ≤ 2 + ω(k)`).
5. `APDevSmallHyp172_of_graded183` — conditional assembly of
   `APDevSmallHyp172 k` (`k ≠ 0`) from two named inputs:
   `GradedPsiAPDevHyp183` (the `∀ n ≤ X` graded deviation) and
   `BVLevelSum183` (the `ℓ`-summed character term, BV-strength).

## Honest limits (why the assembly is conditional)

The naive graded input `E_ℓ = Cψ·X/log²X + 3logX` per level does **not**
assemble: `apDev172` sums over `ℓ ∈ levelRange169 X` with weight `ℓ⁻¹`, and
`∑_{ℓ ≤ √X logX} 1/ℓ ≍ log log X`, so a per-level `X/log²X` residual only
gives `X log log X/log²X`. Two ingredients are needed and neither is in the
tree:

- **(a) `∀ n` uniformity.** `PsiAPDevBound175 X q a E` quantifies over all
  `n ≤ X`, but the ψ-rate `psiRate173` and BV control the endpoint `X`
  only; the Abel integral samples every `n ≤ X`, and the character sum
  at `n < X` is not monotone in `n`. What *is* provable at the endpoint is
  `psiAP_two_mul_prime_dev183`.
- **(b) BV in summed form.** `BVChi166 A C` bounds
  `∑_{q ≤ Q} ∑^*_χ ‖ψ(X,χ)‖/φ(q)`; converting the non-principal characters
  mod `2ℓ` to primitive ones at conductor `ℓ` needs the (true but
  unformalized) fact that levels `2` and `2ℓ` carry no primitive
  characters for odd `ℓ`.

The `(1/φ)`-graded principal part is summable (`∑ 1/(ℓ(ℓ−1)) ≤ 2`), which
is the content of the miner lead: the principal term is *not* the
obstruction.

Erdős 479 remains open. No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped ArithmeticFunction Topology

/-! ## 1. Refined conversion with the `φ`-weight retained -/

/-- **Two-sided `π ↔ ψ` conversion with the `φ`-weight (Phase 183):** for
`X ≥ 2`, `1 ≤ q` and `E` with `PsiAPDevBound175 X q a E`,
`|π(X;q,a) − X/(φ(q) log X)| ≤ E/log X + E/log 2 + (4/φ(q))·X/log²X + 11√X`.

This is Phase 176's `piAP_sub_main_le176` with its `hmain` improved: the main
part `(1/φ(q))∫_2^X dt/log²t` is bounded by `(1/φ(q))(4X/log²X + 4√X)`
instead of discarding `1/φ(q)`. The constants are otherwise unchanged
(`4√X` from the deviation integral, `√X` from `θ(X)/log X`, `2 ≤ 2√X`). -/
theorem piAP_sub_main_le_phi176 {X q a : ℕ} (hX : 2 ≤ X) (hq : 1 ≤ q) {E : ℝ}
    (hE : PsiAPDevBound175 X q a E) :
    |(piAP X q a : ℝ) - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))| ≤
      E / Real.log (X : ℝ) + E / Real.log 2
        + 4 / (q.totient : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
        + 11 * Real.sqrt (X : ℝ) := by
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hφ0 : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
  have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have habel := piAP_eq_thetaAP_div_log_add_integral175 (q := q) (a := a) hX
  -- the `θ(X)/log X` term
  have hθX : |thetaAP X q a - (X : ℝ) / (q.totient : ℝ)|
      ≤ E + Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
    thetaAP_sub_div_totient_le176 hE (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hA : |thetaAP X q a / Real.log (X : ℝ) - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))|
      ≤ E / Real.log (X : ℝ) + Real.sqrt (X : ℝ) := by
    have hEq : thetaAP X q a / Real.log (X : ℝ) - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))
        = (thetaAP X q a - (X : ℝ) / (q.totient : ℝ)) / Real.log (X : ℝ) := by
      field_simp
    rw [hEq, abs_div, abs_of_pos hlogX]
    have hdiv := div_le_div_of_nonneg_right hθX hlogX.le
    have hEq2 : (E + Real.sqrt (X : ℝ) * Real.log (X : ℝ)) / Real.log (X : ℝ)
        = E / Real.log (X : ℝ) + Real.sqrt (X : ℝ) := by
      field_simp
    linarith
  -- integrability
  have hFint : IntervalIntegrable (fun t : ℝ => thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2))
      MeasureTheory.volume (2 : ℝ) (X : ℝ) := intervalIntegrable_thetaAP_abel176 X q a hX
  have hHint : IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 2)
      MeasureTheory.volume (2 : ℝ) (X : ℝ) :=
    intervalIntegrable_log_sq_inv176 (by norm_num) (by linarith : (1 : ℝ) < (X : ℝ))
  have hGint : IntervalIntegrable
      (fun t : ℝ => (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2))
      MeasureTheory.volume (2 : ℝ) (X : ℝ) := by
    have hbase : IntervalIntegrable
        (fun t : ℝ => thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2)
          - (1 / (q.totient : ℝ)) * (1 / (Real.log t) ^ 2))
        MeasureTheory.volume (2 : ℝ) (X : ℝ) :=
      hFint.sub (hHint.const_mul _)
    refine (intervalIntegrable_congr ?_).mp hbase
    intro t ht
    rw [Set.uIoc_of_le hX2] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    field_simp
  -- the Abel integral against the main part
  have hsplit : ∫ t in (2 : ℝ)..(X : ℝ), thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2)
      = (∫ t in (2 : ℝ)..(X : ℝ), (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2))
        + (1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add hGint (hHint.const_mul _)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hX2] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    field_simp
    ring
  have hHnonneg : 0 ≤ ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2 :=
    intervalIntegral.integral_nonneg hX2 (fun t ht => by
      have hpos : (0 : ℝ) < Real.log t := Real.log_pos (by linarith [ht.1])
      positivity)
  -- the miner-claim step: keep `1/φ` instead of `1/φ ≤ 1`
  have hmain : (1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2
      ≤ 4 / (q.totient : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
        + 4 / (q.totient : ℝ) * Real.sqrt (X : ℝ) := by
    have hI := integral_log_sq_le176 hX2
    calc (1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2
        ≤ (1 / (q.totient : ℝ)) *
            (4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 4 * Real.sqrt (X : ℝ)) :=
          mul_le_mul_of_nonneg_left hI (by positivity)
      _ = 4 / (q.totient : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
            + 4 / (q.totient : ℝ) * Real.sqrt (X : ℝ) := by
          ring
  have hdev := integral_abel_dev_le176 hX hq hE
  -- combined bound on the Abel integral
  have hint : |∫ t in (2 : ℝ)..(X : ℝ), thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2)|
      ≤ E / Real.log 2 + 4 / (q.totient : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
        + (4 + 4 / (q.totient : ℝ)) * Real.sqrt (X : ℝ) + 2 := by
    rw [hsplit]
    calc |(∫ t in (2 : ℝ)..(X : ℝ), (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2))
          + (1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2|
        ≤ |∫ t in (2 : ℝ)..(X : ℝ), (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2)|
          + |(1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2| :=
          abs_add_le _ _
      _ ≤ (E / Real.log 2 + 4 * Real.sqrt (X : ℝ) + 2)
          + (4 / (q.totient : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
              + 4 / (q.totient : ℝ) * Real.sqrt (X : ℝ)) := by
          rw [abs_of_nonneg (mul_nonneg (by positivity) hHnonneg)]
          linarith
      _ = E / Real.log 2 + 4 / (q.totient : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
            + (4 + 4 / (q.totient : ℝ)) * Real.sqrt (X : ℝ) + 2 := by
          ring
  -- final assembly
  have hπ : |(piAP X q a : ℝ) - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))|
      ≤ |thetaAP X q a / Real.log (X : ℝ) - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))|
        + |∫ t in (2 : ℝ)..(X : ℝ), thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2)| := by
    rw [habel]
    have hEq : (thetaAP X q a / Real.log (X : ℝ)
          + ∫ t in (2 : ℝ)..(X : ℝ), thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2))
          - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))
        = (thetaAP X q a / Real.log (X : ℝ) - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ)))
          + ∫ t in (2 : ℝ)..(X : ℝ), thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2) := by abel
    rw [hEq]
    exact abs_add_le _ _
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hφ4 : 4 / (q.totient : ℝ) ≤ 4 := by
    rw [div_le_iff₀ hφ0]
    linarith
  have hφsqrt : 4 / (q.totient : ℝ) * Real.sqrt (X : ℝ) ≤ 4 * Real.sqrt (X : ℝ) :=
    mul_le_mul_of_nonneg_right hφ4 (Real.sqrt_nonneg _)
  have htwo : (2 : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by linarith
  linarith

/-! ## 2. ℓ-summation bookkeeping over the small levels -/

/-- **The small levels of `APDevSmallHyp172`:** `levelRange169 X` cut at
`levelCut172 X`. This is exactly the summation range in the definition of
`APDevSmallHyp172`. -/
noncomputable def apLevels183 (X : ℕ) : Finset ℕ :=
  (levelRange169 X).filter (fun ℓ => ℓ ≤ levelCut172 X)

theorem mem_apLevels183 {X ℓ : ℕ} :
    ℓ ∈ apLevels183 X ↔ 3 ≤ ℓ ∧ ℓ ≤ X ∧ ℓ.Prime ∧
      (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) ∧ ℓ ≤ levelCut172 X := by
  simp only [apLevels183, Finset.mem_filter, mem_levelRange169, and_assoc]

theorem apLevels183_subset_Icc183 (X : ℕ) :
    apLevels183 X ⊆ Finset.Icc 3 (levelCut172 X) := by
  intro ℓ hℓ
  obtain ⟨h3, -, -, -, hcut⟩ := mem_apLevels183.mp hℓ
  exact Finset.mem_Icc.mpr ⟨h3, hcut⟩

theorem three_le_of_mem_apLevels183 {X ℓ : ℕ} (h : ℓ ∈ apLevels183 X) : 3 ≤ ℓ :=
  (mem_apLevels183.mp h).1

theorem prime_of_mem_apLevels183 {X ℓ : ℕ} (h : ℓ ∈ apLevels183 X) : ℓ.Prime :=
  (mem_apLevels183.mp h).2.2.1

/-- `∑_{ℓ ∈ apLevels183 X} 1/ℓ ≤ 2 log X` for `X ≥ 8`: compare with the
harmonic sum over `[1, levelCut X]`, use `log(levelCut X) ≤ log(√X) =
log X / 2`. -/
theorem sum_inv_apLevels_le183 {X : ℕ} (hX : 8 ≤ X) :
    (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹) ≤ 2 * Real.log (X : ℝ) := by
  have hX3 : 3 ≤ X := by omega
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_three_le hX3
  have hsub : apLevels183 X ⊆ Finset.Icc 1 (levelCut172 X) := by
    intro ℓ hℓ
    obtain ⟨h3, -, -, -, hcut⟩ := mem_apLevels183.mp hℓ
    exact Finset.mem_Icc.mpr ⟨le_trans (by norm_num : (1 : ℕ) ≤ 3) h3, hcut⟩
  have hmono : (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹) ≤
      ∑ ℓ ∈ Finset.Icc 1 (levelCut172 X), (ℓ : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ℓ _ _ => by positivity)
  have hharm : (∑ ℓ ∈ Finset.Icc 1 (levelCut172 X), (ℓ : ℝ)⁻¹) =
      (harmonic (levelCut172 X) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [hharm] at hmono
  have hcut_le : ((levelCut172 X : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have hnn : (0 : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 :=
      div_nonneg (Real.sqrt_nonneg _) (by positivity)
    refine (Nat.floor_le hnn).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hlog3 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 := by
      calc (1 : ℝ) = 1 ^ 3 := by norm_num
        _ ≤ (Real.log (X : ℝ)) ^ 3 := pow_le_pow_left₀ zero_le_one hlog1 3
    calc Real.sqrt (X : ℝ) = Real.sqrt (X : ℝ) * 1 := by ring
      _ ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left hlog3 (Real.sqrt_nonneg _)
  have hlogcut : Real.log ((levelCut172 X : ℕ) : ℝ) ≤ Real.log (X : ℝ) / 2 := by
    rcases Nat.eq_zero_or_pos (levelCut172 X) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      have : (0 : ℝ) ≤ Real.log (X : ℝ) := by linarith
      linarith
    · refine (Real.log_le_log (by positivity) hcut_le).trans ?_
      rw [Real.log_sqrt (Nat.cast_nonneg X)]
  have hfinal : (harmonic (levelCut172 X) : ℝ) ≤ 1 + Real.log ((levelCut172 X : ℕ) : ℝ) :=
    harmonic_le_one_add_log _
  linarith

/-- `∑_{ℓ ∈ apLevels183 X} (1/ℓ)·(4/(ℓ−1)) ≤ 8`: at prime levels
`ℓ ≥ 3`, `1/(ℓ(ℓ−1)) ≤ 1/(ℓ−1)²`, and the shifted sum is bounded by
`∑_{n≥2} 1/n² ≤ 1` (`sum_inv_sq_le`). -/
theorem sum_inv_mul_pred_le183 {X : ℕ} :
    (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * (4 / ((ℓ : ℝ) - 1))) ≤ 8 := by
  classical
  have hterm : ∀ ℓ ∈ apLevels183 X,
      (ℓ : ℝ)⁻¹ * (4 / ((ℓ : ℝ) - 1)) ≤ 4 * (1 / ((ℓ : ℝ) - 1) ^ 2) := by
    intro ℓ hℓ
    have h3 : 3 ≤ ℓ := three_le_of_mem_apLevels183 hℓ
    have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
    have h0 : (0 : ℝ) < (ℓ : ℝ) := by linarith
    have h1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
    have hle : (ℓ : ℝ) - 1 ≤ (ℓ : ℝ) := by linarith
    have h2 : ((ℓ : ℝ) - 1) ^ 2 ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hle (by linarith)
    have heq1 : (ℓ : ℝ)⁻¹ * (4 / ((ℓ : ℝ) - 1)) = 4 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
      field_simp
    have heq2 : 4 * (1 / ((ℓ : ℝ) - 1) ^ 2) = 4 / ((ℓ : ℝ) - 1) ^ 2 := by ring
    rw [heq1, heq2]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
  have hsum_le : (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * (4 / ((ℓ : ℝ) - 1))) ≤
      ∑ ℓ ∈ apLevels183 X, 4 * (1 / ((ℓ : ℝ) - 1) ^ 2) := Finset.sum_le_sum hterm
  -- shift `ℓ ↦ ℓ − 1` and compare with `∑_{n ≥ 2} 1/n² ≤ 1`
  have hshift : (∑ ℓ ∈ apLevels183 X, 4 * (1 / ((ℓ : ℝ) - 1) ^ 2)) =
      ∑ ℓ ∈ apLevels183 X, 4 * (1 / (((ℓ - 1 : ℕ) : ℝ)) ^ 2) := by
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    have h1 : 1 ≤ ℓ := by have := three_le_of_mem_apLevels183 hℓ; omega
    rw [Nat.cast_sub h1]
    norm_num
  have himg : (∑ m ∈ (apLevels183 X).image (fun ℓ : ℕ => ℓ - 1), 4 * (1 / (m : ℝ) ^ 2)) =
      ∑ ℓ ∈ apLevels183 X, 4 * (1 / (((ℓ - 1 : ℕ) : ℝ)) ^ 2) := by
    rw [Finset.sum_image (f := fun m : ℕ => 4 * (1 / (m : ℝ) ^ 2))
      (g := fun ℓ : ℕ => ℓ - 1) (fun a ha b hb hab => by
        have ha3 : 3 ≤ a := three_le_of_mem_apLevels183 ha
        have hb3 : 3 ≤ b := three_le_of_mem_apLevels183 hb
        have h : a - 1 + 1 = b - 1 + 1 := by
          have hab' : a - 1 = b - 1 := hab
          rw [hab']
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ a),
          Nat.sub_add_cancel (by omega : 1 ≤ b)] at h)]
  have hsub : (apLevels183 X).image (fun ℓ : ℕ => ℓ - 1) ⊆
      Finset.Icc 2 (levelCut172 X - 1) := by
    intro m hm
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hm
    have h3 : 3 ≤ ℓ := three_le_of_mem_apLevels183 hℓ
    have hcut : ℓ ≤ levelCut172 X :=
      (Finset.mem_Icc.mp (apLevels183_subset_Icc183 X hℓ)).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsq : (∑ m ∈ (apLevels183 X).image (fun ℓ : ℕ => ℓ - 1), 4 * (1 / (m : ℝ) ^ 2)) ≤ 4 := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun m _ _ => by positivity : ∀ m ∈ Finset.Icc 2 (levelCut172 X - 1),
        m ∉ (apLevels183 X).image (fun ℓ : ℕ => ℓ - 1) → 0 ≤ 4 * (1 / (m : ℝ) ^ 2))
    have h1 : (∑ m ∈ Finset.Icc 2 (levelCut172 X - 1), 1 / (m : ℝ) ^ 2) ≤ 1 := by
      have := sum_inv_sq_le (y₀ := 1) (M := levelCut172 X - 1) le_rfl
      simpa using this
    calc (∑ m ∈ (apLevels183 X).image (fun ℓ : ℕ => ℓ - 1), 4 * (1 / (m : ℝ) ^ 2))
        ≤ ∑ m ∈ Finset.Icc 2 (levelCut172 X - 1), 4 * (1 / (m : ℝ) ^ 2) := hle
      _ = 4 * (∑ m ∈ Finset.Icc 2 (levelCut172 X - 1), 1 / (m : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 4 := by norm_num
  refine hsum_le.trans ?_
  rw [hshift, ← himg]
  linarith

/-- **Main-term sum:** `∑_{ℓ ∈ apLevels183 X} ℓ⁻¹·(4/(ℓ−1))·X/log²X ≤
8X/log²X`, from `sum_inv_mul_pred_le183`. -/
theorem sum_main_term_le183 {X : ℕ} :
    (∑ ℓ ∈ apLevels183 X,
        (ℓ : ℝ)⁻¹ * (4 / ((ℓ : ℝ) - 1)) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
      ≤ 8 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have hfac : (∑ ℓ ∈ apLevels183 X,
        (ℓ : ℝ)⁻¹ * (4 / ((ℓ : ℝ) - 1)) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
      = (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * (4 / ((ℓ : ℝ) - 1)))
        * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    rw [Finset.sum_mul]
  rw [hfac]
  have hXnn : (0 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
    div_nonneg (Nat.cast_nonneg X) (by positivity)
  calc (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * (4 / ((ℓ : ℝ) - 1)))
        * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
      ≤ 8 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right sum_inv_mul_pred_le183 hXnn
    _ = 8 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-- **`√X` residual:** `∑_{ℓ ∈ apLevels183 X} ℓ⁻¹·11√X ≤ X/log²X`
eventually, since `∑ 1/ℓ ≤ 2logX` and `22 log³X ≤ √X` for large `X`
(`eventually_log_pow_le_sqrt172`). -/
theorem sum_sqrt_apLevels_le183 :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * (11 * Real.sqrt (X : ℝ))) ≤
        (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨X₁, hX₁⟩ := eventually_log_pow_le_sqrt172 (n := 3) (by norm_num)
    (ε' := 1 / 22) (by norm_num)
  refine ⟨max X₁ 8, fun X hX => ?_⟩
  have hXX₁ : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX8 : 8 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hlog1, hlog3⟩ := hX₁ X hXX₁
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hsum := sum_inv_apLevels_le183 hX8
  have hfac : (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * (11 * Real.sqrt (X : ℝ)))
      = (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹) * (11 * Real.sqrt (X : ℝ)) := by
    rw [Finset.sum_mul]
  rw [hfac]
  have hstep : (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹) * (11 * Real.sqrt (X : ℝ))
      ≤ (2 * Real.log (X : ℝ)) * (11 * Real.sqrt (X : ℝ)) :=
    mul_le_mul_of_nonneg_right hsum (by positivity)
  refine hstep.trans ?_
  have hkey : 22 * (Real.log (X : ℝ)) ^ 3 ≤ Real.sqrt (X : ℝ) := by
    have := mul_le_mul_of_nonneg_right hlog3 (by norm_num : (0 : ℝ) ≤ 22)
    linarith
  have hgoal : 22 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤
      (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg X)
    have hmul := mul_le_mul_of_nonneg_right hkey (Real.sqrt_nonneg (X : ℝ))
    rw [hsq] at hmul
    calc 22 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ 2
        = 22 * (Real.log (X : ℝ)) ^ 3 * Real.sqrt (X : ℝ) := by ring
      _ ≤ (X : ℝ) := hmul
  calc (2 * Real.log (X : ℝ)) * (11 * Real.sqrt (X : ℝ))
      = 22 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by ring
    _ ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := hgoal

/-! ## 3. The ψ-rate input at modulus `2ℓ` -/

/-- **Non-principal character sum at modulus `2ℓ` (Phase 183):**
`∑_{χ ≠ 1} ‖ψ(X, χ)‖`. This is the term that a Bombieri–Vinogradov input
has to control (summed over `ℓ`). -/
noncomputable def nonPrincipalCharSum183 (X ℓ : ℕ) : ℝ :=
  ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (2 * ℓ) => χ ≠ 1), ‖psiChi X χ‖

/-- **Principal character at level `2ℓ` vs `ψ(X)` (Phase 183):**
`‖ψ(X, 1) − ψ(X)‖ ≤ 3 log X`. The trivial character keeps exactly the prime
powers coprime to `2ℓ`; the removed von Mangoldt mass is
`≤ ω(2ℓ)·log X ≤ 3 log X` (`sum_vonMangoldt_filter_not_coprime_le174`). -/
theorem norm_psiChi_one_sub_psiNat183 {ℓ : ℕ} (hℓ : ℓ.Prime) (X : ℕ) :
    ‖psiChi X (1 : DirichletCharacter ℂ (2 * ℓ)) - ((psiNat173 X : ℝ) : ℂ)‖
      ≤ 3 * Real.log (X : ℝ) := by
  have hne : NeZero (2 * ℓ) := ⟨by have := hℓ.two_le; omega⟩
  have hpt : ∀ n : ℕ, (1 : DirichletCharacter ℂ (2 * ℓ)) (n : ZMod (2 * ℓ))
      = if n.Coprime (2 * ℓ) then (1 : ℂ) else 0 := by
    intro n
    by_cases h : n.Coprime (2 * ℓ)
    · rw [ite_eq_left h]
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n (2 * ℓ)).mpr h)
    · rw [ite_eq_right h]
      exact MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime n (2 * ℓ)).not.mpr h)
  have hpsi : psiChi X (1 : DirichletCharacter ℂ (2 * ℓ)) =
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.Coprime (2 * ℓ)),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
    unfold psiChi
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    rw [hpt n]
    by_cases h : n.Coprime (2 * ℓ)
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have hpsiNat : ((psiNat173 X : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 X, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
    rw [psiNat173]
    push_cast
    rfl
  have hdiff : psiChi X (1 : DirichletCharacter ℂ (2 * ℓ)) - ((psiNat173 X : ℝ) : ℂ)
      = -∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n.Coprime (2 * ℓ)),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
    rw [hpsi, hpsiNat]
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.Icc 1 X)
      (p := fun n => n.Coprime (2 * ℓ))
      (f := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
    rw [← hsplit]
    ring
  rw [hdiff, norm_neg]
  have hω : ((2 * ℓ).primeFactors.card : ℝ) ≤ 3 := by
    exact_mod_cast primeFactors_two_mul_prime_card_le174 hℓ
  have hlogX : (0 : ℝ) ≤ Real.log (X : ℝ) := by
    rcases Nat.eq_zero_or_pos X with hX | hX
    · subst hX
      simp
    · exact Real.log_nonneg (by exact_mod_cast hX)
  calc ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n.Coprime (2 * ℓ)),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖
      ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n.Coprime (2 * ℓ)),
          ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ = ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n.Coprime (2 * ℓ)),
          ArithmeticFunction.vonMangoldt n := by
        apply Finset.sum_congr rfl
        intro n _
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    _ ≤ ((2 * ℓ).primeFactors.card : ℝ) * Real.log (X : ℝ) :=
        sum_vonMangoldt_filter_not_coprime_le174
    _ ≤ 3 * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hω hlogX

/-- **Endpoint ψ-deviation at modulus `2ℓ` (Phase 183):** from the ψ-rate
`psiRate173` (named input, Phase 173/179) and the principal-character
comparison,
`|ψ(X;2ℓ,1) − X/φ(2ℓ)| ≤ C·X/((ℓ−1)log²X) + (∑_{χ≠1}‖ψ(X,χ)‖)/(ℓ−1) + 6logX`.

The `(ℓ−1)⁻¹ = φ(2ℓ)⁻¹` grading is the point: the principal part of the
deviation is weighted by `φ(2ℓ)`, so it becomes summable over `ℓ`. -/
theorem psiAP_two_mul_prime_dev183 (hpsi : psiRate173) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      |psiAP X (2 * ℓ) 1 - (X : ℝ) / ((2 * ℓ).totient : ℝ)| ≤
        C * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2)
          + nonPrincipalCharSum183 X ℓ / ((ℓ : ℝ) - 1)
          + 6 * Real.log (X : ℝ) := by
  obtain ⟨C, hC, X₀, hX₀⟩ := hpsi
  have hne : NeZero (2 * ℓ) := ⟨by have := hℓ.two_le; omega⟩
  have hφeq : ((2 * ℓ).totient : ℝ) = (ℓ : ℝ) - 1 := by
    rw [totient_two_mul_prime172 hℓ hℓ3, Nat.cast_sub hℓ.one_le]
    norm_num
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
  have hφpos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  refine ⟨C, hC, max X₀ 2, fun X hX => ?_⟩
  have hXX₀ : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX
  have hψ := hX₀ X hXX₀
  have hlogX : (0 : ℝ) ≤ Real.log (X : ℝ) := by
    rcases Nat.eq_zero_or_pos X with hX0 | hX0
    · subst hX0
      simp
    · exact Real.log_nonneg (by exact_mod_cast hX0)
  have havg : ((psiAP X (2 * ℓ) 1 : ℝ) : ℂ) =
      ((2 * ℓ).totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ (2 * ℓ), psiChi X χ :=
    psiAP_one_eq_avg_sum_char174 X
  have hsplit : (∑ χ : DirichletCharacter ℂ (2 * ℓ), psiChi X χ) - (X : ℂ)
      = (psiChi X (1 : DirichletCharacter ℂ (2 * ℓ)) - ((psiNat173 X : ℝ) : ℂ))
        + (((psiNat173 X : ℝ) : ℂ) - (X : ℂ))
        + ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (2 * ℓ) => χ ≠ 1),
            psiChi X χ := by
    have h1 : (∑ χ : DirichletCharacter ℂ (2 * ℓ), psiChi X χ)
        = psiChi X (1 : DirichletCharacter ℂ (2 * ℓ)) + ∑ χ ∈ Finset.univ.filter
            (fun χ : DirichletCharacter ℂ (2 * ℓ) => χ ≠ 1), psiChi X χ := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun χ : DirichletCharacter ℂ (2 * ℓ) => χ ≠ 1)
        (f := fun χ => psiChi X χ)]
      have hset : Finset.univ.filter (fun χ : DirichletCharacter ℂ (2 * ℓ) => ¬ χ ≠ 1)
          = {1} := by
        ext χ
        simp
      rw [hset, Finset.sum_singleton]
      ring
    rw [h1]
    ring
  have hkey : ‖((psiAP X (2 * ℓ) 1 : ℝ) : ℂ) - (X : ℂ) / ((2 * ℓ).totient : ℂ)‖
      ≤ ((2 * ℓ).totient : ℝ)⁻¹ *
        (‖psiChi X (1 : DirichletCharacter ℂ (2 * ℓ)) - ((psiNat173 X : ℝ) : ℂ)‖
          + |psiNat173 X - (X : ℝ)| + nonPrincipalCharSum183 X ℓ) := by
    have hEq : ((psiAP X (2 * ℓ) 1 : ℝ) : ℂ) - (X : ℂ) / ((2 * ℓ).totient : ℂ)
        = ((2 * ℓ).totient : ℂ)⁻¹ *
            ((∑ χ : DirichletCharacter ℂ (2 * ℓ), psiChi X χ) - (X : ℂ)) := by
      rw [havg]
      ring
    rw [hEq, norm_mul]
    have hnorm : ‖((2 * ℓ).totient : ℂ)⁻¹‖ = ((2 * ℓ).totient : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_natCast]
    rw [hnorm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans ?_
      have hnormX : ‖((psiNat173 X : ℝ) : ℂ) - (X : ℂ)‖ = |psiNat173 X - (X : ℝ)| := by
        have h : ((psiNat173 X : ℝ) : ℂ) - (X : ℂ) = ((psiNat173 X - (X : ℝ) : ℝ) : ℂ) := by
          push_cast
          ring
        rw [h, Complex.norm_real, Real.norm_eq_abs]
      rw [hnormX]
    · exact norm_sum_le _ _
  have hreal : |psiAP X (2 * ℓ) 1 - (X : ℝ) / ((2 * ℓ).totient : ℝ)|
      = ‖((psiAP X (2 * ℓ) 1 : ℝ) : ℂ) - (X : ℂ) / ((2 * ℓ).totient : ℂ)‖ := by
    have hcast : ((psiAP X (2 * ℓ) 1 : ℝ) : ℂ) - (X : ℂ) / ((2 * ℓ).totient : ℂ)
        = ((psiAP X (2 * ℓ) 1 - (X : ℝ) / ((2 * ℓ).totient : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [hreal]
  refine hkey.trans ?_
  rw [hφeq]
  have h1 : ((ℓ : ℝ) - 1)⁻¹ *
      ‖psiChi X (1 : DirichletCharacter ℂ (2 * ℓ)) - ((psiNat173 X : ℝ) : ℂ)‖
      ≤ 6 * Real.log (X : ℝ) := by
    have hle : ((ℓ : ℝ) - 1)⁻¹ ≤ (1 : ℝ) := by
      rw [inv_le_one₀ hφpos]
      linarith
    have h3log : (0 : ℝ) ≤ 3 * Real.log (X : ℝ) := by linarith
    calc ((ℓ : ℝ) - 1)⁻¹ *
          ‖psiChi X (1 : DirichletCharacter ℂ (2 * ℓ)) - ((psiNat173 X : ℝ) : ℂ)‖
        ≤ ((ℓ : ℝ) - 1)⁻¹ * (3 * Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (norm_psiChi_one_sub_psiNat183 hℓ X) (by positivity)
      _ ≤ 1 * (3 * Real.log (X : ℝ)) := mul_le_mul_of_nonneg_right hle h3log
      _ ≤ 6 * Real.log (X : ℝ) := by linarith
  have h2 : ((ℓ : ℝ) - 1)⁻¹ * |psiNat173 X - (X : ℝ)|
      ≤ C * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2) := by
    calc ((ℓ : ℝ) - 1)⁻¹ * |psiNat173 X - (X : ℝ)|
        ≤ ((ℓ : ℝ) - 1)⁻¹ * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hψ (by positivity)
      _ = C * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2) := by
        have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := ne_of_gt hφpos
        have hlog : Real.log (X : ℝ) ≠ 0 := by
          apply Real.log_ne_zero_of_pos_of_ne_one
          · exact_mod_cast (by omega : 0 < X)
          · exact_mod_cast (by omega : X ≠ 1)
        field_simp
  have h3 : ((ℓ : ℝ) - 1)⁻¹ * nonPrincipalCharSum183 X ℓ
      = nonPrincipalCharSum183 X ℓ / ((ℓ : ℝ) - 1) := by ring
  linarith [h1, h2, h3]

/-! ## 4. `apFinset169` is `π(X;2ℓ,1)` minus the exception finset -/

/-- **`apFinset169` vs `π(X;2ℓ,1)` (Phase 183):** for prime `ℓ`,
`apFinset169 X ℓ E = #{p ≤ X : p prime, p ≡ 1 [MOD 2ℓ]} \ E`. The congruence
`2ℓ ∣ p − 1` is `p ≡ 1 [MOD 2ℓ]` (`Nat.modEq_iff_dvd'`, for `p ≥ 1`). -/
theorem apFinset169_eq_piAP_sdiff183 {X ℓ : ℕ} (_hℓ : ℓ.Prime) (E : Finset ℕ) :
    apFinset169 X ℓ E =
      ((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p ≡ 1 [MOD 2 * ℓ])) \ E := by
  ext p
  rw [mem_apFinset169, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hp2, hpX, hpp, hpE, hdvd⟩
    refine ⟨⟨⟨by omega, hpX⟩, hpp, ?_⟩, hpE⟩
    exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mpr hdvd).symm
  · rintro ⟨⟨⟨hp1, hpX⟩, hpp, hmod⟩, hpE⟩
    exact ⟨hpp.two_le, hpX, hpp, hpE,
      (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp hmod.symm⟩

/-- **Card comparison (Phase 183):** for prime `ℓ`,
`|#apFinset169 X ℓ E − π(X;2ℓ,1)| ≤ #E` (removing the exception finset). -/
theorem apFinset169_card_sub_piAP_le183 {X ℓ : ℕ} (hℓ : ℓ.Prime) (E : Finset ℕ) :
    |((apFinset169 X ℓ E).card : ℝ) - (piAP X (2 * ℓ) 1 : ℝ)| ≤ (E.card : ℝ) := by
  have heq := apFinset169_eq_piAP_sdiff183 (X := X) hℓ E
  have hpi : piAP X (2 * ℓ) 1 =
      ((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p ≡ 1 [MOD 2 * ℓ])).card := rfl
  have h1 : (apFinset169 X ℓ E).card ≤ piAP X (2 * ℓ) 1 := by
    rw [hpi, heq]
    exact Finset.card_le_card (Finset.sdiff_subset ..)
  have h2 : piAP X (2 * ℓ) 1 ≤ (apFinset169 X ℓ E).card + E.card := by
    rw [hpi, heq]
    exact Finset.card_le_card_sdiff_add_card
  have h1R : ((apFinset169 X ℓ E).card : ℝ) ≤ (piAP X (2 * ℓ) 1 : ℝ) := by
    exact_mod_cast h1
  have h2R : (piAP X (2 * ℓ) 1 : ℝ) ≤ ((apFinset169 X ℓ E).card : ℝ) + (E.card : ℝ) := by
    have h : ((piAP X (2 * ℓ) 1 : ℕ) : ℝ) ≤ (((apFinset169 X ℓ E).card + E.card : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h
    linarith
  have hEnn : (0 : ℝ) ≤ (E.card : ℝ) := Nat.cast_nonneg _
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- **Per-level AP deviation through `π(X;2ℓ,1)` (Phase 183):** for prime
`ℓ ≥ 3` and `k ≠ 0`, if the `π` deviation at modulus `2ℓ` is at most `E`,
then `apDev172 X ℓ k ≤ (3/(2ℓ))·E + (3/(2ℓ))·(4 + ω(k))`
(with `ω(k) = #(primeFactors |k|)`), using `#E4' ≤ 2`, `#Ek' ≤ 2 + ω(k)`
(`card_E4'_le`, `card_Ek'_le`). -/
theorem apDev172_le_conv183 {X ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0)
    {E : ℝ} (hconv : |(piAP X (2 * ℓ) 1 : ℝ) -
      (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| ≤ E) :
    apDev172 X ℓ k ≤ (3 / (2 * (ℓ : ℝ))) * E +
      (3 / (2 * (ℓ : ℝ))) * (4 + (k.natAbs.primeFactors.card : ℝ)) := by
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
  have hφpos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have hk4 : (E4' ℓ k).card ≤ 2 := card_E4'_le hℓ hk
  have hkK : (Ek' ℓ k).card ≤ 2 + k.natAbs.primeFactors.card := card_Ek'_le hℓ hk
  have hdev4 : |(((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) -
      (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| ≤ E + 2 := by
    have h4 := apFinset169_card_sub_piAP_le183 (X := X) hℓ (E4' ℓ k)
    have htri : |(((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) -
        (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| ≤
      |(((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) - (piAP X (2 * ℓ) 1 : ℝ)| +
        |(piAP X (2 * ℓ) 1 : ℝ) - (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| := by
      have heq : ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) -
          (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ)) =
          (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) - (piAP X (2 * ℓ) 1 : ℝ)) +
            ((piAP X (2 * ℓ) 1 : ℝ) - (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))) := by ring
      rw [heq]
      exact abs_add_le _ _
    have h4R : ((E4' ℓ k).card : ℝ) ≤ 2 := by exact_mod_cast hk4
    linarith
  have hdevK : |(((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) -
      (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| ≤
      E + (2 + (k.natAbs.primeFactors.card : ℝ)) := by
    have hK := apFinset169_card_sub_piAP_le183 (X := X) hℓ (Ek' ℓ k)
    have htri : |(((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) -
        (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| ≤
      |(((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) - (piAP X (2 * ℓ) 1 : ℝ)| +
        |(piAP X (2 * ℓ) 1 : ℝ) - (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| := by
      have heq : ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) -
          (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ)) =
          (((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) - (piAP X (2 * ℓ) 1 : ℝ)) +
            ((piAP X (2 * ℓ) 1 : ℝ) - (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))) := by ring
      rw [heq]
      exact abs_add_le _ _
    have hKR : ((Ek' ℓ k).card : ℝ) ≤ 2 + (k.natAbs.primeFactors.card : ℝ) := by
      exact_mod_cast hkK
    linarith
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hw : (ℓ : ℝ)⁻¹ + (2 * (ℓ : ℝ))⁻¹ = 3 / (2 * (ℓ : ℝ)) := by
    field_simp
    ring
  unfold apDev172
  calc (ℓ : ℝ)⁻¹ * |(((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) -
        (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
      (2 * (ℓ : ℝ))⁻¹ * |(((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) -
        (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))|
      ≤ (ℓ : ℝ)⁻¹ * (E + 2) + (2 * (ℓ : ℝ))⁻¹ * (E + (2 + (k.natAbs.primeFactors.card : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left hdev4 (by positivity))
          (mul_le_mul_of_nonneg_left hdevK (by positivity))
    _ ≤ (3 / (2 * (ℓ : ℝ))) * E +
          (3 / (2 * (ℓ : ℝ))) * (4 + (k.natAbs.primeFactors.card : ℝ)) := by
        rw [← hw]
        have hℓinv : (0 : ℝ) ≤ (ℓ : ℝ)⁻¹ := by positivity
        have hω : (0 : ℝ) ≤ (k.natAbs.primeFactors.card : ℝ) := Nat.cast_nonneg _
        have h2ℓinv : (0 : ℝ) ≤ (2 * (ℓ : ℝ))⁻¹ := by positivity
        nlinarith

/-! ## 5. Conditional assembly of `APDevSmallHyp172` -/

/-- **`∑_{ℓ ∈ apLevels183 X} 1/(ℓ(ℓ−1)) ≤ 2`** (from
`sum_inv_mul_pred_le183`). -/
theorem sum_inv_mul_pred_one183 {X : ℕ} :
    (∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹) ≤ 2 := by
  have h := sum_inv_mul_pred_le183 (X := X)
  have heq : ∀ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹
      = (1 / 4) * ((ℓ : ℝ)⁻¹ * (4 / ((ℓ : ℝ) - 1))) := by
    intro ℓ hℓ
    have h3 : 3 ≤ ℓ := three_le_of_mem_apLevels183 hℓ
    have h1 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    have h2 : (0 : ℝ) < (ℓ : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
      linarith
    field_simp
  calc (∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹)
      = ∑ ℓ ∈ apLevels183 X, (1 / 4) * ((ℓ : ℝ)⁻¹ * (4 / ((ℓ : ℝ) - 1))) :=
        Finset.sum_congr rfl heq
    _ = (1 / 4) * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * (4 / ((ℓ : ℝ) - 1))) := by
        rw [Finset.mul_sum]
    _ ≤ (1 / 4) * 8 := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 2 := by norm_num

/-- **Core algebraic step of the graded conversion (Phase 183):** for
`c, t, P ≥ 0` and `L ≥ 1`, `L2 ≥ 1/2`,
`(cP + t + 6L)/L + (cP + t + 6L)/L2 ≤ (3c + 2)P + 3t + 18L`.
This is `E/logX + E/log2` with `E = cP + t + 6logX`, using
`1/logX ≤ 1`, `1/log2 ≤ 2` and `6 = 6logX/logX`. -/
theorem conversion_core183 {c t L L2 P : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hL : 1 ≤ L) (hL2 : (1 : ℝ) / 2 ≤ L2) (hP : 0 ≤ P) :
    (c * P + t + 6 * L) / L + (c * P + t + 6 * L) / L2
      ≤ (3 * c + 2) * P + 3 * t + 18 * L := by
  have hLpos : 0 < L := by linarith
  have hL2pos : 0 < L2 := by linarith
  have h1 : 1 / L ≤ 1 := by rw [div_le_one hLpos]; linarith
  have h2 : 1 / L2 ≤ 2 := by rw [div_le_iff₀ hL2pos]; linarith
  have hsum : 1 / L + 1 / L2 ≤ 3 := by linarith
  have hE0 : 0 ≤ c * P + t + 6 * L := by nlinarith
  have heq : (c * P + t + 6 * L) / L + (c * P + t + 6 * L) / L2
      = (c * P + t + 6 * L) * (1 / L + 1 / L2) := by ring
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_left hsum hE0
  nlinarith [hmul]

/-- **Named graded `ψ`/AP input (Phase 183; open).** For every small level
`ℓ`, the `∀ n ≤ X` deviation `PsiAPDevBound175 X (2ℓ) 1 E` holds with `E`
graded by `φ(2ℓ) = ℓ−1`, plus an abstract per-level character term `T X ℓ`.

This is the `∀ n` strengthening of the endpoint bound
`psiAP_two_mul_prime_dev183` (which only controls `n = X`): the Abel
integral in `piAP_sub_main_le_phi176` samples every `n ≤ X`, so the
character-sum term must be dominated uniformly in `n`. Controlling
`T` is the job of a Bombieri–Vinogradov input (see `BVLevelSum183`). -/
def GradedPsiAPDevHyp183 (C : ℝ) (T : ℕ → ℕ → ℝ) : Prop :=
  ∀ X : ℕ, ∀ ℓ ∈ apLevels183 X,
    PsiAPDevBound175 X (2 * ℓ) 1
      (C * ((X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2)) + T X ℓ
        + 6 * Real.log (X : ℝ))

/-- **Named BV-type input in summed form (Phase 183; BV-strength).** The
`ℓ`-summed, `ℓ⁻¹`-weighted abstract character term is `O(X/log²X)`.

This is the form in which Bombieri–Vinogradov is consumed by
`APDevSmallHyp172`: `BVChi166 A C` bounds
`∑_{q ≤ Q} ∑^*_χ ‖ψ(X,χ)‖/φ(q) ≤ C·X/(logX)^A`, and with
`T X ℓ = nonPrincipalCharSum183 X ℓ/(ℓ−1)` the comparison of the
non-principal characters mod `2ℓ` with their primitive associates at
conductor `ℓ` (Phase 174 grouping) reduces this sum to BV at
`Q = levelCut172 X`; the levels `d = 2, 2ℓ` in the conductor grouping carry
no primitive characters. That last fact (no primitive characters of level
`2` or `2ℓ`, `ℓ` odd) is not formalized in the tree. -/
def BVLevelSum183 (C : ℝ) (T : ℕ → ℕ → ℝ) : Prop :=
  ∀ X : ℕ, (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * T X ℓ) ≤
    C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Final numeric comparison (Phase 183):** the four summed bounds add up to
the constant of `APDevSmallHyp172`. -/
theorem final_numeric183 (a b c d P Cψ CBV ω : ℝ)
    (h1 : a ≤ 3 * (3 * Cψ + 6) * P) (h2 : b ≤ 9 / 2 * CBV * P)
    (h3 : c ≤ (54 + 33) * P) (h4 : d ≤ 3 * (4 + ω) * P)
    (h5 : 0 ≤ Cψ * P) (h6 : 0 ≤ CBV * P) (h7 : 0 ≤ P) :
    a + b + c + d ≤ (10 * Cψ + 10 * CBV + 200 + 3 * (4 + ω)) * P := by
  linarith

/-- **Assembly of `APDevSmallHyp172` from the graded `ψ`/AP input and the
BV-type sum (Phase 183).** With `T` nonnegative and `Cψ, CBV` controlling
the graded principal/character parts, `APDevSmallHyp172 k` holds for every
`k ≠ 0`.

The proof multiplies the per-level conversion
`apDev172_le_conv183 ∘ piAP_sub_main_le_phi176` by the `ℓ⁻¹` weights, uses
`∑ 1/(ℓ(ℓ−1)) ≤ 2`, `∑ 1/ℓ ≤ 2logX` and the `X/log²X` thresholds from
`eventually_log_pow_le_sqrt172`. -/
theorem APDevSmallHyp172_of_graded183 {Cψ CBV : ℝ} (hCψ : 0 ≤ Cψ)
    {T : ℕ → ℕ → ℝ} (hT : ∀ X ℓ, 0 ≤ T X ℓ) (hdev : GradedPsiAPDevHyp183 Cψ T)
    (hBV : BVLevelSum183 CBV T) {k : ℤ} (hk : k ≠ 0) : APDevSmallHyp172 k := by
  have hCBV : 0 ≤ CBV := by
    have h16 := hBV 16
    have h0 : (0 : ℝ) ≤ ∑ ℓ ∈ apLevels183 16, (ℓ : ℝ)⁻¹ * T 16 ℓ :=
      Finset.sum_nonneg fun ℓ _ => mul_nonneg (by positivity) (hT 16 ℓ)
    have hlog : (0 : ℝ) < (Real.log (16 : ℝ)) ^ 2 := by positivity
    have hprod : (0 : ℝ) ≤ CBV * (16 : ℝ) / (Real.log (16 : ℝ)) ^ 2 := le_trans h0 h16
    have h2 : (0 : ℝ) ≤ CBV * 16 := by
      rcases div_nonneg_iff.mp hprod with ⟨h, -⟩ | ⟨-, hb⟩
      · exact h
      · linarith
    nlinarith
  obtain ⟨X₁, hX₁⟩ := eventually_log_pow_le_sqrt172 (n := 4) (by norm_num)
    (ε' := 1) (by norm_num)
  refine ⟨10 * Cψ + 10 * CBV + 200 + 3 * (4 + (k.natAbs.primeFactors.card : ℝ)),
    by positivity, max X₁ 16, fun X hX => ?_⟩
  have hXX₁ : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX16 : 16 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hlog1, hlog4⟩ := hX₁ X hXX₁
  have hX2 : 2 ≤ X := by omega
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2 : (0 : ℝ) < (Real.log (X : ℝ)) ^ 2 := by positivity
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ X))
  have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg X)
  have hsqrtX : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
    nlinarith [hsq, hsqrt1, Real.sqrt_nonneg (X : ℝ)]
  have hlog3 : (Real.log (X : ℝ)) ^ 3 ≤ Real.sqrt (X : ℝ) := by
    have hle : (Real.log (X : ℝ)) ^ 3 ≤ (Real.log (X : ℝ)) ^ 4 :=
      pow_le_pow_right₀ hlog1 (by norm_num)
    linarith
  have hlog4le : (Real.log (X : ℝ)) ^ 4 ≤ (X : ℝ) := by linarith
  have hlog_sq_le : (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [le_div_iff₀ hlog2]
    nlinarith [hlog4le]
  have hlog_le : Real.log (X : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [le_div_iff₀ hlog2]
    nlinarith [hlog3, hsqrtX, hlogpos]
  have hlog_le_sqrt : Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤
      (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [le_div_iff₀ hlog2]
    nlinarith [hlog3, hsq, hsqrt1]
  -- per-level bound
  have hA0 : ∀ ℓ ∈ apLevels183 X,
      (0 : ℝ) ≤ (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2) := by
    intro ℓ hℓ
    have h3 : 3 ≤ ℓ := three_le_of_mem_apLevels183 hℓ
    have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
      linarith
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hper : ∀ ℓ ∈ apLevels183 X, apDev172 X ℓ k ≤
      (3 / (2 * (ℓ : ℝ))) * ((3 * Cψ + 6) *
          ((X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2))
        + 3 * T X ℓ + (18 * Real.log (X : ℝ) + 11 * Real.sqrt (X : ℝ)))
      + (3 / (2 * (ℓ : ℝ))) * (4 + (k.natAbs.primeFactors.card : ℝ)) := by
    intro ℓ hℓ
    have hprime := prime_of_mem_apLevels183 hℓ
    have h3 := three_le_of_mem_apLevels183 hℓ
    have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
      linarith
    have hAℓ := hA0 ℓ hℓ
    have hconv := hdev X ℓ hℓ
    have hφ : ((2 * ℓ).totient : ℝ) = (ℓ : ℝ) - 1 := by
      rw [totient_two_mul_prime172 hprime h3, Nat.cast_sub hprime.one_le]
      norm_num
    have hpi := piAP_sub_main_le_phi176 hX2 (by omega : 1 ≤ 2 * ℓ) hconv
    rw [hφ] at hpi
    have hcore := conversion_core183 (c := Cψ) (t := T X ℓ) (L := Real.log (X : ℝ))
      (L2 := Real.log 2) (P := (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2))
      hCψ (hT X ℓ) hlog1 log_two_ge_half175 hAℓ
    have h4A : 4 / ((ℓ : ℝ) - 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
        = 4 * ((X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2)) := by
      field_simp
    have hpi' : |(piAP X (2 * ℓ) 1 : ℝ) -
        (X : ℝ) / (((ℓ : ℝ) - 1) * Real.log (X : ℝ))| ≤
        (3 * Cψ + 6) * ((X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2))
          + 3 * T X ℓ + (18 * Real.log (X : ℝ) + 11 * Real.sqrt (X : ℝ)) := by
      refine hpi.trans ?_
      rw [h4A]
      linarith [hcore]
    exact apDev172_le_conv183 hprime h3 hk hpi'
  have hsum := Finset.sum_le_sum hper
  have hA_le : (∑ ℓ ∈ apLevels183 X,
        (3 / (2 * (ℓ : ℝ))) * ((3 * Cψ + 6) *
          ((X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2))))
      ≤ 3 * (3 * Cψ + 6) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have hfac : (∑ ℓ ∈ apLevels183 X,
          (3 / (2 * (ℓ : ℝ))) * ((3 * Cψ + 6) *
            ((X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2))))
        = ((3 / 2) * (3 * Cψ + 6) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
          * (∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ℓ hℓ
      have h3 : 3 ≤ ℓ := three_le_of_mem_apLevels183 hℓ
      have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
        have : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
        exact ne_of_gt this
      have hℓ0 : (ℓ : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
        exact ne_of_gt this
      field_simp
    rw [hfac]
    have h0 : (0 : ℝ) ≤ (3 / 2) * (3 * Cψ + 6) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      have h1 : (0 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        div_nonneg (Nat.cast_nonneg _) (by positivity)
      have h2 : (0 : ℝ) ≤ 3 * Cψ + 6 := by linarith
      nlinarith
    calc ((3 / 2) * (3 * Cψ + 6) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
          * (∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹)
        ≤ ((3 / 2) * (3 * Cψ + 6) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)) * 2 :=
          mul_le_mul_of_nonneg_left sum_inv_mul_pred_one183 h0
      _ = 3 * (3 * Cψ + 6) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
  have hB_le : (∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * (3 * T X ℓ))
      ≤ (9 / 2) * CBV * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have hfac : (∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * (3 * T X ℓ))
        = (9 / 2) * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * T X ℓ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ℓ _
      ring
    rw [hfac]
    calc (9 / 2) * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * T X ℓ)
        ≤ (9 / 2) * (CBV * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (hBV X) (by norm_num)
      _ = (9 / 2) * CBV * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
  have hK_le : (∑ ℓ ∈ apLevels183 X,
        (3 / (2 * (ℓ : ℝ))) * (18 * Real.log (X : ℝ) + 11 * Real.sqrt (X : ℝ)))
      ≤ (54 + 33) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have hfac : (∑ ℓ ∈ apLevels183 X,
          (3 / (2 * (ℓ : ℝ))) * (18 * Real.log (X : ℝ) + 11 * Real.sqrt (X : ℝ)))
        = ((3 / 2) * (18 * Real.log (X : ℝ) + 11 * Real.sqrt (X : ℝ)))
          * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ℓ _
      ring
    rw [hfac]
    have hsum_le := sum_inv_apLevels_le183 (X := X) (by omega : 8 ≤ X)
    have h0 : (0 : ℝ) ≤ (3 / 2) * (18 * Real.log (X : ℝ) + 11 * Real.sqrt (X : ℝ)) := by
      have := Real.sqrt_nonneg (X : ℝ)
      nlinarith
    have hstep : ((3 / 2) * (18 * Real.log (X : ℝ) + 11 * Real.sqrt (X : ℝ)))
          * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹)
        ≤ ((3 / 2) * (18 * Real.log (X : ℝ) + 11 * Real.sqrt (X : ℝ)))
          * (2 * Real.log (X : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_le h0
    have hfin : ((3 / 2) * (18 * Real.log (X : ℝ) + 11 * Real.sqrt (X : ℝ)))
          * (2 * Real.log (X : ℝ)) ≤
          (54 + 33) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      have h54 : 54 * (Real.log (X : ℝ)) ^ 2 ≤
          54 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
        nlinarith [hlog_sq_le]
      have h33 : 33 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) ≤
          33 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
        nlinarith [hlog_le_sqrt]
      nlinarith [h54, h33]
    linarith
  have hExc_le : (∑ ℓ ∈ apLevels183 X,
        (3 / (2 * (ℓ : ℝ))) * (4 + (k.natAbs.primeFactors.card : ℝ)))
      ≤ 3 * (4 + (k.natAbs.primeFactors.card : ℝ)) *
          ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have hfac : (∑ ℓ ∈ apLevels183 X,
          (3 / (2 * (ℓ : ℝ))) * (4 + (k.natAbs.primeFactors.card : ℝ)))
        = ((3 / 2) * (4 + (k.natAbs.primeFactors.card : ℝ)))
          * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ℓ _
      ring
    rw [hfac]
    have hsum_le := sum_inv_apLevels_le183 (X := X) (by omega : 8 ≤ X)
    have h0 : (0 : ℝ) ≤ (3 / 2) * (4 + (k.natAbs.primeFactors.card : ℝ)) := by positivity
    have hK0 : (0 : ℝ) ≤ 3 * (4 + (k.natAbs.primeFactors.card : ℝ)) := by positivity
    calc ((3 / 2) * (4 + (k.natAbs.primeFactors.card : ℝ)))
          * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹)
        ≤ ((3 / 2) * (4 + (k.natAbs.primeFactors.card : ℝ))) * (2 * Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le h0
      _ = 3 * (4 + (k.natAbs.primeFactors.card : ℝ)) * Real.log (X : ℝ) := by ring
      _ ≤ 3 * (4 + (k.natAbs.primeFactors.card : ℝ)) *
            ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
          have hstep := mul_le_mul_of_nonneg_left hlog_le hK0
          linarith
  have hsplit_all : (∑ ℓ ∈ apLevels183 X,
        ((3 / (2 * (ℓ : ℝ))) * ((3 * Cψ + 6) *
            ((X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2))
          + 3 * T X ℓ + (18 * Real.log (X : ℝ) + 11 * Real.sqrt (X : ℝ)))
        + (3 / (2 * (ℓ : ℝ))) * (4 + (k.natAbs.primeFactors.card : ℝ))))
      = (∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * ((3 * Cψ + 6) *
            ((X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2))))
        + (∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * (3 * T X ℓ))
        + (∑ ℓ ∈ apLevels183 X,
            (3 / (2 * (ℓ : ℝ))) * (18 * Real.log (X : ℝ) + 11 * Real.sqrt (X : ℝ)))
        + (∑ ℓ ∈ apLevels183 X,
            (3 / (2 * (ℓ : ℝ))) * (4 + (k.natAbs.primeFactors.card : ℝ))) := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * ((3 * Cψ + 6) *
            ((X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2))
          + 3 * T X ℓ + (18 * Real.log (X : ℝ) + 11 * Real.sqrt (X : ℝ))))
        = (∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * ((3 * Cψ + 6) *
            ((X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2))))
          + (∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * (3 * T X ℓ))
          + (∑ ℓ ∈ apLevels183 X,
              (3 / (2 * (ℓ : ℝ))) * (18 * Real.log (X : ℝ) + 11 * Real.sqrt (X : ℝ))) := by
      rw [show (∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * ((3 * Cψ + 6) *
              ((X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2))
            + 3 * T X ℓ + (18 * Real.log (X : ℝ) + 11 * Real.sqrt (X : ℝ))))
          = (∑ ℓ ∈ apLevels183 X, ((3 / (2 * (ℓ : ℝ))) * ((3 * Cψ + 6) *
              ((X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2)))
            + (3 / (2 * (ℓ : ℝ))) * (3 * T X ℓ)
            + (3 / (2 * (ℓ : ℝ))) * (18 * Real.log (X : ℝ) + 11 * Real.sqrt (X : ℝ)))) by
        apply Finset.sum_congr rfl
        intro ℓ _
        ring]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [h1]
  refine hsum.trans ?_
  rw [hsplit_all]
  have hXlog : (0 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hCψP : (0 : ℝ) ≤ Cψ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := mul_nonneg hCψ hXlog
  have hCBVP : (0 : ℝ) ≤ CBV * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := mul_nonneg hCBV hXlog
  rw [show (10 * Cψ + 10 * CBV + 200 + 3 * (4 + (k.natAbs.primeFactors.card : ℝ)))
        * ↑X / Real.log ↑X ^ 2
      = (10 * Cψ + 10 * CBV + 200 + 3 * (4 + (k.natAbs.primeFactors.card : ℝ)))
        * (↑X / Real.log ↑X ^ 2) from by ring]
  exact final_numeric183 _ _ _ _ _ Cψ CBV _ hA_le hB_le hK_le hExc_le hCψP hCBVP hXlog

end ProofGen.Erdos479
