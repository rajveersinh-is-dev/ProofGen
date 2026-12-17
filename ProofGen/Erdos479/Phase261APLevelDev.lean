module

public import ProofGen.Erdos479.Phase255FullKummerTwo
public import ProofGen.Erdos479.Phase249Base2Instances
public import ProofGen.Erdos479.Phase45Isolation
public import ProofGen.Erdos479.Phase41UB

/-!
# Erdős Problem 479: Phase 261 — the scalar AP-level deviation at `k = 3`

Target: `APLevelDevTwo 3` (`Phase255FullKummerTwo.lean:67`), the second
remaining input of `FullKummerRemainderTwo 3` (the first is
`OrbitTwoLogFiveWeighted 3`).

## What is proved here (all unconditional, kernel-checked)

* `apLevelDevTwo_three`: the exact statement of `APLevelDevTwo` at `k = 3`.
* `apFinsetTwo_three_three_eq_two`, `apFinsetTwo_three_three_eq_apMod6`: the
  `ℓ = 3` AP count at `k = 3` is the mod-6 AP count `apMod6Finset170`.
* `tendsto_apFinsetTwo_three_three_mul_log_div`: `#AP · log X / X → 1/2`.
* `tendsto_apDevThree_three_mul_log_div`: the `ℓ = 3` summand of the target,
  `|#AP − π(X)/2| · log X / X`, tends to `0` (the limit vanishes).
* `apLevelTermThree_le_sum`: the `ℓ = 3` summand is dominated by the full
  level sum of `APLevelDevTwo` (for `X ≥ 16`).
* `apFinsetTwo_card_le`: the trivial per-level count `#AP ≤ X/ℓ + 1`.
* `exists_sum_tail_apLevelDevTwo_le`: beyond `Q ≥ (log X)³` the level sum is
  `O(X/(log X)²)` unconditionally (trivial counting only).
* `APSmallRangeTwo` plus `apLevelDevTwo_of_smallRange` /
  `apLevelDevTwo_iff_smallRange`: the exact residual.  `APLevelDevTwo k` is
  *equivalent* to its Siegel–Walfisz range part `ℓ ≤ Q(X)` as soon as
  `Q(X) ≥ (log X)³`; nothing outside that range is missing.
* `fullKummerRemainderTwo_three_of_orbit_apLevel`: the role of the target,
  `FullKummerRemainderTwo 3` from `OrbitTwoLogFiveWeighted 3` and
  `APLevelDevTwo 3` (with `HrAll 3` = `hrAll_three249`).

## What is not proved (open, named)

`APSmallRangeTwo Q 3` is not in the tree for any `Q ≥ (log X)³`: it needs a
*quantitative* prime number theorem in APs.  Classical mathematics has it
(Siegel–Walfisz for `ℓ ≤ (log X)^A`, or Bombieri–Vinogradov in the averaged
form), but no zero-free region for Dirichlet `L`-functions is formalised: the
tree's ψ-rate chain (Phases 173–179) is conditional on `SharpWidth173`,
`SmallLogDerivHyp178`, `PerronRectHyp178`, and its AP remainder chain is
conditional on `BVChi166` / `APDevSmallHyp172` / `APSecMomentHyp`.  The
in-tree PNT-in-APs (`tendsto_apMod6Finset170_mul_log_div`, Mathlib's
`Nat.tendsto_card_prime_modEq_mul_log_div_atTop`) is qualitative only: it has
no error term, hence gives the vanishing limit above but no `O(X/(log X)²)`
bound for the `ℓ = 3` summand.

Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter
open scoped Topology

/-! ## 1. The exact statement of the target at `k = 3` -/

/-- **The target, unfolded.**  `APLevelDevTwo` (`Phase255FullKummerTwo.lean:67`)
at `k = 3`: the `1/ℓ`-weighted sum over the prime levels `ℓ ∈ levelRangeTwo X`
of the AP-count deviation `|#(apFinsetTwo X ℓ 3) − π(X)/(ℓ − 1)|` is
`O(X/(log X)²)`. -/
theorem apLevelDevTwo_three :
    APLevelDevTwo 3 ↔
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
        (∑ ℓ ∈ levelRangeTwo X,
          (1 / (ℓ : ℝ)) *
            |((apFinsetTwo X ℓ 3).card : ℝ) -
              (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) - 1)|) ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
  Iff.rfl

/-! ## 2. The `ℓ = 3` slice, unconditionally

At `ℓ = 3` the AP finset `apFinsetTwo X 3 k` is independent of `k`: its only
`k`-condition is `p ∤ 2k`, which at `k = 3` and `k = 2` excludes only primes
that `3 ∣ p − 1` already excludes.  Hence the slice is the mod-6 AP count, and
the mod-6 PNT-in-APs (`tendsto_apMod6Finset170_mul_log_div`) computes its
`log X / X`-density as `1/2`.  Against the Chebotarev mean `π(X)/2` the
deviation limit therefore *vanishes*; only the rate is missing. -/

/-- The `ℓ = 3` AP count does not see `k = 3` vs `k = 2`: both coprimality
conditions are implied by `3 ∣ p − 1` (a prime `p ≥ 3` with `3 ∣ p − 1` is
neither `2` nor `3`). -/
theorem apFinsetTwo_three_three_eq_two (X : ℕ) :
    apFinsetTwo X 3 3 = apFinsetTwo X 3 2 := by
  ext p
  rw [mem_apFinsetTwo, mem_apFinsetTwo]
  constructor
  · rintro ⟨hp3, hpX, hpp, hp6, hdvd⟩
    refine ⟨hp3, hpX, hpp, ?_, hdvd⟩
    intro hp4
    have h4 : p ∣ 4 := Int.ofNat_dvd.mp (by simpa using hp4)
    have hp2 : p ∣ 2 := hpp.dvd_of_dvd_pow (m := 2) (n := 2) (by simpa using h4)
    have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp hp2
    omega
  · rintro ⟨hp3, hpX, hpp, hp4, hdvd⟩
    refine ⟨hp3, hpX, hpp, ?_, hdvd⟩
    intro hp6
    have h6 : p ∣ 6 := Int.ofNat_dvd.mp (by simpa using hp6)
    rcases (Nat.Prime.dvd_mul hpp).mp (show p ∣ 2 * 3 by simpa using h6) with h | h
    · have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h
      omega
    · have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp h
      rw [hp_eq] at hdvd
      omega

/-- **The `ℓ = 3` AP count at `k = 3` is the mod-6 AP count**
(`apMod6Finset170`, Phase 170): reduce to `k = 2` and apply the in-tree
identity `apFinsetTwo_three_two_pow_eq_apMod6` at `a = 1`. -/
theorem apFinsetTwo_three_three_eq_apMod6 (X : ℕ) :
    apFinsetTwo X 3 3 = apMod6Finset170 X := by
  rw [apFinsetTwo_three_three_eq_two]
  simpa using apFinsetTwo_three_two_pow_eq_apMod6 1 X

/-- **Density of the `ℓ = 3` slice:** `#(apFinsetTwo X 3 3) · log X / X → 1/2`,
from the mod-6 PNT-in-APs. -/
theorem tendsto_apFinsetTwo_three_three_mul_log_div :
    Tendsto (fun X : ℕ =>
      ((apFinsetTwo X 3 3).card : ℝ) * Real.log (X : ℝ) / (X : ℝ))
      atTop (𝓝 (1 / 2)) := by
  have h : (fun X : ℕ =>
      ((apFinsetTwo X 3 3).card : ℝ) * Real.log (X : ℝ) / (X : ℝ)) =
      fun X : ℕ => ((apMod6Finset170 X).card : ℝ) * Real.log (X : ℝ) / (X : ℝ) := by
    funext X
    rw [apFinsetTwo_three_three_eq_apMod6]
  rw [h]
  exact tendsto_apMod6Finset170_mul_log_div

/-- **The `ℓ = 3` deviation limit vanishes:**
`|#(apFinsetTwo X 3 3) − π(X)/2| · log X / X → 0`, from the slice density
`1/2` and the PNT `π(X) · log X / X → 1`. -/
theorem tendsto_apDevThree_three_mul_log_div :
    Tendsto (fun X : ℕ =>
      |((apFinsetTwo X 3 3).card : ℝ) - (Nat.primeCounting X : ℝ) / 2| *
        Real.log (X : ℝ) / (X : ℝ)) atTop (𝓝 0) := by
  have hN := tendsto_apFinsetTwo_three_three_mul_log_div
  have hπ := tendsto_primeCounting_mul_log_div_nat
  have h := (hN.sub (hπ.div_const 2)).abs
  have h0 : |(1 : ℝ) / 2 - 1 / 2| = 0 := by norm_num
  rw [h0] at h
  have hfun : (fun X : ℕ =>
      |((apFinsetTwo X 3 3).card : ℝ) - (Nat.primeCounting X : ℝ) / 2| *
        Real.log (X : ℝ) / (X : ℝ)) =
      fun X : ℕ =>
        |((apFinsetTwo X 3 3).card : ℝ) * Real.log (X : ℝ) / (X : ℝ) -
          (Nat.primeCounting X : ℝ) * Real.log (X : ℝ) / (X : ℝ) / 2| := by
    funext X
    rcases Nat.eq_zero_or_pos X with hX | hX
    · subst hX
      simp
    · have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
      have hlog : (0 : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hX.ne')
      have hdiv : (0 : ℝ) ≤ Real.log (X : ℝ) / (X : ℝ) := div_nonneg hlog hXR.le
      calc |((apFinsetTwo X 3 3).card : ℝ) - (Nat.primeCounting X : ℝ) / 2| *
            Real.log (X : ℝ) / (X : ℝ)
          = |((apFinsetTwo X 3 3).card : ℝ) - (Nat.primeCounting X : ℝ) / 2| *
              (Real.log (X : ℝ) / (X : ℝ)) := by ring
        _ = |((apFinsetTwo X 3 3).card : ℝ) - (Nat.primeCounting X : ℝ) / 2| *
              |Real.log (X : ℝ) / (X : ℝ)| := by rw [abs_of_nonneg hdiv]
        _ = |(((apFinsetTwo X 3 3).card : ℝ) - (Nat.primeCounting X : ℝ) / 2) *
              (Real.log (X : ℝ) / (X : ℝ))| := by rw [abs_mul]
        _ = |((apFinsetTwo X 3 3).card : ℝ) * Real.log (X : ℝ) / (X : ℝ) -
              (Nat.primeCounting X : ℝ) * Real.log (X : ℝ) / (X : ℝ) / 2| := by
            congr 1
            ring
  rw [hfun]
  exact h

/-- **The `ℓ = 3` summand of the target level sum** (at `X ≥ 16`, when
`3 ∈ levelRangeTwo X`): its `1/3`-weighted deviation is dominated by the full
sum appearing in `APLevelDevTwo 3`. -/
theorem apLevelTermThree_le_sum {X : ℕ} (hX : 16 ≤ X) :
    (1 / 3 : ℝ) *
        |((apFinsetTwo X 3 3).card : ℝ) -
          (Nat.primeCounting X : ℝ) / ((3 : ℝ) - 1)| ≤
      ∑ ℓ ∈ levelRangeTwo X,
        (1 / (ℓ : ℝ)) *
          |((apFinsetTwo X ℓ 3).card : ℝ) -
            (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) - 1)| := by
  have h := Finset.single_le_sum
    (f := fun ℓ : ℕ => (1 / (ℓ : ℝ)) *
      |((apFinsetTwo X ℓ 3).card : ℝ) -
        (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) - 1)|)
    (fun ℓ _ => by positivity) (mem_levelRangeTwo_three hX)
  simpa using h

/-! ## 3. Level split: the residual is exactly the Siegel–Walfisz range

Per level, the trivial count `#(apFinsetTwo X ℓ k) ≤ X/ℓ + 1` gives
`(1/ℓ)|#AP − π/(ℓ−1)| ≤ X/ℓ² + 1/ℓ + 2π/ℓ²`.  Summed over levels beyond `Q`,
with `∑_{ℓ>Q} 1/ℓ² ≤ 1/Q` (`sum_inv_sq_le`) and `∑_{ℓ>Q} 1/ℓ ≤
#(levelRange)/Q ≤ 2√X logX/Q` (`card_levelRange169_le`), this is
`O(X/Q + √X logX/Q)`, i.e. `O(X/(log X)²)` as soon as `Q ≥ (log X)³`.
Hence only the small range `ℓ ≤ Q` needs analytic input. -/

/-- **Trivial AP count:** `#(apFinsetTwo X ℓ k) ≤ X/ℓ + 1` for `0 < ℓ`
(injection `p ↦ (p − 1)/ℓ` into `range (X/ℓ + 1)`; elements of the AP finset
satisfy `ℓ ∣ p − 1` and `p ≤ X`). -/
theorem apFinsetTwo_card_le {X ℓ : ℕ} (hℓ : 0 < ℓ) (k : ℤ) :
    ((apFinsetTwo X ℓ k).card : ℝ) ≤ (X : ℝ) / (ℓ : ℝ) + 1 := by
  classical
  have hmaps : ∀ p ∈ apFinsetTwo X ℓ k, (p - 1) / ℓ ∈ Finset.range (X / ℓ + 1) := by
    intro p hp
    obtain ⟨-, hpX, -, -, hdvd⟩ := mem_apFinsetTwo.mp hp
    rw [Finset.mem_range]
    have h1 : (p - 1) / ℓ ≤ X / ℓ := Nat.div_le_div_right (by omega)
    omega
  have hinj : Set.InjOn (fun p : ℕ => (p - 1) / ℓ) (apFinsetTwo X ℓ k : Set ℕ) := by
    intro p hp q hq hfg
    obtain ⟨hp3, -, -, -, hdp⟩ := mem_apFinsetTwo.mp (Finset.mem_coe.mp hp)
    obtain ⟨hq3, -, -, -, hdq⟩ := mem_apFinsetTwo.mp (Finset.mem_coe.mp hq)
    have hfg' : (p - 1) / ℓ = (q - 1) / ℓ := hfg
    have hp' : p - 1 = ℓ * ((p - 1) / ℓ) := (Nat.mul_div_cancel' hdp).symm
    have hq' : q - 1 = ℓ * ((q - 1) / ℓ) := (Nat.mul_div_cancel' hdq).symm
    have hpq : p - 1 = q - 1 := by rw [hp', hq', hfg']
    have hp1 : 1 ≤ p := le_trans (by norm_num) hp3
    have hq1 : 1 ≤ q := le_trans (by norm_num) hq3
    have h2 : p - 1 + 1 = q - 1 + 1 := by rw [hpq]
    rwa [Nat.sub_add_cancel hp1, Nat.sub_add_cancel hq1] at h2
  calc ((apFinsetTwo X ℓ k).card : ℝ)
      = (((apFinsetTwo X ℓ k).image (fun p => (p - 1) / ℓ)).card : ℝ) := by
        rw [Finset.card_image_of_injOn hinj]
    _ ≤ ((Finset.range (X / ℓ + 1)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    _ ≤ (X : ℝ) / (ℓ : ℝ) + 1 := by
        rw [Finset.card_range]
        have h1 : (((X / ℓ : ℕ)) : ℝ) ≤ (X : ℝ) / (ℓ : ℝ) := Nat.cast_div_le
        push_cast
        linarith

/-- **Unconditional tail bound:** for `Q ≥ (log X)³` the part of the
`APLevelDevTwo` level sum with `ℓ > Q` is `O(X/(log X)²)` by trivial counting
alone. -/
theorem exists_sum_tail_apLevelDevTwo_le (k : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ Q : ℕ,
      Real.log (X : ℝ) ^ 3 ≤ (Q : ℝ) →
      (∑ ℓ ∈ (levelRangeTwo X).filter (fun ℓ => Q < ℓ),
        (1 / (ℓ : ℝ)) *
          |((apFinsetTwo X ℓ k).card : ℝ) -
            (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) - 1)|) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  refine ⟨3, by norm_num, 100, fun X hX Q hQ => ?_⟩
  have hX16 : 16 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlog1 : 1 ≤ Real.log (X : ℝ) := by
    have hXe : Real.exp 1 ≤ (X : ℝ) := by
      have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 3 ≤ X)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := by rw [Real.log_exp]
      _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) hXe
  have hlog2pos : (0 : ℝ) < Real.log (X : ℝ) ^ 2 := by positivity
  have hlog3pos : (0 : ℝ) < Real.log (X : ℝ) ^ 3 := by positivity
  have hQpos : (0 : ℝ) < (Q : ℝ) := lt_of_lt_of_le hlog3pos hQ
  have hQ1 : 1 ≤ Q := by
    have h1 : (1 : ℝ) ≤ (Q : ℝ) := by
      have h2 : (1 : ℝ) ≤ Real.log (X : ℝ) ^ 3 := by nlinarith
      linarith
    exact_mod_cast h1
  have hπnn : (0 : ℝ) ≤ (Nat.primeCounting X : ℝ) := Nat.cast_nonneg _
  -- Per-level bound.
  have hterm : ∀ ℓ ∈ (levelRangeTwo X).filter (fun ℓ => Q < ℓ),
      (1 / (ℓ : ℝ)) *
        |((apFinsetTwo X ℓ k).card : ℝ) -
          (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) - 1)| ≤
        (X : ℝ) * (1 / (ℓ : ℝ) ^ 2) + 1 / (ℓ : ℝ) +
          2 * (Nat.primeCounting X : ℝ) * (1 / (ℓ : ℝ) ^ 2) := by
    intro ℓ hℓ
    rw [Finset.mem_filter] at hℓ
    obtain ⟨hℓrange, -⟩ := hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRangeTwo.mp hℓrange
    have hℓ3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
    have hℓ1pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
    have hNnn : (0 : ℝ) ≤ ((apFinsetTwo X ℓ k).card : ℝ) := Nat.cast_nonneg _
    have hcard := apFinsetTwo_card_le (X := X) hℓp.pos k
    have hπdiv : (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) - 1) ≤
        2 * (Nat.primeCounting X : ℝ) / (ℓ : ℝ) := by
      have hhalf : (ℓ : ℝ) / 2 ≤ (ℓ : ℝ) - 1 := by linarith
      have h1 : (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) - 1) ≤
          (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) / 2) :=
        div_le_div_of_nonneg_left hπnn (by linarith) hhalf
      have h2 : (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) / 2) =
          2 * (Nat.primeCounting X : ℝ) / (ℓ : ℝ) := by
        field_simp
      linarith [h1, h2.le, h2.ge]
    have habs : |((apFinsetTwo X ℓ k).card : ℝ) -
          (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) - 1)| ≤
        (X : ℝ) / (ℓ : ℝ) + 1 + 2 * (Nat.primeCounting X : ℝ) / (ℓ : ℝ) := by
      have hcnn : (0 : ℝ) ≤ (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) - 1) :=
        div_nonneg hπnn hℓ1pos.le
      have h1 : |((apFinsetTwo X ℓ k).card : ℝ) -
            (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) - 1)| ≤
          ((apFinsetTwo X ℓ k).card : ℝ) +
            (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) - 1) := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    calc (1 / (ℓ : ℝ)) *
          |((apFinsetTwo X ℓ k).card : ℝ) -
            (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) - 1)|
        ≤ (1 / (ℓ : ℝ)) * ((X : ℝ) / (ℓ : ℝ) + 1 +
            2 * (Nat.primeCounting X : ℝ) / (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ = (X : ℝ) * (1 / (ℓ : ℝ) ^ 2) + 1 / (ℓ : ℝ) +
            2 * (Nat.primeCounting X : ℝ) * (1 / (ℓ : ℝ) ^ 2) := by
          field_simp
  -- Sums of `1/ℓ²` and `1/ℓ` over the tail.
  have hsub : (levelRangeTwo X).filter (fun ℓ => Q < ℓ) ⊆ Finset.Icc (Q + 1) X := by
    intro ℓ hℓ
    rw [Finset.mem_filter] at hℓ
    obtain ⟨hℓr, hℓQ⟩ := hℓ
    obtain ⟨-, hℓX, -, -⟩ := mem_levelRangeTwo.mp hℓr
    exact Finset.mem_Icc.mpr ⟨by omega, hℓX⟩
  have hsq : (∑ ℓ ∈ (levelRangeTwo X).filter (fun ℓ => Q < ℓ),
        (1 : ℝ) / (ℓ : ℝ) ^ 2) ≤ 1 / (Q : ℝ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
      (sum_inv_sq_le hQ1)
    intro ℓ _ _
    positivity
  have hinv : (∑ ℓ ∈ (levelRangeTwo X).filter (fun ℓ => Q < ℓ),
        (1 : ℝ) / (ℓ : ℝ)) ≤
      2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) / (Q : ℝ) := by
    have hcard : (((levelRangeTwo X).filter (fun ℓ => Q < ℓ)).card : ℝ) ≤
        2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
      calc (((levelRangeTwo X).filter (fun ℓ => Q < ℓ)).card : ℝ)
          ≤ ((levelRangeTwo X).card : ℝ) := by
            exact_mod_cast Finset.card_filter_le _ _
        _ = ((levelRange169 X).card : ℝ) := by
            rw [show levelRangeTwo X = levelRange169 X from rfl]
        _ ≤ 2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := card_levelRange169_le X hX16
    calc (∑ ℓ ∈ (levelRangeTwo X).filter (fun ℓ => Q < ℓ), (1 : ℝ) / (ℓ : ℝ))
        ≤ ∑ ℓ ∈ (levelRangeTwo X).filter (fun ℓ => Q < ℓ), (1 / (Q : ℝ)) := by
          apply Finset.sum_le_sum
          intro ℓ hℓ
          rw [Finset.mem_filter] at hℓ
          exact one_div_le_one_div_of_le hQpos (by exact_mod_cast (by omega : Q ≤ ℓ))
      _ = (((levelRangeTwo X).filter (fun ℓ => Q < ℓ)).card : ℝ) * (1 / (Q : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) * (1 / (Q : ℝ)) := by
          apply mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) / (Q : ℝ) := by ring
  -- Add up.
  calc (∑ ℓ ∈ (levelRangeTwo X).filter (fun ℓ => Q < ℓ),
        (1 / (ℓ : ℝ)) *
          |((apFinsetTwo X ℓ k).card : ℝ) -
            (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) - 1)|)
      ≤ ∑ ℓ ∈ (levelRangeTwo X).filter (fun ℓ => Q < ℓ),
          ((X : ℝ) * (1 / (ℓ : ℝ) ^ 2) + 1 / (ℓ : ℝ) +
            2 * (Nat.primeCounting X : ℝ) * (1 / (ℓ : ℝ) ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = (X : ℝ) * (∑ ℓ ∈ (levelRangeTwo X).filter (fun ℓ => Q < ℓ), 1 / (ℓ : ℝ) ^ 2) +
          (∑ ℓ ∈ (levelRangeTwo X).filter (fun ℓ => Q < ℓ), 1 / (ℓ : ℝ)) +
          2 * (Nat.primeCounting X : ℝ) *
            (∑ ℓ ∈ (levelRangeTwo X).filter (fun ℓ => Q < ℓ), 1 / (ℓ : ℝ) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (X : ℝ) * (1 / (Q : ℝ)) +
          2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) / (Q : ℝ) +
          2 * (Nat.primeCounting X : ℝ) * (1 / (Q : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (X : ℝ))
        have h2 := mul_le_mul_of_nonneg_left hsq
          (by positivity : (0 : ℝ) ≤ 2 * (Nat.primeCounting X : ℝ))
        linarith [hinv]
    _ ≤ 3 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        -- `π(X) ≤ X + 1` and `log X ≥ 3` make every term fit.
        have hπX : (Nat.primeCounting X : ℝ) ≤ (X : ℝ) + 1 := by
          have h : Nat.primeCounting X ≤ X + 1 := Nat.count_le (p := Prime) (n := X + 1)
          exact_mod_cast h
        have hlog3 : 3 ≤ Real.log (X : ℝ) := by
          have hexp3 : Real.exp 3 < 27 := by
            have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
              simpa using Real.exp_nat_mul (x := (1 : ℝ)) (n := 3)
            rw [h3]
            have hlt : Real.exp 1 ^ 3 < (3 : ℝ) ^ 3 :=
              pow_lt_pow_left₀ Real.exp_one_lt_three (le_of_lt (Real.exp_pos 1))
                (by norm_num)
            norm_num at hlt ⊢
            exact hlt
          calc (3 : ℝ) = Real.log (Real.exp 3) := by rw [Real.log_exp]
            _ ≤ Real.log (X : ℝ) :=
                Real.log_le_log (Real.exp_pos 3) (by
                  have : (27 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 27 ≤ X)
                  linarith)
        have hA : (X : ℝ) * (1 / (Q : ℝ)) ≤ (X : ℝ) * (1 / (Real.log (X : ℝ)) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply one_div_le_one_div_of_le hlog2pos
          nlinarith
        have hB : 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) / (Q : ℝ) ≤
            (X : ℝ) * (1 / (Real.log (X : ℝ)) ^ 2) := by
          have hstep : 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) / (Q : ℝ) ≤
              2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) / (Real.log (X : ℝ) ^ 3) :=
            div_le_div_of_nonneg_left (by positivity) hlog3pos hQ
          have heq : 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) /
              (Real.log (X : ℝ) ^ 3) = 2 * Real.sqrt (X : ℝ) /
                (Real.log (X : ℝ)) ^ 2 := by
            field_simp
          rw [heq] at hstep
          have h2 : 2 * Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
            have h4 : (2 : ℝ) ≤ Real.sqrt (X : ℝ) :=
              Real.le_sqrt_of_sq_le (x := 2) (y := (X : ℝ)) (by exact_mod_cast (by omega : 4 ≤ X))
            calc 2 * Real.sqrt (X : ℝ) ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) := by
                  nlinarith [Real.sqrt_nonneg (X : ℝ)]
              _ = (X : ℝ) := Real.mul_self_sqrt hXpos.le
          calc 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) / (Q : ℝ)
              ≤ 2 * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := hstep
            _ ≤ (X : ℝ) * (1 / (Real.log (X : ℝ)) ^ 2) := by
                rw [mul_one_div]
                exact div_le_div_of_nonneg_right h2 hlog2pos.le
        have hC : 2 * (Nat.primeCounting X : ℝ) * (1 / (Q : ℝ)) ≤
            (X : ℝ) * (1 / (Real.log (X : ℝ)) ^ 2) := by
          have h2π : 2 * (Nat.primeCounting X : ℝ) ≤ (X : ℝ) * Real.log (X : ℝ) := by
            have h1 : 2 * (Nat.primeCounting X : ℝ) ≤ 2 * ((X : ℝ) + 1) := by linarith
            have h2 : 2 * ((X : ℝ) + 1) ≤ (X : ℝ) * 3 := by
              have h2X : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2 ≤ X)
              nlinarith
            have h3 : (X : ℝ) * 3 ≤ (X : ℝ) * Real.log (X : ℝ) :=
              mul_le_mul_of_nonneg_left hlog3 (by positivity)
            linarith
          have hQinv : (1 : ℝ) / (Q : ℝ) ≤ 1 / (Real.log (X : ℝ)) ^ 3 :=
            one_div_le_one_div_of_le hlog3pos hQ
          calc 2 * (Nat.primeCounting X : ℝ) * (1 / (Q : ℝ))
              ≤ 2 * (Nat.primeCounting X : ℝ) * (1 / (Real.log (X : ℝ)) ^ 3) :=
                mul_le_mul_of_nonneg_left hQinv (by positivity)
            _ ≤ ((X : ℝ) * Real.log (X : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 3) :=
                mul_le_mul_of_nonneg_right h2π (by positivity)
            _ = (X : ℝ) * (1 / (Real.log (X : ℝ)) ^ 2) := by
                field_simp
        have hfin : (X : ℝ) * (1 / (Real.log (X : ℝ)) ^ 2) +
            (X : ℝ) * (1 / (Real.log (X : ℝ)) ^ 2) +
            (X : ℝ) * (1 / (Real.log (X : ℝ)) ^ 2) =
            3 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
        linarith

/-- **The Siegel–Walfisz range input (named residual):** the part of the
`APLevelDevTwo` level sum with `ℓ ≤ Q(X)` is `O(X/(log X)²)`.

This is the exact missing analytic input.  Siegel–Walfisz (for
`Q(X) = (log X)^A`) or Bombieri–Vinogradov would prove it; no such theorem is
in the tree.  By `exists_sum_tail_apLevelDevTwo_le` it is *equivalent* to
`APLevelDevTwo k` as soon as `Q(X) ≥ (log X)³` (`apLevelDevTwo_iff_smallRange`). -/
def APSmallRangeTwo (Q : ℕ → ℕ) (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ (levelRangeTwo X).filter (fun ℓ => ℓ ≤ Q X),
      (1 / (ℓ : ℝ)) *
        |((apFinsetTwo X ℓ k).card : ℝ) -
          (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) - 1)|) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Reduction of the target to its small range:** if `Q(X) ≥ (log X)³`
eventually, then `APSmallRangeTwo Q k` implies `APLevelDevTwo k` (the tail
`ℓ > Q` is free by `exists_sum_tail_apLevelDevTwo_le`). -/
theorem apLevelDevTwo_of_smallRange {Q : ℕ → ℕ} {k : ℤ}
    (hQ : ∃ X₀ : ℕ, ∀ X ≥ X₀, Real.log (X : ℝ) ^ 3 ≤ (Q X : ℝ))
    (h : APSmallRangeTwo Q k) :
    APLevelDevTwo k := by
  obtain ⟨C, hC, X₁, h1⟩ := h
  obtain ⟨C', hC', X₂, h2⟩ := exists_sum_tail_apLevelDevTwo_le k
  obtain ⟨X₃, h3⟩ := hQ
  refine ⟨C + C', by linarith, max (max X₁ X₂) (max X₃ 16), fun X hX => ?_⟩
  have hX₁ : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX₂ : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX₃ : X₃ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX16 : 16 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hsmall := h1 X hX₁
  have htail := h2 X hX₂ (Q X) (h3 X hX₃)
  have hsplit := Finset.sum_filter_add_sum_filter_not (levelRangeTwo X)
    (fun ℓ => ℓ ≤ Q X)
    (fun ℓ => (1 / (ℓ : ℝ)) *
      |((apFinsetTwo X ℓ k).card : ℝ) -
        (Nat.primeCounting X : ℝ) / ((ℓ : ℝ) - 1)|)
  simp only [Nat.not_le] at hsplit
  rw [← hsplit]
  calc _ + _ ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
        C' * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := add_le_add hsmall htail
    _ = (C + C') * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-- **Exact gap statement:** for `Q(X) ≥ (log X)³` eventually,
`APLevelDevTwo k` is equivalent to its Siegel–Walfisz range part
`APSmallRangeTwo Q k`.  The forward direction is monotonicity of a sum of
nonnegative terms under `filter ⊆`; the backward direction is
`apLevelDevTwo_of_smallRange`. -/
theorem apLevelDevTwo_iff_smallRange {Q : ℕ → ℕ} {k : ℤ}
    (hQ : ∃ X₀ : ℕ, ∀ X ≥ X₀, Real.log (X : ℝ) ^ 3 ≤ (Q X : ℝ)) :
    APLevelDevTwo k ↔ APSmallRangeTwo Q k := by
  constructor
  · rintro ⟨C, hC, X₀, h⟩
    refine ⟨C, hC, X₀, fun X hX => ?_⟩
    refine le_trans ?_ (h X hX)
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro ℓ _ _
    positivity
  · exact apLevelDevTwo_of_smallRange hQ

/-! ## 4. The role of the target: `FullKummerRemainderTwo 3` -/

/-- **`FullKummerRemainderTwo 3` from the two remaining inputs:**
`OrbitTwoLogFiveWeighted 3` and `APLevelDevTwo 3` (using
`HrAll 3` = `hrAll_three249`).  This is `APLevelDevTwo 3`'s role as the second
remaining input; both inputs are open. -/
theorem fullKummerRemainderTwo_three_of_orbit_apLevel
    (hOrb : OrbitTwoLogFiveWeighted 3) (hAP : APLevelDevTwo 3) :
    FullKummerRemainderTwo 3 :=
  FullKummerRemainderTwo_of_weightedOrbit_apLevel hrAll_three249 hOrb hAP

end ProofGen.Erdos479
