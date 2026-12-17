module

public import ProofGen.Erdos479.Phase250Kummer2DR3
public import ProofGen.Erdos479.Phase249KummerTwo
public import ProofGen.Erdos479.Phase237OrbitWithin

/-!
# Erdős Problem 479: Phase 250 (orbit) — the 1-D `μ_ℓ` reformulation and the
centre-model refutation

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

## Scope

The 2-D orbit model of `Phase249KummerTwo.lean` aggregates the class counts of
the Kummer pair `(z₁, z₂) = (2^{(p−1)/ℓ}, k^{(p−1)/ℓ})` over the order classes of
`μ_ℓ × μ_ℓ`, and weights them against the uniform centre `N/ℓ²`
(`N = #(apFinsetTwo X ℓ k)`, `orbitWeighted2D`).  This file

1. **defines the 1-D `μ_ℓ` reformulation** of that aggregate (§1):
   `residueCount1D`, `orbitCount1D`, `withinOrbit1D`, `orbitWeighted1D`,
   `chiSq1D`, with the exact 1-D orbit decomposition
   `chiSq1D = withinOrbit1D + orbitWeighted1D` and the `d = 1` bound
   `(N₁ − N/ℓ)² ≤ orbitWeighted1D`;
2. records the **exact centre mismatch** (§2): for every level,
   `levelCountTwo − N/ℓ² = (levelCountTwo − N/ℓ) + N(ℓ−1)/ℓ²`,
   so the `ℓ²`-centre deviation is the `ℓ`-centre (Chebotarev) deviation plus
   the exact correction `N(ℓ−1)/ℓ²`; and it proves the **concrete collapse**
   `residueCount2D (1,1) = residueCount1D 1` at `k = 2^a` (the `(1,1)` class of
   the 2-D pair is the `1` class of the first coordinate);
3. proves the **concrete `ℓ = 3` densities unconditionally** (§3): the AP count
   is the mod-6 AP count (`tendsto_apFinsetTwo_three_two_pow_mul_log_div`) and
   the level count is the cubic-residue count of
   `Phase220Cubic.tendsto_cubicResidueAP220` (`k = 2`);
4. **refutes the `ℓ²`-centre orbit model at every `k = 2^a`** (§4): the `(1,1)`
   term already forces `orbitWeighted2D ≥ (1/162)·X²/log²X` eventually, hence
   the orbit aggregate is *not* `O(X^{3/2}/(log X)^5)`, and neither is its sum
   over the prime levels `levelRangeTwo X` (all summands are nonnegative); the exact constant of
   the underlying limit `((levelCountTwo − N/9)·log X/X) → 1/9` is
   `π²/81 = (1/9)²` on the `π(X)²` scale (`(π/9)²`).

The `ℓ²`-centre is the Chebotarev centre only when
`[K2MN ℓ ℓ k : Fcyc2 ℓ ℓ k] = ℓ²` (true under `HrAll`).  At `k = 2^a` the image
of the Kummer pair has order `ℓ`, so the centre `N/ℓ²` is wrong by
`N(ℓ−1)/ℓ²`: this is the base-2 replay of the refuted base-4
`AveragedChebotarevHypFour` main term (`Phase169AvgCheb.lean`,
`Phase220Cubic.not_AveragedChebotarevHypFour_proved220`).  The fix is the 1-D
`μ_ℓ` aggregate with centre `N/ℓ` (§1), whose deviation is the one proved to
vanish in §4.

Erdős 479 remains **OPEN**: no infinitude is claimed; nothing here is a proof
of the conjecture.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter
open scoped Topology

/-! ## 1. The 1-D reformulation over `μ_ℓ` -/

/-- **1-D class count**: the number of AP primes whose first Kummer coordinate
`z p ℓ 2` is `v ∈ μ_ℓ`.  This is the projection of `residueCount2D` to the
`μ_ℓ` orbit model. -/
noncomputable def residueCount1D (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (k : ℤ) (v : ℂ) : ℝ :=
  (((apFinsetTwo X ℓ k).filter (fun p => z p ℓ 2 = v)).card : ℝ)

/-- The 1-D class counts over `μ_ℓ` sum to the AP count. -/
theorem sum_residueCount1D {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {k : ℤ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinsetTwo X ℓ k, z p ℓ 2 ^ ℓ = 1) :
    (∑ v ∈ rootsOfUnityFinset221 ℓ, residueCount1D z X ℓ k v) =
      ((apFinsetTwo X ℓ k).card : ℝ) := by
  have hm : ℓ ≠ 0 := hℓ.ne'
  have hmaps : (apFinsetTwo X ℓ k : Set ℕ).MapsTo (fun p => z p ℓ 2)
      (rootsOfUnityFinset221 ℓ : Set ℂ) := by
    intro p hp
    exact Finset.mem_coe.mpr
      (mem_rootsOfUnityFinset221 hm (hz p (Finset.mem_coe.mp hp)))
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  have hR : ((apFinsetTwo X ℓ k).card : ℝ) =
      ∑ v ∈ rootsOfUnityFinset221 ℓ, residueCount1D z X ℓ k v := by
    unfold residueCount1D
    rw [← Nat.cast_sum, ← hcard]
  exact hR.symm

/-- **1-D orbit count** of the order class `d` of `μ_ℓ`: the class count summed
over the order-`d` fibre `φ(d) = #(μ_ℓ ∩ {order d})`. -/
noncomputable def orbitCount1D (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (k : ℤ) (d : ℕ) : ℝ :=
  ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d), residueCount1D z X ℓ k v

/-- The 1-D orbit counts partition the AP count. -/
theorem sum_orbitCount1D {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {k : ℤ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinsetTwo X ℓ k, z p ℓ 2 ^ ℓ = 1) :
    ∑ d ∈ ℓ.divisors, orbitCount1D z X ℓ k d = ((apFinsetTwo X ℓ k).card : ℝ) := by
  unfold orbitCount1D
  rw [Finset.sum_fiberwise_of_maps_to (fun v hv =>
    Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one
      (pow_eq_one_of_mem_rootsOfUnityFinset221 hv), hℓ.ne'⟩)]
  exact sum_residueCount1D hℓ hz

/-- Within-orbit part of the 1-D `χ²`: centred squares inside each order class
of `μ_ℓ`. -/
noncomputable def withinOrbit1D (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ∑ d ∈ ℓ.divisors,
    ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
      (residueCount1D z X ℓ k v - orbitCount1D z X ℓ k d / (Nat.totient d : ℝ)) ^ 2

/-- **Orbit (Pearson) part of the 1-D `χ²`**: the orbit counts against the
uniform expectation `φ(d)·N/ℓ` (the centre of the 1-D `μ_ℓ` model, which is
`π/finrank` asymptotically when the image subgroup has order `ℓ`), weighted by
`1/φ(d)`. -/
noncomputable def orbitWeighted1D (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ∑ d ∈ ℓ.divisors,
    (1 / (Nat.totient d : ℝ)) *
      (orbitCount1D z X ℓ k d -
        (Nat.totient d : ℝ) * ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ)) ^ 2

/-- The 1-D `χ²` statistic `∑_{v ∈ μ_ℓ} (N_v − N/ℓ)²`. -/
noncomputable def chiSq1D (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ∑ v ∈ rootsOfUnityFinset221 ℓ,
    (residueCount1D z X ℓ k v - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ)) ^ 2

/-- **Exact 1-D `χ²` decomposition**: `χ² = withinOrbit + orbitWeighted` over
`μ_ℓ` (the `2ℓ → ℓ` instance of the Phase 237 decomposition). -/
theorem chiSq1D_eq_withinOrbit_add_orbitWeighted1D {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {k : ℤ}
    (hℓ : 0 < ℓ) :
    chiSq1D z X ℓ k = withinOrbit1D z X ℓ k + orbitWeighted1D z X ℓ k := by
  have h := sum_centered_eq_within_add_orbit237 (m := ℓ) hℓ.ne'
    (s := rootsOfUnityFinset221 ℓ)
    (f := fun v => residueCount1D z X ℓ k v)
    (N := ((apFinsetTwo X ℓ k).card : ℝ))
    (fun v hv => pow_eq_one_of_mem_rootsOfUnityFinset221 hv)
    (fun d hd => by rw [card_filter_orderOf237 hℓ.ne' hd])
  simpa only [chiSq1D, withinOrbit1D, orbitWeighted1D, orbitCount1D] using h

/-- The `d = 1` orbit count of the 1-D model is the class count of `1`. -/
theorem orbitCount1D_one {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {k : ℤ} (hℓ : 0 < ℓ) :
    orbitCount1D z X ℓ k 1 = residueCount1D z X ℓ k 1 := by
  unfold orbitCount1D
  rw [filter_orderOf_one237 hℓ.ne']
  simp

/-- **The `d = 1` term of the 1-D aggregate**: `(N₁ − N/ℓ)² ≤
orbitWeighted1D` (at the correct centre `N/ℓ`). -/
theorem sq_classDev1D_le_orbitWeighted1D {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {k : ℤ}
    (hℓ : 0 < ℓ) :
    (residueCount1D z X ℓ k 1 - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ)) ^ 2 ≤
      orbitWeighted1D z X ℓ k := by
  have hmem : 1 ∈ ℓ.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hℓ.ne'⟩
  have hsingle := Finset.single_le_sum
    (f := fun d => (1 / (Nat.totient d : ℝ)) *
      (orbitCount1D z X ℓ k d -
        (Nat.totient d : ℝ) * ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ)) ^ 2)
    (fun d _ => mul_nonneg (by positivity) (sq_nonneg _)) hmem
  rw [orbitCount1D_one hℓ, Nat.totient_one] at hsingle
  simpa only [orbitWeighted1D, Nat.cast_one, one_div, inv_one, one_mul] using hsingle

/-! ## 2. The exact centre mismatch and the concrete `(1,1)` collapse -/

/-- **Exact centre decomposition**: the `ℓ²`-centre deviation is the `ℓ`-centre
deviation plus the exact correction `N(ℓ−1)/ℓ²`.  The `ℓ`-centre is the
Chebotarev centre `π/[K2MN ℓ ℓ k]` when the image of the Kummer pair is all of
`μ_ℓ × μ_ℓ`; at `k = ±2^a` the image has order `ℓ` and the `ℓ²`-centre is the
wrong one. -/
theorem levelDevTwo_eq_correctedDev_add_centre {k : ℤ} {X ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    ((levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2) =
      ((levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ)) +
        ((apFinsetTwo X ℓ k).card : ℝ) * ((ℓ : ℝ) - 1) / (ℓ : ℝ) ^ 2 := by
  have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  field_simp
  ring

/-- At `k = 2^a` the `(1,1)` class count of the 2-D pair is the `1` class count
of the first coordinate: `z₁ = 1` forces `z₂ = 1` because
`k^{(p−1)/ℓ} = ((2^{(p−1)/ℓ})^a)`. -/
theorem residueCount2D_one_one_eq_residueCount1D_two_pow {X ℓ : ℕ} (hℓp : ℓ.Prime)
    (_h3 : 3 ≤ ℓ) (a : ℕ) :
    residueCount2D powResidueValTwo powResidueValTwo X ℓ ((2 : ℤ) ^ a) (1, 1) =
      residueCount1D powResidueValTwo X ℓ ((2 : ℤ) ^ a) 1 := by
  unfold residueCount2D residueCount1D
  have h : (apFinsetTwo X ℓ ((2 : ℤ) ^ a)).filter
        (fun p => (powResidueValTwo p ℓ 2, powResidueValTwo p ℓ ((2 : ℤ) ^ a)) = (1, 1)) =
      (apFinsetTwo X ℓ ((2 : ℤ) ^ a)).filter (fun p => powResidueValTwo p ℓ 2 = 1) := by
    apply Finset.filter_congr
    intro p hp
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, -⟩
      exact h1
    · intro h1
      refine ⟨h1, ?_⟩
      obtain ⟨hp3, -, hpp, hp2k, hdvd⟩ := mem_apFinsetTwo.mp hp
      have : Fact p.Prime := ⟨hpp⟩
      have h2ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
        have h : ((2 : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hd
          have := Nat.le_of_dvd (by norm_num) hd
          omega
        simpa using h
      have hkne : (((2 : ℤ) ^ a : ℤ) : ZMod p) ≠ 0 := by
        push_cast
        exact pow_ne_zero a (by simpa using h2ne)
      have hspec2 := powResidueValTwo_spec p ℓ 2 hℓp.pos hpp hdvd h2ne
      have hspeck := powResidueValTwo_spec p ℓ ((2 : ℤ) ^ a) hℓp.pos hpp hdvd hkne
      have h2m : (2 : ZMod p) ^ ((p - 1) / ℓ) = 1 := by
        have := hspec2.2.mp h1
        simpa using this
      refine hspeck.2.mpr ?_
      rw [show (((2 : ℤ) ^ a : ℤ) : ZMod p) = (2 : ZMod p) ^ a by push_cast; ring]
      rw [← pow_mul, mul_comm, pow_mul, h2m, one_pow]
  rw [h]

/-- The `(1,1)` class count at `k = 2^a` is the base-2 level count
(`levelCountTwo_eq_residueCount2D_one_one`, read through the 1-D collapse). -/
theorem levelCountTwo_eq_residueCount1D_one_two_pow {X ℓ : ℕ} (hℓp : ℓ.Prime)
    (h3 : 3 ≤ ℓ) (a : ℕ) :
    (levelCountTwo ((2 : ℤ) ^ a) X ℓ ℓ : ℝ) =
      residueCount1D powResidueValTwo X ℓ ((2 : ℤ) ^ a) 1 := by
  rw [levelCountTwo_eq_residueCount2D_one_one admissibleTwo_powResidueValTwo hℓp h3,
    residueCount2D_one_one_eq_residueCount1D_two_pow hℓp h3 a]

/-! ## 3. The concrete `ℓ = 3` densities (unconditional)

At `ℓ = 3` both densities needed by the refutation are already in the tree:

* the AP count at `k = 2^a` is the mod-6 AP count
  (`apFinsetTwo_three_two_pow_eq_apMod6`, since `p ∤ 2^{a+1}` for every odd
  prime), whose `logX/X`-limit `1/2` is `tendsto_apMod6Finset170_mul_log_div`
  (Phase 170, from Mathlib's PNT in APs);
* the level count at `k = 2^a` is the count of primes `p ≡ 1 (6)` at which `2`
  is a cubic residue (`levelCountTwo_two_pow_eq` + `levelCountTwo_two_three_eq_cubicResidue220`),
  whose `logX/X`-limit `1/6` is `tendsto_cubicResidueAP220` (Phase 220, from
  fixed-field PIT for `M4 3 k` and `finrank_M4_three220CU = 6`).
-/

/-- **The base-2 AP count at `k = 2^a` is the mod-6 AP count**: the coprimality
condition `p ∤ 2^{a+1}` is automatic at odd primes, and `3 ∣ p − 1` is
`p ≡ 1 (mod 6)` at odd `p`. -/
theorem apFinsetTwo_three_two_pow_eq_apMod6 (a X : ℕ) :
    apFinsetTwo X 3 ((2 : ℤ) ^ a) = apMod6Finset170 X := by
  ext p
  rw [mem_apFinsetTwo, mem_apMod6Finset170]
  constructor
  · rintro ⟨hp3, hpX, hpp, h2k, hdvd⟩
    have hpne2 : p ≠ 2 := by omega
    have hodd : Odd p := hpp.odd_of_ne_two hpne2
    obtain ⟨j, hj⟩ := hodd
    refine ⟨by omega, hpX, hpp, ?_⟩
    have h6 : 6 ∣ p - 1 := by omega
    have hp6 : p % 6 = 1 := by
      have hp1 : p = (p - 1) + 1 := by omega
      rw [hp1, Nat.add_mod, Nat.mod_eq_zero_of_dvd h6]
    simpa only [Nat.ModEq, Nat.reduceMod] using hp6
  · rintro ⟨hp0, hpX, hpp, hmod⟩
    have hpm : p % 6 = 1 := hmod
    have h6 : 6 ∣ p - 1 := by omega
    have hpne2 : p ≠ 2 := by
      intro h
      rw [h] at h6
      norm_num at h6
    have hp3 : 3 ≤ p := by
      have := hpp.two_le
      omega
    refine ⟨hp3, hpX, hpp, ?_, by omega⟩
    intro hdvd
    have h2 : (p : ℤ) ∣ (2 : ℤ) ^ (a + 1) := by
      rw [pow_succ]
      simpa [mul_comm] using hdvd
    have h2' : p ∣ 2 ^ (a + 1) := by
      have := Int.ofNat_dvd.mp (show (p : ℤ) ∣ ((2 ^ (a + 1) : ℕ) : ℤ) by
        simpa using h2)
      simpa using this
    have hpdvd : p ∣ 2 := hpp.dvd_of_dvd_pow h2'
    have hple : p ≤ 2 := Nat.le_of_dvd (by norm_num) hpdvd
    omega

/-- The AP count at `k = 2^a`, `ℓ = 3`, has `logX/X`-limit `1/2`. -/
theorem tendsto_apFinsetTwo_three_two_pow_mul_log_div (a : ℕ) :
    Tendsto (fun X : ℕ => ((apFinsetTwo X 3 ((2 : ℤ) ^ a)).card : ℝ) *
      Real.log (X : ℝ) / (X : ℝ)) atTop (𝓝 (1 / 2)) := by
  have h : (fun X : ℕ => ((apFinsetTwo X 3 ((2 : ℤ) ^ a)).card : ℝ) *
      Real.log (X : ℝ) / (X : ℝ)) =
      fun X : ℕ => ((apMod6Finset170 X).card : ℝ) * Real.log (X : ℝ) / (X : ℝ) := by
    funext X
    rw [apFinsetTwo_three_two_pow_eq_apMod6]
  rw [h]
  exact tendsto_apMod6Finset170_mul_log_div

/-- **The level count at `k = 2` is the cubic-residue AP count** of Phase 220:
both count `p ≤ X` prime with `p ≡ 1 (6)` and `2^{(p−1)/3} = 1`. -/
theorem levelCountTwo_two_three_eq_cubicResidue220 (X : ℕ) :
    levelCountTwo 2 X 3 3 = (cubicResidueAPFinset220 X 2).card := by
  have hE : E4' 3 2 ⊆ {2, 3} := E4'_subset (by norm_num) (by norm_num : (2 : ℤ) ≠ 0)
  -- The common normal form: `p ∈ [3,X]`, prime, `3 ∣ p − 1`, `2` cubic residue.
  set core : Finset ℕ := (Finset.Icc 3 X).filter (fun p =>
    p.Prime ∧ 3 ∣ p - 1 ∧ (2 : ZMod p) ^ ((p - 1) / 3) = 1) with hcore
  have hL : levelCountTwo 2 X 3 3 = core.card := by
    rw [hcore]
    unfold levelCountTwo
    congr 1
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨hpp, h1, -, h2, -⟩
      exact ⟨hpp, h1, h2⟩
    · rintro ⟨hpp, h1, h2⟩
      exact ⟨hpp, h1, h1, h2, by simpa using h2⟩
  have hR : (cubicResidueAPFinset220 X 2).card = core.card := by
    rw [hcore]
    congr 1
    unfold cubicResidueAPFinset220 apFinset169 cubicResidueTwo220
    rw [Finset.filter_filter]
    -- `{p ∈ [2,X] : prime, p ∉ E, 6 ∣ p−1, R} = {p ∈ [3,X] : prime, 3 ∣ p−1, R}`
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp2, hpX⟩, ⟨hpp, hpE, h6⟩, hR⟩
      have hpne2 : p ≠ 2 := by
        intro h
        rw [h] at h6
        norm_num at h6
      have hp3 : 3 ≤ p := by
        have := hpp.two_le
        omega
      exact ⟨⟨hp3, hpX⟩, hpp, by omega, hR⟩
    · rintro ⟨⟨hp3, hpX⟩, hpp, h3, hR⟩
      have hpne2 : p ≠ 2 := by omega
      have hodd : Odd p := hpp.odd_of_ne_two hpne2
      obtain ⟨j, hj⟩ := hodd
      have hpE : p ∉ E4' 3 2 := by
        intro hmem
        have h := hE hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h <;> omega
      exact ⟨⟨by omega, hpX⟩, ⟨hpp, hpE, by omega⟩, hR⟩
  rw [hL, hR]

/-- The level count at `k = 2`, `ℓ = 3`, has `logX/X`-limit `1/6`. -/
theorem tendsto_levelCountTwo_two_mul_log_div :
    Tendsto (fun X : ℕ => (levelCountTwo 2 X 3 3 : ℝ) *
      Real.log (X : ℝ) / (X : ℝ)) atTop (𝓝 (1 / 6)) := by
  have h := tendsto_cubicResidueAP220 (k := 2) (by norm_num)
  simpa only [levelCountTwo_two_three_eq_cubicResidue220] using h

/-- The level count at `k = 2^a`, `ℓ = 3`, has `logX/X`-limit `1/6`. -/
theorem tendsto_levelCountTwo_two_pow_mul_log_div (a : ℕ) :
    Tendsto (fun X : ℕ => (levelCountTwo ((2 : ℤ) ^ a) X 3 3 : ℝ) *
      Real.log (X : ℝ) / (X : ℝ)) atTop (𝓝 (1 / 6)) := by
  have h : (fun X : ℕ => (levelCountTwo ((2 : ℤ) ^ a) X 3 3 : ℝ) *
      Real.log (X : ℝ) / (X : ℝ)) =
      fun X : ℕ => (levelCountTwo 2 X 3 3 : ℝ) * Real.log (X : ℝ) / (X : ℝ) := by
    funext X
    rw [levelCountTwo_two_pow_eq a X 3]
  rw [h]
  exact tendsto_levelCountTwo_two_mul_log_div

/-! ## 4. The centre-model refutation at `k = 2^a`, `ℓ = 3`

The `(1,1)` term of the orbit aggregate is `(levelCountTwo − N/3²)²`
(`sq_classDev2D_le_orbitWeighted2D`, `sq_levelDevTwo_le_orbitWeighted2D_240`).
With the two §3 limits,
`(levelCountTwo − N/9)·logX/X → 1/6 − (1/9)(1/2) = 1/9`, so
`(levelCountTwo − N/9)²·(logX/X)² → 1/81`: the `ℓ²`-centre deviation is
`Ω(X/logX)`, i.e. its square is `Ω(X²/log²X)`, while the orbit bound needed by
the wall is `O(X^{3/2}/log⁵X)`.
-/

/-- **The `ℓ = 3` centre-mismatch limit**: `(levelCountTwo − N/9)·logX/X → 1/9`
at `k = 2^a`.  The constant `1/9 = 1/6 − 1/18` is the difference between the
true split density `1/6` and the `ℓ²`-centre expectation `(1/9)·(1/2)`. -/
theorem tendsto_levelDevTwo_two_pow_mul_log_div (a : ℕ) :
    Tendsto (fun X : ℕ =>
      ((levelCountTwo ((2 : ℤ) ^ a) X 3 3 : ℝ) -
          ((apFinsetTwo X 3 ((2 : ℤ) ^ a)).card : ℝ) / 9) *
        Real.log (X : ℝ) / (X : ℝ)) atTop (𝓝 (1 / 9)) := by
  have hL := tendsto_levelCountTwo_two_pow_mul_log_div a
  have hN := tendsto_apFinsetTwo_three_two_pow_mul_log_div a
  have h := hL.sub (hN.div_const 9)
  have hval : (1 : ℝ) / 6 - 1 / 2 / 9 = 1 / 9 := by norm_num
  rw [hval] at h
  convert h using 1
  ext X
  ring

/-- **The squared centre-mismatch limit**: `(levelCountTwo − N/9)²·(logX/X)² →
1/81 = (π²/81)/π²` at `k = 2^a`. -/
theorem tendsto_levelDevTwo_sq_mul_log_div_sq (a : ℕ) :
    Tendsto (fun X : ℕ =>
      ((levelCountTwo ((2 : ℤ) ^ a) X 3 3 : ℝ) -
          ((apFinsetTwo X 3 ((2 : ℤ) ^ a)).card : ℝ) / 9) ^ 2 *
        (Real.log (X : ℝ) / (X : ℝ)) ^ 2) atTop (𝓝 (1 / 81)) := by
  have h := (tendsto_levelDevTwo_two_pow_mul_log_div a).pow 2
  convert h using 1
  · ext X
    ring
  · norm_num

/-- **Eventual lower bound**: `orbitWeighted2D ≥ (1/162)·X²/log²X` eventually,
at `ℓ = 3`, `k = 2^a`. -/
theorem eventually_orbitWeighted2D_three_two_pow_ge_one_div_162 (a : ℕ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (1 / 162 : ℝ) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 ≤
        orbitWeighted2D powResidueValTwo powResidueValTwo X 3 ((2 : ℤ) ^ a) := by
  have hlim := tendsto_levelDevTwo_sq_mul_log_div_sq a
  have hev : ∀ᶠ X : ℕ in atTop,
      (1 / 162 : ℝ) ≤
        ((levelCountTwo ((2 : ℤ) ^ a) X 3 3 : ℝ) -
            ((apFinsetTwo X 3 ((2 : ℤ) ^ a)).card : ℝ) / 9) ^ 2 *
          (Real.log (X : ℝ) / (X : ℝ)) ^ 2 := by
    have hmem := hlim.eventually
      (Metric.ball_mem_nhds (1 / 81 : ℝ) (by norm_num : (0 : ℝ) < 1 / 81 - 1 / 162))
    filter_upwards [hmem] with X hX
    rw [Real.dist_eq] at hX
    have hlt := (abs_lt.mp hX).1
    linarith
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 2))
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨h1, hX2⟩ := hX₀ X hX
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hdev :
      (1 / 162 : ℝ) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 ≤
        ((levelCountTwo ((2 : ℤ) ^ a) X 3 3 : ℝ) -
            ((apFinsetTwo X 3 ((2 : ℤ) ^ a)).card : ℝ) / 9) ^ 2 := by
    have h3 : (1 / 162 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 ≤
        ((levelCountTwo ((2 : ℤ) ^ a) X 3 3 : ℝ) -
            ((apFinsetTwo X 3 ((2 : ℤ) ^ a)).card : ℝ) / 9) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right h1
        (by positivity : (0 : ℝ) ≤ ((X : ℝ) / Real.log (X : ℝ)) ^ 2)
      have hone : (Real.log (X : ℝ) / (X : ℝ)) ^ 2 *
          ((X : ℝ) / Real.log (X : ℝ)) ^ 2 = 1 := by
        field_simp
      rw [mul_assoc, hone, mul_one] at hmul
      exact hmul
    calc (1 / 162 : ℝ) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2
        = (1 / 162 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 := by ring
      _ ≤ _ := h3
  have h240 := sq_levelDevTwo_le_orbitWeighted2D_240 (X := X) (k := (2 : ℤ) ^ a)
    (ℓ := 3) (by norm_num) (by norm_num)
  have h9 : ((3 : ℝ) ^ 2) = 9 := by norm_num
  exact le_trans hdev (by simpa only [Nat.cast_ofNat, h9] using h240)

/-- `x^{3/2} = x·√x` for `x > 0`. -/
theorem rpow_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  have h1 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [h1, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]

/-- **The `ℓ²`-centre orbit model is dead at `k = 2^a`**: for every constant
`C`, the orbit aggregate at `ℓ = 3` is not eventually `≤ C·X^{3/2}/(log X)^5`.
The proof uses only the `(1,1)` term: it is `Ω(X²/log²X)` by §3/§4, while the
assumed bound is `o(X²/log²X)` on that scale. -/
theorem not_eventually_orbitWeighted2D_two_pow_le (a : ℕ) (C : ℝ) :
    ¬ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      orbitWeighted2D powResidueValTwo powResidueValTwo X 3 ((2 : ℤ) ^ a) ≤
        C * (X : ℝ) ^ (3 / 2 : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
  rintro ⟨X₀, hX₀⟩
  obtain ⟨X₁, hX₁⟩ := eventually_orbitWeighted2D_three_two_pow_ge_one_div_162 a
  set M : ℕ := 162 * (⌊|C|⌋₊ + 1) with hM
  set X : ℕ := max X₀ (max X₁ (max 3 (M ^ 2))) with hXdef
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) le_rfl
  have hX1 : X₁ ≤ X := by
    calc X₁ ≤ max X₁ (max 3 (M ^ 2)) := le_max_left _ _
      _ ≤ max X₀ (max X₁ (max 3 (M ^ 2))) := le_max_right _ _
  have hX3 : 3 ≤ X := by
    calc 3 ≤ max 3 (M ^ 2) := le_max_left _ _
      _ ≤ max X₁ (max 3 (M ^ 2)) := le_max_right _ _
      _ ≤ max X₀ (max X₁ (max 3 (M ^ 2))) := le_max_right _ _
  have hXM : M ^ 2 ≤ X := by
    calc M ^ 2 ≤ max 3 (M ^ 2) := le_max_right _ _
      _ ≤ max X₁ (max 3 (M ^ 2)) := le_max_right _ _
      _ ≤ max X₀ (max X₁ (max 3 (M ^ 2))) := le_max_right _ _
  have hbound := hX₀ X hX0
  have hlow := hX₁ X hX1
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hA : (1 / 162 : ℝ) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 ≤
      C * (X : ℝ) ^ (3 / 2 : ℝ) / (Real.log (X : ℝ)) ^ 5 := le_trans hlow hbound
  have hlog1 : 1 ≤ Real.log (X : ℝ) := by
    have hXe : Real.exp 1 ≤ (X : ℝ) := by
      have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := by rw [Real.log_exp]
      _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) hXe
  -- Clear the denominators of `hA`: `(1/162)·X²·log³ ≤ C·X^{3/2}`.
  have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
  have hclear : (1 / 162 : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 ≤
      C * (X : ℝ) ^ (3 / 2 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hA (le_of_lt (pow_pos hlogpos 5))
    have h2 : (1 / 162 : ℝ) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 *
        (Real.log (X : ℝ)) ^ 5 =
        (1 / 162 : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 := by
      field_simp
    have h3 : C * (X : ℝ) ^ (3 / 2 : ℝ) / (Real.log (X : ℝ)) ^ 5 *
        (Real.log (X : ℝ)) ^ 5 = C * (X : ℝ) ^ (3 / 2 : ℝ) := by
      field_simp
    rwa [h2, h3] at h
  -- `X^{3/2} = X·√X`, then divide by `X·√X = (√X)³ > 0`.
  have hm : (1 / 162 : ℝ) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤ C := by
    rw [rpow_three_halves hXpos] at hclear
    have hb : 0 < (X : ℝ) * Real.sqrt (X : ℝ) :=
      mul_pos hXpos (Real.sqrt_pos.mpr hXpos)
    have h4 : (1 / 162 : ℝ) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 *
        ((X : ℝ) * Real.sqrt (X : ℝ)) =
        (1 / 162 : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 := by
      calc (1 / 162 : ℝ) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 *
          ((X : ℝ) * Real.sqrt (X : ℝ))
          = (1 / 162 : ℝ) * (Real.log (X : ℝ)) ^ 3 *
              ((X : ℝ) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ))) := by ring
        _ = (1 / 162 : ℝ) * (Real.log (X : ℝ)) ^ 3 * ((X : ℝ) * (X : ℝ)) := by rw [hsq]
        _ = (1 / 162 : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 := by ring
    rw [← h4] at hclear
    by_contra hcon
    rw [not_le] at hcon
    have hlt := mul_lt_mul_of_pos_right hcon hb
    linarith
  have hlog3 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 := by
    have h13 : (1 : ℝ) ^ 3 ≤ (Real.log (X : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hlog1 3
    simpa using h13
  have hnn : (0 : ℝ) ≤ (1 / 162 : ℝ) * Real.sqrt (X : ℝ) := by positivity
  have hle := mul_le_mul_of_nonneg_left hlog3 hnn
  rw [mul_one] at hle
  have hMle : (M : ℝ) ≤ Real.sqrt (X : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    calc (M : ℝ) ^ 2 = ((M ^ 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (X : ℝ) := by exact_mod_cast hXM
  have hMgt : 162 * |C| < (M : ℝ) := by
    have h1 : |C| < (⌊|C|⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one |C|
    have hMeq : (M : ℝ) = 162 * ((⌊|C|⌋₊ : ℝ) + 1) := by
      simp only [hM, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      norm_num
    rw [hMeq]
    exact mul_lt_mul_of_pos_left h1 (by norm_num)
  have hbig : C < (1 / 162 : ℝ) * Real.sqrt (X : ℝ) := by
    have h1 : 162 * |C| < Real.sqrt (X : ℝ) := lt_of_lt_of_le hMgt hMle
    have h2 : |C| < Real.sqrt (X : ℝ) / 162 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 162)]
      linarith
    calc C ≤ |C| := le_abs_self C
      _ < Real.sqrt (X : ℝ) / 162 := h2
      _ = (1 / 162 : ℝ) * Real.sqrt (X : ℝ) := by ring
  exact absurd (le_trans hle hm) (not_le.mpr hbig)

/-- The 2-D orbit aggregate is a sum of nonnegative squares. -/
theorem orbitWeighted2D_nonneg (z₁ z₂ : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (k : ℤ) :
    0 ≤ orbitWeighted2D z₁ z₂ X ℓ k := by
  unfold orbitWeighted2D
  refine Finset.sum_nonneg fun d₁ _ => Finset.sum_nonneg fun d₂ _ => ?_
  exact mul_nonneg (by positivity) (sq_nonneg _)

/-- `3` is a prime level as soon as `X ≥ 16`: then `3 ≤ √X · log X`. -/
theorem mem_levelRangeTwo_three {X : ℕ} (hX : 16 ≤ X) : 3 ∈ levelRangeTwo X := by
  rw [mem_levelRangeTwo]
  have hX3 : 3 ≤ X := by omega
  have hlog1 : 1 ≤ Real.log (X : ℝ) := by
    have hXe : Real.exp 1 ≤ (X : ℝ) := by
      have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := by rw [Real.log_exp]
      _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) hXe
  have hsqrt4 : (4 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    calc (4 : ℝ) ^ 2 = 16 := by norm_num
      _ ≤ (X : ℝ) := by exact_mod_cast hX
  refine ⟨by omega, by omega, by norm_num, ?_⟩
  calc (3 : ℝ) ≤ 4 * 1 := by norm_num
    _ ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
      mul_le_mul hsqrt4 hlog1 (by norm_num) (by positivity)

/-- **The summed `ℓ²`-centre orbit model is dead at `k = 2^a`**: the orbit
aggregates summed over the prime levels `levelRangeTwo X` are not eventually
`≤ C·X^{3/2}/(log X)^5` either.  Every summand is nonnegative
(`orbitWeighted2D_nonneg`), so the `ℓ = 3` summand alone already violates the
bound (`not_eventually_orbitWeighted2D_two_pow_le`); `3 ∈ levelRangeTwo X` for
`X ≥ 16` (`mem_levelRangeTwo_three`). -/
theorem not_eventually_sum_levelRangeTwo_orbitWeighted2D_two_pow_le (a : ℕ) (C : ℝ) :
    ¬ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ levelRangeTwo X,
          orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ ((2 : ℤ) ^ a)) ≤
        C * (X : ℝ) ^ (3 / 2 : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
  rintro ⟨X₀, hX₀⟩
  apply not_eventually_orbitWeighted2D_two_pow_le a C
  refine ⟨max X₀ 16, fun X hX => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX16 : 16 ≤ X := le_trans (le_max_right _ _) hX
  have hsingle : orbitWeighted2D powResidueValTwo powResidueValTwo X 3 ((2 : ℤ) ^ a) ≤
      ∑ ℓ ∈ levelRangeTwo X,
        orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ ((2 : ℤ) ^ a) :=
    Finset.single_le_sum
      (f := fun ℓ => orbitWeighted2D powResidueValTwo powResidueValTwo X ℓ ((2 : ℤ) ^ a))
      (fun ℓ _ => orbitWeighted2D_nonneg powResidueValTwo powResidueValTwo X ℓ ((2 : ℤ) ^ a))
      (mem_levelRangeTwo_three hX16)
  exact le_trans hsingle (hX₀ X hX0)

end ProofGen.Erdos479
