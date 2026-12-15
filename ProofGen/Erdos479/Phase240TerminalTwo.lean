module

public import ProofGen.Erdos479.Phase240K2MNDensity
public import ProofGen.Erdos479.Phase240PPowTwo
public import ProofGen.Erdos479.Phase240SignedEquidTwo
public import ProofGen.Erdos479.Phase39Density
public import ProofGen.Erdos479.Phase228Discover2

/-!
# Erdős Problem 479: Phase 240 (terminal) — the base-2 terminal package

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Base-2 terminal package (idea I3 of `research/wave6/WALL_E_oddk.md`,
fleshed out by `research/wave6/ODD_TOWER_DESIGN.md`): the port of the
base-4 terminal master `terminal_package230_geoConst`
(`Phase230Consolidate.lean:372`) to the base-2 chain.  The base-2 chain has
no `Even k` anchor (`trackF_pair_mem_A` is parity-free), so the package is
stated for every `k ≠ 1`.  `terminal_packageTwo_odd` records the odd-`k`
form: there `Odd k` is only used to conclude that the infinitely many
solutions are odd (`odd_of_mem_A_of_odd`), never to restrict the inputs.

## The chain (all links proved in the tree)

`DensityHypTwo → Σ_{p∈P_k} 1/p = ∞` (`tendsto_sumInvPrimeTwo_of_DensityHypTwo`,
the base-2 port of `tendsto_sumInvPrimeFour_of_DensityHyp`, Phase 39)
`→ mainTwo → ∞` (`mainDivergesTwo_of_PPowHypTwo_of_tendsto_sumInvPrimeTwo`,
`PPowHypTwo` from Phase 240 supplies eventual `ω₂ ≥ 1`)
`→ nuSumTwo → ∞` (`WeakSignedEquidTwo240`, Phase 240)
`→ (solutionSet k).Infinite → (A k).Infinite` (`k ≠ 1`, Phase 22 + `solutionSet_eq_A`).

## The Kummer remainder at base 2 (named, open)

`KummerSignedRemainderTwo` is the base-2 mirror of `KummerSignedRemainder220`
(`Phase220Canonical.lean:682`): an `O(X/(log X)²)` bound on the level-summed
signed deviation of the base-2 tower `K2MN ℓ ℓ k` (`kummerSignedDevTwo`,
stated with `levelCountTwo` so it needs no instances).  `SectorDensityBridgeTwo`
is the missing consumer, the port of
`sectorGeo230_of_correctedPiConst230 ∘ density228_of_sectorGeo228`
(both PROVEN at base 4): from the Kummer remainder and the FinPass margin of
`SectorSplitHypTwo` it produces the geometric sector density `SectorGeoTwo`,
from which `densityHypTwo_of_sectorGeoTwo` (proved here) yields
`DensityHypTwo`.  All three are named `Prop`s, never axioms.

Erdős 479 remains **OPEN**: every theorem here is conditional on named open
inputs and no infinitude is proved unconditionally.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Density of admissible primes at base 2 -/

/-- **Positive lower density of admissible primes (base 2).**  The base-2
mirror of `DensityHypFour` (`Phase39Density.lean:33`), which is missing from
the tree (`ODD_TOWER_DESIGN.md` §4.2 item 25). -/
def DensityHypTwo (k : ℤ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    c * (Nat.primeCounting X : ℝ) ≤ ((admLeTwo k X).card : ℝ)

/-- Admissible primes up to `X` are primes up to `X`. -/
theorem card_admLeTwo_le_primeCounting (k : ℤ) (X : ℕ) :
    (admLeTwo k X).card ≤ Nat.primeCounting X := by
  have h1 : Nat.primeCounting X =
      ((Finset.range (X + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    exact Nat.count_eq_card_filter_range Nat.Prime (X + 1)
  rw [h1]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpX, hprime, -, -, -⟩ := mem_admLeTwo_iff.mp hp
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpX), hprime⟩

/-- `sumInvPrimeTwo` is monotone in `X`. -/
theorem sumInvPrimeTwo_mono {k : ℤ} {X Y : ℕ} (hXY : X ≤ Y) :
    sumInvPrimeTwo k X ≤ sumInvPrimeTwo k Y := by
  unfold sumInvPrimeTwo
  exact Finset.sum_le_sum_of_subset_of_nonneg (admLeTwo_mono hXY)
    (fun p _ _ => by positivity)

/-- admLe prefix filter equality (base 2 mirror of `admLeFour_filter_le`,
`Phase38DivEquid.lean:81`). -/
theorem admLeTwo_filter_le {k : ℤ} {B X : ℕ} (hBX : B ≤ X) :
    (admLeTwo k X).filter (fun p => p ≤ B) = admLeTwo k B := by
  ext p
  simp only [Finset.mem_filter, mem_admLeTwo_iff]
  constructor
  · rintro ⟨⟨-, hpAdm⟩, hpB⟩
    exact ⟨hpB, hpAdm⟩
  · rintro ⟨hpB, hpAdm⟩
    exact ⟨⟨le_trans hpB hBX, hpAdm⟩, hpB⟩

/-- **Density ⟹ reciprocal divergence (base 2).**  Port of
`tendsto_sumInvPrimeFour_of_DensityHyp` (`Phase39Density.lean:113`): geometric
blocks of ratio `R > 16/c`, per-block `≥ c/(4 log X_{j+1}) ≥ c/(4(j+1)L)`,
summed against harmonic divergence.  The proof only uses
`admLeTwo ⊆ primes`, monotonicity of `admLeTwo` and the two-sided PNT
bounds, so it transports verbatim. -/
theorem tendsto_sumInvPrimeTwo_of_DensityHypTwo {k : ℤ} (hD : DensityHypTwo k) :
    Filter.Tendsto (sumInvPrimeTwo k) Filter.atTop Filter.atTop := by
  classical
  obtain ⟨c, hc, X0, hX0⟩ := hD
  obtain ⟨Xπ, hπ⟩ := primeCounting_bounds_eventually
  obtain ⟨R, hRgt⟩ := exists_nat_gt (max (16 / c) 2)
  have hR16 : 16 / c < (R : ℝ) := lt_of_le_of_lt (le_max_left _ _) hRgt
  have hR2 : (2 : ℝ) < (R : ℝ) := lt_of_le_of_lt (le_max_right _ _) hRgt
  have hR3 : 3 ≤ R := by exact_mod_cast (by linarith [hR2] : (2 : ℝ) < R)
  have hR1 : 1 ≤ R := by omega
  have hcR : (16 : ℝ) < (R : ℝ) * c := by
    have h := mul_lt_mul_of_pos_right hR16 hc
    rwa [div_mul_cancel₀ 16 hc.ne'] at h
  -- starting point Y: above density threshold, π threshold, ≥ R, ≥ 3
  set Y : ℕ := max X0 (max Xπ (max R 3)) with hYdef
  have hYX0 : X0 ≤ Y := le_max_left _ _
  have hYXπ : Xπ ≤ Y := le_trans (le_max_left _ _) (le_max_right _ _)
  have hYR : R ≤ Y :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hY3 : 3 ≤ Y := le_trans (le_max_right R 3)
    (le_trans (le_max_right Xπ (max R 3)) (le_max_right X0 (max Xπ (max R 3))))
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hlogY : 0 < Real.log (Y : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hlogR : 0 < Real.log (R : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  set L : ℝ := Real.log (Y : ℝ) + Real.log (R : ℝ) with hLdef
  have hLpos : 0 < L := add_pos hlogY hlogR
  -- block endpoints X_j = Y * R^j
  have hXjge : ∀ j : ℕ, Y ≤ Y * R ^ j := by
    intro j
    calc Y = Y * 1 := (mul_one Y).symm
      _ ≤ Y * R ^ j := Nat.mul_le_mul_left Y (one_le_pow₀ hR1)
  have hXjmono : ∀ {i j : ℕ}, i ≤ j → Y * R ^ i ≤ Y * R ^ j :=
    fun h => Nat.mul_le_mul_left Y (pow_le_pow_right₀ hR1 h)
  have hXjsucc : ∀ j : ℕ, Y * R ^ (j + 1) = (Y * R ^ j) * R := by
    intro j
    rw [pow_succ]
    ring
  have hlogXj : ∀ j : ℕ, Real.log ((Y * R ^ j : ℕ) : ℝ) =
      Real.log (Y : ℝ) + (j : ℝ) * Real.log (R : ℝ) := by
    intro j
    have hcast : ((Y * R ^ j : ℕ) : ℝ) = (Y : ℝ) * (R : ℝ) ^ j := by
      push_cast
      ring
    rw [hcast, Real.log_mul hYpos.ne'
      (pow_ne_zero j (by exact_mod_cast (by omega : R ≠ 0)))]
    rw [Real.log_pow]
  have hlogXjpos : ∀ j : ℕ, 0 < Real.log ((Y * R ^ j : ℕ) : ℝ) := by
    intro j
    rw [hlogXj j]
    have : (0 : ℝ) ≤ (j : ℝ) * Real.log (R : ℝ) :=
      mul_nonneg (Nat.cast_nonneg j) hlogR.le
    linarith
  have hlogstep : ∀ j : ℕ, Real.log ((Y * R ^ (j + 1) : ℕ) : ℝ) ≤
      2 * Real.log ((Y * R ^ j : ℕ) : ℝ) := by
    intro j
    rw [hlogXj (j + 1), hlogXj j]
    have hle : Real.log (R : ℝ) ≤
        Real.log (Y : ℝ) + (j : ℝ) * Real.log (R : ℝ) := by
      have h1 : Real.log (R : ℝ) ≤ Real.log (Y : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < R))
          (by exact_mod_cast hYR)
      have h2 : (0 : ℝ) ≤ (j : ℝ) * Real.log (R : ℝ) :=
        mul_nonneg (Nat.cast_nonneg j) hlogR.le
      linarith
    push_cast
    linarith
  have hlogle : ∀ j : ℕ, Real.log ((Y * R ^ (j + 1) : ℕ) : ℝ) ≤ ((j : ℝ) + 1) * L := by
    intro j
    rw [hlogXj (j + 1), hLdef]
    push_cast
    have h1 : (0 : ℝ) ≤ (j : ℝ) * Real.log (Y : ℝ) :=
      mul_nonneg (Nat.cast_nonneg j) hlogY.le
    nlinarith [h1]
  -- π(X_j) ≤ (c/2) π(X_{j+1})
  have hπhalf : ∀ j : ℕ, (Nat.primeCounting (Y * R ^ j) : ℝ) ≤
      (c / 2) * (Nat.primeCounting (Y * R ^ (j + 1)) : ℝ) := by
    intro j
    have hbound_j := (hπ (Y * R ^ j) (le_trans hYXπ (hXjge j))).2
    have hbound_succ :=
      (hπ (Y * R ^ (j + 1)) (le_trans hYXπ (hXjge (j + 1)))).1
    have hXjposR : (0 : ℝ) < ((Y * R ^ j : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos (by omega) (pow_pos (by omega) j))
    have hsuccposR : (0 : ℝ) < ((Y * R ^ (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos (by omega) (pow_pos (by omega) (j + 1)))
    have hstep1 : (c / 2) * (((Y * R ^ (j + 1) : ℕ) : ℝ) /
          (2 * Real.log ((Y * R ^ (j + 1) : ℕ) : ℝ))) ≤
        (c / 2) * (Nat.primeCounting (Y * R ^ (j + 1)) : ℝ) :=
      mul_le_mul_of_nonneg_left hbound_succ (by linarith [hc])
    have hstep2 : (c / 2) * (((Y * R ^ (j + 1) : ℕ) : ℝ) /
          (4 * Real.log ((Y * R ^ j : ℕ) : ℝ))) ≤
        (c / 2) * (((Y * R ^ (j + 1) : ℕ) : ℝ) /
          (2 * Real.log ((Y * R ^ (j + 1) : ℕ) : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith [hc])
      rw [div_le_div_iff₀
        (by have := hlogXjpos j
            positivity : (0:ℝ) < 4 * Real.log ((Y * R ^ j : ℕ) : ℝ))
        (by have := hlogXjpos (j + 1); positivity)]
      have hs := hlogstep j
      have hp1 : (0:ℝ) < Real.log ((Y * R ^ (j+1) : ℕ) : ℝ) := hlogXjpos (j+1)
      have hp2 : (0:ℝ) < Real.log ((Y * R ^ j : ℕ) : ℝ) := hlogXjpos j
      nlinarith [hsuccposR, hs, hp1, hp2]
    have hstep3 : (2 : ℝ) * ((Y * R ^ j : ℕ) : ℝ) /
          Real.log ((Y * R ^ j : ℕ) : ℝ) ≤
        (c / 2) * (((Y * R ^ (j + 1) : ℕ) : ℝ) /
          (4 * Real.log ((Y * R ^ j : ℕ) : ℝ))) := by
      have heq1 : (c / 2) * (((Y * R ^ (j + 1) : ℕ) : ℝ) /
            (4 * Real.log ((Y * R ^ j : ℕ) : ℝ))) =
          c * ((Y * R ^ (j + 1) : ℕ) : ℝ) /
            (8 * Real.log ((Y * R ^ j : ℕ) : ℝ)) := by
        field_simp
        ring
      rw [heq1]
      rw [div_le_div_iff₀ (hlogXjpos j)
        (by have := hlogXjpos j; positivity)]
      have hcast : ((Y * R ^ (j + 1) : ℕ) : ℝ) =
          ((Y * R ^ j : ℕ) : ℝ) * (R : ℝ) := by
        rw [hXjsucc j]
        push_cast
        ring
      rw [hcast]
      have h16 : (16 : ℝ) * ((Y * R ^ j : ℕ) : ℝ) ≤
          c * (((Y * R ^ j : ℕ) : ℝ) * (R : ℝ)) := by
        have hnn : (0 : ℝ) ≤ ((R : ℝ) * c - 16) * ((Y * R ^ j : ℕ) : ℝ) :=
          mul_nonneg (by linarith [hcR]) hXjposR.le
        nlinarith [hnn]
      have hlognn : (0 : ℝ) ≤ Real.log ((Y * R ^ j : ℕ) : ℝ) := (hlogXjpos j).le
      nlinarith [mul_le_mul_of_nonneg_right h16 hlognn]
    linarith [hbound_j, hstep1, hstep2, hstep3]
  -- block cardinality lower bound
  have hcard : ∀ j : ℕ, (c / 2) *
        (Nat.primeCounting (Y * R ^ (j + 1)) : ℝ) ≤
      ((((admLeTwo k (Y * R ^ (j + 1))).filter (fun p => Y * R ^ j < p)).card :
        ℝ)) := by
    intro j
    have hsucc : Y * R ^ j ≤ Y * R ^ (j + 1) := hXjmono (Nat.le_succ j)
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := admLeTwo k (Y * R ^ (j + 1))) (p := fun p => p ≤ Y * R ^ j)
    rw [admLeTwo_filter_le hsucc] at hsplit
    have hneg : (admLeTwo k (Y * R ^ (j + 1))).filter (fun p => ¬ p ≤ Y * R ^ j) =
        (admLeTwo k (Y * R ^ (j + 1))).filter (fun p => Y * R ^ j < p) := by
      apply Finset.filter_congr
      intro p _
      simp only [not_le]
    rw [hneg] at hsplit
    have hle_nat : (admLeTwo k (Y * R ^ j)).card ≤
        (admLeTwo k (Y * R ^ (j + 1))).card :=
      Finset.card_le_card (admLeTwo_mono hsucc)
    have hcardR : ((((admLeTwo k (Y * R ^ (j + 1))).filter
          (fun p => Y * R ^ j < p)).card : ℝ)) =
        ((admLeTwo k (Y * R ^ (j + 1))).card : ℝ) -
          ((admLeTwo k (Y * R ^ j)).card : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) hsplit
      push_cast at h
      linarith [h]
    have hA1 : c * (Nat.primeCounting (Y * R ^ (j + 1)) : ℝ) ≤
        ((admLeTwo k (Y * R ^ (j + 1))).card : ℝ) :=
      hX0 _ (le_trans hYX0 (hXjge (j + 1)))
    have hA2 : ((admLeTwo k (Y * R ^ j)).card : ℝ) ≤
        (Nat.primeCounting (Y * R ^ j) : ℝ) := by
      exact_mod_cast card_admLeTwo_le_primeCounting k (Y * R ^ j)
    have hhalf := hπhalf j
    rw [hcardR]
    linarith [hA1, hA2, hhalf]
  -- block sum lower bound
  have hsum : ∀ j : ℕ, c / (4 * ((j : ℝ) + 1) * L) ≤
      ∑ p ∈ (admLeTwo k (Y * R ^ (j + 1))).filter (fun p => Y * R ^ j < p),
        ((p : ℝ))⁻¹ := by
    intro j
    have hsuccposR : (0 : ℝ) < ((Y * R ^ (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos (by omega) (pow_pos (by omega) (j + 1)))
    have hlogpos : 0 < Real.log ((Y * R ^ (j + 1) : ℕ) : ℝ) := hlogXjpos (j + 1)
    have hbound_succ := (hπ (Y * R ^ (j + 1)) (le_trans hYXπ (hXjge (j + 1)))).1
    have hcardj := hcard j
    have hge1 : (c / 2) * (((Y * R ^ (j + 1) : ℕ) : ℝ) /
          (2 * Real.log ((Y * R ^ (j + 1) : ℕ) : ℝ))) ≤
        ((((admLeTwo k (Y * R ^ (j + 1))).filter (fun p => Y * R ^ j < p)).card :
          ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_left hbound_succ (by linarith [hc])) hcardj
    calc c / (4 * ((j : ℝ) + 1) * L)
        ≤ c / (4 * Real.log ((Y * R ^ (j + 1) : ℕ) : ℝ)) := by
          apply div_le_div_of_nonneg_left hc.le (by positivity)
          have h := hlogle j
          have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
          nlinarith [h, hLpos, hj1, hlogpos]
      _ = ((c / 2) * (((Y * R ^ (j + 1) : ℕ) : ℝ) /
            (2 * Real.log ((Y * R ^ (j + 1) : ℕ) : ℝ)))) /
            ((Y * R ^ (j + 1) : ℕ) : ℝ) := by
          field_simp
          ring
      _ ≤ ((((admLeTwo k (Y * R ^ (j + 1))).filter
              (fun p => Y * R ^ j < p)).card : ℝ)) /
            ((Y * R ^ (j + 1) : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hsuccposR hsuccposR]
          exact mul_le_mul_of_nonneg_right hge1 hsuccposR.le
      _ = ∑ p ∈ (admLeTwo k (Y * R ^ (j + 1))).filter (fun p => Y * R ^ j < p),
            ((Y * R ^ (j + 1) : ℕ) : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ p ∈ (admLeTwo k (Y * R ^ (j + 1))).filter (fun p => Y * R ^ j < p),
            ((p : ℝ))⁻¹ := by
          apply Finset.sum_le_sum
          intro p hp
          have hp1 : p ∈ admLeTwo k (Y * R ^ (j + 1)) := (Finset.mem_filter.mp hp).1
          have hp2 : Y * R ^ j < p := (Finset.mem_filter.mp hp).2
          have hpX : p ≤ Y * R ^ (j + 1) := (mem_admLeTwo_iff.mp hp1).1
          have hppos : (0 : ℝ) < (p : ℝ) := by
            have : 0 < p := lt_of_le_of_lt (by omega : 0 ≤ Y * R ^ j) hp2
            exact_mod_cast this
          exact inv_anti₀ hppos (by exact_mod_cast hpX)
  -- summed bound at X_J
  have hSJ : ∀ J : ℕ, (c / (4 * L)) *
        (∑ j ∈ Finset.range J, (1 / ((j : ℝ) + 1))) ≤
      sumInvPrimeTwo k (Y * R ^ J) := by
    intro J
    have hsub : (Finset.range J).biUnion
          (fun j => (admLeTwo k (Y * R ^ (j + 1))).filter
            (fun p => Y * R ^ j < p)) ⊆
        admLeTwo k (Y * R ^ J) := by
      intro p hp
      obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
      have hjJ : j < J := Finset.mem_range.mp hj
      have hp1 : p ∈ admLeTwo k (Y * R ^ (j + 1)) := (Finset.mem_filter.mp hpj).1
      obtain ⟨hpX, hpAdm⟩ := mem_admLeTwo_iff.mp hp1
      exact mem_admLeTwo_iff.mpr
        ⟨le_trans hpX (hXjmono (by omega : j + 1 ≤ J)), hpAdm⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ)
        (fun j => (admLeTwo k (Y * R ^ (j + 1))).filter
          (fun p => Y * R ^ j < p)) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro p hpi hpj
      have hpiX : p ≤ Y * R ^ (i + 1) :=
        (mem_admLeTwo_iff.mp (Finset.mem_filter.mp hpi).1).1
      have hpjgt : Y * R ^ j < p := (Finset.mem_filter.mp hpj).2
      have hpjX : p ≤ Y * R ^ (j + 1) :=
        (mem_admLeTwo_iff.mp (Finset.mem_filter.mp hpj).1).1
      have hpigt : Y * R ^ i < p := (Finset.mem_filter.mp hpi).2
      rcases lt_or_gt_of_ne hij with h | h
      · have hle : Y * R ^ (i + 1) ≤ Y * R ^ j := hXjmono h
        omega
      · have hle : Y * R ^ (j + 1) ≤ Y * R ^ i := hXjmono h
        omega
    have h1 : (∑ j ∈ Finset.range J, c / (4 * ((j : ℝ) + 1) * L)) ≤
        ∑ p ∈ (Finset.range J).biUnion
          (fun j => (admLeTwo k (Y * R ^ (j + 1))).filter
            (fun p => Y * R ^ j < p)),
          ((p : ℝ))⁻¹ := by
      rw [Finset.sum_biUnion hdisj]
      exact Finset.sum_le_sum (fun j _ => hsum j)
    have h2 : (∑ p ∈ (Finset.range J).biUnion
          (fun j => (admLeTwo k (Y * R ^ (j + 1))).filter
            (fun p => Y * R ^ j < p)),
          ((p : ℝ))⁻¹) ≤ sumInvPrimeTwo k (Y * R ^ J) := by
      unfold sumInvPrimeTwo
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    have h3 : (∑ j ∈ Finset.range J, c / (4 * ((j : ℝ) + 1) * L)) =
        (c / (4 * L)) * (∑ j ∈ Finset.range J, (1 / ((j : ℝ) + 1))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    linarith [h1, h2, h3.ge]
  -- conclude via harmonic divergence
  rw [Filter.tendsto_atTop]
  intro b
  have hevH := (Filter.tendsto_atTop.1
    Real.tendsto_sum_range_one_div_nat_succ_atTop) ((4 * L / c) * b)
  obtain ⟨J1, hJ1⟩ := Filter.eventually_atTop.1 hevH
  refine Filter.eventually_atTop.2 ⟨Y * R ^ J1, fun X hX => ?_⟩
  have hmono : sumInvPrimeTwo k (Y * R ^ J1) ≤ sumInvPrimeTwo k X :=
    sumInvPrimeTwo_mono hX
  have hH : (4 * L / c) * b ≤ ∑ j ∈ Finset.range J1, (1 / ((j : ℝ) + 1)) := by
    have h := hJ1 J1 (le_refl J1)
    have hcast : (∑ i ∈ Finset.range J1, (1 / (i + 1) : ℝ)) =
        ∑ j ∈ Finset.range J1, (1 / ((j : ℝ) + 1)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring_nf
    rwa [hcast] at h
  have hfact : (c / (4 * L)) * ((4 * L / c) * b) = b := by
    field_simp
  have hge : (c / (4 * L)) * ((4 * L / c) * b) ≤
      (c / (4 * L)) * (∑ j ∈ Finset.range J1, (1 / ((j : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  linarith [hSJ J1, hmono, hge, hfact]

/-! ## 2. Main-term divergence from `PPowHypTwo` -/

/-- **`PPowHypTwo` + reciprocal divergence ⟹ main divergence (base 2).**
`PPowHypTwo` supplies eventual `ω₂ ≥ 1` on admissible primes
(`omegaTwo_pos_eventually_of_PPowHypTwo`), and the reciprocal-totient sum
dominates the reciprocal-prime sum. -/
theorem mainDivergesTwo_of_PPowHypTwo_of_tendsto_sumInvPrimeTwo {k : ℤ}
    (hppow : PPowHypTwo k)
    (hS : Filter.Tendsto (sumInvPrimeTwo k) Filter.atTop Filter.atTop) :
    MainDivergesTwo k := by
  obtain ⟨P₀, hP₀⟩ := omegaTwo_pos_eventually_of_PPowHypTwo hppow
  exact tendsto_mainTwo_of_eventually_omegaTwo_pos_of_tendsto_sumInvTotient
    (B₀ := P₀) (fun p hp hpAdm => hP₀ p hp.le hpAdm)
    (tendsto_sumInvTotientTwo_of_tendsto_sumInvPrimeTwo hS)

/-! ## 3. The signed chain and the terminal package -/

/-- **Main divergence + weak signed equidistribution ⟹ hit-sum divergence
(base 2)**, in `NuSumDivergesTwo` form (`Phase240SignedEquidTwo`). -/
theorem nuSumDivergesTwo_of_mainDivergesTwo_of_weakSigned {k : ℤ} {c : ℝ}
    (hc : 0 < c) (hm : MainDivergesTwo k) (hs : WeakSignedEquidTwo240 k c) :
    NuSumDivergesTwo k :=
  tendsto_nuSumTwo_of_tendsto_mainTwo_of_weakSigned240 hc hm hs

/-- **Density + `PPowHypTwo` + weak signed equidistribution ⟹
`(solutionSet k).Infinite`** for `k ≠ 1` (the base-2 chain without the
`A`-bridge). -/
theorem solutionSet_infinite_of_density_PPow_signed {k : ℤ} {c : ℝ}
    (hc : 0 < c) (hk1 : k ≠ 1) (hD : DensityHypTwo k) (hppow : PPowHypTwo k)
    (hs : WeakSignedEquidTwo240 k c) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_nuSumDivergesTwo hk1
    (nuSumDivergesTwo_of_mainDivergesTwo_of_weakSigned hc
      (mainDivergesTwo_of_PPowHypTwo_of_tendsto_sumInvPrimeTwo hppow
        (tendsto_sumInvPrimeTwo_of_DensityHypTwo hD)) hs)

/-- **Density + `PPowHypTwo` + weak signed equidistribution ⟹
`(A k).Infinite`** for `k ≠ 1` (via `solutionSet_eq_A`). -/
theorem A_infinite_of_density_PPow_signed {k : ℤ} {c : ℝ}
    (hc : 0 < c) (hk1 : k ≠ 1) (hD : DensityHypTwo k) (hppow : PPowHypTwo k)
    (hs : WeakSignedEquidTwo240 k c) :
    (A k).Infinite := by
  have h := solutionSet_infinite_of_density_PPow_signed hc hk1 hD hppow hs
  rwa [solutionSet_eq_A hk1] at h

/-! ## 4. Sector density and the Kummer remainder at base 2 -/

/-- Base-2 sector (the analogue of `sectorTwoFour`, `Phase40Sector.lean:36`):
admissible primes for which `2` is a primitive root. -/
def sectorTwoTwo (k : ℤ) (p : ℕ) : Prop :=
  p ∈ admissibleTwoPrimes k ∧ orderOf (2 : ZMod p) = p - 1

/-- Sector primes up to `X` (mirror of `sectorLeFour`): admissible primes with
`2` a primitive root.  Defined as a filter of `admLeTwo` so no classical
decidability instance is needed. -/
noncomputable def sectorLeTwo (k : ℤ) (X : ℕ) : Finset ℕ :=
  (admLeTwo k X).filter (fun p => orderOf (2 : ZMod p) = p - 1)

theorem mem_sectorLeTwo_iff {k : ℤ} {X p : ℕ} :
    p ∈ sectorLeTwo k X ↔ p ≤ X ∧ sectorTwoTwo k p := by
  simp only [sectorLeTwo, Finset.mem_filter, mem_admLeTwo_iff, sectorTwoTwo]
  tauto

/-- Sector primes are admissible primes. -/
theorem sectorLeTwo_subset_admLeTwo (k : ℤ) (X : ℕ) :
    sectorLeTwo k X ⊆ admLeTwo k X :=
  Finset.filter_subset _ _

/-- Sector set is monotone in `X`. -/
theorem sectorLeTwo_mono {k : ℤ} {X Y : ℕ} (hXY : X ≤ Y) :
    sectorLeTwo k X ⊆ sectorLeTwo k Y := by
  intro p hp
  simp only [sectorLeTwo, Finset.mem_filter] at hp ⊢
  exact ⟨admLeTwo_mono hXY hp.1, hp.2⟩

/-- **Sector density, geometric form (base 2)** (mirror of `SectorGeo228`,
`Phase228Discover2.lean:365`): positive sector density along a geometric
subsequence. -/
def SectorGeoTwo (k : ℤ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ Y R j₀ : ℕ, 1 ≤ Y ∧ 2 ≤ R ∧ ∀ j ≥ j₀,
    δ * (Nat.primeCounting (Y * R ^ j) : ℝ) ≤
      ((sectorLeTwo k (Y * R ^ j)).card : ℝ)

/-- **Geometric sector density upgrades to full density (base 2).**  Port
of `density228_of_sectorGeo228` (`Phase228Discover2.lean:806`) with
constant `d/(4R)`: for `X` in the block `[Y·R^j, Y·R^{j+1})`, monotonicity
of `sectorLeTwo` bounds the admissible count below by the sector count at
the block's left endpoint, and the two-sided π bounds control `π` across
one block. -/
theorem densityHypTwo_of_sectorGeoTwo {k : ℤ} (h : SectorGeoTwo k) :
    DensityHypTwo k := by
  classical
  obtain ⟨d, hd, Y, R, j₀, hY, hR, hsec⟩ := h
  have hR1 : 1 ≤ R := by omega
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  obtain ⟨Xπ, hπ⟩ := primeCounting_bounds_eventually
  obtain ⟨ja, hja⟩ := geo_eventually_ge228 hY hR (max Xπ 3)
  refine ⟨d / (4 * (R : ℝ)), div_pos hd (by positivity),
    Y * R ^ (max j₀ ja), fun X hX => ?_⟩
  obtain ⟨j, hj1le, hjleX, hXlt⟩ := geo_bracket228 hY hR hX
  have hjge0 : j₀ ≤ j := le_trans (le_max_left _ _) hj1le
  have hjgeja : ja ≤ j := le_trans (le_max_right _ _) hj1le
  have hXjM : max Xπ 3 ≤ Y * R ^ j := hja j hjgeja
  have hXjπ : Xπ ≤ Y * R ^ j := le_trans (le_max_left _ _) hXjM
  have hXj3 : 3 ≤ Y * R ^ j := le_trans (le_max_right _ _) hXjM
  have hpowmono : Y * R ^ j ≤ Y * R ^ (j + 1) :=
    Nat.mul_le_mul_left Y (pow_le_pow_right₀ hR1 (Nat.le_succ j))
  have hXj1π : Xπ ≤ Y * R ^ (j + 1) := le_trans hXjπ hpowmono
  have hXjpos : (0 : ℝ) < ((Y * R ^ j : ℕ) : ℝ) :=
    by exact_mod_cast Nat.mul_pos (by omega) (pow_pos (by omega : 0 < R) j)
  have hlogj : (0 : ℝ) < Real.log (((Y * R ^ j : ℕ)) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Y * R ^ j by omega))
  have hlogmono : Real.log (((Y * R ^ j : ℕ)) : ℝ) ≤
      Real.log (((Y * R ^ (j + 1) : ℕ)) : ℝ) :=
    Real.log_le_log hXjpos (by exact_mod_cast hpowmono)
  have hπstep : (Nat.primeCounting X : ℝ) ≤
      4 * (R : ℝ) * (Nat.primeCounting (Y * R ^ j) : ℝ) := by
    calc (Nat.primeCounting X : ℝ)
        ≤ (Nat.primeCounting (Y * R ^ (j + 1)) : ℝ) := by
          exact_mod_cast Nat.monotone_primeCounting hXlt.le
      _ ≤ 2 * (((Y * R ^ (j + 1) : ℕ)) : ℝ) /
            Real.log (((Y * R ^ (j + 1) : ℕ)) : ℝ) := (hπ _ hXj1π).2
      _ ≤ 2 * (((Y * R ^ (j + 1) : ℕ)) : ℝ) /
            Real.log (((Y * R ^ j : ℕ)) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogj hlogmono
      _ = (4 * (R : ℝ)) * ((((Y * R ^ j : ℕ)) : ℝ) /
            (2 * Real.log (((Y * R ^ j : ℕ)) : ℝ))) := by
          have hcast : (((Y * R ^ (j + 1) : ℕ)) : ℝ) =
              (((Y * R ^ j : ℕ)) : ℝ) * (R : ℝ) := by
            rw [pow_succ]
            push_cast
            ring
          rw [hcast]
          field_simp [hlogj.ne']
          ring
      _ ≤ (4 * (R : ℝ)) * (Nat.primeCounting (Y * R ^ j) : ℝ) :=
          mul_le_mul_of_nonneg_left (hπ _ hXjπ).1 (by positivity)
  have hadm : d * (Nat.primeCounting (Y * R ^ j) : ℝ) ≤
      ((admLeTwo k X).card : ℝ) := by
    have h1 : ((sectorLeTwo k (Y * R ^ j)).card : ℝ) ≤
        ((sectorLeTwo k X).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (sectorLeTwo_mono hjleX)
    have h2 : ((sectorLeTwo k X).card : ℝ) ≤ ((admLeTwo k X).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (sectorLeTwo_subset_admLeTwo k X)
    exact le_trans (le_trans (hsec j hjge0) h1) h2
  calc (d / (4 * (R : ℝ))) * (Nat.primeCounting X : ℝ)
      = d * ((Nat.primeCounting X : ℝ) / (4 * (R : ℝ))) := by ring
    _ ≤ d * (Nat.primeCounting (Y * R ^ j) : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hd.le
        rw [div_le_iff₀ (mul_pos (by norm_num) hRpos)]
        calc (Nat.primeCounting X : ℝ)
            ≤ 4 * (R : ℝ) * (Nat.primeCounting (Y * R ^ j) : ℝ) := hπstep
          _ = (Nat.primeCounting (Y * R ^ j) : ℝ) * (4 * (R : ℝ)) := by ring
    _ ≤ ((admLeTwo k X).card : ℝ) := hadm

/-- **Prime levels at base 2** (mirror of `levelRange169`,
`Phase169AvgCheb.lean:686`): `3 ≤ ℓ ≤ X` prime with `ℓ ≤ √X·logX`. -/
noncomputable def levelRangeTwo (X : ℕ) : Finset ℕ :=
  (Finset.Icc 3 X).filter (fun ℓ : ℕ => ℓ.Prime ∧
    (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ))

/-- **Base-2 Kummer signed deviation at level `ℓ`**: the discrepancy
between the level count `levelCountTwo k X ℓ ℓ` and its expected value
`π(X)/[K2MN ℓ ℓ k : ℚ]` (the split density, valid up to the finite
exceptions of `splitCompletely_K2MN_iff_level240`). -/
noncomputable def kummerSignedDevTwo (k : ℤ) (X ℓ : ℕ) : ℝ :=
  |(levelCountTwo k X ℓ ℓ : ℝ) -
    (Nat.primeCounting X : ℝ) / (Module.finrank ℚ (K2MN ℓ ℓ k) : ℝ)|

/-- **Base-2 Kummer signed remainder (named, open).**  The exact mirror of
`KummerSignedRemainder220` (`Phase220Canonical.lean:682`): the summed
signed deviation over the prime levels `3 ≤ ℓ ≤ √X·logX` is
`O(X/(log X)²)`.  Not proved in this tree (the base-2 Kummer character
expansion is not yet ported); it is the analytic half of the base-2
`sectorGeo` input. -/
def KummerSignedRemainderTwo (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRangeTwo X, kummerSignedDevTwo k X ℓ) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **FinPass margin at base 2**: exactly the conclusion of
`finPass_lower_bound_of_SectorSplitHypTwo` (Phase 240). -/
def FinPassLowerBoundTwo (k : ℤ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ y₀s : ℕ, 1 ≤ y₀s ∧ ∀ y₁ ≥ y₀s, ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (δ / 2) * (Nat.primeCounting X : ℝ) ≤ ((finPassTwo k X y₁).card : ℝ)

/-- `SectorSplitHypTwo` supplies the FinPass margin (Phase 240). -/
theorem finPassLowerBoundTwo_of_SectorSplitHypTwo {k : ℤ}
    (h : SectorSplitHypTwo k) : FinPassLowerBoundTwo k :=
  finPass_lower_bound_of_SectorSplitHypTwo h

/-- **Sector–Kummer bridge at base 2 (named, open).**  The missing consumer
of the Kummer signed remainder, i.e. the port of the PROVEN base-4 chain
`sectorGeo230_of_correctedPiConst230` (`Phase230GeoConst.lean:457`) ∘
`density228_of_sectorGeo228` (`Phase228Discover2.lean:806`): from the
base-2 Kummer remainder and the FinPass margin, positive sector density
along a geometric subsequence follows.  Once this is proved,
`densityHypTwo_of_sectorGeoTwo` closes the density chain. -/
def SectorDensityBridgeTwo (k : ℤ) : Prop :=
  KummerSignedRemainderTwo k → FinPassLowerBoundTwo k → SectorGeoTwo k

/-! ## 5. The terminal package -/

/-- **Terminal package at base 2 (the master):** K2MN sector split (Phase 240),
the base-2 Kummer signed remainder (named) with its sector–density bridge
(named), `PPowHypTwo` and weak signed equidistribution with `c > 0` imply
`(A k).Infinite` for `k ≠ 1`.  The base-2 anchor carries no parity
hypothesis, so this covers odd `k` as well (`terminal_packageTwo_odd`).

Every hypothesis is a named open input; no infinitude is claimed
unconditionally (Erdős 479 is OPEN). -/
theorem terminal_packageTwo {k : ℤ} {c : ℝ} (hc : 0 < c) (hk1 : k ≠ 1)
    (hSector : SectorSplitHypTwo k) (hKummer : KummerSignedRemainderTwo k)
    (hBridge : SectorDensityBridgeTwo k) (hPPow : PPowHypTwo k)
    (hSigned : WeakSignedEquidTwo240 k c) :
    (A k).Infinite :=
  A_infinite_of_density_PPow_signed hc hk1
    (densityHypTwo_of_sectorGeoTwo
      (hBridge hKummer (finPassLowerBoundTwo_of_SectorSplitHypTwo hSector)))
    hPPow hSigned

/-- **Terminal package at base 2, odd-`k` form:** for odd `k` every solution
in `A k` is odd (`odd_of_mem_A_of_odd`), so the package yields infinitely many
**odd** solutions.  No parity restriction is imposed on the inputs: the base-2
anchor `p*q ∈ A k` (`trackF_pair_mem_A`) is parity-free, in contrast with the
base-4 anchor `2*p*q` which forces `Even k`.  The hypothesis `k ≠ 0` of the
base-4 masters is not needed at base 2 (it is only used by the `KMN` tower). -/
theorem terminal_packageTwo_odd {k : ℤ} {c : ℝ} (hc : 0 < c) (hodd : Odd k)
    (hk1 : k ≠ 1) (hSector : SectorSplitHypTwo k)
    (hKummer : KummerSignedRemainderTwo k) (hBridge : SectorDensityBridgeTwo k)
    (hPPow : PPowHypTwo k) (hSigned : WeakSignedEquidTwo240 k c) :
    (A k ∩ {n : ℕ | Odd n}).Infinite := by
  have hsub : A k ⊆ {n : ℕ | Odd n} :=
    fun n hn => odd_of_mem_A_of_odd (Int.odd_iff.mp hodd) hn
  have heq : A k ∩ {n : ℕ | Odd n} = A k := Set.inter_eq_left.mpr hsub
  rw [heq]
  exact terminal_packageTwo hc hk1 hSector hKummer hBridge hPPow hSigned

/-- **Terminal package at base 2, sharp signed form:** the same master with
`SignedEquidHypTwo` (the `c = 1/2` form, `Phase22SignedEquid.lean:101`) in
place of the parametric weak form. -/
theorem terminal_packageTwo_signed {k : ℤ} (hk1 : k ≠ 1)
    (hSector : SectorSplitHypTwo k) (hKummer : KummerSignedRemainderTwo k)
    (hBridge : SectorDensityBridgeTwo k) (hPPow : PPowHypTwo k)
    (hSigned : SignedEquidHypTwo k) :
    (A k).Infinite :=
  terminal_packageTwo (c := 1 / 2) (by norm_num) hk1 hSector hKummer hBridge
    hPPow ((signedEquidHypTwo_iff_weakHalf240 k).mp hSigned)

/-- **Terminal package at base 2 from the density hypothesis:** the direct
form with `DensityHypTwo` in place of the sector-split + Kummer inputs. -/
theorem terminal_packageTwo_of_density {k : ℤ} {c : ℝ} (hc : 0 < c)
    (hk1 : k ≠ 1) (hD : DensityHypTwo k) (hPPow : PPowHypTwo k)
    (hSigned : WeakSignedEquidTwo240 k c) :
    (A k).Infinite :=
  A_infinite_of_density_PPow_signed hc hk1 hD hPPow hSigned

/-- **Terminal package at base 2 with the sector split discharged from the
finite-base hypothesis** `DeltaBasePosTwo` (`HrAll` + one finite alternating
sum positive, Phase 240): the whole base-2 density chain
`DeltaBasePosTwo → SectorSplitHypTwo → FinPass margin → SectorGeoTwo →
DensityHypTwo` is exercised, leaving only the Kummer remainder, its bridge,
`PPowHypTwo` and the signed wall named. -/
theorem terminal_packageTwo_of_deltaBasePosTwo {k : ℤ} {c : ℝ} (hc : 0 < c)
    (hk1 : k ≠ 1) (hk : k ≠ 0) (hrk : HrAll k) (hbase : DeltaBasePosTwo k)
    (hKummer : KummerSignedRemainderTwo k) (hBridge : SectorDensityBridgeTwo k)
    (hPPow : PPowHypTwo k) (hSigned : WeakSignedEquidTwo240 k c) :
    (A k).Infinite :=
  terminal_packageTwo hc hk1 (sectorSplitHypTwo_of_finiteLevel240 hk hrk hbase)
    hKummer hBridge hPPow hSigned

end ProofGen.Erdos479
