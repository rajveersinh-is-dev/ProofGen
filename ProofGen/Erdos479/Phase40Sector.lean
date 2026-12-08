module

public import ProofGen.Erdos479.Phase39Density

/-!
# Erdős Problem 479: Phase 40 — Fixed-Index (j=2) Sector Density

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Phase 39 S1 correction: fixed-order sectors are finite; density mass of
`P_k` sits at bounded **index** `j = (p−1)/d_p`. This module formalizes
the dominant j=2 sector:

- `sectorTwoFour k p`: admissible and `2·d_p = p−1`
  (i.e. `ord_p(4) = ord_p(k) = (p−1)/2`; gcd condition automatic).
- `sectorLeFour k X`: sector primes up to X.
- `SectorDensityHypFour k`: positive lower density of the j=2 sector.
- `DensityHypFour_of_SectorDensityHypFour`: sector ⊆ P_k ⟹ density.
- `tendsto_sumInvPrimeFour_of_SectorDensityHypFour`: sector density
  (Phase 39 chain) ⟹ `Σ_{P_k} 1/p → ∞`.
- `sectorSumFour_le_sumInfPrimeFour`: sector reciprocal sum ≤ full sum.

Whether j=2 sector density is unconditional or GRH-Chebotarev-strength
is the Phase 40 audit question (Hooley inclusion–exclusion error budget);
the hypothesis itself remains **open** here.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- The j=2 sector: admissible primes with `2·ord_p(4) = p−1`. -/
def sectorTwoFour (k : ℤ) (p : ℕ) : Prop :=
  p ∈ admissibleFourPrimes k ∧ 2 * ordFour p = p - 1

/-- Sector primes up to X. -/
noncomputable def sectorLeFour (k : ℤ) (X : ℕ) : Finset ℕ :=
  (Finset.Icc 0 X).filter (sectorTwoFour k)

/-- Summed sector reciprocal sum. -/
noncomputable def sectorSumFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ sectorLeFour k X, ((p : ℝ))⁻¹

/-- **Sector (j=2) density hypothesis (base 4).** -/
def SectorDensityHypFour (k : ℤ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    c * (Nat.primeCounting X : ℝ) ≤ ((sectorLeFour k X).card : ℝ)

theorem mem_sectorLeFour_iff {k : ℤ} {X p : ℕ} :
    p ∈ sectorLeFour k X ↔ p ≤ X ∧ sectorTwoFour k p := by
  simp [sectorLeFour]

/-- Sector primes are admissible primes. -/
theorem sectorLeFour_subset_admLeFour (k : ℤ) (X : ℕ) :
    sectorLeFour k X ⊆ admLeFour k X := by
  intro p hp
  obtain ⟨hpX, hpSec⟩ := mem_sectorLeFour_iff.mp hp
  exact mem_admLeFour_iff.mpr ⟨hpX, hpSec.1⟩

/-- Sector count ≤ admissible count ≤ π(X). -/
theorem card_sectorLeFour_le_primeCounting (k : ℤ) (X : ℕ) :
    (sectorLeFour k X).card ≤ Nat.primeCounting X :=
  le_trans (Finset.card_le_card (sectorLeFour_subset_admLeFour k X))
    (card_admLeFour_le_primeCounting k X)

/-- Sector density ⟹ P_k density (same constants). -/
theorem DensityHypFour_of_SectorDensityHypFour {k : ℤ}
    (hS : SectorDensityHypFour k) : DensityHypFour k := by
  obtain ⟨c, hc, X₀, hX₀⟩ := hS
  refine ⟨c, hc, X₀, fun X hX => ?_⟩
  refine le_trans (hX₀ X hX) ?_
  exact_mod_cast Finset.card_le_card (sectorLeFour_subset_admLeFour k X)

/-- **Sector density ⟹ reciprocal divergence** (Phase 39 chain). -/
theorem tendsto_sumInvPrimeFour_of_SectorDensityHypFour {k : ℤ}
    (hS : SectorDensityHypFour k) :
    Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop :=
  tendsto_sumInvPrimeFour_of_DensityHyp
    (DensityHypFour_of_SectorDensityHypFour hS)

/-- Sector sum ≤ full admissible reciprocal sum. -/
theorem sectorSumFour_le_sumInvPrimeFour (k : ℤ) (X : ℕ) :
    sectorSumFour k X ≤ sumInvPrimeFour k X := by
  unfold sectorSumFour sumInvPrimeFour
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (sectorLeFour_subset_admLeFour k X) (fun p _ _ => by positivity)

/-- **Sector density ⟹ divMain diverges** (Phase 38/39 corollary). -/
theorem tendsto_divMainFour_of_SectorDensityHyp {k : ℤ}
    (hS : SectorDensityHypFour k) :
    Filter.Tendsto (divMainFour k) Filter.atTop Filter.atTop :=
  tendsto_divMainFour_of_DensityHyp
    (DensityHypFour_of_SectorDensityHypFour hS)

/-- **Sector density + DivEquid ⟹ arbitrarily large divisor hits.** -/
theorem exists_gt_of_DivEquid_of_SectorDensityHyp {k : ℤ} {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleFourPrimes k → 0 < omegaFour k p)
    (hS : SectorDensityHypFour k) (hE : DivEquidHypFour k) :
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p ∈ admissibleFourPrimes k ∧ 0 < nuAllFour k p :=
  exists_gt_of_DivEquid_of_DensityHyp hω
    (DensityHypFour_of_SectorDensityHypFour hS) hE

/-- Monotonicity of sector prefixes. -/
theorem sectorLeFour_mono {k : ℤ} {X Y : ℕ} (hXY : X ≤ Y) :
    sectorLeFour k X ⊆ sectorLeFour k Y := by
  intro p hp
  obtain ⟨hpX, hpSec⟩ := mem_sectorLeFour_iff.mp hp
  exact mem_sectorLeFour_iff.mpr ⟨le_trans hpX hXY, hpSec⟩

/-- Sector card ≤ admissible card. -/
theorem card_sectorLeFour_le_card_admLeFour (k : ℤ) (X : ℕ) :
    (sectorLeFour k X).card ≤ (admLeFour k X).card :=
  Finset.card_le_card (sectorLeFour_subset_admLeFour k X)

/-- j=2 for k as well as for 4 (admissibility identifies the orders). -/
theorem sectorTwoFour_iff_orderOf_k {k : ℤ} {p : ℕ} :
    sectorTwoFour k p ↔
      p ∈ admissibleFourPrimes k ∧ 2 * orderOf (k : ZMod p) = p - 1 := by
  constructor
  · intro h
    obtain ⟨-, -, -, hord⟩ := h.1
    exact ⟨h.1, by rw [hord]; exact h.2⟩
  · intro h
    obtain ⟨-, -, -, hord⟩ := h.1
    exact ⟨h.1, by
      show 2 * orderOf (4 : ZMod p) = p - 1
      rw [← hord]
      exact h.2⟩

end ProofGen.Erdos479
