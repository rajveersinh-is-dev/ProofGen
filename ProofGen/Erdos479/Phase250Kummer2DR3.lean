module

public import ProofGen.Erdos479.Phase249KummerTwo

/-!
# Erdős Problem 479: Phase 250 — the exact 2-D character expansion (R3)

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

## Scope

`Phase249KummerTwo.lean` lists as open the exact 2-D expansion (R3)
`levelDevTwo_eq_sum_kummerCharTwo240`.  This file proves it.

The statement is the 2-D Fourier indicator identity
`1_{(1,1)}(v) = ℓ⁻² ∑_{j₁,j₂<ℓ} v₁^{j₁} v₂^{j₂}`, applied per prime and summed
over `apFinsetTwo`, and read off through
`levelCountTwo_eq_residueCount2D_one_one`: the `(1,1)`-class deviation
`levelCountTwo k X ℓ ℓ − N/ℓ²` (`N` the AP count) is `ℓ⁻²` times the sum of the
real parts of the non-trivial Kummer character sums
`S_{j₁,j₂} = ∑_{p ∈ AP} z₁(p)^{j₁} z₂(p)^{j₂}`.

It is the 2-D analogue of `signedSumFour_eq220` (`Phase220Canonical.lean`) and
does **not** follow from the order-fibre count `card_filter_orderOf2D`: the sum
runs over the characters `j₁, j₂ < ℓ`, not over order classes.  The
per-coordinate input is the geometric sum `geom_sum_mul` (the template behind
`splitIndicatorZ220`).  The non-trivial character sum is real because for each
prime `p` the inner double sum `(∑_{j₁} z₁^{j₁})(∑_{j₂} z₂^{j₂})` is `ℓ²` or
`0`.

## Results

* `sum_range_pow_eq_ite`: `∑_{j<n} w^j = n` if `w = 1`, else `0`, for `w^n = 1`.
* `sum_range_mul_pow_eq_ite`: the 2-D product form.
* `kummerCharSumTwo_zero`: the `(0,0)` character sum is the AP count.
* `levelDevTwo_eq_sum_kummerCharTwo240` (R3): the exact expansion.

Erdős 479 remains **OPEN**: nothing here claims an infinitude.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. Geometric sums over roots of unity -/

/-- **Geometric sum over `range n` of an `n`-th root of unity `w`**:
`∑_{j<n} w^j = n` if `w = 1`, and `0` otherwise.  This is the 1-D indicator
identity behind the Fourier expansion (the `range`-indexed form of the
`splitIndicatorZ220` template, from `geom_sum_mul`). -/
theorem sum_range_pow_eq_ite {w : ℂ} {n : ℕ} (hw : w ^ n = 1) :
    (∑ j ∈ Finset.range n, w ^ j) = if w = 1 then (n : ℂ) else 0 := by
  by_cases h1 : w = 1
  · rw [ite_eq_left h1, h1]
    simp
  · rw [ite_eq_right h1]
    have hmul := geom_sum_mul w n
    rw [hw] at hmul
    have h2 : (∑ j ∈ Finset.range n, w ^ j) * (w - 1) = 0 := by
      rw [hmul, sub_self]
    exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr h1)

/-- **2-D geometric sum**: for `w₁, w₂` with `wᵢ ^ ℓ = 1`,
`∑_{j₁,j₂<ℓ} w₁^{j₁} w₂^{j₂} = ℓ²` if `(w₁, w₂) = (1, 1)`, and `0` otherwise.
This is the Fourier indicator identity in each coordinate (the 2-D form of
`sum_range_pow_eq_ite`). -/
theorem sum_range_mul_pow_eq_ite {w₁ w₂ : ℂ} {ℓ : ℕ}
    (h₁ : w₁ ^ ℓ = 1) (h₂ : w₂ ^ ℓ = 1) :
    (∑ j₁ ∈ Finset.range ℓ, ∑ j₂ ∈ Finset.range ℓ, w₁ ^ j₁ * w₂ ^ j₂) =
      (ℓ : ℂ) ^ 2 * if (w₁, w₂) = (1, 1) then 1 else 0 := by
  rw [← Finset.sum_mul_sum, sum_range_pow_eq_ite h₁, sum_range_pow_eq_ite h₂]
  by_cases hw₁ : w₁ = 1 <;> by_cases hw₂ : w₂ = 1
  · rw [ite_eq_left hw₁, ite_eq_left hw₂,
      ite_eq_left (by rw [Prod.mk.injEq]; exact ⟨hw₁, hw₂⟩)]
    ring
  · rw [ite_eq_left hw₁, ite_eq_right hw₂, ite_eq_right (by simp [hw₂])]
    ring
  · rw [ite_eq_right hw₁, ite_eq_left hw₂, ite_eq_right (by simp [hw₁])]
    ring
  · rw [ite_eq_right hw₁, ite_eq_right hw₂, ite_eq_right (by simp [hw₁])]
    ring

/-! ## 2. The exact 2-D character expansion of the `(1,1)`-class deviation -/

/-- The `(0,0)` 2-D Kummer character sum is the AP count. -/
theorem kummerCharSumTwo_zero (z₁ z₂ : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (k : ℤ) :
    kummerCharSumTwo z₁ z₂ X ℓ k 0 0 = ((apFinsetTwo X ℓ k).card : ℂ) := by
  simp [kummerCharSumTwo]

/-- **R3: exact 2-D character expansion of the `(1,1)`-class deviation**
(`research/wave9/WALL_BASE2B.md` §2.3):
`levelCountTwo k X ℓ ℓ − N/ℓ² = ℓ⁻² ∑_{(j₁,j₂)≠(0,0)} Re S_{j₁,j₂}`,
where `N = #(apFinsetTwo X ℓ k)` and
`S_{j₁,j₂} = kummerCharSumTwo z₁ z₂ X ℓ k j₁ j₂`.

Proof: per prime `p` of the AP, `(z₁, z₂)` is an `ℓ`-th root of unity pair, so
the double character sum is `ℓ²·1_{(1,1)}(z₁, z₂)` (`sum_range_mul_pow_eq_ite`);
summing over the AP gives `ℓ²·levelCountTwo` by
`levelCountTwo_eq_residueCount2D_one_one`; the `(0,0)` term is the AP count
`N`; and the remaining sum is real, hence equal to the sum of its real parts.
This does **not** follow from `card_filter_orderOf2D`: it is Fourier inversion
over the character group `μ_ℓ × μ_ℓ`, the 2-D analogue of
`signedSumFour_eq220`. -/
theorem levelDevTwo_eq_sum_kummerCharTwo240 {z₁ z₂ : ℕ → ℕ → ℤ → ℂ}
    (hz : AdmissibleTwo z₁ z₂) {k : ℤ} {ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) (X : ℕ) :
    ((levelCountTwo k X ℓ ℓ : ℝ) - ((apFinsetTwo X ℓ k).card : ℝ) / (ℓ : ℝ) ^ 2) =
      (1 / (ℓ : ℝ) ^ 2) *
        (∑ jj ∈ (Finset.range ℓ ×ˢ Finset.range ℓ).erase (0, 0),
          (kummerCharSumTwo z₁ z₂ X ℓ k jj.1 jj.2).re) := by
  have hℓ0 : 0 < ℓ := hℓp.pos
  -- `2` and `k` are units mod every prime of the AP finset.
  have h2ne : ∀ {p : ℕ}, 3 ≤ p → ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro p hp3
    have h : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    simpa using h
  have hkne : ∀ {p : ℕ}, p.Prime → ¬ (p : ℤ) ∣ 2 * k → (k : ZMod p) ≠ 0 := by
    intro p _ hp2k h0
    exact hp2k (dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h0) 2)
  -- Per prime: the full 2-D character sum is the indicator of the `(1,1)` class.
  have hprime : ∀ p ∈ apFinsetTwo X ℓ k,
      (∑ j₁ ∈ Finset.range ℓ, ∑ j₂ ∈ Finset.range ℓ,
        (z₁ p ℓ 2) ^ j₁ * (z₂ p ℓ k) ^ j₂) =
      (ℓ : ℂ) ^ 2 * if (z₁ p ℓ 2, z₂ p ℓ k) = (1, 1) then 1 else 0 := by
    intro p hp
    obtain ⟨hp3, -, hpp, hp2k, hdvd⟩ := mem_apFinsetTwo.mp hp
    obtain ⟨h1pow, -, h2pow, -⟩ :=
      hz p ℓ 2 k hℓp h3 hpp hdvd (h2ne hp3) (hkne hpp hp2k)
    exact sum_range_mul_pow_eq_ite h1pow h2pow
  -- The character sums of all pairs sum to `ℓ² · levelCountTwo`.
  have hdouble : (∑ j₁ ∈ Finset.range ℓ, ∑ j₂ ∈ Finset.range ℓ,
      kummerCharSumTwo z₁ z₂ X ℓ k j₁ j₂) =
      (ℓ : ℂ) ^ 2 * (levelCountTwo k X ℓ ℓ : ℂ) := by
    calc (∑ j₁ ∈ Finset.range ℓ, ∑ j₂ ∈ Finset.range ℓ,
          kummerCharSumTwo z₁ z₂ X ℓ k j₁ j₂)
        = ∑ j₁ ∈ Finset.range ℓ, ∑ j₂ ∈ Finset.range ℓ, ∑ p ∈ apFinsetTwo X ℓ k,
            (z₁ p ℓ 2) ^ j₁ * (z₂ p ℓ k) ^ j₂ := rfl
      _ = ∑ j₁ ∈ Finset.range ℓ, ∑ p ∈ apFinsetTwo X ℓ k, ∑ j₂ ∈ Finset.range ℓ,
            (z₁ p ℓ 2) ^ j₁ * (z₂ p ℓ k) ^ j₂ := by
          apply Finset.sum_congr rfl
          intro j₁ _
          exact Finset.sum_comm
      _ = ∑ p ∈ apFinsetTwo X ℓ k, ∑ j₁ ∈ Finset.range ℓ, ∑ j₂ ∈ Finset.range ℓ,
            (z₁ p ℓ 2) ^ j₁ * (z₂ p ℓ k) ^ j₂ := Finset.sum_comm
      _ = ∑ p ∈ apFinsetTwo X ℓ k, (ℓ : ℂ) ^ 2 *
            if (z₁ p ℓ 2, z₂ p ℓ k) = (1, 1) then 1 else 0 :=
          Finset.sum_congr rfl hprime
      _ = (ℓ : ℂ) ^ 2 * (levelCountTwo k X ℓ ℓ : ℂ) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_boole]
          have hL : (levelCountTwo k X ℓ ℓ : ℝ) =
              residueCount2D z₁ z₂ X ℓ k (1, 1) :=
            levelCountTwo_eq_residueCount2D_one_one hz hℓp h3
          unfold residueCount2D at hL
          rw [Nat.cast_injective (R := ℝ) hL.symm]
  have hpair : (∑ jj ∈ Finset.range ℓ ×ˢ Finset.range ℓ,
      kummerCharSumTwo z₁ z₂ X ℓ k jj.1 jj.2) =
      (ℓ : ℂ) ^ 2 * (levelCountTwo k X ℓ ℓ : ℂ) := by
    rw [Finset.sum_product]
    exact hdouble
  have hmem : (0, 0) ∈ Finset.range ℓ ×ˢ Finset.range ℓ := by
    rw [Finset.mem_product]
    exact ⟨Finset.mem_range.mpr hℓ0, Finset.mem_range.mpr hℓ0⟩
  -- Removing the `(0,0)` term (`= N`) from the full sum.
  have herase : (∑ jj ∈ (Finset.range ℓ ×ˢ Finset.range ℓ).erase (0, 0),
      kummerCharSumTwo z₁ z₂ X ℓ k jj.1 jj.2) =
      (ℓ : ℂ) ^ 2 * (levelCountTwo k X ℓ ℓ : ℂ) -
        ((apFinsetTwo X ℓ k).card : ℂ) := by
    have h := Finset.sum_erase_add (Finset.range ℓ ×ˢ Finset.range ℓ)
      (fun jj => kummerCharSumTwo z₁ z₂ X ℓ k jj.1 jj.2) hmem
    rw [hpair, kummerCharSumTwo_zero] at h
    exact eq_sub_iff_add_eq.mpr h
  -- The erased sum is real: take real parts.
  have hre : (∑ jj ∈ (Finset.range ℓ ×ˢ Finset.range ℓ).erase (0, 0),
      (kummerCharSumTwo z₁ z₂ X ℓ k jj.1 jj.2).re) =
      (ℓ : ℝ) ^ 2 * (levelCountTwo k X ℓ ℓ : ℝ) -
        ((apFinsetTwo X ℓ k).card : ℝ) := by
    rw [← Complex.re_sum, herase]
    have hcast : ((ℓ : ℂ) ^ 2 * (levelCountTwo k X ℓ ℓ : ℂ) -
        ((apFinsetTwo X ℓ k).card : ℂ)).re =
        (ℓ : ℝ) ^ 2 * (levelCountTwo k X ℓ ℓ : ℝ) -
          ((apFinsetTwo X ℓ k).card : ℝ) := by
      have h : ((ℓ : ℂ) ^ 2 * (levelCountTwo k X ℓ ℓ : ℂ) -
          ((apFinsetTwo X ℓ k).card : ℂ)) =
          ((((ℓ : ℝ) ^ 2 * (levelCountTwo k X ℓ ℓ : ℝ) -
            ((apFinsetTwo X ℓ k).card : ℝ)) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h, Complex.ofReal_re]
    exact hcast
  rw [hre]
  have hℓne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.pos.ne'
  have hℓsq : (ℓ : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hℓne
  field_simp

end ProofGen.Erdos479
