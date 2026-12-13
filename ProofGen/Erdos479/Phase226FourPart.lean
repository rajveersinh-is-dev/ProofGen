module

public import ProofGen.Erdos479.Phase225ChiSqRepair
public import ProofGen.Erdos479.Phase225SignedAssembly
public import ProofGen.Erdos479.Phase225EqualPair

/-!
# Erdős Problem 479: Phase 226 — the `a = 4` part: exact `μ_ℓ` Parseval

Phase 225 (`Phase225ChiSqRepair`) repaired the `a = 4` `χ²` statistic: for
values in `μ_ℓ` (not `μ_{2ℓ}`),
`chiSqFourRepaired225 = ∑_{v∈μ_ℓ}(N_v − N/ℓ)²`, and Phase 225
(`Phase225SignedAssembly`) packaged the summed bound as `FourPartHyp225 k`
(the `chiRepFour225` form `ℓ⁻¹∑_{0<j<ℓ}‖S_j^{(4)}‖²`).  This phase proves
the exact Parseval identity over the group `μ_ℓ` itself (mirroring Phase
221's `μ_{2ℓ}` Parseval), the `ℓ = 3` cubic specialisation, and the exact
reduction of `FourPartHyp225` to the single named hypothesis
`FourCubicSumHyp226` in `μ_ℓ`-centred form.

## What is proved (Tier A)

1. **Generic `μ_m` Parseval** (§1): for any family `z` with `z_p^m = 1` on
   the AP finset,
   `∑_{j<m}‖S_j‖² = m·∑_{v∈μ_m} N_v²` (`parseval_all_generic226`) and its
   centred form (`parseval_signed_generic226`), by the Phase 221 proof
   with `2ℓ` replaced by a general `m`.  Specialising `m = ℓ`:
   `∑_{v∈μ_ℓ} N_v² = ℓ⁻¹∑_{j<ℓ}‖S_j‖²` (`sum_sq_residueCount_muL226`) and
   `∑_{v∈μ_ℓ}(N_v − N/ℓ)² = ℓ⁻¹∑_{0<j<ℓ}‖S_j‖²` (`parseval_muL226`),
   and `chiSqFourRepaired225 = chiSqMuL226` (§2), i.e. the Phase 225
   repaired statistic *is* the `μ_ℓ` Parseval RHS.  For
   `powResidueVal169` at `a = 4` both forms of the repaired statistic
   agree: `chiRepFour225 X ℓ k = chiSqFourRepaired225 … (E4' ℓ k)`.

2. **`ℓ = 3` (§3):** `chiRepFour225 X 3 k = (2/3)‖S₁‖²`
   (`chiRepFour225_three_eq226`, since `S₂ = conj S₁`), and in fibre
   counts `chiRep = (N₁−N/3)² + (N_ω−N/3)² + (N_{ω²}−N/3)²`
   (`chiRepFour225_three_eq_three_sq226`) `= (3/2)(N₁−N/3)² + (1/2)D²`
   (`chiRepFour225_three_eq_adev_diff226`), `D = N_ω − N_{ω²}` the Phase
   225 EqualPair cube difference (`Im S₁ = (√3/2)D`).  Hence the
   single-level `ℓ = 3` four-part bound at the dyadic scale is *iff* the
   conjunction of the `N₁`-deviation bound and the `D²` bound at the
   same scale (`cubicChiThree226_iff226`); the `D²` bound at the four-part
   scale implies Phase 225's `CubicCharSumSmall225 A k` for every `A`
   (`CubicCharSumSmall225_of_cubicDiffFour226`, via
   `eventually_log_pow_le_sqrt172`: `(log X)^{A+7} ≤ √X` eventually).
   **Honesty note:** `CubicCharSumSmall225` controls only the `D²`
   component, at the weaker `X²/(log X)^{A+1}` scale; it does *not*
   include the `(3/2)(N₁−N/3)²` (real-part) component of `chiRep` at
   `ℓ = 3`, so no `iff` with it at the four-part scale is claimed.

3. **Summed reduction (§4):** `FourCubicSumHyp226 k` is the bound
   `∑_ℓ ∑_{v∈μ_ℓ}(N_v − N/ℓ)² ≤ C·X√X/(log X)^6` over `levelRange169 X`
   (the all-`j` Parseval form of the four-part sum).  Per-level Parseval
   plus a sum congruence give `FourPartHyp225 k ↔ FourCubicSumHyp226 k`
   with the *same* `C, X₀` (`fourPartHyp225_iff_fourCubicSum226`), and
   the Phase 225 master theorem through it
   (`master_of_fourCubicSum226`).  The literal `j = 1`-only sum
   `∑_ℓ‖S₁(ℓ)‖²` is *not* equivalent: `chiRep(ℓ) = ℓ⁻¹∑_{0<j<ℓ}‖S_j‖²`
   keeps every exponent (conjugation only pairs `j ↔ ℓ−j`,
   `norm_kummerCharSum169_four_ell_sub226`).  What is proved for the
   `j = 1` sum is the one-way bound `FourPartHyp225 ⟹` the `j = 1` sum
   is `O(X²/(log X)^5)` (`FourJOneSumHyp226_of_fourPart226`, via
   `‖S₁‖² ≤ ℓ·chiRep(ℓ) ≤ √X·log X·chiRep(ℓ)`).

All new hypotheses are **open/named**; Erdős 479 remains open and no
infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. Generic `μ_m` Parseval (mirror of Phase 221) -/

/-- The class counts over `μ_m` sum to the AP count when every value is
an `m`-th root of unity (generic form of `sum_residueCount221`). -/
theorem sum_residueCount_generic226 {m : ℕ} (hm : m ≠ 0)
    {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ m = 1) :
    (∑ v ∈ rootsOfUnityFinset221 m, residueCount221 z X ℓ a E v) =
      ((apFinset169 X ℓ E).card : ℝ) := by
  have hmaps : (apFinset169 X ℓ E : Set ℕ).MapsTo (fun p => z p ℓ a)
      (rootsOfUnityFinset221 m : Set ℂ) := by
    intro p hp
    exact Finset.mem_coe.mpr
      (mem_rootsOfUnityFinset221 hm (hz p (Finset.mem_coe.mp hp)))
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  have hR : ((apFinset169 X ℓ E).card : ℝ) =
      ∑ v ∈ rootsOfUnityFinset221 m, residueCount221 z X ℓ a E v := by
    unfold residueCount221
    rw [← Nat.cast_sum, ← hcard]
  exact hR.symm

/-- Squared class counts over `μ_m` as an equal-pair indicator double
sum in `ℂ` (generic form of `sum_sq_residueCount221`). -/
theorem sum_sq_residueCount_generic226 {m : ℕ} (hm : m ≠ 0)
    {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ m = 1) :
    (∑ v ∈ rootsOfUnityFinset221 m,
        (residueCount221 z X ℓ a E v : ℂ) ^ 2) =
      ∑ p ∈ apFinset169 X ℓ E, ∑ q ∈ apFinset169 X ℓ E,
        if z p ℓ a = z q ℓ a then (1 : ℂ) else 0 := by
  classical
  have hsq : ∀ v : ℂ, (residueCount221 z X ℓ a E v : ℂ) ^ 2 =
      ∑ p ∈ apFinset169 X ℓ E, ∑ q ∈ apFinset169 X ℓ E,
        (if z p ℓ a = v then (1 : ℂ) else 0) *
          (if z q ℓ a = v then (1 : ℂ) else 0) := by
    intro v
    unfold residueCount221
    have hcount : (((apFinset169 X ℓ E).filter
        (fun p => z p ℓ a = v)).card : ℂ) =
        ∑ p ∈ apFinset169 X ℓ E, if z p ℓ a = v then (1 : ℂ) else 0 :=
      (Finset.sum_boole _ _).symm
    rw [show ((↑(((apFinset169 X ℓ E).filter
        (fun p => z p ℓ a = v)).card) : ℝ) : ℂ) =
        (((apFinset169 X ℓ E).filter (fun p => z p ℓ a = v)).card : ℂ) by
          push_cast; ring,
      hcount]
    rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl (fun v _ => hsq v)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  have hvp : z p ℓ a ∈ rootsOfUnityFinset221 m :=
    mem_rootsOfUnityFinset221 hm (hz p hp)
  by_cases hpq : z p ℓ a = z q ℓ a
  · rw [ite_eq_left hpq]
    have heq : ∀ v : ℂ,
        (if z p ℓ a = v then (1 : ℂ) else 0) *
          (if z q ℓ a = v then (1 : ℂ) else 0) =
        if z p ℓ a = v then (1 : ℂ) else 0 := by
      intro v
      by_cases hvv : z p ℓ a = v
      · rw [ite_eq_left hvv, ite_eq_left (hpq.symm.trans hvv), mul_one]
      · rw [ite_eq_right hvv, zero_mul]
    rw [Finset.sum_congr rfl (fun v _ => heq v), Finset.sum_ite_eq,
      ite_eq_left hvp]
  · rw [ite_eq_right hpq]
    exact Finset.sum_eq_zero fun v _ => by
      by_cases hvp2 : z p ℓ a = v
      · have hvq : z q ℓ a ≠ v := by
          intro h
          exact hpq (hvp2.trans h.symm)
        rw [ite_eq_right hvq, mul_zero]
      · rw [ite_eq_right hvp2, zero_mul]

/-- **Parseval over all exponents for `μ_m` (Phase 226):**
`∑_{j<m}‖S_j‖² = m·∑_{v∈μ_m} N_v²`, for an arbitrary family `z` with
`m`-th-root values on the AP finset.  Mirror of `parseval_all221`
(`m = 2ℓ` there) with `2ℓ` replaced by a general `m`. -/
theorem parseval_all_generic226 {m : ℕ} (hm : m ≠ 0)
    {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ m = 1) :
    (∑ j ∈ Finset.range m,
        ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) =
      (m : ℝ) * ∑ v ∈ rootsOfUnityFinset221 m,
        (residueCount221 z X ℓ a E v) ^ 2 := by
  classical
  have hterm : ∀ j : ℕ,
      ((‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ apFinset169 X ℓ E, ∑ q ∈ apFinset169 X ℓ E,
          (z p ℓ a) ^ j * (starRingEnd ℂ) ((z q ℓ a) ^ j) := by
    intro j
    have hns : ((‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 : ℝ) : ℂ) =
        kummerCharSumZ220 z X ℓ a E j *
          (starRingEnd ℂ) (kummerCharSumZ220 z X ℓ a E j) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hns]
    unfold kummerCharSumZ220
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
  have hC : (((∑ j ∈ Finset.range m,
        ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 : ℝ)) : ℂ) =
      ((m : ℂ)) * ∑ p ∈ apFinset169 X ℓ E, ∑ q ∈ apFinset169 X ℓ E,
        if z p ℓ a = z q ℓ a then (1 : ℂ) else 0 := by
    calc (((∑ j ∈ Finset.range m,
            ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 : ℝ)) : ℂ)
        = ∑ j ∈ Finset.range m, ∑ p ∈ apFinset169 X ℓ E,
            ∑ q ∈ apFinset169 X ℓ E,
            (z p ℓ a) ^ j * (starRingEnd ℂ) ((z q ℓ a) ^ j) := by
          push_cast
          apply Finset.sum_congr rfl
          intro j _
          rw [← Complex.ofReal_pow]
          exact hterm j
      _ = ∑ p ∈ apFinset169 X ℓ E, ∑ q ∈ apFinset169 X ℓ E,
            ∑ j ∈ Finset.range m,
            (z p ℓ a) ^ j * (starRingEnd ℂ) ((z q ℓ a) ^ j) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p _
          exact Finset.sum_comm
      _ = ∑ p ∈ apFinset169 X ℓ E, ∑ q ∈ apFinset169 X ℓ E,
            if z p ℓ a = z q ℓ a then (m : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro p hp
          apply Finset.sum_congr rfl
          intro q hq
          exact sum_pow_mul_conj_pow221 hm (hz p hp) (hz q hq)
      _ = (m : ℂ) * ∑ p ∈ apFinset169 X ℓ E, ∑ q ∈ apFinset169 X ℓ E,
            if z p ℓ a = z q ℓ a then (1 : ℂ) else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          by_cases hpq : z p ℓ a = z q ℓ a
          · rw [ite_eq_left hpq, ite_eq_left hpq, mul_one]
          · rw [ite_eq_right hpq, ite_eq_right hpq, mul_zero]
  have hcountC := sum_sq_residueCount_generic226 hm hz
  have hC2 : (((∑ j ∈ Finset.range m,
        ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 : ℝ)) : ℂ) =
      ((((m : ℝ)) * ∑ v ∈ rootsOfUnityFinset221 m,
        (residueCount221 z X ℓ a E v) ^ 2 : ℝ) : ℂ) := by
    rw [hC, ← hcountC]
    push_cast
    ring
  exact_mod_cast hC2

/-- **Centred Parseval for `μ_m` (Phase 226):**
`∑_{j≠0,\,j<m}‖S_j‖² = m·∑_{v∈μ_m}(N_v − N/m)²`.  Mirror of
`parseval_signed221` with `2ℓ` replaced by `m`. -/
theorem parseval_signed_generic226 {m : ℕ} (hm : m ≠ 0)
    {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ m = 1) :
    (∑ j ∈ (Finset.range m).erase 0,
        ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) =
      (m : ℝ) * ∑ v ∈ rootsOfUnityFinset221 m,
        (residueCount221 z X ℓ a E v -
          ((apFinset169 X ℓ E).card : ℝ) / (m : ℝ)) ^ 2 := by
  classical
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have h0mem : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hsplit := Finset.add_sum_erase (Finset.range m)
    (fun j => ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) h0mem
  have hS0 : ‖kummerCharSumZ220 z X ℓ a E 0‖ ^ 2 =
      (((apFinset169 X ℓ E).card : ℝ)) ^ 2 := by
    rw [kummerCharSumZ220_zero]
    simp
  have hall := parseval_all_generic226 hm hz
  have hsumN := sum_residueCount_generic226 hm hz
  have hcardRoots : (rootsOfUnityFinset221 m).card = m :=
    card_rootsOfUnityFinset221 hm
  have hcentre : (∑ v ∈ rootsOfUnityFinset221 m,
        (residueCount221 z X ℓ a E v -
          ((apFinset169 X ℓ E).card : ℝ) / (m : ℝ)) ^ 2) =
      (∑ v ∈ rootsOfUnityFinset221 m,
        (residueCount221 z X ℓ a E v) ^ 2) -
        (((apFinset169 X ℓ E).card : ℝ)) ^ 2 / (m : ℝ) := by
    have hexp : ∀ v : ℂ,
        (residueCount221 z X ℓ a E v -
          ((apFinset169 X ℓ E).card : ℝ) / (m : ℝ)) ^ 2 =
        (residueCount221 z X ℓ a E v) ^ 2 -
          2 * (residueCount221 z X ℓ a E v) *
            (((apFinset169 X ℓ E).card : ℝ) / (m : ℝ)) +
          ((((apFinset169 X ℓ E).card : ℝ) / (m : ℝ)) ^ 2) := by
      intro _v
      ring
    rw [Finset.sum_congr rfl (fun v _ => hexp v)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hmid : (∑ v ∈ rootsOfUnityFinset221 m,
        2 * residueCount221 z X ℓ a E v *
          (((apFinset169 X ℓ E).card : ℝ) / (m : ℝ))) =
        2 * (((apFinset169 X ℓ E).card : ℝ)) ^ 2 / (m : ℝ) := by
      have h1 : (∑ v ∈ rootsOfUnityFinset221 m,
          2 * residueCount221 z X ℓ a E v *
            (((apFinset169 X ℓ E).card : ℝ) / (m : ℝ))) =
          (2 * (((apFinset169 X ℓ E).card : ℝ) / (m : ℝ))) *
            ∑ v ∈ rootsOfUnityFinset221 m,
              residueCount221 z X ℓ a E v := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring
      rw [h1, hsumN]
      field_simp
    have hconst : (∑ _v ∈ rootsOfUnityFinset221 m,
        ((((apFinset169 X ℓ E).card : ℝ) / (m : ℝ)) ^ 2)) =
        (((apFinset169 X ℓ E).card : ℝ)) ^ 2 / (m : ℝ) := by
      rw [Finset.sum_const, hcardRoots, nsmul_eq_mul]
      field_simp
    rw [hmid, hconst]
    field_simp
    ring
  rw [hcentre]
  have hgoal : (∑ j ∈ (Finset.range m).erase 0,
      ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) =
    (∑ j ∈ Finset.range m,
      ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) -
      (((apFinset169 X ℓ E).card : ℝ)) ^ 2 := by
    rw [← hS0]
    linarith [hsplit]
  rw [hgoal, hall]
  field_simp

/-- **The `μ_ℓ` centred `χ²` statistic (Phase 226):**
`∑_{v∈μ_ℓ}(N_v − N/ℓ)²` for a general family `z`.  For `a = 4` this is
Phase 225's `chiSqFourRepaired225` (`chiSqFourRepaired225_eq_chiSqMuL226`). -/
noncomputable def chiSqMuL226 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) : ℝ :=
  ∑ v ∈ rootsOfUnityFinset221 ℓ,
    (residueCount221 z X ℓ a E v -
      ((apFinset169 X ℓ E).card : ℝ) / (ℓ : ℝ)) ^ 2

/-- The `μ_ℓ` centred statistic is nonnegative. -/
theorem chiSqMuL226_nonneg (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) : 0 ≤ chiSqMuL226 z X ℓ a E :=
  Finset.sum_nonneg fun _v _ => sq_nonneg _

/-- **Exact `μ_ℓ` Parseval (Phase 226; task 1):**
`∑_{0<j<ℓ}‖S_j‖² = ℓ·∑_{v∈μ_ℓ}(N_v − N/ℓ)²` for values in `μ_ℓ` —
the `m = ℓ` case of `parseval_signed_generic226`. -/
theorem parseval_muL226 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} (hℓ : 0 < ℓ)
    {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ ℓ = 1) :
    (∑ j ∈ (Finset.range ℓ).erase 0,
        ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) =
      (ℓ : ℝ) * chiSqMuL226 z X ℓ a E :=
  parseval_signed_generic226 (by omega : ℓ ≠ 0) hz

/-- **`μ_ℓ` centred sum as `ℓ⁻¹` times the nonprincipal exponent sum
(Phase 226):** `∑_{v∈μ_ℓ}(N_v − N/ℓ)² = ℓ⁻¹∑_{0<j<ℓ}‖S_j‖²`. -/
theorem chiSqMuL226_eq_linv_sum226 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ}
    (hℓ : 0 < ℓ) {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ ℓ = 1) :
    chiSqMuL226 z X ℓ a E =
      (ℓ : ℝ)⁻¹ * ∑ j ∈ (Finset.range ℓ).erase 0,
        ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 := by
  have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [parseval_muL226 hℓ hz, ← mul_assoc, inv_mul_cancel₀ hℓR, one_mul]

/-- **Uncentred `μ_ℓ` Parseval (Phase 226; task 1 form):**
`∑_{v∈μ_ℓ} N_v² = ℓ⁻¹∑_{j<ℓ}‖S_j‖²`. -/
theorem sum_sq_residueCount_muL226 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ}
    (hℓ : 0 < ℓ) {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ ℓ = 1) :
    (∑ v ∈ rootsOfUnityFinset221 ℓ, (residueCount221 z X ℓ a E v) ^ 2) =
      (ℓ : ℝ)⁻¹ * ∑ j ∈ Finset.range ℓ,
        ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 := by
  have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [parseval_all_generic226 (by omega : ℓ ≠ 0) hz,
    ← mul_assoc, inv_mul_cancel₀ hℓR, one_mul]

/-! ## 2. Identification with the Phase 225 repaired statistics -/

/-- The `a = 4` `μ_ℓ` centred statistic for `powResidueVal169` on the
`E4'`finset (Phase 226). -/
noncomputable def fourMuLChiSq226 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  chiSqMuL226 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)

/-- The all-exponent sum at level `ℓ` for `a = 4` (Phase 226):
`∑_{0<j<ℓ}‖S_j^{(4)}‖²`.  `chiRepFour225 = ℓ⁻¹` times this by definition. -/
noncomputable def cubicSumFour226 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ∑ j ∈ (Finset.range ℓ).erase 0,
    ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2

/-- Phase 225's repaired statistic is the `μ_ℓ` centred statistic:
`chiSqFourRepaired225 = chiSqMuL226` for `a = 4` (Phase 225's
`chiSqFourRepaired225_eq_muL225`, restated). -/
theorem chiSqFourRepaired225_eq_chiSqMuL226 {z : ℕ → ℕ → ℤ → ℂ}
    {X ℓ : ℕ} (hℓ : 0 < ℓ) {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ (2 * ℓ) = 1)
    (hzℓ : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1) :
    chiSqFourRepaired225 z X ℓ E = chiSqMuL226 z X ℓ (4 : ℤ) E := by
  unfold chiSqMuL226
  exact chiSqFourRepaired225_eq_muL225 hℓ hz hzℓ

/-- **The two Phase 225 repaired statistics agree (Phase 226):**
`chiRepFour225 X ℓ k = fourMuLChiSq226 X ℓ k` at prime `ℓ`.  Proof:
`chiRepFour225` is `ℓ⁻¹∑_{0<j<ℓ}‖S_j‖²` by definition, and the `μ_ℓ`
Parseval (`parseval_muL226`, values `z^ℓ = 1` by
`powResidueVal169_four_pow_ell223`) identifies this with the centred
`μ_ℓ` sum. -/
theorem chiRepFour225_eq_fourMuL226 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ)
    (X : ℕ) :
    chiRepFour225 X ℓ k = fourMuLChiSq226 X ℓ k := by
  have hzℓ : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k),
      (powResidueVal169 p ℓ (4 : ℤ)) ^ ℓ = 1 :=
    fun p hp => powResidueVal169_four_pow_ell223 hℓp hp
  have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.pos.ne'
  have h2 := parseval_muL226 hℓp.pos hzℓ
  unfold chiRepFour225 fourMuLChiSq226
  simp only [← kummerCharSumZ220_powResidueVal169]
  rw [h2, ← mul_assoc, inv_mul_cancel₀ hℓR, one_mul]

/-- **All-exponent form of the `μ_ℓ` statistic (Phase 226):**
`fourMuLChiSq226 X ℓ k = ℓ⁻¹·∑_{0<j<ℓ}‖S_j^{(4)}‖²` at prime `ℓ` —
the task-1 identity for the canonical family. -/
theorem fourMuLChiSq226_eq_linv_cubicSum226 {ℓ : ℕ} (hℓp : ℓ.Prime)
    (k : ℤ) (X : ℕ) :
    fourMuLChiSq226 X ℓ k = (ℓ : ℝ)⁻¹ * cubicSumFour226 X ℓ k :=
  (chiRepFour225_eq_fourMuL226 hℓp k X).symm

/-- `chiRepFour225` (Phase 225 SignedAssembly, `ℓ`-form) equals
`chiSqFourRepaired225` (Phase 225 ChiSqRepair, `2ℓ`-form with `j = ℓ`
deleted) for `powResidueVal169` at `a = 4`, prime `ℓ`. -/
theorem chiRepFour225_eq_chiSqFourRepaired225226 {ℓ : ℕ} (hℓp : ℓ.Prime)
    (k : ℤ) (X : ℕ) :
    chiRepFour225 X ℓ k =
      chiSqFourRepaired225 powResidueVal169 X ℓ (E4' ℓ k) := by
  have hz2 : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k),
      (powResidueVal169 p ℓ (4 : ℤ)) ^ (2 * ℓ) = 1 :=
    fun p hp => powResidueVal169_pow_four221 hℓp hp
  have hzℓ : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k),
      (powResidueVal169 p ℓ (4 : ℤ)) ^ ℓ = 1 :=
    fun p hp => powResidueVal169_four_pow_ell223 hℓp hp
  rw [chiRepFour225_eq_fourMuL226 hℓp k X]
  exact (chiSqFourRepaired225_eq_chiSqMuL226 hℓp.pos hz2 hzℓ).symm

/-- Summed over the level range, the Phase 225 repaired statistic and
the `μ_ℓ` centred statistic have the same sum (per-level Parseval at
prime levels). -/
theorem sum_chiRepFour225_eq_sum_fourMuL226 (k : ℤ) (X : ℕ) :
    (∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) =
      ∑ ℓ ∈ levelRange169 X, fourMuLChiSq226 X ℓ k :=
  Finset.sum_congr rfl fun _ℓ hℓ =>
    chiRepFour225_eq_fourMuL226 (mem_levelRange169.mp hℓ).2.2.1 k X

/-! ## 3. The `ℓ = 3` cubic specialisation -/

/-- The primitive cube root indexing `μ_3` in Phase 221's finset is
Phase 220 Cubic's `omega220`. -/
theorem primRoot221_three_eq_omega220226 : primRoot221 3 = omega220 := by
  unfold primRoot221 omega220
  congr 1

/-- `μ_3` as a finset is `{1, ω, ω²}` (Phase 226). -/
theorem rootsOfUnityFinset221_three_eq226 :
    rootsOfUnityFinset221 3 = {1, omega220, omega220 ^ 2} := by
  unfold rootsOfUnityFinset221
  rw [primRoot221_three_eq_omega220226]
  have hrange : Finset.range 3 = {0, 1, 2} := by decide
  rw [hrange]
  simp

/-- At `ℓ = 3`, `a = 4`, Phase 221's residue count is Phase 225
EqualPair's cube count. -/
theorem residueCount221_three_eq_cubeCount226 {X : ℕ} {k : ℤ} (v : ℂ) :
    residueCount221 powResidueVal169 X 3 (4 : ℤ) (E4' 3 k) v =
      (cubeCount225 X k v : ℝ) := rfl

/-- **The `μ_3` centred sum in fibre counts (Phase 226; task 2):**
`∑_{v∈μ_3}(N_v − N/3)² = (N₁−N/3)² + (N_ω−N/3)² + (N_{ω²}−N/3)²`. -/
theorem fourMuLChiSq226_three_eq {X : ℕ} {k : ℤ} :
    fourMuLChiSq226 X 3 k =
      ((cubeCount225 X k 1 : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 +
        ((cubeCount225 X k omega220 : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 +
        ((cubeCount225 X k (omega220 ^ 2) : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 := by
  unfold fourMuLChiSq226 chiSqMuL226
  rw [rootsOfUnityFinset221_three_eq226, sum_cube_finset225]
  simp only [residueCount221_three_eq_cubeCount226]
  norm_num

/-- **`ℓ = 3` repaired statistic in fibre counts (Phase 226):**
`chiRepFour225 X 3 k` is the sum of the three centred fibre squares. -/
theorem chiRepFour225_three_eq_three_sq226 {X : ℕ} {k : ℤ} :
    chiRepFour225 X 3 k =
      ((cubeCount225 X k 1 : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 +
        ((cubeCount225 X k omega220 : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 +
        ((cubeCount225 X k (omega220 ^ 2) : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 := by
  rw [chiRepFour225_eq_fourMuL226 (by norm_num : Nat.Prime 3) k X]
  exact fourMuLChiSq226_three_eq

/-- **Four-part at `ℓ = 3` is `(2/3)‖S₁‖²` (Phase 226; task 2):**
`chiRepFour225 X 3 k = (2/3)·‖S₁‖²`, since the exponents are `1, 2`
and `S₂ = conj S₁` (`kummerCharSum169_four_three_two_conj220`). -/
theorem chiRepFour225_three_eq226 {X : ℕ} {k : ℤ} :
    chiRepFour225 X 3 k =
      (2 / 3) * ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1‖ ^ 2 := by
  have h2norm : ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 2‖ =
      ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1‖ := by
    rw [kummerCharSum169_four_three_two_conj220, Complex.norm_conj]
  have hsum : (∑ j ∈ (Finset.range 3).erase 0,
        ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) j‖ ^ 2) =
      ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1‖ ^ 2 +
        ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 2‖ ^ 2 := by
    have hset : (Finset.range 3).erase 0 = {1, 2} := by decide
    rw [hset, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
  unfold chiRepFour225
  rw [hsum, h2norm]
  push_cast
  field_simp
  ring

/-- **Real/imaginary decomposition at `ℓ = 3` (Phase 226):**
`chiRepFour225 X 3 k = (3/2)(N₁ − N/3)² + (1/2)D²`, where
`D = cubeDiff225 X k = N_ω − N_{ω²}`.  From `chiRep = (2/3)‖S₁‖²`,
`Re S₁ = (3/2)(N₁ − N/3)` (fibre form of `S₁`, Phase 225) and
`Im S₁ = (√3/2)D` (`im_kummerCharSum169_three225`). -/
theorem chiRepFour225_three_eq_adev_diff226 {X : ℕ} {k : ℤ} :
    chiRepFour225 X 3 k =
      (3 / 2) * ((cubeCount225 X k 1 : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 +
        (1 / 2) * (cubeDiff225 X k) ^ 2 := by
  set S₁ : ℂ := kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1 with hS₁def
  have hnormform : ‖S₁‖ ^ 2 = S₁.re ^ 2 + S₁.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hre0 : S₁.re = (cubeCount225 X k 1 : ℝ) -
      (cubeCount225 X k omega220 : ℝ) / 2 -
        (cubeCount225 X k (omega220 ^ 2) : ℝ) / 2 := by
    rw [hS₁def, kummerCharSum169_three_eq225]
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, omega220_re220, omega220_sq_re220, omega220_im220,
      omega220_sq_im225, sub_zero, zero_mul]
    ring
  have hN := apFinset169_three_card_cast225 (X := X) (k := k)
  have hre : S₁.re = (3 / 2) * ((cubeCount225 X k 1 : ℝ) -
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) := by
    linear_combination hre0 + (1 / 2 : ℝ) * hN
  have him : S₁.im = (Real.sqrt 3 / 2) * cubeDiff225 X k := by
    rw [hS₁def]
    exact im_kummerCharSum169_three225
  have himsq : ((Real.sqrt 3 / 2) * cubeDiff225 X k) ^ 2 =
      (3 / 4 : ℝ) * (cubeDiff225 X k) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  calc chiRepFour225 X 3 k = (2 / 3) * ‖S₁‖ ^ 2 := chiRepFour225_three_eq226
    _ = (2 / 3) * (((3 / 2) * ((cubeCount225 X k 1 : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3)) ^ 2 +
        ((Real.sqrt 3 / 2) * cubeDiff225 X k) ^ 2) := by
        rw [hnormform, hre, him]
    _ = (3 / 2) * ((cubeCount225 X k 1 : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 +
        (1 / 2) * (cubeDiff225 X k) ^ 2 := by
        rw [himsq]
        ring

/-- **Single-level four-part bound at `ℓ = 3` (Phase 226; open/named):**
`chiRepFour225 X 3 k ≤ C·X√X/(log X)^6` eventually. -/
def CubicChiThree226 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    chiRepFour225 X 3 k ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **`D²` bound at the four-part scale (Phase 226; open/named):**
`(cubeDiff225 X k)² ≤ C·X√X/(log X)^6` eventually — the `D`-component
of `chiRep` at `ℓ = 3`, at the dyadic scale (stronger than Phase 225's
`CubicCharSumSmall225` scale `X²/(log X)^{A+1}`). -/
def CubicDiffFourScale226 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (cubeDiff225 X k) ^ 2 ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **`N₁`-deviation bound at the four-part scale (Phase 226;
open/named):** `(N₁ − N/3)² ≤ C·X√X/(log X)^6` eventually — the
real-part component of `chiRep` at `ℓ = 3`. -/
def CubicAdevFourScale226 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ((cubeCount225 X k 1 : ℝ) -
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **Exact `ℓ = 3` reduction (Phase 226; task 2 tie):** the
single-level four-part bound at `ℓ = 3` holds iff both components
(the `N₁` deviation and the cube difference `D`) are bounded at the
same dyadic scale — constants `2C` forward (`D² ≤ 2·chiRep`,
`(N₁−N/3)² ≤ (2/3)·chiRep ≤ C·scale`), `(3/2)C₁ + (1/2)C₂` backward.
This is the precise sense in which FourPart at `ℓ = 3` is the cubic
character bound: it is the bound on `‖S₁‖²` (`chiRep = (2/3)‖S₁‖²`),
whose `Re` part is the `N₁` deviation and whose `Im` part is `D`. -/
theorem cubicChiThree226_iff226 {k : ℤ} :
    CubicChiThree226 k ↔
      CubicAdevFourScale226 k ∧ CubicDiffFourScale226 k := by
  constructor
  · rintro ⟨C, hC, X₀, hb⟩
    constructor
    · refine ⟨C, hC, max X₀ 2, fun X hX => ?_⟩
      have hX₀ : X₀ ≤ X := (le_max_left X₀ 2).trans hX
      have h2 : 2 ≤ X := (le_max_right X₀ 2).trans hX
      have hid := chiRepFour225_three_eq_adev_diff226 (X := X) (k := k)
      have hchi := hb X hX₀
      have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < X))
      have hscale0 : (0 : ℝ) ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) /
          (Real.log (X : ℝ)) ^ 6 :=
        div_nonneg (mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg X))
          (Real.sqrt_nonneg _)) (pow_nonneg hlogpos.le 6)
      have hDnn : (0 : ℝ) ≤ (cubeDiff225 X k) ^ 2 := sq_nonneg _
      linarith [hid, hchi, hscale0, hDnn]
    · refine ⟨2 * C, by linarith, X₀, fun X hX => ?_⟩
      have hid := chiRepFour225_three_eq_adev_diff226 (X := X) (k := k)
      have hchi := hb X hX
      have hAnn : (0 : ℝ) ≤ ((cubeCount225 X k 1 : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 := sq_nonneg _
      have heq : (2 * C) * (X : ℝ) * Real.sqrt (X : ℝ) /
            (Real.log (X : ℝ)) ^ 6 =
          2 * (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := by
        ring
      rw [heq]
      linarith [hid, hchi, hAnn]
  · rintro ⟨⟨C₁, hC₁, X₁, hb₁⟩, ⟨C₂, hC₂, X₂, hb₂⟩⟩
    refine ⟨(3 / 2) * C₁ + (1 / 2) * C₂, by linarith, max X₁ X₂, fun X hX => ?_⟩
    have hX₁ : X₁ ≤ X := (le_max_left X₁ X₂).trans hX
    have hX₂ : X₂ ≤ X := (le_max_right X₁ X₂).trans hX
    have hid := chiRepFour225_three_eq_adev_diff226 (X := X) (k := k)
    rw [hid]
    have heq : ((3 / 2) * C₁ + (1 / 2) * C₂) * (X : ℝ) * Real.sqrt (X : ℝ) /
          (Real.log (X : ℝ)) ^ 6 =
        (3 / 2) * (C₁ * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) +
          (1 / 2) * (C₂ * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := by
      ring
    rw [heq]
    linarith [hb₁ X hX₁, hb₂ X hX₂]

/-- **Scale comparison (Phase 226):** at the four-part scale,
`C·X√X/(log X)^6 ≤ C·X²/(log X)^{A+1}` once `(log X)^{A+7} ≤ √X`
(and `log X ≥ 1`). -/
theorem fourScale_le_cubicScale225226 {A X : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hlog1 : 1 ≤ Real.log (X : ℝ)) (hX : 0 < X)
    (hpow : (Real.log (X : ℝ)) ^ (A + 7) ≤ Real.sqrt (X : ℝ)) :
    C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 ≤
      C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := by
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hXposR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hSS : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg X)
  have hlog6ge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog1 6
    simpa using h
  have hpow6 : (Real.log (X : ℝ)) ^ (A + 1) * (Real.log (X : ℝ)) ^ 6 ≤
      Real.sqrt (X : ℝ) := by
    have heq : (Real.log (X : ℝ)) ^ (A + 7) =
        (Real.log (X : ℝ)) ^ (A + 1) * (Real.log (X : ℝ)) ^ 6 := by
      rw [← pow_add]
    rwa [heq] at hpow
  have hsle : Real.sqrt (X : ℝ) ≤
      Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 6 := by
    have h := mul_le_mul_of_nonneg_left hlog6ge1 (Real.sqrt_nonneg (X : ℝ))
    simpa using h
  have hkey : (Real.log (X : ℝ)) ^ (A + 1) ≤
      Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 6 := by
    have hL1nn : (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ (A + 1) :=
      pow_nonneg hlogpos.le _
    have h1 : (Real.log (X : ℝ)) ^ (A + 1) ≤
        (Real.log (X : ℝ)) ^ (A + 1) * (Real.log (X : ℝ)) ^ 6 := by
      have h := mul_le_mul_of_nonneg_left hlog6ge1 hL1nn
      simpa using h
    exact le_trans (le_trans h1 hpow6) hsle
  have hkey2 : Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 1) ≤
      (X : ℝ) * (Real.log (X : ℝ)) ^ 6 := by
    calc Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 1)
        ≤ Real.sqrt (X : ℝ) *
            (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 6) :=
          mul_le_mul_of_nonneg_left hkey (Real.sqrt_nonneg _)
      _ = (X : ℝ) * (Real.log (X : ℝ)) ^ 6 := by
          have hring : Real.sqrt (X : ℝ) *
                (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 6) =
              (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) *
                (Real.log (X : ℝ)) ^ 6 := by ring
          rw [hring, hSS]
  rw [div_le_div_iff₀ (pow_pos hlogpos 6) (pow_pos hlogpos (A + 1))]
  calc C * (X : ℝ) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 1)
      = (C * (X : ℝ)) *
          (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 1)) := by ring
    _ ≤ (C * (X : ℝ)) * ((X : ℝ) * (Real.log (X : ℝ)) ^ 6) :=
        mul_le_mul_of_nonneg_left hkey2 (mul_nonneg hC (Nat.cast_nonneg X))
    _ = C * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 6 := by ring

/-- **Four-scale `D²` bound implies Phase 225's cubic bound at every
`A` (Phase 226):** `CubicDiffFourScale226 k → CubicCharSumSmall225 A k`,
via `eventually_log_pow_le_sqrt172` at `n = A + 7`, `ε' = 1`.  (The
converse is not claimed: the `X²/(log X)^{A+1}` scale is larger, and
`CubicCharSumSmall225` sees only the `D` component, not the `N₁`
deviation.) -/
theorem CubicCharSumSmall225_of_cubicDiffFour226 {A : ℕ} {k : ℤ}
    (h : CubicDiffFourScale226 k) : CubicCharSumSmall225 A k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  obtain ⟨X₂, hX₂⟩ := eventually_log_pow_le_sqrt172 (n := A + 7) (by omega)
    (ε' := (1 : ℝ)) (by norm_num)
  refine ⟨C, hC, max (max X₀ X₂) 2, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X :=
    le_trans (le_max_left X₀ X₂) (le_trans (le_max_left _ _) hX)
  have hX₂X : X₂ ≤ X :=
    le_trans (le_max_right X₀ X₂) (le_trans (le_max_left _ _) hX)
  have h2 : 2 ≤ X := (le_max_right _ _).trans hX
  obtain ⟨hlog1, hpow⟩ := hX₂ X hX₂X
  refine le_trans (hb X hX₀) ?_
  exact fourScale_le_cubicScale225226 hC.le hlog1 (by omega)
    (by simpa using hpow)

/-- **Single-level four-part at `ℓ = 3` implies Phase 225's cubic
bound (Phase 226):** `CubicChiThree226 k → CubicCharSumSmall225 A k`
for every `A`, through its `D` component. -/
theorem CubicCharSumSmall225_of_cubicChiThree226 {A : ℕ} {k : ℤ}
    (h : CubicChiThree226 k) : CubicCharSumSmall225 A k :=
  CubicCharSumSmall225_of_cubicDiffFour226
    ((cubicChiThree226_iff226.mp h).2)

/-! ## 4. The summed reduction to `FourCubicSumHyp226`, and the `j = 1` sum -/

/-- **Summed `μ_ℓ` four-part bound (Phase 226; open/named):** the
centred `μ_ℓ` statistics summed over `levelRange169 X` are
`O(X√X/(log X)^6)`.  This is the all-exponent Parseval form of Phase
225's `FourPartHyp225` (single named hypothesis of task 3). -/
def FourCubicSumHyp226 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, fourMuLChiSq226 X ℓ k) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **Exact reduction (Phase 226; task 3, Tier A):**
`FourPartHyp225 k ↔ FourCubicSumHyp226 k`, with the same constant and
threshold in both directions — per-level `μ_ℓ` Parseval
(`chiRepFour225_eq_fourMuL226`) summed over the level range
(`sum_chiRepFour225_eq_sum_fourMuL226`). -/
theorem fourPartHyp225_iff_fourCubicSum226 {k : ℤ} :
    FourPartHyp225 k ↔ FourCubicSumHyp226 k := by
  constructor
  · rintro ⟨C, hC, X₀, hb⟩
    exact ⟨C, hC, X₀, fun X hX => by
      rw [← sum_chiRepFour225_eq_sum_fourMuL226 k X]
      exact hb X hX⟩
  · rintro ⟨C, hC, X₀, hb⟩
    exact ⟨C, hC, X₀, fun X hX => by
      rw [sum_chiRepFour225_eq_sum_fourMuL226 k X]
      exact hb X hX⟩

/-- **The `a = 4` piece from `FourCubicSumHyp226` (Phase 226):**
Cauchy–Schwarz in `j` and `ℓ` at the repaired statistic, via the iff
above (`FourSignedRemainder221SC_of_fourPart225`). -/
theorem FourSignedRemainder221SC_of_fourCubicSum226 {k : ℤ}
    (h : FourCubicSumHyp226 k) : FourSignedRemainder221SC k :=
  FourSignedRemainder221SC_of_fourPart225
    (fourPartHyp225_iff_fourCubicSum226.mpr h)

/-- **Master theorem through `FourCubicSumHyp226` (Phase 226):**
`KChiSqOnly225 k → FourCubicSumHyp226 k → KummerSignedRemainder220 k`
(`k ≠ 0`), by Phase 225's `master_of_named225` through the iff. -/
theorem master_of_fourCubicSum226 {k : ℤ} (hk : k ≠ 0)
    (hkchi : KChiSqOnly225 k) (h4 : FourCubicSumHyp226 k) :
    KummerSignedRemainder220 k :=
  master_of_named225 hk hkchi (fourPartHyp225_iff_fourCubicSum226.mpr h4)

/-- Conjugation pairing of norms at `a = 4` (Phase 226):
`‖S_{ℓ−j}‖ = ‖S_j‖` for `j ≤ ℓ`, from
`conj_kummerCharSum169_four_eq221SC`.  This pairs exponents but does
not collapse the all-`j` sum to the `j = 1` term. -/
theorem norm_kummerCharSum169_four_ell_sub226 {ℓ : ℕ} (hℓp : ℓ.Prime)
    (k : ℤ) (X : ℕ) {j : ℕ} (hj : j ≤ ℓ) :
    ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) (ℓ - j)‖ =
      ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ := by
  rw [← conj_kummerCharSum169_four_eq221SC hℓp k X hj, Complex.norm_conj]

/-- The `j = 1` norm-square at level `ℓ` for `a = 4` (Phase 226). -/
noncomputable def jOneSq226 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) 1‖ ^ 2

/-- The `j = 1` term is one summand of the all-exponent sum (Phase 226). -/
theorem jOneSq226_le_cubicSum226 {ℓ : ℕ} (hℓ : 1 < ℓ) (k : ℤ) (X : ℕ) :
    jOneSq226 X ℓ k ≤ cubicSumFour226 X ℓ k := by
  have hmem1 : (1 : ℕ) ∈ (Finset.range ℓ).erase 0 :=
    Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_range.mpr hℓ⟩
  unfold jOneSq226 cubicSumFour226
  exact Finset.single_le_sum (f := fun j =>
    ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2)
    (fun j _ => sq_nonneg _) hmem1

/-- **Per-level `j = 1` bound (Phase 226):**
`‖S₁(ℓ)‖² ≤ ℓ·chiRepFour225 X ℓ k` at prime `ℓ`
(`‖S₁‖² ≤ ∑_{0<j<ℓ}‖S_j‖² = ℓ·chiRep`). -/
theorem jOneSq226_le_l_mul_chiRep226 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ)
    (X : ℕ) :
    jOneSq226 X ℓ k ≤ (ℓ : ℝ) * chiRepFour225 X ℓ k := by
  have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.pos.ne'
  have heq : cubicSumFour226 X ℓ k = (ℓ : ℝ) * chiRepFour225 X ℓ k := by
    unfold cubicSumFour226 chiRepFour225
    rw [← mul_assoc, mul_inv_cancel₀ hℓR, one_mul]
  rw [← heq]
  exact jOneSq226_le_cubicSum226 (by have := hℓp.two_le; omega) k X

/-- At `ℓ = 3` the `j = 1` term is the whole statistic up to the factor
`3/2` (Phase 226): `‖S₁‖² = (3/2)·chiRepFour225 X 3 k`. -/
theorem jOneSq226_three_eq226 {X : ℕ} {k : ℤ} :
    jOneSq226 X 3 k = (3 / 2) * chiRepFour225 X 3 k := by
  have h := chiRepFour225_three_eq226 (X := X) (k := k)
  unfold jOneSq226
  linarith [h]

/-- **Summed `j = 1` bound at the `X²/(log X)^5` scale (Phase 226;
open/named):** `∑_ℓ‖S₁(ℓ)‖² ≤ C·X²/(log X)^5` eventually. -/
def FourJOneSumHyp226 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, jOneSq226 X ℓ k) ≤
      C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 5

/-- **FourPart implies the summed `j = 1` bound (Phase 226; one-way):**
`FourPartHyp225 k → FourJOneSumHyp226 k`, same constant, via
`‖S₁(ℓ)‖² ≤ ℓ·chiRep(ℓ) ≤ √X·log X·chiRep(ℓ)` on the level range
(`ℓ ≤ √X·log X`) and `√X·log X·C·X√X/(log X)^6 = C·X²/(log X)^5`.
No converse is claimed: the `j = 1` sum drops every exponent
`1 < j < ℓ`, so it cannot control `chiRep(ℓ) = ℓ⁻¹∑_{0<j<ℓ}‖S_j‖²`
(e.g. at `ℓ = 3` it does, by `jOneSq226_three_eq226`, because then
`j ∈ {1, 2}` and `S₂ = conj S₁`). -/
theorem FourJOneSumHyp226_of_fourPart226 {k : ℤ}
    (h : FourPartHyp225 k) : FourJOneSumHyp226 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, max X₀ 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans hX
  have hlog1 : 1 ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hlogne : Real.log (X : ℝ) ≠ 0 := hlogpos.ne'
  have hSS : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg X)
  have hper : ∀ ℓ ∈ levelRange169 X,
      jOneSq226 X ℓ k ≤
        (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) * chiRepFour225 X ℓ k := by
    intro ℓ hℓ
    obtain ⟨-, -, hℓp, hℓle⟩ := mem_levelRange169.mp hℓ
    refine le_trans (jOneSq226_le_l_mul_chiRep226 hℓp k X) ?_
    exact mul_le_mul_of_nonneg_right hℓle (chiRepFour225_nonneg X ℓ k)
  calc (∑ ℓ ∈ levelRange169 X, jOneSq226 X ℓ k)
      ≤ ∑ ℓ ∈ levelRange169 X,
          (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) * chiRepFour225 X ℓ k :=
        Finset.sum_le_sum hper
    _ = (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) *
          ∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k := by
        rw [Finset.mul_sum]
    _ ≤ (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) *
          (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) :=
        mul_le_mul_of_nonneg_left (hb X hX₀)
          (mul_nonneg (Real.sqrt_nonneg _) hlogpos.le)
    _ = C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 5 := by
        have heq1 : (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) *
              (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) =
            C * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) * (X : ℝ) *
              Real.log (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by ring
        rw [heq1, hSS]
        field_simp

/-- FourPart through the cubic-sum form implies the summed `j = 1`
bound (Phase 226). -/
theorem FourJOneSumHyp226_of_fourCubicSum226 {k : ℤ}
    (h : FourCubicSumHyp226 k) : FourJOneSumHyp226 k :=
  FourJOneSumHyp226_of_fourPart226
    (fourPartHyp225_iff_fourCubicSum226.mpr h)

end ProofGen.Erdos479
