module

public import ProofGen.Erdos479.Phase167SecondMoment
public import ProofGen.Erdos479.Phase237SignedEquid2
public import ProofGen.Erdos479.Phase257BadSetBudget

/-!
# Erdős Problem 479: Phase 278 — class-count form of the pointwise budget

Implementation of M5.1–M5.3 of `research/wave21/SIGNED_BUDGET_NEXT.md`.

The per-prime class counts `n_{p,r} = classCountFour 4 p r` (Phase 167) refine the
reduced divisor count `ω_p = Σ_r n_{p,r}` (Phase 237 `sum_resCount237`, the same
count).  At `k = 4` the hit class is the class `1` (`discLogFour_four237`), so
`ν_p = n_{p,1}` (`nuFour_eq_resCount237`).

* **M5.1** (`phi_mul_nu_sub_omega_eq_sum_classCount`): the exact identity
  `φ_p·ν_p − ω_p = Σ_r n_{p,r}·(φ_p·[r = 1] − 1)`.
* **M5.2** (`badSetPointwise_one_iff_classCount`): the pointwise budget
  `BadSetPointwise257 1` is the class-count inequality `Σ_r n_{p,r} ≤ φ_p·n_{p,1}`.
* **M5.3** (`mainTerm_le_nuFour_of_classCount`): if the class of `1` dominates
  every class at `p`, then `m_p ≤ ν_p`.

## Adaptation note (binders)

The literal statements quantify over `r : ZMod (ordFour p)`, which requires
`Fintype (ZMod (ordFour p))`; Mathlib supplies this only under
`NeZero (ordFour p)` (`ZMod 0 = ℤ` is infinite, `Mathlib/Data/ZMod/Defs.lean:154`).
We therefore carry the canonical instance: `[NeZero (ordFour p)]` in M5.1 and
M5.3, and a `∀ [NeZero (ordFour p)]` binder in M5.2 (where `p` is quantified
under `∀ᶠ`).  On admissible `p` the instance is inhabited (`ordFour p > 0`), so
the mathematical content of the statements is unchanged.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 0. Elementary class-count identities -/

/-- The class counts sum to the reduced divisor count (real form of Phase 237
`sum_resCount237`). -/
theorem sum_classCountFour_eq_omega (p : ℕ) [NeZero (ordFour p)] :
    (∑ r : ZMod (ordFour p), (classCountFour (4 : ℤ) p r : ℝ)) =
      (omegaFour (4 : ℤ) p : ℝ) := by
  have h := sum_resCount237 (k := (4 : ℤ)) (p := p)
  rw [← h]
  push_cast
  rfl

/-- At `k = 4` the hit count is the class count of the class `1`. -/
theorem nuFour_four_eq_classCount_one {p : ℕ}
    (hp : p ∈ admissibleFourPrimes (4 : ℤ)) :
    nuFour (4 : ℤ) p = classCountFour (4 : ℤ) p 1 := by
  rw [nuFour_eq_resCount237 (4 : ℤ) p, discLogFour_four237 hp]
  rfl

/-- The class-weighted sum collapses to `φ·n_1 − Σ_r n_r`. -/
theorem sum_classCount_mul_ite_sub_one (p : ℕ) [NeZero (ordFour p)] :
    (∑ r : ZMod (ordFour p), (classCountFour (4 : ℤ) p r : ℝ) *
      ((Nat.totient (ordFour p) : ℝ) * (if r = 1 then 1 else 0) - 1)) =
      (Nat.totient (ordFour p) : ℝ) * (classCountFour (4 : ℤ) p 1 : ℝ) -
        ∑ r : ZMod (ordFour p), (classCountFour (4 : ℤ) p r : ℝ) := by
  have hterm : ∀ r : ZMod (ordFour p),
      (classCountFour (4 : ℤ) p r : ℝ) *
        ((Nat.totient (ordFour p) : ℝ) * (if r = 1 then 1 else 0) - 1) =
      (Nat.totient (ordFour p) : ℝ) *
          (if r = 1 then (classCountFour (4 : ℤ) p r : ℝ) else 0) -
        (classCountFour (4 : ℤ) p r : ℝ) := by
    intro r
    by_cases hr : r = 1 <;> simp [hr]; ring
  calc (∑ r : ZMod (ordFour p), (classCountFour (4 : ℤ) p r : ℝ) *
        ((Nat.totient (ordFour p) : ℝ) * (if r = 1 then 1 else 0) - 1))
      = ∑ r : ZMod (ordFour p),
          ((Nat.totient (ordFour p) : ℝ) *
              (if r = 1 then (classCountFour (4 : ℤ) p r : ℝ) else 0) -
            (classCountFour (4 : ℤ) p r : ℝ)) :=
        Finset.sum_congr rfl (fun r _ => hterm r)
    _ = (Nat.totient (ordFour p) : ℝ) *
          (∑ r : ZMod (ordFour p),
            (if r = 1 then (classCountFour (4 : ℤ) p r : ℝ) else 0)) -
        ∑ r : ZMod (ordFour p), (classCountFour (4 : ℤ) p r : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = (Nat.totient (ordFour p) : ℝ) * (classCountFour (4 : ℤ) p 1 : ℝ) -
        ∑ r : ZMod (ordFour p), (classCountFour (4 : ℤ) p r : ℝ) := by
        rw [Finset.sum_ite_eq']
        simp

/-! ## 1. M5.1 -/

/-- **M5.1**: exact class-count form of the per-prime deviation. -/
theorem phi_mul_nu_sub_omega_eq_sum_classCount (p : ℕ)
    (hp : p ∈ admissibleFourPrimes (4 : ℤ)) [NeZero (ordFour p)] :
    (Nat.totient (ordFour p) : ℝ) * (nuFour (4 : ℤ) p : ℝ) -
        (omegaFour (4 : ℤ) p : ℝ) =
      ∑ r : ZMod (ordFour p), (classCountFour (4 : ℤ) p r : ℝ) *
        ((Nat.totient (ordFour p) : ℝ) * (if r = 1 then 1 else 0) - 1) := by
  have hnu : (nuFour (4 : ℤ) p : ℝ) = (classCountFour (4 : ℤ) p 1 : ℝ) := by
    rw [nuFour_four_eq_classCount_one hp]
  have homega : (∑ r : ZMod (ordFour p), (classCountFour (4 : ℤ) p r : ℝ)) =
      (omegaFour (4 : ℤ) p : ℝ) :=
    sum_classCountFour_eq_omega p
  rw [hnu, sum_classCount_mul_ite_sub_one, ← homega]

/-! ## 2. M5.2 -/

set_option linter.style.haveILetI false in
/-- **M5.2**: the pointwise `c = 1` target is the class-count inequality. -/
theorem badSetPointwise_one_iff_classCount :
    BadSetPointwise257 1 ↔
      ∀ᶠ p : ℕ in Filter.atTop, p ∈ admissibleFourPrimes (4 : ℤ) →
        1 ≤ mainTermFour (4 : ℤ) p →
          ∀ [NeZero (ordFour p)],
            (∑ r : ZMod (ordFour p), (classCountFour (4 : ℤ) p r : ℝ)) ≤
              (Nat.totient (ordFour p) : ℝ) * (classCountFour (4 : ℤ) p 1 : ℝ) := by
  unfold BadSetPointwise257
  constructor
  · intro h
    filter_upwards [h] with p hp hpadm hm
    intro hne
    have hφpos : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (ordFour_pos_of_mem_admFour hpadm)
    have hm' : mainTermFour (4 : ℤ) p ≤ (nuFour (4 : ℤ) p : ℝ) := by
      simpa using hp hpadm hm
    have hmul : (Nat.totient (ordFour p) : ℝ) * mainTermFour (4 : ℤ) p =
        (omegaFour (4 : ℤ) p : ℝ) := by
      unfold mainTermFour
      field_simp
    have hkey : (Nat.totient (ordFour p) : ℝ) * (nuFour (4 : ℤ) p : ℝ) -
          (omegaFour (4 : ℤ) p : ℝ) =
        (Nat.totient (ordFour p) : ℝ) * (classCountFour (4 : ℤ) p 1 : ℝ) -
          ∑ r : ZMod (ordFour p), (classCountFour (4 : ℤ) p r : ℝ) := by
      rw [phi_mul_nu_sub_omega_eq_sum_classCount p hpadm,
        sum_classCount_mul_ite_sub_one]
    have hωle : (omegaFour (4 : ℤ) p : ℝ) ≤
        (Nat.totient (ordFour p) : ℝ) * (nuFour (4 : ℤ) p : ℝ) := by
      have hle := mul_le_mul_of_nonneg_left hm' hφpos.le
      rwa [hmul] at hle
    linarith
  · intro h
    filter_upwards [h] with p hp hpadm hm
    letI : NeZero (ordFour p) := ⟨(ordFour_pos_of_mem_admFour hpadm).ne'⟩
    have hφpos : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (ordFour_pos_of_mem_admFour hpadm)
    have h2 : (∑ r : ZMod (ordFour p), (classCountFour (4 : ℤ) p r : ℝ)) ≤
        (Nat.totient (ordFour p) : ℝ) * (classCountFour (4 : ℤ) p 1 : ℝ) :=
      hp hpadm hm
    have hkey : (Nat.totient (ordFour p) : ℝ) * (nuFour (4 : ℤ) p : ℝ) -
          (omegaFour (4 : ℤ) p : ℝ) =
        (Nat.totient (ordFour p) : ℝ) * (classCountFour (4 : ℤ) p 1 : ℝ) -
          ∑ r : ZMod (ordFour p), (classCountFour (4 : ℤ) p r : ℝ) := by
      rw [phi_mul_nu_sub_omega_eq_sum_classCount p hpadm,
        sum_classCount_mul_ite_sub_one]
    have hωle : (omegaFour (4 : ℤ) p : ℝ) ≤
        (Nat.totient (ordFour p) : ℝ) * (nuFour (4 : ℤ) p : ℝ) := by
      linarith
    have hm' : mainTermFour (4 : ℤ) p ≤ (nuFour (4 : ℤ) p : ℝ) := by
      unfold mainTermFour
      rw [div_le_iff₀ hφpos]
      rwa [mul_comm] at hωle
    simpa using hm'

/-! ## 3. M5.3 -/

/-- **M5.3**: a sufficient condition in collision form: if the class of `1` carries
at least the multiplicity of every class, the pointwise comparison holds. -/
theorem mainTerm_le_nuFour_of_classCount {p : ℕ}
    (hp : p ∈ admissibleFourPrimes (4 : ℤ)) [NeZero (ordFour p)]
    (h : ∀ r : ZMod (ordFour p),
      (classCountFour (4 : ℤ) p r : ℝ) ≤ (classCountFour (4 : ℤ) p 1 : ℝ)) :
    mainTermFour (4 : ℤ) p ≤ (nuFour (4 : ℤ) p : ℝ) := by
  have hφpos : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (ordFour_pos_of_mem_admFour hp)
  have hnu : (nuFour (4 : ℤ) p : ℝ) = (classCountFour (4 : ℤ) p 1 : ℝ) := by
    rw [nuFour_four_eq_classCount_one hp]
  have hmain : mainTermFour (4 : ℤ) p =
      (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
        (classCountFour (4 : ℤ) p v : ℝ)) /
        (Nat.totient (ordFour p) : ℝ) := by
    simpa only [classCountFour, resCount237] using
      (mainTermFour_eq_sum_resCount237_div (k := (4 : ℤ)) (p := p))
  have hcard : ((Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v)).card : ℝ) =
      (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast card_filter_isUnit_zmod237 (n := ordFour p)
  have hunit : (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
        (classCountFour (4 : ℤ) p 1 : ℝ)) =
      (classCountFour (4 : ℤ) p 1 : ℝ) * (Nat.totient (ordFour p) : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
  have hbound : (∑ v ∈ Finset.univ.filter (fun v : ZMod (ordFour p) => IsUnit v),
        (classCountFour (4 : ℤ) p v : ℝ)) ≤
      (classCountFour (4 : ℤ) p 1 : ℝ) * (Nat.totient (ordFour p) : ℝ) := by
    refine (Finset.sum_le_sum (fun v _ => h v)).trans (le_of_eq hunit)
  rw [hmain, hnu, div_le_iff₀ hφpos]
  exact hbound

end ProofGen.Erdos479
