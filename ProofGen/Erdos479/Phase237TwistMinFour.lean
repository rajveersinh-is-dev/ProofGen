module

public import ProofGen.Erdos479.Phase237TwistNormalForm
public import ProofGen.Erdos479.Phase237OrbitWithin

/-!
# Erdős Problem 479: Phase 237 (sub-file) — exact twist-class minimum for the `a = 4` half

## What this file does

`Phase237TwistNormalForm` proved, for the full Kummer statistic over `μ_{2ℓ}`
(`m = 2ℓ`), that the minimum of `χ²` over the twist class is exactly
`orbit + withinRemainder`: some admissible per-prime unit twist attains
`orbitWeighted237 + withinRemainder237`, and every admissible twist is at least
that large.  This file ports that matching argument to the `a = 4` half over
`μ_ℓ` (`m = ℓ`), where the statistic is `chiRepFour225`, i.e. the centred sum
`∑_{v∈μ_ℓ}(N_v − N/ℓ)²` (Phase 226's `chiSqMuL226`).

Main statements:

* `withinRemainderFour237_le237`: the integer defect over `μ_ℓ` is at most
  `ℓ/4` (since `∑_{d∣ℓ} φ(d)/4 = ℓ/4`).
* `withinRemainderFour237_le_withinOrbitFour237`: the defect is a lower bound
  for the within-orbit part.
* `exists_twist_chiRepFour225_eq_orbitFour_add_withinFour237`: some admissible
  per-prime unit twist attains `orbitWeightedFour237 + withinRemainderFour237`.
* `orbit_add_withinRemainder_le_chiSqMuL226_twist237`: every admissible twist
  is at least that large.
* `isLeast_twistClassFour237`: the value is the exact minimum (`IsLeast`) of the
  statistic over the twist class.

## Deviation from the plan

The planned statement twists `chiRepFour225` itself, but `chiRepFour225` has
signature `(X ℓ k)` and no family parameter, so it cannot be twisted.  The twist
statement is therefore made for its general-family form `chiSqMuL226`
(`chiRepFour225_eq_fourMuL226` identifies the two at the canonical family
`powResidueVal169`).  Everything else is the plan's port `m = 2ℓ → m = ℓ` of
`Phase237TwistNormalForm` §7 (the matching machinery), with the class finsets
taken over `μ_ℓ` and the unit exponent chosen coprime to `2ℓ`.

## Honesty notes

All statements are finite algebra/group theory, fully proved.  No growth,
boundedness or equidistribution statement is claimed; `OrbitFourLogFive237`
remains an open named hypothesis and Erdős 479 is **OPEN**: no infinitude of
any `A(k)` is proved.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

set_option linter.style.haveILetI false

set_option linter.unusedVariables false

/-! ## 1. The `a = 4` natural orbit count and the remainder term over `μ_ℓ` -/

/-- **Natural orbit count of a family `z` over `μ_ℓ`:** the number of AP primes
whose value has order `d`, written as the sum of the fibre sizes over the
order-`d` class (the `m = ℓ` analogue of `orbitCountNat237`). -/
noncomputable def orbitCountNatFourZ237 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (E : Finset ℕ)
    (d : ℕ) : ℕ :=
  ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
    ((apFinset169 X ℓ E).filter fun p => z p ℓ (4 : ℤ) = v).card

/-- **Natural orbit count of the `a = 4` values over `μ_ℓ`** (the `μ_ℓ`
analogue of `orbitCountNat237`, at `z = powResidueVal169`, `a = 4`,
`E = E4' ℓ k`). -/
noncomputable def orbitCountNatFour237 (X ℓ : ℕ) (k : ℤ) (d : ℕ) : ℕ :=
  orbitCountNatFourZ237 powResidueVal169 X ℓ (E4' ℓ k) d

/-- `orbitCountFour237` is the cast of the natural orbit count. -/
theorem orbitCountFour237_eq_orbitCountNatFour237 (X ℓ : ℕ) (k : ℤ) (d : ℕ) :
    orbitCountFour237 X ℓ k d = (orbitCountNatFour237 X ℓ k d : ℝ) := by
  unfold orbitCountFour237 orbitCountNatFour237 orbitCountNatFourZ237 residueCount221
  push_cast
  rfl

/-- **The remainder term of the twist normal form over `μ_ℓ`:** the sum over the
order classes `d ∣ ℓ` of the largest integer defect
`(O_d % φ_d)(φ_d − O_d % φ_d)/φ_d`. -/
noncomputable def withinRemainderFour237 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ∑ d ∈ ℓ.divisors,
    (((orbitCountNatFour237 X ℓ k d) % Nat.totient d) *
        (Nat.totient d - orbitCountNatFour237 X ℓ k d % Nat.totient d) : ℕ) /
      (Nat.totient d : ℝ)

/-- **The integer defect per order class over `μ_ℓ`:** inside an order class the
centred squares exceed `(O_d % φ_d)(φ_d − O_d % φ_d)/φ_d` because the class
counts are integers. -/
theorem class_remainder_le_withinSumFour237 {X ℓ : ℕ} {k : ℤ} (hℓ : 0 < ℓ)
    {d : ℕ} (hd : d ∈ ℓ.divisors) :
    ((((orbitCountNatFour237 X ℓ k d) % Nat.totient d) *
        (Nat.totient d - orbitCountNatFour237 X ℓ k d % Nat.totient d) : ℕ) : ℝ) /
        Nat.totient d ≤
      ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
        (residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v -
          orbitCountFour237 X ℓ k d / (Nat.totient d : ℝ)) ^ 2 := by
  have hm : ℓ ≠ 0 := hℓ.ne'
  have hdpos : 0 < d :=
    Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hℓ
  have hφpos : 0 < Nat.totient d := Nat.totient_pos.mpr hdpos
  have hcard : ((rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d)).card =
      Nat.totient d := card_filter_orderOf237 hm hd
  have h := int_remainder_le_sum_sq_sub_finset237
    (s := (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d))
    (N := fun v =>
      ((apFinset169 X ℓ (E4' ℓ k)).filter fun p => powResidueVal169 p ℓ (4 : ℤ) = v).card)
    (by rw [hcard]; exact hφpos)
  have hsumN : ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
      ((apFinset169 X ℓ (E4' ℓ k)).filter fun p => powResidueVal169 p ℓ (4 : ℤ) = v).card =
      orbitCountNatFour237 X ℓ k d := rfl
  rw [hcard, hsumN] at h
  have hcast : ((orbitCountNatFour237 X ℓ k d : ℕ) : ℝ) = orbitCountFour237 X ℓ k d :=
    (orbitCountFour237_eq_orbitCountNatFour237 X ℓ k d).symm
  rw [hcast] at h
  have hR : ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
      (residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v -
        orbitCountFour237 X ℓ k d / (Nat.totient d : ℝ)) ^ 2 =
      ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
      ((((apFinset169 X ℓ (E4' ℓ k)).filter fun p =>
          powResidueVal169 p ℓ (4 : ℤ) = v).card : ℝ) -
        orbitCountFour237 X ℓ k d / (Nat.totient d : ℝ)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro v _
    rfl
  rw [hR]
  exact h

/-- **The within part is at least the integer remainder over `μ_ℓ`:**
`withinRemainderFour237 ≤ withinOrbitFour237`. -/
theorem withinRemainderFour237_le_withinOrbitFour237 {X ℓ : ℕ} {k : ℤ} (hℓ : 0 < ℓ) :
    withinRemainderFour237 X ℓ k ≤ withinOrbitFour237 X ℓ k := by
  unfold withinRemainderFour237 withinOrbitFour237
  apply Finset.sum_le_sum
  intro d hd
  exact class_remainder_le_withinSumFour237 hℓ hd

/-- **The remainder term is at most `ℓ/4`:** summing the class defects
`(O_d % φ_d)(φ_d − O_d % φ_d)/φ_d ≤ φ_d/4` over `d ∣ ℓ` and using
`∑_{d ∣ ℓ} φ(d) = ℓ`. -/
theorem withinRemainderFour237_le237 {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) :
    withinRemainderFour237 X ℓ k ≤ (ℓ : ℝ) / 4 := by
  have hm : ℓ ≠ 0 := hℓp.pos.ne'
  have hsum : ∑ d ∈ ℓ.divisors, (Nat.totient d : ℝ) = ((ℓ : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, Nat.sum_totient]
  unfold withinRemainderFour237
  calc ∑ d ∈ ℓ.divisors,
        (((orbitCountNatFour237 X ℓ k d % Nat.totient d) *
          (Nat.totient d - orbitCountNatFour237 X ℓ k d % Nat.totient d) : ℕ) : ℝ) /
          (Nat.totient d : ℝ)
      ≤ ∑ d ∈ ℓ.divisors, (Nat.totient d : ℝ) / 4 := by
        apply Finset.sum_le_sum
        intro d hd
        have hdpos : 0 < Nat.totient d :=
          Nat.totient_pos.mpr
            (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hℓp.pos)
        have hφR : (0 : ℝ) < Nat.totient d := by exact_mod_cast hdpos
        have hrle : orbitCountNatFour237 X ℓ k d % Nat.totient d ≤ Nat.totient d :=
          (Nat.mod_lt _ hdpos).le
        have h := remainder_mul_le_sq_div_four237 (Nat.totient d)
          (orbitCountNatFour237 X ℓ k d % Nat.totient d) hrle
        rw [div_le_iff₀ hφR]
        calc (((orbitCountNatFour237 X ℓ k d % Nat.totient d) *
              (Nat.totient d - orbitCountNatFour237 X ℓ k d % Nat.totient d) : ℕ) : ℝ)
            ≤ (Nat.totient d : ℝ) ^ 2 / 4 := h
          _ = (Nat.totient d : ℝ) / 4 * Nat.totient d := by ring
    _ = (ℓ : ℝ) / 4 := by
        rw [← Finset.sum_div, hsum]

/-! ## 2. The twist matching over `μ_ℓ` (port of `Phase237TwistNormalForm` §7) -/

section TwistMatchingFour237

variable {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {E : Finset ℕ}

/-- The order-`d` class of `μ_ℓ` (one orbit of the unit action). -/
noncomputable def classFinsetFour237 (ℓ d : ℕ) : Finset ℂ :=
  (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d)

/-- The primes of the AP finset whose `a = 4` Kummer value has order `d`. -/
noncomputable def primeClassFour237 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (E : Finset ℕ)
    (d : ℕ) : Finset ℕ :=
  (apFinset169 X ℓ E).filter (fun p => orderOf (z p ℓ (4 : ℤ)) = d)

theorem mem_classFinsetFour237 {ℓ d : ℕ} {v : ℂ} :
    v ∈ classFinsetFour237 ℓ d ↔ v ∈ rootsOfUnityFinset221 ℓ ∧ orderOf v = d :=
  Finset.mem_filter

theorem mem_primeClassFour237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {E : Finset ℕ} {d p : ℕ} :
    p ∈ primeClassFour237 z X ℓ E d ↔
      p ∈ apFinset169 X ℓ E ∧ orderOf (z p ℓ (4 : ℤ)) = d :=
  Finset.mem_filter

theorem classFinsetFour237_pow_eq_one237 {ℓ d : ℕ} {v : ℂ}
    (hv : v ∈ classFinsetFour237 ℓ d) : v ^ ℓ = 1 :=
  pow_eq_one_of_mem_rootsOfUnityFinset221 (mem_classFinsetFour237.mp hv).1

theorem orderOf_coe_classFinsetFour237 {ℓ d : ℕ} (v : classFinsetFour237 ℓ d) :
    orderOf (v : ℂ) = d :=
  (mem_classFinsetFour237.mp v.2).2

/-- The order-`d` class of `μ_ℓ` has `φ(d)` elements. -/
theorem card_classFinsetFour237 {ℓ d : ℕ} (hℓ : 0 < ℓ) (hd : d ∈ ℓ.divisors) :
    (classFinsetFour237 ℓ d).card = Nat.totient d :=
  card_filter_orderOf237 hℓ.ne' hd

/-- Distinct order classes of primes are disjoint. -/
theorem primeClassFour237_disjoint237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {E : Finset ℕ}
    {d d' p : ℕ} (h : p ∈ primeClassFour237 z X ℓ E d)
    (h' : p ∈ primeClassFour237 z X ℓ E d') : d = d' := by
  rw [← (mem_primeClassFour237.mp h).2, ← (mem_primeClassFour237.mp h').2]

theorem orderOf_mem_divisorsFour237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {E : Finset ℕ}
    (hℓ : 0 < ℓ) (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1)
    {p : ℕ} (hp : p ∈ apFinset169 X ℓ E) :
    orderOf (z p ℓ (4 : ℤ)) ∈ ℓ.divisors :=
  Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one (hz p hp), hℓ.ne'⟩

/-- The natural orbit count is the cardinality of the prime class. -/
theorem primeClassFour237_card237 {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {E : Finset ℕ}
    (hℓ : 0 < ℓ) (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1) (d : ℕ) :
    (primeClassFour237 z X ℓ E d).card = orbitCountNatFourZ237 z X ℓ E d := by
  have hmaps : ∀ p ∈ primeClassFour237 z X ℓ E d,
      z p ℓ (4 : ℤ) ∈ classFinsetFour237 ℓ d := by
    intro p hp
    obtain ⟨hpAP, hpd⟩ := mem_primeClassFour237.mp hp
    exact mem_classFinsetFour237.mpr
      ⟨mem_rootsOfUnityFinset221 hℓ.ne' (hz p hpAP), hpd⟩
  have hfib : ∀ v ∈ classFinsetFour237 ℓ d,
      ((primeClassFour237 z X ℓ E d).filter (fun p => z p ℓ (4 : ℤ) = v)).card =
        ((apFinset169 X ℓ E).filter (fun p => z p ℓ (4 : ℤ) = v)).card := by
    intro v hv
    congr 1
    rw [primeClassFour237, Finset.filter_filter]
    apply Finset.filter_congr
    intro p hp
    constructor
    · exact fun h => h.2
    · intro hpv
      exact ⟨by rw [hpv, (mem_classFinsetFour237.mp hv).2], hpv⟩
  rw [orbitCountNatFourZ237, Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl (fun v hv => hfib v hv)

/-- The order-`d` class of `μ_ℓ`, enumerated by `Fin (φ d)`. -/
noncomputable def classEquivFour237 (hℓ : 0 < ℓ) {d : ℕ} (hd : d ∈ ℓ.divisors) :
    classFinsetFour237 ℓ d ≃ Fin (Nat.totient d) :=
  Finset.equivFinOfCardEq (card_classFinsetFour237 hℓ hd)

/-- The primes of class `d`, enumerated by `Fin (O_d)`. -/
noncomputable def primeEquivFour237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1) (d : ℕ) :
    primeClassFour237 z X ℓ E d ≃ Fin (orbitCountNatFourZ237 z X ℓ E d) :=
  Finset.equivFinOfCardEq (primeClassFour237_card237 hℓ hz d)

/-- The balanced slot assigned to a prime of class `d`: the slot
`index(p) % φ(d)`. -/
noncomputable def classTargetFour237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1) {d : ℕ}
    (hd : d ∈ ℓ.divisors) (p : ℕ) (hp : p ∈ primeClassFour237 z X ℓ E d) :
    classFinsetFour237 ℓ d :=
  (classEquivFour237 hℓ hd).symm
    ⟨(primeEquivFour237 hℓ hz d ⟨p, hp⟩).val % Nat.totient d,
      Nat.mod_lt _ (Nat.totient_pos.mpr
        (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hℓ))⟩

/-- **The slot of a prime, read through the enumerations:** the target slot of
`p` is the `j`-slot iff `index(p) % φ(d) = j`. -/
theorem classTargetFour237_eq_iff (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1)
    {d : ℕ} (hd : d ∈ ℓ.divisors) {p : ℕ} (hp : p ∈ primeClassFour237 z X ℓ E d)
    (v : classFinsetFour237 ℓ d) :
    (classTargetFour237 hℓ hz hd p hp : ℂ) = (v : ℂ) ↔
      (primeEquivFour237 hℓ hz d ⟨p, hp⟩).val % Nat.totient d =
        (classEquivFour237 hℓ hd v).val := by
  rw [← Subtype.ext_iff]
  unfold classTargetFour237
  rw [Equiv.symm_apply_eq]
  exact Fin.ext_iff

/-- **The balanced target of a prime (global form):** the sum over the order
classes of the class target, with the classes' disjointness making exactly one
term survive.  Junk (`0`) outside the AP finset. -/
noncomputable def targetFour237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1) (p : ℕ) : ℂ :=
  ∑ x ∈ ℓ.divisors.attach,
    if hp : p ∈ primeClassFour237 z X ℓ E x.1 then
      ((classTargetFour237 hℓ hz x.2 p hp : classFinsetFour237 ℓ x.1) : ℂ)
    else 0

/-- **The global target is the class target of the prime's own class.** -/
theorem targetFour237_eq_classTargetFour237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1)
    {d : ℕ} (hd : d ∈ ℓ.divisors) {p : ℕ} (hp : p ∈ primeClassFour237 z X ℓ E d) :
    targetFour237 hℓ hz p = (classTargetFour237 hℓ hz hd p hp : ℂ) := by
  unfold targetFour237
  rw [Finset.sum_eq_single (a := ⟨d, hd⟩)]
  · rw [dif_pos hp]
  · intro x _ hx
    rw [dif_neg]
    intro hmem
    exact hx (Subtype.ext (primeClassFour237_disjoint237 hmem hp))
  · intro h
    exact absurd (Finset.mem_attach _ _) h

/-- **The target keeps the order:** `orderOf (target p) = orderOf (z p)`. -/
theorem orderOf_targetFour237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1) {p : ℕ}
    (hp : p ∈ apFinset169 X ℓ E) :
    orderOf (targetFour237 hℓ hz p) = orderOf (z p ℓ (4 : ℤ)) := by
  have hd := orderOf_mem_divisorsFour237 hℓ hz hp
  have hmem : p ∈ primeClassFour237 z X ℓ E (orderOf (z p ℓ (4 : ℤ))) :=
    mem_primeClassFour237.mpr ⟨hp, rfl⟩
  rw [targetFour237_eq_classTargetFour237 hℓ hz hd hmem]
  exact orderOf_coe_classFinsetFour237 _

/-- **The target is a root of unity:** `target p ^ ℓ = 1` on the AP finset. -/
theorem targetFour237_pow_eq_one237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1) {p : ℕ}
    (hp : p ∈ apFinset169 X ℓ E) : targetFour237 hℓ hz p ^ ℓ = 1 := by
  have hd := orderOf_mem_divisorsFour237 hℓ hz hp
  have hmem : p ∈ primeClassFour237 z X ℓ E (orderOf (z p ℓ (4 : ℤ))) :=
    mem_primeClassFour237.mpr ⟨hp, rfl⟩
  rw [targetFour237_eq_classTargetFour237 hℓ hz hd hmem]
  exact classFinsetFour237_pow_eq_one237 (classTargetFour237 hℓ hz hd p hmem).2

/-- **A unit exponent realising the target:** for `p` in the AP finset there is
`w` coprime to `2ℓ` with `z p ^ w = target p`. -/
theorem exists_twistUnitFour237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1) {p : ℕ}
    (hp : p ∈ apFinset169 X ℓ E) :
    ∃ w : ℕ, Nat.Coprime w (2 * ℓ) ∧ (z p ℓ (4 : ℤ)) ^ w = targetFour237 hℓ hz p :=
  exists_unit_pow_eq_of_orderOf_eq237 (m := 2 * ℓ) (by omega)
    (by rw [mul_comm 2 ℓ, pow_mul, hz p hp, one_pow])
    (by rw [mul_comm 2 ℓ, pow_mul, targetFour237_pow_eq_one237 hℓ hz hp, one_pow])
    (orderOf_targetFour237 hℓ hz hp).symm

/-- The chosen unit exponent of `p` (from `exists_twistUnitFour237`). -/
noncomputable def twistUnitFour237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1) (p : ℕ)
    (hp : p ∈ apFinset169 X ℓ E) : ℕ :=
  Classical.choose (exists_twistUnitFour237 hℓ hz hp)

/-- The twist exponent of `p` (junk `1` outside the AP finset). -/
noncomputable def twistUFour237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1) (p : ℕ) : ℕ :=
  if hp : p ∈ apFinset169 X ℓ E then twistUnitFour237 hℓ hz p hp else 1

theorem coprime_twistUFour237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1) (p : ℕ) :
    Nat.Coprime (twistUFour237 hℓ hz p) (2 * ℓ) := by
  unfold twistUFour237
  split
  · exact (Classical.choose_spec (exists_twistUnitFour237 hℓ hz ‹p ∈ apFinset169 X ℓ E›)).1
  · exact Nat.coprime_one_left _

theorem twistUFour237_pow_eq_targetFour237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1) {p : ℕ}
    (hp : p ∈ apFinset169 X ℓ E) :
    z p ℓ (4 : ℤ) ^ twistUFour237 hℓ hz p = targetFour237 hℓ hz p := by
  unfold twistUFour237
  rw [dif_pos hp]
  exact (Classical.choose_spec (exists_twistUnitFour237 hℓ hz hp)).2

/-- **The twisted class count is the target fibre:** the twist
`p ↦ z p ^ u p` sends `p` to `target p`, so the class counts of the twisted
family are the fiber sizes of the target assignment. -/
theorem residueCount_twist_eq_targetFour237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1) (v : ℂ) :
    residueCount221 (twistZ220 z (fun p _ _ => twistUFour237 hℓ hz p)) X ℓ (4 : ℤ) E v =
      (((apFinset169 X ℓ E).filter (fun p => targetFour237 hℓ hz p = v)).card : ℝ) := by
  unfold residueCount221
  have hfilter : (apFinset169 X ℓ E).filter
        (fun p => twistZ220 z (fun p _ _ => twistUFour237 hℓ hz p) p ℓ (4 : ℤ) = v) =
      (apFinset169 X ℓ E).filter (fun p => targetFour237 hℓ hz p = v) := by
    apply Finset.filter_congr
    intro p hp
    rw [show twistZ220 z (fun p _ _ => twistUFour237 hℓ hz p) p ℓ (4 : ℤ) =
      (z p ℓ (4 : ℤ)) ^ twistUFour237 hℓ hz p from rfl,
      twistUFour237_pow_eq_targetFour237 hℓ hz hp]
  rw [hfilter]

/-- **The target fibre count is balanced:** for `v` in class `d`, the number of
primes of the AP finset with target `v` is `O_d/φ(d)` or one more for the first
`O_d % φ(d)` slots. -/
theorem card_filter_targetFour237 (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ (4 : ℤ)) ^ ℓ = 1)
    {d : ℕ} (hd : d ∈ ℓ.divisors) (v : classFinsetFour237 ℓ d) :
    ((apFinset169 X ℓ E).filter (fun p => targetFour237 hℓ hz p = (v : ℂ))).card =
      orbitCountNatFourZ237 z X ℓ E d / Nat.totient d +
        if (classEquivFour237 hℓ hd v).val < orbitCountNatFourZ237 z X ℓ E d % Nat.totient d
          then 1 else 0 := by
  have hAP : (apFinset169 X ℓ E).filter (fun p => targetFour237 hℓ hz p = (v : ℂ)) =
      (primeClassFour237 z X ℓ E d).filter (fun p => targetFour237 hℓ hz p = (v : ℂ)) := by
    rw [primeClassFour237, Finset.filter_filter]
    apply Finset.filter_congr
    intro p hp
    constructor
    · intro h
      refine ⟨?_, h⟩
      have h1 := (orderOf_targetFour237 hℓ hz hp).symm
      rw [h, orderOf_coe_classFinsetFour237 v] at h1
      exact h1
    · intro h
      exact h.2
  rw [hAP]
  have hφ : 0 < Nat.totient d :=
    Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hℓ)
  have heqv : ((primeClassFour237 z X ℓ E d).filter
        (fun p => targetFour237 hℓ hz p = (v : ℂ))).card =
      ((Finset.univ : Finset (Fin (orbitCountNatFourZ237 z X ℓ E d))).filter
        (fun i => i.val % Nat.totient d = (classEquivFour237 hℓ hd v).val)).card := by
    refine card_filter_equiv237 (primeEquivFour237 hℓ hz d) _ _ ?_
    intro x
    rw [targetFour237_eq_classTargetFour237 hℓ hz hd x.2]
    exact classTargetFour237_eq_iff hℓ hz hd x.2 v
  rw [heqv]
  exact card_filter_fin_mod237 hφ (classEquivFour237 hℓ hd v)

end TwistMatchingFour237

/-! ## 3. The exact minimum over the twist class for `a = 4` -/

/-- **The `a = 4` decomposition of a twisted statistic:** `chiSqMuL226` of any
per-prime twist splits into the within-orbit part (centred inside the order
classes of `μ_ℓ`) and the orbit part. -/
theorem chiSqMuL226_twist_eq_within_add_orbit237 {X ℓ : ℕ} {k : ℤ} {u : ℕ → ℕ}
    (hℓ : 0 < ℓ) :
    chiSqMuL226 (twistZ220 powResidueVal169 (fun p _ _ => u p))
        X ℓ (4 : ℤ) (E4' ℓ k) =
      (∑ d ∈ ℓ.divisors,
        ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
          (residueCount221 (twistZ220 powResidueVal169
              (fun p _ _ => u p)) X ℓ (4 : ℤ) (E4' ℓ k) v -
            (∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
              residueCount221 (twistZ220 powResidueVal169
                (fun p _ _ => u p)) X ℓ (4 : ℤ) (E4' ℓ k) v) /
              (Nat.totient d : ℝ)) ^ 2) +
        (∑ d ∈ ℓ.divisors,
          (1 / (Nat.totient d : ℝ)) *
            ((∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
              residueCount221 (twistZ220 powResidueVal169
                (fun p _ _ => u p)) X ℓ (4 : ℤ) (E4' ℓ k) v) -
              (Nat.totient d : ℝ) * ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) ^ 2) := by
  unfold chiSqMuL226
  exact sum_centered_eq_within_add_orbit237 (m := ℓ) hℓ.ne'
    (s := rootsOfUnityFinset221 ℓ)
    (f := fun v => residueCount221 (twistZ220 powResidueVal169
      (fun p _ _ => u p)) X ℓ (4 : ℤ) (E4' ℓ k) v)
    (N := ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ))
    (fun v hv => pow_eq_one_of_mem_rootsOfUnityFinset221 hv)
    (fun d hd => by rw [card_filter_orderOf237 hℓ.ne' hd])

/-- **The orbit count of any admissible twist is the `a = 4` orbit count**
(over `μ_ℓ`): each value keeps its order under a unit power. -/
theorem sum_class_twist_eq237 {X ℓ : ℕ} {k : ℤ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k), (powResidueVal169 p ℓ (4 : ℤ)) ^ ℓ = 1)
    {u : ℕ → ℕ} (hu : ∀ p, Nat.Coprime (u p) (2 * ℓ)) (d : ℕ) :
    ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
      residueCount221 (twistZ220 powResidueVal169
        (fun p _ _ => u p)) X ℓ (4 : ℤ) (E4' ℓ k) v = orbitCountFour237 X ℓ k d := by
  have hz' : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k),
      (twistZ220 powResidueVal169 (fun p _ _ => u p)
        p ℓ (4 : ℤ)) ^ ℓ = 1 := by
    intro p hp
    change ((powResidueVal169 p ℓ (4 : ℤ)) ^ (u p)) ^ ℓ = 1
    rw [← pow_mul, mul_comm (u p) ℓ, pow_mul, hz p hp, one_pow]
  have h1 := sum_filter_residueCount237 (m := ℓ) hℓ.ne' hz'
    (fun v => orderOf v = d) (fun a => instDecidableEqNat (orderOf a) d)
  have h2 : (∑ p ∈ apFinset169 X ℓ (E4' ℓ k),
        if orderOf (twistZ220 powResidueVal169
          (fun p _ _ => u p) p ℓ (4 : ℤ)) = d then (1 : ℝ) else 0) =
      ∑ p ∈ apFinset169 X ℓ (E4' ℓ k),
        if orderOf (powResidueVal169 p ℓ (4 : ℤ)) = d then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro p hp
    have hord : orderOf (twistZ220 powResidueVal169
          (fun p _ _ => u p) p ℓ (4 : ℤ)) = orderOf (powResidueVal169 p ℓ (4 : ℤ)) :=
      orderOf_pow_unit235 ((hu p).coprime_dvd_right (dvd_mul_left ℓ 2)) (hz p hp)
    by_cases hc : orderOf (powResidueVal169 p ℓ (4 : ℤ)) = d
    · rw [ite_eq_left hc, ite_eq_left (hord.trans hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (hord.symm.trans h'))]
  have h3 : (∑ p ∈ apFinset169 X ℓ (E4' ℓ k),
        if orderOf (powResidueVal169 p ℓ (4 : ℤ)) = d then (1 : ℝ) else 0) =
      orbitCountFour237 X ℓ k d := by
    have h4 : (∑ p ∈ apFinset169 X ℓ (E4' ℓ k),
          if orderOf (powResidueVal169 p ℓ (4 : ℤ)) = d then (1 : ℝ) else 0) =
        ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
          residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v :=
      (sum_filter_residueCount237 (m := ℓ) hℓ.ne' hz
        (fun v => orderOf v = d) (fun a => instDecidableEqNat (orderOf a) d)).symm
    rw [h4]
    rfl
  exact h1.trans (h2.trans h3)

/-- Natural-number form of `sum_class_twist_eq237`. -/
theorem sum_class_twist_eq_nat237 {X ℓ : ℕ} {k : ℤ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k), (powResidueVal169 p ℓ (4 : ℤ)) ^ ℓ = 1)
    {u : ℕ → ℕ} (hu : ∀ p, Nat.Coprime (u p) (2 * ℓ)) (d : ℕ) :
    ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
      ((apFinset169 X ℓ (E4' ℓ k)).filter fun p =>
        twistZ220 powResidueVal169 (fun p _ _ => u p)
          p ℓ (4 : ℤ) = v).card =
      orbitCountNatFour237 X ℓ k d := by
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_sum]
  exact (sum_class_twist_eq237 hℓ hz hu d).trans
    (orbitCountFour237_eq_orbitCountNatFour237 X ℓ k d)

/-- **The orbit part is twist-invariant over `μ_ℓ`.** -/
theorem orbitWeighted_twist_eq237 {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ)
    {u : ℕ → ℕ} (hu : ∀ p, Nat.Coprime (u p) (2 * ℓ)) :
    (∑ d ∈ ℓ.divisors,
      (1 / (Nat.totient d : ℝ)) *
        ((∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
          residueCount221 (twistZ220 powResidueVal169
            (fun p _ _ => u p)) X ℓ (4 : ℤ) (E4' ℓ k) v) -
          (Nat.totient d : ℝ) * ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) ^ 2) =
      orbitWeightedFour237 X ℓ k := by
  have hℓ : 0 < ℓ := hℓp.pos
  have hz : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k), (powResidueVal169 p ℓ (4 : ℤ)) ^ ℓ = 1 :=
    fun p hp => powResidueVal169_four_pow_ell223 hℓp hp
  unfold orbitWeightedFour237
  apply Finset.sum_congr rfl
  intro d hd
  rw [sum_class_twist_eq237 hℓ hz hu d, orbitCountFour237_eq_orbitCountNatFour237]

/-- **The within-orbit part of the balanced twist is the integer remainder:**
the twist `p ↦ z p ^ u p` sending every prime to its class target gives fibre
counts `O_d/φ(d)` or one more for the first `O_d % φ(d)` slots, whose centred
square sum is `(O_d % φ_d)(φ_d − O_d % φ_d)/φ_d`. -/
theorem withinOrbit_twist_eq_remainderFour237 {X ℓ : ℕ} {k : ℤ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k), (powResidueVal169 p ℓ (4 : ℤ)) ^ ℓ = 1) :
    (∑ d ∈ ℓ.divisors,
      ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
        (residueCount221 (twistZ220 powResidueVal169
            (fun p _ _ => twistUFour237 hℓ hz p)) X ℓ (4 : ℤ) (E4' ℓ k) v -
          (∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
            residueCount221 (twistZ220 powResidueVal169
              (fun p _ _ => twistUFour237 hℓ hz p)) X ℓ (4 : ℤ) (E4' ℓ k) v) /
            (Nat.totient d : ℝ)) ^ 2) =
      withinRemainderFour237 X ℓ k := by
  unfold withinRemainderFour237
  apply Finset.sum_congr rfl
  intro d hd
  have hφ : 0 < Nat.totient d :=
    Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hℓ)
  have hO : (∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
      residueCount221 (twistZ220 powResidueVal169
        (fun p _ _ => twistUFour237 hℓ hz p)) X ℓ (4 : ℤ) (E4' ℓ k) v) =
      (orbitCountNatFour237 X ℓ k d : ℝ) := by
    rw [sum_class_twist_eq237 hℓ hz (fun p => coprime_twistUFour237 hℓ hz p) d,
      orbitCountFour237_eq_orbitCountNatFour237]
  calc ∑ v ∈ classFinsetFour237 ℓ d,
        (residueCount221 (twistZ220 powResidueVal169
            (fun p _ _ => twistUFour237 hℓ hz p)) X ℓ (4 : ℤ) (E4' ℓ k) v -
          (∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
            residueCount221 (twistZ220 powResidueVal169
              (fun p _ _ => twistUFour237 hℓ hz p)) X ℓ (4 : ℤ) (E4' ℓ k) v) /
            (Nat.totient d : ℝ)) ^ 2
      = ∑ v : classFinsetFour237 ℓ d,
          (((((apFinset169 X ℓ (E4' ℓ k)).filter
            (fun p => targetFour237 hℓ hz p = (v : ℂ))).card : ℕ) : ℝ) -
            (orbitCountNatFour237 X ℓ k d : ℝ) / (Nat.totient d : ℝ)) ^ 2 := by
        rw [← Finset.sum_coe_sort]
        apply Finset.sum_congr rfl
        intro v _
        rw [residueCount_twist_eq_targetFour237
          (z := powResidueVal169) (X := X) (ℓ := ℓ) (E := E4' ℓ k)
          hℓ hz (v : ℂ), hO]
    _ = ∑ v : classFinsetFour237 ℓ d,
          (((orbitCountNatFour237 X ℓ k d / Nat.totient d +
              (if (classEquivFour237 hℓ hd v).val <
                orbitCountNatFour237 X ℓ k d % Nat.totient d then 1 else 0) : ℕ) : ℝ) -
            (orbitCountNatFour237 X ℓ k d : ℝ) / (Nat.totient d : ℝ)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro v _
        rw [card_filter_targetFour237 hℓ hz hd v]
        rfl
    _ = ∑ j : Fin (Nat.totient d),
          (((orbitCountNatFour237 X ℓ k d / Nat.totient d +
              if j.val < orbitCountNatFour237 X ℓ k d % Nat.totient d then 1 else 0 : ℕ) : ℝ) -
            (orbitCountNatFour237 X ℓ k d : ℝ) / (Nat.totient d : ℝ)) ^ 2 :=
        Fintype.sum_equiv (classEquivFour237 hℓ hd) _ _ (fun v => rfl)
    _ = (((orbitCountNatFour237 X ℓ k d) % Nat.totient d) *
          (Nat.totient d - orbitCountNatFour237 X ℓ k d % Nat.totient d) : ℕ) /
          (Nat.totient d : ℝ) := sum_sq_balanced237 hφ _

/-- **Attainment of the twist-class minimum for `a = 4`:** some admissible
per-prime unit twist makes the `a = 4` statistic equal to
`orbitWeightedFour237 + withinRemainderFour237`. -/
theorem exists_twist_chiRepFour225_eq_orbitFour_add_withinFour237 {X ℓ : ℕ}
    (hℓp : ℓ.Prime) (k : ℤ) :
    ∃ u : ℕ → ℕ, (∀ p, Nat.Coprime (u p) (2 * ℓ)) ∧
      chiSqMuL226 (twistZ220 powResidueVal169 (fun p _ _ => u p))
          X ℓ (4 : ℤ) (E4' ℓ k) =
        orbitWeightedFour237 X ℓ k + withinRemainderFour237 X ℓ k := by
  have hℓ : 0 < ℓ := hℓp.pos
  have hz : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k), (powResidueVal169 p ℓ (4 : ℤ)) ^ ℓ = 1 :=
    fun p hp => powResidueVal169_four_pow_ell223 hℓp hp
  refine ⟨twistUFour237 hℓ hz, coprime_twistUFour237 hℓ hz, ?_⟩
  rw [chiSqMuL226_twist_eq_within_add_orbit237 hℓ,
    withinOrbit_twist_eq_remainderFour237 (X := X) (k := k) hℓ hz,
    orbitWeighted_twist_eq237 (X := X) hℓp k (fun p => coprime_twistUFour237 hℓ hz p)]
  exact add_comm _ _

/-- **The orbit part plus the integer defect is a lower bound for every
admissible twist:** `orbit + withinRemainder ≤ χ²(twist)`. -/
theorem orbit_add_withinRemainder_le_chiSqMuL226_twist237 {X ℓ : ℕ} (hℓp : ℓ.Prime)
    (k : ℤ) {u : ℕ → ℕ} (hu : ∀ p, Nat.Coprime (u p) (2 * ℓ)) :
    orbitWeightedFour237 X ℓ k + withinRemainderFour237 X ℓ k ≤
      chiSqMuL226 (twistZ220 powResidueVal169 (fun p _ _ => u p))
        X ℓ (4 : ℤ) (E4' ℓ k) := by
  have hℓ : 0 < ℓ := hℓp.pos
  have hz : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k), (powResidueVal169 p ℓ (4 : ℤ)) ^ ℓ = 1 :=
    fun p hp => powResidueVal169_four_pow_ell223 hℓp hp
  rw [chiSqMuL226_twist_eq_within_add_orbit237 (u := u) hℓ]
  have horbit := orbitWeighted_twist_eq237 (X := X) hℓp k hu
  have hwithin : withinRemainderFour237 X ℓ k ≤
      ∑ d ∈ ℓ.divisors,
        ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
          (residueCount221 (twistZ220 powResidueVal169
              (fun p _ _ => u p)) X ℓ (4 : ℤ) (E4' ℓ k) v -
            (∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
              residueCount221 (twistZ220 powResidueVal169
                (fun p _ _ => u p)) X ℓ (4 : ℤ) (E4' ℓ k) v) /
              (Nat.totient d : ℝ)) ^ 2 := by
    unfold withinRemainderFour237
    apply Finset.sum_le_sum
    intro d hd
    have hφpos : 0 < Nat.totient d :=
      Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hℓ)
    have hcard : ((rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d)).card =
        Nat.totient d := card_filter_orderOf237 hℓ.ne' hd
    have hint := int_remainder_le_sum_sq_sub_finset237
      (s := (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d))
      (N := fun v => ((apFinset169 X ℓ (E4' ℓ k)).filter fun p =>
        twistZ220 powResidueVal169 (fun p _ _ => u p)
          p ℓ (4 : ℤ) = v).card)
      (by rw [hcard]; exact hφpos)
    rw [hcard, sum_class_twist_eq_nat237 hℓ hz hu d] at hint
    have hgoal : (∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
        (residueCount221 (twistZ220 powResidueVal169
            (fun p _ _ => u p)) X ℓ (4 : ℤ) (E4' ℓ k) v -
          (∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
            residueCount221 (twistZ220 powResidueVal169
              (fun p _ _ => u p)) X ℓ (4 : ℤ) (E4' ℓ k) v) /
            (Nat.totient d : ℝ)) ^ 2) =
        ∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
          ((((apFinset169 X ℓ (E4' ℓ k)).filter fun p =>
            twistZ220 powResidueVal169 (fun p _ _ => u p)
              p ℓ (4 : ℤ) = v).card : ℝ) -
            (orbitCountNatFour237 X ℓ k d : ℝ) / (Nat.totient d : ℝ)) ^ 2 := by
      rw [sum_class_twist_eq237 hℓ hz hu d, orbitCountFour237_eq_orbitCountNatFour237]
      rfl
    rw [hgoal]
    exact hint
  linarith

/-- The `χ²` values on the twist class of the `a = 4` statistic (all admissible
per-prime unit twists of the canonical family). -/
noncomputable def twistClassFour237 (X ℓ : ℕ) (k : ℤ) : Set ℝ :=
  { y | ∃ u : ℕ → ℕ, (∀ p, Nat.Coprime (u p) (2 * ℓ)) ∧
      y = chiSqMuL226 (twistZ220 powResidueVal169
        (fun p _ _ => u p)) X ℓ (4 : ℤ) (E4' ℓ k) }

/-- **The exact twist-class minimum of the `a = 4` statistic** (`IsLeast`): the
value `orbitWeightedFour237 + withinRemainderFour237` is attained by an
admissible twist (`exists_twist_chiRepFour225_eq_orbitFour_add_withinFour237`)
and is a lower bound for every admissible twist
(`orbit_add_withinRemainder_le_chiSqMuL226_twist237`). -/
theorem isLeast_twistClassFour237 {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) :
    IsLeast (twistClassFour237 X ℓ k)
      (orbitWeightedFour237 X ℓ k + withinRemainderFour237 X ℓ k) := by
  constructor
  · obtain ⟨u, hu, heq⟩ := exists_twist_chiRepFour225_eq_orbitFour_add_withinFour237 hℓp k
    exact ⟨u, hu, heq.symm⟩
  · rintro y ⟨u, hu, rfl⟩
    exact orbit_add_withinRemainder_le_chiSqMuL226_twist237 hℓp k hu

end ProofGen.Erdos479
