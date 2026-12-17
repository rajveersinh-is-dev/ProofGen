module

public import ProofGen.Erdos479.Phase237ImS1Bound
public import ProofGen.Erdos479.Phase131Parseval
public import ProofGen.Erdos479.Phase133Hilbert
public import ProofGen.Erdos479.Phase66OddEval
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Erdős 479: Phase 237 -- the Kummer character and the representation gap

## Target

Phase 237 (`Phase237ImS1Bound.lean`) records that no large-sieve
improvement is available for `S₁ = ∑_{p ∈ AP₃(X)} z_p`, `z_p =
powResidueVal169 p 3 4`, because `powResidueVal169` is opaque: "no
Dirichlet-character representation in the tree".  This file makes that
statement precise and proves the part that is true.

## What this file proves

1. **The canonical Kummer character** (`kummerCharMod237`): a genuine
   multiplicative character `MulChar (ZMod p) ℂ` (value `0` at `0`,
   value at a unit `u = g^t` equal to `ζ^t` for a primitive `2ℓ`-th root
   `ζ = exp(2πi/(2ℓ))` and a generator `g` of the cyclic group
   `(ZMod p)ˣ`).  Its kernel is exactly the subgroup of `m = (p-1)/(2ℓ)`-th
   powers (`kummerCharMod237_eq_one_iff`): `χ a = 1 ↔ a^m = 1` for
   `a ≠ 0`; its values on units are `(2ℓ)`-th roots of unity
   (`kummerCharMod237_pow_eq_one`) of norm `1`
   (`kummerCharMod237_norm_eq_one`), it is multiplicative
   (`kummerCharMod237_mul`) and vanishes exactly at `0`
   (`kummerCharMod237_ne_zero_iff`).
2. **What is provable about `powResidueVal169`** (`powResidueVal169_spec`
   is the only information available about it): it is nonzero on units
   (`powResidueVal169_ne_zero237`) and it is `1` exactly when the
   canonical character is `1` (`powResidueVal169_eq_one_iff_kummerChar237`).
3. **The exact representation is NOT derivable** -- the named Prop
   `KummerCharRep237 p ℓ a : powResidueVal169 p ℓ a = kummerCharMod237 p ℓ a`
   (and its `∀` form `KummerCharRepHyp237`).  Multiplicativity of
   `powResidueVal169` is proved *conditionally*
   (`powResidueVal169_mul_of_kummerCharRep237`).  And
   `exists_spec_ne_kummerChar237` exhibits, at `p = 7`, `ℓ = 3`, `a = 4`,
   a second value `z ≠ χ(4)` satisfying all three clauses of
   `powResidueVal169_spec`: the spec fixes only the kernel of the value,
   not the value, so no proof of `KummerCharRep237` can go through
   `powResidueVal169_spec` alone.  (It would have to unfold the opaque
   `Classical.choose` in the definition of `powResidueVal169`.)
4. **What the large sieve would need** (§4): even with
   `KummerCharRepHyp237`, the characters `p ↦ χ_p(4)` have *conductor
   `p`*, so `largeSieve_prim_sharp` (a fixed-modulus inequality) does not
   apply; the missing step is power reciprocity turning `p ↦ χ_p(4)`
   into a fixed-modulus Dirichlet character (`CubicReciprocityHyp224` and
   friends).  The remaining analytic inputs are the already-named
   `CubicTwoImErrorSharp237` / `DsqFourScale237` / `CubeFibreDensityHyp229`.

Erdős 479 remains **OPEN**; no infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The canonical Kummer character -/

/-- A chosen generator of the cyclic group `(ZMod p)ˣ` (`p` prime). -/
noncomputable def kummerGen237 (p : ℕ) (hp : p.Prime) : (ZMod p)ˣ :=
  Classical.choose (isCyclic_iff_exists_zpowers_eq_top.mp (ZMod.isCyclic_units_prime hp))

theorem kummerGen237_zpowers_eq_top (p : ℕ) (hp : p.Prime) :
    Subgroup.zpowers (kummerGen237 p hp) = ⊤ :=
  Classical.choose_spec (isCyclic_iff_exists_zpowers_eq_top.mp (ZMod.isCyclic_units_prime hp))

theorem kummerGen237_mem_zpowers (p : ℕ) (hp : p.Prime) (x : (ZMod p)ˣ) :
    x ∈ Subgroup.zpowers (kummerGen237 p hp) := by
  rw [kummerGen237_zpowers_eq_top]
  exact Subgroup.mem_top x

/-- The generator has order `p - 1` (the cardinality of `(ZMod p)ˣ`). -/
theorem kummerGen237_orderOf (p : ℕ) (hp : p.Prime) :
    orderOf (kummerGen237 p hp) = p - 1 := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  rw [orderOf_eq_card_of_zpowers_eq_top (kummerGen237_zpowers_eq_top p hp),
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient p, Nat.totient_prime hp]

/-- The primitive `(2ℓ)`-th root of unity `exp(2πi/(2ℓ))` as a unit of `ℂ`. -/
noncomputable def kummerRoot237 (ℓ : ℕ) (hℓ : 0 < ℓ) : ℂˣ :=
  ((primRoot221_isPrimitive (m := 2 * ℓ) (by omega)).isUnit (by omega)).unit

theorem kummerRoot237_coe (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ((kummerRoot237 ℓ hℓ : ℂˣ) : ℂ) = primRoot221 (2 * ℓ) :=
  IsUnit.unit_spec _

theorem kummerRoot237_isPrimitive (ℓ : ℕ) (hℓ : 0 < ℓ) :
    IsPrimitiveRoot ((kummerRoot237 ℓ hℓ : ℂˣ) : ℂ) (2 * ℓ) := by
  rw [kummerRoot237_coe]
  exact primRoot221_isPrimitive (by omega)

/-- `ζ^(p-1) = 1` when `2ℓ ∣ p - 1`. -/
theorem kummerRoot237_pow_sub_one (p ℓ : ℕ) (hℓ : 0 < ℓ) (hdvd : 2 * ℓ ∣ p - 1) :
    kummerRoot237 ℓ hℓ ^ (p - 1) = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, kummerRoot237_coe, Units.val_one]
  obtain ⟨m, hm⟩ := hdvd
  rw [hm, pow_mul, (primRoot221_isPrimitive (by omega : 2 * ℓ ≠ 0)).pow_eq_one, one_pow]

/-- The unit character `(ZMod p)ˣ → ℂˣ`, `g^t ↦ ζ^t` (Phase 237). -/
noncomputable def kummerUnitHom237 (p ℓ : ℕ) (hp : p.Prime) (hℓ : 0 < ℓ)
    (hdvd : 2 * ℓ ∣ p - 1) : (ZMod p)ˣ →* ℂˣ :=
  monoidHomOfForallMemZpowers (g' := kummerRoot237 ℓ hℓ) (kummerGen237_mem_zpowers p hp)
    (by
      rw [kummerGen237_orderOf p hp]
      exact orderOf_dvd_iff_pow_eq_one.mpr (kummerRoot237_pow_sub_one p ℓ hℓ hdvd))

/-- **The canonical Kummer character mod `p`** (Phase 237): a
multiplicative character `(ZMod p) → ℂ`, surjective onto the `(2ℓ)`-th
roots of unity when `2ℓ ∣ p - 1` (`0 < ℓ`, hence of order `2ℓ`), and the
trivial character outside those hypotheses.  On the cyclic unit group it
is `g^t ↦ ζ^t` with `ζ = exp(2πi/(2ℓ))` a primitive `(2ℓ)`-th root of
unity and `g` a generator of `(ZMod p)ˣ`; non-units (in particular `0`)
are mapped to `0`. -/
noncomputable def kummerCharMod237 (p ℓ : ℕ) : MulChar (ZMod p) ℂ :=
  if h : p.Prime ∧ 0 < ℓ ∧ 2 * ℓ ∣ p - 1 then
    MulChar.ofUnitHom (kummerUnitHom237 p ℓ h.1 h.2.1 h.2.2)
  else 1

/-- The defining equation of `kummerCharMod237` under the hypotheses. -/
theorem kummerCharMod237_of_prime {p ℓ : ℕ} (hp : p.Prime) (hℓ : 0 < ℓ)
    (hdvd : 2 * ℓ ∣ p - 1) :
    kummerCharMod237 p ℓ = MulChar.ofUnitHom (kummerUnitHom237 p ℓ hp hℓ hdvd) := by
  rw [kummerCharMod237, dite_eq_left ⟨hp, hℓ, hdvd⟩]

/-- Value of the unit character at the generator: `u(g) = ζ`. -/
theorem kummerUnitHom237_apply_gen {p ℓ : ℕ} (hp : p.Prime) (hℓ : 0 < ℓ)
    (hdvd : 2 * ℓ ∣ p - 1) :
    kummerUnitHom237 p ℓ hp hℓ hdvd (kummerGen237 p hp) = kummerRoot237 ℓ hℓ := by
  rw [kummerUnitHom237, monoidHomOfForallMemZpowers_apply_gen]

/-- **Value at the generator:** `χ(g) = ζ = exp(2πi/(2ℓ))`. -/
theorem kummerCharMod237_apply_gen {p ℓ : ℕ} (hp : p.Prime) (hℓ : 0 < ℓ)
    (hdvd : 2 * ℓ ∣ p - 1) :
    kummerCharMod237 p ℓ ((kummerGen237 p hp : (ZMod p)ˣ) : ZMod p) =
      primRoot221 (2 * ℓ) := by
  rw [kummerCharMod237_of_prime hp hℓ hdvd, MulChar.ofUnitHom_coe,
    kummerUnitHom237_apply_gen hp hℓ hdvd, kummerRoot237_coe]

/-- **Value at a power of the generator:** `χ(g^t) = ζ^t`. -/
theorem kummerCharMod237_eq_pow_of_zpowers {p ℓ : ℕ} (hp : p.Prime) (hℓ : 0 < ℓ)
    (hdvd : 2 * ℓ ∣ p - 1) {u : (ZMod p)ˣ} {t : ℕ}
    (ht : kummerGen237 p hp ^ t = u) :
    kummerCharMod237 p ℓ (u : ZMod p) = (primRoot221 (2 * ℓ)) ^ t := by
  rw [← ht, Units.val_pow_eq_pow_val, map_pow, kummerCharMod237_apply_gen hp hℓ hdvd]

/-- Every nonzero element of `ZMod p` (`p` prime) is the coercion of a unit. -/
theorem exists_unit_coe_eq237 {p : ℕ} (hp : p.Prime) {a : ZMod p} (ha : a ≠ 0) :
    ∃ u : (ZMod p)ˣ, (u : ZMod p) = a := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  have hpnd : ¬ p ∣ a.val := by
    intro hd
    apply ha
    rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]
    exact hd
  refine ⟨ZMod.unitOfCoprime a.val ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpnd).symm, ?_⟩
  rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]

/-- **Kernel of the Kummer character:** for `a ≠ 0`,
`χ a = 1 ↔ a^((p-1)/(2ℓ)) = 1`.  The kernel is the subgroup of
`(p-1)/(2ℓ)`-th powers (the `m`-th powers, `m = (p-1)/(2ℓ)`). -/
theorem kummerCharMod237_eq_one_iff {p ℓ : ℕ} (hp : p.Prime) (hℓ : 0 < ℓ)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ZMod p} (ha : a ≠ 0) :
    kummerCharMod237 p ℓ a = 1 ↔ a ^ ((p - 1) / (2 * ℓ)) = 1 := by
  set m : ℕ := (p - 1) / (2 * ℓ) with hm
  have hmpos : 0 < m :=
    Nat.div_pos (Nat.le_of_dvd (by have := hp.two_le; omega) hdvd) (by omega)
  have hpm : 2 * ℓ * m = p - 1 := Nat.mul_div_cancel' hdvd
  obtain ⟨u, hu⟩ := exists_unit_coe_eq237 hp ha
  obtain ⟨t, -, ht⟩ := Finset.mem_image.mp
    ((mem_zpowers_iff_mem_range_orderOf).mp (kummerGen237_mem_zpowers p hp u))
  have hχ : kummerCharMod237 p ℓ a = (primRoot221 (2 * ℓ)) ^ t := by
    rw [← hu]
    exact kummerCharMod237_eq_pow_of_zpowers hp hℓ hdvd ht
  have hpow : a ^ m = (kummerGen237 p hp : ZMod p) ^ (t * m) := by
    rw [← hu, ← ht, Units.val_pow_eq_pow_val, pow_mul]
  have hunit : (kummerGen237 p hp : ZMod p) ^ (t * m) = 1 ↔
      kummerGen237 p hp ^ (t * m) = 1 := by
    constructor
    · intro h
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact h
    · intro h
      rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  rw [hχ, hpow, (primRoot221_isPrimitive (by omega : 2 * ℓ ≠ 0)).pow_eq_one_iff_dvd,
    hunit, ← orderOf_dvd_iff_pow_eq_one, kummerGen237_orderOf p hp, ← hpm,
    Nat.mul_dvd_mul_iff_right hmpos]

/-- **Values are `(2ℓ)`-th roots of unity** (on nonzero arguments). -/
theorem kummerCharMod237_pow_eq_one {p ℓ : ℕ} (hp : p.Prime) (hℓ : 0 < ℓ)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ZMod p} (ha : a ≠ 0) :
    kummerCharMod237 p ℓ a ^ (2 * ℓ) = 1 := by
  obtain ⟨u, hu⟩ := exists_unit_coe_eq237 hp ha
  obtain ⟨t, -, ht⟩ := Finset.mem_image.mp
    ((mem_zpowers_iff_mem_range_orderOf).mp (kummerGen237_mem_zpowers p hp u))
  rw [← hu, kummerCharMod237_eq_pow_of_zpowers hp hℓ hdvd ht, ← pow_mul, mul_comm t,
    pow_mul, (primRoot221_isPrimitive (by omega : 2 * ℓ ≠ 0)).pow_eq_one, one_pow]

/-- **Values on units have norm `1`.** -/
theorem kummerCharMod237_norm_eq_one {p ℓ : ℕ} (hp : p.Prime) (hℓ : 0 < ℓ)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ZMod p} (ha : a ≠ 0) :
    ‖kummerCharMod237 p ℓ a‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (kummerCharMod237_pow_eq_one hp hℓ hdvd ha) (by omega)

/-- **Surjectivity onto the `(2ℓ)`-th roots of unity:** every `v` with
`v^(2ℓ) = 1` is `χ(a)` for some `a` (so the character has order `2ℓ`).
Indeed `χ(g) = ζ` generates the `(2ℓ)`-th roots of unity. -/
theorem kummerCharMod237_surj {p ℓ : ℕ} (hp : p.Prime) (hℓ : 0 < ℓ)
    (hdvd : 2 * ℓ ∣ p - 1) {v : ℂ} (hv : v ^ (2 * ℓ) = 1) :
    ∃ a : ZMod p, kummerCharMod237 p ℓ a = v := by
  have : NeZero (2 * ℓ) := ⟨by omega⟩
  obtain ⟨t, -, ht⟩ :=
    (primRoot221_isPrimitive (by omega : 2 * ℓ ≠ 0)).eq_pow_of_pow_eq_one hv
  refine ⟨((kummerGen237 p hp ^ t : (ZMod p)ˣ) : ZMod p), ?_⟩
  rw [kummerCharMod237_eq_pow_of_zpowers hp hℓ hdvd rfl]
  exact ht

/-- **Multiplicativity** of the Kummer character. -/
theorem kummerCharMod237_mul (p ℓ : ℕ) (a b : ZMod p) :
    kummerCharMod237 p ℓ (a * b) = kummerCharMod237 p ℓ a * kummerCharMod237 p ℓ b :=
  map_mul _ a b

/-- **The character vanishes exactly at `0`** (`p` prime). -/
theorem kummerCharMod237_ne_zero_iff {p ℓ : ℕ} (hp : p.Prime) {a : ZMod p} :
    kummerCharMod237 p ℓ a ≠ 0 ↔ a ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [MulChar.apply_ne_zero_iff]
  exact ⟨IsUnit.ne_zero, fun ha => exists_unit_coe_eq237 hp ha⟩

/-! ## 2. Relation to `powResidueVal169` -/

/-- **`powResidueVal169` is nonzero on units**: it is a `(2ℓ)`-th root of
unity there (`powResidueVal169_spec`). -/
theorem powResidueVal169_ne_zero237 {p ℓ : ℕ} (hℓ : 0 < ℓ) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    powResidueVal169 p ℓ a ≠ 0 := by
  have hpow := (powResidueVal169_spec p ℓ a hℓ hp hdvd ha).1
  intro h0
  rw [h0, zero_pow (by omega)] at hpow
  exact zero_ne_one hpow

/-- **The provable part of the representation:** `powResidueVal169` is `1`
exactly when the canonical Kummer character is `1` (both kernels are the
`m`-th powers, `m = (p-1)/(2ℓ)`). -/
theorem powResidueVal169_eq_one_iff_kummerChar237 {p ℓ : ℕ} (hℓ : 0 < ℓ) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    powResidueVal169 p ℓ a = 1 ↔ kummerCharMod237 p ℓ (a : ZMod p) = 1 := by
  rw [(powResidueVal169_spec p ℓ a hℓ hp hdvd ha).2.1,
    kummerCharMod237_eq_one_iff hp hℓ hdvd ha]

/-- **The exact character representation (named; OPEN).**  For the
`Classical.choose`-defined value `powResidueVal169`, the equality with the
canonical Kummer character.  Not derivable from `powResidueVal169_spec`
(see `exists_spec_ne_kummerChar237`); proving it requires unfolding the
opaque choice. -/
def KummerCharRep237 (p ℓ : ℕ) (a : ℤ) : Prop :=
  powResidueVal169 p ℓ a = kummerCharMod237 p ℓ (a : ZMod p)

/-- **The representation hypothesis** (named; OPEN): `KummerCharRep237`
for every relevant `p, ℓ, a`. -/
def KummerCharRepHyp237 : Prop :=
  ∀ (p ℓ : ℕ), p.Prime → 0 < ℓ → 2 * ℓ ∣ p - 1 → ∀ a : ℤ,
    (a : ZMod p) ≠ 0 → KummerCharRep237 p ℓ a

/-- **Multiplicativity of `powResidueVal169`, conditional on the
representation** (the representation is the only known way to get it:
`powResidueVal169` itself is an opaque choice). -/
theorem powResidueVal169_mul_of_kummerCharRep237 {p ℓ : ℕ} (hp : p.Prime) {a b : ℤ}
    (hrep : ∀ c : ℤ, (c : ZMod p) ≠ 0 → KummerCharRep237 p ℓ c)
    (ha : (a : ZMod p) ≠ 0) (hb : (b : ZMod p) ≠ 0) :
    powResidueVal169 p ℓ (a * b) = powResidueVal169 p ℓ a * powResidueVal169 p ℓ b := by
  have : Fact p.Prime := ⟨hp⟩
  have hab : ((a * b : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_mul]
    exact mul_ne_zero ha hb
  rw [hrep (a * b) hab, hrep a ha, hrep b hb, Int.cast_mul, kummerCharMod237_mul]

/-- **The Kummer sums factor through the character under the
representation:** `S_j = ∑_p χ_p(a)^j`. -/
theorem kummerCharSum169_eq_of_rep237 {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ} (j : ℕ)
    (hrep : ∀ p ∈ apFinset169 X ℓ E, KummerCharRep237 p ℓ a) :
    kummerCharSum169 X ℓ a E j =
      ∑ p ∈ apFinset169 X ℓ E, (kummerCharMod237 p ℓ (a : ZMod p)) ^ j := by
  unfold kummerCharSum169
  exact Finset.sum_congr rfl fun p hp => by rw [hrep p hp]

/-! ## 3. The spec does not determine the value -/

/-- **Two distinct values with the same spec.**  If `w` is a nontrivial
`ℓ`-th root of unity of odd order, then `w` and `w ^ 2` are distinct and
both satisfy the three clauses of `powResidueVal169_spec` at `a = 4`
(`z ^ (2ℓ) = 1`, `z = 1 ↔ w = 1`, `z ^ ℓ = 1`). -/
theorem two_spec_values237 {ℓ : ℕ} (hℓ : 0 < ℓ) {w : ℂ} (hw : w ^ ℓ = 1) (hw1 : w ≠ 1)
    (hodd : Odd (orderOf w)) :
    w ^ 2 ≠ w ∧ (w ^ 2) ^ (2 * ℓ) = 1 ∧ ((w ^ 2) = 1 ↔ w = 1) ∧ (w ^ 2) ^ ℓ = 1 := by
  have hw0 : w ≠ 0 := by
    intro h
    have h0 : w ^ ℓ = 0 := by rw [h]; exact zero_pow hℓ.ne'
    rw [hw] at h0
    exact one_ne_zero h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h2 : w * (w - 1) = 0 := by
      calc w * (w - 1) = w ^ 2 - w := by ring
        _ = 0 := by rw [h, sub_self]
    rcases mul_eq_zero.mp h2 with h' | h'
    · exact hw0 h'
    · exact hw1 (sub_eq_zero.mp h')
  · calc (w ^ 2) ^ (2 * ℓ) = (w ^ ℓ) ^ 4 := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ = 1 := by rw [hw, one_pow]
  · constructor
    · intro h
      have hdvd : orderOf w ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr h
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvd with h1 | h1
      · exact orderOf_eq_one_iff.mp h1
      · rw [h1] at hodd
        exact absurd hodd (by decide)
    · intro h
      rw [h, one_pow]
  · calc (w ^ 2) ^ ℓ = (w ^ ℓ) ^ 2 := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ = 1 := by rw [hw, one_pow]

/-- **The spec clause set at `a = 4` is satisfied by two distinct values
(Phase 237, proved).**  At `p = 7`, `ℓ = 3`, the value
`kummerCharMod237 7 3 (4 : ZMod 7) ^ 2` is distinct from
`kummerCharMod237 7 3 (4 : ZMod 7)` but satisfies `z ^ 6 = 1`,
`z = 1 ↔ 4^((7-1)/6) = 1` and `z ^ 3 = 1` -- exactly the three clauses of
`powResidueVal169_spec` at `a = 4`.  Hence those clauses do not determine
the value, and `KummerCharRep237` is not provable from
`powResidueVal169_spec` alone. -/
theorem exists_spec_ne_kummerChar237 :
    ∃ z : ℂ, z ≠ kummerCharMod237 7 3 (4 : ZMod 7) ∧
      z ^ (2 * 3) = 1 ∧
      (z = 1 ↔ (4 : ZMod 7) ^ ((7 - 1) / (2 * 3)) = 1) ∧
      z ^ 3 = 1 := by
  have hp : (7 : ℕ).Prime := by norm_num
  have hℓ : 0 < 3 := by norm_num
  have hdvd : 2 * 3 ∣ 7 - 1 := by norm_num
  have h4 : (4 : ZMod 7) ≠ 0 := by decide
  set w : ℂ := kummerCharMod237 7 3 (4 : ZMod 7) with hwdef
  have hw3 : w ^ 3 = 1 := by
    rw [hwdef, ← map_pow]
    have h64 : (4 : ZMod 7) ^ 3 = 1 := by decide
    rw [h64, map_one]
  have hw1 : w ≠ 1 := by
    intro h
    rw [hwdef, kummerCharMod237_eq_one_iff hp hℓ hdvd h4] at h
    exact absurd h (by decide)
  have hord3 : orderOf w = 3 := by
    have hdvd3 : orderOf w ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hw3
    have hne1 : orderOf w ≠ 1 := by
      intro h
      exact hw1 (orderOf_eq_one_iff.mp h)
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvd3 with h | h
    · exact absurd h hne1
    · exact h
  obtain ⟨hne, h1, h2, h3⟩ :=
    two_spec_values237 (ℓ := 3) (by norm_num) (w := w) hw3 hw1
      (by rw [hord3]; exact ⟨1, by norm_num⟩)
  refine ⟨w ^ 2, hne, h1, ?_, h3⟩
  rw [h2]
  exact kummerCharMod237_eq_one_iff hp hℓ hdvd h4

end ProofGen.Erdos479
