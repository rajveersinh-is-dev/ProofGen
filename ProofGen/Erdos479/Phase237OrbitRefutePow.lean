module

public import ProofGen.Erdos479.Phase237RefuteFourPow
public import ProofGen.Erdos479.Phase169AvgCheb
public import ProofGen.Erdos479.Phase220Quadratic
public import ProofGen.Erdos479.Phase221DyadicCS

/-!
# Erdős Problem 479: the square clause at `k = 4^a` is not accessible from the
Phase 169 spec

## Target of the phase

`Phase237RefuteFourPow` proves `¬ OrbitKLogFive237 ((4 : ℤ) ^ a)` from the clause

`h3 : ∀ p ∈ apFinset169 X 3 (Ek' 3 (4^a)), (powResidueVal169 p 3 (4^a)) ^ 3 = 1`

(`not_orbitKLogFive237_four_pow237_of_pow_three`).  Mathematically `h3` should
hold for every `a`: `4^a = (2^a)^2` is a square, so the discrete logarithm of
`4^a` in `(ZMod p)ˣ` is even and the character value `ζ^t` lies in `μ_ℓ`.

## Why it is not provable for `powResidueVal169`

`powResidueVal169 p ℓ a` is `Classical.choose` of `exists_powResidueVal169`,
whose predicate (`PowResiduePred169` below) has only three clauses:
`z^(2ℓ) = 1`, `z = 1 ↔ a^((p-1)/(2ℓ)) = 1`, and `a = 4 → z^ℓ = 1`.  That
predicate does **not** determine `z^ℓ`:

* `exists_witnesses_powResiduePred169`: if `a^((p-1)/(2ℓ)) ≠ 1` and `a ≠ 4`,
  then both `z = ζ` (with `z^ℓ = -1`) and `z = ζ^2` (with `z^ℓ = 1`), `ζ` a
  primitive `2ℓ`-th root of unity, satisfy the predicate.
* `not_forall_powResiduePred169_pow_three_eq_one`: at `(p, ℓ, a) = (7, 3, 16)`
  no single value of `z^3` follows from the predicate; `16 ≡ 4^2` is a square
  mod `7`, and `7 ∈ apFinset169 7 3 (Ek' 3 16)`
  (`seven_mem_apFinset169_three_sixteen`), so the countermodel lives exactly in
  the range of `h3`.

Hence `IsSquare (a : ZMod p) → (powResidueVal169 p ℓ a)^ℓ = 1` cannot be proved
from the spec, and the general `h3` is not derivable.  It is also not refutable:
`powResidueVal169_pow_l_sq220` gives `z^ℓ ∈ {1, -1}`
(`powResidueVal169_seven_three_sixteen_pow_three` exhibits the remaining
dichotomy), and which of the two the chosen value takes is opaque.

## What is proved here

* `powResiduePred169_powResidueVal169`: the spec, as a predicate of a witness.
* the countermodel theorems above.
* `OrbitSquareClause237 a`: the exact missing clause, as a named `Prop`, and
  `SquarePowClause237`, its pointwise general form (a square `a` mod `p` gives
  `z^ℓ = 1`), with `SquarePowClause237 → OrbitSquareClause237 a`.
* `not_orbitKLogFive237_four_pow237_of_squareClause`: the Phase 237 refutation
  from it.
* `orbitSquareClause237_one` (`a = 1`, i.e. `k = 4`, the exposed spec case) and
  `orbitSquareClause237_of_three_dvd` (`3 ∣ a`: `4^a` is then a cube, so
  `(4^a)^((p-1)/6) = 1` for every prime `p ≡ 1 (6)` and clause 2 forces `z = 1`).
* `not_orbitKLogFive237_four_pow237_of_three_dvd`: the resulting unconditional
  refutation for `3 ∣ a`.
* `powResidueValC220_pow_ell_eq_one_of_isSquare237`: for the *canonical* Phase
  220 value the square clause does hold (`pow_l_eq_one_iff220`), i.e. the
  obstruction is exactly the `Classical.choose` in `powResidueVal169`, not the
  underlying mathematics.

Erdős 479 is OPEN: nothing here claims infinitude, and no open named hypothesis
is discharged.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. The Phase 169 predicate, as a predicate of the witness -/

/-- The predicate of `exists_powResidueVal169` (Phase 169), as a function of
the witness `z : ℂ`: `z^(2ℓ) = 1`, `z = 1` iff `a^((p-1)/(2ℓ)) = 1` in
`ZMod p`, and `z^ℓ = 1` when `a = 4` (the only square case exposed there). -/
def PowResiduePred169 (p ℓ : ℕ) (a : ℤ) (z : ℂ) : Prop :=
  0 < ℓ → p.Prime → 2 * ℓ ∣ p - 1 → (a : ZMod p) ≠ 0 →
    z ^ (2 * ℓ) = 1 ∧ (z = 1 ↔ (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1) ∧
      (a = 4 → z ^ ℓ = 1)

/-- `powResidueVal169 p ℓ a` satisfies its defining predicate. -/
theorem powResiduePred169_powResidueVal169 (p ℓ : ℕ) (a : ℤ) :
    PowResiduePred169 p ℓ a (powResidueVal169 p ℓ a) :=
  Classical.choose_spec (exists_powResidueVal169 p ℓ a)

/-- Every witness of the predicate has `z^ℓ = 1` when `a^((p-1)/(2ℓ)) = 1`
(clause 2 forces `z = 1`). -/
theorem pow_ell_eq_one_of_pred_of_pow_eq_one169 {p ℓ : ℕ} (hℓ : 0 < ℓ) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0)
    (h1 : (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1) {z : ℂ}
    (hz : PowResiduePred169 p ℓ a z) : z ^ ℓ = 1 := by
  rw [(hz hℓ hp hdvd ha).2.1.mpr h1, one_pow]

/-! ## 2. The predicate admits witnesses with `z^ℓ = 1` and with `z^ℓ = -1` -/

set_option linter.unusedVariables false in
/-- **The Phase 169 predicate does not determine `z^ℓ`.**  If `a` is a unit mod
`p`, `a^((p-1)/(2ℓ)) ≠ 1` and `a ≠ 4`, then both `ζ` (whose `ℓ`-th power is
`-1`) and `ζ^2` (whose `ℓ`-th power is `1`), `ζ` a primitive `2ℓ`-th root of
unity, satisfy the predicate. -/
theorem exists_witnesses_powResiduePred169 {p ℓ : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0)
    (hm : (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) ≠ 1) (ha4 : a ≠ 4) :
    ∃ z1 z2 : ℂ, PowResiduePred169 p ℓ a z1 ∧ PowResiduePred169 p ℓ a z2 ∧
      z1 ^ ℓ ≠ z2 ^ ℓ := by
  have h2ℓ : 2 * ℓ ≠ 0 := by have := hℓ.two_le; omega
  have hpos : 0 < 2 * ℓ := by omega
  have hζ : IsPrimitiveRoot (primRoot221 (2 * ℓ)) (2 * ℓ) :=
    primRoot221_isPrimitive (m := 2 * ℓ) h2ℓ
  have hζp : (primRoot221 (2 * ℓ)) ^ (2 * ℓ) = 1 := hζ.pow_eq_one
  have hζ1 : primRoot221 (2 * ℓ) ≠ 1 := by
    intro h
    have hd : 2 * ℓ ∣ 1 := (hζ.pow_eq_one_iff_dvd 1).mp (by rw [pow_one]; exact h)
    have h1 := Nat.le_of_dvd (by norm_num) hd
    have h2 := hℓ.two_le
    omega
  have hζ2 : (primRoot221 (2 * ℓ)) ^ 2 ≠ 1 := by
    intro h
    have hd : 2 * ℓ ∣ 2 := (hζ.pow_eq_one_iff_dvd 2).mp h
    have h1 := Nat.le_of_dvd (by norm_num) hd
    have h2 := hℓ.two_le
    omega
  have hζl : (primRoot221 (2 * ℓ)) ^ ℓ = -1 := by
    have hpr : IsPrimitiveRoot ((primRoot221 (2 * ℓ)) ^ ℓ) 2 :=
      hζ.pow hpos (by ring : 2 * ℓ = ℓ * 2)
    exact IsPrimitiveRoot.eq_neg_one_of_two_right hpr
  have hζ2l : ((primRoot221 (2 * ℓ)) ^ 2) ^ ℓ = 1 := by
    rw [pow_right_comm, hζl]
    norm_num
  have hζ2p : ((primRoot221 (2 * ℓ)) ^ 2) ^ (2 * ℓ) = 1 := by
    rw [pow_right_comm, hζp, one_pow]
  refine ⟨primRoot221 (2 * ℓ), (primRoot221 (2 * ℓ)) ^ 2, ?_, ?_, ?_⟩
  · intro _ _ _ _
    exact ⟨hζp, ⟨fun h => absurd h hζ1, fun h => absurd h hm⟩, fun h4 => absurd h4 ha4⟩
  · intro _ _ _ _
    exact ⟨hζ2p, ⟨fun h => absurd h hζ2, fun h => absurd h hm⟩, fun h4 => absurd h4 ha4⟩
  · rw [hζl, hζ2l]
    norm_num

/-- The countermodel at `(p, ℓ, a) = (7, 3, 16)`: the Phase 169 predicate admits
witnesses with `z^3 = -1` and with `z^3 = 1`. -/
theorem exists_witnesses_powResiduePred169_seven_three_sixteen :
    ∃ z1 z2 : ℂ, PowResiduePred169 7 3 16 z1 ∧ PowResiduePred169 7 3 16 z2 ∧
      z1 ^ 3 ≠ z2 ^ 3 :=
  exists_witnesses_powResiduePred169 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num)

/-- **No proof of `z^3 = 1` can proceed through the Phase 169 predicate:** at
`(p, ℓ, a) = (7, 3, 16)` the predicate is satisfied by witnesses with different
`z^3`. -/
theorem not_forall_powResiduePred169_pow_three_eq_one :
    ¬ ∀ z : ℂ, PowResiduePred169 7 3 16 z → z ^ 3 = 1 := by
  obtain ⟨z1, z2, h1, h2, hne⟩ := exists_witnesses_powResiduePred169_seven_three_sixteen
  intro h
  exact hne (by rw [h z1 h1, h z2 h2])

/-- `16` is a square mod `7` (`16 ≡ 2 ≡ 4^2`): the countermodel above uses a
square `a`, exactly the case the missing clause is about. -/
theorem isSquare_sixteen_zmod_seven : IsSquare ((16 : ℤ) : ZMod 7) :=
  ⟨4, by decide⟩

/-- `7` lies in the AP finset at `ℓ = 3`, `k = 16`: the countermodel is in the
range of the clause `h3`. -/
theorem seven_mem_apFinset169_three_sixteen :
    (7 : ℕ) ∈ apFinset169 7 3 (Ek' 3 (16 : ℤ)) := by
  rw [mem_apFinset169]
  refine ⟨by norm_num, le_rfl, by norm_num, ?_, by norm_num⟩
  intro h
  have hsub := Ek'_subset (by norm_num : Nat.Prime 3) (by norm_num : (16 : ℤ) ≠ 0) h
  have h16 : ((16 : ℤ).natAbs) = 16 := by norm_num
  rw [h16] at hsub
  have hpf : (16 : ℕ).primeFactors = {2} := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
    exact Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two
  rw [hpf] at hsub
  simp at hsub

/-- For the actual chosen value at `(7, 3, 16)` only the dichotomy survives the
spec: `z^3 = 1` or `z^3 = -1` (`(z^ℓ)^2 = 1`, `powResidueVal169_pow_l_sq220`). -/
theorem powResidueVal169_seven_three_sixteen_pow_three :
    (powResidueVal169 7 3 16) ^ 3 = 1 ∨ (powResidueVal169 7 3 16) ^ 3 = -1 :=
  sq_eq_one_iff.mp (powResidueVal169_pow_l_sq220 (p := 7) (ℓ := 3) (a := 16)
    (by norm_num) (by norm_num) (by norm_num) (by decide))

/-! ## 3. The missing clause, as a named `Prop` -/

/-- **The missing square clause** (`h3` of
`not_orbitKLogFive237_four_pow237_of_pow_three`): at `ℓ = 3` and `a = 4^a`
every Kummer value is a cube root of `1`.  Mathematically expected (`4^a` is a
square, and the discrete-log construction gives it), but not derivable from the
Phase 169 spec (Section 2); it is proved below when `3 ∣ a` and at `a = 1`. -/
def OrbitSquareClause237 (a : ℕ) : Prop :=
  ∀ {X : ℕ} {p : ℕ}, p ∈ apFinset169 X 3 (Ek' 3 ((4 : ℤ) ^ a)) →
    (powResidueVal169 p 3 ((4 : ℤ) ^ a)) ^ 3 = 1

/-- **The general square clause** (pointwise form): for prime `p`, prime `ℓ`
with `2ℓ ∣ p - 1`, and `a` a nonzero square mod `p`, the chosen Kummer value is
an `ℓ`-th root of unity.  This is what the discrete-log construction would give;
by Section 2 it is not derivable from the Phase 169 spec. -/
def SquarePowClause237 : Prop :=
  ∀ {p ℓ : ℕ} {a : ℤ}, p.Prime → ℓ.Prime → 2 * ℓ ∣ p - 1 → (a : ZMod p) ≠ 0 →
    IsSquare (a : ZMod p) → (powResidueVal169 p ℓ a) ^ ℓ = 1

/-- The pointwise square clause implies the orbit clause at every `a`:
`4^a = (2^a)^2` is a square mod `p`. -/
theorem orbitSquareClause237_of_squarePowClause (h : SquarePowClause237) (a : ℕ) :
    OrbitSquareClause237 a := by
  intro X p hp
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ha_ne : (((4 : ℤ) ^ a : ℤ) : ZMod p) ≠ 0 :=
    k_intCast_ne_zero_of_not_mem_Ek' (by norm_num : Nat.Prime 3)
      (pow_ne_zero _ (by norm_num : (4 : ℤ) ≠ 0)) hpprime hpE
  have hsq : IsSquare (((4 : ℤ) ^ a : ℤ) : ZMod p) :=
    ⟨(2 : ZMod p) ^ a, by
      push_cast
      rw [← pow_two, ← pow_mul, mul_comm a 2, pow_mul]
      norm_num⟩
  exact h hpprime (by norm_num : Nat.Prime 3) hdvd ha_ne hsq

/-- The Phase 237 orbit refutation, from the named clause. -/
theorem not_orbitKLogFive237_four_pow237_of_squareClause {a : ℕ} (ha : 1 ≤ a)
    (h : OrbitSquareClause237 a) : ¬ OrbitKLogFive237 ((4 : ℤ) ^ a) :=
  not_orbitKLogFive237_four_pow237_of_pow_three ha h

/-- The clause at `a = 1` (`k = 4`): this is exactly the case exposed by the
Phase 169 spec (`a = 4` clause 3). -/
theorem orbitSquareClause237_one : OrbitSquareClause237 1 := by
  intro X p hp
  exact pow_three_eq_one_of_mem_ap237B (by simpa using hp)

/-! ## 4. The arithmetic input for `3 ∣ a`: `(4^a)^((p-1)/6) = 1` -/

/-- For `p` prime, `2 * 3 ∣ p - 1` and `3 ∣ a`, `(4^a)^((p-1)/6) = 1` in
`ZMod p`: writing `a = 3b`, the exponent is
`2a·(p-1)/6 = b·(p-1)`, and `2^(p-1) = 1` (Fermat, `p ≠ 2`). -/
theorem four_pow_pow_div_six_eq_one237 {p : ℕ} (hp : p.Prime) (hdvd : 2 * 3 ∣ p - 1)
    {a : ℕ} (h3a : 3 ∣ a) :
    ((((4 : ℤ) ^ a : ℤ)) : ZMod p) ^ ((p - 1) / (2 * 3)) = 1 := by
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hdvd
    norm_num at hdvd
  have hdvd6 : 6 ∣ p - 1 := by simpa using hdvd
  have h6m : 6 * ((p - 1) / 6) = p - 1 := Nat.mul_div_cancel' hdvd6
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num,
      Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) hd) hp.two_le)
  have h2p : ((2 : ZMod p) ^ (p - 1)) = 1 := by
    have hfact : Fact p.Prime := ⟨hp⟩
    exact @ZMod.pow_card_sub_one_eq_one p hfact (2 : ZMod p) h2ne
  obtain ⟨b, hb⟩ := h3a
  have hcast : ((((4 : ℤ) ^ a : ℤ)) : ZMod p) = (2 : ZMod p) ^ (2 * a) := by
    push_cast
    rw [show (4 : ZMod p) = (2 : ZMod p) ^ 2 by norm_num, pow_mul]
  change ((((4 : ℤ) ^ a : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1
  rw [hcast, ← pow_mul]
  have hexp : 2 * a * ((p - 1) / 6) = b * (p - 1) := by
    rw [hb]
    calc 2 * (3 * b) * ((p - 1) / 6) = b * (6 * ((p - 1) / 6)) := by ring
      _ = b * (p - 1) := by rw [h6m]
  rw [hexp, mul_comm b (p - 1), pow_mul, h2p, one_pow]

/-- **The clause holds when `3 ∣ a`.**  Then `4^a` is a cube, so
`(4^a)^((p-1)/6) = 1` for every prime `p ≡ 1 (6)`
(`four_pow_pow_div_six_eq_one237`), and clause 2 of the spec forces
`powResidueVal169 p 3 (4^a) = 1`. -/
theorem orbitSquareClause237_of_three_dvd {a : ℕ} (h3a : 3 ∣ a) :
    OrbitSquareClause237 a := by
  intro X p hp
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ha_ne : (((4 : ℤ) ^ a : ℤ) : ZMod p) ≠ 0 :=
    k_intCast_ne_zero_of_not_mem_Ek' (by norm_num : Nat.Prime 3)
      (pow_ne_zero _ (by norm_num : (4 : ℤ) ≠ 0)) hpprime hpE
  have hz : powResidueVal169 p 3 ((4 : ℤ) ^ a) = 1 :=
    (powResidueVal169_spec p 3 ((4 : ℤ) ^ a) (by norm_num) hpprime hdvd ha_ne).2.1.mpr
      (four_pow_pow_div_six_eq_one237 hpprime hdvd h3a)
  rw [hz, one_pow]

/-- **Unconditional refutation of `OrbitKLogFive237 (4^a)` when `3 ∣ a`.** -/
theorem not_orbitKLogFive237_four_pow237_of_three_dvd {a : ℕ} (ha : 1 ≤ a)
    (h3a : 3 ∣ a) : ¬ OrbitKLogFive237 ((4 : ℤ) ^ a) :=
  not_orbitKLogFive237_four_pow237_of_squareClause ha (orbitSquareClause237_of_three_dvd h3a)

/-! ## 5. The canonical Phase 220 value does satisfy the square clause -/

/-- For the canonical Phase 220 value the square clause *is* available:
`(powResidueValC220 p ℓ a)^ℓ = (a/p)`, which is `1` for a square `a`
(`pow_l_eq_one_iff220`).  The remaining obstruction for `powResidueVal169` is
therefore exactly the `Classical.choose`, not the underlying group theory: were
`OrbitKLogFive237` defined with `powResidueValC220`, the orbit floor of
`Phase237RefuteFourPow` would apply at every `a`. -/
theorem powResidueValC220_pow_ell_eq_one_of_isSquare237 {p ℓ : ℕ} (hℓ : 0 < ℓ)
    (hp : p.Prime) (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0)
    (hsq : IsSquare (a : ZMod p)) : (powResidueValC220 p ℓ a) ^ ℓ = 1 :=
  (pow_l_eq_one_iff220 hℓ hp hdvd ha).mpr hsq

end ProofGen.Erdos479
