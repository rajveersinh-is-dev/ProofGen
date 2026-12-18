module

public import ProofGen.Erdos479.Phase260KummerDictionary
public import ProofGen.Erdos479.Phase249KummerTwo
public import ProofGen.Erdos479.Phase237KummerCharRep
public import ProofGen.Erdos479.Phase237OrbitRefutePow

/-!
# Erdős Problem 479: Phase 263 -- `KummerCharRep237`: what is derivable and what is not

## The target

`KummerCharRep237 p ℓ a` (`Phase237KummerCharRep.lean`:

`powResidueVal169 p ℓ a = kummerCharMod237 p ℓ (a : ZMod p)`)

identifies the opaque Phase 169 Kummer value with the explicit multiplicative
Kummer character `kummerCharMod237` (the character `g^t ↦ ζ^t` of the cyclic unit
group, `ζ = exp(2πi/(2ℓ))`, `g` a generator of `(ZMod p)ˣ`).  Its `∀`-form is
`KummerCharRepHyp237`.

## The exact statement is NOT derivable (documented, and formalised below)

`powResidueVal169 p ℓ a` is `Classical.choose (exists_powResidueVal169 p ℓ a)`
(`Phase169AvgCheb.lean:279`), and `Classical.choice` is a kernel axiom with no
computation rule: `Classical.choose ⟨w, h⟩` does **not** reduce to `w`
(`rfl` fails), so the chosen value cannot be exposed by unfolding.  The only
handle on it is `powResidueVal169_spec`, and that spec does not determine the
value: at `p = 7`, `ℓ = 3`, `a = 4` both `w` and `w²` (`w = χ(4)`, a primitive
cube root) satisfy all three clauses (`exists_spec_ne_kummerChar237`,
`Phase237KummerCharRep.lean:341`).  This is formalised here as

`not_spec_forces_kummerCharRep263`:

`¬ ∀ p ℓ a z, PowResiduePred169 p ℓ a z → z = kummerCharMod237 p ℓ (a : ZMod p)`,

i.e. no proof of `KummerCharRep237` can proceed through the spec alone.  The
AP does not restrict the ambiguity either: `7 ∈ apFinset169 7 3 ∅`
(`seven_mem_apFinset169_empty263`; the empty exception set is the one used by
the left-axis orbit count `O₁^{(4)}`, see `Phase262AxisLow.lean`), and at that
AP prime both `χ(4)` and `χ(4)² = χ(2)` satisfy the spec
(`kummerChar237_four_ambiguity263`): the ambiguity is between two genuine
character values, not between a character value and junk.

## What IS proved here

1. **Exact instances where the spec forces the value:**
   * `kummerCharRep237_of_pow_eq_one263`: if `a^((p-1)/(2ℓ)) = 1` then both
     values are `1`;
   * `kummerCharRep237_one263`: `KummerCharRep237 p ℓ 1`;
   * `kummerCharRep237_ell_one263`: `KummerCharRep237 p 1 a` for odd `p` --
     at `ℓ = 1` the spec value lies in `μ₂ = {1, -1}`, hence is determined by
     its `1`-fibre, and the character matches.
2. **The corrected statement at `a = 4`** (the value used by the `4`-family on
   the AP), `exists_pow_eq_kummerChar237_four263`: for prime `ℓ`,
   `powResidueVal169 p ℓ 4` is a power of `kummerCharMod237 p ℓ 4`:
   both lie in `μ_ℓ` (the spec's square clause at `4`) and have the same
   `1`-fibre, and `μ_ℓ` is cyclic of prime order.
3. **The base-2 corrected statements** (§4): `powResidueValTwo p ℓ a` is a
   power of `(kummerCharMod237 p ℓ a)²`
   (`exists_pow_eq_kummerCharSq_two263`), and at `ℓ = 2` the two are exactly
   equal (`powResidueValTwo_two_eq_kummerCharSq263`); the shared input is the
   `1`-fibre identity of `χ²` (`kummerCharSq_eq_one_iff263`).

## Not reached

The exact `KummerCharRep237` at prime levels `ℓ ≥ 3` (in particular
`KummerCharRepHyp237`): it is independent of the spec, so it can be neither
proved nor refuted from the tree's information about `powResidueVal169`.  The
same obstruction applies to `powResidueValTwo` (the base-2 choice
`Classical.choose (exists_powResidueValTwo p ℓ a)`).

Erdős 479 remains **OPEN**: nothing here bounds any character sum or claims
infinitude.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The spec does not force `KummerCharRep237` -/

/-- **No proof of `KummerCharRep237` can proceed through the Phase 169 spec.**
At `p = 7`, `ℓ = 3`, `a = 4` the predicate `PowResiduePred169` is satisfied by a
value different from `kummerCharMod237 7 3 4` (`exists_spec_ne_kummerChar237`),
so it cannot imply the representation. -/
theorem not_spec_forces_kummerCharRep263 :
    ¬ ∀ (p ℓ : ℕ) (a : ℤ) (z : ℂ),
      PowResiduePred169 p ℓ a z → z = kummerCharMod237 p ℓ (a : ZMod p) := by
  intro h
  obtain ⟨z, hzne, h1, h2, h3⟩ := exists_spec_ne_kummerChar237
  have hspec : PowResiduePred169 7 3 4 z := by
    intro _ _ _ _
    exact ⟨h1, h2, fun _ => h3⟩
  exact hzne (h 7 3 4 z hspec)

/-- The ambiguity lives on the AP: `7 ∈ apFinset169 7 3 ∅` (the AP of the
`4`-family with no exception primes, as used by `O₁^{(4)}`). -/
theorem seven_mem_apFinset169_empty263 : (7 : ℕ) ∈ apFinset169 7 3 ∅ := by
  rw [mem_apFinset169]
  exact ⟨by norm_num, le_rfl, by norm_num, Finset.notMem_empty 7, by norm_num⟩

/-- **The AP does not pin the value down, and the ambiguity is internal to the
character.**  At the AP prime `7` with `ℓ = 3`, `a = 4`, the Phase 169 spec
allows both `χ(4)² = χ(2)` and `χ(4)`: two distinct genuine values of
`kummerCharMod237`.  Hence no AP-only argument can prove
`KummerCharRep237`. -/
theorem kummerChar237_four_ambiguity263 :
    PowResiduePred169 7 3 4 (kummerCharMod237 7 3 (4 : ZMod 7) ^ 2) ∧
      kummerCharMod237 7 3 (4 : ZMod 7) ^ 2 ≠ kummerCharMod237 7 3 (4 : ZMod 7) ∧
      kummerCharMod237 7 3 (2 : ZMod 7) = kummerCharMod237 7 3 (4 : ZMod 7) ^ 2 := by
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
  have hw0 : w ≠ 0 := by
    intro h0
    have h : (0 : ℂ) ^ 3 = 1 := by rw [← h0]; exact hw3
    exact absurd h (by norm_num)
  have hw6 : w ^ (2 * 3) = 1 := by
    rw [show 2 * 3 = 3 * 2 by norm_num, pow_mul, hw3, one_pow]
  have hw2ne1 : w ^ 2 ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.mp h with h' | h'
    · exact hw1 h'
    · rw [h'] at hw3
      norm_num at hw3
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · rw [← pow_mul, show 2 * (2 * 3) = 3 * 4 by norm_num, pow_mul, hw3, one_pow]
    · intro h
      exact absurd h hw2ne1
    · intro h
      exact absurd h (by decide : ¬(4 : ZMod 7) ^ ((7 - 1) / (2 * 3)) = 1)
    · intro _
      rw [← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, hw3, one_pow]
  · intro h
    have h2 : w * (w - 1) = 0 := by
      have h' : w * (w - 1) = w ^ 2 - w := by ring
      rw [h', h, sub_self]
    rcases mul_eq_zero.mp h2 with h' | h'
    · exact hw0 h'
    · exact hw1 (sub_eq_zero.mp h')
  · rw [show (2 : ZMod 7) = (4 : ZMod 7) * 4 by decide, kummerCharMod237_mul]
    rw [hwdef, pow_two]

/-! ## 2. Exact instances: the spec forces the value -/

/-- Two complex numbers with square `1` and the same `1`-fibre are equal. -/
theorem eq_of_sq_eq_one_of_iff263 {x y : ℂ} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (h : x = 1 ↔ y = 1) : x = y := by
  rcases sq_eq_one_iff.mp hx with hx | hx <;> rcases sq_eq_one_iff.mp hy with hy | hy
  · rw [hx, hy]
  · have hy1 : y = 1 := h.mp hx
    rw [hy1] at hy
    exact absurd hy (by norm_num)
  · have hx1 : x = 1 := h.mpr hy
    rw [hx1] at hx
    exact absurd hx (by norm_num)
  · rw [hx, hy]

/-- If `a` is an `m`-th power residue (`m = (p-1)/(2ℓ)`) then both Kummer values
are `1`, so `KummerCharRep237` holds at `a`. -/
theorem kummerCharRep237_of_pow_eq_one263 {p ℓ : ℕ} (hp : p.Prime) (hℓ : 0 < ℓ)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0)
    (h : (a : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1) : KummerCharRep237 p ℓ a := by
  unfold KummerCharRep237
  rw [(powResidueVal169_spec p ℓ a hℓ hp hdvd ha).2.1.mpr h,
    (kummerCharMod237_eq_one_iff hp hℓ hdvd ha).mpr h]

/-- **The representation at `a = 1`** (the spec forces `z = 1`). -/
theorem kummerCharRep237_one263 {p ℓ : ℕ} (hp : p.Prime) (hℓ : 0 < ℓ)
    (hdvd : 2 * ℓ ∣ p - 1) : KummerCharRep237 p ℓ 1 := by
  have h1 : ((1 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hd : (p : ℤ) ∣ 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (1 : ℤ) p).mp h0
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hd
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    omega
  refine kummerCharRep237_of_pow_eq_one263 hp hℓ hdvd h1 ?_
  rw [Int.cast_one]
  exact one_pow _

/-- **The representation at `ℓ = 1`** (odd `p`): the spec value lies in
`μ₂ = {1, -1}` and is determined by its `1`-fibre, which the explicit
character shares. -/
theorem kummerCharRep237_ell_one263 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a : ℤ}
    (ha : (a : ZMod p) ≠ 0) : KummerCharRep237 p 1 a := by
  have hℓ : 0 < 1 := by norm_num
  have hdvd : 2 * 1 ∣ p - 1 := by
    obtain ⟨c, hc⟩ := hp.odd_of_ne_two hp2
    exact ⟨c, by omega⟩
  unfold KummerCharRep237
  have hz := powResidueVal169_spec p 1 a hℓ hp hdvd ha
  have hχ : (kummerCharMod237 p 1 (a : ZMod p)) ^ 2 = 1 := by
    simpa using kummerCharMod237_pow_eq_one hp hℓ hdvd ha
  have hz2 : (powResidueVal169 p 1 a) ^ 2 = 1 := by simpa using hz.1
  exact eq_of_sq_eq_one_of_iff263 hz2 hχ
    (powResidueVal169_eq_one_iff_kummerChar237 hℓ hp hdvd ha)

/-! ## 3. The corrected statement at `a = 4`: a power of the character -/

/-- `((4 : ℤ) : ZMod p) ≠ 0` for a prime `p ≥ 3`. -/
theorem four_intCast_ne_zero263 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ((4 : ℤ) : ZMod p) ≠ 0 := by
  have hpd : ¬ p ∣ 4 := by
    intro hd
    have hd2 : p ∣ 2 := by
      have h24 : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [h24] at hd
      exact hp.dvd_of_dvd_pow hd
    have hle := Nat.le_of_dvd (by norm_num) hd2
    omega
  intro h0
  exact hpd (Int.natCast_dvd_natCast.mp
    ((ZMod.intCast_zmod_eq_zero_iff_dvd (4 : ℤ) p).mp h0))

set_option linter.style.haveILetI false in
/-- **Two elements of `μ_ℓ` with the same `1`-fibre: one is a power of the
other** (`ℓ` prime).  If the second is `1`, the first is too (`j = 0`);
otherwise the second is a primitive `ℓ`-th root and generates `μ_ℓ`, which
contains the first. -/
theorem exists_pow_of_pow_eq_one263 {x y : ℂ} {ℓ : ℕ} (hℓp : ℓ.Prime)
    (hx : x ^ ℓ = 1) (hy : y ^ ℓ = 1) (h1 : x = 1 ↔ y = 1) :
    ∃ j ∈ Finset.range ℓ, x = y ^ j := by
  by_cases hy1 : y = 1
  · exact ⟨0, Finset.mem_range.mpr hℓp.pos, by rw [pow_zero, h1.mpr hy1]⟩
  · have hord_dvd : orderOf y ∣ ℓ := orderOf_dvd_iff_pow_eq_one.mpr hy
    have hord : orderOf y = ℓ := by
      rcases (Nat.dvd_prime hℓp).mp hord_dvd with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) hy1
      · exact h
    have hprim : IsPrimitiveRoot y ℓ := IsPrimitiveRoot.iff_orderOf.mpr hord
    haveI : NeZero ℓ := ⟨hℓp.pos.ne'⟩
    obtain ⟨j, hj, hjx⟩ := hprim.eq_pow_of_pow_eq_one hx
    exact ⟨j, Finset.mem_range.mpr hj, hjx.symm⟩

set_option linter.style.haveILetI false in
/-- **Corrected statement at `a = 4`.**  For prime `ℓ` and prime `p` with
`2ℓ ∣ p - 1`, the chosen value `powResidueVal169 p ℓ 4` is a power of the
explicit character value `kummerCharMod237 p ℓ 4`.

Both values lie in `μ_ℓ` (the spec's square clause at `a = 4` for the first,
`χ(4) = χ(2)²` for the second), have the same `1`-fibre
(`powResidueVal169_eq_one_iff_kummerChar237`), and `μ_ℓ` is cyclic of prime
order: if the character value is not `1` it generates `μ_ℓ`. -/
theorem exists_pow_eq_kummerChar237_four263 {p ℓ : ℕ} (hℓp : ℓ.Prime) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) :
    ∃ j ∈ Finset.range ℓ,
      powResidueVal169 p ℓ 4 = (kummerCharMod237 p ℓ ((4 : ℤ) : ZMod p)) ^ j := by
  have hℓ : 0 < ℓ := hℓp.pos
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    have h1 : 2 * ℓ ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
    have h2 : 2 ≤ ℓ := hℓp.two_le
    omega
  have h4 : ((4 : ℤ) : ZMod p) ≠ 0 := four_intCast_ne_zero263 hp hp3
  -- `2` is a unit mod `p`
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h2' : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have hle := Nat.le_of_dvd (by norm_num) hd
      omega
    simpa using h2'
  -- the two values
  have hzℓ : (powResidueVal169 p ℓ 4) ^ ℓ = 1 :=
    (powResidueVal169_spec p ℓ 4 hℓ hp hdvd h4).2.2 rfl
  have hχ2 : (kummerCharMod237 p ℓ (2 : ZMod p)) ^ (2 * ℓ) = 1 :=
    kummerCharMod237_pow_eq_one hp hℓ hdvd h2
  have h4eq : ((4 : ℤ) : ZMod p) = (2 : ZMod p) * (2 : ZMod p) := by
    push_cast
    norm_num
  have hχ4ℓ : (kummerCharMod237 p ℓ ((4 : ℤ) : ZMod p)) ^ ℓ = 1 := by
    rw [h4eq, map_mul]
    calc (kummerCharMod237 p ℓ (2 : ZMod p) * kummerCharMod237 p ℓ (2 : ZMod p)) ^ ℓ
        = kummerCharMod237 p ℓ (2 : ZMod p) ^ (2 * ℓ) := by
          rw [mul_pow, ← pow_add]
          ring_nf
      _ = 1 := hχ2
  exact exists_pow_of_pow_eq_one263 hℓp hzℓ hχ4ℓ
    (powResidueVal169_eq_one_iff_kummerChar237 hℓ hp hdvd h4)

/-! ## 4. The base-2 value `powResidueValTwo`

The base-2 choice `powResidueValTwo p ℓ a = Classical.choose (exists_powResidueValTwo p ℓ a)`
has the same opacity; the corrected statements here place it in the subgroup
generated by the square of the explicit Kummer character (the kernel of
`powResidueValTwo` is the kernel of `χ²`). -/

/-- `2 * ((p-1)/(2ℓ)) = (p-1)/ℓ` for `0 < ℓ`, `2ℓ ∣ p - 1`. -/
theorem two_mul_div_two_mul263 {p ℓ : ℕ} (hℓ : 0 < ℓ) (hdvd : 2 * ℓ ∣ p - 1) :
    2 * ((p - 1) / (2 * ℓ)) = (p - 1) / ℓ := by
  have hm : 2 * ℓ * ((p - 1) / (2 * ℓ)) = p - 1 := Nat.mul_div_cancel' hdvd
  have hpm : p - 1 = ℓ * (2 * ((p - 1) / (2 * ℓ))) := by
    calc p - 1 = 2 * ℓ * ((p - 1) / (2 * ℓ)) := hm.symm
      _ = ℓ * (2 * ((p - 1) / (2 * ℓ))) := by ring
  have h1 : (p - 1) / ℓ = 2 * ((p - 1) / (2 * ℓ)) := by
    conv_lhs => rw [hpm]
    exact Nat.mul_div_cancel_left _ hℓ
  exact h1.symm

set_option linter.style.haveILetI false in
/-- **The `1`-fibre of `χ²`:** `χ(a)² = 1 ↔ a^((p-1)/ℓ) = 1` -- the same
`1`-fibre as `powResidueValTwo` (`powResidueValTwo_spec`). -/
theorem kummerCharSq_eq_one_iff263 {p ℓ : ℕ} (hℓp : ℓ.Prime) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    (kummerCharMod237 p ℓ (a : ZMod p)) ^ 2 = 1 ↔ (a : ZMod p) ^ ((p - 1) / ℓ) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hℓ : 0 < ℓ := hℓp.pos
  rw [← map_pow, kummerCharMod237_eq_one_iff hp hℓ hdvd (pow_ne_zero 2 ha)]
  have hpow : ((a : ZMod p) ^ 2) ^ ((p - 1) / (2 * ℓ)) = (a : ZMod p) ^ ((p - 1) / ℓ) := by
    calc ((a : ZMod p) ^ 2) ^ ((p - 1) / (2 * ℓ))
        = (a : ZMod p) ^ (2 * ((p - 1) / (2 * ℓ))) := (pow_mul _ _ _).symm
      _ = (a : ZMod p) ^ ((p - 1) / ℓ) := by rw [two_mul_div_two_mul263 hℓ hdvd]
  rw [hpow]

/-- **Base-2 corrected statement at a prime level:** `powResidueValTwo p ℓ a`
is a power of `(kummerCharMod237 p ℓ a)²` (both lie in `μ_ℓ` and have the
same `1`-fibre). -/
theorem exists_pow_eq_kummerCharSq_two263 {p ℓ : ℕ} (hℓp : ℓ.Prime) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    ∃ j ∈ Finset.range ℓ,
      powResidueValTwo p ℓ a = ((kummerCharMod237 p ℓ (a : ZMod p)) ^ 2) ^ j := by
  have hℓ : 0 < ℓ := hℓp.pos
  have hdvd' : ℓ ∣ p - 1 := dvd_trans (dvd_mul_left ℓ 2) hdvd
  have hw := powResidueValTwo_spec p ℓ a hℓ hp hdvd' ha
  have hψℓ : ((kummerCharMod237 p ℓ (a : ZMod p)) ^ 2) ^ ℓ = 1 := by
    rw [← pow_mul]
    exact kummerCharMod237_pow_eq_one hp hℓ hdvd ha
  exact exists_pow_of_pow_eq_one263 hℓp hw.1 hψℓ
    (hw.2.trans (kummerCharSq_eq_one_iff263 hℓp hp hdvd ha).symm)

/-- **Base-2 exact statement at `ℓ = 2`** (`p` odd prime, `4 ∣ p - 1`): the two
values lie in `μ₂ = {1, -1}` with the same `1`-fibre, hence are equal. -/
theorem powResidueValTwo_two_eq_kummerCharSq263 {p : ℕ} (hp : p.Prime)
    (hdvd : 4 ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    powResidueValTwo p 2 a = (kummerCharMod237 p 2 (a : ZMod p)) ^ 2 := by
  have hℓp : (2 : ℕ).Prime := by norm_num
  have hℓ : 0 < 2 := by norm_num
  have hdvd2 : 2 ∣ p - 1 := dvd_trans (by norm_num : (2 : ℕ) ∣ 4) hdvd
  have hw := powResidueValTwo_spec p 2 a hℓ hp hdvd2 ha
  have hχ4 : (kummerCharMod237 p 2 (a : ZMod p)) ^ (2 * 2) = 1 :=
    kummerCharMod237_pow_eq_one hp hℓ hdvd ha
  have hψ2 : ((kummerCharMod237 p 2 (a : ZMod p)) ^ 2) ^ 2 = 1 := by
    rw [← pow_mul]
    exact hχ4
  exact eq_of_sq_eq_one_of_iff263 hw.1 hψ2
    (hw.2.trans (kummerCharSq_eq_one_iff263 hℓp hp hdvd ha).symm)

end ProofGen.Erdos479
