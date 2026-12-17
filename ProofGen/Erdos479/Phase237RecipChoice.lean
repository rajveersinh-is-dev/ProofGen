module

public import ProofGen.Erdos479.Phase237EisensteinBridge
public import ProofGen.Erdos479.Phase223Reciprocity
public import ProofGen.Erdos479.Phase224HeckeUniform
public import ProofGen.Erdos479.Phase226Reciprocity
public import ProofGen.Erdos479.Phase227CubicReciprocity
public import ProofGen.Erdos479.Phase228Discover1

/-!
# Erdős Problem 479: Phase 237 (sub-file)
## The reciprocity choice at the Eisenstein bridge place

## Source

`ProofGen/Erdos479/Phase237EisensteinBridge.lean` (the ring equivalence
`eisensteinEquivRingOfIntegers237 : ℤ[ω] ≃+* 𝓞(ℚ(ω))` and the
`HeightOneSpectrum` place `placeOfPrime237 π hπ` of a prime `π` of `ℤ[ω]`),
together with the Phase 224 reciprocity-choice datum `IsRecipChoice224`
and the Phase 224–228 cubic reciprocity files.

## What this file does

The Phase 224 datum `IsRecipChoice224 4 χ vchoice` is a conjunction of four
clauses at every AP prime `p`:

1. `Ideal.absNorm (vchoice p).asIdeal = p` (the place has norm `p`);
2. `(vchoice p).asIdeal ∣ (p)` (the place lies over `p`);
3. `χ.IsUnramifiedAt (vchoice p)` (the local unit group is in the kernel);
4. `(powResidueValC220 p 3 4)² = χ.localValue (vchoice p)` (the reciprocity
   identity, the "opaque place choice" identity `(z')² = χ(v)`).

This file fixes `vchoice` to be the Eisenstein bridge place of a split
primary prime `π` above `p` (`bridgeVchoice237`, built from the Phase 226
`SplitPrimaryHyp226`, proved in Phase 227) and separates the clauses:

* **Clauses 1 and 2 are proved** for the bridge place:
  `bridgeVchoice237_absNorm`, `bridgeVchoice237_dvd` (from the bridge's
  `placeOfPrime237_absNorm` / `placeOfPrime237_liesOver`).
* **Clause 3 is proved from the conductor support** of the Phase 223
  reciprocity input: `isUnramifiedAt_bridgeVchoice237`, assuming
  `KummerReciprocity223 3 4 χ` (an OPEN named input, Phase 223).
* **Clause 4 is isolated** as the single Prop `RecipChoiceIdentity237`
  (not an axiom): the identity `(z')² = χ(v)` at the bridge place.
  `isRecipChoice224_of_recipChoiceIdentity237` assembles the datum from
  this identity plus the place-data clauses, and
  `isRecipChoice224_bridgeVchoice237` assembles it at the bridge place with
  clauses 1–3 discharged.

## The attempt at the identity

`RecipChoiceIdentity237` is equivalent to the "Hecke summand = canonical
Kummer value" form `χ(v)² = z' ∧ χ(v)³ = 1`
(`recipChoiceIdentity237_iff_heckeValueSquareHyp237`, using only the
tree's `z'³ = 1`); this is the exact value-level reciprocity input, named
`HeckeValueSquareHyp237`. The identity implies the fixed-place match
`CubicSymbolMatch237 4 χ vchoice` (`cubicSymbolMatch237_of_recipChoiceIdentity237`),
which is the shadow the tree can reach. It cannot be proved from the Phase
228 corrected cubic reciprocity statements `CubicReciprocityZero228` /
`CubicReciprocityOne228` alone: those are statements about
`EisensteinInt226.cubicSymbol226` on primary primes and say nothing about
the Hecke value `χ.localValue`, while the identity is a statement about
which cube root of unity the Hecke value is (the `μ₃`-labelling), not only
about its `1`-fibre. Concretely, `CubicReciprocityZero228` determines only
the `1`-fibre of `z'` (`bridgeVchoice237_pow_eq_one_iff_odd_even`, §6).
The value identification is therefore the named input
`HeckeValueSquareHyp237`.

No `sorry`/`admit`/`axiom`/`native_decide` is used. Erdős 479 remains
**OPEN**; no infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField

variable {X : ℕ} {E : Finset ℕ}

/-! ## 1. The bridge prime and the bridge place above an AP prime -/

/-- A split primary prime `π` of `ℤ[ω]` above an AP prime `p`, chosen from
`SplitPrimaryHyp226` (proved in Phase 227 by
`splitPrimaryHyp226_proved227`). -/
noncomputable def bridgePrime237 (p : ℕ) (hp : p ∈ apFinset169 X 3 E) :
    EisensteinInt226 :=
  Classical.choose (EisensteinInt226.splitPrimaryHyp226_proved227 p
    (prime_and_six_dvd_of_mem_ap227 hp).1 (prime_and_six_dvd_of_mem_ap227 hp).2)

/-- The chosen bridge prime is prime. -/
theorem bridgePrime237_prime (p : ℕ) (hp : p ∈ apFinset169 X 3 E) :
    Prime (bridgePrime237 p hp) :=
  (Classical.choose_spec (EisensteinInt226.splitPrimaryHyp226_proved227 p
    (prime_and_six_dvd_of_mem_ap227 hp).1
    (prime_and_six_dvd_of_mem_ap227 hp).2)).1

/-- The chosen bridge prime is primary (`π ≡ 2 (mod 3)`). -/
theorem bridgePrime237_primary (p : ℕ) (hp : p ∈ apFinset169 X 3 E) :
    EisensteinInt226.Primary226 (bridgePrime237 p hp) :=
  (Classical.choose_spec (EisensteinInt226.splitPrimaryHyp226_proved227 p
    (prime_and_six_dvd_of_mem_ap227 hp).1
    (prime_and_six_dvd_of_mem_ap227 hp).2)).2.1

/-- The chosen bridge prime has norm `p`. -/
theorem bridgePrime237_norm (p : ℕ) (hp : p ∈ apFinset169 X 3 E) :
    EisensteinInt226.norm (bridgePrime237 p hp) = (p : ℤ) :=
  (Classical.choose_spec (EisensteinInt226.splitPrimaryHyp226_proved227 p
    (prime_and_six_dvd_of_mem_ap227 hp).1
    (prime_and_six_dvd_of_mem_ap227 hp).2)).2.2

/-- **The bridge place**: the `HeightOneSpectrum` place of `𝓞(ℚ(ω))` attached
to the chosen split primary prime above an AP prime. -/
noncomputable def bridgeVchoice237 :
    ∀ p : ℕ, p ∈ apFinset169 X 3 E →
      IsDedekindDomain.HeightOneSpectrum (𝓞 K237) :=
  fun p hp => placeOfPrime237 (bridgePrime237 p hp) (bridgePrime237_prime p hp)

/-- The bridge place is the place of the bridge prime: its underlying ideal
is `(e π)` with `e : ℤ[ω] ≃+* 𝓞(ℚ(ω))` the Eisenstein bridge. -/
@[simp]
theorem bridgeVchoice237_asIdeal (p : ℕ) (hp : p ∈ apFinset169 X 3 E) :
    (bridgeVchoice237 p hp).asIdeal =
      Ideal.span {eisensteinEquivRingOfIntegers237 (bridgePrime237 p hp)} :=
  placeOfPrime237_asIdeal _ _

/-! ## 2. The place-data clauses: norm and lying over -/

/-- The bridge place lies over `(p)` (clause 2 of `IsRecipChoice224`). -/
theorem bridgeVchoice237_liesOver (p : ℕ) (hp : p ∈ apFinset169 X 3 E) :
    (bridgeVchoice237 p hp).asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
  placeOfPrime237_liesOver (prime_and_six_dvd_of_mem_ap227 hp).1
    (bridgePrime237_prime p hp) (bridgePrime237_norm p hp)

/-- The bridge place has absolute norm `p` (clause 1 of
`IsRecipChoice224`). -/
theorem bridgeVchoice237_absNorm (p : ℕ) (hp : p ∈ apFinset169 X 3 E) :
    Ideal.absNorm (bridgeVchoice237 p hp).asIdeal = p :=
  placeOfPrime237_absNorm (prime_and_six_dvd_of_mem_ap227 hp).1
    (prime_and_six_dvd_of_mem_ap227 hp).2
    (bridgePrime237_prime p hp) (bridgePrime237_norm p hp)

/-- **The bridge place divides `(p)`** (clause 2 of `IsRecipChoice224`,
divisibility form): from `LiesOver`, `(p) ⊆ 𝔭` and `Ideal.dvd_iff_le` in the
Dedekind domain `𝓞(ℚ(ω))`. -/
theorem bridgeVchoice237_dvd (p : ℕ) (hp : p ∈ apFinset169 X 3 E) :
    (bridgeVchoice237 p hp).asIdeal ∣ Ideal.span {(p : 𝓞 K237)} := by
  rw [Ideal.dvd_iff_le]
  have hlies := bridgeVchoice237_liesOver p hp
  calc Ideal.span {(p : 𝓞 K237)}
      = Ideal.map (algebraMap ℤ (𝓞 K237)) (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.map_span]
        simp
    _ = Ideal.map (algebraMap ℤ (𝓞 K237))
          ((bridgeVchoice237 p hp).asIdeal.under ℤ) := by
        rw [hlies.over]
    _ ≤ (bridgeVchoice237 p hp).asIdeal := Ideal.map_comap_le ..

/-! ## 3. The local-unit clause from conductor support -/

/-- **The bridge place is unramified for `χ`** (clause 3 of
`IsRecipChoice224`) when `χ` satisfies the Phase 223 reciprocity input
`KummerReciprocity223 3 4 χ`: the conductor support clause says `χ` is
unramified at every place not dividing `(3·4) = (12)`, and the bridge place
above `p ≡ 1 (mod 6)` cannot divide `(12)` (else `p ∣ 12`, impossible for a
prime `p ≥ 5`). -/
theorem isUnramifiedAt_bridgeVchoice237
    {χ : NumberField.HeckeCharacter (𝓞 K237) K237}
    (hχ : KummerReciprocity223 3 4 χ) (p : ℕ) (hp : p ∈ apFinset169 X 3 E) :
    χ.IsUnramifiedAt (bridgeVchoice237 p hp) := by
  apply hχ.1
  intro hdvd
  have hle : Ideal.span {((3 : 𝓞 K237) * (4 : 𝓞 K237))} ≤
      (bridgeVchoice237 p hp).asIdeal :=
    Ideal.dvd_iff_le.mp hdvd
  have hmem : ((12 : 𝓞 K237)) ∈ (bridgeVchoice237 p hp).asIdeal := by
    have h := hle (Ideal.mem_span_singleton_self ((3 : 𝓞 K237) * (4 : 𝓞 K237)))
    simpa only [show ((3 : 𝓞 K237)) * 4 = 12 by norm_num] using h
  have hunder : (12 : ℤ) ∈ (bridgeVchoice237 p hp).asIdeal.under ℤ := by
    rw [Ideal.mem_under]
    simpa using hmem
  rw [← (bridgeVchoice237_liesOver p hp).over] at hunder
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hunder
  have hp12 : p ∣ 12 := by
    have h : (p : ℤ) ∣ 12 := ⟨c, hc⟩
    exact_mod_cast h
  have hpprime := (prime_and_six_dvd_of_mem_ap227 hp).1
  have h6 := (prime_and_six_dvd_of_mem_ap227 hp).2
  have hp23 : p = 2 ∨ p = 3 := by
    have h : p ∣ 2 ^ 2 * 3 := by
      rw [show 2 ^ 2 * 3 = 12 by norm_num]
      exact hp12
    rcases hpprime.dvd_mul.mp h with h2 | h3
    · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp
        (hpprime.dvd_of_dvd_pow h2) with h1 | h2'
      · exact absurd h1 (by have := hpprime.two_le; omega)
      · exact Or.inl h2'
    · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h3 with h1 | h3'
      · exact absurd h1 (by have := hpprime.two_le; omega)
      · exact Or.inr h3'
  rcases hp23 with rfl | rfl <;> norm_num at h6

/-! ## 4. The remaining identity and the assembly -/

/-- **The remaining reciprocity identity (Phase 237; the fourth clause of
`IsRecipChoice224`):** at each AP prime, the canonical Kummer value squared
is the Hecke value at the chosen place, `(z')² = χ(v)` with
`z' = powResidueValC220 p 3 4`. This is a `Prop`, not an axiom; it is the
opaque-place-choice identity of the Phase 224 memo. Its value-level
equivalent is `HeckeValueSquareHyp237` (see
`recipChoiceIdentity237_iff_heckeValueSquareHyp237`). -/
def RecipChoiceIdentity237
    (χ : NumberField.HeckeCharacter (𝓞 K237) K237)
    (vchoice : ∀ p : ℕ, p ∈ apFinset169 X 3 E →
      IsDedekindDomain.HeightOneSpectrum (𝓞 K237)) : Prop :=
  ∀ p (hp : p ∈ apFinset169 X 3 E),
    (powResidueValC220 p 3 (4 : ℤ)) ^ 2 = χ.localValue (vchoice p hp)

/-- **Assembly of the reciprocity choice from the identity**: given the
remaining identity and the three place-data clauses (norm, divisibility,
unramifiedness), the Phase 224 datum `IsRecipChoice224 4 χ vchoice` holds.
No clause is assumed beyond these four. -/
theorem isRecipChoice224_of_recipChoiceIdentity237
    {χ : NumberField.HeckeCharacter (𝓞 K237) K237}
    {vchoice : ∀ p : ℕ, p ∈ apFinset169 X 3 E →
      IsDedekindDomain.HeightOneSpectrum (𝓞 K237)}
    (hident : RecipChoiceIdentity237 χ vchoice)
    (hunram : ∀ p (hp : p ∈ apFinset169 X 3 E), χ.IsUnramifiedAt (vchoice p hp))
    (hnorm : ∀ p (hp : p ∈ apFinset169 X 3 E),
      Ideal.absNorm (vchoice p hp).asIdeal = p)
    (hdvd : ∀ p (hp : p ∈ apFinset169 X 3 E),
      (vchoice p hp).asIdeal ∣ Ideal.span {(p : 𝓞 K237)}) :
    IsRecipChoice224 (4 : ℤ) χ vchoice :=
  fun p hp => ⟨hnorm p hp, hdvd p hp, hunram p hp, hident p hp⟩

/-- **The reciprocity choice at the Eisenstein bridge place**: with `χ`
satisfying the Phase 223 reciprocity input, the identity at the bridge
place yields `IsRecipChoice224 4 χ bridgeVchoice237`. Clauses 1–3 are
discharged here (`bridgeVchoice237_absNorm`, `bridgeVchoice237_dvd`,
`isUnramifiedAt_bridgeVchoice237`); the identity is the only remaining
input. -/
theorem isRecipChoice224_bridgeVchoice237
    {χ : NumberField.HeckeCharacter (𝓞 K237) K237}
    (hχ : KummerReciprocity223 3 4 χ)
    (hident : RecipChoiceIdentity237 χ (bridgeVchoice237 (X := X) (E := E))) :
    IsRecipChoice224 (4 : ℤ) χ (bridgeVchoice237 (X := X) (E := E)) :=
  isRecipChoice224_of_recipChoiceIdentity237 hident
    (isUnramifiedAt_bridgeVchoice237 hχ)
    (fun p hp => bridgeVchoice237_absNorm p hp)
    (fun p hp => bridgeVchoice237_dvd p hp)

/-! ## 5. What the identity gives, and its exact value-level form -/

/-- **A cube root of unity with square `1` is `1`** (Phase 237): from
`z³ = 1` and `z² = 1`, `z = z⁴ = (z²)² = 1`. -/
theorem pow_three_eq_one_of_sq_eq_one237 {z : ℂ} (hz3 : z ^ 3 = 1)
    (hz2 : z ^ 2 = 1) : z = 1 :=
  calc z = z ^ 4 := by
        rw [show z ^ 4 = z ^ 3 * z by ring, hz3, one_mul]
    _ = (z ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hz2, one_pow]

/-- **The identity implies the fixed-place match** (Phase 237): from
`(z')² = χ(v)` and `(z')³ = 1`, the Hecke phase is `1` exactly on the Kummer
`1`-fibre, i.e. `CubicSymbolMatch237 4 χ vchoice` (the `CubicSymbolMatch237`
content of `IsRecipChoice224`, cf. `cubicSymbolMatch237_of_recipChoice`). -/
theorem cubicSymbolMatch237_of_recipChoiceIdentity237
    {χ : NumberField.HeckeCharacter (𝓞 K237) K237}
    {vchoice : ∀ p : ℕ, p ∈ apFinset169 X 3 E →
      IsDedekindDomain.HeightOneSpectrum (𝓞 K237)}
    (h : RecipChoiceIdentity237 χ vchoice) :
    CubicSymbolMatch237 (4 : ℤ) χ vchoice := by
  intro p hp
  have hpprime := (prime_and_six_dvd_of_mem_ap227 hp).1
  have h6 := (prime_and_six_dvd_of_mem_ap227 hp).2
  have hz3 : (powResidueValC220 p 3 (4 : ℤ)) ^ 3 = 1 :=
    powResidueValC220_three_four_cube227 hpprime h6 (four_intCast_ne_zero_of_mem_ap227 hp)
  rw [powResidueVal169_four_eq_one_iff_C220_237 hpprime h6]
  constructor
  · intro hz
    rw [← h p hp, hz, one_pow]
  · intro hw
    exact pow_three_eq_one_of_sq_eq_one237 hz3 (by rw [h p hp]; exact hw)

/-- **The value-level form of the identity (Phase 237; named input)**: the
Hecke value at the place is a cube root of unity whose square is the
canonical Kummer value, `χ(v)² = z' ∧ χ(v)³ = 1`. This is the classical
reciprocity statement "the Hecke character realizes the cubic residue
symbol of `2`" in the `μ₃`-labelling fixed by `powResidueValC220`; the
downstream Hecke sum `cubicPsiSum227` only uses `χ(v)² = z'`. -/
def HeckeValueSquareHyp237
    (χ : NumberField.HeckeCharacter (𝓞 K237) K237)
    (vchoice : ∀ p : ℕ, p ∈ apFinset169 X 3 E →
      IsDedekindDomain.HeightOneSpectrum (𝓞 K237)) : Prop :=
  ∀ p (hp : p ∈ apFinset169 X 3 E),
    (χ.localValue (vchoice p hp)) ^ 2 = powResidueValC220 p 3 (4 : ℤ) ∧
      (χ.localValue (vchoice p hp)) ^ 3 = 1

/-- **The identity is exactly the value-level reciprocity input** (Phase
237, proved): `RecipChoiceIdentity237 ↔ HeckeValueSquareHyp237`, using only
`z'³ = 1`. Forward: `z'² = w` gives `w² = z'⁴ = z'` and `w³ = z'⁶ = 1`.
Backward: `w² = z'`, `w³ = 1` give `z'² = (w²)² = w³·w = w`. -/
theorem recipChoiceIdentity237_iff_heckeValueSquareHyp237
    {χ : NumberField.HeckeCharacter (𝓞 K237) K237}
    {vchoice : ∀ p : ℕ, p ∈ apFinset169 X 3 E →
      IsDedekindDomain.HeightOneSpectrum (𝓞 K237)} :
    RecipChoiceIdentity237 χ vchoice ↔ HeckeValueSquareHyp237 χ vchoice := by
  constructor
  · intro h p hp
    have hz3 : (powResidueValC220 p 3 (4 : ℤ)) ^ 3 = 1 :=
      powResidueValC220_three_four_cube227
        (prime_and_six_dvd_of_mem_ap227 hp).1
        (prime_and_six_dvd_of_mem_ap227 hp).2
        (four_intCast_ne_zero_of_mem_ap227 hp)
    constructor
    · calc (χ.localValue (vchoice p hp)) ^ 2
          = ((powResidueValC220 p 3 (4 : ℤ)) ^ 2) ^ 2 := by rw [h p hp]
        _ = (powResidueValC220 p 3 (4 : ℤ)) ^ 3 *
              powResidueValC220 p 3 (4 : ℤ) := by ring
        _ = powResidueValC220 p 3 (4 : ℤ) := by rw [hz3, one_mul]
    · calc (χ.localValue (vchoice p hp)) ^ 3
          = ((powResidueValC220 p 3 (4 : ℤ)) ^ 2) ^ 3 := by rw [h p hp]
        _ = ((powResidueValC220 p 3 (4 : ℤ)) ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hz3, one_pow]
  · intro h p hp
    have hw2 := (h p hp).1
    have hw3 := (h p hp).2
    calc (powResidueValC220 p 3 (4 : ℤ)) ^ 2
        = ((χ.localValue (vchoice p hp)) ^ 2) ^ 2 := by rw [← hw2]
      _ = (χ.localValue (vchoice p hp)) ^ 3 * χ.localValue (vchoice p hp) := by ring
      _ = χ.localValue (vchoice p hp) := by rw [hw3, one_mul]

/-! ## 6. What the Phase 228 reciprocity inputs determine: the `1`-fibre only -/

/-- **The corrected Phase 228 reciprocity input determines the Kummer
`1`-fibre** (Phase 237, proved): under `CubicReciprocityZero228`, at the
bridge prime above an AP prime the canonical value is `1` exactly when the
prime is `≡ 1 (mod 2)` in coordinates, `Odd π.re ∧ Even π.im`. Chain:
`z' = 1 ↔ powResidueVal169 p 3 4 = 1 ↔ (2/π)₃ = 0 ↔ (π/2)₃ = 0 ↔
Odd π.re ∧ Even π.im`.

This is the exact shadow of the reciprocity identity that the symbol-level
inputs reach: it pins the `1`-fibre of `z'` but says nothing about the Hecke
value `χ(v)`, nor about which primitive cube root `z'` is when it is not
`1`; the identity `(z')² = χ(v)` needs that extra `μ₃`-labelling
(`HeckeValueSquareHyp237`). -/
theorem bridgeVchoice237_pow_eq_one_iff_odd_even
    (hzero : CubicReciprocityZero228) (p : ℕ) (hp : p ∈ apFinset169 X 3 E) :
    powResidueValC220 p 3 (4 : ℤ) = 1 ↔
      Odd (bridgePrime237 p hp).re ∧ Even (bridgePrime237 p hp).im := by
  have hpprime := (prime_and_six_dvd_of_mem_ap227 hp).1
  have h6 := (prime_and_six_dvd_of_mem_ap227 hp).2
  have hπ := bridgePrime237_prime p hp
  have hnorm := bridgePrime237_norm p hp
  rw [← powResidueVal169_four_eq_one_iff_C220_237 hpprime h6,
    ← cubicSymbolMatch237 hpprime h6 hπ hnorm,
    hzero (bridgePrime237 p hp) p hπ (bridgePrime237_primary p hp) hnorm hpprime h6,
    EisensteinInt226.cubicSymbol_two_eq_zero_iff226
      (not_two_dvd_of_norm_eq228 hpprime h6 hnorm)]

end ProofGen.Erdos479
