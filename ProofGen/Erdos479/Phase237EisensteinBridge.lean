module

public import ProofGen.Erdos479.Phase237CubicSymbolMatch
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Three

/-!
# Erdős Problem 479: Phase 237 (sub-file)
## The Eisenstein bridge: `ℤ[ω] ≃+* 𝓞(ℚ(ω))`

## Source

The header of `Phase237CubicSymbolMatch.lean` recommends "connecting
`EisensteinInt226 ≃+* 𝓞(ℚ(ω))` so the match can be stated directly with
`HeightOneSpectrum` places rather than via the Eisenstein model".

## What this file proves

* `eisensteinEquivRingOfIntegers237 : EisensteinInt226 ≃+* 𝓞(ℚ(ω))` -- the
  ring equivalence between the pair model `a + bω` of `ℤ[ω]` (Phase 226) and
  the ring of integers of `CyclotomicField 3 ℚ`;
* `eisensteinEquivRingOfIntegers237_omega` : `ω = ⟨0,1⟩` maps to `ζ₃`;
* `eisensteinEquivRingOfIntegers237_ofInt` : the integer `a` maps to `a`;
* `prime_eisensteinEquivRingOfIntegers237` : primality is transported along
  the bridge (`MulEquiv.prime_iff`);
* `placeOfPrime237 π hπ` : the `HeightOneSpectrum` place of `𝓞(ℚ(ω))`
  attached to a prime `π` of `ℤ[ω]`, with
  `asIdeal = Ideal.span {e π}` (`placeOfPrime237_asIdeal`);
* `eisensteinEquiv_mul_conj237` : `e π * e π̄ = p` when `N π = p`
  (from `EisensteinInt226.mul_conj`);
* `placeOfPrime237_liesOver` : for `N π = p` the place lies over `(p)`;
* `placeOfPrime237_absNorm` : for `N π = p` and `p ≡ 1 (mod 6)` the place
  has norm `p` (`absNorm_eq_prime_of_mod_one226`);
* `cubicSymbolMatchHeckePlace237` : the fixed-place match restated at the
  `HeightOneSpectrum` place: under `IsRecipChoice224 4 χ vchoice` and
  `vchoice p = placeOfPrime237 π hπ`, `(2/π)₃ = 0 ↔ χ.localValue (placeOfPrime237 π hπ) = 1`
  (chaining `cubicSymbolMatchHecke237`).

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField

/-- The target field `ℚ(ω)` of the bridge, as a cyclotomic field. -/
abbrev K237 : Type := CyclotomicField 3 ℚ

section

/-- `ℚ(ω)` is the third cyclotomic extension of `ℚ` (local instance: instance
search does not unfold the `K237` abbreviation). -/
local instance isCyclotomicExtensionK237 : IsCyclotomicExtension {3} ℚ K237 :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

/-- The primitive cube root of unity in `ℚ(ω)`. -/
noncomputable def zeta237 : K237 := IsCyclotomicExtension.zeta 3 ℚ K237

/-- `ζ₃` is a primitive `3`-rd root of unity. -/
theorem isPrimitiveRoot_zeta237 : IsPrimitiveRoot (zeta237) 3 :=
  IsCyclotomicExtension.zeta_spec 3 ℚ K237

/-- `ζ₃` viewed as an algebraic integer. -/
noncomputable def zetaO237 : 𝓞 K237 :=
  (isPrimitiveRoot_zeta237).toInteger (k := 3)

/-- `(ζ₃ : 𝓞(ℚ(ω)))` coerces back to `ζ₃`. -/
theorem coe_zetaO237 : ((zetaO237 : 𝓞 K237) : K237) = zeta237 :=
  IsPrimitiveRoot.coe_toInteger (k := 3) (isPrimitiveRoot_zeta237)

/-- The basic relation `ζ₃² + ζ₃ + 1 = 0` in the ring of integers
(Phase 237): the third cyclotomic polynomial vanishes at `ζ₃`
(`IsCyclotomicExtension.Rat.Three.eta_sq_add_eta_add_one`). -/
theorem zetaO237_sq_add : zetaO237 ^ 2 + zetaO237 + 1 = 0 := by
  have h := IsCyclotomicExtension.Rat.Three.eta_sq_add_eta_add_one
    (isPrimitiveRoot_zeta237)
  simpa only [zetaO237, IsCyclotomicExtension.Rat.Three.coe_eta] using h

/-- `ζ₃³ = 1` in the ring of integers. -/
theorem zetaO237_pow_three : zetaO237 ^ 3 = 1 :=
  (isPrimitiveRoot_zeta237).toInteger_isPrimitiveRoot.pow_eq_one

/-- `ζ₃² = -ζ₃ - 1` in the ring of integers. -/
theorem zetaO237_sq : zetaO237 ^ 2 = -zetaO237 - 1 := by
  linear_combination zetaO237_sq_add

/-- The multiplication formula `(a + bζ)(c + dζ) = (ac - bd) + (ad + bc - bd)ζ`
in `𝓞(ℚ(ω))`, the `ζ² = -ζ - 1` relation being `zetaO237_sq_add`. -/
theorem mul_form237 (a b c d : ℤ) :
    ((a : 𝓞 K237) + (b : 𝓞 K237) * zetaO237) *
        ((c : 𝓞 K237) + (d : 𝓞 K237) * zetaO237) =
      ((a * c - b * d : ℤ) : 𝓞 K237) +
        ((a * d + b * c - b * d : ℤ) : 𝓞 K237) * zetaO237 := by
  have h := zetaO237_sq
  calc ((a : 𝓞 K237) + (b : 𝓞 K237) * zetaO237) *
        ((c : 𝓞 K237) + (d : 𝓞 K237) * zetaO237)
      = (a : 𝓞 K237) * c + ((a : 𝓞 K237) * d + b * c) * zetaO237 +
          (b * d) * zetaO237 ^ 2 := by
        ring
    _ = (a : 𝓞 K237) * c + ((a : 𝓞 K237) * d + b * c) * zetaO237 +
          (b * d) * (-zetaO237 - 1) := by rw [h]
    _ = ((a * c - b * d : ℤ) : 𝓞 K237) +
          ((a * d + b * c - b * d : ℤ) : 𝓞 K237) * zetaO237 := by
        push_cast
        ring

/-- The ring hom `ℤ[ω] → 𝓞(ℚ(ω))`, `a + bω ↦ a + bζ₃`. -/
noncomputable def eisensteinToRingOfIntegers237 : EisensteinInt226 →+* 𝓞 K237 where
  toFun x := (x.re : 𝓞 K237) + (x.im : 𝓞 K237) * zetaO237
  map_one' := by simp [EisensteinInt226.one_re, EisensteinInt226.one_im]
  map_zero' := by simp [EisensteinInt226.zero_re, EisensteinInt226.zero_im]
  map_add' := by
    intro x y
    simp only [EisensteinInt226.add_re, EisensteinInt226.add_im, Int.cast_add]
    ring
  map_mul' := by
    intro x y
    simpa only [EisensteinInt226.mul_re, EisensteinInt226.mul_im] using
      (mul_form237 x.re x.im y.re y.im).symm

/-- The value of the bridge hom at `ω = ⟨0,1⟩` is `ζ₃`. -/
theorem eisensteinToRingOfIntegers237_omega :
    eisensteinToRingOfIntegers237 ⟨0, 1⟩ = zetaO237 := by
  simp [eisensteinToRingOfIntegers237]

/-- The value of the bridge hom at an integer `a = ⟨a,0⟩` is `a`. -/
theorem eisensteinToRingOfIntegers237_ofInt (a : ℤ) :
    eisensteinToRingOfIntegers237 ⟨a, 0⟩ = (a : 𝓞 K237) := by
  simp [eisensteinToRingOfIntegers237]

/-- The bridge hom is surjective (Phase 237): `ℤ[ζ₃] = 𝓞(ℚ(ω))`
(`IsCyclotomicExtension.Rat.adjoin_singleton_eq_top`), and the range of the
hom is a subring containing `ζ₃` and the integers, hence contains `ℤ[ζ₃]`. -/
theorem surjective_eisensteinToRingOfIntegers237 :
    Function.Surjective eisensteinToRingOfIntegers237 := by
  have hspan : Algebra.adjoin ℤ ({zetaO237} : Set (𝓞 K237)) = ⊤ :=
    IsCyclotomicExtension.Rat.adjoin_singleton_eq_top (isPrimitiveRoot_zeta237)
  intro x
  have hx : x ∈ Algebra.adjoin ℤ ({zetaO237} : Set (𝓞 K237)) := by
    rw [hspan]
    exact Algebra.mem_top
  have hx' := Algebra.adjoin_induction
    (p := fun y (_ : y ∈ Algebra.adjoin ℤ ({zetaO237} : Set (𝓞 K237))) =>
      y ∈ eisensteinToRingOfIntegers237.range)
    (fun y hy => by
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨⟨0, 1⟩, eisensteinToRingOfIntegers237_omega⟩)
    (fun r => ⟨⟨r, 0⟩, eisensteinToRingOfIntegers237_ofInt r⟩)
    (fun y z _ _ hy hz => eisensteinToRingOfIntegers237.range.add_mem hy hz)
    (fun y z _ _ hy hz => eisensteinToRingOfIntegers237.range.mul_mem hy hz)
    hx
  exact hx'

/-- **The norm form vanishes (Phase 237):** if `a + bζ₃ = 0` in `𝓞(ℚ(ω))`
then `a² - ab + b² = 0`. Multiply by the conjugate `a + bζ₃²`, using
`ζ₃² = -ζ₃ - 1` and `ζ₃³ = 1`. -/
theorem norm_form_eq_zero237 {x : EisensteinInt226}
    (h : eisensteinToRingOfIntegers237 x = 0) :
    x.re ^ 2 - x.re * x.im + x.im ^ 2 = 0 := by
  have hK : (x.re : K237) + (x.im : K237) * zeta237 = 0 := by
    have h' := congrArg (algebraMap (𝓞 K237) K237) h
    simpa [eisensteinToRingOfIntegers237, coe_zetaO237] using h'
  have hζsq : zeta237 ^ 2 + zeta237 + 1 = 0 := by
    have h := congrArg (algebraMap (𝓞 K237) K237) zetaO237_sq_add
    simpa [coe_zetaO237] using h
  have hconj : (x.re : K237) ^ 2 - (x.re : K237) * x.im + (x.im : K237) ^ 2 = 0 := by
    have hprod : ((x.re : K237) + (x.im : K237) * zeta237) *
        ((x.re : K237) + (x.im : K237) * zeta237 ^ 2) = 0 := by
      rw [hK, zero_mul]
    have hexp : ((x.re : K237) + (x.im : K237) * zeta237) *
        ((x.re : K237) + (x.im : K237) * zeta237 ^ 2) =
        (x.re : K237) ^ 2 - (x.re : K237) * x.im + (x.im : K237) ^ 2 := by
      linear_combination ((x.re : K237) * x.im + (x.im : K237) ^ 2 * (zeta237 - 1)) * hζsq
    rw [hexp] at hprod
    exact hprod
  exact_mod_cast hconj

/-- The bridge hom is injective (Phase 237). -/
theorem injective_eisensteinToRingOfIntegers237 :
    Function.Injective eisensteinToRingOfIntegers237 := by
  have key : ∀ {x : EisensteinInt226}, eisensteinToRingOfIntegers237 x = 0 → x = 0 := by
    intro x h
    have hnorm : x.re ^ 2 - x.re * x.im + x.im ^ 2 = 0 := norm_form_eq_zero237 h
    have him : x.im = 0 := by
      by_contra hb
      have hb2 : 0 < x.im ^ 2 := sq_pos_of_ne_zero hb
      have h4 : 4 * (x.re ^ 2 - x.re * x.im + x.im ^ 2) =
          (2 * x.re - x.im) ^ 2 + 3 * x.im ^ 2 := by ring
      rw [hnorm] at h4
      nlinarith [sq_nonneg (2 * x.re - x.im)]
    have hre : x.re = 0 := by
      rw [him] at hnorm
      nlinarith [sq_nonneg x.re]
    exact EisensteinInt226.ext hre him
  intro x y hxy
  have h : eisensteinToRingOfIntegers237 (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have h0 := key h
  rwa [sub_eq_zero] at h0

/-- **The Eisenstein bridge (Phase 237):** the ring equivalence
`ℤ[ω] ≃+* 𝓞(ℚ(ω))`, `a + bω ↦ a + bζ₃`. -/
noncomputable def eisensteinEquivRingOfIntegers237 : EisensteinInt226 ≃+* 𝓞 K237 :=
  RingEquiv.ofBijective eisensteinToRingOfIntegers237
    ⟨injective_eisensteinToRingOfIntegers237, surjective_eisensteinToRingOfIntegers237⟩

/-- The bridge equivalence sends `ω = ⟨0,1⟩` to `ζ₃`. -/
theorem eisensteinEquivRingOfIntegers237_omega :
    eisensteinEquivRingOfIntegers237 ⟨0, 1⟩ = zetaO237 :=
  eisensteinToRingOfIntegers237_omega

/-- The bridge equivalence sends an integer `a = ⟨a,0⟩` to `a`. -/
theorem eisensteinEquivRingOfIntegers237_ofInt (a : ℤ) :
    eisensteinEquivRingOfIntegers237 ⟨a, 0⟩ = (a : 𝓞 K237) :=
  eisensteinToRingOfIntegers237_ofInt a

/-! ## The `HeightOneSpectrum` place of a prime of `ℤ[ω]` -/

/-- The image of a prime `π` of `ℤ[ω]` under the Eisenstein bridge is a prime
element of `𝓞(ℚ(ω))` (primality is transported along the ring equivalence). -/
theorem prime_eisensteinEquivRingOfIntegers237 {π : EisensteinInt226} (hπ : Prime π) :
    Prime (eisensteinEquivRingOfIntegers237 π) :=
  (MulEquiv.prime_iff eisensteinEquivRingOfIntegers237).mpr hπ

/-- **The place of a prime `π` of `ℤ[ω]`**: the `HeightOneSpectrum` element of
`𝓞(ℚ(ω))` whose underlying prime ideal is `(e π)`, where
`e : ℤ[ω] ≃+* 𝓞(ℚ(ω))` is the Eisenstein bridge. -/
noncomputable def placeOfPrime237 (π : EisensteinInt226) (hπ : Prime π) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 K237) :=
  IsDedekindDomain.HeightOneSpectrum.ofPrime
    (p := Ideal.span {eisensteinEquivRingOfIntegers237 π})
    (Ideal.prime_span_singleton_iff.mpr (prime_eisensteinEquivRingOfIntegers237 hπ))

/-- The underlying ideal of `placeOfPrime237` is `(e π)`. -/
@[simp]
theorem placeOfPrime237_asIdeal (π : EisensteinInt226) (hπ : Prime π) :
    (placeOfPrime237 π hπ).asIdeal =
      Ideal.span {eisensteinEquivRingOfIntegers237 π} := rfl

/-- `e π * e π̄ = p` when `N π = p`: the bridge sends the factorization
`π * π̄ = N π = p` (`EisensteinInt226.mul_conj`) to `𝓞(ℚ(ω))`. -/
theorem eisensteinEquiv_mul_conj237 {p : ℕ} {π : EisensteinInt226}
    (hnorm : EisensteinInt226.norm π = (p : ℤ)) :
    eisensteinEquivRingOfIntegers237 π *
        eisensteinEquivRingOfIntegers237 (EisensteinInt226.conj π) = (p : 𝓞 K237) := by
  rw [← map_mul, EisensteinInt226.mul_conj, hnorm,
    eisensteinEquivRingOfIntegers237_ofInt]
  exact Int.cast_natCast p

/-- **The place of `π` lies over `(p)`** when `N π = p`: the prime ideal
`(e π)` contains `p = e π * e π̄`. -/
theorem placeOfPrime237_liesOver {p : ℕ} (hp : p.Prime) {π : EisensteinInt226}
    (hπ : Prime π) (hnorm : EisensteinInt226.norm π = (p : ℤ)) :
    (placeOfPrime237 π hπ).asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hprime : (Ideal.span {eisensteinEquivRingOfIntegers237 π}).IsPrime :=
    (Ideal.span_singleton_prime (prime_eisensteinEquivRingOfIntegers237 hπ).ne_zero).mpr
      (prime_eisensteinEquivRingOfIntegers237 hπ)
  have hmem : (p : 𝓞 K237) ∈
      Ideal.span {eisensteinEquivRingOfIntegers237 π} := by
    rw [Ideal.mem_span_singleton]
    exact ⟨_, (eisensteinEquiv_mul_conj237 hnorm).symm⟩
  rw [placeOfPrime237_asIdeal]
  exact (mem_liesOver_span_iff (K := K237) hp hprime).mpr hmem

/-- **The norm of the place of `π`**: if `N π = p` and `p ≡ 1 (mod 6)` then
`N((e π)) = p` -- the place is split (`inertiaDeg = 1`), via
`absNorm_eq_prime_of_mod_one226` applied to the prime ideal over `p`. -/
theorem placeOfPrime237_absNorm {p : ℕ} (hp : p.Prime) (h6 : 6 ∣ p - 1)
    {π : EisensteinInt226} (hπ : Prime π) (hnorm : EisensteinInt226.norm π = (p : ℤ)) :
    Ideal.absNorm (placeOfPrime237 π hπ).asIdeal = p := by
  have hp3 : p ≠ 3 := by
    rintro rfl
    norm_num at h6
  have hmod : p % 3 = 1 := by
    have hp1 : 1 ≤ p := hp.pos
    obtain ⟨c, hc⟩ := h6
    omega
  have hprime : (Ideal.span {eisensteinEquivRingOfIntegers237 π}).IsPrime :=
    (Ideal.span_singleton_prime (prime_eisensteinEquivRingOfIntegers237 hπ).ne_zero).mpr
      (prime_eisensteinEquivRingOfIntegers237 hπ)
  have hmem : Ideal.span {eisensteinEquivRingOfIntegers237 π} ∈
      primesOverFinsetP (CyclotomicField 3 ℚ) p hp :=
    (mem_primesOverFinsetP_iff (K := CyclotomicField 3 ℚ) hp).mpr
      ⟨hprime, by
        simpa only [placeOfPrime237_asIdeal] using placeOfPrime237_liesOver hp hπ hnorm⟩
  calc Ideal.absNorm (placeOfPrime237 π hπ).asIdeal
      = Ideal.absNorm (Ideal.span {eisensteinEquivRingOfIntegers237 π}) := by
        rw [placeOfPrime237_asIdeal]
    _ = p := absNorm_eq_prime_of_mod_one226 hp hp3 hmod hmem

/-- **The fixed-place match at the `HeightOneSpectrum` place of `π`**: under a
reciprocity choice `IsRecipChoice224 4 χ vchoice` and `vchoice p = placeOfPrime237 π hπ`,
the cubic symbol of `2` vanishes iff the Hecke phase at the place is `1`
(chaining `cubicSymbolMatchHecke237`). -/
theorem cubicSymbolMatchHeckePlace237 {X : ℕ} {E : Finset ℕ}
    {χ : NumberField.HeckeCharacter (𝓞 K237) K237}
    {vchoice : ∀ p : ℕ, p ∈ apFinset169 X 3 E →
      IsDedekindDomain.HeightOneSpectrum (𝓞 K237)}
    (hchoice : IsRecipChoice224 (4 : ℤ) χ vchoice) {p : ℕ}
    (hp : p ∈ apFinset169 X 3 E) {π : EisensteinInt226} (hπ : Prime π)
    (hnorm : EisensteinInt226.norm π = (p : ℤ))
    (hplace : vchoice p hp = placeOfPrime237 π hπ) :
    EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226) π = 0 ↔
      χ.localValue (placeOfPrime237 π hπ) = 1 := by
  have h := cubicSymbolMatchHecke237 hchoice hp hπ hnorm
  rwa [hplace] at h

end

end ProofGen.Erdos479
