module

public import ProofGen.Erdos479.Phase237RelativeChebotarev
public import ProofGen.Erdos479.Phase228Discover1
public import ProofGen.Erdos479.Phase169AvgCheb

/-!
# Erdős Problem 479: Phase 237 (sub-file)
## The fixed-place match: ideal-level Hecke classes ↔ AP-level Kummer fibres

## Source

`research/wave4/DISC_G_kummer.md`, ranked target 8 (relative Chebotarev
`M4/ℚ(ω)`), and the "what is open" section of
`Phase237RelativeChebotarev.lean`: the prime-ideal statement alone does not
give the `D`-limit because the two nonprincipal Hecke classes over all prime
ideals are conjugate pairs (`classPair_eq237`), so a fixed-place selection
(the opaque `powResidueVal169` choice) is still needed.  That selection is the
`CubicSymbolMatch237` content of `IsRecipChoice224` (Phase 224), described
there as: at the chosen place `vchoice p` above `p`,
`(powResidueValC220 p ℓ a)² = χ.localValue (vchoice p)`.

## What this file proves

The concrete model of `𝓞(ℚ(ω))` in the tree is `EisensteinInt226 = ℤ[ω]`
(Phase 226), and a prime ideal `𝔭` over `p` is represented by a prime
`π : ℤ[ω]` with `N π = p` (splitting is proved: `exists_norm_eq_prime227`).
On that model this file proves the fixed-place match, fully:

* `powResidueVal169_three_four_eq_one_iff237` — the AP-level fibre
  `powResidueVal169 p 3 4 = 1` is the cubic-residue predicate
  `(2 : ZMod p)^((p-1)/3) = 1` (`cubicResidueTwo223`);
* `cubicSymbolMatch237` — **the fixed-place match at `a = 4`**:
  for a split prime `p ≡ 1 (mod 6)` and a prime `π` over it,
  `(2/π)₃ = 0 ↔ powResidueVal169 p 3 4 = 1` (the ideal-level cubic symbol of
  Phase 226 equals the AP-level Kummer fibre);
* `powResidueVal169_four_eq_one_iff_C220_237` — the two Kummer choices
  (`powResidueVal169`, `powResidueValC220`) have the same `1`-fibre at `4`;
* `cubicSymbolMatch237_of_recipChoice` and `CubicSymbolMatch237` — at a
  reciprocity choice datum `IsRecipChoice224 (4 : ℤ) χ vchoice` the Hecke
  phase of the chosen place is `1` exactly on the Kummer `1`-fibre
  (`heckePhaseMatch237`), so `(2/π)₃ = 0 ↔ χ(vchoice p) = 1`
  (`cubicSymbolMatchHecke237`): the ideal-level Hecke class and the AP-level
  fibre agree at each fixed place.

## General `a`

For general `a` the same dictionary is proved from scratch:
`exists_cubicWitness_of_norm_prime237`, `cubicWitness_unique_of_norm_prime237`,
`dvd_pow_cubicExp_iff237` and `cubicSymbol_zero_iff_pow237` give
`(a/π)₃ = 0 ↔ (a : ZMod p)^((p-1)/3) = 1`, and
`powResidueVal169_eq_one_iff237` / `cubicSymbolMatch_general237` identify the
`powResidueVal169` fibre with "cubic symbol trivial **and** quadratic
character trivial" (`z = 1 ↔ z² = 1 ∧ z³ = 1` for a sixth root of unity).

## What is open

The reciprocity choice datum `IsRecipChoice224` (the opaque choice of place
and the identity `(z')² = χ(v)`) is a hypothesis here, not constructed: its
existence is the open `KummerReciprocityHyp223RC` / Hecke input of the memo.
Nothing here proves `RelativeChebotarevM4Hyp237`, `DLimit237` or any density.
Erdős 479 remains **OPEN**; no infinitude is claimed.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField

/-! ## 1. The value `4` at a split prime: nonzero, and its Kummer fibre -/

/-- `4` is a unit mod a prime `p ≡ 1 (mod 6)` (Phase 237): `p ≠ 2` and
`p ∤ 4`, so `(4 : ZMod p) ≠ 0`.  This is the hypothesis needed by the
Kummer value specs, for an arbitrary exception finset. -/
theorem four_intCast_ne_zero237 {p : ℕ} (hp : p.Prime) (h6 : 6 ∣ p - 1) :
    ((4 : ℤ) : ZMod p) ≠ 0 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at h6
  have hpdvd : ¬ p ∣ 4 := by
    intro hd
    have hd' : p ∣ 2 ^ 2 := by simpa using hd
    have h2p : p ∣ 2 := hp.dvd_of_dvd_pow hd'
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h2p with h1 | h2
    · have hp2' := hp.two_le
      omega
    · exact hp2 h2
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hd
  exact hpdvd (Int.natCast_dvd_natCast.mp hd)

/-- **The `powResidueVal169` fibre at `4` is the cubic-residue predicate
(Phase 237, proved):** `powResidueVal169 p 3 4 = 1 ↔ cubicResidueTwo223 p`
(`(2 : ZMod p)^((p-1)/3) = 1`).  Proof: the spec clause
`z = 1 ↔ 4^((p-1)/6) = 1`, `4 = 2²` and `2·((p-1)/6) = (p-1)/3` (from
`6 ∣ p - 1`). -/
theorem powResidueVal169_three_four_eq_one_iff237 {p : ℕ} (hp : p.Prime)
    (h6 : 6 ∣ p - 1) :
    powResidueVal169 p 3 (4 : ℤ) = 1 ↔ cubicResidueTwo223 p := by
  have hdvd : 2 * 3 ∣ p - 1 := by
    rw [show 2 * 3 = 6 by norm_num]
    exact h6
  obtain ⟨-, hziff, -⟩ :=
    powResidueVal169_spec p 3 (4 : ℤ) (by norm_num) hp hdvd (four_intCast_ne_zero237 hp h6)
  have hdiv : 2 * ((p - 1) / 6) = (p - 1) / 3 := by
    obtain ⟨c, hc⟩ := h6
    have hp1 : 1 ≤ p := hp.pos
    omega
  rw [hziff]
  unfold cubicResidueTwo223
  have h4 : ((4 : ℤ) : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
  rw [h4, ← pow_mul, hdiv]

/-! ## 2. The fixed-place match at a split Eisenstein prime -/

/-- **The fixed-place match (Phase 237, proved):** for a split prime
`p ≡ 1 (mod 6)` and a prime `π` of `ℤ[ω] = 𝓞(ℚ(ω))` with `N π = p`
(the prime ideal `𝔭 = (π)` over `p`), the ideal-level cubic symbol of `2`
is trivial iff the AP-level Kummer value at `4` is `1`:
`(2/π)₃ = 0 ↔ powResidueVal169 p 3 4 = 1`.

Both sides are the cubic-residue predicate `(2 : ZMod p)^((p-1)/3) = 1`:
the ideal side by Phase 227's `cubicSymbol_two_eq_zero_iff_cubicResidue227`
(divisibility `π ∣ 2^e - 1 ↔ p ∣ 2^e - 1`), the AP side by
`powResidueVal169_three_four_eq_one_iff237`. -/
theorem cubicSymbolMatch237 {p : ℕ} (hp : p.Prime) (h6 : 6 ∣ p - 1)
    {π : EisensteinInt226} (hπ : Prime π)
    (hnorm : EisensteinInt226.norm π = (p : ℤ)) :
    EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226) π = 0 ↔
      powResidueVal169 p 3 (4 : ℤ) = 1 :=
  (EisensteinInt226.cubicSymbol_two_eq_zero_iff_cubicResidue227 hp h6 hπ hnorm).trans
    (powResidueVal169_three_four_eq_one_iff237 hp h6).symm

/-! ## 3. The two Kummer choices agree on the `1`-fibre at `4` -/

/-- The canonical value `powResidueValC220 p 3 4` is a cube root of unity
(Phase 237): spec clause `a = 4 → z^ℓ = 1` at `ℓ = 3`. -/
theorem powResidueValC220_four_pow_three237 {p : ℕ} (hp : p.Prime)
    (h6 : 6 ∣ p - 1) :
    (powResidueValC220 p 3 (4 : ℤ)) ^ 3 = 1 := by
  have hdvd : 2 * 3 ∣ p - 1 := by
    rw [show 2 * 3 = 6 by norm_num]
    exact h6
  exact (powResidueValC220_spec p 3 (4 : ℤ) (by norm_num) hp hdvd
    (four_intCast_ne_zero237 hp h6)).2.2.1 rfl

/-- **The two Kummer choices agree on the `1`-fibre at `4` (Phase 237,
proved):** `powResidueVal169 p 3 4 = 1 ↔ powResidueValC220 p 3 4 = 1`, both
being `4^((p-1)/6) = 1` by the shared spec clauses. -/
theorem powResidueVal169_four_eq_one_iff_C220_237 {p : ℕ} (hp : p.Prime)
    (h6 : 6 ∣ p - 1) :
    powResidueVal169 p 3 (4 : ℤ) = 1 ↔ powResidueValC220 p 3 (4 : ℤ) = 1 := by
  have hdvd : 2 * 3 ∣ p - 1 := by
    rw [show 2 * 3 = 6 by norm_num]
    exact h6
  have ha := four_intCast_ne_zero237 hp h6
  obtain ⟨-, hziff, -⟩ := powResidueVal169_spec p 3 (4 : ℤ) (by norm_num) hp hdvd ha
  obtain ⟨-, hziff', -⟩ := powResidueValC220_spec p 3 (4 : ℤ) (by norm_num) hp hdvd ha
  rw [hziff, hziff']

/-! ## 4. The Hecke phase at the chosen place -/

/-- **The fixed-place match, Hecke form (Phase 237; the `CubicSymbolMatch237`
content of `IsRecipChoice224`):** for each AP prime `p`, the Kummer
`1`-fibre at `a` coincides with the principal Hecke class of the chosen
place, `powResidueVal169 p 3 a = 1 ↔ χ.localValue (vchoice p) = 1`. -/
def CubicSymbolMatch237 {X : ℕ} {E : Finset ℕ} (a : ℤ)
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ))
    (vchoice : ∀ p : ℕ, p ∈ apFinset169 X 3 E →
      IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ))) : Prop :=
  ∀ p (hp : p ∈ apFinset169 X 3 E),
    powResidueVal169 p 3 a = 1 ↔ χ.localValue (vchoice p hp) = 1

/-- **A reciprocity choice gives the fixed-place match at `a = 4`
(Phase 237, proved):** `IsRecipChoice224 4 χ vchoice` implies
`CubicSymbolMatch237 4 χ vchoice`.  At the chosen place
`(powResidueValC220 p 3 4)² = χ.localValue` (`IsRecipChoice224`) and
`(powResidueValC220 p 3 4)³ = 1`, so the Hecke phase is `1` iff the Kummer
value is `1`; then `powResidueVal169_four_eq_one_iff_C220_237`. -/
theorem cubicSymbolMatch237_of_recipChoice {X : ℕ} {E : Finset ℕ}
    {χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)}
    {vchoice : ∀ p : ℕ, p ∈ apFinset169 X 3 E →
      IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ))}
    (hchoice : IsRecipChoice224 (4 : ℤ) χ vchoice) :
    CubicSymbolMatch237 (4 : ℤ) χ vchoice := by
  intro p hp
  obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
  have h6 : 6 ∣ p - 1 := hdvd
  have hz3 : (powResidueValC220 p 3 (4 : ℤ)) ^ 3 = 1 :=
    powResidueValC220_four_pow_three237 hpprime h6
  have hsq : (powResidueValC220 p 3 (4 : ℤ)) ^ 2 = χ.localValue (vchoice p hp) :=
    (hchoice p hp).2.2.2
  rw [powResidueVal169_four_eq_one_iff_C220_237 hpprime h6]
  constructor
  · intro hz
    rw [← hsq, hz, one_pow]
  · intro hv
    have hv2 : (powResidueValC220 p 3 (4 : ℤ)) ^ 2 = 1 := hsq.trans hv
    calc powResidueValC220 p 3 (4 : ℤ)
        = 1 * powResidueValC220 p 3 (4 : ℤ) := (one_mul _).symm
      _ = (powResidueValC220 p 3 (4 : ℤ)) ^ 2 * powResidueValC220 p 3 (4 : ℤ) := by
            rw [hv2]
      _ = (powResidueValC220 p 3 (4 : ℤ)) ^ 3 := (pow_succ _ 2).symm
      _ = 1 := hz3

/-- **The Hecke phase is `1` on the Kummer `1`-fibre (Phase 237, proved):**
for `IsRecipChoice224 4 χ vchoice` and `p` in the AP set,
`χ.localValue (vchoice p) = 1 ↔ powResidueVal169 p 3 4 = 1`. -/
theorem heckePhaseMatch237 {X : ℕ} {E : Finset ℕ}
    {χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)}
    {vchoice : ∀ p : ℕ, p ∈ apFinset169 X 3 E →
      IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ))}
    (hchoice : IsRecipChoice224 (4 : ℤ) χ vchoice) {p : ℕ}
    (hp : p ∈ apFinset169 X 3 E) :
    χ.localValue (vchoice p hp) = 1 ↔ powResidueVal169 p 3 (4 : ℤ) = 1 :=
  (cubicSymbolMatch237_of_recipChoice hchoice p hp).symm

/-- **Ideal-level cubic symbol = Hecke class at the fixed place (Phase 237,
proved):** for `IsRecipChoice224 4 χ vchoice`, `p` in the AP set, and a
prime `π` over `p`, `(2/π)₃ = 0 ↔ χ.localValue (vchoice p) = 1`.  Chains
`cubicSymbolMatch237` with `heckePhaseMatch237`. -/
theorem cubicSymbolMatchHecke237 {X : ℕ} {E : Finset ℕ}
    {χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ)) (CyclotomicField 3 ℚ)}
    {vchoice : ∀ p : ℕ, p ∈ apFinset169 X 3 E →
      IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ))}
    (hchoice : IsRecipChoice224 (4 : ℤ) χ vchoice) {p : ℕ}
    (hp : p ∈ apFinset169 X 3 E) {π : EisensteinInt226} (hπ : Prime π)
    (hnorm : EisensteinInt226.norm π = (p : ℤ)) :
    EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226) π = 0 ↔
      χ.localValue (vchoice p hp) = 1 := by
  obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
  exact (cubicSymbolMatch237 hpprime hdvd hπ hnorm).trans
    (cubicSymbolMatch237_of_recipChoice hchoice p hp)

/-! ## 5. General `a`: witness existence, uniqueness, and the symbol criterion -/

/-- `(ofInt a)^k - 1 = ofInt (a^k - 1)` (Phase 237): the integer of `ℤ[ω]`
is a ring hom. -/
theorem ofInt_pow_sub_one237 (a : ℤ) (k : ℕ) :
    EisensteinInt226.ofInt (a ^ k - 1) = EisensteinInt226.ofInt a ^ k - 1 := by
  simp only [EisensteinInt226.ofInt_eq_intCast226, Int.cast_sub, Int.cast_pow, Int.cast_one]

set_option linter.style.haveILetI false in
/-- **Existence of a cubic witness for arbitrary `a` at a split place
(Phase 237, proved):** if `p ≡ 1 (mod 6)` is prime, `π` is prime with
`N π = p`, and `p ∤ a`, then `a^((p-1)/3) ≡ ω^j (mod π)` for some `j < 3`.
Proof: `π ∣ p` and Fermat `p ∣ a^(p-1) - 1`, so `π ∣ β³ - 1` with
`β = a^((p-1)/3)`; factor `β³ - 1 = (β-1)(β-ω)(β-ω²)` and use primeness
of `π`.  Generalizes Phase 227's `exists_cubicWitness_two_of_norm_prime227`. -/
theorem exists_cubicWitness_of_norm_prime237 {π : EisensteinInt226} {p : ℕ}
    (hp : p.Prime) (h6 : 6 ∣ p - 1) (hπ : Prime π)
    (hnorm : EisensteinInt226.norm π = (p : ℤ)) {a : ℤ}
    (ha : (a : ZMod p) ≠ 0) :
    ∃ j : ℕ, j < 3 ∧ EisensteinInt226.CubicWitness226 (EisensteinInt226.ofInt a) π j := by
  have hexp : EisensteinInt226.cubicExp226 π = (p - 1) / 3 :=
    EisensteinInt226.cubicExp_eq_of_norm227 hnorm
  have h3e : 3 * EisensteinInt226.cubicExp226 π = p - 1 := by
    rw [hexp]
    obtain ⟨c, hc⟩ := h6
    have hp1 : 1 ≤ p := hp.pos
    omega
  have hfermat : (a : ZMod p) ^ (p - 1) = 1 := by
    haveI : Fact p.Prime := ⟨hp⟩
    exact ZMod.pow_card_sub_one_eq_one ha
  have hdvd : (p : ℤ) ∣ a ^ (p - 1) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hfermat]
    simp
  have hdvdpow : π ∣ EisensteinInt226.ofInt a ^ (p - 1) - 1 := by
    rw [← ofInt_pow_sub_one237 a (p - 1)]
    exact dvd_trans (EisensteinInt226.dvd_ofInt_of_norm_eq227 hnorm)
      (EisensteinInt226.ofInt_dvd_iff227.mpr ⟨hdvd, dvd_zero _⟩)
  have hβ : π ∣ (EisensteinInt226.ofInt a ^ EisensteinInt226.cubicExp226 π) ^ 3 - 1 := by
    have heq : (EisensteinInt226.ofInt a ^ EisensteinInt226.cubicExp226 π) ^ 3 =
        EisensteinInt226.ofInt a ^ (p - 1) := by
      rw [← pow_mul, mul_comm (EisensteinInt226.cubicExp226 π) 3, h3e]
    rw [heq]
    exact hdvdpow
  rw [EisensteinInt226.cube_sub_one_factor227] at hβ
  rcases hπ.dvd_or_dvd hβ with h | h
  · rcases hπ.dvd_or_dvd h with h1 | h1
    · exact ⟨0, by norm_num, by simpa [EisensteinInt226.CubicWitness226] using h1⟩
    · exact ⟨1, by norm_num, by simpa [EisensteinInt226.CubicWitness226] using h1⟩
  · exact ⟨2, by norm_num, by simpa [EisensteinInt226.CubicWitness226] using h⟩

/-- **Uniqueness of the cubic witness at a split place (Phase 237, proved):**
two witnesses differ by a multiple of `π` dividing a difference of cube roots
of unity (all of norm `3`), while `N π = p ∤ 3`.  The same norm argument as
Phase 227's `cubicWitness_two_unique_of_norm_prime227`, for general `a`. -/
theorem cubicWitness_unique_of_norm_prime237 {π : EisensteinInt226} {p : ℕ}
    (hp : p.Prime) (h6 : 6 ∣ p - 1) (hnorm : EisensteinInt226.norm π = (p : ℤ))
    {a : ℤ} {j k : ℕ} (hj : j < 3) (hk : k < 3)
    (hwj : EisensteinInt226.CubicWitness226 (EisensteinInt226.ofInt a) π j)
    (hwk : EisensteinInt226.CubicWitness226 (EisensteinInt226.ofInt a) π k) : j = k := by
  have hdvd : π ∣ EisensteinInt226.omega ^ k - EisensteinInt226.omega ^ j := by
    have h := dvd_sub hwj hwk
    have heq : (EisensteinInt226.ofInt a ^ EisensteinInt226.cubicExp226 π -
          EisensteinInt226.omega ^ j) -
        (EisensteinInt226.ofInt a ^ EisensteinInt226.cubicExp226 π -
          EisensteinInt226.omega ^ k) =
        EisensteinInt226.omega ^ k - EisensteinInt226.omega ^ j := by abel
    rwa [heq] at h
  interval_cases j <;> interval_cases k
  all_goals try rfl
  all_goals
    have hnormdvd := EisensteinInt226.norm_dvd_of_dvd226 hdvd
    rw [hnorm] at hnormdvd
    norm_num [EisensteinInt226.norm, pow_succ, pow_two, EisensteinInt226.sub_re,
      EisensteinInt226.sub_im, EisensteinInt226.mul_re, EisensteinInt226.mul_im,
      EisensteinInt226.omega_re, EisensteinInt226.omega_im, EisensteinInt226.one_re,
      EisensteinInt226.one_im] at hnormdvd
    obtain ⟨c, hc⟩ := hnormdvd
    have hp3 : p ∣ 3 := by
      refine ⟨c.natAbs, ?_⟩
      have hcc := congrArg Int.natAbs hc
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hcc
      exact hcc
    rcases (show Nat.Prime 3 by norm_num).eq_one_or_self_of_dvd p hp3 with h1 | h3
    · have hp2 := hp.two_le
      omega
    · obtain ⟨c, hc⟩ := h6
      have hppos : 1 ≤ p := hp.pos
      omega

/-- **Congruence bridge for general `a` (Phase 237, proved):**
`π ∣ a^e - 1` in `ℤ[ω]` iff `p ∣ a^e - 1` in `ℤ`, where
`e = cubicExp226 π` and `N π = p` is prime.  Forward: take norms
(`p ∣ (a^e-1)²`, hence `p ∣ a^e-1`).  Backward: `π ∣ p`. -/
theorem dvd_pow_cubicExp_iff237 {π : EisensteinInt226} {p : ℕ}
    (hp : p.Prime) (hnorm : EisensteinInt226.norm π = (p : ℤ)) {a : ℤ} :
    π ∣ EisensteinInt226.ofInt a ^ EisensteinInt226.cubicExp226 π - 1 ↔
      (p : ℤ) ∣ a ^ EisensteinInt226.cubicExp226 π - 1 := by
  constructor
  · intro h
    rw [← ofInt_pow_sub_one237] at h
    have hd := EisensteinInt226.norm_dvd_of_dvd226 h
    rw [hnorm, EisensteinInt226.norm_ofInt] at hd
    exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd
  · intro h
    rw [← ofInt_pow_sub_one237]
    exact dvd_trans (EisensteinInt226.dvd_ofInt_of_norm_eq227 hnorm)
      (EisensteinInt226.ofInt_dvd_iff227.mpr ⟨h, dvd_zero _⟩)

/-- **Fixed-place match for the cubic symbol, general `a` (Phase 237,
proved):** for a split prime `p ≡ 1 (mod 6)`, a prime `π` with `N π = p`, and
`p ∤ a`, the cubic symbol `(a/π)₃` is trivial iff
`(a : ZMod p)^((p-1)/3) = 1`.  Via existence+uniqueness of witnesses and the
bridge `dvd_pow_cubicExp_iff237`; generalizes Phase 227's
`cubicSymbol_two_eq_zero_iff_cubicResidue227`. -/
theorem cubicSymbol_zero_iff_pow237 {π : EisensteinInt226} {p : ℕ}
    (hp : p.Prime) (h6 : 6 ∣ p - 1) (hπ : Prime π)
    (hnorm : EisensteinInt226.norm π = (p : ℤ)) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    EisensteinInt226.cubicSymbol226 (EisensteinInt226.ofInt a) π = 0 ↔
      (a : ZMod p) ^ ((p - 1) / 3) = 1 := by
  have hex := exists_cubicWitness_of_norm_prime237 hp h6 hπ hnorm ha
  have hw0iff : EisensteinInt226.cubicSymbol226 (EisensteinInt226.ofInt a) π = 0 ↔
      EisensteinInt226.CubicWitness226 (EisensteinInt226.ofInt a) π 0 := by
    constructor
    · intro hsym
      obtain ⟨hwsym, hltsym⟩ := EisensteinInt226.cubicSymbol_spec226 hex
      have hval : (EisensteinInt226.cubicSymbol226 (EisensteinInt226.ofInt a) π).val = 0 := by
        rw [hsym]
        rfl
      rwa [hval] at hwsym
    · intro hw0
      have h := EisensteinInt226.cubicSymbol_eq_of_witness_unique226 (by norm_num) hw0
        (fun k hk hwk => cubicWitness_unique_of_norm_prime237 hp h6 hnorm
          hk (by norm_num) hwk hw0)
      simpa using h
  have hw0dvd : EisensteinInt226.CubicWitness226 (EisensteinInt226.ofInt a) π 0 ↔
      π ∣ EisensteinInt226.ofInt a ^ EisensteinInt226.cubicExp226 π - 1 := by
    simp [EisensteinInt226.CubicWitness226]
  rw [hw0iff, hw0dvd, dvd_pow_cubicExp_iff237 hp hnorm]
  have hexp : EisensteinInt226.cubicExp226 π = (p - 1) / 3 :=
    EisensteinInt226.cubicExp_eq_of_norm227 hnorm
  rw [hexp]
  constructor
  · intro hdvd
    have hz : (((a : ℤ) ^ ((p - 1) / 3) - 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    have hz2 : (a : ZMod p) ^ ((p - 1) / 3) - 1 = 0 := by
      push_cast at hz
      exact hz
    exact sub_eq_zero.mp hz2
  · intro hpow
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [hpow]
    simp

/-- **The Kummer fibre `z = 1` is the intersection of the cubic and quadratic
principal classes (Phase 237, proved):** for `z = powResidueVal169 p 3 a` and
`w = a^((p-1)/6)` one has `z = 1 ↔ w = 1 ↔ w² = 1 ∧ w³ = 1`, i.e.
`z = 1 ↔ a^((p-1)/3) = 1 ∧ a^((p-1)/2) = 1`. -/
theorem powResidueVal169_eq_one_iff237 {p : ℕ} (hp : p.Prime) (h6 : 6 ∣ p - 1)
    {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    powResidueVal169 p 3 a = 1 ↔
      (a : ZMod p) ^ ((p - 1) / 3) = 1 ∧ (a : ZMod p) ^ ((p - 1) / 2) = 1 := by
  have hdvd : 2 * 3 ∣ p - 1 := by
    rw [show 2 * 3 = 6 by norm_num]
    exact h6
  obtain ⟨-, hziff, -⟩ := powResidueVal169_spec p 3 a (by norm_num) hp hdvd ha
  have hdiv3 : ((p - 1) / 6) * 2 = (p - 1) / 3 := by
    obtain ⟨c, hc⟩ := h6
    have hp1 : 1 ≤ p := hp.pos
    omega
  have hdiv2 : ((p - 1) / 6) * 3 = (p - 1) / 2 := by
    obtain ⟨c, hc⟩ := h6
    have hp1 : 1 ≤ p := hp.pos
    omega
  rw [hziff]
  constructor
  · intro h
    exact ⟨by rw [← hdiv3, pow_mul, h, one_pow],
      by rw [← hdiv2, pow_mul, h, one_pow]⟩
  · rintro ⟨h2, h3⟩
    calc (a : ZMod p) ^ ((p - 1) / 6)
        = (a : ZMod p) ^ ((p - 1) / 6) * 1 := (mul_one _).symm
      _ = (a : ZMod p) ^ ((p - 1) / 6) * ((a : ZMod p) ^ ((p - 1) / 6)) ^ 2 := by
            rw [← pow_mul, hdiv3, h2, mul_one]
      _ = ((a : ZMod p) ^ ((p - 1) / 6)) ^ 3 := by ring
      _ = 1 := by
            rw [← pow_mul, hdiv2, h3]

/-- **The fixed-place match, general `a` (Phase 237, proved):** for a split
prime `p ≡ 1 (mod 6)`, a prime `π` over `p`, and `p ∤ a`, the AP-level
Kummer fibre is the cubic symbol's principal class intersected with the
quadratic character's principal class:
`powResidueVal169 p 3 a = 1 ↔ (a/π)₃ = 0 ∧ (a : ZMod p)^((p-1)/2) = 1`. -/
theorem cubicSymbolMatch_general237 {π : EisensteinInt226} {p : ℕ}
    (hp : p.Prime) (h6 : 6 ∣ p - 1) (hπ : Prime π)
    (hnorm : EisensteinInt226.norm π = (p : ℤ)) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    powResidueVal169 p 3 a = 1 ↔
      EisensteinInt226.cubicSymbol226 (EisensteinInt226.ofInt a) π = 0 ∧
        (a : ZMod p) ^ ((p - 1) / 2) = 1 := by
  rw [powResidueVal169_eq_one_iff237 hp h6 ha,
    cubicSymbol_zero_iff_pow237 hp h6 hπ hnorm ha]

/-! ## 6. Finite witness: the match at `p = 43`, `π = -1 + 6ω` -/

/-- Finite witness (Phase 237): `powResidueVal169 43 3 4 = 1` (since
`2^14 ≡ 1 (mod 43)`), the principal Kummer class at `p = 43`. -/
theorem powResidueVal169_fortythree237 : powResidueVal169 43 3 (4 : ℤ) = 1 := by
  have hdvd : 2 * 3 ∣ 43 - 1 := by norm_num
  have ha : ((4 : ℤ) : ZMod 43) ≠ 0 := by decide
  exact (powResidueVal169_spec 43 3 (4 : ℤ) (by norm_num) (by norm_num) hdvd ha).2.1.mpr
    (by decide)

/-- Finite witness (Phase 237): the fixed-place match is non-vacuous at
`p = 43`, `π = -1 + 6ω`: `(2/π)₃ = 0` and `powResidueVal169 43 3 4 = 1`
(both sides of `cubicSymbolMatch237`). -/
theorem cubicSymbolMatch_fortythree237 :
    EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226) (⟨-1, 6⟩ : EisensteinInt226) = 0 ∧
      powResidueVal169 43 3 (4 : ℤ) = 1 := by
  have hπ : Prime (⟨-1, 6⟩ : EisensteinInt226) :=
    EisensteinInt226.prime_of_norm_eq_natPrime226 (p := 43) (by norm_num)
      (by norm_num [EisensteinInt226.norm_mk])
  have hnorm : EisensteinInt226.norm (⟨-1, 6⟩ : EisensteinInt226) = ((43 : ℕ) : ℤ) := by
    norm_num [EisensteinInt226.norm_mk]
  exact ⟨(cubicSymbolMatch237 (p := 43) (by norm_num) (by norm_num) hπ hnorm).mpr
    powResidueVal169_fortythree237, powResidueVal169_fortythree237⟩

end ProofGen.Erdos479
