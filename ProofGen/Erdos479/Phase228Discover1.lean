module

public import ProofGen.Erdos479.Phase227CubicReciprocity

/-!
# Phase 228 (Discover1) — `CubicReciprocityZero227` / `One227` are false as stated; primary correction

## Exact reading of the Phase 227 definitions

`CubicReciprocityZero227` and `CubicReciprocityOne227`
(`Phase227CubicReciprocity.lean:715-727`) quantify over **every** prime
`π` with `norm π = (p : ℤ)`, `p` prime, `6 ∣ p - 1`. There is **no**
`Primary226 π` hypothesis. (Phase 226's `CubicReciprocityHyp226`, by
contrast, does assume `Primary226 π`.)

The guess "both sides are always false" is wrong under these
definitions: symbol `0` at the denominator `2` means `π ≡ 1 (mod 2)`
(value `1`), which happens, e.g. for `π = -1 + 6ω` above `43`
(`cubicSymbol_neg_one_six_two_eq_zero226`, Phase 226); and symbol `0`
at the denominator `π` means `2` is a cubic residue mod `p`, which
also happens at `p = 43` (`2^14 ≡ 1 (mod 43)`). What is true is that
each side alone can be `0`, `1`, or `2` (Phase 227 trichotomy).

## Main discovery (proved): both 227 statements are false

The missing primarity hypothesis is load-bearing. The element
`π₁ = ⟨-6, -7⟩ = ω · ⟨-1, 6⟩` is an associate of the primary prime
`⟨-1, 6⟩` above `43`, with `N π₁ = 43`, but `π₁` is not primary
(`re π₁ = -6 ≢ 2 (mod 3)`). For `π₁`:

* `(2/π₁)₃ = 0`: by Phase 227's criterion
  `cubicSymbol_two_eq_zero_iff_cubicResidue227`, since
  `cubicResidueTwo223 43` (`2^14 ≡ 1 (mod 43)`, finite check). The
  denominator-side symbol only sees the ideal `(π₁) = (⟨-1,6⟩)`, so
  it agrees with the primary associate, for which both sides are `0`.
* `(π₁/2)₃ = 1`: by Phase 227's criterion
  `cubicSymbol_two_eq_one_iff227`, since `re π₁` is even and
  `im π₁` is odd.

Hence `CubicReciprocityZero227` would give `0 = 0 ↔ 1 = 0`, and
`CubicReciprocityOne227` would give `0 = 1 ↔ 1 = 1`; both are false
(`not_CubicReciprocityZero227_228`, `not_CubicReciprocityOne227_228`
below). In words: multiplying `π` by the unit `ω` fixes `(2/π)₃`
(associated denominators, same norm/exponent) but cycles
`(π/2)₃` through `0, 1, 2` (the nonzero elements of `𝔽₄`), so no
unrestricted `(2/π)₃ = (π/2)₃` (nor its `0`- or `1`-shadow) can hold
for all associates. Phase 227's bridge
`cubicReciprocityHyp224_of_227` is therefore conditioned on false
hypotheses; its proof only ever applies them at primary primes, so
the repair below (§3) restores the bridge with `Primary226`
reinstated. No other Phase 227 result is affected (the criteria and
`cubicReciprocity_eq_iff_zero_one227` are per-`π` statements with
existence/uniqueness hypotheses, all intact).

## Corrected statements (§2–§3, proved reductions; the inputs remain OPEN)

`CubicReciprocityZero228` / `CubicReciprocityOne228` are the Phase 227
statements with `Prime π → Primary226 π` restored. Proved here,
per split prime `π` (norm `p`, `p ≡ 1 (mod 6)` prime), using only
Phase 226/227 criteria:

* **Zero, arithmetic form:** `(2/π)₃ = 0 ↔ (π/2)₃ = 0` for primary
  `π` is equivalent to
  `cubicResidueTwo223 p ↔ Odd π.re ∧ Even π.im`
  (`cubicReciprocityZero228_iff228`).
* **One, divisibility form:** `(2/π)₃ = 1 ↔ (π/2)₃ = 1` for primary
  `π` is equivalent to `π ∣ 2^((p-1)/3) - ω ↔ Even π.re ∧ Odd π.im`
  (`cubicReciprocityOne228_iff228`, `cubicWitness_one_iff_dvd228`).

And the repaired bridge: the corrected zero+one inputs imply
`CubicReciprocityHyp224`, hence `EisensteinCubicFormInput223`
(`cubicReciprocityHyp224_of_228`, `eisensteinCubicFormInput223_of_228`),
by Phase 227's argument with primarity supplied where it is used
(split primary above `p` in the forward direction; the
representative `⟨a, b⟩` itself in the backward direction, where
`a ≡ 2 (mod 3)` and `6 ∣ b` say `⟨a, b⟩` is primary).

The corrected zero/one statements themselves — cubic reciprocity for
the primary pair `(π, 2)`, equivalently the classical criterion
"`2` cubic residue mod `p` iff `π ≡ 1 (mod 2)`" for the primary
`π` above `p`, equivalently (via Phase 224) `p = x² + 27y²` — are
**not** proved here and remain Tier B OPEN. There is no shortcut via
"`p mod` small numbers": Phase 223 proved no predicate of `p % 9`
decides cubic residuacity of `2`
(`not_exists_mod9_decides_cubic223`, witnesses `7` and `43`), so the
representation/parity content is essential. No infinitude is
claimed; Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The counterexample: an associate of the primary prime above 43 -/

/-- The associate `π₁ = ⟨-6, -7⟩ = ω·⟨-1, 6⟩` has norm `43`
(Phase 228, finite check): `36 - 42 + 49 = 43`. -/
theorem norm_counterexample228 :
    EisensteinInt226.norm (⟨-6, -7⟩ : EisensteinInt226) = ((43 : ℕ) : ℤ) := by
  norm_num [EisensteinInt226.norm_mk]

/-- `π₁ = ⟨-6, -7⟩` is prime in `ℤ[ω]` (Phase 228): its norm is the
rational prime `43` (`prime_of_norm_eq_natPrime226`, Phase 226). -/
theorem prime_counterexample228 :
    Prime (⟨-6, -7⟩ : EisensteinInt226) :=
  EisensteinInt226.prime_of_norm_eq_natPrime226 (p := 43) (by norm_num)
    (by simp [norm_counterexample228])

/-- `π₁` is **not** primary (Phase 228): `re π₁ = -6 ≢ 2 (mod 3)`.
This is the hypothesis whose absence from the Phase 227 definitions
makes those statements false. -/
theorem not_primary_counterexample228 :
    ¬ EisensteinInt226.Primary226 (⟨-6, -7⟩ : EisensteinInt226) := by
  intro h
  have hre := h.1
  unfold Int.ModEq at hre
  norm_num at hre

/-- `π₁` is the associate `ω · ⟨-1, 6⟩` of the primary prime above
`43` (Phase 228, coordinate identity). -/
theorem counterex_eq_omega_mul228 :
    (⟨-6, -7⟩ : EisensteinInt226) =
      EisensteinInt226.omega * (⟨-1, 6⟩ : EisensteinInt226) := by
  ext <;> simp [EisensteinInt226.mul_re, EisensteinInt226.mul_im,
    EisensteinInt226.omega_re, EisensteinInt226.omega_im]

/-- `2` is a cubic residue mod `43` (Phase 228, finite check, as in
Phase 223): `(2 : ZMod 43)^14 = 1`. -/
theorem cubicResidueTwo223_fortythree228 : cubicResidueTwo223 43 := by
  show (2 : ZMod 43) ^ ((43 - 1) / 3) = 1
  decide

/-- `2 ∤ π₁` in `ℤ[ω]` (Phase 228): `N π₁ = 43 ≡ 1 (mod 6)` is prime
(`not_two_dvd_of_norm_natAbs_prime226`, Phase 226). -/
theorem not_two_dvd_counterexample228 :
    ¬ (2 : EisensteinInt226) ∣ (⟨-6, -7⟩ : EisensteinInt226) :=
  EisensteinInt226.not_two_dvd_of_norm_natAbs_prime226 (p := 43) (by norm_num)
    (by norm_num) (by simp [norm_counterexample228])

/-- **Left side at the counterexample (Phase 228, proved):**
`(2/π₁)₃ = 0`, by Phase 227's corrected criterion
`cubicSymbol_two_eq_zero_iff_cubicResidue227` and
`2^14 ≡ 1 (mod 43)`. -/
theorem cubicSymbol_two_counterexample_eq_zero228 :
    EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226)
      (⟨-6, -7⟩ : EisensteinInt226) = 0 :=
  (EisensteinInt226.cubicSymbol_two_eq_zero_iff_cubicResidue227 (p := 43)
    (by norm_num) (by norm_num) prime_counterexample228
    norm_counterexample228).mpr cubicResidueTwo223_fortythree228

/-- **Right side at the counterexample (Phase 228, proved):**
`(π₁/2)₃ = 1`, by Phase 227's criterion
`cubicSymbol_two_eq_one_iff227` (`re π₁` even, `im π₁` odd). -/
theorem cubicSymbol_counterexample_two_eq_one228 :
    EisensteinInt226.cubicSymbol226 (⟨-6, -7⟩ : EisensteinInt226)
      (2 : EisensteinInt226) = 1 :=
  (EisensteinInt226.cubicSymbol_two_eq_one_iff227
    not_two_dvd_counterexample228).mpr ⟨⟨-3, by norm_num⟩, ⟨-4, by norm_num⟩⟩

/-- **Right side at the counterexample is nonzero (Phase 228).** -/
theorem cubicSymbol_counterexample_two_ne_zero228 :
    EisensteinInt226.cubicSymbol226 (⟨-6, -7⟩ : EisensteinInt226)
      (2 : EisensteinInt226) ≠ 0 := by
  rw [cubicSymbol_counterexample_two_eq_one228]
  exact (by decide : ¬ ((1 : ZMod 3) = 0))

/-- The primary associate `⟨-1, 6⟩` really does have `(2/π)₃ = 0`
(Phase 228): same criterion as for `π₁`; combined with Phase 226's
`(⟨-1,6⟩/2)₃ = 0` (`cubicSymbol_neg_one_six_two_eq_zero226`), the
zero-equivalence holds at the primary prime but fails at its
associate `π₁`. -/
theorem cubicSymbol_two_neg_one_six_eq_zero228 :
    EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226)
      (⟨-1, 6⟩ : EisensteinInt226) = 0 := by
  have hprime : Prime (⟨-1, 6⟩ : EisensteinInt226) :=
    EisensteinInt226.prime_of_norm_eq_natPrime226 (p := 43) (by norm_num)
      (by norm_num [EisensteinInt226.norm_mk])
  have hnorm : EisensteinInt226.norm (⟨-1, 6⟩ : EisensteinInt226) = ((43 : ℕ) : ℤ) := by
    norm_num [EisensteinInt226.norm_mk]
  exact (EisensteinInt226.cubicSymbol_two_eq_zero_iff_cubicResidue227 (p := 43)
    (by norm_num) (by norm_num) hprime hnorm).mpr cubicResidueTwo223_fortythree228

/-- **`CubicReciprocityZero227` is false (Phase 228, proved):** at
`π₁ = ⟨-6, -7⟩`, `p = 43`, the left side `(2/π₁)₃ = 0` holds but the
right side `(π₁/2)₃ = 0` fails (it equals `1`). The Phase 227
statement quantifies over all primes above `p` with no primarity
requirement; the associate `π₁` of the primary prime `⟨-1, 6⟩`
refutes it. -/
theorem not_CubicReciprocityZero227_228 : ¬ CubicReciprocityZero227 := by
  intro h
  have hiff := h (⟨-6, -7⟩ : EisensteinInt226) 43 prime_counterexample228
    norm_counterexample228 (by norm_num) (by norm_num)
  exact cubicSymbol_counterexample_two_ne_zero228
    (hiff.mp cubicSymbol_two_counterexample_eq_zero228)

/-- **`CubicReciprocityOne227` is false (Phase 228, proved):** at the
same `π₁`, `p = 43`, the left side `(2/π₁)₃ = 1` fails (it equals
`0`) but the right side `(π₁/2)₃ = 1` holds. -/
theorem not_CubicReciprocityOne227_228 : ¬ CubicReciprocityOne227 := by
  intro h
  have hiff := h (⟨-6, -7⟩ : EisensteinInt226) 43 prime_counterexample228
    norm_counterexample228 (by norm_num) (by norm_num)
  have h10 := hiff.mpr cubicSymbol_counterexample_two_eq_one228
  rw [cubicSymbol_two_counterexample_eq_zero228] at h10
  exact (by decide : ¬ ((0 : ZMod 3) = 1)) h10

/-! ## 2. Corrected (primary-restricted) statements and arithmetic forms -/

/-- **Corrected zero case (Phase 228; named, OPEN, Tier B):** Phase
227's `CubicReciprocityZero227` with `Primary226 π` restored. For
every *primary* split prime `π` (`Nπ = p ≡ 1 (mod 6)` prime),
`(2/π)₃ = 0 ↔ (π/2)₃ = 0`. This is the classical cubic reciprocity
law for the primary pair `(π, 2)` at the value `0`; it is not proved
here (see `not_CubicReciprocityZero227_228` for why the primarity
hypothesis cannot be dropped). -/
def CubicReciprocityZero228 : Prop :=
  ∀ (π : EisensteinInt226) (p : ℕ), Prime π →
    EisensteinInt226.Primary226 π →
    EisensteinInt226.norm π = (p : ℤ) → p.Prime → 6 ∣ p - 1 →
    (EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226) π = 0 ↔
      EisensteinInt226.cubicSymbol226 π (2 : EisensteinInt226) = 0)

/-- **Corrected sign case (Phase 228; named, OPEN, Tier B):** for
every primary split prime `π`, `(2/π)₃ = 1 ↔ (π/2)₃ = 1`. -/
def CubicReciprocityOne228 : Prop :=
  ∀ (π : EisensteinInt226) (p : ℕ), Prime π →
    EisensteinInt226.Primary226 π →
    EisensteinInt226.norm π = (p : ℤ) → p.Prime → 6 ∣ p - 1 →
    (EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226) π = 1 ↔
      EisensteinInt226.cubicSymbol226 π (2 : EisensteinInt226) = 1)

/-- **`2 ∤ π` in split form (Phase 228):** restated from Phase 226's
`not_two_dvd_of_norm_natAbs_prime226` with `norm π = (p : ℤ)` as the
hypothesis, for use in the restatements below. -/
theorem not_two_dvd_of_norm_eq228 {π : EisensteinInt226} {p : ℕ}
    (hp : p.Prime) (h6 : 6 ∣ p - 1) (hnorm : EisensteinInt226.norm π = (p : ℤ)) :
    ¬ (2 : EisensteinInt226) ∣ π :=
  EisensteinInt226.not_two_dvd_of_norm_natAbs_prime226 hp h6 (by rw [hnorm]; simp)

/-- **Zero case, exact arithmetic restatement (Phase 228, proved
equivalence of the named statements):** `CubicReciprocityZero228`
holds iff for every primary split prime `π` (`Nπ = p`),
`cubicResidueTwo223 p ↔ Odd π.re ∧ Even π.im`. Both translations are
Phase 226/227 criteria: `(2/π)₃ = 0 ↔ cubicResidueTwo223 p`
(`cubicSymbol_two_eq_zero_iff_cubicResidue227`) and
`(π/2)₃ = 0 ↔ Odd π.re ∧ Even π.im`
(`cubicSymbol_two_eq_zero_iff226`). This is the clean remaining
arithmetic content of the zero case; primarity is carried in the
statement but the per-`π` equivalence needs no primarity. -/
theorem cubicReciprocityZero228_iff228 : CubicReciprocityZero228 ↔
    ∀ (π : EisensteinInt226) (p : ℕ), Prime π →
      EisensteinInt226.Primary226 π →
      EisensteinInt226.norm π = (p : ℤ) → p.Prime → 6 ∣ p - 1 →
      (cubicResidueTwo223 p ↔ Odd π.re ∧ Even π.im) := by
  constructor
  · intro h π p hπ hprim hnorm hp h6
    have hnot2 := not_two_dvd_of_norm_eq228 hp h6 hnorm
    exact (EisensteinInt226.cubicSymbol_two_eq_zero_iff_cubicResidue227
      hp h6 hπ hnorm).symm.trans
      ((h π p hπ hprim hnorm hp h6).trans
        (EisensteinInt226.cubicSymbol_two_eq_zero_iff226 hnot2))
  · intro h π p hπ hprim hnorm hp h6
    have hnot2 := not_two_dvd_of_norm_eq228 hp h6 hnorm
    exact (EisensteinInt226.cubicSymbol_two_eq_zero_iff_cubicResidue227
      hp h6 hπ hnorm).trans
      ((h π p hπ hprim hnorm hp h6).trans
        (EisensteinInt226.cubicSymbol_two_eq_zero_iff226 hnot2).symm)

/-- **Symbol `(2/π)₃ = 1` iff `1` is the cubic witness (Phase 228,
proved),** in the split case, from Phase 227's existence and
uniqueness of witnesses for `2` mod `π`. -/
theorem cubicSymbol_two_eq_one_iff_witness228 {π : EisensteinInt226} {p : ℕ}
    (hp : p.Prime) (h6 : 6 ∣ p - 1) (hπ : Prime π)
    (hnorm : EisensteinInt226.norm π = (p : ℤ)) :
    EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226) π = 1 ↔
      EisensteinInt226.CubicWitness226 (2 : EisensteinInt226) π 1 := by
  constructor
  · intro hsym
    have hex := EisensteinInt226.exists_cubicWitness_two_of_norm_prime227
      hp h6 hπ hnorm
    obtain ⟨hwsym, -⟩ := EisensteinInt226.cubicSymbol_spec226 hex
    have hval : (EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226) π).val = 1 := by
      rw [hsym, show (1 : ZMod 3) = ((1 : ℕ) : ZMod 3) by simp]
      exact ZMod.val_natCast_of_lt (by norm_num)
    rwa [hval] at hwsym
  · intro hw
    have huniq : ∀ k : ℕ, k < 3 →
        EisensteinInt226.CubicWitness226 (2 : EisensteinInt226) π k → k = 1 :=
      fun k hk hwk => EisensteinInt226.cubicWitness_two_unique_of_norm_prime227
        hp h6 hnorm hk (by norm_num) hwk hw
    have h := EisensteinInt226.cubicSymbol_eq_of_witness_unique226
      (by norm_num) hw huniq
    simpa using h

/-- **Witness `1` for `2` mod `π`, as a divisibility (Phase 228):**
`CubicWitness226 2 π 1 ↔ π ∣ 2^((p-1)/3) - ω` when `Nπ = (p : ℤ)`,
by `cubicExp_eq_of_norm227` (Phase 227). -/
theorem cubicWitness_one_iff_dvd228 {π : EisensteinInt226} {p : ℕ}
    (hnorm : EisensteinInt226.norm π = (p : ℤ)) :
    EisensteinInt226.CubicWitness226 (2 : EisensteinInt226) π 1 ↔
      π ∣ (2 : EisensteinInt226) ^ ((p - 1) / 3) - EisensteinInt226.omega := by
  unfold EisensteinInt226.CubicWitness226
  rw [EisensteinInt226.cubicExp_eq_of_norm227 hnorm, pow_one]

/-- **One case, exact arithmetic restatement (Phase 228, proved
equivalence of the named statements):** `CubicReciprocityOne228`
holds iff for every primary split prime `π` (`Nπ = p`),
`CubicWitness226 2 π 1 ↔ Even π.re ∧ Odd π.im`, i.e.
`π ∣ 2^((p-1)/3) - ω ↔ Even π.re ∧ Odd π.im`
(`cubicWitness_one_iff_dvd228`). Translations:
`cubicSymbol_two_eq_one_iff_witness228` (above) and
`cubicSymbol_two_eq_one_iff227` (Phase 227). Unlike the zero case
there is no purely rational-integer criterion for the value `1`:
`2^((p-1)/3) mod π ∈ {ω, ω²}` is genuinely an Eisenstein congruence
(Phase 223: no `p % 9` predicate decides even residuacity). -/
theorem cubicReciprocityOne228_iff228 : CubicReciprocityOne228 ↔
    ∀ (π : EisensteinInt226) (p : ℕ), Prime π →
      EisensteinInt226.Primary226 π →
      EisensteinInt226.norm π = (p : ℤ) → p.Prime → 6 ∣ p - 1 →
      (EisensteinInt226.CubicWitness226 (2 : EisensteinInt226) π 1 ↔
        Even π.re ∧ Odd π.im) := by
  constructor
  · intro h π p hπ hprim hnorm hp h6
    have hnot2 := not_two_dvd_of_norm_eq228 hp h6 hnorm
    exact (cubicSymbol_two_eq_one_iff_witness228 hp h6 hπ hnorm).symm.trans
      ((h π p hπ hprim hnorm hp h6).trans
        (EisensteinInt226.cubicSymbol_two_eq_one_iff227 hnot2))
  · intro h π p hπ hprim hnorm hp h6
    have hnot2 := not_two_dvd_of_norm_eq228 hp h6 hnorm
    exact (cubicSymbol_two_eq_one_iff_witness228 hp h6 hπ hnorm).trans
      ((h π p hπ hprim hnorm hp h6).trans
        (EisensteinInt226.cubicSymbol_two_eq_one_iff227 hnot2).symm)

/-! ## 3. Repaired bridge to Phase 224 (primary hypotheses reinstated) -/

/-- **Repaired bridge (Phase 228, proved conditional on exactly the
corrected zero+one inputs):** `CubicReciprocityZero228 ∧
CubicReciprocityOne228` imply `CubicReciprocityHyp224`, hence
`EisensteinCubicFormInput223`. This is Phase 227's
`cubicReciprocityHyp224_of_227` argument with `Primary226` supplied
at both use sites: the split primary prime above `p` (forward,
`splitPrimaryHyp226_proved227`) and the representative `⟨a, b⟩`
itself (backward: `a ≡ 2 (mod 3)` and `6 ∣ b` give
`Primary226 ⟨a, b⟩`). The Phase 227 bridge as stated is conditional
on false hypotheses (`not_CubicReciprocityZero227_228`,
`not_CubicReciprocityOne227_228`); this repair shows the damage is
confined to the missing hypothesis in the two definitions. The
corrected inputs themselves remain OPEN (Tier B): they are cubic
reciprocity for the primary pair `(π, 2)`. -/
theorem cubicReciprocityHyp224_of_228 (hzero : CubicReciprocityZero228)
    (hone : CubicReciprocityOne228) : CubicReciprocityHyp224 := by
  intro p hp h6
  have hpodd : Odd p := by
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨c, hc⟩ := h6
      omega
    exact hp.odd_of_ne_two hp2
  have hrec_at : ∀ π : EisensteinInt226, Prime π →
      EisensteinInt226.Primary226 π →
      EisensteinInt226.norm π = (p : ℤ) →
      EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226) π =
        EisensteinInt226.cubicSymbol226 π (2 : EisensteinInt226) := by
    intro π hπprime hπprim hnorm
    exact (EisensteinInt226.cubicReciprocity_eq_iff_zero_one227 hp h6 hπprime
      hnorm).mpr ⟨hzero π p hπprime hπprim hnorm hp h6,
        hone π p hπprime hπprim hnorm hp h6⟩
  constructor
  · intro hresid
    obtain ⟨π, hπprime, hπprim, hnorm⟩ :=
      EisensteinInt226.splitPrimaryHyp226_proved227 p hp h6
    have hnatAbs : (EisensteinInt226.norm π).natAbs = p := by
      rw [hnorm]
      simp
    have hsym2 : EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226) π = 0 :=
      (EisensteinInt226.cubicSymbol_two_eq_zero_iff_cubicResidue227 hp h6
        hπprime hnorm).mpr hresid
    have hsymπ2 : EisensteinInt226.cubicSymbol226 π (2 : EisensteinInt226) = 0 := by
      rw [← hrec_at π hπprime hπprim hnorm]
      exact hsym2
    have hnot2 : ¬ (2 : EisensteinInt226) ∣ π :=
      not_two_dvd_of_norm_eq228 hp h6 hnorm
    obtain ⟨hodd, heven⟩ :=
      (EisensteinInt226.cubicSymbol_two_eq_zero_iff226 hnot2).mp hsymπ2
    obtain ⟨hprim_re, hprim_im⟩ := hπprim
    refine ⟨π.re, π.im, ?_, hprim_re, ?_⟩
    · exact hnorm.symm.trans (EisensteinInt226.norm_eq224 π)
    · obtain ⟨kb, hkb⟩ := heven
      obtain ⟨kc, hkc⟩ : (3 : ℤ) ∣ π.im := by
        have h := hprim_im
        unfold Int.ModEq at h
        omega
      omega
  · intro hrep
    obtain ⟨a, b, hab, ha3, hb6⟩ := hrep
    have hαnorm : EisensteinInt226.norm (⟨a, b⟩ : EisensteinInt226) = (p : ℤ) := by
      rw [EisensteinInt226.norm_eq224]
      exact hab.symm
    have hnatAbs : (EisensteinInt226.norm (⟨a, b⟩ : EisensteinInt226)).natAbs = p := by
      rw [hαnorm]
      simp
    have hαprime : Prime (⟨a, b⟩ : EisensteinInt226) :=
      EisensteinInt226.prime_of_norm_eq_natPrime226 hp hnatAbs
    have hαprim : EisensteinInt226.Primary226 (⟨a, b⟩ : EisensteinInt226) := by
      refine ⟨ha3, ?_⟩
      obtain ⟨c, hc⟩ := hb6
      show b ≡ 0 [ZMOD 3]
      unfold Int.ModEq
      omega
    have hαnot2 : ¬ (2 : EisensteinInt226) ∣ (⟨a, b⟩ : EisensteinInt226) :=
      not_two_dvd_of_norm_eq228 hp h6 hαnorm
    have hodd : Odd (⟨a, b⟩ : EisensteinInt226).re :=
      odd_a_of_norm224_eq_odd224 hpodd hab hb6
    have heven : Even (⟨a, b⟩ : EisensteinInt226).im := by
      obtain ⟨c, hc⟩ := hb6
      exact ⟨3 * c, by show b = 3 * c + 3 * c; omega⟩
    have hsymα2 : EisensteinInt226.cubicSymbol226 (⟨a, b⟩ : EisensteinInt226)
        (2 : EisensteinInt226) = 0 :=
      (EisensteinInt226.cubicSymbol_two_eq_zero_iff226 hαnot2).mpr ⟨hodd, heven⟩
    have hsym2α : EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226)
        (⟨a, b⟩ : EisensteinInt226) = 0 := by
      rw [hrec_at ⟨a, b⟩ hαprime hαprim hαnorm]
      exact hsymα2
    have hresid :=
      (EisensteinInt226.cubicSymbol_two_eq_zero_iff_cubicResidue227 hp h6
        hαprime hαnorm).mp hsym2α
    exact hresid

/-- Conditional Phase 223 criterion from the corrected zero+sign
inputs (Phase 228): `CubicReciprocityZero228 ∧ CubicReciprocityOne228`
imply `EisensteinCubicFormInput223` (`2` cubic residue mod `p` iff
`p = x² + 27y²`). -/
theorem eisensteinCubicFormInput223_of_228 (hzero : CubicReciprocityZero228)
    (hone : CubicReciprocityOne228) : EisensteinCubicFormInput223 :=
  eisensteinCubicFormInput223_of_cubicReciprocity224
    (cubicReciprocityHyp224_of_228 hzero hone)

end ProofGen.Erdos479
