module

public import ProofGen.Erdos479.Phase220Quadratic
public import ProofGen.Erdos479.Phase170NotAvgCheb
public import Mathlib.NumberTheory.NumberField.HeckeLFunction
public import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# Erdős Problem 479: Phase 223 — `ℓ`-th power reciprocity packaging

## Goal

State, as a named hypothesis, the reciprocity identity that would identify
the Kummer character sums with Hecke character sums over `ℚ(ζ_ℓ)`, prove
the exact conditional derivation of the sum identity from that hypothesis,
and prove the complete `ℓ = 3` mod-9 part with the remaining Eisenstein
form criterion named. Everything conditional is labelled; nothing below
claims reciprocity, a Hecke prime ideal theorem, or any bound on `S_j` is
proved. Erdős 479 remains open.

## Mathlib inventory (vendored Mathlib, searched this phase)

- **Quadratic reciprocity: EXISTS.**
  `legendreSym.quadratic_reciprocity`
  (`Mathlib/NumberTheory/LegendreSymbol/QuadraticReciprocity.lean:107`:
  for distinct odd primes `p q`,
  `legendreSym q p * legendreSym p q = (-1)^(p/2 * (q/2))`), with
  supplementary laws `legendreSym.at_two` (`:60`) and
  `legendreSym.at_neg_two` (`:65`). This is the `ℓ = 2` case only.
- **Cubic / general power reciprocity: ABSENT.** Searches for
  `powerReciprocity`, `CubicReciproc`, `EisensteinInt` return no hits;
  `cubic` hits are cubic polynomials/discriminants only; `Eisenstein`
  hits are Eisenstein series, the polynomial Eisenstein criterion, and
  `GaussEisensteinLemmas` (quadratic). There are no Eisenstein integers
  `ℤ[ω]`, no cubic residue symbol, and no power reciprocity law.
- **`HeckeCharacter`: DEFINED, but only as a definition.**
  `NumberField.HeckeCharacter R K` is the abbrev for continuous homomorphisms
  `IdeleClassGroup R K →ₜ* ℂ`
  (`Mathlib/NumberTheory/NumberField/HeckeLFunction.lean:39`), with
  `IsUnramifiedAt` (`:52`), `localValue` at a height-one place (`:97`),
  the unramified independence lemma `IsUnramifiedAt.localValue_eq` (`:102`),
  and `LFunction` (`:125`, a definition). The file (134 lines) contains no
  Euler-product theorem, no prime-ideal evaluation API beyond `localValue`,
  no ray class groups, no reciprocity law, and no Hecke prime ideal theorem.
  It is therefore usable here only as the *type* of the packaged character
  `χ` (with values read off by `χ.localValue v` at an unramified place `v`),
  exactly as `HasKroneckerChar220` (`Phase220Quadratic.lean:535`) packages
  the quadratic case with a `DirichletCharacter`. `CyclotomicField ℓ ℚ`
  is a number field for every `ℓ`
  (`Mathlib/NumberTheory/Cyclotomic/Basic.lean:705`).
- **Dirichlet characters exist** (used in Phase 220 for the Kronecker
  character package), but Mathlib has no Kronecker-symbol construction;
  that existence is the named `HasKroneckerChar220`, not reproved here.

## The reciprocity formulation (`KummerReciprocityHyp223RC`)

Work with the canonical value `powResidueValC220 p ℓ a`
(`Phase220Quadratic.lean:302`, spec `:307`: the Phase 169 clauses plus
`z^ℓ = (a/p)`), **not** the original `powResidueVal169`: Phase 220
(`Phase220Canonical.lean`, §§1–2) shows the 169 spec does not determine
individual values `z_p(a)` at all, and even the strengthened C220 spec
does not pin coherence in `p` (twisting by a per-`(p,ℓ,a)` unit `u`
coprime to `2ℓ` — hence odd — preserves every C220 clause, including
`z^ℓ`, since `(z^u)^ℓ = (z^ℓ)^u = ±1`). The hypothesis below is therefore
precisely the missing coherence-plus-reciprocity input: it asserts that
the C220 values *are* the reciprocity values. It is a definite
proposition about the `Classical.choose` term, is not implied by the
C220 spec, and is **open** (Tier B).

Decomposition (proved here, §1): for odd `ℓ`,
`z = ε · w^((ℓ+1)/2)` where `ε = z^ℓ = (a/p)` is the quadratic
(supplementary) factor — by quadratic reciprocity a fixed-modulus
Dirichlet character of `p` (the Kronecker package `HasKroneckerChar220`,
modulus depending only on `a`) — and `w = z^2 ∈ μ_ℓ` is the `ℓ`-power
residue part. The classical `ℓ`-th power reciprocity law in `ℚ(ζ_ℓ)`
(for primary elements, plus supplementary laws for units and
`λ = 1 - ζ_ℓ`; Ireland–Rosen / Lemmermeyer, cf. KUM_B R10–R11, KUM_E §2)
says `(a/𝔭)_ℓ` equals `(𝔭/(a))_ℓ` times those supplementary factors;
absorbing the supplementary Hecke characters (ramified only above `ℓ`)
into the conductor, `(a/𝔭)_ℓ` is a single Hecke character of `ℚ(ζ_ℓ)`
of conductor dividing `(a)·λ^(2ℓ-3)`, in particular unramified outside
the primes dividing `ℓ·a`. That is exactly `KummerReciprocity223 ℓ a χ`
below: one fixed `χ` (conductor-support clause), and for each prime
`p ≡ 1 (mod 2ℓ)`, `p ∤ a`, a prime ideal `𝔭` above `p` (packaged as a
height-one place `v` with `absNorm = p`) unramified for `χ` with
`w_p(a) = χ.localValue v`. The conductor *bound* `λ^(2ℓ-3)` itself is
not formalized (no ray class API in Mathlib); only its consequence
"unramified outside `ℓ·a`" is recorded. For `ℓ ≥ 23`, `ℤ[ζ_ℓ]` is not a
UFD, so the element form must in general be replaced by this ideal form
(KUM_B R11) — another reason the statement is packaged ideal-theoretically.

## The `ℓ = 3` part (proved mod-9, named form criterion)

For `ℓ = 3`, `a = 2`: the classical criterion (cubic reciprocity in
`ℤ[ω]` for the primary prime `π` above `p`, via `(2/π)₃ = (π/2)₃`,
cf. KUM_B R10, KUM_E §2 on Benli–Pollack and the cubic character of 2)
is: for prime `p ≡ 1 (mod 6)`, `2` is a cubic residue mod `p` iff
`p = x² + 27y²` for integers `x, y`. Proved here unconditionally (Tier A):
the congruence part is *exactly* mod 9 (`6 ∣ p-1` iff prime `p ≠ 2` has
`p % 9 ∈ {1,4,7}`), the form implies that mod-9 condition, and **no**
condition on `p % 9` (or any fixed modulus, at `9` in particular) decides
cubic residuacity (`p = 7` vs `p = 43`, both `≡ 7 (mod 9)`; Phase 170
finite checks `two_pow_two_mod7_ne_one170`,
`two_pow_fourteen_mod43_eq_one170`, reused below). The form criterion
itself is the named open input `EisensteinCubicFormInput223`: its proof
needs `ℤ[ω]` representation theory and cubic reciprocity, absent from
Mathlib. (Evidence only, not proof: numerically the criterion holds for
all primes `p < 500` with `p ≡ 1 (mod 6)`, checked this phase.) Under
that input, the proved bridge `powResidueValC220_three_four_eq_one_iff223`
gives `powResidueValC220 p 3 4 = 1 ↔ p = x² + 27y²` for `6 ∣ p - 1`.

## Derivation (proved, conditional on the named hypothesis)

`kummerSum_eq_hecke223`: assuming `KummerReciprocityHyp223RC ℓ a` (odd
prime `ℓ ≥ 3`), the canonical Kummer sum `S_j = kummerCharSumC220 X ℓ a E j`
equals a sum over the AP primes (via `Finset.attach`, carrying the chosen
prime ideal above each `p`) of
`(supplementary factor · χ(𝔭_p)^((ℓ+1)/2))^j`. This is a termwise rewrite
using the proved CRT decomposition and the hypothesis; the analytic
content (a Hecke prime ideal theorem over `ℚ(ζ_ℓ)` bounding that sum,
uniformly in `ℓ`) is **not** asserted and would remain the same-sized
obstruction as before (KUM_B R11: the field and conductor grow with `ℓ`).

Tier summary: **A** = CRT decomposition, all `ℓ = 3` mod-9 statements,
the `7`/`43` impossibility, and the conditional derivation;
**B** = `KummerReciprocityHyp223RC` and `EisensteinCubicFormInput223`
(named, open); **C** = inventory items above (Mathlib definitions with
no usable reciprocity/PNT API). No infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField

/-! ## 1. The supplementary (quadratic) factor and the CRT decomposition -/

/-- **The supplementary quadratic factor (Phase 223):** `((a/p) : ℂ)`, the
Legendre symbol value `quadVal220 p a` cast to `ℂ`. By quadratic
reciprocity this is a fixed-modulus Dirichlet character of `p` (the named
package `HasKroneckerChar220`, `Phase220Quadratic.lean:535`, modulus
depending only on `a` — the "depending on `p mod a`" supplementary input);
it is not reproved here. -/
noncomputable def supplementary223 (p : ℕ) (a : ℤ) : ℂ :=
  ((quadVal220 p a : ℤ) : ℂ)

/-- **CRT decomposition of the canonical Kummer value (Phase 223, proved):**
for odd `ℓ`, `z_p(a) = (a/p) · (z_p(a)²)^((ℓ+1)/2)`, i.e.
`z = ε · w^((ℓ+1)/2)` with `ε = z^ℓ` the quadratic factor and `w = z²`
the `ℓ`-power part (KUM_B R6). Proof: `ε · w^((ℓ+1)/2) = z^(ℓ + (ℓ+1)) =
z^(2ℓ+1) = z`, using `z^ℓ = (a/p)` (`pow_l_eq_quadratic220`) and
`z^(2ℓ) = 1` (C220 spec). -/
theorem powResidueValC220_eq_supplementary_mul223 {p ℓ : ℕ} (hℓ : 0 < ℓ)
    (hp : p.Prime) (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0)
    (hodd : Odd ℓ) :
    powResidueValC220 p ℓ a =
      supplementary223 p a * ((powResidueValC220 p ℓ a) ^ 2) ^ ((ℓ + 1) / 2) := by
  obtain ⟨m, hm⟩ := hodd
  set z := powResidueValC220 p ℓ a with hzdef
  have hzpow : z ^ (2 * ℓ) = 1 := (powResidueValC220_spec p ℓ a hℓ hp hdvd ha).1
  have hzℓ : z ^ ℓ = supplementary223 p a :=
    pow_l_eq_quadratic220 hℓ hp hdvd ha
  have h2m : (ℓ + 1) / 2 = m + 1 := by omega
  rw [h2m, ← hzℓ, ← pow_mul, ← pow_add]
  have hexp : ℓ + 2 * (m + 1) = 2 * ℓ + 1 := by omega
  rw [hexp, pow_add, hzpow, one_mul, pow_one]

/-- The `ℓ`-power part `w = z²` is an `ℓ`-th root of unity:
`w^ℓ = z^(2ℓ) = 1` (C220 spec). -/
theorem powResidueValC220_sq_pow_l_eq_one223 {p ℓ : ℕ} (hℓ : 0 < ℓ)
    (hp : p.Prime) (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    ((powResidueValC220 p ℓ a) ^ 2) ^ ℓ = 1 := by
  have hzpow : (powResidueValC220 p ℓ a) ^ (2 * ℓ) = 1 :=
    (powResidueValC220_spec p ℓ a hℓ hp hdvd ha).1
  calc ((powResidueValC220 p ℓ a) ^ 2) ^ ℓ
      = (powResidueValC220 p ℓ a) ^ (2 * ℓ) := by
        rw [← pow_mul, mul_comm 2 ℓ]
    _ = 1 := hzpow

/-! ## 2. The reciprocity hypothesis -/

/-- **Power reciprocity for a fixed Hecke character (Phase 223; OPEN,
Tier B):** `χ` is a Hecke character of `ℚ(ζ_ℓ)`
(`NumberField.HeckeCharacter`, Mathlib's idele-class definition) such that

1. (conductor support) `χ` is unramified at every height-one place not
   dividing the ideal `(ℓ·a)` — the formalizable consequence of
   "conductor dividing `(a)·λ^(2ℓ-3)`" (whose prime factors divide `ℓ·a`);
2. (reciprocity identity) for every prime `p ≡ 1 (mod 2ℓ)` with `p ∤ a`,
   there is a place `v` above `p` — `absNorm v = p`, `v ∣ (p)`,
   unramified for `χ` — with `w_p(a) := (powResidueValC220 p ℓ a)² =
   χ.localValue v`.

The full order-`2ℓ` identity for `z_p(a)` is this plus the proved CRT
decomposition (§1): `z_p(a) = (a/p) · χ(𝔭)^((ℓ+1)/2)`. This hypothesis is
**not** implied by the C220 spec (per-`(p,ℓ,a)` unit twists preserve the
spec, `Phase220Canonical.lean` §§1–2): it pins the coherent choice that
reciprocity provides classically. Mathlib has the `χ` type and
`localValue`, but no such `χ`, no reciprocity theorem, and no ray class
theory to construct one. -/
def KummerReciprocity223 (ℓ : ℕ) (a : ℤ)
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField ℓ ℚ))
      (CyclotomicField ℓ ℚ)) : Prop :=
  (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField ℓ ℚ)),
      ¬ v.asIdeal ∣ Ideal.span
          {((ℓ : 𝓞 (CyclotomicField ℓ ℚ)) * (a : 𝓞 (CyclotomicField ℓ ℚ)))} →
        χ.IsUnramifiedAt v) ∧
    ∀ p : ℕ, p.Prime → 2 * ℓ ∣ p - 1 → (a : ZMod p) ≠ 0 →
      ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField ℓ ℚ)),
        Ideal.absNorm v.asIdeal = p ∧
          v.asIdeal ∣ Ideal.span {(p : 𝓞 (CyclotomicField ℓ ℚ))} ∧
          χ.IsUnramifiedAt v ∧
          (powResidueValC220 p ℓ a) ^ 2 = χ.localValue v

/-- **The `ℓ`-th power reciprocity input (Phase 223; OPEN, Tier B):**
there exists a Hecke character `χ` of `ℚ(ζ_ℓ)` satisfying
`KummerReciprocity223 ℓ a χ`. For odd prime `ℓ` and `a` coprime to the
primes in question, this is the exact identity needed to dualize the
Kummer sums to Hecke sums over the fixed-per-`ℓ` field `ℚ(ζ_ℓ)`. -/
def KummerReciprocityHyp223RC (ℓ : ℕ) (a : ℤ) : Prop :=
  ∃ χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField ℓ ℚ))
      (CyclotomicField ℓ ℚ),
    KummerReciprocity223 ℓ a χ

/-! ## 3. Derivation: the Kummer sum as a Hecke sum -/

/-- **Kummer sum = Hecke sum (Phase 223, proved conditional on
`KummerReciprocityHyp223RC ℓ a`):** for an odd prime level `ℓ ≥ 3`, the
canonical Kummer sum `S_j = kummerCharSumC220 X ℓ a E j` equals the sum
over the AP primes (indexed by `Finset.attach`, carrying for each `p` the
chosen place `vchoice p` above `p` supplied by reciprocity) of
`(supplementary223 p a · χ.localValue (vchoice p)^((ℓ+1)/2))^j`.
Proof: termwise CRT decomposition (§1) plus the reciprocity identity
witnessed by `vchoice`. No bound on the Hecke sum is asserted. -/
theorem kummerSum_eq_hecke223 {ℓ : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) {a : ℤ}
    (hrec : KummerReciprocityHyp223RC ℓ a) {X : ℕ} {E : Finset ℕ} (j : ℕ)
    (haE : ∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0) :
    ∃ χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField ℓ ℚ))
        (CyclotomicField ℓ ℚ),
      ∃ vchoice : ∀ p : ℕ, p ∈ apFinset169 X ℓ E →
          IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField ℓ ℚ)),
        (∀ p (hp : p ∈ apFinset169 X ℓ E),
          Ideal.absNorm (vchoice p hp).asIdeal = p ∧
            (vchoice p hp).asIdeal ∣
              Ideal.span {(p : 𝓞 (CyclotomicField ℓ ℚ))} ∧
            χ.IsUnramifiedAt (vchoice p hp)) ∧
        kummerCharSumC220 X ℓ a E j =
          ∑ x ∈ (apFinset169 X ℓ E).attach,
            (supplementary223 x.1 a *
              (χ.localValue (vchoice x.1 x.2)) ^ ((ℓ + 1) / 2)) ^ j := by
  obtain ⟨χ, -, hχ⟩ := hrec
  have hodd : Odd ℓ := hℓp.odd_of_ne_two (by omega)
  have hex : ∀ p : ℕ, ∀ _hp : p ∈ apFinset169 X ℓ E,
      ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField ℓ ℚ)),
        Ideal.absNorm v.asIdeal = p ∧
          v.asIdeal ∣ Ideal.span {(p : 𝓞 (CyclotomicField ℓ ℚ))} ∧
          χ.IsUnramifiedAt v ∧
          (powResidueValC220 p ℓ a) ^ 2 = χ.localValue v := by
    intro p hp
    obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
    exact hχ p hpprime hdvd (haE p hp)
  choose vchoice hvchoice using hex
  refine ⟨χ, vchoice, fun p hp =>
    ⟨(hvchoice p hp).1, (hvchoice p hp).2.1, (hvchoice p hp).2.2.1⟩, ?_⟩
  unfold kummerCharSumC220
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp x.2
  rw [powResidueValC220_eq_supplementary_mul223 hℓp.pos hpprime hdvd
    (haE x.1 x.2) hodd, (hvchoice x.1 x.2).2.2.2]

/-- **`ℓ = 3` specialization of the derivation (Phase 223, proved
conditional on `KummerReciprocityHyp223RC 3 a`):** the exponent
`(3+1)/2 = 2`, so `S_j` is the sum of
`((a/p) · χ(𝔭_p)²)^j` over the AP primes (in `Finset.attach` form). -/
theorem kummerSum_three_eq_hecke223 {a : ℤ}
    (hrec : KummerReciprocityHyp223RC 3 a) {X : ℕ} {E : Finset ℕ} (j : ℕ)
    (haE : ∀ p ∈ apFinset169 X 3 E, (a : ZMod p) ≠ 0) :
    ∃ χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ))
        (CyclotomicField 3 ℚ),
      ∃ vchoice : ∀ p : ℕ, p ∈ apFinset169 X 3 E →
          IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ)),
        (∀ p (hp : p ∈ apFinset169 X 3 E),
          Ideal.absNorm (vchoice p hp).asIdeal = p ∧
            (vchoice p hp).asIdeal ∣
              Ideal.span {(p : 𝓞 (CyclotomicField 3 ℚ))} ∧
            χ.IsUnramifiedAt (vchoice p hp)) ∧
        kummerCharSumC220 X 3 a E j =
          ∑ x ∈ (apFinset169 X 3 E).attach,
            (supplementary223 x.1 a *
              (χ.localValue (vchoice x.1 x.2)) ^ 2) ^ j := by
  obtain ⟨χ, vchoice, hv, hsum⟩ :=
    kummerSum_eq_hecke223 (by norm_num) (le_refl 3) hrec j haE
  exact ⟨χ, vchoice, hv, hsum⟩

/-! ## 4. The `ℓ = 3` cubic criterion: proved mod-9 part, named form part -/

/-- **`2` is a cubic residue mod `p` (Phase 223):** the predicate
`(2 : ZMod p)^((p-1)/3) = 1`. For `p ≡ 1 (mod 3)` prime this is
`(2/p)₃ = 1` for the cubic residue symbol. -/
def cubicResidueTwo223 (p : ℕ) : Prop :=
  (2 : ZMod p) ^ ((p - 1) / 3) = 1

/-- **The classical cubic form (Phase 223):** `p` is represented by the
principal form `x² + 27y²` of discriminant `-108`. -/
def representedByCubicForm223 (p : ℕ) : Prop :=
  ∃ x y : ℕ, p = x ^ 2 + 27 * y ^ 2

/-- **Eisenstein form criterion for `2` (Phase 223; OPEN, Tier B — the
named remaining input):** for prime `p ≡ 1 (mod 6)`, `2` is a cubic
residue mod `p` iff `p = x² + 27y²` for some naturals `x, y`. Classically
this is cubic reciprocity in `ℤ[ω]` at the primary prime above `p`
(`(2/π)₃ = (π/2)₃ = π̄ mod 2`, KUM_B R10); Mathlib has no Eisenstein
integers or cubic reciprocity, so neither direction is proved here. -/
def EisensteinCubicFormInput223 : Prop :=
  ∀ p : ℕ, p.Prime → 6 ∣ p - 1 →
    (cubicResidueTwo223 p ↔ representedByCubicForm223 p)

/-- Squares mod 9 are `0, 1, 4, 7` (finite check by cases on `x % 9`). -/
theorem sq_mod_nine223 (x : ℕ) :
    x ^ 2 % 9 = 0 ∨ x ^ 2 % 9 = 1 ∨ x ^ 2 % 9 = 4 ∨ x ^ 2 % 9 = 7 := by
  have hr : x % 9 < 9 := Nat.mod_lt _ (by norm_num)
  have hpow : x ^ 2 % 9 = (x % 9) ^ 2 % 9 := Nat.pow_mod x 2 9
  have hcases : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨
      x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h <;> rw [hpow, h] <;> decide

/-- **Mod-9 necessary condition for the form (Phase 223, proved):**
`p = x² + 27y²` forces `p % 9 ∈ {0, 1, 4, 7}`. -/
theorem mod9_of_represented223 {p : ℕ} (h : representedByCubicForm223 p) :
    p % 9 = 0 ∨ p % 9 = 1 ∨ p % 9 = 4 ∨ p % 9 = 7 := by
  obtain ⟨x, y, rfl⟩ := h
  have h27 : (27 * y ^ 2) % 9 = 0 := by
    have hdvd : 9 ∣ 27 * y ^ 2 := ⟨3 * y ^ 2, by ring⟩
    omega
  rcases sq_mod_nine223 x with hs | hs | hs | hs <;>
    rw [Nat.add_mod, hs, h27] <;> decide

/-- **Mod-9 condition for a represented prime (Phase 223, proved):**
prime `p = x² + 27y²` has `p % 9 ∈ {1, 4, 7}` (the residue `0` would
force `3 ∣ p`, hence `p = 3`, contradicting the form's mod-9/shapes). -/
theorem mod9_of_represented_prime223 {p : ℕ} (hp : p.Prime)
    (h : representedByCubicForm223 p) :
    p % 9 = 1 ∨ p % 9 = 4 ∨ p % 9 = 7 := by
  have hset := mod9_of_represented223 h
  rcases hset with h0 | h1 | h4 | h7
  · exfalso
    have h3dvd : 3 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 3 h3dvd with h3 | h3
    · norm_num at h3
    · have hp9 : p % 9 = 3 := by omega
      omega
  · exact Or.inl h1
  · exact Or.inr (Or.inl h4)
  · exact Or.inr (Or.inr h7)

/-- **The congruence part is exactly mod 9, forward (Phase 223, proved):**
`6 ∣ p - 1` forces `p % 9 ∈ {1, 4, 7}`. -/
theorem mod9_of_six_dvd223 {p : ℕ} (hp : 1 ≤ p) (h6 : 6 ∣ p - 1) :
    p % 9 = 1 ∨ p % 9 = 4 ∨ p % 9 = 7 := by
  obtain ⟨c, hc⟩ := h6
  omega

/-- **The congruence part is exactly mod 9, backward (Phase 223, proved):**
an odd prime `p ≠ 2` with `p % 9 ∈ {1, 4, 7}` satisfies `6 ∣ p - 1`. -/
theorem six_dvd_of_mod9_prime223 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p % 9 = 1 ∨ p % 9 = 4 ∨ p % 9 = 7) :
    6 ∣ p - 1 := by
  have hodd2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hp1 : 1 ≤ p := hp.pos
  omega

/-- **Mod-9 equivalence (Phase 223, proved):** for prime `p ≠ 2`,
`6 ∣ p - 1 ↔ p % 9 ∈ {1, 4, 7}`. This is the complete finite-modulus
content at `ℓ = 3`: the residues `1 (mod 3)` mod 9, no more. -/
theorem six_dvd_iff_mod9_prime223 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    6 ∣ p - 1 ↔ p % 9 = 1 ∨ p % 9 = 4 ∨ p % 9 = 7 :=
  ⟨fun h6 => mod9_of_six_dvd223 hp.pos h6,
    fun h => six_dvd_of_mod9_prime223 hp hp2 h⟩

/-- **The form implies the congruence (Phase 223, proved):** a prime
`p = x² + 27y²` satisfies `6 ∣ p - 1`. -/
theorem six_dvd_of_represented_prime223 {p : ℕ} (hp : p.Prime)
    (h : representedByCubicForm223 p) :
    6 ∣ p - 1 := by
  have h9 := mod9_of_represented_prime223 hp h
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  exact six_dvd_of_mod9_prime223 hp hp2 h9

/-- **No mod-9 condition decides cubic residuacity (Phase 223, proved):**
there is no predicate depending only on `p % 9` that agrees with
`cubicResidueTwo223` at all primes `≡ 1 (mod 6)`. Witnesses `p = 7`
(non-residue) and `p = 43` (residue), both `≡ 7 (mod 9)`
(Phase 170 finite checks, recomputed here by `decide` from the
definition). Hence the mod-9 part above cannot be strengthened to a
Dirichlet-character criterion over `ℚ`; the form/ray-class input is
essential. -/
theorem not_exists_mod9_decides_cubic223 :
    ¬ ∃ P : ℕ → Prop,
      (∀ a b : ℕ, a % 9 = b % 9 → (P a ↔ P b)) ∧
        ∀ p : ℕ, p.Prime → 6 ∣ p - 1 → (P p ↔ cubicResidueTwo223 p) := by
  rintro ⟨P, hdet, hequiv⟩
  have h7 : ¬ cubicResidueTwo223 7 := by
    show ¬ (2 : ZMod 7) ^ ((7 - 1) / 3) = 1
    decide
  have h43 : cubicResidueTwo223 43 := by
    show (2 : ZMod 43) ^ ((43 - 1) / 3) = 1
    decide
  have hdet74 : P 7 ↔ P 43 := hdet 7 43 (by decide)
  have hP43 : P 43 := (hequiv 43 (by norm_num) (by norm_num)).mpr h43
  have hP7 : P 7 := hdet74.mpr hP43
  exact h7 ((hequiv 7 (by norm_num) (by norm_num)).mp hP7)

/-- When `6 ∣ p - 1`, the `a = 4` power condition at `ℓ = 3` is the cubic
condition for `a = 2`: `4^((p-1)/6) = 2^((p-1)/3)` in `ZMod p`. -/
theorem four_pow_eq_cubic223 {p : ℕ} (h6 : 6 ∣ p - 1) :
    (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = (2 : ZMod p) ^ ((p - 1) / 3) := by
  obtain ⟨c, hc⟩ := h6
  have h6eq : (p - 1) / 6 = c := by omega
  have h3eq : (p - 1) / 3 = 2 * c := by omega
  rw [h6eq, h3eq]
  have h4 : (((4 : ℤ)) : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
  rw [h4, ← pow_mul]

/-- **Bridge at `ℓ = 3, a = 4` (Phase 223, proved):** for prime `p` with
`6 ∣ p - 1` and `p ∤ 4`, the canonical Kummer value is `1` iff `2` is a
cubic residue mod `p`. (From the C220 spec at `ℓ = 3` and
`four_pow_eq_cubic223`; the choice-sensitive part is only the value `1`
vs `≠ 1` here, which is canonical.) -/
theorem powResidueValC220_three_four_eq_one_iff223 {p : ℕ} (hp : p.Prime)
    (h6 : 6 ∣ p - 1) (ha : (((4 : ℤ)) : ZMod p) ≠ 0) :
    powResidueValC220 p 3 (4 : ℤ) = 1 ↔ cubicResidueTwo223 p := by
  have hdvd : 2 * 3 ∣ p - 1 := by omega
  have hspec := (powResidueValC220_spec p 3 (4 : ℤ) (by norm_num) hp hdvd ha).2.1
  rw [hspec]
  have h23 : (2 * 3 : ℕ) = 6 := rfl
  rw [h23, four_pow_eq_cubic223 h6]
  exact Iff.rfl

/-- **Conditional form criterion at `ℓ = 3, a = 4` (Phase 223, proved
conditional on the named `EisensteinCubicFormInput223`):**
`powResidueValC220 p 3 4 = 1 ↔ p = x² + 27y²` for prime `p ≡ 1 (mod 6)`,
`p ∤ 4`. The remaining input is exactly Eisenstein cubic reciprocity
(`ℤ[ω]` primary primes); the mod-9 congruence part is proved above and
cannot decide the criterion (`not_exists_mod9_decides_cubic223`). -/
theorem powResidueValC220_three_four_eq_one_iff_represented223
    (hinput : EisensteinCubicFormInput223) {p : ℕ} (hp : p.Prime)
    (h6 : 6 ∣ p - 1) (ha : (((4 : ℤ)) : ZMod p) ≠ 0) :
    powResidueValC220 p 3 (4 : ℤ) = 1 ↔ representedByCubicForm223 p :=
  (powResidueValC220_three_four_eq_one_iff223 hp h6 ha).trans
    (hinput p hp h6)

end ProofGen.Erdos479
