module

public import ProofGen.Erdos479.Phase223Reciprocity
public import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# Erdős Problem 479: Phase 224 — Eisenstein norm form and the cubic criterion for `2`

## Goal

Phase 223 isolated the open `ℓ = 3` input

```
EisensteinCubicFormInput223 :
  ∀ p prime, 6 ∣ p - 1 → (cubicResidueTwo223 p ↔ representedByCubicForm223 p)
```

where `cubicResidueTwo223 p` is `(2 : ZMod p)^((p-1)/3) = 1` and
`representedByCubicForm223 p` is `∃ x y : ℕ, p = x^2 + 27 * y^2`
(`Phase223Reciprocity.lean:304-320`). This phase builds the elementary
Eisenstein norm-form foundation underneath that criterion and reduces it,
by proved elementary algebra only, to a named cubic reciprocity statement
`CubicReciprocityHyp224`. Nothing below proves cubic reciprocity, the
splitting of `p` in `ℤ[ω]`, or `EisensteinCubicFormInput223`. The two named
inputs are proved *equivalent* here (modulo the elementary translation);
that equivalence is Tier A, the inputs themselves remain open (Tier B).

## Mathlib inventory (vendored Mathlib, searched this phase)

- **Eisenstein integers `ℤ[ω]`: ABSENT.** `lean_local_search` for
  `EisensteinInt` returns no items (source text searched), and grep for
  `Eisenstein` over `Mathlib/` returns only Eisenstein series, the
  polynomial Eisenstein criterion, and `GaussEisensteinLemmas`
  (quadratic). Re-verified this phase; same verdict as Phase 223 (§header)
  and Phase 170 (`Phase170NotAvgCheb.lean:58-62`).
- **Gaussian integers exist, as the template.** `GaussianInt` is the
  abbreviation `Zsqrtd (-1)` (`Mathlib/NumberTheory/Zsqrtd/GaussianInt.lean:50-51`)
  with a Euclidean domain structure built on `Zsqrtd`. There is no
  analogous `EisensteinInt` built on `Zsqrtd (-3)`: that ring is
  `ℤ[√-3]`, a *proper subring* of `ℤ[ω] = ℤ[(1+√-3)/2]` (the element
  `(1+√-3)/2` is missing), with norm `re² + 3·im²`
  (`Zsqrtd.norm_def`, `Mathlib/NumberTheory/Zsqrtd/Basic.lean:420`).
  One bridge lemma below (`zsqrtd_norm_eq_sq_add224`) records exactly
  that subring norm: `N(x + 3y√-3) = x² + 27y²`.
- **Ring of integers of `ℚ(√-3)` / `ℚ(ω)`: no usable coordinate API.**
  `NumberField.RingOfIntegers (CyclotomicField 3 ℚ)` is abstractly
  `ℤ[ω]`, but Mathlib provides no `a + bω` coordinate form, primary
  element API, or norm-form API for it that this phase could cite, and
  class number one / UFD for it is not in the tree. This phase therefore
  works with plain integer pairs `(a, b)` and the norm form, as
  KUM_B R10 suggests as the first step (`EisensteinInt := ℤ × ℤ` there).
- **Cubic / power reciprocity: ABSENT** (Phase 223 inventory; KUM_B R10,
  KUM_E §2: the cubic character of `2` via Eisenstein integers and cubic
  reciprocity, e.g. Relyea arXiv:2410.21646, Benli–Pollack
  arXiv:1711.01706, is classical mathematics with no Mathlib analogue).

## The elementary equivalence (proved, Tier A)

Write `ω` for a primitive cube root of unity, `ω² + ω + 1 = 0`, and for
`α = a + bω` put `N(a, b) = a² - a*b + b²` (`eisensteinNorm224` below;
`N(α) = α·ᾱ`). The exact translation between the `27`-form and the norm
form is:

1. **All integers (no prime hypothesis):**
   `n = x² + 27y²` for some `x y : ℤ` iff `n = N(a, b)` for some
   `a b : ℤ` with `6 ∣ b`. Forward: `(a, b) = (x + 3y, 6y)`, since
   `(x + 3y)² - (x + 3y)(6y) + (6y)² = x² + 27y²`. Reverse: write
   `b = 6y`; then `N(a, 6y) = (a - 3y)² + 27y²`. Both are `ring`
   identities (`represented_int_iff_norm224`,
   `representedByCubicForm223_iff_norm224` for the `ℕ` form).
   Equivalently `4 * N(a, b) = (2a - b)² + 3b²`.

2. **Sharpness of `6 ∣ b`:** `3 ∣ b` alone does **not** suffice, and
   neither does `a ≡ b (mod 3)`: `N(2, 3) = 7` has `3 ∣ 3`, and
   `N(-1, 2) = 7` has `-1 ≡ 2 (mod 3)`, but `7` is not of the form
   `x² + 27y²` (proved finite checks below:
   `norm224_counterexamples224`). The parity half of `6 ∣ b` is
   essential: it is the `π ≡ 1 (mod 2)` supplementary condition.

3. **Prime case, primary form:** for prime `p` with `6 ∣ p - 1`,
   `p = x² + 27y²` (naturals) iff `p = N(a, b)` for some `a b : ℤ` with
   `a ≡ 2 (mod 3)` and `6 ∣ b` (`representedByCubicForm223_iff_primary224`).
   The extra `a ≡ 2 (mod 3)` is the *primary* condition (`π ≡ 2` in
   `ℤ[ω]/(3)`, i.e. coefficients `a ≡ 2`, `b ≡ 0`). It is attainable
   from an `ℕ` representation because then `3 ∤ x` (else `3 ∣ p`, so
   `p = 3`, contradicting `6 ∣ p - 1`):
   choose the sign of `x` so that `a = ±x + 3y ≡ 2 (mod 3)`, `b = 6y`;
   both sign choices give the same norm. For general integers this
   strengthening fails (e.g. `n = 27 = 0² + 27·1²` has `3 ∣ x = 0` and
   no primary representative of this shape), so the prime hypothesis
   is load-bearing. The reverse direction needs only `6 ∣ b`.

4. **The mod-2 condition is automatic for odd `p`:**
   `odd_a_of_norm224_eq_odd224`: if `(p : ℤ) = N(a, b)`, `6 ∣ b`, and
   `p` is odd, then `a` is odd (parity: `b` even forces
   `N(a, b) ≡ a² (mod 2)`). Hence for odd `p`, "`a ≡ 2 (mod 3)` and
   `6 ∣ b`" is equivalent to "`a ≡ 2 (mod 3)`, `3 ∣ b`, `a` odd,
   `b` even", i.e. `π` primary and `π ≡ 1 (mod 2)`
   (`primaryRep224_iff_primaryOddRep224`).

Norm-form facts also proved: `4 * N(a, b) = (2a - b)² + 3b²`,
`0 ≤ N(a, b)`, symmetry `N(a, b) = N(b, a)`, and multiplicativity
`N` of the Eisenstein product
`(a + bω)(c + dω) = (ac - bd) + (ad + bc - bd)ω` (a `ring` identity).
No Euclidean/UFD structure on `ℤ[ω]` is built or claimed.

## The remaining reciprocity input (`CubicReciprocityHyp224`, OPEN, Tier B)

`CubicReciprocityHyp224` states: for prime `p ≡ 1 (mod 6)`,
`2` is a cubic residue mod `p` iff there is a primary Eisenstein
representative `p = N(a, b)` with `a ≡ 2 (mod 3)` and `6 ∣ b`.
Classically this bundles three unproved inputs, honestly labelled:

1. `ℤ[ω]` is Euclidean, `p ≡ 1 (mod 3)` splits `p = π·π̄`, and `π` can
   be chosen primary (associate normalization);
2. cubic reciprocity `(2/π)₃ = (π/2)₃` for the primary prime `π`
   (both `2` and `π` primary, coprime to `3`);
3. the supplementary law at `2`: `(π/2)₃ = 1` iff `π ≡ 1 (mod 2)`,
   i.e. (by §4 above) `a` odd and `b` even.

Inputs (2)–(3) are the reciprocity content (KUM_B R10); input (1) is
the splitting/primary existence that the existential form of the
hypothesis packages. Modulo the proved elementary translation,
`CubicReciprocityHyp224 ↔ EisensteinCubicFormInput223`
(`cubicReciprocityHyp224_iff_eisensteinCubicFormInput223`), and either
implies the Phase 223 bridge
`powResidueValC220_three_four_eq_one_iff_represented223`.

## Evidence (labelled, not proof)

Computed this phase (`uv run python`, exact integer arithmetic):
for all primes `p < 5000` with `p ≡ 1 (mod 6)`, `(2/p)₃ = 1` (i.e.
`2^((p-1)/3) ≡ 1 (mod p)`) agrees with `p = x² + 27y²`, and with the
primary norm representation of §3. The sets `{x² + 27y²}` and
`{N(a, b) : 6 ∣ b}` agree up to `2000`; with `3 ∣ b` in place of
`6 ∣ b` they already differ at `7`. Sanity witnesses in Lean:
`43 = 4² + 27·1²` with primary representative `(-1, 6)` and
`2^14 ≡ 1 (mod 43)` (Phase 170/223 finite check), while `7` has
none of the representations.

Tier summary: **A** = all norm-form identities, both elementary
equivalences, the `7` counterexamples, the odd-`a` lemma, and the
equivalence of the two named inputs; **B** = `CubicReciprocityHyp224`
(named, open; bundles (1)–(3) above); **C** = inventory items.
No infinitude is claimed. Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The Eisenstein norm form on integer pairs -/

/-- **The Eisenstein norm form (Phase 224):** `N(a, b) = a² - a*b + b²`,
the norm of `a + bω` for `ω² + ω + 1 = 0` (`N(a + bω) = (a + bω)(a + bω²)`).
Plain integer pairs are used instead of a Mathlib ring: Mathlib has no
Eisenstein integers (see file header), and every fact needed for the
`x² + 27y²` translation is elementary in these coordinates. -/
def eisensteinNorm224 (a b : ℤ) : ℤ :=
  a ^ 2 - a * b + b ^ 2

/-- `4 * N(a, b) = (2a - b)² + 3b²` (Phase 224, proved): the usual
completion of the square; with `u = 2a - b`, `v = b` (same parity)
this is `4p = u² + 3v²`. -/
theorem four_mul_eisensteinNorm224 (a b : ℤ) :
    4 * eisensteinNorm224 a b = (2 * a - b) ^ 2 + 3 * b ^ 2 := by
  unfold eisensteinNorm224
  ring

/-- The norm form is nonnegative (Phase 224, proved), from
`four_mul_eisensteinNorm224`. -/
theorem eisensteinNorm224_nonneg (a b : ℤ) :
    0 ≤ eisensteinNorm224 a b := by
  have h := four_mul_eisensteinNorm224 a b
  have hnn : 0 ≤ (2 * a - b) ^ 2 + 3 * b ^ 2 := by positivity
  linarith

/-- Symmetry `N(a, b) = N(b, a)` (Phase 224, proved): conjugation
`a + bω ↦ b + aω` up to the unit identification of coordinates. -/
theorem eisensteinNorm224_symm (a b : ℤ) :
    eisensteinNorm224 a b = eisensteinNorm224 b a := by
  unfold eisensteinNorm224
  ring

/-- **Multiplicativity of the norm form (Phase 224, proved):** for the
Eisenstein product `(a + bω)(c + dω) = (ac - bd) + (ad + bc - bd)ω`
(using `ω² = -1 - ω`), the norm of the product is the product of the
norms. This is the elementary shadow of `N(αβ) = N(α)N(β)`; no ring
structure on `ℤ[ω]` is constructed. -/
theorem eisensteinNorm224_mul (a b c d : ℤ) :
    eisensteinNorm224 (a * c - b * d) (a * d + b * c - b * d) =
      eisensteinNorm224 a b * eisensteinNorm224 c d := by
  unfold eisensteinNorm224
  ring

/-- The key identity, forward (Phase 224, proved):
`N(x + 3y, 6y) = x² + 27y²`. -/
theorem eisensteinNorm224_add_three_mul (x y : ℤ) :
    eisensteinNorm224 (x + 3 * y) (6 * y) = x ^ 2 + 27 * y ^ 2 := by
  unfold eisensteinNorm224
  ring

/-- The key identity, backward (Phase 224, proved):
`N(a, 6y) = (a - 3y)² + 27y²`. -/
theorem eisensteinNorm224_of_six_mul (a y : ℤ) :
    eisensteinNorm224 a (6 * y) = (a - 3 * y) ^ 2 + 27 * y ^ 2 := by
  unfold eisensteinNorm224
  ring

/-- **Bridge to Mathlib's `ℤ[√-3]` subring (Phase 224, proved):**
`Zsqrtd.norm ⟨x, 3y⟩ = x² + 27y²` in `Zsqrtd (-3)`, i.e. the
`√-3`-coordinate norm `x² + 3(3y)²` of `x + 3y√-3`. This ring is the
proper subring `ℤ[√-3] ⊊ ℤ[ω]` (see header); the identity shows the
`27`-form is the norm form of that subring restricted to
`√-3`-coefficients divisible by `3`, and by
`eisensteinNorm224_add_three_mul` it agrees with the Eisenstein norm
at `(x + 3y, 6y)`. -/
theorem zsqrtd_norm_eq_sq_add224 (x y : ℤ) :
    Zsqrtd.norm (⟨x, 3 * y⟩ : Zsqrtd (-3)) = x ^ 2 + 27 * y ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

/-! ## 2. The unconditional elementary equivalence -/

/-- **Elementary equivalence over `ℤ` (Phase 224, proved):**
`n = x² + 27y²` for some integers `x y` iff `n = N(a, b)` for some
integers `a b` with `6 ∣ b`. No primality is needed; see the file
header for the two `ring` identities. -/
theorem represented_int_iff_norm224 {n : ℤ} :
    (∃ x y : ℤ, n = x ^ 2 + 27 * y ^ 2) ↔
      ∃ a b : ℤ, n = eisensteinNorm224 a b ∧ 6 ∣ b := by
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨x + 3 * y, 6 * y, (eisensteinNorm224_add_three_mul x y).symm,
      ⟨y, rfl⟩⟩
  · rintro ⟨a, b, rfl, hb⟩
    obtain ⟨y, hy⟩ := hb
    exact ⟨a - 3 * y, y, by rw [hy, eisensteinNorm224_of_six_mul]⟩

/-- **Elementary equivalence for the Phase 223 `ℕ` form (Phase 224,
proved):** `representedByCubicForm223 p` (naturals `x y`) iff
`(p : ℤ) = N(a, b)` for integers `a b` with `6 ∣ b`. The `ℤ → ℕ`
direction takes `natAbs` (`(x.natAbs : ℤ)² = x²`). -/
theorem representedByCubicForm223_iff_norm224 {p : ℕ} :
    representedByCubicForm223 p ↔
      ∃ a b : ℤ, (p : ℤ) = eisensteinNorm224 a b ∧ 6 ∣ b := by
  constructor
  · intro h
    obtain ⟨x, y, hxy⟩ := h
    have hcast : (p : ℤ) = (x : ℤ) ^ 2 + 27 * (y : ℤ) ^ 2 := by
      exact_mod_cast hxy
    refine ⟨(x : ℤ) + 3 * (y : ℤ), 6 * (y : ℤ), ?_, ⟨(y : ℤ), rfl⟩⟩
    rw [hcast, eisensteinNorm224_add_three_mul]
  · rintro ⟨a, b, hab, hb⟩
    obtain ⟨y, hy⟩ := hb
    have hℤ : (p : ℤ) = (a - 3 * y) ^ 2 + 27 * y ^ 2 := by
      rw [hab, hy, eisensteinNorm224_of_six_mul]
    refine ⟨(a - 3 * y).natAbs, y.natAbs, ?_⟩
    have h2 : (p : ℤ) =
        ((a - 3 * y).natAbs : ℤ) ^ 2 + 27 * (y.natAbs : ℤ) ^ 2 := by
      rw [Int.natAbs_sq, Int.natAbs_sq]
      exact hℤ
    exact_mod_cast h2

/-! ## 3. Sharpness: `3 ∣ b` and `a ≡ b (mod 3)` do not suffice -/

/-- `7` is not represented by `x² + 27y²` over `ℕ` (Phase 224, proved
finite check): `y ≥ 1` already exceeds `7`, and no square `≤ 7`
equals `7`. -/
theorem not_representedByCubicForm223_seven :
    ¬ representedByCubicForm223 7 := by
  rintro ⟨x, y, hxy⟩
  have hx : x ≤ 2 := by
    by_contra hc
    have hc3 : 3 ≤ x := by omega
    have h9 : 9 ≤ x ^ 2 := by
      calc (9 : ℕ) = 3 ^ 2 := by norm_num
        _ ≤ x ^ 2 := Nat.pow_le_pow_left hc3 2
    omega
  have hy : y = 0 := by
    by_contra hc
    have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hc
    have h27 : 27 ≤ 27 * y ^ 2 := by
      have hle : (1 : ℕ) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hy1 2
      nlinarith
    omega
  interval_cases x <;> simp [hy] at hxy

/-- **Counterexamples showing `6 ∣ b` is sharp (Phase 224, proved):**
`N(2, 3) = 7` with `3 ∣ 3`, and `N(-1, 2) = 7` with `-1 ≡ 2 (mod 3)`
(so `N(-1, 2)` has `a ≡ b (mod 3)`), yet `7` is not of the form
`x² + 27y²`. Hence neither "`3 ∣ b`" nor "`a ≡ b (mod 3)`" can
replace "`6 ∣ b`" in §2: the evenness of `b` is essential. -/
theorem norm224_counterexamples224 :
    (∃ a b : ℤ, (7 : ℤ) = eisensteinNorm224 a b ∧ 3 ∣ b) ∧
      (∃ a b : ℤ, (7 : ℤ) = eisensteinNorm224 a b ∧ a ≡ b [ZMOD 3]) ∧
        ¬ representedByCubicForm223 7 := by
  refine ⟨⟨2, 3, by norm_num [eisensteinNorm224], by norm_num⟩,
    ⟨-1, 2, by norm_num [eisensteinNorm224], by decide⟩,
    not_representedByCubicForm223_seven⟩

/-! ## 4. The primary form for primes `≡ 1 (mod 6)` -/

/-- **Primary Eisenstein representative (Phase 224):** `p` is the norm
`N(a, b) = a² - ab + b²` of integers `a b` with `a ≡ 2 (mod 3)`
(the primary condition `π ≡ 2` in `ℤ[ω]/(3)`) and `6 ∣ b`
(`b ≡ 0 (mod 3)` and `b` even, i.e. the `π ≡ 1 (mod 2)` condition
on the `b`-coordinate). -/
def primaryEisensteinRep224 (p : ℕ) : Prop :=
  ∃ a b : ℤ, (p : ℤ) = eisensteinNorm224 a b ∧ a ≡ 2 [ZMOD 3] ∧ 6 ∣ b

/-- For prime `p ≡ 1 (mod 6)` represented by `x² + 27y²` over `ℕ`,
`3 ∤ x` (Phase 224, proved): otherwise `3 ∣ p`, forcing `p = 3`,
contradicting `6 ∣ p - 1`. This is what makes the primary sign
choice in the next theorem possible. -/
theorem not_three_dvd_of_represented_prime224 {p : ℕ} (hp : p.Prime)
    (h6 : 6 ∣ p - 1) {x y : ℕ} (h : p = x ^ 2 + 27 * y ^ 2) :
    ¬ 3 ∣ x := by
  intro hx
  obtain ⟨k, hk⟩ := hx
  have h3p : 3 ∣ p := by
    rw [h, hk]
    exact ⟨3 * k ^ 2 + 9 * y ^ 2, by ring⟩
  rcases hp.eq_one_or_self_of_dvd 3 h3p with h1 | h3eq
  · norm_num at h1
  · obtain ⟨c, hc⟩ := h6
    omega

/-- **Primary equivalence for primes (Phase 224, proved):** for prime
`p` with `6 ∣ p - 1`, `p = x² + 27y²` over `ℕ` iff `p` has a primary
Eisenstein representative `N(a, b)` with `a ≡ 2 (mod 3)` and `6 ∣ b`.
Forward: `3 ∤ x`, so `x % 3 ∈ {1, 2}`; take `b = 6y` and
`a = ±x + 3y` with the sign making `a ≡ 2 (mod 3)` (both signs give
norm `x² + 27y²` by `ring`). Reverse: only `6 ∣ b` is used, via §2. -/
theorem representedByCubicForm223_iff_primary224 {p : ℕ} (hp : p.Prime)
    (h6 : 6 ∣ p - 1) :
    representedByCubicForm223 p ↔ primaryEisensteinRep224 p := by
  constructor
  · intro h
    obtain ⟨x, y, hxy⟩ := h
    have h3x : ¬ 3 ∣ x := not_three_dvd_of_represented_prime224 hp h6 hxy
    have hxmod : x % 3 = 1 ∨ x % 3 = 2 := by omega
    have hcast : (p : ℤ) = (x : ℤ) ^ 2 + 27 * (y : ℤ) ^ 2 := by
      exact_mod_cast hxy
    rcases hxmod with hx1 | hx2
    · refine ⟨-(x : ℤ) + 3 * (y : ℤ), 6 * (y : ℤ), ?_, ?_, ⟨(y : ℤ), rfl⟩⟩
      · rw [hcast]
        unfold eisensteinNorm224
        ring
      · unfold Int.ModEq at *
        omega
    · refine ⟨(x : ℤ) + 3 * (y : ℤ), 6 * (y : ℤ), ?_, ?_, ⟨(y : ℤ), rfl⟩⟩
      · rw [hcast, eisensteinNorm224_add_three_mul]
      · unfold Int.ModEq at *
        omega
  · intro h
    obtain ⟨a, b, hab, -, hb⟩ := h
    exact representedByCubicForm223_iff_norm224.mpr ⟨a, b, hab, hb⟩

/-- **Oddness of the primary `a`-coordinate is automatic (Phase 224,
proved):** if `(p : ℤ) = N(a, b)` with `6 ∣ b` and `p` odd, then `a`
is odd. Proof by parity: `a` even and `b` even would make
`N(a, b)` even. Hence for odd `p` the primary condition plus
`6 ∣ b` already encodes `π ≡ 1 (mod 2)` (`a` odd, `b` even). -/
theorem odd_a_of_norm224_eq_odd224 {p : ℕ} {a b : ℤ} (hp : Odd p)
    (h : (p : ℤ) = eisensteinNorm224 a b) (hb : 6 ∣ b) :
    Odd a := by
  rcases Int.even_or_odd a with he | ho
  · exfalso
    obtain ⟨k, hk⟩ := he
    obtain ⟨c, hc⟩ := hb
    have hpe : Even (p : ℤ) := by
      rw [h]
      unfold eisensteinNorm224
      rw [hk, hc]
      exact ⟨2 * k ^ 2 - 6 * k * c + 18 * c ^ 2, by ring⟩
    have hpp : Even p := by exact_mod_cast hpe
    exact (Nat.not_even_iff_odd.mpr hp) hpp
  · exact ho

/-- For odd `p`, a primary representative may additionally be taken
with `a` odd (Phase 224, proved): the two existential statements
(without and with the explicit `Odd a` conjunct, i.e. `π` primary
and `π ≡ 1 (mod 2)` in coordinates) are equivalent. -/
theorem primaryRep224_iff_primaryOddRep224 {p : ℕ} (hpodd : Odd p) :
    primaryEisensteinRep224 p ↔
      ∃ a b : ℤ, (p : ℤ) = eisensteinNorm224 a b ∧
        a ≡ 2 [ZMOD 3] ∧ 6 ∣ b ∧ Odd a := by
  constructor
  · rintro ⟨a, b, hab, ha3, hb6⟩
    exact ⟨a, b, hab, ha3, hb6, odd_a_of_norm224_eq_odd224 hpodd hab hb6⟩
  · rintro ⟨a, b, hab, ha3, hb6, -⟩
    exact ⟨a, b, hab, ha3, hb6⟩

/-! ## 5. The remaining cubic reciprocity input and the reduction -/

/-- **Cubic reciprocity input, Eisenstein form (Phase 224; OPEN,
Tier B):** for prime `p ≡ 1 (mod 6)`, `2` is a cubic residue mod `p`
iff `p` has a primary Eisenstein representative `N(a, b)` with
`a ≡ 2 (mod 3)` and `6 ∣ b`. Classically: take `π` primary above
`p` (`p = π·π̄` in the Euclidean ring `ℤ[ω]`); cubic reciprocity
`(2/π)₃ = (π/2)₃` (both primary, coprime to `3`) and the
supplementary law `(π/2)₃ = 1 ↔ π ≡ 1 (mod 2)` identify cubic
residuacity of `2` with the primary representative being
`≡ 1 (mod 2)`, i.e. `a` odd (automatic here, §4) and `b` even.
The existential form also packages the existence of the primary
`π` (splitting + primary associate). None of Euclidean `ℤ[ω]`,
splitting, or cubic reciprocity is in Mathlib or proved here
(KUM_B R10, KUM_E §2); this is exactly the remaining input. -/
def CubicReciprocityHyp224 : Prop :=
  ∀ p : ℕ, p.Prime → 6 ∣ p - 1 →
    (cubicResidueTwo223 p ↔ primaryEisensteinRep224 p)

/-- **Reduction (Phase 224, proved):** `CubicReciprocityHyp224`
implies the Phase 223 input `EisensteinCubicFormInput223`, by the
proved primary equivalence of §4. The remaining mathematical
content is precisely `CubicReciprocityHyp224` (cubic reciprocity in
`ℤ[ω]` for the primary prime above `p`, plus splitting/primary
existence); no further elementary step is hidden. -/
theorem eisensteinCubicFormInput223_of_cubicReciprocity224
    (h : CubicReciprocityHyp224) :
    EisensteinCubicFormInput223 := by
  intro p hp h6
  exact (h p hp h6).trans (representedByCubicForm223_iff_primary224 hp h6).symm

/-- **The two named inputs are equivalent (Phase 224, proved):**
`CubicReciprocityHyp224 ↔ EisensteinCubicFormInput223`, via the
elementary primary equivalence. This records honestly that Phase 224
translates the Phase 223 criterion into Eisenstein coordinates; it
does not prove either side. -/
theorem cubicReciprocityHyp224_iff_eisensteinCubicFormInput223 :
    CubicReciprocityHyp224 ↔ EisensteinCubicFormInput223 := by
  constructor
  · exact eisensteinCubicFormInput223_of_cubicReciprocity224
  · intro h p hp h6
    exact (h p hp h6).trans (representedByCubicForm223_iff_primary224 hp h6)

/-- **Conditional bridge in primary coordinates (Phase 224, proved
conditional on `CubicReciprocityHyp224`):** for prime `p ≡ 1 (mod 6)`
with `p ∤ 4`, `powResidueValC220 p 3 4 = 1` iff `p` has a primary
Eisenstein representative. Combines the Phase 223 bridge
`powResidueValC220_three_four_eq_one_iff223` with
`CubicReciprocityHyp224`. -/
theorem powResidueValC220_three_four_eq_one_iff_primary224
    (hrec : CubicReciprocityHyp224) {p : ℕ} (hp : p.Prime)
    (h6 : 6 ∣ p - 1) (ha : (((4 : ℤ)) : ZMod p) ≠ 0) :
    powResidueValC220 p 3 (4 : ℤ) = 1 ↔ primaryEisensteinRep224 p :=
  (powResidueValC220_three_four_eq_one_iff223 hp h6 ha).trans
    (hrec p hp h6)

/-! ## 6. Finite sanity witnesses -/

/-- `43 = 4² + 27·1²` (Phase 224, finite check). -/
theorem representedByCubicForm223_fortythree :
    representedByCubicForm223 43 :=
  ⟨4, 1, by norm_num⟩

/-- `43` has the primary representative `(-1, 6)`:
`N(-1, 6) = 1 + 6 + 36 = 43`, `-1 ≡ 2 (mod 3)`, `6 ∣ 6`
(Phase 224, finite check). Consistent with `2` being a cubic
residue mod `43` (Phase 170: `two_pow_fourteen_mod43_eq_one170`). -/
theorem primaryEisensteinRep224_fortythree :
    primaryEisensteinRep224 43 :=
  ⟨-1, 6, by norm_num [eisensteinNorm224], by decide, ⟨1, rfl⟩⟩

/-- `7` has no primary representative (Phase 224, proved): by the
primary equivalence at the prime `7 ≡ 1 (mod 6)` and
`not_representedByCubicForm223_seven`. Consistent with `2` not
being a cubic residue mod `7` (Phase 170:
`two_pow_two_mod7_ne_one170`). -/
theorem not_primaryEisensteinRep224_seven :
    ¬ primaryEisensteinRep224 7 :=
  fun h => not_representedByCubicForm223_seven
    ((representedByCubicForm223_iff_primary224 (by norm_num) (by norm_num)).mpr h)

end ProofGen.Erdos479
