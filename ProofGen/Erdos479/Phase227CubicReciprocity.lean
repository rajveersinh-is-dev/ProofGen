module

public import ProofGen.Erdos479.Phase226Reciprocity
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Phase 227 — the three named inputs of Phase 226

Phase 226 (`Phase226Reciprocity.lean`) built `ℤ[ω]` as a Euclidean domain,
the cubic symbol `cubicSymbol226`, and the supplementary law at `2`, and
reduced the Phase 224 cubic criterion to three named inputs:

* `SplitPrimaryHyp226` — every prime `p ≡ 1 (mod 6)` has a primary prime
  `π` above it (`Nπ = p`);
* `CubicSymbolTwoResidueHyp226` — `(2/π)₃ = 0 ↔ 2` cubic residue mod `Nπ`;
* `CubicReciprocityHyp226` — `(2/π)₃ = (π/2)₃` for primary prime `π`.

This file attacks all three. Results (statuses are proved below unless
labelled OPEN; see the docstrings):

1. **`SplitPrimaryHyp226` is proved** (`splitPrimaryHyp226_proved227`),
   by the same route as Mathlib's `Nat.Prime.sq_add_sq` in `ℤ[i]`:
   Cauchy's theorem (`exists_prime_orderOf_dvd_card`) gives an element of
   order `3` in `(ZMod p)ˣ`; its root-of-unity relation `t²+t+1=0` makes
   `(p : ℤ[ω])` non-prime (the element `-t+ω` has norm divisible by `p`
   but is not divisible by `p`), hence non-irreducible in the UFD
   `ℤ[ω]`, and a factor of `p` has norm `p`. The primary associate is
   then picked out by the finite mod-`3` unit table
   (`exists_primary_associate227`).

2. **`CubicSymbolTwoResidueHyp226` as stated in Phase 226 is false**
   (`not_cubicSymbolTwoResidueHyp226`): at `π = 2` the symbol is the
   junk value `0` (no witness exists mod `2`), while
   `cubicResidueTwo223 4` is false. The *correct* statement restricts
   to `Nπ` a rational prime `p ≡ 1 (mod 6)`; that version is proved
   (`cubicSymbolTwoResidueHyp227_corrected`) directly from divisibility:
   `π ∣ 2^e - 1 ↔ p ∣ 2^e - 1` because `π ∣ p` in `ℤ[ω]` (via
   `π·π̄ = Nπ`) and norms. No quotient-field identification is needed.

3. **`(π/2)₃` explicit trichotomy proved**
   (`cubicSymbol_two_eq_zero/one/two_iff227`), extending Phase 226's
   `= 0` case: the value is `0,1,2` according as `π mod 2` is
   `1, ω, ω²`, i.e. parity patterns `(odd,even)`, `(even,odd)`,
   `(odd,odd)` of `(re, im)`.

4. **Cubic reciprocity `(2/π)₃ = (π/2)₃`: partial.** Proved: the case
   `π = 2` (both sides are the same junk symbol, value `0` by
   `cubicSymbol_two_two_eq_zero227`), and the reduction of the split
   case to a zero-case plus a sign-case
   (`cubicReciprocity_eq_iff_zero_one227`), assembled into
   `cubicReciprocityHyp224_of_227` from the two named split inputs
   `CubicReciprocityZero227` / `CubicReciprocityOne227`. The split
   case — equivalently `2` cubic residue mod `p ↔ π ≡ 1 (mod 2)` plus
   the sign — is the classical cubic reciprocity law for the pair
   `(π, 2)` and remains **OPEN** here; the exact remaining statements
   are `CubicReciprocityZero227` and `CubicReciprocityOne227`. The
   inert (squared-norm) case of `CubicReciprocityHyp226` is also not
   proved here. No infinitude is claimed; Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

namespace EisensteinInt226

/-- `ofInt n ∣ x ↔ n ∣ re x ∧ n ∣ im x` (Phase 227): divisibility by a
rational integer in `ℤ[ω]` is coordinatewise. -/
theorem ofInt_dvd_iff227 {n : ℤ} {x : EisensteinInt226} :
    ofInt n ∣ x ↔ n ∣ x.re ∧ n ∣ x.im := by
  constructor
  · rintro ⟨c, hc⟩
    constructor
    · have h := congrArg re hc
      simp [mul_re, ofInt_re, ofInt_im] at h
      exact ⟨c.re, by linarith [h]⟩
    · have h := congrArg im hc
      simp [mul_im, ofInt_re, ofInt_im] at h
      exact ⟨c.im, by linarith [h]⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    ext <;> simp [mul_re, mul_im, ofInt_re, ofInt_im] <;> linarith

/-- The natural cast `((p : ℕ) : ℤ[ω])` is `ofInt (p : ℤ)` (Phase 227). -/
theorem natCast_eq_ofInt227 (p : ℕ) : ((p : EisensteinInt226)) = ofInt (p : ℤ) := by
  rw [ofInt_eq_intCast226]
  simp

/-- `norm ((p : ℕ) : ℤ[ω]) = (p : ℤ)^2` (Phase 227). -/
theorem norm_natCast227 (p : ℕ) : norm ((p : EisensteinInt226)) = (p : ℤ) ^ 2 := by
  rw [natCast_eq_ofInt227, norm_ofInt]

/-- `(2 : ℤ[ω])^k - 1 = ofInt (2^k - 1)` (Phase 227): rational powers stay
rational. -/
theorem two_pow_sub_one_eq_ofInt227 (k : ℕ) :
    (2 : EisensteinInt226) ^ k - 1 = ofInt ((2 : ℤ) ^ k - 1) := by
  simp [ofInt_eq_intCast226]

/-- If `Nπ = (p : ℤ)` then `π ∣ ofInt p` in `ℤ[ω]` (Phase 227), since
`π · π̄ = Nπ`. This is the key elementary bridge: congruences mod `π`
of rational integers imply congruences mod `p`, and conversely. -/
theorem dvd_ofInt_of_norm_eq227 {π : EisensteinInt226} {p : ℕ}
    (h : norm π = (p : ℤ)) : π ∣ ofInt (p : ℤ) :=
  ⟨conj π, by rw [mul_conj, h]; rfl⟩

/-- Fermat divisibility: for prime `p ≡ 1 (mod 6)`,
`(p : ℤ) ∣ 2^(p-1) - 1` (Phase 227, via `Int.prime_dvd_pow_sub_one`). -/
theorem int_dvd_two_pow_sub_one227 {p : ℕ} (hp : p.Prime) (h6 : 6 ∣ p - 1) :
    (p : ℤ) ∣ (2 : ℤ) ^ (p - 1) - 1 := by
  obtain ⟨c, hc⟩ := h6
  have hp1 : 1 ≤ p := hp.pos
  have hpeq : p = 6 * c + 1 := by omega
  have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
    refine ⟨-(3 * (c : ℤ)), 1, ?_⟩
    have hpc : (p : ℤ) = 6 * (c : ℤ) + 1 := by exact_mod_cast hpeq
    linarith
  exact Int.prime_dvd_pow_sub_one hp hcop

/-- Factorisation `β³ - 1 = (β-1)(β-ω)(β-ω²)` in `ℤ[ω]` (Phase 227):
a pure coordinate identity, since `1 + ω + ω² = 0` and `ω³ = 1`. -/
theorem cube_sub_one_factor227 (β : EisensteinInt226) :
    β ^ 3 - 1 = (β - 1) * (β - omega) * (β - omega ^ 2) := by
  ext <;> simp [pow_succ, mul_re, mul_im, sub_re, sub_im, one_re, one_im,
    omega_re, omega_im] <;> ring

/-- `N(ω^j) = 1` for all `j` (Phase 227). -/
theorem norm_omega_pow227 (j : ℕ) : norm (omega ^ j) = 1 := by
  induction j with
  | zero => simp [norm, one_re, one_im]
  | succ j ih => rw [pow_succ, norm_mul, ih, omega_norm, mul_one]

set_option maxHeartbeats 800000 in
/-- **Primary associate normalization (Phase 227, proved):** if
`N x = (p : ℤ)` for a prime `p ≡ 1 (mod 6)`, some associate of `x` is
primary. Proof: reduce `(a, b) = (re x, im x)` mod `3`; the norm
condition `a²-ab+b² ≡ 1 (mod 3)` leaves exactly the six unit residues,
and for each the table below (`(0,1)↦(1,1)`, `(0,2)↦(-1,-1)`,
`(1,0)↦(-1,0)`, `(1,1)↦ω`, `(2,0)↦1`, `(2,2)↦-ω`) gives a unit
multiple that is `≡ 2 (mod 3)`. Units have norm `1`, so the norm (hence
primeness, by `prime_of_norm_eq_natPrime226`) is unchanged. -/
theorem exists_primary_associate227 {x : EisensteinInt226} {p : ℕ}
    (hp : p.Prime) (h6 : 6 ∣ p - 1) (hx : norm x = (p : ℤ)) :
    ∃ y : EisensteinInt226, Prime y ∧ Primary226 y ∧ norm y = (p : ℤ) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, hc⟩ := h6
  have hppos : 1 ≤ p := hp.pos
  have hpmod3 : p % 3 = 1 := by omega
  have hcongr : a ^ 2 - a * b + b ^ 2 ≡ 1 [ZMOD 3] := by
    have hx' : a ^ 2 - a * b + b ^ 2 = (p : ℤ) := hx
    rw [hx']
    unfold Int.ModEq
    omega
  have hra : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by
    have h1 := Int.emod_nonneg a (by norm_num : (3 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 3)
    omega
  have hrb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by
    have h1 := Int.emod_nonneg b (by norm_num : (3 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos b (by norm_num : (0 : ℤ) < 3)
    omega
  have hmod : (a % 3) ^ 2 - (a % 3) * (b % 3) + (b % 3) ^ 2 ≡ 1 [ZMOD 3] := by
    have haa : a ≡ a % 3 [ZMOD 3] := (Int.mod_modEq a 3).symm
    have hbb : b ≡ b % 3 [ZMOD 3] := (Int.mod_modEq b 3).symm
    exact (((haa.pow 2).sub (haa.mul hbb)).add (hbb.pow 2)).symm.trans hcongr
  rcases hra with ha | ha | ha <;> rcases hrb with hb | hb | hb
  · exfalso
    rw [ha, hb] at hmod
    norm_num [Int.ModEq] at hmod
  · have hnormy : norm ((⟨1, 1⟩ : EisensteinInt226) * ⟨a, b⟩) = (p : ℤ) := by
      rw [norm_mul]
      have hu : norm (⟨1, 1⟩ : EisensteinInt226) = 1 := by norm_num [norm]
      rw [hu, one_mul]
      exact hx
    have hprime : Prime ((⟨1, 1⟩ : EisensteinInt226) * ⟨a, b⟩) :=
      prime_of_norm_eq_natPrime226 hp (by rw [hnormy, Int.natAbs_natCast])
    refine ⟨(⟨1, 1⟩ : EisensteinInt226) * ⟨a, b⟩, hprime, ⟨?_, ?_⟩, hnormy⟩ <;>
      unfold Int.ModEq <;> simp [mul_re, mul_im] <;> omega
  · have hnormy : norm ((⟨-1, -1⟩ : EisensteinInt226) * ⟨a, b⟩) = (p : ℤ) := by
      rw [norm_mul]
      have hu : norm (⟨-1, -1⟩ : EisensteinInt226) = 1 := by norm_num [norm]
      rw [hu, one_mul]
      exact hx
    have hprime : Prime ((⟨-1, -1⟩ : EisensteinInt226) * ⟨a, b⟩) :=
      prime_of_norm_eq_natPrime226 hp (by rw [hnormy, Int.natAbs_natCast])
    refine ⟨(⟨-1, -1⟩ : EisensteinInt226) * ⟨a, b⟩, hprime, ⟨?_, ?_⟩, hnormy⟩ <;>
      unfold Int.ModEq <;> simp [mul_re, mul_im] <;> omega
  · have hnormy : norm ((⟨-1, 0⟩ : EisensteinInt226) * ⟨a, b⟩) = (p : ℤ) := by
      rw [norm_mul]
      have hu : norm (⟨-1, 0⟩ : EisensteinInt226) = 1 := by norm_num [norm]
      rw [hu, one_mul]
      exact hx
    have hprime : Prime ((⟨-1, 0⟩ : EisensteinInt226) * ⟨a, b⟩) :=
      prime_of_norm_eq_natPrime226 hp (by rw [hnormy, Int.natAbs_natCast])
    refine ⟨(⟨-1, 0⟩ : EisensteinInt226) * ⟨a, b⟩, hprime, ⟨?_, ?_⟩, hnormy⟩ <;>
      unfold Int.ModEq <;> simp [mul_re, mul_im] <;> omega
  · have hnormy : norm ((⟨0, 1⟩ : EisensteinInt226) * ⟨a, b⟩) = (p : ℤ) := by
      rw [norm_mul]
      have hu : norm (⟨0, 1⟩ : EisensteinInt226) = 1 := by norm_num [norm]
      rw [hu, one_mul]
      exact hx
    have hprime : Prime ((⟨0, 1⟩ : EisensteinInt226) * ⟨a, b⟩) :=
      prime_of_norm_eq_natPrime226 hp (by rw [hnormy, Int.natAbs_natCast])
    refine ⟨(⟨0, 1⟩ : EisensteinInt226) * ⟨a, b⟩, hprime, ⟨?_, ?_⟩, hnormy⟩ <;>
      unfold Int.ModEq <;> simp [mul_re, mul_im] <;> omega
  · exfalso
    rw [ha, hb] at hmod
    norm_num [Int.ModEq] at hmod
  · have hnormy : norm ((⟨1, 0⟩ : EisensteinInt226) * ⟨a, b⟩) = (p : ℤ) := by
      rw [norm_mul]
      have hu : norm (⟨1, 0⟩ : EisensteinInt226) = 1 := by norm_num [norm]
      rw [hu, one_mul]
      exact hx
    have hprime : Prime ((⟨1, 0⟩ : EisensteinInt226) * ⟨a, b⟩) :=
      prime_of_norm_eq_natPrime226 hp (by rw [hnormy, Int.natAbs_natCast])
    refine ⟨(⟨1, 0⟩ : EisensteinInt226) * ⟨a, b⟩, hprime, ⟨?_, ?_⟩, hnormy⟩ <;>
      unfold Int.ModEq <;> simp [mul_re, mul_im] <;> omega
  · exfalso
    rw [ha, hb] at hmod
    norm_num [Int.ModEq] at hmod
  · have hnormy : norm ((⟨0, -1⟩ : EisensteinInt226) * ⟨a, b⟩) = (p : ℤ) := by
      rw [norm_mul]
      have hu : norm (⟨0, -1⟩ : EisensteinInt226) = 1 := by norm_num [norm]
      rw [hu, one_mul]
      exact hx
    have hprime : Prime ((⟨0, -1⟩ : EisensteinInt226) * ⟨a, b⟩) :=
      prime_of_norm_eq_natPrime226 hp (by rw [hnormy, Int.natAbs_natCast])
    refine ⟨(⟨0, -1⟩ : EisensteinInt226) * ⟨a, b⟩, hprime, ⟨?_, ?_⟩, hnormy⟩ <;>
      unfold Int.ModEq <;> simp [mul_re, mul_im] <;> omega

/-- **Splitting of `p ≡ 1 (mod 6)` in `ℤ[ω]` (Phase 227, proved):**
some `x` has `N x = p`. Route (adapting Mathlib's Gaussian
`sq_add_sq_of_nat_prime_of_not_irreducible`): Cauchy gives `u` of order
`3` in `(ZMod p)ˣ`; `t = ↑u` satisfies `t²+t+1 = 0` in `ZMod p`. For an
integer representative `n` of `t`, `α = ⟨-n, 1⟩` has norm `n²+n+1`
divisible by `p`, but `(p : ℤ[ω]) ∤ α` and `∤ ᾱ` (imaginary parts
`±1`), so `(p : ℤ[ω])` is not prime, hence not irreducible in the UFD
`ℤ[ω]`; a non-unit factor of `(p : ℤ[ω])` has norm `p` (norms multiply
to `p²`, neither is `1`, `Nat.Prime.mul_eq_prime_sq_iff`). -/
theorem exists_norm_eq_prime227 {p : ℕ} (hp : p.Prime) (h6 : 6 ∣ p - 1) :
    ∃ x : EisensteinInt226, norm x = (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hdvd3 : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    obtain ⟨c, hc⟩ := h6
    have hppos : 1 ≤ p := hp.pos
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3 hdvd3
  have hupow : u ^ 3 = 1 := by
    rw [← hu]
    exact pow_orderOf_eq_one u
  set t : ZMod p := (u : ZMod p) with htdef
  have htpow : t ^ 3 = 1 := by
    have h := congrArg Units.val hupow
    simpa [htdef] using h
  have htne : t ≠ 1 := by
    intro h
    have hu1 : u = 1 := Units.ext h
    rw [hu1, orderOf_one] at hu
    norm_num at hu
  have htroot : t ^ 2 + t + 1 = 0 := by
    have hfact : (t - 1) * (t ^ 2 + t + 1) = 0 := by
      have hring : (t - 1) * (t ^ 2 + t + 1) = t ^ 3 - 1 := by ring
      rw [hring, htpow]
      simp
    rcases mul_eq_zero.mp hfact with h | h
    · exact absurd (sub_eq_zero.mp h) htne
    · exact h
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ZMod p) = t := ⟨t.val, ZMod.natCast_zmod_val t⟩
  have hdvdint : (p : ℤ) ∣ (n : ℤ) ^ 2 + (n : ℤ) + 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    have hcast : ((n : ℤ) : ZMod p) = t := by
      rw [Int.cast_natCast]
      exact hn
    simp only [Int.cast_add, Int.cast_pow, Int.cast_one, hcast]
    exact htroot
  set α : EisensteinInt226 := ⟨-(n : ℤ), 1⟩ with hαdef
  have hnormα : norm α = (n : ℤ) ^ 2 + (n : ℤ) + 1 := by
    simp only [norm, hαdef]
    ring
  have hnotdvdα : ¬ ((p : EisensteinInt226)) ∣ α := by
    intro hdvd
    rw [natCast_eq_ofInt227, ofInt_dvd_iff227] at hdvd
    have h1 : (p : ℤ) ∣ 1 := hdvd.2
    have hp1 : p ∣ 1 := by exact_mod_cast h1
    rw [Nat.dvd_one] at hp1
    have hp2 := hp.two_le
    omega
  have hnotdvdconj : ¬ ((p : EisensteinInt226)) ∣ conj α := by
    intro hdvd
    rw [natCast_eq_ofInt227, ofInt_dvd_iff227] at hdvd
    have h1 : (p : ℤ) ∣ 1 := by
      have h2 : (p : ℤ) ∣ (-1 : ℤ) := hdvd.2
      simpa using h2
    have hp1 : p ∣ 1 := by exact_mod_cast h1
    rw [Nat.dvd_one] at hp1
    have hp2 := hp.two_le
    omega
  have hnotprime : ¬ Prime ((p : EisensteinInt226)) := by
    intro hprime
    have hdvdprod : ((p : EisensteinInt226)) ∣ α * conj α := by
      have heq : α * conj α = ofInt ((n : ℤ) ^ 2 + (n : ℤ) + 1) := by
        rw [mul_conj, hnormα]
        rfl
      rw [heq, natCast_eq_ofInt227, ofInt_dvd_iff227]
      exact ⟨hdvdint, dvd_zero _⟩
    rcases hprime.dvd_or_dvd hdvdprod with h | h
    · exact hnotdvdα h
    · exact hnotdvdconj h
  have hnotirr : ¬ Irreducible ((p : EisensteinInt226)) :=
    fun hirr => hnotprime (irreducible_iff_prime.mp hirr)
  have hpu : ¬ IsUnit ((p : EisensteinInt226)) := by
    intro hu
    have h1 : norm ((p : EisensteinInt226)) = 1 := norm_eq_one_iff_isUnit226.mpr hu
    rw [norm_natCast227] at h1
    have h2 : p ^ 2 = 1 := by exact_mod_cast h1
    have hp2 := hp.two_le
    nlinarith
  obtain ⟨a, b, hpab, hau, hbu⟩ :
      ∃ a b : EisensteinInt226, ((p : EisensteinInt226)) = a * b ∧
        ¬ IsUnit a ∧ ¬ IsUnit b := by
    simpa [irreducible_iff, hpu, not_forall, not_or] using hnotirr
  have hnormprod : (norm a).natAbs * (norm b).natAbs = p ^ 2 := by
    have h := congrArg norm hpab
    rw [norm_mul, norm_natCast227] at h
    have h2 := congrArg Int.natAbs h
    simp [Int.natAbs_mul] at h2
    exact h2.symm
  have hAne : (norm a).natAbs ≠ 1 := by
    intro hA
    apply hau
    apply norm_eq_one_iff_isUnit226.mp
    have hnn := norm_nonneg a
    omega
  have hBne : (norm b).natAbs ≠ 1 := by
    intro hB
    apply hbu
    apply norm_eq_one_iff_isUnit226.mp
    have hnn := norm_nonneg b
    omega
  have hAp := (hp.mul_eq_prime_sq_iff hAne hBne).mp hnormprod
  refine ⟨a, ?_⟩
  have hnn := norm_nonneg a
  omega

/-- **`SplitPrimaryHyp226` proved (Phase 227):** every prime
`p ≡ 1 (mod 6)` splits as `p = π·π̄` with `π` a primary prime of norm
`p`. Combines `exists_norm_eq_prime227` (splitting) with
`exists_primary_associate227` (primary associate). This discharges
"name input 1" of Phase 226. -/
theorem splitPrimaryHyp226_proved227 : SplitPrimaryHyp226 := by
  intro p hp h6
  obtain ⟨x, hx⟩ := exists_norm_eq_prime227 hp h6
  obtain ⟨y, hprime, hprim, hnorm⟩ := exists_primary_associate227 hp h6 hx
  exact ⟨y, hprime, hprim, hnorm⟩

/-- `cubicExp226 π = (p-1)/3` when `Nπ = (p : ℤ)` (Phase 227). -/
theorem cubicExp_eq_of_norm227 {π : EisensteinInt226} {p : ℕ}
    (h : norm π = (p : ℤ)) : cubicExp226 π = (p - 1) / 3 := by
  simp [cubicExp226, h]

/-- **Existence of a cubic witness for `2` mod `π` (Phase 227, proved):**
if `Nπ = p` is prime, `p ≡ 1 (mod 6)`, and `π` is prime, then some
`j < 3` has `2^e ≡ ω^j (mod π)`, `e = (Nπ-1)/3`. Proof: `π ∣ p`
(`π·π̄ = Nπ`) and `p ∣ 2^(p-1)-1` in `ℤ` (Fermat), so
`π ∣ (2^e)³ - 1 = (2^e-1)(2^e-ω)(2^e-ω²)`; primeness of `π` puts `π`
into one factor. No quotient-field cardinality is used. -/
theorem exists_cubicWitness_two_of_norm_prime227 {π : EisensteinInt226} {p : ℕ}
    (hp : p.Prime) (h6 : 6 ∣ p - 1) (hπ : Prime π) (hnorm : norm π = (p : ℤ)) :
    ∃ j : ℕ, j < 3 ∧ CubicWitness226 (2 : EisensteinInt226) π j := by
  have hexp : cubicExp226 π = (p - 1) / 3 := cubicExp_eq_of_norm227 hnorm
  have h3e : 3 * cubicExp226 π = p - 1 := by
    rw [hexp]
    obtain ⟨c, hc⟩ := h6
    have hppos : 1 ≤ p := hp.pos
    omega
  have hdvdpow : π ∣ (2 : EisensteinInt226) ^ (p - 1) - 1 := by
    rw [two_pow_sub_one_eq_ofInt227]
    exact dvd_trans (dvd_ofInt_of_norm_eq227 hnorm)
      (ofInt_dvd_iff227.mpr ⟨int_dvd_two_pow_sub_one227 hp h6, dvd_zero _⟩)
  have hβ : π ∣ ((2 : EisensteinInt226) ^ cubicExp226 π) ^ 3 - 1 := by
    have heq : ((2 : EisensteinInt226) ^ cubicExp226 π) ^ 3 =
        (2 : EisensteinInt226) ^ (p - 1) := by
      rw [← pow_mul, mul_comm (cubicExp226 π) 3, h3e]
    rw [heq]
    exact hdvdpow
  rw [cube_sub_one_factor227] at hβ
  rcases hπ.dvd_or_dvd hβ with h | h
  · rcases hπ.dvd_or_dvd h with h1 | h1
    · exact ⟨0, by norm_num, by simpa [CubicWitness226] using h1⟩
    · exact ⟨1, by norm_num, by simpa [CubicWitness226] using h1⟩
  · exact ⟨2, by norm_num, by simpa [CubicWitness226] using h⟩

set_option maxHeartbeats 400000 in
/-- **Uniqueness of cubic witnesses for `2` mod `π` (Phase 227, proved)**
in the split case `Nπ = p ≡ 1 (mod 6)`: two witnesses differ by a
multiple of `π` dividing a difference of cube roots of unity, all of
norm `3`, forcing `p ∣ 3` in `ℤ`, impossible. -/
theorem cubicWitness_two_unique_of_norm_prime227 {π : EisensteinInt226} {p : ℕ}
    (hp : p.Prime) (h6 : 6 ∣ p - 1) (hnorm : norm π = (p : ℤ)) {j k : ℕ}
    (hj : j < 3) (hk : k < 3)
    (hwj : CubicWitness226 (2 : EisensteinInt226) π j)
    (hwk : CubicWitness226 (2 : EisensteinInt226) π k) : j = k := by
  have hdvd : π ∣ omega ^ k - omega ^ j := by
    have h := dvd_sub hwj hwk
    have heq : ((2 : EisensteinInt226) ^ cubicExp226 π - omega ^ j) -
        ((2 : EisensteinInt226) ^ cubicExp226 π - omega ^ k) =
        omega ^ k - omega ^ j := by abel
    rwa [heq] at h
  interval_cases j <;> interval_cases k
  all_goals try rfl
  all_goals
    have hnormdvd := norm_dvd_of_dvd226 hdvd
    rw [hnorm] at hnormdvd
    norm_num [norm, pow_succ, pow_two, sub_re, sub_im, mul_re, mul_im,
      omega_re, omega_im, one_re, one_im] at hnormdvd
    obtain ⟨c, hc⟩ := hnormdvd
    have hp3 : p ∣ 3 := by
      refine ⟨c.natAbs, ?_⟩
      have hcc := congrArg Int.natAbs hc
      simp [Int.natAbs_mul] at hcc
      exact hcc
    rcases (show Nat.Prime 3 by norm_num).eq_one_or_self_of_dvd p hp3 with h1 | h3
    · have hp2 := hp.two_le
      omega
    · obtain ⟨c, hc⟩ := h6
      have hppos : 1 ≤ p := hp.pos
      omega

/-- **Congruence bridge (Phase 227, proved):** for `Nπ = p` prime,
`π ∣ 2^e - 1` in `ℤ[ω]` iff `p ∣ 2^e - 1` in `ℤ`, where
`e = cubicExp226 π`. Forward: take norms (`p ∣ (2^e-1)²`, hence divide
`2^e-1`); backward: `π ∣ p` (`dvd_ofInt_of_norm_eq227`). -/
theorem dvd_two_pow_cubicExp_iff227 {π : EisensteinInt226} {p : ℕ}
    (hp : p.Prime) (hnorm : norm π = (p : ℤ)) :
    π ∣ (2 : EisensteinInt226) ^ cubicExp226 π - 1 ↔
      (p : ℤ) ∣ (2 : ℤ) ^ cubicExp226 π - 1 := by
  constructor
  · intro h
    rw [two_pow_sub_one_eq_ofInt227] at h
    have hd := norm_dvd_of_dvd226 h
    rw [hnorm, norm_ofInt] at hd
    exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd
  · intro h
    rw [two_pow_sub_one_eq_ofInt227]
    exact dvd_trans (dvd_ofInt_of_norm_eq227 hnorm)
      (ofInt_dvd_iff227.mpr ⟨h, dvd_zero _⟩)

/-- **Corrected symbol/residue criterion (Phase 227, proved):** for a
prime `π` with `Nπ = (p : ℤ)`, `p` prime, `p ≡ 1 (mod 6)`,
`(2/π)₃ = 0` (Phase 226 symbol) iff `2^((p-1)/3) = 1` in `ZMod p`
(`cubicResidueTwo223 p`). Via existence+uniqueness of the witness
(`exists_/unique_cubicWitness_two_of_norm_prime227`), the symbol is
`0` iff the `j=0` witness holds, iff `π ∣ 2^e-1`, iff `p ∣ 2^e-1` in
`ℤ` (`dvd_two_pow_cubicExp_iff227`). Primarity of `π` is not needed. -/
theorem cubicSymbol_two_eq_zero_iff_cubicResidue227 {π : EisensteinInt226} {p : ℕ}
    (hp : p.Prime) (h6 : 6 ∣ p - 1) (hπ : Prime π) (hnorm : norm π = (p : ℤ)) :
    cubicSymbol226 (2 : EisensteinInt226) π = 0 ↔ cubicResidueTwo223 p := by
  have hex := exists_cubicWitness_two_of_norm_prime227 hp h6 hπ hnorm
  have hw0iff : cubicSymbol226 (2 : EisensteinInt226) π = 0 ↔
      CubicWitness226 (2 : EisensteinInt226) π 0 := by
    constructor
    · intro hsym
      obtain ⟨hwsym, hltsym⟩ := cubicSymbol_spec226 hex
      have hval : (cubicSymbol226 (2 : EisensteinInt226) π).val = 0 := by
        rw [hsym]
        rfl
      rwa [hval] at hwsym
    · intro hw0
      have h := cubicSymbol_eq_of_witness_unique226 (by norm_num) hw0
        (fun k hk hwk => cubicWitness_two_unique_of_norm_prime227 hp h6 hnorm
          hk (by norm_num) hwk hw0)
      simpa using h
  have hw0dvd : CubicWitness226 (2 : EisensteinInt226) π 0 ↔
      π ∣ (2 : EisensteinInt226) ^ cubicExp226 π - 1 := by
    simp [CubicWitness226]
  rw [hw0iff, hw0dvd, dvd_two_pow_cubicExp_iff227 hp hnorm]
  have hexp : cubicExp226 π = (p - 1) / 3 := cubicExp_eq_of_norm227 hnorm
  rw [hexp]
  unfold cubicResidueTwo223
  constructor
  · intro hdvd
    have hz : (((2 : ℤ) ^ ((p - 1) / 3) - 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    have hz2 : (2 : ZMod p) ^ ((p - 1) / 3) - 1 = 0 := by
      push_cast at hz
      exact hz
    exact sub_eq_zero.mp hz2
  · intro hpow
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [hpow]
    simp

/-- The Phase 226 symbol `(2/2)₃` is the junk value `0` (Phase 227):
no witness exists mod `2`, since `2 ∣ 2 - ω^j` would give `2 ∣ ω^j`,
of norm `1`, contradicting `N(2) = 4`. -/
theorem cubicSymbol_two_two_eq_zero227 :
    cubicSymbol226 (2 : EisensteinInt226) (2 : EisensteinInt226) = 0 := by
  have hno : ¬ ∃ j : ℕ, j < 3 ∧
      CubicWitness226 (2 : EisensteinInt226) (2 : EisensteinInt226) j := by
    rintro ⟨j, -, hw⟩
    have hdiff : (2 : EisensteinInt226) ∣ (2 : EisensteinInt226) - omega ^ j := by
      have h := hw
      unfold CubicWitness226 at h
      rwa [cubicExp_two226, pow_one] at h
    have hdvdω : (2 : EisensteinInt226) ∣ omega ^ j := by
      have hsub := dvd_sub (dvd_refl (2 : EisensteinInt226)) hdiff
      simpa using hsub
    have hd := norm_dvd_of_dvd226 hdvdω
    rw [norm_two226, norm_omega_pow227] at hd
    norm_num at hd
  simp [cubicSymbol226, hno]

/-- **`CubicSymbolTwoResidueHyp226` (Phase 226) is false as stated**
(Phase 227, proved): it quantifies over all primary primes `π`,
including `π = 2`. There the symbol is junk `0`
(`cubicSymbol_two_two_eq_zero227`), but
`cubicResidueTwo223 (N 2) = cubicResidueTwo223 4` is false
(`(2 : ZMod 4)^1 = 2 ≠ 1`). The correct statement is
`cubicSymbol_two_eq_zero_iff_cubicResidue227` above (restrict to
`Nπ` a rational prime `≡ 1 (mod 6)`). -/
theorem not_cubicSymbolTwoResidueHyp226_227 :
    ¬ CubicSymbolTwoResidueHyp226 := by
  intro h
  have h2 := h (2 : EisensteinInt226) prime_two226 primary_two226
  have hres := h2.mp cubicSymbol_two_two_eq_zero227
  have hfalse : ¬ cubicResidueTwo223 (norm (2 : EisensteinInt226)).natAbs := by
    rw [norm_two226]
    show ¬ cubicResidueTwo223 4
    unfold cubicResidueTwo223
    decide
  exact hfalse hres

/-- Symbol mod `2` equals `(j : ZMod 3)` iff `j` is a witness
(Phase 227), from Phase 226 existence+uniqueness mod `2`. -/
theorem cubicSymbol_two_eq_cast_iff227 {α : EisensteinInt226}
    (hα : ¬ (2 : EisensteinInt226) ∣ α) {j : ℕ} (hj : j < 3) :
    cubicSymbol226 α (2 : EisensteinInt226) = ((j : ℕ) : ZMod 3) ↔
      CubicWitness226 α (2 : EisensteinInt226) j := by
  have hex := exists_cubicWitness_two226 hα
  constructor
  · intro hsym
    obtain ⟨hwsym, hltsym⟩ := cubicSymbol_spec226 hex
    have hval : (cubicSymbol226 α (2 : EisensteinInt226)).val = j := by
      rw [hsym]
      exact ZMod.val_natCast_of_lt hj
    rwa [hval] at hwsym
  · intro hw
    exact cubicSymbol_eq_of_witness_unique226 hj hw
      (fun k hk hwk => cubicWitness_two_unique226 hk hj hwk hw)

/-- **`(α/2)₃ = 1` criterion (Phase 227, proved):** iff `α ≡ ω (mod 2)`,
i.e. `re α` even and `im α` odd. Companion to Phase 226's `= 0` case. -/
theorem cubicSymbol_two_eq_one_iff227 {α : EisensteinInt226}
    (hα : ¬ (2 : EisensteinInt226) ∣ α) :
    cubicSymbol226 α (2 : EisensteinInt226) = 1 ↔ Even α.re ∧ Odd α.im := by
  rw [show (1 : ZMod 3) = ((1 : ℕ) : ZMod 3) by simp,
    cubicSymbol_two_eq_cast_iff227 hα (by norm_num)]
  constructor
  · intro hw
    unfold CubicWitness226 at hw
    rw [cubicExp_two226, pow_one, pow_one] at hw
    obtain ⟨c, hc⟩ := hw
    have h1 := congrArg re hc
    have h2 := congrArg im hc
    simp [sub_re, sub_im, mul_re, mul_im, two_eq226, omega_re, omega_im] at h1 h2
    exact ⟨⟨c.re, by linarith⟩, ⟨c.im, by linarith⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    unfold CubicWitness226
    rw [cubicExp_two226, pow_one, pow_one]
    refine ⟨⟨u, v⟩, ?_⟩
    ext <;> simp [sub_re, sub_im, mul_re, mul_im, two_eq226, omega_re, omega_im] <;>
      omega

/-- **`(α/2)₃ = 2` criterion (Phase 227, proved):** iff `α ≡ ω² (mod 2)`,
i.e. `re α` and `im α` both odd. -/
theorem cubicSymbol_two_eq_two_iff227 {α : EisensteinInt226}
    (hα : ¬ (2 : EisensteinInt226) ∣ α) :
    cubicSymbol226 α (2 : EisensteinInt226) = 2 ↔ Odd α.re ∧ Odd α.im := by
  rw [show (2 : ZMod 3) = ((2 : ℕ) : ZMod 3) by norm_num,
    cubicSymbol_two_eq_cast_iff227 hα (by norm_num)]
  constructor
  · intro hw
    unfold CubicWitness226 at hw
    rw [cubicExp_two226, pow_one] at hw
    obtain ⟨c, hc⟩ := hw
    have h1 := congrArg re hc
    have h2 := congrArg im hc
    simp [sub_re, sub_im, mul_re, mul_im, two_eq226, pow_two, omega_re, omega_im] at h1 h2
    exact ⟨⟨c.re - 1, by linarith⟩, ⟨c.im - 1, by linarith⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    unfold CubicWitness226
    rw [cubicExp_two226, pow_one]
    refine ⟨⟨u + 1, v + 1⟩, ?_⟩
    ext <;> simp [sub_re, sub_im, mul_re, mul_im, two_eq226, pow_two, omega_re,
      omega_im] <;> omega

/-- **`(α/2)₃` trichotomy (Phase 227, proved):** for `2 ∤ α` the symbol
is `0`, `1`, or `2` (no junk value), by Phase 226 existence mod `2`. -/
theorem cubicSymbol_two_eq_zero_or_one_or_two227 {α : EisensteinInt226}
    (hα : ¬ (2 : EisensteinInt226) ∣ α) :
    cubicSymbol226 α (2 : EisensteinInt226) = 0 ∨
      cubicSymbol226 α (2 : EisensteinInt226) = 1 ∨
      cubicSymbol226 α (2 : EisensteinInt226) = 2 := by
  obtain ⟨j, hj, hw⟩ := exists_cubicWitness_two226 hα
  have h := (cubicSymbol_two_eq_cast_iff227 hα hj).mpr hw
  interval_cases j <;> simp_all

/-- The cubic symbol takes values in `{0,1,2}` whenever a witness
exists (Phase 227): so value lemmas never see the junk case. -/
theorem cubicSymbol_eq_zero_or_one_or_two_of_exists227
    {α π : EisensteinInt226}
    (hex : ∃ j : ℕ, j < 3 ∧ CubicWitness226 α π j) :
    cubicSymbol226 α π = 0 ∨ cubicSymbol226 α π = 1 ∨
      cubicSymbol226 α π = 2 := by
  obtain ⟨hwsym, hltsym⟩ := cubicSymbol_spec226 hex
  have hvaleq : cubicSymbol226 α π =
      (((cubicSymbol226 α π).val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val _).symm
  have hlt := hltsym
  interval_cases h : (cubicSymbol226 α π).val <;> simp_all

/-- Reciprocity at `π = 2` (Phase 227): both sides are the identical
junk symbol `cubicSymbol226 2 2`, so the equality is `rfl`. This is
the only case of `CubicReciprocityHyp226` that is syntactic. -/
theorem cubicReciprocity_at_two227 :
    cubicSymbol226 (2 : EisensteinInt226) (2 : EisensteinInt226) =
      cubicSymbol226 (2 : EisensteinInt226) (2 : EisensteinInt226) := rfl

/-- **Reciprocity at a split prime reduced to zero+one cases
(Phase 227, proved):** for prime `π` with `Nπ = (p : ℤ)`, `p` prime,
`p ≡ 1 (mod 6)`, the equality `(2/π)₃ = (π/2)₃` is equivalent to the
conjunction of the `0`-case and `1`-case equivalences. (The `2`-case
then follows since both symbols lie in `{0,1,2}`.) The two remaining
statements are precisely the open content of cubic reciprocity for
the pair `(π, 2)` in the split case; see `CubicReciprocityZero227` /
`CubicReciprocityOne227` below. -/
theorem cubicReciprocity_eq_iff_zero_one227 {π : EisensteinInt226} {p : ℕ}
    (hp : p.Prime) (h6 : 6 ∣ p - 1) (hπ : Prime π) (hnorm : norm π = (p : ℤ)) :
    cubicSymbol226 (2 : EisensteinInt226) π =
        cubicSymbol226 π (2 : EisensteinInt226) ↔
      (cubicSymbol226 (2 : EisensteinInt226) π = 0 ↔
        cubicSymbol226 π (2 : EisensteinInt226) = 0) ∧
      (cubicSymbol226 (2 : EisensteinInt226) π = 1 ↔
        cubicSymbol226 π (2 : EisensteinInt226) = 1) := by
  constructor
  · intro heq
    constructor
    · rw [heq]
    · rw [heq]
  · rintro ⟨hzero, hone⟩
    have hex := exists_cubicWitness_two_of_norm_prime227 hp h6 hπ hnorm
    have hv1 := cubicSymbol_eq_zero_or_one_or_two_of_exists227 hex
    have hnatAbs : (norm π).natAbs = p := by
      rw [hnorm]
      simp
    have hnot2 : ¬ (2 : EisensteinInt226) ∣ π :=
      not_two_dvd_of_norm_natAbs_prime226 hp h6 hnatAbs
    have hv2 := cubicSymbol_two_eq_zero_or_one_or_two227 hnot2
    rcases hv1 with h1 | h1 | h1 <;> rcases hv2 with h2 | h2 | h2 <;> rw [h1, h2]
    · exfalso
      have hz := hzero.mp h1
      rw [h2] at hz
      exact (by decide : ¬ ((1 : ZMod 3) = 0)) hz
    · exfalso
      have hz := hzero.mp h1
      rw [h2] at hz
      exact (by decide : ¬ ((2 : ZMod 3) = 0)) hz
    · exfalso
      have hz := hzero.mpr h2
      rw [h1] at hz
      exact (by decide : ¬ ((1 : ZMod 3) = 0)) hz
    · exfalso
      have ho := hone.mp h1
      rw [h2] at ho
      exact (by decide : ¬ ((2 : ZMod 3) = 1)) ho
    · exfalso
      have hz := hzero.mpr h2
      rw [h1] at hz
      exact (by decide : ¬ ((2 : ZMod 3) = 0)) hz
    · exfalso
      have ho := hone.mpr h2
      rw [h1] at ho
      exact (by decide : ¬ ((2 : ZMod 3) = 1)) ho

end EisensteinInt226

/-- **Corrected symbol/residue identification (Phase 227, proved):**
the Phase 226 statement `CubicSymbolTwoResidueHyp226` restricted to
primary primes `π` whose norm is a rational prime `≡ 1 (mod 6)` (the
restriction is necessary: the unrestricted statement is false at
`π = 2`, `not_cubicSymbolTwoResidueHyp226_227`). -/
def CubicSymbolTwoResidueHyp227Corrected : Prop :=
  ∀ π : EisensteinInt226, Prime π → EisensteinInt226.Primary226 π →
    ((EisensteinInt226.norm π).natAbs).Prime →
    6 ∣ (EisensteinInt226.norm π).natAbs - 1 →
    (EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226) π = 0 ↔
      cubicResidueTwo223 (EisensteinInt226.norm π).natAbs)

/-- `CubicSymbolTwoResidueHyp227Corrected` is proved (Phase 227). -/
theorem cubicSymbolTwoResidueHyp227_corrected :
    CubicSymbolTwoResidueHyp227Corrected := by
  intro π hπ _ hp h6
  apply EisensteinInt226.cubicSymbol_two_eq_zero_iff_cubicResidue227 hp h6 hπ
  have hnn := EisensteinInt226.norm_nonneg π
  omega

/-- **Open zero-case of split cubic reciprocity (Phase 227; named,
OPEN):** for every split prime `π` (`Nπ = p ≡ 1 (mod 6)` prime),
`(2/π)₃ = 0 ↔ (π/2)₃ = 0`. By the proved criteria this is
`cubicResidueTwo223 p ↔ Odd (re π) ∧ Even (im π)`. -/
def CubicReciprocityZero227 : Prop :=
  ∀ (π : EisensteinInt226) (p : ℕ), Prime π →
    EisensteinInt226.norm π = (p : ℤ) → p.Prime → 6 ∣ p - 1 →
    (EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226) π = 0 ↔
      EisensteinInt226.cubicSymbol226 π (2 : EisensteinInt226) = 0)

/-- **Open sign case of split cubic reciprocity (Phase 227; named,
OPEN):** for every split prime `π`, `(2/π)₃ = 1 ↔ (π/2)₃ = 1`. -/
def CubicReciprocityOne227 : Prop :=
  ∀ (π : EisensteinInt226) (p : ℕ), Prime π →
    EisensteinInt226.norm π = (p : ℤ) → p.Prime → 6 ∣ p - 1 →
    (EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226) π = 1 ↔
      EisensteinInt226.cubicSymbol226 π (2 : EisensteinInt226) = 1)

/-- **Bridge (Phase 227, proved conditional on exactly the zero and
sign cases above):** `CubicReciprocityZero227 ∧ CubicReciprocityOne227`
imply `CubicReciprocityHyp224`, hence `EisensteinCubicFormInput223`.
This replaces Phase 226's `cubicReciprocityHyp224_of_226`, whose
premises include the false `CubicSymbolTwoResidueHyp226`: here the
splitting and residue inputs are the proved Phase 227 theorems, and
reciprocity is only used at split primes, via
`cubicReciprocity_eq_iff_zero_one227`. The proof is Phase 226's, with
those substitutions. -/
theorem cubicReciprocityHyp224_of_227 (hzero : CubicReciprocityZero227)
    (hone : CubicReciprocityOne227) : CubicReciprocityHyp224 := by
  intro p hp h6
  have hpodd : Odd p := by
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨c, hc⟩ := h6
      omega
    exact hp.odd_of_ne_two hp2
  have hrec_at : ∀ π : EisensteinInt226, Prime π →
      EisensteinInt226.norm π = (p : ℤ) →
      EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226) π =
        EisensteinInt226.cubicSymbol226 π (2 : EisensteinInt226) := by
    intro π hπprime hnorm
    exact (EisensteinInt226.cubicReciprocity_eq_iff_zero_one227 hp h6 hπprime
      hnorm).mpr ⟨hzero π p hπprime hnorm hp h6, hone π p hπprime hnorm hp h6⟩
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
      rw [← hrec_at π hπprime hnorm]
      exact hsym2
    have hnot2 : ¬ (2 : EisensteinInt226) ∣ π :=
      EisensteinInt226.not_two_dvd_of_norm_natAbs_prime226 hp h6 hnatAbs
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
    have hαnorm : EisensteinInt226.norm ⟨a, b⟩ = (p : ℤ) := by
      rw [EisensteinInt226.norm_eq224]
      exact hab.symm
    have hnatAbs : (EisensteinInt226.norm ⟨a, b⟩).natAbs = p := by
      rw [hαnorm]
      simp
    have hαprime : Prime (⟨a, b⟩ : EisensteinInt226) :=
      EisensteinInt226.prime_of_norm_eq_natPrime226 hp hnatAbs
    have hαnot2 : ¬ (2 : EisensteinInt226) ∣ (⟨a, b⟩ : EisensteinInt226) :=
      EisensteinInt226.not_two_dvd_of_norm_natAbs_prime226 hp h6 hnatAbs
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
      rw [hrec_at ⟨a, b⟩ hαprime hαnorm]
      exact hsymα2
    have hresid :=
      (EisensteinInt226.cubicSymbol_two_eq_zero_iff_cubicResidue227 hp h6
        hαprime hαnorm).mp hsym2α
    exact hresid

/-- Conditional Phase 223 criterion from the zero+sign inputs
(Phase 227): `CubicReciprocityZero227 ∧ CubicReciprocityOne227`
imply `EisensteinCubicFormInput223` (`2` cubic residue mod `p` iff
`p = x² + 27y²`). -/
theorem eisensteinCubicFormInput223_of_227 (hzero : CubicReciprocityZero227)
    (hone : CubicReciprocityOne227) : EisensteinCubicFormInput223 :=
  eisensteinCubicFormInput223_of_cubicReciprocity224
    (cubicReciprocityHyp224_of_227 hzero hone)

end ProofGen.Erdos479
