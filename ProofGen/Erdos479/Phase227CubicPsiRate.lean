module

public import ProofGen.Erdos479.Phase226HeckeRate
public import ProofGen.Erdos479.Phase226Reciprocity
public import ProofGen.Erdos479.Phase225ThreeExact
public import Mathlib.NumberTheory.NumberField.HeckeLFunction

/-!
# Erdős Problem 479: Phase 227 — the cubic Hecke ψ-rate over `ℚ(ω)`, its
theta correspondence, and a correction of the CM-elliptic identification

## Audit (Tier C): what Mathlib actually has

* `NumberField.HeckeCharacter R K` is the abbrev
  `(IdeleClassGroup R K) →ₜ* ℂ`
  (`Mathlib/NumberTheory/NumberField/HeckeLFunction.lean:39`), with
  `restrict`/`IsUnramifiedAt`/`localValue` (`:47,52,97`),
  `localPolynomial`/`localEulerFactor` (`:111,119`), and the definitions
  `LFunction`/`LSeries` (`:125,129`). That file is 134 lines and ends at
  the `LSeries` definition: a Mathlib search for `HeckeCharacter`
  returns only those declaration lines — no continuation, functional
  equation, zero-free region, nonvanishing, or prime ideal theorem for
  a Hecke `L`-function exists in Mathlib.
* There is no elliptic-curve `L`-function in Mathlib at all (search for
  an elliptic/modular `LFunction` returns no hits), so an identity
  `L(s, ψ) = L(s, E)` cannot even be stated with both sides Mathlib
  objects. §7 defines the elementary trace `a₇(E)` for `E : y² = x³+1`
  by point counting and uses it for the coefficient audit below.

## Correction: finite-order cubic χ is weight 1, not the weight-2 CM curve

The character in `CubicHeckePsiRate226` (Phase 226 §6) is, at every
split AP prime `𝔭_p`, pinned by reciprocity coherence
`(powResidueValC220 p 3 a)² = χ(𝔭_p) ∈ μ₃`
(`IsRecipChoice224`, Phase 224). A finite-order Hecke character of
`ℚ(ω)` induces to `ℚ` a dihedral (weight-1 theta / Artin)
`L`-function. The CM elliptic curve `E : y² = x³+1` instead has an
*infinite-order* Grössencharacter of type `(1,0)` over `ℚ(ω)`
(`ψ((π)) = π` for primary `π`), whose Euler factor at a split prime is
`1 - (π+π̄)X + pX²` — the `X²`-coefficient is `p`, not `1`. The two
objects are distinguished already at `p = 7` (§7, proved):
`a₇(E) = -4` by point counting, whereas the finite cubic pair trace
at `7` is `z + z² = -1` (`z = powResidueValC220 7 3 4 ≠ 1`, `z³ = 1`),
with pair factor `1 + X + X²`. Hence the naive identification
`L(s, ψ) = L(s, E)` is false at the Euler-factor level, and no
reduction of `CubicHeckePsiRate226` to an elliptic-curve ψ-rate is
claimed. The correct named correspondence is the theta/reciprocity
correspondence of §6 (`CubicThetaCorrespondence227`): one fixed
reciprocity `χ` (Phase 223) whose local values at split primes are
the cubic symbols, with local polynomial `1 - χ(𝔭)X` (proved §6).

## What is proved here

**Tier A (elementary, unconditional).**
- §1: the `p mod 3` table in `K₃ = ℚ(ω)` packaged in one place
  (split: 2 primes of norm `p`, `χ₃(p)=1`; inert: 1 prime of norm
  `p²`, `χ₃(p)=-1`; ramified at `3`), wrapping Phase 226.
- §2: `x²+3y²` representations. `p = N(a,b)` (Eisenstein norm) gives
  `4p = u²+3v²` with `u ≡ v (mod 2)`, and conversely under that parity
  condition; a prime `p ≠ 3` represented by `x²+3y²` satisfies
  `p ≡ 1 (mod 3)` (splitting detected mod 3). The separation witness
  `p = 7`: `7 = 2²+3·1²`, `χ₃(7)=1`, but `7 ≠ x²+27y²` and the cubic
  value at `a=4` is `≠ 1` — so `x²+3y²` (resp. `χ₃`) sees splitting,
  strictly coarser than the cubic form `x²+27y²`.
- §3: cubic values at `a = 4`: `z³ = 1`, `z = 1 ↔ (2/p)₃ = 1`
  (Phase 223 bridge), `Re z ∈ {1, -1/2}`, pair trace
  `z+z² ∈ {2, -1}`, pair factor `1+X+X²` in the nontrivial case.
- §4: the weighted sums over the AP finset; for `a = 4` the
  Hecke ψ-sum in `CubicHeckePsiRate226` equals the explicit weighted
  canonical sum (supplementary factor `1`, `χ(𝔭)² = z`), and its real
  part is *exactly* `(3/2)·(F - A/3)` where `A` is the `log p`-sum
  over the AP finset and `F` the `log p`-sum over AP primes with
  `(2/p)₃ = 1` (unconditional), resp. over `x²+27y²` primes
  (conditional on `CubicReciprocityHyp224`, via Phase 224).

**Tier A (conditional reduction).** §5: under the two named sector
rates `Form27SectorRate227` (the real part: `x²+27y²` weighted count
against `A/3`) and `CubicImSectorRate227` (the imaginary part: the
`ω` vs `ω²` sector difference, which neither `χ₃` nor the form count
sees), plus `CubicReciprocityHyp224`,
`cubicHeckePsiRate226_four_of_sector227` proves
`CubicHeckePsiRate226 4`. The reciprocity input itself follows from
the three Phase 226 named inputs (`CubicReciprocityHyp226`,
`SplitPrimaryHyp226`, `CubicSymbolTwoResidueHyp226`) by the proved
Phase 226 bridge, giving the combined corollary. This is the exact
reduction: `‖S‖ ≤ |Re S| + |Im S|`, no analytic step hidden.

**Tier B (named correspondence, OPEN content isolated).**
`CubicThetaCorrespondence227` (§6): existence of one reciprocity
character `χ` for `a = 4` with the split-prime local data
`χ(𝔭)² = z_p(4)`, `χ(𝔭) = z_p(4)²`, and `z_p(4)=1 ↔ p=x²+27y²`.
Proved: it follows from `KummerReciprocityHyp223RC 3 4` +
`EisensteinCubicFormInput223` (exactly the classical cubic
reciprocity content, absent from Mathlib), and it projects back to
`KummerReciprocityHyp223RC 3 4`.

**Tier C (audit).** §7: the CM point count at `7` and the
Euler-factor coefficient comparison refuting the naive
`L(s,ψ)=L(s,E)` identification; Mathlib API inventory above.

## Blockers (precise)

- `KummerReciprocityHyp223RC 3 4` / `CubicReciprocityHyp224`: cubic
  reciprocity over `ℚ(ω)` (Phase 226 route: reciprocity at `2` for
  primary `π`, splitting with primary associate, and
  `ℤ[ω]/(π) ≅ ZMod (Nπ)` — `cubicReciprocityHyp224_of_226`).
- `Form27SectorRate227`, `CubicImSectorRate227`: prime-ideal rates
  for the cubic ray-class sectors over `ℚ(ω)`. Mathlib has no Hecke
  PIT (only the `HeckeCharacter`/`LFunction` definitions above), and
  no Perron machinery for Hecke `L`-functions; the tree's Perron
  machinery is `riemannZeta`-specific (Phase 226 audit).
- General `a`: `CubicHeckePsiRate226 a` for `a ≠ 4` additionally
  carries the supplementary quadratic twist `(a/p)` (a fixed-modulus
  Dirichlet/Kronecker factor over `ℚ`); only the pure cubic case
  `a = 4` is reduced here.

Tier summary: **A** = §§1–4 proved pieces, §5 conditional reduction,
§6 packaging implications and local-polynomial identity;
**B** = `CubicThetaCorrespondence227`, `KummerReciprocityHyp223RC`,
`CubicReciprocityHyp224`, `Form27SectorRate227`,
`CubicImSectorRate227` (all named, open); **C** = §7 coefficient
audit and the Mathlib inventory. Erdős 479 remains open.
-/

set_option linter.style.haveILetI false
set_option linter.style.openClassical false
set_option linter.unusedVariables false

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter
open scoped NumberField Topology Polynomial

/-! ## 1. The `p mod 3` table in `K₃ = ℚ(ω)` (Phase 227 packaging) -/

/-- **Split case package (Phase 227, proved by wrapping Phase 226):**
for prime `p ≡ 1 (mod 3)`, `p ≠ 3`, there are `2` primes over `p` in
`K₃`, each of norm `p`, and `χ₃(p) = 1`. -/
theorem split_prime_data227 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hmod : p % 3 = 1) :
    (primesOverFinsetP (CyclotomicField 3 ℚ) p hp).card = 2 ∧
      chi3Dir226 (p : ZMod 3) = 1 ∧
      ∀ 𝔭 ∈ primesOverFinsetP (CyclotomicField 3 ℚ) p hp,
        Ideal.absNorm 𝔭 = p :=
  ⟨card_primesOverFinsetP_three226_of_mod_one hp hp3 hmod,
    chi3Dir226_prime_of_mod_one hmod,
    fun 𝔭 h𝔭 => absNorm_eq_prime_of_mod_one226 hp hp3 hmod h𝔭⟩

/-- **Inert case package (Phase 227, proved):** for prime
`p ≡ 2 (mod 3)`, `p ≠ 3`, there is `1` prime over `p` in `K₃`, of norm
`p²`, and `χ₃(p) = -1`. -/
theorem inert_prime_data227 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hmod : p % 3 = 2) :
    (primesOverFinsetP (CyclotomicField 3 ℚ) p hp).card = 1 ∧
      chi3Dir226 (p : ZMod 3) = -1 ∧
      ∀ 𝔭 ∈ primesOverFinsetP (CyclotomicField 3 ℚ) p hp,
        Ideal.absNorm 𝔭 = p ^ 2 :=
  ⟨card_primesOverFinsetP_three226_of_mod_two hp hp3 hmod,
    chi3Dir226_prime_of_mod_two hmod,
    fun 𝔭 h𝔭 => absNorm_eq_prime_sq_of_mod_two226 hp hp3 hmod h𝔭⟩

/-- **Ramified case package at `3` (Phase 227, proved):** one prime
over `3` in `K₃`, of norm `3`, and `χ₃(3) = 0`. -/
theorem ramified_prime_data227 :
    (primesOverFinsetP (CyclotomicField 3 ℚ) 3 (by norm_num)).card = 1 ∧
      chi3Dir226 ((3 : ℕ) : ZMod 3) = 0 ∧
      ∀ 𝔭 ∈ primesOverFinsetP (CyclotomicField 3 ℚ) 3 (by norm_num),
        Ideal.absNorm 𝔭 = 3 :=
  ⟨card_primesOverFinsetP_three226_at_three, chi3Dir226_three,
    fun 𝔭 h𝔭 => absNorm_eq_three_of_mem226 h𝔭⟩

/-! ## 2. Representations by `x²+3y²`: splitting vs the cubic form -/

/-- **`p` is represented by `x² + 3y²` over `ℤ` (Phase 227).** This is
the principal binary form of discriminant `-12`; representability of a
prime `p ≠ 3` detects splitting in `ℚ(ω)` (i.e. `p ≡ 1 (mod 3)`),
strictly coarser than the cubic form `x²+27y²` (see `p = 7` below). -/
def repSqAddThreeQuad227 (p : ℕ) : Prop :=
  ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 3 * y ^ 2

/-- **`p` is an Eisenstein norm (Phase 227):** `(p : ℤ) = N(a,b)` for
some integers `a b`. -/
def repEisensteinNorm227 (p : ℕ) : Prop :=
  ∃ a b : ℤ, (p : ℤ) = eisensteinNorm224 a b

/-- **Eisenstein norm gives `4p = u²+3v²` (Phase 227, proved):** with
`u = 2a - b`, `v = b` (Phase 224's `four_mul_eisensteinNorm224`). -/
theorem four_mul_eq_sq_add_three_of_repEisenstein227 {p : ℕ}
    (h : repEisensteinNorm227 p) :
    ∃ u v : ℤ, 4 * (p : ℤ) = u ^ 2 + 3 * v ^ 2 := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨2 * a - b, b, by rw [hab, four_mul_eisensteinNorm224]⟩

/-- **Parity converse (Phase 227, proved):** if `4p = u²+3v²` with
`u + v` even, then `p` is an Eisenstein norm, via `b = v`,
`a = (u+v)/2`. The parity hypothesis is necessary in general: it is
the condition `u ≡ v (mod 2)` for `(u,v)` to lie in the image of
`(a,b) ↦ (2a-b, b)`. -/
theorem repEisenstein_of_four_mul_eq227 {p : ℕ} {u v : ℤ}
    (h : 4 * (p : ℤ) = u ^ 2 + 3 * v ^ 2) (hpar : Even (u + v)) :
    repEisensteinNorm227 p := by
  obtain ⟨a, ha⟩ := hpar
  refine ⟨a, v, ?_⟩
  have h4 : 4 * eisensteinNorm224 a v = 4 * (p : ℤ) := by
    rw [four_mul_eisensteinNorm224, h]
    have h2a : 2 * a - v = u := by linarith
    rw [h2a]
  linarith

/-- **`x²+27y²` implies `x²+3y²` (Phase 227, proved):** take
`3y` in place of `y`. -/
theorem repSqAddThreeQuad227_of_represented27 {p : ℕ}
    (h : representedByCubicForm223 p) : repSqAddThreeQuad227 p := by
  obtain ⟨x, y, hxy⟩ := h
  refine ⟨(x : ℤ), 3 * (y : ℤ), ?_⟩
  have hcast : (p : ℤ) = (x : ℤ) ^ 2 + 27 * (y : ℤ) ^ 2 := by
    exact_mod_cast hxy
  rw [hcast]
  ring

/-- **Mod-3 necessity (Phase 227, proved):** a prime `p ≠ 3`
represented by `x²+3y²` satisfies `p ≡ 1 (mod 3)`. Proof: `p % 3 ∈
{1,2}` for prime `p ≠ 3` (Phase 226), and `p ≡ 2 (mod 3)` is
impossible since a square mod `3` is `0` or `1` while `3y² ≡ 0`. -/
theorem prime_mod_three_eq_one_of_repSqAddThree227 {p : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) (h : repSqAddThreeQuad227 p) : p % 3 = 1 := by
  rcases prime_mod_three_eq_one_or_two226 hp hp3 with h1 | h2
  · exact h1
  · exfalso
    obtain ⟨x, y, hxy⟩ := h
    have hcast : (p : ZMod 3) = (x : ZMod 3) ^ 2 := by
      have h3z : (3 : ZMod 3) = 0 := by decide
      have hcong := congrArg (fun t : ℤ => (t : ZMod 3)) hxy
      push_cast at hcong
      rw [h3z] at hcong
      simpa using hcong
    have hp2 : (p : ZMod 3) = 2 := by
      rw [← ZMod.natCast_mod p 3, h2]
      norm_num
    rcases zmod3_cases226 (x : ZMod 3) with hx | hx | hx <;>
      rw [hp2, hx] at hcast <;> exact absurd hcast (by decide)

/-- **The separation witness `p = 7` (Phase 227, proved):**
`7 = 2²+3·1²` and `χ₃(7) = 1` (split overhead `ℚ(ω)`), but `7` is
not `x²+27y²` and the cubic value at `a = 4` is `≠ 1` (Phases
224/226). So neither `χ₃` nor `x²+3y²` separates the cubic values. -/
theorem seven_separation227 :
    repSqAddThreeQuad227 7 ∧ ¬ representedByCubicForm223 7 ∧
      chi3Dir226 ((7 : ℕ) : ZMod 3) = 1 ∧
      powResidueValC220 7 3 (4 : ℤ) ≠ 1 :=
  ⟨⟨2, 1, by norm_num⟩, not_representedByCubicForm223_seven,
    chi3Dir226_seven, powResidueValC220_three_four_ne_one_at_seven226⟩

/-- **`p = 43` in both forms (Phase 227, proved):** `43` is
`x²+27y²`, hence `x²+3y²`, has primary representative `(-1,6)`, and
has cubic value `1` at `a = 4` (Phase 223 bridge + `decide`:
`43` is a cubic residue for `2`). Contrast `p = 7` above. -/
theorem fortythree_forms227 :
    representedByCubicForm223 43 ∧ repSqAddThreeQuad227 43 ∧
      primaryEisensteinRep224 43 ∧ powResidueValC220 43 3 (4 : ℤ) = 1 := by
  have hres : cubicResidueTwo223 43 := by
    show (2 : ZMod 43) ^ ((43 - 1) / 3) = 1
    decide
  have hval : powResidueValC220 43 3 (4 : ℤ) = 1 :=
    (powResidueValC220_three_four_eq_one_iff223 (by norm_num) (by norm_num)
      (by decide)).mpr hres
  exact ⟨representedByCubicForm223_fortythree,
    repSqAddThreeQuad227_of_represented27 representedByCubicForm223_fortythree,
    primaryEisensteinRep224_fortythree, hval⟩

/-! ## 3. Cubic values at `a = 4`: traces and real parts -/

/-- **Cube at `a = 4` (Phase 227, proved, pointwise form):** for prime
`p` with `6 ∣ p-1` and `p ∤ 4`, `(powResidueValC220 p 3 4)³ = 1`
(C220 spec clause 3 at `ℓ = 3`). -/
theorem powResidueValC220_three_four_cube227 {p : ℕ} (hp : p.Prime)
    (h6 : 6 ∣ p - 1) (ha : (((4 : ℤ)) : ZMod p) ≠ 0) :
    (powResidueValC220 p 3 (4 : ℤ)) ^ 3 = 1 :=
  (powResidueValC220_spec p 3 (4 : ℤ) (by norm_num) hp (by omega) ha).2.2.1 rfl

/-- **Pair trace (Phase 227, proved):** if `z³ = 1` and `z ≠ 1` then
`z + z² = -1`, from `(z-1)(z²+z+1) = z³-1 = 0`. -/
theorem add_sq_eq_neg_one_of_pow_three_ne_one227 {z : ℂ} (hz : z ^ 3 = 1)
    (hz1 : z ≠ 1) : z + z ^ 2 = -1 := by
  have hfact : (z - 1) * (z ^ 2 + z + 1) = 0 := by
    have h : (z - 1) * (z ^ 2 + z + 1) = z ^ 3 - 1 := by ring
    rw [h, hz, sub_self]
  rcases mul_eq_zero.mp hfact with h | h
  · exact absurd (eq_of_sub_eq_zero h) hz1
  · linear_combination h

/-- **Real part of a cube root of unity value (Phase 227, proved):**
if `z³ = 1` then `Re z = 1` if `z = 1`, else `-1/2`. Via
`conj z = z²` (Phase 225) and `Complex.add_conj`. -/
theorem re_of_pow_three227 {z : ℂ} (hz : z ^ 3 = 1) :
    z.re = if z = 1 then 1 else -1 / 2 := by
  by_cases hz1 : z = 1
  · rw [hz1]
    norm_num
  · rw [ite_eq_right hz1]
    have hconj : (starRingEnd ℂ) z = z ^ 2 := conj_eq_sq_of_pow_three225 hz
    have hsum := add_sq_eq_neg_one_of_pow_three_ne_one227 hz hz1
    have hadd := Complex.add_conj z
    rw [hconj] at hadd
    have hcast : ((2 * z.re : ℝ) : ℂ) = -1 := by
      rw [hsum] at hadd
      exact hadd.symm
    have hre : 2 * z.re = -1 := by exact_mod_cast hcast
    linarith

/-- **Pair factor in the nontrivial case (Phase 227, proved):** if
`z³ = 1`, `z ≠ 1`, then as complex polynomials in `x`,
`(1-zx)(1-z²x) = 1+x+x²`. This is the elementary shadow of the pair
of Euler factors at the two prime ideals above a split `p` for the
finite cubic character (values `z` and `z²` under conjugation);
contrast the elliptic factor at `p = 7` in §7. -/
theorem pair_factor227 {z : ℂ} (hz : z ^ 3 = 1) (hz1 : z ≠ 1) (x : ℂ) :
    (1 - z * x) * (1 - z ^ 2 * x) = 1 + x + x ^ 2 := by
  have hsum := add_sq_eq_neg_one_of_pow_three_ne_one227 hz hz1
  linear_combination (-x) * hsum + (x ^ 2) * hz

/-! ## 4. Weighted sums and the real-part identity -/

/-- Membership facts for the AP finset at `ℓ = 3` (Phase 227). -/
theorem prime_and_six_dvd_of_mem_ap227 {X : ℕ} {E : Finset ℕ} {p : ℕ}
    (hp : p ∈ apFinset169 X 3 E) : p.Prime ∧ 6 ∣ p - 1 := by
  obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
  exact ⟨hpprime, hdvd⟩

/-- For `p` in the `ℓ = 3` AP finset, `(4 : ZMod p) ≠ 0` (Phase 227,
proved): `p ∣ 4` would force the prime `p = 2`, contradicting
`6 ∣ p-1`. -/
theorem four_intCast_ne_zero_of_mem_ap227 {X : ℕ} {E : Finset ℕ} {p : ℕ}
    (hp : p ∈ apFinset169 X 3 E) : (((4 : ℤ)) : ZMod p) ≠ 0 := by
  obtain ⟨hpprime, h6⟩ := prime_and_six_dvd_of_mem_ap227 hp
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have hdvd : p ∣ 4 := by exact_mod_cast h0
  have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 2 ≤ p := hpprime.two_le
  interval_cases p
  · norm_num at h6
  · norm_num at h6
  · exact absurd hpprime (by decide)

/-- **The `log p`-sum over the `ℓ = 3` AP finset (Phase 227).** -/
noncomputable def apLogSum227 (X : ℕ) (E : Finset ℕ) : ℝ :=
  ∑ p ∈ apFinset169 X 3 E, Real.log (p : ℝ)

/-- **The `log p`-sum over AP primes that are cubic residues for `2`
(Phase 227).** -/
noncomputable def cubicResLogSum227 (X : ℕ) (E : Finset ℕ) : ℝ :=
  ∑ p ∈ (apFinset169 X 3 E).filter (fun p => cubicResidueTwo223 p),
    Real.log (p : ℝ)

/-- **The `log p`-sum over AP primes represented by `x²+27y²`
(Phase 227).** -/
noncomputable def form27LogSum227 (X : ℕ) (E : Finset ℕ) : ℝ :=
  ∑ p ∈ (apFinset169 X 3 E).filter (fun p => representedByCubicForm223 p),
    Real.log (p : ℝ)

/-- **The weighted canonical cubic sum at `a = 4` (Phase 227):**
`∑_{p∈AP} log p · z_p(4)`. -/
noncomputable def weightedCubicSum227 (X : ℕ) (E : Finset ℕ) : ℂ :=
  ∑ p ∈ apFinset169 X 3 E,
    ((Real.log (p : ℝ) : ℝ) : ℂ) * powResidueValC220 p 3 (4 : ℤ)

/-- **The Hecke ψ-sum of `CubicHeckePsiRate226` (Phase 227):** the
attach-sum `∑ log p · (supp_p(a) · χ(𝔭_p)²)`, spelled out so the
equality with `CubicHeckePsiRate226`'s inner sum is definitional. -/
noncomputable def cubicPsiSum227 (X : ℕ) (a : ℤ) (E : Finset ℕ)
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ))
      (CyclotomicField 3 ℚ))
    (vchoice : ∀ p : ℕ, p ∈ apFinset169 X 3 E →
      IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ))) : ℂ :=
  ∑ x ∈ (apFinset169 X 3 E).attach,
    ((Real.log (x.1 : ℝ) : ℝ) : ℂ) *
      (supplementary223 x.1 a * (χ.localValue (vchoice x.1 x.2)) ^ 2)

/-- **Hecke ψ-sum at `a = 4` = weighted canonical sum (Phase 227,
proved):** for a reciprocity choice, `supp_p(4) = 1` and
`χ(𝔭_p)² = (z_p²)² = z_p⁴ = z_p` (using `z_p³ = 1`), termwise. -/
theorem cubicPsiSum227_four_eq_weighted227 {X : ℕ} {E : Finset ℕ}
    {χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ))
      (CyclotomicField 3 ℚ)}
    {vchoice : ∀ p : ℕ, p ∈ apFinset169 X 3 E →
      IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ))}
    (hchoice : IsRecipChoice224 (4 : ℤ) χ vchoice) :
    cubicPsiSum227 X 4 E χ vchoice = weightedCubicSum227 X E := by
  unfold cubicPsiSum227 weightedCubicSum227
  rw [← Finset.sum_attach (apFinset169 X 3 E)
    (fun p => ((Real.log (p : ℝ) : ℝ) : ℂ) * powResidueValC220 p 3 (4 : ℤ))]
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨hpprime, h6⟩ := prime_and_six_dvd_of_mem_ap227 x.2
  have ha4 : (((4 : ℤ)) : ZMod x.1) ≠ 0 := four_intCast_ne_zero_of_mem_ap227 x.2
  have hz3 : (powResidueValC220 x.1 3 (4 : ℤ)) ^ 3 = 1 :=
    powResidueValC220_three_four_cube227 hpprime h6 ha4
  have hcoh := (hchoice x.1 x.2).2.2.2
  rw [supplementary223_four225 ha4, one_mul, ← hcoh]
  have h4 : ((powResidueValC220 x.1 3 (4 : ℤ)) ^ 2) ^ 2 =
      powResidueValC220 x.1 3 (4 : ℤ) := by
    calc ((powResidueValC220 x.1 3 (4 : ℤ)) ^ 2) ^ 2
        = (powResidueValC220 x.1 3 (4 : ℤ)) ^ 3 *
            powResidueValC220 x.1 3 (4 : ℤ) := by ring
      _ = powResidueValC220 x.1 3 (4 : ℤ) := by rw [hz3, one_mul]
  rw [h4]

/-- **Real-part identity, cubic-residue form (Phase 227, proved,
unconditional):** `Re ∑_{p∈AP} log p · z_p(4)
  = (3/2)·(∑_{p∈AP, (2/p)₃=1} log p - (∑_{p∈AP} log p)/3)`.
Per term: `Re z_p = 1` if `z_p = 1` (i.e. `(2/p)₃ = 1`, Phase 223
bridge), else `-1/2` (§3); hence
`log p·Re z_p = (3/2)·[indicator]·log p - (1/2)log p`. -/
theorem weightedCubicSum227_re_eq227 (X : ℕ) (E : Finset ℕ) :
    (weightedCubicSum227 X E).re =
      (3 / 2) * (cubicResLogSum227 X E - apLogSum227 X E / 3) := by
  have hterm : ∀ p ∈ apFinset169 X 3 E,
      Real.log (p : ℝ) * (powResidueValC220 p 3 (4 : ℤ)).re =
        (3 / 2) * (if cubicResidueTwo223 p then Real.log (p : ℝ) else 0) -
          (1 / 2) * Real.log (p : ℝ) := by
    intro p hp
    obtain ⟨hpprime, h6⟩ := prime_and_six_dvd_of_mem_ap227 hp
    have ha4 : (((4 : ℤ)) : ZMod p) ≠ 0 := four_intCast_ne_zero_of_mem_ap227 hp
    have hz3 : (powResidueValC220 p 3 (4 : ℤ)) ^ 3 = 1 :=
      powResidueValC220_three_four_cube227 hpprime h6 ha4
    have hbridge := powResidueValC220_three_four_eq_one_iff223 hpprime h6 ha4
    rw [re_of_pow_three227 hz3]
    by_cases h1 : powResidueValC220 p 3 (4 : ℤ) = 1
    · have hres : cubicResidueTwo223 p := hbridge.mp h1
      rw [ite_eq_left h1, ite_eq_left hres]
      ring
    · have hnres : ¬ cubicResidueTwo223 p := fun hr => h1 (hbridge.mpr hr)
      rw [ite_eq_right h1, ite_eq_right hnres]
      ring
  have hre : (weightedCubicSum227 X E).re =
      ∑ p ∈ apFinset169 X 3 E,
        Real.log (p : ℝ) * (powResidueValC220 p 3 (4 : ℤ)).re := by
    unfold weightedCubicSum227
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro p _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  rw [hre, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have h1 : (∑ p ∈ apFinset169 X 3 E, (3 / 2 : ℝ) *
        (if cubicResidueTwo223 p then Real.log (p : ℝ) else 0)) =
      (3 / 2) * cubicResLogSum227 X E := by
    unfold cubicResLogSum227
    rw [Finset.sum_filter, Finset.mul_sum]
  have h2 : (∑ p ∈ apFinset169 X 3 E, (1 / 2 : ℝ) * Real.log (p : ℝ)) =
      (1 / 2) * apLogSum227 X E := by
    unfold apLogSum227
    rw [Finset.mul_sum]
  rw [h1, h2]
  ring

/-- **Real-part identity, form-`27` version (Phase 227, proved
conditional on `CubicReciprocityHyp224`):** `(2/p)₃ = 1` primes in the
AP finset are exactly the `x²+27y²` primes (Phase 224 via
`eisensteinCubicFormInput223_of_cubicReciprocity224`), so the
unconditional identity of §4 reads with `form27LogSum227`. -/
theorem weightedCubicSum227_re_eq_form27_of_recip224
    (hrec : CubicReciprocityHyp224) (X : ℕ) (E : Finset ℕ) :
    (weightedCubicSum227 X E).re =
      (3 / 2) * (form27LogSum227 X E - apLogSum227 X E / 3) := by
  rw [weightedCubicSum227_re_eq227]
  have hEq : cubicResLogSum227 X E = form27LogSum227 X E := by
    unfold cubicResLogSum227 form27LogSum227
    congr 1
    apply Finset.filter_congr
    intro p hp
    obtain ⟨hpprime, h6⟩ := prime_and_six_dvd_of_mem_ap227 hp
    exact eisensteinCubicFormInput223_of_cubicReciprocity224 hrec p hpprime h6
  rw [hEq]

/-! ## 5. Sector rates and the reduction of `CubicHeckePsiRate226 4` -/

/-- **Form-`27` sector rate (Phase 227; OPEN, named):** the
`log p`-sum over AP primes represented by `x²+27y²` is within
`O(X/(log X)²)` of one third of the AP `log p`-sum. By §4 this is
exactly the real-part rate of the weighted cubic sum. It is a
ray-class sector prime ideal theorem over `ℚ(ω)`; Mathlib has no
Hecke PIT. -/
def Form27SectorRate227 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ E : Finset ℕ,
    |form27LogSum227 X E - apLogSum227 X E / 3| ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Cubic imaginary sector rate (Phase 227; OPEN, named):** the
imaginary part of the weighted cubic sum at `a = 4` is
`O(X/(log X)²)`. The imaginary part is `(√3/2)` times the signed
difference between the `ω` and `ω²` sectors (the two nonprincipal
ray classes of the split prime ideals mod the conductor); it is
seen by neither `χ₃` (Phase 226, `p = 7` witness) nor the form-`27`
count `Form27SectorRate227` (which sees only the real part, §4). -/
def CubicImSectorRate227 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ E : Finset ℕ,
    |(weightedCubicSum227 X E).im| ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **`CubicHeckePsiRate226 4` from the two sector rates (Phase 227,
proved conditional; Tier A reduction):** under
`CubicReciprocityHyp224`, `Form27SectorRate227`, and
`CubicImSectorRate227`, the log-weighted cubic Hecke sum at
`a = 4` is `O(X/(log X)²)` for every reciprocity choice. Proof:
§4 identifies the Hecke sum with the weighted canonical sum, §4's
form-`27` identity bounds the real part by `(3/2)` times the form
sector deviation, and `‖S‖ ≤ |Re S| + |Im S|`. No analytic input
beyond the two named sector rates is hidden. -/
theorem cubicHeckePsiRate226_four_of_sector227
    (hrec : CubicReciprocityHyp224) (hF : Form27SectorRate227)
    (hI : CubicImSectorRate227) : CubicHeckePsiRate226 4 := by
  obtain ⟨Cf, hCf, Xf, hFb⟩ := hF
  obtain ⟨Ci, hCi, Xi, hIb⟩ := hI
  refine ⟨(3 / 2) * Cf + Ci, by linarith, max Xf Xi, fun X hX E χ vchoice hchoice => ?_⟩
  have hXf : Xf ≤ X := le_trans (le_max_left _ _) hX
  have hXi : Xi ≤ X := le_trans (le_max_right _ _) hX
  have hEq := cubicPsiSum227_four_eq_weighted227 hchoice
  show ‖cubicPsiSum227 X 4 E χ vchoice‖ ≤ _
  rw [hEq]
  have hre : |(weightedCubicSum227 X E).re| ≤
      (3 / 2) * (Cf * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    rw [weightedCubicSum227_re_eq_form27_of_recip224 hrec X E]
    calc |(3 / 2 : ℝ) * (form27LogSum227 X E - apLogSum227 X E / 3)|
        = (3 / 2) * |form27LogSum227 X E - apLogSum227 X E / 3| := by
          rw [abs_mul]
          norm_num
      _ ≤ (3 / 2) * (Cf * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (hFb X hXf E) (by norm_num)
  calc ‖weightedCubicSum227 X E‖
      ≤ |(weightedCubicSum227 X E).re| + |(weightedCubicSum227 X E).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (3 / 2) * (Cf * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) +
          Ci * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        add_le_add hre (hIb X hXi E)
    _ = ((3 / 2) * Cf + Ci) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-- **Combined corollary from the Phase 226 reciprocity inputs
(Phase 227, proved conditional):** cubic reciprocity at `2`
(`CubicReciprocityHyp226`), splitting with primary associate
(`SplitPrimaryHyp226`), and the symbol/residue identification
(`CubicSymbolTwoResidueHyp226`) imply `CubicReciprocityHyp224`
(Phase 226 bridge `cubicReciprocityHyp224_of_226`, using the proved
supplementary law at `2` in `ℤ[ω]`), and hence, with the two sector
rates, `CubicHeckePsiRate226 4`. -/
theorem cubicHeckePsiRate226_four_of_226inputs227
    (hrec226 : CubicReciprocityHyp226) (hsplit : SplitPrimaryHyp226)
    (hres : CubicSymbolTwoResidueHyp226) (hF : Form27SectorRate227)
    (hI : CubicImSectorRate227) : CubicHeckePsiRate226 4 :=
  cubicHeckePsiRate226_four_of_sector227
    (cubicReciprocityHyp224_of_226 hrec226 hsplit hres) hF hI

/-! ## 6. The theta correspondence (named, Tier B) -/

/-- **Cubic theta correspondence at `a = 4` (Phase 227; OPEN content
isolated):** there is one reciprocity Hecke character `χ` of
`ℚ(ω)` (`KummerReciprocity223 3 4 χ`, Phase 223) such that at every
split prime `p ≡ 1 (mod 6)`, `p ∤ 4`, the chosen place `𝔭` above `p`
satisfies `χ(𝔭) = z_p(4)²` and `χ(𝔭)² = z_p(4)`, and `z_p(4) = 1` iff
`p = x²+27y²`. This is the weight-1 theta/Artin correspondence for
the finite cubic character: the local factor at `𝔭` is
`1 - χ(𝔭)X` (`localPolynomial_eq227` below). It is *not* an
identification with the weight-2 CM elliptic `L`-function (§7). -/
def CubicThetaCorrespondence227 : Prop :=
  ∃ χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ))
      (CyclotomicField 3 ℚ),
    KummerReciprocity223 3 4 χ ∧
    ∀ p : ℕ, p.Prime → 6 ∣ p - 1 → (((4 : ℤ)) : ZMod p) ≠ 0 →
      ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ)),
        Ideal.absNorm v.asIdeal = p ∧
          v.asIdeal ∣ Ideal.span {(p : 𝓞 (CyclotomicField 3 ℚ))} ∧
          χ.IsUnramifiedAt v ∧
          (powResidueValC220 p 3 (4 : ℤ)) ^ 2 = χ.localValue v ∧
          (χ.localValue v) ^ 2 = powResidueValC220 p 3 (4 : ℤ) ∧
          (powResidueValC220 p 3 (4 : ℤ) = 1 ↔
            representedByCubicForm223 p)

/-- **Correspondence from reciprocity + form criterion (Phase 227,
proved conditional):** `KummerReciprocityHyp223RC 3 4` plus
`EisensteinCubicFormInput223` give `CubicThetaCorrespondence227`;
the extra local identities are `χ(𝔭)² = z⁴ = z` (§3 cube) and the
Phase 223 bridge. The remaining mathematical content is exactly
those two named inputs (cubic reciprocity in `ℤ[ω]`). -/
theorem cubicThetaCorrespondence227_of_inputs
    (hχ : KummerReciprocityHyp223RC 3 4)
    (hform : EisensteinCubicFormInput223) : CubicThetaCorrespondence227 := by
  obtain ⟨χ, hχcond, hχid⟩ := hχ
  have hχrec : KummerReciprocity223 3 4 χ := ⟨hχcond, hχid⟩
  refine ⟨χ, hχrec, fun p hp h6 ha => ?_⟩
  obtain ⟨v, hN, hdvd, hunram, hcoh⟩ := hχid p hp (by omega) ha
  refine ⟨v, hN, hdvd, hunram, hcoh, ?_, ?_⟩
  · rw [← hcoh]
    calc ((powResidueValC220 p 3 (4 : ℤ)) ^ 2) ^ 2
        = (powResidueValC220 p 3 (4 : ℤ)) ^ 3 *
            powResidueValC220 p 3 (4 : ℤ) := by ring
      _ = powResidueValC220 p 3 (4 : ℤ) := by
          rw [powResidueValC220_three_four_cube227 hp h6 ha, one_mul]
  · exact (powResidueValC220_three_four_eq_one_iff223 hp h6 ha).trans
      (hform p hp h6)

/-- **Correspondence projects to reciprocity (Phase 227, proved).** -/
theorem kummerReciprocityHyp223RC_of_correspondence227
    (h : CubicThetaCorrespondence227) : KummerReciprocityHyp223RC 3 4 := by
  obtain ⟨χ, hχrec, -⟩ := h
  exact ⟨χ, hχrec⟩

/-- **Local polynomial at an unramified place (Phase 227, proved
instantiation):** Mathlib's `HeckeCharacter.localPolynomial`
(`HeckeLFunction.lean:111`) at an unramified `v` is
`1 - C(χ(v))·X`, i.e. the Euler factor `(1 - χ(v)X)⁻¹` of the theta
correspondence. This is the only `L`-function API Mathlib provides
for `χ`; there is no continuation/PNT for it. -/
theorem localPolynomial_eq227
    {χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ))
      (CyclotomicField 3 ℚ)}
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ))}
    (h : χ.IsUnramifiedAt v) :
    NumberField.HeckeCharacter.localPolynomial χ v =
      1 - Polynomial.C (χ.localValue v) * Polynomial.X := by
  simp [NumberField.HeckeCharacter.localPolynomial, h]

/-! ## 7. CM elliptic audit: the coefficient at `p = 7` (Tier C) -/

/-- **Affine point count of `y² = x³+1` over `𝔽_p` (Phase 227):**
elementary definition, used only for the coefficient audit. Mathlib
has no elliptic-curve `L`-function to state an identification with. -/
noncomputable def cmAffinePointCount227 (p : ℕ) [NeZero p] : ℕ :=
  (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1)).card

/-- **Trace of Frobenius of `E : y² = x³+1` (Phase 227):**
`a_p(E) = p + 1 - #E(𝔽_p)`, with `#E = affine + ∞`. -/
noncomputable def cmTrace227 (p : ℕ) [NeZero p] : ℤ :=
  (p : ℤ) + 1 - ((cmAffinePointCount227 p : ℤ) + 1)

/-- **Point count at `7` (Phase 227, finite check by `decide`):**
`11` affine points, so `a₇(E) = -4`. -/
theorem cmAffinePointCount227_seven : cmAffinePointCount227 7 = 11 := by
  unfold cmAffinePointCount227
  decide

/-- **Trace at `7` (Phase 227, proved):** `a₇(E) = -4` for
`E : y² = x³+1`. -/
theorem cmTrace227_seven : cmTrace227 7 = -4 := by
  unfold cmTrace227
  rw [cmAffinePointCount227_seven]
  norm_num

/-- **Coefficient mismatch at `7` (Phase 227, proved):** the CM trace
`a₇(E) = -4` differs from the finite cubic pair trace
`z₇(4) + z₇(4)² = -1` (§3; `z₇(4) ≠ 1` by Phase 226, `z₇(4)³ = 1`).
Hence the finite-order cubic `L`-function (pair Euler factor
`1+X+X²` at `7`, §3) is not the elliptic-curve `L`-function (Euler
factor `1+4X+7X²` in arithmetic normalization) — already at the
first split prime where the cubic character is nontrivial. The
correct correspondence is the weight-1 theta correspondence of §6. -/
theorem cmTrace_seven_ne_pair_trace227 :
    ((cmTrace227 7 : ℤ) : ℂ) ≠
      powResidueValC220 7 3 (4 : ℤ) + (powResidueValC220 7 3 (4 : ℤ)) ^ 2 := by
  have hz3 : (powResidueValC220 7 3 (4 : ℤ)) ^ 3 = 1 :=
    powResidueValC220_three_four_cube227 (by norm_num) (by norm_num) (by decide)
  rw [cmTrace227_seven,
    add_sq_eq_neg_one_of_pow_three_ne_one227 hz3
      powResidueValC220_three_four_ne_one_at_seven226]
  norm_num

end ProofGen.Erdos479
