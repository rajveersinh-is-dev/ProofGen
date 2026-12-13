module

public import ProofGen.Erdos479.Phase224CubicReciprocity
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Phase 226 — Eisenstein integers `ℤ[ω]` as a Euclidean domain, cubic symbol

## Construction (Tier A, proved)

`EisensteinInt226` is the pair ring `a + bω`, `ω²+ω+1=0`, with
`(a,b)(c,d) = (ac-bd, ad+bc-bd)` and norm `N(a,b) = a²-ab+b²`
(`norm`, identified with Phase 224's `eisensteinNorm224` by
`norm_eq224`). The `CommRing` structure is built by
`CommRing.ofMinimalAxioms` from the plain operation functions
`add226/mul226/neg226` (no standalone operation instances, so all
ring notation goes through the `CommRing` projections). Norm
multiplicativity (`norm_mul`), nonnegativity, `N(x)=0 ↔ x=0`, and
conjugation `x·x̄ = N(x)` (`mul_conj`) are proved; hence
`NoZeroDivisors` and `IsDomain`.

**Euclidean property (proved).** Division rounds the two rational
coordinates of `x·ȳ/N(y)` (`div_re/div_im`, `round` on `ℚ`). The
error pair has coordinates `≤ 1/2` in absolute value
(`abs_sub_round`), and for such coordinates `u²-uv+v² ≤ 3/4`
(`normQ226_le_three_quarters`, worst case a parallelogram corner).
The scaled identity `scaling_identity` (`y·(u,v) = N(y)·(x-yq)`)
turns this into `N(x - y·(x/y)) ≤ (3/4)N(y) < N(y)`
(`norm_sub_mul_div_lt`, `norm_mod_lt`). This installs the
`EuclideanDomain EisensteinInt226` instance (quotient = rounded
division, relation measured by `normNat`), and Mathlib's instance
chain then gives `IsPrincipalIdealRing` and
`UniqueFactorizationMonoid` for `ℤ[ω]` — all by `inferInstance`.

## Elementary arithmetic around `2` and `3` (Tier A, proved)

- Units are exactly the norm-`1` elements (`norm_eq_one_iff_isUnit226`:
  the six units `±1, ±ω, ±(1+ω)`).
- `2` is **inert**: `N(2)=4`, no element has norm `2`
  (`norm_ne_two226`), and `2` is prime in `ℤ[ω]` (`prime_two226`)
  — so `2` is not divisible by `λ`; a rational prime `p≡1 (mod 3)`
  splitting as `p=ππ̄` is the non-inert case, not `2`.
- `λ = 1-ω`, `Nλ=3`, `λ²=-3ω`, i.e. `3 = -ω²λ²` up to unit
  (`lam226_sq`, `three_eq_unit_mul_lam226_sq`).
- `Primary226 x`: `re x ≡ 2 (mod 3)`, `im x ≡ 0 (mod 3)`;
  `2` is primary (`primary_two226`), and primarity is
  `x ≡ 2 (mod 3)` in `ℤ[ω]` (`primary_iff_dvd226`).
- Norm a rational prime ⇒ prime element
  (`prime_of_norm_eq_natPrime226`), and `2 ∤ π` for `Nπ=p≡1 (mod 6)`
  prime (`not_two_dvd_of_norm_natAbs_prime226`).

## Cubic symbol and the supplementary law at `2` (Tier A, proved)

`CubicWitness226 α π j` means `α^((Nπ-1)/3) ≡ ωʲ (mod π)`;
`cubicSymbol226 α π ∈ ZMod 3` is the chosen witness exponent
(junk `0` if no witness exists — lemmas carry existence
hypotheses). Proved: witness multiplicativity
(`cubicWitness_mul226`, `cubicWitness_pow226`), the symbol
multiplicativity law under existence+uniqueness
(`cubicSymbol_mul226`), and the **supplementary law at `2`** in
full: for `2 ∤ α` a witness mod `2` exists (parity cases in
`𝔽₄`, `exists_cubicWitness_two226`), is unique (differences of
cube roots of unity have norm `3`, but `N(2)=4 ∤ 3`,
`cubicWitness_two_unique226`), and
`(α/2)₃ = 0 ↔ α.re odd ∧ α.im even`
(`cubicSymbol_two_eq_zero_iff226`). Finite witness:
`(-1+6ω)` above `43` has `(π/2)₃=0`
(`cubicSymbol_neg_one_six_two_eq_zero226`).

## Named inputs (Tier B, OPEN) and the Phase 224 bridge

- `CubicReciprocityHyp226`: `(2/π)₃ = (π/2)₃` for primary prime `π`.
- `SplitPrimaryHyp226`: every `p≡1 (mod 6)` prime has a primary
  prime `π` above it with `Nπ=p` (splitting existence).
- `CubicSymbolTwoResidueHyp226`: `(2/π)₃=0 ↔ 2` cubic residue mod
  `Nπ` (the `ℤ[ω]/(π) ≅ ZMod (Nπ)` identification).

`cubicReciprocityHyp224_of_226` proves (conditional on exactly
these three named inputs, using the proved supplementary law at
`2`) the Phase 224 input `CubicReciprocityHyp224`, hence
`EisensteinCubicFormInput223` by Phase 224. Classical references
for the cubic character of `2` (KUM_E §2): Relyea arXiv:2410.21646,
Benli–Pollack arXiv:1711.01706; KUM_B R10 is the pilot this
formalizes. No infinitude is claimed; Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- Eisenstein integers as pairs `a + bω`, `ω²+ω+1=0`. -/
structure EisensteinInt226 where
  re : ℤ
  im : ℤ
deriving DecidableEq, Repr

namespace EisensteinInt226

@[ext]
theorem ext {x y : EisensteinInt226} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

/-- Plain operation functions, used as the explicit instance arguments
in `instCommRing` below. No standalone `Add`/`Mul`/`Neg`/`Zero`/`One`
instances are declared: after `instCommRing`, all ring notation goes
through the `CommRing` projections, so generic ring lemmas (`mul_sub`,
`ring`, …) apply syntactically. -/
def add226 (x y : EisensteinInt226) : EisensteinInt226 := ⟨x.re + y.re, x.im + y.im⟩
def mul226 (x y : EisensteinInt226) : EisensteinInt226 :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩
def neg226 (x : EisensteinInt226) : EisensteinInt226 := ⟨-x.re, -x.im⟩
def zero226 : EisensteinInt226 := ⟨0, 0⟩
def one226 : EisensteinInt226 := ⟨1, 0⟩

theorem add226_re (x y : EisensteinInt226) : (add226 x y).re = x.re + y.re := rfl
theorem add226_im (x y : EisensteinInt226) : (add226 x y).im = x.im + y.im := rfl
theorem mul226_re (x y : EisensteinInt226) :
    (mul226 x y).re = x.re * y.re - x.im * y.im := rfl
theorem mul226_im (x y : EisensteinInt226) :
    (mul226 x y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl
theorem neg226_re (x : EisensteinInt226) : (neg226 x).re = -x.re := rfl
theorem neg226_im (x : EisensteinInt226) : (neg226 x).im = -x.im := rfl

instance instCommRing : CommRing EisensteinInt226 :=
  @CommRing.ofMinimalAxioms EisensteinInt226 ⟨add226⟩ ⟨mul226⟩ ⟨neg226⟩ ⟨zero226⟩ ⟨one226⟩
    (add_assoc := fun x y z => by
      ext
      · show (add226 (add226 x y) z).re = (add226 x (add226 y z)).re
        simp only [add226_re]; ring
      · show (add226 (add226 x y) z).im = (add226 x (add226 y z)).im
        simp only [add226_im]; ring)
    (zero_add := fun x => by
      ext
      · show (add226 zero226 x).re = x.re
        simp [add226_re, zero226]
      · show (add226 zero226 x).im = x.im
        simp [add226_im, zero226])
    (neg_add_cancel := fun x => by
      ext
      · show (add226 (neg226 x) x).re = zero226.re
        simp [add226_re, neg226_re, zero226]
      · show (add226 (neg226 x) x).im = zero226.im
        simp [add226_im, neg226_im, zero226])
    (mul_assoc := fun x y z => by
      ext
      · show (mul226 (mul226 x y) z).re = (mul226 x (mul226 y z)).re
        simp only [mul226_re, mul226_im]; ring
      · show (mul226 (mul226 x y) z).im = (mul226 x (mul226 y z)).im
        simp only [mul226_im, mul226_re]; ring)
    (mul_comm := fun x y => by
      ext
      · show (mul226 x y).re = (mul226 y x).re
        simp only [mul226_re]; ring
      · show (mul226 x y).im = (mul226 y x).im
        simp only [mul226_im]; ring)
    (one_mul := fun x => by
      ext
      · show (mul226 one226 x).re = x.re
        simp [mul226_re, one226]
      · show (mul226 one226 x).im = x.im
        simp [mul226_im, one226])
    (left_distrib := fun x y z => by
      ext
      · show (mul226 x (add226 y z)).re = (add226 (mul226 x y) (mul226 x z)).re
        simp only [mul226_re, add226_re, add226_im]; ring
      · show (mul226 x (add226 y z)).im = (add226 (mul226 x y) (mul226 x z)).im
        simp only [mul226_im, add226_im, add226_re]; ring)

theorem zero_re : (0 : EisensteinInt226).re = 0 := rfl
theorem zero_im : (0 : EisensteinInt226).im = 0 := rfl
theorem one_re : (1 : EisensteinInt226).re = 1 := rfl
theorem one_im : (1 : EisensteinInt226).im = 0 := rfl
theorem add_re (x y : EisensteinInt226) : (x + y).re = x.re + y.re := rfl
theorem add_im (x y : EisensteinInt226) : (x + y).im = x.im + y.im := rfl
theorem neg_re (x : EisensteinInt226) : (-x).re = -x.re := rfl
theorem neg_im (x : EisensteinInt226) : (-x).im = -x.im := rfl
theorem sub_re (x y : EisensteinInt226) : (x - y).re = x.re - y.re := by
  rw [sub_eq_add_neg, add_re, neg_re, sub_eq_add_neg]
theorem sub_im (x y : EisensteinInt226) : (x - y).im = x.im - y.im := by
  rw [sub_eq_add_neg, add_im, neg_im, sub_eq_add_neg]
theorem mul_re (x y : EisensteinInt226) :
    (x * y).re = x.re * y.re - x.im * y.im := rfl
theorem mul_im (x y : EisensteinInt226) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

/-- The Eisenstein norm `N(a+bω) = a²-ab+b²`. -/
def norm (x : EisensteinInt226) : ℤ := x.re ^ 2 - x.re * x.im + x.im ^ 2

theorem norm_mk (a b : ℤ) : norm ⟨a, b⟩ = a ^ 2 - a * b + b ^ 2 := rfl

theorem norm_eq224 (x : EisensteinInt226) :
    norm x = eisensteinNorm224 x.re x.im := rfl

theorem norm_nonneg (x : EisensteinInt226) : 0 ≤ norm x := by
  have h := four_mul_eisensteinNorm224 x.re x.im
  rw [← norm_eq224] at h
  have hnn : 0 ≤ (2 * x.re - x.im) ^ 2 + 3 * x.im ^ 2 := by positivity
  linarith

theorem norm_eq_zero_iff {x : EisensteinInt226} : norm x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have h4 : (2 * x.re - x.im) ^ 2 + 3 * x.im ^ 2 = 0 := by
      have h := four_mul_eisensteinNorm224 x.re x.im
      rw [← norm_eq224, hx] at h
      linarith
    have him2 : x.im ^ 2 = 0 := by
      have h1 := sq_nonneg (2 * x.re - x.im)
      have h2 := sq_nonneg x.im
      nlinarith
    have him : x.im = 0 := pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp him2
    have hre2 : (2 * x.re - x.im) ^ 2 = 0 := by nlinarith [sq_nonneg x.im, him2]
    have hre : 2 * x.re - x.im = 0 := pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hre2
    ext <;> simp [zero_re, zero_im] <;> linarith
  · intro hx
    rw [hx]
    simp [norm, zero_re, zero_im]

theorem norm_pos {x : EisensteinInt226} : 0 < norm x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, Ne, eq_comm, norm_eq_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨norm_nonneg x, h⟩⟩

theorem norm_mul (x y : EisensteinInt226) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_re, mul_im]
  ring

/-- Conjugation `a+bω ↦ a+bω² = (a-b)-bω`. -/
def conj (x : EisensteinInt226) : EisensteinInt226 := ⟨x.re - x.im, -x.im⟩

theorem conj_re (x : EisensteinInt226) : (conj x).re = x.re - x.im := rfl
theorem conj_im (x : EisensteinInt226) : (conj x).im = -x.im := rfl

theorem mul_conj (x : EisensteinInt226) : x * conj x = ⟨norm x, 0⟩ := by
  ext <;> simp [mul_re, mul_im, conj_re, conj_im, norm] <;> ring

theorem conj_mul (x : EisensteinInt226) : conj x * x = ⟨norm x, 0⟩ := by
  rw [mul_comm]; exact mul_conj x

/-- The primitive cube root `ω = ⟨0,1⟩`, satisfying `ω²+ω+1=0`. -/
def omega : EisensteinInt226 := ⟨0, 1⟩

theorem omega_re : omega.re = 0 := rfl
theorem omega_im : omega.im = 1 := rfl

theorem omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by
  ext <;> simp [pow_two, mul_re, mul_im, add_re, add_im, omega_re, omega_im,
    one_re, one_im, zero_re, zero_im]

theorem omega_norm : norm omega = 1 := by simp [norm, omega_re, omega_im]

/-- The embedding `n ↦ ⟨n,0⟩` of `ℤ` (proved to be the cast below). -/
def ofInt (n : ℤ) : EisensteinInt226 := ⟨n, 0⟩

theorem ofInt_re (n : ℤ) : (ofInt n).re = n := rfl
theorem ofInt_im (n : ℤ) : (ofInt n).im = 0 := rfl
theorem norm_ofInt (n : ℤ) : norm (ofInt n) = n ^ 2 := by simp [norm, ofInt_re, ofInt_im]

theorem eq_zero_or_eq_zero_of_mul_eq_zero226 {x y : EisensteinInt226} (h : x * y = 0) :
    x = 0 ∨ y = 0 := by
  have hnorm : norm x * norm y = 0 := by
    rw [← norm_mul, h]
    simp [norm, zero_re, zero_im]
  rcases mul_eq_zero.mp hnorm with hx | hy
  · exact Or.inl (norm_eq_zero_iff.mp hx)
  · exact Or.inr (norm_eq_zero_iff.mp hy)

instance : NoZeroDivisors EisensteinInt226 where
  eq_zero_or_eq_zero_of_mul_eq_zero := eq_zero_or_eq_zero_of_mul_eq_zero226

instance : Nontrivial EisensteinInt226 :=
  ⟨⟨0, 1, fun h => by have := congrArg re h; simp [zero_re, one_re] at this⟩⟩

/-- The rational Eisenstein norm form `u²-uv+v²` on `ℚ`-coordinates. -/
def normQ226 (u v : ℚ) : ℚ := u ^ 2 - u * v + v ^ 2

/-- Covering bound for coordinate rounding (Phase 226, proved): if
`|u|,|v| ≤ 1/2` then `u²-uv+v² ≤ 3/4`. The worst case is a corner
`(±1/2, ∓1/2)` of the fundamental parallelogram, giving `3/4 < 1`. -/
theorem normQ226_le_three_quarters {u v : ℚ} (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) :
    normQ226 u v ≤ 3 / 4 := by
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  have hu2 : u ^ 2 ≤ 1 / 4 := by
    have h := mul_nonneg (show (0 : ℚ) ≤ 1 / 2 - u by linarith)
      (show (0 : ℚ) ≤ 1 / 2 + u by linarith)
    nlinarith [h]
  have hv2 : v ^ 2 ≤ 1 / 4 := by
    have h := mul_nonneg (show (0 : ℚ) ≤ 1 / 2 - v by linarith)
      (show (0 : ℚ) ≤ 1 / 2 + v by linarith)
    nlinarith [h]
  have huv : -(u * v) ≤ 1 / 4 := by
    have habs : |u * v| ≤ 1 / 4 := by
      rw [abs_mul]
      calc |u| * |v| ≤ (1 / 2) * (1 / 2) :=
            mul_le_mul hu hv (abs_nonneg v) (by norm_num)
        _ = 1 / 4 := by norm_num
    have hle := neg_le_abs (u * v)
    linarith
  unfold normQ226
  linarith

theorem normQ226_div (u v : ℤ) {N : ℤ} (hN : (N : ℚ) ≠ 0) :
    normQ226 ((u : ℚ) / (N : ℚ)) ((v : ℚ) / (N : ℚ)) =
      ((u ^ 2 - u * v + v ^ 2 : ℤ) : ℚ) / (N : ℚ) ^ 2 := by
  unfold normQ226
  field_simp
  push_cast
  ring

/-- Rounded Eisenstein division: `x / y` rounds the two rational
coordinates of `x·ȳ / N(y)` to nearest integers. -/
instance : Div EisensteinInt226 :=
  ⟨fun x y => ⟨round (((x * conj y).re : ℚ) / (norm y : ℚ)),
    round (((x * conj y).im : ℚ) / (norm y : ℚ))⟩⟩

theorem div_re (x y : EisensteinInt226) :
    (x / y).re = round (((x * conj y).re : ℚ) / (norm y : ℚ)) := rfl

theorem div_im (x y : EisensteinInt226) :
    (x / y).im = round (((x * conj y).im : ℚ) / (norm y : ℚ)) := rfl

instance : Mod EisensteinInt226 := ⟨fun x y => x - y * (x / y)⟩

theorem mod_def (x y : EisensteinInt226) : x % y = x - y * (x / y) := rfl

/-- The scaled Euclidean identity (Phase 226, proved): with
`(u,v) = (x·ȳ) - q·N(y)` in coordinates, `y·(u,v) = N(y)·(x - yq)` as
Eisenstein integers. Pure polynomial identity in the coordinates. -/
theorem scaled_identity (x y q : EisensteinInt226) :
    y * ⟨(x * conj y).re - q.re * norm y, (x * conj y).im - q.im * norm y⟩ =
      ⟨norm y * (x - y * q).re, norm y * (x - y * q).im⟩ := by
  ext <;> simp [mul_re, mul_im, sub_re, sub_im, conj_re, conj_im, norm] <;> ring

theorem norm_smul_pair (r : EisensteinInt226) (k : ℤ) :
    norm ⟨k * r.re, k * r.im⟩ = k ^ 2 * norm r := by
  simp [norm]
  ring

/-- **Euclidean remainder bound (Phase 226, proved):**
`N(x - y·(x/y)) < N(y)` for `y ≠ 0`, where `/` is rounded division.
Proof: the scaled identity `scaling_identity` gives
`N(y)·N(u,v) = N(y)²·N(remainder)` for the numerator pair `(u,v)`, and
coordinate rounding gives `N(u,v)/N(y)² = N_Q(error) ≤ 3/4` (the
covering bound `normQ226_le_three_quarters`), hence
`N(remainder) ≤ (3/4)·N(y) < N(y)`. -/
theorem norm_sub_mul_div_lt (x : EisensteinInt226) {y : EisensteinInt226} (hy : y ≠ 0) :
    norm (x - y * (x / y)) < norm y := by
  set Nw : ℤ := norm y with hNw
  have hNwpos : 0 < Nw := norm_pos.mpr hy
  have hNwneℤ : Nw ≠ 0 := ne_of_gt hNwpos
  have hNwne : (Nw : ℚ) ≠ 0 := by exact_mod_cast hNwneℤ
  set q : EisensteinInt226 := x / y with hq
  set u : ℤ := (x * conj y).re - q.re * Nw with hu
  set v : ℤ := (x * conj y).im - q.im * Nw with hv
  have hqre : q.re = round (((x * conj y).re : ℚ) / (Nw : ℚ)) := rfl
  have hqim : q.im = round (((x * conj y).im : ℚ) / (Nw : ℚ)) := rfl
  have huq : (u : ℚ) / (Nw : ℚ) = ((x * conj y).re : ℚ) / (Nw : ℚ) - (q.re : ℚ) := by
    have hcast : (u : ℚ) = ((x * conj y).re : ℚ) - (q.re : ℚ) * (Nw : ℚ) := by
      rw [hu]; push_cast; ring
    rw [hcast]; field_simp
  have hvq : (v : ℚ) / (Nw : ℚ) = ((x * conj y).im : ℚ) / (Nw : ℚ) - (q.im : ℚ) := by
    have hcast : (v : ℚ) = ((x * conj y).im : ℚ) - (q.im : ℚ) * (Nw : ℚ) := by
      rw [hv]; push_cast; ring
    rw [hcast]; field_simp
  have habsu : |(u : ℚ) / (Nw : ℚ)| ≤ 1 / 2 := by
    rw [huq, hqre]; exact abs_sub_round _
  have habsv : |(v : ℚ) / (Nw : ℚ)| ≤ 1 / 2 := by
    rw [hvq, hqim]; exact abs_sub_round _
  have hboundQ : normQ226 ((u : ℚ) / (Nw : ℚ)) ((v : ℚ) / (Nw : ℚ)) ≤ 3 / 4 :=
    normQ226_le_three_quarters habsu habsv
  have hscaled : y * ⟨u, v⟩ = ⟨Nw * (x - y * q).re, Nw * (x - y * q).im⟩ := by
    have h := scaled_identity x y q
    rw [← hNw] at h
    rw [← hu, ← hv] at h
    exact h
  have hnorm1 : Nw * (u ^ 2 - u * v + v ^ 2) = Nw ^ 2 * norm (x - y * q) := by
    have h := congrArg norm hscaled
    have h2 : norm ⟨u, v⟩ = u ^ 2 - u * v + v ^ 2 := norm_mk u v
    rw [norm_mul, h2, norm_smul_pair] at h
    rw [← hNw] at h
    exact h
  have hNu : u ^ 2 - u * v + v ^ 2 = Nw * norm (x - y * q) := by
    apply mul_left_cancel₀ hNwneℤ
    rw [hnorm1]; ring
  have hNu_le : ((u ^ 2 - u * v + v ^ 2 : ℤ) : ℚ) ≤ 3 / 4 * (Nw : ℚ) ^ 2 := by
    rw [normQ226_div u v hNwne] at hboundQ
    have hpos2 : (0 : ℚ) < (Nw : ℚ) ^ 2 := by positivity
    exact (div_le_iff₀ hpos2).mp hboundQ
  have hNr_le : (norm (x - y * q) : ℚ) ≤ 3 / 4 * (Nw : ℚ) := by
    have hposQ : (0 : ℚ) < (Nw : ℚ) := by exact_mod_cast hNwpos
    apply (mul_le_mul_iff_of_pos_left hposQ).mp
    calc (Nw : ℚ) * (norm (x - y * q) : ℚ)
        = ((u ^ 2 - u * v + v ^ 2 : ℤ) : ℚ) := by exact_mod_cast hNu.symm
      _ ≤ 3 / 4 * (Nw : ℚ) ^ 2 := hNu_le
      _ = (Nw : ℚ) * (3 / 4 * (Nw : ℚ)) := by ring
  have hltQ : (norm (x - y * q) : ℚ) < (Nw : ℚ) := by
    have hposQ : (0 : ℚ) < (Nw : ℚ) := by exact_mod_cast hNwpos
    linarith
  exact_mod_cast hltQ

theorem norm_mod_lt (x : EisensteinInt226) {y : EisensteinInt226} (hy : y ≠ 0) :
    norm (x % y) < norm y := by
  rw [mod_def]; exact norm_sub_mul_div_lt x hy

def normNat (x : EisensteinInt226) : ℕ := (norm x).natAbs

theorem normNat_mod_lt (x : EisensteinInt226) {y : EisensteinInt226} (hy : y ≠ 0) :
    normNat (x % y) < normNat y := by
  unfold normNat
  have h := norm_mod_lt x hy
  have h1 := norm_nonneg (x % y)
  have h2 := norm_nonneg y
  omega

theorem norm_le_norm_mul_left (x : EisensteinInt226) {y : EisensteinInt226} (hy : y ≠ 0) :
    normNat x ≤ normNat (x * y) := by
  unfold normNat
  rw [norm_mul, Int.natAbs_mul]
  have hpos : 1 ≤ (norm y).natAbs := by
    have h := norm_pos.mpr hy
    have hnn := norm_nonneg y
    omega
  calc (norm x).natAbs = (norm x).natAbs * 1 := by ring
    _ ≤ (norm x).natAbs * (norm y).natAbs :=
        Nat.mul_le_mul_left _ hpos

/-- **The Euclidean domain structure on `ℤ[ω]` (Phase 226, proved):**
quotient is rounded division, remainder is `x - y·(x/y)`, and the
well-founded relation is measured by `normNat`. The remainder bound is
`normNat_mod_lt`; monotonicity under multiplication is
`norm_le_norm_mul_left`. This is the exact analogue of Mathlib's
`GaussianInt` Euclidean instance, with the hexagonal-lattice rounding
bound `3/4 < 1` replacing the Gaussian `1/2 + 1/2`. -/
instance : EuclideanDomain EisensteinInt226 :=
  { EisensteinInt226.instCommRing, EisensteinInt226.instNontrivial with
    quotient := (· / ·)
    remainder := (· % ·)
    quotient_zero := fun a => by
      ext <;> simp [div_re, div_im, mul_re, mul_im, conj_re, conj_im, norm,
        zero_re, zero_im]
    quotient_mul_add_remainder_eq := fun a b => by
      rw [mod_def, add_comm (b * (a / b)) (a - b * (a / b))]
      exact sub_add_cancel a (b * (a / b))
    r := _
    r_wellFounded := (measure normNat).wf
    remainder_lt := normNat_mod_lt
    mul_left_not_lt := fun a _ hb0 => not_lt_of_ge (norm_le_norm_mul_left a hb0) }

/-- `ℤ[ω]` is a principal ideal ring, by the Euclidean instance
(Mathlib instance chain `EuclideanDomain → PrincipalIdealRing`). -/
instance : IsPrincipalIdealRing EisensteinInt226 := inferInstance

/-- `ℤ[ω]` is a unique factorization monoid, by the Euclidean instance
(Mathlib instance chain `EuclideanDomain → UFM`). -/
instance : UniqueFactorizationMonoid EisensteinInt226 := inferInstance

/-- `ℤ[ω]` is a domain, by the Euclidean instance. -/
instance : IsDomain EisensteinInt226 := inferInstance

/-- The ring homomorphism `ℤ →+* ℤ[ω]`, `n ↦ ⟨n,0⟩`. -/
def toEI226 : ℤ →+* EisensteinInt226 where
  toFun := ofInt
  map_one' := by ext <;> simp [ofInt_re, ofInt_im, one_re, one_im]
  map_mul' a b := by ext <;> simp [ofInt_re, ofInt_im, mul_re, mul_im]
  map_zero' := by ext <;> simp [ofInt_re, ofInt_im, zero_re, zero_im]
  map_add' a b := by ext <;> simp [ofInt_re, ofInt_im, add_re, add_im]

theorem ofInt_eq_intCast226 (n : ℤ) : ofInt n = (n : EisensteinInt226) :=
  eq_intCast toEI226 n

theorem intCast_re226 (n : ℤ) : ((n : EisensteinInt226)).re = n := by
  rw [← ofInt_eq_intCast226]; rfl

theorem intCast_im226 (n : ℤ) : ((n : EisensteinInt226)).im = 0 := by
  rw [← ofInt_eq_intCast226]; rfl

theorem norm_intCast226 (n : ℤ) : norm ((n : EisensteinInt226)) = n ^ 2 := by
  rw [← ofInt_eq_intCast226]; exact norm_ofInt n

theorem two_eq226 : (2 : EisensteinInt226) = ⟨2, 0⟩ := by
  have h : ((2 : ℤ) : EisensteinInt226) = ⟨2, 0⟩ := by
    rw [← ofInt_eq_intCast226]; rfl
  simpa using h

theorem norm_two226 : norm (2 : EisensteinInt226) = 4 := by
  rw [two_eq226]; simp [norm]

theorem norm_dvd_of_dvd226 {a b : EisensteinInt226} (h : a ∣ b) : norm a ∣ norm b := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨norm c, norm_mul a c⟩

/-- No Eisenstein integer has norm `2` (Phase 226, proved): from
`N(a,b)=2`, `3a² ≤ 8` and `3b² ≤ 8`, so `a,b ∈ {-1,0,1}`, and none of
the nine pairs has norm `2`. Hence `2` is inert in `ℤ[ω]` (below). -/
theorem norm_ne_two226 (x : EisensteinInt226) : norm x ≠ 2 := by
  obtain ⟨a, b⟩ := x
  intro hx
  have hx' : a ^ 2 - a * b + b ^ 2 = 2 := hx
  have ha3 : 3 * a ^ 2 ≤ 8 := by nlinarith [sq_nonneg (2 * b - a), hx']
  have hb3 : 3 * b ^ 2 ≤ 8 := by nlinarith [sq_nonneg (2 * a - b), hx']
  have ha2 : a ^ 2 < (2 : ℤ) ^ 2 := by nlinarith [ha3]
  have hb2 : b ^ 2 < (2 : ℤ) ^ 2 := by nlinarith [hb3]
  have haabs : |a| < 2 := abs_lt_of_sq_lt_sq ha2 (by norm_num)
  have hbabs : |b| < 2 := abs_lt_of_sq_lt_sq hb2 (by norm_num)
  obtain ⟨ha1, ha2⟩ := abs_lt.mp haabs
  obtain ⟨hb1, hb2⟩ := abs_lt.mp hbabs
  interval_cases a <;> interval_cases b <;> norm_num at hx'

/-- **Units are exactly the norm-`1` elements (Phase 226, proved):**
the six units `±1, ±ω, ±(1+ω)`. Forward: norms of inverse pair
multiply to `1`. Backward: `N=1` forces coordinates in `{-1,0,1}`
(`3a² ≤ 4`, `3b² ≤ 4`), and the surviving pairs are the six units,
each exhibited with an explicit inverse. -/
theorem norm_eq_one_iff_isUnit226 {x : EisensteinInt226} : norm x = 1 ↔ IsUnit x := by
  constructor
  · intro hx
    obtain ⟨a, b⟩ := x
    have hx' : a ^ 2 - a * b + b ^ 2 = 1 := hx
    have ha2 : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * b - a), hx']
    have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a - b), hx']
    obtain ⟨ha1, ha2'⟩ := abs_le.mp ((sq_le_one_iff_abs_le_one a).mp ha2)
    obtain ⟨hb1, hb2'⟩ := abs_le.mp ((sq_le_one_iff_abs_le_one b).mp hb2)
    interval_cases a <;> interval_cases b <;> norm_num [norm] at hx'
    all_goals
      first
        | exact IsUnit.of_mul_eq_one ⟨1, 0⟩ (by decide)
        | exact IsUnit.of_mul_eq_one ⟨-1, 0⟩ (by decide)
        | exact IsUnit.of_mul_eq_one ⟨-1, -1⟩ (by decide)
        | exact IsUnit.of_mul_eq_one ⟨1, 1⟩ (by decide)
        | exact IsUnit.of_mul_eq_one ⟨0, -1⟩ (by decide)
        | exact IsUnit.of_mul_eq_one ⟨0, 1⟩ (by decide)
  · rintro ⟨u, rfl⟩
    have hmul : (u.val : EisensteinInt226) * ((u⁻¹).val : EisensteinInt226) = 1 := by
      exact_mod_cast u.mul_inv
    have hnormmul : norm (u.val) * norm ((u⁻¹).val) = 1 := by
      rw [← norm_mul, hmul]; simp [norm, one_re, one_im]
    have hnat : (norm (u.val)).natAbs * (norm ((u⁻¹).val)).natAbs = 1 := by
      rw [← Int.natAbs_mul, hnormmul]; simp
    have hAne : (norm (u.val)).natAbs ≠ 0 := fun h0 => by
      rw [Int.natAbs_eq_zero] at h0; rw [h0] at hnormmul; simp at hnormmul
    have hBne : (norm ((u⁻¹).val)).natAbs ≠ 0 := fun h0 => by
      rw [Int.natAbs_eq_zero] at h0; rw [h0] at hnormmul; simp at hnormmul
    have hApos : 0 < (norm (u.val)).natAbs := Nat.pos_of_ne_zero hAne
    have hBpos : 0 < (norm ((u⁻¹).val)).natAbs := Nat.pos_of_ne_zero hBne
    have hAle : (norm (u.val)).natAbs ≤
        (norm (u.val)).natAbs * (norm ((u⁻¹).val)).natAbs :=
      le_mul_of_one_le_right (Nat.zero_le _) hBpos
    have h1 : (norm (u.val)).natAbs = 1 := by omega
    have hnn := norm_nonneg (u.val)
    omega

/-- **`2` is prime in `ℤ[ω]` (Phase 226, proved):** `2` is inert
(`2 ≡ 2 (mod 3)`). If `2 = xy` then `N(x)N(y) = 4`; a non-unit factor
has norm `≥ 2`, and norm `2` is impossible (`norm_ne_two226`), so one
factor is a unit. Via `irreducible_iff_prime` in the UFD `ℤ[ω]`. -/
theorem prime_two226 : Prime (2 : EisensteinInt226) := by
  apply irreducible_iff_prime.mp
  constructor
  · intro hu
    have h1 : norm (2 : EisensteinInt226) = 1 := norm_eq_one_iff_isUnit226.mpr hu
    rw [norm_two226] at h1
    norm_num at h1
  · intro a b hab
    have hnorm : norm a * norm b = 4 := by
      rw [← norm_mul, ← hab]; exact norm_two226
    by_contra hcon
    simp only [not_or] at hcon
    have hna : norm a ≠ 1 := fun h => hcon.1 (norm_eq_one_iff_isUnit226.mp h)
    have hnb : norm b ≠ 1 := fun h => hcon.2 (norm_eq_one_iff_isUnit226.mp h)
    have hapos : 1 ≤ norm a := norm_pos.mpr (fun ha0 => by
      rw [ha0] at hnorm; simp [norm, zero_re, zero_im] at hnorm)
    have hbpos : 1 ≤ norm b := norm_pos.mpr (fun hb0 => by
      rw [hb0] at hnorm; simp [norm, zero_re, zero_im] at hnorm)
    have ha2 : 2 ≤ norm a := by omega
    have hb2 : 2 ≤ norm b := by omega
    have hprod : 4 ≤ norm a * norm b := by
      calc (4 : ℤ) = 2 * 2 := by norm_num
        _ ≤ norm a * norm b := Int.mul_le_mul ha2 hb2 (by norm_num) (by omega)
    have heq : norm a = 2 := by nlinarith [hnorm, hprod, ha2, hb2]
    exact norm_ne_two226 a heq

/-- `λ = 1 - ω = ⟨1,-1⟩`, the prime above `3`, of norm `3`. -/
def lam226 : EisensteinInt226 := ⟨1, -1⟩

theorem lam226_eq : lam226 = 1 - omega := by
  ext <;> simp [lam226, sub_re, sub_im, omega_re, omega_im, one_re, one_im]

theorem norm_lam226 : norm lam226 = 3 := by simp [norm, lam226]

/-- `λ² = -3ω` in coordinates (Phase 226, proved), i.e. the
factorization `3 = -ω²λ²` up to the unit `-ω²`. -/
theorem lam226_sq : lam226 ^ 2 = ofInt (-3) * omega := by
  ext <;> simp [pow_two, mul_re, mul_im, lam226, ofInt_re, ofInt_im, omega_re, omega_im]

theorem three_eq_unit_mul_lam226_sq :
    (3 : EisensteinInt226) = -(omega ^ 2) * lam226 ^ 2 := by
  have h3 : (3 : EisensteinInt226) = ofInt 3 := by
    have h : ((3 : ℤ) : EisensteinInt226) = ofInt 3 := (ofInt_eq_intCast226 3).symm
    simpa using h
  rw [h3, lam226_sq]
  ext <;> simp [pow_two, mul_re, mul_im, neg_re, neg_im, ofInt_re, ofInt_im,
    omega_re, omega_im]

/-- **Primary elements of `ℤ[ω]` (Phase 226):** `x ≡ 2 (mod 3)`, i.e.
`re x ≡ 2 [ZMOD 3]` and `im x ≡ 0 [ZMOD 3]`. Every prime above a
rational prime `p ≡ 1 (mod 3)` has a primary associate; that existence
(splitting) is *not* proved here (see `SplitPrimaryHyp226` below). -/
def Primary226 (x : EisensteinInt226) : Prop :=
  x.re ≡ 2 [ZMOD 3] ∧ x.im ≡ 0 [ZMOD 3]

theorem primary_two226 : Primary226 (2 : EisensteinInt226) := by
  rw [two_eq226]
  exact ⟨by decide, by decide⟩

theorem primary_iff_dvd226 {x : EisensteinInt226} :
    Primary226 x ↔ ofInt 3 ∣ x - 2 := by
  constructor
  · rintro ⟨hre, him⟩
    obtain ⟨u, hu⟩ : 3 ∣ x.re - 2 := by
      unfold Int.ModEq at hre; omega
    obtain ⟨v, hv⟩ : 3 ∣ x.im := by
      unfold Int.ModEq at him; omega
    refine ⟨⟨u, v⟩, ?_⟩
    ext <;> simp [sub_re, sub_im, mul_re, mul_im, ofInt_re, ofInt_im, two_eq226] <;> linarith
  · rintro ⟨c, hc⟩
    have h1 : x.re - 2 = 3 * c.re := by
      have := congrArg re hc
      simp [sub_re, mul_re, ofInt_re, ofInt_im, two_eq226] at this
      linarith
    have h2 : x.im = 3 * c.im := by
      have := congrArg im hc
      simp [sub_im, mul_im, ofInt_re, ofInt_im, two_eq226] at this
      linarith
    constructor <;> unfold Int.ModEq <;> omega

theorem omega_pow_three226 : omega ^ 3 = 1 := by
  ext <;> simp [pow_succ, mul_re, mul_im, omega_re, omega_im, one_re, one_im]

theorem omega_pow_mod226 (n : ℕ) : omega ^ n = omega ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, omega_pow_three226, one_pow, one_mul]

/-- The cubic exponent for a denominator `π`: `(Nπ - 1)/3`. -/
def cubicExp226 (π : EisensteinInt226) : ℕ := ((norm π).natAbs - 1) / 3

theorem cubicExp_two226 : cubicExp226 (2 : EisensteinInt226) = 1 := by
  simp [cubicExp226, norm_two226]

/-- **Cubic residue witness (Phase 226):** `j` witnesses the cubic
symbol `(α/π)₃ = ωʲ` when `α^((Nπ-1)/3) ≡ ωʲ (mod π)`, i.e.
`π ∣ α^((Nπ-1)/3) - ωʲ` in `ℤ[ω]`. Existence for prime `π ∤ 3` is the
finite-field step in the quotient `ℤ[ω]/(π)` and is not proved here in
general; for `π = 2` it is proved below by parity (`exists_..._two226`). -/
def CubicWitness226 (α π : EisensteinInt226) (j : ℕ) : Prop :=
  π ∣ α ^ cubicExp226 π - omega ^ j

/-- Multiplicativity of witnesses (Phase 226, proved):
`(αβ)^e ≡ ω^(i+j) (mod π)` from the witnesses for `α` and `β`. Pure
divisibility: `α^eβ^e - ω^iω^j = α^e(β^e-ω^j) + ω^j(α^e-ω^i)`. -/
theorem cubicWitness_mul226 {α β π : EisensteinInt226} {i j : ℕ}
    (hα : CubicWitness226 α π i) (hβ : CubicWitness226 β π j) :
    CubicWitness226 (α * β) π (i + j) := by
  unfold CubicWitness226 at *
  have hid : (α * β) ^ cubicExp226 π - omega ^ (i + j) =
      α ^ cubicExp226 π * (β ^ cubicExp226 π - omega ^ j) +
        omega ^ j * (α ^ cubicExp226 π - omega ^ i) := by
    rw [pow_add, mul_pow, mul_sub, mul_sub,
      mul_comm (omega ^ j) (α ^ cubicExp226 π), mul_comm (omega ^ j) (omega ^ i)]
    abel
  rw [hid]
  exact dvd_add (dvd_mul_of_dvd_right hβ _) (dvd_mul_of_dvd_right hα _)

/-- Power rule for witnesses (Phase 226, proved):
a witness `i` for `α` gives a witness `k*i` for `α^k`, via
`α^e - ω^i ∣ (α^e)^k - (ω^i)^k`. -/
theorem cubicWitness_pow226 {α π : EisensteinInt226} {i : ℕ}
    (h : CubicWitness226 α π i) (k : ℕ) :
    CubicWitness226 (α ^ k) π (k * i) := by
  unfold CubicWitness226 at *
  have hdvd : (α ^ cubicExp226 π - omega ^ i) ∣
      (α ^ cubicExp226 π) ^ k - (omega ^ i) ^ k :=
    sub_dvd_pow_sub_pow _ _ k
  have htr := dvd_trans h hdvd
  have heq1 : (α ^ k) ^ cubicExp226 π = (α ^ cubicExp226 π) ^ k := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have heq2 : omega ^ (k * i) = (omega ^ i) ^ k := by
    rw [← pow_mul, mul_comm]
  rw [heq1, heq2]
  exact htr

/-- **The cubic residue symbol exponent (Phase 226, defined):**
`(α/π)₃` recorded as an element of `ZMod 3`, by Classical choice from
the witness existence if one exists, and `0` (junk) otherwise. The
junk case matters: value lemmas below always carry an existence
hypothesis. Equality of symbols in `CubicReciprocityHyp226` is
equality in `ZMod 3`. -/
noncomputable def cubicSymbol226 (α π : EisensteinInt226) : ZMod 3 :=
  if h : ∃ j : ℕ, j < 3 ∧ CubicWitness226 α π j then
    ((Classical.choose h : ℕ) : ZMod 3)
  else 0

theorem cubicSymbol_spec226 {α π : EisensteinInt226}
    (h : ∃ j : ℕ, j < 3 ∧ CubicWitness226 α π j) :
    CubicWitness226 α π (cubicSymbol226 α π).val ∧ (cubicSymbol226 α π).val < 3 := by
  have hchoose := Classical.choose_spec h
  unfold cubicSymbol226
  rw [dite_eq_left h, ZMod.val_natCast_of_lt hchoose.1]
  exact ⟨hchoose.2, hchoose.1⟩

/-- If `j < 3` is the unique witness for `α` modulo `π`, the symbol
exponent is `(j : ZMod 3)`. -/
theorem cubicSymbol_eq_of_witness_unique226 {α π : EisensteinInt226} {j : ℕ}
    (hj : j < 3) (hw : CubicWitness226 α π j)
    (huniq : ∀ k : ℕ, k < 3 → CubicWitness226 α π k → k = j) :
    cubicSymbol226 α π = ((j : ℕ) : ZMod 3) := by
  have hex : ∃ k : ℕ, k < 3 ∧ CubicWitness226 α π k := ⟨j, hj, hw⟩
  obtain ⟨hwsym, hltsym⟩ := cubicSymbol_spec226 hex
  have hval : (cubicSymbol226 α π).val = j := huniq _ hltsym hwsym
  calc cubicSymbol226 α π = (((cubicSymbol226 α π).val : ℕ) : ZMod 3) :=
        (ZMod.natCast_zmod_val _).symm
    _ = ((j : ℕ) : ZMod 3) := by rw [hval]

/-- Multiplicativity of the cubic symbol (Phase 226, proved
conditional on existence and uniqueness of witnesses for `α`, `β`,
`αβ`): `(αβ/π)₃ = (α/π)₃ + (β/π)₃` in `ZMod 3`. The algebraic step is
`cubicWitness_mul226`; uniqueness is packaged in `huαβ` (for `π = 2`
uniqueness is proved below, `cubicWitness_two_unique226`). -/
theorem cubicSymbol_mul226 {α β π : EisensteinInt226}
    (hα : ∃ i : ℕ, i < 3 ∧ CubicWitness226 α π i)
    (hβ : ∃ j : ℕ, j < 3 ∧ CubicWitness226 β π j)
    (huαβ : ∀ k : ℕ, k < 3 → CubicWitness226 (α * β) π k →
      k = (cubicSymbol226 (α * β) π).val) :
    cubicSymbol226 (α * β) π = cubicSymbol226 α π + cubicSymbol226 β π := by
  obtain ⟨hwα, hltα⟩ := cubicSymbol_spec226 hα
  obtain ⟨hwβ, hltβ⟩ := cubicSymbol_spec226 hβ
  have hwαβ : CubicWitness226 (α * β) π
      ((cubicSymbol226 α π).val + (cubicSymbol226 β π).val) :=
    cubicWitness_mul226 hwα hwβ
  have hwαβ' : CubicWitness226 (α * β) π
      (((cubicSymbol226 α π).val + (cubicSymbol226 β π).val) % 3) := by
    unfold CubicWitness226 at hwαβ ⊢
    rwa [omega_pow_mod226] at hwαβ
  have hval := huαβ _ (Nat.mod_lt _ (by norm_num)) hwαβ'
  calc cubicSymbol226 (α * β) π
      = (((cubicSymbol226 (α * β) π).val : ℕ) : ZMod 3) :=
        (ZMod.natCast_zmod_val _).symm
    _ = ((((cubicSymbol226 α π).val + (cubicSymbol226 β π).val) % 3 : ℕ) : ZMod 3) := by
        rw [← hval]
    _ = (((cubicSymbol226 α π).val : ℕ) : ZMod 3) +
          (((cubicSymbol226 β π).val : ℕ) : ZMod 3) := by
        rw [ZMod.natCast_mod, Nat.cast_add]
    _ = cubicSymbol226 α π + cubicSymbol226 β π := by
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- Existence of a cubic witness modulo `2` (Phase 226, proved):
if `2 ∤ α` then some `j < 3` has `2 ∣ α - ωʲ`. This is the finite
parity check in `(ℤ/2)[ω] ≅ 𝔽₄`: the three nonzero patterns
`(1,0), (0,1), (1,1)` are `1, ω, ω² mod 2`. -/
theorem exists_cubicWitness_two226 {α : EisensteinInt226}
    (hα : ¬ (2 : EisensteinInt226) ∣ α) :
    ∃ j : ℕ, j < 3 ∧ CubicWitness226 α (2 : EisensteinInt226) j := by
  have hre : α.re % 2 = 0 ∨ α.re % 2 = 1 := by
    have h1 := Int.emod_nonneg α.re (by norm_num : (2 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos α.re (by norm_num : (0 : ℤ) < 2)
    omega
  have him : α.im % 2 = 0 ∨ α.im % 2 = 1 := by
    have h1 := Int.emod_nonneg α.im (by norm_num : (2 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos α.im (by norm_num : (0 : ℤ) < 2)
    omega
  rcases hre with hre | hre <;> rcases him with him | him
  · exfalso
    apply hα
    refine ⟨⟨α.re / 2, α.im / 2⟩, ?_⟩
    ext <;> simp [two_eq226, mul_re, mul_im] <;> omega
  · refine ⟨1, by norm_num, ?_⟩
    unfold CubicWitness226
    rw [cubicExp_two226, pow_one, pow_one]
    exact ⟨⟨α.re / 2, (α.im - 1) / 2⟩, by
      ext <;> simp [two_eq226, mul_re, mul_im, sub_re, sub_im, omega_re, omega_im] <;> omega⟩
  · refine ⟨0, by norm_num, ?_⟩
    unfold CubicWitness226
    rw [cubicExp_two226, pow_one, pow_zero]
    exact ⟨⟨(α.re - 1) / 2, α.im / 2⟩, by
      ext <;> simp [two_eq226, mul_re, mul_im, sub_re, sub_im, one_re, one_im] <;> omega⟩
  · refine ⟨2, by norm_num, ?_⟩
    unfold CubicWitness226
    rw [cubicExp_two226, pow_one]
    exact ⟨⟨(α.re + 1) / 2, (α.im + 1) / 2⟩, by
      ext <;> simp [two_eq226, mul_re, mul_im, sub_re, sub_im, pow_two, omega_re, omega_im] <;> omega⟩

/-- Uniqueness of cubic witnesses modulo `2` (Phase 226, proved):
two witnesses differ by a multiple of `2` dividing a difference of
cube roots of unity, all of which have norm `3`, while `N(2) = 4 ∤ 3`. -/
theorem cubicWitness_two_unique226 {α : EisensteinInt226} {j k : ℕ}
    (hj : j < 3) (hk : k < 3)
    (hwj : CubicWitness226 α (2 : EisensteinInt226) j)
    (hwk : CubicWitness226 α (2 : EisensteinInt226) k) : j = k := by
  have hdvd : (2 : EisensteinInt226) ∣ omega ^ k - omega ^ j := by
    have h := dvd_sub hwj hwk
    rw [cubicExp_two226, pow_one] at h
    have heq : (α - omega ^ j) - (α - omega ^ k) = omega ^ k - omega ^ j := by abel
    rwa [heq] at h
  interval_cases j <;> interval_cases k
  all_goals try rfl
  all_goals
    have hnormdvd := norm_dvd_of_dvd226 hdvd
    rw [norm_two226] at hnormdvd
    norm_num [norm, pow_succ, pow_two, sub_re, sub_im, mul_re, mul_im,
      omega_re, omega_im, one_re, one_im] at hnormdvd

/-- **Supplementary law at `2` (Phase 226, proved):** for `2 ∤ α`,
`(α/2)₃ = 0` iff `α ≡ 1 (mod 2)`, i.e. `α.re` odd and `α.im` even.
This is the explicit `(π/2)₃` evaluation needed for cubic
reciprocity at the inert prime `2`; the other two values are
`α ≡ ω, ω² (mod 2)` by `exists_cubicWitness_two226`. -/
theorem cubicSymbol_two_eq_zero_iff226 {α : EisensteinInt226}
    (hα : ¬ (2 : EisensteinInt226) ∣ α) :
    cubicSymbol226 α (2 : EisensteinInt226) = 0 ↔ (Odd α.re ∧ Even α.im) := by
  constructor
  · intro hsym
    obtain ⟨j, hjlt, hwj⟩ := exists_cubicWitness_two226 hα
    have hex : ∃ k : ℕ, k < 3 ∧ CubicWitness226 α (2 : EisensteinInt226) k :=
      ⟨j, hjlt, hwj⟩
    obtain ⟨hwsym, hltsym⟩ := cubicSymbol_spec226 hex
    have hjeq : j = (cubicSymbol226 α (2 : EisensteinInt226)).val :=
      cubicWitness_two_unique226 hjlt hltsym hwj hwsym
    have hval0 : (cubicSymbol226 α (2 : EisensteinInt226)).val = 0 := by
      rw [hsym]; rfl
    have hj0 : j = 0 := by rw [hjeq, hval0]
    subst hj0
    have hw0 : CubicWitness226 α (2 : EisensteinInt226) 0 := hwj
    unfold CubicWitness226 at hw0
    rw [cubicExp_two226, pow_one, pow_zero] at hw0
    obtain ⟨c, hc⟩ := hw0
    have h1 := congrArg re hc
    have h2 := congrArg im hc
    simp [sub_re, sub_im, mul_re, mul_im, two_eq226, one_re, one_im] at h1 h2
    exact ⟨⟨c.re, by linarith⟩, ⟨c.im, by linarith⟩⟩
  · rintro ⟨hre, him⟩
    obtain ⟨u, hu⟩ := hre
    obtain ⟨v, hv⟩ := him
    have hw0 : CubicWitness226 α (2 : EisensteinInt226) 0 := by
      unfold CubicWitness226
      rw [cubicExp_two226, pow_one, pow_zero]
      refine ⟨⟨u, v⟩, ?_⟩
      ext <;> simp [two_eq226, mul_re, mul_im, sub_re, sub_im, one_re, one_im] <;> linarith
    have huniq : ∀ k : ℕ, k < 3 → CubicWitness226 α (2 : EisensteinInt226) k → k = 0 :=
      fun k hk hwk => cubicWitness_two_unique226 hk (by norm_num) hwk hw0
    have h := cubicSymbol_eq_of_witness_unique226 (by norm_num) hw0 huniq
    simpa using h

/-- An Eisenstein integer whose norm is a rational prime is prime
(Phase 226, proved): factors have norms multiplying to that prime, so
one factor has norm `1`, i.e. is a unit. -/
theorem prime_of_norm_eq_natPrime226 {x : EisensteinInt226} {p : ℕ} (hp : p.Prime)
    (hx : (norm x).natAbs = p) : Prime x := by
  apply irreducible_iff_prime.mp
  constructor
  · intro hu
    have h1 : norm x = 1 := norm_eq_one_iff_isUnit226.mpr hu
    rw [h1] at hx
    simp at hx
    have h2 := hp.two_le
    omega
  · intro a b hab
    have hnorm : norm a * norm b = norm x := by rw [← norm_mul, hab]
    have hnat : (norm a).natAbs * (norm b).natAbs = p := by
      rw [← Int.natAbs_mul, hnorm, hx]
    have hdvd : (norm a).natAbs ∣ p := ⟨(norm b).natAbs, hnat.symm⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with hA | hA
    · left
      apply norm_eq_one_iff_isUnit226.mp
      have hnn := norm_nonneg a
      omega
    · right
      apply norm_eq_one_iff_isUnit226.mp
      have hB : (norm b).natAbs = 1 := by
        have heq : p * (norm b).natAbs = p * 1 := by
          calc p * (norm b).natAbs = (norm a).natAbs * (norm b).natAbs := by rw [hA]
            _ = p := hnat
            _ = p * 1 := by simp
        exact Nat.mul_left_cancel hp.pos heq
      have hnn := norm_nonneg b
      omega

/-- `2 ∤ π` when `Nπ` is a rational prime `p ≡ 1 (mod 6)` (Phase 226,
proved): `2 ∣ π` would give `4 = N(2) ∣ Nπ = p` in `ℤ`, so `4 ∣ p` in
`ℕ`, forcing `p = 4`, contradicting `6 ∣ p - 1`. -/
theorem not_two_dvd_of_norm_natAbs_prime226 {x : EisensteinInt226} {p : ℕ}
    (hp : p.Prime) (h6 : 6 ∣ p - 1) (hx : (norm x).natAbs = p) :
    ¬ (2 : EisensteinInt226) ∣ x := by
  intro hdvd
  have hnormdvd := norm_dvd_of_dvd226 hdvd
  rw [norm_two226] at hnormdvd
  obtain ⟨k, hk⟩ := hnormdvd
  have h4dvd : (4 : ℕ) ∣ p := by
    refine ⟨k.natAbs, ?_⟩
    rw [← hx, hk]
    simp [Int.natAbs_mul]
  rcases hp.eq_one_or_self_of_dvd 4 h4dvd with h | h
  · norm_num at h
  · obtain ⟨c, hc⟩ := h6
    omega

/-- Finite witness (Phase 226): `N(-1+6ω) = 43`, the Phase 224
primary representative of `43`. -/
theorem norm_neg_one_six226 : norm ⟨-1, 6⟩ = 43 := by norm_num [norm_mk]

theorem primary_neg_one_six226 : Primary226 ⟨-1, 6⟩ :=
  ⟨by decide, by decide⟩

/-- Finite witness (Phase 226): `(π/2)₃ = 0` for `π = -1+6ω` above
`43`, by the proved supplementary law at `2` (coordinates `-1` odd,
`6` even, and `2 ∤ π` since `Nπ = 43 ≡ 1 (mod 6)` is prime). This is
the Eisenstein-side counterpart of `2` being a cubic residue mod
`43` (Phases 170/223/224). -/
theorem cubicSymbol_neg_one_six_two_eq_zero226 :
    cubicSymbol226 ⟨-1, 6⟩ (2 : EisensteinInt226) = 0 := by
  have hnot : ¬ (2 : EisensteinInt226) ∣ (⟨-1, 6⟩ : EisensteinInt226) :=
    not_two_dvd_of_norm_natAbs_prime226 (p := 43) (by norm_num) (by norm_num)
      (by norm_num [norm_mk])
  exact (cubicSymbol_two_eq_zero_iff226 hnot).mpr ⟨⟨-1, rfl⟩, ⟨3, rfl⟩⟩

end EisensteinInt226

/-! ## Cubic reciprocity at `2`, named inputs, and the Phase 224 bridge -/

/-- **Cubic reciprocity for `2` (Phase 226; OPEN, Tier B):** for every
primary prime `π` of `ℤ[ω]`, `(2/π)₃ = (π/2)₃` in `ZMod 3`. Both `2`
and `π` are primary and coprime to `3`; `2` is prime in `ℤ[ω]`
(`prime_two226`). This is the classical cubic reciprocity law
specialized to the inert prime `2` — the remaining reciprocity
content. It is *not* proved here; the proved supplementary law at
`2` (`cubicSymbol_two_eq_zero_iff226`) evaluates the right side. -/
def CubicReciprocityHyp226 : Prop :=
  ∀ π : EisensteinInt226, Prime π → EisensteinInt226.Primary226 π →
    EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226) π =
      EisensteinInt226.cubicSymbol226 π (2 : EisensteinInt226)

/-- **Splitting input (Phase 226; OPEN, Tier B):** every rational
prime `p ≡ 1 (mod 6)` has a primary prime above it in `ℤ[ω]`
(`p = π·π̄`, `Nπ = p`, `π` primary). Classically from the Euclidean
structure just built plus `p ≡ 1 (mod 3)` splitting in `ℤ[ω]`; the
splitting existence is not proved here. -/
def SplitPrimaryHyp226 : Prop :=
  ∀ p : ℕ, p.Prime → 6 ∣ p - 1 → ∃ π : EisensteinInt226, Prime π ∧
    EisensteinInt226.Primary226 π ∧ EisensteinInt226.norm π = (p : ℤ)

/-- **Symbol/residue identification (Phase 226; OPEN, Tier B):**
for primary prime `π`, `(2/π)₃ = 0` iff `2` is a cubic residue mod
`Nπ`. Classically `ℤ[ω]/(π) ≅ ZMod (Nπ)` and the symbol is
`2^((Nπ-1)/3)` there; that quotient identification is not proved here. -/
def CubicSymbolTwoResidueHyp226 : Prop :=
  ∀ π : EisensteinInt226, Prime π → EisensteinInt226.Primary226 π →
    (EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226) π = 0 ↔
      cubicResidueTwo223 (EisensteinInt226.norm π).natAbs)

/-- **Bridge to Phase 224 (Phase 226, proved conditional on the three
named inputs above):** cubic reciprocity at `2`, splitting, and the
symbol/residue identification imply `CubicReciprocityHyp224`.
Forward: take primary `π ∣ p` from splitting; reciprocity and the
proved supplementary law at `2` turn `(2/π)₃ = 0` into
`π.re` odd, `π.im` even, and primarity gives `3 ∣ π.im`, hence
`6 ∣ π.im` — the primary representative of Phase 224, with no
primary-associate uniqueness needed in this direction. Backward:
a primary representative `⟨a,b⟩` is itself prime (its norm is `p`,
`prime_of_norm_eq_natPrime226`), primary, and `≡ 1 (mod 2)`
(`odd_a_of_norm224_eq_odd224`, `6 ∣ b`), so reciprocity plus the
supplementary law applied to `⟨a,b⟩` itself gives the residue
condition. Remaining open content is exactly the three named inputs:
reciprocity `(2/π)₃=(π/2)₃`, splitting `p=ππ̄` with `π` primary, and
`ℤ[ω]/(π) ≅ ZMod p` for the symbol of `2`. -/
theorem cubicReciprocityHyp224_of_226 (hrec : CubicReciprocityHyp226)
    (hsplit : SplitPrimaryHyp226) (hres : CubicSymbolTwoResidueHyp226) :
    CubicReciprocityHyp224 := by
  intro p hp h6
  have hpodd : Odd p := by
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨c, hc⟩ := h6
      omega
    exact hp.odd_of_ne_two hp2
  constructor
  · intro hresid
    obtain ⟨π, hπprime, hπprim, hnorm⟩ := hsplit p hp h6
    have hnatAbs : (EisensteinInt226.norm π).natAbs = p := by
      rw [hnorm]; simp
    have hsym2 : EisensteinInt226.cubicSymbol226 (2 : EisensteinInt226) π = 0 :=
      (hres π hπprime hπprim).mpr (by rw [hnatAbs]; exact hresid)
    have hsymπ2 : EisensteinInt226.cubicSymbol226 π (2 : EisensteinInt226) = 0 := by
      rw [← hrec π hπprime hπprim]; exact hsym2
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
      rw [EisensteinInt226.norm_eq224]; exact hab.symm
    have hnatAbs : (EisensteinInt226.norm ⟨a, b⟩).natAbs = p := by
      rw [hαnorm]; simp
    have hαprime : Prime (⟨a, b⟩ : EisensteinInt226) :=
      EisensteinInt226.prime_of_norm_eq_natPrime226 hp hnatAbs
    have hαprim : EisensteinInt226.Primary226 (⟨a, b⟩ : EisensteinInt226) := by
      refine ⟨ha3, ?_⟩
      obtain ⟨c, hc⟩ := hb6
      show b ≡ 0 [ZMOD 3]
      unfold Int.ModEq
      omega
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
      rw [hrec ⟨a, b⟩ hαprime hαprim]; exact hsymα2
    have hresid := (hres ⟨a, b⟩ hαprime hαprim).mp hsym2α
    rwa [hnatAbs] at hresid

end ProofGen.Erdos479
