module

public import ProofGen.Erdos479.Phase81GeneralMN

/-!
# Erdős Problem 479: Phase 83 — Arithmetic 2-part for all `s₂`

Phase 81 (`finrank_twoStep_general`) expresses the 2-part degree
`d₂` at `s₂ = v₂(2l)` as a product of two `sInf` order predicates
over `Fcyc = ℚ(ζ_{2l})`:

* `ord₁ = sInf {t > 0 : ∃ x ∈ Fcyc, x^(2^s₂) = a₁^t}`,
  `a₁ = algebraMap ℚ _ (4^(l/m))`;
* `ord₂rel = sInf {t > 0 : ∃ i < 2^s₂, ∃ c ∈ Fcyc,
  a₂^t = c^(2^s₂) · a₁^i}`, `a₂ = algebraMap ℚ _ (k^(l/n))`.

(descent to `Fcyc` at `q = 2` is Phase 81's
`finrank_adjoin_pair_pow_descent`, which is `q`-general).

Both radicands are rational, so the task is a classification of
when a rational is a `2^j`-th power in `ℚ(ζ_N)`.  Write
`d(a) = sqfRat a` for the (signed, squarefree) squarefree kernel
of `a ∈ ℚˣ` (Stage 1 below) and `(T-sq)` for Phase 71's test
`|disc(d)| ∣ N`.

## Derived criteria (proved here)

* **(T-sq) for rationals** (`exists_sq_fcyc_iff_sqfRat`):
  `a` is a square in `Fcyc` iff `|disc (sqfRat a)| ∣ 2l`.
* **Recursion** (`exists_pow_two_pow_succ_eq_sq_iff`): in any field,
  `x^(2^(j+1)) = b²` is solvable iff `x^(2^j) = ±b` is.
* **Fourth powers of rationals** (`exists_pow_four_rat_iff_pow2Arith`,
  all `s₂`): with `a = d·s²`, `d ∉ {±1}` is impossible (scaling to
  an integer fourth root + Phase 72 Galois obstruction); `d = 1`
  reduces to `±s` squares ((T-sq)); `d = -1` reduces to
  `4 ∣ 2l` and `±2s` squares (the `(1±ι)` trick in `Fcyc`).
  Hence for every `j ≥ 2`, a `2^j`-th root of a rational in
  `Fcyc` forces `sqfRat a ∈ {±1}`
  (`sqfRat_eq_pm_one_of_exists_pow_two_pow`).
* **Eighth powers** (`exists_pow_eight_rat_iff_powThreeArith83`
  at `s₂ = 3`): `d = 1` reduces by the recursion to the
  fourth-power criterion for `±s`.  For `d = -1`, `a = -B²`,
  we prove `|sqfRat B| ∉ {1,2}` never gives an eighth root
  (Galois/degree + coefficient argument in `ℚ(ζ₈)`: the
  `s_d ∉ ℚ(ζ₈)` case forces `ℚ(x) = ℚ(ζ₈, s_d)` and a `β⁴`
  condition in `ℚ(i)` giving `|sqfRat B| ∈ {1,2}` via
  `sqfInt (8|d|)`/`sqfInt (16|d|)`, contradicting (T-sq) in
  `ℚ(ζ₈)`; the `s_d ∈ ℚ(ζ₈)` case is (T-sq) directly).
  The remaining cases `|sqfRat B| ∈ {1,2}` are the named
  residual predicate `powThreeNegSq83` (exact statement
  there); in particular eighth-power evaluation at `s₂ = 3`
  is complete for `k > 0` (all relative radicands are
  positive, so `sqfRat = -1` never occurs), and for `k < 0`
  is complete outside that named subcase.
* **`√(1+i)` obstruction** (`not_exists_sq_eq_one_add_mem_cycloAdj`,
  proved here as a tool): no element of any `ℚ(ζ_N)` squares
  to `1 + ι`, `ι² = -1` (Galois conjugation + `ℚ(i)`-coefficients).
  (In the eighth-power argument the rational factor in
  `x² = η·tB·(1+ι)` prevents a direct reduction of the
  `|sqfRat B| = 2` case to this lemma, which is why that
  case sits in the residual above.)

## Orders at `s₂ = 3` and the general formula

At `s₂ = 3` (`v₂(l) = 2`): `ord₁ = 2^max(0, v₂(m)-1)` (the
`2^E`-criterion: `2^E` is an eighth power in `ℚ(ζ_N)`, `8 ∣ N`,
iff `v₂(E) ≥ 2`, by the recursion and fourth powers), and
`ord₂rel ∈ {1,2,4,8}` read off the eighth-power criterion at
`t = 1, 2, 4` over the eight division exponents `i < 8`.
These are the `s₂ = 3` evaluations inside
`finrank_twoStep_eq_arith_general` and the headline
`finrank_KMN_eq_arithComplete_general` below.

For general `s₂`, `d2arithGeneral` is defined to be `d2arith`
(Phase 73) at `s₂ ≤ 2` (regression:
`finrank_twoStep_eq_d2arithGeneral_of_factorization_two_le_two`
at `s₂ ≤ 2` recovers Phase 81's
`..._eq_d2arith_of_factorization_two_eq_one/two`), the
explicit `s₂ = 3` formula above, and for `s₂ ≥ 4` the
Phase 81 `sInf` form (named residual: a closed
`2^(s₂)`-power criterion in `Fcyc` for `s₂ ≥ 4`; the
recursion and `sqfRat ∈ {±1}` obstruction above are the
proved general-`j` inputs).
`finrank_twoStep_eq_arith_general` and
`finrank_KMN_eq_arithComplete_general` hold for all `s₂` in
this packaged form.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open scoped NumberField Topology

/-! ## Stage 1: the squarefree kernel of a rational -/

/-- The signed squarefree kernel of a rational:
`sqfRat a = sqfInt (a.num * a.den)`, so that
`a = sqfRat a * (t / a.den)²` for the integer `t` from
`a.num * a.den = sqfInt (a.num * a.den) * t²`. -/
def sqfRat (a : ℚ) : ℤ :=
  sqfInt (a.num * (a.den : ℤ))

theorem sqfRat_ne_zero {a : ℚ} (_ha : a ≠ 0) : sqfRat a ≠ 0 :=
  sqfInt_ne_zero _

/-- `sqfInt` fixes `sqfRat`. -/
theorem sqfInt_sqfRat (a : ℚ) : sqfInt (sqfRat a) = sqfRat a := by
  simp only [sqfRat]
  exact sqfInt_sqfInt _

theorem squarefree_sqfRat (a : ℚ) : Squarefree (sqfRat a) :=
  squarefree_sqfInt _

/-- An integer cast to `ℚ` has `sqfRat` equal to its `sqfInt`. -/
theorem sqfRat_intCast (a : ℤ) : sqfRat (a : ℚ) = sqfInt a := by
  simp [sqfRat, Rat.num_intCast, Rat.den_intCast]

/-- Decomposition `a = sqfRat a * s²` with `s ∈ ℚˣ`. -/
theorem exists_sqfRat_decomp {a : ℚ} (ha : a ≠ 0) :
    ∃ s : ℚ, s ≠ 0 ∧ a = (sqfRat a : ℚ) * s ^ 2 := by
  have hA : a.num * (a.den : ℤ) ≠ 0 :=
    mul_ne_zero (Rat.num_ne_zero.mpr ha) (by exact_mod_cast a.den_ne_zero)
  obtain ⟨t, ht⟩ := exists_sq_mul_sqfInt hA
  have ht0 : t ≠ 0 := fun h0 => hA (by rw [ht, h0]; simp)
  have hden : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  refine ⟨(t : ℚ) / (a.den : ℚ), div_ne_zero (by exact_mod_cast ht0) hden, ?_⟩
  have h1 : a = ((a.num * (a.den : ℤ) : ℤ) : ℚ) / ((a.den : ℚ)) ^ 2 := by
    have hnum : ((a.num * (a.den : ℤ) : ℤ) : ℚ) / ((a.den : ℚ)) ^ 2 =
        (a.num : ℚ) / (a.den : ℚ) := by
      push_cast
      field_simp
    rw [hnum, Rat.num_div_den]
  have htQ : ((a.num * (a.den : ℤ) : ℤ) : ℚ) =
      (sqfRat a : ℚ) * ((t : ℚ)) ^ 2 := by
    have h := ht
    simp only [sqfRat] at h ⊢
    exact_mod_cast h
  calc a = ((a.num * (a.den : ℤ) : ℤ) : ℚ) / ((a.den : ℚ)) ^ 2 := h1
    _ = (sqfRat a : ℚ) * (((t : ℚ) / (a.den : ℚ))) ^ 2 := by
        rw [htQ, div_pow, mul_div_assoc]

/-- Uniqueness of the squarefree decomposition: if `a = d·s²`
with `d` squarefree in `ℤ` and `s ∈ ℚˣ`, then `d = sqfRat a`.
Proof: clear denominators in `(s/s₀)² = d₀/d` and apply
`sqfInt` (which kills integer squares and fixes squarefree
integers). -/
theorem eq_sqfRat_of_decomp {a : ℚ} (ha : a ≠ 0) {d : ℤ} (hd : Squarefree d)
    {s : ℚ} (hs : s ≠ 0) (h : a = (d : ℚ) * s ^ 2) : d = sqfRat a := by
  obtain ⟨s₀, hs₀, h₀⟩ := exists_sqfRat_decomp ha
  have hd0 : d ≠ 0 := fun hd0 => ha (by rw [h, hd0]; simp)
  have e1 : (d : ℚ) * s ^ 2 = (sqfRat a : ℚ) * s₀ ^ 2 := h.symm.trans h₀
  set u : ℚ := s / s₀ with hudef
  have hu : u ≠ 0 := div_ne_zero hs hs₀
  have hrat : (sqfRat a : ℚ) = (d : ℚ) * u ^ 2 := by
    rw [hudef, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hs₀)]
    exact e1.symm
  have hnum0 : u.num ≠ 0 := Rat.num_ne_zero.mpr hu
  have hden0 : (u.den : ℤ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have hdenQ : ((u.den : ℚ)) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have hZ : sqfRat a * (u.den : ℤ) ^ 2 = d * u.num ^ 2 := by
    have h1 : (sqfRat a : ℚ) * ((u.den : ℚ)) ^ 2 = (d : ℚ) * ((u.num : ℚ)) ^ 2 := by
      have hu2 : u ^ 2 = ((u.num : ℚ)) ^ 2 / ((u.den : ℚ)) ^ 2 := by
        rw [← div_pow, Rat.num_div_den]
      rw [hrat, hu2]
      field_simp
    have h2 : ((sqfRat a * (u.den : ℤ) ^ 2 : ℤ) : ℚ) =
        ((d * u.num ^ 2 : ℤ) : ℚ) := by
      push_cast
      linear_combination h1
    exact_mod_cast h2
  have hsqf_d : sqfInt d = d :=
    sqfInt_eq_self_of_natAbs_squarefree hd0 (squarefree_natAbs_of_squarefree hd)
  have h1 : sqfInt (sqfRat a * (u.den : ℤ) ^ 2) = sqfRat a := by
    rw [sqfInt_mul_sq hden0, sqfInt_sqfRat]
  have h2 : sqfInt (d * u.num ^ 2) = d := by
    rw [sqfInt_mul_sq hnum0, hsqf_d]
  rw [hZ] at h1
  rw [h2] at h1
  exact h1

/-- `sqfRat` is unchanged by rational squares. -/
theorem sqfRat_mul_sq {a s : ℚ} (ha : a ≠ 0) (hs : s ≠ 0) :
    sqfRat (a * s ^ 2) = sqfRat a := by
  obtain ⟨s₀, hs₀, h₀⟩ := exists_sqfRat_decomp ha
  have h : a * s ^ 2 = (sqfRat a : ℚ) * (s₀ * s) ^ 2 := by
    rw [mul_pow]
    linear_combination s ^ 2 * h₀
  exact (eq_sqfRat_of_decomp (mul_ne_zero ha (pow_ne_zero 2 hs))
    (squarefree_sqfRat a) (mul_ne_zero hs₀ hs) h).symm

/-- `sqfRat (-a) = -sqfRat a`. -/
theorem sqfRat_neg {a : ℚ} (ha : a ≠ 0) : sqfRat (-a) = -sqfRat a := by
  obtain ⟨s₀, hs₀, h₀⟩ := exists_sqfRat_decomp ha
  have hsqf : Squarefree (-sqfRat a) :=
    squarefree_int_of_natAbs (by
      rw [Int.natAbs_neg]
      exact sqfInt_squarefree _)
  have h : -a = ((-sqfRat a : ℤ) : ℚ) * s₀ ^ 2 := by
    push_cast
    linear_combination -h₀
  exact (eq_sqfRat_of_decomp (neg_ne_zero.mpr ha) hsqf hs₀ h).symm

/-- `sqfRat (2^F) = 1` if `F` is even, `2` if `F` is odd. -/
theorem sqfRat_pow_two (F : ℕ) :
    sqfRat ((2 : ℚ) ^ F) = if Even F then 1 else 2 := by
  have hpow2 : ∀ j : ℕ, ((2 : ℚ) ^ j) ^ 2 = (2 : ℚ) ^ (2 * j) := by
    intro j
    rw [← pow_mul, mul_comm j 2]
  by_cases hF : Even F
  · rw [ite_eq_left hF]
    obtain ⟨j, hj⟩ := hF
    have hF2 : F = 2 * j := by omega
    have h : (2 : ℚ) ^ F = ((1 : ℤ) : ℚ) * ((2 : ℚ) ^ j) ^ 2 := by
      rw [hF2, ← hpow2 j]
      simp
    exact (eq_sqfRat_of_decomp (pow_ne_zero _ (by norm_num)) squarefree_one
      (pow_ne_zero _ (by norm_num)) h).symm
  · rw [ite_eq_right hF]
    have hodd : Odd F := Nat.not_even_iff_odd.mp hF
    obtain ⟨j, hj⟩ := hodd
    have h : (2 : ℚ) ^ F = ((2 : ℤ) : ℚ) * ((2 : ℚ) ^ j) ^ 2 := by
      rw [hj, pow_add, pow_one, ← hpow2 j]
      push_cast
      ring
    exact (eq_sqfRat_of_decomp (pow_ne_zero _ (by norm_num)) squarefree_two_int
      (pow_ne_zero _ (by norm_num)) h).symm

/-- **(T-sq) for rational radicands.** `a ≠ 0` is a square in
`Fcyc` iff `|disc (sqfRat a)| ∣ 2l`. -/
theorem exists_sq_fcyc_iff_sqfRat {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k0 : ℤ} {a : ℚ} (ha : a ≠ 0) :
    (∃ x : Fcyc m n k0, x ^ 2 = algebraMap ℚ (Fcyc m n k0) a) ↔
      (quadDisc (sqfRat a)).natAbs ∣ 2 * Nat.lcm m n := by
  obtain ⟨s, hs, hdecomp⟩ := exists_sqfRat_decomp ha
  have hscale : (∃ x : Fcyc m n k0, x ^ 2 = algebraMap ℚ (Fcyc m n k0) a) ↔
      ∃ x : Fcyc m n k0, x ^ 2 =
        algebraMap ℚ (Fcyc m n k0) ((sqfRat a : ℤ) : ℚ) :=
    exists_sq_algebraMap_iff_of_mul_sq hs hdecomp
  refine hscale.trans ?_
  have h := exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond hm hn
    (k := k0) (a := sqfRat a) (sqfRat_ne_zero ha)
  rwa [sqfInt_sqfRat] at h

/-! ## Stage 1 (continued): `2^j`-power recursion in any field -/

/-- **Recursion:** `x^(2^(j+1)) = b²` is solvable iff
`x^(2^j) = b` or `x^(2^j) = -b` is. -/
theorem exists_pow_two_pow_succ_eq_sq_iff {F : Type*} [Field F] {b : F} (j : ℕ) :
    (∃ x : F, x ^ (2 ^ (j + 1)) = b ^ 2) ↔
      (∃ x : F, x ^ (2 ^ j) = b) ∨ (∃ x : F, x ^ (2 ^ j) = -b) := by
  have hpow : ∀ x : F, (x ^ (2 ^ j)) ^ 2 = x ^ (2 ^ (j + 1)) := by
    intro x
    rw [← pow_mul, ← pow_succ]
  constructor
  · rintro ⟨x, hx⟩
    have hsq : (x ^ (2 ^ j)) ^ 2 = b ^ 2 := by rw [hpow x, hx]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact Or.inl ⟨x, h⟩
    · exact Or.inr ⟨x, h⟩
  · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · refine ⟨x, ?_⟩
      rw [← hpow x, hx]
    · refine ⟨x, ?_⟩
      rw [← hpow x, hx, neg_sq]

/-- Monotonicity: a `2^(j+1)`-th root is a `2^j`-th root. -/
theorem exists_pow_two_pow_of_succ {F : Type*} [Field F] {a : F} (j : ℕ)
    (h : ∃ x : F, x ^ (2 ^ (j + 1)) = a) : ∃ x : F, x ^ (2 ^ j) = a := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x ^ 2, ?_⟩
  have e : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
  rw [← pow_mul, e]
  exact hx

theorem sqfRat_neg_one : sqfRat (-1 : ℚ) = -1 := by
  have h1 : sqfRat ((-1 : ℤ) : ℚ) = sqfInt (-1) := sqfRat_intCast (-1)
  have h2 : sqfInt (-1 : ℤ) = -1 :=
    sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simp)
  have hcast : ((-1 : ℚ)) = (((-1 : ℤ) : ℚ)) := by simp
  rw [hcast, h1, h2]

/-- Transport of power equations from `Fcyc` to `ℚ(ζ_{2l}) ⊆ ℂ`. -/
theorem exists_pow_mem_cycloAdj_of_fcyc {m n : ℕ} {k0 : ℤ} {a : ℚ} {e : ℕ}
    (h : ∃ x : Fcyc m n k0, x ^ e = algebraMap ℚ (Fcyc m n k0) a) :
    ∃ y ∈ cycloAdj (zetaC (Nat.lcm m n)), y ^ e = (a : ℂ) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨((x : KMN m n k0) : ℂ), coe_mem_cycloAdj_zetaC_of_mem_fcyc x.2, ?_⟩
  have h2 := congrArg (fun y : Fcyc m n k0 => (((y : KMN m n k0) : ℂ))) hx
  simp only [IntermediateField.coe_pow, IntermediateField.coe_algebraMap_apply] at h2
  simpa using h2

/-! ## Stage 2: fourth powers of rationals in `Fcyc` -/

/-- The (T-sq) test for a rational radicand against `2l`. -/
def ttest83 (m n : ℕ) (r : ℚ) : Prop :=
  (quadDisc (sqfRat r)).natAbs ∣ 2 * Nat.lcm m n

/-- **Arithmetic fourth-power predicate.** For `r = d·s²`,
`d = sqfRat r`: `d = 1` and `±s` pass (T-sq), or `d = -1`,
`4 ∣ 2l`, and `±2s` pass (T-sq).  No existential over `Fcyc`. -/
def pow2Arith83 (m n : ℕ) (r : ℚ) : Prop :=
  ∃ s : ℚ, r = (sqfRat r : ℚ) * s ^ 2 ∧
    ((sqfRat r = 1 ∧ (ttest83 m n s ∨ ttest83 m n (-s))) ∨
      (sqfRat r = -1 ∧ 4 ∣ 2 * Nat.lcm m n ∧
        (ttest83 m n (2 * s) ∨ ttest83 m n (-(2 * s)))))

theorem ttest83_iff {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k0 : ℤ}
    {r : ℚ} (hr : r ≠ 0) :
    ttest83 m n r ↔ ∃ x : Fcyc m n k0, x ^ 2 = algebraMap ℚ (Fcyc m n k0) r :=
  (exists_sq_fcyc_iff_sqfRat hm hn hr).symm

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Fourth powers of rationals in `Fcyc` (all `s₂`).**
`r ≠ 0` is a fourth power in `ℚ(ζ_{2l})` iff `pow2Arith83`.
The case `sqfRat r ∉ {±1}` is false by scaling to an integer
fourth root (multiply by `den⁴`) and Phase 72's Galois
obstruction. -/
theorem exists_pow_four_rat_iff_pow2Arith {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k0 : ℤ} {r : ℚ} (hr : r ≠ 0) :
    (∃ x : Fcyc m n k0, x ^ 4 = algebraMap ℚ (Fcyc m n k0) r) ↔
      pow2Arith83 m n r := by
  classical
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  obtain ⟨s, hs0, hdecomp⟩ := exists_sqfRat_decomp hr
  by_cases hd1 : sqfRat r = 1
  · -- Case `d = 1`: `r = s²`, recursion to squares of `±s`.
    have hr_eq : r = s ^ 2 := by
      rw [hdecomp, hd1]
      simp
    have hrec : (∃ x : Fcyc m n k0, x ^ 4 = algebraMap ℚ (Fcyc m n k0) r) ↔
        (∃ x : Fcyc m n k0, x ^ 2 = algebraMap ℚ (Fcyc m n k0) s) ∨
          (∃ x : Fcyc m n k0, x ^ 2 = -algebraMap ℚ (Fcyc m n k0) s) := by
      have h := exists_pow_two_pow_succ_eq_sq_iff (F := Fcyc m n k0)
        (b := algebraMap ℚ (Fcyc m n k0) s) 1
      rw [show (2 : ℕ) ^ (1 + 1) = 4 from rfl, show (2 : ℕ) ^ 1 = 2 from rfl] at h
      rw [hr_eq, map_pow]
      exact h
    rw [hrec]
    have ht1 := ttest83_iff hm hn (k0 := k0) hs0
    have ht2 := ttest83_iff hm hn (k0 := k0) (neg_ne_zero.mpr hs0)
    constructor
    · intro h
      refine ⟨s, hdecomp, Or.inl ⟨hd1, ?_⟩⟩
      rcases h with h | h
      · exact Or.inl (ht1.mpr h)
      · obtain ⟨x, hx⟩ := h
        refine Or.inr (ht2.mpr ⟨x, ?_⟩)
        rwa [map_neg]
    · rintro ⟨s', hs', hcase⟩
      have hs'2 : s' ^ 2 = r := by
        rw [hs', hd1]
        simp
      have hs'0 : s' ≠ 0 := fun h0 =>
        hr (by rw [← hs'2, h0]; simp)
      rcases hcase with ⟨-, htest⟩ | ⟨hdm1, -⟩
      · -- Transfer the `ttest` disjunction from `s'` to `s` (`s' = ±s`).
        have hss : s' = s ∨ s' = -s :=
          sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hs'2, hr_eq] : s' ^ 2 = s ^ 2)
        have htr : ttest83 m n s ∨ ttest83 m n (-s) := by
          rcases htest with h | h <;> rcases hss with hss | hss
          · subst hss; exact Or.inl h
          · subst hss; exact Or.inr h
          · subst hss; exact Or.inr h
          · subst hss; exact Or.inl (by simpa using h)
        rcases htr with h | h
        · exact Or.inl (ht1.mp h)
        · obtain ⟨x, hx⟩ := ht2.mp h
          refine Or.inr ⟨x, ?_⟩
          rwa [map_neg] at hx
      · rw [hd1] at hdm1
        norm_num at hdm1
  · by_cases hdm1 : sqfRat r = -1
    · -- Case `d = -1`: `r = -s²`; `(1±ι)` trick.
      have hr_eq : r = -(s ^ 2) := by
        rw [hdecomp, hdm1]
        simp
      have hsF : algebraMap ℚ (Fcyc m n k0) s ≠ 0 :=
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr hs0
      constructor
      · rintro ⟨x, hx⟩
        -- `ι := x²/s` squares to `-1`; `x(1-ι)` squares to `2s`.
        have hx4 : x ^ 4 = -(algebraMap ℚ (Fcyc m n k0) s) ^ 2 := by
          rw [hx, hr_eq, map_neg, map_pow]
        set ι : Fcyc m n k0 := x ^ 2 / algebraMap ℚ (Fcyc m n k0) s with hιdef
        have hι2 : ι ^ 2 = -1 := by
          rw [hιdef, div_pow]
          have e : (x ^ 2) ^ 2 = x ^ 4 := by rw [← pow_mul]
          rw [e, hx4]
          rw [neg_div, div_self (pow_ne_zero 2 hsF)]
        have hx2 : x ^ 2 = ι * algebraMap ℚ (Fcyc m n k0) s := by
          rw [hιdef, div_mul_cancel₀ _ hsF]
        have h4dvd : 4 ∣ 2 * Nat.lcm m n := by
          have htest := (ttest83_iff hm hn (k0 := k0)
            (show (-1 : ℚ) ≠ 0 by norm_num)).mpr ⟨ι, by simpa using hι2⟩
          have hdisc : (quadDisc (sqfRat (-1 : ℚ))).natAbs = 4 := by
            rw [sqfRat_neg_one, quadDisc_neg_one]
            rfl
          rwa [ttest83, hdisc] at htest
        refine ⟨s, hdecomp, Or.inr ⟨hdm1, h4dvd, Or.inl ?_⟩⟩
        apply (ttest83_iff hm hn (k0 := k0)
          (mul_ne_zero (by norm_num) hs0)).mpr
        refine ⟨x * (1 - ι), ?_⟩
        have h1ι : (1 - ι) ^ 2 = -2 * ι := by linear_combination hι2
        rw [mul_pow, hx2, h1ι]
        have h2s : algebraMap ℚ (Fcyc m n k0) (2 * s) =
            2 * algebraMap ℚ (Fcyc m n k0) s := by simp [map_mul]
        rw [h2s]
        linear_combination (-2 * algebraMap ℚ (Fcyc m n k0) s) * hι2
      · rintro ⟨s', hs', hcase⟩
        have hs'0 : s' ≠ 0 := fun h0 => hr (by rw [hs', h0]; simp)
        rcases hcase with ⟨hd1', -⟩ | ⟨-, h4dvd, htest⟩
        · rw [hdm1] at hd1'
          norm_num at hd1'
        · -- `ι` exists by (T-sq) at `-1` since `4 ∣ 2l`.
          have hιex : ∃ ι : Fcyc m n k0, ι ^ 2 = -1 := by
            have hdisc : (quadDisc (sqfRat (-1 : ℚ))).natAbs = 4 := by
              rw [sqfRat_neg_one, quadDisc_neg_one]
              rfl
            obtain ⟨ι, hι⟩ := (ttest83_iff hm hn (k0 := k0)
              (show (-1 : ℚ) ≠ 0 by norm_num)).mp (by
                rw [ttest83, hdisc]; exact h4dvd)
            exact ⟨ι, by simpa using hι⟩
          obtain ⟨ι, hι2⟩ := hιex
          have htarget : ∀ y : Fcyc m n k0,
              y ^ 2 = -ι * algebraMap ℚ (Fcyc m n k0) s' →
              ∃ x : Fcyc m n k0, x ^ 4 = algebraMap ℚ (Fcyc m n k0) r := by
            intro y hy
            refine ⟨y, ?_⟩
            have e4 : y ^ 4 = (y ^ 2) ^ 2 := by rw [← pow_mul]
            rw [e4, hy, mul_pow, neg_sq, hι2]
            have hrs' : r = -(s' ^ 2) := by
              rw [hs', hdm1]
              simp
            rw [hrs', map_neg, map_pow]
            simp
          have h2s' : (2 : ℚ) * s' ≠ 0 := mul_ne_zero (by norm_num) hs'0
          have hsq2s' : algebraMap ℚ (Fcyc m n k0) (2 * s') =
              2 * algebraMap ℚ (Fcyc m n k0) s' := by simp [map_mul]
          rcases htest with h | h
          · obtain ⟨y, hy⟩ := (ttest83_iff hm hn (k0 := k0) h2s').mp h
            apply htarget (y * (1 - ι) / 2)
            have h1ι : (1 - ι) ^ 2 = -2 * ι := by linear_combination hι2
            rw [div_pow, mul_pow, hy, hsq2s', h1ι]
            have h2F : (2 : Fcyc m n k0) ≠ 0 := by simp
            field_simp
          · obtain ⟨y, hy⟩ := (ttest83_iff hm hn (k0 := k0)
              (neg_ne_zero.mpr h2s')).mp h
            apply htarget (y * (1 + ι) / 2)
            have h1ι : (1 + ι) ^ 2 = 2 * ι := by linear_combination hι2
            have hnegs : algebraMap ℚ (Fcyc m n k0) (-(2 * s')) =
                -(2 * algebraMap ℚ (Fcyc m n k0) s') := by
              rw [map_neg, hsq2s']
            rw [div_pow, mul_pow, hy, hnegs, h1ι]
            have h2F : (2 : Fcyc m n k0) ≠ 0 := by simp
            field_simp
    · -- Case `d ∉ {±1}`: Galois obstruction (Phase 72 scaled).
      constructor
      · rintro ⟨x, hx⟩
        exfalso
        obtain ⟨y, hymem, hy4⟩ := exists_pow_mem_cycloAdj_of_fcyc ⟨x, hx⟩
        have hdenZ : ((r.den : ℤ)) ≠ 0 := by exact_mod_cast r.den_ne_zero
        set K : ℤ := r.num * (r.den : ℤ) ^ 3 with hKdef
        have hK0 : K ≠ 0 :=
          mul_ne_zero (Rat.num_ne_zero.mpr hr) (pow_ne_zero 3 hdenZ)
        have hsqfK : sqfInt K = sqfRat r := by
          have e : K = (r.num * (r.den : ℤ)) * (r.den : ℤ) ^ 2 := by
            rw [hKdef]; ring
          rw [e, sqfInt_mul_sq hdenZ]
          rfl
        have hrC : ((r : ℚ) : ℂ) =
            ((r.num : ℤ) : ℂ) / (((r.den : ℤ)) : ℂ) := by
          have h := Rat.num_div_den r
          have h2 := congrArg (fun q : ℚ => ((q : ℚ) : ℂ)) h
          push_cast at h2
          exact h2.symm
        have hdenC : (((r.den : ℤ)) : ℂ) ≠ 0 := by
          exact_mod_cast hdenZ
        set Y : ℂ := y * (((r.den : ℤ)) : ℂ) with hYdef
        have hYmem : Y ∈ cycloAdj (zetaC (Nat.lcm m n)) :=
          mul_mem hymem (IntermediateField.intCast_mem _ _)
        have hY4 : Y ^ 4 = ((K : ℤ) : ℂ) := by
          rw [hYdef, mul_pow, hy4, hrC]
          simp only [hKdef]
          push_cast
          field_simp
        exact false_of_pow_four_mem_cycloAdj_of_sqfInt_ne_pm_one
          (by omega : 2 * Nat.lcm m n ≠ 0) (zetaC_prim hl_ne) hK0 hYmem hY4
          (by rw [hsqfK]; exact hd1) (by rw [hsqfK]; exact hdm1)
      · rintro ⟨s', -, hcase⟩
        rcases hcase with ⟨h1, -⟩ | ⟨hm1, -⟩
        · exact absurd h1 hd1
        · exact absurd hm1 hdm1

/-- **Obstruction for `2^j`-th roots, `j ≥ 2`:** a `2^j`-th root
of a nonzero rational in `Fcyc` (for `j ≥ 2`) forces
`sqfRat ∈ {±1}` (reduce to fourth powers). -/
theorem sqfRat_eq_pm_one_of_exists_pow_two_pow {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) {k0 : ℤ} {r : ℚ} (hr : r ≠ 0) {j : ℕ} (hj : 2 ≤ j)
    (h : ∃ x : Fcyc m n k0, x ^ (2 ^ j) = algebraMap ℚ (Fcyc m n k0) r) :
    sqfRat r = 1 ∨ sqfRat r = -1 := by
  obtain ⟨x, hx⟩ := h
  have h4 : ∃ x : Fcyc m n k0, x ^ 4 = algebraMap ℚ (Fcyc m n k0) r := by
    refine ⟨x ^ (2 ^ (j - 2)), ?_⟩
    rw [← pow_mul, ← hx]
    congr 1
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
    congr 1
    omega
  have h2 := (exists_pow_four_rat_iff_pow2Arith hm hn hr).mp h4
  obtain ⟨s', -, hcase⟩ := h2
  rcases hcase with ⟨h1, -⟩ | ⟨hm1, -⟩
  · exact Or.inl h1
  · exact Or.inr hm1

/-! ## Stage 4: `√(1+i) ∉ ℚ(ζ_N)` -/

/-- Representations over an arbitrary intermediate base field:
elements of `F₀⟮s⟯`, `s² ∈ F₀`, are `a + b·s`. -/
theorem exists_add_mul_of_mem_adjoin_of_sq_mem
    {F0 : IntermediateField ℚ ℂ} {c s x : ℂ} (hc : c ∈ F0) (hs : s ^ 2 = c)
    (hx : x ∈ IntermediateField.adjoin F0 {s}) :
    ∃ a b : ℂ, a ∈ F0 ∧ b ∈ F0 ∧ x = a + b * s := by
  have hsintF : IsIntegral F0 s := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨c, hc⟩,
      Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, IntermediateField.algebraMap_apply, hs,
      sub_self]
  have halg : ∀ y ∈ ({s} : Set ℂ), IsAlgebraic F0 y := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact hsintF.isAlgebraic
  have hxA : x ∈ Algebra.adjoin F0 ({s} : Set ℂ) := by
    have h := (IntermediateField.mem_toSubalgebra _ _).mpr hx
    rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg] at h
  have hss : s * s = c := by rw [← pow_two]; exact hs
  have key : ∀ y ∈ Algebra.adjoin F0 ({s} : Set ℂ),
      ∃ a b : ℂ, a ∈ F0 ∧ b ∈ F0 ∧ y = a + b * s := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨0, 1, zero_mem _, one_mem _, by simp⟩
    | algebraMap r =>
        refine ⟨(r : ℂ), 0, r.2, zero_mem _, ?_⟩
        simp
    | add y z _ _ ihy ihz =>
        obtain ⟨a, b, ha, hb, rfl⟩ := ihy
        obtain ⟨c', e, hc', he, rfl⟩ := ihz
        exact ⟨a + c', b + e, add_mem ha hc', add_mem hb he, by ring⟩
    | mul y z _ _ ihy ihz =>
        obtain ⟨a, b, ha, hb, rfl⟩ := ihy
        obtain ⟨c', e, hc', he, rfl⟩ := ihz
        refine ⟨a * c' + b * e * c, a * e + b * c',
          add_mem (mul_mem ha hc') (mul_mem (mul_mem hb he) hc),
          add_mem (mul_mem ha he) (mul_mem hb hc'), ?_⟩
        linear_combination (b * e) * hss
  exact key x hxA

/-- Independence of `1, t` over `F₀` when `t ∉ F₀` (in `ℂ`). -/
theorem eq_zero_of_add_mul_eq_zero_of_not_mem {F0 : IntermediateField ℚ ℂ}
    {t A B : ℂ} (ht : t ∉ F0) (hA : A ∈ F0) (hB : B ∈ F0)
    (h : A + B * t = 0) : B = 0 ∧ A = 0 := by
  have hB0 : B = 0 := by
    by_contra hne
    have ht_eq : t = (-A) / B := by
      rw [eq_div_iff hne]
      linear_combination h
    exact ht (ht_eq.symm ▸ div_mem (neg_mem hA) hB)
  refine ⟨hB0, ?_⟩
  rw [hB0] at h
  simpa using h

/-- `2` is not a square in `ℚ`. -/
theorem not_isSquare_two_rat83 : ¬ IsSquare (2 : ℚ) := by
  have h := not_isSquare_intCast_rat_of_squarefree (d := (2 : ℤ))
    squarefree_two_int (by norm_num)
  simpa using h

/-- Coefficient extraction helper: `p² - q² = 1`, `2pq = 1` is
impossible in `ℚ` (else `2` would be a rational square). -/
theorem false_of_rat_sq_sub_sq_eq_one {p q : ℚ} (h1 : p ^ 2 - q ^ 2 = 1)
    (h2 : 2 * p * q = 1) : False := by
  apply not_isSquare_two_rat83
  refine ⟨p ^ 2 + q ^ 2, ?_⟩
  have e : (p ^ 2 + q ^ 2) * (p ^ 2 + q ^ 2) =
      (p ^ 2 - q ^ 2) ^ 2 + (2 * p * q) ^ 2 := by ring
  rw [e, h1, h2]
  norm_num

/-- No element of `ℚ(i)` squares to `1 + i`. -/
theorem false_of_sq_eq_one_add_I_of_mem_quadI {z : ℂ} (hz : z ∈ quadI)
    (hzz : z ^ 2 = 1 + Complex.I) : False := by
  obtain ⟨p, q, rfl⟩ := exists_rat_add_rat_mul_I_of_mem_quadI hz
  have hsq : (((p : ℂ) + (q : ℂ) * Complex.I)) ^ 2 =
      (((p ^ 2 - q ^ 2 : ℚ)) : ℂ) + (((2 * p * q : ℚ)) : ℂ) * Complex.I := by
    push_cast
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (q : ℂ) ^ 2 * hII
  have h0 : (((p ^ 2 - q ^ 2 - 1 : ℚ)) : ℂ) +
      (((2 * p * q - 1 : ℚ)) : ℂ) * Complex.I = 0 := by
    have h1 : (((p ^ 2 - q ^ 2 : ℚ)) : ℂ) + (((2 * p * q : ℚ)) : ℂ) * Complex.I =
        1 + Complex.I := by rw [← hsq]; exact hzz
    push_cast at h1 ⊢
    linear_combination h1
  obtain ⟨hreal, himag⟩ := rat_eq_zero_of_add_mul_I_eq_zero h0
  exact false_of_rat_sq_sub_sq_eq_one (p := p) (q := q) (by linarith) (by linarith)

/-- No element of `ℚ(i)` squares (times `1+i`) to `1-i`: the
case `a = 0` in the `√(1+i)` argument. -/
theorem false_of_sq_mul_one_add_I_eq_one_sub_I_of_mem_quadI {b : ℂ}
    (hb : b ∈ quadI) (hbb : b ^ 2 * (1 + Complex.I) = 1 - Complex.I) : False := by
  obtain ⟨p, q, rfl⟩ := exists_rat_add_rat_mul_I_of_mem_quadI hb
  have hexp : (((p : ℂ) + (q : ℂ) * Complex.I)) ^ 2 * (1 + Complex.I) =
      (((p ^ 2 - q ^ 2 - 2 * p * q : ℚ)) : ℂ) +
        (((p ^ 2 - q ^ 2 + 2 * p * q : ℚ)) : ℂ) * Complex.I := by
    push_cast
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((q : ℂ) ^ 2 + 2 * (p : ℂ) * (q : ℂ) + (q : ℂ) ^ 2 *
      Complex.I) * hII
  have h0 : (((p ^ 2 - q ^ 2 - 2 * p * q - 1 : ℚ)) : ℂ) +
      (((p ^ 2 - q ^ 2 + 2 * p * q + 1 : ℚ)) : ℂ) * Complex.I = 0 := by
    rw [hexp] at hbb
    push_cast at hbb ⊢
    linear_combination hbb
  obtain ⟨hreal, himag⟩ := rat_eq_zero_of_add_mul_I_eq_zero h0
  have hA : p ^ 2 - q ^ 2 - 2 * p * q = 1 := by linear_combination hreal
  have hB : p ^ 2 - q ^ 2 + 2 * p * q = -1 := by linear_combination himag
  have hpq : p ^ 2 = q ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpq with h | h
  · subst h
    nlinarith [hA, mul_self_nonneg p]
  · subst h
    apply not_isSquare_two_rat83
    refine ⟨2 * q, ?_⟩
    have hB2 : (2 * q) * (2 * q) = 2 := by linear_combination -2 * hB
    rw [hB2]

/-- No element of `ℚ(i)` squares to `1 - i` (the case `b = 0`). -/
theorem false_of_sq_eq_one_sub_I_of_mem_quadI {a : ℂ} (ha : a ∈ quadI)
    (haa : a ^ 2 = 1 - Complex.I) : False := by
  obtain ⟨p, q, rfl⟩ := exists_rat_add_rat_mul_I_of_mem_quadI ha
  have hsq : (((p : ℂ) + (q : ℂ) * Complex.I)) ^ 2 =
      (((p ^ 2 - q ^ 2 : ℚ)) : ℂ) + (((2 * p * q : ℚ)) : ℂ) * Complex.I := by
    push_cast
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (q : ℂ) ^ 2 * hII
  have h0 : (((p ^ 2 - q ^ 2 - 1 : ℚ)) : ℂ) +
      (((2 * p * q + 1 : ℚ)) : ℂ) * Complex.I = 0 := by
    have h1 : (((p ^ 2 - q ^ 2 : ℚ)) : ℂ) + (((2 * p * q : ℚ)) : ℂ) * Complex.I =
        1 - Complex.I := by rw [← hsq]; exact haa
    push_cast at h1 ⊢
    linear_combination h1
  obtain ⟨hreal, himag⟩ := rat_eq_zero_of_add_mul_I_eq_zero h0
  have h1 : p ^ 2 - q ^ 2 = 1 := by linarith
  have h2 : 2 * p * q = -1 := by linarith
  apply not_isSquare_two_rat83
  refine ⟨p ^ 2 + q ^ 2, ?_⟩
  have e : (p ^ 2 + q ^ 2) * (p ^ 2 + q ^ 2) =
      (p ^ 2 - q ^ 2) ^ 2 + (2 * p * q) ^ 2 := by ring
  rw [e, h1, h2]
  norm_num

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **`√(1+ι) ∉ ℚ(ζ_N)` for any `N`, any `ι` with `ι² = -1`.**
Conjugation (a Galois automorphism negating `i`) sends a
hypothetical square root `z` to `a + bz` over `ℚ(i)`;
independence of `1, z` over `ℚ(i)` and the coefficient
impossibilities above finish. -/
theorem not_exists_sq_eq_one_add_mem_cycloAdj {N : ℕ} (hN : N ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) {z ι : ℂ} (hz : z ∈ cycloAdj ζ)
    (hιmem : ι ∈ cycloAdj ζ) (hι : ι ^ 2 = -1) (hz2 : z ^ 2 = 1 + ι) : False := by
  classical
  have hIsq : (Complex.I) ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  have hιcases : ι = Complex.I ∨ ι = -Complex.I := by
    have h : ι ^ 2 = (Complex.I) ^ 2 := by rw [hι, hIsq]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h
  -- Reduce to `ι = Complex.I`.
  suffices key : ∀ z' : ℂ, z' ∈ cycloAdj ζ → z' ^ 2 = 1 + Complex.I → False by
    rcases hιcases with rfl | hιeq
    · exact key z hz hz2
    · -- ι = -I: conjugate by an automorphism negating `I`.
      have hImem : Complex.I ∈ cycloAdj ζ := by
        have h1 : Complex.I = -ι := by rw [hιeq]; simp
        rw [h1]
        exact neg_mem hιmem
      haveI : NeZero N := ⟨hN⟩
      haveI : IsCyclotomicExtension {N} ℚ ↥(cycloAdj ζ) :=
        (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
          N ℚ ℂ (cycloAdj ζ) hζ).mpr rfl
      obtain ⟨σ, hσ⟩ := exists_gal_neg_of_sq_eq_mem_cycloAdj hN hζ
        squarefree_neg_one_int (by norm_num) hImem (by
          rw [hIsq]; simp)
      have hzsub : (⟨z, hz⟩ : ↥(cycloAdj ζ)) ^ 2 =
          1 + ⟨ι, hιmem⟩ := by
        apply Subtype.ext
        simp only [IntermediateField.coe_pow, IntermediateField.coe_add,
          IntermediateField.coe_one]
        exact hz2
      have hιsub : (⟨ι, hιmem⟩ : ↥(cycloAdj ζ)) = -⟨Complex.I, hImem⟩ := by
        apply Subtype.ext
        simp only [IntermediateField.coe_neg]
        rw [hιeq]
      have hσz2sub : (σ ⟨z, hz⟩) ^ 2 = 1 + ⟨Complex.I, hImem⟩ := by
        calc (σ ⟨z, hz⟩) ^ 2 = σ ((⟨z, hz⟩ : ↥(cycloAdj ζ)) ^ 2) :=
              (map_pow σ _ 2).symm
          _ = σ (1 + ⟨ι, hιmem⟩) := by rw [hzsub]
          _ = 1 + σ ⟨ι, hιmem⟩ := by rw [map_add, map_one]
          _ = 1 + ⟨Complex.I, hImem⟩ := by
              rw [hιsub, map_neg, hσ, neg_neg]
      apply key ((σ ⟨z, hz⟩ : ↥(cycloAdj ζ)) : ℂ) (σ ⟨z, hz⟩).2
      have h2 := congrArg (fun w : ↥(cycloAdj ζ) => ((w : ℂ))) hσz2sub
      simpa using h2
  -- Main case: `z² = 1 + I`.
  intro z hz hz2
  have hImem : Complex.I ∈ cycloAdj ζ := by
    have h1 : Complex.I = z ^ 2 - 1 := by linear_combination -hz2
    rw [h1]
    exact sub_mem (pow_mem hz 2) (one_mem _)
  haveI : NeZero N := ⟨hN⟩
  haveI : IsCyclotomicExtension {N} ℚ ↥(cycloAdj ζ) :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
      N ℚ ℂ (cycloAdj ζ) hζ).mpr rfl
  haveI : IsAbelianGalois ℚ ↥(cycloAdj ζ) :=
    IsCyclotomicExtension.isAbelianGalois {N} ℚ _
  obtain ⟨σ, hσ⟩ := exists_gal_neg_of_sq_eq_mem_cycloAdj hN hζ
    squarefree_neg_one_int (by norm_num) hImem (by rw [hIsq]; simp)
  have hzsub : (⟨z, hz⟩ : ↥(cycloAdj ζ)) ^ 2 =
      1 + ⟨Complex.I, hImem⟩ := by
    apply Subtype.ext
    simp only [IntermediateField.coe_pow, IntermediateField.coe_add,
      IntermediateField.coe_one]
    exact hz2
  have hσz2sub : (σ ⟨z, hz⟩) ^ 2 = 1 - ⟨Complex.I, hImem⟩ := by
    calc (σ ⟨z, hz⟩) ^ 2 = σ ((⟨z, hz⟩ : ↥(cycloAdj ζ)) ^ 2) :=
          (map_pow σ _ 2).symm
      _ = σ (1 + ⟨Complex.I, hImem⟩) := by rw [hzsub]
      _ = 1 + σ ⟨Complex.I, hImem⟩ := by rw [map_add, map_one]
      _ = 1 - ⟨Complex.I, hImem⟩ := by rw [hσ, sub_eq_add_neg]
  have hσz2 : ((σ ⟨z, hz⟩ : ↥(cycloAdj ζ)) : ℂ) ^ 2 = 1 - Complex.I := by
    have h2 := congrArg (fun w : ↥(cycloAdj ζ) => ((w : ℂ))) hσz2sub
    simpa using h2
  -- `σz ∈ ℚ⟮z⟯ ⊆ ℂ` by normality of `ℚ⟮z⟯`.
  set KFC := IntermediateField.adjoin ℚ ({⟨z, hz⟩} : Set ↥(cycloAdj ζ)) with hKFCdef
  have hmapσ : KFC.map (σ : ↥(cycloAdj ζ) →ₐ[ℚ] ↥(cycloAdj ζ)) = KFC :=
    (IntermediateField.normal_iff_forall_map_eq'.mp inferInstance) σ
  have hzFCmem : σ ⟨z, hz⟩ ∈ KFC := by
    rw [← hmapσ, IntermediateField.mem_map]
    exact ⟨⟨z, hz⟩, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _), rfl⟩
  have hσzC : ((σ ⟨z, hz⟩ : ↥(cycloAdj ζ)) : ℂ) ∈
      IntermediateField.adjoin ℚ {z} :=
    coe_mem_adjoin_of_mem_adjoin_cycloAdj hz hzFCmem
  have hImemAdj : Complex.I ∈ IntermediateField.adjoin ℚ {z} := by
    have h1 : Complex.I = z ^ 2 - 1 := by linear_combination -hz2
    rw [h1]
    exact sub_mem (pow_mem (IntermediateField.subset_adjoin ℚ _
      (Set.mem_singleton z)) 2) (one_mem _)
  have hquadle : quadI ≤ IntermediateField.adjoin ℚ {z} := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hImemAdj
  have hσzAdjI : ((σ ⟨z, hz⟩ : ↥(cycloAdj ζ)) : ℂ) ∈
      IntermediateField.adjoin quadI {z} := by
    have hmem : ((σ ⟨z, hz⟩ : ↥(cycloAdj ζ)) : ℂ) ∈
        (IntermediateField.adjoin quadI {z}).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (fun x hx => by
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact (IntermediateField.mem_restrictScalars ℚ).mpr
          (IntermediateField.subset_adjoin quadI _ (Set.mem_singleton z))) hσzC
    rwa [IntermediateField.mem_restrictScalars] at hmem
  have hImemQ : Complex.I ∈ quadI :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  have hc1IQ : (1 + Complex.I) ∈ quadI := add_mem (one_mem _) hImemQ
  obtain ⟨a, b, ha, hb, hrep⟩ :=
    exists_add_mul_of_mem_adjoin_of_sq_mem (F0 := quadI) hc1IQ hz2 hσzAdjI
  have h1 : (a + b * z) ^ 2 = 1 - Complex.I := by
    rw [← hrep]; exact hσz2
  have hexp : (a + b * z) ^ 2 =
      (a ^ 2 + b ^ 2 * (1 + Complex.I)) + (2 * a * b) * z := by
    have hss : z * z = 1 + Complex.I := by rw [← pow_two]; exact hz2
    linear_combination (b * b) * hss
  have hAmem : (a ^ 2 + b ^ 2 * (1 + Complex.I) - (1 - Complex.I)) ∈ quadI :=
    sub_mem (add_mem (pow_mem ha 2) (mul_mem (pow_mem hb 2) hc1IQ))
      (sub_mem (one_mem _) hImemQ)
  have h2mem : (2 : ℂ) ∈ quadI := by
    have h : ((2 : ℤ) : ℂ) ∈ quadI := IntermediateField.intCast_mem _ _
    simpa using h
  have hBmem : (2 * a * b) ∈ quadI := mul_mem (mul_mem h2mem ha) hb
  have hsum : (a ^ 2 + b ^ 2 * (1 + Complex.I) - (1 - Complex.I)) +
      (2 * a * b) * z = 0 := by
    linear_combination h1 - hexp
  have hznotI : z ∉ quadI :=
    fun h => false_of_sq_eq_one_add_I_of_mem_quadI h hz2
  obtain ⟨hB0, hA0⟩ := eq_zero_of_add_mul_eq_zero_of_not_mem hznotI hAmem hBmem hsum
  have hab : a = 0 ∨ b = 0 := by
    rcases mul_eq_zero.mp hB0 with h2a | hb0
    · rcases mul_eq_zero.mp h2a with h2 | ha0
      · norm_num at h2
      · exact Or.inl ha0
    · exact Or.inr hb0
  have hAeq : a ^ 2 + b ^ 2 * (1 + Complex.I) = 1 - Complex.I :=
    sub_eq_zero.mp hA0
  rcases hab with rfl | rfl
  · simp at hAeq
    exact false_of_sq_mul_one_add_I_eq_one_sub_I_of_mem_quadI hb hAeq
  · simp at hAeq
    exact false_of_sq_eq_one_sub_I_of_mem_quadI ha hAeq

/-- **`√(1+ι) ∉ Fcyc`** (transport of the cyclotomic lemma). -/
theorem not_exists_sq_eq_one_add_mem_fcyc83 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k0 : ℤ} {z ι : Fcyc m n k0} (hι : ι ^ 2 = -1) (hz : z ^ 2 = 1 + ι) : False := by
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hzC : (((z : KMN m n k0) : ℂ)) ^ 2 =
      1 + (((ι : KMN m n k0) : ℂ)) := by
    have h := congrArg (fun w : Fcyc m n k0 => (((w : KMN m n k0) : ℂ))) hz
    simpa using h
  have hιC : (((ι : KMN m n k0) : ℂ)) ^ 2 = -1 := by
    have h := congrArg (fun w : Fcyc m n k0 => (((w : KMN m n k0) : ℂ))) hι
    simpa using h
  exact not_exists_sq_eq_one_add_mem_cycloAdj (by omega : 2 * Nat.lcm m n ≠ 0)
    (zetaC_prim hl_ne) (coe_mem_cycloAdj_zetaC_of_mem_fcyc z.2)
    (coe_mem_cycloAdj_zetaC_of_mem_fcyc ι.2) hιC hzC

/-! ## Stage 5a: helpers for the eighth-power argument -/

theorem sqfRat_sq {a : ℚ} (ha : a ≠ 0) : sqfRat (a ^ 2) = 1 :=
  (eq_sqfRat_of_decomp (pow_ne_zero 2 ha) squarefree_one ha (by simp)).symm

/-- If `p² = c·I` with `p ∈ ℚ(i)`, `c ∈ ℚˣ`, then `2a² = |c|`
for some `a ∈ ℚˣ` (the real part of `p`). -/
theorem exists_two_mul_sq_eq_abs_of_sq_eq_rat_mul_I {p : ℂ} (hp : p ∈ quadI)
    {c : ℚ} (hc : c ≠ 0) (h : p ^ 2 = (c : ℂ) * Complex.I) :
    ∃ a : ℚ, a ≠ 0 ∧ 2 * a ^ 2 = |c| := by
  obtain ⟨a, b, rfl⟩ := exists_rat_add_rat_mul_I_of_mem_quadI hp
  have hsq : (((a : ℂ) + (b : ℂ) * Complex.I)) ^ 2 =
      (((a ^ 2 - b ^ 2 : ℚ)) : ℂ) + (((2 * a * b : ℚ)) : ℂ) * Complex.I := by
    push_cast
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (b : ℂ) ^ 2 * hII
  rw [hsq] at h
  have h0 : (((a ^ 2 - b ^ 2 : ℚ)) : ℂ) +
      (((2 * a * b - c : ℚ)) : ℂ) * Complex.I = 0 := by
    push_cast at h ⊢
    linear_combination h
  obtain ⟨hreal, himag⟩ := rat_eq_zero_of_add_mul_I_eq_zero h0
  have hc1 : a ^ 2 = b ^ 2 := by linarith
  have hc2 : 2 * a * b = c := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc1 with hab | hab
  · subst hab
    have ha0 : a ≠ 0 := by
      intro ha0
      apply hc
      rw [ha0] at hc2
      simpa using hc2.symm
    refine ⟨a, ha0, ?_⟩
    have hc0 : 0 ≤ c := by nlinarith [sq_nonneg a]
    rw [abs_of_nonneg hc0, pow_two]
    linarith
  · subst hab
    have hb0 : b ≠ 0 := by
      intro hb0
      apply hc
      rw [hb0] at hc2
      simpa using hc2.symm
    refine ⟨b, hb0, ?_⟩
    have hc0 : c ≤ 0 := by nlinarith [sq_nonneg b]
    rw [abs_of_nonpos hc0, pow_two]
    linarith

/-- `sqfInt (16d) = 1` with `d` squarefree forces `d = 1`. -/
theorem natAbs_eq_one_of_sqfInt_sixteen_mul_eq_one {d : ℕ} (hd : Squarefree d)
    (h : sqfInt ((16 * d : ℕ) : ℤ) = 1) : d = 1 := by
  have hd0 : d ≠ 0 := by
    intro hd0
    subst hd0
    have h2 := hd 2 (by norm_num)
    rw [Nat.isUnit_iff] at h2
    norm_num at h2
  have e : ((16 * d : ℕ) : ℤ) = ((d : ℤ)) * (4 : ℤ) ^ 2 := by
    push_cast
    ring
  rw [e, sqfInt_mul_sq (by norm_num : (4 : ℤ) ≠ 0)] at h
  have hself : sqfInt ((d : ℤ)) = (d : ℤ) :=
    sqfInt_eq_self_of_natAbs_squarefree (by exact_mod_cast hd0) (by simpa using hd)
  rw [hself] at h
  exact_mod_cast h

/-- `sqfInt (8d) = 1` with `d` squarefree nonzero forces `d = 2`. -/
theorem natAbs_eq_two_of_sqfInt_eight_mul_eq_one {d : ℕ} (hd : Squarefree d)
    (hd0 : d ≠ 0) (h : sqfInt ((8 * d : ℕ) : ℤ) = 1) : d = 2 := by
  have e8 : ((8 * d : ℕ) : ℤ) = (2 * ((d : ℤ))) * (2 : ℤ) ^ 2 := by
    push_cast
    ring
  rw [e8, sqfInt_mul_sq (by norm_num : (2 : ℤ) ≠ 0)] at h
  have hdZ : ((d : ℤ)) ≠ 0 := by exact_mod_cast hd0
  rcases Nat.even_or_odd d with hd_even | hd_odd
  · obtain ⟨m, hm⟩ := hd_even
    have hdm : d = 2 * m := by omega
    have hm0 : m ≠ 0 := by omega
    have hmsqf : Squarefree m := fun x hx => hd x (dvd_trans hx ⟨2, by omega⟩)
    have e2 : (2 * ((d : ℤ))) = ((m : ℤ)) * (2 : ℤ) ^ 2 := by
      have hcast : ((d : ℤ)) = 2 * ((m : ℤ)) := by exact_mod_cast hdm
      rw [hcast]
      ring
    rw [e2, sqfInt_mul_sq (by norm_num : (2 : ℤ) ≠ 0)] at h
    have hself : sqfInt ((m : ℤ)) = (m : ℤ) :=
      sqfInt_eq_self_of_natAbs_squarefree (by exact_mod_cast hm0) (by simpa using hmsqf)
    rw [hself] at h
    have hm1 : m = 1 := by exact_mod_cast h
    omega
  · -- Odd case: `2d` squarefree, so `sqfInt (2d) = 2d = 1`, impossible.
    have h2dsqf : Squarefree (2 * d) := by
      rw [Nat.squarefree_iff_factorization_le_one (mul_ne_zero (by norm_num) hd0)]
      intro p
      rw [Nat.factorization_mul (by norm_num) hd0]
      simp only [Finsupp.add_apply]
      have hdle : d.factorization p ≤ 1 :=
        (Nat.squarefree_iff_factorization_le_one hd0).mp hd p
      by_cases hp2 : p = 2
      · subst hp2
        have h21 : (2 : ℕ).factorization 2 = 1 := by
          rw [Nat.Prime.factorization Nat.prime_two]
          simp
        have hd2 : d.factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (by
            obtain ⟨k, hk⟩ := hd_odd
            omega)
        omega
      · have h20 : (2 : ℕ).factorization p = 0 := by
          rw [Nat.Prime.factorization Nat.prime_two]
          simp [Finsupp.single_apply, hp2]
        omega
    have hself : sqfInt (2 * ((d : ℤ))) = 2 * ((d : ℤ)) := by
      apply sqfInt_eq_self_of_natAbs_squarefree
      · exact mul_ne_zero (by norm_num) hdZ
      · have e : (2 * ((d : ℤ))).natAbs = 2 * d := by simp [Int.natAbs_mul]
        rw [e]
        exact h2dsqf
    rw [hself] at h
    have hdpos : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
    omega

/-- `|disc(d)| ∣ 8` with `d` squarefree (in `ℕ`) forces `d ∈ {1,2}`. -/
theorem natAbs_eq_one_or_two_of_quadDisc_dvd_eight {d : ℕ} (hd : Squarefree d)
    (h : (quadDisc ((d : ℤ))).natAbs ∣ 8) : d = 1 ∨ d = 2 := by
  have hdvd8 : d ∣ 8 := by
    by_cases hmod : ((d : ℤ)) % 4 = 1
    · rw [quadDisc_eq_self_of_mod_four_eq_one hmod] at h
      simpa using h
    · rw [quadDisc_eq_four_mul_of_mod_four_ne_one hmod] at h
      have h4d : (4 * ((d : ℤ))).natAbs = 4 * d := by
        simp [Int.natAbs_mul]
      rw [h4d] at h
      exact dvd_trans (dvd_mul_left d 4) h
  obtain ⟨i, hi, hd8⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show d ∣ 2 ^ 3 by
    simpa using hdvd8)
  interval_cases i
  · exact Or.inl (by simpa using hd8)
  · exact Or.inr (by simpa using hd8)
  · exfalso
    have h2 := hd 2 (by rw [hd8]; norm_num)
    rw [Nat.isUnit_iff] at h2
    norm_num at h2
  · exfalso
    have h2 := hd 2 (by rw [hd8]; norm_num)
    rw [Nat.isUnit_iff] at h2
    norm_num at h2

/-- No element of `ℚ(i)` squares to `±i`. -/
theorem false_of_sq_eq_pm_I_of_mem_quadI {z : ℂ} (hz : z ∈ quadI)
    (h : z ^ 2 = Complex.I ∨ z ^ 2 = -Complex.I) : False := by
  obtain ⟨p, q, rfl⟩ := exists_rat_add_rat_mul_I_of_mem_quadI hz
  have hsq : (((p : ℂ) + (q : ℂ) * Complex.I)) ^ 2 =
      (((p ^ 2 - q ^ 2 : ℚ)) : ℂ) + (((2 * p * q : ℚ)) : ℂ) * Complex.I := by
    push_cast
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (q : ℂ) ^ 2 * hII
  have hI1 : (Complex.I : ℂ) ≠ 1 := by
    intro hI
    have := congrArg Complex.im hI
    simp at this
  have hmI1 : (-Complex.I : ℂ) ≠ 1 := by
    intro hI
    have := congrArg Complex.im hI
    simp at this
  rcases h with h | h
  · rw [hsq] at h
    have h0 : (((p ^ 2 - q ^ 2 : ℚ)) : ℂ) +
        (((2 * p * q - 1 : ℚ)) : ℂ) * Complex.I = 0 := by
      push_cast at h ⊢
      linear_combination h
    obtain ⟨hreal, himag⟩ := rat_eq_zero_of_add_mul_I_eq_zero h0
    have hc1 : p ^ 2 = q ^ 2 := by linarith
    have hc2 : 2 * p * q = 1 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc1 with hab | hab
    · subst hab
      apply not_isSquare_two_rat83
      exact ⟨2 * p, by linear_combination -2 * hc2⟩
    · subst hab
      nlinarith [sq_nonneg q]
  · rw [hsq] at h
    have h0 : (((p ^ 2 - q ^ 2 : ℚ)) : ℂ) +
        (((2 * p * q + 1 : ℚ)) : ℂ) * Complex.I = 0 := by
      push_cast at h ⊢
      linear_combination h
    obtain ⟨hreal, himag⟩ := rat_eq_zero_of_add_mul_I_eq_zero h0
    have hc1 : p ^ 2 = q ^ 2 := by linarith
    have hc2 : 2 * p * q = -1 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc1 with hab | hab
    · subst hab
      nlinarith [sq_nonneg p]
    · subst hab
      apply not_isSquare_two_rat83
      exact ⟨2 * q, by linear_combination 2 * hc2⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Linear independence of `{1, ρ, ρ², ρ³}` over `ℚ`** when
`ρ² = ±i`. -/
theorem linearIndependent_pow_three_of_sq_eq_pm_I {ρ : ℂ}
    (hρ : ρ ^ 2 = Complex.I ∨ ρ ^ 2 = -Complex.I) :
    LinearIndependent ℚ ![1, ρ, ρ ^ 2, ρ ^ 3] := by
  have hImemQ : Complex.I ∈ quadI :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  have hρ2mem : ρ ^ 2 ∈ quadI := by
    rcases hρ with h | h
    · rw [h]; exact hImemQ
    · rw [h]; exact neg_mem hImemQ
  have hρnot : ρ ∉ quadI := fun h => false_of_sq_eq_pm_I_of_mem_quadI h hρ
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three] at hg
  have hg2 : ((g 0 : ℚ) : ℂ) + ((g 1 : ℚ) : ℂ) * ρ + ((g 2 : ℚ) : ℂ) * ρ ^ 2 +
      ((g 3 : ℚ) : ℂ) * ρ ^ 3 = 0 := by
    have h := hg
    have hmap : ∀ r : ℚ, algebraMap ℚ ℂ r = (r : ℂ) := fun r => by simp
    simp only [Algebra.smul_def, hmap] at h
    linear_combination h
  have hPmem : ((g 0 : ℚ) : ℂ) + ((g 2 : ℚ) : ℂ) * ρ ^ 2 ∈ quadI :=
    add_mem (by simpa using IntermediateField.algebraMap_mem quadI (g 0))
      (mul_mem (by simpa using IntermediateField.algebraMap_mem quadI (g 2)) hρ2mem)
  have hQmem : ((g 1 : ℚ) : ℂ) + ((g 3 : ℚ) : ℂ) * ρ ^ 2 ∈ quadI :=
    add_mem (by simpa using IntermediateField.algebraMap_mem quadI (g 1))
      (mul_mem (by simpa using IntermediateField.algebraMap_mem quadI (g 3)) hρ2mem)
  have hgroup : (((g 0 : ℚ) : ℂ) + ((g 2 : ℚ) : ℂ) * ρ ^ 2) +
      (((g 1 : ℚ) : ℂ) + ((g 3 : ℚ) : ℂ) * ρ ^ 2) * ρ = 0 := by
    linear_combination hg2
  obtain ⟨hQ0, hP0⟩ := eq_zero_of_add_mul_eq_zero_of_not_mem hρnot hPmem hQmem hgroup
  have hcoeff : ∀ {u v : ℚ}, ((u : ℚ) : ℂ) + ((v : ℚ) : ℂ) * ρ ^ 2 = 0 → u = 0 ∧ v = 0 := by
    intro u v huv
    rcases hρ with hρ2 | hρ2
    · rw [hρ2] at huv
      have h0 : ((u : ℚ) : ℂ) + ((v : ℚ) : ℂ) * Complex.I = 0 := huv
      exact rat_eq_zero_of_add_mul_I_eq_zero h0
    · rw [hρ2] at huv
      have h0 : ((u : ℚ) : ℂ) + (((-v : ℚ)) : ℂ) * Complex.I = 0 := by
        push_cast at huv ⊢
        linear_combination huv
      have h := rat_eq_zero_of_add_mul_I_eq_zero h0
      exact ⟨h.1, by simpa using h.2⟩
  obtain ⟨hg0, hg2'⟩ := hcoeff hP0
  obtain ⟨hg1, hg3⟩ := hcoeff hQ0
  fin_cases i <;> simp_all

/-- Finrank lower bound from a linearly independent family in `ℂ`. -/
theorem finrank_ge_of_linearIndependent_mem {K : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ K] {ι : Type*} [Fintype ι] {v : ι → ℂ}
    (hv : LinearIndependent ℚ v) (hmem : ∀ i, v i ∈ K) :
    Fintype.card ι ≤ Module.finrank ℚ K := by
  have hvK : LinearIndependent ℚ (fun i => (⟨v i, hmem i⟩ : ↥K)) :=
    LinearIndependent.of_comp K.val.toLinearMap hv
  exact hvK.fintype_card_le_finrank

/-- **`ρ` with `ρ² = ±i` is a primitive 8th root of unity.** -/
theorem isPrimitiveRoot_of_sq_eq_pm_I {ρ : ℂ}
    (hρ : ρ ^ 2 = Complex.I ∨ ρ ^ 2 = -Complex.I) : IsPrimitiveRoot ρ 8 := by
  have hI1 : (Complex.I : ℂ) ≠ 1 := by
    intro hI
    have := congrArg Complex.im hI
    simp at this
  have hmI1 : (-Complex.I : ℂ) ≠ 1 := by
    intro hI
    have := congrArg Complex.im hI
    simp at this
  have hρ4 : ρ ^ 4 = -1 := by
    have e : ρ ^ 4 = (ρ ^ 2) ^ 2 := by rw [← pow_mul]
    rw [e]
    rcases hρ with h | h <;> rw [h]
    · rw [pow_two, Complex.I_mul_I]
    · rw [pow_two]
      simp [Complex.I_mul_I]
  have hρ8 : ρ ^ 8 = 1 := by
    have e : ρ ^ 8 = (ρ ^ 4) ^ 2 := by rw [← pow_mul]
    rw [e, hρ4]
    norm_num
  have hρ2ne : ρ ^ 2 ≠ 1 := by
    rcases hρ with h | h
    · rw [h]; exact hI1
    · rw [h]; exact hmI1
  have hρ6ne : ρ ^ 6 ≠ 1 := by
    have e : ρ ^ 6 = (ρ ^ 2) ^ 3 := by rw [← pow_mul]
    rw [e]
    rcases hρ with h | h <;> rw [h]
    · intro hcon
      apply hmI1
      have h3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
        rw [pow_succ, pow_two, Complex.I_mul_I]
        simp
      rw [h3] at hcon
      exact hcon
    · intro hcon
      apply hI1
      have h3 : (-Complex.I : ℂ) ^ 3 = Complex.I := by
        rw [pow_succ, pow_two]
        simp [Complex.I_mul_I]
      rw [h3] at hcon
      exact hcon
  refine ⟨hρ8, ?_⟩
  intro l hl
  have e : l = 8 * (l / 8) + l % 8 := by omega
  rw [e, pow_add, pow_mul, hρ8, one_pow, one_mul] at hl
  have hlt : l % 8 < 8 := Nat.mod_lt l (by norm_num)
  have hmod0 : l % 8 = 0 := by
    by_contra hne
    interval_cases h : l % 8
    · exact hne rfl
    · -- ρ = 1
      rw [pow_one] at hl
      apply hρ2ne
      rw [hl]
      norm_num
    · exact hρ2ne hl
    · -- ρ³ = 1 ⇒ ρ = -1 ⇒ ρ² = 1
      have e4 : ρ ^ 4 = ρ := by
        have e' : ρ ^ 4 = ρ ^ 3 * ρ := by rw [pow_succ]
        rw [e', hl, one_mul]
      rw [hρ4] at e4
      apply hρ2ne
      rw [← e4]
      norm_num
    · rw [hρ4] at hl
      norm_num at hl
    · -- ρ⁵ = 1 ⇒ ρ = -1
      have e5 : ρ ^ 5 = ρ ^ 4 * ρ := by rw [pow_succ]
      rw [hρ4] at e5
      rw [e5] at hl
      have hρeq : ρ = -1 := by linear_combination -hl
      apply hρ2ne
      rw [hρeq]
      norm_num
    · exact hρ6ne hl
    · -- ρ⁷ = 1 ⇒ ρ³ = -1 ⇒ ρ⁶ = 1
      have e7 : ρ ^ 7 = ρ ^ 4 * ρ ^ 3 := by
        rw [show (7 : ℕ) = 4 + 3 from rfl, pow_add]
      rw [e7, hρ4] at hl
      have hρ3 : ρ ^ 3 = -1 := by linear_combination -hl
      have e6 : ρ ^ 6 = (ρ ^ 3) ^ 2 := by rw [← pow_mul]
      rw [e6, hρ3] at hρ6ne
      exact hρ6ne (by norm_num)
  omega

/-- `adjoin ℚ {ρ} = ℚ(ζ₈)` for `ρ` a primitive 8th root. -/
theorem adjoin_prim8_eq {ρ : ℂ} (hρ : IsPrimitiveRoot ρ 8) :
    IntermediateField.adjoin ℚ {ρ} = cycloAdj (zetaC 4) := by
  have hζ : IsPrimitiveRoot (zetaC 4) 8 := zetaC_prim (by norm_num)
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one hρ.pow_eq_one
    rw [← hk]
    exact pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) k
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    obtain ⟨k, -, hk⟩ := hρ.eq_pow_of_pow_eq_one hζ.pow_eq_one
    rw [← hk]
    exact pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) k

/-- **(T-sq) membership in `ℚ(ζ₈)`:** an element squaring to
`(|d| : ℂ)` in `adjoin ℚ {ρ}` forces `d.natAbs ∈ {1, 2}`. -/
theorem natAbs_eq_one_or_two_of_mem_adjoin_prim8 {ρ : ℂ} (hρ : IsPrimitiveRoot ρ 8)
    {d : ℤ} (hd0 : d ≠ 0) (hd : Squarefree d.natAbs) {y : ℂ}
    (hy : y ∈ IntermediateField.adjoin ℚ {ρ}) (hy2 : y ^ 2 = ((d.natAbs : ℤ) : ℂ)) :
    d.natAbs = 1 ∨ d.natAbs = 2 := by
  have hlcm : Nat.lcm 4 4 = 4 := by decide
  have hymem : y ∈ cycloAdj (zetaC 4) := by
    rw [← adjoin_prim8_eq hρ]
    exact hy
  have hdisc : (quadDisc ((d.natAbs : ℤ))).natAbs ∣ 8 := by
    have h := (exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond
      (m := 4) (n := 4) (k := (0 : ℤ)) (by norm_num) (by norm_num)
      (a := (d.natAbs : ℤ)) (by exact_mod_cast Int.natAbs_ne_zero.mpr hd0))
    have hsq : sqfInt ((d.natAbs : ℤ)) = (d.natAbs : ℤ) := by
      apply sqfInt_eq_self_of_natAbs_squarefree
      · exact_mod_cast Int.natAbs_ne_zero.mpr hd0
      · rw [Int.natAbs_natCast]
        exact hd
    rw [hsq] at h
    have hex : ∃ x : Fcyc 4 4 (0 : ℤ), x ^ 2 =
        algebraMap ℚ (Fcyc 4 4 (0 : ℤ)) (((d.natAbs : ℤ)) : ℚ) := by
      rw [exists_sq_fcyc_iff_mem_cycloAdj]
      refine ⟨y, ?_, hy2⟩
      rw [hlcm]
      exact hymem
    have h2 := h.mp hex
    rw [hlcm] at h2
    exact h2
  exact natAbs_eq_one_or_two_of_quadDisc_dvd_eight hd hdisc

/-- Converse: `|d| ∈ {1,2}` gives an element of `adjoin ℚ {ρ}`
squaring to `|d|`, hence every such square root lies there. -/
theorem mem_adjoin_prim8_of_natAbs_eq_one_or_two {ρ : ℂ} (hρ : IsPrimitiveRoot ρ 8)
    {d : ℕ} (hd : d = 1 ∨ d = 2) {y : ℂ} (hy2 : y ^ 2 = (((d : ℤ)) : ℂ)) :
    y ∈ IntermediateField.adjoin ℚ {ρ} := by
  have hlcm : Nat.lcm 4 4 = 4 := by decide
  have hdisc : (quadDisc (sqfInt ((d : ℤ)))).natAbs ∣ 8 := by
    have hsq : sqfInt ((d : ℤ)) = (d : ℤ) := by
      apply sqfInt_eq_self_of_natAbs_squarefree
      · rcases hd with rfl | rfl <;> norm_num
      · simp only [Int.natAbs_natCast]
        rcases hd with rfl | rfl
        · exact squarefree_one
        · exact (Nat.prime_iff.mp Nat.prime_two).squarefree
    rw [hsq]
    rcases hd with rfl | rfl
    · simp only [Nat.cast_one, quadDisc_one]
      norm_num
    · simp only [Nat.cast_ofNat, quadDisc_two]
      norm_num
  have hex : ∃ x : Fcyc 4 4 (0 : ℤ), x ^ 2 =
      algebraMap ℚ (Fcyc 4 4 (0 : ℤ)) (((d : ℤ)) : ℚ) := by
    rw [exists_sq_fcyc_iff_natAbs_quadDisc_sqfInt_dvd_uncond (by norm_num)
      (by norm_num) (a := (d : ℤ)) (by
        rcases hd with rfl | rfl <;> norm_num)]
    rw [hlcm]
    exact hdisc
  rw [exists_sq_fcyc_iff_mem_cycloAdj] at hex
  obtain ⟨y', hy'mem, hy'2⟩ := hex
  rw [hlcm] at hy'mem
  have hy'memadj : y' ∈ IntermediateField.adjoin ℚ {ρ} := by
    rw [adjoin_prim8_eq hρ]
    exact hy'mem
  have hyy' : y = y' ∨ y = -y' :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hy2, hy'2])
  rw [adjoin_prim8_eq hρ] at hy'memadj ⊢
  rcases hyy' with rfl | rfl
  · exact hy'memadj
  · exact neg_mem hy'memadj

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Eight linearly independent elements:** if `t ∉ ℚ⟮ρ⟯`
(`ρ² = ±i`), then `{1,ρ,ρ²,ρ³,t,ρt,ρ²t,ρ³t}` is linearly
independent over `ℚ` in `ℂ`, so any finite-dimensional
intermediate field containing `ρ, t` has finrank `≥ 8`. -/
theorem eight_le_finrank_of_mem {ρ t : ℂ}
    (hρ : ρ ^ 2 = Complex.I ∨ ρ ^ 2 = -Complex.I)
    (ht : t ∉ IntermediateField.adjoin ℚ {ρ})
    {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    (hρK : ρ ∈ K) (htK : t ∈ K) : 8 ≤ Module.finrank ℚ K := by
  classical
  have hImemQ : Complex.I ∈ quadI :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  have hρ2mem : ρ ^ 2 ∈ quadI := by
    rcases hρ with h | h
    · rw [h]; exact hImemQ
    · rw [h]; exact neg_mem hImemQ
  have hρnot : ρ ∉ quadI := fun h => false_of_sq_eq_pm_I_of_mem_quadI h hρ
  have hv : LinearIndependent ℚ ![1, ρ, ρ ^ 2, ρ ^ 3, t, ρ * t, ρ ^ 2 * t, ρ ^ 3 * t] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp only [Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_zero'] at hg
    have hv5 : ![1, ρ, ρ ^ 2, ρ ^ 3, t, ρ * t, ρ ^ 2 * t, ρ ^ 3 * t] (5 : Fin 8) =
        ρ * t := rfl
    have hv6 : ![1, ρ, ρ ^ 2, ρ ^ 3, t, ρ * t, ρ ^ 2 * t, ρ ^ 3 * t] (6 : Fin 8) =
        ρ ^ 2 * t := rfl
    have hv7 : ![1, ρ, ρ ^ 2, ρ ^ 3, t, ρ * t, ρ ^ 2 * t, ρ ^ 3 * t] (7 : Fin 8) =
        ρ ^ 3 * t := rfl
    rw [hv5, hv6, hv7] at hg
    have hmap : ∀ r : ℚ, algebraMap ℚ ℂ r = (r : ℂ) := fun r => by simp
    have hg2 : ((g 0 : ℚ) : ℂ) + ((g 1 : ℚ) : ℂ) * ρ + ((g 2 : ℚ) : ℂ) * ρ ^ 2 +
        ((g 3 : ℚ) : ℂ) * ρ ^ 3 + ((g 4 : ℚ) : ℂ) * t + ((g 5 : ℚ) : ℂ) * (ρ * t) +
        ((g 6 : ℚ) : ℂ) * (ρ ^ 2 * t) + ((g 7 : ℚ) : ℂ) * (ρ ^ 3 * t) = 0 := by
      have h := hg
      simp only [Algebra.smul_def, hmap] at h
      linear_combination h
    have hρmem : ρ ∈ IntermediateField.adjoin ℚ {ρ} :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    have hcastmem : ∀ q : ℚ, ((q : ℚ) : ℂ) ∈ IntermediateField.adjoin ℚ {ρ} :=
      fun q => by simpa using IntermediateField.algebraMap_mem _ q
    have hAmem : (((g 0 : ℚ) : ℂ) + ((g 2 : ℚ) : ℂ) * ρ ^ 2) +
        (((g 1 : ℚ) : ℂ) + ((g 3 : ℚ) : ℂ) * ρ ^ 2) * ρ ∈
        IntermediateField.adjoin ℚ {ρ} :=
      add_mem (add_mem (hcastmem _) (mul_mem (hcastmem _) (pow_mem hρmem 2)))
        (mul_mem (add_mem (hcastmem _) (mul_mem (hcastmem _) (pow_mem hρmem 2))) hρmem)
    have hBmem : (((g 4 : ℚ) : ℂ) + ((g 6 : ℚ) : ℂ) * ρ ^ 2) +
        (((g 5 : ℚ) : ℂ) + ((g 7 : ℚ) : ℂ) * ρ ^ 2) * ρ ∈
        IntermediateField.adjoin ℚ {ρ} :=
      add_mem (add_mem (hcastmem _) (mul_mem (hcastmem _) (pow_mem hρmem 2)))
        (mul_mem (add_mem (hcastmem _) (mul_mem (hcastmem _) (pow_mem hρmem 2))) hρmem)
    have hgroup : ((((g 0 : ℚ) : ℂ) + ((g 2 : ℚ) : ℂ) * ρ ^ 2) +
        (((g 1 : ℚ) : ℂ) + ((g 3 : ℚ) : ℂ) * ρ ^ 2) * ρ) +
        ((((g 4 : ℚ) : ℂ) + ((g 6 : ℚ) : ℂ) * ρ ^ 2) +
        (((g 5 : ℚ) : ℂ) + ((g 7 : ℚ) : ℂ) * ρ ^ 2) * ρ) * t = 0 := by
      linear_combination hg2
    obtain ⟨hB0, hA0⟩ := eq_zero_of_add_mul_eq_zero_of_not_mem ht hAmem hBmem hgroup
    have hcoeffQ : ∀ {u v : ℚ}, ((u : ℚ) : ℂ) + ((v : ℚ) : ℂ) * ρ ^ 2 ∈ quadI := by
      intro u v
      exact add_mem (by simpa using IntermediateField.algebraMap_mem quadI u)
        (mul_mem (by simpa using IntermediateField.algebraMap_mem quadI v) hρ2mem)
    have hcoeff : ∀ {u v : ℚ}, ((u : ℚ) : ℂ) + ((v : ℚ) : ℂ) * ρ ^ 2 = 0 →
        u = 0 ∧ v = 0 := by
      intro u v huv
      rcases hρ with hρ2 | hρ2
      · rw [hρ2] at huv
        have h0 : ((u : ℚ) : ℂ) + ((v : ℚ) : ℂ) * Complex.I = 0 := huv
        exact rat_eq_zero_of_add_mul_I_eq_zero h0
      · rw [hρ2] at huv
        have h0 : ((u : ℚ) : ℂ) + (((-v : ℚ)) : ℂ) * Complex.I = 0 := by
          push_cast at huv ⊢
          linear_combination huv
        have h := rat_eq_zero_of_add_mul_I_eq_zero h0
        exact ⟨h.1, by simpa using h.2⟩
    obtain ⟨hQ30, hP30⟩ := eq_zero_of_add_mul_eq_zero_of_not_mem hρnot
      (hcoeffQ) (hcoeffQ) hA0
    obtain ⟨hQ70, hP70⟩ := eq_zero_of_add_mul_eq_zero_of_not_mem hρnot
      (hcoeffQ) (hcoeffQ) hB0
    obtain ⟨hg0, hg2'⟩ := hcoeff hP30
    obtain ⟨hg1, hg3⟩ := hcoeff hQ30
    obtain ⟨hg4, hg6⟩ := hcoeff hP70
    obtain ⟨hg5, hg7⟩ := hcoeff hQ70
    fin_cases i <;> simp_all
  have hmem : ∀ i, ![1, ρ, ρ ^ 2, ρ ^ 3, t, ρ * t, ρ ^ 2 * t, ρ ^ 3 * t] i ∈ K := by
    intro i
    fin_cases i <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
        Matrix.cons_val_four] <;>
      first
        | exact one_mem K
        | exact hρK
        | exact pow_mem hρK _
        | exact htK
        | exact mul_mem hρK htK
        | exact mul_mem (pow_mem hρK _) htK
  have h := finrank_ge_of_linearIndependent_mem hv hmem
  simpa using h

/-- Coefficient consequence: if `z² = c·I` in `ℚ(i)` with
`|c| = tB²/(k·|d|)`, `k ∈ {4,8}`, then `|d| ∈ {1,2}` (via
`(tB/a)² = 2k|d|` and `sqfInt`). -/
theorem natAbs_eq_one_or_two_of_sq_eq_rat_mul_I {B : ℚ} (hB : B ≠ 0) {tB : ℚ}
    (htB : tB ≠ 0) {z : ℂ} (hz : z ∈ quadI) {c : ℚ} (hc : c ≠ 0) {k : ℕ}
    (hk : k = 4 ∨ k = 8)
    (hcabs : |c| = tB ^ 2 / ((k : ℚ) * (((sqfRat B).natAbs : ℤ) : ℚ)))
    (hz2 : z ^ 2 = (c : ℂ) * Complex.I) :
    (sqfRat B).natAbs = 1 ∨ (sqfRat B).natAbs = 2 := by
  obtain ⟨a, ha0, h2a2⟩ := exists_two_mul_sq_eq_abs_of_sq_eq_rat_mul_I hz hc hz2
  rw [hcabs] at h2a2
  have hnatpos : (0 : ℚ) < (((sqfRat B).natAbs : ℤ) : ℚ) := by
    have h1 : (0 : ℤ) < ((sqfRat B).natAbs : ℤ) := by
      exact_mod_cast Int.natAbs_pos.mpr (sqfRat_ne_zero hB)
    exact_mod_cast h1
  have hnatne : (((sqfRat B).natAbs : ℤ) : ℚ) ≠ 0 := ne_of_gt hnatpos
  have hkpos : (0 : ℚ) < (k : ℚ) := by
    rcases hk with rfl | rfl <;> norm_num
  have h2a2' : 2 * a ^ 2 * ((k : ℚ) * (((sqfRat B).natAbs : ℤ) : ℚ)) = tB ^ 2 := by
    rw [eq_div_iff (mul_ne_zero (ne_of_gt hkpos) hnatne)] at h2a2
    exact h2a2
  have ht2 : tB ^ 2 = (((2 * k * (sqfRat B).natAbs : ℕ)) : ℚ) * a ^ 2 := by
    have ecast : (((sqfRat B).natAbs : ℤ) : ℚ) = (((sqfRat B).natAbs : ℕ) : ℚ) := by
      simp
    rw [ecast] at h2a2'
    push_cast
    linear_combination -h2a2'
  have hsq : (tB / a) ^ 2 = (((2 * k * (sqfRat B).natAbs : ℕ)) : ℚ) := by
    rw [div_pow, ht2, mul_div_cancel_right₀ _ (pow_ne_zero 2 ha0)]
  have hsqf : sqfInt (((2 * k * (sqfRat B).natAbs : ℕ) : ℤ)) = 1 := by
    have h1 : sqfRat ((tB / a) ^ 2) = 1 :=
      sqfRat_sq (div_ne_zero htB ha0)
    rw [hsq] at h1
    have ecast : (((2 * k * (sqfRat B).natAbs : ℕ)) : ℚ) =
        ((((2 * k * (sqfRat B).natAbs : ℕ)) : ℤ) : ℚ) := by
      simp
    rw [ecast, sqfRat_intCast] at h1
    exact h1
  rcases hk with rfl | rfl
  · have e : (2 * 4 * (sqfRat B).natAbs : ℕ) = 8 * (sqfRat B).natAbs := by ring
    rw [e] at hsqf
    exact Or.inr (natAbs_eq_two_of_sqfInt_eight_mul_eq_one (sqfInt_squarefree _)
      (Int.natAbs_ne_zero.mpr (sqfRat_ne_zero hB)) hsqf)
  · have e : (2 * 8 * (sqfRat B).natAbs : ℕ) = 16 * (sqfRat B).natAbs := by ring
    rw [e] at hsqf
    exact Or.inl (natAbs_eq_one_of_sqfInt_sixteen_mul_eq_one (sqfInt_squarefree _)
      hsqf)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Case I for eighth roots of `-B²`:** if `x⁸ = -B²` in
`ℚ(ζ_N)` (`8 ∣ N`), then `|sqfRat B| ∈ {1, 2}`.  The
`s_d ∉ ℚ(ζ₈)` case is killed by degree forcing
`ℚ(x) = ℚ(ζ₈, s_d)` and comparing `x²` coefficients; the
resulting `β⁴` condition in `ℚ(i)` forces `|sqfRat B| ∈ {1,2}`
via `sqfInt (8|d|)` / `sqfInt (16|d|)`. -/
theorem sqfRat_natAbs_eq_one_or_two_of_pow_eight_neg_sq_cycloAdj
    {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (_h8 : 8 ∣ N)
    {B : ℚ} (hB : B ≠ 0) {x : ℂ} (hx : x ∈ cycloAdj ζ)
    (hx8 : x ^ 8 = -((B : ℂ)) ^ 2) :
    (sqfRat B).natAbs = 1 ∨ (sqfRat B).natAbs = 2 := by
  classical
  have hBC : ((B : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hB
  have hx0 : x ≠ 0 := by
    intro hx0
    rw [hx0] at hx8
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hx8
    have h1 : ((B : ℚ) : ℂ) ^ 2 = 0 := by linear_combination hx8
    exact pow_ne_zero 2 hBC h1
  have hBmem : ((B : ℚ) : ℂ) ∈ cycloAdj ζ := by
    have h := IntermediateField.algebraMap_mem (cycloAdj ζ) B
    simpa using h
  set ι : ℂ := x ^ 4 / ((B : ℚ) : ℂ) with hιdef
  have hιmem : ι ∈ cycloAdj ζ := div_mem (pow_mem hx 4) hBmem
  have hx4 : x ^ 4 = ι * ((B : ℚ) : ℂ) := by
    rw [hιdef, div_mul_cancel₀ _ hBC]
  have hι2 : ι ^ 2 = -1 := by
    rw [hιdef, div_pow]
    have e : (x ^ 4) ^ 2 = x ^ 8 := by rw [← pow_mul]
    rw [e, hx8, neg_div, div_self (pow_ne_zero 2 hBC)]
  have hι0 : ι ≠ 0 := by
    intro h0
    rw [h0] at hι2
    simp at hι2
  have hιcases : ι = Complex.I ∨ ι = -Complex.I := by
    have hIsq : (Complex.I) ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
    have h : ι ^ 2 = (Complex.I) ^ 2 := by rw [hι2, hIsq]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h
  haveI : NeZero N := ⟨hN⟩
  haveI : IsCyclotomicExtension {N} ℚ ↥(cycloAdj ζ) :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
      N ℚ ℂ (cycloAdj ζ) hζ).mpr rfl
  haveI : IsAbelianGalois ℚ ↥(cycloAdj ζ) :=
    IsCyclotomicExtension.isAbelianGalois {N} ℚ _
  obtain ⟨σ, hσ⟩ := exists_gal_neg_of_sq_eq_mem_cycloAdj hN hζ
    squarefree_neg_one_int (by norm_num) hιmem (by simp [hι2])
  -- `σx ∈ ℚ⟮x⟯` by normality.
  set KFC := IntermediateField.adjoin ℚ ({⟨x, hx⟩} : Set ↥(cycloAdj ζ)) with hKFCdef
  have hmapσ : KFC.map (σ : ↥(cycloAdj ζ) →ₐ[ℚ] ↥(cycloAdj ζ)) = KFC :=
    (IntermediateField.normal_iff_forall_map_eq'.mp inferInstance) σ
  have hzFCmem : σ ⟨x, hx⟩ ∈ KFC := by
    rw [← hmapσ, IntermediateField.mem_map]
    exact ⟨⟨x, hx⟩, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _), rfl⟩
  have hσxC : ((σ ⟨x, hx⟩ : ↥(cycloAdj ζ)) : ℂ) ∈
      IntermediateField.adjoin ℚ {x} :=
    coe_mem_adjoin_of_mem_adjoin_cycloAdj hx hzFCmem
  set ρ' : ℂ := ((σ ⟨x, hx⟩ : ↥(cycloAdj ζ)) : ℂ) / x with hρ'def
  have hρ'memX : ρ' ∈ IntermediateField.adjoin ℚ {x} :=
    div_mem hσxC (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  have hσx2 : ((σ ⟨x, hx⟩ : ↥(cycloAdj ζ)) : ℂ) ^ 2 =
      ((σ ⟨x ^ 2, pow_mem hx 2⟩ : ↥(cycloAdj ζ)) : ℂ) := by
    have hwsub : (⟨x, hx⟩ : ↥(cycloAdj ζ)) ^ 2 = ⟨x ^ 2, pow_mem hx 2⟩ := by
      apply Subtype.ext
      simp
    have h := congrArg (fun w : ↥(cycloAdj ζ) => ((w : ℂ)))
      (map_pow σ (⟨x, hx⟩ : ↥(cycloAdj ζ)) 2)
    rw [hwsub] at h
    simpa using h.symm
  have hσw2 : ((σ ⟨x ^ 2, pow_mem hx 2⟩ : ↥(cycloAdj ζ)) : ℂ) ^ 2 =
      -ι * ((B : ℚ) : ℂ) := by
    have hw4sub : (⟨x ^ 2, pow_mem hx 2⟩ : ↥(cycloAdj ζ)) ^ 2 =
        ⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) B := by
      apply Subtype.ext
      simp only [IntermediateField.coe_pow, IntermediateField.coe_mul,
        IntermediateField.coe_algebraMap_apply]
      have e : (x ^ 2) ^ 2 = x ^ 4 := by rw [← pow_mul]
      rw [e, hx4]
      simp
    have hsub : (σ ⟨x ^ 2, pow_mem hx 2⟩) ^ 2 =
        -⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) B := by
      calc (σ ⟨x ^ 2, pow_mem hx 2⟩) ^ 2 =
            σ ((⟨x ^ 2, pow_mem hx 2⟩ : ↥(cycloAdj ζ)) ^ 2) := (map_pow σ _ 2).symm
        _ = σ (⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) B) := by rw [hw4sub]
        _ = σ ⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) B := by
            rw [map_mul, AlgEquiv.commutes]
        _ = -⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) B := by rw [hσ]
    have h2 := congrArg (fun w : ↥(cycloAdj ζ) => ((w : ℂ))) hsub
    simpa using h2
  have hρ'2sq : (ρ' ^ 2) ^ 2 = -1 := by
    have e1 : ρ' ^ 2 = ((σ ⟨x, hx⟩ : ↥(cycloAdj ζ)) : ℂ) ^ 2 / x ^ 2 := by
      rw [hρ'def, div_pow]
    have e2 : (x ^ 2) ^ 2 = ι * ((B : ℚ) : ℂ) := by
      have e : (x ^ 2) ^ 2 = x ^ 4 := by rw [← pow_mul]
      rw [e, hx4]
    rw [e1, div_pow, hσx2, hσw2, e2, neg_mul, neg_div,
      div_self (mul_ne_zero hι0 hBC)]
  have hρ'2cases : ρ' ^ 2 = ι ∨ ρ' ^ 2 = -ι :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hρ'2sq, hι2])
  have hρ'ne : ρ' ≠ 0 := by
    intro h0
    apply hι0
    rcases hρ'2cases with h | h <;> rw [h0] at h <;> simpa using h.symm
  have hρ'8 : ρ' ^ 8 = 1 := by
    have e : ρ' ^ 8 = ((ρ' ^ 2) ^ 2) ^ 2 := by rw [← pow_mul, ← pow_mul]
    rw [e, hρ'2sq]
    norm_num
  -- `ρ₁` with `ρ₁² = ι`: `ρ'` or its inverse.
  obtain ⟨ρ1, hρ1sq, hρ1memX, hρ1mem8, hρ1ne⟩ :
      ∃ ρ1 : ℂ, ρ1 ^ 2 = ι ∧ ρ1 ∈ IntermediateField.adjoin ℚ {x} ∧
        ρ1 ∈ IntermediateField.adjoin ℚ {ρ'} ∧ ρ1 ≠ 0 := by
    have hιinv : ι⁻¹ = -ι := by
      apply inv_eq_of_mul_eq_one_left
      linear_combination -hι2
    rcases hρ'2cases with h | h
    · exact ⟨ρ', h, hρ'memX,
        IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _), hρ'ne⟩
    · have hρ1sq : (ρ'⁻¹) ^ 2 = ι := by
        rw [inv_pow, h, inv_neg, hιinv, neg_neg]
      have hinv7 : ρ'⁻¹ = ρ' ^ 7 := by
        apply inv_eq_of_mul_eq_one_left
        have e : ρ' ^ 7 * ρ' = ρ' ^ 8 := by rw [← pow_succ]
        rw [e, hρ'8]
      refine ⟨ρ'⁻¹, hρ1sq, inv_mem hρ'memX, ?_, inv_ne_zero hρ'ne⟩
      rw [hinv7]
      exact pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) 7
  obtain ⟨tB, htB0, hBdecomp⟩ := exists_sqfRat_decomp hB
  have htBC : ((tB : ℚ) : ℂ) ≠ 0 := by exact_mod_cast htB0
  have hBCeq : ((B : ℚ) : ℂ) = ((sqfRat B : ℤ) : ℂ) * (((tB : ℚ) : ℂ)) ^ 2 := by
    have h := hBdecomp
    apply_fun (fun q : ℚ => ((q : ℚ) : ℂ)) at h
    push_cast at h
    exact h
  -- `v1² = B`, `√d ∈ ℚ⟮x⟯`, `s_d² = |d|`.
  set v1 : ℂ := x ^ 2 / ρ1 with hv1def
  have hv1memX : v1 ∈ IntermediateField.adjoin ℚ {x} :=
    div_mem (pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) 2)
      hρ1memX
  have hv1sq : v1 ^ 2 = ((B : ℚ) : ℂ) := by
    rw [hv1def, div_pow, hρ1sq]
    have e : (x ^ 2) ^ 2 = x ^ 4 := by rw [← pow_mul]
    rw [e, hx4]
    field_simp
  set sqrt_d : ℂ := v1 / (((tB : ℚ)) : ℂ) with hsqrtdef
  have hsqrtdmemX : sqrt_d ∈ IntermediateField.adjoin ℚ {x} :=
    div_mem hv1memX (by
      have h := IntermediateField.algebraMap_mem (IntermediateField.adjoin ℚ {x}) tB
      simpa using h)
  have hsqrtdsq : sqrt_d ^ 2 = ((sqfRat B : ℤ) : ℂ) := by
    rw [hsqrtdef, div_pow, hv1sq, hBCeq]
    field_simp
  have hd0C : ((sqfRat B : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast sqfRat_ne_zero hB
  obtain ⟨s_d, ζ', hs_dsq, hs_dmemX, hζ'memK8, hζ'2, hx2ζ', hs_dne⟩ :
      ∃ s_d ζ' : ℂ, s_d ^ 2 = (((sqfRat B).natAbs : ℤ) : ℂ) ∧
        s_d ∈ IntermediateField.adjoin ℚ {x} ∧
        ζ' ∈ IntermediateField.adjoin ℚ {ρ'} ∧
        (ζ' ^ 2 = ι * (((tB : ℚ) : ℂ)) ^ 2 ∨ ζ' ^ 2 = -ι * (((tB : ℚ) : ℂ)) ^ 2) ∧
        x ^ 2 = ζ' * s_d ∧ s_d ≠ 0 := by
    have hιmemX : ι ∈ IntermediateField.adjoin ℚ {x} := by
      rw [hιdef]
      exact div_mem (pow_mem (IntermediateField.subset_adjoin ℚ
        _ (Set.mem_singleton _)) 4) (by
          have h := IntermediateField.algebraMap_mem
            (IntermediateField.adjoin ℚ {x}) B
          simpa using h)
    have hιmem8 : ι ∈ IntermediateField.adjoin ℚ {ρ'} := by
      rcases hρ'2cases with h | h
      · rw [← h]
        exact pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) 2
      · rw [← neg_eq_iff_eq_neg] at h
        rw [← h]
        exact neg_mem (pow_mem (IntermediateField.subset_adjoin ℚ _
          (Set.mem_singleton _)) 2)
    have htBmem8 : (((tB : ℚ)) : ℂ) ∈ IntermediateField.adjoin ℚ {ρ'} := by
      have h := IntermediateField.algebraMap_mem (IntermediateField.adjoin ℚ {ρ'}) tB
      simpa using h
    have htBmemX : (((tB : ℚ)) : ℂ) ∈ IntermediateField.adjoin ℚ {x} := by
      have h := IntermediateField.algebraMap_mem (IntermediateField.adjoin ℚ {x}) tB
      simpa using h
    have hsqrtdne : sqrt_d ≠ 0 := by
      intro h0
      apply hd0C
      rw [← hsqrtdsq, h0]
      simp
    by_cases hdpos : 0 ≤ sqfRat B
    · refine ⟨sqrt_d, ρ1 * (((tB : ℚ)) : ℂ), ?_, hsqrtdmemX,
        mul_mem hρ1mem8 htBmem8, Or.inl ?_, ?_, hsqrtdne⟩
      · -- s_d² = |d|
        have e : (((sqfRat B).natAbs : ℤ) : ℂ) = ((sqfRat B : ℤ) : ℂ) := by
          rw [Int.natCast_natAbs, abs_of_nonneg hdpos]
        rw [e]
        exact hsqrtdsq
      · rw [mul_pow, hρ1sq]
      · -- x² = (ρ₁·tB)·√d
        have hv1eq : ρ1 * v1 = x ^ 2 := by
          rw [hv1def, mul_div_cancel₀ _ hρ1ne]
        rw [hsqrtdef, ← hv1eq]
        field_simp
    · have hdneg : sqfRat B < 0 := lt_of_not_ge hdpos
      refine ⟨ι * sqrt_d, -(ρ1 * ι * (((tB : ℚ)) : ℂ)), ?_, mul_mem hιmemX hsqrtdmemX,
        neg_mem (mul_mem (mul_mem hρ1mem8 hιmem8) htBmem8), Or.inr ?_, ?_,
        mul_ne_zero hι0 hsqrtdne⟩
      · have e : (((sqfRat B).natAbs : ℤ) : ℂ) = -((sqfRat B : ℤ) : ℂ) := by
          rw [Int.natCast_natAbs, abs_of_neg hdneg]
          simp
        rw [mul_pow, hι2, hsqrtdsq, e]
        simp
      · rw [neg_sq, mul_pow, mul_pow, hρ1sq, hι2]
        ring
      · -- x² = ζ'·(ι√d)
        have hv1eq : ρ1 * v1 = x ^ 2 := by
          rw [hv1def, mul_div_cancel₀ _ hρ1ne]
        have hιmul : ι * (-ι) = 1 := by linear_combination -hι2
        rw [hsqrtdef, ← hv1eq]
        have e : (-(ρ1 * ι * (((tB : ℚ)) : ℂ))) * (ι * (v1 / (((tB : ℚ)) : ℂ))) =
            ρ1 * v1 * (ι * (-ι)) := by
          field_simp [htBC]
        rw [e, hιmul, mul_one]
  have hρ'2I : ρ' ^ 2 = Complex.I ∨ ρ' ^ 2 = -Complex.I := by
    rcases hρ'2cases with h | h <;> rcases hιcases with hιe | hιe
    · exact Or.inl (by rw [h, hιe])
    · exact Or.inr (by rw [h, hιe])
    · exact Or.inr (by rw [h, hιe])
    · refine Or.inl ?_
      rw [h, hιe]
      simp
  by_cases hs_dK8 : s_d ∈ IntermediateField.adjoin ℚ {ρ'}
  · exact natAbs_eq_one_or_two_of_mem_adjoin_prim8
      (isPrimitiveRoot_of_sq_eq_pm_I hρ'2I) (sqfRat_ne_zero hB)
      (sqfInt_squarefree _) hs_dK8 hs_dsq
  · exfalso
    -- Degree forcing: `8 ≤ [ℚ⟮x⟯:ℚ] ≤ 8`.
    have haeval0 : Polynomial.aeval x
        (Polynomial.X ^ 8 - Polynomial.C (-((B : ℚ) ^ 2))) = 0 := by
      have e : algebraMap ℚ ℂ (-((B : ℚ) ^ 2)) = -(((B : ℚ) : ℂ)) ^ 2 := by
        simp
      simp only [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, e, hx8, sub_self]
    have hxint : IsIntegral ℚ x :=
      ⟨Polynomial.X ^ 8 - Polynomial.C (-((B : ℚ) ^ 2)),
        Polynomial.monic_X_pow_sub_C _ (by norm_num), haeval0⟩
    haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
      IntermediateField.finiteDimensional_adjoin (fun z hz => by
        rw [Set.mem_singleton_iff] at hz
        subst hz
        exact hxint)
    have hfinle : Module.finrank ℚ (IntermediateField.adjoin ℚ {x}) ≤ 8 := by
      rw [IntermediateField.adjoin.finrank hxint]
      have hdvd : minpoly ℚ x ∣
          (Polynomial.X ^ 8 - Polynomial.C (-((B : ℚ) ^ 2))) :=
        minpoly.dvd ℚ x haeval0
      have hle := Polynomial.natDegree_le_of_dvd hdvd
        (Polynomial.monic_X_pow_sub_C _ (by norm_num : (8 : ℕ) ≠ 0)).ne_zero
      rwa [Polynomial.natDegree_X_pow_sub_C] at hle
    have hfin8x : 8 ≤ Module.finrank ℚ (IntermediateField.adjoin ℚ {x}) :=
      eight_le_finrank_of_mem hρ'2I hs_dK8 hρ'memX hs_dmemX
    have hρ'int : IsIntegral ℚ ρ' := by
      have hρ'4 : ρ' ^ 4 = -1 := by
        have e : ρ' ^ 4 = (ρ' ^ 2) ^ 2 := by rw [← pow_mul]
        rw [e, hρ'2sq]
      refine ⟨Polynomial.X ^ 4 - Polynomial.C (-1 : ℚ),
        Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
      have e : algebraMap ℚ ℂ (-1 : ℚ) = -1 := by simp
      simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, e, hρ'4, sub_self]
    have hs_dint : IsIntegral ℚ s_d := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C (((sqfRat B).natAbs : ℤ) : ℚ),
        Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
      have e : algebraMap ℚ ℂ ((((sqfRat B).natAbs : ℤ) : ℚ)) =
          (((sqfRat B).natAbs : ℤ) : ℂ) := by
        have hmap : ∀ r : ℚ, algebraMap ℚ ℂ r = (r : ℂ) := fun r => by simp
        rw [hmap]
        simp only [Rat.cast_intCast]
      simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, e, hs_dsq, sub_self]
    haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ρ', s_d}) :=
      IntermediateField.finiteDimensional_adjoin_pair hρ'int hs_dint
    have hfin8pair : 8 ≤ Module.finrank ℚ (IntermediateField.adjoin ℚ {ρ', s_d}) :=
      eight_le_finrank_of_mem hρ'2I hs_dK8
        (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _))
        (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _
          (Set.mem_singleton _)))
    have hle : IntermediateField.adjoin ℚ {ρ', s_d} ≤
        IntermediateField.adjoin ℚ {x} := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact hρ'memX
      · exact hs_dmemX
    have heq : IntermediateField.adjoin ℚ {ρ', s_d} =
        IntermediateField.adjoin ℚ {x} :=
      IntermediateField.eq_of_le_of_finrank_le hle (le_trans hfinle hfin8pair)
    have hxB1 : x ∈ IntermediateField.adjoin ℚ {ρ', s_d} := by
      rw [heq]
      exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    have hxK8s : x ∈ IntermediateField.adjoin
        (IntermediateField.adjoin ℚ {ρ'}) {s_d} := by
      have hle2 : IntermediateField.adjoin ℚ {ρ', s_d} ≤
          (IntermediateField.adjoin (IntermediateField.adjoin ℚ {ρ'}) {s_d}).restrictScalars ℚ := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · exact (IntermediateField.mem_restrictScalars ℚ).mpr (by
            have h := IntermediateField.algebraMap_mem
              (IntermediateField.adjoin (IntermediateField.adjoin ℚ {ρ'}) {s_d})
              (⟨ρ', IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ :
                ↥(IntermediateField.adjoin ℚ {ρ'}))
            simpa using h)
        · exact (IntermediateField.mem_restrictScalars ℚ).mpr
            (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
      exact (IntermediateField.mem_restrictScalars ℚ).mp (hle2 hxB1)
    obtain ⟨α, β, hαK8, hβK8, hxrep⟩ :=
      exists_add_mul_of_mem_adjoin_of_sq_mem (F0 := IntermediateField.adjoin ℚ {ρ'})
        (c := (((sqfRat B).natAbs : ℤ) : ℂ)) (IntermediateField.intCast_mem _ _)
        hs_dsq hxK8s
    have hexp : x ^ 2 =
        (α ^ 2 + β ^ 2 * (((sqfRat B).natAbs : ℤ) : ℂ)) + (2 * α * β) * s_d := by
      have h1 : (α + β * s_d) ^ 2 =
          (α ^ 2 + β ^ 2 * (((sqfRat B).natAbs : ℤ) : ℂ)) + (2 * α * β) * s_d := by
        linear_combination (β * β) * hs_dsq
      rw [hxrep]
      exact h1
    have hAmem : (α ^ 2 + β ^ 2 * (((sqfRat B).natAbs : ℤ) : ℂ)) ∈
        IntermediateField.adjoin ℚ {ρ'} :=
      add_mem (pow_mem hαK8 2)
        (mul_mem (pow_mem hβK8 2) (IntermediateField.intCast_mem _ _))
    have h2mem8 : (2 : ℂ) ∈ IntermediateField.adjoin ℚ {ρ'} := by
      have h : ((2 : ℤ) : ℂ) ∈ IntermediateField.adjoin ℚ {ρ'} :=
        IntermediateField.intCast_mem _ _
      simpa using h
    have hBmem : (2 * α * β - ζ') ∈ IntermediateField.adjoin ℚ {ρ'} :=
      sub_mem (mul_mem (mul_mem h2mem8 hαK8) hβK8) hζ'memK8
    have hsum : (α ^ 2 + β ^ 2 * (((sqfRat B).natAbs : ℤ) : ℂ)) +
        (2 * α * β - ζ') * s_d = 0 := by
      linear_combination hx2ζ' - hexp
    obtain ⟨hB0, hA0⟩ := eq_zero_of_add_mul_eq_zero_of_not_mem hs_dK8 hAmem hBmem hsum
    have h2αβ : 2 * α * β = ζ' := sub_eq_zero.mp hB0
    have hαeq : α ^ 2 + β ^ 2 * (((sqfRat B).natAbs : ℤ) : ℂ) = 0 := hA0
    have hβne : β ≠ 0 := by
      intro hβ0
      have hζ'0 : ζ' = 0 := by
        rw [hβ0] at h2αβ
        simpa using h2αβ.symm
      rcases hζ'2 with h | h <;> rw [hζ'0] at h
      · exact mul_ne_zero hι0 (pow_ne_zero 2 htBC) (by linear_combination -h)
      · exact mul_ne_zero hι0 (pow_ne_zero 2 htBC) (by linear_combination h)
    obtain ⟨η, hηpm, hζ'2'⟩ : ∃ η : ℂ, (η = 1 ∨ η = -1) ∧
        ζ' ^ 2 = η * ι * (((tB : ℚ) : ℂ)) ^ 2 := by
      rcases hζ'2 with h | h
      · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
      · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
    have hβ4 : β ^ 4 = -(η * ι * (((tB : ℚ) : ℂ)) ^ 2) /
        (4 * (((sqfRat B).natAbs : ℤ) : ℂ)) := by
      have hnat0 : (((sqfRat B).natAbs : ℤ) : ℂ) ≠ 0 := by
        have h1 : (((sqfRat B).natAbs : ℤ)) ≠ 0 := by
          exact_mod_cast Int.natAbs_ne_zero.mpr (sqfRat_ne_zero hB)
        exact_mod_cast h1
      have key : (-4 * (((sqfRat B).natAbs : ℤ) : ℂ)) * β ^ 4 =
          η * ι * (((tB : ℚ) : ℂ)) ^ 2 := by
        have h1 : (2 * α * β) ^ 2 = ζ' ^ 2 := by rw [h2αβ]
        linear_combination h1 - 4 * β ^ 2 * hαeq + hζ'2'
      rw [eq_div_iff (mul_ne_zero (by norm_num) hnat0)]
      linear_combination -key
    -- `τ₂ = ρ' + ρ'⁻¹`, `τ₂² = 2`, `τ₂ ∉ ℚ(i)`, `ℚ(ζ₈) = ℚ(i)(τ₂)`.
    set τ2 : ℂ := ρ' + ρ'⁻¹ with hτ2def
    have hιinv : ι⁻¹ = -ι := by
      apply inv_eq_of_mul_eq_one_left
      linear_combination -hι2
    have hτ2sq : τ2 ^ 2 = 2 := by
      have hexpτ : (ρ' + ρ'⁻¹) ^ 2 = ρ' ^ 2 + 2 + (ρ'⁻¹) ^ 2 := by
        have h1 : ρ' * ρ'⁻¹ = 1 := mul_inv_cancel₀ hρ'ne
        linear_combination 2 * h1
      rw [hτ2def, hexpτ, inv_pow]
      rcases hρ'2cases with h | h
      · rw [h, hιinv]
        ring
      · rw [h, inv_neg, hιinv]
        ring
    have hτ2notI : τ2 ∉ quadI := fun hmem =>
      false_of_sq_eq_intCast_of_mem_quadI squarefree_two_int (by norm_num)
        (by norm_num) hmem (by rw [hτ2sq]; norm_num)
    have hδmemAdj : β ^ 2 ∈ IntermediateField.adjoin quadI {τ2} := by
      have hρ'7 : ρ'⁻¹ = ρ' ^ 7 := by
        apply inv_eq_of_mul_eq_one_left
        have e : ρ' ^ 7 * ρ' = ρ' ^ 8 := by rw [← pow_succ]
        rw [e, hρ'8]
      have hdiffsq : (ρ' - ρ'⁻¹) ^ 2 = -2 := by
        have e : (ρ' - ρ'⁻¹) ^ 2 = ρ' ^ 2 - 2 + (ρ'⁻¹) ^ 2 := by
          have h1 : ρ' * ρ'⁻¹ = 1 := mul_inv_cancel₀ hρ'ne
          linear_combination -2 * h1
        rw [e, inv_pow]
        rcases hρ'2cases with h | h
        · rw [h, hιinv]
          ring
        · rw [h, inv_neg, hιinv]
          ring
      have hdiffcases : ρ' - ρ'⁻¹ = ι * τ2 ∨ ρ' - ρ'⁻¹ = -(ι * τ2) := by
        have hsq : (ρ' - ρ'⁻¹) ^ 2 = (ι * τ2) ^ 2 := by
          rw [hdiffsq, mul_pow, hι2, hτ2sq]
          norm_num
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      have hιmemQ : ι ∈ quadI := by
        rcases hιcases with h | h
        · rw [h]
          exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
        · rw [h]
          exact neg_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
      have hτ2memAdj : τ2 ∈ IntermediateField.adjoin quadI {τ2} :=
        IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
      have hιmemAdj : ι ∈ IntermediateField.adjoin quadI {τ2} := by
        have h := IntermediateField.algebraMap_mem
          (IntermediateField.adjoin quadI {τ2}) (⟨ι, hιmemQ⟩ : ↥quadI)
        simpa using h
      have hρ'memAdj : ρ' ∈ IntermediateField.adjoin quadI {τ2} := by
        have h2memAdj : ((2 : ℤ) : ℂ) ∈ IntermediateField.adjoin quadI {τ2} :=
          IntermediateField.intCast_mem _ _
        rcases hdiffcases with h | h
        · have hρ'eq : ρ' = (τ2 + ι * τ2) / 2 := by
            rw [hτ2def] at h
            rw [hτ2def]
            linear_combination h / 2
          rw [hρ'eq]
          exact div_mem (add_mem hτ2memAdj (mul_mem hιmemAdj hτ2memAdj)) h2memAdj
        · have hρ'eq : ρ' = (τ2 - ι * τ2) / 2 := by
            rw [hτ2def] at h
            rw [hτ2def]
            linear_combination h / 2
          rw [hρ'eq]
          exact div_mem (sub_mem hτ2memAdj (mul_mem hιmemAdj hτ2memAdj)) h2memAdj
      have hle8 : IntermediateField.adjoin ℚ {ρ'} ≤
          (IntermediateField.adjoin quadI {τ2}).restrictScalars ℚ := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact (IntermediateField.mem_restrictScalars ℚ).mpr hρ'memAdj
      exact (IntermediateField.mem_restrictScalars ℚ).mp
        (hle8 (pow_mem hβK8 2))
    have h2memQ : (2 : ℂ) ∈ quadI := by
      have h : ((2 : ℤ) : ℂ) ∈ quadI := IntermediateField.intCast_mem _ _
      simpa using h
    obtain ⟨p, q, hpK, hqK, hδrep⟩ :=
      exists_add_mul_of_mem_adjoin_of_sq_mem (F0 := quadI) (c := (2 : ℂ))
        h2memQ hτ2sq hδmemAdj
    have hηmemQ : η ∈ quadI := by
      rcases hηpm with rfl | rfl
      · exact one_mem _
      · exact neg_mem (one_mem _)
    have hιmemQ : ι ∈ quadI := by
      rcases hιcases with h | h
      · rw [h]
        exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      · rw [h]
        exact neg_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
    have htBmemQ : (((tB : ℚ)) : ℂ) ∈ quadI := by
      have h := IntermediateField.algebraMap_mem quadI tB
      simpa using h
    have hnatmemQ : (((sqfRat B).natAbs : ℤ) : ℂ) ∈ quadI :=
      IntermediateField.intCast_mem _ _
    have h4memQ : (4 : ℂ) ∈ quadI := by
      have h : ((4 : ℤ) : ℂ) ∈ quadI := IntermediateField.intCast_mem _ _
      simpa using h
    have hγmemQ : (-(η * ι * (((tB : ℚ) : ℂ)) ^ 2) /
        (4 * (((sqfRat B).natAbs : ℤ) : ℂ))) ∈ quadI :=
      div_mem (neg_mem (mul_mem (mul_mem hηmemQ hιmemQ) (pow_mem htBmemQ 2)))
        (mul_mem h4memQ hnatmemQ)
    have hexpδ : (p + q * τ2) ^ 2 =
        (p ^ 2 + 2 * q ^ 2) + (2 * p * q) * τ2 := by
      linear_combination (q * q) * hτ2sq
    have hδ2eq : (p + q * τ2) ^ 2 =
        -(η * ι * (((tB : ℚ) : ℂ)) ^ 2) / (4 * (((sqfRat B).natAbs : ℤ) : ℂ)) := by
      rw [← hδrep]
      have e : (β ^ 2) ^ 2 = β ^ 4 := by rw [← pow_mul]
      rw [e]
      exact hβ4
    have hPmem : (p ^ 2 + 2 * q ^ 2 -
        (-(η * ι * (((tB : ℚ) : ℂ)) ^ 2) /
        (4 * (((sqfRat B).natAbs : ℤ) : ℂ)))) ∈ quadI :=
      sub_mem (add_mem (pow_mem hpK 2) (mul_mem h2memQ (pow_mem hqK 2))) hγmemQ
    have hBmem2 : (2 * p * q) ∈ quadI := mul_mem (mul_mem h2memQ hpK) hqK
    have hsumδ : (p ^ 2 + 2 * q ^ 2 -
        (-(η * ι * (((tB : ℚ) : ℂ)) ^ 2) /
        (4 * (((sqfRat B).natAbs : ℤ) : ℂ)))) + (2 * p * q) * τ2 = 0 := by
      linear_combination hδ2eq - hexpδ
    obtain ⟨hB0δ, hA0δ⟩ := eq_zero_of_add_mul_eq_zero_of_not_mem hτ2notI hPmem hBmem2 hsumδ
    have hγeq : p ^ 2 + 2 * q ^ 2 =
        -(η * ι * (((tB : ℚ) : ℂ)) ^ 2) / (4 * (((sqfRat B).natAbs : ℤ) : ℂ)) :=
      sub_eq_zero.mp hA0δ
    have hnatAbsposQ : (0 : ℚ) < (((sqfRat B).natAbs : ℤ) : ℚ) := by
      have h1 : (0 : ℤ) < ((sqfRat B).natAbs : ℤ) := by
        exact_mod_cast Int.natAbs_pos.mpr (sqfRat_ne_zero hB)
      exact_mod_cast h1
    have hnatAbsQne : (((sqfRat B).natAbs : ℤ) : ℚ) ≠ 0 := ne_of_gt hnatAbsposQ
    -- Sign cases for `η` and `ι`: `γ = ±R·I`, `R = tB²/(4|d|)` or
    -- `tB²/(8|d|)`.  The coefficient helper gives `|d| ∈ {1,2}`,
    -- hence `s_d ∈ ℚ(ζ₈)` by (T-sq) there, contradiction.
    have hR4pos : (0 : ℚ) < tB ^ 2 / (4 * (((sqfRat B).natAbs : ℤ) : ℚ)) :=
      div_pos (sq_pos_of_ne_zero htB0) (mul_pos (by norm_num) hnatAbsposQ)
    have hR8pos : (0 : ℚ) < tB ^ 2 / (8 * (((sqfRat B).natAbs : ℤ) : ℚ)) :=
      div_pos (sq_pos_of_ne_zero htB0) (mul_pos (by norm_num) hnatAbsposQ)
    have hpq0 : p = 0 ∨ q = 0 := by
      rcases mul_eq_zero.mp hB0δ with h2p | hq0
      · rcases mul_eq_zero.mp h2p with h2 | hp0
        · norm_num at h2
        · exact Or.inl hp0
      · exact Or.inr hq0
    have hcontra : ((sqfRat B).natAbs = 1 ∨ (sqfRat B).natAbs = 2) → False := by
      intro h12
      exact hs_dK8 (mem_adjoin_prim8_of_natAbs_eq_one_or_two
        (isPrimitiveRoot_of_sq_eq_pm_I hρ'2I) h12 hs_dsq)
    rcases hpq0 with hp0 | hq0
    · -- `p = 0`: `q² = γ/2`, denominator `8|d|`, helper with `k = 8`.
      subst hp0
      have hγeq2 : 2 * q ^ 2 =
          -(η * ι * (((tB : ℚ) : ℂ)) ^ 2) / (4 * (((sqfRat B).natAbs : ℤ) : ℂ)) := by
        linear_combination hγeq
      have hq2 : q ^ 2 = (-(η * ι * (((tB : ℚ) : ℂ)) ^ 2) /
          (4 * (((sqfRat B).natAbs : ℤ) : ℂ))) / 2 := by
        linear_combination hγeq2 / 2
      rcases hηpm with hηv | hηv <;> rcases hιcases with hιv | hιv
      · have hp2 : q ^ 2 =
            ((-(tB ^ 2 / (8 * (((sqfRat B).natAbs : ℤ) : ℚ))) : ℚ) : ℂ) * Complex.I := by
          have e : ((-(tB ^ 2 / (8 * (((sqfRat B).natAbs : ℤ) : ℚ))) : ℚ) : ℂ) =
              -((((tB : ℚ)) : ℂ) ^ 2 / (8 * (((sqfRat B).natAbs : ℤ) : ℂ))) := by
            simp only [Rat.cast_neg, Rat.cast_div, Rat.cast_pow, Rat.cast_mul,
              Rat.cast_ofNat, Rat.cast_intCast]
          rw [hq2, hηv, hιv, e]
          ring
        exact hcontra (natAbs_eq_one_or_two_of_sq_eq_rat_mul_I hB htB0 hqK
          (c := -(tB ^ 2 / (8 * (((sqfRat B).natAbs : ℤ) : ℚ))))
          (neg_ne_zero.mpr (ne_of_gt hR8pos)) (Or.inr rfl)
          (by rw [abs_neg]; simpa using abs_of_pos hR8pos) hp2)
      · have hp2 : q ^ 2 =
            (((tB ^ 2 / (8 * (((sqfRat B).natAbs : ℤ) : ℚ))) : ℚ) : ℂ) * Complex.I := by
          have e : (((tB ^ 2 / (8 * (((sqfRat B).natAbs : ℤ) : ℚ))) : ℚ) : ℂ) =
              (((tB : ℚ)) : ℂ) ^ 2 / (8 * (((sqfRat B).natAbs : ℤ) : ℂ)) := by
            simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul,
              Rat.cast_ofNat, Rat.cast_intCast]
          rw [hq2, hηv, hιv, e]
          ring
        exact hcontra (natAbs_eq_one_or_two_of_sq_eq_rat_mul_I hB htB0 hqK
          (c := tB ^ 2 / (8 * (((sqfRat B).natAbs : ℤ) : ℚ)))
          (ne_of_gt hR8pos) (Or.inr rfl)
          (by simpa using abs_of_pos hR8pos) hp2)
      · have hp2 : q ^ 2 =
            (((tB ^ 2 / (8 * (((sqfRat B).natAbs : ℤ) : ℚ))) : ℚ) : ℂ) * Complex.I := by
          have e : (((tB ^ 2 / (8 * (((sqfRat B).natAbs : ℤ) : ℚ))) : ℚ) : ℂ) =
              (((tB : ℚ)) : ℂ) ^ 2 / (8 * (((sqfRat B).natAbs : ℤ) : ℂ)) := by
            simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul,
              Rat.cast_ofNat, Rat.cast_intCast]
          rw [hq2, hηv, hιv, e]
          ring
        exact hcontra (natAbs_eq_one_or_two_of_sq_eq_rat_mul_I hB htB0 hqK
          (c := tB ^ 2 / (8 * (((sqfRat B).natAbs : ℤ) : ℚ)))
          (ne_of_gt hR8pos) (Or.inr rfl)
          (by simpa using abs_of_pos hR8pos) hp2)
      · have hp2 : q ^ 2 =
            ((-(tB ^ 2 / (8 * (((sqfRat B).natAbs : ℤ) : ℚ))) : ℚ) : ℂ) * Complex.I := by
          have e : ((-(tB ^ 2 / (8 * (((sqfRat B).natAbs : ℤ) : ℚ))) : ℚ) : ℂ) =
              -((((tB : ℚ)) : ℂ) ^ 2 / (8 * (((sqfRat B).natAbs : ℤ) : ℂ))) := by
            simp only [Rat.cast_neg, Rat.cast_div, Rat.cast_pow, Rat.cast_mul,
              Rat.cast_ofNat, Rat.cast_intCast]
          rw [hq2, hηv, hιv, e]
          ring
        exact hcontra (natAbs_eq_one_or_two_of_sq_eq_rat_mul_I hB htB0 hqK
          (c := -(tB ^ 2 / (8 * (((sqfRat B).natAbs : ℤ) : ℚ))))
          (neg_ne_zero.mpr (ne_of_gt hR8pos)) (Or.inr rfl)
          (by rw [abs_neg]; simpa using abs_of_pos hR8pos) hp2)
    · -- `q = 0`: `p² = γ`, denominator `4|d|`, helper with `k = 4`.
      subst hq0
      have hγeq2 : p ^ 2 =
          -(η * ι * (((tB : ℚ) : ℂ)) ^ 2) / (4 * (((sqfRat B).natAbs : ℤ) : ℂ)) := by
        linear_combination hγeq
      rcases hηpm with hηv | hηv <;> rcases hιcases with hιv | hιv
      · have hp2 : p ^ 2 =
            ((-(tB ^ 2 / (4 * (((sqfRat B).natAbs : ℤ) : ℚ))) : ℚ) : ℂ) * Complex.I := by
          have e : ((-(tB ^ 2 / (4 * (((sqfRat B).natAbs : ℤ) : ℚ))) : ℚ) : ℂ) =
              -((((tB : ℚ)) : ℂ) ^ 2 / (4 * (((sqfRat B).natAbs : ℤ) : ℂ))) := by
            simp only [Rat.cast_neg, Rat.cast_div, Rat.cast_pow, Rat.cast_mul,
              Rat.cast_ofNat, Rat.cast_intCast]
          rw [hγeq2, hηv, hιv, e]
          ring
        exact hcontra (natAbs_eq_one_or_two_of_sq_eq_rat_mul_I hB htB0 hpK
          (c := -(tB ^ 2 / (4 * (((sqfRat B).natAbs : ℤ) : ℚ))))
          (neg_ne_zero.mpr (ne_of_gt hR4pos)) (Or.inl rfl)
          (by rw [abs_neg]; simpa using abs_of_pos hR4pos) hp2)
      · have hp2 : p ^ 2 =
            (((tB ^ 2 / (4 * (((sqfRat B).natAbs : ℤ) : ℚ))) : ℚ) : ℂ) * Complex.I := by
          have e : (((tB ^ 2 / (4 * (((sqfRat B).natAbs : ℤ) : ℚ))) : ℚ) : ℂ) =
              (((tB : ℚ)) : ℂ) ^ 2 / (4 * (((sqfRat B).natAbs : ℤ) : ℂ)) := by
            simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul,
              Rat.cast_ofNat, Rat.cast_intCast]
          rw [hγeq2, hηv, hιv, e]
          ring
        exact hcontra (natAbs_eq_one_or_two_of_sq_eq_rat_mul_I hB htB0 hpK
          (c := tB ^ 2 / (4 * (((sqfRat B).natAbs : ℤ) : ℚ)))
          (ne_of_gt hR4pos) (Or.inl rfl)
          (by simpa using abs_of_pos hR4pos) hp2)
      · have hp2 : p ^ 2 =
            (((tB ^ 2 / (4 * (((sqfRat B).natAbs : ℤ) : ℚ))) : ℚ) : ℂ) * Complex.I := by
          have e : (((tB ^ 2 / (4 * (((sqfRat B).natAbs : ℤ) : ℚ))) : ℚ) : ℂ) =
              (((tB : ℚ)) : ℂ) ^ 2 / (4 * (((sqfRat B).natAbs : ℤ) : ℂ)) := by
            simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul,
              Rat.cast_ofNat, Rat.cast_intCast]
          rw [hγeq2, hηv, hιv, e]
          ring
        exact hcontra (natAbs_eq_one_or_two_of_sq_eq_rat_mul_I hB htB0 hpK
          (c := tB ^ 2 / (4 * (((sqfRat B).natAbs : ℤ) : ℚ)))
          (ne_of_gt hR4pos) (Or.inl rfl)
          (by simpa using abs_of_pos hR4pos) hp2)
      · have hp2 : p ^ 2 =
            ((-(tB ^ 2 / (4 * (((sqfRat B).natAbs : ℤ) : ℚ))) : ℚ) : ℂ) * Complex.I := by
          have e : ((-(tB ^ 2 / (4 * (((sqfRat B).natAbs : ℤ) : ℚ))) : ℚ) : ℂ) =
              -((((tB : ℚ)) : ℂ) ^ 2 / (4 * (((sqfRat B).natAbs : ℤ) : ℂ))) := by
            simp only [Rat.cast_neg, Rat.cast_div, Rat.cast_pow, Rat.cast_mul,
              Rat.cast_ofNat, Rat.cast_intCast]
          rw [hγeq2, hηv, hιv, e]
          ring
        exact hcontra (natAbs_eq_one_or_two_of_sq_eq_rat_mul_I hB htB0 hpK
          (c := -(tB ^ 2 / (4 * (((sqfRat B).natAbs : ℤ) : ℚ))))
          (neg_ne_zero.mpr (ne_of_gt hR4pos)) (Or.inl rfl)
          (by rw [abs_neg]; simpa using abs_of_pos hR4pos) hp2)

/-! ## Stage 5c: eighth powers of rationals in `Fcyc` at `s₂ = 3` -/

/-- **Named residual for eighth powers of `-B²`** (the
`|sqfRat B| ∈ {1,2}` case at `s₂ = 3`): the exact remaining
existential. -/
def powThreeNegSq83 (m n : ℕ) (k : ℤ) (B : ℚ) : Prop :=
  ((sqfRat B).natAbs = 1 ∨ (sqfRat B).natAbs = 2) ∧
    ∃ x : Fcyc m n k, x ^ 8 = -algebraMap ℚ (Fcyc m n k) (B ^ 2)

/-- **Arithmetic eighth-power predicate at `s₂ = 3`.**  No
existential over `Fcyc` except inside the named residual
`powThreeNegSq83`. -/
def powThreeArith83 (m n : ℕ) (k : ℤ) (a : ℚ) : Prop :=
  (∃ b : ℚ, a = b ^ 2 ∧ (pow2Arith83 m n b ∨ pow2Arith83 m n (-b))) ∨
    (∃ B : ℚ, a = -(B ^ 2) ∧ powThreeNegSq83 m n k B)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Eighth powers of rationals at `s₂ = 3`.**  For `8 ∣ 2l`
(no condition on `16 ∣ 2l` is needed for the forward
direction except through the residual): `a` is an eighth
power in `Fcyc` iff `powThreeArith83`.  In the `d = -1`
branch the forward direction uses Case I
(`sqfRat_natAbs_eq_one_or_two_of_pow_eight_neg_sq_cycloAdj`)
transported from `ℚ(ζ_{2l}) ⊆ ℂ`. -/
theorem exists_pow_eight_rat_iff_powThreeArith83 {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) {k0 : ℤ} (h8 : 8 ∣ 2 * Nat.lcm m n) {a : ℚ} (ha : a ≠ 0) :
    (∃ x : Fcyc m n k0, x ^ 8 = algebraMap ℚ (Fcyc m n k0) a) ↔
      powThreeArith83 m n k0 a := by
  classical
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  obtain ⟨s, hs0, hdecomp⟩ := exists_sqfRat_decomp ha
  by_cases hd1 : sqfRat a = 1
  · have ha_eq : a = s ^ 2 := by
      rw [hdecomp, hd1]
      simp
    constructor
    · intro h
      refine Or.inl ⟨s, ha_eq, ?_⟩
      have hrec := exists_pow_two_pow_succ_eq_sq_iff (F := Fcyc m n k0)
        (b := algebraMap ℚ (Fcyc m n k0) s) 2
      rw [ha_eq, map_pow] at h
      rcases hrec.mp h with h2 | h2
      · exact Or.inl ((exists_pow_four_rat_iff_pow2Arith hm hn hs0).mp h2)
      · obtain ⟨x, hx⟩ := h2
        refine Or.inr ((exists_pow_four_rat_iff_pow2Arith hm hn
          (neg_ne_zero.mpr hs0)).mp ⟨x, ?_⟩)
        rw [map_neg]
        exact hx
    · intro h
      rcases h with ⟨b, hb, hbcase⟩ | ⟨B, hB, -⟩
      · have hb0 : b ≠ 0 := fun hb0 => ha (by rw [hb, hb0]; simp)
        have e8 : ∀ x : Fcyc m n k0, x ^ 8 = (x ^ 4) ^ 2 := by
          intro x
          rw [← pow_mul]
        rcases hbcase with hb2 | hb2
        · obtain ⟨x, hx⟩ := (exists_pow_four_rat_iff_pow2Arith hm hn hb0).mpr hb2
          refine ⟨x, ?_⟩
          rw [hb, map_pow, e8, hx]
        · obtain ⟨x, hx⟩ := (exists_pow_four_rat_iff_pow2Arith hm hn
            (neg_ne_zero.mpr hb0)).mpr hb2
          refine ⟨x, ?_⟩
          rw [hb, map_pow, e8, hx, map_neg, neg_sq]
      · exfalso
        have hBne : B ≠ 0 := fun hB0 => ha (by rw [hB, hB0]; simp)
        have hsq : sqfRat a = -1 := by
          rw [hB, sqfRat_neg (pow_ne_zero 2 hBne), sqfRat_sq hBne]
        rw [hd1] at hsq
        norm_num at hsq
  · by_cases hdm1 : sqfRat a = -1
    · have ha_eq : a = -(s ^ 2) := by
        rw [hdecomp, hdm1]
        simp
      constructor
      · intro h
        obtain ⟨x, hx⟩ := h
        refine Or.inr ⟨s, ha_eq, ?_, ⟨x, ?_⟩⟩
        · obtain ⟨y, hymem, hy8⟩ := exists_pow_mem_cycloAdj_of_fcyc ⟨x, hx⟩
          have hy8' : y ^ 8 = -(((s : ℚ)) : ℂ) ^ 2 := by
            rw [ha_eq] at hy8
            push_cast at hy8
            linear_combination hy8
          exact sqfRat_natAbs_eq_one_or_two_of_pow_eight_neg_sq_cycloAdj
            (by omega : 2 * Nat.lcm m n ≠ 0) (zetaC_prim hl_ne) h8 hs0 hymem hy8'
        · rwa [← map_neg, ← ha_eq]
      · intro h
        rcases h with ⟨b, hb, -⟩ | ⟨B, hB, ⟨-, x, hx⟩⟩
        · exfalso
          have hb0 : b ≠ 0 := fun hb0 => ha (by rw [hb, hb0]; simp)
          have hsq : sqfRat a = 1 := by
            rw [hb]
            exact sqfRat_sq hb0
          rw [hdm1] at hsq
          norm_num at hsq
        · refine ⟨x, ?_⟩
          rw [hB, map_neg]
          exact hx
    · constructor
      · intro h
        exfalso
        obtain ⟨x, hx⟩ := h
        rcases sqfRat_eq_pm_one_of_exists_pow_two_pow (j := 3) hm hn ha
          (by norm_num) ⟨x, hx⟩ with hh | hh
        · exact hd1 hh
        · exact hdm1 hh
      · intro h
        rcases h with ⟨b, hb, -⟩ | ⟨B, hB, -⟩
        · exfalso
          apply hd1
          rw [hb]
          exact sqfRat_sq (fun hb0 => ha (by rw [hb, hb0]; simp))
        · exfalso
          have hBne : B ≠ 0 := fun hB0 => ha (by rw [hB, hB0]; simp)
          apply hdm1
          rw [hB, sqfRat_neg (pow_ne_zero 2 hBne), sqfRat_sq hBne]

/-! ## Stage 8: orders at `s₂ = 3` and assembly -/

/-- **Eighth powers of `2^E` at `s₂ = 3`:** iff `4 ∣ E`.
Via the recursion to fourth powers of `±2^(E/2)` and the
fourth-power classification (at `8 ∣ 2l` both signs work
exactly when `E/2` is even). -/
theorem exists_pow_eight_two_pow_iff {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k0 : ℤ} (hs3 : (2 * Nat.lcm m n).factorization 2 = 3) {E : ℕ} :
    (∃ x : Fcyc m n k0, x ^ 8 = algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ E)) ↔
      4 ∣ E := by
  classical
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have h8 : 8 ∣ 2 * Nat.lcm m n :=
    (Nat.Prime.pow_dvd_iff_le_factorization (k := 3) Nat.prime_two
      (mul_ne_zero (by norm_num) hl_ne)).mpr (by omega)
  have h4 : 4 ∣ 2 * Nat.lcm m n :=
    (Nat.Prime.pow_dvd_iff_le_factorization (k := 2) Nat.prime_two
      (mul_ne_zero (by norm_num) hl_ne)).mpr (by omega)
  -- Fourth powers of `±2^F` at `8 ∣ 2l`: true iff `F` even.
  have hpow2 : ∀ F : ℕ, (∃ x : Fcyc m n k0, x ^ 4 =
        algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ F)) ↔ Even F := by
    intro F
    constructor
    · intro h
      by_contra hF
      have hsqf : sqfRat ((2 : ℚ) ^ F) = 2 := by
        rw [sqfRat_pow_two, ite_eq_right hF]
      have h2 := (exists_pow_four_rat_iff_pow2Arith hm hn
        (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))).mp h
      obtain ⟨s', -, hcase⟩ := h2
      rcases hcase with ⟨h1, -⟩ | ⟨hm1, -⟩
      · rw [hsqf] at h1
        norm_num at h1
      · rw [hsqf] at hm1
        norm_num at hm1
    · intro hF
      have hsqf : sqfRat ((2 : ℚ) ^ F) = 1 := by
        rw [sqfRat_pow_two, ite_eq_left hF]
      apply (exists_pow_four_rat_iff_pow2Arith hm hn
        (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))).mpr
      refine ⟨(2 : ℚ) ^ (F / 2), ?_, Or.inl ⟨hsqf, Or.inl ?_⟩⟩
      · rw [hsqf]
        simp only [Int.cast_one, one_mul]
        rw [← pow_mul]
        congr 1
        have : F / 2 * 2 = F := Nat.div_mul_cancel (even_iff_two_dvd.mp hF)
        omega
      · -- (T-sq) for `2^(F/2)`: disc is `1` or `8`, both dividing `2l`.
        rw [ttest83]
        by_cases hj2 : Even (F / 2)
        · rw [sqfRat_pow_two, ite_eq_left hj2, quadDisc_one]
          simp
        · rw [sqfRat_pow_two, ite_eq_right hj2, quadDisc_two]
          exact h8
  have hpow2neg : ∀ F : ℕ, (∃ x : Fcyc m n k0, x ^ 4 =
        -algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ F)) ↔ Even F := by
    intro F
    have hneg : ∀ x : Fcyc m n k0, x ^ 4 =
        -algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ F) ↔
        x ^ 4 = algebraMap ℚ (Fcyc m n k0) (-((2 : ℚ) ^ F)) := by
      intro x
      rw [map_neg]
    constructor
    · intro h
      by_contra hF
      have hsqf : sqfRat (-((2 : ℚ) ^ F)) = -2 := by
        rw [sqfRat_neg (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)),
          sqfRat_pow_two, ite_eq_right hF]
      obtain ⟨x, hx⟩ := h
      have h2 := (exists_pow_four_rat_iff_pow2Arith hm hn
        (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)))).mp
        ⟨x, (hneg x).mp hx⟩
      obtain ⟨s', -, hcase⟩ := h2
      rcases hcase with ⟨h1, -⟩ | ⟨hm1, -⟩
      · rw [hsqf] at h1
        norm_num at h1
      · rw [hsqf] at hm1
        norm_num at hm1
    · intro hF
      have hsqf : sqfRat (-((2 : ℚ) ^ F)) = -1 := by
        rw [sqfRat_neg (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)),
          sqfRat_pow_two, ite_eq_left hF]
      have hpa : pow2Arith83 m n (-((2 : ℚ) ^ F)) := by
        refine ⟨(2 : ℚ) ^ (F / 2), ?_, Or.inr ⟨hsqf, h4, Or.inl ?_⟩⟩
        · rw [hsqf]
          simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
          rw [← pow_mul]
          congr 2
          have : F / 2 * 2 = F := Nat.div_mul_cancel (even_iff_two_dvd.mp hF)
          omega
        · -- (T-sq) for `2·2^(F/2) = 2^(F/2+1)`: disc `1` or `8`.
          have h2s : (2 : ℚ) * (2 : ℚ) ^ (F / 2) = (2 : ℚ) ^ (F / 2 + 1) := by
            rw [pow_succ]
            ring
          rw [ttest83, h2s, sqfRat_pow_two]
          by_cases hj2 : Even (F / 2 + 1)
          · rw [ite_eq_left hj2, quadDisc_one]
            simp
          · rw [ite_eq_right hj2, quadDisc_two]
            exact h8
      obtain ⟨x, hx⟩ := (exists_pow_four_rat_iff_pow2Arith hm hn
        (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)))).mpr hpa
      exact ⟨x, (hneg x).mpr hx⟩
  constructor
  · intro h
    -- `Even E` from the `sqfRat ∈ {±1}` obstruction, then `Even (E/2)`.
    have hEeven : Even E := by
      by_contra hE
      have hsqf : sqfRat ((2 : ℚ) ^ E) = 2 := by
        rw [sqfRat_pow_two, ite_eq_right hE]
      have hpm := sqfRat_eq_pm_one_of_exists_pow_two_pow (j := 3) hm hn
        (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)) (by norm_num) h
      rcases hpm with hh | hh <;> rw [hsqf] at hh <;> norm_num at hh
    obtain ⟨F, hFE⟩ := hEeven
    have hFdef : F = E / 2 := by omega
    have hrec := exists_pow_two_pow_succ_eq_sq_iff (F := Fcyc m n k0)
      (b := algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ F)) 2
    have hsq2 : ((2 : ℚ) ^ F) ^ 2 = (2 : ℚ) ^ E := by
      rw [hFE, pow_add, pow_two]
    rw [← hsq2, map_pow] at h
    have hF : Even F := by
      rcases hrec.mp h with h2 | h2
      · exact (hpow2 F).mp h2
      · exact (hpow2neg F).mp h2
    obtain ⟨j, hj⟩ := hF
    exact ⟨j, by omega⟩
  · intro h4E
    obtain ⟨j, hj⟩ := h4E
    have hEeven : Even E := ⟨2 * j, by omega⟩
    obtain ⟨F, hFE⟩ := hEeven
    have hF : Even F := ⟨j, by omega⟩
    obtain ⟨x, hx⟩ := (hpow2 F).mpr hF
    refine ⟨x, ?_⟩
    have hsq2 : ((2 : ℚ) ^ F) ^ 2 = (2 : ℚ) ^ E := by
      rw [hFE, pow_add, pow_two]
    rw [← hsq2, map_pow, ← hx, ← pow_mul]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **`ord₁` at `s₂ = 3`:** `2^max(0, v₂(m)-1)`. -/
theorem sInf_ord_one_eq_of_factorization_two_eq_three {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) {k0 : ℤ}
    (hs3 : (2 * Nat.lcm m n).factorization 2 = 3) :
    sInf {t : ℕ | 0 < t ∧ ∃ x : Fcyc m n k0,
        x ^ (2 ^ ((2 * Nat.lcm m n).factorization 2)) =
          (algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m))) ^ t} =
      2 ^ max 0 (m.factorization 2 - 1) := by
  classical
  set l := Nat.lcm m n with hldef
  have hl_ne : l ≠ 0 := by simp [hldef, Nat.lcm_eq_zero_iff, hm, hn]
  have hl2 : l.factorization 2 = 2 := by
    have hmul2 : (2 * l).factorization 2 = 1 + l.factorization 2 := by
      rw [Nat.factorization_mul (by norm_num) hl_ne]
      simp only [Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
        Finsupp.single_eq_same]
    have hs3' : (2 * l).factorization 2 = 3 := hs3
    omega
  have hA_le : m.factorization 2 ≤ 2 := by
    have hmax : l.factorization 2 = max (m.factorization 2) (n.factorization 2) := by
      rw [hldef, Nat.factorization_lcm hm hn]
      simp [Finsupp.sup_apply]
    rw [hl2] at hmax
    omega
  have he_m_ne : l / m ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hl_ne)
      (Nat.dvd_lcm_left m n)) (Nat.pos_of_ne_zero hm)).ne'
  have hfact_em : (l / m).factorization 2 = l.factorization 2 - m.factorization 2 := by
    rw [hldef, Nat.factorization_div (Nat.dvd_lcm_left m n)]
    simp
  have hcrit : ∀ t : ℕ, t ≠ 0 →
      ((∃ x : Fcyc m n k0, x ^ (2 ^ 3)
          = (algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (l / m))) ^ t) ↔
        2 ^ max 0 (m.factorization 2 - 1) ∣ t) := by
    intro t ht0
    have e1 : (algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (l / m))) ^ t =
        algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ (2 * (l / m) * t)) := by
      rw [← map_pow]
      congr 1
      rw [show (4 : ℚ) = (2 : ℚ) ^ 2 from by norm_num, ← pow_mul, ← pow_mul]
      congr 1
      ring
    have hEne : 2 * (l / m) * t ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) he_m_ne) ht0
    have hfactE : (2 * (l / m) * t).factorization 2 =
        1 + ((l.factorization 2 - m.factorization 2) + t.factorization 2) := by
      rw [Nat.factorization_mul (mul_ne_zero (by norm_num) he_m_ne) ht0,
        Nat.factorization_mul (by norm_num) he_m_ne]
      have h2f : (2 : ℕ).factorization 2 = 1 := by
        simp [Nat.Prime.factorization_self Nat.prime_two]
      simp only [Finsupp.add_apply, h2f, hfact_em, add_assoc]
    rw [e1]
    show (∃ x : Fcyc m n k0, x ^ 8 =
        algebraMap ℚ (Fcyc m n k0) ((2 : ℚ) ^ (2 * (l / m) * t))) ↔ _
    rw [exists_pow_eight_two_pow_iff hm hn hs3]
    show ((2 : ℕ) ^ 2 ∣ 2 * (l / m) * t) ↔ _
    rw [(Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hEne),
      Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ht0, hfactE, hl2]
    omega
  have hmem : 2 ^ max 0 (m.factorization 2 - 1) ∈
      {t : ℕ | 0 < t ∧ ∃ x : Fcyc m n k0,
        x ^ (2 ^ ((2 * l).factorization 2)) =
          (algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (l / m))) ^ t} := by
    refine ⟨pow_pos (by norm_num) _, ?_⟩
    rw [hs3]
    exact (hcrit _ (pow_pos (by norm_num) _).ne').mpr dvd_rfl
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨_, hmem⟩
    intro t ht
    rw [hs3] at ht
    exact Nat.le_of_dvd ht.1 ((hcrit t ht.1.ne').mp ht.2)

/-- The relative-order test at `s₂ = 3`: some division exponent
`i < 8` makes `a₂ᵗ/a₁ⁱ` an eighth power (arithmetic form). -/
def powThreeCond83 (m n : ℕ) (k : ℤ) (t : ℕ) : Prop :=
  ∃ i : ℕ, i < 8 ∧ powThreeArith83 m n k
    ((((k : ℤ) : ℚ) ^ (Nat.lcm m n / n)) ^ t / ((4 : ℚ) ^ (Nat.lcm m n / m)) ^ i)

/-- Equivalence of the relative test with the `Fcyc` form
`a₂ᵗ = c⁸·a₁ⁱ`. -/
theorem powThreeCond83_iff {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k0 : ℤ}
    (hk : k0 ≠ 0) (hs3 : (2 * Nat.lcm m n).factorization 2 = 3) (t : ℕ) :
    powThreeCond83 m n k0 t ↔
      ∃ i : ℕ, i < 8 ∧ ∃ c : Fcyc m n k0,
        (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ t =
          c ^ 8 * (algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m))) ^ i := by
  classical
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have h8 : 8 ∣ 2 * Nat.lcm m n :=
    (Nat.Prime.pow_dvd_iff_le_factorization (k := 3) Nat.prime_two
      (mul_ne_zero (by norm_num) hl_ne)).mpr (by omega)
  have hkQ : (((k0 : ℤ)) : ℚ) ≠ 0 := by exact_mod_cast hk
  have h4Q : ((4 : ℚ) ^ (Nat.lcm m n / m)) ≠ 0 := by positivity
  have ha1F : algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr h4Q
  have hrat_ne : ∀ i : ℕ,
      ((((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) ^ t /
        ((4 : ℚ) ^ (Nat.lcm m n / m)) ^ i) ≠ 0 :=
    fun i => div_ne_zero (pow_ne_zero _ (pow_ne_zero _ hkQ))
      (pow_ne_zero _ h4Q)
  have hratF : ∀ i : ℕ, algebraMap ℚ (Fcyc m n k0)
        ((((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) ^ t /
          ((4 : ℚ) ^ (Nat.lcm m n / m)) ^ i) =
      (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ t /
        (algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m))) ^ i := by
    intro i
    simp only [map_div₀, map_pow]
  constructor
  · rintro ⟨i, hi8, hcond⟩
    obtain ⟨c, hc⟩ := (exists_pow_eight_rat_iff_powThreeArith83 hm hn h8
      (hrat_ne i)).mpr hcond
    refine ⟨i, hi8, c, ?_⟩
    rw [hratF i] at hc
    rw [hc, div_mul_cancel₀ _ (pow_ne_zero i ha1F)]
  · rintro ⟨i, hi8, c, hc⟩
    refine ⟨i, hi8, ?_⟩
    apply (exists_pow_eight_rat_iff_powThreeArith83 hm hn h8 (hrat_ne i)).mp
    refine ⟨c, ?_⟩
    rw [hratF i, eq_div_iff (pow_ne_zero i ha1F)]
    exact hc.symm

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **`ord₂rel` at `s₂ = 3`:** the least `t ∈ {1,2,4,8}` passing
the relative test.  The minimality argument (`t₀ ∣ 8`) is the
division-with-remainder adjustment by powers of `a₁`. -/
theorem sInf_ord_two_rel_eq_of_factorization_two_eq_three {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) {k0 : ℤ} (hk : k0 ≠ 0)
    (hs3 : (2 * Nat.lcm m n).factorization 2 = 3) :
    sInf {t : ℕ | 0 < t ∧ ∃ i : ℕ,
        i < 2 ^ ((2 * Nat.lcm m n).factorization 2) ∧ ∃ c : Fcyc m n k0,
          (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ t =
            c ^ (2 ^ ((2 * Nat.lcm m n).factorization 2)) *
              (algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m))) ^ i} =
      (if powThreeCond83 m n k0 1 then 1
       else if powThreeCond83 m n k0 2 then 2
       else if powThreeCond83 m n k0 4 then 4
       else 8) := by
  classical
  set A1 : Fcyc m n k0 :=
    algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m)) with hA1def
  set A2 : Fcyc m n k0 :=
    algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n)) with hA2def
  have hA1ne : A1 ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr (by positivity)
  have hA2ne : A2 ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr
      (pow_ne_zero _ (by exact_mod_cast hk))
  -- The set in `2^3` form.
  set S : Set ℕ := {t : ℕ | 0 < t ∧ ∃ i : ℕ, i < 8 ∧ ∃ c : Fcyc m n k0,
    A2 ^ t = c ^ 8 * A1 ^ i} with hSdef
  have hSeq : {t : ℕ | 0 < t ∧ ∃ i : ℕ,
        i < 2 ^ ((2 * Nat.lcm m n).factorization 2) ∧ ∃ c : Fcyc m n k0,
          (algebraMap ℚ (Fcyc m n k0) (((k0 : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ t =
            c ^ (2 ^ ((2 * Nat.lcm m n).factorization 2)) *
              (algebraMap ℚ (Fcyc m n k0) ((4 : ℚ) ^ (Nat.lcm m n / m))) ^ i} = S := by
    ext t
    rw [hs3]
    simp only [hSdef, hA1def, hA2def, Set.mem_setOf_eq]
    constructor
    · rintro ⟨ht, i, hi, c, hc⟩
      refine ⟨ht, i, by exact hi, c, ?_⟩
      have e8 : (2 : ℕ) ^ 3 = 8 := rfl
      rw [e8] at hc
      exact hc
    · rintro ⟨ht, i, hi, c, hc⟩
      refine ⟨ht, i, by exact hi, c, ?_⟩
      have e8 : (2 : ℕ) ^ 3 = 8 := rfl
      rw [e8]
      exact hc
  rw [hSeq]
  set t0 := sInf S with ht0def
  have hcond : ∀ t : ℕ, t ≠ 0 → (powThreeCond83 m n k0 t ↔ t ∈ S) := by
    intro t ht
    constructor
    · intro h
      obtain ⟨i, hi8, c, hc⟩ := (powThreeCond83_iff hm hn hk hs3 t).mp h
      exact ⟨Nat.pos_of_ne_zero ht, i, hi8, c, hc⟩
    · intro h
      obtain ⟨-, i, hi8, c, hc⟩ := h
      exact (powThreeCond83_iff hm hn hk hs3 t).mpr ⟨i, hi8, c, hc⟩
  have h8S : 8 ∈ S := ⟨by norm_num, 0, by norm_num, A2, by simp⟩
  have ht0mem : t0 ∈ S := Nat.sInf_mem ⟨8, h8S⟩
  have ht0pos : 0 < t0 := ht0mem.1
  have ht0mem' := ht0mem
  obtain ⟨-, i0, hi0, c, hc⟩ := ht0mem'
  have hc0 : c ≠ 0 := by
    intro hc0
    rw [hc0] at hc
    simp only [zero_pow (by norm_num : (8 : ℕ) ≠ 0), zero_mul] at hc
    exact pow_ne_zero _ hA2ne hc
  have h8eq : 8 = t0 * (8 / t0) + 8 % t0 := (Nat.div_add_mod 8 t0).symm
  have hrlt : 8 % t0 < t0 := Nat.mod_lt 8 ht0pos
  have hr0 : 8 % t0 = 0 := by
    by_contra hr0
    have hkey : A2 ^ 8 = (c ^ (8 / t0)) ^ 8 * A1 ^ (i0 * (8 / t0)) * A2 ^ (8 % t0) := by
      have e1 : A2 ^ 8 = A2 ^ (t0 * (8 / t0)) * A2 ^ (8 % t0) := by
        nth_rewrite 1 [h8eq]
        rw [pow_add]
      have e2 : A2 ^ (t0 * (8 / t0)) = (c ^ (8 / t0)) ^ 8 * A1 ^ (i0 * (8 / t0)) := by
        have ec : (c ^ 8) ^ (8 / t0) = (c ^ (8 / t0)) ^ 8 := by
          rw [← pow_mul, ← pow_mul, mul_comm 8 (8 / t0)]
        rw [pow_mul, hc, mul_pow, ec, ← pow_mul A1 i0 (8 / t0)]
      rw [e1, e2]
    have hA2r : A2 ^ (8 % t0) = (A2 / (c ^ (8 / t0))) ^ 8 / A1 ^ (i0 * (8 / t0)) := by
      rw [eq_div_iff (pow_ne_zero _ hA1ne), div_pow,
        eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hc0))]
      linear_combination -hkey
    have hdiv8 : 8 * ((i0 * (8 / t0)) / 8) + (i0 * (8 / t0)) % 8 = i0 * (8 / t0) :=
      Nat.div_add_mod _ _
    have hi'lt : (i0 * (8 / t0)) % 8 < 8 := Nat.mod_lt _ (by norm_num)
    by_cases hi'0 : (i0 * (8 / t0)) % 8 = 0
    · have hform : A2 ^ (8 % t0) =
          ((A2 / (c ^ (8 / t0))) / A1 ^ ((i0 * (8 / t0)) / 8)) ^ 8 * A1 ^ 0 := by
        have e : A1 ^ (i0 * (8 / t0)) = (A1 ^ ((i0 * (8 / t0)) / 8)) ^ 8 := by
          rw [← pow_mul]
          congr 1
          omega
        rw [hA2r, e]
        simp only [div_pow]
        simp
      have hrS : 8 % t0 ∈ S :=
        ⟨Nat.pos_of_ne_zero hr0, 0, by norm_num,
          (A2 / (c ^ (8 / t0))) / A1 ^ ((i0 * (8 / t0)) / 8), hform⟩
      have hle := Nat.sInf_le hrS
      omega
    · have hform : A2 ^ (8 % t0) =
          ((A2 / (c ^ (8 / t0))) / A1 ^ ((i0 * (8 / t0)) / 8 + 1)) ^ 8 *
            A1 ^ (8 - (i0 * (8 / t0)) % 8) := by
        have e2 : (A1 ^ ((i0 * (8 / t0)) / 8 + 1)) ^ 8 =
            A1 ^ (i0 * (8 / t0)) * A1 ^ (8 - (i0 * (8 / t0)) % 8) := by
          rw [← pow_mul,
            show ((i0 * (8 / t0)) / 8 + 1) * 8 =
              i0 * (8 / t0) + (8 - (i0 * (8 / t0)) % 8) by omega, pow_add]
        rw [hA2r]
        simp only [div_pow]
        rw [e2]
        field_simp [pow_ne_zero (i0 * (8 / t0)) hA1ne,
          pow_ne_zero (8 - (i0 * (8 / t0)) % 8) hA1ne]
      have hrS : 8 % t0 ∈ S :=
        ⟨Nat.pos_of_ne_zero hr0, 8 - (i0 * (8 / t0)) % 8, by omega,
          (A2 / (c ^ (8 / t0))) / A1 ^ ((i0 * (8 / t0)) / 8 + 1), hform⟩
      have hle := Nat.sInf_le hrS
      omega
  have ht0dvd8 : t0 ∣ 8 := ⟨8 / t0, by omega⟩
  have ht0vals : t0 = 1 ∨ t0 = 2 ∨ t0 = 4 ∨ t0 = 8 := by
    obtain ⟨j, hj3, ht0eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show t0 ∣ 2 ^ 3 from ht0dvd8)
    interval_cases j
    · exact Or.inl (by rw [ht0eq]; norm_num)
    · exact Or.inr (Or.inl (by rw [ht0eq]; norm_num))
    · exact Or.inr (Or.inr (Or.inl (by rw [ht0eq]; norm_num)))
    · exact Or.inr (Or.inr (Or.inr (by rw [ht0eq]; norm_num)))
  have hcond_of_t0 : ∀ {t : ℕ}, t0 = t → t ≠ 0 → powThreeCond83 m n k0 t := by
    intro t ht0eq ht
    apply (hcond t ht).mpr
    rwa [ht0eq] at ht0mem
  have hle_of_cond : ∀ {t : ℕ}, t ≠ 0 → powThreeCond83 m n k0 t → t0 ≤ t := by
    intro t ht hc
    exact Nat.sInf_le ((hcond t ht).mp hc)
  rcases ht0vals with ht0eq | ht0eq | ht0eq | ht0eq
  · rw [ht0eq, ite_eq_left (hcond_of_t0 ht0eq (by norm_num))]
  · have hn1 : ¬ powThreeCond83 m n k0 1 := by
      intro hc
      have hle := hle_of_cond (by norm_num) hc
      omega
    rw [ht0eq, ite_eq_right hn1, ite_eq_left (hcond_of_t0 ht0eq (by norm_num))]
  · have hn1 : ¬ powThreeCond83 m n k0 1 := by
      intro hc
      have hle := hle_of_cond (by norm_num) hc
      omega
    have hn2 : ¬ powThreeCond83 m n k0 2 := by
      intro hc
      have hle := hle_of_cond (by norm_num) hc
      omega
    rw [ht0eq, ite_eq_right hn1, ite_eq_right hn2,
      ite_eq_left (hcond_of_t0 ht0eq (by norm_num))]
  · have hn1 : ¬ powThreeCond83 m n k0 1 := by
      intro hc
      have hle := hle_of_cond (by norm_num) hc
      omega
    have hn2 : ¬ powThreeCond83 m n k0 2 := by
      intro hc
      have hle := hle_of_cond (by norm_num) hc
      omega
    have hn4 : ¬ powThreeCond83 m n k0 4 := by
      intro hc
      have hle := hle_of_cond (by norm_num) hc
      omega
    rw [ht0eq, ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn4]

/-! ## Assembly: `d2arithGeneral` and the general formula -/

/-- **The general arithmetic 2-part.** At `s₂ ≤ 2` it is Phase 73's
`d2arith` (regression below); at `s₂ = 3` it is the explicit
formula `2^max(0,v₂(m)-1)` times the relative test in
`{1,2,4,8}` (with the named residual `powThreeNegSq83` inside
`powThreeCond83` for `k < 0`); at `s₂ ≥ 4` it is Phase 81's
`sInf` form (named residual: a closed `2^(s₂)`-power criterion
in `Fcyc` for `s₂ ≥ 4`). -/
noncomputable def d2arithGeneral (m n : ℕ) (k : ℤ) : ℕ :=
  if (2 * Nat.lcm m n).factorization 2 = 1 then d2arith m n k
  else if (2 * Nat.lcm m n).factorization 2 = 2 then d2arith m n k
  else if (2 * Nat.lcm m n).factorization 2 = 3 then
    2 ^ max 0 (m.factorization 2 - 1) *
      (if powThreeCond83 m n k 1 then 1
       else if powThreeCond83 m n k 2 then 2
       else if powThreeCond83 m n k 4 then 4
       else 8)
  else
    sInf {t : ℕ | 0 < t ∧ ∃ x : Fcyc m n k,
        x ^ (2 ^ ((2 * Nat.lcm m n).factorization 2)) =
          (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (Nat.lcm m n / m))) ^ t} *
      sInf {t : ℕ | 0 < t ∧ ∃ i : ℕ,
        i < 2 ^ ((2 * Nat.lcm m n).factorization 2) ∧ ∃ c : Fcyc m n k,
          (algebraMap ℚ (Fcyc m n k) (((k : ℤ) : ℚ) ^ (Nat.lcm m n / n))) ^ t =
            c ^ (2 ^ ((2 * Nat.lcm m n).factorization 2)) *
              (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (Nat.lcm m n / m))) ^ i}

/-- Regression at `s₂ = 1`: `d2arithGeneral = d2arith`. -/
theorem d2arithGeneral_eq_d2arith_of_factorization_two_eq_one {m n : ℕ}
    {k : ℤ} (hs1 : (2 * Nat.lcm m n).factorization 2 = 1) :
    d2arithGeneral m n k = d2arith m n k := by
  unfold d2arithGeneral
  rw [ite_eq_left hs1]

/-- Regression at `s₂ = 2`: `d2arithGeneral = d2arith`. -/
theorem d2arithGeneral_eq_d2arith_of_factorization_two_eq_two {m n : ℕ}
    {k : ℤ} (hs2 : (2 * Nat.lcm m n).factorization 2 = 2) :
    d2arithGeneral m n k = d2arith m n k := by
  unfold d2arithGeneral
  rw [ite_eq_right (by rw [hs2]; norm_num), ite_eq_left hs2]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Two-step formula, all `s₂`** (`finrank_twoStep_general`
evaluated): the 2-part degree equals `d2arithGeneral` —
Phase 73's `d2arith` at `s₂ ≤ 2`, the explicit `s₂ = 3`
formula, and Phase 81's `sInf` form at `s₂ ≥ 4`. -/
theorem finrank_twoStep_eq_arith_general {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)] :
    Module.finrank (Fcyc m n k)
        (IntermediateField.adjoin (Fcyc m n k)
          {alphaK m n k ^ (2 * Nat.lcm m n /
              2 ^ ((2 * Nat.lcm m n).factorization 2)),
           betaK m n k ^ (2 * Nat.lcm m n /
              2 ^ ((2 * Nat.lcm m n).factorization 2))}) =
      d2arithGeneral m n k := by
  classical
  by_cases hs1 : (2 * Nat.lcm m n).factorization 2 = 1
  · rw [finrank_twoStep_eq_d2arith_of_factorization_two_eq_one hm hn hk hs1,
      d2arithGeneral_eq_d2arith_of_factorization_two_eq_one hs1]
  by_cases hs2 : (2 * Nat.lcm m n).factorization 2 = 2
  · rw [finrank_twoStep_eq_d2arith_of_factorization_two_eq_two hm hn hk hs2,
      d2arithGeneral_eq_d2arith_of_factorization_two_eq_two hs2]
  by_cases hs3 : (2 * Nat.lcm m n).factorization 2 = 3
  · rw [finrank_twoStep_general hm hn hk]
    unfold d2arithGeneral
    rw [ite_eq_right hs1, ite_eq_right hs2, ite_eq_left hs3]
    congr 1
    · exact sInf_ord_one_eq_of_factorization_two_eq_three hm hn hs3
    · exact sInf_ord_two_rel_eq_of_factorization_two_eq_three hm hn hk hs3
  · rw [finrank_twoStep_general hm hn hk]
    unfold d2arithGeneral
    rw [ite_eq_right hs1, ite_eq_right hs2, ite_eq_right hs3]

/-- **Regression at `v₂(2l) ≤ 2`:** both sides are Phase 73's
`d2arith` (via Phase 81's `s₂ ≤ 2` corollaries). -/
theorem finrank_twoStep_eq_d2arithGeneral_of_factorization_two_le_two
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hsle : (2 * Nat.lcm m n).factorization 2 ≤ 2) :
    Module.finrank (Fcyc m n k)
        (IntermediateField.adjoin (Fcyc m n k)
          {alphaK m n k ^ (2 * Nat.lcm m n /
              2 ^ ((2 * Nat.lcm m n).factorization 2)),
           betaK m n k ^ (2 * Nat.lcm m n /
              2 ^ ((2 * Nat.lcm m n).factorization 2))}) =
      d2arithGeneral m n k := by
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hsge : 1 ≤ (2 * Nat.lcm m n).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (mul_ne_zero (by norm_num) hl_ne)
      (dvd_mul_right 2 _)
  rcases (by omega : (2 * Nat.lcm m n).factorization 2 = 1 ∨
      (2 * Nat.lcm m n).factorization 2 = 2) with hs | hs
  · rw [finrank_twoStep_eq_d2arith_of_factorization_two_eq_one hm hn hk hs,
      d2arithGeneral_eq_d2arith_of_factorization_two_eq_one hs]
  · rw [finrank_twoStep_eq_d2arith_of_factorization_two_eq_two hm hn hk hs,
      d2arithGeneral_eq_d2arith_of_factorization_two_eq_two hs]

/-- **Headline: general degree formula, all `s₂`.** For general
`m, n ≠ 0`, `k ≠ 0`, under `hr`:
`[K_{m,n} : ℚ] = φ(2l) · oddPart(m) · oddPart(n) · d2arithGeneral`.
At `s₂ ≤ 2` this is `d2arith` (Phase 73/81); at `s₂ = 3` it is
the explicit formula of this phase (complete for `k > 0`, and
for `k < 0` outside the named residual `powThreeNegSq83`); at
`s₂ ≥ 4` the `d2arithGeneral` factor is Phase 81's `sInf` form. -/

theorem finrank_KMN_eq_arithComplete_general {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    Module.finrank ℚ (KMN m n k) =
      (2 * Nat.lcm m n).totient * oddPart m * oddPart n * d2arithGeneral m n k := by
  rw [finrank_KMN_eq_general hm hn hk hr,
    finrank_twoStep_eq_arith_general hm hn hk]

end ProofGen.Erdos479
