module

public import ProofGen.Erdos479.Phase84NegSq

/-! # Erdős Problem 479: Phase 85 — General `2^j`-power criterion, all `s₂`

Phase 83 (`exists_pow_four_rat_iff_pow2Arith`) classified fourth
powers of rationals in `Fcyc = ℚ(ζ_{2l})`, and Phase 84 closed the
eighth-power residual at `s₂ = 3`.  This phase gives a uniform
criterion for `2^j`-th powers of rationals in `Fcyc` for **every**
`j`, and evaluates the two-step `2`-part (`finrank_twoStep_general`,
Phase 81) through it for all `s₂`.

## The criterion

`PowTwoArith85 m n k j a` is defined by recursion on `j`:

* `j = 0`: `True` (witness `x = a`);
* `j = 1`: Phase 71's `(T-sq)` test `ttest83 m n a`;
* `j + 2` (`j ≥ 0`): the Phase 83 recursion
  `∃ s, a = s² ∧ (P_{j+1} s ∨ P_{j+1} (-s))` (the `d = 1` branch,
  complete for all `j` by induction), or `a = -s²` with the
  negative-square part at level `j + 2` (`NegSq85_two` /
  `NegSq85_three` / the inline level-`≥ 4` disjunction):
  * level `2`: `4 ∣ 2l ∧ (ttest (2s) ∨ ttest (-(2s)))`
    (Phase 83, complete);
  * level `3`: the explicit arithmetic condition
    `∃ r, s = ±r² ∧ 16 ∣ 2l ∧ ttest r`, **or** the named residual
    `powNegResidual85` (`|sqfRat s| = 2`, `16 ∣ 2l`, and the
    `Fcyc` existential itself).  Phase 84 kills the residual when
    `16 ∤ 2l`; at `16 ∣ 2l` with `|sqfRat s| = 2` it is open
    (the `√(1+i)`-type obstruction at higher `2`-power level);
  * level `≥ 4`: the explicit condition
    `∃ r, s = ±r² ∧ 2^{j+1} ∣ 2l ∧ P_{j-2} r` (proved sufficient:
    `x = u·ζ_{2^{j+1}}` with `u^{2^{j-2}} = r`), **or** the named
    residual `powNegResidual85` (`|sqfRat s| ∈ {1, 2}` and the
    `Fcyc` existential).  Necessity of the explicit condition at
    level `≥ 4` (primitive-root maximality `2^{j+1} ∣ 2l` from
    `σ(x)/x` being a primitive `2^{j+1}`-th root, plus
    impossibility for `|sqfRat s| = 2`) is **open** and is exactly
    the residual.

For `j ≥ 2` and `sqfRat a ∉ {±1}` both sides are false (Phase 83
obstruction).  The main theorem
`exists_pow_two_pow_rat_iff_powTwoArith85` proves
`(∃ x ∈ Fcyc, x^(2^j) = a) ↔ PowTwoArith85 m n k j a` for all `j`
and `a ≠ 0`, with the residuals above isolated inside
negative-square part.  At `s₂ ≤ 3` no residual can occur
(`16 ∣ 2l` already forces `s₂ ≥ 4` where the level-`3` residual
lives, and levels `≥ 4` need `j ≥ 4`), so there the criterion is
fully arithmetic; regressions: level `2` is Phase 83's
`pow2Arith83`, level `3` at `s₂ = 3` is Phase 84's
`powThreeArith84`.

## Headline

`d2arithAll` is the uniform `sInf` form of Phase 81's two orders
with `PowTwoArith85` tests in place of the `Fcyc` existentials
(no case split on `s₂` in the statement), and
`finrank_KMN_eq_arithComplete_all` proves
`[K_{m,n} : ℚ] = φ(2l) · oddPart(m) · oddPart(n) · d2arithAll`
for all `s₂`.  Regressions: `d2arithAll = d2arith` at `s₂ ≤ 2`
and `= d2arithThree84` at `s₂ = 3` (by cancellation against the
Phase 73/84 headlines).  For `s₂ ≥ 4`, `d2arithAll` still
contains the named residual `powNegResidual85` inside
`PowTwoArith85` at the `d = -1` branch; that residual is the
exact remaining gap for a fully arithmetic `s₂ ≥ 4` formula.

Descent at `2` (brief item L2) is not re-proved: Phase 81's
`finrank_twoStep_general` already descends at `q = 2` via the
`q`-general `finrank_adjoin_pair_pow_descent`, so the orders
above are over `Fcyc` from the start.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open scoped NumberField Topology

/-! ## The recursive criterion -/

/-- Negative-square part at level `2` (Phase 83, complete). -/
def NegSq85_two (m n : ℕ) (s : ℚ) : Prop :=
  4 ∣ 2 * Nat.lcm m n ∧ (ttest83 m n (2 * s) ∨ ttest83 m n (-(2 * s)))

/-- Negative-square part at level `3`: the explicit condition
(`s = ±r²`, `16 ∣ 2l`, `√r ∈ Fcyc` by `(T-sq)`), or the named
residual (`|sqfRat s| = 2`, `16 ∣ 2l`, `Fcyc` existential;
Phase 84 shows the residual is vacuous when `16 ∤ 2l`). -/
def NegSq85_three (m n : ℕ) (k : ℤ) (s : ℚ) : Prop :=
  (∃ r : ℚ, (s = r ^ 2 ∨ s = -(r ^ 2)) ∧ 16 ∣ 2 * Nat.lcm m n ∧
      ttest83 m n r) ∨
    ((sqfRat s).natAbs = 2 ∧ 16 ∣ 2 * Nat.lcm m n ∧
      ∃ x : Fcyc m n k, x ^ 8 = algebraMap ℚ (Fcyc m n k) (-(s ^ 2)))

/-- **General `2^j`-power criterion** (recursive form): `a ≠ 0` is a
`2^j`-th power in `Fcyc` iff this holds (main theorem below).  The
`d = -1` branch at level `≥ 4` (inner match case `j'+2`, level
`j'+4`) is the explicit condition
`∃ r, s = ±r² ∧ 2^{j'+5} ∣ 2l ∧ P_{j'+2} r` (proved sufficient),
or the named residual (`|sqfRat s| ∈ {1, 2}` and the `Fcyc`
existential); see the file header. -/
def PowTwoArith85 (m n : ℕ) (k : ℤ) : ℕ → ℚ → Prop
  | 0, _ => True
  | 1, a => ttest83 m n a
  | (j + 2), a =>
      (∃ s : ℚ, a = s ^ 2 ∧
        (PowTwoArith85 m n k (j + 1) s ∨ PowTwoArith85 m n k (j + 1) (-s))) ∨
      (∃ s : ℚ, a = -(s ^ 2) ∧ (match j with
        | 0 => NegSq85_two m n s
        | 1 => NegSq85_three m n k s
        | (j' + 2) =>
            (∃ r : ℚ, (s = r ^ 2 ∨ s = -(r ^ 2)) ∧
              2 ^ (j' + 5) ∣ 2 * Nat.lcm m n ∧
              PowTwoArith85 m n k (j' + 2) r) ∨
            (((sqfRat s).natAbs = 1 ∨ (sqfRat s).natAbs = 2) ∧
              ∃ x : Fcyc m n k, x ^ (2 ^ (j' + 4)) =
                algebraMap ℚ (Fcyc m n k) (-(s ^ 2)))))

theorem powTwoArith85_zero (m n : ℕ) (k : ℤ) (a : ℚ) :
    PowTwoArith85 m n k 0 a ↔ True := Iff.rfl

theorem powTwoArith85_one (m n : ℕ) (k : ℤ) (a : ℚ) :
    PowTwoArith85 m n k 1 a ↔ ttest83 m n a := Iff.rfl

/-! ## Primitive `2^j`-th roots in `Fcyc` -/

/-- A primitive `2^{j+1}`-th root raised to `2^j` is `-1`. -/
theorem prim_two_pow_succ_pow_eq_neg_one85 {F : Type*} [Field F] {ζ : F} {j : ℕ}
    (hζ : IsPrimitiveRoot ζ (2 ^ (j + 1))) : ζ ^ (2 ^ j) = -1 := by
  have hsq : (ζ ^ (2 ^ j)) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ, pow_succ]
    exact hζ.pow_eq_one
  rcases sq_eq_one_iff.mp hsq with h | h
  · exfalso
    have hdvd := hζ.dvd_of_pow_eq_one (2 ^ j) h
    have hle := Nat.le_of_dvd (pow_pos (by norm_num) j) hdvd
    rw [pow_succ] at hle
    have hpos : 0 < 2 ^ j := pow_pos (by norm_num) j
    omega
  · exact h

/-- `Fcyc` contains a primitive `2^j`-th root when `2^j ∣ 2l`. -/
theorem exists_prim_root_pow_two_fcyc85 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k0 : ℤ} {j : ℕ} (hdvd : 2 ^ j ∣ 2 * Nat.lcm m n) :
    ∃ ζ : Fcyc m n k0, IsPrimitiveRoot ζ (2 ^ j) := by
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  set ζF : Fcyc m n k0 :=
    ⟨zetaK m n k0, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    with hζFdef
  have hζprim : IsPrimitiveRoot ζF (2 * Nat.lcm m n) := by
    constructor
    · apply Subtype.ext
      show (zetaK m n k0) ^ (2 * Nat.lcm m n) = 1
      exact (zetaK_prim hm hn k0).pow_eq_one
    · intro t ht
      apply (zetaK_prim hm hn k0).dvd_of_pow_eq_one
      have h2 := congrArg Subtype.val ht
      simpa using h2
  exact ⟨ζF ^ (2 * Nat.lcm m n / 2 ^ j),
    hζprim.pow (by positivity) (Nat.div_mul_cancel hdvd).symm⟩

/-! ## Level `2`: fourth powers of `-s²` (Phase 83 form) -/

/-- `sqfRat (-(s^2)) = -1` for `s ≠ 0`. -/
theorem sqfRat_neg_sq85 {s : ℚ} (hs : s ≠ 0) : sqfRat (-(s ^ 2)) = -1 := by
  rw [sqfRat_neg (pow_ne_zero 2 hs), sqfRat_sq hs]

/-- Level-`2` negative-square criterion: `-s²` is a fourth power in
`Fcyc` iff `NegSq85_two` (from Phase 83's `pow2Arith83`). -/
theorem exists_pow_four_neg_sq_iff85 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k0 : ℤ} {s : ℚ} (hs : s ≠ 0) :
    (∃ x : Fcyc m n k0, x ^ 4 = algebraMap ℚ (Fcyc m n k0) (-(s ^ 2))) ↔
      NegSq85_two m n s := by
  have hsqf : sqfRat (-(s ^ 2)) = -1 := sqfRat_neg_sq85 hs
  have hne : (-(s ^ 2) : ℚ) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hs)
  constructor
  · intro h
    obtain ⟨s', hs', hcase⟩ :=
      (exists_pow_four_rat_iff_pow2Arith hm hn hne).mp h
    have hs'2 : s' ^ 2 = s ^ 2 := by
      have h1 : (-(s ^ 2) : ℚ) = -(s' ^ 2) := by
        rw [hs', hsqf]
        simp
      exact (neg_inj.mp h1).symm
    have hss : s' = s ∨ s' = -s := sq_eq_sq_iff_eq_or_eq_neg.mp hs'2
    rcases hcase with ⟨h1, -⟩ | ⟨-, h4, htest⟩
    · rw [hsqf] at h1
      norm_num at h1
    · refine ⟨h4, ?_⟩
      rcases htest with ht | ht <;> rcases hss with hss | hss
      · rw [hss] at ht; exact Or.inl ht
      · refine Or.inr ?_
        rw [hss] at ht
        have e : (2 : ℚ) * (-s) = -(2 * s) := by ring
        rwa [e] at ht
      · rw [hss] at ht; exact Or.inr ht
      · refine Or.inl ?_
        rw [hss] at ht
        have e1 : (-(2 * (-s)) : ℚ) = 2 * s := by ring
        rwa [e1] at ht
  · rintro ⟨h4, htest⟩
    apply (exists_pow_four_rat_iff_pow2Arith hm hn hne).mpr
    refine ⟨s, ?_, Or.inr ⟨hsqf, h4, htest⟩⟩
    rw [hsqf]
    simp

/-! ## Descent at `t = 3`: no square root of `r·η` in `ℚ(ζ_{8m})` -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Descent lemma (level `3`).** Let `m` be odd, `ζ` a primitive
`8m`-th root, `η` a primitive `8`-th root, `0 ≠ r ∈ ℚ`.  There is
no `w ∈ ℚ(ζ_{8m})` with `w² = r·η`: writing `w = A + βρ₀` over
`E = ℚ(ζ_{4m})` (`ρ₀ = ζ^m`, `ρ₀ ∉ E` by `(T-sq)` at `2`), the
coefficient of `ρ₀` in `w² = r·η` forces `(2β²/y₁)² = ρ₀²` with
`2β²/y₁ ∈ E`, i.e. `ρ₀ ∈ E`, contradiction.  (Adapted from Phase
84's `|sqfRat B| = 1` descent.) -/
theorem false_of_sq_eq_rat_mul_prim8_mem_cycloAdj85 {m : ℕ} (hm0 : m ≠ 0)
    (hmodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (8 * m))
    {w : ℂ} (hw : w ∈ cycloAdj ζ)
    {r : ℚ} (hr : r ≠ 0) {η : ℂ} (hη : IsPrimitiveRoot η 8)
    (hw2 : w ^ 2 = ((r : ℚ) : ℂ) * η) :
    False := by
  classical
  have h8mpos : 0 < 8 * m := by omega
  have hN0 : 8 * m ≠ 0 := by omega
  have h2ndvd : ¬ 2 ∣ m := by
    obtain ⟨r', hr'⟩ := hmodd
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    omega
  have h2cop : Nat.Coprime 2 m :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2ndvd
  have hζne : ζ ≠ 0 := by
    intro h0
    have h1 := hζ.pow_eq_one
    rw [h0, zero_pow hN0] at h1
    exact zero_ne_one h1
  set ρ0 : ℂ := ζ ^ m with hρ0def
  have hρ0prim : IsPrimitiveRoot ρ0 8 := hζ.pow h8mpos (by ring)
  have hρ0ne : ρ0 ≠ 0 := by
    intro h0
    have h1 := hρ0prim.pow_eq_one
    rw [h0, zero_pow (by norm_num : (8 : ℕ) ≠ 0)] at h1
    exact zero_ne_one h1
  set θ : ℂ := ρ0 ^ 2 with hθdef
  have hθ2 : θ ^ 2 = -1 := by
    have h4p : IsPrimitiveRoot (ρ0 ^ 2) 4 :=
      hρ0prim.pow_of_dvd (by norm_num) (by norm_num)
    rw [hθdef]
    exact prim_four_sq_eq_neg_one h4p
  have hθne : θ ≠ 0 := by
    intro h0
    rw [h0] at hθ2
    simp at hθ2
  have hθcases : θ = Complex.I ∨ θ = -Complex.I := by
    have hIsq : (Complex.I) ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hθ2, hIsq])
  -- `E = ℚ(ζ_{4m})`, `θ ∈ E`, `ρ₀ ∉ E`.
  set E : IntermediateField ℚ ℂ := cycloAdj (ζ ^ 2) with hEdef
  have hζ2prim : IsPrimitiveRoot (ζ ^ 2) (4 * m) := hζ.pow h8mpos (by ring)
  have hθE : θ ∈ E := by
    have h1 : (ζ ^ 2) ^ m ∈ E :=
      pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) m
    have h2 : (ζ ^ 2) ^ m = θ := by
      rw [hθdef, hρ0def, ← pow_mul, ← pow_mul, mul_comm m 2]
    rwa [h2] at h1
  have hρ0notE : ρ0 ∉ E := by
    intro hmem
    have hs : ρ0 + ρ0⁻¹ ∈ E := add_mem hmem (inv_mem hmem)
    have hs2 : (ρ0 + ρ0⁻¹) ^ 2 = (2 : ℂ) := by
      have h1 : ρ0 * ρ0⁻¹ = 1 := mul_inv_cancel₀ hρ0ne
      have h2 : (ρ0⁻¹) ^ 2 = -θ := by
        rw [inv_pow, ← hθdef]
        apply inv_eq_of_mul_eq_one_left
        linear_combination -hθ2
      linear_combination 2 * h1 + h2 + hθdef.symm
    have h8ndvd : ¬ 8 ∣ 4 * m := by
      intro hdvd
      obtain ⟨k, hk⟩ := hdvd
      exact h2ndvd (⟨k, by omega⟩ : 2 ∣ m)
    exact not_sq_eq_two_mem_cycloAdj84 (by omega) hζ2prim h8ndvd hs hs2
  -- `w² = y₁·ρ₀` with `0 ≠ y₁ ∈ E`.
  obtain ⟨y1, hy1E, hy1ne, hwy⟩ : ∃ y1 : ℂ, y1 ∈ E ∧ y1 ≠ 0 ∧ w ^ 2 = y1 * ρ0 := by
    obtain ⟨j, hj8, hj⟩ := hρ0prim.eq_pow_of_pow_eq_one hη.pow_eq_one
    have hratmem : ((r : ℚ) : ℂ) ∈ E := by
      simp
    have hratne : ((r : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hr
    interval_cases j
    · exfalso
      have h1 : η = 1 := by rw [← hj]; simp
      have hdvd := hη.dvd_of_pow_eq_one 1 (by rw [pow_one, h1])
      norm_num at hdvd
    · have hηeq : η = ρ0 := by rw [← hj]; simp
      refine ⟨((r : ℚ) : ℂ), hratmem, hratne, ?_⟩
      rw [hηeq] at hw2
      linear_combination hw2
    · exfalso
      have h4 : η ^ 4 = 1 := by
        rw [← hj, ← pow_mul]
        exact hρ0prim.pow_eq_one
      have hdvd := hη.dvd_of_pow_eq_one 4 h4
      norm_num at hdvd
    · have hηeq : η = θ * ρ0 := by
        rw [← hj, hθdef, pow_succ]
      refine ⟨((r : ℚ) : ℂ) * θ, mul_mem hratmem hθE,
        mul_ne_zero hratne hθne, ?_⟩
      rw [hηeq] at hw2
      linear_combination hw2
    · exfalso
      have h2 : η ^ 2 = 1 := by
        rw [← hj, ← pow_mul]
        exact hρ0prim.pow_eq_one
      have hdvd := hη.dvd_of_pow_eq_one 2 h2
      norm_num at hdvd
    · have hηeq : η = -ρ0 := by
        have h1 : ρ0 ^ 5 = θ ^ 2 * ρ0 := by
          rw [hθdef]
          conv_rhs => rw [← pow_mul]
          rw [← pow_succ]
        rw [← hj, h1, hθ2]; simp
      refine ⟨-((r : ℚ) : ℂ), neg_mem hratmem, neg_ne_zero.mpr hratne, ?_⟩
      rw [hηeq] at hw2
      linear_combination hw2
    · exfalso
      have h4 : η ^ 4 = 1 := by
        rw [← hj, ← pow_mul, show (6 : ℕ) * 4 = 8 * 3 from rfl, pow_mul,
          hρ0prim.pow_eq_one]
        simp
      have hdvd := hη.dvd_of_pow_eq_one 4 h4
      norm_num at hdvd
    · have hθ3 : θ ^ 3 = -θ := by rw [pow_succ, hθ2]; simp
      have hηeq : η = -θ * ρ0 := by
        have h1 : ρ0 ^ 7 = θ ^ 3 * ρ0 := by
          rw [hθdef]
          conv_rhs => rw [← pow_mul]
          rw [← pow_succ]
        rw [← hj, h1, hθ3, neg_mul]
      refine ⟨-(((r : ℚ) : ℂ) * θ), neg_mem (mul_mem hratmem hθE),
        neg_ne_zero.mpr (mul_ne_zero hratne hθne), ?_⟩
      rw [hηeq] at hw2
      linear_combination hw2
  -- `w ∈ E⟮ρ₀⟯` by Bézout `ζ = (ζ²)ᵃ·ρ₀ᵇ`.
  have hWAdjE : w ∈ IntermediateField.adjoin E {ρ0} := by
    have hF0le : ∀ y ∈ E, y ∈ IntermediateField.adjoin E {ρ0} := by
      intro y hy
      have h := IntermediateField.algebraMap_mem
        (IntermediateField.adjoin E {ρ0}) (⟨y, hy⟩ : ↥E)
      simpa using h
    obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, 2 * a + (m : ℤ) * b = 1 := by
      refine ⟨Nat.gcdA 2 m, Nat.gcdB 2 m, ?_⟩
      have h := Nat.gcd_eq_gcd_ab 2 m
      rw [h2cop] at h
      simpa using h.symm
    have e1 : (ζ ^ (2 : ℕ)) ^ a = ζ ^ ((2 : ℤ) * a) := by
      rw [← zpow_natCast ζ (2 : ℕ), ← zpow_mul]
      congr 1
    have e2 : ρ0 ^ b = ζ ^ (((m : ℕ) : ℤ) * b) := by
      rw [hρ0def, ← zpow_natCast ζ m, ← zpow_mul]
    have hζexpr : ζ = (ζ ^ 2) ^ a * ρ0 ^ b := by
      calc ζ = ζ ^ ((2 : ℤ) * a + (m : ℤ) * b) := by rw [hab]; simp
        _ = ζ ^ ((2 : ℤ) * a) * ζ ^ (((m : ℕ) : ℤ) * b) :=
            zpow_add₀ hζne _ _
        _ = (ζ ^ 2) ^ a * ρ0 ^ b := by rw [← e1, ← e2]
    have hζmemAdj : ζ ∈ IntermediateField.adjoin E {ρ0} := by
      rw [hζexpr]
      exact mul_mem
        (zpow_mem (hF0le _ (IntermediateField.subset_adjoin ℚ _
          (Set.mem_singleton _))) a)
        (zpow_mem (IntermediateField.subset_adjoin E _
          (Set.mem_singleton _)) b)
    have key : ∀ y ∈ IntermediateField.adjoin ℚ ({ζ} : Set ℂ),
        y ∈ IntermediateField.adjoin E {ρ0} := by
      intro y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem y hy =>
          rw [Set.mem_singleton_iff] at hy
          subst hy
          exact hζmemAdj
      | algebraMap r =>
          apply hF0le
          simp
      | add y z _ _ ihy ihz => exact add_mem ihy ihz
      | inv y _ ihy => exact inv_mem ihy
      | mul y z _ _ ihy ihz => exact mul_mem ihy ihz
    exact key w hw
  obtain ⟨A, β, hA, hβ, hWrep⟩ :=
    exists_add_mul_of_mem_adjoin_of_sq_mem (F0 := E) (c := θ) hθE
      hθdef.symm hWAdjE
  have h2memE : (2 : ℂ) ∈ E := by
    have h : ((2 : ℤ) : ℂ) ∈ E := IntermediateField.intCast_mem _ _
    simp
  have hexpW : w ^ 2 = (A ^ 2 + β ^ 2 * θ) + (2 * A * β) * ρ0 := by
    have hss : ρ0 * ρ0 = θ := by rw [← pow_two, hθdef]
    have h1 : (A + β * ρ0) ^ 2 =
        (A ^ 2 + β ^ 2 * θ) + (2 * A * β) * ρ0 := by
      linear_combination (β * β) * hss
    rw [hWrep]
    exact h1
  have hAmemE : (A ^ 2 + β ^ 2 * θ) ∈ E :=
    add_mem (pow_mem hA 2) (mul_mem (pow_mem hβ 2) hθE)
  have hBmemE : (2 * A * β - y1) ∈ E :=
    sub_mem (mul_mem (mul_mem h2memE hA) hβ) hy1E
  have hsumE : (A ^ 2 + β ^ 2 * θ) + (2 * A * β - y1) * ρ0 = 0 := by
    linear_combination -hexpW + hwy
  obtain ⟨h2Aβ, hAeqE⟩ :=
    eq_zero_of_add_mul_eq_zero_of_not_mem hρ0notE hAmemE hBmemE hsumE
  have hAeq : A ^ 2 + β ^ 2 * θ = 0 := hAeqE
  have h2Aβ' : 2 * A * β = y1 := sub_eq_zero.mp h2Aβ
  have key : (-4 * θ) * β ^ 4 = y1 ^ 2 := by
    have h1 : (2 * A * β) ^ 2 = y1 ^ 2 := by rw [h2Aβ']
    linear_combination h1 - 4 * β ^ 2 * hAeq
  have hsq : (2 * β ^ 2 / y1) ^ 2 = θ := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hy1ne)]
    linear_combination θ * key + (4 * β ^ 4) * hθ2
  have hmemE : 2 * β ^ 2 / y1 ∈ E :=
    div_mem (mul_mem h2memE (pow_mem hβ 2)) hy1E
  rw [hθdef] at hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact hρ0notE (by rw [← h]; exact hmemE)
  · have heq : ρ0 = -(2 * β ^ 2 / y1) := by linear_combination h
    exact hρ0notE (by rw [heq]; exact neg_mem hmemE)

/-! ## `8 ∣ N` from an eighth root of `-B²` -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- If `y⁸ = -B²` in `ℚ(ζ_N)` (`B ≠ 0` rational), then `8 ∣ N`:
conjugation negating `ι = y⁴/B` gives a primitive `8`-th root
`ρ' = σ(y)/y`, and `ρ' + ρ'⁻¹` squares to `2`, so `(T-sq)` at
`d = 2` forces `8 ∣ N`.  (Adapted from Phase 84.) -/
theorem eight_dvd_of_pow_eight_neg_sq_mem_cycloAdj85 {N : ℕ} (hN : N ≠ 0)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {B : ℚ} (hB : B ≠ 0) {y : ℂ} (hy : y ∈ cycloAdj ζ)
    (hy8 : y ^ 8 = -((B : ℂ)) ^ 2) :
    8 ∣ N := by
  classical
  have hBC : ((B : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hB
  have hy0 : y ≠ 0 := by
    intro hy0
    rw [hy0] at hy8
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hy8
    have h1 : ((B : ℚ) : ℂ) ^ 2 = 0 := by linear_combination hy8
    exact pow_ne_zero 2 hBC h1
  have hBmem : ((B : ℚ) : ℂ) ∈ cycloAdj ζ := by
    simp
  set ι : ℂ := y ^ 4 / ((B : ℚ) : ℂ) with hιdef
  have hιmem : ι ∈ cycloAdj ζ := div_mem (pow_mem hy 4) hBmem
  have hy4 : y ^ 4 = ι * ((B : ℚ) : ℂ) := by
    rw [hιdef, div_mul_cancel₀ _ hBC]
  have hι2 : ι ^ 2 = -1 := by
    rw [hιdef, div_pow]
    have e : (y ^ 4) ^ 2 = y ^ 8 := by rw [← pow_mul]
    rw [e, hy8, neg_div, div_self (pow_ne_zero 2 hBC)]
  have hι0 : ι ≠ 0 := by
    intro h0
    rw [h0] at hι2
    simp at hι2
  have hιcases : ι = Complex.I ∨ ι = -Complex.I := by
    have hIsq : (Complex.I) ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hι2, hIsq])
  have : NeZero N := ⟨hN⟩
  have : IsCyclotomicExtension {N} ℚ ↥(cycloAdj ζ) :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
      N ℚ ℂ (cycloAdj ζ) hζ).mpr rfl
  have : IsAbelianGalois ℚ ↥(cycloAdj ζ) :=
    IsCyclotomicExtension.isAbelianGalois {N} ℚ _
  obtain ⟨σ, hσ⟩ := exists_gal_neg_of_sq_eq_mem_cycloAdj hN hζ
    squarefree_neg_one_int (by norm_num) hιmem (by simp [hι2])
  set ρ' : ℂ := ((σ ⟨y, hy⟩ : ↥(cycloAdj ζ)) : ℂ) / y with hρ'def
  have hσy2 : ((σ ⟨y, hy⟩ : ↥(cycloAdj ζ)) : ℂ) ^ 2 =
      ((σ ⟨y ^ 2, pow_mem hy 2⟩ : ↥(cycloAdj ζ)) : ℂ) := by
    have hwsub : (⟨y, hy⟩ : ↥(cycloAdj ζ)) ^ 2 = ⟨y ^ 2, pow_mem hy 2⟩ := by
      apply Subtype.ext
      simp
    have h := congrArg (fun w : ↥(cycloAdj ζ) => ((w : ℂ)))
      (map_pow σ (⟨y, hy⟩ : ↥(cycloAdj ζ)) 2)
    rw [hwsub] at h
    simpa using h.symm
  have hxx : (y ^ 2) ^ 2 = ι * ((B : ℚ) : ℂ) := by
    have e : (y ^ 2) ^ 2 = y ^ 4 := by rw [← pow_mul]
    rw [e, hy4]
  have hσw2 : ((σ ⟨y ^ 2, pow_mem hy 2⟩ : ↥(cycloAdj ζ)) : ℂ) ^ 2 =
      -ι * ((B : ℚ) : ℂ) := by
    have hwsub : (⟨y ^ 2, pow_mem hy 2⟩ : ↥(cycloAdj ζ)) ^ 2 =
        ⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) B := by
      apply Subtype.ext
      simp only [IntermediateField.coe_pow, IntermediateField.coe_mul,
        IntermediateField.coe_algebraMap_apply]
      have e : (y ^ 2) ^ 2 = y ^ 4 := by rw [← pow_mul]
      rw [e, hy4]
      simp
    have hsub : (σ ⟨y ^ 2, pow_mem hy 2⟩) ^ 2 =
        -⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) B := by
      calc (σ ⟨y ^ 2, pow_mem hy 2⟩) ^ 2 =
            σ ((⟨y ^ 2, pow_mem hy 2⟩ : ↥(cycloAdj ζ)) ^ 2) :=
          (map_pow σ _ 2).symm
        _ = σ (⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) B) := by rw [hwsub]
        _ = σ ⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) B := by
            rw [map_mul, AlgEquiv.commutes]
        _ = -⟨ι, hιmem⟩ * algebraMap ℚ ↥(cycloAdj ζ) B := by rw [hσ]
    have h2 := congrArg (fun w : ↥(cycloAdj ζ) => ((w : ℂ))) hsub
    simpa using h2
  have hρ'2sq : (ρ' ^ 2) ^ 2 = -1 := by
    have e1 : ρ' ^ 2 = ((σ ⟨y, hy⟩ : ↥(cycloAdj ζ)) : ℂ) ^ 2 / y ^ 2 := by
      rw [hρ'def, div_pow]
    rw [e1, div_pow, hσy2, hσw2, hxx, neg_mul, neg_div,
      div_self (mul_ne_zero hι0 hBC)]
  have hρ'2cases : ρ' ^ 2 = ι ∨ ρ' ^ 2 = -ι :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hρ'2sq, hι2])
  have hρ'ne : ρ' ≠ 0 := by
    intro h0
    apply hι0
    rcases hρ'2cases with h | h <;> rw [h0] at h <;> simpa using h.symm
  have hρ'2I : ρ' ^ 2 = Complex.I ∨ ρ' ^ 2 = -Complex.I := by
    rcases hρ'2cases with h | h <;> rcases hιcases with hιe | hιe
    · exact Or.inl (by rw [h, hιe])
    · exact Or.inr (by rw [h, hιe])
    · exact Or.inr (by rw [h, hιe])
    · refine Or.inl ?_
      rw [h, hιe]
      simp
  have hρ'prim : IsPrimitiveRoot ρ' 8 := isPrimitiveRoot_of_sq_eq_pm_I hρ'2I
  have hρ'4 : ρ' ^ 4 = -1 := by
    have e : ρ' ^ 4 = (ρ' ^ 2) ^ 2 := by rw [← pow_mul]
    rw [e, hρ'2sq]
  have hρ'mem : ρ' ∈ cycloAdj ζ :=
    div_mem (σ ⟨y, hy⟩).2 hy
  have hs2 : (ρ' + ρ'⁻¹) ^ 2 = (2 : ℂ) := by
    have h1 : ρ' * ρ'⁻¹ = 1 := mul_inv_cancel₀ hρ'ne
    have h2 : (ρ'⁻¹) ^ 2 = -(ρ' ^ 2) := by
      rw [inv_pow]
      apply inv_eq_of_mul_eq_one_left
      linear_combination -hρ'4
    linear_combination 2 * h1 + h2
  have hmem : ρ' + ρ'⁻¹ ∈ cycloAdj ζ := add_mem hρ'mem (inv_mem hρ'mem)
  have hs2' : (ρ' + ρ'⁻¹) ^ 2 = ((2 : ℤ) : ℂ) := by
    rw [hs2]; simp
  have h := quadDisc_dvd_of_sq_mem_cycloAdj84 hN hζ squarefree_two_int
    (by norm_num) hmem hs2'
  rw [quadDisc_two] at h
  simpa using h

/-! ## Level `3`, `|sqfRat| = 1` subcase: eighth roots of `-r⁴` -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- `-r⁴` is an eighth power in `Fcyc` iff `16 ∣ 2l` and `r` is a
square in `Fcyc` (`(T-sq)`).  Necessity of `16 ∣ 2l` is the
descent lemma above at `v₂(2l) = 3`; necessity of `√r` is
`x/ζ₁₆` once `16 ∣ 2l`. -/
theorem exists_pow_eight_neg_rpow_four_iff85 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k0 : ℤ} {r : ℚ} (hr : r ≠ 0) :
    (∃ x : Fcyc m n k0, x ^ 8 = algebraMap ℚ (Fcyc m n k0) (-(r ^ 4))) ↔
      (16 ∣ 2 * Nat.lcm m n ∧ ttest83 m n r) := by
  classical
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hrC : ((r : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hr
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hymem, hy8⟩ := exists_pow_mem_cycloAdj_of_fcyc ⟨x, hx⟩
    have hy8' : y ^ 8 = -(((r ^ 2 : ℚ)) : ℂ) ^ 2 := by
      push_cast at hy8 ⊢
      linear_combination hy8
    have h8dvd : 8 ∣ 2 * Nat.lcm m n :=
      eight_dvd_of_pow_eight_neg_sq_mem_cycloAdj85 (by omega) (zetaC_prim hl_ne)
        (pow_ne_zero 2 hr) hymem hy8'
    -- `η = y²/r` is a primitive `8`-th root with `y² = r·η`.
    set η : ℂ := y ^ 2 / ((r : ℚ) : ℂ) with hηdef
    have hηmem : η ∈ cycloAdj (zetaC (Nat.lcm m n)) :=
      div_mem (pow_mem hymem 2)
        (by simp)
    have hι2 : (y ^ 4 / (((r : ℚ) : ℂ)) ^ 2) ^ 2 = -1 := by
      rw [div_pow]
      have e1 : (y ^ 4) ^ 2 = y ^ 8 := by rw [← pow_mul]
      have e2 : (y ^ 8) = -(((r : ℚ) : ℂ)) ^ 4 := by
        push_cast at hy8 ⊢
        linear_combination hy8
      have e3 : (((r : ℚ) : ℂ) ^ 2) ^ 2 = (((r : ℚ) : ℂ)) ^ 4 := by
        rw [← pow_mul]
      rw [e1, e2, e3, neg_div, div_self (pow_ne_zero 4 hrC)]
    have hιcases : y ^ 4 / (((r : ℚ) : ℂ)) ^ 2 = Complex.I ∨
        y ^ 4 / (((r : ℚ) : ℂ)) ^ 2 = -Complex.I := by
      have hIsq : (Complex.I) ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hι2, hIsq])
    have hη2 : η ^ 2 = y ^ 4 / (((r : ℚ) : ℂ)) ^ 2 := by
      rw [hηdef, div_pow]
      have e : (y ^ 2) ^ 2 = y ^ 4 := by rw [← pow_mul]
      rw [e]
    have hηprim : IsPrimitiveRoot η 8 := by
      apply isPrimitiveRoot_of_sq_eq_pm_I
      rw [hη2]
      exact hιcases
    have hy2eq : y ^ 2 = ((r : ℚ) : ℂ) * η := by
      rw [mul_comm (((r : ℚ) : ℂ)) η, hηdef, div_mul_cancel₀ _ hrC]
    by_cases h16 : 16 ∣ 2 * Nat.lcm m n
    · refine ⟨h16, ?_⟩
      -- `ξ = ζ_{2l}^{2l/16}` primitive `16`-th root; `η = (ξ²)^j`.
      set ξ : ℂ := zetaC (Nat.lcm m n) ^ (2 * Nat.lcm m n / 16) with hξdef
      have hξprim : IsPrimitiveRoot ξ 16 :=
        (zetaC_prim hl_ne).pow (by omega) (Nat.div_mul_cancel h16).symm
      have hξmem : ξ ∈ cycloAdj (zetaC (Nat.lcm m n)) :=
        pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) _
      have hξ2prim : IsPrimitiveRoot (ξ ^ 2) 8 :=
        hξprim.pow_of_dvd (by norm_num) (by norm_num)
      have hηne : η ≠ 0 := by
        intro h0
        have h1 := hηprim.pow_eq_one
        rw [h0] at h1
        simp at h1
      obtain ⟨η16, hη16mem, hη16sq⟩ : ∃ η16 : ℂ,
          η16 ∈ cycloAdj (zetaC (Nat.lcm m n)) ∧ η16 ^ 2 = η := by
        obtain ⟨j, hj8, hj⟩ :=
          hξ2prim.eq_pow_of_pow_eq_one hηprim.pow_eq_one
        interval_cases j
        · exfalso
          have h1 : η = 1 := by rw [← hj]; simp
          have hdvd := hηprim.dvd_of_pow_eq_one 1 (by rw [pow_one, h1])
          norm_num at hdvd
        · refine ⟨ξ ^ 1, pow_mem hξmem 1, ?_⟩
          rw [← pow_mul ξ 1 2, mul_comm 1 2]
          exact (pow_mul ξ 2 1).trans hj
        · exfalso
          have h4 : η ^ 4 = 1 := by
            rw [← hj, ← pow_mul ξ 2 2, ← pow_mul ξ (2 * 2) 4]
            show ξ ^ 16 = 1
            exact hξprim.pow_eq_one
          have hdvd := hηprim.dvd_of_pow_eq_one 4 h4
          norm_num at hdvd
        · refine ⟨ξ ^ 3, pow_mem hξmem 3, ?_⟩
          rw [← pow_mul ξ 3 2, mul_comm 3 2]
          exact (pow_mul ξ 2 3).trans hj
        · exfalso
          have h2 : η ^ 2 = 1 := by
            rw [← hj, ← pow_mul ξ 2 4, ← pow_mul ξ (2 * 4) 2]
            show ξ ^ 16 = 1
            exact hξprim.pow_eq_one
          have hdvd := hηprim.dvd_of_pow_eq_one 2 h2
          norm_num at hdvd
        · refine ⟨ξ ^ 5, pow_mem hξmem 5, ?_⟩
          rw [← pow_mul ξ 5 2, mul_comm 5 2]
          exact (pow_mul ξ 2 5).trans hj
        · exfalso
          have h4 : η ^ 4 = 1 := by
            rw [← hj, ← pow_mul ξ 2 6, ← pow_mul ξ (2 * 6) 4]
            show ξ ^ (16 * 3) = 1
            rw [pow_mul, hξprim.pow_eq_one]
            simp
          have hdvd := hηprim.dvd_of_pow_eq_one 4 h4
          norm_num at hdvd
        · refine ⟨ξ ^ 7, pow_mem hξmem 7, ?_⟩
          rw [← pow_mul ξ 7 2, mul_comm 7 2]
          exact (pow_mul ξ 2 7).trans hj
      have huCmem : y / η16 ∈ cycloAdj (zetaC (Nat.lcm m n)) :=
        div_mem hymem hη16mem
      have huC2 : (y / η16) ^ 2 = ((r : ℚ) : ℂ) := by
        rw [div_pow, hη16sq, hy2eq]
        field_simp
      obtain ⟨u, hu⟩ := exists_fcyc_val_eq_of_mem_cycloAdj huCmem
      have hu2 : u ^ 2 = algebraMap ℚ (Fcyc m n k0) r := by
        apply Subtype.ext
        apply Subtype.ext
        simp only [IntermediateField.coe_pow, hu]
        rw [huC2]
        simp
      exact (ttest83_iff hm hn hr).mpr ⟨u, hu2⟩
    · exfalso
      set mo := (2 * Nat.lcm m n) / 8 with hmodef
      have hN8 : 2 * Nat.lcm m n = 8 * mo := (Nat.mul_div_cancel' h8dvd).symm
      have hmodd : Odd mo := by
        rcases Nat.even_or_odd mo with hev | hod
        · exfalso
          apply h16
          obtain ⟨r', hr'⟩ := hev
          exact ⟨r', by rw [hN8, hr']; ring⟩
        · exact hod
      have hm0 : mo ≠ 0 := by
        intro h0
        rw [h0] at hN8
        have hll : Nat.lcm m n = 0 := by omega
        exact hl_ne hll
      have hζprim : IsPrimitiveRoot (zetaC (Nat.lcm m n)) (8 * mo) := by
        rw [← hN8]
        exact zetaC_prim hl_ne
      exact false_of_sq_eq_rat_mul_prim8_mem_cycloAdj85 hm0 hmodd hζprim
        hymem hr hηprim hy2eq
  · rintro ⟨h16, htest⟩
    obtain ⟨u, hu⟩ := (ttest83_iff hm hn hr).mp htest
    obtain ⟨ζ, hζprim⟩ := exists_prim_root_pow_two_fcyc85 hm hn (j := 4) h16
    have hζ8 : ζ ^ 8 = -1 := prim_two_pow_succ_pow_eq_neg_one85 hζprim
    refine ⟨u * ζ, ?_⟩
    have e8u : u ^ 8 = (algebraMap ℚ (Fcyc m n k0) r) ^ 4 := by
      have e : u ^ 8 = (u ^ 2) ^ 4 := by rw [← pow_mul]
      rw [e, hu]
    rw [mul_pow, e8u, hζ8]
    simp [map_neg, map_pow]

/-! ## Level `3`: eighth powers of `-s²`, complete modulo residual -/

/-- **Level-`3` negative-square criterion:** `-s²` is an eighth
power in `Fcyc` iff `NegSq85_three` (explicit `|sqfRat s| = 1`
condition, or the named residual at `|sqfRat s| = 2`, `16 ∣ 2l`). -/
theorem exists_pow_eight_neg_sq_iff85 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k0 : ℤ} {s : ℚ} (hs : s ≠ 0) :
    (∃ x : Fcyc m n k0, x ^ 8 = algebraMap ℚ (Fcyc m n k0) (-(s ^ 2))) ↔
      NegSq85_three m n k0 s := by
  classical
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hymem, hy8⟩ := exists_pow_mem_cycloAdj_of_fcyc ⟨x, hx⟩
    have hy8' : y ^ 8 = -((s : ℂ)) ^ 2 := by
      push_cast at hy8
      linear_combination hy8
    have h8dvd : 8 ∣ 2 * Nat.lcm m n :=
      eight_dvd_of_pow_eight_neg_sq_mem_cycloAdj85 (by omega) (zetaC_prim hl_ne)
        hs hymem hy8'
    have hd12 : (sqfRat s).natAbs = 1 ∨ (sqfRat s).natAbs = 2 :=
      sqfRat_natAbs_eq_one_or_two_of_pow_eight_neg_sq_cycloAdj (by omega)
        (zetaC_prim hl_ne) h8dvd hs hymem hy8'
    rcases hd12 with hd1 | hd2
    · -- `|sqfRat s| = 1`: `s = ±r²`, explicit condition.
      have hsq : (sqfRat s) ^ 2 = (1 : ℤ) ^ 2 := by
        rw [show (sqfRat s) ^ 2 = (((sqfRat s).natAbs : ℤ)) ^ 2 from by
          rw [Int.natCast_natAbs, sq_abs], hd1]
        norm_num
      have hpm : sqfRat s = 1 ∨ sqfRat s = -1 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · exact Or.inl h
        · exact Or.inr (by linear_combination h)
      obtain ⟨r, hr0, hdecomp⟩ := exists_sqfRat_decomp hs
      have hs_cases : s = r ^ 2 ∨ s = -(r ^ 2) := by
        rcases hpm with h | h
        · left
          rw [hdecomp, h]; simp
        · right
          rw [hdecomp, h]; simp
      have hs2 : s ^ 2 = r ^ 4 := by
        rcases hs_cases with h | h <;> rw [h]
        · rw [← pow_mul]
        · rw [neg_sq, ← pow_mul]
      have hx8 : ∃ x : Fcyc m n k0, x ^ 8 =
          algebraMap ℚ (Fcyc m n k0) (-(r ^ 4)) := by
        refine ⟨x, ?_⟩
        rw [hx, hs2]
      obtain ⟨h16, htest⟩ :=
        (exists_pow_eight_neg_rpow_four_iff85 hm hn hr0).mp hx8
      exact Or.inl ⟨r, hs_cases, h16, htest⟩
    · by_cases h16 : 16 ∣ 2 * Nat.lcm m n
      · exact Or.inr ⟨hd2, h16, ⟨x, hx⟩⟩
      · exfalso
        have hx' : x ^ 8 = -algebraMap ℚ (Fcyc m n k0) (s ^ 2) := by
          rw [← map_neg]
          exact hx
        exact not_exists_pow_eight_neg_sq_fcyc84 hm hn h8dvd h16 hs
          (Or.inr hd2) ⟨x, hx'⟩
  · rintro (⟨r, hs_cases, h16, htest⟩ | ⟨-, -, x, hx⟩)
    · have hr0 : r ≠ 0 := by
        intro h0
        apply hs
        rcases hs_cases with h | h <;> rw [h, h0] <;> simp
      have hs2 : s ^ 2 = r ^ 4 := by
        rcases hs_cases with h | h <;> rw [h]
        · rw [← pow_mul]
        · rw [neg_sq, ← pow_mul]
      obtain ⟨x, hx⟩ :=
        (exists_pow_eight_neg_rpow_four_iff85 hm hn hr0).mpr ⟨h16, htest⟩
      refine ⟨x, ?_⟩
      rw [hx, hs2]
    · exact ⟨x, hx⟩

/-! ## Unfolding and negation-invariance -/

/-- Level `j+2` unfolding of `PowTwoArith85`. -/
theorem powTwoArith85_succ_succ (m n : ℕ) (k : ℤ) (j : ℕ) (a : ℚ) :
    PowTwoArith85 m n k (j + 2) a ↔
      (∃ s : ℚ, a = s ^ 2 ∧
        (PowTwoArith85 m n k (j + 1) s ∨ PowTwoArith85 m n k (j + 1) (-s))) ∨
      (∃ s : ℚ, a = -(s ^ 2) ∧ (match j with
        | 0 => NegSq85_two m n s
        | 1 => NegSq85_three m n k s
        | (j' + 2) =>
            (∃ r : ℚ, (s = r ^ 2 ∨ s = -(r ^ 2)) ∧
              2 ^ (j' + 5) ∣ 2 * Nat.lcm m n ∧
              PowTwoArith85 m n k (j' + 2) r) ∨
            (((sqfRat s).natAbs = 1 ∨ (sqfRat s).natAbs = 2) ∧
              ∃ x : Fcyc m n k, x ^ (2 ^ (j' + 4)) =
                algebraMap ℚ (Fcyc m n k) (-(s ^ 2))))) := by
  rw [PowTwoArith85.eq_3]

/-- `NegSq85_two` is invariant under negation. -/
theorem negSq85_two_neg (m n : ℕ) (s : ℚ) :
    NegSq85_two m n (-s) ↔ NegSq85_two m n s := by
  unfold NegSq85_two
  rw [show (-(2 * (-s)) : ℚ) = 2 * s from by ring,
    show (2 : ℚ) * (-s) = -(2 * s) from by ring]
  exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩

/-- `NegSq85_three` is invariant under negation (`sqfRat` changes
sign, `s²` is unchanged, `s = ±r²` swaps the disjuncts). -/
theorem negSq85_three_neg {m n : ℕ} (k : ℤ) {s : ℚ} (hs : s ≠ 0) :
    NegSq85_three m n k (-s) ↔ NegSq85_three m n k s := by
  unfold NegSq85_three
  have hsqf : (sqfRat (-s)).natAbs = (sqfRat s).natAbs := by
    rw [sqfRat_neg hs, Int.natAbs_neg]
  constructor
  · rintro (⟨r, hor, h16, ht⟩ | ⟨hd, h16, x, hx⟩)
    · refine Or.inl ⟨r, ?_, h16, ht⟩
      rcases hor with h | h
      · right; linear_combination -h
      · left; linear_combination -h
    · refine Or.inr ⟨?_, h16, x, ?_⟩
      · rwa [hsqf] at hd
      · rwa [neg_sq] at hx
  · rintro (⟨r, hor, h16, ht⟩ | ⟨hd, h16, x, hx⟩)
    · refine Or.inl ⟨r, ?_, h16, ht⟩
      rcases hor with h | h
      · right; linear_combination -h
      · left; linear_combination -h
    · refine Or.inr ⟨?_, h16, x, ?_⟩
      · rwa [hsqf]
      · rwa [neg_sq]

/-! ## Main theorem: `2^j`-powers of rationals in `Fcyc` -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **General `2^j`-power criterion.** For every `j` and every
`0 ≠ a ∈ ℚ`, `a` is a `2^j`-th power in `Fcyc` iff
`PowTwoArith85 m n k j a`.  The `d = 1` branch is complete for
all `j` (recursion); the `d = -1` branch is complete at levels
`2` (Phase 83) and `3` modulo the named residual
`NegSq85_three` (`|sqfRat s| = 2`, `16 ∣ 2l`), and at levels
`≥ 4` is the explicit sufficient condition or the named
residual (`|sqfRat s| ∈ {1, 2}` and the existential), as
documented in the file header. -/
theorem exists_pow_two_pow_rat_iff_powTwoArith85 {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) {k0 : ℤ} {a : ℚ} (ha : a ≠ 0) (j : ℕ) :
    (∃ x : Fcyc m n k0, x ^ (2 ^ j) = algebraMap ℚ (Fcyc m n k0) a) ↔
      PowTwoArith85 m n k0 j a := by
  classical
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have step : ∀ j : ℕ,
      (∀ b : ℚ, b ≠ 0 →
        ((∃ x : Fcyc m n k0, x ^ (2 ^ j) = algebraMap ℚ (Fcyc m n k0) b) ↔
          PowTwoArith85 m n k0 j b)) →
      (∀ b : ℚ, b ≠ 0 →
        ((∃ x : Fcyc m n k0, x ^ (2 ^ (j + 1)) = algebraMap ℚ (Fcyc m n k0) b) ↔
          PowTwoArith85 m n k0 (j + 1) b)) →
      ∀ b : ℚ, b ≠ 0 →
        ((∃ x : Fcyc m n k0, x ^ (2 ^ (j + 2)) = algebraMap ℚ (Fcyc m n k0) b) ↔
          PowTwoArith85 m n k0 (j + 2) b) := by
    intro j IHj IHj1 a ha
    rw [powTwoArith85_succ_succ]
    by_cases h1 : sqfRat a = 1
    · -- `d = 1` branch (complete by recursion + IH).
      obtain ⟨s₀, hs₀, hdec⟩ := exists_sqfRat_decomp ha
      have haeq : a = s₀ ^ 2 := by rw [hdec, h1]; simp
      have hrec : (∃ x : Fcyc m n k0, x ^ (2 ^ (j + 2)) =
            algebraMap ℚ (Fcyc m n k0) a) ↔
          (∃ x : Fcyc m n k0, x ^ (2 ^ (j + 1)) =
            algebraMap ℚ (Fcyc m n k0) s₀) ∨
          (∃ x : Fcyc m n k0, x ^ (2 ^ (j + 1)) =
            algebraMap ℚ (Fcyc m n k0) (-s₀)) := by
        have h := exists_pow_two_pow_succ_eq_sq_iff (F := Fcyc m n k0)
          (b := algebraMap ℚ (Fcyc m n k0) s₀) (j + 1)
        rw [haeq, map_pow, map_neg]
        exact h
      constructor
      · intro h
        refine Or.inl ⟨s₀, haeq, ?_⟩
        rcases hrec.mp h with h2 | h2
        · exact Or.inl ((IHj1 s₀ hs₀).mp h2)
        · exact Or.inr ((IHj1 (-s₀) (neg_ne_zero.mpr hs₀)).mp h2)
      · rintro (⟨s', hs', hP⟩ | ⟨s', hs', -⟩)
        · have hs'0 : s' ≠ 0 := fun h0 => ha (by rw [hs', h0]; simp)
          have hsq2 : s' ^ 2 = s₀ ^ 2 := by rw [← hs']; exact haeq
          have hss : s' = s₀ ∨ s' = -s₀ :=
            sq_eq_sq_iff_eq_or_eq_neg.mp hsq2
          have htr : PowTwoArith85 m n k0 (j + 1) s₀ ∨
              PowTwoArith85 m n k0 (j + 1) (-s₀) := by
            rcases hP with hP | hP <;> rcases hss with hss | hss
            · rw [hss] at hP; exact Or.inl hP
            · rw [hss] at hP; exact Or.inr hP
            · rw [hss] at hP; exact Or.inr hP
            · rw [hss] at hP
              exact Or.inl (by simpa using hP)
          rcases htr with h2 | h2
          · exact hrec.mpr (Or.inl ((IHj1 s₀ hs₀).mpr h2))
          · exact hrec.mpr (Or.inr ((IHj1 (-s₀) (neg_ne_zero.mpr hs₀)).mpr h2))
        · exfalso
          have hs'0 : s' ≠ 0 := fun h0 => ha (by rw [hs', h0]; simp)
          have hsqfa : sqfRat a = -1 := by
            rw [hs']; exact sqfRat_neg_sq85 hs'0
          rw [h1] at hsqfa
          norm_num at hsqfa
    · by_cases hm1 : sqfRat a = -1
      · -- `d = -1` branch, by level.
        obtain ⟨s₀, hs₀, hdec⟩ := exists_sqfRat_decomp ha
        have haeq : a = -(s₀ ^ 2) := by rw [hdec, hm1]; simp
        rcases j with _ | _ | j'
        · -- Level `2`.
          show (∃ x : Fcyc m n k0, x ^ (2 ^ (0 + 2)) =
              algebraMap ℚ (Fcyc m n k0) a) ↔
            (∃ s : ℚ, a = s ^ 2 ∧
              (PowTwoArith85 m n k0 1 s ∨ PowTwoArith85 m n k0 1 (-s))) ∨
            (∃ s : ℚ, a = -(s ^ 2) ∧ NegSq85_two m n s)
          constructor
          · intro h
            obtain ⟨x, hx⟩ := h
            refine Or.inr ⟨s₀, haeq, ?_⟩
            apply (exists_pow_four_neg_sq_iff85 hm hn hs₀).mp
            refine ⟨x, ?_⟩
            rwa [haeq] at hx
          · rintro (⟨s', hs', -⟩ | ⟨s', hs', hM⟩)
            · exfalso
              have hs'0 : s' ≠ 0 := fun h0 => ha (by rw [hs', h0]; simp)
              have hsqfa : sqfRat a = 1 := by
                rw [hs']; exact sqfRat_sq hs'0
              rw [hm1] at hsqfa
              norm_num at hsqfa
            · have hs'0 : s' ≠ 0 := fun h0 => ha (by rw [hs', h0]; simp)
              have hsq2 : s' ^ 2 = s₀ ^ 2 := by
                have h1' : (-(s' ^ 2) : ℚ) = -(s₀ ^ 2) := by
                  rw [← hs', haeq]
                exact neg_inj.mp h1'
              have hss : s' = s₀ ∨ s' = -s₀ :=
                sq_eq_sq_iff_eq_or_eq_neg.mp hsq2
              have hM0 : NegSq85_two m n s₀ := by
                rcases hss with hss | hss
                · rwa [hss] at hM
                · rw [hss] at hM
                  exact (negSq85_two_neg m n s₀).mp hM
              obtain ⟨x, hx⟩ :=
                (exists_pow_four_neg_sq_iff85 hm hn hs₀).mpr hM0
              exact ⟨x, by rw [haeq]; exact hx⟩
        · -- Level `3`.
          show (∃ x : Fcyc m n k0, x ^ (2 ^ (1 + 2)) =
              algebraMap ℚ (Fcyc m n k0) a) ↔
            (∃ s : ℚ, a = s ^ 2 ∧
              (PowTwoArith85 m n k0 2 s ∨ PowTwoArith85 m n k0 2 (-s))) ∨
            (∃ s : ℚ, a = -(s ^ 2) ∧ NegSq85_three m n k0 s)
          constructor
          · intro h
            obtain ⟨x, hx⟩ := h
            refine Or.inr ⟨s₀, haeq, ?_⟩
            apply (exists_pow_eight_neg_sq_iff85 hm hn hs₀).mp
            refine ⟨x, ?_⟩
            rwa [haeq] at hx
          · rintro (⟨s', hs', -⟩ | ⟨s', hs', hM⟩)
            · exfalso
              have hs'0 : s' ≠ 0 := fun h0 => ha (by rw [hs', h0]; simp)
              have hsqfa : sqfRat a = 1 := by
                rw [hs']; exact sqfRat_sq hs'0
              rw [hm1] at hsqfa
              norm_num at hsqfa
            · have hs'0 : s' ≠ 0 := fun h0 => ha (by rw [hs', h0]; simp)
              have hsq2 : s' ^ 2 = s₀ ^ 2 := by
                have h1' : (-(s' ^ 2) : ℚ) = -(s₀ ^ 2) := by
                  rw [← hs', haeq]
                exact neg_inj.mp h1'
              have hss : s' = s₀ ∨ s' = -s₀ :=
                sq_eq_sq_iff_eq_or_eq_neg.mp hsq2
              have hM0 : NegSq85_three m n k0 s₀ := by
                rcases hss with hss | hss
                · rwa [hss] at hM
                · rw [hss] at hM
                  exact (negSq85_three_neg k0 hs₀).mp hM
              obtain ⟨x, hx⟩ :=
                (exists_pow_eight_neg_sq_iff85 hm hn hs₀).mpr hM0
              exact ⟨x, by rw [haeq]; exact hx⟩
        · -- Level `≥ 4`.
          show (∃ x : Fcyc m n k0, x ^ (2 ^ (j' + 2 + 2)) =
              algebraMap ℚ (Fcyc m n k0) a) ↔
            (∃ s : ℚ, a = s ^ 2 ∧
              (PowTwoArith85 m n k0 (j' + 2 + 1) s ∨
                PowTwoArith85 m n k0 (j' + 2 + 1) (-s))) ∨
            (∃ s : ℚ, a = -(s ^ 2) ∧
              ((∃ r : ℚ, (s = r ^ 2 ∨ s = -(r ^ 2)) ∧
                  2 ^ (j' + 5) ∣ 2 * Nat.lcm m n ∧
                  PowTwoArith85 m n k0 (j' + 2) r) ∨
                (((sqfRat s).natAbs = 1 ∨ (sqfRat s).natAbs = 2) ∧
                  ∃ x : Fcyc m n k0, x ^ (2 ^ (j' + 4)) =
                    algebraMap ℚ (Fcyc m n k0) (-(s ^ 2)))))
          constructor
          · intro h
            obtain ⟨x, hx⟩ := h
            refine Or.inr ⟨s₀, haeq, Or.inr ⟨?_, ⟨x, ?_⟩⟩⟩
            · -- `|sqfRat s₀| ∈ {1, 2}` via the eighth-root reduction.
              have hy8 : (x ^ (2 ^ (j' + 1))) ^ 8 =
                  algebraMap ℚ (Fcyc m n k0) (-(s₀ ^ 2)) := by
                have eexp : (2 : ℕ) ^ (j' + 1) * 8 = 2 ^ (j' + 4) := by
                  rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add]
                rw [← pow_mul, eexp, ← haeq]
                exact hx
              obtain ⟨y, hymem, hy8C⟩ :=
                exists_pow_mem_cycloAdj_of_fcyc ⟨x ^ (2 ^ (j' + 1)), hy8⟩
              have hy8' : y ^ 8 = -((s₀ : ℂ)) ^ 2 := by
                push_cast at hy8C
                linear_combination hy8C
              have h8dvd : 8 ∣ 2 * Nat.lcm m n :=
                eight_dvd_of_pow_eight_neg_sq_mem_cycloAdj85 (by omega)
                  (zetaC_prim hl_ne) hs₀ hymem hy8'
              exact sqfRat_natAbs_eq_one_or_two_of_pow_eight_neg_sq_cycloAdj
                (by omega) (zetaC_prim hl_ne) h8dvd hs₀ hymem hy8'
            · rwa [haeq] at hx
          · rintro (⟨s', hs', -⟩ | ⟨s', hs', hM⟩)
            · exfalso
              have hs'0 : s' ≠ 0 := fun h0 => ha (by rw [hs', h0]; simp)
              have hsqfa : sqfRat a = 1 := by
                rw [hs']; exact sqfRat_sq hs'0
              rw [hm1] at hsqfa
              norm_num at hsqfa
            · have hs'0 : s' ≠ 0 := fun h0 => ha (by rw [hs', h0]; simp)
              have hsq2 : s' ^ 2 = s₀ ^ 2 := by
                have h1' : (-(s' ^ 2) : ℚ) = -(s₀ ^ 2) := by
                  rw [← hs', haeq]
                exact neg_inj.mp h1'
              have hss : s' = s₀ ∨ s' = -s₀ :=
                sq_eq_sq_iff_eq_or_eq_neg.mp hsq2
              have hM0 : (∃ r : ℚ, (s₀ = r ^ 2 ∨ s₀ = -(r ^ 2)) ∧
                    2 ^ (j' + 5) ∣ 2 * Nat.lcm m n ∧
                    PowTwoArith85 m n k0 (j' + 2) r) ∨
                  (((sqfRat s₀).natAbs = 1 ∨ (sqfRat s₀).natAbs = 2) ∧
                    ∃ x : Fcyc m n k0, x ^ (2 ^ (j' + 4)) =
                      algebraMap ℚ (Fcyc m n k0) (-(s₀ ^ 2))) := by
                rcases hss with hss | hss
                · rwa [hss] at hM
                · rw [hss] at hM
                  have hsqf' : (sqfRat (-s₀)).natAbs = (sqfRat s₀).natAbs := by
                    rw [sqfRat_neg hs₀, Int.natAbs_neg]
                  rcases hM with ⟨r, hor, h2dvd, hP⟩ | ⟨hd, x, hx⟩
                  · refine Or.inl ⟨r, ?_, h2dvd, hP⟩
                    rcases hor with h | h
                    · right; linear_combination -h
                    · left; linear_combination -h
                  · refine Or.inr ⟨?_, x, ?_⟩
                    · rwa [hsqf'] at hd
                    · rwa [neg_sq] at hx
              rcases hM0 with ⟨r, hsr, h2dvd, hP⟩ | ⟨-, x, hx⟩
              · -- Explicit construction `x = u·ζ`.
                have hr0 : r ≠ 0 := by
                  intro h0
                  apply hs₀
                  rcases hsr with h | h <;> rw [h, h0] <;> simp
                obtain ⟨u, hu⟩ := (IHj r hr0).mpr
                  (show PowTwoArith85 m n k0 (j' + 1 + 1) r from hP)
                have hu' : u ^ (2 ^ (j' + 2)) =
                    algebraMap ℚ (Fcyc m n k0) r := hu
                obtain ⟨ζ, hζprim⟩ :=
                  exists_prim_root_pow_two_fcyc85 hm hn (j := j' + 5) h2dvd
                have hζpow : ζ ^ (2 ^ (j' + 4)) = -1 :=
                  prim_two_pow_succ_pow_eq_neg_one85 hζprim
                have hs2 : s₀ ^ 2 = r ^ 4 := by
                  rcases hsr with h | h <;> rw [h]
                  · rw [← pow_mul]
                  · rw [neg_sq, ← pow_mul]
                refine ⟨u * ζ, ?_⟩
                have eexp : (2 : ℕ) ^ (j' + 2) * 4 = 2 ^ (j' + 4) := by
                  rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
                  congr 1
                have eu : u ^ (2 ^ (j' + 4)) =
                    (algebraMap ℚ (Fcyc m n k0) r) ^ 4 := by
                  have e : u ^ (2 ^ (j' + 4)) = (u ^ (2 ^ (j' + 2))) ^ 4 := by
                    rw [← pow_mul, eexp]
                  rw [e, hu']
                rw [mul_pow, eu, hζpow, haeq, hs2]
                simp [map_neg, map_pow]
              · exact ⟨x, by rw [haeq]; exact hx⟩
      · -- `sqfRat a ∉ {±1}`: both sides false.
        constructor
        · intro h
          rcases sqfRat_eq_pm_one_of_exists_pow_two_pow hm hn ha (by omega) h
            with h1' | h1'
          · exact absurd h1' h1
          · exact absurd h1' hm1
        · rintro (⟨s', hs', -⟩ | ⟨s', hs', -⟩)
          · have hs'0 : s' ≠ 0 := fun h0 => ha (by rw [hs', h0]; simp)
            have hsqfa : sqfRat a = 1 := by
              rw [hs']; exact sqfRat_sq hs'0
            exact absurd hsqfa h1
          · have hs'0 : s' ≠ 0 := fun h0 => ha (by rw [hs', h0]; simp)
            have hsqfa : sqfRat a = -1 := by
              rw [hs']; exact sqfRat_neg_sq85 hs'0
            exact absurd hsqfa hm1
  have hmain : ∀ j : ℕ,
      (∀ b : ℚ, b ≠ 0 →
        ((∃ x : Fcyc m n k0, x ^ (2 ^ j) = algebraMap ℚ (Fcyc m n k0) b) ↔
          PowTwoArith85 m n k0 j b)) ∧
      (∀ b : ℚ, b ≠ 0 →
        ((∃ x : Fcyc m n k0, x ^ (2 ^ (j + 1)) = algebraMap ℚ (Fcyc m n k0) b) ↔
          PowTwoArith85 m n k0 (j + 1) b)) := by
    intro j
    induction j with
    | zero =>
        refine ⟨?_, ?_⟩
        · intro b _
          rw [powTwoArith85_zero]
          exact ⟨fun _ => trivial, fun _ =>
            ⟨algebraMap ℚ (Fcyc m n k0) b, by simp⟩⟩
        · intro b hb
          rw [powTwoArith85_one]
          exact exists_sq_fcyc_iff_sqfRat hm hn hb
    | succ j IH => exact ⟨IH.2, step j IH.1 IH.2⟩
  exact (hmain j).1 a ha

/-! ## Regressions at levels `2` and `3` -/

/-- Level `2` agrees with Phase 83's `pow2Arith83`. -/
theorem powTwoArith85_two_iff_pow2Arith83 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} {a : ℚ} (ha : a ≠ 0) :
    PowTwoArith85 m n k 2 a ↔ pow2Arith83 m n a := by
  rw [← exists_pow_two_pow_rat_iff_powTwoArith85 hm hn ha 2]
  show (∃ x : Fcyc m n k, x ^ 4 = algebraMap ℚ (Fcyc m n k) a) ↔
    pow2Arith83 m n a
  exact exists_pow_four_rat_iff_pow2Arith hm hn ha

/-- Level `3` at `s₂ = 3` agrees with Phase 84's complete
`powThreeArith84` (the residual requires `16 ∣ 2l`). -/
theorem powTwoArith85_three_iff_powThreeArith84_of_factorization_two_eq_three
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} {a : ℚ} (ha : a ≠ 0)
    (hs3 : (2 * Nat.lcm m n).factorization 2 = 3) :
    PowTwoArith85 m n k 3 a ↔ powThreeArith84 m n k a := by
  have h8 := dvd_eight_and_not_dvd_sixteen_of_factorization_two_eq_three84
    hm hn hs3
  rw [← exists_pow_two_pow_rat_iff_powTwoArith85 hm hn ha 3]
  show (∃ x : Fcyc m n k, x ^ 8 = algebraMap ℚ (Fcyc m n k) a) ↔
    powThreeArith84 m n k a
  exact exists_pow_eight_rat_iff_powThreeArith84 hm hn h8.1 h8.2 ha

/-! ## `d2arithAll` and the headline formula -/

/-- **The all-`s₂` arithmetic `2`-part (uniform `sInf` form):**
Phase 81's two orders with `PowTwoArith85` tests at
`j = v₂(2l)` in place of the `Fcyc` existentials.  No case split
on `s₂` in the definition; for `s₂ ≥ 4` the `d = -1` tests still
contain the named residual `powNegResidual85` inside
`PowTwoArith85` (see file header). -/
noncomputable def d2arithAll (m n : ℕ) (k : ℤ) : ℕ :=
  sInf {t : ℕ | 0 < t ∧ PowTwoArith85 m n k ((2 * Nat.lcm m n).factorization 2)
      (((4 : ℚ) ^ (Nat.lcm m n / m)) ^ t)} *
    sInf {t : ℕ | 0 < t ∧ ∃ i : ℕ,
      i < 2 ^ ((2 * Nat.lcm m n).factorization 2) ∧
        PowTwoArith85 m n k ((2 * Nat.lcm m n).factorization 2)
          ((((k : ℤ) : ℚ) ^ (Nat.lcm m n / n)) ^ t /
            ((4 : ℚ) ^ (Nat.lcm m n / m)) ^ i)}

/-- **Headline, all `s₂`:** `[K_{m,n} : ℚ] =
φ(2l) · oddPart(m) · oddPart(n) · d2arithAll`, via Phase 81's
two-step formula and the general `2^j` criterion. -/
theorem finrank_KMN_eq_arithComplete_all {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    Module.finrank ℚ (KMN m n k) =
      (2 * Nat.lcm m n).totient * oddPart m * oddPart n * d2arithAll m n k := by
  classical
  have hkQ : ((k : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hk
  have h4neQ : ((4 : ℚ) ^ (Nat.lcm m n / m)) ≠ 0 := by positivity
  have h4neF : algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (Nat.lcm m n / m)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ _)).mpr h4neQ
  have hset1 : {t : ℕ | 0 < t ∧ ∃ x : Fcyc m n k,
        x ^ (2 ^ ((2 * Nat.lcm m n).factorization 2)) =
          (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (Nat.lcm m n / m))) ^ t} =
      {t : ℕ | 0 < t ∧ PowTwoArith85 m n k ((2 * Nat.lcm m n).factorization 2)
        (((4 : ℚ) ^ (Nat.lcm m n / m)) ^ t)} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ht, x, hx⟩
      refine ⟨ht, ?_⟩
      apply (exists_pow_two_pow_rat_iff_powTwoArith85 hm hn
        (pow_ne_zero _ h4neQ) _).mp
      refine ⟨x, ?_⟩
      rwa [map_pow]
    · rintro ⟨ht, hP⟩
      refine ⟨ht, ?_⟩
      obtain ⟨x, hx⟩ := (exists_pow_two_pow_rat_iff_powTwoArith85 hm hn
        (pow_ne_zero _ h4neQ) _).mpr hP
      refine ⟨x, ?_⟩
      rwa [map_pow] at hx
  have hset2 : {t : ℕ | 0 < t ∧ ∃ i : ℕ,
        i < 2 ^ ((2 * Nat.lcm m n).factorization 2) ∧ ∃ c : Fcyc m n k,
          (algebraMap ℚ (Fcyc m n k) ((k : ℚ) ^ (Nat.lcm m n / n))) ^ t =
            c ^ (2 ^ ((2 * Nat.lcm m n).factorization 2)) *
              (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (Nat.lcm m n / m))) ^ i} =
      {t : ℕ | 0 < t ∧ ∃ i : ℕ,
        i < 2 ^ ((2 * Nat.lcm m n).factorization 2) ∧
          PowTwoArith85 m n k ((2 * Nat.lcm m n).factorization 2)
            ((((k : ℤ) : ℚ) ^ (Nat.lcm m n / n)) ^ t /
              ((4 : ℚ) ^ (Nat.lcm m n / m)) ^ i)} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ht, i, hi, c, hc⟩
      refine ⟨ht, i, hi, ?_⟩
      have hne : ((((k : ℤ) : ℚ) ^ (Nat.lcm m n / n)) ^ t /
          ((4 : ℚ) ^ (Nat.lcm m n / m)) ^ i) ≠ 0 :=
        div_ne_zero (pow_ne_zero _ (pow_ne_zero _ hkQ)) (pow_ne_zero _ h4neQ)
      have hne2 : (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (Nat.lcm m n / m))) ^ i ≠ 0 :=
        pow_ne_zero _ h4neF
      apply (exists_pow_two_pow_rat_iff_powTwoArith85 hm hn hne _).mp
      refine ⟨c, ?_⟩
      rw [map_div₀,
        map_pow (algebraMap ℚ (Fcyc m n k)) (((k : ℤ) : ℚ) ^ (Nat.lcm m n / n)) t,
        map_pow (algebraMap ℚ (Fcyc m n k)) ((4 : ℚ) ^ (Nat.lcm m n / m)) i, hc]
      field_simp
    · rintro ⟨ht, i, hi, hP⟩
      refine ⟨ht, i, hi, ?_⟩
      have hne : ((((k : ℤ) : ℚ) ^ (Nat.lcm m n / n)) ^ t /
          ((4 : ℚ) ^ (Nat.lcm m n / m)) ^ i) ≠ 0 :=
        div_ne_zero (pow_ne_zero _ (pow_ne_zero _ hkQ)) (pow_ne_zero _ h4neQ)
      have hne2 : (algebraMap ℚ (Fcyc m n k) ((4 : ℚ) ^ (Nat.lcm m n / m))) ^ i ≠ 0 :=
        pow_ne_zero _ h4neF
      obtain ⟨c, hc⟩ := (exists_pow_two_pow_rat_iff_powTwoArith85 hm hn hne _).mpr hP
      refine ⟨c, ?_⟩
      rw [hc, map_div₀,
        map_pow (algebraMap ℚ (Fcyc m n k)) (((k : ℤ) : ℚ) ^ (Nat.lcm m n / n)) t,
        map_pow (algebraMap ℚ (Fcyc m n k)) ((4 : ℚ) ^ (Nat.lcm m n / m)) i,
        div_mul_cancel₀ _ hne2]
  rw [finrank_KMN_eq_general hm hn hk hr, finrank_twoStep_general hm hn hk]
  unfold d2arithAll
  rw [hset1, hset2]

/-- Regression at `s₂ ≤ 2`: `d2arithAll = d2arith` (Phase 73),
by cancellation against the two headlines. -/
theorem d2arithAll_eq_d2arith_of_factorization_two_le_two {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hsle : (2 * Nat.lcm m n).factorization 2 ≤ 2)
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    d2arithAll m n k = d2arith m n k := by
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hsge : 1 ≤ (2 * Nat.lcm m n).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (mul_ne_zero (by norm_num) hl_ne)
      (dvd_mul_right 2 _)
  have h2' : Module.finrank ℚ (KMN m n k) =
      (2 * Nat.lcm m n).totient * oddPart m * oddPart n * d2arith m n k := by
    rw [finrank_KMN_eq_arithComplete_general hm hn hk hr]
    rcases (by omega : (2 * Nat.lcm m n).factorization 2 = 1 ∨
        (2 * Nat.lcm m n).factorization 2 = 2) with hs | hs
    · rw [d2arithGeneral_eq_d2arith_of_factorization_two_eq_one hs]
    · rw [d2arithGeneral_eq_d2arith_of_factorization_two_eq_two hs]
  have heq : (2 * Nat.lcm m n).totient * oddPart m * oddPart n * d2arithAll m n k =
      (2 * Nat.lcm m n).totient * oddPart m * oddPart n * d2arith m n k :=
    (finrank_KMN_eq_arithComplete_all hm hn hk hr).symm.trans h2'
  have hpos : (2 * Nat.lcm m n).totient * oddPart m * oddPart n ≠ 0 :=
    mul_ne_zero (mul_ne_zero
      (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (mul_ne_zero (by norm_num) hl_ne))).ne'
      (oddPart_pos (Nat.pos_of_ne_zero hm)).ne')
      (oddPart_pos (Nat.pos_of_ne_zero hn)).ne'
  exact mul_left_cancel₀ hpos heq

/-- Regression at `s₂ = 3`: `d2arithAll = d2arithThree84`
(Phase 84, complete arithmetic), by cancellation. -/
theorem d2arithAll_eq_d2arithThree84_of_factorization_two_eq_three {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0)
    [NumberField (Fcyc m n k)] [NumberField (KMN m n k)]
    (hs3 : (2 * Nat.lcm m n).factorization 2 = 3)
    (hr : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ (q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :
    d2arithAll m n k = d2arithThree84 m n k := by
  have hl_ne : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have heq : (2 * Nat.lcm m n).totient * oddPart m * oddPart n * d2arithAll m n k =
      (2 * Nat.lcm m n).totient * oddPart m * oddPart n * d2arithThree84 m n k :=
    (finrank_KMN_eq_arithComplete_all hm hn hk hr).symm.trans
      (finrank_KMN_eq_arithComplete_general_s2three hm hn hk hs3 hr)
  have hpos : (2 * Nat.lcm m n).totient * oddPart m * oddPart n ≠ 0 :=
    mul_ne_zero (mul_ne_zero
      (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (mul_ne_zero (by norm_num) hl_ne))).ne'
      (oddPart_pos (Nat.pos_of_ne_zero hm)).ne')
      (oddPart_pos (Nat.pos_of_ne_zero hn)).ne'
  exact mul_left_cancel₀ hpos heq

end ProofGen.Erdos479
