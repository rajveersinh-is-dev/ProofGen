module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

/-!
# Erdős Problem 479: Phase 204 — a minimal validated-numerics foundation

Mathlib (Phase 202 inventory) has **no** interval or ball arithmetic and no
rounded-arithmetic library. This file builds the smallest useful substitute:
exact rational-endpoint intervals with proved containment theorems, and a
rigorous `exp` inclusion derived from Mathlib's Taylor remainder bound
`Real.exp_bound`.

## Design

* `RatInterval` is a pair of rationals `lo ≤ hi`. Rational endpoints are
  exact, so all interval operations are exact (no rounding error).
* `RatInterval.Mem I x` means `(I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)`.
* Every operation comes with a containment theorem: from `x ∈ I`, `y ∈ J`
  conclude `x + y ∈ I.add J`, `x * y ∈ I.mul J`, etc.
* `RatInterval.expRat a n` encloses `exp a` for a rational `a` with
  `|a| ≤ 1`: the endpoints are the Taylor sum `∑_{m<n} a^m/m!` ∓ the
  remainder bound `|a|^n·(n+1)/(n!·n)` from `Real.exp_bound`.
* Range reduction to arbitrary rational `a` is done by `exp a = (exp (a/N))^N`
  with `N = ⌈|a|⌉ + 1`, using the interval power operation.
* Demos: `Real.exp 1 ∈ [2.7, 2.72]`, both from the Taylor inclusion and from
  Mathlib's hard-coded decimal bounds `Real.exp_one_gt_d9`/`exp_one_lt_d9`.

Trigonometric inclusions are not attempted here: Mathlib has only local
Taylor bounds for `sin`/`cos`, and enclosing `sin x` for `x` up to a rational
multiple of `π` needs certified `π` interval arithmetic, which is a separate
project.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- A closed interval `[lo, hi]` with rational endpoints and a proof that it is
nonempty. All arithmetic on endpoints stays in `ℚ`, hence is exact. -/
structure RatInterval where
  /-- Lower endpoint. -/
  lo : ℚ
  /-- Upper endpoint. -/
  hi : ℚ
  /-- The interval is nonempty. -/
  valid : lo ≤ hi

namespace RatInterval

/-- Membership of a real number in a rational interval. -/
def Mem (I : RatInterval) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

theorem mem_iff {I : RatInterval} {x : ℝ} :
    I.Mem x ↔ (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) := Iff.rfl

/-- `I ⊆ J` as subsets of `ℝ`. -/
def Subset (I J : RatInterval) : Prop := ∀ x, I.Mem x → J.Mem x

theorem subset_refl (I : RatInterval) : I.Subset I := fun _ h => h

theorem subset_trans {I J K : RatInterval} (h1 : I.Subset J) (h2 : J.Subset K) : I.Subset K :=
  fun x hx => h2 x (h1 x hx)

/-- Interval inclusion from rational endpoint comparisons. -/
theorem subset_of_endpoints {I J : RatInterval} (h1 : J.lo ≤ I.lo) (h2 : I.hi ≤ J.hi) :
    I.Subset J := by
  intro x hx
  exact ⟨(by exact_mod_cast h1 : (J.lo : ℝ) ≤ (I.lo : ℝ)).trans hx.1,
    hx.2.trans (by exact_mod_cast h2 : (I.hi : ℝ) ≤ (J.hi : ℝ))⟩

/-! ### Addition and negation -/

/-- Interval addition: `[a, b] + [c, d] = [a + c, b + d]`. -/
def add (I J : RatInterval) : RatInterval where
  lo := I.lo + J.lo
  hi := I.hi + J.hi
  valid := add_le_add I.valid J.valid

/-- Interval negation: `-[a, b] = [-b, -a]`. -/
def neg (I : RatInterval) : RatInterval where
  lo := -I.hi
  hi := -I.lo
  valid := neg_le_neg I.valid

/-- Interval subtraction: `I - J = I + (-J)`. -/
def sub (I J : RatInterval) : RatInterval := I.add J.neg

theorem mem_add {I J : RatInterval} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) :
    (I.add J).Mem (x + y) := by
  constructor
  · have h : ((I.add J).lo : ℝ) = (I.lo : ℝ) + (J.lo : ℝ) := by
      simp [add]
    rw [h]
    linarith [hx.1, hy.1]
  · have h : ((I.add J).hi : ℝ) = (I.hi : ℝ) + (J.hi : ℝ) := by
      simp [add]
    rw [h]
    linarith [hx.2, hy.2]

theorem mem_neg {I : RatInterval} {x : ℝ} (hx : I.Mem x) : I.neg.Mem (-x) := by
  constructor
  · have h : (I.neg.lo : ℝ) = -(I.hi : ℝ) := by
      simp [neg]
    rw [h]
    linarith [hx.2]
  · have h : (I.neg.hi : ℝ) = -(I.lo : ℝ) := by
      simp [neg]
    rw [h]
    linarith [hx.1]

theorem mem_sub {I J : RatInterval} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) :
    (I.sub J).Mem (x - y) := by
  have h := mem_add hx (mem_neg hy)
  simpa [sub, sub_eq_add_neg] using h

/-- The singleton interval `[q, q]`. -/
def point (q : ℚ) : RatInterval := ⟨q, q, le_rfl⟩

/-- The interval `[1, 1]`, the unit of multiplication. -/
def one : RatInterval := point 1

theorem mem_point (q : ℚ) : (point q).Mem (q : ℝ) := ⟨le_rfl, le_rfl⟩

theorem mem_one : (one : RatInterval).Mem 1 := by
  simpa [one] using mem_point 1

/-! ### Multiplication

The general product interval uses the minimum and maximum of the four endpoint
products `a·c, a·d, b·c, b·d`; this is sharp for all sign combinations. -/

/-- Interval multiplication: the convex hull of the four endpoint products. -/
def mul (I J : RatInterval) : RatInterval where
  lo := min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))
  hi := max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))
  valid := by
    refine le_trans (min_le_left _ _) (le_trans (min_le_left _ _) ?_)
    exact le_trans (le_max_left _ _) (le_max_left _ _)

/-- The scalar case: for `y ∈ [l', h']` and a constant `c`,
`c·y` lies between the min and max of `c·l'` and `c·h'`. -/
private theorem mul_mem_Icc_const {l' h' y c : ℝ} (hl' : l' ≤ y) (hy : y ≤ h') :
    min (c * l') (c * h') ≤ c * y ∧ c * y ≤ max (c * l') (c * h') := by
  constructor
  · rcases le_total 0 c with hc | hc
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl' hc)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy hc)
  · rcases le_total 0 c with hc | hc
    · exact (mul_le_mul_of_nonneg_left hy hc).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hl' hc).trans (le_max_left _ _)

/-- The real-variable rectangle bound underlying `mul`: a product `x·y` with
`x ∈ [l, h]`, `y ∈ [l', h']` lies between the min and max of the four endpoint
products. -/
private theorem mul_mem_Icc_real {l h l' h' x y : ℝ} (hl : l ≤ x) (hx : x ≤ h)
    (hl' : l' ≤ y) (hy : y ≤ h') :
    min (min (l * l') (l * h')) (min (h * l') (h * h')) ≤ x * y ∧
      x * y ≤ max (max (l * l') (l * h')) (max (h * l') (h * h')) := by
  constructor
  · rcases le_total 0 y with hy0 | hy0
    · -- `y ≥ 0`: `x·y ≥ l·y`
      have h1 : l * y ≤ x * y := mul_le_mul_of_nonneg_right hl hy0
      have h2 : min (l * l') (l * h') ≤ l * y := (mul_mem_Icc_const hl' hy).1
      have h3 : min (min (l * l') (l * h')) (min (h * l') (h * h'))
          ≤ min (l * l') (l * h') := min_le_left _ _
      linarith
    · -- `y ≤ 0`: `x·y ≥ h·y`
      have h1 : h * y ≤ x * y := mul_le_mul_of_nonpos_right hx hy0
      have h2 : min (h * l') (h * h') ≤ h * y := (mul_mem_Icc_const hl' hy).1
      have h3 : min (min (l * l') (l * h')) (min (h * l') (h * h'))
          ≤ min (h * l') (h * h') := min_le_right _ _
      linarith
  · rcases le_total 0 y with hy0 | hy0
    · -- `y ≥ 0`: `x·y ≤ h·y`
      have h1 : x * y ≤ h * y := mul_le_mul_of_nonneg_right hx hy0
      have h2 : h * y ≤ max (h * l') (h * h') := (mul_mem_Icc_const hl' hy).2
      have h3 : max (h * l') (h * h')
          ≤ max (max (l * l') (l * h')) (max (h * l') (h * h')) := le_max_right _ _
      linarith
    · -- `y ≤ 0`: `x·y ≤ l·y`
      have h1 : x * y ≤ l * y := mul_le_mul_of_nonpos_right hl hy0
      have h2 : l * y ≤ max (l * l') (l * h') := (mul_mem_Icc_const hl' hy).2
      have h3 : max (l * l') (l * h')
          ≤ max (max (l * l') (l * h')) (max (h * l') (h * h')) := le_max_left _ _
      linarith

theorem mem_mul {I J : RatInterval} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) :
    (I.mul J).Mem (x * y) := by
  have h := mul_mem_Icc_real (l := (I.lo : ℝ)) (h := (I.hi : ℝ)) (l' := (J.lo : ℝ))
    (h' := (J.hi : ℝ)) hx.1 hx.2 hy.1 hy.2
  constructor
  · have hcast : ((I.mul J).lo : ℝ)
        = min (min ((I.lo : ℝ) * (J.lo : ℝ)) ((I.lo : ℝ) * (J.hi : ℝ)))
            (min ((I.hi : ℝ) * (J.lo : ℝ)) ((I.hi : ℝ) * (J.hi : ℝ))) := by
      simp only [mul]
      rw [Rat.cast_min, Rat.cast_min, Rat.cast_min]
      push_cast
      ring_nf
    rw [hcast]
    exact h.1
  · have hcast : ((I.mul J).hi : ℝ)
        = max (max ((I.lo : ℝ) * (J.lo : ℝ)) ((I.lo : ℝ) * (J.hi : ℝ)))
            (max ((I.hi : ℝ) * (J.lo : ℝ)) ((I.hi : ℝ) * (J.hi : ℝ))) := by
      simp only [mul]
      rw [Rat.cast_max, Rat.cast_max, Rat.cast_max]
      push_cast
      ring_nf
    rw [hcast]
    exact h.2

/-- Interval power `I^n` (with `I^0 = [1, 1]`). -/
def pow (I : RatInterval) : ℕ → RatInterval
  | 0 => one
  | n + 1 => (pow I n).mul I

theorem mem_pow {I : RatInterval} {x : ℝ} (hx : I.Mem x) (n : ℕ) :
    (I.pow n).Mem (x ^ n) := by
  induction n with
  | zero => exact mem_one
  | succ n ih =>
      show (I.pow (n + 1)).Mem (x ^ (n + 1))
      rw [pow_succ]
      exact mem_mul ih hx

/-! ### Inversion and absolute value -/

/-- Interval inversion for an interval strictly away from `0`:
`1/[a, b] = [1/b, 1/a]` when `0 < a`. -/
def inv (I : RatInterval) (h : 0 < I.lo) : RatInterval where
  lo := 1 / I.hi
  hi := 1 / I.lo
  valid := one_div_le_one_div_of_le h I.valid

theorem mem_inv {I : RatInterval} {x : ℝ} (hx : I.Mem x) (h : 0 < I.lo) :
    (I.inv h).Mem x⁻¹ := by
  have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast h : (0 : ℝ) < (I.lo : ℝ)) hx.1
  have hh : 0 < (I.hi : ℝ) := lt_of_lt_of_le hx0 hx.2
  constructor
  · have hcast : ((I.inv h).lo : ℝ) = 1 / (I.hi : ℝ) := by
      simp [inv]
    rw [hcast]
    rw [← one_div]
    exact one_div_le_one_div_of_le hx0 hx.2
  · have hcast : ((I.inv h).hi : ℝ) = 1 / (I.lo : ℝ) := by
      simp [inv]
    rw [hcast]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast h : (0 : ℝ) < (I.lo : ℝ)) hx.1

/-- Interval division by a strictly positive interval. -/
def div (I J : RatInterval) (h : 0 < J.lo) : RatInterval := I.mul (J.inv h)

theorem mem_div {I J : RatInterval} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) (h : 0 < J.lo) :
    (I.div J h).Mem (x / y) := by
  have := mem_mul hx (mem_inv hy h)
  simpa [div, div_eq_mul_inv] using this

/-- Interval absolute value: `|[a, b]| ⊆ [0, max(|a|, |b|)]`. -/
def abs (I : RatInterval) : RatInterval where
  lo := 0
  hi := max |I.lo| |I.hi|
  valid := le_trans (abs_nonneg I.lo) (le_max_left _ _)

theorem mem_abs {I : RatInterval} {x : ℝ} (hx : I.Mem x) : I.abs.Mem |x| := by
  constructor
  · simp [abs]
  · have hM : |x| ≤ max |(I.lo : ℝ)| |(I.hi : ℝ)| := by
      apply abs_le.mpr
      constructor
      · have h1 : -|(I.lo : ℝ)| ≤ (I.lo : ℝ) := neg_abs_le _
        have h2 : -(max |(I.lo : ℝ)| |(I.hi : ℝ)|) ≤ -|(I.lo : ℝ)| := by
          linarith [le_max_left |(I.lo : ℝ)| |(I.hi : ℝ)|]
        linarith [hx.1]
      · have h1 : (I.hi : ℝ) ≤ |(I.hi : ℝ)| := le_abs_self _
        have h2 : |(I.hi : ℝ)| ≤ max |(I.lo : ℝ)| |(I.hi : ℝ)| := le_max_right _ _
        linarith [hx.2]
    have hcast : ((I.abs.hi : ℚ) : ℝ) = max |(I.lo : ℝ)| |(I.hi : ℝ)| := by
      simp only [abs]
      rw [Rat.cast_max, Rat.cast_abs, Rat.cast_abs]
    rw [hcast]
    exact hM

/-! ### Taylor enclosures for `exp` -/

/-- Taylor polynomial of `exp` at `a`, truncated at order `n`: `∑_{m<n} a^m/m!`. -/
def expTaylor (a : ℚ) (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range n, a ^ m / (m.factorial : ℚ)

/-- Taylor remainder bound `|a|^n·(n+1)/(n!·n)` (the bound in `Real.exp_bound`). -/
def expRem (a : ℚ) (n : ℕ) : ℚ :=
  |a| ^ n * (n.succ / (n.factorial * n))

theorem expRem_nonneg (a : ℚ) (n : ℕ) : 0 ≤ expRem a n := by
  unfold expRem
  positivity

/-- Rational enclosure of `exp a` for `|a| ≤ 1`: the Taylor sum ± the remainder
bound of `Real.exp_bound`. -/
def expRat (a : ℚ) (n : ℕ) (_hn : 0 < n) (_ha : |(a : ℝ)| ≤ 1) : RatInterval where
  lo := expTaylor a n - expRem a n
  hi := expTaylor a n + expRem a n
  valid := by
    have h := expRem_nonneg a n
    linarith

/-- **Taylor inclusion for `exp`:** for a rational `a` with `|a| ≤ 1` and `n > 0`,
`exp a` lies in the rational interval `[∑_{m<n} a^m/m! - R, ∑_{m<n} a^m/m! + R]`
with `R = |a|^n·(n+1)/(n!·n)`. This is the validated-numerics core of the file:
the only analytic input is Mathlib's `Real.exp_bound`. -/
theorem exp_mem_expRat (a : ℚ) (n : ℕ) (hn : 0 < n) (ha : |(a : ℝ)| ≤ 1) :
    (expRat a n hn ha).Mem (Real.exp (a : ℝ)) := by
  have hb := Real.exp_bound ha hn
  have hS : ((expTaylor a n : ℚ) : ℝ)
      = ∑ m ∈ Finset.range n, (a : ℝ) ^ m / (m.factorial : ℝ) := by
    simp only [expTaylor]
    push_cast
    rfl
  have hE : ((expRem a n : ℚ) : ℝ)
      = |(a : ℝ)| ^ n * (n.succ / (n.factorial * n)) := by
    simp only [expRem]
    push_cast
    rfl
  have hlow : (expTaylor a n : ℝ) - Real.exp (a : ℝ) ≤ (expRem a n : ℝ) := by
    rw [hS, hE]
    exact (abs_sub_le_iff.1 hb).2
  have hup : Real.exp (a : ℝ) - (expTaylor a n : ℝ) ≤ (expRem a n : ℝ) := by
    rw [hS, hE]
    exact (abs_sub_le_iff.1 hb).1
  constructor
  · have hlo : ((expRat a n hn ha).lo : ℝ)
        = (expTaylor a n : ℝ) - (expRem a n : ℝ) := by
      simp only [expRat]
      push_cast
      rfl
    rw [hlo]
    linarith
  · have hhi : ((expRat a n hn ha).hi : ℝ)
        = (expTaylor a n : ℝ) + (expRem a n : ℝ) := by
      simp only [expRat]
      push_cast
      rfl
    rw [hhi]
    linarith

/-- **Exponential of an interval:** for `x ∈ [a, b]` with `|a|, |b| ≤ 1`,
`exp x` lies between the lower Taylor endpoint at `a` and the upper Taylor
endpoint at `b` (monotonicity of `exp` plus `exp_mem_expRat` at both ends). -/
def exp (I : RatInterval) (n : ℕ) (hn : 0 < n)
    (ha : |(I.lo : ℝ)| ≤ 1) (hb : |(I.hi : ℝ)| ≤ 1) : RatInterval where
  lo := (expRat I.lo n hn ha).lo
  hi := (expRat I.hi n hn hb).hi
  valid := by
    have h1 := (exp_mem_expRat I.lo n hn ha).1
    have h2 : Real.exp (I.lo : ℝ) ≤ Real.exp (I.hi : ℝ) :=
      Real.exp_le_exp.mpr (by exact_mod_cast I.valid)
    have h3 := (exp_mem_expRat I.hi n hn hb).2
    have h4 : ((expRat I.lo n hn ha).lo : ℝ) ≤ ((expRat I.hi n hn hb).hi : ℝ) := by
      linarith
    exact_mod_cast h4

theorem mem_exp {I : RatInterval} {x : ℝ} (hx : I.Mem x) (n : ℕ) (hn : 0 < n)
    (ha : |(I.lo : ℝ)| ≤ 1) (hb : |(I.hi : ℝ)| ≤ 1) :
    (I.exp n hn ha hb).Mem (Real.exp x) := by
  constructor
  · exact (exp_mem_expRat I.lo n hn ha).1.trans (Real.exp_le_exp.mpr hx.1)
  · exact (Real.exp_le_exp.mpr hx.2).trans (exp_mem_expRat I.hi n hn hb).2

/-- Range-reduction scale `N = ⌈|a|⌉ + 1` for a rational `a`. -/
def expScale (a : ℚ) : ℕ := ⌈|a|⌉₊ + 1

theorem expScale_pos (a : ℚ) : 0 < expScale a := Nat.succ_pos _

theorem abs_le_expScale (a : ℚ) : |a| ≤ (expScale a : ℚ) := by
  have h1 : |a| ≤ (⌈|a|⌉₊ : ℚ) := Nat.le_ceil |a|
  have h2 : (⌈|a|⌉₊ : ℚ) ≤ (expScale a : ℚ) := by
    exact_mod_cast Nat.le_succ ⌈|a|⌉₊
  linarith

theorem abs_div_expScale_le_one (a : ℚ) : |((a / expScale a : ℚ) : ℝ)| ≤ 1 := by
  have hNpos := expScale_pos a
  have hNℝ : (0 : ℝ) < (expScale a : ℝ) := by exact_mod_cast hNpos
  rw [Rat.cast_div, abs_div,
    show |((expScale a : ℚ) : ℝ)| = (expScale a : ℝ) by
      rw [Rat.cast_natCast, abs_of_pos hNℝ],
    div_le_one hNℝ]
  exact_mod_cast abs_le_expScale a

/-- **Unrestricted rational inclusion for `exp`:** the Taylor enclosure at
`a/N`, `N = ⌈|a|⌉ + 1`, raised to the `N`-th interval power. Since `|a/N| ≤ 1`
and `exp a = exp (N·(a/N)) = (exp (a/N))^N`, this encloses `exp a` for every
rational `a`. -/
def expRatAll (a : ℚ) (n : ℕ) (hn : 0 < n) : RatInterval :=
  (expRat (a / expScale a) n hn (abs_div_expScale_le_one a)).pow (expScale a)

theorem exp_mem_expRatAll (a : ℚ) (n : ℕ) (hn : 0 < n) :
    (expRatAll a n hn).Mem (Real.exp (a : ℝ)) := by
  have hNpos := expScale_pos a
  have hNℝ0 : (expScale a : ℝ) ≠ 0 := by
    exact_mod_cast hNpos.ne'
  have hexp : Real.exp (a : ℝ) = Real.exp ((a / expScale a : ℚ) : ℝ) ^ expScale a := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [hexp]
  exact mem_pow (exp_mem_expRat (a / expScale a) n hn (abs_div_expScale_le_one a))
    (expScale a)

/-! ### Demos -/

/-- `exp 1` lies in the Taylor interval of order `8`. -/
theorem exp_one_mem_eight :
    (expRat 1 8 (by norm_num) (by norm_num)).Mem (Real.exp 1) := by
  simpa using exp_mem_expRat 1 8 (by norm_num) (by norm_num)

/-- **Demo (validated inclusion):** `2.7 ≤ exp 1 ≤ 2.72`, from the Taylor
enclosure at order `8` and exact rational endpoint comparisons. -/
theorem exp_one_mem_demo : (2.7 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 2.72 := by
  have hsub : (expRat 1 8 (by norm_num) (by norm_num)).Subset ⟨2.7, 2.72, by norm_num⟩ :=
    subset_of_endpoints (by norm_num [expRat, expTaylor, expRem])
      (by norm_num [expRat, expTaylor, expRem])
  exact hsub (Real.exp 1) exp_one_mem_eight

/-- **Demo (Mathlib decimal bounds):** `2.7 ≤ exp 1 ≤ 2.72` from
`Real.exp_one_gt_d9` and `Real.exp_one_lt_d9`. -/
theorem exp_one_mem_demo_d9 : (2.7 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 2.72 :=
  ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

/-- **Demo (interval composition):** `exp 1 + exp (-1) ∈ [3.08, 3.09]`, by
adding the Taylor enclosures at `1` and `-1` and comparing endpoints. -/
theorem exp_one_add_exp_neg_one_demo :
    (3.08 : ℝ) ≤ Real.exp 1 + Real.exp (-1) ∧ Real.exp 1 + Real.exp (-1) ≤ 3.09 := by
  have h1 : (expRat 1 8 (by norm_num) (by norm_num)).Mem (Real.exp 1) := exp_one_mem_eight
  have h2 : (expRat (-1) 8 (by norm_num) (by norm_num)).Mem (Real.exp (-1)) := by
    simpa using exp_mem_expRat (-1) 8 (by norm_num) (by norm_num)
  have hsum := mem_add h1 h2
  have hsub : ((expRat 1 8 (by norm_num) (by norm_num)).add
      (expRat (-1) 8 (by norm_num) (by norm_num))).Subset ⟨3.08, 3.09, by norm_num⟩ :=
    subset_of_endpoints (by norm_num [add, expRat, expTaylor, expRem])
      (by norm_num [add, expRat, expTaylor, expRem])
  exact hsub _ hsum

end RatInterval

end ProofGen.Erdos479
