module

public import ProofGen.Erdos479.Phase205Trig
public import ProofGen.Erdos479.Phase205LogTail
public import ProofGen.Erdos479.Phase203EtaLower

/-!
# Erdős Problem 479: Phase 206 — a complex-eta box enclosure and a strip lower bound

Phase 204 built exact rational-endpoint intervals (`RatInterval`) and a
validated Taylor inclusion for `exp`; Phase 205 added certified `sin`/`cos`
enclosures, a complex exponential inclusion, the paired eta tail bound and a
quarter-grid enclosure of `log n`. This file assembles those pieces into an
enclosure of the Dirichlet eta function on a box of the right strip and turns
it into a proved lower bound.

## Contents

* `expAll206` / `mem_expAll206`: interval enclosure of `exp` at the fixed
  range-reduction scale `6` (so the interval power always has a numeral
  exponent), and `cexp_mem_cexpAll206`, the real/imaginary part inclusion for
  `exp (x + i y)` with no restriction on `y`.
* `sumRange206` / `mem_sumRange206`: interval summation with membership.
* `logGridI206` / `logI206` / `mem_logI206`: the explicit quarter-grid
  enclosure `log n ∈ [k/4, (k+1)/4]` for `n ≤ 8` (the table of
  `exists_logRat_mem205` restricted to the range needed here; `log 1 = 0`).
* `boxS206 = [3/2, 2]`, `boxT206 = [-1/2, 1/2]`: the box of the strip bound.
* `cpowExpBox206`: the exponent box `(-σ log n, -t log n)` of `n^{-s}`,
  `cpowPair206` / `cpowBox206` / `mem_cpowBox206`: the real and imaginary part
  enclosures of `n^{-s} = exp (-σ log n + i (-t log n))`.
* `etaPairBox206` / `mem_etaPairBox206`: enclosures of the paired eta term
  `(2k+1)^{-s} - (2k+2)^{-s}` for `k < 4`.
* `etaPartialReal206` / `etaPartialIm206` / `mem_etaPartial206`: enclosures of
  the partial sum `∑_{k<K}` for `K ≤ 4`.
* `etaEnclosure206` / `mem_etaEnclosure206`: partial sum plus the tail ball
  `[-1/8, 1/8]` (`norm_dirichletEta_tail_le205` at `K = 4`).
* `etaEnclosure206_lo_pos`: the computed positivity
  `1/10 ≤ (etaEnclosure206 4).1.lo` (a `norm_num` certificate).
* `eta_lower_box206` / `eta_lower_right_strip206`: `‖η(s)‖ ≥ 1/10` on the box
  `3/2 ≤ Re s ≤ 2`, `|Im s| ≤ 1/2`.

## Tier

This is **tier B**: the lower bound is proved for the single box
`3/2 ≤ Re s ≤ 2`, `|Im s| ≤ 1/2`, not for the full `|Im s| ≤ 2`. At larger
`|Im s|` the phase uncertainty `|t|·(log n interval width)` widens the
enclosure until it contains `0`, so the positivity test used here cannot
close; covering `|Im s| ≤ 2` would need a tiling into many boxes with
individually checked enclosures. No statement about `|Im s| > 1/2` is
claimed.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset

noncomputable section

namespace RatInterval

/-! ### Exponential and complex-exponential inclusion at fixed scale -/

/-- **Interval enclosure of `exp` at the fixed range-reduction scale `6`.**
The lower endpoint comes from `expGrid205` at `I.lo`, the upper endpoint from
`expGrid205` at `I.hi`; since the exponent of the interval power is the
numeral `6`, no variable-exponent power is ever unfolded. -/
def expAll206 (I : RatInterval) (hlo : |(I.lo : ℝ)| ≤ 6) (hhi : |(I.hi : ℝ)| ≤ 6) :
    RatInterval where
  lo := (expGrid205 I.lo hlo).lo
  hi := (expGrid205 I.hi hhi).hi
  valid := by
    have h1 : ((expGrid205 I.lo hlo).lo : ℝ) ≤ Real.exp (I.lo : ℝ) :=
      (exp_mem_expGrid205 hlo).1
    have h2 : Real.exp (I.lo : ℝ) ≤ Real.exp (I.hi : ℝ) :=
      Real.exp_le_exp.mpr (by exact_mod_cast I.valid)
    have h3 : Real.exp (I.hi : ℝ) ≤ ((expGrid205 I.hi hhi).hi : ℝ) :=
      (exp_mem_expGrid205 hhi).2
    have h4 : ((expGrid205 I.lo hlo).lo : ℝ) ≤ ((expGrid205 I.hi hhi).hi : ℝ) :=
      h1.trans (h2.trans h3)
    exact_mod_cast h4

/-- **Membership for `expAll206`:** for `x ∈ I`, `exp x` lies in the enclosure. -/
theorem mem_expAll206 {I : RatInterval} {x : ℝ} (hx : I.Mem x)
    (hlo : |(I.lo : ℝ)| ≤ 6) (hhi : |(I.hi : ℝ)| ≤ 6) :
    (expAll206 I hlo hhi).Mem (Real.exp x) := by
  constructor
  · exact (exp_mem_expGrid205 hlo).1.trans (Real.exp_le_exp.mpr hx.1)
  · exact (Real.exp_le_exp.mpr hx.2).trans (exp_mem_expGrid205 hhi).2

/-- **Complex exponential inclusion for arbitrary boxes:** for `x ∈ Ix`,
`y ∈ Iy`, the real and imaginary parts of `exp (x + i y) = e^x (cos y + i sin y)`
lie in the products of the `exp` enclosure with the midpoint-Lipschitz
enclosures of `cos` and `sin` (10 Taylor terms). No restriction on `y` is
needed. -/
theorem cexp_mem_cexpAll206 {Ix Iy : RatInterval} {x y : ℝ} (hx : Ix.Mem x) (hy : Iy.Mem y)
    (hlo : |(Ix.lo : ℝ)| ≤ 6) (hhi : |(Ix.hi : ℝ)| ≤ 6) :
    ((expAll206 Ix hlo hhi).mul (cosRatLip Iy 10)).Mem
        (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)).re ∧
      ((expAll206 Ix hlo hhi).mul (sinRatLip Iy 10)).Mem
        (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)).im := by
  have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  constructor
  · rw [Complex.exp_re, hre, him]
    exact mem_mul (mem_expAll206 hx hlo hhi) (mem_cosRatLip hy 10)
  · rw [Complex.exp_im, hre, him]
    exact mem_mul (mem_expAll206 hx hlo hhi) (mem_sinRatLip hy 10)

/-! ### Interval summation -/

/-- Interval sum of a finite sequence of intervals, `∑_{k<N} f k`; the empty
sum is `[0, 0]`. -/
def sumRange206 (f : ℕ → RatInterval) : ℕ → RatInterval
  | 0 => point 0
  | N + 1 => (sumRange206 f N).add (f N)

/-- **Membership for the interval sum:** if `g k ∈ f k` for all `k < N`, then
`∑_{k<N} g k ∈ sumRange206 f N`. -/
theorem mem_sumRange206 (f : ℕ → RatInterval) (g : ℕ → ℝ) :
    ∀ (N : ℕ), (∀ k, k < N → (f k).Mem (g k)) →
      (sumRange206 f N).Mem (∑ k ∈ Finset.range N, g k)
  | 0, _ => by
      simpa [sumRange206] using mem_point 0
  | N + 1, hg => by
      rw [sumRange206, Finset.sum_range_succ]
      exact mem_add (mem_sumRange206 f g N fun k hk => hg k (Nat.lt_succ_of_lt hk))
        (hg N (Nat.lt_succ_self N))

end RatInterval

/-! ## The logarithm table -/

/-- Quarter-grid rational interval `[k/4, (k+1)/4]`. -/
def logGridI206 (k : ℕ) : RatInterval :=
  ⟨(k : ℚ) / 4, ((k + 1 : ℕ) : ℚ) / 4, by push_cast; linarith⟩

/-- **Membership on the quarter grid:** if `exp (k/4) ≤ n ≤ exp ((k+1)/4)`,
then `log n ∈ [k/4, (k+1)/4]`. -/
theorem mem_logGridI206 {n k : ℕ} (hn : 1 ≤ n)
    (h1 : Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ≤ n)
    (h2 : (n : ℝ) ≤ Real.exp ((((k + 1 : ℕ) : ℚ) / 4 : ℚ) : ℝ)) :
    (logGridI206 k).Mem (Real.log n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [Real.le_log_iff_exp_le hn0]
    exact h1
  · rw [Real.log_le_iff_le_exp hn0]
    exact h2

/-- `log n` enclosure for `n ≤ 8`: `log 1 = 0` and `log n ∈ [k/4, (k+1)/4]`
with the tabulated quarter-grid index `k` (the table of
`exists_logRat_mem205`). -/
def logI206 : ℕ → RatInterval
  | 1 => RatInterval.point 0
  | 2 => logGridI206 2
  | 3 => logGridI206 4
  | 4 => logGridI206 5
  | 5 => logGridI206 6
  | 6 => logGridI206 7
  | 7 => logGridI206 7
  | 8 => logGridI206 8
  | _ => RatInterval.point 0

/-- **The logarithm table is correct:** for `1 ≤ n ≤ 8`,
`logI206 n` contains `Real.log n`. -/
theorem mem_logI206 (n : ℕ) (h1 : 1 ≤ n) (h8 : n ≤ 8) : (logI206 n).Mem (Real.log n) := by
  interval_cases n
  · simpa [logI206] using RatInterval.mem_point 0
  · exact mem_logGridI206 (by norm_num)
      (exp_le_of_grid205 (k := 2) (n := 2) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 3) (n := 2) (by norm_num) (by norm_num [logGridLo205]))
  · exact mem_logGridI206 (by norm_num)
      (exp_le_of_grid205 (k := 4) (n := 3) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 5) (n := 3) (by norm_num) (by norm_num [logGridLo205]))
  · exact mem_logGridI206 (by norm_num)
      (exp_le_of_grid205 (k := 5) (n := 4) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 6) (n := 4) (by norm_num) (by norm_num [logGridLo205]))
  · exact mem_logGridI206 (by norm_num)
      (exp_le_of_grid205 (k := 6) (n := 5) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 7) (n := 5) (by norm_num) (by norm_num [logGridLo205]))
  · exact mem_logGridI206 (by norm_num)
      (exp_le_of_grid205 (k := 7) (n := 6) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 8) (n := 6) (by norm_num) (by norm_num [logGridLo205]))
  · exact mem_logGridI206 (by norm_num)
      (exp_le_of_grid205 (k := 7) (n := 7) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 8) (n := 7) (by norm_num) (by norm_num [logGridLo205]))
  · exact mem_logGridI206 (by norm_num)
      (exp_le_of_grid205 (k := 8) (n := 8) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 9) (n := 8) (by norm_num) (by norm_num [logGridLo205]))

/-! ## The box and the exponent enclosure -/

/-- The `σ`-box `[3/2, 2]` of the right strip. -/
def boxS206 : RatInterval := ⟨3/2, 2, by norm_num⟩

/-- The `t`-box `[-1/2, 1/2]`. -/
def boxT206 : RatInterval := ⟨-1/2, 1/2, by norm_num⟩

/-- The exponent box of `n^{-s}` for `s = σ + it`: the pair
`(-σ log n, -t log n)` enclosed by `cpowBox205`. -/
def cpowExpBox206 (n : ℕ) : RatInterval × RatInterval :=
  cpowBox205 boxS206 boxT206 (logI206 n)

/-- The real-part exponent of `n^{-s}` lies in `[-9/2, 0]` on the box, in
particular in `[-6, 6]`, so `exp` can be range-reduced at scale `6`. -/
theorem cpowExpBox206_fst_bounds (n : ℕ) (h1 : 1 ≤ n) (h8 : n ≤ 8) :
    |(((cpowExpBox206 n).1.lo : ℚ) : ℝ)| ≤ 6 ∧
      |(((cpowExpBox206 n).1.hi : ℚ) : ℝ)| ≤ 6 := by
  interval_cases n <;>
    norm_num [cpowExpBox206, cpowBox205, boxS206, boxT206, logI206, logGridI206,
      RatInterval.mul, RatInterval.neg, RatInterval.point]

/-! ## Enclosure of `n^{-s}` -/

/-- **Complex power identity for natural bases, in terms of `s` directly:**
`n^{-s} = exp (-Re s · log n + i (-Im s · log n))` for `n ≥ 1`. -/
theorem cpow_nat_eq_exp206 {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    (n : ℂ) ^ (-s) =
      Complex.exp ((-s.re * Real.log n : ℝ) + (-s.im * Real.log n : ℝ) * Complex.I) := by
  have hs : ((s.re : ℝ) : ℂ) + ((s.im : ℝ) : ℂ) * Complex.I = s := Complex.re_add_im s
  have harg : -s = -(((s.re : ℝ) : ℂ) + ((s.im : ℝ) : ℂ) * Complex.I) := by rw [hs]
  rw [harg, cpow_nat_eq205 hn s.re s.im]
  have hpow : (((n : ℝ) ^ (-s.re) : ℝ) : ℂ)
      = Complex.exp ((-s.re * Real.log n : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos (by exact_mod_cast hn : (0 : ℝ) < n), Complex.ofReal_exp]
    congr 1
    ring
  rw [hpow, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The box enclosure of `n^{-s}` (real part, imaginary part) for `n ≤ 8`,
built from the exponent box, the `exp` enclosure and the `cos`/`sin`
enclosures. -/
def cpowPair206 (n : ℕ) (h1 : 1 ≤ n) (h8 : n ≤ 8) : RatInterval × RatInterval :=
  let hb := cpowExpBox206_fst_bounds n h1 h8
  let ex := RatInterval.expAll206 (cpowExpBox206 n).1 hb.1 hb.2
  (ex.mul (RatInterval.cosRatLip (cpowExpBox206 n).2 10),
    ex.mul (RatInterval.sinRatLip (cpowExpBox206 n).2 10))

/-- The box enclosure of `n^{-s}` for all `n`, with the junk value `[0,0]`
outside `1 ≤ n ≤ 8`. -/
def cpowBox206 (n : ℕ) : RatInterval × RatInterval :=
  if h : 1 ≤ n ∧ n ≤ 8 then cpowPair206 n h.1 h.2
  else (RatInterval.point 0, RatInterval.point 0)

/-- **Membership for `n^{-s}`:** for `n ≤ 8` and `s` in the box,
`cpowBox206 n` encloses both the real and the imaginary part of `n^{-s}`. -/
theorem mem_cpowBox206 (s : ℂ) (hσ : boxS206.Mem s.re) (ht : boxT206.Mem s.im)
    {n : ℕ} (h1 : 1 ≤ n) (h8 : n ≤ 8) :
    (cpowBox206 n).1.Mem ((n : ℂ) ^ (-s)).re ∧
      (cpowBox206 n).2.Mem ((n : ℂ) ^ (-s)).im := by
  rw [cpowBox206, dite_eq_left ⟨h1, h8⟩]
  have hlog := mem_logI206 n h1 h8
  have hbox := mem_cpowBox205 hσ ht hlog
  have hce := RatInterval.cexp_mem_cexpAll206 (Ix := (cpowExpBox206 n).1)
    (Iy := (cpowExpBox206 n).2) hbox.1 hbox.2
    (cpowExpBox206_fst_bounds n h1 h8).1 (cpowExpBox206_fst_bounds n h1 h8).2
  rw [cpow_nat_eq_exp206 h1]
  exact hce

/-! ## Enclosure of the paired eta term -/

/-- Enclosure of the `k`-th paired eta term `(2k+1)^{-s} - (2k+2)^{-s}`;
`[0,0]` outside `k < 4`. -/
def etaPairBox206 (k : ℕ) : RatInterval × RatInterval :=
  ((cpowBox206 (2 * k + 1)).1.sub (cpowBox206 (2 * k + 2)).1,
    (cpowBox206 (2 * k + 1)).2.sub (cpowBox206 (2 * k + 2)).2)

/-- **Membership for the paired term:** for `k < 4` and `s` in the box,
`etaPairBox206 k` encloses both parts of `(2k+1)^{-s} - (2k+2)^{-s}`. -/
theorem mem_etaPairBox206 (s : ℂ) (hσ : boxS206.Mem s.re) (ht : boxT206.Mem s.im)
    {k : ℕ} (hk : k < 4) :
    (etaPairBox206 k).1.Mem (etaPair203 s k).re ∧
      (etaPairBox206 k).2.Mem (etaPair203 s k).im := by
  have h1 := mem_cpowBox206 s hσ ht (n := 2 * k + 1) (by omega) (by omega)
  have h2 := mem_cpowBox206 s hσ ht (n := 2 * k + 2) (by omega) (by omega)
  constructor
  · simpa only [etaPairBox206, etaPair203, Complex.sub_re] using RatInterval.mem_sub h1.1 h2.1
  · simpa only [etaPairBox206, etaPair203, Complex.sub_im] using RatInterval.mem_sub h1.2 h2.2

/-! ## Enclosure of the partial sum -/

/-- Real part of the interval partial sum `∑_{k<K} [(2k+1)^{-s} - (2k+2)^{-s}]`. -/
def etaPartialReal206 (K : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun k => (etaPairBox206 k).1) K

/-- Imaginary part of the interval partial sum. -/
def etaPartialIm206 (K : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun k => (etaPairBox206 k).2) K

/-- `Re` of a finite sum of complex numbers is the sum of the real parts. -/
theorem re_sum206 (K : ℕ) (f : ℕ → ℂ) :
    (∑ k ∈ Finset.range K, f k).re = ∑ k ∈ Finset.range K, (f k).re := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Complex.add_re, ih]

/-- `Im` of a finite sum of complex numbers is the sum of the imaginary parts. -/
theorem im_sum206 (K : ℕ) (f : ℕ → ℂ) :
    (∑ k ∈ Finset.range K, f k).im = ∑ k ∈ Finset.range K, (f k).im := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Complex.add_im, ih]

/-- **Membership for the partial sum:** for `K ≤ 4` and `s` in the box, both
parts of `∑_{k<K} [(2k+1)^{-s} - (2k+2)^{-s}]` are enclosed. -/
theorem mem_etaPartial206 (s : ℂ) (hσ : boxS206.Mem s.re) (ht : boxT206.Mem s.im)
    (K : ℕ) (hK : K ≤ 4) :
    (etaPartialReal206 K).Mem (∑ k ∈ Finset.range K, (etaPair203 s k).re) ∧
      (etaPartialIm206 K).Mem (∑ k ∈ Finset.range K, (etaPair203 s k).im) :=
  ⟨RatInterval.mem_sumRange206 _ _ K
      fun k hk => (mem_etaPairBox206 s hσ ht (by omega)).1,
    RatInterval.mem_sumRange206 _ _ K
      fun k hk => (mem_etaPairBox206 s hσ ht (by omega)).2⟩

/-! ## The eta enclosure and the tail -/

/-- The tail ball `[-1/8, 1/8]`. -/
def tailBall206 : RatInterval := ⟨-1/8, 1/8, by norm_num⟩

/-- Membership in the tail ball from an absolute-value bound. -/
theorem mem_tailBall206 {x : ℝ} (h : |x| ≤ (1 / 8 : ℝ)) : tailBall206.Mem x := by
  have h2 := abs_le.mp h
  have hlo : ((tailBall206.lo : ℚ) : ℝ) = -(1/8) := by norm_num [tailBall206]
  have hhi : ((tailBall206.hi : ℚ) : ℝ) = (1/8) := by norm_num [tailBall206]
  constructor
  · rw [hlo]; exact h2.1
  · rw [hhi]; exact h2.2

/-- Complex eta enclosure on the box: partial sum plus the tail ball. -/
def etaEnclosure206 (K : ℕ) : RatInterval × RatInterval :=
  ((etaPartialReal206 K).add tailBall206, (etaPartialIm206 K).add tailBall206)

/-- **The paired eta tail is at most `1/8`** on the box: from
`norm_dirichletEta_tail_le205` at `K = 4`,
`‖η(s) - ∑_{k<4}‖ ≤ ‖s‖ 8^{-Re s}/Re s ≤ 3 · (1/16 √2) · (2/3) ≤ 1/8`
using `‖s‖ ≤ 3` (`Re s ≤ 2`, `|Im s| ≤ 2`), `8^{-Re s} ≤ 8^{-3/2}` and
`1/Re s ≤ 2/3`. -/
theorem tail_le206 (s : ℂ) (hσ : (3 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 2)
    (him : |s.im| ≤ 2) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 4, etaPair203 s k‖ ≤ (1/8 : ℝ) := by
  have hs0 : (0 : ℝ) < s.re := by linarith
  have htail := norm_dirichletEta_tail_le205 s (by linarith) (K := 4) (by norm_num)
  rw [show (2 * (4 : ℕ) : ℝ) = 8 by norm_num] at htail
  refine htail.trans ?_
  have him' := abs_le.mp him
  have hnorm : ‖s‖ ≤ 3 := by
    have hsq : ‖s‖ ^ 2 ≤ 9 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_nonneg s.re, sq_nonneg s.im]
    nlinarith [norm_nonneg s]
  have hpow : (8 : ℝ) ^ (-s.re) ≤ (8 : ℝ) ^ (-(3/2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpow2 : (8 : ℝ) ^ (-(3/2) : ℝ) ≤ 1 / 8 * (1 / 2) := by
    have hsplit : (8 : ℝ) ^ (-(3/2) : ℝ)
        = (8 : ℝ) ^ (-1 : ℝ) * (8 : ℝ) ^ (-(1/2) : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    rw [hsplit]
    have h1 : (8 : ℝ) ^ (-1 : ℝ) = 1 / 8 := by norm_num
    have h2 : (8 : ℝ) ^ (-(1/2) : ℝ) ≤ 1 / 2 := by
      have h3 : (8 : ℝ) ^ (-(1/2) : ℝ) ≤ (4 : ℝ) ^ (-(1/2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num) (by norm_num)
      have h4 : (4 : ℝ) ^ (-(1/2) : ℝ) = 1 / 2 := by
        rw [show (-(1/2) : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
          ← Real.sqrt_eq_rpow]
        norm_num
      linarith
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hinv : 1 / s.re ≤ 2 / 3 := by
    rw [div_le_iff₀ hs0]
    linarith
  calc ‖s‖ * (8 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((8 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ 3 * ((1 / 8 * (1 / 2)) * (2 / 3)) := by
        have h2 : (8 : ℝ) ^ (-s.re) * (1 / s.re) ≤ (1 / 8 * (1 / 2)) * (2 / 3) :=
          mul_le_mul (hpow.trans hpow2) hinv (by positivity) (by positivity)
        exact mul_le_mul hnorm h2 (by positivity) (by norm_num)
    _ = 1 / 8 := by norm_num

/-- **Membership for the eta enclosure:** for `s` in the box,
`etaEnclosure206 4` encloses both the real and the imaginary part of `η(s)`. -/
theorem mem_etaEnclosure206 (s : ℂ) (hσ : boxS206.Mem s.re) (hσ32 : (3 / 2 : ℝ) ≤ s.re)
    (hσ2 : s.re ≤ 2) (ht : boxT206.Mem s.im) (ht2 : |s.im| ≤ 2) :
    (etaEnclosure206 4).1.Mem (dirichletEta s).re ∧
      (etaEnclosure206 4).2.Mem (dirichletEta s).im := by
  have hpart := mem_etaPartial206 s hσ ht 4 (by norm_num)
  have htail := tail_le206 s hσ32 hσ2 ht2
  have hballre : tailBall206.Mem
      (dirichletEta s - ∑ k ∈ Finset.range 4, etaPair203 s k).re :=
    mem_tailBall206 ((Complex.abs_re_le_norm _).trans htail)
  have hballim : tailBall206.Mem
      (dirichletEta s - ∑ k ∈ Finset.range 4, etaPair203 s k).im :=
    mem_tailBall206 ((Complex.abs_im_le_norm _).trans htail)
  constructor
  · have hre : (dirichletEta s).re
        = (∑ k ∈ Finset.range 4, etaPair203 s k).re
          + (dirichletEta s - ∑ k ∈ Finset.range 4, etaPair203 s k).re := by
      rw [← Complex.add_re]
      ring
    rw [hre, re_sum206]
    exact RatInterval.mem_add hpart.1 hballre
  · have him : (dirichletEta s).im
        = (∑ k ∈ Finset.range 4, etaPair203 s k).im
          + (dirichletEta s - ∑ k ∈ Finset.range 4, etaPair203 s k).im := by
      rw [← Complex.add_im]
      ring
    rw [him, im_sum206]
    exact RatInterval.mem_add hpart.2 hballim

/-! ## The computed positivity certificate and the lower bound -/

set_option maxHeartbeats 8000000 in
-- The final certificate unfolds the whole 8-term interval enclosure and does
-- exact rational arithmetic on the Taylor endpoints; the default heartbeat
-- budget of `norm_num` is not enough for that single computation.
/-- **Computed positivity certificate:** the real part enclosure of `η` on the
box has lower endpoint at least `1/10`. This is a `norm_num` certificate over
exact rational arithmetic. -/
theorem etaEnclosure206_lo_pos : (1/10 : ℚ) ≤ (etaEnclosure206 4).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure206, etaPartialReal206,
    etaPairBox206, cpowBox206, cpowPair206,
    cpowExpBox206, cpowBox205, boxS206, boxT206, logI206, logGridI206, tailBall206,
    RatInterval.sumRange206, RatInterval.expAll206, expGrid205,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem, RatInterval.pow,
    RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.mid, RatInterval.radius, RatInterval.add, RatInterval.sub,
    RatInterval.neg, RatInterval.mul, RatInterval.point, RatInterval.one]

/-- Cast of the lower endpoint of `boxS206`. -/
theorem boxS206_lo : ((boxS206.lo : ℚ) : ℝ) = (3/2 : ℝ) := by norm_num [boxS206]

/-- Cast of the upper endpoint of `boxS206`. -/
theorem boxS206_hi : ((boxS206.hi : ℚ) : ℝ) = (2 : ℝ) := by norm_num [boxS206]

/-- Cast of the lower endpoint of `boxT206`. -/
theorem boxT206_lo : ((boxT206.lo : ℚ) : ℝ) = (-(1/2) : ℝ) := by norm_num [boxT206]

/-- Cast of the upper endpoint of `boxT206`. -/
theorem boxT206_hi : ((boxT206.hi : ℚ) : ℝ) = (1/2 : ℝ) := by norm_num [boxT206]

/-- **Lower bound on the box:** for `s` with `3/2 ≤ Re s ≤ 2` and
`|Im s| ≤ 1/2`, `‖η(s)‖ ≥ 1/10`. The eta enclosure has positive real part, so
`‖η(s)‖ ≥ |Re η(s)| ≥ Re η(s) ≥ 1/10`. -/
theorem eta_lower_box206 (s : ℂ) (hσ1 : (3 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 2)
    (ht : |s.im| ≤ (1 / 2 : ℝ)) : (1/10 : ℝ) ≤ ‖dirichletEta s‖ := by
  have hσ : boxS206.Mem s.re := by
    constructor
    · rw [boxS206_lo]; exact hσ1
    · rw [boxS206_hi]; exact hσ2
  have ht' : boxT206.Mem s.im := by
    have h := abs_le.mp ht
    constructor
    · rw [boxT206_lo]; exact h.1
    · rw [boxT206_hi]; exact h.2
  have ht2 : |s.im| ≤ 2 := by linarith [abs_nonneg s.im]
  have hmem := (mem_etaEnclosure206 s hσ hσ1 hσ2 ht' ht2).1
  have hpos : (1/10 : ℝ) ≤ ((etaEnclosure206 4).1.lo : ℝ) := by
    have h1 : ((1/10 : ℚ) : ℝ) ≤ ((etaEnclosure206 4).1.lo : ℝ) := by
      exact_mod_cast etaEnclosure206_lo_pos
    norm_num at h1 ⊢
    exact h1
  calc (1/10 : ℝ) ≤ ((etaEnclosure206 4).1.lo : ℝ) := hpos
    _ ≤ (dirichletEta s).re := hmem.1
    _ ≤ |(dirichletEta s).re| := le_abs_self _
    _ ≤ ‖dirichletEta s‖ := Complex.abs_re_le_norm _

/-- **Tier B strip lower bound:** for every complex `s` with
`3/2 ≤ Re s ≤ 2` and `|Im s| ≤ 1/2`, `‖η(s)‖ ≥ 1/10`. This is the box
`[3/2, 2] × [-1/2, 1/2]`; the full range `|Im s| ≤ 2` is not claimed (see the
module docstring). -/
theorem eta_lower_right_strip206 :
    ∀ s : ℂ, (3/2 : ℝ) ≤ s.re → s.re ≤ 2 → |s.im| ≤ (1/2 : ℝ) →
      (1/10 : ℝ) ≤ ‖dirichletEta s‖ :=
  fun s h1 h2 h3 => eta_lower_box206 s h1 h2 h3

end

end ProofGen.Erdos479
