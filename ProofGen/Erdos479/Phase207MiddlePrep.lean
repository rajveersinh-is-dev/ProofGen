module

public import ProofGen.Erdos479.Phase206EtaBox
public import ProofGen.Erdos479.Phase206LogGrid

/-!
# Erdős Problem 479: Phase 207 — middle-strip eta enclosure prep and a certified box

Phase 206 certified `‖η(s)‖ ≥ 1/10` on `[3/2, 2] × [-1/2, 1/2]` with `K = 4`
pairs (`n ≤ 8`, quarter-width log intervals) plus the analytic tail
`norm_dirichletEta_tail_le205`. This file extends the enclosure API down to
the middle strip `σ ≥ 1` and certifies one middle-strip box.

## What is proved

* **Generic enclosure API at `K = 512`** on the box `boxS207 × boxT207 =
  [1, 5/4] × [-1/4, 1/4]`: `logI207` (explicit `1/16`-width intervals for
  `n ≤ 4`, chosen quarter-width intervals from `exists_logRat_mem206` for
  `5 ≤ n ≤ 1024`), `cpowBox207M`, `etaPairBox207M`, `etaPartialReal207M` /
  `etaPartialIm207M`, and `etaEnclosure207M K` with `mem_etaEnclosure207M` for
  `6 ≤ K ≤ 512`. The tail is `≤ (4/3)/(2K)` (`tail_le207_aux`), hence
  `≤ 1/768` at `K = 512` (`tail_le207_512`), from
  `‖η(s) - ∑_{k<K}‖ ≤ ‖s‖ (2K)^{-Re s} / Re s` and `‖s‖ ≤ 4/3` on the box.
  A separate numeric tail lemma `tail_le207_half_512` extends the same bound
  to `σ ≥ 1/2`, `‖s‖ ≤ 3` at `K = 512`: tail `≤ 3/16` (this is a tail bound
  only; no enclosure positivity in `[1/2, 1]` is claimed).
* **Tier A box certificate:** `eta_lower_middle_box207`:
  `∀ s, 1 ≤ Re s → Re s ≤ 5/4 → |Im s| ≤ 1/4 → (1/20 : ℝ) ≤ ‖η(s)‖`.
  The certificate uses `K = 2` pairs (`n ≤ 4`) with `1/16`-width log
  intervals (proved from a validated `exp (1/16)` step enclosure) plus the
  analytic tail `≤ 1/3` at `K = 2`. The computed real-part lower endpoint is
  `≥ 1/20` by exact rational `norm_num`
  (`etaEnclosureSmall207_lo_pos`).

## Why the certificate is at `K = 2`, not `K = 512`

The interval enclosures of `(2k+1)^{-s}` and `(2k+2)^{-s}` are independent:
each pair enclosure has width driven by `(σ-width)·log n`,
`(t-width)·log n` and `(log width)·σ` in the exponent. Summing these widths
over `K` pairs grows with `K` (roughly like `∑ log n · n^{-σ}`-scale terms
times the box widths), while the analytic tail only improves like `1/K`.
Exact-rational simulation of precisely these interval operations
(computational evidence, not part of the proof) gives, on the full box with
`1/16`-width logs, a real-part enclosure lower endpoint minus tail of
`≈ 0.087` at `K = 2`, `≈ 0.072` at `K = 4`, and negative values from
`K = 8` onwards (`K = 512` is far negative even though the tail there is
`≤ 1/768`). So at `K = 512` the enclosure is *valid* but vacuous (it
contains `0`): the positivity certificate would fail mathematically, not
just computationally. The `norm_num` cost also scales badly: each of the
`n ≤ 1024` terms needs a 10-term Taylor `exp` enclosure raised to the 16th
interval power and 10-term `cos`/`sin` enclosures over exact rationals with
hundreds of digits, so a 512-pair `norm_num` certificate is not feasible in
the kernel even before the width problem. The choice `K = 2` keeps the
certificate to `n ≤ 4` (where the proved `1/16` log widths are available)
and offsets the larger analytic tail `1/3` by the much narrower enclosure.

## What remains for `[1/2, 1]`

The tail at `K = 512` is already fine at `σ = 1/2` (`≤ 3/16`, above), but the
enclosure widths are not: at `σ ≈ 1/2` the exponent widths
`(σ-width)·log n` with `log n ≈ 7` at `n = 1024` blow up unless the
`σ`/`t` boxes are far narrower. Closing `[1/2, 1]` would need at least one
of: (i) tiling into many narrow boxes with individual certificates (cost
multiplies by the number of boxes); (ii) uniformly finer log intervals
(e.g. width `1/16` up to `n = 1024` via the `exp (1/16)` step powers, not
just `n ≤ 4`); (iii) correlated pair enclosures, e.g. factoring
`(2k+1)^{-s} (1 - ((2k+2)/(2k+1))^{-s})`, or Taylor models in `s` around box
centres, to avoid the independent-width accumulation across pairs. No
statement in `[1/2, 1]` is claimed here.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset

noncomputable section

/-! ## 1. A validated `exp (1/16)` step and `1/16`-width log intervals for `n ≤ 4` -/

/-- Order-10 Taylor enclosure of `exp (1/16)`. -/
def expStep207 : RatInterval :=
  RatInterval.expRat (1 / 16) 10 (by norm_num) (by norm_num)

/-- `exp (1/16)` lies in `expStep207`. -/
theorem mem_expStep207 : expStep207.Mem (Real.exp ((1 / 16 : ℚ) : ℝ)) :=
  RatInterval.exp_mem_expRat (1 / 16) 10 (by norm_num) (by norm_num)

/-- Numerical facts about the step enclosure, by exact rational arithmetic. -/
theorem expStep207_facts :
    (0 : ℚ) < expStep207.lo ∧ (2661 / 2500 : ℚ) ≤ expStep207.lo ∧
      expStep207.hi ≤ (2129 / 2000 : ℚ) ∧ (1 : ℚ) ≤ expStep207.hi := by
  norm_num [expStep207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem]

/-- The `1/16`-step grid: `[lo^k, hi^k]` from the step enclosure. -/
def expStepGrid207 (k : ℕ) : RatInterval where
  lo := expStep207.lo ^ k
  hi := expStep207.hi ^ k
  valid := pow_le_pow_left₀ expStep207_facts.1.le expStep207.valid k

/-- `exp (k/16) = (exp (1/16))^k`. -/
theorem exp_div16_pow207 (k : ℕ) :
    Real.exp (((k : ℚ) / 16 : ℚ) : ℝ) = Real.exp ((1 / 16 : ℚ) : ℝ) ^ k := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Membership: `exp (k/16)` lies in the `k`-th step grid interval. -/
theorem mem_expStepGrid207 (k : ℕ) :
    (expStepGrid207 k).Mem (Real.exp (((k : ℚ) / 16 : ℚ) : ℝ)) := by
  rw [exp_div16_pow207]
  constructor
  · have := pow_le_pow_left₀ (a := (expStep207.lo : ℝ)) (b := Real.exp ((1 / 16 : ℚ) : ℝ))
      (by exact_mod_cast expStep207_facts.1.le) mem_expStep207.1 k
    simpa [expStepGrid207] using this
  · have := pow_le_pow_left₀ (a := Real.exp ((1 / 16 : ℚ) : ℝ)) (b := (expStep207.hi : ℝ))
      (le_of_lt (Real.exp_pos _)) mem_expStep207.2 k
    simpa [expStepGrid207] using this

/-- `exp (k/16) ≤ n` from the rational bound `(2129/2000)^k ≤ n`. -/
theorem exp_div16_le_of207 {k n : ℕ} (h : (2129 / 2000 : ℚ) ^ k ≤ (n : ℚ)) :
    Real.exp (((k : ℚ) / 16 : ℚ) : ℝ) ≤ (n : ℝ) := by
  have h0 : (0 : ℚ) ≤ expStep207.hi :=
    expStep207_facts.1.le.trans expStep207.valid
  have h2 : expStep207.hi ^ k ≤ (n : ℚ) :=
    (pow_le_pow_left₀ h0 expStep207_facts.2.2.1 k).trans h
  have h1 : (expStep207.hi : ℝ) ^ k ≤ (n : ℝ) := by
    have h3 : ((expStep207.hi ^ k : ℚ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    simpa using h3
  refine (mem_expStepGrid207 k).2.trans ?_
  simpa [expStepGrid207] using h1

/-- `n ≤ exp (k/16)` from the rational bound `n ≤ (2661/2500)^k`. -/
theorem le_exp_div16_of207 {k n : ℕ} (h : (n : ℚ) ≤ (2661 / 2500 : ℚ) ^ k) :
    (n : ℝ) ≤ Real.exp (((k : ℚ) / 16 : ℚ) : ℝ) := by
  have h2 : (n : ℚ) ≤ expStep207.lo ^ k :=
    h.trans (pow_le_pow_left₀ (by norm_num) expStep207_facts.2.1 k)
  have h1 : (n : ℝ) ≤ (expStep207.lo : ℝ) ^ k := by
    have h3 : (n : ℝ) ≤ ((expStep207.lo ^ k : ℚ) : ℝ) := by exact_mod_cast h2
    simpa using h3
  have hm := (mem_expStepGrid207 k).1
  simp only [expStepGrid207, Rat.cast_pow] at hm
  exact h1.trans hm

/-- Sixteenth-grid rational interval `[k/16, (k+1)/16]`. -/
def logGrid16I207 (k : ℕ) : RatInterval :=
  ⟨(k : ℚ) / 16, ((k + 1 : ℕ) : ℚ) / 16, by push_cast; linarith⟩

/-- Membership on the sixteenth grid. -/
theorem mem_logGrid16I207 {n k : ℕ} (hn : 1 ≤ n)
    (h1 : Real.exp (((k : ℚ) / 16 : ℚ) : ℝ) ≤ n)
    (h2 : (n : ℝ) ≤ Real.exp ((((k + 1 : ℕ) : ℚ) / 16 : ℚ) : ℝ)) :
    (logGrid16I207 k).Mem (Real.log n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [Real.le_log_iff_exp_le hn0]
    exact h1
  · rw [Real.log_le_iff_le_exp hn0]
    exact h2

/-! ## 2. The log interval function up to `1024` -/

/-- Log interval for `n ≤ 1024`: `n = 1` gives `[0, 0]`; `n = 2, 3, 4` give the
explicit `1/16`-width grid intervals; `5 ≤ n ≤ 1024` gives a chosen
quarter-width interval from `exists_logRat_mem206`; junk `[0, 0]` otherwise. -/
def logI207 (n : ℕ) : RatInterval :=
  if n = 1 then RatInterval.point 0
  else if n = 2 then logGrid16I207 11
  else if n = 3 then logGrid16I207 17
  else if n = 4 then logGrid16I207 22
  else if h : 5 ≤ n ∧ n ≤ 1024 then
    Classical.choose (exists_logRat_mem206 n (by omega) h.2)
  else RatInterval.point 0

/-- **The log table is correct:** for `1 ≤ n ≤ 1024`, `logI207 n` contains
`Real.log n`. -/
theorem mem_logI207 (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 1024) :
    (logI207 n).Mem (Real.log n) := by
  by_cases hn1 : n = 1
  · subst hn1
    have e : logI207 1 = RatInterval.point 0 := rfl
    rw [e]
    simpa using RatInterval.mem_point 0
  by_cases hn2 : n = 2
  · subst hn2
    have e : logI207 2 = logGrid16I207 11 := rfl
    rw [e]
    exact mem_logGrid16I207 (by norm_num) (exp_div16_le_of207 (by norm_num))
      (le_exp_div16_of207 (by norm_num))
  by_cases hn3 : n = 3
  · subst hn3
    have e : logI207 3 = logGrid16I207 17 := rfl
    rw [e]
    exact mem_logGrid16I207 (by norm_num) (exp_div16_le_of207 (by norm_num))
      (le_exp_div16_of207 (by norm_num))
  by_cases hn4 : n = 4
  · subst hn4
    have e : logI207 4 = logGrid16I207 22 := rfl
    rw [e]
    exact mem_logGrid16I207 (by norm_num) (exp_div16_le_of207 (by norm_num))
      (le_exp_div16_of207 (by norm_num))
  · have h5 : 5 ≤ n := by omega
    have e : logI207 n =
        Classical.choose (exists_logRat_mem206 n (by omega) hN) := by
      unfold logI207
      rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn4,
        dite_eq_left ⟨h5, hN⟩]
    rw [e]
    exact (Classical.choose_spec (exists_logRat_mem206 n (by omega) hN)).1

/-- **Log width:** for `1 ≤ n ≤ 1024`, `logI207 n` has width `≤ 1/4`
(in fact `≤ 1/16` for `n ≤ 4`). -/
theorem logI207_width (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 1024) :
    (logI207 n).hi - (logI207 n).lo ≤ 1 / 4 := by
  by_cases hn1 : n = 1
  · subst hn1
    have e : logI207 1 = RatInterval.point 0 := rfl
    rw [e]
    norm_num [RatInterval.point]
  by_cases hn2 : n = 2
  · subst hn2
    have e : logI207 2 = logGrid16I207 11 := rfl
    rw [e]
    norm_num [logGrid16I207]
  by_cases hn3 : n = 3
  · subst hn3
    have e : logI207 3 = logGrid16I207 17 := rfl
    rw [e]
    norm_num [logGrid16I207]
  by_cases hn4 : n = 4
  · subst hn4
    have e : logI207 4 = logGrid16I207 22 := rfl
    rw [e]
    norm_num [logGrid16I207]
  · have h5 : 5 ≤ n := by omega
    have e : logI207 n =
        Classical.choose (exists_logRat_mem206 n (by omega) hN) := by
      unfold logI207
      rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn4,
        dite_eq_left ⟨h5, hN⟩]
    rw [e]
    exact (Classical.choose_spec (exists_logRat_mem206 n (by omega) hN)).2

/-- `0 ≤ log n` for `n ≥ 1`. -/
theorem log_nonneg207 {n : ℕ} (h1 : 1 ≤ n) : (0 : ℝ) ≤ Real.log n :=
  Real.log_nonneg (by exact_mod_cast h1)

/-- `log n ≤ 10` for `n ≤ 1024` (from `1024 ≤ exp 10`, Phase 206 grid). -/
theorem log_le_ten207 {n : ℕ} (h1 : 1 ≤ n) (hN : n ≤ 1024) : Real.log n ≤ 10 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num) h1)
  have hexp10 : (1024 : ℝ) ≤ Real.exp (10 : ℝ) := by
    have hb := (expGrid_bounds206 40 (by norm_num)).1
    have hcast : (1024 : ℝ) ≤ ((expGrid206 40).lo : ℝ) := by
      exact_mod_cast le_exp_ten206
    have e : ((((40 : ℕ) : ℚ) / 4 : ℚ) : ℝ) = (10 : ℝ) := by norm_num
    rw [e] at hb
    exact hcast.trans hb
  rw [Real.log_le_iff_le_exp hn0]
  exact (by exact_mod_cast hN : (n : ℝ) ≤ 1024).trans hexp10

/-- Real bounds on the endpoints of `logI207 n` for `1 ≤ n ≤ 1024`. -/
theorem logI207_lo_bounds {n : ℕ} (h1 : 1 ≤ n) (hN : n ≤ 1024) :
    (-(1 / 4) : ℝ) ≤ ((logI207 n).lo : ℝ) ∧ ((logI207 n).lo : ℝ) ≤ 10 ∧
      (0 : ℝ) ≤ ((logI207 n).hi : ℝ) ∧ ((logI207 n).hi : ℝ) ≤ 41 / 4 := by
  have hmem := mem_logI207 n h1 hN
  have hwidR : ((logI207 n).hi : ℝ) - ((logI207 n).lo : ℝ) ≤ 1 / 4 := by
    have h2 : (((logI207 n).hi - (logI207 n).lo : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by
      exact_mod_cast logI207_width n h1 hN
    push_cast at h2
    norm_num at h2 ⊢
    exact h2
  have hlog0 := log_nonneg207 h1
  have hlog10 := log_le_ten207 h1 hN
  have hm1 := hmem.1
  have hm2 := hmem.2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## 3. The middle-strip box and the `exp` enclosure at scale `16` -/

/-- The `σ`-box `[1, 5/4]`. -/
def boxS207 : RatInterval := ⟨1, 5 / 4, by norm_num⟩

/-- The `t`-box `[-1/4, 1/4]`. -/
def boxT207 : RatInterval := ⟨-1 / 4, 1 / 4, by norm_num⟩

/-- Cast of the lower endpoint of `boxS207`. -/
theorem boxS207_lo : ((boxS207.lo : ℚ) : ℝ) = (1 : ℝ) := by norm_num [boxS207]

/-- Cast of the upper endpoint of `boxS207`. -/
theorem boxS207_hi : ((boxS207.hi : ℚ) : ℝ) = (5 / 4 : ℝ) := by norm_num [boxS207]

/-- Cast of the lower endpoint of `boxT207`. -/
theorem boxT207_lo : ((boxT207.lo : ℚ) : ℝ) = (-(1 / 4) : ℝ) := by norm_num [boxT207]

/-- Cast of the upper endpoint of `boxT207`. -/
theorem boxT207_hi : ((boxT207.hi : ℚ) : ℝ) = (1 / 4 : ℝ) := by norm_num [boxT207]

namespace RatInterval

/-- Rational enclosure of `exp a` for `|a| ≤ 16`, by range reduction to `a/16`
raised to the 16th interval power (fixed numeral exponent). -/
def expGrid16_207 (a : ℚ) (ha : |(a : ℝ)| ≤ 16) : RatInterval :=
  (expRat (a / 16) 10 (by norm_num) (by
    rw [Rat.cast_div, abs_div]
    have h16 : |((16 : ℚ) : ℝ)| = 16 := by norm_num
    rw [h16]
    linarith [abs_nonneg (a : ℝ), ha])).pow 16

/-- The fixed-scale-16 grid enclosure is correct. -/
theorem exp_mem_expGrid16_207 {a : ℚ} (ha : |(a : ℝ)| ≤ 16) :
    (expGrid16_207 a ha).Mem (Real.exp (a : ℝ)) := by
  have h16 : Real.exp (a : ℝ) = Real.exp ((a / 16 : ℚ) : ℝ) ^ 16 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [h16]
  exact mem_pow (exp_mem_expRat (a / 16) 10 (by norm_num) _) 16

/-- **Interval enclosure of `exp` at the fixed range-reduction scale `16`.** -/
def expAll207 (I : RatInterval) (hlo : |(I.lo : ℝ)| ≤ 16) (hhi : |(I.hi : ℝ)| ≤ 16) :
    RatInterval where
  lo := (expGrid16_207 I.lo hlo).lo
  hi := (expGrid16_207 I.hi hhi).hi
  valid := by
    have h1 : ((expGrid16_207 I.lo hlo).lo : ℝ) ≤ Real.exp (I.lo : ℝ) :=
      (exp_mem_expGrid16_207 hlo).1
    have h2 : Real.exp (I.lo : ℝ) ≤ Real.exp (I.hi : ℝ) :=
      Real.exp_le_exp.mpr (by exact_mod_cast I.valid)
    have h3 : Real.exp (I.hi : ℝ) ≤ ((expGrid16_207 I.hi hhi).hi : ℝ) :=
      (exp_mem_expGrid16_207 hhi).2
    have h4 : ((expGrid16_207 I.lo hlo).lo : ℝ) ≤ ((expGrid16_207 I.hi hhi).hi : ℝ) :=
      h1.trans (h2.trans h3)
    exact_mod_cast h4

/-- **Membership for `expAll207`.** -/
theorem mem_expAll207 {I : RatInterval} {x : ℝ} (hx : I.Mem x)
    (hlo : |(I.lo : ℝ)| ≤ 16) (hhi : |(I.hi : ℝ)| ≤ 16) :
    (expAll207 I hlo hhi).Mem (Real.exp x) := by
  constructor
  · exact (exp_mem_expGrid16_207 hlo).1.trans (Real.exp_le_exp.mpr hx.1)
  · exact (Real.exp_le_exp.mpr hx.2).trans (exp_mem_expGrid16_207 hhi).2

/-- **Complex exponential inclusion (scale 16):** real/imaginary parts of
`exp (x + i y)` lie in the products of the `exp` enclosure with the
midpoint-Lipschitz enclosures of `cos` and `sin`. -/
theorem cexp_mem_cexpAll207 {Ix Iy : RatInterval} {x y : ℝ} (hx : Ix.Mem x) (hy : Iy.Mem y)
    (hlo : |(Ix.lo : ℝ)| ≤ 16) (hhi : |(Ix.hi : ℝ)| ≤ 16) :
    ((expAll207 Ix hlo hhi).mul (cosRatLip Iy 10)).Mem
        (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)).re ∧
      ((expAll207 Ix hlo hhi).mul (sinRatLip Iy 10)).Mem
        (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)).im := by
  have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  constructor
  · rw [Complex.exp_re, hre, him]
    exact mem_mul (mem_expAll207 hx hlo hhi) (mem_cosRatLip hy 10)
  · rw [Complex.exp_im, hre, him]
    exact mem_mul (mem_expAll207 hx hlo hhi) (mem_sinRatLip hy 10)

end RatInterval

/-! ## 4. Enclosure of `n^{-s}` on the middle-strip box -/

/-- The exponent box of `n^{-s}` for `s` in `[1, 5/4] × [-1/4, 1/4]`. -/
def cpowExpBox207M (n : ℕ) : RatInterval × RatInterval :=
  cpowBox205 boxS207 boxT207 (logI207 n)

/-- Membership in the exponent box. -/
theorem mem_cpowExpBox207 {n : ℕ} {s : ℂ} (hσ : boxS207.Mem s.re) (ht : boxT207.Mem s.im)
    (h1 : 1 ≤ n) (hN : n ≤ 1024) :
    (cpowExpBox207M n).1.Mem (-s.re * Real.log n) ∧
      (cpowExpBox207M n).2.Mem (-s.im * Real.log n) :=
  mem_cpowBox205 hσ ht (mem_logI207 n h1 hN)

/-- The real-part exponent lies in `[-16, 16]` on the box for `n ≤ 1024`:
its endpoints are products of `-(5/4)` or `-1` with `logI207` endpoints in
`[-1/4, 41/4]`, so every endpoint product lies in `[-16, 16]`. -/
theorem cpowExpBox207_fst_boundsM (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 1024) :
    |(((cpowExpBox207M n).1.lo : ℚ) : ℝ)| ≤ 16 ∧
      |(((cpowExpBox207M n).1.hi : ℚ) : ℝ)| ≤ 16 := by
  obtain ⟨hlo1, hlo2, hhi1, hhi2⟩ := logI207_lo_bounds h1 hN
  have q1 : (-(1 / 4) : ℚ) ≤ (logI207 n).lo := by
    have h : ((-(1 / 4) : ℚ) : ℝ) ≤ ((logI207 n).lo : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  have q2 : (logI207 n).lo ≤ 10 := by exact_mod_cast hlo2
  have q3 : (0 : ℚ) ≤ (logI207 n).hi := by exact_mod_cast hhi1
  have q4 : (logI207 n).hi ≤ 41 / 4 := by
    have h : ((logI207 n).hi : ℝ) ≤ ((41 / 4 : ℚ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  have hp4 : (-16 : ℚ) ≤ (-1) * (logI207 n).hi := by linarith
  have key : |(cpowExpBox207M n).1.lo| ≤ 16 ∧ |(cpowExpBox207M n).1.hi| ≤ 16 := by
    simp only [cpowExpBox207M, cpowBox205, RatInterval.mul, RatInterval.neg, boxS207]
    constructor
    · rw [abs_le]
      constructor
      · refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> linarith
      · refine ((min_le_left _ _).trans (min_le_left _ _)).trans ?_
        linarith
    · rw [abs_le]
      constructor
      · refine hp4.trans ?_
        exact (le_max_right _ _).trans (le_max_right _ _)
      · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith
  exact ⟨by exact_mod_cast key.1, by exact_mod_cast key.2⟩

/-- The box enclosure of `n^{-s}` for `1 ≤ n ≤ 1024`. -/
def cpowPair207M (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 1024) : RatInterval × RatInterval :=
  let hb := cpowExpBox207_fst_boundsM n h1 hN
  let ex := RatInterval.expAll207 (cpowExpBox207M n).1 hb.1 hb.2
  (ex.mul (RatInterval.cosRatLip (cpowExpBox207M n).2 10),
    ex.mul (RatInterval.sinRatLip (cpowExpBox207M n).2 10))

/-- The box enclosure of `n^{-s}` for all `n`, junk `[0,0]` outside range. -/
def cpowBox207M (n : ℕ) : RatInterval × RatInterval :=
  if h : 1 ≤ n ∧ n ≤ 1024 then cpowPair207M n h.1 h.2
  else (RatInterval.point 0, RatInterval.point 0)

/-- **Membership for `n^{-s}`** on the middle-strip box, `n ≤ 1024`. -/
theorem mem_cpowBox207M (s : ℂ) (hσ : boxS207.Mem s.re) (ht : boxT207.Mem s.im)
    {n : ℕ} (h1 : 1 ≤ n) (hN : n ≤ 1024) :
    (cpowBox207M n).1.Mem ((n : ℂ) ^ (-s)).re ∧
      (cpowBox207M n).2.Mem ((n : ℂ) ^ (-s)).im := by
  rw [cpowBox207M, dite_eq_left ⟨h1, hN⟩]
  have hbox := mem_cpowExpBox207 hσ ht h1 hN
  have hce := RatInterval.cexp_mem_cexpAll207 (Ix := (cpowExpBox207M n).1)
    (Iy := (cpowExpBox207M n).2) hbox.1 hbox.2
    (cpowExpBox207_fst_boundsM n h1 hN).1 (cpowExpBox207_fst_boundsM n h1 hN).2
  rw [cpow_nat_eq_exp206 h1]
  exact hce

/-! ## 5. Paired terms and the partial sum -/

/-- Enclosure of the `k`-th paired eta term. -/
def etaPairBox207M (k : ℕ) : RatInterval × RatInterval :=
  ((cpowBox207M (2 * k + 1)).1.sub (cpowBox207M (2 * k + 2)).1,
    (cpowBox207M (2 * k + 1)).2.sub (cpowBox207M (2 * k + 2)).2)

/-- **Membership for the paired term** for `k < 512` on the box. -/
theorem mem_etaPairBox207M (s : ℂ) (hσ : boxS207.Mem s.re) (ht : boxT207.Mem s.im)
    {k : ℕ} (hk : k < 512) :
    (etaPairBox207M k).1.Mem (etaPair203 s k).re ∧
      (etaPairBox207M k).2.Mem (etaPair203 s k).im := by
  have h1 := mem_cpowBox207M s hσ ht (n := 2 * k + 1) (by omega) (by omega)
  have h2 := mem_cpowBox207M s hσ ht (n := 2 * k + 2) (by omega) (by omega)
  constructor
  · simpa only [etaPairBox207M, etaPair203, Complex.sub_re] using RatInterval.mem_sub h1.1 h2.1
  · simpa only [etaPairBox207M, etaPair203, Complex.sub_im] using RatInterval.mem_sub h1.2 h2.2

/-- Real part of the interval partial sum over `K` pairs. -/
def etaPartialReal207M (K : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun k => (etaPairBox207M k).1) K

/-- Imaginary part of the interval partial sum over `K` pairs. -/
def etaPartialIm207M (K : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun k => (etaPairBox207M k).2) K

/-- **Membership for the partial sum** for `K ≤ 512` on the box. -/
theorem mem_etaPartial207M (s : ℂ) (hσ : boxS207.Mem s.re) (ht : boxT207.Mem s.im)
    (K : ℕ) (hK : K ≤ 512) :
    (etaPartialReal207M K).Mem (∑ k ∈ Finset.range K, (etaPair203 s k).re) ∧
      (etaPartialIm207M K).Mem (∑ k ∈ Finset.range K, (etaPair203 s k).im) :=
  ⟨RatInterval.mem_sumRange206 _ _ K
      fun k hk => (mem_etaPairBox207M s hσ ht (by omega)).1,
    RatInterval.mem_sumRange206 _ _ K
      fun k hk => (mem_etaPairBox207M s hσ ht (by omega)).2⟩

/-! ## 6. Tail bounds -/

/-- `‖s‖ ≤ 4/3` on the box `[1, 5/4] × [-1/4, 1/4]`. -/
theorem norm_le207 {s : ℂ} (hσ1 : 1 ≤ s.re) (hσ2 : s.re ≤ 5 / 4) (ht : |s.im| ≤ 1 / 4) :
    ‖s‖ ≤ 4 / 3 := by
  have hre2 : s.re ^ 2 ≤ (5 / 4) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 5 / 4 - s.re by linarith)
      (show (0 : ℝ) ≤ 5 / 4 + s.re by linarith)]
  have him2 : s.im ^ 2 ≤ (1 / 4) ^ 2 := by
    have h := abs_le.mp ht
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 4 - s.im by linarith)
      (show (0 : ℝ) ≤ 1 / 4 + s.im by linarith)]
  have hsq : ‖s‖ ^ 2 ≤ (4 / 3) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg s]

/-- **Tail bound on the box:** `‖η(s) - ∑_{k<K}‖ ≤ (4/3)/(2K)` for `K ≥ 1`,
from `norm_dirichletEta_tail_le205` with `‖s‖ ≤ 4/3`, `(2K)^{-Re s} ≤ (2K)^{-1}`
and `1/Re s ≤ 1`. -/
theorem tail_le207_aux (s : ℂ) (hσ1 : (1 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 5 / 4)
    (ht : |s.im| ≤ 1 / 4) {K : ℕ} (hK : 1 ≤ K) :
    ‖dirichletEta s - ∑ k ∈ Finset.range K, etaPair203 s k‖ ≤ (4 / 3) / (2 * (K : ℝ)) := by
  have hs0 : (0 : ℝ) < s.re := by linarith
  have htail := norm_dirichletEta_tail_le205 s (by linarith) (K := K) hK
  refine htail.trans ?_
  have hK1 : (1 : ℝ) ≤ 2 * (K : ℝ) := by
    have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hKpos : (0 : ℝ) < 2 * (K : ℝ) := by linarith
  have hpow : (2 * (K : ℝ)) ^ (-s.re) ≤ 1 / (2 * (K : ℝ)) := by
    have h1 : (2 * (K : ℝ)) ^ (-s.re) ≤ (2 * (K : ℝ)) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
    have h2 : (2 * (K : ℝ)) ^ (-1 : ℝ) = 1 / (2 * (K : ℝ)) := by
      rw [Real.rpow_neg_one, one_div]
    exact h1.trans_eq h2
  have hinv : 1 / s.re ≤ 1 := by
    rw [div_le_one hs0]
    linarith
  have hnorm := norm_le207 hσ1 hσ2 ht
  calc ‖s‖ * (2 * (K : ℝ)) ^ (-s.re) / s.re
      = ‖s‖ * ((2 * (K : ℝ)) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ (4 / 3) * ((1 / (2 * (K : ℝ))) * 1) := by
        have h2 : (2 * (K : ℝ)) ^ (-s.re) * (1 / s.re) ≤ (1 / (2 * (K : ℝ))) * 1 :=
          mul_le_mul hpow hinv (by positivity) (by positivity)
        exact mul_le_mul hnorm h2 (by positivity) (by norm_num)
    _ = (4 / 3) / (2 * (K : ℝ)) := by ring

/-- Tail at `K = 512` on the box: `≤ 1/768`. -/
theorem tail_le207_512 (s : ℂ) (hσ1 : (1 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 5 / 4)
    (ht : |s.im| ≤ 1 / 4) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 512, etaPair203 s k‖ ≤ (1 / 768 : ℝ) := by
  refine (tail_le207_aux s hσ1 hσ2 ht (by norm_num)).trans ?_
  norm_num

/-- Tail at `K = 2` on the box: `≤ 1/3` (used by the certificate). -/
theorem tail_le207_two (s : ℂ) (hσ1 : (1 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 5 / 4)
    (ht : |s.im| ≤ 1 / 4) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 2, etaPair203 s k‖ ≤ (1 / 3 : ℝ) := by
  refine (tail_le207_aux s hσ1 hσ2 ht (by norm_num)).trans ?_
  norm_num

/-- Tail `≤ 1/8` on the box for `K ≥ 6`. -/
theorem tail_le207_of_ge6 (s : ℂ) (hσ1 : (1 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 5 / 4)
    (ht : |s.im| ≤ 1 / 4) {K : ℕ} (hK : 6 ≤ K) :
    ‖dirichletEta s - ∑ k ∈ Finset.range K, etaPair203 s k‖ ≤ (1 / 8 : ℝ) := by
  refine (tail_le207_aux s hσ1 hσ2 ht (by omega)).trans ?_
  have hK6 : (6 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  calc (4 / 3) / (2 * (K : ℝ)) ≤ (4 / 3) / 12 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    _ ≤ 1 / 8 := by norm_num

/-- **Tail at `K = 512` down to `σ = 1/2`:** for `1/2 ≤ Re s` and `‖s‖ ≤ 3`,
the tail is `≤ 3/16`, since `(1024)^{-Re s} ≤ (1024)^{-1/2} = 1/32` and
`1/Re s ≤ 2`. (Tail bound only; no box positivity in `[1/2, 1]` is claimed.) -/
theorem tail_le207_half_512 (s : ℂ) (hσ : (1 / 2 : ℝ) ≤ s.re) (hnorm : ‖s‖ ≤ 3) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 512, etaPair203 s k‖ ≤ (3 / 16 : ℝ) := by
  have hs0 : (0 : ℝ) < s.re := by linarith
  have htail := norm_dirichletEta_tail_le205 s hσ (K := 512) (by norm_num)
  rw [show (2 * (512 : ℕ) : ℝ) = 1024 by norm_num] at htail
  refine htail.trans ?_
  have hpow : (1024 : ℝ) ^ (-s.re) ≤ (1024 : ℝ) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpow2 : (1024 : ℝ) ^ (-(1 / 2) : ℝ) = 1 / 32 := by
    rw [show (-(1 / 2) : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, show (1024 : ℝ) = 32 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hinv : 1 / s.re ≤ 2 := by
    rw [div_le_iff₀ hs0]
    linarith
  calc ‖s‖ * (1024 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((1024 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ 3 * ((1 / 32) * 2) := by
        have h2 : (1024 : ℝ) ^ (-s.re) * (1 / s.re) ≤ (1 / 32) * 2 :=
          mul_le_mul (hpow.trans_eq hpow2) hinv (by positivity) (by norm_num)
        exact mul_le_mul hnorm h2 (by positivity) (by norm_num)
    _ = 3 / 16 := by norm_num

/-! ## 7. The enclosure at `K = 512` (valid, not positivity-certifying) -/

/-- The tail ball `[-1/8, 1/8]`. -/
def tailBall207 : RatInterval := ⟨-1 / 8, 1 / 8, by norm_num⟩

/-- Membership in the tail ball from an absolute-value bound. -/
theorem mem_tailBall207 {x : ℝ} (h : |x| ≤ (1 / 8 : ℝ)) : tailBall207.Mem x := by
  have h2 := abs_le.mp h
  have hlo : ((tailBall207.lo : ℚ) : ℝ) = -(1 / 8) := by norm_num [tailBall207]
  have hhi : ((tailBall207.hi : ℚ) : ℝ) = (1 / 8) := by norm_num [tailBall207]
  constructor
  · rw [hlo]; exact h2.1
  · rw [hhi]; exact h2.2

/-- Complex eta enclosure on the box: partial sum plus the `1/8` tail ball. -/
def etaEnclosure207M (K : ℕ) : RatInterval × RatInterval :=
  ((etaPartialReal207M K).add tailBall207, (etaPartialIm207M K).add tailBall207)

/-- **Membership for the eta enclosure** on the box, for `6 ≤ K ≤ 512`
(in particular at `K = 512`, where the sharper tail bound is
`tail_le207_512`). -/
theorem mem_etaEnclosure207M (s : ℂ) (hσ : boxS207.Mem s.re) (ht : boxT207.Mem s.im)
    (K : ℕ) (hK6 : 6 ≤ K) (hK512 : K ≤ 512) :
    (etaEnclosure207M K).1.Mem (dirichletEta s).re ∧
      (etaEnclosure207M K).2.Mem (dirichletEta s).im := by
  have hσ1 : (1 : ℝ) ≤ s.re := by
    have h := hσ.1
    rw [boxS207_lo] at h
    exact h
  have hσ2 : s.re ≤ 5 / 4 := by
    have h := hσ.2
    rw [boxS207_hi] at h
    exact h
  have him : |s.im| ≤ 1 / 4 := by
    have h1 := ht.1
    have h2 := ht.2
    rw [boxT207_lo] at h1
    rw [boxT207_hi] at h2
    exact abs_le.mpr ⟨h1, h2⟩
  have hpart := mem_etaPartial207M s hσ ht K hK512
  have htail := tail_le207_of_ge6 s hσ1 hσ2 him hK6
  have hballre : tailBall207.Mem
      (dirichletEta s - ∑ k ∈ Finset.range K, etaPair203 s k).re :=
    mem_tailBall207 ((Complex.abs_re_le_norm _).trans htail)
  have hballim : tailBall207.Mem
      (dirichletEta s - ∑ k ∈ Finset.range K, etaPair203 s k).im :=
    mem_tailBall207 ((Complex.abs_im_le_norm _).trans htail)
  constructor
  · have hre : (dirichletEta s).re
        = (∑ k ∈ Finset.range K, etaPair203 s k).re
          + (dirichletEta s - ∑ k ∈ Finset.range K, etaPair203 s k).re := by
      rw [← Complex.add_re]
      ring
    rw [hre, re_sum206]
    exact RatInterval.mem_add hpart.1 hballre
  · have him' : (dirichletEta s).im
        = (∑ k ∈ Finset.range K, etaPair203 s k).im
          + (dirichletEta s - ∑ k ∈ Finset.range K, etaPair203 s k).im := by
      rw [← Complex.add_im]
      ring
    rw [him', im_sum206]
    exact RatInterval.mem_add hpart.2 hballim

/-! ## 8. The certified middle-strip box (K = 2 certificate) -/

/-- The tail ball `[-1/3, 1/3]` for the `K = 2` certificate. -/
def tailBallSmall207 : RatInterval := ⟨-1 / 3, 1 / 3, by norm_num⟩

/-- Membership in the small tail ball. -/
theorem mem_tailBallSmall207 {x : ℝ} (h : |x| ≤ (1 / 3 : ℝ)) : tailBallSmall207.Mem x := by
  have h2 := abs_le.mp h
  have hlo : ((tailBallSmall207.lo : ℚ) : ℝ) = -(1 / 3) := by norm_num [tailBallSmall207]
  have hhi : ((tailBallSmall207.hi : ℚ) : ℝ) = (1 / 3) := by norm_num [tailBallSmall207]
  constructor
  · rw [hlo]; exact h2.1
  · rw [hhi]; exact h2.2

/-- The `K = 2` eta enclosure: two pairs plus the `1/3` tail ball. -/
def etaEnclosureSmall207 : RatInterval × RatInterval :=
  ((etaPartialReal207M 2).add tailBallSmall207, (etaPartialIm207M 2).add tailBallSmall207)

/-- **Membership for the `K = 2` enclosure** on the box. -/
theorem mem_etaEnclosureSmall207 (s : ℂ) (hσ : boxS207.Mem s.re) (ht : boxT207.Mem s.im) :
    (etaEnclosureSmall207).1.Mem (dirichletEta s).re ∧
      (etaEnclosureSmall207).2.Mem (dirichletEta s).im := by
  have hσ1 : (1 : ℝ) ≤ s.re := by
    have h := hσ.1
    rw [boxS207_lo] at h
    exact h
  have hσ2 : s.re ≤ 5 / 4 := by
    have h := hσ.2
    rw [boxS207_hi] at h
    exact h
  have him : |s.im| ≤ 1 / 4 := by
    have h1 := ht.1
    have h2 := ht.2
    rw [boxT207_lo] at h1
    rw [boxT207_hi] at h2
    exact abs_le.mpr ⟨h1, h2⟩
  have hpart := mem_etaPartial207M s hσ ht 2 (by norm_num)
  have htail := tail_le207_two s hσ1 hσ2 him
  have hballre : tailBallSmall207.Mem
      (dirichletEta s - ∑ k ∈ Finset.range 2, etaPair203 s k).re :=
    mem_tailBallSmall207 ((Complex.abs_re_le_norm _).trans htail)
  have hballim : tailBallSmall207.Mem
      (dirichletEta s - ∑ k ∈ Finset.range 2, etaPair203 s k).im :=
    mem_tailBallSmall207 ((Complex.abs_im_le_norm _).trans htail)
  constructor
  · have hre : (dirichletEta s).re
        = (∑ k ∈ Finset.range 2, etaPair203 s k).re
          + (dirichletEta s - ∑ k ∈ Finset.range 2, etaPair203 s k).re := by
      rw [← Complex.add_re]
      ring
    rw [hre, re_sum206]
    exact RatInterval.mem_add hpart.1 hballre
  · have him' : (dirichletEta s).im
        = (∑ k ∈ Finset.range 2, etaPair203 s k).im
          + (dirichletEta s - ∑ k ∈ Finset.range 2, etaPair203 s k).im := by
      rw [← Complex.add_im]
      ring
    rw [him', im_sum206]
    exact RatInterval.mem_add hpart.2 hballim

set_option maxHeartbeats 8000000 in
-- The certificate unfolds the 2-pair interval enclosure (10-term Taylor
-- `exp` enclosures at scale 16 and 10-term `cos` enclosures) and checks the
-- resulting exact rational lower endpoint; the default budget is not enough.
/-- **Computed positivity certificate:** the real-part lower endpoint of the
`K = 2` enclosure on `[1, 5/4] × [-1/4, 1/4]` is at least `1/20`, by exact
rational arithmetic (`norm_num`). -/
theorem etaEnclosureSmall207_lo_pos : (1 / 20 : ℚ) ≤ (etaEnclosureSmall207).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosureSmall207, etaPartialReal207M,
    etaPairBox207M, cpowBox207M, cpowPair207M,
    cpowExpBox207M, cpowBox205, boxS207, boxT207, logI207, logGrid16I207, tailBallSmall207,
    RatInterval.sumRange206, RatInterval.expAll207, RatInterval.expGrid16_207,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem, RatInterval.pow,
    RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem,
    RatInterval.mid, RatInterval.radius, RatInterval.add, RatInterval.sub,
    RatInterval.neg, RatInterval.mul, RatInterval.point, RatInterval.one]

/-- **Tier A middle-strip box lower bound:** for every complex `s` with
`1 ≤ Re s ≤ 5/4` and `|Im s| ≤ 1/4`, `‖η(s)‖ ≥ 1/20`. The `K = 2` enclosure
has positive real part, so `‖η(s)‖ ≥ |Re η(s)| ≥ Re η(s) ≥ 1/20`. -/
theorem eta_lower_middle_box207 :
    ∀ s : ℂ, (1 : ℝ) ≤ s.re → s.re ≤ 5 / 4 → |s.im| ≤ (1 / 4 : ℝ) →
      (1 / 20 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht
  have hσ : boxS207.Mem s.re := by
    constructor
    · rw [boxS207_lo]; exact hσ1
    · rw [boxS207_hi]; exact hσ2
  have ht' : boxT207.Mem s.im := by
    have h := abs_le.mp ht
    constructor
    · rw [boxT207_lo]; exact h.1
    · rw [boxT207_hi]; exact h.2
  have hmem := (mem_etaEnclosureSmall207 s hσ ht').1
  have hpos : (1 / 20 : ℝ) ≤ ((etaEnclosureSmall207).1.lo : ℝ) := by
    have h1 : ((1 / 20 : ℚ) : ℝ) ≤ ((etaEnclosureSmall207).1.lo : ℝ) := by
      exact_mod_cast etaEnclosureSmall207_lo_pos
    norm_num at h1 ⊢
    exact h1
  calc (1 / 20 : ℝ) ≤ ((etaEnclosureSmall207).1.lo : ℝ) := hpos
    _ ≤ (dirichletEta s).re := hmem.1
    _ ≤ |(dirichletEta s).re| := le_abs_self _
    _ ≤ ‖dirichletEta s‖ := Complex.abs_re_le_norm _

end


end ProofGen.Erdos479
