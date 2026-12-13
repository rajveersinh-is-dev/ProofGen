module

public import ProofGen.Erdos479.Phase207MiddlePrep
public import ProofGen.Erdos479.Phase207Tiling

/-!
# Erdős Problem 479: Phase 208 — tiling `[1, 3/2] × [-2, 2]` for the eta lower bound

Phase 207 (`Phase207MiddlePrep`) certified `‖η(s)‖ ≥ 1/20` on the single box
`[1, 5/4] × [-1/4, 1/4]` with the `K = 2` enclosure (`n ≤ 4`, `1/16`-width log
intervals from `logI207`, tail ball `[-1/3, 1/3]`). This file generalises that
enclosure to arbitrary rational boxes `S × T` (same `logI207`, same
`RatInterval.expAll207` at scale `16`, same 10-term `cosRatLip`/`sinRatLip`)
and tiles the rectangle `[1, 3/2] × [-2, 2]`:

* `σ`-strips `[1, 5/4]` (`boxS207`) and `[5/4, 3/2]` (`boxS208hi`);
* on `[1, 5/4]`: sixteen `t`-strips of width `1/4` (`stripT208`);
* on `[5/4, 3/2]`: eight `t`-strips of width `1/2` (`stripT207` from
  Phase 207 tiling), using the sharper tail for `σ ≥ 5/4`.

For each box the tail at `K = 2` is `‖η(s) - ∑_{k<2}‖ ≤ B/4` on the lower
`σ`-strip and `≤ 4B/25` on the upper one, where `B` is a rational bound for
`‖s‖` on that box (from `σ ≤ σ_hi` and `|t| ≤ t_max` on the strip). Each box
is closed by an exact-rational `norm_num` certificate that the real-part
lower endpoint of the enclosure is at least `1/20`
(`etaEnclosure208_lo_S1_*`, `etaEnclosure208_lo_S2_*`, in the pattern of
`etaEnclosureSmall207_lo_pos`), and the 24 boxes are assembled by case split
into `eta_lower_middle_upper208`: `‖η(s)‖ ≥ 1/20` on `[1, 3/2] × [-2, 2]`.

Numerical background (exact rational interval simulation of precisely these
operations in Python `Fraction`s, evidence only): with width `1/2` strips on
`[1, 5/4]` the `K = 2` enclosure minus the generic tail is negative
(worst strip `≈ -0.028`), which is why width `1/4` is used there; on
`[5/4, 3/2]` width `1/2` strips clear `1/20` comfortably once the improved
tail `4B/25` (from `4^{-σ} ≤ 1/5` for `σ ≥ 5/4`) is used. The worst certified
box overall is a `[1, 5/4] × [1/2, 3/4]`-type strip, with enclosure lower
endpoint `≈ 0.063` (above the certified `1/20`).

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset

noncomputable section

/-! ## The upper `σ`-strip and the width-`1/4` `t`-strips -/

/-- The upper `σ`-box `[5/4, 3/2]`. -/
def boxS208hi : RatInterval := ⟨5 / 4, 3 / 2, by norm_num⟩

/-- Cast of the lower endpoint of `boxS208hi`. -/
theorem boxS208hi_lo : ((boxS208hi.lo : ℚ) : ℝ) = (5 / 4 : ℝ) := by norm_num [boxS208hi]

/-- Cast of the upper endpoint of `boxS208hi`. -/
theorem boxS208hi_hi : ((boxS208hi.hi : ℚ) : ℝ) = (3 / 2 : ℝ) := by norm_num [boxS208hi]

/-- The `t`-strip `[j/4, (j+1)/4]` of width `1/4`, for `j : ℤ`. -/
def stripT208 (j : ℤ) : RatInterval where
  lo := (j : ℚ) / 4
  hi := ((j : ℚ) + 1) / 4
  valid := by
    have h : (j : ℚ) ≤ (j : ℚ) + 1 := by linarith
    linarith

/-- Membership in a width-`1/4` strip from real bounds on `t`. -/
theorem stripT208_mem {j : ℤ} {t : ℝ} (h1 : (j : ℝ) / 4 ≤ t)
    (h2 : t ≤ ((j : ℝ) + 1) / 4) : (stripT208 j).Mem t := by
  constructor
  · have hc : (((stripT208 j).lo : ℚ) : ℝ) = (j : ℝ) / 4 := by
      simp only [stripT208]
      push_cast
      ring_nf
    rw [hc]
    exact h1
  · have hc : (((stripT208 j).hi : ℚ) : ℝ) = ((j : ℝ) + 1) / 4 := by
      simp only [stripT208]
      push_cast
      ring_nf
    rw [hc]
    exact h2

/-! ## The enclosure on a general box `S × T` (Phase 207 middle prep, generalised) -/

/-- The exponent box of `n^{-s}` for `σ ∈ S`, `t ∈ T`: `cpowBox205 S T (logI207 n)`.
This is `cpowExpBox207M` with `boxS207`/`boxT207` replaced by general boxes. -/
def cpowExpBox208 (S T : RatInterval) (n : ℕ) : RatInterval × RatInterval :=
  cpowBox205 S T (logI207 n)

/-- Exponent bounds on the lower `σ`-strip: for `n ≤ 4` the real-part exponent
box lies in `[-16, 16]`. The first component does not involve `T`, so this is
`cpowExpBox207_fst_boundsM` (which allows `n ≤ 1024`). -/
theorem cpowExpBox208_fst_bounds_S1 (T : RatInterval) (n : ℕ) (h1 : 1 ≤ n) (h4 : n ≤ 4) :
    |(((cpowExpBox208 boxS207 T n).1.lo : ℚ) : ℝ)| ≤ 16 ∧
      |(((cpowExpBox208 boxS207 T n).1.hi : ℚ) : ℝ)| ≤ 16 :=
  cpowExpBox207_fst_boundsM n h1 (by omega)

/-- Exponent bounds on the upper `σ`-strip: for `n ≤ 4` the real-part exponent
box of `boxS208hi` lies in `[-16, 16]`, by exact rational arithmetic on the
four explicit `1/16`-grid log intervals. -/
theorem cpowExpBox208_fst_bounds_S2 (T : RatInterval) (n : ℕ) (h1 : 1 ≤ n) (h4 : n ≤ 4) :
    |(((cpowExpBox208 boxS208hi T n).1.lo : ℚ) : ℝ)| ≤ 16 ∧
      |(((cpowExpBox208 boxS208hi T n).1.hi : ℚ) : ℝ)| ≤ 16 := by
  interval_cases n <;>
    norm_num [cpowExpBox208, cpowBox205, boxS208hi, logI207, logGrid16I207,
      RatInterval.mul, RatInterval.neg, RatInterval.point]

/-- The box enclosure of `n^{-s}` on `S × T` for `n ≤ 4`, from a supplied
exponent-range proof `hb` (the `expAll207` scale-16 inclusion). -/
def cpowPair208 (S T : RatInterval) (n : ℕ) (_h1 : 1 ≤ n) (_h4 : n ≤ 4)
    (hb : |(((cpowExpBox208 S T n).1.lo : ℚ) : ℝ)| ≤ 16 ∧
      |(((cpowExpBox208 S T n).1.hi : ℚ) : ℝ)| ≤ 16) :
    RatInterval × RatInterval :=
  let ex := RatInterval.expAll207 (cpowExpBox208 S T n).1 hb.1 hb.2
  (ex.mul (RatInterval.cosRatLip (cpowExpBox208 S T n).2 10),
    ex.mul (RatInterval.sinRatLip (cpowExpBox208 S T n).2 10))

/-- The box enclosure of `n^{-s}` on `S × T` for all `n`, junk `[0,0]` outside
`1 ≤ n ≤ 4`, from a supplied exponent-range proof `hb208`. -/
def cpowBox208 (S T : RatInterval)
    (hb208 : ∀ n : ℕ, 1 ≤ n → n ≤ 4 →
      |(((cpowExpBox208 S T n).1.lo : ℚ) : ℝ)| ≤ 16 ∧
        |(((cpowExpBox208 S T n).1.hi : ℚ) : ℝ)| ≤ 16) (n : ℕ) :
    RatInterval × RatInterval :=
  if h : 1 ≤ n ∧ n ≤ 4 then cpowPair208 S T n h.1 h.2 (hb208 n h.1 h.2)
  else (RatInterval.point 0, RatInterval.point 0)

/-- **Membership for `n^{-s}`** on a general box `S × T`, for `n ≤ 4`. -/
theorem mem_cpowBox208 (S T : RatInterval)
    (hb208 : ∀ n : ℕ, 1 ≤ n → n ≤ 4 →
      |(((cpowExpBox208 S T n).1.lo : ℚ) : ℝ)| ≤ 16 ∧
        |(((cpowExpBox208 S T n).1.hi : ℚ) : ℝ)| ≤ 16)
    (s : ℂ) (hσ : S.Mem s.re) (ht : T.Mem s.im) {n : ℕ} (h1 : 1 ≤ n) (h4 : n ≤ 4) :
    (cpowBox208 S T hb208 n).1.Mem ((n : ℂ) ^ (-s)).re ∧
      (cpowBox208 S T hb208 n).2.Mem ((n : ℂ) ^ (-s)).im := by
  rw [cpowBox208, dite_eq_left ⟨h1, h4⟩]
  have hbox := mem_cpowBox205 hσ ht (mem_logI207 n h1 (by omega))
  have hce := RatInterval.cexp_mem_cexpAll207 (Ix := (cpowExpBox208 S T n).1)
    (Iy := (cpowExpBox208 S T n).2) hbox.1 hbox.2
    (hb208 n h1 h4).1 (hb208 n h1 h4).2
  rw [cpow_nat_eq_exp206 h1]
  exact hce

/-- Enclosure of the `k`-th paired eta term on `S × T`; `[0,0]` outside `k < 2`
(via `cpowBox208`). -/
def etaPairBox208 (S T : RatInterval)
    (hb208 : ∀ n : ℕ, 1 ≤ n → n ≤ 4 →
      |(((cpowExpBox208 S T n).1.lo : ℚ) : ℝ)| ≤ 16 ∧
        |(((cpowExpBox208 S T n).1.hi : ℚ) : ℝ)| ≤ 16) (k : ℕ) :
    RatInterval × RatInterval :=
  ((cpowBox208 S T hb208 (2 * k + 1)).1.sub (cpowBox208 S T hb208 (2 * k + 2)).1,
    (cpowBox208 S T hb208 (2 * k + 1)).2.sub (cpowBox208 S T hb208 (2 * k + 2)).2)

/-- **Membership for the paired term** on `S × T` for `k < 2`. -/
theorem mem_etaPairBox208 (S T : RatInterval)
    (hb208 : ∀ n : ℕ, 1 ≤ n → n ≤ 4 →
      |(((cpowExpBox208 S T n).1.lo : ℚ) : ℝ)| ≤ 16 ∧
        |(((cpowExpBox208 S T n).1.hi : ℚ) : ℝ)| ≤ 16)
    (s : ℂ) (hσ : S.Mem s.re) (ht : T.Mem s.im) {k : ℕ} (hk : k < 2) :
    (etaPairBox208 S T hb208 k).1.Mem (etaPair203 s k).re ∧
      (etaPairBox208 S T hb208 k).2.Mem (etaPair203 s k).im := by
  have h1 := mem_cpowBox208 S T hb208 s hσ ht (n := 2 * k + 1) (by omega) (by omega)
  have h2 := mem_cpowBox208 S T hb208 s hσ ht (n := 2 * k + 2) (by omega) (by omega)
  constructor
  · simpa only [etaPairBox208, etaPair203, Complex.sub_re] using RatInterval.mem_sub h1.1 h2.1
  · simpa only [etaPairBox208, etaPair203, Complex.sub_im] using RatInterval.mem_sub h1.2 h2.2

/-- Real part of the interval partial sum on `S × T`. -/
def etaPartialReal208 (S T : RatInterval)
    (hb208 : ∀ n : ℕ, 1 ≤ n → n ≤ 4 →
      |(((cpowExpBox208 S T n).1.lo : ℚ) : ℝ)| ≤ 16 ∧
        |(((cpowExpBox208 S T n).1.hi : ℚ) : ℝ)| ≤ 16) (K : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun k => (etaPairBox208 S T hb208 k).1) K

/-- Imaginary part of the interval partial sum on `S × T`. -/
def etaPartialIm208 (S T : RatInterval)
    (hb208 : ∀ n : ℕ, 1 ≤ n → n ≤ 4 →
      |(((cpowExpBox208 S T n).1.lo : ℚ) : ℝ)| ≤ 16 ∧
        |(((cpowExpBox208 S T n).1.hi : ℚ) : ℝ)| ≤ 16) (K : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun k => (etaPairBox208 S T hb208 k).2) K

/-- **Membership for the partial sum** on `S × T` for `K ≤ 2`. -/
theorem mem_etaPartial208 (S T : RatInterval)
    (hb208 : ∀ n : ℕ, 1 ≤ n → n ≤ 4 →
      |(((cpowExpBox208 S T n).1.lo : ℚ) : ℝ)| ≤ 16 ∧
        |(((cpowExpBox208 S T n).1.hi : ℚ) : ℝ)| ≤ 16)
    (s : ℂ) (hσ : S.Mem s.re) (ht : T.Mem s.im) (K : ℕ) (hK : K ≤ 2) :
    (etaPartialReal208 S T hb208 K).Mem (∑ k ∈ Finset.range K, (etaPair203 s k).re) ∧
      (etaPartialIm208 S T hb208 K).Mem (∑ k ∈ Finset.range K, (etaPair203 s k).im) :=
  ⟨RatInterval.mem_sumRange206 _ _ K
      fun k hk => (mem_etaPairBox208 S T hb208 s hσ ht (by omega)).1,
    RatInterval.mem_sumRange206 _ _ K
      fun k hk => (mem_etaPairBox208 S T hb208 s hσ ht (by omega)).2⟩

/-! ## Tail bounds at `K = 2` with a supplied norm bound `B` -/

/-- **Tail on the lower strip:** if `1 ≤ Re s` and `‖s‖ ≤ B`, then the `K = 2`
tail is at most `B/4`, from `norm_dirichletEta_tail_le205` with
`(4)^{-Re s} ≤ 1/4` and `1/Re s ≤ 1`. -/
theorem tail_le208_lo {s : ℂ} {B : ℝ} (hσ1 : (1 : ℝ) ≤ s.re)
    (hB : ‖s‖ ≤ B) (hB0 : 0 ≤ B) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 2, etaPair203 s k‖ ≤ B / 4 := by
  have hs0 : (0 : ℝ) < s.re := by linarith
  have htail := norm_dirichletEta_tail_le205 s (by linarith) (K := 2) (by norm_num)
  rw [show (2 * (2 : ℕ) : ℝ) = 4 by norm_num] at htail
  refine htail.trans ?_
  have hpow : (4 : ℝ) ^ (-s.re) ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ^ (-s.re) ≤ (4 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (4 : ℝ) ^ (-1 : ℝ) = 1 / 4 := by
      rw [Real.rpow_neg_one]; norm_num
    exact h1.trans_eq h2
  have hinv : 1 / s.re ≤ 1 := by
    rw [div_le_one hs0]; linarith
  calc ‖s‖ * (4 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((4 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ B * ((1 / 4) * 1) := by
        have h2 : (4 : ℝ) ^ (-s.re) * (1 / s.re) ≤ (1 / 4) * 1 :=
          mul_le_mul hpow hinv (by positivity) (by norm_num)
        exact mul_le_mul hB h2 (by positivity) hB0
    _ = B / 4 := by ring

/-- `4^{-σ} ≤ 1/5` for `σ ≥ 5/4`: it suffices that `4^{5/4} ≥ 5`, i.e.
`4^{1/4} ≥ 5/4` (since `(5/4)^4 = 625/256 ≤ 4`), times `4^1`. -/
theorem rpow_four_neg_le208 {σ : ℝ} (hσ : (5 / 4 : ℝ) ≤ σ) :
    (4 : ℝ) ^ (-σ) ≤ 1 / 5 := by
  have h14 : (5 / 4 : ℝ) ≤ (4 : ℝ) ^ ((1 / 4 : ℝ)) := by
    have hiff := Real.le_rpow_inv_iff_of_pos (x := (5 / 4 : ℝ)) (y := (4 : ℝ))
      (z := (4 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hpow : (5 / 4 : ℝ) ^ ((4 : ℝ)) ≤ 4 := by
      rw [show (4 : ℝ) = (((4 : ℕ) : ℝ)) by norm_num, Real.rpow_natCast]; norm_num
    have hle := hiff.mpr hpow
    rwa [show ((4 : ℝ)⁻¹) = (1 / 4 : ℝ) by norm_num] at hle
  have h54 : (5 : ℝ) ≤ (4 : ℝ) ^ ((5 / 4 : ℝ)) := by
    have hsplit : (4 : ℝ) ^ ((5 / 4 : ℝ)) = 4 * (4 : ℝ) ^ ((1 / 4 : ℝ)) := by
      rw [show (5 / 4 : ℝ) = (1 : ℝ) + 1 / 4 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one]
    calc (5 : ℝ) = 4 * (5 / 4) := by norm_num
      _ ≤ 4 * (4 : ℝ) ^ ((1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left h14 (by norm_num)
      _ = (4 : ℝ) ^ ((5 / 4 : ℝ)) := hsplit.symm
  have hpowneg : (4 : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 1 / 5 := by
    rw [Real.rpow_neg (by norm_num), show (1 / 5 : ℝ) = (5 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) h54
  calc (4 : ℝ) ^ (-σ) ≤ (4 : ℝ) ^ (-(5 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ 1 / 5 := hpowneg

/-- **Tail on the upper strip:** if `5/4 ≤ Re s` and `‖s‖ ≤ B`, then the `K = 2`
tail is at most `4B/25`, from `norm_dirichletEta_tail_le205` with
`(4)^{-Re s} ≤ 1/5` (`rpow_four_neg_le208`) and `1/Re s ≤ 4/5`. -/
theorem tail_le208_hi {s : ℂ} {B : ℝ} (hσ : (5 / 4 : ℝ) ≤ s.re)
    (hB : ‖s‖ ≤ B) (hB0 : 0 ≤ B) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 2, etaPair203 s k‖ ≤ 4 * B / 25 := by
  have hs0 : (0 : ℝ) < s.re := by linarith
  have htail := norm_dirichletEta_tail_le205 s (by linarith) (K := 2) (by norm_num)
  rw [show (2 * (2 : ℕ) : ℝ) = 4 by norm_num] at htail
  refine htail.trans ?_
  have hinv : 1 / s.re ≤ 4 / 5 := by
    rw [div_le_iff₀ hs0]; linarith
  calc ‖s‖ * (4 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((4 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ B * ((1 / 5) * (4 / 5)) := by
        have h2 : (4 : ℝ) ^ (-s.re) * (1 / s.re) ≤ (1 / 5) * (4 / 5) :=
          mul_le_mul (rpow_four_neg_le208 hσ) hinv (by positivity) (by norm_num)
        exact mul_le_mul hB h2 (by positivity) hB0
    _ = 4 * B / 25 := by ring

/-! ## Norm bounds on boxes from `σ`- and `t`-bounds -/

/-- **Norm bound from coordinate bounds:** if `0 ≤ Re s ≤ shi`, `|Im s| ≤ tmax`
and `shi² + tmax² ≤ B²` with `B ≥ 0`, then `‖s‖ ≤ B`. -/
theorem norm_le208_bounds {s : ℂ} {shi tmax B : ℝ}
    (hre0 : 0 ≤ s.re) (hre : s.re ≤ shi) (ht : |s.im| ≤ tmax)
    (_hshi : 0 ≤ shi) (_htmax : 0 ≤ tmax) (hB : 0 ≤ B)
    (hBsq : shi ^ 2 + tmax ^ 2 ≤ B ^ 2) : ‖s‖ ≤ B := by
  have hre2 : s.re ^ 2 ≤ shi ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ shi - s.re by linarith)
      (show (0 : ℝ) ≤ shi + s.re by linarith)]
  have him2 : s.im ^ 2 ≤ tmax ^ 2 := by
    have h := abs_le.mp ht
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ tmax - s.im by linarith)
      (show (0 : ℝ) ≤ tmax + s.im by linarith)]
  have hsq : ‖s‖ ^ 2 ≤ B ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg s]

/-- Norm bound on the lower `σ`-strip `[1, 5/4]` with `|Im s| ≤ tmax`. -/
theorem norm_le208_S1 {s : ℂ} (tmax B : ℝ) (hσ1 : (1 : ℝ) ≤ s.re)
    (hσ2 : s.re ≤ 5 / 4) (ht : |s.im| ≤ tmax)
    (hBsq : (5 / 4 : ℝ) ^ 2 + tmax ^ 2 ≤ B ^ 2) (hB0 : 0 ≤ B) : ‖s‖ ≤ B :=
  norm_le208_bounds (by linarith) hσ2 ht (by norm_num)
    (le_trans (abs_nonneg s.im) ht) hB0 hBsq

/-- Norm bound on the upper `σ`-strip `[5/4, 3/2]` with `|Im s| ≤ tmax`. -/
theorem norm_le208_S2 {s : ℂ} (tmax B : ℝ) (hσ1 : (5 / 4 : ℝ) ≤ s.re)
    (hσ2 : s.re ≤ 3 / 2) (ht : |s.im| ≤ tmax)
    (hBsq : (3 / 2 : ℝ) ^ 2 + tmax ^ 2 ≤ B ^ 2) (hB0 : 0 ≤ B) : ‖s‖ ≤ B :=
  norm_le208_bounds (by linarith) hσ2 ht (by norm_num)
    (le_trans (abs_nonneg s.im) ht) hB0 hBsq

/-! ## The full enclosure on a general box and the lower bound from a certificate -/

/-- The tail ball `[-tau, tau]` for a rational radius `tau ≥ 0`. -/
def tailBall208 (tau : ℚ) (htau : 0 ≤ tau) : RatInterval where
  lo := -tau
  hi := tau
  valid := by linarith

/-- Membership in the tail ball from an absolute-value bound. -/
theorem mem_tailBall208 {tau : ℚ} (htau : 0 ≤ tau) {x : ℝ}
    (h : |x| ≤ (tau : ℝ)) : (tailBall208 tau htau).Mem x := by
  have h2 := abs_le.mp h
  have hlo : (((tailBall208 tau htau).lo : ℚ) : ℝ) = -(tau : ℝ) := by
    simp [tailBall208]
  have hhi : (((tailBall208 tau htau).hi : ℚ) : ℝ) = (tau : ℝ) := by
    simp [tailBall208]
  constructor
  · rw [hlo]; exact h2.1
  · rw [hhi]; exact h2.2

/-- The `K = 2` eta enclosure on `S × T`: two pairs plus the `tau` tail ball. -/
def etaEnclosure208 (S T : RatInterval)
    (hb208 : ∀ n : ℕ, 1 ≤ n → n ≤ 4 →
      |(((cpowExpBox208 S T n).1.lo : ℚ) : ℝ)| ≤ 16 ∧
        |(((cpowExpBox208 S T n).1.hi : ℚ) : ℝ)| ≤ 16)
    (tau : ℚ) (htau : 0 ≤ tau) : RatInterval × RatInterval :=
  ((etaPartialReal208 S T hb208 2).add (tailBall208 tau htau),
    (etaPartialIm208 S T hb208 2).add (tailBall208 tau htau))

/-- **Membership for the enclosure** on `S × T` at `K = 2`, given a tail bound
by the rational radius `tau`. -/
theorem mem_etaEnclosure208 (S T : RatInterval)
    (hb208 : ∀ n : ℕ, 1 ≤ n → n ≤ 4 →
      |(((cpowExpBox208 S T n).1.lo : ℚ) : ℝ)| ≤ 16 ∧
        |(((cpowExpBox208 S T n).1.hi : ℚ) : ℝ)| ≤ 16)
    (tau : ℚ) (htau : 0 ≤ tau) (s : ℂ) (hσ : S.Mem s.re) (ht : T.Mem s.im)
    (htail : ‖dirichletEta s - ∑ k ∈ Finset.range 2, etaPair203 s k‖ ≤ (tau : ℝ)) :
    (etaEnclosure208 S T hb208 tau htau).1.Mem (dirichletEta s).re ∧
      (etaEnclosure208 S T hb208 tau htau).2.Mem (dirichletEta s).im := by
  have hpart := mem_etaPartial208 S T hb208 s hσ ht 2 (by norm_num)
  have hballre : (tailBall208 tau htau).Mem
      (dirichletEta s - ∑ k ∈ Finset.range 2, etaPair203 s k).re :=
    mem_tailBall208 htau ((Complex.abs_re_le_norm _).trans htail)
  have hballim : (tailBall208 tau htau).Mem
      (dirichletEta s - ∑ k ∈ Finset.range 2, etaPair203 s k).im :=
    mem_tailBall208 htau ((Complex.abs_im_le_norm _).trans htail)
  constructor
  · have hre : (dirichletEta s).re
        = (∑ k ∈ Finset.range 2, etaPair203 s k).re
          + (dirichletEta s - ∑ k ∈ Finset.range 2, etaPair203 s k).re := by
      rw [← Complex.add_re]
      ring_nf
    rw [hre, re_sum206]
    exact RatInterval.mem_add hpart.1 hballre
  · have him : (dirichletEta s).im
        = (∑ k ∈ Finset.range 2, etaPair203 s k).im
          + (dirichletEta s - ∑ k ∈ Finset.range 2, etaPair203 s k).im := by
      rw [← Complex.add_im]
      ring_nf
    rw [him, im_sum206]
    exact RatInterval.mem_add hpart.2 hballim

/-- **Lower bound on a box from a certificate:** if the real-part lower endpoint
of the `K = 2` enclosure on `S × T` (with tail radius `tau`) is at least `1/20`,
`s` lies in the box and the tail is at most `tau`, then `‖η(s)‖ ≥ 1/20`. -/
theorem eta_lower208_of_cert (S T : RatInterval)
    (hb208 : ∀ n : ℕ, 1 ≤ n → n ≤ 4 →
      |(((cpowExpBox208 S T n).1.lo : ℚ) : ℝ)| ≤ 16 ∧
        |(((cpowExpBox208 S T n).1.hi : ℚ) : ℝ)| ≤ 16)
    (tau : ℚ) (htau : 0 ≤ tau)
    (hcert : (1 / 20 : ℚ) ≤ (etaEnclosure208 S T hb208 tau htau).1.lo)
    (s : ℂ) (hσ : S.Mem s.re) (ht : T.Mem s.im)
    (htail : ‖dirichletEta s - ∑ k ∈ Finset.range 2, etaPair203 s k‖ ≤ (tau : ℝ)) :
    (1 / 20 : ℝ) ≤ ‖dirichletEta s‖ := by
  have hmem := (mem_etaEnclosure208 S T hb208 tau htau s hσ ht htail).1
  have hpos : (1 / 20 : ℝ) ≤ ((etaEnclosure208 S T hb208 tau htau).1.lo : ℝ) := by
    have h1 : ((1 / 20 : ℚ) : ℝ) ≤ ((etaEnclosure208 S T hb208 tau htau).1.lo : ℝ) := by
      exact_mod_cast hcert
    norm_num at h1 ⊢
    exact h1
  calc (1 / 20 : ℝ) ≤ ((etaEnclosure208 S T hb208 tau htau).1.lo : ℝ) := hpos
    _ ≤ (dirichletEta s).re := hmem.1
    _ ≤ |(dirichletEta s).re| := le_abs_self _
    _ ≤ ‖dirichletEta s‖ := Complex.abs_re_le_norm _

/-- **Lower bound on the lower `σ`-strip box:** with tail radius `B/4` for a
rational norm bound `B`, a certificate `1/20 ≤ enclosure.lo` gives
`‖η(s)‖ ≥ 1/20` for `1 ≤ Re s ≤ 5/4`, `Im s ∈ T`, `‖s‖ ≤ B`. -/
theorem eta_lower208_S1 (T : RatInterval) (B : ℚ) (hB0 : 0 ≤ B)
    (hcert : (1 / 20 : ℚ) ≤
      (etaEnclosure208 boxS207 T (cpowExpBox208_fst_bounds_S1 T) (B / 4) (by linarith)).1.lo)
    (s : ℂ) (hσ1 : (1 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 5 / 4) (ht : T.Mem s.im)
    (hBnorm : ‖s‖ ≤ (B : ℝ)) : (1 / 20 : ℝ) ≤ ‖dirichletEta s‖ := by
  have hσ : boxS207.Mem s.re := by
    constructor
    · rw [boxS207_lo]; exact hσ1
    · rw [boxS207_hi]; exact hσ2
  have htau : (0 : ℚ) ≤ B / 4 := by linarith
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 2, etaPair203 s k‖
      ≤ ((B / 4 : ℚ) : ℝ) := by
    have h := tail_le208_lo hσ1 hBnorm (by exact_mod_cast hB0)
    push_cast
    exact h
  exact eta_lower208_of_cert boxS207 T _ (B / 4) htau hcert s hσ ht htail

/-- **Lower bound on the upper `σ`-strip box:** with tail radius `4B/25` for a
rational norm bound `B`, a certificate `1/20 ≤ enclosure.lo` gives
`‖η(s)‖ ≥ 1/20` for `5/4 ≤ Re s ≤ 3/2`, `Im s ∈ T`, `‖s‖ ≤ B`. -/
theorem eta_lower208_S2 (T : RatInterval) (B : ℚ) (hB0 : 0 ≤ B)
    (hcert : (1 / 20 : ℚ) ≤
      (etaEnclosure208 boxS208hi T (cpowExpBox208_fst_bounds_S2 T) (4 * B / 25)
        (by linarith)).1.lo)
    (s : ℂ) (hσ1 : (5 / 4 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 3 / 2) (ht : T.Mem s.im)
    (hBnorm : ‖s‖ ≤ (B : ℝ)) : (1 / 20 : ℝ) ≤ ‖dirichletEta s‖ := by
  have hσ : boxS208hi.Mem s.re := by
    constructor
    · rw [boxS208hi_lo]; exact hσ1
    · rw [boxS208hi_hi]; exact hσ2
  have htau : (0 : ℚ) ≤ 4 * B / 25 := by linarith
  have htail : ‖dirichletEta s - ∑ k ∈ Finset.range 2, etaPair203 s k‖
      ≤ ((4 * B / 25 : ℚ) : ℝ) := by
    have h := tail_le208_hi hσ1 hBnorm (by exact_mod_cast hB0)
    push_cast
    linarith
  exact eta_lower208_of_cert boxS208hi T _ (4 * B / 25) htau hcert s hσ ht htail

/-! ## Certificates: lower `σ`-strip, width-`1/4` strips (benchmark subset) -/

set_option maxHeartbeats 8000000 in
-- The certificate unfolds the 2-pair interval enclosure (10-term Taylor
-- `exp` enclosures at scale 16 and 10-term `cos` enclosures) and checks the
-- resulting exact rational lower endpoint; the default budget is not enough.
/-- **Certificate for `S1`, strip `j = -8`, `T = [-2, -7/4]`, `B = 19/8`:**
enclosure lower endpoint at least `1/20` (numerically `≈ 0.101`). -/
theorem etaEnclosure208_lo_S1_jm8 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS207 (stripT208 (-8)) (cpowExpBox208_fst_bounds_S1 (stripT208 (-8)))
      ((19 / 8 : ℚ) / 4) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208,
    cpowExpBox208, cpowBox205, boxS207, stripT208, logI207, logGrid16I207, tailBall208,
    RatInterval.sumRange206, RatInterval.expAll207, RatInterval.expGrid16_207,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem, RatInterval.pow,
    RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem,
    RatInterval.mid, RatInterval.radius, RatInterval.add, RatInterval.sub,
    RatInterval.neg, RatInterval.mul, RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
-- The certificate unfolds the 2-pair interval enclosure (10-term Taylor
-- `exp` enclosures at scale 16 and 10-term `cos` enclosures) and checks the
-- resulting exact rational lower endpoint; the default budget is not enough.
/-- **Certificate for `S1`, strip `j = -3`, `T = [-3/4, -1/2]`, `B = 3/2`:**
enclosure lower endpoint at least `1/20` (numerically `≈ 0.063`, the worst
strip overall). -/
theorem etaEnclosure208_lo_S1_jm3 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS207 (stripT208 (-3)) (cpowExpBox208_fst_bounds_S1 (stripT208 (-3)))
      ((3 / 2 : ℚ) / 4) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208,
    cpowExpBox208, cpowBox205, boxS207, stripT208, logI207, logGrid16I207, tailBall208,
    RatInterval.sumRange206, RatInterval.expAll207, RatInterval.expGrid16_207,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem, RatInterval.pow,
    RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem,
    RatInterval.mid, RatInterval.radius, RatInterval.add, RatInterval.sub,
    RatInterval.neg, RatInterval.mul, RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
-- The certificate unfolds the 2-pair interval enclosure (10-term Taylor
-- `exp` enclosures at scale 16 and 10-term `cos` enclosures) and checks the
-- resulting exact rational lower endpoint; the default budget is not enough.
/-- **Certificate for `S2`, strip `j = -4`, `T = [-2, -3/2]`, `B = 5/2`:**
enclosure lower endpoint at least `1/20` (numerically `≈ 0.239` with the
improved tail radius `4B/25`). -/
theorem etaEnclosure208_lo_S2_jm4 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS208hi (stripT207 (-4)) (cpowExpBox208_fst_bounds_S2 (stripT207 (-4)))
      (4 * (5 / 2 : ℚ) / 25) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208,
    cpowExpBox208, cpowBox205, boxS208hi, stripT207, logI207, logGrid16I207, tailBall208,
    RatInterval.sumRange206, RatInterval.expAll207, RatInterval.expGrid16_207,
    RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem, RatInterval.pow,
    RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem,
    RatInterval.mid, RatInterval.radius, RatInterval.add, RatInterval.sub,
    RatInterval.neg, RatInterval.mul, RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S1`, strip `j = -7`, `T = [-7/4, -3/2]`, `B = 9/4`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.106`). -/
theorem etaEnclosure208_lo_S1_jm7 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS207 (stripT208 (-7)) (cpowExpBox208_fst_bounds_S1 (stripT208 (-7)))
      ((9 / 4 : ℚ) / 4) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS207, stripT208,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S1`, strip `j = -6`, `T = [-3/2, -5/4]`, `B = 2`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.141`). -/
theorem etaEnclosure208_lo_S1_jm6 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS207 (stripT208 (-6)) (cpowExpBox208_fst_bounds_S1 (stripT208 (-6)))
      ((2 : ℚ) / 4) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS207, stripT208,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S1`, strip `j = -5`, `T = [-5/4, -1]`, `B = 15/8`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.112`). -/
theorem etaEnclosure208_lo_S1_jm5 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS207 (stripT208 (-5)) (cpowExpBox208_fst_bounds_S1 (stripT208 (-5)))
      ((15 / 8 : ℚ) / 4) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS207, stripT208,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S1`, strip `j = -4`, `T = [-1, -3/4]`, `B = 13/8`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.095`). -/
theorem etaEnclosure208_lo_S1_jm4 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS207 (stripT208 (-4)) (cpowExpBox208_fst_bounds_S1 (stripT208 (-4)))
      ((13 / 8 : ℚ) / 4) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS207, stripT208,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S1`, strip `j = -2`, `T = [-1/2, -1/4]`, `B = 11/8`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.089`). -/
theorem etaEnclosure208_lo_S1_jm2 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS207 (stripT208 (-2)) (cpowExpBox208_fst_bounds_S1 (stripT208 (-2)))
      ((11 / 8 : ℚ) / 4) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS207, stripT208,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S1`, strip `j = -1`, `T = [-1/4, 0]`, `B = 11/8`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.109`). -/
theorem etaEnclosure208_lo_S1_jm1 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS207 (stripT208 (-1)) (cpowExpBox208_fst_bounds_S1 (stripT208 (-1)))
      ((11 / 8 : ℚ) / 4) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS207, stripT208,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S1`, strip `j = 0`, `T = [0, 1/4]`, `B = 11/8`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.109`). -/
theorem etaEnclosure208_lo_S1_j0 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS207 (stripT208 0) (cpowExpBox208_fst_bounds_S1 (stripT208 0))
      ((11 / 8 : ℚ) / 4) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS207, stripT208,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S1`, strip `j = 1`, `T = [1/4, 1/2]`, `B = 11/8`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.089`). -/
theorem etaEnclosure208_lo_S1_j1 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS207 (stripT208 1) (cpowExpBox208_fst_bounds_S1 (stripT208 1))
      ((11 / 8 : ℚ) / 4) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS207, stripT208,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S1`, strip `j = 2`, `T = [1/2, 3/4]`, `B = 3/2`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.063`). -/
theorem etaEnclosure208_lo_S1_j2 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS207 (stripT208 2) (cpowExpBox208_fst_bounds_S1 (stripT208 2))
      ((3 / 2 : ℚ) / 4) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS207, stripT208,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S1`, strip `j = 3`, `T = [3/4, 1]`, `B = 13/8`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.095`). -/
theorem etaEnclosure208_lo_S1_j3 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS207 (stripT208 3) (cpowExpBox208_fst_bounds_S1 (stripT208 3))
      ((13 / 8 : ℚ) / 4) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS207, stripT208,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S1`, strip `j = 4`, `T = [1, 5/4]`, `B = 15/8`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.112`). -/
theorem etaEnclosure208_lo_S1_j4 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS207 (stripT208 4) (cpowExpBox208_fst_bounds_S1 (stripT208 4))
      ((15 / 8 : ℚ) / 4) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS207, stripT208,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S1`, strip `j = 5`, `T = [5/4, 3/2]`, `B = 2`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.141`). -/
theorem etaEnclosure208_lo_S1_j5 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS207 (stripT208 5) (cpowExpBox208_fst_bounds_S1 (stripT208 5))
      ((2 : ℚ) / 4) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS207, stripT208,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S1`, strip `j = 6`, `T = [3/2, 7/4]`, `B = 9/4`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.106`). -/
theorem etaEnclosure208_lo_S1_j6 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS207 (stripT208 6) (cpowExpBox208_fst_bounds_S1 (stripT208 6))
      ((9 / 4 : ℚ) / 4) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS207, stripT208,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S1`, strip `j = 7`, `T = [7/4, 2]`, `B = 19/8`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.101`). -/
theorem etaEnclosure208_lo_S1_j7 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS207 (stripT208 7) (cpowExpBox208_fst_bounds_S1 (stripT208 7))
      ((19 / 8 : ℚ) / 4) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS207, stripT208,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S2`, strip `j = -3`, `T = [-3/2, -1]`, `B = 17/8`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.240`). -/
theorem etaEnclosure208_lo_S2_jm3 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS208hi (stripT207 (-3)) (cpowExpBox208_fst_bounds_S2 (stripT207 (-3)))
      (4 * (17 / 8 : ℚ) / 25) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS208hi, stripT207,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S2`, strip `j = -2`, `T = [-1, -1/2]`, `B = 15/8`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.192`). -/
theorem etaEnclosure208_lo_S2_jm2 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS208hi (stripT207 (-2)) (cpowExpBox208_fst_bounds_S2 (stripT207 (-2)))
      (4 * (15 / 8 : ℚ) / 25) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS208hi, stripT207,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S2`, strip `j = -1`, `T = [-1/2, 0]`, `B = 13/8`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.263`). -/
theorem etaEnclosure208_lo_S2_jm1 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS208hi (stripT207 (-1)) (cpowExpBox208_fst_bounds_S2 (stripT207 (-1)))
      (4 * (13 / 8 : ℚ) / 25) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS208hi, stripT207,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S2`, strip `j = 0`, `T = [0, 1/2]`, `B = 13/8`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.263`). -/
theorem etaEnclosure208_lo_S2_j0 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS208hi (stripT207 0) (cpowExpBox208_fst_bounds_S2 (stripT207 0))
      (4 * (13 / 8 : ℚ) / 25) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS208hi, stripT207,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S2`, strip `j = 1`, `T = [1/2, 1]`, `B = 15/8`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.192`). -/
theorem etaEnclosure208_lo_S2_j1 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS208hi (stripT207 1) (cpowExpBox208_fst_bounds_S2 (stripT207 1))
      (4 * (15 / 8 : ℚ) / 25) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS208hi, stripT207,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S2`, strip `j = 2`, `T = [1, 3/2]`, `B = 17/8`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.240`). -/
theorem etaEnclosure208_lo_S2_j2 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS208hi (stripT207 2) (cpowExpBox208_fst_bounds_S2 (stripT207 2))
      (4 * (17 / 8 : ℚ) / 25) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS208hi, stripT207,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

set_option maxHeartbeats 8000000 in
/-- **Certificate for `S2`, strip `j = 3`, `T = [3/2, 2]`, `B = 5/2`:**
lower endpoint `≥ 1/20` (numerically `≈ 0.239`). -/
theorem etaEnclosure208_lo_S2_j3 : (1 / 20 : ℚ) ≤
    (etaEnclosure208 boxS208hi (stripT207 3) (cpowExpBox208_fst_bounds_S2 (stripT207 3))
      (4 * (5 / 2 : ℚ) / 25) (by norm_num)).1.lo := by
  norm_num (config := { maxSteps := 1000000 }) [etaEnclosure208, etaPartialReal208,
    etaPairBox208, cpowBox208, cpowPair208, cpowExpBox208, cpowBox205, boxS208hi, stripT207,
    logI207, logGrid16I207, tailBall208, RatInterval.sumRange206, RatInterval.expAll207,
    RatInterval.expGrid16_207, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
    RatInterval.pow, RatInterval.cosRatLip, RatInterval.cosTaylorRat, RatInterval.cosRem,
    RatInterval.sinRatLip, RatInterval.sinTaylorRat, RatInterval.sinRem, RatInterval.mid,
    RatInterval.radius, RatInterval.add, RatInterval.sub, RatInterval.neg, RatInterval.mul,
    RatInterval.point, RatInterval.one]

/-! ## Assembly: the full rectangle `[1, 3/2] × [-2, 2]` -/

/-- **Tier A: lower bound on the full middle rectangle.** For every complex
`s` with `1 ≤ Re s ≤ 3/2` and `|Im s| ≤ 2`, `‖η(s)‖ ≥ 1/20`. The rectangle is
tiled by the lower `σ`-strip `[1, 5/4]` with sixteen width-`1/4` `t`-strips
and the upper `σ`-strip `[5/4, 3/2]` with eight width-`1/2` `t`-strips; each
box is closed by its `etaEnclosure208_lo_S*_j*` certificate, the per-strip
rational norm bound `B`, and `eta_lower208_S1`/`eta_lower208_S2`. -/
theorem eta_lower_middle_upper208 :
    ∀ s : ℂ, (1 : ℝ) ≤ s.re → s.re ≤ 3 / 2 → |s.im| ≤ 2 →
      (1 / 20 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 him
  obtain ⟨himlo, himhi⟩ := abs_le.mp him
  rcases le_or_gt s.re (5 / 4 : ℝ) with hσle | hσgt
  · -- Lower σ-strip `[1, 5/4]`, width-1/4 t-strips.
    rcases le_or_gt s.im (-(7 / 4) : ℝ) with hA | hA
    · exact eta_lower208_S1 (stripT208 (-8)) (19 / 8 : ℚ) (by norm_num)
        etaEnclosure208_lo_S1_jm8 s hσ1 hσle
        (stripT208_mem (by push_cast; linarith) (by push_cast; linarith))
        (norm_le208_S1 2 ((19 / 8 : ℚ) : ℝ) hσ1 hσle
          (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
    · rcases le_or_gt s.im (-(3 / 2) : ℝ) with hB | hB
      · exact eta_lower208_S1 (stripT208 (-7)) (9 / 4 : ℚ) (by norm_num)
          etaEnclosure208_lo_S1_jm7 s hσ1 hσle
          (stripT208_mem (by push_cast; linarith) (by push_cast; linarith))
          (norm_le208_S1 (7 / 4) ((9 / 4 : ℚ) : ℝ) hσ1 hσle
            (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
      · rcases le_or_gt s.im (-(5 / 4) : ℝ) with hC | hC
        · exact eta_lower208_S1 (stripT208 (-6)) (2 : ℚ) (by norm_num)
            etaEnclosure208_lo_S1_jm6 s hσ1 hσle
            (stripT208_mem (by push_cast; linarith) (by push_cast; linarith))
            (norm_le208_S1 (3 / 2) ((2 : ℚ) : ℝ) hσ1 hσle
              (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
        · rcases le_or_gt s.im (-1 : ℝ) with hD | hD
          · exact eta_lower208_S1 (stripT208 (-5)) (15 / 8 : ℚ) (by norm_num)
              etaEnclosure208_lo_S1_jm5 s hσ1 hσle
              (stripT208_mem (by push_cast; linarith) (by push_cast; linarith))
              (norm_le208_S1 (5 / 4) ((15 / 8 : ℚ) : ℝ) hσ1 hσle
                (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
          · rcases le_or_gt s.im (-(3 / 4) : ℝ) with hE | hE
            · exact eta_lower208_S1 (stripT208 (-4)) (13 / 8 : ℚ) (by norm_num)
                etaEnclosure208_lo_S1_jm4 s hσ1 hσle
                (stripT208_mem (by push_cast; linarith) (by push_cast; linarith))
                (norm_le208_S1 1 ((13 / 8 : ℚ) : ℝ) hσ1 hσle
                  (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
            · rcases le_or_gt s.im (-(1 / 2) : ℝ) with hF | hF
              · exact eta_lower208_S1 (stripT208 (-3)) (3 / 2 : ℚ) (by norm_num)
                  etaEnclosure208_lo_S1_jm3 s hσ1 hσle
                  (stripT208_mem (by push_cast; linarith) (by push_cast; linarith))
                  (norm_le208_S1 (3 / 4) ((3 / 2 : ℚ) : ℝ) hσ1 hσle
                    (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
              · rcases le_or_gt s.im (-(1 / 4) : ℝ) with hG | hG
                · exact eta_lower208_S1 (stripT208 (-2)) (11 / 8 : ℚ) (by norm_num)
                    etaEnclosure208_lo_S1_jm2 s hσ1 hσle
                    (stripT208_mem (by push_cast; linarith) (by push_cast; linarith))
                    (norm_le208_S1 (1 / 2) ((11 / 8 : ℚ) : ℝ) hσ1 hσle
                      (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
                · rcases le_or_gt s.im (0 : ℝ) with hH | hH
                  · exact eta_lower208_S1 (stripT208 (-1)) (11 / 8 : ℚ) (by norm_num)
                      etaEnclosure208_lo_S1_jm1 s hσ1 hσle
                      (stripT208_mem (by push_cast; linarith) (by push_cast; linarith))
                      (norm_le208_S1 (1 / 4) ((11 / 8 : ℚ) : ℝ) hσ1 hσle
                        (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
                  · rcases le_or_gt s.im (1 / 4 : ℝ) with hI | hI
                    · exact eta_lower208_S1 (stripT208 0) (11 / 8 : ℚ) (by norm_num)
                        etaEnclosure208_lo_S1_j0 s hσ1 hσle
                        (stripT208_mem (by push_cast; linarith) (by push_cast; linarith))
                        (norm_le208_S1 (1 / 4) ((11 / 8 : ℚ) : ℝ) hσ1 hσle
                          (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
                    · rcases le_or_gt s.im (1 / 2 : ℝ) with hJ | hJ
                      · exact eta_lower208_S1 (stripT208 1) (11 / 8 : ℚ) (by norm_num)
                          etaEnclosure208_lo_S1_j1 s hσ1 hσle
                          (stripT208_mem (by push_cast; linarith) (by push_cast; linarith))
                          (norm_le208_S1 (1 / 2) ((11 / 8 : ℚ) : ℝ) hσ1 hσle
                            (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
                      · rcases le_or_gt s.im (3 / 4 : ℝ) with hK | hK
                        · exact eta_lower208_S1 (stripT208 2) (3 / 2 : ℚ) (by norm_num)
                            etaEnclosure208_lo_S1_j2 s hσ1 hσle
                            (stripT208_mem (by push_cast; linarith) (by push_cast; linarith))
                            (norm_le208_S1 (3 / 4) ((3 / 2 : ℚ) : ℝ) hσ1 hσle
                              (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
                        · rcases le_or_gt s.im (1 : ℝ) with hL | hL
                          · exact eta_lower208_S1 (stripT208 3) (13 / 8 : ℚ) (by norm_num)
                              etaEnclosure208_lo_S1_j3 s hσ1 hσle
                              (stripT208_mem (by push_cast; linarith) (by push_cast; linarith))
                              (norm_le208_S1 1 ((13 / 8 : ℚ) : ℝ) hσ1 hσle
                                (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
                          · rcases le_or_gt s.im (5 / 4 : ℝ) with hM | hM
                            · exact eta_lower208_S1 (stripT208 4) (15 / 8 : ℚ) (by norm_num)
                                etaEnclosure208_lo_S1_j4 s hσ1 hσle
                                (stripT208_mem (by push_cast; linarith) (by push_cast; linarith))
                                (norm_le208_S1 (5 / 4) ((15 / 8 : ℚ) : ℝ) hσ1 hσle
                                  (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
                            · rcases le_or_gt s.im (3 / 2 : ℝ) with hN | hN
                              · exact eta_lower208_S1 (stripT208 5) (2 : ℚ) (by norm_num)
                                  etaEnclosure208_lo_S1_j5 s hσ1 hσle
                                  (stripT208_mem (by push_cast; linarith) (by push_cast; linarith))
                                  (norm_le208_S1 (3 / 2) ((2 : ℚ) : ℝ) hσ1 hσle
                                    (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
                              · rcases le_or_gt s.im (7 / 4 : ℝ) with hO | hO
                                · exact eta_lower208_S1 (stripT208 6) (9 / 4 : ℚ) (by norm_num)
                                    etaEnclosure208_lo_S1_j6 s hσ1 hσle
                                    (stripT208_mem (by push_cast; linarith) (by push_cast; linarith))
                                    (norm_le208_S1 (7 / 4) ((9 / 4 : ℚ) : ℝ) hσ1 hσle
                                      (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
                                · exact eta_lower208_S1 (stripT208 7) (19 / 8 : ℚ) (by norm_num)
                                    etaEnclosure208_lo_S1_j7 s hσ1 hσle
                                    (stripT208_mem (by push_cast; linarith) (by push_cast; linarith))
                                    (norm_le208_S1 2 ((19 / 8 : ℚ) : ℝ) hσ1 hσle
                                      (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
  · -- Upper σ-strip `[5/4, 3/2]`, width-1/2 t-strips.
    rcases le_or_gt s.im (-(3 / 2) : ℝ) with hA | hA
    · exact eta_lower208_S2 (stripT207 (-4)) (5 / 2 : ℚ) (by norm_num)
        etaEnclosure208_lo_S2_jm4 s (by linarith) hσ2
        (stripT207_mem (by push_cast; linarith) (by push_cast; linarith))
        (norm_le208_S2 2 ((5 / 2 : ℚ) : ℝ) (by linarith) hσ2
          (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
    · rcases le_or_gt s.im (-1 : ℝ) with hB | hB
      · exact eta_lower208_S2 (stripT207 (-3)) (17 / 8 : ℚ) (by norm_num)
          etaEnclosure208_lo_S2_jm3 s (by linarith) hσ2
          (stripT207_mem (by push_cast; linarith) (by push_cast; linarith))
          (norm_le208_S2 (3 / 2) ((17 / 8 : ℚ) : ℝ) (by linarith) hσ2
            (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
      · rcases le_or_gt s.im (-(1 / 2) : ℝ) with hC | hC
        · exact eta_lower208_S2 (stripT207 (-2)) (15 / 8 : ℚ) (by norm_num)
            etaEnclosure208_lo_S2_jm2 s (by linarith) hσ2
            (stripT207_mem (by push_cast; linarith) (by push_cast; linarith))
            (norm_le208_S2 1 ((15 / 8 : ℚ) : ℝ) (by linarith) hσ2
              (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
        · rcases le_or_gt s.im (0 : ℝ) with hD | hD
          · exact eta_lower208_S2 (stripT207 (-1)) (13 / 8 : ℚ) (by norm_num)
              etaEnclosure208_lo_S2_jm1 s (by linarith) hσ2
              (stripT207_mem (by push_cast; linarith) (by push_cast; linarith))
              (norm_le208_S2 (1 / 2) ((13 / 8 : ℚ) : ℝ) (by linarith) hσ2
                (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
          · rcases le_or_gt s.im (1 / 2 : ℝ) with hE | hE
            · exact eta_lower208_S2 (stripT207 0) (13 / 8 : ℚ) (by norm_num)
                etaEnclosure208_lo_S2_j0 s (by linarith) hσ2
                (stripT207_mem (by push_cast; linarith) (by push_cast; linarith))
                (norm_le208_S2 (1 / 2) ((13 / 8 : ℚ) : ℝ) (by linarith) hσ2
                  (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
            · rcases le_or_gt s.im (1 : ℝ) with hF | hF
              · exact eta_lower208_S2 (stripT207 1) (15 / 8 : ℚ) (by norm_num)
                  etaEnclosure208_lo_S2_j1 s (by linarith) hσ2
                  (stripT207_mem (by push_cast; linarith) (by push_cast; linarith))
                  (norm_le208_S2 1 ((15 / 8 : ℚ) : ℝ) (by linarith) hσ2
                    (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
              · rcases le_or_gt s.im (3 / 2 : ℝ) with hG | hG
                · exact eta_lower208_S2 (stripT207 2) (17 / 8 : ℚ) (by norm_num)
                    etaEnclosure208_lo_S2_j2 s (by linarith) hσ2
                    (stripT207_mem (by push_cast; linarith) (by push_cast; linarith))
                    (norm_le208_S2 (3 / 2) ((17 / 8 : ℚ) : ℝ) (by linarith) hσ2
                      (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
                · exact eta_lower208_S2 (stripT207 3) (5 / 2 : ℚ) (by norm_num)
                    etaEnclosure208_lo_S2_j3 s (by linarith) hσ2
                    (stripT207_mem (by push_cast; linarith) (by push_cast; linarith))
                    (norm_le208_S2 2 ((5 / 2 : ℚ) : ℝ) (by linarith) hσ2
                      (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))

end

end ProofGen.Erdos479
