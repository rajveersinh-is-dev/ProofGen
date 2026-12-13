module

public import ProofGen.Erdos479.Phase153MiddleStrip
public import ProofGen.Erdos479.Phase201CompactStrip
public import ProofGen.Erdos479.Phase202IntervalProbe

/-!
# Erdős Problem 479: Phase 203 — eta lower bounds and the compact-strip reduction

## Target and outcome (tier C on the strip, reduction complete)

The target is a lower bound `‖η(s)‖ ≥ c > 0` for `|Im s| ≤ 2`, `1/2 ≤ Re s` (away
from `s = 1`), hence `‖ζ(s)‖ = ‖η(s)‖/‖1 - 2^(1-s)‖` bounded below on the compact
strip minus a ball around `1`, hence `ζ ≠ 0` on the compact strip.

**The strip lower bound is not proved here.** It is equivalent to zero-freeness
of `ζ` on the compact strip `|Im s| ≤ 2`, `1/2 ≤ Re s ≤ 2` (the zeros of `η` in
that strip are exactly those of `ζ`: the further zeros of `η` are
`1 + 2πik/log 2`, of height `≥ 2π/log 2 ≈ 9.06 > 2`), and that zero-freeness is
a numerical fact (the first zero is at height `≈ 14.13`) which no soft estimate
can prove: `ζ` has no lower bound in the critical strip other than the ones
equivalent to zero-freeness, and Mathlib has no validated interval arithmetic
(Phase 202 inventory) to run the rigorous computation.

What is proved:

* `EtaLowerBound203` is stated as the exact remaining hypothesis (a `Prop`).
* `compactStripZeroFree203_of_etaLower`: `EtaLowerBound203` implies Phase 201's
  `CompactStripZeroFree201`; no numerics are involved, because `η` and `ζ`
  vanish together on the strip (`ε(s) = 1 - 2^(1-s)` is nonzero there except at
  `s = 1`, where `ζ(1) ≠ 0`).
* `exists_norm_riemannZeta_ge203_of_etaLower`: conditional quantitative lower
  bound for `ζ` on `{|Im| ≤ 2, Re ≥ 1/2, ‖s - 1‖ ≥ 1/4}`, using Phase 202's
  `norm_one_sub_two_cpow_ge202` (denominator `≥ 1/100`) and
  `‖1 - 2^(1-s)‖ ≤ 3`.
* `compactStripZeroFree_phase_re_ge_half203`: the requested compact-strip
  zero-freeness, conditional on `EtaLowerBound203`.
* Pairing of the eta series: `etaPartial_two_mul203` (the even partial sums
  pair up as `∑_{k<K} [(2k+1)^{-s} - (2k+2)^{-s}]`), `summable_etaPair203` and
  `dirichletEta_eq_tsum_etaPair203`
  (`η(s) = ∑' k, [(2k+1)^{-s} - (2k+2)^{-s}]` for `Re s > 0`).
* Unconditional lower bounds: `norm_dirichletEta_ge203`
  (`‖η(s)‖ ≥ 1/2` for `Re s ≥ 2`, `‖s‖ ≤ 3`), `norm_riemannZeta_ge203`
  (`‖ζ(s)‖ ≥ 1/3` there), and on the real segment
  `norm_dirichletEta_ofReal_ge203`: for real `x ≥ 1/2`,
  `‖η(x)‖ ≥ 1 - 2^{-x} > 0` (alternating-series test). The key sum estimate is
  `sum_odd_sq_le203` (`∑ (2k+3)^{-2} ≤ 1/4`, telescoping
  `(2k+3)^{-2} ≤ ((2k+2)(2k+4))^{-1}`).

The unconditional lower bound on the complex strip is on `Re s ≥ 2` (the
compact strip has `Re s ≤ 2`, so this is the right edge of the strip): on
`1/2 ≤ Re s ≤ 1` the bound is exactly the open numerical problem. The real
segment `[1/2, 2]` is also covered.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset
open scoped Topology

noncomputable section

/-! ## 1. The remaining hypothesis -/

/-- The eta lower bound on the compact strip `|Im s| ≤ 2`, `Re s ≥ 1/2`, away
from `s = 1`. **Not proved** in this file: it is equivalent to zero-freeness
of `ζ` on the compact strip (see `compactStripZeroFree203_of_etaLower`), which
is numerically true but requires validated numerics. -/
def EtaLowerBound203 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, |s.im| ≤ 2 → 1 / 2 ≤ s.re → s ≠ 1 → c ≤ ‖dirichletEta s‖

/-! ## 2. Pairing the eta series -/

/-- The `k`-th paired eta term `(2k+1)^{-s} - (2k+2)^{-s}`; consecutive pairs of
the alternating series have the same sign in the real case and decay like
`|s|·(2k+1)^{-Re s - 1}` in general. -/
def etaPair203 (s : ℂ) (k : ℕ) : ℂ :=
  (((2 * k + 1 : ℕ)) : ℂ) ^ (-s) - (((2 * k + 2 : ℕ)) : ℂ) ^ (-s)

/-- One-step recursion for the eta partial sums. -/
theorem etaPartial_succ203 (s : ℂ) (N : ℕ) :
    etaPartial s (N + 1) = etaPartial s N + (-1 : ℂ) ^ N * (((N + 1 : ℕ)) : ℂ) ^ (-s) := by
  unfold etaPartial
  rw [Finset.sum_range_succ]

/-- **Even partial sums pair up:**
`η_{2K}(s) = ∑_{k<K} [(2k+1)^{-s} - (2k+2)^{-s}]`. -/
theorem etaPartial_two_mul203 (s : ℂ) (K : ℕ) :
    etaPartial s (2 * K) = ∑ k ∈ Finset.range K, etaPair203 s k := by
  induction K with
  | zero => simp [etaPartial]
  | succ K ih =>
    have h2 : 2 * (K + 1) = 2 * K + 1 + 1 := by ring_nf
    rw [h2, etaPartial_succ203, etaPartial_succ203, ih, Finset.sum_range_succ, etaPair203]
    have he : (-1 : ℂ) ^ (2 * K) = 1 := Even.neg_one_pow (even_two_mul K)
    have ho : (-1 : ℂ) ^ (2 * K + 1) = -1 := Odd.neg_one_pow (odd_two_mul_add_one K)
    rw [he, ho]
    push_cast
    ring_nf

/-- `2 * K → ∞`. -/
theorem tendsto_two_mul_atTop203 : Tendsto (fun K : ℕ => 2 * K) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩

/-- `k`-th paired term as minus a consecutive difference. -/
theorem etaPair203_eq_neg (s : ℂ) (k : ℕ) :
    etaPair203 s k = -((((2 * k + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((2 * k + 1 : ℕ)) : ℂ) ^ (-s)) := by
  rw [etaPair203]
  have e : ((2 * k + 2 : ℕ)) = (2 * k + 1 + 1) := by omega
  rw [e]
  ring_nf

/-- The paired eta series is summable for `Re s > 0`. -/
theorem summable_etaPair203 {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ => etaPair203 s k) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have hg : Summable (fun k : ℕ => ‖s‖ * ((k : ℝ) + 1) ^ (-s.re - 1)) := by
    have h2 : Summable (fun k : ℕ => (k : ℝ) ^ (-s.re - 1)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have h1 : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-s.re - 1)) := by
      have := (summable_nat_add_iff 1).mpr h2
      simpa using this
    exact h1.mul_left ‖s‖
  refine hg.of_norm_bounded fun k => ?_
  have hstep : (((2 * k + 1 : ℕ)) : ℝ) ^ (-s.re - 1) ≤ ((k : ℝ) + 1) ^ (-s.re - 1) := by
    have hk1 : (((k + 1 : ℕ)) : ℝ) ≤ (((2 * k + 1 : ℕ)) : ℝ) := by
      exact_mod_cast (by omega : k + 1 ≤ 2 * k + 1)
    have e : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring_nf
    rw [← e]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hk1 (by linarith)
  calc ‖etaPair203 s k‖
      = ‖(((2 * k + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((2 * k + 1 : ℕ)) : ℂ) ^ (-s)‖ := by
        rw [etaPair203_eq_neg, norm_neg]
    _ ≤ ‖s‖ * (((2 * k + 1 : ℕ)) : ℝ) ^ (-s.re - 1) := norm_eta_term_sub_le hs0 hs.le (2 * k)
    _ ≤ ‖s‖ * ((k : ℝ) + 1) ^ (-s.re - 1) :=
        mul_le_mul_of_nonneg_left hstep (norm_nonneg s)

/-- **Paired form of `η`:** `η(s) = ∑' k, [(2k+1)^{-s} - (2k+2)^{-s}]` for `Re s > 0`. -/
theorem dirichletEta_eq_tsum_etaPair203 {s : ℂ} (hs : 0 < s.re) :
    dirichletEta s = ∑' k : ℕ, etaPair203 s k := by
  have hsumm := summable_etaPair203 hs
  have h1 : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, etaPair203 s k) atTop
      (𝓝 (∑' k : ℕ, etaPair203 s k)) := hsumm.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, etaPair203 s k) atTop
      (𝓝 (dirichletEta s)) := by
    have h := (tendsto_etaPartial hs).comp tendsto_two_mul_atTop203
    refine Tendsto.congr (fun K => ?_) h
    show etaPartial s (2 * K) = ∑ k ∈ Finset.range K, etaPair203 s k
    exact etaPartial_two_mul203 s K
  exact (tendsto_nhds_unique h1 h2).symm

/-- The first paired term is `1 - 2^{-s}`, whose norm is at least `3/4` for
`Re s ≥ 2`. -/
theorem norm_etaPair_zero_ge203 {s : ℂ} (hσ : 2 ≤ s.re) :
    (3 / 4 : ℝ) ≤ ‖etaPair203 s 0‖ := by
  have hpair : etaPair203 s 0 = (1 : ℂ) - (2 : ℂ) ^ (-s) := by
    simp [etaPair203]
  have hnorm : ‖(2 : ℂ) ^ (-s)‖ = (2 : ℝ) ^ (-s.re) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    simp
  have hle : (2 : ℝ) ^ (-s.re) ≤ 1 / 4 := by
    calc (2 : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 4 := by norm_num
  have hkey : (1 : ℝ) - ‖(2 : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ) - (2 : ℂ) ^ (-s)‖ := by
    have h := abs_norm_sub_norm_le (1 : ℂ) ((2 : ℂ) ^ (-s))
    rw [norm_one] at h
    exact (le_abs_self _).trans h
  rw [hpair]
  rw [hnorm] at hkey
  linarith

/-- Norm bound for a paired term: for `Re s ≥ 2` and `‖s‖ ≤ 2k+1`,
`‖(2k+1)^{-s} - (2k+2)^{-s}‖ ≤ (2k+1)^{-2}`. -/
theorem norm_etaPair203_le {s : ℂ} (hs0 : s ≠ 0) (hσ : 2 ≤ s.re) {k : ℕ}
    (hsk : ‖s‖ ≤ 2 * k + 1) :
    ‖etaPair203 s k‖ ≤ (((2 * k + 1 : ℕ)) : ℝ) ^ (-2 : ℝ) := by
  have hbase : (1 : ℝ) ≤ (((2 * k + 1 : ℕ)) : ℝ) := by
    exact_mod_cast Nat.le_add_left 1 (2 * k)
  have hpos : (0 : ℝ) < (((2 * k + 1 : ℕ)) : ℝ) := by linarith
  have hdiff : etaPair203 s k
      = -((((2 * k + 1 + 1 : ℕ)) : ℂ) ^ (-s) - (((2 * k + 1 : ℕ)) : ℂ) ^ (-s)) := by
    rw [etaPair203]
    have e : ((2 * k + 2 : ℕ)) = (2 * k + 1 + 1) := by omega
    rw [e]
    ring_nf
  rw [hdiff, norm_neg]
  refine (norm_eta_term_sub_le hs0 (by linarith) (2 * k)).trans ?_
  have hsk' : ‖s‖ ≤ (((2 * k + 1 : ℕ)) : ℝ) := by
    have e : (((2 * k + 1 : ℕ)) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring_nf
    rw [e]
    exact hsk
  have hmul : ‖s‖ * (((2 * k + 1 : ℕ)) : ℝ) ^ (-s.re - 1)
      ≤ (((2 * k + 1 : ℕ)) : ℝ) * (((2 * k + 1 : ℕ)) : ℝ) ^ (-s.re - 1) :=
    mul_le_mul_of_nonneg_right hsk' (Real.rpow_nonneg hpos.le _)
  refine hmul.trans ?_
  have hcollapse : (((2 * k + 1 : ℕ)) : ℝ) * (((2 * k + 1 : ℕ)) : ℝ) ^ (-s.re - 1)
      = (((2 * k + 1 : ℕ)) : ℝ) ^ (-s.re) := by
    have h := Real.rpow_add hpos (1 : ℝ) (-s.re - 1)
    rw [show (1 : ℝ) + (-s.re - 1) = -s.re by ring_nf, Real.rpow_one] at h
    exact h.symm
  rw [hcollapse]
  exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith)

/-- Telescoping bound for odd squares: `∑_{k<K} (2k+3)^{-2} ≤ 1/4`. -/
theorem sum_odd_sq_le203 (K : ℕ) :
    ∑ k ∈ Finset.range K, (((2 * k + 3 : ℕ)) : ℝ) ^ (-2 : ℝ) ≤ 1 / 4 := by
  have htel : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, ((2 * k + 2 : ℝ)⁻¹ - (2 * k + 4 : ℝ)⁻¹)
        = (2 : ℝ)⁻¹ - (2 * K + 2 : ℝ)⁻¹ := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring_nf
  have hterm : ∀ k ∈ Finset.range K,
      (((2 * k + 3 : ℕ)) : ℝ) ^ (-2 : ℝ)
        ≤ (1 / 2) * ((2 * k + 2 : ℝ)⁻¹ - (2 * k + 4 : ℝ)⁻¹) := by
    intro k _
    have hx : (0 : ℝ) < ((2 * k + 3 : ℕ) : ℝ) := by positivity
    have h1 : (((2 * k + 3 : ℕ)) : ℝ) ^ (-2 : ℝ) = ((((2 * k + 3 : ℕ)) : ℝ) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
        Real.rpow_natCast]
    have h2 : (1 / 2) * ((2 * k + 2 : ℝ)⁻¹ - (2 * k + 4 : ℝ)⁻¹)
        = ((2 * k + 2 : ℝ) * (2 * k + 4 : ℝ))⁻¹ := by
      field_simp
      ring_nf
    rw [h1, h2]
    have hpos' : (0 : ℝ) < (2 * k + 2 : ℝ) * (2 * k + 4 : ℝ) := by positivity
    rw [inv_le_inv₀ (by positivity : (0 : ℝ) < (((2 * k + 3 : ℕ)) : ℝ) ^ 2) hpos']
    push_cast
    nlinarith
  calc ∑ k ∈ Finset.range K, (((2 * k + 3 : ℕ)) : ℝ) ^ (-2 : ℝ)
      ≤ ∑ k ∈ Finset.range K, (1 / 2) * ((2 * k + 2 : ℝ)⁻¹ - (2 * k + 4 : ℝ)⁻¹) :=
        Finset.sum_le_sum hterm
    _ = (1 / 2) * ∑ k ∈ Finset.range K, ((2 * k + 2 : ℝ)⁻¹ - (2 * k + 4 : ℝ)⁻¹) := by
        rw [Finset.mul_sum]
    _ = (1 / 2) * ((2 : ℝ)⁻¹ - (2 * K + 2 : ℝ)⁻¹) := by rw [htel]
    _ ≤ 1 / 4 := by
        have hK : (0 : ℝ) ≤ (2 * K + 2 : ℝ)⁻¹ := by positivity
        nlinarith

/-! ## 3. Unconditional lower bounds on the right edge of the strip -/

/-- **Even partial sums are bounded below by `1/2`** for `Re s ≥ 2`,
`‖s‖ ≤ 3` and `K ≥ 1`. -/
theorem norm_etaPartial_two_mul_ge203 {s : ℂ} (hσ : 2 ≤ s.re) (hsk : ‖s‖ ≤ 3)
    {K : ℕ} (hK : 1 ≤ K) : (1 / 2 : ℝ) ≤ ‖etaPartial s (2 * K)‖ := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hσ
    simp at hσ
    linarith
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [etaPartial_two_mul203, Finset.sum_range_succ']
  have h0 : (3 / 4 : ℝ) ≤ ‖etaPair203 s 0‖ := norm_etaPair_zero_ge203 hσ
  have htail : ‖∑ k ∈ Finset.range K', etaPair203 s (k + 1)‖ ≤ 1 / 4 := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => ?_).trans (sum_odd_sq_le203 K')
    have hk : (((2 * (k + 1) + 1 : ℕ)) : ℝ) = (((2 * k + 3 : ℕ)) : ℝ) := by
      push_cast
      ring_nf
    have h1 : ‖etaPair203 s (k + 1)‖ ≤ (((2 * (k + 1) + 1 : ℕ)) : ℝ) ^ (-2 : ℝ) := by
      refine norm_etaPair203_le hs0 hσ ?_
      refine hsk.trans ?_
      exact_mod_cast (by omega : 3 ≤ 2 * (k + 1) + 1)
    rwa [hk] at h1
  have hnorm : (1 / 2 : ℝ) ≤ ‖etaPair203 s 0 + ∑ k ∈ Finset.range K', etaPair203 s (k + 1)‖ := by
    have h := (le_abs_self (‖etaPair203 s 0‖ - ‖-(∑ k ∈ Finset.range K', etaPair203 s (k + 1))‖)).trans
      (abs_norm_sub_norm_le (etaPair203 s 0) (-(∑ k ∈ Finset.range K', etaPair203 s (k + 1))))
    rw [norm_neg, sub_neg_eq_add] at h
    linarith
  simpa [add_comm] using hnorm

/-- **Unconditional eta lower bound:** for `Re s ≥ 2` and `‖s‖ ≤ 3`,
`‖η(s)‖ ≥ 1/2`. (On the compact strip `|Im s| ≤ 2`, `Re s ≤ 2` this is the
right edge `Re s = 2`.) -/
theorem norm_dirichletEta_ge203 {s : ℂ} (hσ : 2 ≤ s.re) (hsk : ‖s‖ ≤ 3) :
    (1 / 2 : ℝ) ≤ ‖dirichletEta s‖ := by
  have hσ0 : 0 < s.re := by linarith
  have htend : Tendsto (fun K : ℕ => ‖etaPartial s (2 * K)‖) atTop (𝓝 ‖dirichletEta s‖) :=
    ((continuous_norm.tendsto _).comp (tendsto_etaPartial hσ0)).comp tendsto_two_mul_atTop203
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (eventually_atTop.mpr ⟨1, fun K hK => norm_etaPartial_two_mul_ge203 hσ hsk hK⟩)

/-- **Unconditional zeta lower bound:** for `Re s ≥ 2` and `‖s‖ ≤ 3`,
`‖ζ(s)‖ ≥ 1/3`. -/
theorem norm_riemannZeta_ge203 {s : ℂ} (hσ : 2 ≤ s.re) (hsk : ‖s‖ ≤ 3) :
    (1 / 3 : ℝ) ≤ ‖riemannZeta s‖ := by
  have hne : s ≠ 1 := by
    intro h
    rw [h] at hσ
    simp at hσ
  have hη : (1 / 2 : ℝ) ≤ ‖dirichletEta s‖ := norm_dirichletEta_ge203 hσ hsk
  have hId : dirichletEta s = ((1 : ℂ) - (2 : ℂ) ^ (1 - s)) * riemannZeta s :=
    dirichletEta_eq (by linarith) hne
  rw [hId, norm_mul] at hη
  have hden : ‖(1 : ℂ) - (2 : ℂ) ^ (1 - s)‖ ≤ 3 / 2 := by
    have h1 : ‖(2 : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - s.re) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
      simp
    calc ‖(1 : ℂ) - (2 : ℂ) ^ (1 - s)‖ ≤ ‖(1 : ℂ)‖ + ‖(2 : ℂ) ^ (1 - s)‖ := norm_sub_le _ _
      _ = 1 + (2 : ℝ) ^ (1 - s.re) := by rw [h1, norm_one]
      _ ≤ 1 + 1 / 2 := by
          gcongr
          calc (2 : ℝ) ^ (1 - s.re) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 1 / 2 := by norm_num
      _ = 3 / 2 := by norm_num
  have hdenpos : 0 < ‖(1 : ℂ) - (2 : ℂ) ^ (1 - s)‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    rw [h, norm_zero, zero_mul] at hη
    linarith
  calc (1 / 3 : ℝ) = (1 / 2) / (3 / 2) := by norm_num
    _ ≤ (1 / 2) / ‖(1 : ℂ) - (2 : ℂ) ^ (1 - s)‖ := by
        gcongr
    _ ≤ ‖riemannZeta s‖ := by
        rw [div_le_iff₀ hdenpos]
        have hmul : (1 / 2 : ℝ) ≤ ‖riemannZeta s‖ * ‖(1 : ℂ) - (2 : ℂ) ^ (1 - s)‖ := by
          rw [mul_comm]
          exact hη
        exact hmul

/-! ## 4. The real segment: alternating-series lower bound -/

/-- For real `x`, the eta partial sums are the real alternating sums. -/
theorem etaPartial_ofReal203 (x : ℝ) (N : ℕ) :
    etaPartial (x : ℂ) N
      = ((∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * (((i + 1 : ℕ)) : ℝ) ^ (-x) : ℝ) : ℂ) := by
  unfold etaPartial
  have hterm : ∀ i : ℕ, (-1 : ℂ) ^ i * (((i + 1 : ℕ)) : ℂ) ^ (-(x : ℂ))
      = (((-1 : ℝ) ^ i * (((i + 1 : ℕ)) : ℝ) ^ (-x) : ℝ) : ℂ) := by
    intro i
    have h1 : (((-1 : ℝ) ^ i : ℝ) : ℂ) = (-1 : ℂ) ^ i := by
      rw [Complex.ofReal_pow]
      norm_num
    have h2 : (((((i + 1 : ℕ)) : ℝ) ^ (-x) : ℝ) : ℂ) = (((i + 1 : ℕ)) : ℂ) ^ (-(x : ℂ)) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast]
      congr 1
      push_cast
      ring_nf
    rw [Complex.ofReal_mul, h1, h2]
  refine (Finset.sum_congr rfl fun i _ => hterm i).trans ?_
  rw [← Complex.ofReal_sum]

/-- **Eta lower bound on the real segment:** for real `x ≥ 1/2`,
`‖η(x)‖ ≥ 1 - 2^{-x} > 0`, by the alternating-series test
(`Antitone.alternating_series_le_tendsto` at the first even partial sum). -/
theorem norm_dirichletEta_ofReal_ge203 {x : ℝ} (hx : 1 / 2 ≤ x) :
    (1 - 2 ^ (-x) : ℝ) ≤ ‖dirichletEta (x : ℂ)‖ := by
  have hx0 : 0 < x := by linarith
  have hanti : Antitone fun i : ℕ => (((i + 1 : ℕ)) : ℝ) ^ (-x) := by
    intro i j hij
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1) (by linarith)
  have hzero : Tendsto (fun i : ℕ => (((i + 1 : ℕ)) : ℝ) ^ (-x)) atTop (𝓝 0) := by
    have hcast : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
    have hshift : Tendsto (fun i : ℕ => i + 1) atTop atTop := tendsto_add_atTop_nat 1
    exact (tendsto_rpow_neg_atTop hx0).comp (hcast.comp hshift)
  obtain ⟨l, hl⟩ := hanti.tendsto_alternating_series_of_tendsto_zero hzero
  have hlow : 1 - 2 ^ (-x) ≤ l := by
    have h := Antitone.alternating_series_le_tendsto (E := ℝ) hl hanti 1
    norm_num [Finset.sum_range_succ] at h
    linarith
  have hnonneg : (0 : ℝ) ≤ 1 - 2 ^ (-x) := by
    have h := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : -x ≤ 0)
    linarith
  have hl0 : 0 ≤ l := le_trans hnonneg hlow
  have hcomplex : dirichletEta (x : ℂ) = (l : ℂ) := by
    have h1 : Tendsto (fun N : ℕ => etaPartial (x : ℂ) N) atTop (𝓝 (dirichletEta (x : ℂ))) :=
      tendsto_etaPartial (by simpa using hx0)
    have h1' : Tendsto (fun N : ℕ =>
        ((∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * (((i + 1 : ℕ)) : ℝ) ^ (-x) : ℝ) : ℂ))
        atTop (𝓝 (dirichletEta (x : ℂ))) :=
      Tendsto.congr (fun N => etaPartial_ofReal203 x N) h1
    have h2 : Tendsto (fun N : ℕ =>
        ((∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * (((i + 1 : ℕ)) : ℝ) ^ (-x) : ℝ) : ℂ))
        atTop (𝓝 (l : ℂ)) := (Complex.continuous_ofReal.tendsto l).comp hl
    exact tendsto_nhds_unique h1' h2
  rw [hcomplex, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
  exact hlow

/-! ## 5. The compact-strip reduction -/

/-- **Eta lower bound implies compact-strip zero-freeness.** On the strip
`|Im s| ≤ 2`, `1/2 ≤ Re s ≤ 2`, `η` and `ζ` vanish together away from `s = 1`
(`η = (1 - 2^(1-s))ζ`), and `ζ(1) ≠ 0`. -/
theorem compactStripZeroFree203_of_etaLower (h : EtaLowerBound203) :
    CompactStripZeroFree201 := by
  obtain ⟨c, hc0, hc⟩ := h
  refine ⟨c, hc0, fun s him h1 h2 => ?_⟩
  rcases eq_or_ne s 1 with rfl | hne
  · exact riemannZeta_one_ne_zero
  · intro hz
    have hη0 : dirichletEta s = 0 := by
      rw [dirichletEta_eq (by linarith : 0 < s.re) hne, hz, mul_zero]
    have hc' := hc s him h1 hne
    rw [hη0, norm_zero] at hc'
    linarith

/-- **Conditional quantitative zeta lower bound** on the compact strip minus the
ball `‖s - 1‖ ≥ 1/4`: `‖ζ(s)‖ ≥ c/3` if `‖η(s)‖ ≥ c` there. -/
theorem exists_norm_riemannZeta_ge203_of_etaLower (h : EtaLowerBound203) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, |s.im| ≤ 2 → 1 / 2 ≤ s.re → 1 / 4 ≤ ‖s - 1‖ →
      c ≤ ‖riemannZeta s‖ := by
  obtain ⟨c, hc0, hc⟩ := h
  refine ⟨c / 3, by positivity, fun s him h1 hdist => ?_⟩
  have hne : s ≠ 1 := by
    intro hEq
    rw [hEq] at hdist
    simp at hdist
    norm_num at hdist
  have hη : c ≤ ‖dirichletEta s‖ := hc s him h1 hne
  have hId : dirichletEta s = ((1 : ℂ) - (2 : ℂ) ^ (1 - s)) * riemannZeta s :=
    dirichletEta_eq (by linarith) hne
  rw [hId, norm_mul] at hη
  have hdenpos : 0 < ‖(1 : ℂ) - (2 : ℂ) ^ (1 - s)‖ := by
    have hge := norm_one_sub_two_cpow_ge202 s him hdist
    linarith
  have hden : ‖(1 : ℂ) - (2 : ℂ) ^ (1 - s)‖ ≤ 3 := by
    have h1 : ‖(2 : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - s.re) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
      simp
    calc ‖(1 : ℂ) - (2 : ℂ) ^ (1 - s)‖ ≤ ‖(1 : ℂ)‖ + ‖(2 : ℂ) ^ (1 - s)‖ := norm_sub_le _ _
      _ = 1 + (2 : ℝ) ^ (1 - s.re) := by rw [h1, norm_one]
      _ ≤ 1 + 2 := by
          have h2 : (2 : ℝ) ^ (1 - s.re) ≤ 2 := by
            calc (2 : ℝ) ^ (1 - s.re) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 2 := by norm_num
          linarith
      _ = 3 := by norm_num
  calc c / 3 ≤ c / ‖(1 : ℂ) - (2 : ℂ) ^ (1 - s)‖ := by
        exact div_le_div_of_nonneg_left hc0.le hdenpos hden
    _ ≤ ‖riemannZeta s‖ := by
        rw [div_le_iff₀ hdenpos]
        rw [mul_comm]
        exact hη

/-- **The requested compact-strip zero-free theorem**, conditional on the eta
lower bound:
`∀ s, |Im s| ≤ 2 → 1/2 ≤ Re s → Re s ≤ 2 → ζ(s) ≠ 0`. -/
theorem compactStripZeroFree_phase_re_ge_half203 (h : EtaLowerBound203) :
    ∀ s : ℂ, |s.im| ≤ 2 → 1 / 2 ≤ s.re → s.re ≤ 2 → riemannZeta s ≠ 0 := by
  obtain ⟨m, hm, hzero⟩ := compactStripZeroFree203_of_etaLower h
  exact fun s him h1 h2 => hzero s him h1 h2

end

end ProofGen.Erdos479
