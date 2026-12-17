module

public import ProofGen.Erdos479.Phase189CanonicalProduct
public import ProofGen.Erdos479.Phase189ZeroSum

/-!
# Wall 1 layer-4 (Phase 190): lower bounds for the ζ-zero canonical product

Phase 189 supplies

* convergence of the canonical product `∏ (1 - z/ρ) exp (z/ρ)` when
  `Σ ‖ρ‖⁻¹² < ∞` (`multipliable_canonicalProduct`), and
* summability of `Σ_ρ 1/‖ρ‖²` over the nontrivial zeros of `ζ`
  (`summable_zeroSum189`) with explicit bound `zeroSumBound189`.

This file transfers those to the zero subtype `Zero190` and proves the
*loss-side* lower bounds that the Hadamard argument needs:

* one-factor estimates for `(1 + u) exp (-u)` when `‖u‖ ≤ 1/2`;
* multipliability of the ζ-zero canonical product for every `z`;
* a lower bound for the tail `∏'_{ρ ∉ s}` of the product, of size
  `exp (-(15/2) R² K)` for `‖z‖ ≤ R` and `K = zeroSumBound189`;
* a middle finite-product bound with an explicit distance factor
  `∏ ‖z - ρ‖ / ‖ρ‖`, and the combined lower bound

  `exp (-(19/2) R² K) * ∏_{‖ρ‖ ≤ 2R} ‖z - ρ‖ / ‖ρ‖ ≤ ‖∏' ρ, (1 - z/ρ) exp (z/ρ)‖`.

A *uniform* bound without the distance factor is impossible: at `z` equal
to a zero the product vanishes.  This file therefore states the honest
version with the distance factor; removing it requires a circle-avoiding
argument which is not formalised here.

Everything here is unconditional.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Filter Finset
open scoped Topology

noncomputable section

/-! ## 1. The zero index type and the zero sum -/

/-- The nontrivial zeros of `ζ` (zeros in the open critical strip) as an index type. -/
abbrev Zero190 : Type := {ρ : ℂ // NontrivialZero189 ρ}

theorem zero190_ne_zero (ρ : Zero190) : (ρ : ℂ) ≠ 0 := by
  have h : 0 < (ρ : ℂ).re := ρ.2.1
  intro h0
  rw [h0] at h
  simp at h

theorem zero190_norm_pos (ρ : Zero190) : 0 < ‖(ρ : ℂ)‖ :=
  norm_pos_iff.mpr (zero190_ne_zero ρ)

/-- `Σ_ρ 1/‖ρ‖²` is summable over the nontrivial zeros (Phase 189). -/
theorem summable_zeroInvSq190 :
    Summable fun ρ : Zero190 => 1 / ‖(ρ : ℂ)‖ ^ 2 := by
  have h : Summable fun ρ : Zero190 => zeroSummand189 (ρ : ℂ) := summable_zeroSum189
  simpa [zeroSummand189] using h

/-- The zero sum is bounded by the explicit Phase 189 constant. -/
theorem tsum_zeroInvSq190_le :
    (∑' ρ : Zero190, 1 / ‖(ρ : ℂ)‖ ^ 2) ≤ zeroSumBound189 := by
  have h : (∑' ρ : Zero190, zeroSummand189 (ρ : ℂ)) ≤ zeroSumBound189 := tsum_zeroSum189_le
  simpa [zeroSummand189] using h

/-! ## 2. One-factor estimates

For `‖u‖ ≤ 1/2` the canonical factor `(1 + u) exp (-u)` has no zero and is
bounded below in modulus by `exp (-(15/2) ‖u‖²)`.
-/

/-- Product monotonicity for nonnegative reals. -/
lemma finset_prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (h : ∀ i ∈ s, a i ≤ b i) : ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      refine mul_le_mul (h x (Finset.mem_insert_self x s))
        (ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
          (fun i hi => h i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => ha i (Finset.mem_insert_of_mem hi)) ?_
      exact (ha x (Finset.mem_insert_self x s)).trans (h x (Finset.mem_insert_self x s))

/-- If `0 ≤ t ≤ 5/8` then `log (1 - t) ≥ -3 t`. -/
lemma log_one_sub_ge {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 5 / 8) :
    -3 * t ≤ Real.log (1 - t) := by
  have h1 : 0 < 1 - t := by linarith
  have h := Real.one_sub_inv_le_log_of_pos h1
  have h2 : (1 - t)⁻¹ ≤ 3 := by
    rw [inv_le_iff_one_le_mul₀ h1]
    nlinarith
  have h3 : 1 - (1 - t)⁻¹ = -(t / (1 - t)) := by
    field_simp
    ring
  have h4 : t / (1 - t) ≤ 3 * t := by
    rw [div_le_iff₀ h1]
    nlinarith
  linarith

/-- For `‖u‖ ≤ 1/2`, the canonical factor `(1 + u) exp (-u)` is at least
`exp (-(15/2) ‖u‖²)` in modulus. -/
theorem exp_neg_fifteen_mul_sq_le_norm_one_add_mul_exp_neg {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    Real.exp (-(15 / 2) * ‖u‖ ^ 2) ≤ ‖(1 + u) * Complex.exp (-u)‖ := by
  have hdev : ‖(1 + u) * Complex.exp (-u) - 1‖ ≤ (5 / 2) * ‖u‖ ^ 2 :=
    norm_one_add_mul_exp_neg_sub_one_le hu
  have hsq : ‖u‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg u]
  have hdev' : ‖(1 + u) * Complex.exp (-u) - 1‖ ≤ 5 / 8 := by nlinarith
  have hnorm : 1 - ‖(1 + u) * Complex.exp (-u) - 1‖ ≤ ‖(1 + u) * Complex.exp (-u)‖ := by
    have h := abs_norm_sub_norm_le ((1 + u) * Complex.exp (-u)) 1
    rw [norm_one] at h
    linarith [(abs_le.mp h).1]
  have hpos : 0 < ‖(1 + u) * Complex.exp (-u)‖ := by
    rw [norm_pos_iff]
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    intro h0
    have hu1 : ‖u‖ = 1 := by
      have : u = -1 := by linear_combination h0
      rw [this, norm_neg]
      norm_num
    linarith
  have hlog : -(15 / 2) * ‖u‖ ^ 2 ≤ Real.log ‖(1 + u) * Complex.exp (-u)‖ := by
    have h1 : Real.log (1 - ‖(1 + u) * Complex.exp (-u) - 1‖) ≤
        Real.log ‖(1 + u) * Complex.exp (-u)‖ :=
      Real.log_le_log (by linarith) hnorm
    have h2 : -3 * ‖(1 + u) * Complex.exp (-u) - 1‖ ≤
        Real.log (1 - ‖(1 + u) * Complex.exp (-u) - 1‖) :=
      log_one_sub_ge (norm_nonneg _) hdev'
    have h3 : -(15 / 2) * ‖u‖ ^ 2 ≤ -3 * ‖(1 + u) * Complex.exp (-u) - 1‖ := by
      nlinarith
    linarith
  calc
    Real.exp (-(15 / 2) * ‖u‖ ^ 2)
        ≤ Real.exp (Real.log ‖(1 + u) * Complex.exp (-u)‖) := Real.exp_le_exp.mpr hlog
    _ = ‖(1 + u) * Complex.exp (-u)‖ := Real.exp_log hpos

/-! ## 3. Multipliability of the ζ-zero canonical product -/

/-- General-index form of the Phase 189 convergence criterion: if `Σ ‖u i‖²`
converges then the canonical factors `(1 + u i) exp (-u i)` are multipliable. -/
theorem multipliable_canonicalFactor_of_summable_sq {ι : Type*} {u : ι → ℂ}
    (hu : Summable fun i => ‖u i‖ ^ 2) :
    Multipliable fun i => (1 + u i) * Complex.exp (-u i) := by
  have hsmall : ∀ᶠ i in cofinite, ‖u i‖ ≤ 1 / 2 := by
    have h := hu.tendsto_cofinite_zero.eventually_le_const
      (u := (1 / 2) ^ 2) (by norm_num)
    filter_upwards [h] with i hi
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hi
  have hdev : Summable fun i => ‖(1 + u i) * Complex.exp (-u i) - 1‖ := by
    refine Summable.of_norm_bounded_eventually (hu.mul_left (5 / 2)) ?_
    filter_upwards [hsmall] with i hi
    simpa using norm_one_add_mul_exp_neg_sub_one_le hi
  have h := multipliable_one_add_of_summable
    (f := fun i => (1 + u i) * Complex.exp (-u i) - 1) hdev
  simpa [add_sub_cancel] using h

/-- `Σ_ρ ‖z/ρ‖²` converges over the nontrivial zeros, for every `z`. -/
theorem summable_canonicalRatioSq190 (z : ℂ) :
    Summable fun ρ : Zero190 => ‖z / (ρ : ℂ)‖ ^ 2 := by
  have h : Summable fun ρ : Zero190 => ‖z‖ ^ 2 * (1 / ‖(ρ : ℂ)‖ ^ 2) :=
    summable_zeroInvSq190.mul_left _
  refine h.congr fun ρ => ?_
  rw [norm_div, div_pow, one_div, div_eq_mul_inv]

/-- The canonical Hadamard factor `(1 - z/ρ) exp (z/ρ)` at a nontrivial zero `ρ`,
written in the form `(1 + u) exp (-u)` with `u = -z/ρ`. -/
def canonicalFactor190 (z : ℂ) (ρ : Zero190) : ℂ :=
  (1 + (-(z / (ρ : ℂ)))) * Complex.exp (-(-(z / (ρ : ℂ))))

/-- The canonical factor is `(1 - z/ρ) exp (z/ρ)`. -/
theorem canonicalFactor190_eq (z : ℂ) (ρ : Zero190) :
    canonicalFactor190 z ρ = (1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ)) := by
  simp [canonicalFactor190, sub_eq_add_neg]

/-- At `z = ρ` the canonical factor vanishes.  This is the obstruction to a
uniform lower bound for the product without the distance factor. -/
theorem canonicalFactor190_self (ρ : Zero190) : canonicalFactor190 (ρ : ℂ) ρ = 0 := by
  rw [canonicalFactor190_eq, div_self (zero190_ne_zero ρ), sub_self, zero_mul]

/-- **The ζ-zero canonical product is multipliable** for every `z`. -/
theorem multipliable_canonicalProduct_zeros190 (z : ℂ) :
    Multipliable (canonicalFactor190 z) := by
  have hu : Summable fun ρ : Zero190 => ‖(-(z / (ρ : ℂ)))‖ ^ 2 := by
    simpa [norm_neg] using summable_canonicalRatioSq190 z
  have h := multipliable_canonicalFactor_of_summable_sq hu
  refine h.congr fun ρ => ?_
  rw [canonicalFactor190]

/-! ## 4. The tail of the product beyond `2R`

Outside a finite set of zeros, if every remaining zero has `‖ρ‖ ≥ 2R`, then
`‖z/ρ‖ ≤ 1/2` and the canonical factors are uniformly close to `1`; the
logarithmic loss is controlled by `Σ 1/‖ρ‖² ≤ K`.
-/

/-- Summability of `Σ 1/‖ρ‖²` over the complement of a finite set of zeros. -/
theorem summable_complInvSq190 (s : Finset Zero190) :
    Summable fun ρ : {ρ : Zero190 // ρ ∉ s} => 1 / ‖(ρ : ℂ)‖ ^ 2 :=
  summable_zeroInvSq190.subtype _

/-- The zero sum over the complement of a finite set is still bounded by
`zeroSumBound189`. -/
theorem tsum_complInvSq190_le (s : Finset Zero190) :
    (∑' ρ : {ρ : Zero190 // ρ ∉ s}, 1 / ‖(ρ : ℂ)‖ ^ 2) ≤ zeroSumBound189 := by
  refine (Summable.tsum_subtype_le (f := fun ρ : Zero190 => 1 / ‖(ρ : ℂ)‖ ^ 2)
    (β := {ρ : Zero190 | ρ ∉ s}) (fun _ => by positivity) summable_zeroInvSq190).trans ?_
  exact tsum_zeroInvSq190_le

/-- `Σ_ρ ‖z/ρ‖²` over the complement of a finite set of zeros, for every `z`. -/
theorem summable_complRatioSq190 (z : ℂ) (s : Finset Zero190) :
    Summable fun ρ : {ρ : Zero190 // ρ ∉ s} => ‖z / (ρ : ℂ)‖ ^ 2 := by
  have h : Summable fun ρ : {ρ : Zero190 // ρ ∉ s} =>
      ‖z‖ ^ 2 * (1 / ‖(ρ : ℂ)‖ ^ 2) :=
    (summable_complInvSq190 s).mul_left _
  refine h.congr fun ρ => ?_
  rw [norm_div, div_pow, one_div, div_eq_mul_inv]

/-- The ratio-square sum over the complement is bounded by `R² K` when
`‖z‖ ≤ R`. -/
theorem tsum_complRatioSq190_le (z : ℂ) {R : ℝ} (hz : ‖z‖ ≤ R) (s : Finset Zero190) :
    (∑' ρ : {ρ : Zero190 // ρ ∉ s}, ‖z / (ρ : ℂ)‖ ^ 2) ≤ R ^ 2 * zeroSumBound189 := by
  have hcongr : (∑' ρ : {ρ : Zero190 // ρ ∉ s}, ‖z / (ρ : ℂ)‖ ^ 2) =
      ∑' ρ : {ρ : Zero190 // ρ ∉ s}, ‖z‖ ^ 2 * (1 / ‖(ρ : ℂ)‖ ^ 2) := by
    congr 1 with ρ
    rw [norm_div, div_pow, one_div, div_eq_mul_inv]
  rw [hcongr, tsum_mul_left]
  exact mul_le_mul (by nlinarith [norm_nonneg z, hz]) (tsum_complInvSq190_le s)
    (tsum_nonneg fun ρ => by positivity) (sq_nonneg R)

/-- On the complement of `s`, when every remaining zero has `‖ρ‖ ≥ 2R` and
`‖z‖ ≤ R`, we have `‖z/ρ‖ ≤ 1/2`. -/
theorem norm_div_zero190_le_half (z : ℂ) {R : ℝ} (hz : ‖z‖ ≤ R)
    (s : Finset Zero190) (hs : ∀ ρ, ρ ∉ s → 2 * R ≤ ‖(ρ : ℂ)‖)
    (ρ : {ρ : Zero190 // ρ ∉ s}) : ‖z / (ρ : ℂ)‖ ≤ 1 / 2 := by
  have hR0 : 0 ≤ R := le_trans (norm_nonneg z) hz
  have hρ : 2 * R ≤ ‖(ρ : ℂ)‖ := hs _ ρ.2
  have hρpos : 0 < ‖(ρ : ℂ)‖ := zero190_norm_pos _
  rw [norm_div]
  have h1 : ‖z‖ / ‖(ρ : ℂ)‖ ≤ R / ‖(ρ : ℂ)‖ := by gcongr
  refine h1.trans ?_
  rcases eq_or_lt_of_le hR0 with hR | hR
  · simp [← hR]
  · rw [div_le_iff₀ hρpos]
    linarith

/-- **Tail lower bound (abstract form).**  For a family `u` with `Σ ‖u i‖² ≤ K`
and `‖u i‖ ≤ 1/2` everywhere, the canonical product `∏ (1 + u i) exp (-u i)` is
at least `exp (-(15/2) K)` in modulus. -/
theorem exp_neg_le_norm_tprod_of_summable_sq {ι : Type*} {u : ι → ℂ}
    (hu : Summable fun i => ‖u i‖ ^ 2) (hsmall : ∀ i, ‖u i‖ ≤ 1 / 2)
    {K : ℝ} (hK : (∑' i, ‖u i‖ ^ 2) ≤ K) :
    Real.exp (-(15 / 2) * K) ≤ ‖∏' i, (1 + u i) * Complex.exp (-u i)‖ := by
  have hdev : Summable fun i => ‖(1 + u i) * Complex.exp (-u i) - 1‖ := by
    refine Summable.of_norm_bounded (g := fun i => (5 / 2) * ‖u i‖ ^ 2)
      (hu.mul_left (5 / 2)) fun i => ?_
    simpa using norm_one_add_mul_exp_neg_sub_one_le (hsmall i)
  have hlog : Summable fun i => Real.log ‖(1 + u i) * Complex.exp (-u i)‖ := by
    have h := Summable.summable_log_norm_one_add
      (f := fun i => (1 + u i) * Complex.exp (-u i) - 1) hdev
    simpa using h
  have hne : ∀ i, 1 + u i ≠ 0 := by
    intro i h0
    have : ‖u i‖ = 1 := by
      have h1 : u i = -1 := by linear_combination h0
      rw [h1, norm_neg]
      norm_num
    linarith [hsmall i]
  have hpoint : ∀ i, -(15 / 2) * ‖u i‖ ^ 2 ≤ Real.log ‖(1 + u i) * Complex.exp (-u i)‖ := by
    intro i
    have h := exp_neg_fifteen_mul_sq_le_norm_one_add_mul_exp_neg (hsmall i)
    have hpos : 0 < ‖(1 + u i) * Complex.exp (-u i)‖ :=
      norm_pos_iff.mpr (mul_ne_zero (hne i) (Complex.exp_ne_zero _))
    exact (Real.le_log_iff_exp_le hpos).mpr h
  have hle := (hu.mul_left _).tsum_le_tsum hpoint hlog
  have hK' : -(15 / 2) * K ≤ ∑' i, -(15 / 2) * ‖u i‖ ^ 2 := by
    rw [tsum_mul_left]
    have h := mul_le_mul_of_nonneg_left hK (by norm_num : (0 : ℝ) ≤ 15 / 2)
    linarith
  have hExp : Real.exp (-(15 / 2) * K) ≤
      Real.exp (∑' i, Real.log ‖(1 + u i) * Complex.exp (-u i)‖) :=
    Real.exp_le_exp.mpr (hK'.trans hle)
  have htprod : Real.exp (∑' i, Real.log ‖(1 + u i) * Complex.exp (-u i)‖) =
      ∏' i, ‖(1 + u i) * Complex.exp (-u i)‖ :=
    Real.rexp_tsum_eq_tprod
      (fun i => norm_pos_iff.mpr (mul_ne_zero (hne i) (Complex.exp_ne_zero _)))
      (by simpa using hlog)
  calc
    Real.exp (-(15 / 2) * K)
        ≤ Real.exp (∑' i, Real.log ‖(1 + u i) * Complex.exp (-u i)‖) := hExp
    _ = ∏' i, ‖(1 + u i) * Complex.exp (-u i)‖ := htprod
    _ = ‖∏' i, (1 + u i) * Complex.exp (-u i)‖ :=
        (multipliable_canonicalFactor_of_summable_sq hu).norm_tprod.symm

/-- **Tail lower bound.**  If `‖z‖ ≤ R` and every zero outside the finite set
`s` has `‖ρ‖ ≥ 2R`, then the tail product of the factor moduli over the
complement of `s` is at least `exp (-(15/2) R² K)`, where `K = zeroSumBound189`. -/
theorem exp_neg_le_tprod_norm_compl190 (z : ℂ) {R : ℝ} (hz : ‖z‖ ≤ R)
    (s : Finset Zero190) (hs : ∀ ρ, ρ ∉ s → 2 * R ≤ ‖(ρ : ℂ)‖) :
    Real.exp (-(15 / 2) * R ^ 2 * zeroSumBound189) ≤
      ∏' ρ : {ρ : Zero190 // ρ ∉ s}, ‖canonicalFactor190 z (ρ : Zero190)‖ := by
  have hu : Summable fun ρ : {ρ : Zero190 // ρ ∉ s} => ‖(-(z / (ρ : ℂ)))‖ ^ 2 := by
    simpa [norm_neg] using summable_complRatioSq190 z s
  have hsmall : ∀ ρ : {ρ : Zero190 // ρ ∉ s}, ‖(-(z / (ρ : ℂ)))‖ ≤ 1 / 2 := by
    intro ρ
    simpa using norm_div_zero190_le_half z hz s hs ρ
  have hK : (∑' ρ : {ρ : Zero190 // ρ ∉ s}, ‖(-(z / (ρ : ℂ)))‖ ^ 2) ≤
      R ^ 2 * zeroSumBound189 := by
    simpa [norm_neg] using tsum_complRatioSq190_le z hz s
  have h := exp_neg_le_norm_tprod_of_summable_sq hu hsmall hK
  have hcongr :
      (∏' ρ : {ρ : Zero190 // ρ ∉ s}, (1 + (-(z / (ρ : ℂ)))) * Complex.exp (-(-(z / (ρ : ℂ))))) =
      ∏' ρ : {ρ : Zero190 // ρ ∉ s}, canonicalFactor190 z (ρ : Zero190) := by
    refine tprod_congr fun ρ => ?_
    rw [canonicalFactor190]
  rw [hcongr] at h
  have hnorm := (multipliable_canonicalFactor_of_summable_sq hu).norm_tprod
    (f := fun ρ : {ρ : Zero190 // ρ ∉ s} => canonicalFactor190 z (ρ : Zero190))
  rw [hnorm] at h
  simpa [mul_assoc] using h

/-! ## 5. The middle finite product -/

/-- **Middle finite-product bound.**  For a finite set `s` of zeros with
`‖ρ‖ ≤ 2R` and `‖z‖ ≤ R`, the product of the canonical factors over `s` is at
least `exp (-(2 R² K))` times the distance factor `∏ ‖z - ρ‖ / ‖ρ‖`. -/
theorem middle_prod_lower_bound190 (z : ℂ) {R : ℝ} (hz : ‖z‖ ≤ R) (s : Finset Zero190)
    (hs : ∀ ρ ∈ s, ‖(ρ : ℂ)‖ ≤ 2 * R) :
    Real.exp (-(2 * R ^ 2 * zeroSumBound189)) * ∏ ρ ∈ s, (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ≤
      ∏ ρ ∈ s, ‖canonicalFactor190 z ρ‖ := by
  have hR0 : 0 ≤ R := le_trans (norm_nonneg z) hz
  have hfac : ∀ ρ ∈ s, Real.exp (-(R / ‖(ρ : ℂ)‖)) * (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ≤
      ‖canonicalFactor190 z ρ‖ := by
    intro ρ hρ
    have hρpos : 0 < ‖(ρ : ℂ)‖ := zero190_norm_pos ρ
    have hval : ‖canonicalFactor190 z ρ‖ =
        ‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ * Real.exp (z / (ρ : ℂ)).re := by
      rw [canonicalFactor190, norm_mul, Complex.norm_exp]
      have h1 : ‖(1 : ℂ) + -(z / (ρ : ℂ))‖ = ‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ := by
        have hρne : (ρ : ℂ) ≠ 0 := zero190_ne_zero ρ
        rw [show (1 : ℂ) + -(z / (ρ : ℂ)) = ((ρ : ℂ) - z) / (ρ : ℂ) by
          field_simp
          ring]
        rw [norm_div, norm_sub_rev]
      rw [h1, show (-(-(z / (ρ : ℂ)))).re = (z / (ρ : ℂ)).re by simp]
    rw [hval]
    have hre : -(R / ‖(ρ : ℂ)‖) ≤ (z / (ρ : ℂ)).re := by
      have h1 : -(z / (ρ : ℂ)).re ≤ ‖z / (ρ : ℂ)‖ := by
        have := Complex.re_le_norm (-(z / (ρ : ℂ)))
        simpa using this
      have h2 : ‖z / (ρ : ℂ)‖ ≤ R / ‖(ρ : ℂ)‖ := by
        rw [norm_div]
        gcongr
      linarith
    have hexp : Real.exp (-(R / ‖(ρ : ℂ)‖)) ≤ Real.exp (z / (ρ : ℂ)).re :=
      Real.exp_le_exp.mpr hre
    have hdist : 0 ≤ ‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ := by positivity
    calc Real.exp (-(R / ‖(ρ : ℂ)‖)) * (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)
        ≤ Real.exp (z / (ρ : ℂ)).re * (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) :=
          mul_le_mul_of_nonneg_right hexp hdist
      _ = ‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ * Real.exp (z / (ρ : ℂ)).re := by ring
  have h1 : ∏ ρ ∈ s, (Real.exp (-(R / ‖(ρ : ℂ)‖)) * (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)) ≤
      ∏ ρ ∈ s, ‖canonicalFactor190 z ρ‖ :=
    finset_prod_le_prod_of_nonneg (fun ρ _ => by positivity) hfac
  have h2 : ∏ ρ ∈ s, (Real.exp (-(R / ‖(ρ : ℂ)‖)) * (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)) =
      Real.exp (-(R * ∑ ρ ∈ s, 1 / ‖(ρ : ℂ)‖)) *
        ∏ ρ ∈ s, (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    have hsum' : ∑ x ∈ s, -(R / ‖(x : ℂ)‖) = -(R * ∑ x ∈ s, 1 / ‖(x : ℂ)‖) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [mul_one_div]
    rw [hsum']
  have hsum : ∑ ρ ∈ s, 1 / ‖(ρ : ℂ)‖ ≤ 2 * R * zeroSumBound189 := by
    have hstep : ∑ ρ ∈ s, 1 / ‖(ρ : ℂ)‖ ≤ ∑ ρ ∈ s, 2 * R * (1 / ‖(ρ : ℂ)‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro ρ hρ
      have hρpos : 0 < ‖(ρ : ℂ)‖ := zero190_norm_pos ρ
      have h1 : 1 / ‖(ρ : ℂ)‖ = ‖(ρ : ℂ)‖ / ‖(ρ : ℂ)‖ ^ 2 := by field_simp
      rw [h1, show 2 * R * (1 / ‖(ρ : ℂ)‖ ^ 2) = 2 * R / ‖(ρ : ℂ)‖ ^ 2 by ring]
      exact div_le_div_of_nonneg_right (hs ρ hρ) (by positivity)
    refine hstep.trans ?_
    rw [← Finset.mul_sum]
    have h3 : ∑ ρ ∈ s, 1 / ‖(ρ : ℂ)‖ ^ 2 ≤ zeroSumBound189 :=
      (summable_zeroInvSq190.sum_le_tsum s (fun _ _ => by positivity)).trans tsum_zeroInvSq190_le
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  have hexp : Real.exp (-(2 * R ^ 2 * zeroSumBound189)) ≤
      Real.exp (-(R * ∑ ρ ∈ s, 1 / ‖(ρ : ℂ)‖)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hsum hR0
    nlinarith
  calc Real.exp (-(2 * R ^ 2 * zeroSumBound189)) * ∏ ρ ∈ s, (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)
      ≤ Real.exp (-(R * ∑ ρ ∈ s, 1 / ‖(ρ : ℂ)‖)) *
          ∏ ρ ∈ s, (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) :=
        mul_le_mul_of_nonneg_right hexp (Finset.prod_nonneg fun ρ _ => by positivity)
    _ = ∏ ρ ∈ s, (Real.exp (-(R / ‖(ρ : ℂ)‖)) * (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)) := h2.symm
    _ ≤ ∏ ρ ∈ s, ‖canonicalFactor190 z ρ‖ := h1

/-! ## 6. The middle zero set and the assembled lower bound -/

/-- The zeros with `‖ρ‖ ≤ 2R` form a finite set. -/
theorem finite_middleSet190 (R : ℝ) : {ρ : Zero190 | ‖(ρ : ℂ)‖ ≤ 2 * R}.Finite := by
  have himage : ((fun ρ : Zero190 => (ρ : ℂ)) '' {ρ : Zero190 | ‖(ρ : ℂ)‖ ≤ 2 * R}) ⊆
      zeroSet182 (2 * R) := by
    rintro _ ⟨ρ, hρ, rfl⟩
    exact ⟨ρ.2.1, ρ.2.2.1, le_trans (Complex.abs_im_le_norm _) hρ, ρ.2.2.2⟩
  exact Set.Finite.of_finite_image ((finite_zeroSet182 (2 * R)).subset himage)
    Subtype.coe_injective.injOn

/-- The deviations of the canonical factors from `1` are summable. -/
theorem summable_norm_canonicalFactor_sub_one (z : ℂ) :
    Summable fun ρ : Zero190 => ‖canonicalFactor190 z ρ - 1‖ := by
  have hu := summable_canonicalRatioSq190 z
  have hsmall : ∀ᶠ ρ : Zero190 in cofinite, ‖z / (ρ : ℂ)‖ ≤ 1 / 2 := by
    have h := hu.tendsto_cofinite_zero.eventually_le_const (u := (1 / 2) ^ 2) (by norm_num)
    filter_upwards [h] with ρ hρ
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hρ
  refine Summable.of_norm_bounded_eventually (hu.mul_left (5 / 2)) ?_
  filter_upwards [hsmall] with ρ hρ
  have hcanon : canonicalFactor190 z ρ =
      (1 + (-(z / (ρ : ℂ)))) * Complex.exp (-(-(z / (ρ : ℂ)))) := by
    rw [canonicalFactor190]
  rw [hcanon]
  simpa using norm_one_add_mul_exp_neg_sub_one_le (u := -(z / (ρ : ℂ))) (by simpa using hρ)

/-- The moduli of the canonical factors are multipliable over any subtype of
the zero set (the multiplicative statement for `ℝ` follows from summability,
since `ℝ` is not a multiplicative group). -/
theorem multipliable_norm_canonicalFactor190_subtype (z : ℂ) (p : Zero190 → Prop) :
    Multipliable fun ρ : {ρ : Zero190 // p ρ} => ‖canonicalFactor190 z (ρ : Zero190)‖ := by
  have h : Summable fun ρ : {ρ : Zero190 // p ρ} =>
      ‖‖canonicalFactor190 z (ρ : Zero190)‖ - 1‖ := by
    refine Summable.of_norm_bounded
      (f := fun ρ : {ρ : Zero190 // p ρ} => ‖‖canonicalFactor190 z (ρ : Zero190)‖ - 1‖)
      (g := fun ρ : {ρ : Zero190 // p ρ} => ‖canonicalFactor190 z (ρ : Zero190) - 1‖)
      ((summable_norm_canonicalFactor_sub_one z).subtype p) ?_
    intro ρ
    simpa only [Real.norm_eq_abs, abs_abs, norm_one] using
      abs_norm_sub_norm_le (canonicalFactor190 z (ρ : Zero190)) 1
  have h2 := multipliable_one_add_of_summable
    (f := fun ρ : {ρ : Zero190 // p ρ} => ‖canonicalFactor190 z (ρ : Zero190)‖ - 1) h
  simpa [add_sub_cancel] using h2

/-- **Assembly step.**  A lower bound for a finite partial product and a lower
bound for the complementary tail combine into a lower bound for the full
canonical product (in the product-of-moduli form). -/
theorem tprod_lower_bound_of_split (z : ℂ) (s : Finset Zero190) {A B : ℝ}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : A ≤ ∏ ρ ∈ s, ‖canonicalFactor190 z ρ‖)
    (hB : B ≤ ∏' ρ : {ρ : Zero190 // ρ ∉ s}, ‖canonicalFactor190 z (ρ : Zero190)‖) :
    A * B ≤ ∏' ρ : Zero190, ‖canonicalFactor190 z ρ‖ := by
  have hsplit := Multipliable.tprod_mul_tprod_compl
    (f := fun ρ : Zero190 => ‖canonicalFactor190 z ρ‖) (s := (↑s : Set Zero190))
    (multipliable_norm_canonicalFactor190_subtype z fun ρ => ρ ∈ (↑s : Set Zero190))
    (multipliable_norm_canonicalFactor190_subtype z fun ρ => ρ ∉ s)
  rw [Finset.tprod_subtype' s (fun ρ : Zero190 => ‖canonicalFactor190 z ρ‖)] at hsplit
  have hcompl : (∏' x : ↑(↑s : Set Zero190)ᶜ, ‖canonicalFactor190 z x‖) =
      ∏' x : {x : Zero190 // x ∉ s}, ‖canonicalFactor190 z x‖ :=
    tprod_congr_subtype (fun ρ : Zero190 => ‖canonicalFactor190 z ρ‖) (fun x => by simp)
  rw [hcompl] at hsplit
  exact (mul_le_mul hA hB hB0 (le_trans hA0 hA)).trans (le_of_eq hsplit)

/-- **Assembled lower bound for the ζ-zero canonical product** (product of
moduli form).  For `‖z‖ ≤ R`, the product of the moduli of the canonical
factors over the nontrivial zeros is at least `exp (-(19/2) R² K)` times the
distance factor over the zeros of modulus `≤ 2R` (where `K = zeroSumBound189`). -/
theorem tprod_norm_canonicalProduct_zeros190_lower_bound (z : ℂ) {R : ℝ} (hz : ‖z‖ ≤ R) :
    Real.exp (-(19 / 2 * R ^ 2 * zeroSumBound189)) *
      ∏ ρ ∈ (finite_middleSet190 R).toFinset, (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ≤
    ∏' ρ : Zero190, ‖canonicalFactor190 z ρ‖ := by
  have hmem : ∀ ρ : Zero190, ρ ∈ (finite_middleSet190 R).toFinset ↔ ‖(ρ : ℂ)‖ ≤ 2 * R :=
    fun ρ => by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hmiddle := middle_prod_lower_bound190 z hz (finite_middleSet190 R).toFinset
    (fun ρ hρ => (hmem ρ).1 hρ)
  have htail := exp_neg_le_tprod_norm_compl190 z hz (finite_middleSet190 R).toFinset
    (fun ρ hρ => by
      have h : ¬ (‖(ρ : ℂ)‖ ≤ 2 * R) := fun hle => hρ ((hmem ρ).2 hle)
      linarith)
  have hexp : Real.exp (-(19 / 2 * R ^ 2 * zeroSumBound189)) =
      Real.exp (-(2 * R ^ 2 * zeroSumBound189)) *
        Real.exp (-(15 / 2) * R ^ 2 * zeroSumBound189) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hcombine := tprod_lower_bound_of_split
    (A := Real.exp (-(2 * R ^ 2 * zeroSumBound189)) *
      ∏ ρ ∈ (finite_middleSet190 R).toFinset, (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖))
    (B := Real.exp (-(15 / 2) * R ^ 2 * zeroSumBound189))
    z (finite_middleSet190 R).toFinset (by positivity) (by positivity) hmiddle htail
  have hgoal : Real.exp (-(19 / 2 * R ^ 2 * zeroSumBound189)) *
        ∏ ρ ∈ (finite_middleSet190 R).toFinset, (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) =
      (Real.exp (-(2 * R ^ 2 * zeroSumBound189)) *
        ∏ ρ ∈ (finite_middleSet190 R).toFinset, (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)) *
        Real.exp (-(15 / 2) * R ^ 2 * zeroSumBound189) := by
    rw [hexp]
    ring
  rwa [hgoal]

/-- **Assembled lower bound for the ζ-zero canonical product.**  For `‖z‖ ≤ R`,
the modulus of the canonical product over the nontrivial zeros is at least
`exp (-(19/2) R² K)` times the distance factor over the zeros of modulus
`≤ 2R` (where `K = zeroSumBound189`). -/
theorem tprod_canonicalProduct_zeros190_lower_bound (z : ℂ) {R : ℝ} (hz : ‖z‖ ≤ R) :
    Real.exp (-(19 / 2 * R ^ 2 * zeroSumBound189)) *
      ∏ ρ ∈ (finite_middleSet190 R).toFinset, (‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ≤
    ‖∏' ρ : Zero190, canonicalFactor190 z ρ‖ := by
  rw [(multipliable_canonicalProduct_zeros190 z).norm_tprod]
  exact tprod_norm_canonicalProduct_zeros190_lower_bound z hz

end

end ProofGen.Erdos479
