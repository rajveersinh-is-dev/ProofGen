module

public import ProofGen.Erdos479.Phase222Tranches
public import ProofGen.Erdos479.Phase222Dedekind

/-!
# Erdős Problem 479: Phase 223 — small tranche from a weaker card package (Kummer round 5)

## What `SmallTranche221` sums (exact)

`SmallTranche221 k` (`Phase221MediumL.lean:155-158`) is
`∃ C > 0, ∃ X₀, ∀ X ≥ X₀, ∑ ℓ ∈ smallRange221 X, kummerSignedDev220 X ℓ k ≤ C·X/(log X)²`,
where `smallRange221 X = (levelRange169 X).filter (fun ℓ => (ℓ:ℝ) < (log X)^{1/4})`
and `kummerSignedDev220 X ℓ k = |N₁ - N/ℓ| + |N_k - N/(2ℓ)|` is the sum of
the two *unweighted card* deviations for `M4 ℓ k` and `Mk ℓ k`
(`Phase220Canonical.lean:476-480`). Levels are prime `ℓ ≥ 3`.

## Phase 222 input and the uniform-gain obstruction

`DedekindNZ222` (`Phase222Tranches.lean:219-229`) assumes the per-level
card bound `C·X/((log X)^{1/4}(log X)²)` for both fields, and
`smallTranche_of_dedekindNZ222` sums it over `#small ≤ 2(log X)^{1/4}` levels.

A *uniform* weakening of the gain to `(log X)^{-1/8}` does **not** close
the target by this counting: `#small · C·X/((log X)^{1/8}(log X)²)` has an
excess factor `(log X)^{1/8}` (`uniform_gain_one_eighth_gap223` below, an
exact identity). The `A < 1/2` absorption in Phase 222D
(`eventually_ell_pow_mul_exp_neg_sqrt_le222D`, `Phase222Dedekind.lean:599`)
and its `32ℓ⁴` R4 (`dedekindNZHyp_of_uniformZetaInputs222D:693`) concern
the *`psiK`/`thetaSplitK`, `M4`-only* package `DedekindNZHyp222D`; they do
not supply a card bound for both fields (the theta↔card conversion R5 and
the `Mk` analogue are absent, Phase 222 header blockers (a)–(c)). So no
unconditional small tranche, and no small tranche from
`UniformZetaInputs222D + NewmanBridge222D` alone, is claimed here.

## What is proved here

* (A) A genuinely weaker named card package `DedekindNZ223`: per level
  `C·X/((log X)²·√ℓ·(log X)^{1/8})` for both fields. Pointwise (for
  `ℓ ≤ (log X)^{1/4}`) this RHS is `≥` the `DedekindNZ222` RHS, so
  `DedekindNZ222 ⟹ DedekindNZ223` is proved
  (`dedekindNZ223_of_dedekindNZ222`); the gain over `X/(log X)²` is only
  `√ℓ·(log X)^{1/8}`, i.e. `(log X)^{-1/8}` at `ℓ = O(1)`. Nevertheless
  `∑_{small} ℓ^{-1/2} ≤ 2√{(log X)^{1/4}} = 2(log X)^{1/8}` (proved,
  `sum_inv_sqrt_smallRange223`, from `∑_{i≤n} (√i)⁻¹ ≤ 2√n`), so
  `DedekindNZ223 ⟹ SmallTranche221` (`smallTranche221_of_weaker223`).
  `DedekindNZ223` remains **named/open**; it is not proved in tree.
* (B) Unconditional trivial bound: per level `dev_ℓ ≤ X/ℓ + 2`
  (`kummerSignedDev220_le222`, Phase 222), summed over the small range,
  `∑ dev ≤ X·(1 + (loglog X)/4) + 4(log X)^{1/4}`
  (`sum_small_dev_le_trivial223`), using `∑_{ℓ≤L} 1/ℓ ≤ 1 + log L` with
  `L = (log X)^{1/4}`. Exact gap identity
  (`trivial_small_scale_eq_gap223`): this scale exceeds the target
  `X/(log X)²` by the factor `(log X)²·(1 + (loglog X)/4)`. (The
  `∑ 1/ℓ²` scale belongs to the BDH term `(2ℓ)⁻¹‖∑‖²`, not to the summed
  deviation; for the deviation the trivial per-level scale is `X/ℓ`.)
* (C) Audit: Tier A = sqrt/harmonic sums, trivial bound and gap
  identities; Tier B (named hypothesis) = `DedekindNZ223 ⟹ SmallTranche221`
  and `DedekindNZ222 ⟹ DedekindNZ223`. Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## Square-root reciprocal sum -/

/-- **Square-root reciprocal sum (Tier A):**
`∑_{i=1}^n (√i)⁻¹ ≤ 2√n`, by induction using
`(√(n+1))⁻¹ ≤ 2(√(n+1) − √n)` (from `(a−b)(a+b) = 1 ≤ 2a(a−b)`). -/
theorem sum_Icc_inv_sqrt_le223 (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, (Real.sqrt (i : ℝ))⁻¹) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero =>
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      simp
  | succ n ih =>
      have hstep : (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ ≤
          2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
        set a : ℝ := Real.sqrt ((n + 1 : ℕ) : ℝ) with hadef
        set b : ℝ := Real.sqrt (n : ℝ) with hbdef
        have ha : 0 < a := by
          rw [hadef]
          exact Real.sqrt_pos.mpr (by positivity)
        have hba : b ≤ a := by
          rw [hbdef, hadef]
          apply Real.sqrt_le_sqrt
          exact_mod_cast Nat.le_succ n
        have hsq : (a - b) * (a + b) = 1 := by
          have ha2 : a ^ 2 = ((n + 1 : ℕ) : ℝ) := by
            rw [hadef]
            exact Real.sq_sqrt (by positivity)
          have hb2 : b ^ 2 = (n : ℝ) := by
            rw [hbdef]
            exact Real.sq_sqrt (by positivity)
          have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          nlinarith [ha2, hb2, hcast]
        have hle : (a - b) * (a + b) ≤ (a - b) * (2 * a) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        rw [← one_div, div_le_iff₀ ha]
        have hcomm : (2 * (a - b)) * a = (a - b) * (2 * a) := by ring
        rw [hcomm, ← hsq]
        exact hle
      rw [Finset.sum_Icc_succ_top (by omega : (1 : ℕ) ≤ n + 1)]
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      refine le_trans (add_le_add ih hstep) ?_
      rw [hcast] at hstep ⊢
      have hsqrt_cast : Real.sqrt ((n : ℝ) + 1) = Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        rw [hcast]
      linarith [hstep]

/-- **Small-range `ℓ^{-1/2}` sum (Tier A):**
`∑_{ℓ ∈ smallRange221 X} (√ℓ)⁻¹ ≤ 2·(log X)^{1/8}` for `1 ≤ log X`,
by inclusion in `Icc 1 ⌊(log X)^{1/4}⌋₊` and `√((log X)^{1/4}) = (log X)^{1/8}`. -/
theorem sum_inv_sqrt_smallRange223 {X : ℕ} (hlog : 1 ≤ Real.log (X : ℝ)) :
    (∑ ℓ ∈ smallRange221 X, (Real.sqrt (ℓ : ℝ))⁻¹) ≤
      2 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) := by
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hrpos : (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_nonneg hLpos.le _
  have hr1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow hlog (by norm_num)
  have hfloor1 : 1 ≤ ⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)⌋₊ :=
    Nat.le_floor (by exact_mod_cast hr1)
  have hsub : smallRange221 X ⊆
      Finset.Icc 1 ⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)⌋₊ := by
    intro ℓ hℓ
    have hℓ3 : 3 ≤ ℓ :=
      (mem_levelRange169.mp ((Finset.mem_filter.mp hℓ).1)).1
    have h2 : (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) :=
      le_of_lt (Finset.mem_filter.mp hℓ).2
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor h2⟩
  have hsqrt_r : Real.sqrt ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)) =
      (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]
    congr 1
    norm_num
  calc (∑ ℓ ∈ smallRange221 X, (Real.sqrt (ℓ : ℝ))⁻¹)
      ≤ ∑ i ∈ Finset.Icc 1 ⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)⌋₊,
          (Real.sqrt (i : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ ≤ 2 * Real.sqrt ((⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)⌋₊ : ℕ) : ℝ) :=
        sum_Icc_inv_sqrt_le223 _
    _ ≤ 2 * Real.sqrt ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)) := by
        have hle : ((⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)⌋₊ : ℕ) : ℝ) ≤
            (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := Nat.floor_le hrpos
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by norm_num)
    _ = 2 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) := by rw [hsqrt_r]

/-- **Small-range harmonic sum (Tier A):**
`∑_{ℓ ∈ smallRange221 X} (ℓ:ℝ)⁻¹ ≤ 1 + (loglog X)/4` for `1 ≤ log X`,
from `harmonic_le221` and `log ((log X)^{1/4}) = (loglog X)/4`. -/
theorem sum_inv_smallRange221_le223 {X : ℕ} (hlog : 1 ≤ Real.log (X : ℝ)) :
    (∑ ℓ ∈ smallRange221 X, (ℓ : ℝ)⁻¹) ≤
      1 + Real.log (Real.log (X : ℝ)) / 4 := by
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hr1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow hlog (by norm_num)
  have hfloor1 : 1 ≤ ⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)⌋₊ :=
    Nat.le_floor (by exact_mod_cast hr1)
  have hsub : smallRange221 X ⊆
      Finset.Icc 1 ⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)⌋₊ := by
    intro ℓ hℓ
    have hℓ3 : 3 ≤ ℓ :=
      (mem_levelRange169.mp ((Finset.mem_filter.mp hℓ).1)).1
    have h2 : (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) :=
      le_of_lt (Finset.mem_filter.mp hℓ).2
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor h2⟩
  calc (∑ ℓ ∈ smallRange221 X, (ℓ : ℝ)⁻¹)
      ≤ ∑ i ∈ Finset.Icc 1 ⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)⌋₊, (i : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i _ _ => inv_nonneg.mpr (Nat.cast_nonneg i))
    _ ≤ 1 + Real.log ((⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)⌋₊ : ℕ) : ℝ) :=
        harmonic_le221 _
    _ ≤ 1 + Real.log ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)) := by
        have hpos : (0 : ℝ) <
            ((⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)⌋₊ : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (by omega)
        have hle : ((⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)⌋₊ : ℕ) : ℝ) ≤
            (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) :=
          Nat.floor_le (Real.rpow_nonneg hLpos.le _)
        have := Real.log_le_log hpos hle
        linarith
    _ = 1 + Real.log (Real.log (X : ℝ)) / 4 := by
        rw [Real.log_rpow hLpos]
        ring

/-! ## Weaker card package `DedekindNZ223` (named/open) -/

/-- **ℓ-weighted card package (Phase 223; OPEN, named).** The per-level
card deviations of both fields are
`≤ C·X/((log X)²·√ℓ·(log X)^{1/8})` for prime `ℓ ≥ 3`,
`ℓ ≤ (log X)^{1/4}`. Pointwise this is weaker than `DedekindNZ222`
(whose RHS has only the uniform `(log X)^{1/4}` gain): since
`√ℓ·(log X)^{1/8} ≤ (log X)^{1/4}` on this range, the `223` denominator
is `≤` the `222` denominator. At `ℓ = O(1)` the gain over `X/(log X)²`
is only `(log X)^{-1/8}`. Not claimed to hold in tree: like
`DedekindNZ222` it is the post-R5 card output a Newman argument for
*both* `ζ_{M4_ℓ}` and `ζ_{Mk_ℓ}` would have to produce. -/
def DedekindNZ223 (k : ℤ) (_hk : k ≠ 0) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
    (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) →
    |(((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)| ≤
      C * (X : ℝ) / ((Real.log (X : ℝ)) ^ 2 * Real.sqrt (ℓ : ℝ) *
        (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8)) ∧
    |(((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℝ)) -
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))| ≤
      C * (X : ℝ) / ((Real.log (X : ℝ)) ^ 2 * Real.sqrt (ℓ : ℝ) *
        (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8))

/-- **`DedekindNZ222 ⟹ DedekindNZ223` (Phase 223, Tier B implication):**
the `223` package is genuinely weaker, with the same constant `C`:
per level its RHS dominates the `222` RHS because
`√ℓ·(log X)^{1/8} ≤ (log X)^{1/4}` for `ℓ ≤ (log X)^{1/4}`. -/
theorem dedekindNZ223_of_dedekindNZ222 {k : ℤ} (hk : k ≠ 0)
    (h : DedekindNZ222 k hk) : DedekindNZ223 k hk := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, max X₀ 3, fun X hX ℓ hℓ h3 hℓle => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hlog : 1 ≤ Real.log (X : ℝ) := one_le_log_nat221 hX3
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hspos : (0 : ℝ) < (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) :=
    Real.rpow_pos_of_pos hLpos _
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.pos
  have hsqrt_r : Real.sqrt ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)) =
      (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]
    congr 1
    norm_num
  have hsqrtℓ_le : Real.sqrt (ℓ : ℝ) ≤
      (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) := by
    rw [← hsqrt_r]
    exact Real.sqrt_le_sqrt hℓle
  have hss : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) *
        (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) =
      (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add hLpos]
    congr 1
    norm_num
  have hprod : Real.sqrt (ℓ : ℝ) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) ≤
      (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) :=
    (mul_le_mul_of_nonneg_right hsqrtℓ_le hspos.le).trans_eq hss
  have hDle : (Real.log (X : ℝ)) ^ 2 * Real.sqrt (ℓ : ℝ) *
        (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) ≤
      (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) * (Real.log (X : ℝ)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hprod (pow_nonneg hLpos.le 2)
    have e1 : (Real.log (X : ℝ)) ^ 2 * Real.sqrt (ℓ : ℝ) *
          (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) =
        (Real.log (X : ℝ)) ^ 2 *
          (Real.sqrt (ℓ : ℝ) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8)) := by ring
    have e2 : (Real.log (X : ℝ)) ^ 2 *
          (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) =
        (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) * (Real.log (X : ℝ)) ^ 2 := by ring
    rw [e1, ← e2]
    exact hmul
  have hDpos : (0 : ℝ) < (Real.log (X : ℝ)) ^ 2 * Real.sqrt (ℓ : ℝ) *
      (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) :=
    mul_pos (mul_pos (pow_pos hLpos 2) (Real.sqrt_pos.mpr hℓpos)) hspos
  have hmono : C * (X : ℝ) / ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) *
        (Real.log (X : ℝ)) ^ 2) ≤
      C * (X : ℝ) / ((Real.log (X : ℝ)) ^ 2 * Real.sqrt (ℓ : ℝ) *
        (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8)) :=
    div_le_div_of_nonneg_left (mul_nonneg hC hXnn) hDpos hDle
  obtain ⟨h4, hkk⟩ := hb X hX0 ℓ hℓ h3 hℓle
  exact ⟨h4.trans hmono, hkk.trans hmono⟩

/-- **Small tranche from the weaker package (Phase 223, Tier B):**
`DedekindNZ223 k hk → SmallTranche221 k`, with constant `4C + 1`.
Per level the deviation is `≤ 2F·(√ℓ)⁻¹` with
`F = C·X/((log X)²·(log X)^{1/8})`; summing uses
`sum_inv_sqrt_smallRange223`, and the `(log X)^{1/8}` factors cancel. -/
theorem smallTranche221_of_weaker223 {k : ℤ} (hk : k ≠ 0)
    (h : DedekindNZ223 k hk) : SmallTranche221 k := by
  obtain ⟨C, hC, X₀, hbound⟩ := h
  refine ⟨4 * C + 1, by linarith, max X₀ 3, fun X hX => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hlog : 1 ≤ Real.log (X : ℝ) := one_le_log_nat221 hX3
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hLne : Real.log (X : ℝ) ≠ 0 := hLpos.ne'
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  set s : ℝ := (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) with hsdef
  have hspos : (0 : ℝ) < s := by
    rw [hsdef]
    exact Real.rpow_pos_of_pos hLpos _
  have hsne : s ≠ 0 := hspos.ne'
  set F : ℝ := C * (X : ℝ) / ((Real.log (X : ℝ)) ^ 2 * s) with hFdef
  have hFnn : 0 ≤ F := by
    rw [hFdef]
    exact div_nonneg (mul_nonneg hC hXnn)
      (mul_nonneg (pow_nonneg hLpos.le 2) hspos.le)
  have hperlevel : ∀ ℓ ∈ smallRange221 X,
      kummerSignedDev220 X ℓ k ≤ 2 * (F * (Real.sqrt (ℓ : ℝ))⁻¹) := by
    intro ℓ hℓ
    obtain ⟨hℓrange, hℓsmall⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓrange
    have hℓle : (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) :=
      le_of_lt hℓsmall
    obtain ⟨h4, hkk⟩ := hbound X hX0 ℓ hℓp h3 hℓle
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
    have hsqrtne : Real.sqrt (ℓ : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr hℓpos).ne'
    have heq : C * (X : ℝ) / ((Real.log (X : ℝ)) ^ 2 * Real.sqrt (ℓ : ℝ) *
          (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8)) =
        F * (Real.sqrt (ℓ : ℝ))⁻¹ := by
      rw [hFdef, ← hsdef]
      field_simp
    rw [heq] at h4 hkk
    unfold kummerSignedDev220
    linarith [h4, hkk]
  have hsum_sqrt := sum_inv_sqrt_smallRange223 hlog
  rw [← hsdef] at hsum_sqrt
  calc (∑ ℓ ∈ smallRange221 X, kummerSignedDev220 X ℓ k)
      ≤ ∑ ℓ ∈ smallRange221 X, (2 * (F * (Real.sqrt (ℓ : ℝ))⁻¹)) :=
        Finset.sum_le_sum hperlevel
    _ = (2 * F) * (∑ ℓ ∈ smallRange221 X, (Real.sqrt (ℓ : ℝ))⁻¹) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ℓ _
        ring
    _ ≤ (2 * F) * (2 * s) :=
        mul_le_mul_of_nonneg_left hsum_sqrt (mul_nonneg (by norm_num) hFnn)
    _ = 4 * C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        rw [hFdef]
        field_simp
        ring
    _ ≤ (4 * C + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        have hnn : (0 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
          div_nonneg hXnn (pow_nonneg hLpos.le 2)
        have heq : (4 * C + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
            4 * C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
              (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
        rw [heq]
        linarith [hnn]

/-- **Composite (Phase 223, Tier B):** `DedekindNZ222 ⟹ SmallTranche221`
via the weaker `DedekindNZ223` package (the Phase 222 implication factored
through the weaker intermediate). No new strength is claimed. -/
theorem smallTranche221_of_dedekindNZ222_via223 {k : ℤ} (hk : k ≠ 0)
    (h : DedekindNZ222 k hk) : SmallTranche221 k :=
  smallTranche221_of_weaker223 hk (dedekindNZ223_of_dedekindNZ222 hk h)

/-- **Phase 222D at `A = 1/8` (audit restatement, Tier B):**
`UniformZetaInputs222D + NewmanBridge222D ⟹ DedekindNZHyp222D k hk (1/8)`
(directly `dedekindNZHyp_of_uniformZetaInputs222D`, valid for all
`A < 1/2`, with R4's proved `32ℓ⁴`). This is an `M4`-only `psiK`-level
statement at the *smaller* range `ℓ ≤ (log X)^{1/8}`; it is **not**
`DedekindNZ223` (no `Mk` field, no card form, no range up to
`(log X)^{1/4}`), so it does not yield `SmallTranche221`. -/
theorem dedekindNZHyp222D_one_eighth_of_uniform223 {k : ℤ} (hk : k ≠ 0)
    {P B Q : ℕ} {c : ℝ} (hc : 0 < c)
    (hU : UniformZetaInputs222D k P B)
    (hbridge : NewmanBridge222D k P B Q c) :
    DedekindNZHyp222D k hk (1 / 8 : ℝ) :=
  dedekindNZHyp_of_uniformZetaInputs222D hk hc (by norm_num) (by norm_num)
    hU hbridge

/-! ## Unconditional trivial bound and exact gaps (Tier A) -/

/-- **Summed trivial bound over the small range (Phase 223, Tier A):**
per level `dev_ℓ ≤ X/ℓ + 2` (`kummerSignedDev220_le222`, Phase 222),
summed via `sum_inv_smallRange221_le223` and
`smallRange221_card_le222`:
`∑_{small} dev ≤ X·(1 + (loglog X)/4) + 4·(log X)^{1/4}` for `1 ≤ log X`. -/
theorem sum_small_dev_le_trivial223 {X : ℕ} (hlog : 1 ≤ Real.log (X : ℝ))
    {k : ℤ} (hk : k ≠ 0) :
    (∑ ℓ ∈ smallRange221 X, kummerSignedDev220 X ℓ k) ≤
      (X : ℝ) * (1 + Real.log (Real.log (X : ℝ)) / 4) +
        4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
  have hterm : ∀ ℓ ∈ smallRange221 X,
      kummerSignedDev220 X ℓ k ≤ (X : ℝ) * (ℓ : ℝ)⁻¹ + 2 := by
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ :=
      mem_levelRange169.mp ((Finset.mem_filter.mp hℓ).1)
    have h := kummerSignedDev220_le222 (X := X) hℓp h3 hk
    rw [div_eq_mul_inv] at h
    exact h
  have hcard := smallRange221_card_le222 hlog
  have hinv := sum_inv_smallRange221_le223 hlog
  calc (∑ ℓ ∈ smallRange221 X, kummerSignedDev220 X ℓ k)
      ≤ ∑ ℓ ∈ smallRange221 X, ((X : ℝ) * (ℓ : ℝ)⁻¹ + 2) :=
        Finset.sum_le_sum hterm
    _ = (X : ℝ) * (∑ ℓ ∈ smallRange221 X, (ℓ : ℝ)⁻¹) +
          2 * ((smallRange221 X).card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (X : ℝ) * (1 + Real.log (Real.log (X : ℝ)) / 4) +
          4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
        have h1 := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg X)
        linarith [h1, hcard]

/-- **Exact gap of the trivial scale (Phase 223, Tier A identity):**
`X·(1 + (loglog X)/4) = ((log X)²·(1 + (loglog X)/4))·(X/(log X)²)`,
so the trivial summed bound exceeds the `SmallTranche221` target scale
by the factor `(log X)²·(1 + (loglog X)/4)` (cf. `diagScale221_eq_gap`,
Phase 221, with `1/2` in place of `1/4`). -/
theorem trivial_small_scale_eq_gap223 {X : ℕ} (hlog : 1 ≤ Real.log (X : ℝ)) :
    (X : ℝ) * (1 + Real.log (Real.log (X : ℝ)) / 4) =
      ((Real.log (X : ℝ)) ^ 2 * (1 + Real.log (Real.log (X : ℝ)) / 4)) *
        ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
  have hne : Real.log (X : ℝ) ≠ 0 := by linarith
  field_simp

/-- **Gap factor bound (Phase 223, Tier A):** for `1 ≤ log X` the trivial
excess factor is at least `(log X)²` (since `loglog X ≥ 0`); in
particular it tends to infinity, so the trivial bound cannot be
repackaged as `O(X/(log X)²)`. -/
theorem trivial_gap_factor_ge223 {X : ℕ} (hlog : 1 ≤ Real.log (X : ℝ)) :
    (Real.log (X : ℝ)) ^ 2 ≤
      (Real.log (X : ℝ)) ^ 2 * (1 + Real.log (Real.log (X : ℝ)) / 4) := by
  have hll : (0 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg hlog
  have h1 : (1 : ℝ) ≤ 1 + Real.log (Real.log (X : ℝ)) / 4 := by linarith
  calc (Real.log (X : ℝ)) ^ 2
      = (Real.log (X : ℝ)) ^ 2 * 1 := by ring
    _ ≤ (Real.log (X : ℝ)) ^ 2 *
          (1 + Real.log (Real.log (X : ℝ)) / 4) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) 2)

/-- **Uniform `(log X)^{-1/8}` gain obstruction (Phase 223, Tier A
identity):** summing a *uniform* per-level bound
`C·X/((log X)^{1/8}(log X)²)` over the `≤ 2(log X)^{1/4}` small levels
gives `(2C·X/(log X)²)·(log X)^{1/8}` — an excess factor
`(log X)^{1/8}` over the target scale. Hence the plain uniform
weakening of `DedekindNZ222` to gain `1/8` (e.g. from an `A = 1/8`
psi-level package) does not suffice by level counting; an
`ℓ`-dependent gain such as in `DedekindNZ223` is needed. -/
theorem uniform_gain_one_eighth_gap223 {X : ℕ}
    (hlog : 1 ≤ Real.log (X : ℝ)) (C : ℝ) :
    (2 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)) *
        (C * (X : ℝ) / ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) *
          (Real.log (X : ℝ)) ^ 2)) =
      (2 * C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) *
        (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) := by
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hss : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) =
      (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) *
        (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) := by
    rw [← Real.rpow_add hLpos]
    congr 1
    norm_num
  rw [hss]
  have hsne : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) ≠ 0 :=
    (Real.rpow_pos_of_pos hLpos _).ne'
  have hLne : Real.log (X : ℝ) ≠ 0 := hLpos.ne'
  field_simp

end ProofGen.Erdos479
