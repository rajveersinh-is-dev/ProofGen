module

public import ProofGen.Erdos479.Phase226FourPart
public import ProofGen.Erdos479.Phase220Cubic
public import ProofGen.Erdos479.Phase219LogPrincipal

/-!
# Erdős Problem 479: Phase 227 — attacking `FourCubicSumHyp226`

Phase 226 (`Phase226FourPart.lean`) reduced Phase 225's `FourPartHyp225 k`
exactly to the single named hypothesis

`FourCubicSumHyp226 k`: `∑_{ℓ∈levelRange169 X} ∑_{v∈μ_ℓ}(N_v − N/ℓ)²
≤ C·X√X/(log X)^6` eventually, where `N_v = residueCount221
powResidueVal169 X ℓ 4 (E4' ℓ k) v` and `N = #(apFinset169 X ℓ (E4' ℓ k))`
(primes `p ≤ X`, `p ∉ E4' ℓ k`, `2ℓ ∣ p−1`; `z_p = powResidueVal169 p ℓ 4 ∈
μ_ℓ` by `powResidueVal169_four_pow_ell223`).

This phase attacks that hypothesis along the task's route and records
precisely what is proved, what is reduced, and what remains open.  The
mathematical picture (Tier C analysis, §0 below) is the Kummer/Chebotarev
one: for odd prime `ℓ`, `M4 ℓ k = ℚ(ζ_{2ℓ}, 4^{1/(2ℓ)})` equals
`L_ℓ := ℚ(ζ_ℓ, 4^{1/ℓ})` (proved in §1 via `α ∈ Fcyc⟮α²⟯`), of degree
`ℓ(ℓ−1)` over `ℚ`, Galois over `ℚ(ζ_ℓ)` with group `μ_ℓ`; for the
*canonical* Frobenius eigenvalue symbol, `N_v` would be a Chebotarev
coset count in the fixed field `L_ℓ` of density `1/(ℓ(ℓ−1))` on the
`X/log X` scale, i.e. `N_v ~ N/ℓ`.  Two gaps separate that picture from
the tree:

* **Canonical symbol.** `powResidueVal169` is only pinned by
  `powResidueVal169_spec` (`z^{2ℓ} = 1`, `z = 1 ↔` residue, `z^ℓ = 1` for
  `a = 4`): per prime the choice among nontrivial `ℓ`-th roots is not
  identified with Frobenius in `L_ℓ/ℚ(ζ_ℓ)`.  §6 proves, for every odd
  prime `ℓ ≥ 3`, that an admissible choice satisfying the same spec
  clauses (always the primitive root `primRoot221 ℓ` off the residue
  class) has `χ²` bounded below at scale `X²/(log X)²`, hence is **not**
  `o((X/log X)²)`: fixed-`ℓ` equidistribution of all classes cannot be
  derived from the spec alone (generalising Phase 220's `ℓ = 3`
  adversarial obstruction).  What PIT *does* prove unconditionally is
  the choice-insensitive `v = 1` class (§§2–4).
* **Uniformity in `ℓ` / rate.** Fixed-field PIT (Phase 90 counting +
  Phase 79 continuation + Phase 45 isolation) is qualitative: no error
  term, and the tree's sharp width
  (`exists_sharpWidth173_unconditional219`, Phase 219) is a zero-free
  region for the **Riemann** `ζ` over `ℚ` only — there is no
  Dedekind-`ζ_K` rate for `K = M4 ℓ k`, uniform or not.  §5 therefore
  names the exact uniform input `UniformChi227 k` (per-level
  `χ²_ℓ ≤ C·X/(log X)^7` on the level range, equivalently
  `∑_{0<j<ℓ}‖S_j^{(4)}‖² ≤ C·ℓ·X/(log X)^7` by Phase 226 Parseval) and
  proves `UniformChi227 k → FourCubicSumHyp226 k` with the explicit
  threshold `(log X)^7` balancing `#levelRange169 X ≤ 2√X·log X`
  (`card_levelRange169_le`).  That hypothesis is *sufficient, not
  necessary* (Phase 226 + nonnegativity give only the weaker per-level
  `≤ C·X√X/(log X)^6`); discharging it needs a quantitative uniform
  Chebotarev/PIT for the family `L_ℓ`, absent from the tree.

## What is proved

* **Tier A (§1):** exact degree `[M4 ℓ k : ℚ] = ℓ(ℓ−1)` for every prime
  `ℓ ≥ 3` (`finrank_M4_eq_mul_sub_one227`), generalising Phase 220's
  `ℓ = 3` computation: `α = ±(α²)^{(ℓ+1)/2}/2 ∈ Fcyc⟮α²⟯` since
  `(α^ℓ)² = 4` forces `α^ℓ = ±2` and `ℓ` is odd.  In particular
  `M4 ℓ k = ℚ(ζ_ℓ, 4^{1/ℓ}) = L_ℓ` as fields (degree `ℓ·(ℓ−1)`).
* **Tier B (§§2–4):** for fixed prime `ℓ ≥ 3`, `k ≠ 0`: PIT for `M4 ℓ k`
  unconditionally (Phase 90+79); split density `1/(ℓ(ℓ−1))`; AP density
  `#apFinset169 X ℓ (E4' ℓ k)·logX/X → 1/(ℓ−1)` (PNT in APs at modulus
  `2ℓ`, exceptions `≤ 2`); the `v = 1` class density
  `N₁·logX/X → 1/(ℓ(ℓ−1))` and deviation
  `(N₁ − N/ℓ)·logX/X → 0` (`tendsto_dev_one227`), with
  `(N₁ − N/ℓ)² ≤ χ²_ℓ` (`one_sq_le_fourMuL227`).  At `ℓ = 3` recovers
  Phase 220/225's `Re S₁ = o(X/logX)`; the complementary `D²` component
  (`CubicCharSumSmall225`) remains open, exactly as in Phases 220/225.
* **Tier A (§5):** exact reduction `UniformChi227 k →
  FourCubicSumHyp226 k` (`fourCubicSumHyp226_of_uniformChi227`), the
  `j`-sum equivalent form (`uniformChi227_iff_uniformJSum227`), and the
  necessary weaker per-level bound from `FourCubicSumHyp226`.
* **Tier A obstruction (§6):** the adversarial admissible family of §0:
  its `χ²` is `≥ c_ℓ·X²/(log X)²` eventually with
  `c_ℓ = ((ℓ−2)/(2ℓ(ℓ−1)))² > 0`, so it is not `o((X/log X)²)`
  (`advFourChi227_lower_eventually227`).  Hence the canonical-symbol
  identification (reciprocity over `ℚ(ζ_ℓ)` / relative Frobenius) is a
  necessary extra ingredient for any fixed-`ℓ` full-class statement
  about `powResidueVal169`.

All new hypotheses (`UniformChi227`, `UniformJSum227`) are open/named;
Erdős 479 remains open and no infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## 1. Exact degree `[M4 ℓ k : ℚ] = ℓ(ℓ−1)` for general prime `ℓ ≥ 3` -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Exact degree `[M4 ℓ k : ℚ] = ℓ(ℓ−1)` (Phase 227, Tier A).**
Generalisation of Phase 220's `finrank_M4_three220CU` (`ℓ = 3`) to every
odd prime `ℓ ≥ 3`: with `α = alphaFa ℓ 1 k` (`α^{2ℓ} = 4` over
`Fcyc ℓ 1 k = ℚ(ζ_{2ℓ})`, degree `ℓ−1`) and `y = α²` (`y^ℓ = 4`,
`[Fcyc⟮y⟯ : Fcyc] = ℓ` by `finrank_adjoin_prime_pow_order` since `4` is
not an `ℓ`-th power in `Fcyc`), `(α^ℓ)² = 4` forces `α^ℓ = ±2`, and
`ℓ` odd (`ℓ = 2m+1`) gives `y^{m+1} = α^{ℓ+1} = α^ℓ·α = ±2α`, hence
`α = ±y^{m+1}/2 ∈ Fcyc⟮y⟯`, so `M4 ℓ k = Fcyc⟮y⟯` has degree `ℓ` over
`Fcyc`.  Total `ℓ(ℓ−1)`.  In particular `M4 ℓ k = ℚ(ζ_ℓ, 4^{1/ℓ})`
(the `α` above is a square root of `4^{1/ℓ} = y`, and `ℓ` odd puts it
back in `ℚ(ζ_ℓ, y)`). -/
theorem finrank_M4_eq_mul_sub_one227 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (_hk : k ≠ 0) :
    Module.finrank ℚ (M4 ℓ k) = ℓ * (ℓ - 1) := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  haveI : NumberField (Fcyc ℓ 1 k) := numberField_fcyc hℓ0 one_ne_zero k
  set zF : Fcyc ℓ 1 k :=
    ⟨zetaK ℓ 1 k, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ with hzF
  have hzprim : IsPrimitiveRoot zF (2 * Nat.lcm ℓ 1) :=
    isPrimitiveRoot_subtype (zetaK_prim hℓ0 one_ne_zero k)
  have hη : IsPrimitiveRoot (zF ^ 2) ℓ :=
    hzprim.pow (by rw [Nat.lcm_one_right]; omega) (by rw [Nat.lcm_one_right])
  set a : Falpha ℓ 1 k := alphaFa ℓ 1 k with hadef
  set y : Falpha ℓ 1 k := a ^ 2 with hydef
  have ha6 : a ^ (2 * ℓ) =
      algebraMap (Fcyc ℓ 1 k) (Falpha ℓ 1 k) (4 : Fcyc ℓ 1 k) :=
    alphaFa_pow_two_mul hℓ0 k
  have hy_pow : y ^ ℓ = algebraMap (Fcyc ℓ 1 k) (Falpha ℓ 1 k) (4 : Fcyc ℓ 1 k) := by
    rw [hydef, ← pow_mul]
    exact ha6
  have hy_int : IsIntegral (Fcyc ℓ 1 k) y := by
    have h1 : IsIntegral ℤ (alphaFa ℓ 1 k ^ 2) := (isIntegral_alphaFa ℓ 1 hℓ0 k).pow 2
    exact h1.tower_top
  have hfin_y : Module.finrank (Fcyc ℓ 1 k)
      (IntermediateField.adjoin (Fcyc ℓ 1 k) {y}) = ℓ := by
    rw [finrank_adjoin_prime_pow_order hℓ (by norm_num : (4 : Fcyc ℓ 1 k) ≠ 0)
      (zF ^ 2) hη hy_int hy_pow,
      ite_eq_right (not_exists_pow_four_fcyc hℓ h3 k)]
  -- `α^ℓ = ±2`, hence `α = ±y^{m+1}/2 ∈ Fcyc⟮y⟯` for `ℓ = 2m+1`.
  have h2F : algebraMap (Fcyc ℓ 1 k) (Falpha ℓ 1 k) (2 : Fcyc ℓ 1 k) =
      (2 : Falpha ℓ 1 k) := map_ofNat _ _
  have ht2 : (a ^ ℓ) ^ 2 =
      (algebraMap (Fcyc ℓ 1 k) (Falpha ℓ 1 k) (2 : Fcyc ℓ 1 k)) ^ 2 := by
    have h4 : (algebraMap (Fcyc ℓ 1 k) (Falpha ℓ 1 k) (2 : Fcyc ℓ 1 k)) ^ 2 =
        algebraMap (Fcyc ℓ 1 k) (Falpha ℓ 1 k) (4 : Fcyc ℓ 1 k) := by
      rw [← map_pow]
      norm_num
    rw [h4, ← ha6]
    ring
  obtain ⟨m, hm⟩ := hℓ.odd_of_ne_two (by omega : ℓ ≠ 2)
  have ha_mem : a ∈ IntermediateField.adjoin (Fcyc ℓ 1 k) {y} := by
    have hy_mem : y ∈ IntermediateField.adjoin (Fcyc ℓ 1 k) {y} :=
      IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
    have h2_mem : (2 : Falpha ℓ 1 k) ∈ IntermediateField.adjoin (Fcyc ℓ 1 k) {y} := by
      rw [← h2F]
      exact IntermediateField.algebraMap_mem _ _
    have hexp : 2 * (m + 1) = ℓ + 1 := by omega
    have hym : y ^ (m + 1) = a ^ ℓ * a := by
      rw [hydef, ← pow_mul, hexp, pow_add, pow_one]
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp ht2) with hpos | hneg
    · rw [h2F] at hpos
      have hya : y ^ (m + 1) = 2 * a := by rw [hym, hpos]
      have ha_eq : a = y ^ (m + 1) / 2 := by
        rw [eq_div_iff (by norm_num : (2 : Falpha ℓ 1 k) ≠ 0), hya]; ring
      rw [ha_eq]
      exact div_mem (pow_mem hy_mem (m + 1)) h2_mem
    · rw [h2F] at hneg
      have hya : y ^ (m + 1) = -(2 * a) := by rw [hym, hneg]; ring
      have ha_eq : a = (-y ^ (m + 1)) / 2 := by
        rw [eq_div_iff (by norm_num : (2 : Falpha ℓ 1 k) ≠ 0), hya]; ring
      rw [ha_eq]
      exact div_mem (neg_mem (pow_mem hy_mem (m + 1))) h2_mem
  have hadj_top : IntermediateField.adjoin (Fcyc ℓ 1 k) {y} = ⊤ := by
    apply eq_top_iff.mpr
    rw [← adjoin_alphaFa_eq_top ℓ 1 hℓ0 k]
    rw [IntermediateField.adjoin_le_iff]
    exact Set.singleton_subset_iff.mpr ha_mem
  have hfin_top : Module.finrank (Fcyc ℓ 1 k) (Falpha ℓ 1 k) = ℓ := by
    have h := hfin_y
    rw [hadj_top] at h
    simpa using h
  have hfcyc : Module.finrank ℚ (Fcyc ℓ 1 k) = ℓ - 1 := by
    rw [finrank_fcyc hℓ0 one_ne_zero k, Nat.lcm_one_right]
    exact totient_two_mul_eq_sub_one hℓ h3
  have htower : Module.finrank ℚ (Falpha ℓ 1 k) =
      Module.finrank ℚ (Fcyc ℓ 1 k) * Module.finrank (Fcyc ℓ 1 k) (Falpha ℓ 1 k) :=
    (Module.finrank_mul_finrank ℚ (Fcyc ℓ 1 k) (Falpha ℓ 1 k)).symm
  show Module.finrank ℚ (Falpha ℓ 1 k) = ℓ * (ℓ - 1)
  rw [htower, hfcyc, hfin_top, mul_comm]

/-! ## 2. Fixed-field PIT and split density at `M4 ℓ k` (general `ℓ`) -/

/-- **PIT for `M4 ℓ k`, unconditional (Phase 227, Tier B).** Phase 90
ideal counting (`θ = 1 − 1/d < 1`, any `d ≥ 1`) through Phase 79
continuation — the general-`ℓ` form of Phase 220's
`primeIdealTheoremHyp_M4_three220CU`.  No rate is asserted: the tree's
Dedekind continuation gives `ψ_K ~ x` only. -/
theorem primeIdealTheoremHyp_M4_227 {ℓ : ℕ} (_hℓ : ℓ.Prime) {k : ℤ}
    (_hk : k ≠ 0) :
    PrimeIdealTheoremHyp (M4 ℓ k) := by
  have hθ : (1 - (Module.finrank ℚ (M4 ℓ k) : ℝ)⁻¹) < 1 := by
    have hpos : (0 : ℝ) < (Module.finrank ℚ (M4 ℓ k) : ℝ) := by
      exact_mod_cast Module.finrank_pos
    have hinv : (0 : ℝ) < (Module.finrank ℚ (M4 ℓ k) : ℝ)⁻¹ := inv_pos.mpr hpos
    linarith
  exact primeIdealTheoremHyp_of_idealCountingHyp (M4 ℓ k) hθ
    (idealCountingHyp_proved (M4 ℓ k))

/-- **Split density `1/(ℓ(ℓ−1))` (Phase 227, Tier B):**
`#split in M4 ℓ k · logX/X → 1/(ℓ(ℓ−1))`, from Phase 45 isolation
(`tendsto_split_density`, `isGalois_M4`), the exact degree §1, and
Mathlib's PNT.  Qualitative only — no error term. -/
theorem tendsto_splitM4_mul_log_div227 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => ((splitPrimesLe (M4 ℓ k) X).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)))) := by
  haveI : IsGalois ℚ (M4 ℓ k) := isGalois_M4 hℓ hk
  have hden := tendsto_split_density (M4 ℓ k) (primeIdealTheoremHyp_M4_227 hℓ hk)
  rw [finrank_M4_eq_mul_sub_one227 hℓ h3 hk] at hden
  have hdegR : ((ℓ * (ℓ - 1) : ℕ) : ℝ) = (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  rw [hdegR] at hden
  have hmul := hden.mul tendsto_primeCounting_mul_log_div_nat
  have heq : (fun X : ℕ => ((splitPrimesLe (M4 ℓ k) X).card : ℝ) /
        (Nat.primeCounting X : ℝ) *
        ((Nat.primeCounting X : ℝ) * Real.log (X : ℝ) / (X : ℝ))) =ᶠ[Filter.atTop]
      (fun X : ℕ => ((splitPrimesLe (M4 ℓ k) X).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with X hX2
    have hπpos : (0 : ℝ) < (Nat.primeCounting X : ℝ) := by
      have h1 : Nat.primeCounting 2 = 1 := by decide
      have h2 := Nat.monotone_primeCounting hX2
      rw [h1] at h2
      exact_mod_cast h2
    have hxne : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
    field_simp
  have hlim := Filter.Tendsto.congr' heq (by simpa using hmul)
  simpa only [one_div, mul_inv_rev] using hlim

/-- **Nonexceptional split density (Phase 227, Tier B):** removing the
`≤ 2` exceptions `E4' ℓ k` (`E4'_subset`) changes the scaled count by
`O(logX/X) → 0`. -/
theorem tendsto_splitM4_sdiff_mul_log_div227 {ℓ : ℕ} (hℓ : ℓ.Prime)
    (h3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)))) := by
  have hE2 : (E4' ℓ k).card ≤ 2 := by
    calc (E4' ℓ k).card ≤ ({2, ℓ} : Finset ℕ).card :=
          Finset.card_le_card (E4'_subset hℓ hk)
      _ ≤ 2 := by
          have h := Finset.card_insert_le (a := 2) (s := ({ℓ} : Finset ℕ))
          simpa using h
  have hdiff_bound : ∀ X : ℕ,
      (0 : ℝ) ≤ ((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
          (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) ∧
        ((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
          (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) ≤ 2 := by
    intro X
    have hcard : (splitPrimesLe (M4 ℓ k) X).card =
        (splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card +
          (splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card :=
      (Finset.card_sdiff_add_card_inter _ _).symm
    have hinter : (splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card ≤ 2 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) hE2
    constructor
    · have hR : (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) ≤
          ((splitPrimesLe (M4 ℓ k) X).card : ℝ) := by
        rw [hcard]; exact_mod_cast Nat.le_add_right _ _
      linarith
    · have hR : ((splitPrimesLe (M4 ℓ k) X).card : ℝ) =
          (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) +
            (((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) := by
        exact_mod_cast hcard
      have hR2 : (((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) ≤ 2 := by
        exact_mod_cast hinter
      linarith
  have hlogdiv : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hdiff : Filter.Tendsto
      (fun X : ℕ => (((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
          (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ))) *
        Real.log (X : ℝ) / (X : ℝ)) Filter.atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hlogdiv.const_mul 2)
    · filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
      have hlognn : (0 : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hX1)
      exact div_nonneg (mul_nonneg (hdiff_bound X).1 hlognn) hXpos.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
      have hlognn : (0 : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hX1)
      have hle2 : (((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
            (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ))) *
          Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right (hdiff_bound X).2 hlognn
      calc (((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
              (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ))) *
            Real.log (X : ℝ) / (X : ℝ)
          ≤ (2 * Real.log (X : ℝ)) / (X : ℝ) :=
            div_le_div_of_nonneg_right hle2 hXpos.le
        _ = 2 * (Real.log (X : ℝ) / (X : ℝ)) := by ring
  have hsub := (tendsto_splitM4_mul_log_div227 hℓ h3 hk).sub hdiff
  have hsub' : Filter.Tendsto
      (fun X : ℕ => ((splitPrimesLe (M4 ℓ k) X).card : ℝ) *
          Real.log (X : ℝ) / (X : ℝ) -
        (((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
          (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ))) *
          Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)))) := by
    simpa using hsub
  refine hsub'.congr (fun X => ?_)
  ring

/-! ## 3. AP density at general modulus `2ℓ` (fixed `ℓ`) -/

/-- Primes `p ≤ X` with `p ≡ 1 [MOD 2ℓ]` (the Mathlib PNT-in-AP finset
at `q = 2ℓ`, `a = 1`; generalises Phase 170's `apMod6Finset170`). -/
def apModFinset227 (X ℓ : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 X).filter (fun p => p.Prime ∧ p ≡ 1 [MOD 2 * ℓ])

theorem mem_apModFinset227 {X ℓ p : ℕ} :
    p ∈ apModFinset227 X ℓ ↔
      0 < p ∧ p ≤ X ∧ p.Prime ∧ p ≡ 1 [MOD 2 * ℓ] := by
  simp only [apModFinset227, Finset.mem_filter, Finset.mem_Ioc, and_assoc]

/-- **Exception comparison (general `ℓ`):** the mod-`2ℓ` AP count exceeds
`apFinset169 X ℓ (E4' ℓ k)` by at most the exceptions `|E4' ℓ k| ≤ 2`. -/
theorem card_apModFinset227_le {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    (X : ℕ) :
    (apModFinset227 X ℓ).card ≤
      (apFinset169 X ℓ (E4' ℓ k)).card + 2 := by
  have hsub : apModFinset227 X ℓ ⊆ apFinset169 X ℓ (E4' ℓ k) ∪ E4' ℓ k := by
    intro p hp
    obtain ⟨-, hpX, hpprime, hmod⟩ := mem_apModFinset227.mp hp
    by_cases hpE : p ∈ E4' ℓ k
    · exact Finset.mem_union_right _ hpE
    · refine Finset.mem_union_left _ (mem_apFinset169.mpr
        ⟨hpprime.two_le, hpX, hpprime, hpE, ?_⟩)
      exact (Nat.modEq_iff_dvd' hpprime.pos).mp hmod.symm
  have hE2 : (E4' ℓ k).card ≤ 2 := by
    calc (E4' ℓ k).card ≤ ({2, ℓ} : Finset ℕ).card :=
          Finset.card_le_card (E4'_subset hℓ hk)
      _ ≤ 2 := by
          have h := Finset.card_insert_le (a := 2) (s := ({ℓ} : Finset ℕ))
          simpa using h
  calc (apModFinset227 X ℓ).card
      ≤ (apFinset169 X ℓ (E4' ℓ k) ∪ E4' ℓ k).card :=
        Finset.card_le_card hsub
    _ ≤ (apFinset169 X ℓ (E4' ℓ k)).card + (E4' ℓ k).card :=
        Finset.card_union_le _ _
    _ ≤ (apFinset169 X ℓ (E4' ℓ k)).card + 2 := Nat.add_le_add_left hE2 _

/-- **PNT in APs at modulus `2ℓ`, residue 1 (Phase 227, Tier B):**
`#{p ≤ X : p ≡ 1 (2ℓ)} · logX/X → 1/φ(2ℓ) = 1/(ℓ−1)`. -/
theorem tendsto_apModFinset227_mul_log_div227 {ℓ : ℕ} (hℓ : ℓ.Prime)
    (h3 : 3 ≤ ℓ) :
    Filter.Tendsto
      (fun X : ℕ => ((apModFinset227 X ℓ).card : ℝ) * Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / ((ℓ : ℝ) - 1))) := by
  haveI : NeZero (2 * ℓ) := ⟨by have := hℓ.pos; omega⟩
  have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 2 * ℓ) (a := 1)
    (Nat.coprime_one_left _)).comp tendsto_natCast_atTop_atTop
  have htot : (2 * ℓ).totient = ℓ - 1 := totient_two_mul_eq_sub_one hℓ h3
  have hcast : (((ℓ - 1 : ℕ) : ℝ)) = (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  simpa only [apModFinset227, Nat.floor_natCast, htot, hcast, Function.comp_def,
    one_div] using h

/-- **AP density at general `ℓ` (Phase 227, Tier B):**
`#apFinset169 X ℓ (E4' ℓ k) · logX/X → 1/(ℓ−1)`, from the mod-`2ℓ`
density minus `≤ 2` exceptions.  generalises Phase 170's
`tendsto_apFinset169_three170`. -/
theorem tendsto_apFinset227 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ}
    (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / ((ℓ : ℝ) - 1))) := by
  have hdiff_bound : ∀ X : ℕ,
      (0 : ℝ) ≤ ((apModFinset227 X ℓ).card : ℝ) -
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ∧
        ((apModFinset227 X ℓ).card : ℝ) -
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ≤ 2 := by
    intro X
    have hle : (apModFinset227 X ℓ).card ≤
        (apFinset169 X ℓ (E4' ℓ k)).card + 2 :=
      card_apModFinset227_le hℓ hk X
    have hnn : (apFinset169 X ℓ (E4' ℓ k)).card ≤ (apModFinset227 X ℓ).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨-, hpX, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
      refine mem_apModFinset227.mpr ⟨hpprime.pos, hpX, hpprime, ?_⟩
      exact ((Nat.modEq_iff_dvd' hpprime.pos).mpr hdvd).symm
    constructor
    · have hR : (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) ≤
          ((apModFinset227 X ℓ).card : ℝ) := by exact_mod_cast hnn
      linarith
    · have hR : ((apModFinset227 X ℓ).card : ℝ) ≤
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) + 2 := by exact_mod_cast hle
      linarith
  have hlogdiv : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hdiff : Filter.Tendsto
      (fun X : ℕ => (((apModFinset227 X ℓ).card : ℝ) -
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) *
        Real.log (X : ℝ) / (X : ℝ)) Filter.atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hlogdiv.const_mul 2)
    · filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
      have hlognn : (0 : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hX1)
      exact div_nonneg (mul_nonneg (hdiff_bound X).1 hlognn) hXpos.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
      have hlognn : (0 : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hX1)
      have hle2 : (((apModFinset227 X ℓ).card : ℝ) -
            ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) *
          Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right (hdiff_bound X).2 hlognn
      calc (((apModFinset227 X ℓ).card : ℝ) -
              ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) *
            Real.log (X : ℝ) / (X : ℝ)
          ≤ (2 * Real.log (X : ℝ)) / (X : ℝ) :=
            div_le_div_of_nonneg_right hle2 hXpos.le
        _ = 2 * (Real.log (X : ℝ) / (X : ℝ)) := by ring
  have hsub := (tendsto_apModFinset227_mul_log_div227 hℓ h3).sub hdiff
  have hsub' : Filter.Tendsto
      (fun X : ℕ => ((apModFinset227 X ℓ).card : ℝ) * Real.log (X : ℝ) / (X : ℝ) -
        (((apModFinset227 X ℓ).card : ℝ) -
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)) *
          Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / ((ℓ : ℝ) - 1))) := by
    simpa using hsub
  refine hsub'.congr (fun X => ?_)
  ring

/-! ## 4. The `v = 1` class at fixed `ℓ`: density and deviation `o(X/log X)` -/

/-- On the AP finset, `z_p = 1` iff the Kummer condition
`4^{(p−1)/(2ℓ)} = 1` holds (spec clause 2). -/
theorem apFinset227_filter_one_eq {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (X : ℕ) :
    (apFinset169 X ℓ (E4' ℓ k)).filter
        (fun p => powResidueVal169 p ℓ (4 : ℤ) = 1) =
      (apFinset169 X ℓ (E4' ℓ k)).filter
        (fun p => (((4 : ℤ)) : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1) := by
  apply Finset.filter_congr
  intro p hp
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ha : (((4 : ℤ)) : ZMod p) ≠ 0 :=
    four_intCast_ne_zero_of_not_mem_E4' hℓ k hpprime hpE
  exact (powResidueVal169_spec p ℓ (4 : ℤ) hℓ.pos hpprime hdvd ha).2.1

/-- **The `v = 1` fibre is the nonexceptional split set (Phase 227):**
`N₁(X) = #(splitPrimesLe (M4 ℓ k) X \ E4' ℓ k)`, for every prime `ℓ`. -/
theorem residueCount221_powResidueVal169_one227 {ℓ : ℕ} (hℓ : ℓ.Prime)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 1 =
      (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) := by
  unfold residueCount221
  rw [apFinset227_filter_one_eq hℓ X, ← splitPrimesLe_M4_sdiff_eq169 hℓ hk X]

/-- **Density of the `v = 1` class (Phase 227, Tier B):**
`N₁·logX/X → 1/(ℓ(ℓ−1))` for fixed prime `ℓ ≥ 3`. -/
theorem tendsto_residueCount_one227 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 1 *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)))) := by
  have heq : (fun X : ℕ => residueCount221 powResidueVal169 X ℓ (4 : ℤ)
        (E4' ℓ k) 1 * Real.log (X : ℝ) / (X : ℝ)) =
      (fun X : ℕ => (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) *
        Real.log (X : ℝ) / (X : ℝ)) := by
    funext X
    rw [residueCount221_powResidueVal169_one227 hℓ hk X]
  rw [heq]
  exact tendsto_splitM4_sdiff_mul_log_div227 hℓ h3 hk

/-- **Fixed-`ℓ` `v = 1` deviation is `o(X/log X)` (Phase 227, Tier B):**
`(N₁ − N/ℓ)·logX/X → 0`.  This is the choice-insensitive part of
fixed-`ℓ` equidistribution: PIT at the fixed field `M4 ℓ k` (density
`1/(ℓ(ℓ−1))`) against the AP density `1/(ℓ−1)`.  At `ℓ = 3` it is
Phase 220's `Re S₁ = o(X/logX)` in fibre form.  No rate beyond `o(·)`
is available (qualitative PIT; the Phase 219 sharp width is for the
Riemann `ζ` only). -/
theorem tendsto_dev_one227 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ}
    (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => (residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 1 -
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 0) := by
  have h3R : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
  have hℓne : (ℓ : ℝ) ≠ 0 := by linarith
  have hℓ1ne : ((ℓ : ℝ) - 1) ≠ 0 := by linarith
  have hlim := (tendsto_residueCount_one227 hℓ h3 hk).sub
    ((tendsto_apFinset227 hℓ h3 hk).div_const (ℓ : ℝ))
  have hval : (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) -
      (1 / ((ℓ : ℝ) - 1)) / (ℓ : ℝ) = 0 := by
    field_simp
    ring
  refine (hval ▸ hlim).congr (fun X => ?_)
  ring

/-- **The `v = 1` deviation square is one summand of `χ²_ℓ` (Phase 227,
Tier A):** `(N₁ − N/ℓ)² ≤ fourMuLChiSq226 X ℓ k`, since `1 ∈ μ_ℓ`.
Hence the proved `o(X/log X)` deviation bounds this component; the
remaining components (`v ≠ 1`) are §6's gap. -/
theorem one_sq_le_fourMuL227 {ℓ : ℕ} (hℓ : ℓ.Prime) (X : ℕ) (k : ℤ) :
    (residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 1 -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) ^ 2 ≤
      fourMuLChiSq226 X ℓ k := by
  have hmem : (1 : ℂ) ∈ rootsOfUnityFinset221 ℓ := by
    unfold rootsOfUnityFinset221
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hℓ.pos, by simp⟩
  unfold fourMuLChiSq226 chiSqMuL226
  exact Finset.single_le_sum (f := fun v =>
    (residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v -
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) ^ 2)
    (fun v _ => sq_nonneg _) hmem

/-! ## 5. Exact reduction to a uniform-in-`ℓ` PIT input (named threshold) -/

/-- **Uniform per-level `χ²` bound (Phase 227; open/named):** on the level
range `ℓ ≤ √X·log X`, each `χ²_ℓ ≤ C·X/(log X)^7`.  This is the
uniform-in-`ℓ` Chebotarev/PIT input in `χ²` form: by Phase 226 Parseval
it is equivalent to the Hecke-sum bound
`∑_{0<j<ℓ}‖S_j^{(4)}‖² ≤ C·ℓ·X/(log X)^7` (`UniformJSum227`), i.e. a
quantitative equidistribution of the Frobenius classes in
`L_ℓ = ℚ(ζ_ℓ, 4^{1/ℓ})/ℚ(ζ_ℓ)` uniform for `ℓ ≤ √X·log X`.  The tree has
only qualitative fixed-field PIT (Phase 90+79+45) and a Riemann-`ζ`
sharp width over `ℚ` (`exists_sharpWidth173_unconditional219`), so this
strength — Dedekind-`ζ_{L_ℓ}` rate with uniformity in the degree
`ℓ(ℓ−1)` growing field — is absent; it is the precise gap. -/
def UniformChi227 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ ∈ levelRange169 X,
    fourMuLChiSq226 X ℓ k ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 7

/-- **Exact reduction (Phase 227, Tier A):** `UniformChi227 k →
FourCubicSumHyp226 k`, with constant `2C`: sum the per-level bound over
`#levelRange169 X ≤ 2√X·log X` (`card_levelRange169_le`):
`2√X·logX · C·X/(logX)^7 = 2C·X√X/(logX)^6`.  The threshold exponent
`7 = 6 + 1` exactly absorbs the `log X` factor in the level count. -/
theorem fourCubicSumHyp226_of_uniformChi227 {k : ℤ} (h : UniformChi227 k) :
    FourCubicSumHyp226 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨2 * C, by linarith, max X₀ 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := le_trans (le_max_left X₀ 16) hX
  have hX16 : 16 ≤ X := le_trans (le_max_right X₀ 16) hX
  have hlog1 : 1 ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hlogne : Real.log (X : ℝ) ≠ 0 := hlogpos.ne'
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hscale : (0 : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 7 :=
    div_nonneg (mul_nonneg hC.le hXnn) (pow_nonneg hlogpos.le 7)
  calc (∑ ℓ ∈ levelRange169 X, fourMuLChiSq226 X ℓ k)
      ≤ ∑ _ℓ ∈ levelRange169 X, C * (X : ℝ) / (Real.log (X : ℝ)) ^ 7 :=
        Finset.sum_le_sum fun ℓ hℓ => hb X hX₀ ℓ hℓ
    _ = ((levelRange169 X).card : ℝ) * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 7) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
          (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 7) :=
        mul_le_mul_of_nonneg_right (card_levelRange169_le X hX16) hscale
    _ = (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
          (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 7) := rfl
    _ = (2 * C) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
        have h7 : (Real.log (X : ℝ)) ^ 7 = (Real.log (X : ℝ)) ^ 6 * Real.log (X : ℝ) := by
          ring
        calc (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
              (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 7)
            = ((2 * C) * (X : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) /
                (Real.log (X : ℝ)) ^ 7 := by ring
          _ = (2 * C) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
              rw [h7, mul_div_mul_right _ _ hlogne]

/-- **Necessary per-level bound (Phase 227, Tier A):** each summand is at
most the sum, so `FourCubicSumHyp226 k` implies the weaker per-level
`χ²_ℓ ≤ C·X√X/(log X)^6`.  Hence `UniformChi227` (per-level
`C·X/(log X)^7`) is sufficient but stronger than necessary by the factor
`√X·log X`; the exact summed statement is the averaged input. -/
theorem fourMuLChiSq226_le_of_fourCubicSum227 {k : ℤ}
    (h : FourCubicSumHyp226 k) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ ∈ levelRange169 X,
      fourMuLChiSq226 X ℓ k ≤
        C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX ℓ hℓ => ?_⟩
  refine le_trans ?_ (hb X hX)
  exact Finset.single_le_sum (f := fun ℓ => fourMuLChiSq226 X ℓ k)
    (fun ℓ _ => chiSqMuL226_nonneg _ _ _ _ _) hℓ

/-- **Hecke-sum form of the uniform input (Phase 227; open/named):**
`∑_{0<j<ℓ}‖S_j^{(4)}‖² ≤ C·ℓ·X/(log X)^7` on the level range. -/
def UniformJSum227 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ ∈ levelRange169 X,
    cubicSumFour226 X ℓ k ≤ C * (ℓ : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 7

/-- **`UniformChi227` iff its `j`-sum form (Phase 227, Tier A):** Phase
226 Parseval (`fourMuLChiSq226_eq_linv_cubicSum226`) with the same
constant and threshold. -/
theorem uniformChi227_iff_uniformJSum227 {k : ℤ} :
    UniformChi227 k ↔ UniformJSum227 k := by
  have hkey : ∀ (X : ℕ) (ℓ : ℕ), ℓ.Prime →
      cubicSumFour226 X ℓ k = (ℓ : ℝ) * fourMuLChiSq226 X ℓ k := by
    intro X ℓ hℓp
    have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.pos.ne'
    have hId := fourMuLChiSq226_eq_linv_cubicSum226 hℓp k X
    calc cubicSumFour226 X ℓ k
        = (ℓ : ℝ) * ((ℓ : ℝ)⁻¹ * cubicSumFour226 X ℓ k) := by
          rw [← mul_assoc, mul_inv_cancel₀ hℓR, one_mul]
      _ = (ℓ : ℝ) * fourMuLChiSq226 X ℓ k := by rw [← hId]
  constructor
  · rintro ⟨C, hC, X₀, hb⟩
    refine ⟨C, hC, X₀, fun X hX ℓ hℓ => ?_⟩
    have hℓp : ℓ.Prime := (mem_levelRange169.mp hℓ).2.2.1
    refine le_trans (le_of_eq (hkey X ℓ hℓp)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left (hb X hX ℓ hℓ)
      (Nat.cast_nonneg ℓ)) (le_of_eq ?_)
    ring
  · rintro ⟨C, hC, X₀, hb⟩
    refine ⟨C, hC, X₀, fun X hX ℓ hℓ => ?_⟩
    have hℓp : ℓ.Prime := (mem_levelRange169.mp hℓ).2.2.1
    have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.pos.ne'
    have hId := fourMuLChiSq226_eq_linv_cubicSum226 hℓp k X
    refine le_trans (le_of_eq hId) ?_
    refine le_trans (mul_le_mul_of_nonneg_left (hb X hX ℓ hℓ)
      (inv_nonneg.mpr (Nat.cast_nonneg ℓ))) (le_of_eq ?_)
    have e1 : (ℓ : ℝ)⁻¹ * (C * (ℓ : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 7) =
        ((ℓ : ℝ)⁻¹ * (ℓ : ℝ)) * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 7) := by ring
    rw [e1, inv_mul_cancel₀ hℓR, one_mul]

/-! ## 6. Adversarial admissible choice: spec alone cannot give fixed-`ℓ` equidistribution -/

/-- The adversarial admissible value at general prime `ℓ`: `1` on Kummer
residues, the fixed primitive root `primRoot221 ℓ` off them.  It satisfies
the same spec clauses as `powResidueVal169` (`z^ℓ = 1` on the AP finset,
`z = 1 ↔` residue) — cf. Phase 220's `advCubeVal220` at `ℓ = 3`. -/
noncomputable def advFourVal227 (p ℓ : ℕ) (_a : ℤ) : ℂ :=
  if (((4 : ℤ)) : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 then 1 else primRoot221 ℓ

theorem primRoot221_ne_one227 {ℓ : ℕ} (hℓ : ℓ.Prime) :
    primRoot221 ℓ ≠ 1 :=
  (primRoot221_isPrimitive (by have := hℓ.two_le; omega)).ne_one
    (by have := hℓ.two_le; omega)

theorem advFourVal227_eq_one_iff227 {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} {X p : ℕ}
    (_hp : p ∈ apFinset169 X ℓ (E4' ℓ k)) :
    advFourVal227 p ℓ (4 : ℤ) = 1 ↔
      (((4 : ℤ)) : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 := by
  by_cases hcond : (((4 : ℤ)) : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1
  · unfold advFourVal227
    rw [ite_eq_left hcond]
    exact ⟨fun _ => hcond, fun _ => rfl⟩
  · unfold advFourVal227
    rw [ite_eq_right hcond]
    exact ⟨fun h => absurd h (primRoot221_ne_one227 hℓ),
      fun h => absurd h hcond⟩

theorem advFourVal227_eq_prim_iff227 {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} {X p : ℕ}
    (_hp : p ∈ apFinset169 X ℓ (E4' ℓ k)) :
    advFourVal227 p ℓ (4 : ℤ) = primRoot221 ℓ ↔
      ¬ (((4 : ℤ)) : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 := by
  by_cases hcond : (((4 : ℤ)) : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1
  · unfold advFourVal227
    rw [ite_eq_left hcond]
    exact ⟨fun h => absurd h.symm (primRoot221_ne_one227 hℓ),
      fun h => absurd hcond h⟩
  · unfold advFourVal227
    rw [ite_eq_right hcond]
    exact ⟨fun _ => hcond, fun _ => rfl⟩

/-- **Adversarial primitive-class count (Phase 227, Tier A):**
`N_ζ^{adv} = N − N₁` exactly, since on the AP finset
`advFourVal227 = primRoot221 ℓ ↔` non-residue. -/
theorem residueCount221_advFourVal227_prim227 {ℓ : ℕ} (hℓ : ℓ.Prime)
    {k : ℤ} (_hk : k ≠ 0) (X : ℕ) :
    residueCount221 advFourVal227 X ℓ (4 : ℤ) (E4' ℓ k) (primRoot221 ℓ) =
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) -
        residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 1 := by
  have hfilter : (apFinset169 X ℓ (E4' ℓ k)).filter
        (fun p => advFourVal227 p ℓ (4 : ℤ) = primRoot221 ℓ) =
      (apFinset169 X ℓ (E4' ℓ k)).filter
        (fun p => ¬ (((4 : ℤ)) : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1) :=
    Finset.filter_congr fun p hp => advFourVal227_eq_prim_iff227 hℓ hp
  have hcardR : (((apFinset169 X ℓ (E4' ℓ k)).filter
        (fun p => (((4 : ℤ)) : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1)).card : ℝ) +
      (((apFinset169 X ℓ (E4' ℓ k)).filter
        (fun p => ¬ (((4 : ℤ)) : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1)).card : ℝ) =
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not
      (s := apFinset169 X ℓ (E4' ℓ k))
      (p := fun p => (((4 : ℤ)) : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1)
  have hzR : (((apFinset169 X ℓ (E4' ℓ k)).filter
        (fun p => (((4 : ℤ)) : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1)).card : ℝ) =
      (((apFinset169 X ℓ (E4' ℓ k)).filter
        (fun p => powResidueVal169 p ℓ (4 : ℤ) = 1)).card : ℝ) := by
    rw [apFinset227_filter_one_eq hℓ X]
  unfold residueCount221
  rw [hfilter]
  linarith [hcardR, hzR]

/-- The adversarial `χ²` statistic at level `ℓ` (Phase 227). -/
noncomputable def advFourChi227 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  chiSqMuL226 advFourVal227 X ℓ (4 : ℤ) (E4' ℓ k)

/-- The adversarial primitive-class deviation square is one summand of
the adversarial `χ²` (Phase 227, Tier A). -/
theorem adv_prim_sq_le227 {ℓ : ℕ} (hℓ : ℓ.Prime) (X : ℕ) (k : ℤ) :
    (residueCount221 advFourVal227 X ℓ (4 : ℤ) (E4' ℓ k) (primRoot221 ℓ) -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) ^ 2 ≤
      advFourChi227 X ℓ k := by
  have hmem : primRoot221 ℓ ∈ rootsOfUnityFinset221 ℓ := by
    unfold rootsOfUnityFinset221
    exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr
      (by have := hℓ.two_le; omega), pow_one _⟩
  unfold advFourChi227 chiSqMuL226
  exact Finset.single_le_sum (f := fun v =>
    (residueCount221 advFourVal227 X ℓ (4 : ℤ) (E4' ℓ k) v -
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) ^ 2)
    (fun v _ => sq_nonneg _) hmem

/-- **Adversarial deviation density (Phase 227, Tier B):**
`(N_ζ^{adv} − N/ℓ)·logX/X → (ℓ−2)/(ℓ(ℓ−1)) > 0` for `ℓ ≥ 3`, from
`N_ζ^{adv} = N − N₁` and §§3–4.  The primitive class swallows all
non-residues, so it is *not* `~ N/ℓ`. -/
theorem tendsto_adv_dev227 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ}
    (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => (residueCount221 advFourVal227 X ℓ (4 : ℤ) (E4' ℓ k)
            (primRoot221 ℓ) -
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (((ℓ : ℝ) - 2) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)))) := by
  have h3R : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
  have hℓne : (ℓ : ℝ) ≠ 0 := by linarith
  have hℓ1ne : ((ℓ : ℝ) - 1) ≠ 0 := by linarith
  have heq : (fun X : ℕ => (residueCount221 advFourVal227 X ℓ (4 : ℤ)
          (E4' ℓ k) (primRoot221 ℓ) -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) *
      Real.log (X : ℝ) / (X : ℝ)) =
    (fun X : ℕ => ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ) -
      residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 1 *
        Real.log (X : ℝ) / (X : ℝ) -
      (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) * Real.log (X : ℝ) / (X : ℝ)) /
        (ℓ : ℝ)) := by
    funext X
    rw [residueCount221_advFourVal227_prim227 hℓ hk X]
    ring
  rw [heq]
  have hlim := ((tendsto_apFinset227 hℓ h3 hk).sub
    (tendsto_residueCount_one227 hℓ h3 hk)).sub
    ((tendsto_apFinset227 hℓ h3 hk).div_const (ℓ : ℝ))
  have hval : (1 / ((ℓ : ℝ) - 1)) - (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) -
      (1 / ((ℓ : ℝ) - 1)) / (ℓ : ℝ) =
      ((ℓ : ℝ) - 2) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
    field_simp
    ring
  exact hval ▸ hlim

/-- **Adversarial `χ²` lower bound (Phase 227, Tier A obstruction):**
`advFourChi227 X ℓ k ≥ ((ℓ−2)/(2ℓ(ℓ−1)))² · X²/(log X)²` eventually.
Hence the adversarial `χ²` is not `o((X/log X)²)`: no fixed-`ℓ`
equidistribution of all classes follows from `powResidueVal169_spec`
alone — the canonical Frobenius identification in
`L_ℓ/ℚ(ζ_ℓ)` is necessary.  (This is about admissible choices in
general; `powResidueVal169` itself is one opaque choice, so its
`χ²` equidistribution remains open, not disproved.) -/
theorem advFourChi227_lower_eventually227 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) :
    ∃ X₁ : ℕ, ∀ X ≥ X₁,
      (((ℓ : ℝ) - 2) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1))) ^ 2 * (X : ℝ) ^ 2 /
          (Real.log (X : ℝ)) ^ 2 ≤
        advFourChi227 X ℓ k := by
  have h3R : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
  set c : ℝ := ((ℓ : ℝ) - 2) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) with hcdef
  have hcpos : 0 < c := by
    rw [hcdef]
    exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have ht := tendsto_adv_dev227 hℓ h3 hk
  rw [← hcdef] at ht
  have hev := ht.eventually (Ioi_mem_nhds (half_lt_self hcpos))
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    (hev.and (Filter.eventually_ge_atTop 2))
  refine ⟨max X₁ 2, fun X hX => ?_⟩
  have hX₁X : X₁ ≤ X := le_trans (le_max_left X₁ 2) hX
  have hX2 : 2 ≤ X := le_trans (le_max_right X₁ 2) hX
  obtain ⟨hgt, -⟩ := hX₁ X hX₁X
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hdev : (c / 2) * (X : ℝ) / Real.log (X : ℝ) ≤
      residueCount221 advFourVal227 X ℓ (4 : ℤ) (E4' ℓ k) (primRoot221 ℓ) -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ) := by
    rw [div_le_iff₀ hlogpos]
    have hlt2 : (c / 2) * (X : ℝ) <
        (residueCount221 advFourVal227 X ℓ (4 : ℤ) (E4' ℓ k) (primRoot221 ℓ) -
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) *
          Real.log (X : ℝ) :=
      (lt_div_iff₀ hXpos).mp hgt
    linarith [hlt2.le]
  have hsq : ((c / 2) * (X : ℝ) / Real.log (X : ℝ)) ^ 2 ≤
      (residueCount221 advFourVal227 X ℓ (4 : ℤ) (E4' ℓ k) (primRoot221 ℓ) -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) ^ 2 :=
    pow_le_pow_left₀
      (div_nonneg (mul_nonneg (by linarith [hcpos]) hXpos.le) hlogpos.le)
      hdev 2
  have heqdiv : ((ℓ : ℝ) - 2) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1)) = c / 2 := by
    rw [hcdef, div_div]
    congr 1
    ring
  have hgen : ((c / 2) * (X : ℝ) / Real.log (X : ℝ)) ^ 2 =
      (c / 2) ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by
    rw [div_pow, mul_pow]
  calc (((ℓ : ℝ) - 2) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1))) ^ 2 * (X : ℝ) ^ 2 /
        (Real.log (X : ℝ)) ^ 2
      = ((c / 2) * (X : ℝ) / Real.log (X : ℝ)) ^ 2 := by
        rw [heqdiv]
        exact hgen.symm
    _ ≤ advFourChi227 X ℓ k :=
        le_trans hsq (adv_prim_sq_le227 hℓ X k)

/-- **Adversarial `χ²` is not `o((X/log X)²)` (Phase 227):** immediate
from the lower bound with positive constant
`((ℓ−2)/(2ℓ(ℓ−1)))²`. -/
theorem advFourChi227_not_tendsto_zero227 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) :
    ¬ Filter.Tendsto
      (fun X : ℕ => advFourChi227 X ℓ k * (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2)
      Filter.atTop (𝓝 0) := by
  intro h
  obtain ⟨X₁, hX₁⟩ := advFourChi227_lower_eventually227 hℓ h3 hk
  have h3R : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
  set c : ℝ := (((ℓ : ℝ) - 2) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1))) ^ 2 with hcdef
  have hcpos : 0 < c := by
    rw [hcdef]
    exact pow_pos (div_pos (by linarith)
      (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))) 2
  have hev := h.eventually (Iio_mem_nhds hcpos)
  obtain ⟨X, hlt, hXge⟩ := (hev.and
    (Filter.eventually_ge_atTop (max X₁ 2))).exists
  have hX₁X : X₁ ≤ X := le_trans (le_max_left X₁ 2) hXge
  have hX2 : 2 ≤ X := le_trans (le_max_right X₁ 2) hXge
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlb := hX₁ X hX₁X
  have hsc : c ≤ advFourChi227 X ℓ k * (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hlb
      (div_nonneg (pow_nonneg hlogpos.le 2) (pow_nonneg hXpos.le 2))
    have heq : (c * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) *
        ((Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2) = c := by
      field_simp
    rw [heq] at hmul
    rw [← mul_div_assoc] at hmul
    exact hmul
  linarith [hsc, hlt]

end ProofGen.Erdos479
