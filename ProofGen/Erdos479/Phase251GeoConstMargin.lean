module

public import ProofGen.Erdos479.Phase237RefuteFourB
public import ProofGen.Erdos479.Phase230GeoConst

/-!
# Erdős Problem 479: Phase 251 — the GeoConst margin at `k = 4`

## What this file does

`KummerSignedRemainderGeoConst229 4` (called `GeoConst229 4` in the
research memos) is the one terminal Kummer input that is *not* refuted at
`k = 4` (`research/wave5/DISC_H_path.md` §1.6, item 4).  This file pins
down its exact margin and isolates the remaining open question.

The bundled input asks for a sector margin `δ > 0` carrying the FinPass
lower bound `(δ/2)·π(X) ≤ #finPass` at every large cutoff, and a signed
remainder constant `0 < c < δ/4` along a geometric subsequence.  On the
other hand `eventually_kummerSignedDev220_three_four237B`
(`Phase237RefuteFourB`) proves the eventual lower bound
`X/(24 log X) ≤ kummerSignedDev220 X 3 4`.  Since `3` is a summand of the
Phase 229 level sum (`three_mem_levelRange237B`) and every summand is
nonnegative, the whole sum is `≥ X/(24 log X)`, so comparing with
`c·X/log X` gives:

* `1/24 ≤ c` (`one_div_24_le_of_geoConstAt229_four`), and hence
* `δ > 1/6` (`geoConst229_four_margin251`), i.e. the FinPass density in
  π-units `μ = δ/2` must exceed `1/12`.

The exact open input is named `FinPassDensityFour251`: the FinPass
density at `k = 4` is above `1/12`.  It is exactly the margin part of the
bundle (`finPassDensityFour251_iff_margin251`), and it is the only
remaining escape of the last master at `k = 4`: `¬ FinPassDensityFour251`
refutes `KummerSignedRemainderGeoConst229 4`
(`not_geoConst229_four_of_not_finPassDensityFour251`,
`not_geoConst229_four_of_finPass_margin251`).  The signed half stays open
separately: the full bundle is exactly the conjunction of the signed
geometric bound at some `c ≥ 1/24` and the FinPass margin at some
`δ > 1/6` with `c < δ/4` (`geoConst229_four_iff_margin251`).

## Status

`FinPassDensityFour251` is an **open, named** proposition (a definition,
never an axiom).  Erdős 479 is **OPEN**: no infinitude of any `A(k)` is
claimed here.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 0. The signed deviation is nonnegative -/

/-- `kummerSignedDev220` is a sum of two absolute values, hence `≥ 0`. -/
theorem kummerSignedDev220_nonneg (X ℓ : ℕ) (k : ℤ) :
    0 ≤ kummerSignedDev220 X ℓ k := by
  unfold kummerSignedDev220
  exact add_nonneg (abs_nonneg _) (abs_nonneg _)

/-! ## 1. The `X/(24 log X)` lower bound forces `c ≥ 1/24` -/

/-- **The signed constant of the geometric form is at least `1/24`
(Phase 251).**  At `k = 4`, `ℓ = 3` is a level of the Phase 229 sum
(`three_mem_levelRange237B` for `X ≥ 36`) and contributes at least
`X/(24 log X)` (`eventually_kummerSignedDev220_three_four237B`); every
summand is nonnegative, so the whole sum dominates it, and
`KummerSignedRemainderGeoConstAt229 4 c` bounds the sum by `c·X/logX`.
The geometric point `Y·R^j` is chosen past both thresholds. -/
theorem one_div_24_le_of_geoConstAt229_four {c : ℝ}
    (h : KummerSignedRemainderGeoConstAt229 (4 : ℤ) c) : 1 / 24 ≤ c := by
  obtain ⟨Y, R, j₀, hY, hR, hb⟩ := h
  obtain ⟨Xlb, hXlb⟩ :=
    Filter.eventually_atTop.mp eventually_kummerSignedDev220_three_four237B
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (Xlb : ℝ) < (2 : ℝ) ^ n :=
    pow_unbounded_of_one_lt (Xlb : ℝ) (by norm_num)
  have hn' : Xlb < 2 ^ n := by exact_mod_cast hn
  -- a geometric index beyond `j₀`, `n` and `6`
  set j : ℕ := max j₀ (max n 6) with hjdef
  have hj₀ : j₀ ≤ j := le_max_left _ _
  have hnj : n ≤ j := le_trans (le_max_left _ _) (le_max_right _ _)
  have h6j : 6 ≤ j := le_trans (le_max_right _ _) (le_max_right _ _)
  have hpow : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hnj
  have hbase : 2 ^ j ≤ R ^ j := Nat.pow_le_pow_left hR j
  have hmul : R ^ j ≤ Y * R ^ j :=
    Nat.le_mul_of_pos_left (R ^ j) (by omega : 0 < Y)
  have hXlbX : Xlb ≤ Y * R ^ j :=
    le_trans hn'.le (le_trans hpow (le_trans hbase hmul))
  have h36X : 36 ≤ Y * R ^ j := by
    have h64 : 2 ^ 6 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h6j
    have h36 : (36 : ℕ) ≤ 2 ^ 6 := by norm_num
    exact le_trans h36 (le_trans h64 (le_trans hbase hmul))
  -- the level sum dominates the single `ℓ = 3` term and is bounded by `c·X/logX`
  have hsumub : (∑ ℓ ∈ levelRange169 (Y * R ^ j),
      kummerSignedDev220 (Y * R ^ j) ℓ (4 : ℤ)) ≤
        c * (((Y * R ^ j : ℕ) : ℝ) / Real.log ((Y * R ^ j : ℕ) : ℝ)) :=
    hb j hj₀
  have hsingle : kummerSignedDev220 (Y * R ^ j) 3 (4 : ℤ) ≤
      ∑ ℓ ∈ levelRange169 (Y * R ^ j),
        kummerSignedDev220 (Y * R ^ j) ℓ (4 : ℤ) :=
    Finset.single_le_sum (fun ℓ _ => kummerSignedDev220_nonneg _ ℓ _)
      (three_mem_levelRange237B h36X)
  have hlow : (1 / 24 : ℝ) * ((Y * R ^ j : ℕ) : ℝ) /
        Real.log ((Y * R ^ j : ℕ) : ℝ) ≤
      kummerSignedDev220 (Y * R ^ j) 3 (4 : ℤ) :=
    hXlb (Y * R ^ j) hXlbX
  have hpos : (0 : ℝ) <
      ((Y * R ^ j : ℕ) : ℝ) / Real.log ((Y * R ^ j : ℕ) : ℝ) := by
    have hX0 : (0 : ℝ) < ((Y * R ^ j : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hX1 : (1 : ℝ) < ((Y * R ^ j : ℕ) : ℝ) :=
      Nat.one_lt_cast.mpr (by omega)
    exact div_pos hX0 (Real.log_pos hX1)
  have hchain : (1 / 24 : ℝ) * (((Y * R ^ j : ℕ) : ℝ) /
        Real.log ((Y * R ^ j : ℕ) : ℝ)) ≤
      c * (((Y * R ^ j : ℕ) : ℝ) / Real.log ((Y * R ^ j : ℕ) : ℝ)) := by
    have heq : (1 / 24 : ℝ) * ((Y * R ^ j : ℕ) : ℝ) /
          Real.log ((Y * R ^ j : ℕ) : ℝ) =
        (1 / 24 : ℝ) * (((Y * R ^ j : ℕ) : ℝ) /
          Real.log ((Y * R ^ j : ℕ) : ℝ)) := by ring
    rw [heq] at hlow
    exact le_trans hlow (le_trans hsingle hsumub)
  exact le_of_mul_le_mul_right hchain hpos

/-- **Necessary margin of the bundled geometric input at `k = 4`
(Phase 251):** any witnesses `(δ, c)` of `KummerSignedRemainderGeoConst229 4`
satisfy `c ≥ 1/24` and `δ > 1/6`. -/
theorem geoConst229_four_margin251 (h : KummerSignedRemainderGeoConst229 (4 : ℤ)) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ c < δ / 4 ∧ 1 / 24 ≤ c ∧ 1 / 6 < δ := by
  obtain ⟨δ, c, hδ, hc, hcδ, _, hGeo⟩ := h
  have h24 : 1 / 24 ≤ c := one_div_24_le_of_geoConstAt229_four hGeo
  exact ⟨δ, c, hδ, hc, hcδ, h24, by linarith⟩

/-- **Necessary margin of the sharp-constant form at `k = 4` (Phase 251):**
any witnesses `(δ, c)` of `KummerSignedRemainderGeoConst230 4` satisfy
`c ≥ 1/24` and `δ > 1/12` (the budget there is `c < δ/2`). -/
theorem geoConst230_four_margin251 (h : KummerSignedRemainderGeoConst230 (4 : ℤ)) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ c < δ / 2 ∧ 1 / 24 ≤ c ∧ 1 / 12 < δ := by
  obtain ⟨δ, c, hδ, hc, hcδ, _, hGeo⟩ := h
  have h24 : 1 / 24 ≤ c := one_div_24_le_of_geoConstAt229_four hGeo
  exact ⟨δ, c, hδ, hc, hcδ, h24, by linarith⟩

/-! ## 2. The exact open input: the FinPass density at `k = 4` -/

/-- **FinPass density at `k = 4` in π-units (Phase 251):** the lower bound
`μ·π(X) ≤ #finPassFour 4 X y₁` holds at every large cutoff `X` and every
finite cutoff `y₁` beyond some `y₀s`.  This is verbatim the margin
conjunct of `KummerSignedRemainderGeoConst229 4` with `μ = δ/2`. -/
def FinPassDensityAt251 (μ : ℝ) : Prop :=
  ∃ y₀s : ℕ, 1 ≤ y₀s ∧ ∀ y₁ ≥ y₀s, ∃ X₀ : ℕ, ∀ X ≥ X₀,
    μ * (Nat.primeCounting X : ℝ) ≤ ((finPassFour (4 : ℤ) X y₁).card : ℝ)

/-- **The exact open input at `k = 4` (Phase 251):** the FinPass density
exceeds `1/12` in π-units, i.e. the margin `δ` of `GeoConst229` would have
to exceed `1/6` (`geoConst229_four_margin251`).  A definition, never an
axiom: whether it holds is the open question. -/
def FinPassDensityFour251 : Prop :=
  ∃ μ : ℝ, 1 / 12 < μ ∧ FinPassDensityAt251 μ

/-- The FinPass margin is monotone in the density constant. -/
theorem finPassDensityAt251_mono {μ μ' : ℝ} (hμ : μ' ≤ μ)
    (hd : FinPassDensityAt251 μ) : FinPassDensityAt251 μ' := by
  obtain ⟨y₀s, hy₀s, h⟩ := hd
  refine ⟨y₀s, hy₀s, fun y₁ hy₁ => ?_⟩
  obtain ⟨X₀, hX₀⟩ := h y₁ hy₁
  exact ⟨X₀, fun X hX =>
    le_trans (mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg _)) (hX₀ X hX)⟩

/-- **The margin part of `GeoConst229` is exactly `FinPassDensityFour251`
(Phase 251):** the budget `c < δ/4` is compatible with `δ > 1/6` iff the
density exceeds `1/12` (`c = 1/24`, `δ = 2μ` on the way back). -/
theorem finPassDensityFour251_iff_margin251 :
    FinPassDensityFour251 ↔
      ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ c < δ / 4 ∧ 1 / 6 < δ ∧
        FinPassDensityAt251 (δ / 2) := by
  constructor
  · rintro ⟨μ, hμ, hd⟩
    exact ⟨2 * μ, 1 / 24, by linarith, by norm_num, by linarith, by linarith,
      by rwa [show 2 * μ / 2 = μ by ring]⟩
  · rintro ⟨δ, c, hδ, hc, hcδ, hδ16, hd⟩
    exact ⟨δ / 2, by linarith, hd⟩

/-- **The bundled geometric input at `k = 4`, exact margin form
(Phase 251):** `KummerSignedRemainderGeoConst229 4` is exactly: a signed
geometric constant `c ≥ 1/24` and a FinPass margin at some `δ > 1/6` with
`c < δ/4`.  The forward direction is the lower-bound comparison; the
backward direction is the definition of the bundle. -/
theorem geoConst229_four_iff_margin251 :
    KummerSignedRemainderGeoConst229 (4 : ℤ) ↔
      ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ c < δ / 4 ∧ 1 / 24 ≤ c ∧ 1 / 6 < δ ∧
        FinPassDensityAt251 (δ / 2) ∧
        KummerSignedRemainderGeoConstAt229 (4 : ℤ) c := by
  constructor
  · intro h
    obtain ⟨δ, c, hδ, hc, hcδ, hfin, hGeo⟩ := h
    have h24 : 1 / 24 ≤ c := one_div_24_le_of_geoConstAt229_four hGeo
    exact ⟨δ, c, hδ, hc, hcδ, h24, by linarith, hfin, hGeo⟩
  · rintro ⟨δ, c, hδ, hc, hcδ, _, _, hfin, hGeo⟩
    exact ⟨δ, c, hδ, hc, hcδ, hfin, hGeo⟩

/-- **The surviving master at `k = 4` needs FinPass density above `1/12`
(Phase 251).** -/
theorem geoConst229_four_imp_finPassDensityFour251
    (h : KummerSignedRemainderGeoConst229 (4 : ℤ)) : FinPassDensityFour251 := by
  obtain ⟨δ, c, hδ, hc, hcδ, hfin, hGeo⟩ := h
  exact ⟨δ / 2, by linarith [one_div_24_le_of_geoConstAt229_four hGeo], hfin⟩

/-- **If the FinPass density at `k = 4` does not exceed `1/12`, the bundled
input is refuted (Phase 251).** -/
theorem not_geoConst229_four_of_not_finPassDensityFour251
    (h : ¬ FinPassDensityFour251) : ¬ KummerSignedRemainderGeoConst229 (4 : ℤ) :=
  fun hg => h (geoConst229_four_imp_finPassDensityFour251 hg)

/-- `¬ FinPassDensityFour251` is exactly a uniform `1/6` bound on the
margin `δ` (Phase 251). -/
theorem not_finPassDensityFour251_iff_margin251 :
    ¬ FinPassDensityFour251 ↔ ∀ δ : ℝ, FinPassDensityAt251 (δ / 2) → δ ≤ 1 / 6 := by
  constructor
  · intro h δ hd
    by_contra hδ
    exact h ⟨δ / 2, by linarith, hd⟩
  · rintro h ⟨μ, hμ, hd⟩
    have h2 := h (2 * μ) (by rwa [show 2 * μ / 2 = μ by ring])
    linarith

/-- **Plan-target form (Phase 251):** if every FinPass margin `δ` is at most
`1/6`, then `KummerSignedRemainderGeoConst229 4` is false. -/
theorem not_geoConst229_four_of_finPass_margin251
    (hδ : ∀ δ : ℝ, FinPassDensityAt251 (δ / 2) → δ ≤ 1 / 6) :
    ¬ KummerSignedRemainderGeoConst229 (4 : ℤ) :=
  not_geoConst229_four_of_not_finPassDensityFour251
    (not_finPassDensityFour251_iff_margin251.mpr hδ)

end ProofGen.Erdos479
