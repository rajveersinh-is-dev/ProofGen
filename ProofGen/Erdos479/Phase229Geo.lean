module

public import ProofGen.Erdos479.Phase228Discover2

/-!
# Erdős Problem 479: Phase 229 — The geometric input at a small constant (Tier A)

## Answer in one paragraph

Phase 228 (`Phase228Discover2.lean`) weakened the Kummer signed
remainder from `∀X`, `O(X/(log X)²)` to `o(X/log X)` along a
geometric subsequence `X = Y·R^j`.  Its header §(B)2 argued that a
fixed-constant `O(X/log X)` bound does **not** close the `∀ε`
conclusion `UBAveragedHypFour` — correct for that conclusion, but
the `∀ε` form is never consumed downstream: the sector step uses
the averaged bound at the **single** value `ε = δ/8` (Phase 80:170;
Phase 228 `sectorGeo228_of_UBAveragedGeo228`).  A single-ε budget
with a small *constant* therefore suffices.  This file proves:

```
KummerSignedRemainderGeoConst229 k : ∃ δ c, 0 < δ ∧ 0 < c ∧ c < δ/4 ∧
    (FinPass margin at δ/2) ∧ (signed sum ≤ c·X/log X along Y·R^j)
  ⟹ DensityHypFour k ⟹ (A k).Infinite   (with AP/signed/PPow inputs)
```

The threshold `c < δ/4` is computed in §(B) below and is the exact
constant of this proof route.  Everything is conditional on the
named inputs; Erdős 479 is open.

## (B) Threshold analysis: where `δ/4` comes from

The sector step (Phase 41 `finPass_card_le`) is
`finPass ≤ sector + (intermediate bad sum) + (large bad tail)`, and
`finPass ≥ (δ/2)·π(X)` eventually (Phase 43
`finPass_lower_bound_of_SectorSplitHypFour`, margin `δ/2`).  The
four subtractions from the margin, in units of `π(X)`:

| term | bound | can be made |
|---|---|---|
| main tail `(5/2)(X/logX)·Σℓ⁻²`, `ℓ>y₀` | `≤ 5/y₀ · π(X)` | `η·π(X)`, any `η>0` (take `y₀` large) |
| exception count `CE·#levels` | `o(π(X))` (log-cube) | `η·π(X)`, any `η>0` |
| corrected deviation `≤ C·X/logX` | `≤ 2C·π(X)` since `π(X) ≥ X/(2logX)` | **fixed** `2C` |
| large tail | `o(π(X))` unconditionally | `η·π(X)`, any `η>0` |

(`X/logX ≤ 2π(X)` is `primeCounting_bounds_eventually`, Phase 39.)
Hence a positive sector density survives iff
`δ/2 − 2C − 3η > 0` for some `η>0`, i.e. iff **`C < δ/4`**, with
sector density `(δ/2 − 2C − 3η) ≥ (δ/2−2C)/4` at `η=(δ/2−2C)/4`
(`sectorGeo229_of_correctedConst229`).  Inside `C`, the AP and
exception pieces of the corrected sum are `O(X/(logX)²)`, hence
`≤ η_c·X/logX` eventually for any `η_c>0`
(`correctedGeoConst229_of_geoConstAt229` gives `C = c + 2η_c`).
Choosing `η_c = (δ/4 − c)/3` gives `C < δ/4` iff `c < δ/4`.  So:

* **sufficient (proved):** signed constant `c < δ/4` along a
  geometric subsequence (any fixed ratio `R ≥ 2`; the ratio only
  costs the factor `4R` in `density228_of_sectorGeo228`, and
  `DensityHypFour` accepts any positive constant — no threshold
  impact);
* **route-sharp:** the factor `2` is exactly the slack in the
  crude bound `π(X) ≥ X/(2logX)`.  With the sharp
  `π(X) ≥ X/((1+o(1))logX)` the same proof would allow any
  `c < δ/2`; that sharper π-bound is **not** proved or needed
  here.  Conversely, `c ≥ δ/4` does not refute anything about the
  actual sums — it only means this budget (`δ/2` margin vs `2C`
  deviation) cannot close.  No arithmetic necessity is claimed.

This resolves the apparent tension with Phase 228 §(B)2: there
`UBAveragedHypFour` at *every* `ε>0` was the target, for which
`o(X/logX)` is indeed necessary at scale level
(`scale_X_div_log_not_littleO228`).  The terminal package only
ever instantiates `ε = δ/8`, so the `o` can be traded for a
constant below the sector margin.

## Strictness and the bundled δ

At the remainder-component level the weakening is strict:
`KummerSignedRemainderGeo228` implies
`KummerSignedRemainderGeoConstAt229 k c` for **every** `c>0`
(instantiate `ε=c`), while the constant scale `c·X/logX` does not
satisfy the little-o scale
(`scale_const_not_littleO229`).  The bundled
`KummerSignedRemainderGeoConst229` additionally packages the
linkage `c < δ/4` to a `δ` carrying the FinPass margin
`(δ/2)π(X) ≤ finPass` — this conjunct is exactly the output of
`finPass_lower_bound_of_SectorSplitHypFour`, so
`SectorSplitHypFour + Geo228 ⟹ GeoConst229`
(`geoConst229_of_sectorSplit_geo228`, with `c=δ/8`), and likewise
from the old `KummerSignedRemainder220` or the Phase 225 named
package (`master_of_named229`).  In the finite-side terminal
setting the bundle is therefore discharged from the same inputs
as Phase 228's master (bridge theorem
`A_infinite_of_KummerSignedGeoConst229_of_geo228_…`), while a
future route proving only a small-constant geometric bound feeds
the terminal package directly through
`A_infinite_of_KummerSignedGeoConst229_…`.

All new hypotheses are *definitions*; the theorems are
implications between named inputs.  No infinitude is proved
unconditionally; Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## Constant-form geometric inputs (Phase 229) -/

/-- **Geometric signed remainder at a fixed constant (Phase 229;
named/open).**  There are a start `Y≥1`, a ratio `R≥2` and a
threshold index `j₀` such that at every geometric point
`X=Y·R^j`, `j≥j₀`, the summed canonical signed deviation is at
most `c·X/logX`, for the given constant `c`.  Unlike
`KummerSignedRemainderGeo228` there is no `∀ε`, and no
`o`-demand: `c` is the constant whose smallness relative to the
sector margin `δ` is budgeted in `KummerSignedRemainderGeoConst229`. -/
def KummerSignedRemainderGeoConstAt229 (k : ℤ) (c : ℝ) : Prop :=
  ∃ Y R j₀ : ℕ, 1 ≤ Y ∧ 2 ≤ R ∧ ∀ j ≥ j₀,
    (∑ ℓ ∈ levelRange169 (Y * R ^ j),
        kummerSignedDev220 (Y * R ^ j) ℓ k) ≤
      c * (((Y * R ^ j : ℕ) : ℝ) / Real.log ((Y * R ^ j : ℕ) : ℝ))

/-- **Corrected averaged Chebotarev at a fixed constant, geometric
form (Phase 229):** the corrected pair-deviation sum is
`≤ C·X/logX` along a geometric subsequence.  The output shape of
`correctedGeoConst229_of_geoConstAt229`, consumed at the single
budget `C < δ/4` by `sectorGeo229_of_correctedConst229`. -/
def CorrectedGeoConstAt229 (k : ℤ) (C : ℝ) : Prop :=
  ∃ Y R j₀ : ℕ, 1 ≤ Y ∧ 2 ≤ R ∧ ∀ j ≥ j₀,
    (∑ ℓ ∈ levelRange169 (Y * R ^ j),
        (|(((splitPrimesLe (M4 ℓ k) (Y * R ^ j)).card : ℝ)) -
            ((Y * R ^ j : ℕ) : ℝ) /
              ((ℓ : ℝ) * ((ℓ : ℝ) - 1) *
                Real.log ((Y * R ^ j : ℕ) : ℝ))| +
         |(((splitPrimesLe (Mk ℓ k) (Y * R ^ j)).card : ℝ)) -
            ((Y * R ^ j : ℕ) : ℝ) /
              (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) *
                Real.log ((Y * R ^ j : ℕ) : ℝ))|)) ≤
      C * (((Y * R ^ j : ℕ) : ℝ) / Real.log ((Y * R ^ j : ℕ) : ℝ))

/-- **Bundled small-constant geometric input (Phase 229;
named/open).**  There are a sector margin `δ>0` (the `δ` of
`finPass_lower_bound_of_SectorSplitHypFour`, carrying the FinPass
lower bound `(δ/2)·π(X)` at every large cutoff) and a remainder
constant `0 < c < δ/4` such that the signed remainder is
`≤ c·X/logX` along a geometric subsequence
(`KummerSignedRemainderGeoConstAt229 k c`).  The threshold
`c < δ/4` is the exact budget of `sectorGeo229_of_correctedConst229`
(header §(B)): margin `δ/2`, deviation conversion factor `2`. -/
def KummerSignedRemainderGeoConst229 (k : ℤ) : Prop :=
  ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ c < δ / 4 ∧
    (∃ y₀s : ℕ, 1 ≤ y₀s ∧ ∀ y₁ ≥ y₀s, ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (δ / 2) * (Nat.primeCounting X : ℝ) ≤
        ((finPassFour k X y₁).card : ℝ)) ∧
    KummerSignedRemainderGeoConstAt229 k c

/-! ## Downgrades into the constant form (Phase 229) -/

/-- **Geometric little-o implies every constant form (Phase 229):**
`KummerSignedRemainderGeo228 k ⟹ KummerSignedRemainderGeoConstAt229 k c`
for each `c>0`, by instantiating the little-o at `ε=c`.  The
converse fails at scale level (`scale_const_not_littleO229`), so
the constant form is strictly weaker as a scale scheme. -/
theorem geoConstAt229_of_geo228 {k : ℤ} {c : ℝ} (hc : 0 < c)
    (h : KummerSignedRemainderGeo228 k) :
    KummerSignedRemainderGeoConstAt229 k c := by
  obtain ⟨Y, R, j₀, hY, hR, hb⟩ := h c hc
  exact ⟨Y, R, j₀, hY, hR, hb⟩

/-- **Old signed remainder implies every constant form (Phase 229):**
`KummerSignedRemainder220 k ⟹ KummerSignedRemainderGeoConstAt229 k c`
for each `c>0`, via Phase 228's geometric little-o downgrade. -/
theorem geoConstAt229_of_KummerSignedRemainder220 {k : ℤ} {c : ℝ}
    (hc : 0 < c) (h : KummerSignedRemainder220 k) :
    KummerSignedRemainderGeoConstAt229 k c :=
  geoConstAt229_of_geo228 hc
    (KummerSignedRemainderGeo228_of_KummerSignedRemainder220 h)

/-- **Sector split + geometric little-o imply the bundled constant
input (Phase 229):** take `δ` from
`finPass_lower_bound_of_SectorSplitHypFour` and `c = δ/8 < δ/4`;
the constant form at `c` is the geometric little-o at `ε=c`. -/
theorem geoConst229_of_sectorSplit_geo228 {k : ℤ}
    (hsplit : SectorSplitHypFour k) (hgeo : KummerSignedRemainderGeo228 k) :
    KummerSignedRemainderGeoConst229 k := by
  obtain ⟨δ, hδ, y₀s, hy₀s, hfinLB⟩ :=
    finPass_lower_bound_of_SectorSplitHypFour hsplit
  exact ⟨δ, δ / 8, hδ, by linarith, by linarith, ⟨y₀s, hy₀s, hfinLB⟩,
    geoConstAt229_of_geo228 (by linarith) hgeo⟩

/-- **Phase 225 named chi-square package implies the bundled
constant input (Phase 229), given `SectorSplitHypFour`:**
`KChiSqOnly225 k → FourPartHyp225 k → SectorSplitHypFour k →
KummerSignedRemainderGeoConst229 k`, by composing
`master_of_named228` with `geoConst229_of_sectorSplit_geo228`. -/
theorem master_of_named229 {k : ℤ} (hk : k ≠ 0)
    (hkchi : KChiSqOnly225 k) (h4 : FourPartHyp225 k)
    (hsplit : SectorSplitHypFour k) :
    KummerSignedRemainderGeoConst229 k :=
  geoConst229_of_sectorSplit_geo228 hsplit (master_of_named228 hk hkchi h4)

/-! ## Corrected geometric constant (Phase 229) -/

/-- **Corrected geometric constant from the signed constant input
(Phase 229):** `APDevSmallHyp172 k + KummerSignedRemainderGeoConstAt229 k c
⟹ CorrectedGeoConstAt229 k (c + 2η)` for any `η>0`, by the
pointwise Phase 220 calc at each geometric point: the AP part
(`O(X/(logX)²)`) and the exception sum are each downgraded to
`η·(X/logX)` once `logX ≥ max(C₁,1)/η`, and the signed part is the
hypothesis at `c`.  The `2η` slack is arbitrarily small, which is
what makes the threshold on `c` alone `c < δ/4` below. -/
theorem correctedGeoConst229_of_geoConstAt229 {k : ℤ} {c η : ℝ}
    (hk : k ≠ 0) (hη : 0 < η)
    (hAP : APDevSmallHyp172 k)
    (hS : KummerSignedRemainderGeoConstAt229 k c) :
    CorrectedGeoConstAt229 k (c + 2 * η) := by
  classical
  obtain ⟨C₁, hC₁, X₁, hAPb⟩ := APDeviationHyp172_of_small172 hAP
  obtain ⟨Xe, hXe⟩ := sum_exc_le169 hk
  obtain ⟨Y, R, j₁, hY, hR, hSb⟩ := hS
  obtain ⟨Xlog, hXlog⟩ := exists_forall_log_ge (max (C₁ / η) (1 / η))
  obtain ⟨j₂, hj₂⟩ := geo_eventually_ge228 hY hR (max (max X₁ Xe) Xlog)
  refine ⟨Y, R, max j₁ j₂, hY, hR, fun j hj => ?_⟩
  have hj₁ : j₁ ≤ j := le_trans (le_max_left _ _) hj
  have hj₂' : j₂ ≤ j := le_trans (le_max_right _ _) hj
  have hMX : max (max X₁ Xe) Xlog ≤ Y * R ^ j := hj₂ j hj₂'
  set X : ℕ := Y * R ^ j with hXdef
  have hX₁ : X₁ ≤ X :=
    le_trans (le_max_left X₁ Xe) (le_trans (le_max_left _ _) hMX)
  have hXeX : Xe ≤ X :=
    le_trans (le_max_right X₁ Xe) (le_trans (le_max_left _ _) hMX)
  have hXlogX : Xlog ≤ X := le_trans (le_max_right _ _) hMX
  have hlogge₁ : C₁ / η ≤ Real.log (X : ℝ) :=
    le_trans (le_max_left _ _) (hXlog X hXlogX)
  have hlogge₂ : (1 : ℝ) / η ≤ Real.log (X : ℝ) :=
    le_trans (le_max_right _ _) (hXlog X hXlogX)
  have hlogpos : 0 < Real.log (X : ℝ) :=
    lt_of_lt_of_le (div_pos one_pos hη) hlogge₂
  have hAPle : (∑ ℓ ∈ levelRange169 X, apDev172 X ℓ k) ≤
      η * ((X : ℝ) / Real.log (X : ℝ)) :=
    le_trans (hAPb X hX₁)
      (mul_div_log_sq_le_of_log_ge228 hη hC₁.le hlogpos hlogge₁)
  have hExc : (∑ ℓ ∈ levelRange169 X,
        ((((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) +
          (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)))) ≤
      η * ((X : ℝ) / Real.log (X : ℝ)) := by
    refine le_trans (hXe X hXeX) ?_
    have h1 := mul_div_log_sq_le_of_log_ge228 (C := (1 : ℝ)) hη
      (by norm_num) hlogpos hlogge₂
    simpa using h1
  have hSle : (∑ ℓ ∈ levelRange169 X, kummerSignedDev220 X ℓ k) ≤
      c * ((X : ℝ) / Real.log (X : ℝ)) := hSb j hj₁
  calc (∑ ℓ ∈ levelRange169 X,
        (|(((splitPrimesLe (M4 ℓ k) X).card : ℝ)) -
            (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
         |(((splitPrimesLe (Mk ℓ k) X).card : ℝ)) -
            (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|))
      ≤ ∑ ℓ ∈ levelRange169 X,
          ((apDev172 X ℓ k + kummerSignedDev220 X ℓ k) +
            ((((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) +
              (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)))) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
        exact abs_split_pair_signed_le220 hℓp h3 hk X
    _ = ((∑ ℓ ∈ levelRange169 X, apDev172 X ℓ k) +
          (∑ ℓ ∈ levelRange169 X, kummerSignedDev220 X ℓ k)) +
          (∑ ℓ ∈ levelRange169 X,
            ((((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) +
              (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ (η * ((X : ℝ) / Real.log (X : ℝ)) +
          c * ((X : ℝ) / Real.log (X : ℝ))) +
          η * ((X : ℝ) / Real.log (X : ℝ)) :=
        add_le_add (add_le_add hAPle hSle) hExc
    _ = (c + 2 * η) * ((X : ℝ) / Real.log (X : ℝ)) := by ring

/-! ## Sector density at the single budget (Phase 229, Tier A) -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Sector density on a geometric subsequence from a corrected
constant below `δ/4` (Phase 229, Tier A):** given the FinPass
margin `(δ/2)·π(X) ≤ finPass` (`δ>0`) and
`CorrectedGeoConstAt229 k C` with `0 ≤ C < δ/4`, the sector count
is `≥ ((δ/2−2C)/4)·π(X)` along a geometric subsequence
(`SectorGeo228 k`).  Proof: Phase 228's
`UBAveragedGeo228_of_correctedGeo228` decomposition run at the
single budget dictated by the slack `s = δ/2−2C > 0` — main tail
and exception term each `≤ (s/4)·π(X)` (the `o(π(X))` terms,
absorbed at `η=s/4`), deviation `≤ 2C·π(X)` (the fixed term,
`C·X/logX ≤ 2C·π(X)`), large tail `≤ (s/4)·π(X)`; subtracting from
the `δ/2` margin leaves `(s/4)·π(X)`.  This is the step where
Phase 228 needed `o(X/logX)`: it only ever feeds `ε=δ/8`
downstream, and here the deviation budget is the fixed `2C < δ/2`. -/
theorem sectorGeo229_of_correctedConst229 {k : ℤ} {δ C : ℝ}
    (hk : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (_hδ : 0 < δ) (hCnn : 0 ≤ C) (hCδ : C < δ / 4)
    (hfinLB : ∃ y₀s : ℕ, 1 ≤ y₀s ∧ ∀ y₁ ≥ y₀s, ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (δ / 2) * (Nat.primeCounting X : ℝ) ≤
        ((finPassFour k X y₁).card : ℝ))
    (hCorr : CorrectedGeoConstAt229 k C) :
    SectorGeo228 k := by
  classical
  obtain ⟨y₀s, hy₀s1, hfinLB'⟩ := hfinLB
  obtain ⟨Y, R, j₁, hY, hR, hCorrB⟩ := hCorr
  set slack : ℝ := δ / 2 - 2 * C with hslackdef
  have hslack : 0 < slack := by
    rw [hslackdef]
    linarith
  set η : ℝ := slack / 4 with hηdef
  have hη : 0 < η := by
    rw [hηdef]
    linarith
  set CE : ℝ := ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) with hCEdef
  have hCEpos : (0 : ℝ) < CE := by
    rw [hCEdef]
    exact_mod_cast (by omega : 0 < 4 + k.natAbs.primeFactors.card)
  set y₀a : ℕ := max 3 (⌈5 / η⌉₊ + 1) with hy₀adef
  set y₀ : ℕ := max y₀s y₀a with hy₀def
  have hy₀s_le : y₀s ≤ y₀ := le_max_left _ _
  have hy₀a_le : y₀a ≤ y₀ := le_max_right _ _
  have hy₀1 : 1 ≤ y₀ := le_trans hy₀s1 hy₀s_le
  have hy₀pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast (by omega : 0 < y₀)
  have hInvy₀ : (1 : ℝ) / (y₀ : ℝ) ≤ η / 5 := by
    have hgt : (5 : ℝ) / η < (y₀ : ℝ) := by
      have h1 : (5 : ℝ) / η ≤ (⌈5 / η⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈5 / η⌉₊ + 1 : ℕ) : ℝ) ≤ (y₀ : ℝ) := by
        exact_mod_cast le_trans (le_max_right (3 : ℕ) _) hy₀a_le
      have h3 : (5 : ℝ) / η < ((⌈5 / η⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [h1]
      linarith [h2, h3]
    have h4 : (5 : ℝ) < (y₀ : ℝ) * η := (div_lt_iff₀ hη).mp hgt
    have hlt : (1 : ℝ) / (y₀ : ℝ) < η / 5 := by
      rw [div_lt_iff₀ hy₀pos]
      nlinarith [h4]
    exact hlt.le
  obtain ⟨X₁, hX₁⟩ := exists_forall_primeCounting_ge
  obtain ⟨X₂, hX₂⟩ := eventually_log_cube_le
    (show (0 : ℝ) < η / (4 * CE) from div_pos hη (mul_pos (by norm_num) hCEpos))
  obtain ⟨X₀fin, hfin⟩ := hfinLB' y₀ hy₀s_le
  obtain ⟨X₂L, hLarge⟩ := (LargeTailHypFour_of_ne hk1 hkm1) η hη
  obtain ⟨j₂, hj₂⟩ := geo_eventually_ge228 hY hR
    (max (max X₁ X₂) (max X₀fin X₂L))
  refine ⟨slack / 4, by linarith, Y, R, max j₁ j₂, hY, hR, fun j hj => ?_⟩
  set X : ℕ := Y * R ^ j with hXdef
  have hj₁ : j₁ ≤ j := le_trans (le_max_left _ _) hj
  have hj₂' : j₂ ≤ j := le_trans (le_max_right _ _) hj
  have hMX : max (max X₁ X₂) (max X₀fin X₂L) ≤ X := hj₂ j hj₂'
  have hX1' : X₁ ≤ X :=
    le_trans (le_max_left X₁ X₂) (le_trans (le_max_left _ _) hMX)
  have hX2' : X₂ ≤ X :=
    le_trans (le_max_right X₁ X₂) (le_trans (le_max_left _ _) hMX)
  have hXfin : X₀fin ≤ X :=
    le_trans (le_max_left X₀fin X₂L) (le_trans (le_max_right _ _) hMX)
  have hXX₂L : X₂L ≤ X :=
    le_trans (le_max_right X₀fin X₂L) (le_trans (le_max_right _ _) hMX)
  obtain ⟨hX16, hπX⟩ := hX₁ X hX1'
  obtain ⟨hlog1, hlogcube⟩ := hX₂ X hX2'
  have hFinX := hfin X hXfin
  have hLargeX := hLarge X hXX₂L
  have hbound := finPass_card_le k X y₀
  have hlogX : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hsqrtlog2 : (2 : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
    sqrt_mul_log_ge_two hX16
  have hπnn : (0 : ℝ) ≤ (Nat.primeCounting X : ℝ) := Nat.cast_nonneg _
  have hXlog_le : (X : ℝ) / Real.log (X : ℝ) ≤ 2 * (Nat.primeCounting X : ℝ) := by
    have heq : (X : ℝ) / (2 * Real.log (X : ℝ)) =
        (1 / 2) * ((X : ℝ) / Real.log (X : ℝ)) := by
      field_simp
    rw [heq] at hπX
    linarith
  set S := (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
    (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ)) with hSdef
  have hXlognn : (0 : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) :=
    div_nonneg (by exact_mod_cast Nat.zero_le X) hlogX.le
  have hsubset : S ⊆ levelRange169 X := by
    intro ℓ hℓ
    rw [hSdef, Finset.mem_filter, Finset.mem_Icc] at hℓ
    obtain ⟨⟨hℓge, hℓX⟩, hℓprime, hℓZ⟩ := hℓ
    exact mem_levelRange169.mpr ⟨by omega, hℓX, hℓprime, hℓZ⟩
  have hper : ∀ ℓ ∈ S, (badFour k X ℓ : ℝ) ≤
      ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2) +
        (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
         |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
            (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|) + CE := by
    intro ℓ hℓS
    rw [hSdef, Finset.mem_filter, Finset.mem_Icc] at hℓS
    obtain ⟨⟨hℓge, hℓX⟩, hℓprime, hℓZ⟩ := hℓS
    have hℓ3 : 3 ≤ ℓ := by omega
    have hℓ3R : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
    have hℓposR : (0 : ℝ) < (ℓ : ℝ) := by linarith
    have hℓ1ne : ((ℓ : ℝ) - 1) ≠ 0 := ne_of_gt (by linarith)
    have hℓne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓposR
    have hAnn : (0 : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) := hXlognn
    have heqmain : (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) =
        ((X : ℝ) / Real.log (X : ℝ)) * (1 / (ℓ : ℝ) ^ 2) := by
      have hℓ2 : ((ℓ : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hℓne
      field_simp [hℓ2, hlogX.ne']
    have hmain4le : (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) ≤
        (3 / 2) * ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) := by
      have e4 : (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) =
          ((X : ℝ) / Real.log (X : ℝ)) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
        field_simp [hℓne, hℓ1ne, hlogX.ne']
      have eN : (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) =
          ((X : ℝ) / Real.log (X : ℝ)) / ((ℓ : ℝ) ^ 2) := by
        field_simp [hℓne, hlogX.ne']
      have hden : (2 / 3 : ℝ) * (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
        have hnn : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 3) :=
          mul_nonneg hℓposR.le (by linarith)
        nlinarith [hnn]
      calc (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))
          = ((X : ℝ) / Real.log (X : ℝ)) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := e4
        _ ≤ ((X : ℝ) / Real.log (X : ℝ)) / ((2 / 3 : ℝ) * (ℓ : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left hAnn (by positivity) hden
        _ = (3 / 2) * ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) := by
            rw [eN]
            field_simp [hℓne]
    have hmainkle : (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) ≤
        (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) := by
      have ek : (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) =
          ((X : ℝ) / Real.log (X : ℝ)) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
        field_simp [hℓne, hℓ1ne, hlogX.ne']
      have eN : (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ)) =
          ((X : ℝ) / Real.log (X : ℝ)) / ((ℓ : ℝ) ^ 2) := by
        field_simp [hℓne, hlogX.ne']
      have hden : (ℓ : ℝ) ^ 2 ≤ 2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
        have hnn : (0 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 2) :=
          mul_nonneg hℓposR.le (by linarith)
        nlinarith [hnn]
      rw [ek, eN]
      exact div_le_div_of_nonneg_left hAnn (by positivity) hden
    have hsplit4le : ((splitPrimesLe (M4 ℓ k) X).card : ℝ) ≤
        (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) +
          |((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| := by
      have h := le_abs_self (((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
        (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)))
      linarith
    have hsplitkle : ((splitPrimesLe (Mk ℓ k) X).card : ℝ) ≤
        (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)) +
          |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
            (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| := by
      have h := le_abs_self (((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
        (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ)))
      linarith
    have e1 : ((bad4SetFour k X ℓ).card : ℝ) ≤
        (3 / 2) * ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) +
          |((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
          ((E4' ℓ k).card : ℝ) := by
      have h1R : ((bad4SetFour k X ℓ).card : ℝ) ≤
          ((splitPrimesLe (M4 ℓ k) X).card : ℝ) + ((E4' ℓ k).card : ℝ) := by
        exact_mod_cast card_bad4SetFour'_le hℓprime hk X
      linarith [hsplit4le, h1R, hmain4le]
    have e2 : ((badkSetFour k X ℓ).card : ℝ) ≤
        ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) +
          |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
            (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
          ((Ek' ℓ k).card : ℝ) := by
      have h1R : ((badkSetFour k X ℓ).card : ℝ) ≤
          ((splitPrimesLe (Mk ℓ k) X).card : ℝ) + ((Ek' ℓ k).card : ℝ) := by
        exact_mod_cast card_badkSetFour'_le hℓprime hk X
      linarith [hsplitkle, h1R, hmainkle]
    have e3 : ((E4' ℓ k).card : ℝ) + ((Ek' ℓ k).card : ℝ) ≤ CE := by
      rw [hCEdef]
      exact_mod_cast card_E4'_add_card_Ek'_le hℓprime hk
    rw [badFour]
    push_cast
    have h2A : (3 / 2) * ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) +
          ((X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))) =
        ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2) := by
      rw [heqmain]
      ring
    linarith [e1, e2, e3, h2A]
  have hsum1 : (∑ ℓ ∈ S, (badFour k X ℓ : ℝ)) ≤
      (∑ ℓ ∈ S, ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2)) +
        (∑ ℓ ∈ S,
          (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
              (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
           |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
              (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|)) +
        ∑ _ℓ ∈ S, CE := by
    calc (∑ ℓ ∈ S, (badFour k X ℓ : ℝ))
        ≤ ∑ ℓ ∈ S, (((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2) +
            (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
                (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
             |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
                (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|) + CE) :=
          Finset.sum_le_sum hper
      _ = (∑ ℓ ∈ S, ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2)) +
            (∑ ℓ ∈ S,
              (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
                  (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
               |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
                  (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|)) +
            ∑ _ℓ ∈ S, CE := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hinv : (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) ≤ 1 / (y₀ : ℝ) := by
    rw [hSdef]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun ℓ _ _ => by positivity)) ?_
    exact sum_inv_sq_le hy₀1
  have hfirst : (∑ ℓ ∈ S, ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2)) ≤
      η * (Nat.primeCounting X : ℝ) := by
    have hcoefnn : (0 : ℝ) ≤ (5 / 2) * ((X : ℝ) / Real.log (X : ℝ)) :=
      mul_nonneg (by norm_num) hXlognn
    calc (∑ ℓ ∈ S, ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2))
        = ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (y₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv hcoefnn
      _ = (5 / 2) * (1 / (y₀ : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
      _ ≤ (5 / 2) * (1 / (y₀ : ℝ)) * (2 * (Nat.primeCounting X : ℝ)) :=
          mul_le_mul_of_nonneg_left hXlog_le
            (mul_nonneg (by norm_num) (by positivity))
      _ = 5 * (1 / (y₀ : ℝ)) * (Nat.primeCounting X : ℝ) := by ring
      _ ≤ 5 * (η / 5) * (Nat.primeCounting X : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hInvy₀ (by norm_num)) hπnn
      _ = η * (Nat.primeCounting X : ℝ) := by ring
  have herr_bound : C * ((X : ℝ) / Real.log (X : ℝ)) ≤
      (2 * C) * (Nat.primeCounting X : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hXlog_le hCnn
    have heq : C * (2 * (Nat.primeCounting X : ℝ)) =
        (2 * C) * (Nat.primeCounting X : ℝ) := by ring
    rw [heq] at h
    exact h
  have herr_final :
      (∑ ℓ ∈ S,
        (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
         |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
            (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|)) ≤
        (2 * C) * (Nat.primeCounting X : ℝ) := by
    refine le_trans ?_ herr_bound
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun ℓ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))) ?_
    exact hCorrB j hj₁
  have hScard : (S.card : ℝ) ≤ 2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
    have hsub : S ⊆ Finset.range (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1) := by
      intro ℓ hℓ
      rw [hSdef, Finset.mem_filter] at hℓ
      obtain ⟨-, -, hℓZ⟩ := hℓ
      rw [Finset.mem_range]
      have hle : ℓ ≤ ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ := by
        have h1 : (ℓ : ℝ) ≤ (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ : ℝ) :=
          le_trans hℓZ (Nat.le_ceil _)
        exact_mod_cast h1
      omega
    have hcard1 : S.card ≤ ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 := by
      calc S.card ≤ (Finset.range (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1)).card :=
            Finset.card_le_card hsub
        _ = ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 := Finset.card_range _
    have hceil : ((⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ : ℕ) : ℝ) ≤
        Real.sqrt (X : ℝ) * Real.log (X : ℝ) + 1 := by
      have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
        Real.sqrt (X : ℝ) * Real.log (X : ℝ) from
        mul_nonneg (Real.sqrt_nonneg _) hlogX.le)
      linarith [h.le]
    have hcard1R : (S.card : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) + 2 := by
      have h1 : (S.card : ℝ) ≤
          ((⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard1
      push_cast at h1
      linarith [h1, hceil]
    linarith [hcard1R, hsqrtlog2]
  have hexc_final : (∑ _ℓ ∈ S, CE) ≤ η * (Nat.primeCounting X : ℝ) := by
    have hconst : (∑ _ℓ ∈ S, CE) = (S.card : ℝ) * CE := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hstep1 : (S.card : ℝ) * CE ≤
        (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) * CE :=
      mul_le_mul_of_nonneg_right hScard hCEpos.le
    refine le_trans hstep1 ?_
    have hkey : (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) * CE ≤
        η * ((X : ℝ) / (2 * Real.log (X : ℝ))) := by
      have heq2 : η * ((X : ℝ) / (2 * Real.log (X : ℝ))) =
          (η * (X : ℝ)) / (2 * Real.log (X : ℝ)) := by ring
      rw [heq2, le_div_iff₀ (by linarith [hlogX] : (0 : ℝ) < 2 * Real.log (X : ℝ))]
      have hlog23 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 3 := by
        calc (Real.log (X : ℝ)) ^ 2 = (Real.log (X : ℝ)) ^ 2 * 1 := by ring
          _ ≤ (Real.log (X : ℝ)) ^ 2 * Real.log (X : ℝ) :=
              mul_le_mul_of_nonneg_left hlog1 (pow_nonneg hlogX.le 2)
          _ = (Real.log (X : ℝ)) ^ 3 := by ring
      have hsnn : (0 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
      have hs2 : (Real.sqrt (X : ℝ)) ^ 2 = (X : ℝ) :=
        Real.sq_sqrt (by exact_mod_cast Nat.zero_le X)
      have hcoef : 4 * CE * (η / (4 * CE)) = η := by
        field_simp
      calc (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) * CE *
              (2 * Real.log (X : ℝ))
          = 4 * CE * (Real.log (X : ℝ)) ^ 2 * Real.sqrt (X : ℝ) := by ring
        _ ≤ 4 * CE * (Real.log (X : ℝ)) ^ 3 * Real.sqrt (X : ℝ) := by
            have h1 : 4 * CE * (Real.log (X : ℝ)) ^ 2 * Real.sqrt (X : ℝ) ≤
                4 * CE * (Real.log (X : ℝ)) ^ 3 * Real.sqrt (X : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ hsnn
              exact mul_le_mul_of_nonneg_left hlog23 (by positivity)
            exact h1
        _ ≤ 4 * CE * ((η / (4 * CE)) * Real.sqrt (X : ℝ)) * Real.sqrt (X : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlogcube (by positivity)) hsnn
        _ = η * (X : ℝ) := by
            have heq3 : 4 * CE * ((η / (4 * CE)) * Real.sqrt (X : ℝ)) *
                  Real.sqrt (X : ℝ) =
                (4 * CE * (η / (4 * CE))) * (Real.sqrt (X : ℝ)) ^ 2 := by ring
            rw [heq3, hcoef, hs2]
    exact le_trans hkey (mul_le_mul_of_nonneg_left hπX hη.le)
  have hbad : (∑ ℓ ∈ S, (badFour k X ℓ : ℝ)) ≤
      η * (Nat.primeCounting X : ℝ) + (2 * C) * (Nat.primeCounting X : ℝ) +
        η * (Nat.primeCounting X : ℝ) := by
    calc (∑ ℓ ∈ S, (badFour k X ℓ : ℝ))
        ≤ (∑ ℓ ∈ S, ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2)) +
            (∑ ℓ ∈ S,
              (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
                  (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
               |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
                  (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|)) +
            ∑ _ℓ ∈ S, CE := hsum1
      _ ≤ η * (Nat.primeCounting X : ℝ) + (2 * C) * (Nat.primeCounting X : ℝ) +
            η * (Nat.primeCounting X : ℝ) :=
          add_le_add (add_le_add hfirst herr_final) hexc_final
  have hδ2 : δ / 2 = slack + 2 * C := by
    rw [hslackdef]
    ring
  rw [hηdef] at hbad hLargeX
  rw [hδ2] at hFinX
  have hSge : (slack / 4) * (Nat.primeCounting X : ℝ) ≤
      ((sectorLeFour k X).card : ℝ) := by
    linarith [hFinX, hbound, hbad, hLargeX]
  exact hSge

/-! ## Density and terminal masters (Phase 229) -/

/-- **Density from the bundled constant input (Phase 229, Tier A):**
`APDevSmallHyp172 k + KummerSignedRemainderGeoConst229 k ⟹
DensityHypFour k`.  Choose `η_c = (δ/4 − c)/3 > 0`; then the
corrected constant `C = c + 2η_c` satisfies `C < δ/4`
(equivalently `c < δ/4`), `sectorGeo229_of_correctedConst229`
gives geometric sector density, and Phase 228's
`density228_of_sectorGeo228` upgrades it to all large `X` via
block bracketing (`π(X) ≤ 4R·π(X_j)`). -/
theorem density229_of_geoConst229 {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainderGeoConst229 k) :
    DensityHypFour k := by
  obtain ⟨δ, c, hδ, hcpos, hcδ, hfinLB, hSAt⟩ := hS
  set ηc : ℝ := (δ / 4 - c) / 3 with hηcdef
  have hηc : 0 < ηc := by
    rw [hηcdef]
    linarith
  have hCorr : CorrectedGeoConstAt229 k (c + 2 * ηc) :=
    correctedGeoConst229_of_geoConstAt229 hk0 hηc hAP hSAt
  have hCδ : c + 2 * ηc < δ / 4 := by
    rw [hηcdef]
    linarith
  have hSec : SectorGeo228 k :=
    sectorGeo229_of_correctedConst229 hk0 hk1 hkm1 hδ
      (by linarith [hcpos.le, hηc.le]) hCδ hfinLB hCorr
  exact density228_of_sectorGeo228 hSec

/-- **Terminal master from the bundled constant input, weak-signed
`PPowHyp219` form (Phase 229, Tier A as an implication):**
`APDevSmallHyp172` + `KummerSignedRemainderGeoConst229`
(small-constant geometric signed remainder, `c < δ/4` for the
bundled FinPass margin `δ`) + `WeakSignedEquidFour168 k d`, `d>0`,
+ `PPowHyp219` ⟹ `(A k).Infinite`.  The finite side
(`HrAll`/`DeltaBasePosFour`) is not a separate hypothesis here:
its role in the density step is exactly the FinPass-margin
conjunct bundled into `KummerSignedRemainderGeoConst229`, and
`geoConst229_of_sectorSplit_geo228` shows that conjunct is
supplied by `SectorSplitHypFour` (hence by the finite side) in
the Phase 228 situation.  Conditional on the named inputs; no
infinitude is claimed unconditionally. -/
theorem A_infinite_of_KummerSignedGeoConst229_weakSigned_PPowHyp219 {k : ℤ}
    {d : ℝ} (hd : 0 < d)
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hk0 : k ≠ 0) (hkeven : Even k)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainderGeoConst229 k)
    (hsigned : WeakSignedEquidFour168 k d) (hppow : PPowHyp219 k) :
    (A k).Infinite := by
  have hDensity : DensityHypFour k :=
    density229_of_geoConst229 hk0 hk1 hkm1 hAP hS
  have htend : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop :=
    tendsto_sumInvPrimeFour_of_DensityHyp hDensity
  have hmain : Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop :=
    tendsto_mainFour_of_PPowHyp219_of_tendsto_sumInvPrimeFour hk0 hppow htend
  have hnu : Filter.Tendsto (nuSumFour k) Filter.atTop Filter.atTop :=
    tendsto_nuSumFour_of_tendsto_mainFour_of_weakSigned168 hd hmain hsigned
  have hsol : (solutionSet k).Infinite :=
    solutionSet_infinite_of_tendsto_nuSumFour hkeven hk0 hnu
  rw [← solutionSet_eq_A hk1]
  exact hsol

/-- **Terminal master from the bundled constant input, sharp
signed form (Phase 229):** the same master with
`SignedEquidHypFour k` (the `d=1/2` bridge, Phase 168). -/
theorem A_infinite_of_KummerSignedGeoConst229_SignedEquid_PPowHyp219 {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainderGeoConst229 k)
    (hsigned : SignedEquidHypFour k) (hppow : PPowHyp219 k) :
    (A k).Infinite :=
  A_infinite_of_KummerSignedGeoConst229_weakSigned_PPowHyp219 (by norm_num)
    hk1 hkm1 hk0 hkeven hAP hS
    ((signedEquidHypFour_iff_weakHalf168 k).mp hsigned) hppow

/-- **Bridge (Phase 229):** the Phase 228 finite-side master
recovered through the constant bundle — finite side
(`HrAll`, `DeltaBasePosFour`) + `APDevSmallHyp172` +
`KummerSignedRemainderGeo228` (geometric little-o) +
`SignedEquidHypFour` + `PPowHyp219` ⟹ `(A k).Infinite`, by
deriving `SectorSplitHypFour` (Phase 171 finite-side discharge,
copied), bundling it with the little-o input at `c=δ/8`
(`geoConst229_of_sectorSplit_geo228`), and applying the sharp
constant master.  Shows the bundled constant form is no stronger
than Phase 228's input whenever the finite side is present. -/
theorem A_infinite_of_KummerSignedGeoConst229_of_geo228_SignedEquid_PPowHyp219
    {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainderGeo228 k)
    (hsigned : SignedEquidHypFour k) (hppow : PPowHyp219 k) :
    (A k).Infinite := by
  have hcount := idealCountingHyp_KMN hk0
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk0) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp hk0 hcount
  have hsplit : SectorSplitHypFour k :=
    sectorSplitHypFour_of_deltaBasePosFour hk0 hHr hPIT hDelta
  have hS229 : KummerSignedRemainderGeoConst229 k :=
    geoConst229_of_sectorSplit_geo228 hsplit hS
  exact A_infinite_of_KummerSignedGeoConst229_SignedEquid_PPowHyp219
    hk0 hk1 hkm1 hkeven hAP hS229 hsigned hppow

/-- **Constant-input master at `k = 6` (Phase 229):** conditional
on `APDevSmallHyp172 6`, `KummerSignedRemainderGeoConst229 6`
(bundled `c < δ/4` geometric constant form; the FinPass-margin
conjunct is the `SectorSplitHypFour`-derived `δ` margin),
`SignedEquidHypFour 6`, and `PPowHyp219 6` (all open/named). -/
theorem A_six_infinite_of_KummerSignedGeoConst229_PPowHyp219
    (hAP : APDevSmallHyp172 (6 : ℤ))
    (hS : KummerSignedRemainderGeoConst229 (6 : ℤ))
    (hsigned : SignedEquidHypFour (6 : ℤ)) (hppow : PPowHyp219 (6 : ℤ)) :
    (A (6 : ℤ)).Infinite :=
  A_infinite_of_KummerSignedGeoConst229_SignedEquid_PPowHyp219 (by norm_num)
    (by norm_num) (by norm_num) ⟨3, by norm_num⟩ hAP hS hsigned hppow

/-- **Constant-input master at `k = 10` (Phase 229):** conditional
on `APDevSmallHyp172 10`, `KummerSignedRemainderGeoConst229 10`,
`SignedEquidHypFour 10`, and `PPowHyp219 10` (all open/named). -/
theorem A_ten_infinite_of_KummerSignedGeoConst229_PPowHyp219
    (hAP : APDevSmallHyp172 (10 : ℤ))
    (hS : KummerSignedRemainderGeoConst229 (10 : ℤ))
    (hsigned : SignedEquidHypFour (10 : ℤ)) (hppow : PPowHyp219 (10 : ℤ)) :
    (A (10 : ℤ)).Infinite :=
  A_infinite_of_KummerSignedGeoConst229_SignedEquid_PPowHyp219 (by norm_num)
    (by norm_num) (by norm_num) ⟨5, by norm_num⟩ hAP hS hsigned hppow

/-! ## Scale separation (Tier B): constant `O` is not `o` -/

/-- **The constant scale `c·X/logX` is not `o(X/logX)` (Phase 229,
Tier B):** for `c>0` no eventually bound
`c·(X/logX) ≤ ε·(X/logX)` holds at `ε=c/2`.  Hence the constant
form `KummerSignedRemainderGeoConstAt229` is a strictly weaker
*scale* than the geometric little-o form of Phase 228 (which
implies it at every `c>0`, `geoConstAt229_of_geo228`): what makes
the constant form sufficient downstream is not an `∀ε` budget but
the single sector budget `2C < δ/2` of header §(B). -/
theorem scale_const_not_littleO229 {c : ℝ} (hc : 0 < c) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * ((X : ℝ) / Real.log (X : ℝ)) ≤ ε * ((X : ℝ) / Real.log (X : ℝ)) := by
  intro h
  obtain ⟨X₀, hX₀⟩ := h (c / 2) (by linarith)
  have hlog : (0 : ℝ) < Real.log ((max X₀ 3 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < max X₀ 3 by omega))
  have ht : (0 : ℝ) < ((max X₀ 3 : ℕ) : ℝ) / Real.log ((max X₀ 3 : ℕ) : ℝ) :=
    div_pos (by exact_mod_cast (show 0 < max X₀ 3 by omega)) hlog
  have hpos : (0 : ℝ) < c *
      (((max X₀ 3 : ℕ) : ℝ) / Real.log ((max X₀ 3 : ℕ) : ℝ)) :=
    mul_pos hc ht
  have hle := hX₀ (max X₀ 3) (le_max_left _ _)
  linarith

end ProofGen.Erdos479
