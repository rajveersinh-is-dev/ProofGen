module

public import ProofGen.Erdos479.Phase225SignedAssembly
public import ProofGen.Erdos479.Phase219AbcReplace
public import ProofGen.Erdos479.Phase220Canonical

/-!
# Erdős Problem 479: Phase 228 — Discovery: the weakest Kummer input the terminal package consumes

## Answer in one paragraph

The old input `KummerSignedRemainder220 k`
(`Phase220Canonical.lean:682-685`: `∃C>0, ∃X₀, ∀X≥X₀,
∑_{ℓ∈levelRange169 X} kummerSignedDev220 X ℓ k ≤ C·X/(log X)²`)
is consumed downstream only through two weakening dimensions, and
both can be weakened simultaneously.  This file names and proves a
master from the strictly weaker scale+quantifier input

```
KummerSignedRemainderGeo228 k : ∀ε>0, ∃Y≥1, ∃R≥2, ∃j₀, ∀j≥j₀,
  ∑_{ℓ} kummerSignedDev220 (Y·R^j) ℓ k ≤ ε·(Y·R^j)/log(Y·R^j)
```

i.e. the summed signed deviation is `o(X/log X)` **only along a
geometric subsequence** `X = Y·R^j` (ratio/start may depend on `ε`).
Old `∀X` + `O(X/(logX)²)` implies it
(`KummerSignedRemainderGeo228_of_KummerSignedRemainder220`), and
Phase 225's named chi-square package still implies it through the
old statement (`master_of_named228`).  The full terminal master
(Finite side + `APDevSmallHyp172` + this input + `SignedEquidHypFour`
+ `PPowHyp219`, the Phase 219 replacement for `AbcPow10`) still
concludes `(A k).Infinite`
(`A_infinite_of_KummerSignedGeo228_SignedEquid_PPowHyp219`).
Everything is conditional on the named inputs; Erdős 479 is open.

## (B) Exact consumer analysis: where each dimension is spent

The live chain consuming `KummerSignedRemainder220` is unique
(grep over `ProofGen/Erdos479`): 

```
Signed220 ──220Canonical:735──▶ Corrected169 ──169:932──▶ UBAveragedHypFour
UBAveragedHypFour ──80:163──▶ SectorDensityHypFour ──40:70──▶ DensityHypFour
DensityHypFour ──39:113──▶ Tendsto sumInvPrimeFour ──219:234──▶ Tendsto mainFour
Tendsto mainFour + WeakSigned168 ──168:169──▶ Tendsto nuSumFour ──21:152──▶ (A k).Infinite
```

1. **`corrected169_of_APDev_signed220` (220Canonical:735-771) is
   pointwise in `X`.**  For each fixed `X` it uses the AP bound at
   `X`, the signed bound at `X`, the unconditional exception bound
   `sum_exc_le169` at `X`, and the per-level bound
   `abs_split_pair_signed_le220` at `X`.  Hence it restricts to any
   set of `X`'s verbatim: geometric points included.  Its output
   scale is exactly the max of the three input scales at `X`.

2. **`UBAveragedHypFour_of_corrected169` (169:932-1256) is pointwise
   in `X` given `ε`, and its error budget is `o(π(X))`.**
   Per level (`hper`, 169:998-1092) `badFour ≤ (5/2)(X/logX)·ℓ⁻² +
   dev_ℓ + CE`; summing over `ℓ>y₀` gives three terms: the main-tail
   `≤(ε/4)π(X)` by taking `y₀` large (lines 1121-1138, uses
   `1/y₀≤ε/20` and `π(X)≥X/(2logX)`), the exception term
   `≤(ε/2)π(X)` eventually (lines 1202-1243, unconditional log-cube),
   and the deviation term, bounded by the corrected sum over *all*
   levels via `Finset.sum_le_sum_of_subset_of_nonneg`
   `hsubset` (lines 1171-1173, the single use `hH X hXu`).  The only
   place the `X/(logX)²` scale of `Corrected169` is spent is
   `herr_bound` (lines 1139-1162): `C·X/(logX)² ≤ (ε/4)·π(X)`,
   proved by `C/logX ≤ ε/8` eventually.  **Any deviation bound that
   is `o(π(X))`, equivalently `o(X/logX)` since
   `X/(2logX)≤π(X)≤2X/logX` eventually
   (`primeCounting_bounds_eventually`, Phase39:38), closes the same
   step** with `ε/8` in place of `C/logX`: this file's
   `UBAveragedGeo228_of_correctedGeo228` is that proof, with the
   `herr_bound` block replaced by
   `dev ≤ (ε/8)(X/logX) ≤ (ε/4)π(X)`.  Conversely a fixed-constant
   `O(X/logX)` deviation bound does **not** close this step for
   arbitrary `ε>0`: it would need `C·X/logX ≤ (ε/4)π(X)≤(ε/2)X/logX`
   for all small `ε`, impossible when `ε<2C` (scale lemma
   `scale_X_div_log_not_littleO228` below).  So `o(X/logX)` is the
   weakest *scale* the `∀ε` conclusion `UBAveragedHypFour` accepts.

3. **`SectorDensityHypFour_of_SectorSplitHypFour_UBAvg` (80:163-187)
   is pointwise in `X` and uses `UBAveragedHypFour` at the single
   value `ε=δ/8`** (line 170), where `δ` comes from
   `SectorSplitHypFour`.  Per `X` it combines the FinPass lower
   bound (Phase43:379, eventually in `X`), the bad-sum bound at
   `ε=δ/8`, the unconditional large tail (Phase42:239, eventually
   in `X`), and `finPass_card_le`.  Hence it also restricts to
   geometric points verbatim (`sectorGeo228_of_UBAveragedGeo228`).

4. **`tendsto_sumInvPrimeFour_of_DensityHyp` (39:113-381) is the one
   genuinely `∀X`-consuming step — but it only samples density at
   block endpoints.**  With `X_j=Y·R^j`, `R>16/c`, the block count
   `hcard` (lines 234-264) uses density at `X_{j+1}` (line 258:
   `hX0 (Y*R^(j+1)) …`) and the trivial bound `admCard≤π` at `X_j`;
   the conclusion then follows by monotonicity
   `sumInvPrimeFour_mono` (39:104) from lower bounds at the
   endpoints `X_J`.  Two consequences:
   * **Arbitrary frequent/liminf density does NOT suffice here**
     (Tier C): sector primes could be concentrated in blocks just
     below a sparse sequence `X_j` (doubly exponential gaps), giving
     density `≥δ` at each `X_j` but reciprocal contribution
     `≍1/log X_j` per block, summable.  No implication
     "frequent sector density ⟹ `Tendsto sumInvPrimeFour atTop`"
     is available, and the block proof shows why: it needs a
     positive-density point in *every* multiplicative block.
   * **Geometric density DOES suffice, and even upgrades to full
     `∀X` density** (`density228_of_sectorGeo228`): for
     `X_j≤X<X_{j+1}`, monotonicity of `sectorLeFour`
     (Phase40:107) gives `admCard(X)≥sectorCard(X_j)≥δπ(X_j)`, while
     the two-sided π bounds give
     `π(X)≤π(X_{j+1})≤2X_{j+1}/logX_{j+1}≤2R·X_j/logX_j≤4R·π(X_j)`.
     Hence `admCard(X)≥(δ/4R)π(X)` for *all* large `X`: the fixed
     ratio `R` is exactly what bounds the π-growth across one
     block.  After this upgrade the existing Phase 39 theorem
     applies unchanged.  This is the weakest X-quantifier form the
     package accepts: geometric subsequence (any fixed ratio ≥2,
     thinned if needed), as opposed to arbitrary unbounded sets.

5. **Downstream of the reciprocal divergence nothing else touches
   `X`.**  `tendsto_mainFour_of_PPowHyp219_…` (219:234) consumes
   `Tendsto (sumInvPrimeFour k) atTop atTop` (a filter statement,
   supplied by step 4) and `PPowHyp219 k`;
   `tendsto_nuSumFour_of_tendsto_mainFour_of_weakSigned168`
   (168:169) is eventually-pointwise + filter;
   `solutionSet_infinite_of_tendsto_nuSumFour` (21:152) uses only
   the filter divergence (`nuSumFour_tendsto_unbounded`, 21:119).

## Q1(i) resolved: the `a = 4`-only weakening does NOT work

Phase 221SC splits the signed sum into the `a=4` and `a=k` pieces
(`KummerSignedRemainder221SC_iff_split`, Phase221SignedCollapse),
and Phase 220 (220:735) shows the total is what Corrected169
consumes.  If only the `a=k` piece is `O(X/(logX)²)` and the `a=4`
piece is merely `O(X/logX)` (in fact the proved unconditional
weighted bound is only `O(X)`: `sum_weighted_fourSignedPiece_le225`,
Phase225:923-954, `∑(2ℓ)⁻¹fourPiece ≤ X/2+(3/2)logX`), the total is
`O(X/logX)` with a fixed constant — which by §(B)2 is **over the
`o(X/logX)` budget by an arbitrary constant factor**, and the
geometric restriction does not help (the same failure occurs at
every geometric point).  Formally at scale level:
`scale_X_div_log_not_littleO228` (the scale `X/logX` is not
`o(X/logX)`) and `four_weak_gap225` (Phase225:973, `X/logX` is
`(logX)×` the `X/(logX)²` scale).  What the `a=4` piece needs is
exactly `o(X/logX)` summed (its little-o piece form), which is what
`FourPartHyp225` supplies after Cauchy–Schwarz
(`FourSignedRemainder221SC_of_fourPart225`, Phase225:997).  Dropping
the `a=4` input entirely leaves only the `O(X)` trivial bound,
worse by a further `logX` factor.  The one true saving on the
`a=4` side is already in Phase 225: the *repaired* statistic
(principal `j=ℓ` excluded) has structural floor `0`, unlike the
false old `DyadicChiSqHyp221` conjunct.

## Strictness of the weakening (Tier B, scale level)

`KummerSignedRemainderGeo228` is strictly weaker than
`KummerSignedRemainder220` **as a scale+quantifier scheme**:
the abstract scale `f(X)=X/(logX·√(logX))` satisfies the little-o
bound along every `X` (hence along any geometric subsequence) but
no bound `f(X)≤C·X/(logX)²` eventually
(`scale_X_div_log_three_half228_littleO`,
`scale_X_div_log_three_half228_not_old`).  For the actual
(not-known-to-be-large) signed sum this is a statement about the
two *forms*: the new form admits scales the old form excludes,
and admits geometric-only control.  No claim is made that the
actual sum fails the old bound (that would refute the old input,
which is open/false-or-true unknown); the implication proved in
Lean is old ⟹ new, and the new-input master is proved
unconditionally as an implication.

## (C) What this does and does not buy upstream

* The Phase 225/227 chi-square inputs (`KChiSqOnly225`,
  `FourPartHyp225` via `UniformEquidK227`/`UniformChi227`) prove the
  **old** `∀X`, `O(X/(logX)²)` bound through Cauchy–Schwarz in `ℓ`
  (`dyadic_arith221`, Phase225:442-447: chi-square sums
  `≤C·X√X/(logX)⁶` and `#levels≤2√X·logX` multiply to exactly
  `X/(logX)²`).  For those routes the weakening buys nothing —
  they already prove the stronger statement; `master_of_named228`
  is the compositional corollary.
* The weakening buys room exactly where a future route might only
  prove a liminf/averaged statement: (i) Cauchy–Schwarz in `ℓ` at
  the little-o scale needs chi-square sums only
  `o(X√X/(logX)⁴)`-shaped (two fewer log powers in the
  `#levels` budget after the `√X` cancellation), and (ii) a route
  that naturally controls the remainder only at block endpoints
  `Y·R^j` (e.g. dyadic-block or averaged-over-blocks arguments)
  now feeds the terminal package directly, with fixed ratio `R`
  being sufficient by §(B)4.  Arbitrary-subsequence or averaged
  control without ratio control remains insufficient by the
  Tier C block-concentration obstruction in §(B)4.

All new hypotheses introduced here are *definitions* packaging the
weaker forms; the theorems are implications between named inputs.
No infinitude is proved unconditionally; Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## Elementary scale and geometric-sequence helpers -/

/-- **Log-power downgrade (Phase 228, Tier A):** if `C/D ≤ log X`
with `D>0`, `C≥0`, then `C·X/(logX)² ≤ D·(X/logX)`.  One helper for
every scale downgrade below (`1/logX` from the old `1/(logX)²`, and
the `ε/3`-budgets in the corrected assembly). -/
theorem mul_div_log_sq_le_of_log_ge228 {C D : ℝ} {X : ℕ} (hD : 0 < D)
    (_hC : 0 ≤ C) (hlog : 0 < Real.log (X : ℝ))
    (hge : C / D ≤ Real.log (X : ℝ)) :
    C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤ D * ((X : ℝ) / Real.log (X : ℝ)) := by
  have hCdiv : C / Real.log (X : ℝ) ≤ D := by
    rw [div_le_iff₀ hlog]
    have h2 : C ≤ Real.log (X : ℝ) * D := (div_le_iff₀ hD).mp hge
    rw [mul_comm (Real.log (X : ℝ)) D] at h2
    exact h2
  have heq : C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
      (C / Real.log (X : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by
    field_simp [hlog.ne']
  rw [heq]
  exact mul_le_mul_of_nonneg_right hCdiv
    (div_nonneg (Nat.cast_nonneg X) hlog.le)

/-- **Geometric points are unbounded (Phase 228):** for `Y≥1`,
`R≥2` and any `M`, some `Y·R^j ≥ M`. -/
theorem exists_geo_ge228 {Y R M : ℕ} (hY : 1 ≤ Y) (hR : 2 ≤ R) :
    ∃ j : ℕ, M ≤ Y * R ^ j := by
  refine ⟨M, ?_⟩
  calc M ≤ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ R ^ M := Nat.pow_le_pow_left hR M
    _ ≤ Y * R ^ M := Nat.le_mul_of_pos_left _ (by omega)

/-- **Geometric points eventually dominate any bound (Phase 228).** -/
theorem geo_eventually_ge228 {Y R : ℕ} (hY : 1 ≤ Y) (hR : 2 ≤ R) (M : ℕ) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, M ≤ Y * R ^ j := by
  obtain ⟨jM, hjM⟩ := exists_geo_ge228 (M := M) hY hR
  exact ⟨jM, fun j hj => le_trans hjM
    (Nat.mul_le_mul_left Y (pow_le_pow_right₀ (by omega : 1 ≤ R) hj))⟩

/-- **Geometric bracketing (Phase 228):** every `X ≥ Y·R^{j₁}` lies
in a block `[Y·R^j, Y·R^{j+1})` with `j ≥ j₁`.  This is the
quantifier bridge between geometric-subsequence density and
all-`X` density. -/
theorem geo_bracket228 {Y R X j₁ : ℕ} (hY : 1 ≤ Y) (hR : 2 ≤ R)
    (hX : Y * R ^ j₁ ≤ X) :
    ∃ j ≥ j₁, Y * R ^ j ≤ X ∧ X < Y * R ^ (j + 1) := by
  classical
  have hR1 : 1 ≤ R := by omega
  have hex : ∃ m : ℕ, X < Y * R ^ m := by
    obtain ⟨m, hm⟩ := exists_geo_ge228 (M := X + 1) hY hR
    exact ⟨m, lt_of_lt_of_le (Nat.lt_succ_self X) hm⟩
  set m0 := Nat.find hex with hm0def
  have hm0 : X < Y * R ^ m0 := Nat.find_spec hex
  have hYle : Y ≤ Y * R ^ j₁ := by
    calc Y = Y * 1 := (mul_one Y).symm
      _ ≤ Y * R ^ j₁ := Nat.mul_le_mul_left Y (one_le_pow₀ hR1)
  have hm0pos : 0 < m0 := by
    by_contra h0
    have h00 : m0 = 0 := by omega
    rw [h00] at hm0
    simp only [pow_zero, mul_one] at hm0
    exact absurd (lt_of_lt_of_le hm0 hYle) (not_lt_of_ge hX)
  refine ⟨m0 - 1, ?_, ?_, ?_⟩
  · by_contra hlt
    have hlt' : m0 - 1 < j₁ := lt_of_not_ge hlt
    have hm0j1 : m0 ≤ j₁ := by omega
    have hmono : Y * R ^ m0 ≤ Y * R ^ j₁ :=
      Nat.mul_le_mul_left Y (pow_le_pow_right₀ hR1 hm0j1)
    exact absurd (lt_of_lt_of_le hm0 hmono) (not_lt_of_ge hX)
  · have hnot : ¬ X < Y * R ^ (m0 - 1) := by
      intro hlt
      have hle := Nat.find_min' hex hlt
      omega
    exact le_of_not_gt hnot
  · rw [Nat.sub_add_cancel hm0pos]
    exact hm0

/-! ## The weaker named inputs (Phase 228) -/

/-- **Weakened Kummer signed remainder — geometric little-o form
(Phase 228; named/open).**  For every `ε>0` there are a start
`Y≥1`, a ratio `R≥2` and a threshold index `j₀` such that at every
geometric point `X=Y·R^j`, `j≥j₀`, the summed canonical signed
deviation is at most `ε·X/logX`.  Strictly weaker than
`KummerSignedRemainder220` in both scale (`o(X/logX)` in place of
`O(X/(logX)²)`) and quantifier (geometric subsequence in place of
all large `X`); see the file header for the consumer audit showing
this is exactly what the terminal package consumes. -/
def KummerSignedRemainderGeo228 (k : ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y R j₀ : ℕ, 1 ≤ Y ∧ 2 ≤ R ∧ ∀ j ≥ j₀,
    (∑ ℓ ∈ levelRange169 (Y * R ^ j),
        kummerSignedDev220 (Y * R ^ j) ℓ k) ≤
      ε * (((Y * R ^ j : ℕ) : ℝ) / Real.log ((Y * R ^ j : ℕ) : ℝ))

/-- **Old signed remainder implies the geometric little-o form
(Phase 228).**  From `C·X/(logX)²` with `logX ≥ C/ε` along any
geometric sequence dominating the old threshold. -/
theorem KummerSignedRemainderGeo228_of_KummerSignedRemainder220 {k : ℤ}
    (h : KummerSignedRemainder220 k) :
    KummerSignedRemainderGeo228 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  intro ε hε
  obtain ⟨Xlog, hXlog⟩ := exists_forall_log_ge (C / ε)
  obtain ⟨j₀, hj₀⟩ := geo_eventually_ge228 (Y := X₀ + 1) (R := 2)
    (by omega) (le_refl 2) (max X₀ Xlog)
  refine ⟨X₀ + 1, 2, j₀, by omega, le_refl 2, fun j hj => ?_⟩
  have hMX : max X₀ Xlog ≤ (X₀ + 1) * 2 ^ j := hj₀ j hj
  have hX₀le : X₀ ≤ (X₀ + 1) * 2 ^ j := le_trans (le_max_left _ _) hMX
  have hlogge : C / ε ≤ Real.log (((X₀ + 1) * 2 ^ j : ℕ) : ℝ) :=
    hXlog _ (le_trans (le_max_right _ _) hMX)
  have hlogpos : 0 < Real.log (((X₀ + 1) * 2 ^ j : ℕ) : ℝ) :=
    lt_of_lt_of_le (div_pos hC hε) hlogge
  exact le_trans (hb _ hX₀le)
    (mul_div_log_sq_le_of_log_ge228 hε hC.le hlogpos hlogge)

/-- **Phase 225 named chi-square package implies the weakened
input (Phase 228):** `KChiSqOnly225 k → FourPartHyp225 k →
KummerSignedRemainderGeo228 k`, by composing `master_of_named225`
(Phase225:1009) with the downgrade above. -/
theorem master_of_named228 {k : ℤ} (hk : k ≠ 0)
    (hkchi : KChiSqOnly225 k) (h4 : FourPartHyp225 k) :
    KummerSignedRemainderGeo228 k :=
  KummerSignedRemainderGeo228_of_KummerSignedRemainder220
    (master_of_named225 hk hkchi h4)

/-- **Corrected averaged Chebotarev, geometric little-o form
(Phase 228):** the corrected pair-deviation sum is `o(X/logX)`
along a geometric subsequence (start/ratio per `ε`).  This is the
exact output shape consumed by the Phase 169 `∀ε`-UB proof
restricted to geometric points. -/
def CorrectedGeoLittleO228 (k : ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y R j₀ : ℕ, 1 ≤ Y ∧ 2 ≤ R ∧ ∀ j ≥ j₀,
    (∑ ℓ ∈ levelRange169 (Y * R ^ j),
        (|(((splitPrimesLe (M4 ℓ k) (Y * R ^ j)).card : ℝ)) -
            ((Y * R ^ j : ℕ) : ℝ) /
              ((ℓ : ℝ) * ((ℓ : ℝ) - 1) *
                Real.log ((Y * R ^ j : ℕ) : ℝ))| +
         |(((splitPrimesLe (Mk ℓ k) (Y * R ^ j)).card : ℝ)) -
            ((Y * R ^ j : ℕ) : ℝ) /
              (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) *
                Real.log ((Y * R ^ j : ℕ) : ℝ))|)) ≤
      ε * (((Y * R ^ j : ℕ) : ℝ) / Real.log ((Y * R ^ j : ℕ) : ℝ))

/-- **Averaged UB, geometric form (Phase 228):** the Phase 80
`UBAveragedHypFour` conclusion restricted to a geometric
subsequence (start/ratio per `ε`).  Only `ε=δ/8` is consumed
downstream (Phase80:170). -/
def UBAveragedGeo228 (k : ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y₀ Y R j₀ : ℕ, 1 ≤ y₀ ∧ 1 ≤ Y ∧ 2 ≤ R ∧
    ∀ j ≥ j₀,
      (∑ ℓ ∈ (Finset.Icc (y₀ + 1) (Y * R ^ j)).filter
          (fun ℓ : ℕ => ℓ.Prime ∧
            (ℓ : ℝ) ≤ Real.sqrt ((Y * R ^ j : ℕ) : ℝ) *
              Real.log ((Y * R ^ j : ℕ) : ℝ)),
        (badFour k (Y * R ^ j) ℓ : ℝ)) ≤
        ε * (Nat.primeCounting (Y * R ^ j) : ℝ)

/-- **Sector density, geometric form (Phase 228):** positive
sector density along a geometric subsequence.  Upgraded to full
`DensityHypFour` in `density228_of_sectorGeo228` via monotonicity
and the two-sided π bounds across one block. -/
def SectorGeo228 (k : ℤ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ Y R j₀ : ℕ, 1 ≤ Y ∧ 2 ≤ R ∧ ∀ j ≥ j₀,
    δ * (Nat.primeCounting (Y * R ^ j) : ℝ) ≤
      ((sectorLeFour k (Y * R ^ j)).card : ℝ)

/-- **Corrected geometric little-o from the signed geometric input
(Phase 228):** `APDevSmallHyp172 k + KummerSignedRemainderGeo228 k ⟹
CorrectedGeoLittleO228 k`, by the pointwise Phase 220 calc at each
geometric point: the AP part is downgraded from `X/(logX)²` to
`(ε/3)(X/logX)` once `logX ≥ C₁/(ε/3)`, the exception sum likewise
(`C=1`), and the signed part is the hypothesis at `ε/3`. -/
theorem correctedGeoLittleO228_of_signedGeo228 {k : ℤ} (hk : k ≠ 0)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainderGeo228 k) :
    CorrectedGeoLittleO228 k := by
  classical
  obtain ⟨C₁, hC₁, X₁, hAPb⟩ := APDeviationHyp172_of_small172 hAP
  obtain ⟨Xe, hXe⟩ := sum_exc_le169 hk
  intro ε hε
  obtain ⟨Y, R, j₁, hY, hR, hSb⟩ := hS (ε / 3) (by linarith)
  obtain ⟨Xlog, hXlog⟩ := exists_forall_log_ge (max (C₁ / (ε / 3)) (1 / (ε / 3)))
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
  have hlogge₁ : C₁ / (ε / 3) ≤ Real.log (X : ℝ) :=
    le_trans (le_max_left _ _) (hXlog X hXlogX)
  have hlogge₂ : (1 : ℝ) / (ε / 3) ≤ Real.log (X : ℝ) :=
    le_trans (le_max_right _ _) (hXlog X hXlogX)
  have hlogpos : 0 < Real.log (X : ℝ) :=
    lt_of_lt_of_le (div_pos one_pos (by linarith)) hlogge₂
  have hAPle : (∑ ℓ ∈ levelRange169 X, apDev172 X ℓ k) ≤
      (ε / 3) * ((X : ℝ) / Real.log (X : ℝ)) :=
    le_trans (hAPb X hX₁)
      (mul_div_log_sq_le_of_log_ge228 (by linarith) hC₁.le hlogpos hlogge₁)
  have hExc : (∑ ℓ ∈ levelRange169 X,
        ((((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ)) +
          (((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ)))) ≤
      (ε / 3) * ((X : ℝ) / Real.log (X : ℝ)) := by
    refine le_trans (hXe X hXeX) ?_
    have h1 := mul_div_log_sq_le_of_log_ge228 (C := (1 : ℝ)) (by linarith)
      (by norm_num) hlogpos hlogge₂
    simpa using h1
  have hSle : (∑ ℓ ∈ levelRange169 X, kummerSignedDev220 X ℓ k) ≤
      (ε / 3) * ((X : ℝ) / Real.log (X : ℝ)) := hSb j hj₁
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
    _ ≤ ((ε / 3) * ((X : ℝ) / Real.log (X : ℝ)) +
          (ε / 3) * ((X : ℝ) / Real.log (X : ℝ))) +
          (ε / 3) * ((X : ℝ) / Real.log (X : ℝ)) :=
        add_le_add (add_le_add hAPle hSle) hExc
    _ = ε * ((X : ℝ) / Real.log (X : ℝ)) := by ring

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Geometric averaged UB from corrected geometric little-o
(Phase 228):** `CorrectedGeoLittleO228 k ⟹ UBAveragedGeo228 k`.
This is Phase 169's `UBAveragedHypFour_of_corrected169` run at the
geometric points `X = Y·R^j`: the per-level bad-count decomposition,
main-tail bound and exception bound are unchanged; the single
changed budget is the deviation term, now
`dev ≤ (ε/8)(X/logX) ≤ (ε/4)π(X)` (from `X/logX ≤ 2π(X)`), replacing
Phase 169's `C·X/(logX)² ≤ (ε/4)π(X)` via `C/logX ≤ ε/8`.  The
`∀X≥X₀` thresholds become a threshold index `j₀` past which the
geometric point dominates the (unconditional) `X₁,X₂` thresholds. -/
theorem UBAveragedGeo228_of_correctedGeo228 {k : ℤ}
    (hk : k ≠ 0) (_hk1 : k ≠ 1) (_hkm1 : k ≠ -1)
    (hH : CorrectedGeoLittleO228 k) :
    UBAveragedGeo228 k := by
  classical
  intro ε hε
  obtain ⟨Y, R, j₁, hY, hR, hCorr⟩ := hH (ε / 8) (by linarith)
  set CE : ℝ := ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) with hCEdef
  have hCEpos : (0 : ℝ) < CE := by
    rw [hCEdef]
    exact_mod_cast (by omega : 0 < 4 + k.natAbs.primeFactors.card)
  set y₀ : ℕ := max 3 (⌈20 / ε⌉₊ + 1) with hy₀def
  have hy₀3 : 3 ≤ y₀ := le_max_left _ _
  have hy₀1 : 1 ≤ y₀ := by omega
  have hy₀pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast (by omega : 0 < y₀)
  have hInvy₀ : (1 : ℝ) / (y₀ : ℝ) ≤ ε / 20 := by
    have hgt : (20 : ℝ) / ε < (y₀ : ℝ) := by
      have h1 : (20 : ℝ) / ε ≤ (⌈20 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈20 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (y₀ : ℝ) := by
        rw [hy₀def]
        exact_mod_cast le_max_right _ _
      have h3 : (20 : ℝ) / ε < ((⌈20 / ε⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [h1]
      linarith [h2, h3]
    have h4 : (20 : ℝ) < (y₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
    have hlt : (1 : ℝ) / (y₀ : ℝ) < ε / 20 := by
      rw [div_lt_iff₀ hy₀pos]
      nlinarith [h4]
    exact hlt.le
  obtain ⟨X₁, hX₁⟩ := exists_forall_primeCounting_ge
  obtain ⟨X₂, hX₂⟩ := eventually_log_cube_le
    (show (0 : ℝ) < ε / (8 * CE) from div_pos hε (mul_pos (by norm_num) hCEpos))
  obtain ⟨j₂, hj₂⟩ := geo_eventually_ge228 hY hR (max X₁ X₂)
  refine ⟨y₀, Y, R, max j₁ j₂, hy₀1, hY, hR, fun j hj => ?_⟩
  set X : ℕ := Y * R ^ j with hXdef
  have hj₁ : j₁ ≤ j := le_trans (le_max_left _ _) hj
  have hj₂' : j₂ ≤ j := le_trans (le_max_right _ _) hj
  have hMX : max X₁ X₂ ≤ X := hj₂ j hj₂'
  have hX1' : X₁ ≤ X := le_trans (le_max_left _ _) hMX
  have hX2' : X₂ ≤ X := le_trans (le_max_right _ _) hMX
  obtain ⟨hX16, hπX⟩ := hX₁ X hX1'
  obtain ⟨hlog1, hlogcube⟩ := hX₂ X hX2'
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
      (ε / 4) * (Nat.primeCounting X : ℝ) := by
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
      _ ≤ 5 * (ε / 20) * (Nat.primeCounting X : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hInvy₀ (by norm_num)) hπnn
      _ = (ε / 4) * (Nat.primeCounting X : ℝ) := by ring
  have herr_bound : (ε / 8) * ((X : ℝ) / Real.log (X : ℝ)) ≤
      (ε / 4) * (Nat.primeCounting X : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hXlog_le (show (0 : ℝ) ≤ ε / 8 by linarith)
    have heq : (ε / 8) * (2 * (Nat.primeCounting X : ℝ)) =
        (ε / 4) * (Nat.primeCounting X : ℝ) := by ring
    rw [heq] at h
    exact h
  have herr_final :
      (∑ ℓ ∈ S,
        (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
            (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
         |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
            (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|)) ≤
        (ε / 4) * (Nat.primeCounting X : ℝ) := by
    refine le_trans ?_ herr_bound
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun ℓ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))) ?_
    exact hCorr j hj₁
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
  have hexc_final : (∑ _ℓ ∈ S, CE) ≤ (ε / 2) * (Nat.primeCounting X : ℝ) := by
    have hconst : (∑ _ℓ ∈ S, CE) = (S.card : ℝ) * CE := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hstep1 : (S.card : ℝ) * CE ≤
        (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) * CE :=
      mul_le_mul_of_nonneg_right hScard hCEpos.le
    refine le_trans hstep1 ?_
    have hkey : (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) * CE ≤
        (ε / 2) * ((X : ℝ) / (2 * Real.log (X : ℝ))) := by
      have heq2 : (ε / 2) * ((X : ℝ) / (2 * Real.log (X : ℝ))) =
          ((ε / 2) * (X : ℝ)) / (2 * Real.log (X : ℝ)) := by ring
      rw [heq2, le_div_iff₀ (by linarith [hlogX] : (0 : ℝ) < 2 * Real.log (X : ℝ))]
      have hlog23 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 3 := by
        calc (Real.log (X : ℝ)) ^ 2 = (Real.log (X : ℝ)) ^ 2 * 1 := by ring
          _ ≤ (Real.log (X : ℝ)) ^ 2 * Real.log (X : ℝ) :=
              mul_le_mul_of_nonneg_left hlog1 (pow_nonneg hlogX.le 2)
          _ = (Real.log (X : ℝ)) ^ 3 := by ring
      have hsnn : (0 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
      have hs2 : (Real.sqrt (X : ℝ)) ^ 2 = (X : ℝ) :=
        Real.sq_sqrt (by exact_mod_cast Nat.zero_le X)
      have hcoef : 4 * CE * (ε / (8 * CE)) = ε / 2 := by
        field_simp
        ring
      calc (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) * CE *
              (2 * Real.log (X : ℝ))
          = 4 * CE * (Real.log (X : ℝ)) ^ 2 * Real.sqrt (X : ℝ) := by ring
        _ ≤ 4 * CE * (Real.log (X : ℝ)) ^ 3 * Real.sqrt (X : ℝ) := by
            have h1 : 4 * CE * (Real.log (X : ℝ)) ^ 2 * Real.sqrt (X : ℝ) ≤
                4 * CE * (Real.log (X : ℝ)) ^ 3 * Real.sqrt (X : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ hsnn
              exact mul_le_mul_of_nonneg_left hlog23 (by positivity)
            exact h1
        _ ≤ 4 * CE * ((ε / (8 * CE)) * Real.sqrt (X : ℝ)) * Real.sqrt (X : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlogcube (by positivity)) hsnn
        _ = (ε / 2) * (X : ℝ) := by
            have heq3 : 4 * CE * ((ε / (8 * CE)) * Real.sqrt (X : ℝ)) *
                  Real.sqrt (X : ℝ) =
                (4 * CE * (ε / (8 * CE))) * (Real.sqrt (X : ℝ)) ^ 2 := by ring
            rw [heq3, hcoef, hs2]
    exact le_trans hkey (mul_le_mul_of_nonneg_left hπX (by linarith [hε.le]))
  calc (∑ ℓ ∈ S, (badFour k X ℓ : ℝ))
      ≤ (∑ ℓ ∈ S, ((5 / 2) * ((X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2)) +
          (∑ ℓ ∈ S,
            (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
                (X : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))| +
             |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
                (X : ℝ) / (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log (X : ℝ))|)) +
          ∑ _ℓ ∈ S, CE := hsum1
    _ ≤ (ε / 4) * (Nat.primeCounting X : ℝ) +
          (ε / 4) * (Nat.primeCounting X : ℝ) +
          (ε / 2) * (Nat.primeCounting X : ℝ) :=
        add_le_add (add_le_add hfirst herr_final) hexc_final
    _ = ε * (Nat.primeCounting X : ℝ) := by ring

/-- **Sector density on a geometric subsequence (Phase 228):**
`SectorSplitHypFour k + UBAveragedGeo228 k ⟹ SectorGeo228 k`, by
Phase 80's `SectorDensityHypFour_of_SectorSplitHypFour_UBAvg`
(80:163-187) run at the geometric points: FinPass lower bound,
averaged bad-sum at the single value `ε=δ/8`, and the unconditional
large tail are all eventually-in-`X`, hence hold past a threshold
index along `Y·R^j`. -/
theorem sectorGeo228_of_UBAveragedGeo228 {k : ℤ}
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hsplit : SectorSplitHypFour k) (havg : UBAveragedGeo228 k) :
    SectorGeo228 k := by
  classical
  obtain ⟨δ, hδ, y₀s, _hy₀s, hfinLB⟩ :=
    finPass_lower_bound_of_SectorSplitHypFour hsplit
  obtain ⟨y₀a, Y, R, ja, _hy₀a1, hY, hR, havgX⟩ := havg (δ / 8) (by linarith)
  set y₀ : ℕ := max y₀s y₀a with hy₀def
  have hy₀s_le : y₀s ≤ y₀ := le_max_left _ _
  have hy₀a_le : y₀a ≤ y₀ := le_max_right _ _
  obtain ⟨X₀fin, hfin⟩ := hfinLB y₀ hy₀s_le
  obtain ⟨X₂, hX₂⟩ := (LargeTailHypFour_of_ne hk1 hkm1) (δ / 8) (by linarith)
  obtain ⟨j₂, hj₂⟩ := geo_eventually_ge228 hY hR (max X₀fin X₂)
  refine ⟨δ / 4, by linarith, Y, R, max ja j₂, hY, hR, fun j hj => ?_⟩
  have hja : ja ≤ j := le_trans (le_max_left _ _) hj
  have hj₂' : j₂ ≤ j := le_trans (le_max_right _ _) hj
  have hMX : max X₀fin X₂ ≤ Y * R ^ j := hj₂ j hj₂'
  set X : ℕ := Y * R ^ j with hXdef
  have hXfin : X₀fin ≤ X := le_trans (le_max_left _ _) hMX
  have hXX₂ : X₂ ≤ X := le_trans (le_max_right _ _) hMX
  have hFinX := hfin X hXfin
  have hLargeX := hX₂ X hXX₂
  have hbadsum : (∑ ℓ ∈ (Finset.Icc (y₀ + 1) X).filter
        (fun ℓ : ℕ => ℓ.Prime ∧
          (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ)),
        (badFour k X ℓ : ℝ)) ≤ (δ / 8) * (Nat.primeCounting X : ℝ) :=
    le_trans (badFourSum_le_of_le hy₀a_le) (havgX j hja)
  have hbound := finPass_card_le k X y₀
  linarith [hFinX, hbadsum, hLargeX, hbound]

/-- **Geometric sector density upgrades to full density
(Phase 228, Tier A):** `SectorGeo228 k ⟹ DensityHypFour k` with
constant `d/(4R)`.  For `X` in the block `[Y·R^j, Y·R^{j+1})`,
monotonicity of `sectorLeFour` (Phase40:107) bounds the admissible
count below by the sector count at the block's left endpoint, and
the two-sided π bounds (`primeCounting_bounds_eventually`,
Phase39:38) bound `π(X) ≤ π(Y·R^{j+1}) ≤ 4R·π(Y·R^j)`: the fixed
ratio `R` controls π-growth across one block.  This is the step
that makes a geometric subsequence sufficient in place of all
large `X` (cf. header §(B)4). -/
theorem density228_of_sectorGeo228 {k : ℤ} (h : SectorGeo228 k) :
    DensityHypFour k := by
  classical
  obtain ⟨d, hd, Y, R, j₀, hY, hR, hsec⟩ := h
  have hR1 : 1 ≤ R := by omega
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  obtain ⟨Xπ, hπ⟩ := primeCounting_bounds_eventually
  obtain ⟨ja, hja⟩ := geo_eventually_ge228 hY hR (max Xπ 3)
  refine ⟨d / (4 * (R : ℝ)), div_pos hd (by positivity),
    Y * R ^ (max j₀ ja), fun X hX => ?_⟩
  obtain ⟨j, hj1le, hjleX, hXlt⟩ := geo_bracket228 hY hR hX
  have hjge0 : j₀ ≤ j := le_trans (le_max_left _ _) hj1le
  have hjgeja : ja ≤ j := le_trans (le_max_right _ _) hj1le
  have hXjM : max Xπ 3 ≤ Y * R ^ j := hja j hjgeja
  have hXjπ : Xπ ≤ Y * R ^ j := le_trans (le_max_left _ _) hXjM
  have hXj3 : 3 ≤ Y * R ^ j := le_trans (le_max_right _ _) hXjM
  have hpowmono : Y * R ^ j ≤ Y * R ^ (j + 1) :=
    Nat.mul_le_mul_left Y (pow_le_pow_right₀ hR1 (Nat.le_succ j))
  have hXj1π : Xπ ≤ Y * R ^ (j + 1) := le_trans hXjπ hpowmono
  have hXjpos : (0 : ℝ) < ((Y * R ^ j : ℕ) : ℝ) :=
    by exact_mod_cast Nat.mul_pos (by omega) (pow_pos (by omega : 0 < R) j)
  have hlogj : (0 : ℝ) < Real.log (((Y * R ^ j : ℕ)) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Y * R ^ j by omega))
  have hlogmono : Real.log (((Y * R ^ j : ℕ)) : ℝ) ≤
      Real.log (((Y * R ^ (j + 1) : ℕ)) : ℝ) :=
    Real.log_le_log hXjpos (by exact_mod_cast hpowmono)
  have hπstep : (Nat.primeCounting X : ℝ) ≤
      4 * (R : ℝ) * (Nat.primeCounting (Y * R ^ j) : ℝ) := by
    calc (Nat.primeCounting X : ℝ)
        ≤ (Nat.primeCounting (Y * R ^ (j + 1)) : ℝ) := by
          exact_mod_cast Nat.monotone_primeCounting hXlt.le
      _ ≤ 2 * (((Y * R ^ (j + 1) : ℕ)) : ℝ) /
            Real.log (((Y * R ^ (j + 1) : ℕ)) : ℝ) := (hπ _ hXj1π).2
      _ ≤ 2 * (((Y * R ^ (j + 1) : ℕ)) : ℝ) /
            Real.log (((Y * R ^ j : ℕ)) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogj hlogmono
      _ = (4 * (R : ℝ)) * ((((Y * R ^ j : ℕ)) : ℝ) /
            (2 * Real.log (((Y * R ^ j : ℕ)) : ℝ))) := by
          have hcast : (((Y * R ^ (j + 1) : ℕ)) : ℝ) =
              (((Y * R ^ j : ℕ)) : ℝ) * (R : ℝ) := by
            rw [pow_succ]
            push_cast
            ring
          rw [hcast]
          field_simp [hlogj.ne']
          ring
      _ ≤ (4 * (R : ℝ)) * (Nat.primeCounting (Y * R ^ j) : ℝ) :=
          mul_le_mul_of_nonneg_left (hπ _ hXjπ).1 (by positivity)
  have hadm : d * (Nat.primeCounting (Y * R ^ j) : ℝ) ≤
      ((admLeFour k X).card : ℝ) := by
    have h1 : ((sectorLeFour k (Y * R ^ j)).card : ℝ) ≤
        ((sectorLeFour k X).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (sectorLeFour_mono hjleX)
    have h2 : ((sectorLeFour k X).card : ℝ) ≤ ((admLeFour k X).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (sectorLeFour_subset_admLeFour k X)
    exact le_trans (le_trans (hsec j hjge0) h1) h2
  calc (d / (4 * (R : ℝ))) * (Nat.primeCounting X : ℝ)
      = d * ((Nat.primeCounting X : ℝ) / (4 * (R : ℝ))) := by ring
    _ ≤ d * (Nat.primeCounting (Y * R ^ j) : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hd.le
        rw [div_le_iff₀ (mul_pos (by norm_num) hRpos)]
        calc (Nat.primeCounting X : ℝ)
            ≤ 4 * (R : ℝ) * (Nat.primeCounting (Y * R ^ j) : ℝ) := hπstep
          _ = (Nat.primeCounting (Y * R ^ j) : ℝ) * (4 * (R : ℝ)) := by ring
    _ ≤ ((admLeFour k X).card : ℝ) := hadm

/-! ## Terminal masters from the weakened input -/

/-- **Terminal master from the weakened Kummer input, weak-signed
`PPowHyp219` form (Phase 228, Tier A as an implication):** finite
side (`HrAll`, `DeltaBasePosFour`) + `APDevSmallHyp172` +
`KummerSignedRemainderGeo228` (geometric little-o, in place of
`KummerSignedRemainder220`) + `WeakSignedEquidFour168 k c`, `c>0`, +
`PPowHyp219` (Phase 219, in place of `AbcPow10`) ⟹ `(A k).Infinite`.
Chain: §§(B)1-5 of the header; the Phase 171 finite-side discharge
of `SectorSplitHypFour` is copied.  Conditional on the named
inputs; no infinitude is claimed unconditionally. -/
theorem A_infinite_of_KummerSignedGeo228_weakSigned_PPowHyp219 {k : ℤ}
    {c : ℝ} (hc : 0 < c)
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hk0 : k ≠ 0) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainderGeo228 k)
    (hsigned : WeakSignedEquidFour168 k c) (hppow : PPowHyp219 k) :
    (A k).Infinite := by
  have hcount := idealCountingHyp_KMN hk0
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk0) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp hk0 hcount
  have hsplit : SectorSplitHypFour k :=
    sectorSplitHypFour_of_deltaBasePosFour hk0 hHr hPIT hDelta
  have hCorr : CorrectedGeoLittleO228 k :=
    correctedGeoLittleO228_of_signedGeo228 hk0 hAP hS
  have hUB : UBAveragedGeo228 k :=
    UBAveragedGeo228_of_correctedGeo228 hk0 hk1 hkm1 hCorr
  have hSec : SectorGeo228 k :=
    sectorGeo228_of_UBAveragedGeo228 hk1 hkm1 hsplit hUB
  have hDensity : DensityHypFour k := density228_of_sectorGeo228 hSec
  have htend : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop :=
    tendsto_sumInvPrimeFour_of_DensityHyp hDensity
  have hmain : Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop :=
    tendsto_mainFour_of_PPowHyp219_of_tendsto_sumInvPrimeFour hk0 hppow htend
  have hnu : Filter.Tendsto (nuSumFour k) Filter.atTop Filter.atTop :=
    tendsto_nuSumFour_of_tendsto_mainFour_of_weakSigned168 hc hmain hsigned
  have hsol : (solutionSet k).Infinite :=
    solutionSet_infinite_of_tendsto_nuSumFour hkeven hk0 hnu
  rw [← solutionSet_eq_A hk1]
  exact hsol

/-- **Terminal master from the weakened Kummer input, sharp signed
form (Phase 228):** the same master with `SignedEquidHypFour k`
(the `c=1/2` bridge, Phase168:149).  This is the Phase 219/225
terminal package with `KummerSignedRemainder220` replaced by
`KummerSignedRemainderGeo228` and `AbcPow10` by `PPowHyp219`. -/
theorem A_infinite_of_KummerSignedGeo228_SignedEquid_PPowHyp219 {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainderGeo228 k)
    (hsigned : SignedEquidHypFour k) (hppow : PPowHyp219 k) :
    (A k).Infinite :=
  A_infinite_of_KummerSignedGeo228_weakSigned_PPowHyp219 (by norm_num)
    hk1 hkm1 hk0 hkeven hHr hDelta hAP hS
    ((signedEquidHypFour_iff_weakHalf168 k).mp hsigned) hppow

/-- **Weakened-input master at `k = 6`:** finite side discharged
(`HrAll_of_HrOne hrOne_six`, `deltaBasePosFour_six`); conditional on
`APDevSmallHyp172 6`, `KummerSignedRemainderGeo228 6`,
`SignedEquidHypFour 6`, and `PPowHyp219 6` (all open/named). -/
theorem A_six_infinite_of_KummerSignedGeo228_PPowHyp219
    (hAP : APDevSmallHyp172 (6 : ℤ))
    (hS : KummerSignedRemainderGeo228 (6 : ℤ))
    (hsigned : SignedEquidHypFour (6 : ℤ)) (hppow : PPowHyp219 (6 : ℤ)) :
    (A (6 : ℤ)).Infinite :=
  A_infinite_of_KummerSignedGeo228_SignedEquid_PPowHyp219 (by norm_num)
    (by norm_num) (by norm_num) ⟨3, by norm_num⟩ (HrAll_of_HrOne hrOne_six)
    deltaBasePosFour_six hAP hS hsigned hppow

/-- **Weakened-input master at `k = 10`:** finite side discharged
(`HrAll_of_HrOne hrOne_ten`, `deltaBasePosFour_ten`); conditional on
`APDevSmallHyp172 10`, `KummerSignedRemainderGeo228 10`,
`SignedEquidHypFour 10`, and `PPowHyp219 10` (all open/named). -/
theorem A_ten_infinite_of_KummerSignedGeo228_PPowHyp219
    (hAP : APDevSmallHyp172 (10 : ℤ))
    (hS : KummerSignedRemainderGeo228 (10 : ℤ))
    (hsigned : SignedEquidHypFour (10 : ℤ)) (hppow : PPowHyp219 (10 : ℤ)) :
    (A (10 : ℤ)).Infinite :=
  A_infinite_of_KummerSignedGeo228_SignedEquid_PPowHyp219 (by norm_num)
    (by norm_num) (by norm_num) ⟨5, by norm_num⟩ (HrAll_of_HrOne hrOne_ten)
    deltaBasePosFour_ten hAP hS hsigned hppow

/-! ## Scale separation (Tier B): the weakening is strict, and
`O(X/logX)` is over budget -/

/-- **The scale `X/logX` is not `o(X/logX)` (Phase 228, Tier B):**
no eventually bound `X/logX ≤ ε·(X/logX)` holds for `ε=1/2`.
Hence a summed deviation known only to be `O(X/logX)` with a fixed
constant (e.g. an `a=4` piece at that scale plus an
`O(X/(logX)²)` `a=k` piece) does **not** meet the little-o budget
that the `∀ε` UBAveraged consumer requires (header §(B)2, Q1(i));
the proved unconditional `a=4` bound is `O(X)`
(`sum_weighted_fourSignedPiece_le225`, Phase225:923), a further
`logX` factor worse. -/
theorem scale_X_div_log_not_littleO228 :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (X : ℝ) / Real.log (X : ℝ) ≤ ε * ((X : ℝ) / Real.log (X : ℝ)) := by
  intro h
  obtain ⟨X₀, hX₀⟩ := h (1 / 2) (by norm_num)
  have hlog : (0 : ℝ) < Real.log ((max X₀ 3 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < max X₀ 3 by omega))
  have ht : (0 : ℝ) < ((max X₀ 3 : ℕ) : ℝ) / Real.log ((max X₀ 3 : ℕ) : ℝ) :=
    div_pos (by exact_mod_cast (show 0 < max X₀ 3 by omega)) hlog
  have hle := hX₀ (max X₀ 3) (le_max_left _ _)
  linarith

/-- **The scale `X/(logX·√(logX))` is `o(X/logX)` (Phase 228,
Tier B):** it satisfies the little-o scale of
`KummerSignedRemainderGeo228` at every large `X` (hence along any
geometric subsequence), since `√(logX) ≥ 1/ε` eventually. -/
theorem scale_X_div_log_three_half228_littleO :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (X : ℝ) / (Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ))) ≤
        ε * ((X : ℝ) / Real.log (X : ℝ)) := by
  intro ε hε
  obtain ⟨X₀, hX₀⟩ := exists_forall_log_ge ((1 / ε) ^ 2)
  refine ⟨max X₀ 3, fun X hX => ?_⟩
  have hlogge : (1 / ε) ^ 2 ≤ Real.log (X : ℝ) :=
    hX₀ X (le_trans (le_max_left _ _) hX)
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    lt_of_lt_of_le (pow_pos (one_div_pos.mpr hε) 2) hlogge
  have hsqrt : (1 : ℝ) / ε ≤ Real.sqrt (Real.log (X : ℝ)) :=
    (Real.le_sqrt (by positivity) hlogpos.le).mpr hlogge
  have ht : (0 : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) :=
    div_nonneg (Nat.cast_nonneg X) hlogpos.le
  have heq : (X : ℝ) / (Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ))) =
      ((X : ℝ) / Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) :=
    (div_div _ _ _).symm
  rw [heq]
  calc (((X : ℝ) / Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)))
      ≤ (((X : ℝ) / Real.log (X : ℝ)) / (1 / ε)) :=
        div_le_div_of_nonneg_left ht (one_div_pos.mpr hε) hsqrt
    _ = ε * ((X : ℝ) / Real.log (X : ℝ)) := by
        rw [one_div, div_inv_eq_mul]
        exact mul_comm _ _

/-- **The scale `X/(logX·√(logX))` is not `O(X/(logX)²)`
(Phase 228, Tier B):** no fixed `C` bounds it by
`C·X/(logX)²` eventually, since the ratio is `√(logX)→∞`.
Together with `scale_X_div_log_three_half228_littleO` this shows
the little-o scale in `KummerSignedRemainderGeo228` is strictly
weaker than the `X/(logX)²` scale of `KummerSignedRemainder220`
as a scheme (the geometric quantifier weakening is
`∀≥X₀ ⟹ geometric`, header §(B)4). -/
theorem scale_X_div_log_three_half228_not_old :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (X : ℝ) / (Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ))) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  rintro ⟨C, hC, X₀, hf⟩
  obtain ⟨Xlog, hXlog⟩ := exists_forall_log_ge (C ^ 2 + 1)
  set X : ℕ := max (max X₀ Xlog) 3 with hXdef
  have hX₀le : X₀ ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
  have hXlogle : Xlog ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hX3 : 3 ≤ X := le_max_right _ _
  have hlogge : C ^ 2 + 1 ≤ Real.log (X : ℝ) := hXlog X hXlogle
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    lt_of_lt_of_le (by positivity) hlogge
  have hslt : C < Real.sqrt (Real.log (X : ℝ)) :=
    (Real.lt_sqrt hC.le).mpr (by linarith)
  have hspos : (0 : ℝ) < Real.sqrt (Real.log (X : ℝ)) :=
    Real.sqrt_pos.mpr hlogpos
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    exact_mod_cast (show 0 < X by omega)
  have h := hf X hX₀le
  rw [div_le_div_iff₀ (mul_pos hlogpos hspos) (pow_pos hlogpos 2)] at h
  have hLle : Real.log (X : ℝ) ≤ C * Real.sqrt (Real.log (X : ℝ)) := by
    have heq1 : (X : ℝ) * (Real.log (X : ℝ)) ^ 2 =
        ((X : ℝ) * Real.log (X : ℝ)) * Real.log (X : ℝ) := by ring
    have heq2 : (C * (X : ℝ)) *
        (Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ))) =
        ((X : ℝ) * Real.log (X : ℝ)) *
          (C * Real.sqrt (Real.log (X : ℝ))) := by ring
    rw [heq1, heq2] at h
    exact le_of_mul_le_mul_left h (mul_pos hXpos hlogpos)
  have hsle : Real.sqrt (Real.log (X : ℝ)) ≤ C := by
    have hsq : Real.sqrt (Real.log (X : ℝ)) *
        Real.sqrt (Real.log (X : ℝ)) = Real.log (X : ℝ) :=
      Real.mul_self_sqrt hlogpos.le
    have h2 : Real.sqrt (Real.log (X : ℝ)) *
        Real.sqrt (Real.log (X : ℝ)) ≤
        C * Real.sqrt (Real.log (X : ℝ)) := by
      rw [hsq]
      exact hLle
    exact le_of_mul_le_mul_right h2 hspos
  linarith

end ProofGen.Erdos479
