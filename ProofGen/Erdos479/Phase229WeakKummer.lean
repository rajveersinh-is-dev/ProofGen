module

public import ProofGen.Erdos479.Phase228Discover4
public import ProofGen.Erdos479.Phase228Discover2
public import ProofGen.Erdos479.Phase228Discover3

/-!
# Erdős Problem 479: Phase 229 — WeakKummerHyp228 reduced to its weakest provable named inputs

## The question

Phase 228 (`Phase228Discover4`) named
`WeakKummerHyp228 k : ∃ C > 0, ∃ X₀, ∀ X ≥ X₀,
|∑_ℓ centeredEqK226 X ℓ k| ≤ C·X·log X ∧
|∑_ℓ centeredRepFour228 X ℓ k| ≤ C·X·log X`
and proved it sufficient for the master (`weakened_suffices228`).
This phase (i) splits the two conjuncts, (ii) identifies each conjunct,
modulo the proved diagonal, with a *summed* χ² bound at the same
`X·log X` scale, (iii) proves the per-level uniform inputs imply the
weak conjuncts **at the `X·log X` scale directly** (Phase 227 proved
`UniformEquidK227 → EqualValueKHyp226` only at the larger master scale
`X√X/(log X)⁶`; the intermediate estimate in that proof is recorded
here at its natural scale), (iv) names the missing `a = 4` uniform
analogue, and (v) names a strictly-weaker mixed-scale pair that still
implies `KummerSignedRemainder220`.

## (1) Split and summed-χ² equivalence (Tier A, §2–§3)

`WeakK229` (the `a = k` conjunct alone) and `WeakFour229` (the repaired
`a = 4` conjunct alone) split `WeakKummerHyp228` exactly:
`weakKummerHyp228_iff229`.  Each is furthermore equivalent, at the
same `scale228 X = X·log X`, to the summed χ² bound:

```
WeakK229 k    ↔  SummedChiSqK229 k     (∑ chiSq_k ≤ C·scale228),
WeakFour229 k ↔  SummedChiRepFour229 k (∑ chiRepFour225 ≤ C·scale228),
```

with constants differing only by the proved diagonal contributions
(`∑ diag ≤ 4·scale228`, `sum_diagChiSq222_le`;
`∑ diagRep ≤ ∑N⁽⁴⁾ ≤ 8·scale228`, `sum_apCardFour228_le228`).
Hence `WeakKummerHyp228 ↔ SummedChiSqK229 ∧ SummedChiRepFour229`
(`weakKummerHyp228_iff_summed229`, `k ≠ 0`).  This is the exact
content of the weak hypothesis: it is *summed* equidistribution at
the `∑_ℓ N_ℓ` scale, not per-level equidistribution.

The proved trivial bound cannot give it: Phase 226's
`sum_chiSq_k_trivial_le226` is `≤ X²/2 + 7X·log X + 2√X·log X`, and
`X²/2` is not `O(X·log X)` (`xSq_half_not_O_scale228229` below) — the
trivial bound overshoots the weak scale by the factor `X/log X`.
Bounding `∑ centered` by `∑|centered_ℓ|` and then by `∑ N_ℓ` would
need the per-level bound below; bounding it by `∑ chiSq_ℓ` and the
trivial bound loses exactly this factor.

## (2) Per-level uniform equidistribution ⟹ weak (Tier A, §4)

Phase 227 named `UniformEquidK227 k : chiSq_k,ℓ ≤ C·N_ℓ` uniformly
over `ℓ ∈ levelRange169 X`, and proved
`UniformEquidK227 → EqualValueKHyp226` at the master scale.  The
proof's per-level step is `|centered_ℓ| ≤ chiSq_ℓ + diag_ℓ ≤ (C+1)N_ℓ`
and `∑_ℓ N_ℓ ≤ 8·scale228` is proved, so the same argument gives the
**weak-scale** conclusion directly, formalised here for the first
time: `weakK229_of_uniformEquidK227 : UniformEquidK227 k → WeakK229 k`
(`k ≠ 0`), constant `8(C+1)`.  In particular
`EqualValueKHyp226_of_weakK229` recovers Phase 227's conclusion
through the weak scale (and `EqualValueKHyp226_of_weak228`, Phase 228,
is the `WeakKummerHyp228` form).

**Correction to the sketched single implication:** `UniformEquidK227`
alone cannot imply the full `WeakKummerHyp228`: it controls only the
`Ek'` statistic `chiSq221 … (Ek' ℓ k)`, while the `a = 4` conjunct
concerns `centeredRepFour228` on the disjoint finset `E4' ℓ k`, and
no in-tree theorem links the two.  The correct full statement needs
the `a = 4` analogue, named here:

```
UniformEquidFour229 k : ∃ C > 0, ∃ X₀, ∀ X ≥ X₀, ∀ ℓ ∈ levelRange169 X,
  chiRepFour225 X ℓ k ≤ C · apCardFour228 X ℓ k,
```

and `WeakFour229_of_uniformEquidFour229` (same proof shape:
`|centeredRep_ℓ| ≤ chiRep_ℓ + diagRep_ℓ ≤ (C+1)N_ℓ⁽⁴⁾`, using
`chiRepFour225_eq_centeredRep_add_diagRep228`, Phase 228).
Composed: `WeakKummerHyp228_of_uniformEquidPair229`,
`master_of_uniformEquidPair229 : UniformEquidK227 ∧ UniformEquidFour229
→ KummerSignedRemainder220`, and the geometric weakening
`KummerSignedRemainderGeo228_of_uniformEquidPair229` (Phase 228
Discover2's downgrade).  Per-level uniform is *sufficient, not
necessary* for the weak conjuncts: by §1 it suffices to bound the
*sum* `∑chiSq_ℓ`, which permits individual levels to spike above
`C·N_ℓ` as long as the sum stays `O(X·log X)` (Tier C scale remark;
no converse is proved or claimed).

Fixed-`ℓ` PIT does not supply the per-level bound: Phase 227 §4
proves (`eventually_abs_centeredEqK226_le229` here, wrapper of
`eventually_abs_centeredEqK226_le227`) that qualitative fixed-`ℓ`
equidistribution gives only `|centered_ℓ| ≤ ε·N_ℓ² + N_ℓ`
eventually — `chiSq_ℓ = o(N_ℓ²)`, not `O(N_ℓ)`.  Summed over
`ℓ ≤ √X·log X` with `ℓ`-dependent thresholds (the constants of any
Hecke PIT grow with the conductor), the `εN_ℓ²` terms sit at the
`X²` scale of §1, a factor `X/log X` above the weak scale.  The
uniform-in-`ℓ` constant `C` in `UniformEquidK227` /
`UniformEquidFour229` is exactly the missing uniformity; it is
GRH-strength square-root cancellation (`‖S_j‖ ≲ √N_ℓ` on average,
Phase 227 §5), not a qualitative PIT consequence.

## (3) A strictly weaker mixed-scale input (Tier A, §5)

Only the `a = k` conjunct needs the weak scale for the conclusion
below; the `a = 4` conjunct may be taken at the master scale:

```
MixedWeak229 k := WeakK229 k ∧ FourRepChiSq225 k
  (∑ chiRepFour225 ≤ C·X√X/(log X)⁶).
```

`WeakKummerHyp228 → MixedWeak229` (`mixedWeak229_of_weak228229`, via
Phase 228's `FourRepChiSq225_of_weak228`) and
`MixedWeak229 → KummerSignedRemainder220`
(`KummerSignedRemainder220_of_mixedWeak229`, via
`KChiSqOnly225_of_weakK229` + Phase 225's `master_of_named225`).
Strictness is at the level of scales: the master scale is not
`O(scale228)` (`masterScale_not_O_scale228229`, from
`(log X)⁷ ≤ √X/(C+1)` eventually), so a bound at the master scale
does not imply one at `X·log X` as a scheme.  No claim is made that
the actual `a = 4` statistic fails the weak bound (that is open, and
labelling-sensitive, Phase 228 Discover4 header); the symmetric pair
`EqualValueKHyp226 ∧ WeakFour229` is equally available
(`FourRepChiSq225_of_weakFour229` below), and both conjuncts at the
master scale is Phase 225's `SignedKummerInput225`.

## (4) The `a = 4` part at `ℓ = 3`: proved real part + named `D²` (Tier A/Tier B, §6)

At `ℓ = 3`, `chiRepFour225 X 3 k = (3/2)(N₁ − N/3)² + (1/2)D²`
(`chiRepFour225_three_eq_adev_diff226`, Phase 226), where
`D = cubeDiff225 X k`.  The single-level weak-scale bound is
therefore *iff* its two components at the same scale
(`cubicChiThreeWeak229_iff229`, the `scale228` analogue of
`cubicChiThree226_iff226`):

```
CubicChiThreeWeak229 k ↔ CubicAdevWeak229 k ∧ CubicDiffWeak229 k,
```

and the summed weak `a = 4` bound implies the single-level one
(`CubicChiThreeWeak229_of_summedChiRepFour229`, `3 ∈ levelRange169 X`
for `X ≥ 36`).  What is actually proved for the real part is only
qualitative (Tier B): `(N₁ − N/3)² = o(X²/(log X)²)`
(`cubeAdevSq_littleO_principal229`, wrapper of Phase 228 Discover3's
`tendsto_cubeAdevSq_scaled228`, from the fixed-field PIT densities of
Phase 225).  That scale is `(X/(log X)³)` times `scale228`
(`xSq_div_logSq_eq_mul_scale228229`), hence weaker than
`CubicAdevWeak229` by that factor — the proved real part does **not**
close the weak `a = 4` conjunct, and no in-tree rate improves it.
The `D²` component at the weak scale (`CubicDiffWeak229`) is open;
it implies Phase 225's named `CubicCharSumSmall225 A k` at every
`A` (`CubicCharSumSmall225_of_cubicDiffWeak229`, through
`scale228 ≤ master ≤ X²/(log X)^{A+1}`), but the converse fails at
the scale level.  So the suggested "`a = 4` = proved real part +
named `D²`" reduction is exact only after strengthening the real
part to `CubicAdevWeak229`; with the proved `o(X²/(log X)²)` real
part, the `ℓ = 3` contribution to the signed sum is `o(X/log X)` —
the Phase 228 Discover2 geometric budget — but the summed
`∑_ℓ chiRep_ℓ` at the master scale needed by `master_of_named225`
is not obtained.  This file therefore routes `a = 4` through
`FourRepChiSq225` / `UniformEquidFour229` and records the `ℓ = 3`
split as the exact obstruction, not as a proved reduction.

## Tier summary

* Tier A (proved implications): split of `WeakKummerHyp228`
  (`weakKummerHyp228_iff229`); summed-χ² equivalences at `scale228`
  (§3, capstone `weakKummerHyp228_iff_summed229`);
  `UniformEquidK227 → WeakK229` at the weak scale (new),
  `UniformEquidFour229 → WeakFour229` (new), pair → `WeakKummerHyp228`
  → `KummerSignedRemainder220` → `KummerSignedRemainderGeo228`;
  `KChiSqOnly225_of_weakK229`, `FourRepChiSq225_of_weakFour229`,
  `EqualValueKHyp226_of_weakK229`; mixed-scale
  `MixedWeak229 → KummerSignedRemainder220` with
  `WeakKummerHyp228 → MixedWeak229`; scale separations
  (`masterScale_not_O_scale228229`, `xSq_half_not_O_scale228229`);
  `ℓ = 3` weak-scale iff and its implication from the summed bound;
  `CubicDiffWeak229 → CubicCharSumSmall225`.
* Tier B (density from tree PIT, cited not reproved): the proved
  real part `(N₁ − N/3)² = o(X²/(log X)²)` at `ℓ = 3`.
* Tier C (analysis): per-level uniform is sufficient not necessary
  for the summed weak bounds; the fixed-`ℓ` `o(N²)` bound misses the
  weak scale by `X/log X`; the proved `o(X²/(log X)²)` real part
  misses `CubicAdevWeak229` by `X/(log X)³`.
* Open/named: `WeakKummerHyp228`, `WeakK229`, `WeakFour229`,
  `UniformEquidK227`, `UniformEquidFour229`, `MixedWeak229`,
  `CubicAdevWeak229`, `CubicDiffWeak229`, and Erdős 479.  No
  infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology ComplexConjugate

/-! ## 1. Helpers: scale nonnegativity and the repaired diagonal -/

/-- `scale228 X = X·log X` is nonnegative for `X ≥ 16` (there
`log X ≥ 1`). -/
theorem scale228_nonneg229 {X : ℕ} (hX16 : 16 ≤ X) :
    0 ≤ scale228 X := by
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) :=
    one_le_log_of_ge_sixteen221 hX16
  unfold scale228
  exact mul_nonneg (Nat.cast_nonneg X) (by linarith)

/-- The repaired diagonal at `a = 4` is nonnegative for `ℓ ≥ 1`:
`((ℓ−1)/ℓ)·N` with both factors nonnegative. -/
theorem diagRepFour228_nonneg229 {X ℓ : ℕ} (hℓ : 0 < ℓ) (k : ℤ) :
    0 ≤ diagRepFour228 X ℓ k := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hNnn : (0 : ℝ) ≤ apCardFour228 X ℓ k := by
    unfold apCardFour228
    exact Nat.cast_nonneg _
  unfold diagRepFour228
  exact mul_nonneg (div_nonneg (by linarith) hℓR.le) hNnn

/-! ## 2. The split weak hypotheses -/

/-- **Weak `a = k` conjunct alone (Phase 229; open/named):** the
centered `a = k` sum is `O(X·log X)` eventually.  This is the first
conjunct of `WeakKummerHyp228` (Phase 228 Discover4). -/
def WeakK229 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    |∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k| ≤ C * scale228 X

/-- **Weak `a = 4` conjunct alone (Phase 229; open/named):** the
repaired centered `a = 4` sum is `O(X·log X)` eventually.  This is
the second conjunct of `WeakKummerHyp228`. -/
def WeakFour229 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    |∑ ℓ ∈ levelRange169 X, centeredRepFour228 X ℓ k| ≤ C * scale228 X

/-- The `a = k` conjunct of `WeakKummerHyp228` (Phase 229). -/
theorem weakK229_of_weak228229 {k : ℤ} (h : WeakKummerHyp228 k) :
    WeakK229 k := by
  obtain ⟨C, hC, X₀, hw⟩ := h
  exact ⟨C, hC, X₀, fun X hX => (hw X hX).1⟩

/-- The `a = 4` conjunct of `WeakKummerHyp228` (Phase 229). -/
theorem weakFour229_of_weak228229 {k : ℤ} (h : WeakKummerHyp228 k) :
    WeakFour229 k := by
  obtain ⟨C, hC, X₀, hw⟩ := h
  exact ⟨C, hC, X₀, fun X hX => (hw X hX).2⟩

/-- The two split conjuncts assemble into `WeakKummerHyp228`
(maximum of the constants and thresholds; `scale228 ≥ 0` for
`X ≥ 16`). -/
theorem WeakKummerHyp228_of_weak229 {k : ℤ}
    (hk229 : WeakK229 k) (h4229 : WeakFour229 k) :
    WeakKummerHyp228 k := by
  obtain ⟨Ck, hCk, Xk, hbk⟩ := hk229
  obtain ⟨C4, hC4, X4, hb4⟩ := h4229
  refine ⟨max Ck C4, lt_of_lt_of_le hCk (le_max_left Ck C4),
    max (max Xk X4) 16, fun X hX => ?_⟩
  have hXk : Xk ≤ X :=
    le_trans (le_max_left Xk X4) (le_trans (le_max_left _ _) hX)
  have hX4 : X4 ≤ X :=
    le_trans (le_max_right Xk X4) (le_trans (le_max_left _ _) hX)
  have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
  have hscale : 0 ≤ scale228 X := scale228_nonneg229 hX16
  exact ⟨(hbk X hXk).trans
      (mul_le_mul_of_nonneg_right (le_max_left Ck C4) hscale),
    (hb4 X hX4).trans
      (mul_le_mul_of_nonneg_right (le_max_right Ck C4) hscale)⟩

/-- **Exact split (Phase 229):** `WeakKummerHyp228` is the conjunction
of its two one-sided weakenings `WeakK229 ∧ WeakFour229`. -/
theorem weakKummerHyp228_iff229 {k : ℤ} :
    WeakKummerHyp228 k ↔ WeakK229 k ∧ WeakFour229 k :=
  ⟨fun h => ⟨weakK229_of_weak228229 h, weakFour229_of_weak228229 h⟩,
    fun h => WeakKummerHyp228_of_weak229 h.1 h.2⟩

/-! ## 3. Summed χ² at the weak scale: exact equivalents of the split conjuncts -/

/-- **Summed `a = k` χ² at the weak scale (Phase 229; open/named):**
`∑_ℓ chiSq_k,ℓ ≤ C·X·log X` eventually.  Equivalent to `WeakK229`
modulo the proved diagonal (`weakK229_iff_summedChiSqK229`). -/
def SummedChiSqK229 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤ C * scale228 X

/-- **Summed repaired `a = 4` χ² at the weak scale (Phase 229;
open/named):** `∑_ℓ chiRepFour225 ≤ C·X·log X` eventually.
Equivalent to `WeakFour229` modulo the proved repaired diagonal
(`weakFour229_iff_summedChiRepFour229`). -/
def SummedChiRepFour229 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) ≤ C * scale228 X

/-- The summed `a = k` diagonal at the weak scale:
`∑ diagChiSq222 ≤ 4·scale228` for `X ≥ 16`. -/
theorem sum_diagK_le_scale228229 {X : ℕ} (hX16 : 16 ≤ X) (k : ℤ) :
    (∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k)) ≤
      4 * scale228 X := by
  have heq : (4 : ℝ) * scale228 X = 4 * (X : ℝ) * Real.log (X : ℝ) := by
    unfold scale228
    ring
  rw [heq]
  exact sum_diagChiSq222_le hX16 (fun ℓ => Ek' ℓ k)

/-- The summed repaired `a = 4` diagonal at the weak scale:
`∑ diagRepFour228 ≤ 8·scale228` for `X ≥ 16`, via
`diagRep ≤ N⁽⁴⁾` and `sum_apCardFour228_le228`. -/
theorem sum_diagRepFour_le_scale228229 {X : ℕ} (hX16 : 16 ≤ X) (k : ℤ) :
    (∑ ℓ ∈ levelRange169 X, diagRepFour228 X ℓ k) ≤ 8 * scale228 X := by
  refine le_trans ?_ (sum_apCardFour228_le228 hX16 k)
  apply Finset.sum_le_sum
  intro ℓ hℓ
  exact diagRepFour228_le_apCard228 (by
    have := (mem_levelRange169.mp hℓ).1
    omega) k

/-- `WeakK229 → SummedChiSqK229` (`k ≠ 0`): `∑chiSq = ∑centered +
∑diag`, the centered part by `le_abs_self`, the diagonal by the
proved `4·scale228`.  Constant `C + 4`. -/
theorem SummedChiSqK229_of_weakK229 {k : ℤ} (hk : k ≠ 0)
    (h : WeakK229 k) : SummedChiSqK229 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C + 4, by linarith, max X₀ 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans hX
  have hcent := hb X hX₀
  have hdiag := sum_diagK_le_scale228229 hX16 k
  have hsum := sum_chiSq_k_eq_centered_add_diag226 (X := X) hk
  calc (∑ ℓ ∈ levelRange169 X,
          chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k))
      = (∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k) +
          ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k) := hsum
    _ ≤ C * scale228 X + 4 * scale228 X :=
        add_le_add ((le_abs_self _).trans hcent) hdiag
    _ = (C + 4) * scale228 X := by ring

/-- `SummedChiSqK229 → WeakK229` (`k ≠ 0`): `|∑centered| =
|∑chiSq − ∑diag| ≤ ∑chiSq + ∑diag` (both sums nonnegative), bounded
by the hypothesis plus the proved diagonal.  Constant `C + 4`. -/
theorem WeakK229_of_summedChiSqK229 {k : ℤ} (hk : k ≠ 0)
    (h : SummedChiSqK229 k) : WeakK229 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C + 4, by linarith, max X₀ 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans hX
  have hchi := hb X hX₀
  have hdiag := sum_diagK_le_scale228229 hX16 k
  have hsum := sum_chiSq_k_eq_centered_add_diag226 (X := X) hk
  have hchinn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRange169 X,
      chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) :=
    Finset.sum_nonneg fun ℓ _ => chiSq221_nonneg _ _ _ _ _
  have hdiagnn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRange169 X,
      diagChiSq222 X ℓ (Ek' ℓ k) :=
    Finset.sum_nonneg fun ℓ hℓ =>
      diagChiSq222_nonneg (by
        have := (mem_levelRange169.mp hℓ).1
        omega) _
  have hcent_eq : (∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k) =
      (∑ ℓ ∈ levelRange169 X,
          chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) -
        ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k) := by
    linarith [hsum]
  calc |∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k|
      = |(∑ ℓ ∈ levelRange169 X,
            chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) -
          ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k)| := by
        rw [hcent_eq]
    _ ≤ |∑ ℓ ∈ levelRange169 X,
            chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)| +
          |∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k)| :=
        abs_sub _ _
    _ = (∑ ℓ ∈ levelRange169 X,
            chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) +
          ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k) := by
        rw [abs_of_nonneg hchinn, abs_of_nonneg hdiagnn]
    _ ≤ C * scale228 X + 4 * scale228 X := add_le_add hchi hdiag
    _ = (C + 4) * scale228 X := by ring

/-- **Exact summed equivalence at `a = k` (Phase 229):**
`WeakK229 k ↔ SummedChiSqK229 k` (`k ≠ 0`), constants differing by
the proved diagonal `4`. -/
theorem weakK229_iff_summedChiSqK229 {k : ℤ} (hk : k ≠ 0) :
    WeakK229 k ↔ SummedChiSqK229 k :=
  ⟨SummedChiSqK229_of_weakK229 hk, WeakK229_of_summedChiSqK229 hk⟩

/-- `WeakFour229 → SummedChiRepFour229`: `∑chiRep = ∑centeredRep +
∑diagRep` (`sum_chiRepFour225_eq_centeredRep_add_diagRep228`), the
diagonal by the proved `8·scale228`.  Constant `C + 8`. -/
theorem SummedChiRepFour229_of_weakFour229 {k : ℤ}
    (h : WeakFour229 k) : SummedChiRepFour229 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C + 8, by linarith, max X₀ 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans hX
  have hcent := hb X hX₀
  have hdiag := sum_diagRepFour_le_scale228229 hX16 k
  have hsum := sum_chiRepFour225_eq_centeredRep_add_diagRep228 X k
  calc (∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k)
      = (∑ ℓ ∈ levelRange169 X, centeredRepFour228 X ℓ k) +
          ∑ ℓ ∈ levelRange169 X, diagRepFour228 X ℓ k := hsum
    _ ≤ C * scale228 X + 8 * scale228 X :=
        add_le_add ((le_abs_self _).trans hcent) hdiag
    _ = (C + 8) * scale228 X := by ring

/-- `SummedChiRepFour229 → WeakFour229`: `|∑centeredRep| =
|∑chiRep − ∑diagRep| ≤ ∑chiRep + ∑diagRep` (both sums
nonnegative).  Constant `C + 8`.  No `k ≠ 0` needed. -/
theorem WeakFour229_of_summedChiRepFour229 {k : ℤ}
    (h : SummedChiRepFour229 k) : WeakFour229 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C + 8, by linarith, max X₀ 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans hX
  have hchi := hb X hX₀
  have hdiag := sum_diagRepFour_le_scale228229 hX16 k
  have hsum := sum_chiRepFour225_eq_centeredRep_add_diagRep228 X k
  have hchinn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k :=
    Finset.sum_nonneg fun ℓ _ => chiRepFour225_nonneg X ℓ k
  have hdiagnn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRange169 X, diagRepFour228 X ℓ k :=
    Finset.sum_nonneg fun ℓ hℓ =>
      diagRepFour228_nonneg229 (by
        have := (mem_levelRange169.mp hℓ).1
        omega) k
  have hcent_eq : (∑ ℓ ∈ levelRange169 X, centeredRepFour228 X ℓ k) =
      (∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) -
        ∑ ℓ ∈ levelRange169 X, diagRepFour228 X ℓ k := by
    linarith [hsum]
  calc |∑ ℓ ∈ levelRange169 X, centeredRepFour228 X ℓ k|
      = |(∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) -
          ∑ ℓ ∈ levelRange169 X, diagRepFour228 X ℓ k| := by
        rw [hcent_eq]
    _ ≤ |∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k| +
          |∑ ℓ ∈ levelRange169 X, diagRepFour228 X ℓ k| :=
        abs_sub _ _
    _ = (∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) +
          ∑ ℓ ∈ levelRange169 X, diagRepFour228 X ℓ k := by
        rw [abs_of_nonneg hchinn, abs_of_nonneg hdiagnn]
    _ ≤ C * scale228 X + 8 * scale228 X := add_le_add hchi hdiag
    _ = (C + 8) * scale228 X := by ring

/-- **Exact summed equivalence at `a = 4` (Phase 229):**
`WeakFour229 k ↔ SummedChiRepFour229 k`, constants differing by
the proved diagonal `8`. -/
theorem weakFour229_iff_summedChiRepFour229 {k : ℤ} :
    WeakFour229 k ↔ SummedChiRepFour229 k :=
  ⟨SummedChiRepFour229_of_weakFour229,
    WeakFour229_of_summedChiRepFour229⟩

/-- **Capstone equivalence (Phase 229):** `WeakKummerHyp228 k` is
exactly the pair of summed χ² bounds at the `X·log X` scale
(`k ≠ 0`). -/
theorem weakKummerHyp228_iff_summed229 {k : ℤ} (hk : k ≠ 0) :
    WeakKummerHyp228 k ↔ SummedChiSqK229 k ∧ SummedChiRepFour229 k := by
  constructor
  · intro h
    rw [weakKummerHyp228_iff229] at h
    exact ⟨(weakK229_iff_summedChiSqK229 hk).mp h.1,
      weakFour229_iff_summedChiRepFour229.mp h.2⟩
  · intro h
    rw [weakKummerHyp228_iff229]
    exact ⟨(weakK229_iff_summedChiSqK229 hk).mpr h.1,
      weakFour229_iff_summedChiRepFour229.mpr h.2⟩

/-! ## 4. Per-level uniform equidistribution implies the weak conjuncts at scale228 -/

/-- **Uniform per-level equidistribution at `a = 4` (Phase 229;
open/named):** one pair `(C, X₀)`, independent of `ℓ`, with
`chiRepFour225 X ℓ k ≤ C·N_ℓ⁽⁴⁾` for every `ℓ ∈ levelRange169 X`.
The `a = 4` analogue of Phase 227's `UniformEquidK227`; no in-tree
theorem supplies either. -/
def UniformEquidFour229 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ ∈ levelRange169 X,
    chiRepFour225 X ℓ k ≤ C * apCardFour228 X ℓ k

/-- **`UniformEquidK227 → WeakK229` at the weak scale (Phase 229,
Tier A; the sharp form of Phase 227 §3):** per level
`|centered_ℓ| ≤ chiSq_ℓ + diag_ℓ ≤ (C+1)N_ℓ` and
`∑_ℓ N_ℓ ≤ 8·scale228` (`sum_apCardK228_le228`), so
`|∑_ℓ centered_ℓ| ≤ 8(C+1)·scale228`.  Phase 227 concluded only the
master-scale `EqualValueKHyp226`; this records the same proof at
its natural `X·log X` scale. -/
theorem weakK229_of_uniformEquidK227 {k : ℤ} (hk : k ≠ 0)
    (h : UniformEquidK227 k) : WeakK229 k := by
  obtain ⟨C, hC, X₀, hbound⟩ := h
  refine ⟨8 * (C + 1), by linarith, max X₀ 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans hX
  have hper : ∀ ℓ ∈ levelRange169 X,
      |centeredEqK226 X ℓ k| ≤ (C + 1) * apCardK227 X ℓ k := by
    intro ℓ hℓ
    have hmem := mem_levelRange169.mp hℓ
    have hℓ0 : 0 < ℓ := by omega
    have hℓp : ℓ.Prime := hmem.2.2.1
    have hchi := hbound X hX₀ ℓ hℓ
    have hdiagN := diagChiSq222_le_card (X := X) hℓ0 (Ek' ℓ k)
    have habs : |centeredEqK226 X ℓ k| ≤
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) +
          diagChiSq222 X ℓ (Ek' ℓ k) := by
      have hd := chiSq_k_eq_centered_add_diag226 (X := X) hℓp hk
      have hcnn : (0 : ℝ) ≤ chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) :=
        chiSq221_nonneg _ _ _ _ _
      have hdnn : (0 : ℝ) ≤ diagChiSq222 X ℓ (Ek' ℓ k) :=
        diagChiSq222_nonneg hℓ0 _
      have hcent : centeredEqK226 X ℓ k =
          chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) -
            diagChiSq222 X ℓ (Ek' ℓ k) := by linarith
      calc |centeredEqK226 X ℓ k|
          = |chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) -
              diagChiSq222 X ℓ (Ek' ℓ k)| := by rw [hcent]
        _ ≤ |chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)| +
              |diagChiSq222 X ℓ (Ek' ℓ k)| := abs_sub _ _
        _ = chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) +
              diagChiSq222 X ℓ (Ek' ℓ k) := by
            rw [abs_of_nonneg hcnn, abs_of_nonneg hdnn]
    unfold apCardK227 at hchi hdiagN ⊢
    linarith
  calc |∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k|
      ≤ ∑ ℓ ∈ levelRange169 X, |centeredEqK226 X ℓ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ℓ ∈ levelRange169 X, (C + 1) * apCardK227 X ℓ k :=
        Finset.sum_le_sum hper
    _ = (C + 1) * ∑ ℓ ∈ levelRange169 X, apCardK227 X ℓ k :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (C + 1) * (8 * scale228 X) :=
        mul_le_mul_of_nonneg_left (sum_apCardK228_le228 hX16 k)
          (by linarith)
    _ = 8 * (C + 1) * scale228 X := by ring

/-- **`UniformEquidFour229 → WeakFour229` (Phase 229):** per level
`|centeredRep_ℓ| ≤ chiRep_ℓ + diagRep_ℓ ≤ (C+1)N_ℓ⁽⁴⁾` and
`∑_ℓ N_ℓ⁽⁴⁾ ≤ 8·scale228` (`sum_apCardFour228_le228`), constant
`8(C+1)`. -/
theorem WeakFour229_of_uniformEquidFour229 {k : ℤ}
    (h : UniformEquidFour229 k) : WeakFour229 k := by
  obtain ⟨C, hC, X₀, hbound⟩ := h
  refine ⟨8 * (C + 1), by linarith, max X₀ 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans hX
  have hper : ∀ ℓ ∈ levelRange169 X,
      |centeredRepFour228 X ℓ k| ≤ (C + 1) * apCardFour228 X ℓ k := by
    intro ℓ hℓ
    have hmem := mem_levelRange169.mp hℓ
    have hℓ0 : 0 < ℓ := by omega
    have hℓp : ℓ.Prime := hmem.2.2.1
    have hchi := hbound X hX₀ ℓ hℓ
    have hdiagN : diagRepFour228 X ℓ k ≤ apCardFour228 X ℓ k :=
      diagRepFour228_le_apCard228 hℓ0 k
    have hd : chiRepFour225 X ℓ k =
        centeredRepFour228 X ℓ k + diagRepFour228 X ℓ k :=
      chiRepFour225_eq_centeredRep_add_diagRep228 hℓp k
    have hcnn : (0 : ℝ) ≤ chiRepFour225 X ℓ k :=
      chiRepFour225_nonneg X ℓ k
    have hdnn : (0 : ℝ) ≤ diagRepFour228 X ℓ k :=
      diagRepFour228_nonneg229 hℓ0 k
    have hcent : centeredRepFour228 X ℓ k =
        chiRepFour225 X ℓ k - diagRepFour228 X ℓ k := by linarith
    calc |centeredRepFour228 X ℓ k|
        = |chiRepFour225 X ℓ k - diagRepFour228 X ℓ k| := by rw [hcent]
      _ ≤ |chiRepFour225 X ℓ k| + |diagRepFour228 X ℓ k| :=
          abs_sub _ _
      _ = chiRepFour225 X ℓ k + diagRepFour228 X ℓ k := by
          rw [abs_of_nonneg hcnn, abs_of_nonneg hdnn]
      _ ≤ (C + 1) * apCardFour228 X ℓ k := by linarith
  calc |∑ ℓ ∈ levelRange169 X, centeredRepFour228 X ℓ k|
      ≤ ∑ ℓ ∈ levelRange169 X, |centeredRepFour228 X ℓ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ℓ ∈ levelRange169 X, (C + 1) * apCardFour228 X ℓ k :=
        Finset.sum_le_sum hper
    _ = (C + 1) * ∑ ℓ ∈ levelRange169 X, apCardFour228 X ℓ k :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (C + 1) * (8 * scale228 X) :=
        mul_le_mul_of_nonneg_left (sum_apCardFour228_le228 hX16 k)
          (by linarith)
    _ = 8 * (C + 1) * scale228 X := by ring

/-- **Uniform pair implies `WeakKummerHyp228` (Phase 229):**
`UniformEquidK227 k ∧ UniformEquidFour229 k → WeakKummerHyp228 k`.
Neither half alone suffices for the full weak hypothesis: the
`a = k` uniform bound says nothing about the `E4'` statistic (see
the header correction). -/
theorem WeakKummerHyp228_of_uniformEquidPair229 {k : ℤ} (hk : k ≠ 0)
    (hK : UniformEquidK227 k) (h4 : UniformEquidFour229 k) :
    WeakKummerHyp228 k :=
  WeakKummerHyp228_of_weak229 (weakK229_of_uniformEquidK227 hk hK)
    (WeakFour229_of_uniformEquidFour229 h4)

/-- **Master from the uniform pair (Phase 229):**
`UniformEquidK227 ∧ UniformEquidFour229 → KummerSignedRemainder220`
(`k ≠ 0`), through `WeakKummerHyp228` and Phase 228's
`weakened_suffices228`. -/
theorem master_of_uniformEquidPair229 {k : ℤ} (hk : k ≠ 0)
    (hK : UniformEquidK227 k) (h4 : UniformEquidFour229 k) :
    KummerSignedRemainder220 k :=
  weakened_suffices228 hk
    (WeakKummerHyp228_of_uniformEquidPair229 hk hK h4)

/-- **Geometric form of the uniform-pair master (Phase 229):** the
uniform pair implies `KummerSignedRemainderGeo228` (Phase 228
Discover2's geometric little-o input), by downgrading the master
conclusion. -/
theorem KummerSignedRemainderGeo228_of_uniformEquidPair229 {k : ℤ}
    (hk : k ≠ 0) (hK : UniformEquidK227 k) (h4 : UniformEquidFour229 k) :
    KummerSignedRemainderGeo228 k :=
  KummerSignedRemainderGeo228_of_KummerSignedRemainder220
    (master_of_uniformEquidPair229 hk hK h4)

/-- **`WeakK229 → EqualValueKHyp226` (Phase 229):** monotonicity of
scales (`scale228 ≤ master` eventually), the one-conjunct form of
Phase 228's `EqualValueKHyp226_of_weak228`. -/
theorem EqualValueKHyp226_of_weakK229 {k : ℤ} (h : WeakK229 k) :
    EqualValueKHyp226 k := by
  obtain ⟨C, hC, X₀, hw⟩ := h
  obtain ⟨X₂, hX₂⟩ := scale228_le_master_eventually228
  refine ⟨C, hC, max X₀ X₂, fun X hX => ?_⟩
  have h1 := hw X ((le_max_left X₀ X₂).trans hX)
  have h2 := hX₂ X ((le_max_right X₀ X₂).trans hX)
  calc |∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k|
      ≤ C * scale228 X := h1
    _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
        have hmul := mul_le_mul_of_nonneg_left h2 hC.le
        have heq : C * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) =
            C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
          ring
        rwa [heq] at hmul

/-- **`WeakK229 → KChiSqOnly225` (Phase 229):** the one-conjunct form
of Phase 228's `KChiSqOnly225_of_weak228` (constant `C + 4`). -/
theorem KChiSqOnly225_of_weakK229 {k : ℤ} (hk : k ≠ 0)
    (h : WeakK229 k) : KChiSqOnly225 k := by
  obtain ⟨C, hC, X₀, hw⟩ := h
  obtain ⟨X₂, hX₂⟩ := scale228_le_master_eventually228
  refine ⟨C + 4, by linarith, max (max X₀ X₂) 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ X₂).trans ((le_max_left _ _).trans hX)
  have hX₂X : X₂ ≤ X := (le_max_right X₀ X₂).trans ((le_max_left _ _).trans hX)
  have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
  have hcent := hw X hX₀
  have hscale := hX₂ X hX₂X
  have hdiag4 : (∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k)) ≤
      4 * scale228 X := sum_diagK_le_scale228229 hX16 k
  have hsum := sum_chiSq_k_eq_centered_add_diag226 (X := X) hk
  have hring : (C + 4) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 =
      C * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) +
        4 * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := by ring
  rw [hring, hsum]
  calc (∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k) +
        ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k)
      ≤ C * scale228 X + 4 * scale228 X :=
        add_le_add ((le_abs_self _).trans hcent) hdiag4
    _ ≤ C * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) +
          4 * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) :=
        add_le_add (mul_le_mul_of_nonneg_left hscale hC.le)
          (mul_le_mul_of_nonneg_left hscale (by norm_num))

/-- **`WeakFour229 → FourRepChiSq225` (Phase 229):** the
one-conjunct form of Phase 228's `FourRepChiSq225_of_weak228`
(constant `C + 8`; no `k ≠ 0` needed). -/
theorem FourRepChiSq225_of_weakFour229 {k : ℤ}
    (h : WeakFour229 k) : FourRepChiSq225 k := by
  obtain ⟨C, hC, X₀, hw⟩ := h
  obtain ⟨X₂, hX₂⟩ := scale228_le_master_eventually228
  refine ⟨C + 8, by linarith, max (max X₀ X₂) 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ X₂).trans ((le_max_left _ _).trans hX)
  have hX₂X : X₂ ≤ X := (le_max_right X₀ X₂).trans ((le_max_left _ _).trans hX)
  have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
  have hcent := hw X hX₀
  have hscale := hX₂ X hX₂X
  have hdiag8 : (∑ ℓ ∈ levelRange169 X, diagRepFour228 X ℓ k) ≤
      8 * scale228 X := sum_diagRepFour_le_scale228229 hX16 k
  have hsum := sum_chiRepFour225_eq_centeredRep_add_diagRep228 X k
  have hring : (C + 8) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 =
      C * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) +
        8 * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := by ring
  rw [hring, hsum]
  calc (∑ ℓ ∈ levelRange169 X, centeredRepFour228 X ℓ k) +
        ∑ ℓ ∈ levelRange169 X, diagRepFour228 X ℓ k
      ≤ C * scale228 X + 8 * scale228 X :=
        add_le_add ((le_abs_self _).trans hcent) hdiag8
    _ ≤ C * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) +
          8 * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) :=
        add_le_add (mul_le_mul_of_nonneg_left hscale hC.le)
          (mul_le_mul_of_nonneg_left hscale (by norm_num))

/-- **Fixed-`ℓ` qualitative bound (Phase 229 wrapper of Phase 227
§4):** `FixedLEquidHyp227 ℓ k` gives `|centered_ℓ| ≤ ε·N_ℓ² + N_ℓ`
eventually.  This is `o(N²)`, not `O(N)`: it does not yield
`WeakK229` after summation over `ℓ ≤ √X·log X` (header §2). -/
theorem eventually_abs_centeredEqK226_le229 {ℓ : ℕ} (hℓp : ℓ.Prime)
    {k : ℤ} (hk : k ≠ 0) (h : FixedLEquidHyp227 ℓ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop,
      |centeredEqK226 X ℓ k| ≤ ε * (apCardK227 X ℓ k) ^ 2 +
        apCardK227 X ℓ k :=
  eventually_abs_centeredEqK226_le227 hℓp hk h hε

/-! ## 5. The mixed-scale strictly weaker input -/

/-- **Mixed-scale weak input (Phase 229; open/named):** the `a = k`
conjunct at the weak `X·log X` scale, the `a = 4` conjunct only at
the master scale `X√X/(log X)⁶` (`FourRepChiSq225`).  Strictly
weaker than `WeakKummerHyp228` as a scale scheme (§5 below);
sufficient for the master. -/
def MixedWeak229 (k : ℤ) : Prop :=
  WeakK229 k ∧ FourRepChiSq225 k

/-- `WeakKummerHyp228 → MixedWeak229` (Phase 229): the `a = k`
conjunct by projection, the `a = 4` conjunct by Phase 228's
`FourRepChiSq225_of_weak228` (scale `X·log X ≤ master`). -/
theorem mixedWeak229_of_weak228229 {k : ℤ} (h : WeakKummerHyp228 k) :
    MixedWeak229 k :=
  ⟨weakK229_of_weak228229 h, FourRepChiSq225_of_weak228 h⟩

/-- **Master from the mixed-scale input (Phase 229, Tier A as an
implication):** `MixedWeak229 k → KummerSignedRemainder220 k`
(`k ≠ 0`), via `KChiSqOnly225_of_weakK229` and Phase 225's
`master_of_named225`. -/
theorem KummerSignedRemainder220_of_mixedWeak229 {k : ℤ} (hk : k ≠ 0)
    (h : MixedWeak229 k) : KummerSignedRemainder220 k :=
  master_of_named225 hk (KChiSqOnly225_of_weakK229 hk h.1)
    (fourPartHyp225_iff225.mpr h.2)

/-- **Master-scale separation (Phase 229):** the master scale
`X√X/(log X)⁶` is not `O(X·log X)`: no fixed `C` bounds it by
`C·scale228` eventually, since the ratio is `√X/(log X)⁷ → ∞`
(from `(log X)⁷ ≤ √X/(C+1)` eventually,
`eventually_log_pow_le_sqrt172` at `ε' = 1/(C+1)`).  Hence
`MixedWeak229` is strictly weaker than `WeakKummerHyp228` as a
scale scheme for its `a = 4` conjunct. -/
theorem masterScale_not_O_scale228229 :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 ≤
        C * scale228 X := by
  rintro ⟨C, hC, X₀, hb⟩
  obtain ⟨X₂, hX₂⟩ := eventually_log_pow_le_sqrt172 (n := 7) (by norm_num)
    (ε' := 1 / (C + 1)) (by positivity)
  set X : ℕ := max (max X₀ X₂) 3 with hXdef
  have hX₀ : X₀ ≤ X := le_trans (le_max_left X₀ X₂) (le_max_left _ _)
  have hX₂X : X₂ ≤ X := le_trans (le_max_right X₀ X₂) (le_max_left _ _)
  have hX3 : 3 ≤ X := le_max_right _ _
  obtain ⟨hlog1, hpow⟩ := hX₂ X hX₂X
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hC1pos : (0 : ℝ) < C + 1 := by linarith
  have h7mul : (C + 1) * (Real.log (X : ℝ)) ^ 7 ≤ Real.sqrt (X : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hpow hC1pos.le
    have heq : (C + 1) * (1 / (C + 1) * Real.sqrt (X : ℝ)) =
        Real.sqrt (X : ℝ) := by
      field_simp
    rwa [heq] at hmul
  have hClt : C * (Real.log (X : ℝ)) ^ 7 < Real.sqrt (X : ℝ) := by
    have hlt : C * (Real.log (X : ℝ)) ^ 7 <
        (C + 1) * (Real.log (X : ℝ)) ^ 7 :=
      mul_lt_mul_of_pos_right (by linarith) (pow_pos hlogpos 7)
    linarith [h7mul, hlt]
  have hXlt : (X : ℝ) * (C * (Real.log (X : ℝ)) ^ 7) <
      (X : ℝ) * Real.sqrt (X : ℝ) :=
    mul_lt_mul_of_pos_left hClt hXpos
  have hbX := hb X hX₀
  rw [scale228] at hbX
  have hbX' : (X : ℝ) * Real.sqrt (X : ℝ) ≤
      (C * ((X : ℝ) * Real.log (X : ℝ))) * (Real.log (X : ℝ)) ^ 6 :=
    (div_le_iff₀ (pow_pos hlogpos 6)).mp hbX
  have heq : (C * ((X : ℝ) * Real.log (X : ℝ))) * (Real.log (X : ℝ)) ^ 6 =
      (X : ℝ) * (C * (Real.log (X : ℝ)) ^ 7) := by ring
  rw [heq] at hbX'
  linarith [hbX', hXlt]

/-- **Trivial-bound separation (Phase 229):** the Phase 226 trivial
main term `X²/2` is not `O(X·log X)`.  Hence
`sum_chiSq_k_trivial_le226` (summed χ² `≤ X²/2 + lower terms`)
cannot yield `SummedChiSqK229` / `WeakK229` at the weak scale: it
overshoots by `X/log X`. -/
theorem xSq_half_not_O_scale228229 :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (X : ℝ) ^ 2 / 2 ≤ C * scale228 X := by
  rintro ⟨C, hC, X₀, hb⟩
  obtain ⟨X₂, hX₂⟩ := eventually_log_pow_le_sqrt172 (n := 1) (by norm_num)
    (ε' := 1 / (C + 1)) (by positivity)
  set X : ℕ := max (max X₀ X₂) 16 with hXdef
  have hX₀ : X₀ ≤ X := le_trans (le_max_left X₀ X₂) (le_max_left _ _)
  have hX₂X : X₂ ≤ X := le_trans (le_max_right X₀ X₂) (le_max_left _ _)
  have hX16 : 16 ≤ X := le_max_right _ _
  obtain ⟨hlog1, hpow⟩ := hX₂ X hX₂X
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hC1pos : (0 : ℝ) < C + 1 := by linarith
  have hlogle : Real.log (X : ℝ) ≤ Real.sqrt (X : ℝ) / (C + 1) := by
    have h1 : (Real.log (X : ℝ)) ^ 1 ≤ (1 / (C + 1)) * Real.sqrt (X : ℝ) :=
      hpow
    rw [pow_one] at h1
    have heq : (1 / (C + 1)) * Real.sqrt (X : ℝ) =
        Real.sqrt (X : ℝ) / (C + 1) := by ring
    rwa [heq] at h1
  have hClog : C * Real.log (X : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have hnn : (0 : ℝ) ≤ Real.log (X : ℝ) := hlogpos.le
    have hmul := mul_le_mul_of_nonneg_left hlogle hC.le
    have heq : C * (Real.sqrt (X : ℝ) / (C + 1)) ≤ Real.sqrt (X : ℝ) := by
      have hsqrt : (0 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
      have hle2 : C * Real.sqrt (X : ℝ) ≤ Real.sqrt (X : ℝ) * (C + 1) := by
        calc C * Real.sqrt (X : ℝ) ≤ (C + 1) * Real.sqrt (X : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) hsqrt
          _ = Real.sqrt (X : ℝ) * (C + 1) := by ring
      rw [← mul_div_assoc, div_le_iff₀ hC1pos]
      exact hle2
    exact le_trans hmul heq
  have hbX := hb X hX₀
  rw [scale228] at hbX
  have hhalf : (X : ℝ) / 2 ≤ C * Real.log (X : ℝ) := by
    have heq1 : (X : ℝ) ^ 2 / 2 = (X : ℝ) * ((X : ℝ) / 2) := by ring
    have heq2 : C * ((X : ℝ) * Real.log (X : ℝ)) =
        (X : ℝ) * (C * Real.log (X : ℝ)) := by ring
    rw [heq1, heq2] at hbX
    exact le_of_mul_le_mul_left hbX hXpos
  have hXle : (X : ℝ) / 2 ≤ Real.sqrt (X : ℝ) := le_trans hhalf hClog
  have hsqrt4 : (4 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have h1 : Real.sqrt (16 : ℝ) ≤ Real.sqrt (X : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hX16)
    have h2 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hSS : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg X)
  have h4le : 4 * Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hsqrt4 (Real.sqrt_nonneg (X : ℝ))
    rw [hSS] at h
    exact h
  linarith [hXle, h4le, Real.sqrt_nonneg (X : ℝ)]

/-! ## 6. The `a = 4` part at `ℓ = 3`: proved real part and named `D²` -/

/-- **Single-level weak bound at `ℓ = 3`, `a = 4` (Phase 229;
open/named):** `chiRepFour225 X 3 k ≤ C·scale228 X` eventually. -/
def CubicChiThreeWeak229 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    chiRepFour225 X 3 k ≤ C * scale228 X

/-- **Real-part component at the weak scale (Phase 229; open/named):**
`(N₁ − N/3)² ≤ C·scale228 X` eventually at `ℓ = 3`.  The proved
qualitative bound is only `o(X²/(log X)²)`
(`cubeAdevSq_littleO_principal229`), weaker by `X/(log X)³`. -/
def CubicAdevWeak229 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ((cubeCount225 X k 1 : ℝ) -
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 ≤ C * scale228 X

/-- **`D²` component at the weak scale (Phase 229; open/named):**
`(cubeDiff225 X k)² ≤ C·scale228 X` eventually.  Implies Phase 225's
`CubicCharSumSmall225 A k` at every `A`
(`CubicCharSumSmall225_of_cubicDiffWeak229`); no bound on `D` is in
the tree. -/
def CubicDiffWeak229 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (cubeDiff225 X k) ^ 2 ≤ C * scale228 X

/-- **Exact `ℓ = 3` split at the weak scale (Phase 229):** the
single-level weak bound holds iff both components (real-part
deviation and `D²`) hold at the same `X·log X` scale, from
`chiRepFour225_three_eq_adev_diff226` (the `scale228` analogue of
Phase 226's `cubicChiThree226_iff226`). -/
theorem cubicChiThreeWeak229_iff229 {k : ℤ} :
    CubicChiThreeWeak229 k ↔
      CubicAdevWeak229 k ∧ CubicDiffWeak229 k := by
  constructor
  · rintro ⟨C, hC, X₀, hb⟩
    constructor
    · refine ⟨C, hC, X₀, fun X hX => ?_⟩
      have hid := chiRepFour225_three_eq_adev_diff226 (X := X) (k := k)
      have hchi := hb X hX
      have hDnn : (0 : ℝ) ≤ (cubeDiff225 X k) ^ 2 := sq_nonneg _
      have hAnn : (0 : ℝ) ≤ ((cubeCount225 X k 1 : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 := sq_nonneg _
      linarith [hid, hchi, hDnn, hAnn]
    · refine ⟨2 * C, by linarith, X₀, fun X hX => ?_⟩
      have hid := chiRepFour225_three_eq_adev_diff226 (X := X) (k := k)
      have hchi := hb X hX
      have hAnn : (0 : ℝ) ≤ ((cubeCount225 X k 1 : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 := sq_nonneg _
      have heq : (2 * C) * scale228 X = 2 * (C * scale228 X) := by ring
      rw [heq]
      linarith [hid, hchi, hAnn]
  · rintro ⟨⟨C₁, hC₁, X₁, hb₁⟩, ⟨C₂, hC₂, X₂, hb₂⟩⟩
    refine ⟨(3 / 2) * C₁ + (1 / 2) * C₂, by linarith, max X₁ X₂, fun X hX => ?_⟩
    have hX₁ : X₁ ≤ X := (le_max_left X₁ X₂).trans hX
    have hX₂ : X₂ ≤ X := (le_max_right X₁ X₂).trans hX
    have hid := chiRepFour225_three_eq_adev_diff226 (X := X) (k := k)
    rw [hid]
    have heq : ((3 / 2) * C₁ + (1 / 2) * C₂) * scale228 X =
        (3 / 2) * (C₁ * scale228 X) + (1 / 2) * (C₂ * scale228 X) := by ring
    rw [heq]
    linarith [hb₁ X hX₁, hb₂ X hX₂]

/-- **Summed weak `a = 4` bound implies the `ℓ = 3` weak bound
(Phase 229):** `chiRep_3` is one nonnegative summand of
`∑_ℓ chiRep_ℓ` once `3 ∈ levelRange169 X` (`X ≥ 36`). -/
theorem CubicChiThreeWeak229_of_summedChiRepFour229 {k : ℤ}
    (h : SummedChiRepFour229 k) : CubicChiThreeWeak229 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, max X₀ 36, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 36).trans hX
  have hX36 : 36 ≤ X := (le_max_right X₀ 36).trans hX
  have hmem3 : 3 ∈ levelRange169 X :=
    mem_levelRange169.mpr ⟨by norm_num, by omega, by norm_num,
      three_le_sqrt_mul_log225 hX36⟩
  have hsingle : chiRepFour225 X 3 k ≤
      ∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k :=
    Finset.single_le_sum (fun ℓ _ => chiRepFour225_nonneg X ℓ k) hmem3
  exact le_trans hsingle (hb X hX₀)

/-- **Proved real part at `ℓ = 3` (Phase 229 wrapper of Phase 228
Discover3, Tier B):** `(N₁ − N/3)²·(log X)²/X² → 0`, i.e.
`(N₁ − N/3)² = o(X²/(log X)²)`, from the fixed-field PIT densities.
This does **not** give `CubicAdevWeak229` (see the scale identity
below). -/
theorem cubeAdevSq_littleO_principal229 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => (((cubeCount225 X k 1 : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2) *
          (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2)
      Filter.atTop (𝓝 0) :=
  tendsto_cubeAdevSq_scaled228 hk

/-- **Principal scale versus weak scale (Phase 229):**
`X²/(log X)² = (X/(log X)³)·scale228 X`.  Hence the proved
`o(X²/(log X)²)` real-part bound is weaker than the weak-scale
`CubicAdevWeak229` by the factor `X/(log X)³`. -/
theorem xSq_div_logSq_eq_mul_scale228229 {X : ℕ}
    (hL : Real.log (X : ℝ) ≠ 0) :
    (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 =
      ((X : ℝ) / (Real.log (X : ℝ)) ^ 3) * scale228 X := by
  unfold scale228
  field_simp

/-- **`D²` at the weak scale implies Phase 225's cubic bound
(Phase 229):** `CubicDiffWeak229 k → CubicCharSumSmall225 A k` for
every `A`, via `scale228 ≤ master ≤ X²/(log X)^{A+1}`
(`scale228_le_master_eventually228`,
`fourScale_le_cubicScale225226`).  The converse is not claimed:
`X²/(log X)^{A+1}` is larger than `scale228` by
`X/(log X)^{A+2}`. -/
theorem CubicCharSumSmall225_of_cubicDiffWeak229 {A : ℕ} {k : ℤ}
    (h : CubicDiffWeak229 k) : CubicCharSumSmall225 A k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  obtain ⟨X₂, hX₂⟩ := scale228_le_master_eventually228
  obtain ⟨X₃, hX₃⟩ := eventually_log_pow_le_sqrt172 (n := A + 7) (by omega)
    (ε' := (1 : ℝ)) (by norm_num)
  refine ⟨C, hC, max (max (max X₀ X₂) X₃) 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X :=
    le_trans (le_max_left X₀ X₂) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
  have hX₂X : X₂ ≤ X :=
    le_trans (le_max_right X₀ X₂) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
  have hX₃X : X₃ ≤ X :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
  obtain ⟨hlog1, hpow⟩ := hX₃ X hX₃X
  have hscale : scale228 X ≤
      (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := hX₂ X hX₂X
  have hmaster : C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 ≤
      C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) :=
    fourScale_le_cubicScale225226 hC.le hlog1 (by omega) (by simpa using hpow)
  calc (cubeDiff225 X k) ^ 2 ≤ C * scale228 X := hb X hX₀
    _ ≤ C * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) :=
        mul_le_mul_of_nonneg_left hscale hC.le
    _ = C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by ring
    _ ≤ C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := hmaster

end ProofGen.Erdos479
