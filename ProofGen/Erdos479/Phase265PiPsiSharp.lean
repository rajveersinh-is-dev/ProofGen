module

public import ProofGen.Erdos479.Phase261APLevelDev
public import ProofGen.Erdos479.Phase176PiPsiConv
public import ProofGen.Erdos479.Phase250TypeIIL2Collapse
public import ProofGen.Erdos479.Phase249RectangleShift
public import ProofGen.Erdos479.Phase255WeightedPrimMass
public import ProofGen.Erdos479.Phase172RemainderSplit

/-!
# Erdős Problem 479: Phase 265 — sharpening the `π ↔ ψ` conversion (memo N1)

## The memo statement is false as written

`research/wave19/NEXT_BV2.md` N1 proposes

`|π(X;q,a) − ∫_2^X (1/φ(q))(dt/log²t)| ≤ E/logX + 2E/log2 + 6√X + 2`

whenever `|ψ(n;q,a) − n/φ(q)| ≤ E` for all `n ≤ X`.  This cannot hold, even
with `E = 0`: at `q = 1` (so `φ = 1` and `ψ(n;1,a) = ψ(n)`) one has
`∫_2^X dt/log²t = li(X) − X/logX + O(1)` (the derivative of `li t − t/log t`
is `1/log²t`) while `π(X) ~ X/logX`, hence the left side is `~ X/logX`.
Numerically, at `X = 10⁶`: `π(X) = 78498` but `∫_2^X dt/log²t ≈ 6247`, so the
difference is `≈ 72251`, far above `6√X + 2 = 6002`.  The missing main term is
`X/(φ(q) logX)`: the Li main term is
`li(X)/φ = X/(φ logX) + (1/φ)∫_2^X dt/log²t + O(1)`.

## What is proved here (kernel-checked)

1. `piAP_sub_liMain_le265` — the corrected conversion with the **full Li main
   term** `X/(φ logX) + (1/φ)∫_2^X dt/log²t`:
   `|π(X;q,a) − (that)| ≤ E/logX + E/log2 + 5√X + 2`.
   This is the version whose main term is the Abel integral, i.e. the
   `4X/log²X` of `piAP_sub_main_le176` is absorbed into the main term.
2. `piAP_sub_liMain_dev_le265` — the **`t`-dependent deviation** form
   `|π − li-main| ≤ E/logX + ∫_2^X D(t)/(t log²t) dt` whenever
   `|θ(⌊t⌋;q,a) − t/φ| ≤ D(t)` on `[2,X]`.  This is the form the level
   summation actually needs: with a constant `E`, the `E/log2` term survives
   `1/ℓ`-weighting as `E·log log X` (memo R22).  With `D(t) = √C·t/log²t`
   (the per-`t` second moment) the integral becomes `√C∫ dt/log⁴t`, which is
   `O(X/log⁴X)` by item 3.
3. `integral_log_four_inv_le265` — `∫_2^X dt/log⁴t ≤ 16X/log⁴X + 16√X`
   for `X ≥ 4`.
4. `apSecMoment_level_le265`, `apSecMoment_psiDev_le265` — from
   `APSecMomentHyp C`: the per-level second moment over the units and the
   per-level `ψ` deviation `|ψ(X;ℓ,1) − X/φ(ℓ)| ≤ √C·X/log²X`
   (endpoint `X` only; `ℓ ∈ [2, levelCut172 X]`).

## Not reached (documented, not claimed)

* `apLevelDevTwo_of_apSecMoment265`.  The remaining gap is *uniformity in
  `t ≤ X`*: `APSecMomentHyp` bounds the second moment at the endpoint `X`,
  but the Abel integral samples every `t ∈ [2,X]`, and for `t < T_ℓ`
  (where `levelCut172 t < ℓ`) the endpoint estimate says nothing about the
  level `ℓ`.  The memo's own "honest risk" 1 flags this.  A full proof needs
  either a uniform-in-`t` second moment (a strictly stronger named input) or
  an explicit threshold split: for `t ≥ 2ℓ²log⁶X` one has
  `ℓ ≤ levelCut172 ⌊t⌋₊` (since `⌊t⌋ ≥ t/2` and `log⌊t⌋ ≤ log X`), so the
  per-`t` second moment applies; for `t ≤ 2ℓ²log⁶X` the elementary AP bound
  `ψ(t;ℓ,1) ≤ (t/ℓ + 1)log t` (only `t/ℓ` terms are `≡ 1 mod ℓ`) gives a
  contribution that sums over levels to `O(√X·log⁴X) = o(X/log²X)`.
  (With the cruder `13t` bound the summed contribution is
  `≈ log¹²X/(log log X)⁴`, which is only eventually `≤ X/log²X` and needs
  `eventually_log_pow_le_sqrt172`.)  Neither split is formalized here.
* The AP-wall identification `APLevelDevTwo k ↔ APDevSmallHyp172 k`
  (memo I7): not proved.  Target 2 was not completed, so target 3 was not
  attempted.

Erdős 479 remains **OPEN**; no infinitude is claimed.  No `sorry`/`admit`/
`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped ArithmeticFunction Topology

/-! ## 1. The corrected Li-main-term conversion

The Li main term is `X/(φ logX) + (1/φ)∫_2^X dt/log²t`; the first theorem below
bounds the deviation from it by the `ψ`-rate, the second allows a
`t`-dependent deviation bound. -/

/-- **The exact decomposition (Phase 265):** the deviation of `π(X;q,a)` from
the Li main term `X/(φ logX) + (1/φ)∫_2^X dt/log²t` equals the `θ`-boundary
deviation plus the Abel deviation integral.  This is Phase 175's Abel identity
with `∫ θ/(t log²t)` split against `(1/φ)∫ dt/log²t`. -/
theorem piAP_sub_liMain_eq265 {X q a : ℕ} (hX : 2 ≤ X) :
    (piAP X q a : ℝ) - ((X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))
        + (1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2)
      = (thetaAP X q a / Real.log (X : ℝ) - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ)))
        + ∫ t in (2 : ℝ)..(X : ℝ),
            (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2) := by
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have habel := piAP_eq_thetaAP_div_log_add_integral175 (q := q) (a := a) hX
  have hFint : IntervalIntegrable (fun t : ℝ => thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2))
      MeasureTheory.volume (2 : ℝ) (X : ℝ) := intervalIntegrable_thetaAP_abel176 X q a hX
  have hHint : IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 2)
      MeasureTheory.volume (2 : ℝ) (X : ℝ) :=
    intervalIntegrable_log_sq_inv176 (by norm_num) (by linarith : (1 : ℝ) < (X : ℝ))
  have hGint : IntervalIntegrable
      (fun t : ℝ => (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2))
      MeasureTheory.volume (2 : ℝ) (X : ℝ) := by
    have hbase : IntervalIntegrable
        (fun t : ℝ => thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2)
          - (1 / (q.totient : ℝ)) * (1 / (Real.log t) ^ 2))
        MeasureTheory.volume (2 : ℝ) (X : ℝ) :=
      hFint.sub (hHint.const_mul _)
    refine (intervalIntegrable_congr ?_).mp hbase
    intro t ht
    rw [Set.uIoc_of_le hX2] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    field_simp
  have hsplit : ∫ t in (2 : ℝ)..(X : ℝ), thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2)
      = (∫ t in (2 : ℝ)..(X : ℝ),
          (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2))
        + (1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add hGint (hHint.const_mul _)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hX2] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    field_simp
    ring
  rw [habel, hsplit]
  ring

/-- **Li-main-term `π ↔ ψ` conversion (Phase 265, corrected N1):** if
`|ψ(n;q,a) − n/φ(q)| ≤ E` for all `n ≤ X`, `X ≥ 2`, `q ≥ 1`, then
`|π(X;q,a) − (X/(φ logX) + (1/φ)∫_2^X dt/log²t)| ≤ E/logX + E/log2 + 5√X + 2`.

The memo's `piAP_sub_integral_le176b` (with only the integral as main term)
is false; see the module docstring.  Here the `θ(X)/logX` term contributes
`E/logX + √X` and the Abel deviation contributes `E/log2 + 4√X + 2`
(`integral_abel_dev_le176`). -/
theorem piAP_sub_liMain_le265 {X q a : ℕ} (hX : 2 ≤ X) (hq : 1 ≤ q) {E : ℝ}
    (hE : PsiAPDevBound175 X q a E) :
    |(piAP X q a : ℝ) - ((X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))
        + (1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2)| ≤
      E / Real.log (X : ℝ) + E / Real.log 2 + 5 * Real.sqrt (X : ℝ) + 2 := by
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hθX : |thetaAP X q a - (X : ℝ) / (q.totient : ℝ)|
      ≤ E + Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
    thetaAP_sub_div_totient_le176 hE (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hA : |thetaAP X q a / Real.log (X : ℝ)
        - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))|
      ≤ E / Real.log (X : ℝ) + Real.sqrt (X : ℝ) := by
    have hEq : thetaAP X q a / Real.log (X : ℝ)
          - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))
        = (thetaAP X q a - (X : ℝ) / (q.totient : ℝ)) / Real.log (X : ℝ) := by
      field_simp
    rw [hEq, abs_div, abs_of_pos hlogX]
    have hdiv := div_le_div_of_nonneg_right hθX hlogX.le
    have hEq2 : (E + Real.sqrt (X : ℝ) * Real.log (X : ℝ)) / Real.log (X : ℝ)
        = E / Real.log (X : ℝ) + Real.sqrt (X : ℝ) := by
      field_simp
    linarith
  have hdev := integral_abel_dev_le176 hX hq hE
  rw [piAP_sub_liMain_eq265 hX]
  calc |(thetaAP X q a / Real.log (X : ℝ)
          - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ)))
        + ∫ t in (2 : ℝ)..(X : ℝ),
            (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2)|
      ≤ |thetaAP X q a / Real.log (X : ℝ)
            - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))|
          + |∫ t in (2 : ℝ)..(X : ℝ),
              (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2)| :=
        abs_add_le _ _
    _ ≤ (E / Real.log (X : ℝ) + Real.sqrt (X : ℝ))
          + (E / Real.log 2 + 4 * Real.sqrt (X : ℝ) + 2) := add_le_add hA hdev
    _ = E / Real.log (X : ℝ) + E / Real.log 2 + 5 * Real.sqrt (X : ℝ) + 2 := by ring

/-- **Abel deviation with a `t`-dependent majorant (Phase 265):** if
`|θ(⌊t⌋;q,a) − t/φ(q)| ≤ D(t)` on `[2,X]` and `D(t)/(t log²t)` is interval
integrable, then
`|∫_2^X (θ(⌊t⌋) − t/φ)/(t log²t) dt| ≤ ∫_2^X D(t)/(t log²t) dt`. -/
theorem integral_abel_dev_le265 {X q a : ℕ} (hX : 2 ≤ X) {D : ℝ → ℝ}
    (hD : ∀ t ∈ Set.Icc (2 : ℝ) (X : ℝ),
      |thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)| ≤ D t)
    (hDint : IntervalIntegrable (fun t : ℝ => D t / (t * (Real.log t) ^ 2))
      MeasureTheory.volume (2 : ℝ) (X : ℝ)) :
    |∫ t in (2 : ℝ)..(X : ℝ),
        (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2)|
      ≤ ∫ t in (2 : ℝ)..(X : ℝ), D t / (t * (Real.log t) ^ 2) := by
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hGint : IntervalIntegrable
      (fun t : ℝ => (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2))
      MeasureTheory.volume (2 : ℝ) (X : ℝ) := by
    have hFint : IntervalIntegrable (fun t : ℝ => thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2))
        MeasureTheory.volume (2 : ℝ) (X : ℝ) := intervalIntegrable_thetaAP_abel176 X q a hX
    have hHint : IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 2)
        MeasureTheory.volume (2 : ℝ) (X : ℝ) :=
      intervalIntegrable_log_sq_inv176 (by norm_num) (by linarith : (1 : ℝ) < (X : ℝ))
    have hbase : IntervalIntegrable
        (fun t : ℝ => thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2)
          - (1 / (q.totient : ℝ)) * (1 / (Real.log t) ^ 2))
        MeasureTheory.volume (2 : ℝ) (X : ℝ) :=
      hFint.sub (hHint.const_mul _)
    refine (intervalIntegrable_congr ?_).mp hbase
    intro t ht
    rw [Set.uIoc_of_le hX2] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    field_simp
  have hGabs : IntervalIntegrable
      (fun t : ℝ => |(thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2)|)
      MeasureTheory.volume (2 : ℝ) (X : ℝ) := hGint.abs
  have h1 : |∫ t in (2 : ℝ)..(X : ℝ),
        (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2)|
      ≤ ∫ t in (2 : ℝ)..(X : ℝ),
        |(thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2)| :=
    intervalIntegral.abs_integral_le_integral_abs hX2
  have h2 : ∫ t in (2 : ℝ)..(X : ℝ),
        |(thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2)|
      ≤ ∫ t in (2 : ℝ)..(X : ℝ), D t / (t * (Real.log t) ^ 2) := by
    apply intervalIntegral.integral_mono_on hX2 hGabs hDint
    intro t ht
    have ht2 : (2 : ℝ) ≤ t := ht.1
    have htpos : (0 : ℝ) < t := by linarith
    have hlogpos : (0 : ℝ) < Real.log t := Real.log_pos (by linarith)
    have hden : (0 : ℝ) < t * (Real.log t) ^ 2 := by positivity
    rw [abs_div, abs_of_pos hden]
    exact div_le_div_of_nonneg_right (hD t ht) hden.le
  exact h1.trans h2

/-- **Li-main-term conversion with `t`-dependent deviation (Phase 265):** for
`X ≥ 2`, if `|θ(X;q,a) − X/φ| ≤ E` and `|θ(⌊t⌋;q,a) − t/φ| ≤ D(t)` on
`[2,X]`, then
`|π(X;q,a) − (X/(φ logX) + (1/φ)∫_2^X dt/log²t)| ≤ E/logX + ∫_2^X D(t)/(t log²t) dt`.

This is the form needed by the level summation: a constant `D` loses a
`log log X` after `1/ℓ`-weighting, a `t`-dependent `D(t) = √C·t/log²t` does
not. -/
theorem piAP_sub_liMain_dev_le265 {X q a : ℕ} (hX : 2 ≤ X)
    {E : ℝ} {D : ℝ → ℝ}
    (hθX : |thetaAP X q a - (X : ℝ) / (q.totient : ℝ)| ≤ E)
    (hD : ∀ t ∈ Set.Icc (2 : ℝ) (X : ℝ),
      |thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)| ≤ D t)
    (hDint : IntervalIntegrable (fun t : ℝ => D t / (t * (Real.log t) ^ 2))
      MeasureTheory.volume (2 : ℝ) (X : ℝ)) :
    |(piAP X q a : ℝ) - ((X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))
        + (1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2)| ≤
      E / Real.log (X : ℝ) + ∫ t in (2 : ℝ)..(X : ℝ), D t / (t * (Real.log t) ^ 2) := by
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hA : |thetaAP X q a / Real.log (X : ℝ)
        - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))| ≤ E / Real.log (X : ℝ) := by
    have hEq : thetaAP X q a / Real.log (X : ℝ)
          - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))
        = (thetaAP X q a - (X : ℝ) / (q.totient : ℝ)) / Real.log (X : ℝ) := by
      field_simp
    rw [hEq, abs_div, abs_of_pos hlogX]
    exact div_le_div_of_nonneg_right hθX hlogX.le
  have hdev := integral_abel_dev_le265 hX hD hDint
  rw [piAP_sub_liMain_eq265 hX]
  calc |(thetaAP X q a / Real.log (X : ℝ)
          - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ)))
        + ∫ t in (2 : ℝ)..(X : ℝ),
            (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2)|
      ≤ |thetaAP X q a / Real.log (X : ℝ)
            - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))|
          + |∫ t in (2 : ℝ)..(X : ℝ),
              (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2)| :=
        abs_add_le _ _
    _ ≤ E / Real.log (X : ℝ)
          + ∫ t in (2 : ℝ)..(X : ℝ), D t / (t * (Real.log t) ^ 2) := add_le_add hA hdev

/-! ## 2. The `log⁴` integral

The per-`t` second moment gives `D(t) = √C·t/log²t`, so the deviation integral
of the previous section becomes `√C∫_2^X dt/log⁴t`. -/

/-- `1/logⁿt` is interval integrable on any interval whose endpoints are `> 1`. -/
theorem intervalIntegrable_log_pow_inv265 (n : ℕ) {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ n) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have h1 : (1 : ℝ) < t := lt_of_lt_of_le (lt_inf_iff.mpr ⟨ha, hb⟩) ht.1
  have htpos : (0 : ℝ) < t := by linarith
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith)
  exact ContinuousAt.continuousWithinAt <|
    ContinuousAt.div continuousAt_const ((Real.continuousAt_log htpos.ne').pow n)
      (pow_ne_zero _ hlog)

/-- **`√`-split of `∫_2^x dt/log⁴t` (Phase 265).** -/
theorem integral_log_four_inv_split265 {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 4
      = (∫ t in (2 : ℝ)..Real.sqrt x, 1 / (Real.log t) ^ 4)
        + ∫ t in Real.sqrt x..x, 1 / (Real.log t) ^ 4 := by
  have hsqrt1 : (1 : ℝ) < Real.sqrt x := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    linarith
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_log_pow_inv265 4 (by norm_num) hsqrt1)
    (intervalIntegrable_log_pow_inv265 4 hsqrt1 (by linarith))).symm

/-- `1/(log 2)⁴ ≤ 16`, from `log 2 ≥ 1/2`. -/
theorem inv_log_two_pow_four_le265 : 1 / (Real.log 2) ^ 4 ≤ 16 := by
  have hpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : ((1 : ℝ) / 2) ^ 4 ≤ (Real.log 2) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) log_two_ge_half175 4
  rw [div_le_iff₀ (by positivity)]
  norm_num at h4 ⊢
  linarith

/-- **Crude bound on `∫_2^x dt/log⁴t` (Phase 265):** for `x ≥ 4`,
`∫_2^x dt/log⁴t ≤ 16x/log⁴x + 16√x`.  Split at `√x` as in
`integral_log_sq_le176`: the tail is at most `(x−√x)/log⁴(√x) = 16(x−√x)/log⁴x`
and the head at most `(√x−2)/log⁴2 ≤ 16√x`. -/
theorem integral_log_four_inv_le265 {x : ℝ} (hx : 4 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 4 ≤ 16 * x / (Real.log x) ^ 4 + 16 * Real.sqrt x := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hsqrt1 : (1 : ℝ) < Real.sqrt x := by linarith
  have hlogxpos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  rw [integral_log_four_inv_split265 (by linarith : 2 ≤ x)]
  have hhead : ∫ t in (2 : ℝ)..Real.sqrt x, 1 / (Real.log t) ^ 4 ≤ 16 * Real.sqrt x := by
    have hmono : ∫ t in (2 : ℝ)..Real.sqrt x, 1 / (Real.log t) ^ 4
        ≤ ∫ t in (2 : ℝ)..Real.sqrt x, 1 / (Real.log 2) ^ 4 := by
      apply intervalIntegral.integral_mono_on hsqrt2
        (intervalIntegrable_log_pow_inv265 4 (by norm_num) hsqrt1) intervalIntegrable_const
      intro t ht
      have hlog : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
      have hpos : (0 : ℝ) < Real.log t := Real.log_pos (by linarith [ht.1])
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hlog2pos.le hlog 4)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have h16 : 1 / (Real.log 2) ^ 4 ≤ 16 := inv_log_two_pow_four_le265
    have hstep : (Real.sqrt x - 2) * (1 / (Real.log 2) ^ 4) ≤ (Real.sqrt x - 2) * 16 :=
      mul_le_mul_of_nonneg_left h16 (by linarith)
    have hstep2 : (Real.sqrt x - 2) * 16 ≤ Real.sqrt x * 16 := by
      nlinarith [Real.sqrt_nonneg x]
    linarith
  have htail : ∫ t in Real.sqrt x..x, 1 / (Real.log t) ^ 4 ≤ 16 * x / (Real.log x) ^ 4 := by
    have hsqrt_le : Real.sqrt x ≤ x :=
      Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
    have hlogsqrtpos : (0 : ℝ) < Real.log (Real.sqrt x) := Real.log_pos (by linarith)
    have hmono : ∫ t in Real.sqrt x..x, 1 / (Real.log t) ^ 4
        ≤ ∫ t in Real.sqrt x..x, 1 / (Real.log (Real.sqrt x)) ^ 4 := by
      apply intervalIntegral.integral_mono_on hsqrt_le
        (intervalIntegrable_log_pow_inv265 4 hsqrt1 (by linarith)) intervalIntegrable_const
      intro t ht
      have hlog : Real.log (Real.sqrt x) ≤ Real.log t :=
        Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) ht.1
      have hpos : (0 : ℝ) < Real.log t := Real.log_pos (by linarith [ht.1])
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hlogsqrtpos.le hlog 4)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlogsqrt : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx0
    rw [hlogsqrt] at hmono
    have heq : (x - Real.sqrt x) * (1 / (Real.log x / 2) ^ 4)
        = 16 * (x - Real.sqrt x) / (Real.log x) ^ 4 := by
      field_simp
      ring
    rw [heq] at hmono
    have h16 : 16 * (x - Real.sqrt x) / (Real.log x) ^ 4 ≤ 16 * x / (Real.log x) ^ 4 :=
      div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg x]) (by positivity)
    linarith
  linarith

/-! ## 3. The per-level second moment from `APSecMomentHyp` -/

/-- `1` is a unit modulo `ℓ` for `ℓ ≥ 1`. -/
theorem one_mem_unitsIcc265 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 1 ∈ unitsIcc ℓ :=
  mem_unitsIcc.mpr ⟨le_rfl, hℓ, by simp⟩

/-- **Per-level second moment from `APSecMomentHyp` (Phase 265):** for
`ℓ ∈ [2, levelCut172 X]`,
`∑_{a ∈ units} (ψ(X;ℓ,a) − X/φ(ℓ))² ≤ C·X²/log⁴X`, as the single summand
`q = ℓ` of the full second moment. -/
theorem apSecMoment_level_le265 {C : ℝ} {ℓ X : ℕ} (h : APSecMomentHyp C)
    (hX : 2 ≤ X) (hℓ : ℓ ∈ Finset.Icc 2 (levelCut172 X)) :
    (∑ a ∈ unitsIcc ℓ, (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2) ≤
      C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := by
  have hsum := h X hX
  have hsingle := Finset.single_le_sum
    (s := Finset.Icc 2 (levelCut172 X))
    (f := fun q : ℕ => ∑ a ∈ unitsIcc q, (psiAP X q a - (X : ℝ) / (q.totient : ℝ)) ^ 2)
    (fun q _ => Finset.sum_nonneg fun a _ => sq_nonneg _) hℓ
  exact hsingle.trans hsum

/-- **Per-level `ψ` deviation from `APSecMomentHyp` (Phase 265):** for
`ℓ ∈ [2, levelCut172 X]` and `X ≥ 2`,
`|ψ(X;ℓ,1) − X/φ(ℓ)| ≤ √C·X/log²X`.  The residue `1` is one summand of the
nonnegative second moment.  This is the endpoint bound; the Abel integral
needs it uniformly in `t ≤ X` (see the module docstring). -/
theorem apSecMoment_psiDev_le265 {C : ℝ} (hC : 0 ≤ C) (h : APSecMomentHyp C)
    {ℓ X : ℕ} (hX : 2 ≤ X) (hℓ : ℓ ∈ Finset.Icc 2 (levelCut172 X)) :
    |psiAP X ℓ 1 - (X : ℝ) / (ℓ.totient : ℝ)|
      ≤ Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hℓ2 : 2 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
  have hℓ1 : 1 ≤ ℓ := by omega
  have hsingle : (psiAP X ℓ 1 - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2
      ≤ ∑ a ∈ unitsIcc ℓ, (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2 :=
    Finset.single_le_sum
      (f := fun a => (psiAP X ℓ a - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2)
      (fun a _ => sq_nonneg _) (one_mem_unitsIcc265 hℓ1)
  have hlevel := apSecMoment_level_le265 h hX hℓ
  have hsq : (psiAP X ℓ 1 - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2
      ≤ C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := hsingle.trans hlevel
  have hmain0 : 0 ≤ Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by positivity
  have hkey : (Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2
      = C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hC, ← pow_mul]
  calc |psiAP X ℓ 1 - (X : ℝ) / (ℓ.totient : ℝ)|
      = Real.sqrt ((psiAP X ℓ 1 - (X : ℝ) / (ℓ.totient : ℝ)) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        rw [← hkey]
        exact Real.sqrt_sq hmain0

end ProofGen.Erdos479
