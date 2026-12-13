module

public import ProofGen.Erdos479.Phase226KChiSq
public import ProofGen.Erdos479.Phase224HeckeUniform

/-!
# Erdős Problem 479: Phase 227 — EqualValueK: equidistribution scale, exact reduction, fixed-ℓ qualitative part

## Setting (from Phase 226)

At a prime level `ℓ`, on `AP = apFinset169 X ℓ (Ek' ℓ k)`, write
`N = N_ℓ = #AP`, `z_p = powResidueVal169 p ℓ k`,
`EP_ℓ = #{(p,p') : z_p = z_{p'}}`, `OffEq_ℓ = #{p≠p' : z_p = z_{p'}}`,
`Harm_ℓ = N(N−1)/(2ℓ)`, `diag_ℓ = ((2ℓ−1)/(2ℓ))·N`, and
`centered_ℓ = OffEq_ℓ − Harm_ℓ`
(`centeredEqK226`, Phase 226).  Phase 226 proved, for prime `ℓ`, `k ≠ 0`,

```
chiSq_k,ℓ = centered_ℓ + diag_ℓ = EP_ℓ − N²/(2ℓ).
```

`EqualValueKHyp226 k` is the open assertion
`|∑_ℓ centered_ℓ| ≤ C·X√X/(log X)⁶` eventually, and it is equivalent to
`KChiSqOnly225 k` (`kChiSqOnly225_iff_equalValueKHyp226`, Phase 226).

## Heuristic evaluation, corrected (Tier B algebra, §2)

The task sketch's heuristic needs one correction, which this file proves
as exact algebra.  Two different "uniform" models give different signs:

* **Exactly uniform counts** (`N_v = N/(2ℓ)` for all `v`, i.e.
  `EP = ∑_v N_v² = N²/(2ℓ)`): then `chiSq = 0` and
  `centered = −diag = −N(1 − 1/(2ℓ))`
  (`centered_eq_neg_diag_of_ep_eq_cardSq_div227`).
* **I.i.d. uniform sampling** (`E[OffEq] = N(N−1)/(2ℓ) = Harm`, i.e.
  `E[EP] = N + Harm` — the diagonal `p = p'` contributes `N`, the
  off-diagonal pairs contribute `Harm`): then
  `E[centered] = 0` and `E[chiSq] = diag`
  (`centeredEqK226_eq_eqPairs_sub_expected227`,
  `expectedEPK227_eq227`, `chiSq_eq_diag_of_ep_eq_expected227`).

In both models `|centered|` is at the scale `N_ℓ` (not `N_ℓ²`): this is
the equidistribution floor.  Summed over levels, `∑_ℓ N_ℓ ≤ 8·X·log X`
unconditionally here (`sum_apCardK227_le227`, from `∑ diag ≤ 4X log X`,
Phase 222, and `N ≤ 2·diag`), which is eventually
`≤ 2·X√X/(log X)⁶` since `(log X)⁷ ≤ √X` eventually
(`eventually_log_pow_le_sqrt172`, Phase 172).  So the target scale has
huge room over the `∑ N_ℓ` heuristic scale `X·loglog X/log X` (the
`∑ℓ⁻¹` in `∑ℓ N_ℓ` with the true AP density `N_ℓ ≍ X/(ℓ log X)`), and
also over the proved trivial bound `8X log X`.  The truth-gate census
(`research/phase224/computational/TRUTH_GATE.md` §1, evidence only:
`a = 6` chi² ratios `154 → 387 → 614` at `X ≤ 1000`, signed off-ratios
fluctuating `48.8 → 17.7 → 40.0`) is consistent with `chiSq_ℓ ≍ N_ℓ`
at feasible `X`; it proves nothing.

## Correction: qualitative equidistribution gives `o(N²)`, not `o(N)` (§4)

The sketch's step "fixed-`ℓ` PIT ⟹ `N_v ~ N/(2ℓ)` ⟹ `off_ℓ = o(N_ℓ)`"
is **false as stated**, and this file does not formalise it.  If
`N_v = N/(2ℓ) + o(N)` then only
`chiSq = ∑_v (N_v − N/(2ℓ))² = o(N²)`, hence
`centered = chiSq − diag = o(N²) + O(N)`.  An error of size `εN` per
class gives `chiSq ≈ 2ℓε²N²`, which (fixed `ℓ`, `ε` fixed) is `≍ N²`,
not `O(N)`.  The per-level bound that the summation needs,
`chiSq_ℓ ≤ C·N_ℓ` — equivalently square-root cancellation
`(2ℓ)⁻¹∑_{j≠0}‖S_j‖² ≤ C·N_ℓ`, RMS `‖S_j‖ ≲ √N_ℓ` — is
GRH-strength, strictly stronger than any qualitative PIT `o(X)`
statement.  What is proved here for fixed `ℓ` is the correct
qualitative implication (Tier A as an implication, §4):
`FixedLEquidHyp227 ℓ k` (every class deviation is `o(N)`) implies
`chiSq/N² → 0`, and quantitatively
`|centered| ≤ ε·N² + N` eventually for every `ε > 0`
(`eventually_abs_centeredEqK226_le227`).

Moreover `FixedLEquidHyp227` itself is **open/named, not proved**:
the fixed-`ℓ` PIT in the tree (`primeIdealTheoremHyp_cyclotomic224`,
Phase 224) is the *trivial-character* Dedekind statement `ψ_{K_ℓ} ~ x`
for `K_ℓ = ℚ(ζ_ℓ)`; it does not equidistribute the values
`powResidueVal169 p ℓ k`, whose labelling is choice-sensitive
(Phase 220) and shows least-root bias in the truth-gate census.
No Hecke-character PIT for the reciprocity character is in Mathlib
or the tree (Phase 224 header audit).

## The exact reduction (Tier A as an implication, §3)

Define the uniform per-level equidistribution hypothesis

```
UniformEquidK227 k : ∃ C > 0, ∃ X₀, ∀ X ≥ X₀, ∀ ℓ ∈ levelRange169 X,
  chiSq_k,ℓ ≤ C · N_ℓ.
```

Then `UniformEquidK227 k → EqualValueKHyp226 k`
(`EqualValueKHyp226_of_uniformEquid227`, hence
`KChiSqOnly225_of_uniformEquid227`), with final constant `8(C+1)`:
per level `|centered| ≤ chiSq + diag ≤ (C+1)N`, and
`∑_ℓ N_ℓ ≤ 8X log X ≤ 8·X√X/(log X)⁶` eventually.
This is exactly the uniformity the qualitative fixed-`ℓ` statement
lacks: one pair `(C, X₀)` for all levels `ℓ ≤ √X·log X`, where the
per-`ℓ` thresholds of any Hecke PIT depend on `ℓ` (conductor
dividing `(a)λ^(2ℓ−3)`, Phase 90 constants `κ_ℓ, C_ℓ` with no
polynomial-in-`ℓ` bound — Phase 224 header, §4).

## The ideal-counting angle and where the chain breaks (§5, Tier C audit)

Unconditionally, Parseval gives the exact chain

```
chiSq = ∑_v (N_v − N/(2ℓ))² ≤ ∑_v N_v² = EP = (2ℓ)⁻¹ ∑_{j<2ℓ} ‖S_j‖²,
chiSq = (2ℓ)⁻¹ ∑_{j≠0} ‖S_j‖² ≤ B²   whenever every ‖S_j‖ ≤ B (j ≠ 0),
```

all proved here (`chiSqK227_le_sumSq227`,
`eqPairsK226_eq_sumSqClassK227227`, `sumSqClassK227_eq_inv227`,
`chiSqK227_eq_inv_two_mul_sum_ne227`, `chiSqK227_le_of_forall_norm227`).
With the trivial bound `‖S_j‖ ≤ N` (`norm_kummerCharSum169_le_card220`)
this gives only `chiSq ≤ N²` (`chiSqK227_le_cardSq227`).
Feeding a Hecke-PIT-strength bound `B ≈ X/(log X)²` (the shape of
Phase 224's `UniformHeckeHyp224`, `Phase224HeckeUniform.lean:584`,
open) gives `chiSq ≤ B²` per level, i.e. `X²/(log X)⁴`, summed over
`≍ √X log X` levels `≍ X^{5/2}/(log X)³` — a factor `X·(log X)³`
above target (the same scale audit as Phase 224's header).  And the
chain has three further breaks, recorded not hidden:

1. **Family mismatch.** `UniformHeckeHyp224` bounds *attached* sums
   for the canonical `C220` family, identified with Hecke sums only
   under the open reciprocity hypothesis `KummerReciprocityHyp223RC`
   (`Phase223Reciprocity.lean:222`).  `EqualValueKHyp226` concerns
   `powResidueVal169`; no in-tree identity bounds its `chiSq` by the
   `C220` attached sums.
2. **No Hecke PIT.** `HeckePrimeIdealTheoremHyp224`
   (`Phase224HeckeUniform.lean:386`) is open/named; Mathlib has only
   the definitions in `HeckeLFunction.lean` (Phase 224 audit).
3. **Ideal counting is the wrong sum, with `ℓ`-dependent constant.**
   Phase 90/224 give `∑_{N(I)≤x} 1 = O_{K_ℓ}(x)`
   (`idealSummatory_cyclotomic_le224`, `Phase224HeckeUniform.lean:238`)
   over *all* ideals, with `C` depending on `ℓ` through `h_K, R_K`
   and the tube constants (no bound in `d_K, |discr K|` in-tree).
   The trivial bound on the full prime-ideal Hecke sum
   (`norm_heckePrimeSum224_le`, Phase 224:290) is `≍ X`, again with
   no cancellation and no restriction to one prime per AP prime.

## Tier summary

* Tier A (proved): §2 expectation/uniform-count identities; §3
  `UniformEquidK227 → EqualValueKHyp226 → KChiSqOnly225`; §4
  `FixedLEquidHyp227 → chiSq = o(N²)` and `|centered| ≤ εN² + N`
  eventually; §5 unconditional Parseval chain and
  `chiSq ≤ B²` from a hypothetical `S_j` bound, and the trivial
  `chiSq ≤ N²`.
* Tier B (heuristic): the `~N_ℓ` floor discussion above; the
  truth-gate census is evidence only.
* Open/named: `UniformEquidK227`, `FixedLEquidHyp227`,
  `EqualValueKHyp226`, `KChiSqOnly225`, `HeckePrimeIdealTheoremHyp224`,
  `UniformHeckeHyp224`, `KummerReciprocityHyp223RC`.  Erdős 479
  remains open; no infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology ComplexConjugate

/-! ## 1. AP-level notation at `a = k` -/

/-- **AP count at `a = k` as a real (Phase 227):** `N_ℓ`. -/
noncomputable def apCardK227 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)

/-- **Class count at `a = k` (Phase 227):** `N_v`, Phase 221's
`residueCount221` at `powResidueVal169` on `Ek'`. -/
noncomputable def classCountK227 (X ℓ : ℕ) (k : ℤ) (v : ℂ) : ℝ :=
  residueCount221 powResidueVal169 X ℓ k (Ek' ℓ k) v

/-- **Class deviation (Phase 227):** `N_v − N/(2ℓ)`. -/
noncomputable def classDevK227 (X ℓ : ℕ) (k : ℤ) (v : ℂ) : ℝ :=
  classCountK227 X ℓ k v - apCardK227 X ℓ k / (2 * (ℓ : ℝ))

/-- **Sum of squared class counts (Phase 227):** `∑_{v∈μ_{2ℓ}} N_v²`. -/
noncomputable def sumSqClassK227 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ∑ v ∈ rootsOfUnityFinset221 (2 * ℓ), (classCountK227 X ℓ k v) ^ 2

/-- **I.i.d.-uniform expected equal-pair count (Phase 227):**
`N + Harm = N + N(N−1)/(2ℓ)`: the `N` diagonal pairs plus the
`N(N−1)` off-diagonal pairs each matching with probability `1/(2ℓ)`. -/
noncomputable def expectedEPK227 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  apCardK227 X ℓ k + harmK226 X ℓ k

/-! ## 2. Heuristic evaluation as exact algebra (Tier B) -/

/-- **Centered statistic = equal pairs minus their i.i.d. expectation
(Phase 227):** `centered = EP − (N + Harm)`, from `EP = N + OffEq`
(Phase 226).  Under the i.i.d. uniform model the right side has mean
`0`; this is the exact content of `centeredEqK226`. -/
theorem centeredEqK226_eq_eqPairs_sub_expected227 (X ℓ : ℕ) (k : ℤ) :
    centeredEqK226 X ℓ k =
      eqPairsK226 X ℓ k - expectedEPK227 X ℓ k := by
  have h := eqPairsK226_eq_card_add_offEq226 X ℓ k
  unfold centeredEqK226 expectedEPK227 apCardK227
  linarith

/-- **Expected equal pairs split (Phase 227):**
`N + Harm = N²/(2ℓ) + diag` for `ℓ ≥ 1`, since
`N + N(N−1)/(2ℓ) = (N² + (2ℓ−1)N)/(2ℓ)`.  Hence under the i.i.d.
model `E[chiSq] = E[EP] − N²/(2ℓ) = diag = N(1 − 1/(2ℓ))`. -/
theorem expectedEPK227_eq227 {X ℓ : ℕ} (hℓ : 0 < ℓ) (k : ℤ) :
    expectedEPK227 X ℓ k =
      (apCardK227 X ℓ k) ^ 2 / (2 * (ℓ : ℝ)) +
        diagChiSq222 X ℓ (Ek' ℓ k) := by
  have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  unfold expectedEPK227 apCardK227 harmK226 harm222 diagChiSq222
  field_simp
  ring

/-- **I.i.d. model gives `chiSq = diag` (Phase 227):** if
`EP = N + Harm` exactly, then `centered = 0` and `chiSq = diag`. -/
theorem chiSq_eq_diag_of_ep_eq_expected227 {X ℓ : ℕ} (hℓp : ℓ.Prime)
    {k : ℤ} (hk : k ≠ 0) (h : eqPairsK226 X ℓ k = expectedEPK227 X ℓ k) :
    chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) =
      diagChiSq222 X ℓ (Ek' ℓ k) := by
  have hc : centeredEqK226 X ℓ k = 0 := by
    rw [centeredEqK226_eq_eqPairs_sub_expected227, h, sub_self]
  have hd := chiSq_k_eq_centered_add_diag226 (X := X) hℓp hk
  linarith

/-- **Exactly uniform counts give `centered = −diag` (Phase 227):**
if `EP = N²/(2ℓ)` (equality in Cauchy–Schwarz on the class counts,
i.e. all `N_v` equal), then `chiSq = 0` and
`centered = −diag = −N(1 − 1/(2ℓ))`.  Contrast the i.i.d. model
above: both give `|centered| ≍ N`, with opposite signs. -/
theorem centered_eq_neg_diag_of_ep_eq_cardSq_div227 {X ℓ : ℕ}
    (hℓp : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    (h : eqPairsK226 X ℓ k =
      (apCardK227 X ℓ k) ^ 2 / (2 * (ℓ : ℝ))) :
    centeredEqK226 X ℓ k = -diagChiSq222 X ℓ (Ek' ℓ k) := by
  have hchi := chiSq_k_eq_eqPairs_sub226 (X := X) hℓp hk
  have hd := chiSq_k_eq_centered_add_diag226 (X := X) hℓp hk
  unfold apCardK227 at h
  rw [h] at hchi
  simp at hchi
  linarith

/-! ## 3. Uniform per-level equidistribution: the exact reduction -/

/-- **Summed AP count bound (Phase 227):**
`∑_ℓ N_ℓ ≤ 2∑_ℓ diag_ℓ ≤ 8·X·log X` for `X ≥ 16`, since
`diag_ℓ = ((2ℓ−1)/(2ℓ))N_ℓ ≥ N_ℓ/2` for `ℓ ≥ 1` and
`∑ diag ≤ 4X log X` (`sum_diagChiSq222_le`, Phase 222). -/
theorem sum_apCardK227_le227 {X : ℕ} (hX16 : 16 ≤ X) (k : ℤ) :
    (∑ ℓ ∈ levelRange169 X, apCardK227 X ℓ k) ≤
      8 * (X : ℝ) * Real.log (X : ℝ) := by
  have hterm : ∀ ℓ ∈ levelRange169 X,
      apCardK227 X ℓ k ≤ 2 * diagChiSq222 X ℓ (Ek' ℓ k) := by
    intro ℓ hℓ
    have hℓ0 : 0 < ℓ := by
      have := (mem_levelRange169.mp hℓ).1
      omega
    have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ0
    have hfac : (1 : ℝ) / 2 ≤ (2 * (ℓ : ℝ) - 1) / (2 * (ℓ : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (ℓ : ℝ))]
      linarith
    have hNnn : (0 : ℝ) ≤ apCardK227 X ℓ k := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hfac hNnn
    unfold diagChiSq222 apCardK227 at *
    linarith
  calc (∑ ℓ ∈ levelRange169 X, apCardK227 X ℓ k)
      ≤ ∑ ℓ ∈ levelRange169 X, 2 * diagChiSq222 X ℓ (Ek' ℓ k) :=
        Finset.sum_le_sum hterm
    _ = 2 * ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (4 * (X : ℝ) * Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (sum_diagChiSq222_le hX16 (fun ℓ => Ek' ℓ k)) (by norm_num)
    _ = 8 * (X : ℝ) * Real.log (X : ℝ) := by ring

/-- **Target-unit comparison (Phase 227):** if `1 ≤ log X` and
`(log X)⁷ ≤ √X`, then `X·log X ≤ X√X/(log X)⁶`. -/
theorem mul_log_le_target227 {X : ℕ}
    (hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ))
    (h7 : (Real.log (X : ℝ)) ^ 7 ≤ Real.sqrt (X : ℝ)) :
    (X : ℝ) * Real.log (X : ℝ) ≤
      (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hL6 : (Real.log (X : ℝ)) ^ 6 ≠ 0 := pow_ne_zero 6 hlogpos.ne'
  calc (X : ℝ) * Real.log (X : ℝ)
      = ((X : ℝ) / (Real.log (X : ℝ)) ^ 6) * (Real.log (X : ℝ)) ^ 7 := by
        field_simp
    _ ≤ ((X : ℝ) / (Real.log (X : ℝ)) ^ 6) * Real.sqrt (X : ℝ) :=
        mul_le_mul_of_nonneg_left h7
          (div_nonneg (Nat.cast_nonneg X) (pow_nonneg hlogpos.le 6))
    _ = (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by ring

/-- **Uniform per-level equidistribution at `a = k` (Phase 227;
open/named):** one pair `(C, X₀)`, independent of the level, with
`chiSq_k,ℓ ≤ C·N_ℓ` for every `ℓ ∈ levelRange169 X`.  By Parseval
(§5) this is square-root cancellation for the sums `S_j`
(RMS `‖S_j‖ ≲ √N_ℓ`), i.e. GRH-strength equidistribution of the
class counts — strictly stronger than qualitative equidistribution
`N_v = N/(2ℓ) + o(N)`, which gives only `chiSq = o(N²)` (§4). -/
def UniformEquidK227 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ ∈ levelRange169 X,
    chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) ≤ C * apCardK227 X ℓ k

/-- **Exact reduction (Phase 227, Tier A as an implication):**
`UniformEquidK227 k → EqualValueKHyp226 k` (`k ≠ 0`), final
constant `8(C+1)`.  Per level
`|centered_ℓ| ≤ chiSq_ℓ + diag_ℓ ≤ (C+1)N_ℓ`, and
`∑_ℓ N_ℓ ≤ 8X log X ≤ 8·X√X/(log X)⁶` eventually
(`sum_apCardK227_le227`, `mul_log_le_target227`). -/
theorem EqualValueKHyp226_of_uniformEquid227 {k : ℤ} (hk : k ≠ 0)
    (h : UniformEquidK227 k) : EqualValueKHyp226 k := by
  obtain ⟨C, hC, X₀, hbound⟩ := h
  obtain ⟨X₂, hX₂⟩ := eventually_log_pow_le_sqrt172 (n := 7)
    (by norm_num) (ε' := 1) (by norm_num)
  refine ⟨8 * (C + 1), by linarith, max (max X₀ 16) X₂, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 16).trans ((le_max_left _ _).trans hX)
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans ((le_max_left _ _).trans hX)
  have hX₂X : X₂ ≤ X := (le_max_right _ _).trans hX
  obtain ⟨hlog1, h7⟩ := hX₂ X hX₂X
  have h7' : (Real.log (X : ℝ)) ^ 7 ≤ Real.sqrt (X : ℝ) := by
    simpa using h7
  have hunit : (X : ℝ) * Real.log (X : ℝ) ≤
      (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 :=
    mul_log_le_target227 hlog1 h7'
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
    _ ≤ (C + 1) * (8 * (X : ℝ) * Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_apCardK227_le227 hX16 k)
          (by linarith)
    _ ≤ 8 * (C + 1) *
          ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := by
        have hmul := mul_le_mul_of_nonneg_left hunit
          (show (0 : ℝ) ≤ 8 * (C + 1) by linarith)
        linarith [hmul]
    _ = 8 * (C + 1) * (X : ℝ) * Real.sqrt (X : ℝ) /
          (Real.log (X : ℝ)) ^ 6 := by ring

/-- **Uniform equidistribution gives the `a = k` chi-square bound
(Phase 227):** `UniformEquidK227 k → KChiSqOnly225 k`, via
`EqualValueKHyp226_of_uniformEquid227` and Phase 226's reduction. -/
theorem KChiSqOnly225_of_uniformEquid227 {k : ℤ} (hk : k ≠ 0)
    (h : UniformEquidK227 k) : KChiSqOnly225 k :=
  KChiSqOnly225_of_equalValueKHyp226 hk
    (EqualValueKHyp226_of_uniformEquid227 hk h)

/-! ## 4. Fixed level: qualitative equidistribution gives `o(N²)`, not `o(N)` -/

/-- **Fixed-level equidistribution at `a = k` (Phase 227; open/named):**
for the fixed prime level `ℓ`, every class deviation is `o(N)`:
`(N_v − N/(2ℓ))/N → 0` as `X → ∞`, for every `v ∈ μ_{2ℓ}`.
This is the qualitative content a fixed-field Hecke/Chebotarev PIT
would give for the *honest* character values; for the
`powResidueVal169` labelling used in `EqualValueKHyp226` it is not
in the tree (Phase 224's fixed-`ℓ` PIT is the trivial-character
statement for `ℚ(ζ_ℓ)` only), so it is named here. -/
def FixedLEquidHyp227 (ℓ : ℕ) (k : ℤ) : Prop :=
  ∀ v ∈ rootsOfUnityFinset221 (2 * ℓ),
    Filter.Tendsto (fun X : ℕ => classDevK227 X ℓ k v / apCardK227 X ℓ k)
      Filter.atTop (𝓝 0)

/-- If `N = 0` at `(X, ℓ, k)` then every class count is `0`
(Phase 227): the filter defining `N_v` is a subfinset of the empty
`apFinset169`. -/
theorem classCountK227_eq_zero_of_apCardK227_eq_zero227 {X ℓ : ℕ}
    {k : ℤ} (hN : apCardK227 X ℓ k = 0) (v : ℂ) :
    classCountK227 X ℓ k v = 0 := by
  have hcard : (apFinset169 X ℓ (Ek' ℓ k)).card = 0 := by
    unfold apCardK227 at hN
    exact_mod_cast hN
  have hle : ((apFinset169 X ℓ (Ek' ℓ k)).filter
        fun p => powResidueVal169 p ℓ k = v).card ≤
      (apFinset169 X ℓ (Ek' ℓ k)).card :=
    Finset.card_filter_le _ _
  rw [hcard] at hle
  have h0 : ((apFinset169 X ℓ (Ek' ℓ k)).filter
        fun p => powResidueVal169 p ℓ k = v).card = 0 :=
    Nat.le_zero.mp hle
  unfold classCountK227 residueCount221
  rw [h0]
  simp

/-- If `N = 0` then `chiSq = 0` (Phase 227). -/
theorem chiSq_eq_zero_of_apCardK227_eq_zero227 {X ℓ : ℕ} {k : ℤ}
    (hN : apCardK227 X ℓ k = 0) :
    chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) = 0 := by
  have hv0 : ∀ v : ℂ, residueCount221 powResidueVal169 X ℓ k (Ek' ℓ k) v = 0 := by
    intro v
    have h := classCountK227_eq_zero_of_apCardK227_eq_zero227 hN v
    unfold classCountK227 at h
    exact h
  have hcard : ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) = 0 := hN
  unfold chiSq221
  apply Finset.sum_eq_zero
  intro v _
  rw [hv0 v, hcard]
  simp

/-- **Ratio identity (Phase 227):**
`chiSq/N² = ∑_v (dev_v/N)²` for every `X` (both sides `0` if `N = 0`). -/
theorem chiSq_div_apCardSq_eq_sum227 (X ℓ : ℕ) (k : ℤ) :
    chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) / (apCardK227 X ℓ k) ^ 2 =
      ∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
        (classDevK227 X ℓ k v / apCardK227 X ℓ k) ^ 2 := by
  by_cases hN : apCardK227 X ℓ k = 0
  · rw [chiSq_eq_zero_of_apCardK227_eq_zero227 hN, hN]
    simp [classDevK227, classCountK227_eq_zero_of_apCardK227_eq_zero227 hN]
  · unfold chiSq221 classDevK227 classCountK227 apCardK227
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    rw [div_pow]

/-- **Fixed-`ℓ` qualitative conclusion (Phase 227, Tier A as an
implication):** `FixedLEquidHyp227 ℓ k` implies
`chiSq_ℓ/N_ℓ² → 0` as `X → ∞`, i.e. `chiSq_ℓ = o(N_ℓ²)`.
Note the scale: `o(N²)`, **not** `o(N)` — see the header correction. -/
theorem chiSq_div_apCardSq_tendsto_zero227 {ℓ : ℕ} {k : ℤ}
    (h : FixedLEquidHyp227 ℓ k) :
    Filter.Tendsto
      (fun X : ℕ => chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) /
        (apCardK227 X ℓ k) ^ 2)
      Filter.atTop (𝓝 0) := by
  have hfun : (fun X : ℕ => chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) /
        (apCardK227 X ℓ k) ^ 2) =
      fun X : ℕ => ∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
        (classDevK227 X ℓ k v / apCardK227 X ℓ k) ^ 2 :=
    funext fun X => chiSq_div_apCardSq_eq_sum227 X ℓ k
  rw [hfun]
  have h0 : ∀ v ∈ rootsOfUnityFinset221 (2 * ℓ),
      Filter.Tendsto
        (fun X : ℕ => (classDevK227 X ℓ k v / apCardK227 X ℓ k) ^ 2)
        Filter.atTop (𝓝 ((0 : ℝ) ^ 2)) :=
    fun v hv => (h v hv).pow 2
  have ht := tendsto_finset_sum222 h0
  simpa using ht

/-- **Fixed-`ℓ` centered bound (Phase 227, Tier A as an implication):**
under `FixedLEquidHyp227 ℓ k` (prime `ℓ`, `k ≠ 0`), for every
`ε > 0`, eventually `|centered_ℓ| ≤ ε·N_ℓ² + N_ℓ`.  The `O(N)` term
is the diagonal `diag_ℓ ≤ N_ℓ`; removing it (to get `o(N)`) would
require `chiSq = o(N)`, i.e. sub-square-root cancellation, which no
qualitative PIT supplies — see the header. -/
theorem eventually_abs_centeredEqK226_le227 {ℓ : ℕ} (hℓp : ℓ.Prime)
    {k : ℤ} (hk : k ≠ 0) (h : FixedLEquidHyp227 ℓ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop,
      |centeredEqK226 X ℓ k| ≤ ε * (apCardK227 X ℓ k) ^ 2 +
        apCardK227 X ℓ k := by
  have htend := chiSq_div_apCardSq_tendsto_zero227 h
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine Filter.eventually_atTop.mpr ⟨X₀, fun X hX => ?_⟩
  have hdist := hX₀ X hX
  rw [dist_zero_right, Real.norm_eq_abs] at hdist
  have hratio_nn : (0 : ℝ) ≤ chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) /
      (apCardK227 X ℓ k) ^ 2 :=
    div_nonneg (chiSq221_nonneg _ _ _ _ _) (sq_nonneg _)
  have habs_ratio : chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) /
      (apCardK227 X ℓ k) ^ 2 < ε := by
    rwa [abs_of_nonneg hratio_nn] at hdist
  have hchi_le : chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) ≤
      ε * (apCardK227 X ℓ k) ^ 2 := by
    by_cases hN : apCardK227 X ℓ k = 0
    · rw [chiSq_eq_zero_of_apCardK227_eq_zero227 hN, hN]
      simp
    · have hNpos : (0 : ℝ) < (apCardK227 X ℓ k) ^ 2 :=
        pow_pos (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hN)) 2
      have := (div_lt_iff₀ hNpos).mp habs_ratio
      linarith
  have hd := chiSq_k_eq_centered_add_diag226 (X := X) hℓp hk
  have hcnn : (0 : ℝ) ≤ chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) :=
    chiSq221_nonneg _ _ _ _ _
  have hdnn : (0 : ℝ) ≤ diagChiSq222 X ℓ (Ek' ℓ k) :=
    diagChiSq222_nonneg hℓp.pos _
  have hdiagN : diagChiSq222 X ℓ (Ek' ℓ k) ≤ apCardK227 X ℓ k :=
    diagChiSq222_le_card hℓp.pos _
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
    _ ≤ ε * (apCardK227 X ℓ k) ^ 2 + apCardK227 X ℓ k :=
        add_le_add hchi_le hdiagN

/-! ## 5. Unconditional Parseval chain to a character-sum bound -/

/-- **Equal pairs as squared class counts (Phase 227):**
`EP_ℓ = ∑_v N_v²` at `a = k`, from `sum_sq_residueCount221`
(Phase 221, complex form) and `equalPairs221_eq_sum_indicator225`
(Phase 225). -/
theorem eqPairsK226_eq_sumSqClassK227227 {X ℓ : ℕ} (hℓp : ℓ.Prime)
    {k : ℤ} (hk : k ≠ 0) :
    eqPairsK226 X ℓ k = sumSqClassK227 X ℓ k := by
  have hzpow : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k),
      (powResidueVal169 p ℓ k) ^ (2 * ℓ) = 1 :=
    fun p hp => (hzMk222 hℓp hk hp).2
  have hC := sum_sq_residueCount221 (z := powResidueVal169) hℓp.pos hzpow
  have hR := equalPairs221_eq_sum_indicator225 (X := X) (ℓ := ℓ)
    (a := k) (E := Ek' ℓ k)
  apply Complex.ofReal_injective
  have hcast : ∀ p p' : ℕ,
      (((if powResidueVal169 p ℓ k = powResidueVal169 p' ℓ k
          then (1 : ℝ) else 0) : ℝ) : ℂ) =
        if powResidueVal169 p ℓ k = powResidueVal169 p' ℓ k
          then (1 : ℂ) else 0 := by
    intro p p'
    by_cases hpq : powResidueVal169 p ℓ k = powResidueVal169 p' ℓ k <;>
      simp [hpq]
  calc (((eqPairsK226 X ℓ k : ℝ)) : ℂ)
      = ∑ p ∈ apFinset169 X ℓ (Ek' ℓ k),
          ∑ p' ∈ apFinset169 X ℓ (Ek' ℓ k),
            (if powResidueVal169 p ℓ k = powResidueVal169 p' ℓ k
              then (1 : ℂ) else 0) := by
        unfold eqPairsK226
        rw [hR]
        push_cast
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro p' _
        exact hcast p p'
    _ = ∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
          ((classCountK227 X ℓ k v : ℝ) : ℂ) ^ 2 := hC.symm
    _ = ((sumSqClassK227 X ℓ k : ℝ) : ℂ) := by
        unfold sumSqClassK227 classCountK227
        push_cast
        rfl

/-- **`chiSq ≤ ∑_v N_v²` (Phase 227):** `chiSq = EP − N²/(2ℓ) ≤ EP`
(Phase 226), and `EP = ∑_v N_v²` above. -/
theorem chiSqK227_le_sumSq227 {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ}
    (hk : k ≠ 0) :
    chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) ≤ sumSqClassK227 X ℓ k := by
  have h := chiSq_k_eq_eqPairs_sub226 (X := X) hℓp hk
  rw [eqPairsK226_eq_sumSqClassK227227 hℓp hk] at h
  have hnn : (0 : ℝ) ≤ ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2 /
      (2 * (ℓ : ℝ)) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- **Squared class counts as a Parseval mean (Phase 227):**
`∑_v N_v² = (2ℓ)⁻¹∑_{j<2ℓ}‖S_j‖²` at `a = k`, from
`parseval221` (Phase 221MediumL). -/
theorem sumSqClassK227_eq_inv227 {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ}
    (hk : k ≠ 0) :
    sumSqClassK227 X ℓ k =
      (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ Finset.range (2 * ℓ),
        ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ ^ 2 := by
  have hP := parseval221 (X := X) hℓp.pos (fun p hp => hzMk222 hℓp hk hp)
  have h2ℓne : (2 * (ℓ : ℝ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hℓp.pos.ne')
  rw [← eqPairsK226_eq_sumSqClassK227227 hℓp hk]
  unfold eqPairsK226
  rw [hP, ← mul_assoc, inv_mul_cancel₀ h2ℓne, one_mul]

/-- **Signed Parseval at `a = k` (Phase 227):**
`chiSq = (2ℓ)⁻¹∑_{j≠0}‖S_j‖²`, restating
`parseval_signed221169` (Phase 221DyadicCS) through the definition
of `chiSq221`. -/
theorem chiSqK227_eq_inv_two_mul_sum_ne227 {X ℓ : ℕ} (hℓp : ℓ.Prime)
    {k : ℤ} (hk : k ≠ 0) :
    chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) =
      (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ ^ 2 := by
  have hzpow : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k),
      (powResidueVal169 p ℓ k) ^ (2 * ℓ) = 1 :=
    fun p hp => (hzMk222 hℓp hk hp).2
  have hparse := parseval_signed221169 hℓp.pos hzpow
  have h2ℓne : (2 * (ℓ : ℝ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hℓp.pos.ne')
  unfold chiSq221
  rw [hparse, ← mul_assoc, inv_mul_cancel₀ h2ℓne, one_mul]

/-- **Character-sum bound gives a chi-square bound (Phase 227):**
if `‖S_j‖² ≤ R²` for every `j ≠ 0`, then `chiSq ≤ R²`.  This is the
exact endpoint of the ideal-counting/Hecke chain: a usable bound
`B` with `‖S_j‖ ≤ B` would give `chiSq ≤ B²`, and the target needs
`B² ≍ N_ℓ` per level on average, i.e. `B ≍ √N_ℓ` — square-root
cancellation, not the `O(X)`/`O(X/(log X)²)` bounds available from
Phase 90 counting or a qualitative Hecke PIT (header §5). -/
theorem chiSqK227_le_of_forall_norm227 {X ℓ : ℕ} (hℓp : ℓ.Prime)
    {k : ℤ} (hk : k ≠ 0) {R : ℝ}
    (hR : ∀ j ∈ (Finset.range (2 * ℓ)).erase 0,
      ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ ^ 2 ≤ R ^ 2) :
    chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) ≤ R ^ 2 := by
  have h2ℓne : (2 * (ℓ : ℝ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hℓp.pos.ne')
  have hcard : ((Finset.range (2 * ℓ)).erase 0).card ≤ 2 * ℓ := by
    calc ((Finset.range (2 * ℓ)).erase 0).card
        ≤ (Finset.range (2 * ℓ)).card :=
          Finset.card_le_card (Finset.erase_subset 0 _)
      _ = 2 * ℓ := Finset.card_range _
  have hsum : (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ ^ 2) ≤
      (2 * (ℓ : ℝ)) * R ^ 2 := by
    calc (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ ^ 2)
        ≤ ∑ _j ∈ (Finset.range (2 * ℓ)).erase 0, R ^ 2 :=
          Finset.sum_le_sum hR
      _ = (((Finset.range (2 * ℓ)).erase 0).card : ℝ) * R ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (ℓ : ℝ)) * R ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg R)
          have hcast : ((2 * ℓ : ℕ) : ℝ) = 2 * (ℓ : ℝ) := by
            push_cast; ring
          rw [← hcast]
          exact_mod_cast hcard
  rw [chiSqK227_eq_inv_two_mul_sum_ne227 hℓp hk]
  calc (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ ^ 2
      ≤ (2 * (ℓ : ℝ))⁻¹ * ((2 * (ℓ : ℝ)) * R ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = R ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ h2ℓne, one_mul]

/-- **Trivial character-sum bound (Phase 227):** `chiSq ≤ N²`, from
`‖S_j‖ ≤ N` (`norm_kummerCharSum169_le_card220`, Phase 220) in
`chiSqK227_le_of_forall_norm227`.  This is the best bound on the
`a = k` statistic obtainable from ideal counting/trivial bounds
alone; it is at the `X²` summed scale of Phase 226, not the target. -/
theorem chiSqK227_le_cardSq227 {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ}
    (hk : k ≠ 0) :
    chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) ≤
      (apCardK227 X ℓ k) ^ 2 := by
  have haE : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k), (k : ZMod p) ≠ 0 := by
    intro p hp
    obtain ⟨-, -, hpprime, hpE, -⟩ := mem_apFinset169.mp hp
    exact k_intCast_ne_zero_of_not_mem_Ek' hℓp hk hpprime hpE
  refine chiSqK227_le_of_forall_norm227 hℓp hk (R := apCardK227 X ℓ k) ?_
  intro j _
  have hle := norm_kummerCharSum169_le_card220 hℓp.pos haE j
  unfold apCardK227
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

end ProofGen.Erdos479
