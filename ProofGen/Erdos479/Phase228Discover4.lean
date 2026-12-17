module

public import ProofGen.Erdos479.Phase226KChiSq
public import ProofGen.Erdos479.Phase226FourPart
public import ProofGen.Erdos479.Phase227EqualValueK

/-!
# Erdős Problem 479: Phase 228 — discovery: the numerically-correct shape of the χ² target

## Question

Phase 225's master (`master_of_all_named225`) needs both repaired halves at
the dyadic scale,

```
∑_ℓ chiSq221^{(k)} ≤ C·X√X/(log X)⁶,   ∑_ℓ chiRepFour225 ≤ C·X√X/(log X)⁶,
```

and Phase 226 rewrote the `a = k` half, modulo the proved diagonal, as the
centered bound `EqualValueKHyp226`: `|∑_ℓ (OffEq_ℓ − Harm_ℓ)| ≤ C·X√X/(log X)⁶`.
This file asks: at what *smaller* scale is that centered statistic actually
expected to live, and can the named hypothesis be sharpened to that scale
while still implying the master?  Answer: yes — any intermediate scale
between the heuristic scale and the master scale works for sufficiency by
monotonicity, and the heuristic scale is `∑_ℓ N_ℓ`, trivially `O(X·log X)`.
We use the intermediate scale

```
scale228 X := (X : ℝ) * Real.log (X : ℝ)
```

which is proved here to satisfy `scale228 X ≤ X√X/(log X)⁶` eventually
(`scale228_le_master_eventually228`, from `(log X)⁷ ≤ √X` eventually,
Phase 172 `eventually_log_pow_le_sqrt172`, via Phase 227's
`mul_log_le_target227`).  The task's suggested `X^{6/5}` is another such
intermediate scale (`X·log X ≪ X^{6/5} ≪ X^{3/2}/(log X)⁶` eventually, by
`log X = o(X^ε)`); the `X·log X` scale is used because its domination of /
by the neighbouring scales is already in the tree with integer powers only.
Ratio check: master/scale228 `= √X/(log X)⁷ → ∞`, while the heuristic
`∑_ℓ N_ℓ ≍ X·loglog X/log X` (true AP density `N_ℓ ≍ X/(ℓ·log X)`, summed
over `ℓ ≤ √X·log X`) is `o(scale228)`.  So `scale228` sits strictly between
heuristic and master, with huge room on both sides.

## The sharpened named hypothesis (Tier A as an implication)

For `a = 4` the correct centering is the *repaired* `μ_ℓ` one: with
`N = N_ℓ^{(4)}`, `OffEq` the off-diagonal equal-pair count and
`HarmRep = N(N−1)/ℓ`, `centeredRepFour228 := OffEq − HarmRep`, and the exact
identity `chiRepFour225 = centeredRepFour228 + diagRepFour228`
(`chiRepFour225_eq_centeredRep_add_diagRep228`, §2 below; the `μ_{2ℓ}`
centering `OffEq − N(N−1)/(2ℓ)` would retain the `N²/(4ℓ)` floor of
Phase 225 §4 and is *not* small).  Define

```
WeakKummerHyp228 k : ∃ C > 0, ∃ X₀, ∀ X ≥ X₀,
  |∑_ℓ centeredEqK226 X ℓ k|      ≤ C · scale228 X  ∧
  |∑_ℓ centeredRepFour228 X ℓ k|  ≤ C · scale228 X.
```

**Theorem (`weakened_suffices228`, Tier A):**
`WeakKummerHyp228 k → KummerSignedRemainder220 k` (`k ≠ 0`), by
monotonicity: `scale228 ≤ master` eventually, the proved diagonal sums are
`O(X·log X) = O(scale228)`
(`sum_diagChiSq222_le`, `sum_apCardFour228_le228`), hence each conjunct gives
its Phase 225 half (`KChiSqOnly225_of_weak228`, `FourRepChiSq225_of_weak228`),
hence `SignedKummerInput225`, hence the master.  Note both conjuncts are
needed: a `k`-only weak hypothesis gives only `KChiSqOnly225`, never the
full signed remainder (Phase 225: the `a = 4` piece is uncontrolled by
`a = k` data).  Also `WeakKummerHyp228 → EqualValueKHyp226`
(`EqualValueKHyp226_of_weak228`): the sharpened hypothesis is *stronger*
(as a statement about the statistic) than Phase 226's, but *weaker* than
the exact-heuristic bound `O(X·loglog X/log X)`, and still sufficient.

Heuristic scale check (Tier B): under the i.i.d.-uniform model of Phase 227
§2, `E[centeredEqK] = 0`, `E[centeredRepFour] = 0`, and the typical size of
each per-level term is `O(N_ℓ)`; unconditionally
`∑_ℓ N_ℓ ≤ 8·X·log X = 8·scale228` for both families here
(`sum_apCardK228_le228` from Phase 227, `sum_apCardFour228_le228` new).
So `scale228` is exactly the trivial-`∑N_ℓ` scale: the sharpened hypothesis
asks for the centered sums at (a constant times) the scale at which
square-root-cancellation-free equidistribution (`chiSq_ℓ ≲ N_ℓ`,
Phase 227 `UniformEquidK227`) would put them.

## Exact numeric evidence ( Tier C: evidence only, labelling-sensitive )

Exact-`Fraction` census in the style of `research/phase224/computational/
truth_gate.py` (least primitive root labelling, quotient method, per-level
identities `off = offEq − harm`, `chiRep = centeredRep + diagRep` and, for
`a = 4`, support in the even `μ_{2ℓ}` classes asserted), summed over the
*literal full* `levelRange169 X`, `a = 6` representing `a = k`:

| X | `Σ centered_k` | `Σ (2ℓ)⁻¹centered_k` | `Σ centeredRep₄` | `Σ chiRep₄` | `ΣN_ℓ` |
|---:|---:|---:|---:|---:|---:|
| 100 | −5.112 | −0.877 | 17.78 | 39.15 | 27 |
| 1000 | 16.39 | 0.881 | 1012.8 | 1230.3 | 261 |
| 2000 | 80.82 | 10.13 | 3477.6 | 3906.2 | 508 |
| 5000 | 676.6 | 99.47 | 14711 | 15736 | 1204 |

Ratios `|value| / scale` for the candidates named in the task
(`scale228 = X·log X`, `X^{6/5}`, heuristic `X·loglog X/log X`, master
`X√X/(log X)⁶`; master `< 1` at all feasible `X`, so master ratios are
uninformative there — `Σcentered_k`/master `= 56 → 174 → 730` at
`X = 1000, 2000, 5000`):

| X | quantity | `/X·log X` | `/X^{6/5}` | `/X·loglogX/logX` |
|---:|---|---:|---:|---:|
| 1000 | `Σcentered_k` | 0.00237 | 0.00412 | 0.0586 |
| 1000 | `Σ(2ℓ)⁻¹centered_k` | 0.000128 | 0.000221 | 0.00315 |
| 1000 | `ΣcenteredRep₄` | 0.147 | 0.254 | 3.62 |
| 1000 | `ΣchiRep₄` | 0.178 | 0.309 | 4.40 |
| 2000 | `Σcentered_k` | 0.00532 | 0.00884 | 0.151 |
| 2000 | `ΣchiRep₄` | 0.257 | 0.427 | 7.32 |
| 5000 | `Σcentered_k` | 0.0159 | 0.0246 | 0.538 |
| 5000 | `ΣchiRep₄` | 0.370 | 0.573 | 12.51 |

Reading (evidence only):

* The `a = k` centered sum fits even the heuristic `X·loglog X/log X` at
  feasible `X` (ratio `< 1`, rising to `0.54` at `X = 5000`), and is far
  below `scale228` and `X^{6/5}`.  It already exceeds `√X` (`X/√X`):
  ratios `0.52, 1.81, 9.57` at `X = 1000, 2000, 5000` — `√X` is too small.
* The `(2ℓ)⁻¹`-weighted variant (computed above as requested) is smaller
  still, but it is **not** the Phase 226 statistic and a bound on it would
  not imply `KChiSqOnly225`; `WeakKummerHyp228` correctly uses the
  unweighted centered sums.  `weightedCenteredK228` /
  `weightedCenteredRepFour228` (§2) record the variant.
* The `a = 4` repaired sums **exceed** the heuristic `X·loglog X/log X`
  already at `X = 1000` under least-root labelling, driven by `ℓ = 3`:
  `chiRep₄,₃ ≈ 0.10·N₃²` with a stable coefficient (`658.7` at `N₃ = 80`,
  `X = 1000`; `9422` at `X = 5000`).  If that least-root bias persists,
  `ΣchiRep₄ ≍ X²/(log X)²` eventually exceeds `scale228`, `X^{6/5}` and
  even the master scale — i.e. least-root numerics do **not** support
  asymptotic plausibility for the `a = 4` conjunct; the i.i.d./canonical
  model (`E[chiRep₄] = ∑diagRep ≲ ∑N_ℓ`) does.  This is the labelling
  sensitivity of Phase 220 (an admissible spec labelling — always `ω` off
  the residue class at `ℓ = 3` — has `chiRep ≥ N²/6`, violating every such
  scale) and Phase 227 §4–§5: `powResidueVal169` is `Classical.choose` of
  *some* generator, and no in-tree theorem controls its distribution.
  `WeakKummerHyp228` is therefore a statement about Lean's specific
  (opaque) labelling: sufficient for the master (proved), at/below
  `scale228` in the exact census at `X ≤ 5000` (evidence), and plausibly
  true exactly under the equidistribution the canonical-symbol programme
  (cubic reciprocity over `ℚ(ω)`, Phase 220) would supply.  No asymptotic
  plausibility is claimed from the least-root numbers alone.

## Tier summary

* Tier A: `scale228 ≤ master` eventually; the repaired centering identity;
  `∑N_ℓ ≤ 8·scale228` for both families; `WeakKummerHyp228` (open/named)
  `→ EqualValueKHyp226`, `→ KChiSqOnly225`, `→ FourRepChiSq225`,
  `→ SignedKummerInput225`, `→ KummerSignedRemainder220`
  (`weakened_suffices228`).
* Tier C (evidence): the exact census above.  Labelling-sensitive; not a
  proof of `WeakKummerHyp228` in any asymptotic sense.
* Open: `WeakKummerHyp228`, `EqualValueKHyp226`, `KChiSqOnly225`,
  `FourRepChiSq225` and Erdős 479.  No infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology ComplexConjugate

/-! ## 1. The intermediate scale `X·log X` and its domination by the master scale -/

/-- **Intermediate scale (Phase 228):** `scale228 X = X·log X`.  It lies
between the heuristic scale `∑_ℓ N_ℓ ≍ X·loglog X/log X` (Phase 227 §2;
trivially `≤ 8·scale228` here, §3) and the Phase 225 master scale
`X√X/(log X)⁶` (`scale228_le_master_eventually228` below).  The task's
suggested `X^{6/5}` is another intermediate scale; `X·log X` is used
because the comparison with the master scale is already in the tree
(Phase 172 + Phase 227) with integer log powers only. -/
noncomputable def scale228 (X : ℕ) : ℝ :=
  (X : ℝ) * Real.log (X : ℝ)

/-- **Domination by the master scale (Phase 228, Tier A):**
`scale228 X = X·log X ≤ X√X/(log X)⁶` eventually.  From
`(log X)⁷ ≤ √X` eventually and `1 ≤ log X`
(`eventually_log_pow_le_sqrt172` at `n = 7`, dressed as Phase 227's
`mul_log_le_target227`).  Hence *any* bound at the `scale228` scale implies
the same bound at the master scale eventually — this monotonicity is the
whole sufficiency mechanism of `weakened_suffices228`. -/
theorem scale228_le_master_eventually228 :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, scale228 X ≤
      (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
  obtain ⟨X₂, hX₂⟩ := eventually_log_pow_le_sqrt172 (n := 7) (by norm_num)
    (ε' := 1) (by norm_num)
  refine ⟨X₂, fun X hX => ?_⟩
  obtain ⟨hlog1, h7⟩ := hX₂ X hX
  have h7' : (Real.log (X : ℝ)) ^ 7 ≤ Real.sqrt (X : ℝ) := by simpa using h7
  unfold scale228
  exact mul_log_le_target227 hlog1 h7'

/-! ## 2. The repaired `μ_ℓ` centering at `a = 4`, and the weighted variant -/

/-- **AP count at `a = 4` (Phase 228):** `N_ℓ` on the `E4'` finset. -/
noncomputable def apCardFour228 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)

/-- **Off-diagonal equal pairs at `a = 4` (Phase 228):** `OffEq_ℓ` on
`E4'`, mirroring Phase 226's `offEqK226` at `a = k`. -/
noncomputable def offEqFour228D4 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (offDiagPairs221 X ℓ (4 : ℤ) (E4' ℓ k) : ℝ)

/-- **Repaired harmonic term at `a = 4` (Phase 228):** `N(N−1)/ℓ` — the
`μ_ℓ` mean (denominator `ℓ`, not `2ℓ`, because the values lie in `μ_ℓ`). -/
noncomputable def harmRepFour228 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  apCardFour228 X ℓ k * (apCardFour228 X ℓ k - 1) / (ℓ : ℝ)

/-- **Repaired diagonal at `a = 4` (Phase 228):** `((ℓ−1)/ℓ)·N`, the
`μ_ℓ` analogue of Phase 222's `diagChiSq222`.  Under the i.i.d. model
`E[chiRepFour225] = diagRepFour228` (Phase 227 §2, `μ_ℓ` form). -/
noncomputable def diagRepFour228 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ((ℓ : ℝ) - 1) / (ℓ : ℝ) * apCardFour228 X ℓ k

/-- **Repaired centered statistic at `a = 4` (Phase 228):**
`centeredRepFour228 = OffEq − N(N−1)/ℓ`.  This is the `μ_ℓ`-centered
analogue of Phase 226's `centeredEqK226 = OffEq − N(N−1)/(2ℓ)` at
`a = k`; the unrepaired `μ_{2ℓ}` centering at `a = 4` retains the
`N²/(4ℓ)` structural floor (Phase 225) and is not small. -/
noncomputable def centeredRepFour228 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  offEqFour228D4 X ℓ k - harmRepFour228 X ℓ k

/-- **`(2ℓ)⁻¹`-weighted centered statistic at `a = k` (Phase 228; numeric
variant only):** `(2ℓ)⁻¹·centeredEqK226`.  Computed in the header census;
it is *not* the Phase 226 statistic and yields no sufficiency theorem. -/
noncomputable def weightedCenteredK228 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (2 * (ℓ : ℝ))⁻¹ * centeredEqK226 X ℓ k

/-- **`(2ℓ)⁻¹`-weighted repaired centered statistic at `a = 4`
(Phase 228; numeric variant only).** -/
noncomputable def weightedCenteredRepFour228 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (2 * (ℓ : ℝ))⁻¹ * centeredRepFour228 X ℓ k

/-- The repaired diagonal is at most the AP count, for `ℓ ≥ 1`
(factor `(ℓ−1)/ℓ ≤ 1`). -/
theorem diagRepFour228_le_apCard228 {X ℓ : ℕ} (hℓ : 0 < ℓ) (k : ℤ) :
    diagRepFour228 X ℓ k ≤ apCardFour228 X ℓ k := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hfac : ((ℓ : ℝ) - 1) / (ℓ : ℝ) ≤ 1 := by
    rw [div_le_one hℓR]
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hNnn : (0 : ℝ) ≤ apCardFour228 X ℓ k := by
    unfold apCardFour228
    exact Nat.cast_nonneg _
  unfold diagRepFour228
  calc ((ℓ : ℝ) - 1) / (ℓ : ℝ) * apCardFour228 X ℓ k
      ≤ 1 * apCardFour228 X ℓ k :=
        mul_le_mul_of_nonneg_right hfac hNnn
    _ = apCardFour228 X ℓ k := one_mul _

/-- **Bridge at `a = 4` (Phase 228):** Phase 221 DyadicCS's class-count
statistic equals Phase 221 MediumL's Parseval statistic
`chiSq221ML` on `E4'`, mirroring Phase 226's
`chiSq221_eq_chiSq221ML_k226` at `a = k`. -/
theorem chiSq221_eq_chiSq221ML_four228 {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) :
    chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) =
      chiSq221ML X ℓ (4 : ℤ) (E4' ℓ k) := by
  have hz : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k),
      (powResidueVal169 p ℓ (4 : ℤ)) ^ (2 * ℓ) = 1 :=
    fun p hp => powResidueVal169_pow_four221 hℓp hp
  have h := parseval_signed221 hℓp.pos hz
  simp only [kummerCharSumZ220_powResidueVal169] at h
  have h2ℓne : (2 * (ℓ : ℝ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hℓp.pos.ne')
  unfold chiSq221 chiSq221ML
  rw [h, ← mul_assoc, inv_mul_cancel₀ h2ℓne, one_mul]

/-- **Exact repaired decomposition at `a = 4` (Phase 228, Tier A):**
`chiRepFour225 = centeredRepFour228 + diagRepFour228` at prime levels.
Proof: Phase 225's split `chiSq221^{(4)} = chiRep + N²/(2ℓ)`
(`chiSq221_four_eq_rep_add225`) against the all-pairs form
`chiSq221^{(4)} = EP − N²/(2ℓ)` (bridge above + `chiSq_eq221`), with
`EP = N + OffEq` (`equalPairs221_eq`); then
`centeredRep + diagRep = OffEq − N(N−1)/ℓ + N(ℓ−1)/ℓ = OffEq + N − N²/ℓ`. -/
theorem chiRepFour225_eq_centeredRep_add_diagRep228 {X ℓ : ℕ}
    (hℓp : ℓ.Prime) (k : ℤ) :
    chiRepFour225 X ℓ k =
      centeredRepFour228 X ℓ k + diagRepFour228 X ℓ k := by
  have hℓpos : 0 < ℓ := hℓp.pos
  have hLne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓpos.ne'
  have hsplit := chiSq221_four_eq_rep_add225 hℓp k X
  have hz : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k),
      ‖powResidueVal169 p ℓ (4 : ℤ)‖ = 1 ∧
        (powResidueVal169 p ℓ (4 : ℤ)) ^ (2 * ℓ) = 1 :=
    fun p hp => ⟨Complex.norm_eq_one_of_pow_eq_one
      (powResidueVal169_pow_four221 hℓp hp) (by omega),
      powResidueVal169_pow_four221 hℓp hp⟩
  have hEP := chiSq_eq221 (a := (4 : ℤ)) (E := E4' ℓ k) hℓpos hz
  rw [chiSq221_eq_chiSq221ML_four228 hℓp k, hEP] at hsplit
  have hEPeq : ((equalPairs221 X ℓ (4 : ℤ) (E4' ℓ k) : ℕ) : ℝ) =
      apCardFour228 X ℓ k + offEqFour228D4 X ℓ k := by
    unfold apCardFour228 offEqFour228D4
    exact_mod_cast equalPairs221_eq (X := X) (ℓ := ℓ) (a := (4 : ℤ))
      (E := E4' ℓ k)
  rw [hEPeq] at hsplit
  unfold centeredRepFour228 harmRepFour228 diagRepFour228 offEqFour228D4
    apCardFour228
  unfold offEqFour228D4 apCardFour228 at hsplit
  field_simp at hsplit ⊢
  linarith [hsplit]

/-- **Summed repaired decomposition (Phase 228):**
`∑_ℓ chiRepFour225 = ∑_ℓ centeredRepFour228 + ∑_ℓ diagRepFour228`
over `levelRange169 X`. -/
theorem sum_chiRepFour225_eq_centeredRep_add_diagRep228 (X : ℕ) (k : ℤ) :
    (∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) =
      (∑ ℓ ∈ levelRange169 X, centeredRepFour228 X ℓ k) +
        ∑ ℓ ∈ levelRange169 X, diagRepFour228 X ℓ k := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  exact chiRepFour225_eq_centeredRep_add_diagRep228
    (mem_levelRange169.mp hℓ).2.2.1 k

/-! ## 3. The heuristic scale: `∑_ℓ N_ℓ ≤ 8·scale228` for both families -/

/-- **Summed AP count at `a = k` (Phase 228, from Phase 227):**
`∑_ℓ N_ℓ^{(k)} ≤ 8·X·log X = 8·scale228 X` for `X ≥ 16`
(`sum_apCardK227_le227`). -/
theorem sum_apCardK228_le228 {X : ℕ} (hX16 : 16 ≤ X) (k : ℤ) :
    (∑ ℓ ∈ levelRange169 X, apCardK227 X ℓ k) ≤ 8 * scale228 X := by
  have heq : (8 : ℝ) * scale228 X = 8 * (X : ℝ) * Real.log (X : ℝ) := by
    unfold scale228
    ring
  rw [heq]
  exact sum_apCardK227_le227 hX16 k

/-- **Summed AP count at `a = 4` (Phase 228):**
`∑_ℓ N_ℓ^{(4)} ≤ 8·scale228 X` for `X ≥ 16`, mirroring Phase 227's
`sum_apCardK227_le227`: per level `N_ℓ ≤ 2·diagChiSq222_ℓ` (factor
`(2ℓ−1)/(2ℓ) ≥ 1/2`), and `∑ diag ≤ 4·X·log X`
(`sum_diagChiSq222_le`).  Together with the `a = k` version this pins the
heuristic `∑N_ℓ` scale at `scale228` for both families. -/
theorem sum_apCardFour228_le228 {X : ℕ} (hX16 : 16 ≤ X) (k : ℤ) :
    (∑ ℓ ∈ levelRange169 X, apCardFour228 X ℓ k) ≤ 8 * scale228 X := by
  have heq8 : (8 : ℝ) * scale228 X = 8 * (X : ℝ) * Real.log (X : ℝ) := by
    unfold scale228
    ring
  rw [heq8]
  have hterm : ∀ ℓ ∈ levelRange169 X,
      apCardFour228 X ℓ k ≤ 2 * diagChiSq222 X ℓ (E4' ℓ k) := by
    intro ℓ hℓ
    have hℓ0 : 0 < ℓ := by
      have := (mem_levelRange169.mp hℓ).1
      omega
    have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ0
    have hfac : (1 : ℝ) / 2 ≤ (2 * (ℓ : ℝ) - 1) / (2 * (ℓ : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (ℓ : ℝ))]
      linarith
    have hNnn : (0 : ℝ) ≤ apCardFour228 X ℓ k := by
      unfold apCardFour228
      exact Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hfac hNnn
    unfold diagChiSq222 apCardFour228 at *
    linarith
  calc (∑ ℓ ∈ levelRange169 X, apCardFour228 X ℓ k)
      ≤ ∑ ℓ ∈ levelRange169 X, 2 * diagChiSq222 X ℓ (E4' ℓ k) :=
        Finset.sum_le_sum hterm
    _ = 2 * ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (E4' ℓ k) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (4 * (X : ℝ) * Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (sum_diagChiSq222_le hX16 (fun ℓ => E4' ℓ k)) (by norm_num)
    _ = 8 * (X : ℝ) * Real.log (X : ℝ) := by ring

/-! ## 4. The weakened (sharpened) named hypothesis and its sufficiency -/

/-- **Weakened Kummer hypothesis at the `X·log X` scale (Phase 228;
open/named):** both centered sums are `O(X·log X)` eventually — the
`a = k` conjunct is Phase 226's `centeredEqK226`, the `a = 4` conjunct is
the repaired `μ_ℓ` centering `centeredRepFour228`.  This is *stronger*
than `EqualValueKHyp226` (smaller right-hand scale) and *weaker* than the
exact-heuristic bound `O(X·loglog X/log X)`; `scale228` is an intermediate
scale at which this file proves sufficiency for the master.  See the
header for the exact-census evidence and its labelling caveat —
`WeakKummerHyp228` is **not** proved, and is a statement about Lean's
specific `powResidueVal169` labelling. -/
def WeakKummerHyp228 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    |∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k| ≤ C * scale228 X ∧
    |∑ ℓ ∈ levelRange169 X, centeredRepFour228 X ℓ k| ≤ C * scale228 X

/-- **`WeakKummerHyp228 → EqualValueKHyp226` (Phase 228):** monotonicity
of the scales (`scale228 ≤ master` eventually).  So the sharpened
hypothesis implies Phase 226's centered hypothesis with the same constant. -/
theorem EqualValueKHyp226_of_weak228 {k : ℤ} (h : WeakKummerHyp228 k) :
    EqualValueKHyp226 k := by
  obtain ⟨C, hC, X₀, hw⟩ := h
  obtain ⟨X₂, hX₂⟩ := scale228_le_master_eventually228
  refine ⟨C, hC, max X₀ X₂, fun X hX => ?_⟩
  have h1 := (hw X ((le_max_left X₀ X₂).trans hX)).1
  have h2 := hX₂ X ((le_max_right X₀ X₂).trans hX)
  calc |∑ ℓ ∈ levelRange169 X, centeredEqK226 X ℓ k|
      ≤ C * scale228 X := h1
    _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
        have h := mul_le_mul_of_nonneg_left h2 hC.le
        have heq : C * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) =
            C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by ring
        rwa [heq] at h

/-- **`WeakKummerHyp228 → KChiSqOnly225` (Phase 228, Tier A as an
implication):** `∑chiSq_k = ∑centered + ∑diag` (Phase 226), the centered
sum is `≤ C·scale228 ≤ C·master`, and the diagonal is
`≤ 4·X·log X = 4·scale228 ≤ 4·master` for `X ≥ 16`
(`sum_diagChiSq222_le`).  Final constant `C + 4`. -/
theorem KChiSqOnly225_of_weak228 {k : ℤ} (hk : k ≠ 0)
    (h : WeakKummerHyp228 k) : KChiSqOnly225 k := by
  obtain ⟨C, hC, X₀, hw⟩ := h
  obtain ⟨X₂, hX₂⟩ := scale228_le_master_eventually228
  refine ⟨C + 4, by linarith, max (max X₀ X₂) 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ X₂).trans ((le_max_left _ _).trans hX)
  have hX₂X : X₂ ≤ X := (le_max_right X₀ X₂).trans ((le_max_left _ _).trans hX)
  have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
  have hcent := (hw X hX₀).1
  have hscale := hX₂ X hX₂X
  have hdiag := sum_diagChiSq222_le hX16 (fun ℓ => Ek' ℓ k)
  have hdiag4 : (∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k)) ≤
      4 * scale228 X := by
    have heq : (4 : ℝ) * scale228 X = 4 * (X : ℝ) * Real.log (X : ℝ) := by
      unfold scale228
      ring
    rw [heq]
    exact hdiag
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

/-- **`WeakKummerHyp228 → FourRepChiSq225` (Phase 228, Tier A as an
implication):** `∑chiRep = ∑centeredRep + ∑diagRep` (§2), the centered sum
is `≤ C·scale228 ≤ C·master`, and `∑diagRep ≤ ∑N_ℓ^{(4)} ≤ 8·scale228
≤ 8·master` (`diagRepFour228_le_apCard228`, `sum_apCardFour228_le228`).
Final constant `C + 8`.  No `k ≠ 0` needed: the repaired identity and the
bounds are unconditional in `k`. -/
theorem FourRepChiSq225_of_weak228 {k : ℤ} (h : WeakKummerHyp228 k) :
    FourRepChiSq225 k := by
  obtain ⟨C, hC, X₀, hw⟩ := h
  obtain ⟨X₂, hX₂⟩ := scale228_le_master_eventually228
  refine ⟨C + 8, by linarith, max (max X₀ X₂) 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ X₂).trans ((le_max_left _ _).trans hX)
  have hX₂X : X₂ ≤ X := (le_max_right X₀ X₂).trans ((le_max_left _ _).trans hX)
  have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
  have hcent := (hw X hX₀).2
  have hscale := hX₂ X hX₂X
  have hdiagRep : (∑ ℓ ∈ levelRange169 X, diagRepFour228 X ℓ k) ≤
      ∑ ℓ ∈ levelRange169 X, apCardFour228 X ℓ k :=
    Finset.sum_le_sum fun ℓ hℓ =>
      diagRepFour228_le_apCard228 (by
        have := (mem_levelRange169.mp hℓ).1
        omega) k
  have hN := sum_apCardFour228_le228 hX16 k
  have hsum := sum_chiRepFour225_eq_centeredRep_add_diagRep228 X k
  have hring : (C + 8) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 =
      C * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) +
        8 * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := by ring
  rw [hring, hsum]
  calc (∑ ℓ ∈ levelRange169 X, centeredRepFour228 X ℓ k) +
        ∑ ℓ ∈ levelRange169 X, diagRepFour228 X ℓ k
      ≤ C * scale228 X + 8 * scale228 X :=
        add_le_add ((le_abs_self _).trans hcent) (hdiagRep.trans hN)
    _ ≤ C * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) +
          8 * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) :=
        add_le_add (mul_le_mul_of_nonneg_left hscale hC.le)
          (mul_le_mul_of_nonneg_left hscale (by norm_num))

/-- **`WeakKummerHyp228 → SignedKummerInput225` (Phase 228):** assemble
the two halves by Phase 225's `signedKummerInput225_of_halves225`. -/
theorem SignedKummerInput225_of_weak228 {k : ℤ} (hk : k ≠ 0)
    (h : WeakKummerHyp228 k) : SignedKummerInput225 k :=
  signedKummerInput225_of_halves225 (FourRepChiSq225_of_weak228 h)
    (KChiSqOnly225_of_weak228 hk h)

/-- **Main sufficiency theorem (Phase 228, Tier A as an implication):**
the sharpened hypothesis at the intermediate `X·log X` scale still implies
the signed remainder, `WeakKummerHyp228 k → KummerSignedRemainder220 k`
(`k ≠ 0`), through Phase 225's master theorem.  Both conjuncts of
`WeakKummerHyp228` are used: the `a = k` centered sum controls the `k`
piece and the repaired `a = 4` centered sum controls the `4` piece. -/
theorem weakened_suffices228 {k : ℤ} (hk : k ≠ 0)
    (h : WeakKummerHyp228 k) : KummerSignedRemainder220 k :=
  master_of_all_named225 hk (SignedKummerInput225_of_weak228 hk h)

/-- **Master form (Phase 228):** alias of `weakened_suffices228` in the
`master_of_*` naming convention of Phase 225. -/
theorem master_of_weak228 {k : ℤ} (hk : k ≠ 0)
    (h : WeakKummerHyp228 k) : KummerSignedRemainder220 k :=
  weakened_suffices228 hk h

end ProofGen.Erdos479
