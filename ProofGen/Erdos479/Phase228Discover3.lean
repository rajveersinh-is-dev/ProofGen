module

public import ProofGen.Erdos479.Phase226FourPart
public import ProofGen.Erdos479.Phase226KChiSq

/-!
# Erdős Problem 479: Phase 228 — exact cancellation of the `a = 4` χ² principal term

## The question (discovery)

Phase 225 repaired the `a = 4` statistic by deleting the principal exponent
`j = ℓ` (`S_ℓ^{(4)} = N`): `chiRepFour225 = ∑_{v∈μ_ℓ}(N_v − N/ℓ)²`
(`chiSqFourRepaired225_eq_muL225`, `chiRepFour225_eq_fourMuL226`).
Phase 226 proved the `μ_ℓ` Parseval identity
`∑_{v∈μ_ℓ}(N_v − N/ℓ)² = ℓ⁻¹∑_{0<j<ℓ}‖S_j^{(4)}‖²`
(`parseval_muL226`) and, at `ℓ = 3`,
`chiRep = (3/2)(N₁ − N/3)² + D²/2` (`chiRepFour225_three_eq_adev_diff226`),
`D = N_ω − N_{ω²}`.  Phase 225 EqualPair proved the *uncentered* principal
`cubePrincipal225 = N₁² + M²/2 ~ X²/(12(log X)²)`
(`tendsto_cubePrincipal_scaled225`), with `EP₃ = principal + D²/2`.

This file proves the exact identity chain that removes the principal term
**inside each level**, for general prime `ℓ` and canonically at `ℓ = 3`:

```
chiRepFour225 = ∑_{v∈μ_ℓ} N_v² − N²/ℓ                 (Cauchy defect, ≥ 0)
              = EP_ℓ − N²/ℓ = OffEq_ℓ − (N²/ℓ − N)     (centred pairs)
              = ℓ⁻¹ ∑_{0<j<ℓ} ‖S_j^{(4)}‖².            (Parseval)
```

## Correction to the sketched `(1/2)(OffEq − N(N−1)/(2ℓ))` form

There is no factor `1/2` in the `μ_ℓ` centred object.  The exact centred
forms are `EP_ℓ − N²/ℓ` (all pairs) and `OffEq_ℓ − (N²/ℓ − N)` (off-diagonal),
both equal to `chiRepFour225` (§2).  The term `Harm_{2ℓ} = N(N−1)/(2ℓ)`
(`harm222`) belongs to the *old* `μ_{2ℓ}` statistic: for `a = 4`,
`OffEq − Harm_{2ℓ} = chiRep + N²/(2ℓ) − diagChiSq222`
(`offEq_sub_harm222_four_eq228`), i.e. it differs from the repaired defect
by exactly the deleted principal floor `N²/(2ℓ)` minus the diagonal.  The
factor `2ℓ` sits in the old Parseval identity `twoMul_offDiagPairs223`, not
in front of the centred count.

## What the master actually bounds (analysis, §5)

`master_of_named225` (Phase225SignedAssembly) assumes
`KChiSqOnly225 k` (`∑_ℓ chiSq221^{(k)} ≤ C·X√X/(log X)⁶`) and
`FourPartHyp225 k` (`∑_ℓ chiRepFour225 ≤ C·X√X/(log X)⁶`) and concludes
`KummerSignedRemainder220 k` by Cauchy–Schwarz in `j` and in `ℓ`.  It
bounds the *signed* sums `∑_ℓ |N₁(ℓ) − N_ℓ/ℓ|` (the `a = 4` piece
`FourSignedRemainder221SC`) through `√chiRep`; it never bounds `EP_ℓ` or
`cubePrincipal225` themselves.  So the `X^{3/2}/(log X)⁶` target for the
summed `a = 4` piece is real, and the principal bulk `~N_ℓ²/ℓ` per level
(`~X²/(12(log X)²)` at `ℓ = 3`, proved) must cancel *within* the level
against `N_ℓ²/ℓ` — which is exactly the Cauchy-defect identity above.
There is no cross-level cancellation to exploit: the defect is a sum of
squares per level, hence nonnegative termwise.

Scale arithmetic (Tier A identity, §5): `X²/(log X)²` is
`√X·(log X)⁴` times the target `X√X/(log X)⁶`
(`xSq_logSq_gap228`, cf. `heuristic_Xsq_logsq_gap226`).  Hence:

* **Real part at `ℓ = 3` — proved only qualitatively (Tier B).**
  `principal − N²/3 = (3/2)(N₁ − N/3)²` exactly
  (`cubePrincipal_sub_cardSq228`), and both terms on the left are
  `~ X²/(12(log X)²)` (Phase 225 principal; §4 `N²/3` from
  `tendsto_apFinset169_three170`).  Their difference is therefore
  `o(X²/(log X)²)` (`tendsto_principal_sub_cardSq228`,
  `tendsto_adevSq_scaled228`): `(N₁ − N/3)² = o(X²/(log X)²)`, i.e.
  `N₁ − N/3 = o(X/log X)`.  This is **weaker** than the master scale by
  the gap factor `√X·(log X)⁴`: closing `FourPartHyp225` needs
  `(N₁ − N/3)² = O(X√X/(log X)⁶)` (the named
  `CubicAdevFourScale226`), a rate no fixed-field PIT statement in the
  tree provides.
* **Imaginary part at `ℓ = 3` — open at every scale.**
  `chiRep₃ = (principal − N²/3) + D²/2` (`chiRepThree_eq_principal228`),
  `D = (2/√3)·Im S₁`.  No bound on `D` (relative `ω` vs `ω²`
  equidistribution over `ℚ(ω)`) is proved in the tree; `FourPartHyp225`
  would imply `D² = O(X√X/(log X)⁶)` at `ℓ = 3`
  (`CubicDiffFourScale226`, Phase 226), and conversely both components
  at that scale give the single-level bound
  (`cubicChiThree226_iff226`).

The truth-gate growth `~X²/(log X)²` for the old `a = 4` statistic is the
principal floor `N²/(2ℓ)` (`chiSq221_four_eq_rep_add225`), not the repaired
defect: subtracting `N²/ℓ` (not `N²/(2ℓ)`) from `EP_ℓ` removes it exactly.

## Tier summary

* Tier A (exact identities, unconditional): Cauchy-defect expansion and
  `N²/ℓ ≤ ∑N_v²` (§1–2); `EP_ℓ = ∑N_v²`, centred all-pairs and
  off-diagonal forms, old `μ_{2ℓ}` form and `Harm222` relation (§2);
  `μ_ℓ` Parseval restated for the canonical family, per-exponent bound
  `‖S_j‖² ≤ ℓ·chiRep`, `(N₁ − N/ℓ)² ≤ chiRep`, equidistribution `iff`
  `chiRep = 0` (§3); summed defect identity, centred-pairs hypothesis
  `iff FourPartHyp225`, master wrapper (§5); `ℓ = 3` principal identity
  `principal − N²/3 = (3/2)(N₁ − N/3)²`, chain
  `chiRep₃ = (principal − N²/3) + D²/2`, `Re S₁` form, component bounds
  (§4); scale-gap arithmetic (§5).
* Tier B (density from tree PIT): `N²/3 ~ X²/(12(log X)²)` at `ℓ = 3` and
  `principal − N²/3 = o(X²/(log X)²)`, `(N₁ − N/3)² = o(X²/(log X)²)` (§4).
* Open/named: `FourCenteredPairsHyp228` (= `FourPartHyp225`, §5),
  `CubicAdevFourScale226`, `CubicDiffFourScale226`, `KChiSqOnly225`.
  Erdős 479 remains open; no infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## 1. Generic Cauchy defect: centred squares are `∑f² − N²/m` -/

/-- **Centred-square expansion (Phase 228, generic):** if `s` has
`(s.card : ℝ) = m ≠ 0` and `∑_{v∈s} f v = N`, then
`∑_{v∈s}(f v − N/m)² = (∑_{v∈s}(f v)²) − N²/m`.  This is the algebraic
identity behind `chiRepFour225 = ∑N_v² − N²/ℓ` (§2): the centred sum is
exactly the Cauchy–Schwarz defect of the class counts. -/
theorem sum_sq_sub_mean228 {α : Type*} (s : Finset α) (f : α → ℝ) {m N : ℝ}
    (hm : m ≠ 0) (hcard : (s.card : ℝ) = m) (hsum : (∑ v ∈ s, f v) = N) :
    (∑ v ∈ s, (f v - N / m) ^ 2) =
      (∑ v ∈ s, (f v) ^ 2) - N ^ 2 / m := by
  have hexp : ∀ v : α, (f v - N / m) ^ 2 =
      (f v) ^ 2 - 2 * (N / m) * f v + (N / m) ^ 2 := fun v => by ring
  rw [Finset.sum_congr rfl (fun v _ => hexp v), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
    nsmul_eq_mul, hcard]
  field_simp
  ring

/-- **Cauchy lower bound (Phase 228, generic):** `N²/m ≤ ∑_{v∈s}(f v)²`
under the hypotheses of `sum_sq_sub_mean228` — the centred sum is
nonnegative, so `∑f²` exceeds the uniform value `N²/m`, with the excess
exactly the centred sum. -/
theorem sq_div_le_sum_sq228 {α : Type*} (s : Finset α) (f : α → ℝ) {m N : ℝ}
    (hm : m ≠ 0) (hcard : (s.card : ℝ) = m) (hsum : (∑ v ∈ s, f v) = N) :
    N ^ 2 / m ≤ ∑ v ∈ s, (f v) ^ 2 := by
  have hid := sum_sq_sub_mean228 s f hm hcard hsum
  have hnn : (0 : ℝ) ≤ ∑ v ∈ s, (f v - N / m) ^ 2 :=
    Finset.sum_nonneg fun _v _ => sq_nonneg _
  linarith [hid, hnn]

/-- **Vanishing of the defect (Phase 228, generic):** the centred sum is
`0` iff every `f v` equals the mean `N/m` (equidistribution). -/
theorem sum_sq_sub_mean_eq_zero_iff228 {α : Type*} (s : Finset α) (f : α → ℝ)
    {m N : ℝ} :
    (∑ v ∈ s, (f v - N / m) ^ 2) = 0 ↔ ∀ v ∈ s, f v = N / m := by
  constructor
  · intro h v hv
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (s := s) (f := fun v => (f v - N / m) ^ 2)
      (fun v _ => sq_nonneg (f v - N / m))).mp h v hv
    have : f v - N / m = 0 := by
      exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hterm
    linarith
  · intro h
    apply Finset.sum_eq_zero
    intro v hv
    rw [h v hv, sub_self]
    simp

/-! ## 2. The centred equal-pair chain at general prime `ℓ` (`a = 4`) -/

/-- **All equal pairs at `a = 4` (Phase 228):** `EP_ℓ` as a real. -/
noncomputable def eqPairsFour228 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (equalPairs221 X ℓ (4 : ℤ) (E4' ℓ k) : ℝ)

/-- **Off-diagonal equal pairs at `a = 4` (Phase 228):** `OffEq_ℓ` as a real. -/
noncomputable def offEqFour228 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (offDiagPairs221 X ℓ (4 : ℤ) (E4' ℓ k) : ℝ)

/-- **The `μ_ℓ` mean of the off-diagonal count (Phase 228):**
`N²/ℓ − N`, i.e. `EP`'s uniform value `N²/ℓ` minus the diagonal `N`.
This (not `N(N−1)/(2ℓ)`) is the harmonic term for the `μ_ℓ` centred
off-diagonal form. -/
noncomputable def harmMuLFour228 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 / (ℓ : ℝ) -
    ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ)

/-- **Centred off-diagonal equal pairs at `a = 4` (Phase 228):**
`OffEq_ℓ − (N²/ℓ − N)`.  Proved below to equal `chiRepFour225`. -/
noncomputable def centeredOffFour228 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  offEqFour228 X ℓ k - harmMuLFour228 X ℓ k

/-- The canonical `a = 4` class counts over `μ_ℓ` sum to `N`
(Phase 228; `sum_residueCount_muL225` at `powResidueVal169`). -/
theorem sum_residueCount_four228 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) (X : ℕ) :
    (∑ v ∈ rootsOfUnityFinset221 ℓ,
        residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v) =
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) :=
  sum_residueCount_muL225 hℓp.pos
    (fun _p hp => powResidueVal169_pow_four221 hℓp hp)
    (fun _p hp => powResidueVal169_four_pow_ell223 hℓp hp)

/-- **Cauchy defect form (Phase 228):**
`fourMuLChiSq226 = (∑_{v∈μ_ℓ} N_v²) − N²/ℓ` at prime `ℓ` — the `μ_ℓ`
centred sum is the excess of `∑N_v²` over its uniform (Cauchy) minimum. -/
theorem fourMuLChiSq226_eq_sum_sq_sub228 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ)
    (X : ℕ) :
    fourMuLChiSq226 X ℓ k =
      (∑ v ∈ rootsOfUnityFinset221 ℓ,
          (residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v) ^ 2) -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 / (ℓ : ℝ) := by
  have hcard : ((rootsOfUnityFinset221 ℓ).card : ℝ) = (ℓ : ℝ) := by
    rw [card_rootsOfUnityFinset221 hℓp.pos.ne']
  unfold fourMuLChiSq226 chiSqMuL226
  exact sum_sq_sub_mean228 _ _ (Nat.cast_ne_zero.mpr hℓp.pos.ne') hcard
    (sum_residueCount_four228 hℓp k X)

/-- **Cauchy lower bound for the class counts (Phase 228):**
`N²/ℓ ≤ ∑_{v∈μ_ℓ} N_v²` at prime `ℓ`, for `a = 4`. -/
theorem sq_card_div_le_sum_sq_four228 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ)
    (X : ℕ) :
    ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 / (ℓ : ℝ) ≤
      ∑ v ∈ rootsOfUnityFinset221 ℓ,
        (residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v) ^ 2 := by
  have hcard : ((rootsOfUnityFinset221 ℓ).card : ℝ) = (ℓ : ℝ) := by
    rw [card_rootsOfUnityFinset221 hℓp.pos.ne']
  exact sq_div_le_sum_sq228 _ _ (Nat.cast_ne_zero.mpr hℓp.pos.ne') hcard
    (sum_residueCount_four228 hℓp k X)

/-- **Repaired statistic as Cauchy defect (Phase 228):**
`chiRepFour225 = (∑_{v∈μ_ℓ} N_v²) − N²/ℓ` at prime `ℓ`. -/
theorem chiRepFour225_eq_sum_sq_sub228 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ)
    (X : ℕ) :
    chiRepFour225 X ℓ k =
      (∑ v ∈ rootsOfUnityFinset221 ℓ,
          (residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v) ^ 2) -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 / (ℓ : ℝ) := by
  rw [chiRepFour225_eq_fourMuL226 hℓp k X]
  exact fourMuLChiSq226_eq_sum_sq_sub228 hℓp k X

/-- **Equal pairs = sum of squared class counts over `μ_ℓ` (Phase 228):**
`EP_ℓ = ∑_{v∈μ_ℓ} N_v²` for `a = 4` at prime `ℓ` (generic fibre formula
`equalPairs_fiber_sq225` with `T = μ_ℓ`, using `z^ℓ = 1`). -/
theorem eqPairsFour228_eq_sum_sq228 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) (X : ℕ) :
    eqPairsFour228 X ℓ k =
      ∑ v ∈ rootsOfUnityFinset221 ℓ,
        (residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v) ^ 2 := by
  have hf : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k),
      powResidueVal169 p ℓ (4 : ℤ) ∈ rootsOfUnityFinset221 ℓ :=
    fun p hp => mem_rootsOfUnityFinset221 hℓp.pos.ne'
      (powResidueVal169_four_pow_ell223 hℓp hp)
  unfold eqPairsFour228 equalPairs221 residueCount221
  rw [equalPairs_fiber_sq225
    (f := fun p => powResidueVal169 p ℓ (4 : ℤ)) hf]

/-- **Centred all-pairs form (Phase 228):**
`chiRepFour225 = EP_ℓ − N²/ℓ` at prime `ℓ` — the principal bulk `N²/ℓ`
of `EP_ℓ` cancels exactly. -/
theorem chiRepFour225_eq_eqPairs_sub228 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ)
    (X : ℕ) :
    chiRepFour225 X ℓ k =
      eqPairsFour228 X ℓ k -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 / (ℓ : ℝ) := by
  rw [chiRepFour225_eq_sum_sq_sub228 hℓp k X,
    ← eqPairsFour228_eq_sum_sq228 hℓp k X]

/-- `EP_ℓ = N + OffEq_ℓ` in reals at `a = 4` (Phase 228;
`equalPairs221_eq`). -/
theorem eqPairsFour228_eq_card_add_off228 (X ℓ : ℕ) (k : ℤ) :
    eqPairsFour228 X ℓ k =
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) + offEqFour228 X ℓ k := by
  unfold eqPairsFour228 offEqFour228
  exact_mod_cast equalPairs221_eq (X := X) (ℓ := ℓ) (a := (4 : ℤ))
    (E := E4' ℓ k)

/-- **Centred off-diagonal form (Phase 228):**
`chiRepFour225 = OffEq_ℓ − (N²/ℓ − N)` at prime `ℓ`. -/
theorem chiRepFour225_eq_offEq_sub_harm228 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ)
    (X : ℕ) :
    chiRepFour225 X ℓ k =
      offEqFour228 X ℓ k - harmMuLFour228 X ℓ k := by
  rw [chiRepFour225_eq_eqPairs_sub228 hℓp k X,
    eqPairsFour228_eq_card_add_off228 X ℓ k]
  unfold harmMuLFour228
  ring

/-- **The centred off-diagonal statistic is the repaired χ² (Phase 228):**
`centeredOffFour228 = chiRepFour225`, i.e.
`OffEq_ℓ − Harm^μ_ℓ = ∑_{v∈μ_ℓ}(N_v − N/ℓ)²`. -/
theorem centeredOffFour228_eq_chiRep228 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ)
    (X : ℕ) :
    centeredOffFour228 X ℓ k = chiRepFour225 X ℓ k := by
  unfold centeredOffFour228
  exact (chiRepFour225_eq_offEq_sub_harm228 hℓp k X).symm

/-- **Old `μ_{2ℓ}` centred form (Phase 228):**
`chiSq221^{(4)} = EP_ℓ − N²/(2ℓ)` at prime `ℓ` — the same `EP_ℓ` centred
at the `μ_{2ℓ}` mean.  Subtracting the `μ_ℓ` form gives the principal
floor `N²/(2ℓ)` (`chiSq221_four_eq_centered_add_principal228` below). -/
theorem chiSq221_four_eq_eqPairs_sub228 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ)
    (X : ℕ) :
    chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) =
      eqPairsFour228 X ℓ k -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 / (2 * (ℓ : ℝ)) := by
  have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.pos.ne'
  rw [chiSq221_four_eq_rep_add225 hℓp k X,
    chiRepFour225_eq_eqPairs_sub228 hℓp k X]
  field_simp
  ring

/-- **Principal-floor split (Phase 228):**
`chiSq221^{(4)} = centeredOffFour228 + N²/(2ℓ)` — the old statistic is
the repaired defect plus exactly the deleted principal term. -/
theorem chiSq221_four_eq_centered_add_principal228 {ℓ : ℕ} (hℓp : ℓ.Prime)
    (k : ℤ) (X : ℕ) :
    chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) =
      centeredOffFour228 X ℓ k +
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 / (2 * (ℓ : ℝ)) := by
  rw [centeredOffFour228_eq_chiRep228 hℓp k X]
  exact chiSq221_four_eq_rep_add225 hℓp k X

/-- **Relation to Phase 222's harmonic term (Phase 228):**
`OffEq_ℓ − Harm_{2ℓ} = centeredOffFour228 + N²/(2ℓ) − diagChiSq222`,
where `Harm_{2ℓ} = harm222 = N(N−1)/(2ℓ)`.  So the old centred
off-diagonal `OffEq − Harm_{2ℓ}` is *not* the repaired defect: it carries
the principal floor `N²/(2ℓ)` (minus the diagonal).  Pure algebra from
`centeredOffFour228 = OffEq − (N²/ℓ − N)` and the definitions. -/
theorem offEq_sub_harm222_four_eq228 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ)
    (X : ℕ) :
    offEqFour228 X ℓ k - harm222 X ℓ (4 : ℤ) (E4' ℓ k) =
      centeredOffFour228 X ℓ k +
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 / (2 * (ℓ : ℝ)) -
          diagChiSq222 X ℓ (E4' ℓ k) := by
  have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.pos.ne'
  unfold centeredOffFour228 harmMuLFour228 harm222 diagChiSq222 offEqFour228
  field_simp
  ring

/-- **Old off-diagonal part at `a = 4` (Phase 228):**
`offDiagChiSq222^{(4)} = OffEq_ℓ − Harm_{2ℓ}` — by definition
`chiSq221 − diagChiSq222` and the previous identity. -/
theorem offDiagChiSq222_four_eq_offEq_sub_harm228 {ℓ : ℕ} (hℓp : ℓ.Prime)
    (k : ℤ) (X : ℕ) :
    offDiagChiSq222 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) =
      offEqFour228 X ℓ k - harm222 X ℓ (4 : ℤ) (E4' ℓ k) := by
  have h1 := offEq_sub_harm222_four_eq228 hℓp k X
  have h2 := chiSq221_four_eq_centered_add_principal228 hℓp k X
  unfold offDiagChiSq222
  linarith [h1, h2]

/-! ## 3. Parseval, per-exponent and signed-deviation bounds (general `ℓ`) -/

/-- **Parseval for the canonical `a = 4` family (Phase 228):**
`∑_{v∈μ_ℓ}(N_v − N/ℓ)² = ℓ⁻¹∑_{0<j<ℓ}‖S_j^{(4)}‖²` at prime `ℓ` —
`chiSqMuL226_eq_linv_sum226` specialised to `powResidueVal169`, `a = 4`,
with the `kummerCharSumZ220` sums rewritten as `kummerCharSum169` sums. -/
theorem fourMuLChiSq226_eq_linv_sum228 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ)
    (X : ℕ) :
    fourMuLChiSq226 X ℓ k =
      (ℓ : ℝ)⁻¹ * ∑ j ∈ (Finset.range ℓ).erase 0,
        ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2 := by
  have hzℓ : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k),
      (powResidueVal169 p ℓ (4 : ℤ)) ^ ℓ = 1 :=
    fun p hp => powResidueVal169_four_pow_ell223 hℓp hp
  have h := chiSqMuL226_eq_linv_sum226 hℓp.pos hzℓ
  simp only [kummerCharSumZ220_powResidueVal169] at h
  exact h

/-- **Repaired statistic in exponent form (Phase 228):**
`chiRepFour225 = ℓ⁻¹∑_{0<j<ℓ}‖S_j^{(4)}‖²` — definitional
(`chiRepFour225` in Phase225SignedAssembly), recorded here as the third
face of the centred object alongside the Cauchy defect and pair forms. -/
theorem chiRepFour225_eq_linv_sum228 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ)
    (X : ℕ) :
    chiRepFour225 X ℓ k =
      (ℓ : ℝ)⁻¹ * ∑ j ∈ (Finset.range ℓ).erase 0,
        ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2 := by
  rw [chiRepFour225_eq_fourMuL226 hℓp k X]
  exact fourMuLChiSq226_eq_linv_sum228 hℓp k X

/-- **Every exponent is controlled by the defect (Phase 228):**
`‖S_j^{(4)}‖² ≤ ℓ·chiRepFour225` for `0 < j < ℓ` at prime `ℓ` — one
summand of the Parseval sum (general-`j` form of
`jOneSq226_le_l_mul_chiRep226`). -/
theorem normSq_kummerCharSum169_four_le228 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ)
    (X : ℕ) {j : ℕ} (hj0 : j ≠ 0) (hj : j < ℓ) :
    ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2 ≤
      (ℓ : ℝ) * chiRepFour225 X ℓ k := by
  have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.pos.ne'
  have heq : cubicSumFour226 X ℓ k = (ℓ : ℝ) * chiRepFour225 X ℓ k := by
    unfold cubicSumFour226 chiRepFour225
    rw [← mul_assoc, mul_inv_cancel₀ hℓR, one_mul]
  have hmem : j ∈ (Finset.range ℓ).erase 0 :=
    Finset.mem_erase.mpr ⟨hj0, Finset.mem_range.mpr hj⟩
  have hsingle : ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2 ≤
      cubicSumFour226 X ℓ k := by
    unfold cubicSumFour226
    exact Finset.single_le_sum (f := fun j =>
      ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2)
      (fun _j _ => sq_nonneg _) hmem
  rw [← heq]
  exact hsingle

/-- **The signed split deviation is bounded by the defect (Phase 228):**
`(N₁ − N/ℓ)² ≤ chiRepFour225` at prime `ℓ ≥ 3`, `k ≠ 0`, with `N₁` the
`M4` split count.  From `fourSignedPiece_le_sqrt_chiRep225`
(Cauchy–Schwarz in `j`) and `fourSignedPiece221SC_eq_abs`.  In
particular the master only needs this one class's deviation, while
`chiRep` also charges every other class and every exponent. -/
theorem sq_splitDev_le_chiRep228 {ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ) -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) ^ 2 ≤
      chiRepFour225 X ℓ k := by
  have hnn := chiRepFour225_nonneg X ℓ k
  have hle : |(((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)| ≤
      Real.sqrt (chiRepFour225 X ℓ k) := by
    rw [← fourSignedPiece221SC_eq_abs hℓp h3 hk X]
    exact fourSignedPiece_le_sqrt_chiRep225 hℓp X
  calc (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ) -
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) ^ 2
      = |(((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) -
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)| ^ 2 :=
        (sq_abs _).symm
    _ ≤ (Real.sqrt (chiRepFour225 X ℓ k)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ = chiRepFour225 X ℓ k := Real.sq_sqrt hnn

/-- **Equidistribution characterisation (Phase 228):**
`chiRepFour225 = 0` iff every `μ_ℓ` class count equals the mean `N/ℓ`
at prime `ℓ` — the Cauchy defect vanishes iff equidistributed. -/
theorem chiRepFour225_eq_zero_iff228 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ)
    (X : ℕ) :
    chiRepFour225 X ℓ k = 0 ↔
      ∀ v ∈ rootsOfUnityFinset221 ℓ,
        residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v =
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ) := by
  rw [chiRepFour225_eq_fourMuL226 hℓp k X]
  unfold fourMuLChiSq226 chiSqMuL226
  exact sum_sq_sub_mean_eq_zero_iff228 _ _

/-! ## 4. The `ℓ = 3` chain: principal cancellation, real and imaginary parts -/

/-- **Principal term centred at `N²/3` (Phase 228):**
`cubePrincipal225 = N²/3 + (3/2)(N₁ − N/3)²` at `ℓ = 3`, where
`N₁ = cubeCount225 X k 1`, `N` the AP count.  Pure algebra from
`cubePrincipal225 = N₁² + (N−N₁)²/2`. -/
theorem cubePrincipal225_eq_cardSq_add228 {X : ℕ} {k : ℤ} :
    cubePrincipal225 X k =
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) ^ 2 / 3 +
        (3 / 2) * ((cubeCount225 X k 1 : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 := by
  unfold cubePrincipal225
  ring

/-- **Principal minus uniform value (Phase 228):**
`cubePrincipal225 − N²/3 = (3/2)(N₁ − N/3)²`.  This is the exact
cancellation: the proved principal `~X²/(12(log X)²)` and the uniform
value `N²/3 ~ X²/(12(log X)²)` (§4 below) differ by the real-part defect. -/
theorem cubePrincipal_sub_cardSq228 {X : ℕ} {k : ℤ} :
    cubePrincipal225 X k -
        ((apFinset169 X 3 (E4' 3 k)).card : ℝ) ^ 2 / 3 =
      (3 / 2) * ((cubeCount225 X k 1 : ℝ) -
        ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 := by
  have h := cubePrincipal225_eq_cardSq_add228 (X := X) (k := k)
  linarith [h]

/-- **The `ℓ = 3` centred chain (Phase 228, headline at `ℓ = 3`):**
`chiRepFour225 X 3 k = (cubePrincipal225 − N²/3) + D²/2`
`= (3/2)(N₁ − N/3)² + D²/2`, with `D = cubeDiff225 X k`.  The first
(parenthesised) piece is the real part, proved `o(X²/(log X)²)` in §4;
the `D²/2` piece is the imaginary (Hecke) part, open. -/
theorem chiRepThree_eq_principal_centered_add228 {X : ℕ} {k : ℤ} :
    chiRepFour225 X 3 k =
      (cubePrincipal225 X k -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) ^ 2 / 3) +
        (cubeDiff225 X k) ^ 2 / 2 := by
  have hid := chiRepFour225_three_eq_adev_diff226 (X := X) (k := k)
  have hsub := cubePrincipal_sub_cardSq228 (X := X) (k := k)
  linarith [hid, hsub]

/-- **Real component bounded by the defect at `ℓ = 3` (Phase 228):**
`(N₁ − N/3)² ≤ chiRepFour225 X 3 k`. -/
theorem cubeAdevSq_le_chiRepThree228 {X : ℕ} {k : ℤ} :
    ((cubeCount225 X k 1 : ℝ) -
        ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2 ≤
      chiRepFour225 X 3 k := by
  have hid := chiRepFour225_three_eq_adev_diff226 (X := X) (k := k)
  have hA := sq_nonneg ((cubeCount225 X k 1 : ℝ) -
    ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3)
  have hD := sq_nonneg (cubeDiff225 X k)
  linarith [hid, hA, hD]

/-- **Imaginary component bounded by the defect at `ℓ = 3` (Phase 228):**
`D² ≤ 2·chiRepFour225 X 3 k`. -/
theorem cubeDiffSq_le_two_chiRepThree228 {X : ℕ} {k : ℤ} :
    (cubeDiff225 X k) ^ 2 ≤ 2 * chiRepFour225 X 3 k := by
  have hid := chiRepFour225_three_eq_adev_diff226 (X := X) (k := k)
  have hA := sq_nonneg ((cubeCount225 X k 1 : ℝ) -
    ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3)
  have hD := sq_nonneg (cubeDiff225 X k)
  linarith [hid, hA, hD]

/-- **Real part of `S₁` at `ℓ = 3` (Phase 228):**
`Re S₁ = (3/2)(N₁ − N/3)`, from the fibre form
`kummerCharSum169_three_eq225` and `N = N₁ + N_ω + N_{ω²}`. -/
theorem re_kummerCharSum169_three228 {X : ℕ} {k : ℤ} :
    (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re =
      (3 / 2) * ((cubeCount225 X k 1 : ℝ) -
        ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) := by
  have hre0 : (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re =
      (cubeCount225 X k 1 : ℝ) - (cubeCount225 X k omega220 : ℝ) / 2 -
        (cubeCount225 X k (omega220 ^ 2) : ℝ) / 2 := by
    rw [kummerCharSum169_three_eq225]
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, omega220_re220, omega220_sq_re220, omega220_im220,
      omega220_sq_im225, sub_zero, zero_mul]
    ring
  have hN := apFinset169_three_card_cast225 (X := X) (k := k)
  linear_combination hre0 + (1 / 2 : ℝ) * hN

/-- **`chiRep` at `ℓ = 3` in real/imaginary parts (Phase 228):**
`chiRepFour225 X 3 k = (2/3)((Re S₁)² + (Im S₁)²)`, from
`chiRepFour225_three_eq226` (`chiRep = (2/3)‖S₁‖²`).  With
`re_kummerCharSum169_three228` and `im_kummerCharSum169_three225`
(`Im S₁ = (√3/2)D`) this is the `(3/2)(N₁−N/3)² + D²/2` split. -/
theorem chiRepThree_eq_re_im228 {X : ℕ} {k : ℤ} :
    chiRepFour225 X 3 k =
      (2 / 3) * ((kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re ^ 2 +
        (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im ^ 2) := by
  have hnormform : ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1‖ ^ 2 =
      (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re ^ 2 +
        (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [chiRepFour225_three_eq226, hnormform]

/-- **Uniform value asymptotics at `ℓ = 3` (Phase 228, Tier B):**
`(N²/3)·(log X)²/X² → 1/12`, from the AP density
`tendsto_apFinset169_three170` (`N·log X/X → 1/2`).  Same limit as the
principal term (`tendsto_cubePrincipal_scaled225`). -/
theorem tendsto_cardSq_three_scaled228 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => (((apFinset169 X 3 (E4' 3 k)).card : ℝ) ^ 2 / 3) *
          (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2)
      Filter.atTop (𝓝 (1 / 12)) := by
  have hlim0 := ((tendsto_apFinset169_three170 hk).pow 2).div_const 3
  rw [show ((1 / 2 : ℝ)) ^ 2 / 3 = 1 / 12 by norm_num] at hlim0
  have hev : (fun X : ℕ => (((apFinset169 X 3 (E4' 3 k)).card : ℝ) ^ 2 / 3) *
        (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2) =ᶠ[Filter.atTop]
      (fun X : ℕ => (((apFinset169 X 3 (E4' 3 k)).card : ℝ) *
          Real.log (X : ℝ) / (X : ℝ)) ^ 2 / 3) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
    have hXne : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
    field_simp
  exact Filter.Tendsto.congr' hev.symm hlim0

/-- **Proved cancellation at `ℓ = 3` (Phase 228, Tier B):**
`(principal − N²/3)·(log X)²/X² → 0` — the two `X²/(12(log X)²)` main
terms cancel at the qualitative (PIT-density) level. -/
theorem tendsto_principal_sub_cardSq_scaled228 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => (cubePrincipal225 X k -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) ^ 2 / 3) *
          (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2)
      Filter.atTop (𝓝 0) := by
  have hlim := (tendsto_cubePrincipal_scaled225 hk).sub
    (tendsto_cardSq_three_scaled228 hk)
  rw [show (1 / 12 : ℝ) - 1 / 12 = 0 by norm_num] at hlim
  have hev : (fun X : ℕ => (cubePrincipal225 X k -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) ^ 2 / 3) *
          (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2) =ᶠ[Filter.atTop]
      (fun X : ℕ => cubePrincipal225 X k * (Real.log (X : ℝ)) ^ 2 /
            (X : ℝ) ^ 2 -
          (((apFinset169 X 3 (E4' 3 k)).card : ℝ) ^ 2 / 3) *
            (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with X _hX1
    ring
  exact Filter.Tendsto.congr' hev.symm hlim

/-- **Real-part defect is little-o at the principal scale (Phase 228,
Tier B):** `(N₁ − N/3)²·(log X)²/X² → 0`, i.e.
`(N₁ − N/3)² = o(X²/(log X)²)`.  This is the *proved* half of the
`ℓ = 3` chain; it is weaker than the master scale
`X√X/(log X)⁶` by the gap factor `√X·(log X)⁴` (§5), so it does not
close `FourPartHyp225`. -/
theorem tendsto_cubeAdevSq_scaled228 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => (((cubeCount225 X k 1 : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2) *
          (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2)
      Filter.atTop (𝓝 0) := by
  have hmul := (tendsto_principal_sub_cardSq_scaled228 hk).const_mul
    (2 / 3 : ℝ)
  have hmul0 : Filter.Tendsto
      (fun X : ℕ => (2 / 3) * ((cubePrincipal225 X k -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) ^ 2 / 3) *
          (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2))
      Filter.atTop (𝓝 0) := by
    simpa using hmul
  have hev : (fun X : ℕ => (((cubeCount225 X k 1 : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2) *
          (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2) =ᶠ[Filter.atTop]
      (fun X : ℕ => (2 / 3) * ((cubePrincipal225 X k -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) ^ 2 / 3) *
          (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ 2)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with X _hX1
    rw [cubePrincipal_sub_cardSq228]
    ring
  exact Filter.Tendsto.congr' hev.symm hmul0

/-! ## 5. Summed centred form, the master hypothesis, and scale gaps -/

/-- **Summed Cauchy defect (Phase 228):**
`∑_ℓ chiRepFour225 = ∑_ℓ (EP_ℓ − N_ℓ²/ℓ)` over `levelRange169 X` —
the principal bulk cancels level by level; no cross-level cancellation
is involved (each summand is a sum of squares, hence `≥ 0`). -/
theorem sum_chiRepFour_eq_sum_centered228 (k : ℤ) (X : ℕ) :
    (∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) =
      ∑ ℓ ∈ levelRange169 X,
        (eqPairsFour228 X ℓ k -
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 / (ℓ : ℝ)) := by
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  exact chiRepFour225_eq_eqPairs_sub228 (mem_levelRange169.mp hℓ).2.2.1 k X

/-- **Summed defect as separated sums (Phase 228):**
`∑_ℓ chiRepFour225 = (∑_ℓ EP_ℓ) − ∑_ℓ (N_ℓ²/ℓ)`.  Both sums on the
right are individually of principal size heuristically (`~X²/(log X)²`
in total); only their per-level difference is at the defect scale. -/
theorem sum_chiRepFour_eq_sum_eqPairs_sub228 (k : ℤ) (X : ℕ) :
    (∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) =
      (∑ ℓ ∈ levelRange169 X, eqPairsFour228 X ℓ k) -
        ∑ ℓ ∈ levelRange169 X,
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 / (ℓ : ℝ) := by
  rw [sum_chiRepFour_eq_sum_centered228 k X, Finset.sum_sub_distrib]

/-- **Centred equal-pairs hypothesis at `a = 4` (Phase 228; open/named):**
`∑_ℓ (EP_ℓ − N_ℓ²/ℓ) ≤ C·X√X/(log X)⁶` eventually over
`levelRange169 X`.  This is `FourPartHyp225` rewritten in pair counts:
the uncentred `∑EP_ℓ` at this scale would be false-looking (principal
size), the centred sum is the exact remaining content. -/
def FourCenteredPairsHyp228 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X,
        (eqPairsFour228 X ℓ k -
          ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 / (ℓ : ℝ))) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **Exact reduction (Phase 228, Tier A):**
`FourCenteredPairsHyp228 k ↔ FourPartHyp225 k`, same constant and
threshold — per-level `chiRepFour225 = EP_ℓ − N_ℓ²/ℓ` summed
(`sum_chiRepFour_eq_sum_centered228`). -/
theorem fourCenteredPairsHyp228_iff {k : ℤ} :
    FourCenteredPairsHyp228 k ↔ FourPartHyp225 k := by
  constructor
  · rintro ⟨C, hC, X₀, hb⟩
    exact ⟨C, hC, X₀, fun X hX => by
      rw [sum_chiRepFour_eq_sum_centered228 k X]
      exact hb X hX⟩
  · rintro ⟨C, hC, X₀, hb⟩
    exact ⟨C, hC, X₀, fun X hX => by
      rw [← sum_chiRepFour_eq_sum_centered228 k X]
      exact hb X hX⟩

/-- **Master through the centred pair form (Phase 228):**
`KChiSqOnly225 k + FourCenteredPairsHyp228 k → KummerSignedRemainder220 k`
(`k ≠ 0`), via `master_of_named225`.  The `a = 4` input the master
consumes is exactly the summed per-level Cauchy defect
`∑_ℓ(EP_ℓ − N_ℓ²/ℓ)`, at the `X√X/(log X)⁶` scale. -/
theorem master_of_centeredFour228 {k : ℤ} (hk : k ≠ 0)
    (hkchi : KChiSqOnly225 k) (h4 : FourCenteredPairsHyp228 k) :
    KummerSignedRemainder220 k :=
  master_of_named225 hk hkchi (fourCenteredPairsHyp228_iff.mp h4)

/-- **The `a = 4` signed piece from the centred pair form (Phase 228):**
`FourCenteredPairsHyp228 k → FourSignedRemainder221SC k`, i.e.
`∑_ℓ |N₁(ℓ) − N_ℓ/ℓ| ≤ C·X/(log X)²` eventually, via
`FourSignedRemainder221SC_of_fourPart225`. -/
theorem FourSignedRemainder221SC_of_centeredFour228 {k : ℤ}
    (h4 : FourCenteredPairsHyp228 k) : FourSignedRemainder221SC k :=
  FourSignedRemainder221SC_of_fourPart225 (fourCenteredPairsHyp228_iff.mp h4)

/-- **Summed centred bound implies the single `ℓ = 3` bound (Phase 228):**
`FourCenteredPairsHyp228 k → CubicChiThree226 k` — the `ℓ = 3` term is
one nonnegative summand of the defect sum once `3 ∈ levelRange169 X`
(`X ≥ 36`, `three_le_sqrt_mul_log225`).  Hence the master-scale summed
hypothesis would give both `(N₁−N/3)²` and `D²` at the
`X√X/(log X)⁶` scale at `ℓ = 3` (via `cubicChiThree226_iff226`),
far beyond the proved qualitative `o(X²/(log X)²)` for the real part
and the absent bound for `D`. -/
theorem CubicChiThree226_of_fourCenteredPairs228 {k : ℤ}
    (h4 : FourCenteredPairsHyp228 k) : CubicChiThree226 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h4
  refine ⟨C, hC, max X₀ 36, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 36).trans hX
  have hX36 : 36 ≤ X := (le_max_right X₀ 36).trans hX
  have hmem3 : 3 ∈ levelRange169 X :=
    mem_levelRange169.mpr ⟨by norm_num, by omega, by norm_num,
      three_le_sqrt_mul_log225 hX36⟩
  have hsingle : chiRepFour225 X 3 k ≤
      ∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k :=
    Finset.single_le_sum
      (fun ℓ _ => chiRepFour225_nonneg X ℓ k) hmem3
  have hsum := hb X hX₀
  rw [← sum_chiRepFour_eq_sum_centered228 k X] at hsum
  exact le_trans hsingle hsum

/-- **Principal-scale gap (Phase 228, arithmetic):** the heuristic
principal scale `X²/(log X)²` is `√X·(log X)⁴` times the master target
scale `X√X/(log X)⁶`.  Hence the proved
`(N₁−N/3)² = o(X²/(log X)²)` (Tier B) is weaker than the required
`O(X√X/(log X)⁶)` single-level bound by this factor — the quantitative
statement of why centering alone, without a rate, does not close the
master.  (Same identity as `heuristic_Xsq_logsq_gap226`.) -/
theorem xSq_logSq_gap228 {X : ℕ} (hL : Real.log (X : ℝ) ≠ 0) :
    (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 =
      (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4) *
        ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := by
  have hs : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg X)
  have e1 : (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4) *
        ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) =
      (X : ℝ) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) *
        (Real.log (X : ℝ)) ^ 4 / (Real.log (X : ℝ)) ^ 6 := by ring
  rw [e1, hs]
  field_simp

/-- **Principal constant gap at `ℓ = 3` (Phase 228, arithmetic):** the
proved principal main term `X²/(12(log X)²)` is
`(√X·(log X)⁴/12)` times the master target scale. -/
theorem cubePrincipal_scale_gap228 {X : ℕ} (hL : Real.log (X : ℝ) ≠ 0) :
    (1 / 12 : ℝ) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) =
      ((Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4) / 12) *
        ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := by
  have hs : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg X)
  have e1 : ((Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4) / 12) *
        ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) =
      ((X : ℝ) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) *
        (Real.log (X : ℝ)) ^ 4 / (Real.log (X : ℝ)) ^ 6) / 12 := by ring
  rw [e1, hs]
  field_simp

end ProofGen.Erdos479
