module

public import ProofGen.Erdos479.Phase167SecondMoment
public import ProofGen.Erdos479.Phase141AssemblyV2

/-!
# Erdős Problem 479: Phase 168 — Terminal Repair After the Phase 167 Refutation

## Exact target (quoted)

`SignedEquidHypFour` (Phase 22, `Phase22SignedEquid.lean:36-37`):

```
def SignedEquidHypFour (k : ℤ) : Prop :=
  ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (1 / 2) * mainFour k X ≤ nuSumFour k X
```

It is **sharp**: there is no existential constant `C`, no `∃C`-form, and
the factor `1/2` is fixed.  The Phase 124 master
(`A_infinite_of_uniformSplitPlusOne_abcPow10_signed`) and the Phase 141
terminal master (`A_infinite_of_terminal`, via
`A_infinite_of_averagedChebotarev_abcPow10_signed`) consume exactly this
form.  Downstream, however, only `mainFour → ∞ ⟹ nuSumFour → ∞` is used
(Phase 22 `tendsto_nuSumFour_of_tendsto_mainFour_of_signed`), so *any*
constant `c > 0` in place of `1/2` would suffice for divergence; this is
proved below as `WeakSignedEquidFour168` + weak terminal masters.  The
question is whether any such `c > 0` can be *proved* here.  It cannot, by
the routes attempted.

## (Q1) CS-REPAIR — verdict: NO, quantified factor obstruction (proved)

The corrected Phase 167 bound `W_X ≤ PairsSumFour − mainFour` (with
`C = 1`) does not yield `SignedEquidHypFour` via the Phase 138
Cauchy–Schwarz argument, and not even a constant-factor weaker signed
statement with any nontrivial constant.  Precisely (all proved below):

- In the ∀-good regime (`φ_p ≥ 2`, `m_p = ω_p/φ_p ≤ 1/2` for every
  admissible `p ≤ X`, `mainFour > 0`), the diagonal lower bound of
  Phase 167 gives `W_X ≥ mainFour/2` and `PairsSumFour − mainFour ≥
  mainFour/2`, while `mainFour ≤ N_X/2`.  Hence
  `mainFour² ≤ N_X · W_X` and `mainFour² ≤ N_X · (PairsSumFour − mainFour)`,
  i.e. `4·(mainFour/2)² ≤ N_X · (PairsSumFour − mainFour)`.
  The Phase 138 CS budget is `N_X · B ≤ (mainFour/2)²` for the sharp
  `1/2`, i.e. the corrected bound's right-hand side exceeds the budget
  by a **factor ≥ 4** in the good regime.
- More generally, for every `δ` with `0 ≤ δ < 1`, the budget
  `N_X · (PairsSumFour − mainFour) ≤ (δ·mainFour)²` — the exact budget
  that (via a generalized CS lemma proved below) would yield the weak
  signed statement `(1−δ)·mainFour ≤ nuSumFour` — **fails** in the good
  regime; likewise for `B = W_X` itself.  So replacing `W_X` by its
  corrected upper bound loses nothing essential: the weighted moment
  itself is already a factor `≥ 1/(1−c)² > 1` above the budget needed
  for the weak constant `c = 1−δ > 0` (factor `≥ 4` at `c = 1/2`).
  Only the trivial `c ≤ 0` version (proved below, useless downstream)
  survives CS.
- A subset form is also proved: over any good subset `G` carrying more
  than half the main mass (`mainFour < 2·Σ_{p∈G} m_p`), the sharp CS
  budget already fails.  This repairs the literal ∀-statement's
  dependence on fixed small primes `p ≤ 5`.

This does **not** prove `SignedEquidHypFour` false: Cauchy–Schwarz over
`p` discards exactly the signed cancellation that a first-moment
argument could exploit.  It proves the *second-moment/CS route* (Phase
138's, and any constant weakening of it, fed with the corrected bound)
cannot close in the good regime.

## (Q2) DIRECT first-moment attempt — verdict: components proved, gap pinpointed (Tier C)

Proved components: the signed sum is the cast of `nuSumFour − mainFour`
and equals the double sum over `(p, q)` (Phase 24/25, repackaged);
per fixed modulus `ℓ`, the signed kernel
`Σ_{χ mod ℓ} χ(a⁻¹)χ(q)` regroups over conductors `d ∣ ℓ` into primitive
sums `Σ_{ψ prim. mod d} ψ(a⁻¹)ψ(q)` (new, via Phase 131a
`sum_conductor_filter_eq_sum_primitive`); per `(ℓ, a)`-group and fixed
`χ mod ℓ`, the `q`-sum regroups into the group-coefficient form
`Σ_q groupCoeffFour χ(q)` (Phase 138
`group_double_sum_eq_coeff_sum`, repackaged with the `χ(a⁻¹)` weight).

The resisting coefficient, after conductor regrouping and aggregation
over all `ℓ` with `d ∣ ℓ`, `discLogFour ≡ A (mod d)`, is
`conductorCoeff168 k X d A q = Σ_{p : d∣ord_p, discLog≡A(d), q∣4^p−k}
φ(ord_p)⁻¹` (defined below): it depends on `(d, A, q)` jointly, because
the support `q ∣ 4^p − k`, the constraint `d ∣ ord_p(4)`, and the weight
`φ(ord_p(4))⁻¹` all vary with `p`.  Phase 133 `largeSieve_prim_sharp`
needs one coefficient sequence `a_q`; applied per group (Phase 138
`group_coeff_largeSieve_le`, `Phase138SignedMoment.lean:547`) it pays
`8(N + Q²)` per group and leaves a cross-collision second moment
`Σ_q (groupCoeff)²` on the right — i.e. bounding the first moment by
CS over `χ` per group collapses back to the Q1 second moment.  No
unconditional discharge of `SignedEquidHypFour` is claimed.

## Eventually-∀-good assessment (is Phase 167's refutation unconditional?)

No — it is conditional, and the condition is not provable from the
defs/trivial bounds (proved bounds below):

- `φ_p ≥ 2` for admissible `p > 5` is **unconditional** (Phase 167
  `two_le_totient_ordFour_of_gt167`).  So for `p > 5` only
  `m_p ≤ 1/2` (equivalently `2ω_p ≤ φ_p`, proved below) is at issue;
  literally quantifying over all `p ≤ X` also imposes conditions at the
  finitely many `p ≤ 5`, repaired by the subset form above.
- Proved size bounds: `p < 4^{ordFour p}` (so `ordFour p → ∞` at least
  logarithmically as `p → ∞` through admissible primes),
  `ordFour p ≤ (p−1)/2`, hence `φ_p ≤ (p−1)/2`; and, for
  `4^p − k ≠ 0`, `(p+1)^{ω_p} ≤ |4^p − k| ≤ 4^p + |k|`, i.e.
  `ω_p ≤ log_{p+1}(4^p+|k|) ≍ p·log 4 / log p`.
- These bounds are **consistent with** `ω_p ≫ φ_p/2`: they permit
  `ordFour p` of size `≍ log p` (with `φ_p ≤ ordFour p`) while permitting
  `ω_p` up to `≍ p/log p`.  The gap between the permitted `ω_p` and any
  guaranteed `φ_p` is enormous, so `m_p ≤ 1/2` eventually for all large
  admissible `p` cannot be deduced from size alone; it would require a
  new uniform bound on `ω_p` for small-order primes (primes with
  `ord_p(4) = d` are `≤ 3φ(d)` in number by Phase 129, but their
  `ω_p`-mass is uncontrolled in the tree).  Whether eventually-∀-good
  (`p > 5`) is even true is open; Phase 167's refutation of
  `SecondMomentHypFour` is therefore **conditional** on it (with the
  `φ_p ≥ 2` part unconditional for `p > 5`).

## Outcome: Tier C

Q1: scale barrier proved (factor `≥ 4` at the sharp constant; every
`δ < 1` budget fails in the good regime, for both `W_X` and
`PairsSumFour − mainFour`).  Q2: first-moment expansion and conductor
regrouping components proved; the `(d, A, q)`-coefficient barrier
pinpointed.  A constant-factor weak signed *downstream* master is
proved (any `c > 0` would suffice downstream), but no nontrivial weak
signed statement is discharged.  `SignedEquidHypFour` and
`SecondMomentHypFour` remain open named hypotheses; the Phase 141
terminal corollaries are unchanged.

-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## Weak signed equidistribution (constant `c`, downstream form) -/

/-- **Weak (constant-factor) signed equidistribution** (Phase 168):
eventually `c · mainFour ≤ nuSumFour`.  At `c = 1/2` this is exactly
`SignedEquidHypFour` (sharp, no slack in the def). -/
def WeakSignedEquidFour168 (k : ℤ) (c : ℝ) : Prop :=
  ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → c * mainFour k X ≤ nuSumFour k X

/-- `SignedEquidHypFour` is the `c = 1/2` case of the weak form. -/
theorem signedEquidHypFour_iff_weakHalf168 (k : ℤ) :
    SignedEquidHypFour k ↔ WeakSignedEquidFour168 k (1 / 2) := by
  unfold SignedEquidHypFour WeakSignedEquidFour168
  constructor <;> intro h <;> obtain ⟨X₀, hX₀⟩ := h <;> exact ⟨X₀, hX₀⟩

/-- The trivial weak form holds for `c ≤ 0` (`nuSumFour ≥ 0 ≥ c·mainFour`);
useless downstream, recorded for completeness of the Q1 quantification. -/
theorem weakSigned168_of_nonpos {k : ℤ} {c : ℝ} (hc : c ≤ 0) :
    WeakSignedEquidFour168 k c := by
  refine ⟨0, fun X _ => ?_⟩
  have hmain : 0 ≤ mainFour k X := mainFour_nonneg138 k X
  have hnu : 0 ≤ nuSumFour k X := by
    unfold nuSumFour
    exact Finset.sum_nonneg (fun p _ => by positivity)
  have h1 : c * mainFour k X ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hmain
  linarith

/-- **Downstream divergence from any positive constant:** if
`mainFour → ∞` and eventually `c·mainFour ≤ nuSumFour` with `c > 0`, then
`nuSumFour → ∞`.  (Phase 22's lemma generalized from `c = 1/2`.) -/
theorem tendsto_nuSumFour_of_tendsto_mainFour_of_weakSigned168 {k : ℤ} {c : ℝ}
    (hc : 0 < c)
    (hm : Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop)
    (hs : WeakSignedEquidFour168 k c) :
    Filter.Tendsto (nuSumFour k) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop] at hm ⊢
  intro b
  obtain ⟨X₀, hX₀⟩ := hs
  filter_upwards [hm (b / c), Filter.eventually_ge_atTop X₀] with X hXmain hXX₀
  have h1 := hX₀ X hXX₀
  have h2 : b ≤ c * mainFour k X := by
    have hmul := mul_le_mul_of_nonneg_left hXmain hc.le
    have heq : c * (b / c) = b := by field_simp
    rwa [heq] at hmul
  linarith

/-! ## Generalized CS budget: exactly what constant a budget buys -/

/-- **Generalized CS consumption (Phase 168):** if
`‖AvgCharSum‖² ≤ N_X · B X` for all `X` and eventually
`N_X · B X ≤ (δ·mainFour)²` with `δ ≥ 0`, then the weak signed statement
holds with constant `1 − δ`.  At `δ = 1/2` this is Phase 138's
`SignedEquidHypFour` conclusion; the point here is the exact trade-off
consumed by the barrier theorems below. -/
theorem weakSigned168_of_normSq_le {k : ℤ} {B : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hB : ∀ X : ℕ, ‖AvgCharSumFour k X‖ ^ 2 ≤
      ((admLeFour k X).card : ℝ) * B X)
    (hkey : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ((admLeFour k X).card : ℝ) * B X ≤ (δ * mainFour k X) ^ 2) :
    WeakSignedEquidFour168 k (1 - δ) := by
  obtain ⟨X₀, hX₀⟩ := hkey
  refine ⟨X₀, fun X hX => ?_⟩
  have hsq : ‖AvgCharSumFour k X‖ ^ 2 ≤ (δ * mainFour k X) ^ 2 :=
    le_trans (hB X) (hX₀ X hX)
  have hnorm : ‖AvgCharSumFour k X‖ ≤ δ * mainFour k X := by
    calc ‖AvgCharSumFour k X‖ = Real.sqrt (‖AvgCharSumFour k X‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((δ * mainFour k X) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = δ * mainFour k X :=
          Real.sqrt_sq (mul_nonneg hδ (mainFour_nonneg138 k X))
  rw [← cast_nuSumFour_sub_mainFour_eq, Complex.norm_real, Real.norm_eq_abs]
    at hnorm
  have hge : -(δ * mainFour k X) ≤ nuSumFour k X - mainFour k X :=
    le_trans (neg_le_neg hnorm) (neg_abs_le _)
  have heq : (1 - δ) * mainFour k X = mainFour k X - δ * mainFour k X := by ring
  rw [heq]
  linarith

/-- CS in corrected-bound form: `‖AvgCharSum‖² ≤ N_X·(PairsSumFour − mainFour)`
(the Phase 167 corrected bound fed into Phase 138's
`norm_AvgCharSumFour_sq_le_weightedCharSecondMomentFour`). -/
theorem norm_AvgCharSumFour_sq_le_card_mul_pairsSubMain168 (k : ℤ) (X : ℕ) :
    ‖AvgCharSumFour k X‖ ^ 2 ≤
      ((admLeFour k X).card : ℝ) * (PairsSumFour k X - mainFour k X) :=
  le_trans (norm_AvgCharSumFour_sq_le_weightedCharSecondMomentFour k X)
    (mul_le_mul_of_nonneg_left (weightedCharSecondMomentFour_le167 k X)
      (by positivity))

/-- The corrected bound yields the weak signed statement **whenever** the
budget `N_X·(PairsSumFour − mainFour) ≤ (δ·mainFour)²` holds eventually
(`δ ≥ 0`): conclusion constant `1 − δ`.  The barrier theorems below show
this budget hypothesis is false in the good regime for every `δ < 1`. -/
theorem weakSigned168_of_card_mul_pairsSubMain_le {k : ℤ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hkey : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ((admLeFour k X).card : ℝ) * (PairsSumFour k X - mainFour k X) ≤
        (δ * mainFour k X) ^ 2) :
    WeakSignedEquidFour168 k (1 - δ) :=
  weakSigned168_of_normSq_le hδ
    (norm_AvgCharSumFour_sq_le_card_mul_pairsSubMain168 k) hkey

/-! ## (Q1) The quantified CS barrier in the good regime -/

/-- Diagonal lower bound for the corrected quantity: in the ∀-good regime,
`mainFour/2 ≤ PairsSumFour − mainFour` (Phase 167 diagonal bound fed
through the corrected bound `weightedCharSecondMomentFour_le167`). -/
theorem half_mainFour_le_pairsSubMain168 {k : ℤ} {X : ℕ}
    (hφ : ∀ p ∈ admLeFour k X, 2 ≤ Nat.totient (ordFour p))
    (hm : ∀ p ∈ admLeFour k X, mainTermFour k p ≤ 1 / 2) :
    mainFour k X / 2 ≤ PairsSumFour k X - mainFour k X := by
  have hW : mainFour k X / 2 ≤ weightedCharSecondMomentFour k X :=
    sum_mainTerm_half_le_weighted167 (k := k) (X := X)
      (G := admLeFour k X) (Finset.Subset.refl _) hφ hm
  exact le_trans hW (weightedCharSecondMomentFour_le167 k X)

/-- **Factor-4 scale barrier (corrected quantity):** in the ∀-good regime,
`mainFour² ≤ N_X · (PairsSumFour − mainFour)`, i.e.
`4·(mainFour/2)² ≤ N_X · (PairsSumFour − mainFour)`.  The corrected
bound's right-hand side is at least four times the Phase 138 CS budget
`(mainFour/2)²`. -/
theorem sq_mainFour_le_card_mul_pairsSubMain168 {k : ℤ} {X : ℕ}
    (hφ : ∀ p ∈ admLeFour k X, 2 ≤ Nat.totient (ordFour p))
    (hm : ∀ p ∈ admLeFour k X, mainTermFour k p ≤ 1 / 2) :
    (mainFour k X) ^ 2 ≤
      ((admLeFour k X).card : ℝ) * (PairsSumFour k X - mainFour k X) := by
  have hmain_le : mainFour k X ≤ ((admLeFour k X).card : ℝ) / 2 := by
    calc mainFour k X = ∑ p ∈ admLeFour k X, mainTermFour k p := rfl
      _ ≤ ∑ _p ∈ admLeFour k X, (1 / 2 : ℝ) :=
          Finset.sum_le_sum (fun p hp => hm p hp)
      _ = ((admLeFour k X).card : ℝ) / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have hPm := half_mainFour_le_pairsSubMain168 hφ hm
  calc (mainFour k X) ^ 2 = (2 * mainFour k X) * (mainFour k X / 2) := by ring
    _ ≤ ((admLeFour k X).card : ℝ) * (mainFour k X / 2) :=
        mul_le_mul_of_nonneg_right (by linarith)
          (by linarith [mainFour_nonneg138 k X])
    _ ≤ ((admLeFour k X).card : ℝ) * (PairsSumFour k X - mainFour k X) :=
        mul_le_mul_of_nonneg_left hPm (by positivity)

/-- **Factor-4 scale barrier (weighted moment itself):** in the ∀-good
regime, `mainFour² ≤ N_X · W_X`.  The obstruction is not an artifact of
replacing `W_X` by `PairsSumFour − mainFour`. -/
theorem sq_mainFour_le_card_mul_weighted168 {k : ℤ} {X : ℕ}
    (hφ : ∀ p ∈ admLeFour k X, 2 ≤ Nat.totient (ordFour p))
    (hm : ∀ p ∈ admLeFour k X, mainTermFour k p ≤ 1 / 2) :
    (mainFour k X) ^ 2 ≤
      ((admLeFour k X).card : ℝ) * weightedCharSecondMomentFour k X := by
  have hmain_le : mainFour k X ≤ ((admLeFour k X).card : ℝ) / 2 := by
    calc mainFour k X = ∑ p ∈ admLeFour k X, mainTermFour k p := rfl
      _ ≤ ∑ _p ∈ admLeFour k X, (1 / 2 : ℝ) :=
          Finset.sum_le_sum (fun p hp => hm p hp)
      _ = ((admLeFour k X).card : ℝ) / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have hW : mainFour k X / 2 ≤ weightedCharSecondMomentFour k X :=
    sum_mainTerm_half_le_weighted167 (k := k) (X := X)
      (G := admLeFour k X) (Finset.Subset.refl _) hφ hm
  calc (mainFour k X) ^ 2 = (2 * mainFour k X) * (mainFour k X / 2) := by ring
    _ ≤ ((admLeFour k X).card : ℝ) * (mainFour k X / 2) :=
        mul_le_mul_of_nonneg_right (by linarith)
          (by linarith [mainFour_nonneg138 k X])
    _ ≤ ((admLeFour k X).card : ℝ) * weightedCharSecondMomentFour k X :=
        mul_le_mul_of_nonneg_left hW (by positivity)

/-- **Every nontrivial CS budget fails (corrected quantity):** in the
∀-good regime with `mainFour > 0`, for every `0 ≤ δ < 1`,
`N_X · (PairsSumFour − mainFour) ≤ (δ·mainFour)²` is false.  Hence the
corrected bound cannot yield `WeakSignedEquidFour168 k (1−δ)` via CS
for any `1−δ > 0` in this regime — in particular not the sharp
`SignedEquidHypFour` (`δ = 1/2`, factor `4`). -/
theorem not_card_mul_pairsSubMain_le_of_forall_good168 {k : ℤ} {X : ℕ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hφ : ∀ p ∈ admLeFour k X, 2 ≤ Nat.totient (ordFour p))
    (hm : ∀ p ∈ admLeFour k X, mainTermFour k p ≤ 1 / 2)
    (hmain : 0 < mainFour k X) :
    ¬ (((admLeFour k X).card : ℝ) * (PairsSumFour k X - mainFour k X) ≤
      (δ * mainFour k X) ^ 2) := by
  intro hle
  have hge := sq_mainFour_le_card_mul_pairsSubMain168 hφ hm
  have hlt1 : δ * mainFour k X < mainFour k X := by
    have h := mul_lt_mul_of_pos_right hδ1 hmain
    simpa using h
  have hlt : (δ * mainFour k X) ^ 2 < (mainFour k X) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hlt1)
      (show (0 : ℝ) < δ * mainFour k X + mainFour k X by
        have hnn : (0 : ℝ) ≤ δ * mainFour k X :=
          mul_nonneg hδ0 hmain.le
        linarith)]
  linarith

/-- **Every nontrivial CS budget fails (weighted moment itself):** same
statement with `B = W_X`. -/
theorem not_card_mul_weighted_le_of_forall_good168 {k : ℤ} {X : ℕ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hφ : ∀ p ∈ admLeFour k X, 2 ≤ Nat.totient (ordFour p))
    (hm : ∀ p ∈ admLeFour k X, mainTermFour k p ≤ 1 / 2)
    (hmain : 0 < mainFour k X) :
    ¬ (((admLeFour k X).card : ℝ) * weightedCharSecondMomentFour k X ≤
      (δ * mainFour k X) ^ 2) := by
  intro hle
  have hge := sq_mainFour_le_card_mul_weighted168 hφ hm
  have hlt1 : δ * mainFour k X < mainFour k X := by
    have h := mul_lt_mul_of_pos_right hδ1 hmain
    simpa using h
  have hlt : (δ * mainFour k X) ^ 2 < (mainFour k X) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hlt1)
      (show (0 : ℝ) < δ * mainFour k X + mainFour k X by
        have hnn : (0 : ℝ) ≤ δ * mainFour k X :=
          mul_nonneg hδ0 hmain.le
        linarith)]
  linarith

/-- **Subset form of the barrier (repairs the fixed small primes):** if
`G ⊆ admLeFour k X` is good (`φ_p ≥ 2`, `m_p ≤ 1/2` on `G`), carries
positive mass, and carries more than half the total main mass
(`mainFour < 2·Σ_{p∈G} m_p`), then the sharp CS budget
`N_X·W_X ≤ (mainFour/2)²` fails at `X`.  (For `G = {p > 5}` the
`φ_p ≥ 2` hypothesis is unconditional by Phase 167.) -/
theorem not_card_mul_weighted_le_of_good_subset168 {k : ℤ} {X : ℕ}
    {G : Finset ℕ}
    (hG : G ⊆ admLeFour k X)
    (hφ : ∀ p ∈ G, 2 ≤ Nat.totient (ordFour p))
    (hm : ∀ p ∈ G, mainTermFour k p ≤ 1 / 2)
    (hMpos : 0 < ∑ p ∈ G, mainTermFour k p)
    (hmainlt : mainFour k X < 2 * (∑ p ∈ G, mainTermFour k p)) :
    ¬ (((admLeFour k X).card : ℝ) * weightedCharSecondMomentFour k X ≤
      (mainFour k X / 2) ^ 2) := by
  intro hle
  set M : ℝ := ∑ p ∈ G, mainTermFour k p with hMdef
  have hW : M / 2 ≤ weightedCharSecondMomentFour k X :=
    sum_mainTerm_half_le_weighted167 hG hφ hm
  have hMle : M ≤ ((admLeFour k X).card : ℝ) / 2 := by
    calc M ≤ ∑ _p ∈ G, (1 / 2 : ℝ) := Finset.sum_le_sum hm
      _ = (G.card : ℝ) / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ((admLeFour k X).card : ℝ) / 2 := by
          have hcard : (G.card : ℝ) ≤ ((admLeFour k X).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hG
          linarith
  have hlt : mainFour k X / 2 < M := by linarith [hmainlt]
  have hMsq : (mainFour k X / 2) ^ 2 < M ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hlt)
      (show (0 : ℝ) < M + mainFour k X / 2 by
        have hnn : (0 : ℝ) ≤ mainFour k X := mainFour_nonneg138 k X
        linarith)]
  have hge : M ^ 2 ≤
      ((admLeFour k X).card : ℝ) * weightedCharSecondMomentFour k X := by
    calc M ^ 2 = (2 * M) * (M / 2) := by ring
      _ ≤ ((admLeFour k X).card : ℝ) * (M / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ ((admLeFour k X).card : ℝ) * weightedCharSecondMomentFour k X :=
          mul_le_mul_of_nonneg_left hW (by positivity)
  linarith

/-! ## Eventually-∀-good: what the defs give (and what they do not) -/

/-- `m_p ≤ 1/2` is definitionally `2ω_p ≤ φ_p` (for admissible `p`). -/
theorem mainTermFour_le_half_iff168 {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    mainTermFour k p ≤ 1 / 2 ↔
      2 * (omegaFour k p : ℝ) ≤ (Nat.totient (ordFour p) : ℝ) := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hφpos : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hdpos
  unfold mainTermFour
  rw [div_le_iff₀ hφpos]
  constructor <;> intro h <;> linarith

/-- **Order size bound:** for admissible `p`, `p < 4^{ordFour p}` (since
`p ∣ 4^{ord_p(4)} − 1`).  Hence `ordFour p` grows at least
logarithmically with `p`. -/
theorem lt_four_pow_ordFour168 {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    p < 4 ^ (ordFour p) := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hpow : (4 : ZMod p) ^ (ordFour p) = 1 :=
    (orderOf_dvd_iff_pow_eq_one).mp (dvd_refl _)
  have hcast : ((4 ^ (ordFour p) : ℕ) : ZMod p) = 1 := by
    have hcast' : ((4 ^ (ordFour p) : ℕ) : ZMod p) =
        (4 : ZMod p) ^ (ordFour p) := by push_cast; ring
    rw [hcast', hpow]
  have hmod : 4 ^ (ordFour p) ≡ 1 [MOD p] := by
    have h1 : ((1 : ℕ) : ZMod p) = 1 := by simp
    rw [← h1] at hcast
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hdvd : p ∣ 4 ^ (ordFour p) - 1 := by
    have h1le : (1 : ℕ) ≤ 4 ^ (ordFour p) := Nat.one_le_pow _ _ (by norm_num)
    exact (Nat.modEq_iff_dvd' h1le).mp hmod.symm
  have hpos : 0 < 4 ^ (ordFour p) - 1 := by
    have hle : (4 : ℕ) ^ 1 ≤ 4 ^ (ordFour p) :=
      Nat.pow_le_pow_right (by norm_num) hdpos
    simp at hle ⊢
    omega
  have hple := Nat.le_of_dvd hpos hdvd
  omega

/-- **Order upper bound:** `ordFour p ≤ (p−1)/2` for prime `p ≠ 2`
(Phase 12 `orderOf_four_dvd_half`), hence also `φ_p ≤ (p−1)/2`. -/
theorem ordFour_le168 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ordFour p ≤ (p - 1) / 2 := by
  have hpos : 0 < (p - 1) / 2 := by
    have h2 := hp.two_le
    omega
  exact Nat.le_of_dvd hpos (orderOf_four_dvd_half hp hp2)

/-- **Crude `ω_p` size bound:** for `4^p − k ≠ 0`,
`(p+1)^{ω_p} ≤ |4^p − k|` (distinct prime divisors `> p`, whose product
divides `|4^p − k|`). -/
theorem pow_succ_le_natAbs_four_pow_sub168 {k : ℤ} {p : ℕ}
    (hN : (4 : ℤ) ^ p - k ≠ 0) :
    (p + 1) ^ (omegaFour k p) ≤ ((4 : ℤ) ^ p - k).natAbs := by
  have hNpos : 0 < ((4 : ℤ) ^ p - k).natAbs := Int.natAbs_pos.mpr hN
  have hsub : bigPrimeDivsFour k p ⊆
      ((4 : ℤ) ^ p - k).natAbs.primeFactors := by
    intro q hq
    exact (Finset.mem_filter.mp hq).1
  have hprod_le : (∏ q ∈ bigPrimeDivsFour k p, q) ≤
      ((4 : ℤ) ^ p - k).natAbs :=
    Nat.le_of_dvd hNpos
      (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
        (Nat.prod_primeFactors_dvd _))
  have hpow_le : (p + 1) ^ (omegaFour k p) ≤
      ∏ q ∈ bigPrimeDivsFour k p, q := by
    unfold omegaFour
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun q hq => ?_)
    have hqgt : p < q := (Finset.mem_filter.mp hq).2.1
    omega
  exact le_trans hpow_le hprod_le

/-- Log form of the crude bound: `ω_p ≤ log_{p+1}(4^p + |k|)`, of size
`≍ p·log 4/log p` — far above any lower bound on `φ_p/2` obtainable
from `p < 4^{ordFour p}` and `φ_p ≤ ordFour p ≤ (p−1)/2` alone.  Hence
eventually-∀-good is not provable from these size bounds. -/
theorem omegaFour_le_log168 {k : ℤ} {p : ℕ} (hp1 : 1 ≤ p)
    (hN : (4 : ℤ) ^ p - k ≠ 0) :
    omegaFour k p ≤ Nat.log (p + 1) (4 ^ p + k.natAbs) := by
  have h1 := pow_succ_le_natAbs_four_pow_sub168 hN
  have hNle : ((4 : ℤ) ^ p - k).natAbs ≤ 4 ^ p + k.natAbs := by
    calc ((4 : ℤ) ^ p - k).natAbs
        ≤ ((4 : ℤ) ^ p).natAbs + k.natAbs := by
          rw [sub_eq_add_neg]
          calc ((4 : ℤ) ^ p + -k).natAbs
              ≤ ((4 : ℤ) ^ p).natAbs + (-k).natAbs :=
                Int.natAbs_add_le _ _
            _ = ((4 : ℤ) ^ p).natAbs + k.natAbs := by simp
      _ = 4 ^ p + k.natAbs := by simp [Int.natAbs_pow]
  exact Nat.le_log_of_pow_le (by omega) (le_trans h1 hNle)

/-! ## (Q2) Direct first-moment components -/

/-- The signed sum in double-sum form: the cast of `nuSumFour − mainFour`
equals `Σ_p Σ_{q∈big_p} φ_p⁻¹ Σ_{χ≠1} χ(a_p⁻¹)χ(q)` (Phase 24 identity
composed with Phase 25 `AvgCharSumFour_eq_double`). -/
theorem cast_nuSumFour_sub_mainFour_eq_double168 (k : ℤ) (X : ℕ) :
    (((nuSumFour k X - mainFour k X : ℝ)) : ℂ) =
      AvgCharDoubleSumFour k X := by
  rw [cast_nuSumFour_sub_mainFour_eq, AvgCharSumFour_eq_double]

/-- **Conductor-fibre regrouping of the signed kernel** (Phase 168, from
Phase 131a `sum_conductor_filter_eq_sum_primitive`): for `d ∣ ℓ` and
`a, q` coprime to `ℓ`,
`Σ_{χ mod ℓ, cond χ = d} χ(a⁻¹)χ(q)
 = Σ_{ψ prim. mod d} ψ(a⁻¹)ψ(q)`. -/
theorem sum_conductor_signedChar_eq168 {ℓ d a q : ℕ} [NeZero ℓ]
    (hd : d ∣ ℓ) (ha : a.Coprime ℓ) (hq : q.Coprime ℓ) :
    (∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ ℓ => χ.conductor = d),
        χ (((a : ZMod ℓ))⁻¹) * χ ((q : ZMod ℓ))) =
      ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
        ψ (((a : ZMod d))⁻¹) * ψ ((q : ZMod d)) := by
  have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · have hℓ0 : ℓ = 0 := by simpa using hd
      omega
    · exact hpos
  have : NeZero d := ⟨hdpos.ne'⟩
  have haℓ : IsUnit ((a : ZMod ℓ)) :=
    (ZMod.isUnit_iff_coprime a ℓ).mpr ha
  have had : IsUnit ((a : ZMod d)) :=
    (ZMod.isUnit_iff_coprime a d).mpr (ha.coprime_dvd_right hd)
  have htermℓ : ∀ χ : DirichletCharacter ℂ ℓ,
      χ (((a : ZMod ℓ))⁻¹) * χ ((q : ZMod ℓ)) =
        χ ((q : ZMod ℓ)) * (starRingEnd ℂ) (χ ((a : ZMod ℓ))) := by
    intro χ
    rw [conj_char_eq_inv_char χ haℓ, mul_comm]
  have htermd : ∀ ψ : DirichletCharacter ℂ d,
      ψ (((a : ZMod d))⁻¹) * ψ ((q : ZMod d)) =
        ψ ((q : ZMod d)) * (starRingEnd ℂ) (ψ ((a : ZMod d))) := by
    intro ψ
    rw [conj_char_eq_inv_char ψ had, mul_comm]
  calc (∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ ℓ => χ.conductor = d),
          χ (((a : ZMod ℓ))⁻¹) * χ ((q : ZMod ℓ)))
      = ∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ ℓ => χ.conductor = d),
          χ ((q : ZMod ℓ)) * (starRingEnd ℂ) (χ ((a : ZMod ℓ))) :=
        Finset.sum_congr rfl (fun χ _ => htermℓ χ)
    _ = ∑ ψ ∈ Finset.univ.filter
          (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
          ψ ((q : ZMod d)) * (starRingEnd ℂ) (ψ ((a : ZMod d))) :=
        sum_conductor_filter_eq_sum_primitive hd hq ha
    _ = ∑ ψ ∈ Finset.univ.filter
          (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
          ψ (((a : ZMod d))⁻¹) * ψ ((q : ZMod d)) :=
        Finset.sum_congr rfl (fun ψ _ => (htermd ψ).symm)

/-- **All-character signed kernel, summed over conductors:** for `a, q`
coprime to `ℓ ≥ 1`,
`Σ_{χ mod ℓ} χ(a⁻¹)χ(q) = Σ_{d∣ℓ} Σ_{ψ prim. mod d} ψ(a⁻¹)ψ(q)`. -/
theorem sum_all_signedChar_eq_sum_conductor168 {ℓ a q : ℕ} [NeZero ℓ]
    (ha : a.Coprime ℓ) (hq : q.Coprime ℓ) :
    (∑ χ : DirichletCharacter ℂ ℓ,
        χ (((a : ZMod ℓ))⁻¹) * χ ((q : ZMod ℓ))) =
      ∑ d ∈ ℓ.divisors,
        ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
          ψ (((a : ZMod d))⁻¹) * ψ ((q : ZMod d)) := by
  have hmaps : ∀ χ : DirichletCharacter ℂ ℓ,
      χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ ℓ)) →
        χ.conductor ∈ ℓ.divisors := fun χ _ =>
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne ℓ⟩
  calc (∑ χ : DirichletCharacter ℂ ℓ,
          χ (((a : ZMod ℓ))⁻¹) * χ ((q : ZMod ℓ)))
      = ∑ d ∈ ℓ.divisors, ∑ χ ∈ Finset.univ.filter
            (fun χ : DirichletCharacter ℂ ℓ => χ.conductor = d),
            χ (((a : ZMod ℓ))⁻¹) * χ ((q : ZMod ℓ)) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ d ∈ ℓ.divisors,
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            ψ (((a : ZMod d))⁻¹) * ψ ((q : ZMod d)) := by
        apply Finset.sum_congr rfl
        intro d hdmem
        exact sum_conductor_signedChar_eq168
          (Nat.mem_divisors.mp hdmem).1 ha hq

/-- **Group first-moment identity** (Phase 168; Phase 138 grouped
identity with the `χ(a⁻¹)` weight pulled out): for a fixed group
`(ℓ, a)` and `χ mod ℓ`, the double sum over the group with weight
`χ(a⁻¹)` equals `χ(a⁻¹)·Σ_q groupCoeffFour·χ(q)`.  The coefficient
depends on `(ℓ, a)` — this is the Q2 obstruction in miniature. -/
theorem group_signed_double_eq_coeff168 {k : ℤ} {X ℓ a : ℕ}
    (χ : DirichletCharacter ℂ ℓ) :
    (∑ p ∈ admGroupFour k X ℓ a, ∑ q ∈ bigPrimeDivsFour k p,
        χ (((a : ZMod ℓ))⁻¹) * χ ((q : ZMod ℓ))) =
      χ (((a : ZMod ℓ))⁻¹) *
        ∑ q ∈ (admGroupFour k X ℓ a).biUnion (fun p => bigPrimeDivsFour k p),
          (groupCoeffFour k X ℓ a q : ℂ) * χ ((q : ZMod ℓ)) := by
  calc (∑ p ∈ admGroupFour k X ℓ a, ∑ q ∈ bigPrimeDivsFour k p,
          χ (((a : ZMod ℓ))⁻¹) * χ ((q : ZMod ℓ)))
      = χ (((a : ZMod ℓ))⁻¹) *
          ∑ p ∈ admGroupFour k X ℓ a, ∑ q ∈ bigPrimeDivsFour k p,
            χ ((q : ZMod ℓ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
    _ = χ (((a : ZMod ℓ))⁻¹) *
          ∑ q ∈ (admGroupFour k X ℓ a).biUnion (fun p => bigPrimeDivsFour k p),
            (groupCoeffFour k X ℓ a q : ℂ) * χ ((q : ZMod ℓ)) := by
        rw [group_double_sum_eq_coeff_sum χ]

/-- **Conductor-regrouped coefficient (the Q2 barrier, made a definition):**
`Σ_{p : d∣ord_p(4), discLog_p ≡ A (mod d), q∣4^p−k} φ(ord_p(4))⁻¹`.
It depends on `(d, A, q)` jointly — no single sequence `a_q` feeds
Phase 133 `largeSieve_prim_sharp`, and per-`(d,A)` application pays the
`8(N+Q²)` factor per group (Phase 138 `group_coeff_largeSieve_le`). -/
noncomputable def conductorCoeff168 (k : ℤ) (X d A q : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X,
    if d ∣ ordFour p ∧ discLogFour k p ≡ A [MOD d] ∧
        q ∈ bigPrimeDivsFour k p then
      ((Nat.totient (ordFour p) : ℝ))⁻¹
    else 0

/-! ## Downstream weak terminal masters (any `c > 0` would suffice) -/

/-- **Generic weak-signed assembly:** `SectorSplitHypFour` +
`UBAveragedHypFour` + `AbcPow10` + weak signed (`c > 0`) ⟹ infinite.
(Phase 124 helper with the sharp `SignedEquidHypFour` replaced by
`WeakSignedEquidFour168 k c`; no nontrivial such `c` is discharged above.) -/
theorem A_infinite_of_UBAvg_abcPow10_weakSigned168 {k : ℤ} {c : ℝ} (hc : 0 < c)
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hk0 : k ≠ 0) (hkeven : Even k)
    (hsplit : SectorSplitHypFour k)
    (hUBAvg : UBAveragedHypFour k)
    (habc : AbcPow10)
    (hsigned : WeakSignedEquidFour168 k c) :
    (A k).Infinite := by
  have hden : SectorDensityHypFour k :=
    SectorDensityHypFour_of_SectorChebAvgHypFour hk1 hkm1 ⟨hsplit, hUBAvg⟩
  have htend : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop :=
    tendsto_sumInvPrimeFour_of_SectorDensityHypFour hden
  have hmain : Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop :=
    tendsto_mainFour_of_abcPow10_of_tendsto_sumInvPrimeFour hk0 habc htend
  have hnu : Filter.Tendsto (nuSumFour k) Filter.atTop Filter.atTop :=
    tendsto_nuSumFour_of_tendsto_mainFour_of_weakSigned168 hc hmain hsigned
  have hsol : (solutionSet k).Infinite :=
    solutionSet_infinite_of_tendsto_nuSumFour hkeven hk0 hnu
  rw [← solutionSet_eq_A hk1]
  exact hsol

/-- **Terminal master, weak-signed form:** `(A k).Infinite` from
`HrAll`, `DeltaBasePosFour`, `AveragedChebotarevHypFour`, `AbcPow10`,
and weak signed with any `c > 0` (all named/open; the weak signed input
is **not** discharged in this phase — Q1 shows CS cannot supply any
`c > 0` in the good regime, and Q2's direct route is blocked at
`conductorCoeff168`).  Proof: Phase 134 master steps with the weak
generic helper above in place of
`A_infinite_of_UBAvg_abcPow10_signed_of_sectorSplit`. -/
theorem A_infinite_of_terminal_weak168 {k : ℤ} {c : ℝ} (hc : 0 < c)
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hC : AveragedChebotarevHypFour k) (habc : AbcPow10)
    (hsigned : WeakSignedEquidFour168 k c) :
    (A k).Infinite := by
  have hcount := idealCountingHyp_KMN hk0
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk0) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp hk0 hcount
  have hsplit : SectorSplitHypFour k :=
    sectorSplitHypFour_of_deltaBasePosFour hk0 hHr hPIT hDelta
  have hUBAvg : UBAveragedHypFour k :=
    UBAveragedHypFour_of_averagedChebotarev hk0 hk1 hkm1 hC
  exact A_infinite_of_UBAvg_abcPow10_weakSigned168 hc hk1 hkm1 hk0 hkeven
    hsplit hUBAvg habc hsigned

/-- **Weak terminal corollary at `k = 6`** (finite checks discharged;
`AveragedChebotarevHypFour 6`, `AbcPow10`, and weak signed all open). -/
theorem A_six_infinite_terminal_weak168 {c : ℝ} (hc : 0 < c)
    (hC : AveragedChebotarevHypFour (6 : ℤ))
    (habc : AbcPow10)
    (hsigned : WeakSignedEquidFour168 (6 : ℤ) c) :
    (A (6 : ℤ)).Infinite :=
  A_infinite_of_terminal_weak168 hc (by norm_num) (by norm_num) (by norm_num)
    ⟨3, by norm_num⟩ (HrAll_of_HrOne hrOne_six) deltaBasePosFour_six
    hC habc hsigned

/-- **Weak terminal corollary at `k = 10`** (finite checks discharged;
all three analytic inputs open). -/
theorem A_ten_infinite_terminal_weak168 {c : ℝ} (hc : 0 < c)
    (hC : AveragedChebotarevHypFour (10 : ℤ))
    (habc : AbcPow10)
    (hsigned : WeakSignedEquidFour168 (10 : ℤ) c) :
    (A (10 : ℤ)).Infinite :=
  A_infinite_of_terminal_weak168 hc (by norm_num) (by norm_num) (by norm_num)
    ⟨5, by norm_num⟩ (HrAll_of_HrOne hrOne_ten) deltaBasePosFour_ten
    hC habc hsigned

end ProofGen.Erdos479
