module

public import ProofGen.Erdos479.Phase169AvgCheb
public import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Erdős Problem 479: Phase 170 — Refuting `AveragedChebotarevHypFour` at `ℓ = 3`

## Exact target (quoted)

`AveragedChebotarevHypFour` (`Phase134AvgChebotarev.lean:67-75`),
a definition taking `(k : ℤ)` with **no hypotheses on `k`**:

```
def AveragedChebotarevHypFour (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ (Finset.Icc 3 X).filter (fun ℓ : ℕ => ℓ.Prime ∧
        (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ)),
      (|((splitPrimesLe (M4 ℓ k) X).card : ℝ) -
          (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))| +
       |((splitPrimesLe (Mk ℓ k) X).card : ℝ) -
          (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))|)) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
```

So the refutation below is for **every** `k : ℤ` (no `k ≠ 0, ±1`
side conditions), matching the definition's quantifiers exactly.
Phase 169 proved the corrected (expansion) statement and this one
cannot both hold (`not_corrected_and_original169`,
`Phase169AvgCheb.lean:1273`), because at `ℓ = 3` the corrected
`M4` main term is `X/(6·logX)` while Phase 134's is `X/(9·logX)`.
This phase isolates the single fixed level `ℓ = 3` and proves:
`¬AveragedChebotarevHypFour k` follows from the clean lower bound
`ℓ3SplitLowerHyp170 k` on `splitPrimesLe (M4 3 k)` alone (Tier B),
and that lower bound follows from the *proved* mod-6 AP count
(Tier C, via Mathlib's PNT in APs) plus a named cubic character
sum bound over `j ∈ {1,2,4,5}` (the remaining obstruction).

## Mathlib search inventory (vendored Mathlib, this phase)

- **Dirichlet `L`-function nonvanishing on `Re s ≥ 1`: EXISTS.**
  `DirichletCharacter.LFunction_ne_zero_of_re_eq_one`
  (`Mathlib/NumberTheory/LSeries/Nonvanishing.lean:391`),
  `DirichletCharacter.LFunction_ne_zero_of_one_le_re` (`:404`),
  `DirichletCharacter.LFunction_apply_one_ne_zero` (`:412`).
- **Wiener–Ikehara: EXISTS, real non-negative coefficients only.**
  `WienerIkehara.tendsto_sum_div`
  (`Mathlib/NumberTheory/LSeries/WienerIkehara.lean:700`) requires
  `f : ℕ → ℝ` with `0 ≤ f`; `:693` is the `range` version.
- **PNT in arithmetic progressions: EXISTS, packaged.**
  `Nat.tendsto_card_prime_modEq_mul_log_div_atTop`
  (`Mathlib/NumberTheory/LSeries/WeakPNT.lean:157`) and
  `Nat.isEquivalent_card_prime_modEq` (`:166`); von Mangoldt AP
  form `ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop`
  (`:74`).  This discharges component (i) below with no separate
  `ψ(X, χ₃) = o(X)` argument needed (that statement is subsumed
  by the packaged AP-von-Mangoldt theorem).
- **Cubic / general power reciprocity: ABSENT.**  Grep for
  `EisensteinInt`, `CubicReciprocity`, `cubic.*reciproc` over
  `Mathlib/` returns no matches; `Eisenstein` hits are modular
  Eisenstein series and the polynomial Eisenstein criterion only.
  (Re-verified this phase; Phase 169 found the same.)
- **Chebotarev / Frobenius density for a fixed Galois extension:
  ABSENT.**  Grep for `Chebotarev` over `Mathlib/` returns no
  matches (only project definitions match); LeanSearch for
  "Chebotarev density" returns only ideal-counting asymptotics
  (`NumberField.Ideal.tendsto_norm_le_...`), not a splitting-prime
  density theorem.

## Gate outcome: Tier B proved; Tier C component (i) proved; (ii) pinpointed

1. **Tier B (proved):** `not_AveragedChebotarevHypFour_of_ℓ3SplitLowerHyp170`.
   From `AveragedChebotarevHypFour k`, `Finset.single_le_sum` at
   `ℓ = 3` (non-negative summands) gives
   `|splitM4(3,k)(X) − X/(9·logX)| ≤ C·X/(logX)²` for all large `X`,
   hence `splitM4(3,k)(X) ≤ X/(9·logX) + C·X/(logX)²`.  The named
   lower bound `ℓ3SplitLowerHyp170 k`,
   `splitM4(3,k)(X) ≥ (1/6 − 1/100)·X/logX` eventually, contradicts
   this since `1/6 − 1/100 − 1/9 = 41/900 > 0` while
   `C·X/(logX)² = (C/logX)·(X/logX)` is eventually smaller.
2. **Tier C(i) (proved, unconditional):** the AP count in the
   Phase 169 expansion at `ℓ = 3`,
   `apFinset169 X 3 (E4' 3 k)` (primes `p ≤ X`, `p ∉ E4' 3 k`,
   `6 ∣ p − 1`), satisfies
   `Tendsto (fun X => card · log X / X) atTop (𝓝 (1/2))`
   (`tendsto_apFinset169_three170`, for `k ≠ 0`), by Mathlib's
   PNT in APs at modulus `6`, residue `1` (`φ(6) = 2`), minus at
   most `|E4' 3 k| ≤ 2` exceptional primes (`E4'_subset`, Phase 97).
   Corollary: eventually `card ≥ (1/2 − 1/100)·X/logX`
   (`apFinset169_three_card_lower170`).  Hence
   `(1/6)·(2·APcount) ~ X/(6·logX)`, as required.
3. **Tier C(ii) (pinpointed obstruction):** the cubic sums
   `S_j = kummerCharSum169 X 3 4 (E4' 3 k) j` for `j ∈ {1,2,4,5}`
   in `elemSplit_M4_complex169` at `ℓ = 3` (specialized in
   `elemSplit_M4_three170` below).  The proved reduction
   `splitM4_three_ge170` shows
   `splitM4(3,k)(X) ≥ APcount/3 − (Σ_{j∈{1,2,4,5}} ‖S_j‖)/6`,
   so (i) plus the named bound `CubicCharSumSmall170 k`,
   `Σ‖S_j‖ ≤ (1/25)·X/logX` eventually, yields
   `ℓ3SplitLowerHyp170 k` (coefficients:
   `(49/100)/3 − (1/25)/6 = 47/300 = 1/6 − 1/100`), and hence
   `¬AveragedChebotarevHypFour k`
   (`not_AveragedChebotarevHypFour_of_cubic170`, for `k ≠ 0`).
   Bounding `S_j = o(X/logX)` is the cubic-residue equidistribution
   of `2` (equivalently `4`) modulo `p ≡ 1 (mod 6)` primes:
   split primes of the fixed field `ℚ(ζ₃, ∛2)`.  No Mathlib
   cubic reciprocity in `ℚ(ζ₃)` and no Chebotarev density exist
   to dualize it (inventory above); and no finite modulus
   determines it — e.g. `p = 7` and `p = 43` are both `≡ 7 (mod 9)`
   and `≡ 1 (mod 6)`, but `2` is not a cubic residue mod `7`
   (`2² = 4 ≠ 1`) while it is mod `43` (`2¹⁴ ≡ 1`), see
   `two_pow_..._170` below.  Wiener–Ikehara in Mathlib applies
   only to non-negative *real* coefficient functions, so it does
   not directly bound the complex-valued sums `S_j`.

Tier A (unconditional `¬AveragedChebotarevHypFour k` for all `k`)
is therefore blocked exactly at the cubic sums `S_j`; the
`ℓ = 3`-term contradiction itself is unconditional modulo the
named lower bound.  `AveragedChebotarevHypFour` is not weakened
anywhere, and no infinitude is claimed.  Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## Tier B: the `ℓ = 3` term refutes `AveragedChebotarevHypFour` -/

/-- **Named `ℓ = 3` split lower bound (Phase 170; open in general,
the exact input refuted below):** eventually the split-prime count
of `M4 3 k` is at least `(1/6 − 1/100)·X/logX`.  This is the form
the Phase 169 expansion at `ℓ = 3` predicts: `(1/6)(2·APcount)`
with `APcount ~ X/(2·logX)` gives `X/(6·logX)`, and the cubic
sums `S_j` (`j ≠ 0, 3`) are expected to be `o(X/logX)`.  No
hypothesis on `k`, matching `AveragedChebotarevHypFour`. -/
def ℓ3SplitLowerHyp170 (k : ℤ) : Prop :=
  ∃ X₁ : ℕ, ∀ X ≥ X₁,
    (1 / 6 - 1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
      ((splitPrimesLe (M4 3 k) X).card : ℝ)

/-- **Tier B headline (proved):** under the named lower bound
`ℓ3SplitLowerHyp170 k`, `AveragedChebotarevHypFour k` is false,
for every `k : ℤ` (no side hypotheses, matching the definition).
Proof: single term `ℓ = 3` via `Finset.single_le_sum`
(Phase 169 `hmem` pattern at `:1300-1315`), giving
`|splitM4(3,k)(X) − X/(9·logX)| ≤ C·X/(logX)²`; the lower bound
gives `splitM4(3,k)(X) − X/(9·logX) ≥ (41/900)·X/logX`
(since `1/6 − 1/100 − 1/9 = 41/900`), contradicting
`C/logX < 41/900` for large `X`. -/
theorem not_AveragedChebotarevHypFour_of_ℓ3SplitLowerHyp170 (k : ℤ)
    (hlow : ℓ3SplitLowerHyp170 k) :
    ¬ AveragedChebotarevHypFour k := by
  rintro ⟨C, hC, X₀, hbound⟩
  obtain ⟨X₁, hX₁⟩ := hlow
  obtain ⟨Xlog, hlog⟩ := exists_forall_log_ge (900 * C / 41 + 1)
  set X : ℕ := max (max X₀ X₁) (max Xlog 16) with hXdef
  have hX0 : X₀ ≤ X := le_trans (le_max_left X₀ X₁) (le_max_left _ _)
  have hX1 : X₁ ≤ X := le_trans (le_max_right X₀ X₁) (le_max_left _ _)
  have hXlog : Xlog ≤ X := le_trans (le_max_left Xlog 16) (le_max_right _ _)
  have hX16 : 16 ≤ X := le_trans (le_max_right Xlog 16) (le_max_right _ _)
  have hlogX : 900 * C / 41 + 1 ≤ Real.log (X : ℝ) := hlog X hXlog
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX3 : 3 ≤ X := by omega
  have hsqrt4 : (4 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have h16 : (4 : ℝ) = Real.sqrt 16 := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h16]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hX16)
  have h3mem_log : (3 : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    have h1le : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
    calc (3 : ℝ) ≤ 4 * 1 := by norm_num
      _ ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
          mul_le_mul hsqrt4 h1le (by norm_num) (Real.sqrt_nonneg _)
  have h3mem_AC : 3 ∈ (Finset.Icc 3 X).filter (fun ℓ : ℕ => ℓ.Prime ∧
      (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 3, hX3⟩,
      by norm_num, h3mem_log⟩
  set sc : ℝ := ((splitPrimesLe (M4 3 k) X).card : ℝ) with hscdef
  have hterm : |sc - (X : ℝ) / ((3 : ℝ) ^ 2 * Real.log (X : ℝ))| ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have hle := Finset.single_le_sum
      (f := fun ℓ => |(((splitPrimesLe (M4 ℓ k) X).card : ℝ)) -
          (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))| +
        |(((splitPrimesLe (Mk ℓ k) X).card : ℝ)) -
          (X : ℝ) / ((ℓ : ℝ) ^ 2 * Real.log (X : ℝ))|)
      (fun ℓ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) h3mem_AC
    refine le_trans ?_ (le_trans hle (hbound X hX0))
    push_cast
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hlowX : (1 / 6 - 1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤ sc :=
    hX₁ X hX1
  have heq9 : (X : ℝ) / ((3 : ℝ) ^ 2 * Real.log (X : ℝ)) =
      (1 / 9) * ((X : ℝ) / Real.log (X : ℝ)) := by
    field_simp [hlogpos.ne']
    norm_num
  have heq47 : (1 / 6 - 1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) =
      (47 / 300) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
  have hge : (41 / 900 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) ≤
      |sc - (X : ℝ) / ((3 : ℝ) ^ 2 * Real.log (X : ℝ))| := by
    refine le_trans ?_ (le_abs_self _)
    rw [heq9]
    rw [heq47] at hlowX
    linarith
  have hfrac : C / Real.log (X : ℝ) < 41 / 900 := by
    rw [div_lt_iff₀ hlogpos]
    linarith
  have hlt : C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 <
      (41 / 900 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) := by
    have heq1 : C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
        (C / Real.log (X : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by
      field_simp [hlogpos.ne']
    rw [heq1]
    exact mul_lt_mul_of_pos_right hfrac (div_pos hXpos hlogpos)
  linarith [hge, hterm, hlt]

/-! ## Tier C(i): the mod-6 AP count at `ℓ = 3` (unconditional) -/

/-- Primes `p ≤ X` with `p ≡ 1 [MOD 6]` (the Mathlib PNT-in-AP
finset at `q = 6`, `a = 1`). -/
def apMod6Finset170 (X : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 X).filter (fun p => p.Prime ∧ p ≡ 1 [MOD 6])

theorem mem_apMod6Finset170 {X p : ℕ} :
    p ∈ apMod6Finset170 X ↔
      0 < p ∧ p ≤ X ∧ p.Prime ∧ p ≡ 1 [MOD 6] := by
  simp only [apMod6Finset170, Finset.mem_filter, Finset.mem_Ioc, and_assoc]

/-- **Exception comparison:** the mod-6 AP count exceeds the
Phase 169 AP count `apFinset169 X 3 (E4' 3 k)` by at most the
exceptions `|E4' 3 k| ≤ 2` (for `k ≠ 0`). -/
theorem card_apMod6Finset170_le {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    (apMod6Finset170 X).card ≤
      (apFinset169 X 3 (E4' 3 k)).card + 2 := by
  have hsub : apMod6Finset170 X ⊆ apFinset169 X 3 (E4' 3 k) ∪ E4' 3 k := by
    intro p hp
    obtain ⟨-, hpX, hpprime, hmod⟩ := mem_apMod6Finset170.mp hp
    by_cases hpE : p ∈ E4' 3 k
    · exact Finset.mem_union_right _ hpE
    · refine Finset.mem_union_left _ (mem_apFinset169.mpr
        ⟨hpprime.two_le, hpX, hpprime, hpE, ?_⟩)
      have hpm : p % 6 = 1 := hmod
      omega
  have hE2 : (E4' 3 k).card ≤ 2 := by
    calc (E4' 3 k).card ≤ ({2, 3} : Finset ℕ).card :=
          Finset.card_le_card (E4'_subset (by norm_num) hk)
      _ = 2 := by decide
  calc (apMod6Finset170 X).card
      ≤ (apFinset169 X 3 (E4' 3 k) ∪ E4' 3 k).card :=
        Finset.card_le_card hsub
    _ ≤ (apFinset169 X 3 (E4' 3 k)).card + (E4' 3 k).card :=
        Finset.card_union_le _ _
    _ ≤ (apFinset169 X 3 (E4' 3 k)).card + 2 := Nat.add_le_add_left hE2 _

/-- **Mathlib PNT in APs at modulus 6, residue 1, along naturals:**
`#{p ≤ X : p ≡ 1 (6)} · log X / X → 1/φ(6) = 1/2`.
Directly `Nat.tendsto_card_prime_modEq_mul_log_div_atTop`
(`WeakPNT.lean:157`) composed with `ℕ → ℝ`. -/
theorem tendsto_apMod6Finset170_mul_log_div :
    Filter.Tendsto
      (fun X : ℕ => ((apMod6Finset170 X).card : ℝ) * Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 2)) := by
  have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop
    (q := 6) (a := 1) (by decide)).comp tendsto_natCast_atTop_atTop
  have htot : Nat.totient 6 = 2 := by decide
  simpa only [apMod6Finset170, Nat.floor_natCast, htot, Function.comp_def,
    Nat.cast_ofNat, one_div] using h

/-- **Tier C(i) main (unconditional, `k ≠ 0`):** the Phase 169 AP
count at `ℓ = 3` satisfies `card · log X / X → 1/2`.  Proof: the
mod-6 AP tendsto above, minus a difference of at most `2`
exceptions (`card_apMod6Finset170_le`), whose contribution
`≤ 2·log X / X → 0` by `Real.isLittleO_log_id_atTop`. -/
theorem tendsto_apFinset169_three170 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => ((apFinset169 X 3 (E4' 3 k)).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 2)) := by
  have hdiff_bound : ∀ X : ℕ,
      (0 : ℝ) ≤ ((apMod6Finset170 X).card : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) ∧
        ((apMod6Finset170 X).card : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) ≤ 2 := by
    intro X
    have hle : (apMod6Finset170 X).card ≤
        (apFinset169 X 3 (E4' 3 k)).card + 2 :=
      card_apMod6Finset170_le hk X
    have hnn : (apFinset169 X 3 (E4' 3 k)).card ≤ (apMod6Finset170 X).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨-, hpX, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
      refine mem_apMod6Finset170.mpr ⟨hpprime.pos, hpX, hpprime, ?_⟩
      have hppos : 0 < p := hpprime.pos
      obtain ⟨c, hc⟩ := hdvd
      have hpm : p % 6 = 1 := by omega
      exact hpm
    constructor
    · have hR : (((apFinset169 X 3 (E4' 3 k)).card : ℝ)) ≤
          ((apMod6Finset170 X).card : ℝ) := by exact_mod_cast hnn
      linarith
    · have hR : ((apMod6Finset170 X).card : ℝ) ≤
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ) + 2 := by
        exact_mod_cast hle
      linarith
  have hlogdiv : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hdiff : Filter.Tendsto
      (fun X : ℕ => (((apMod6Finset170 X).card : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ)) *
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
      have hle2 : (((apMod6Finset170 X).card : ℝ) -
            ((apFinset169 X 3 (E4' 3 k)).card : ℝ)) *
          Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right (hdiff_bound X).2 hlognn
      calc (((apMod6Finset170 X).card : ℝ) -
              ((apFinset169 X 3 (E4' 3 k)).card : ℝ)) *
            Real.log (X : ℝ) / (X : ℝ)
          ≤ (2 * Real.log (X : ℝ)) / (X : ℝ) :=
            div_le_div_of_nonneg_right hle2 hXpos.le
        _ = 2 * (Real.log (X : ℝ) / (X : ℝ)) := by ring
  have hsub := tendsto_apMod6Finset170_mul_log_div.sub hdiff
  have hsub' : Filter.Tendsto
      (fun X : ℕ => ((apMod6Finset170 X).card : ℝ) * Real.log (X : ℝ) / (X : ℝ) -
        (((apMod6Finset170 X).card : ℝ) -
          ((apFinset169 X 3 (E4' 3 k)).card : ℝ)) *
          Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 2)) := by
    simpa using hsub
  refine hsub'.congr (fun X => ?_)
  ring

/-- **Tier C(i) corollary (unconditional, `k ≠ 0`):** eventually
`apFinset169 X 3 (E4' 3 k)` has at least `(1/2 − 1/100)·X/logX`
elements. -/
theorem apFinset169_three_card_lower170 {k : ℤ} (hk : k ≠ 0) :
    ∃ X₁ : ℕ, ∀ X ≥ X₁,
      (1 / 2 - 1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
        ((apFinset169 X 3 (E4' 3 k)).card : ℝ) := by
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      (49 / 100 : ℝ) < ((apFinset169 X 3 (E4' 3 k)).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ) :=
    (tendsto_apFinset169_three170 hk).eventually
      (Ioi_mem_nhds (by norm_num : (49 / 100 : ℝ) < 1 / 2))
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    (hev.and (Filter.eventually_ge_atTop 2))
  refine ⟨max X₁ 2, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hgt, -⟩ := hX₁ X hX1
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have heq1 : (1 / 2 - 1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) =
      ((49 / 100 : ℝ) * (X : ℝ)) / Real.log (X : ℝ) := by ring
  rw [heq1, div_le_iff₀ hlogpos]
  have hgt2 : (49 / 100 : ℝ) * (X : ℝ) <
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) * Real.log (X : ℝ) := by
    have h := (lt_div_iff₀ hXpos).mp hgt
    linarith [h]
  linarith [hgt2]

/-! ## Tier C(ii): `ℓ = 3` expansion and the cubic-sum reduction -/

/-- The nonprincipal index set at `ℓ = 3` for `M4`:
`((range 6).erase 0).erase 3 = {1, 2, 4, 5}`. -/
theorem erase_range6_170 :
    ((Finset.range (2 * 3)).erase 0).erase 3 = {1, 2, 4, 5} := by decide

/-- **`ℓ = 3` specialization of `elemSplit_M4_complex169`:**
the nonexceptional split count of `M4 3 k` is
`(1/3)·(AP count) + (1/6)·Σ_{j∈{1,2,4,5}} S_j`, where
`S_j = kummerCharSum169 X 3 4 (E4' 3 k) j` are the cubic sums
(`j = 0` and `j = 3` are both principal since `4` is a square). -/
theorem elemSplit_M4_three170 {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    (((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ) : ℂ) =
      (((apFinset169 X 3 (E4' 3 k)).card : ℝ) : ℂ) * (((3 : ℝ)⁻¹ : ℝ) : ℂ) +
        (6 : ℂ)⁻¹ * ∑ j ∈ ({1, 2, 4, 5} : Finset ℕ),
          kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) j := by
  have h := elemSplit_M4_complex169 (show Nat.Prime 3 by norm_num) hk X
  rw [erase_range6_170] at h
  rw [h]
  push_cast
  ring

/-- **Proved reduction (unconditional):** if the AP count is at
least `A` and `Σ_{j∈{1,2,4,5}} ‖S_j‖ ≤ B`, then
`splitM4(3,k)(X) ≥ A/3 − B/6`.  Via `elemSplit_M4_three170`,
taking real parts and using `−‖ΣS_j‖/6 ≤ Re(ΣS_j/6)`, plus the
non-negative exceptional split primes.  This is the exact
interface between Tier C(i) (proved) and Tier C(ii) (open). -/
theorem splitM4_three_ge170 {k : ℤ} (hk : k ≠ 0) (X : ℕ) {A B : ℝ}
    (hA : A ≤ ((apFinset169 X 3 (E4' 3 k)).card : ℝ))
    (hB : (∑ j ∈ ({1, 2, 4, 5} : Finset ℕ),
      ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) j‖) ≤ B) :
    A / 3 - B / 6 ≤ ((splitPrimesLe (M4 3 k) X).card : ℝ) := by
  have hexp := elemSplit_M4_three170 hk X
  have hsplit : ((splitPrimesLe (M4 3 k) X).card : ℝ) =
      (((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ)) +
        (((splitPrimesLe (M4 3 k) X ∩ E4' 3 k).card : ℝ)) := by
    have h := Finset.card_sdiff_add_card_inter
      (splitPrimesLe (M4 3 k) X) (E4' 3 k)
    exact_mod_cast h.symm
  set apC : ℝ := ((apFinset169 X 3 (E4' 3 k)).card : ℝ) with hapC
  set elemC : ℝ := ((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ) with helemC
  set Ssum : ℂ := ∑ j ∈ ({1, 2, 4, 5} : Finset ℕ),
    kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) j with hSsum
  have hre : elemC = apC / 3 + ((6 : ℂ)⁻¹ * Ssum).re := by
    have hexp2 : ((elemC : ℝ) : ℂ) =
        ((apC / 3 : ℝ) : ℂ) + (6 : ℂ)⁻¹ * Ssum := by
      rw [hexp]
      push_cast
      ring
    have h := congrArg Complex.re hexp2
    simp only [Complex.add_re, Complex.ofReal_re] at h
    exact h
  have hnormS : ‖Ssum‖ ≤ B :=
    le_trans (norm_sum_le _ _) hB
  have hnorm6 : ‖(6 : ℂ)⁻¹ * Ssum‖ ≤ B / 6 := by
    have h6 : ‖(6 : ℂ)⁻¹‖ = 1 / 6 := by norm_num
    rw [norm_mul, h6]
    have hBnn : (0 : ℝ) ≤ B :=
      le_trans (Finset.sum_nonneg fun j _ => norm_nonneg _) hB
    calc (1 / 6 : ℝ) * ‖Ssum‖ ≤ (1 / 6) * B :=
          mul_le_mul_of_nonneg_left hnormS (by norm_num)
      _ = B / 6 := by ring
  have hre_lb : -(B / 6) ≤ ((6 : ℂ)⁻¹ * Ssum).re := by
    have h1 := Complex.abs_re_le_norm ((6 : ℂ)⁻¹ * Ssum)
    have h2 := neg_abs_le (((6 : ℂ)⁻¹ * Ssum).re)
    linarith [hnorm6, h1, h2]
  have hexcnn : (0 : ℝ) ≤
      (((splitPrimesLe (M4 3 k) X ∩ E4' 3 k).card : ℝ)) :=
    Nat.cast_nonneg _
  linarith [hre, hre_lb, hsplit, hA, hexcnn]

/-- **Named cubic character-sum bound (Phase 170; OPEN — the
Tier C(ii) obstruction):** eventually
`Σ_{j∈{1,2,4,5}} ‖kummerCharSum169 X 3 4 (E4' 3 k) j‖ ≤
(1/25)·X/logX`.  The expected truth is `o(X/logX)` (cubic
residues of `2` equidistribute over `p ≡ 1 (mod 6)`); no such
bound is in Mathlib (no cubic reciprocity, no Chebotarev
density — see file header). -/
def CubicCharSumSmall170 (k : ℤ) : Prop :=
  ∃ X₁ : ℕ, ∀ X ≥ X₁,
    (∑ j ∈ ({1, 2, 4, 5} : Finset ℕ),
      ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) j‖) ≤
      (1 / 25 : ℝ) * (X : ℝ) / Real.log (X : ℝ)

/-- **Bridge (proved):** Tier C(i) (unconditional AP lower bound)
plus the named cubic bound `CubicCharSumSmall170 k` yields
`ℓ3SplitLowerHyp170 k`, with coefficients
`(49/100)/3 − (1/25)/6 = 47/300 = 1/6 − 1/100`. -/
theorem ℓ3SplitLowerHyp170_of_cubic {k : ℤ} (hk : k ≠ 0)
    (hcub : CubicCharSumSmall170 k) :
    ℓ3SplitLowerHyp170 k := by
  obtain ⟨Xa, hA⟩ := apFinset169_three_card_lower170 hk
  obtain ⟨Xc, hC⟩ := hcub
  refine ⟨max Xa Xc, fun X hX => ?_⟩
  have hXa : Xa ≤ X := le_trans (le_max_left _ _) hX
  have hXc : Xc ≤ X := le_trans (le_max_right _ _) hX
  have hge := splitM4_three_ge170 hk X (hA X hXa) (hC X hXc)
  have heq : ((1 / 2 - 1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) / 3 -
        ((1 / 25 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) / 6 =
      (1 / 6 - 1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by ring
  rw [heq] at hge
  exact hge

/-- **Tier B headline via the cubic bound (proved, conditional
on the named `CubicCharSumSmall170 k`; `k ≠ 0`):**
`¬AveragedChebotarevHypFour k`. -/
theorem not_AveragedChebotarevHypFour_of_cubic170 {k : ℤ} (hk : k ≠ 0)
    (hcub : CubicCharSumSmall170 k) :
    ¬ AveragedChebotarevHypFour k :=
  not_AveragedChebotarevHypFour_of_ℓ3SplitLowerHyp170 k
    (ℓ3SplitLowerHyp170_of_cubic hk hcub)

/-- **Pinpoint evidence (finite checks):** `2` is a cubic residue
mod `43`: `2^14 = 16384 ≡ 1 (mod 43)`, while `43 ≡ 7 (mod 9)`. -/
theorem two_pow_fourteen_mod43_eq_one170 : (2 : ZMod 43) ^ 14 = 1 := by
  decide

/-- **Pinpoint evidence (finite checks):** `2` is not a cubic
residue mod `7`: `2^2 = 4 ≢ 1 (mod 7)`, while `7 ≡ 7 (mod 9)`.
Together with `two_pow_fourteen_mod43_eq_one170`, no congruence
condition mod `9` (in particular no fixed-modulus Dirichlet
character argument) can decide cubic residuacity of `2` at
primes `≡ 1 (mod 6)` — the `S_j` genuinely need cubic
reciprocity / Chebotarev for `ℚ(ζ₃, ∛2)`. -/
theorem two_pow_two_mod7_ne_one170 : (2 : ZMod 7) ^ 2 ≠ 1 := by
  decide

end ProofGen.Erdos479
