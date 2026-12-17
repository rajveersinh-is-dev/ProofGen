module

public import ProofGen.Erdos479.Phase221MediumL
public import ProofGen.Erdos479.Phase221DyadicCS
public import ProofGen.Erdos479.Phase221DedekindRate

/-!
# Erdős Problem 479: Phase 222 — small and large tranches (Kummer round 4)

## The two Phase 221 companion definitions, checked exactly

`SmallTranche221 k` and `LargeTranche221 k` (`Phase221MediumL.lean:152-167`)
are the *card* statements

```
∃ C > 0, ∃ X₀, ∀ X ≥ X₀,
  ∑ ℓ ∈ smallRange221 X, kummerSignedDev220 X ℓ k ≤ C·X/(log X)²
```
(resp. `largeRange221`), where `kummerSignedDev220`
(`Phase220Canonical.lean:476-480`) is the sum of two *card* deviations
`|N₁ - N/ℓ| + |N_k - N/(2ℓ)|`, `N` the AP count `apFinset169_card_le172`
bound `N ≤ X/(2ℓ)+1`, `N₁`/`N_k` the nonexceptional split counts.

## Verdicts (statement integrity — two sketched implications do not hold as stated)

1. **Small tranche from `DedekindNZHyp221`: NOT derivable as sketched.**
   `DedekindNZHyp221` (`Phase221DedekindRate.lean:409-414`) controls only
   the `M4` field, only the *weighted* count `psiK`, only for
   `(ℓ:ℝ) ≤ (log X)^A` with `0 < A < 1/4` (its proved consequence
   `thetaSplitK_M4_dev_le_of_dedekindNZ221 :423` and summed form `:550`
   are `thetaSplitK` statements).  `SmallTranche221` needs (a) both fields
   `M4` *and* `Mk`, (b) unweighted card deviations, (c) the boundary
   `ℓ < (log X)^{1/4}` (no fixed `A < 1/4` covers it).  The missing
   theta↔card conversion is R5 of Phase 221 DedekindRate's header
   (`:50`, open) and the `Mk` analogue is absent.  What is proved here:
   the theta fragment at `A = 1/5` (`thetaSmall_of_dedekindNZ221_222`,
   direct from `:550`), and `SmallTranche221` from the strengthened
   card-form hypothesis `DedekindNZ222` below (the output a Newman
   argument would have to produce *after* R5, for both fields, at
   `A = 1/4`), via a level count.  `DedekindNZ222` is **named/open**.

2. **Large tranche unconditionally from a "tail bound": NOT available.**
   Per level the best trivial bound is `dev_ℓ ≤ X/ℓ + 2`
   (`kummerSignedDev220_le222` below, from `dev_ℓ ≤ diagCount221`).
   Summed over `ℓ > (log X)^{1/2}` this is `X·(1 + log ⌊√X log X⌋) + O(√X log X)`
   (`sum_large_dev_le_trivial222`): the gap to `X/(log X)²` is a factor
   `≍ (log X)³`.  The in-tree tail that *does* have the right scale,
   Phase 129's summed small-order bound
   (`sum_splitPrimesLe_M4_sdiff_le`, `Phase129TailCount.lean:555`), is over
   levels `ℓ > √X·log X`, i.e. *outside* `levelRange169` (empty here);
   at `ℓ > √X` (multiplicity one, `:396`) it gives only `O(X)`.  No
   `|s|(2ℓ)^{-σ}/σ`-type bound for `kummerSignedDev220` exists in tree.
   What is proved here: `LargeTranche221` from the large-range dyadic
   `χ²` hypothesis `LargeChiSqHyp222` (Cauchy–Schwarz in `j` then in `ℓ`,
   reusing Phase 221 DyadicCS), and `LargeChiSqHyp222` from the global
   `DyadicChiSqHyp221` by monotonicity.  Both hypotheses are
   **named/open**; the unconditional large tranche is not claimed.

3. **Assembly.** With the medium tranche from a medium-range dyadic
   `χ²` hypothesis (same generic lemma), the three tranches assemble to
   `KummerSignedRemainder220` by the exact partition
   `sum_levelRange221_eq` (`KummerSignedRemainder220_of_tranches222`).
   Erdős 479 remains open; nothing here proves infinitude.

## Tier summary

- Tier A (unconditional): `kummerSignedDev220_le_diag222`,
  `kummerSignedDev220_le222`, `sum_large_dev_le_trivial222`,
  `smallRange221_card_le222`, `largeChiSqHyp222_of_dyadicChiSq221`.
- Tier B (conditional, hypotheses named): `smallTranche_of_dedekindNZ222`,
  `thetaSmall_of_dedekindNZ221_222`, `largeTranche_of_largeChiSq222`,
  `mediumTranche_of_mediumChiSq222`, `KummerSignedRemainder220_of_tranches222`.
- Named/open (stated, not proved): `DedekindNZ222`, `MediumChiSqHyp222`,
  `LargeChiSqHyp222`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## Level-range membership helpers -/

theorem mem_smallRange221 {X ℓ : ℕ} :
    ℓ ∈ smallRange221 X ↔ ℓ ∈ levelRange169 X ∧ smallPred221 X ℓ :=
  Finset.mem_filter

theorem mem_largeRange221 {X ℓ : ℕ} :
    ℓ ∈ largeRange221 X ↔ ℓ ∈ levelRange169 X ∧ largePred221 X ℓ :=
  Finset.mem_filter

theorem mem_mediumRange221 {X ℓ : ℕ} :
    ℓ ∈ mediumRange221 X ↔ ℓ ∈ levelRange169 X ∧ mediumPred221 X ℓ :=
  Finset.mem_filter

/-! ## Per-level trivial bound for the signed deviation -/

/-- Split-card ≤ AP-card, `M4` form, as reals. -/
theorem splitCardM4_le_apCard222 {X ℓ : ℕ} {k : ℤ} (hℓ : ℓ.Prime) (hk : k ≠ 0) :
    (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) ≤
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) := by
  rw [splitPrimesLe_M4_sdiff_eq169 hℓ hk X]
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

/-- Split-card ≤ AP-card, `Mk` form, as reals. -/
theorem splitCardMk_le_apCard222 {X ℓ : ℕ} {k : ℤ} (hℓ : ℓ.Prime) (hk : k ≠ 0) :
    (((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℝ)) ≤
      ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) := by
  rw [splitPrimesLe_Mk_sdiff_eq169 hℓ hk X]
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

/-- `a/b ≤ a` for `a ≥ 0`, `1 ≤ b` (real form used for `A/ℓ`, `A/(2ℓ)`). -/
theorem div_le_self222 {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) : a / b ≤ a := by
  have hb0 : (0 : ℝ) < b := by linarith
  rw [div_le_iff₀ hb0]
  nlinarith [mul_nonneg ha (show (0 : ℝ) ≤ b - 1 by linarith)]

/-- **Per-level trivial bound (Tier A):** `kummerSignedDev220 X ℓ k ≤
diagCount221 X ℓ k` (the summed AP counts).  Each component
`|S - A/ℓ|` resp. `|S - A/(2ℓ)|` is at most `A`: both `S ≤ A`
(split finset is a filter of the AP finset) and `A/ℓ, A/(2ℓ) ≤ A`. -/
theorem kummerSignedDev220_le_diag222 {X ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) :
    kummerSignedDev220 X ℓ k ≤ diagCount221 X ℓ k := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.pos
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have h2ℓ1 : (1 : ℝ) ≤ 2 * (ℓ : ℝ) := by linarith
  set A4 : ℝ := ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) with hA4
  set Ak : ℝ := ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) with hAk
  set S4 : ℝ := ((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ) with hS4
  set Sk : ℝ := ((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℝ) with hSk
  have hS4le : S4 ≤ A4 := splitCardM4_le_apCard222 hℓ hk
  have hSkle : Sk ≤ Ak := splitCardMk_le_apCard222 hℓ hk
  have h1 : |S4 - A4 / (ℓ : ℝ)| ≤ A4 := by
    have hnn : (0 : ℝ) ≤ A4 := Nat.cast_nonneg _
    have hdiv : A4 / (ℓ : ℝ) ≤ A4 := div_le_self222 hnn hℓ1
    rw [abs_le]
    constructor
    · have hSnn : (0 : ℝ) ≤ S4 := Nat.cast_nonneg _
      linarith
    · have hdivnn : (0 : ℝ) ≤ A4 / (ℓ : ℝ) := by positivity
      linarith
  have h2 : |Sk - Ak / (2 * (ℓ : ℝ))| ≤ Ak := by
    have hnn : (0 : ℝ) ≤ Ak := Nat.cast_nonneg _
    have hdiv : Ak / (2 * (ℓ : ℝ)) ≤ Ak := div_le_self222 hnn h2ℓ1
    rw [abs_le]
    constructor
    · have hSnn : (0 : ℝ) ≤ Sk := Nat.cast_nonneg _
      linarith
    · have hdivnn : (0 : ℝ) ≤ Ak / (2 * (ℓ : ℝ)) := by positivity
      linarith
  unfold kummerSignedDev220 diagCount221
  rw [← hA4, ← hAk, ← hS4, ← hSk]
  exact add_le_add h1 h2

/-- **Per-level bound `X/ℓ + 2` (Tier A):** from
`kummerSignedDev220_le_diag222` and `#AP ≤ X/(2ℓ)+1`
(`apFinset169_card_le172`, both exception sets).  This is the bound
whose large-ℓ sum is computed in `sum_large_dev_le_trivial222`. -/
theorem kummerSignedDev220_le222 {X ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) :
    kummerSignedDev220 X ℓ k ≤ (X : ℝ) / (ℓ : ℝ) + 2 := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.pos
  have hℓne : (ℓ : ℝ) ≠ 0 := hℓR.ne'
  have h4 := apFinset169_card_le172 (X := X) hℓ.pos (E4' ℓ k)
  have hk2 := apFinset169_card_le172 (X := X) hℓ.pos (Ek' ℓ k)
  have h := kummerSignedDev220_le_diag222 (X := X) hℓ h3 hk
  refine h.trans ?_
  unfold diagCount221
  have heq : (X : ℝ) / (2 * (ℓ : ℝ)) + 1 + ((X : ℝ) / (2 * (ℓ : ℝ)) + 1) =
      (X : ℝ) / (ℓ : ℝ) + 2 := by
    field_simp
    ring
  linarith [h4, hk2, heq]

/-! ## Small range cardinality -/

/-- **Small-range cardinality (Tier A):** `#smallRange221 X ≤ 2·(log X)^{1/4}`
for `1 ≤ log X`, by inclusion in `Icc 0 ⌊(log X)^{1/4}⌋₊` and
`⌊y⌋₊ + 1 ≤ y + 1 ≤ 2y` for `y = (log X)^{1/4} ≥ 1`.  Pattern as in
`mediumRange221_card_le` (`Phase221MediumL.lean:218`). -/
theorem smallRange221_card_le222 {X : ℕ} (hlog : 1 ≤ Real.log (X : ℝ)) :
    ((smallRange221 X).card : ℝ) ≤
      2 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
  have hr1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow hlog (by norm_num)
  have hr0 : (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by linarith
  have hsub : smallRange221 X ⊆
      Finset.Icc 0 ⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)⌋₊ := by
    intro ℓ hℓ
    have h2 : (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) :=
      le_of_lt (Finset.mem_filter.mp hℓ).2
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le ℓ, Nat.le_floor h2⟩
  have hcard : (smallRange221 X).card ≤
      ⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)⌋₊ + 1 := by
    have h := Finset.card_le_card hsub
    simpa [Nat.card_Icc] using h
  have hR : ((smallRange221 X).card : ℝ) ≤
      ((⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  push_cast at hR
  have hfloor := Nat.floor_le hr0
  linarith

/-! ## Small tranche: strengthened card-form Newman hypothesis and reduction -/

/-- **Card-form Newman hypothesis (Phase 222; OPEN, named).**  The
per-level *card* deviations of both fields at the boundary exponent
`1/4`, with the gain `(log X)^{-1/4}` that pays for summing over the
`≤ 2(log X)^{1/4}` small levels:
`|N₁ - N/ℓ|`, `|N_k - N/(2ℓ)| ≤ C·X/((log X)^{1/4}(log X)²)` for prime
`ℓ ≥ 3`, `(ℓ:ℝ) ≤ (log X)^{1/4}`.  This is strictly stronger than what
`DedekindNZHyp221` supplies (only `M4`, only weighted `psiK`/`thetaSplitK`,
only `A < 1/4`; see file header blockers (a)–(c) and R5 there): a Newman
argument for `ζ_K` would have to output this after a theta↔card
conversion for both fields.  Not claimed to hold in tree. -/
def DedekindNZ222 (k : ℤ) (_hk : k ≠ 0) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
    (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) →
    |(((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)| ≤
      C * (X : ℝ) / ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) *
        (Real.log (X : ℝ)) ^ 2) ∧
    |(((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℝ)) -
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))| ≤
      C * (X : ℝ) / ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) *
        (Real.log (X : ℝ)) ^ 2)

/-- **Small tranche from card-form Newman (Phase 222, Tier B):**
`DedekindNZ222 k hk → SmallTranche221 k`, with constant `4C + 1`
(the `+1` supplies the strict positivity `SmallTranche221` requires
when `C = 0`).  Per level the deviation is the sum of the two card
deviations; the sum over levels uses `smallRange221_card_le222`. -/
theorem smallTranche_of_dedekindNZ222 {k : ℤ} (hk : k ≠ 0)
    (h : DedekindNZ222 k hk) : SmallTranche221 k := by
  obtain ⟨C, hC, X₀, hbound⟩ := h
  refine ⟨4 * C + 1, by linarith, max X₀ 3, fun X hX => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hlog : 1 ≤ Real.log (X : ℝ) := one_le_log_nat221 hX3
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hrpos : (0 : ℝ) < (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos hLpos _
  have hr1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow hlog (by norm_num)
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  set r : ℝ := (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) with hrdef
  set per : ℝ := C * (X : ℝ) / (r * (Real.log (X : ℝ)) ^ 2) with hperdef
  have hpernn : 0 ≤ per := by
    rw [hperdef]
    exact div_nonneg (mul_nonneg hC hXnn) (by positivity)
  have hperlevel : ∀ ℓ ∈ smallRange221 X,
      kummerSignedDev220 X ℓ k ≤ 2 * per := by
    intro ℓ hℓ
    obtain ⟨hℓrange, hℓsmall⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓrange
    have hℓle : (ℓ : ℝ) ≤ r := le_of_lt hℓsmall
    obtain ⟨h4, hkk⟩ := hbound X hX0 ℓ hℓp h3 hℓle
    unfold kummerSignedDev220
    rw [← hrdef] at h4 hkk
    have hper' : (C * (X : ℝ) / (r * (Real.log (X : ℝ)) ^ 2)) = per := rfl
    rw [hper'] at h4 hkk
    linarith [h4, hkk]
  have hcard := smallRange221_card_le222 hlog
  rw [← hrdef] at hcard
  calc (∑ ℓ ∈ smallRange221 X, kummerSignedDev220 X ℓ k)
      ≤ ∑ _ℓ ∈ smallRange221 X, (2 * per) :=
        Finset.sum_le_sum hperlevel
    _ = ((smallRange221 X).card : ℝ) * (2 * per) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * r) * (2 * per) :=
        mul_le_mul hcard le_rfl (mul_nonneg (by norm_num) hpernn)
          (by positivity)
    _ = 4 * C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        rw [hperdef]
        field_simp
        ring
    _ ≤ (4 * C + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        have hnn : (0 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
          div_nonneg hXnn (pow_nonneg hLpos.le 2)
        have heq : (4 * C + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
            4 * C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
              (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
        rw [heq]
        linarith [hnn]

/-- **Theta small fragment from `DedekindNZHyp221` (Phase 222, Tier B):**
the maximal small-range consequence of the *original* Phase 221
hypothesis: at `A = 1/5 < 1/4`, the `M4` weighted (`thetaSplitK`)
deviation summed over prime `ℓ ≤ (log X)^{1/5}` in `levelRange169 X`
is `O(X/(log X)²)`.  Direct restatement of
`sum_thetaSplitK_M4_dev_le_of_dedekindNZ221`
(`Phase221DedekindRate.lean:550`).  This is **not** `SmallTranche221`:
`Mk` is absent, the count is weighted, and the exponent is `1/5 < 1/4`. -/
theorem thetaSmall_of_dedekindNZ221_222 {k : ℤ} (hk : k ≠ 0)
    (hNZ : DedekindNZHyp221 k hk (1 / 5 : ℝ)) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ (levelRange169 X).filter
          (fun ℓ : ℕ => (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 5)),
        |thetaSplitK (M4 ℓ k) X -
            (X : ℝ) / (Module.finrank ℚ (M4 ℓ k) : ℝ)|) ≤
        C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
  sum_thetaSplitK_M4_dev_le_of_dedekindNZ221 hk (by norm_num) (by norm_num) hNZ

/-! ## Generic dyadic-`χ²` tranche lemma (medium and large ranges) -/

/-- **Generic tranche bound from summed `χ²` (Phase 222, Tier A
implication):** for any finset `s ⊆ levelRange169 X` with
`#s ≤ 2√X·log X`, if both summed `χ²` statistics over `s` are
`≤ C·X√X/(log X)⁶`, then `∑_{ℓ∈s} dev_ℓ ≤ (2√(2C))·X/(log X)²`.
Proof: per level `dev_ℓ ≤ √(χ²₄)+√(χ²_k)`
(`kummerSignedDev220_le_sqrt_chiSq_add221`, Cauchy–Schwarz in `j` via
Parseval), Cauchy–Schwarz in `ℓ`
(`sum_sqrt_le_sqrt_card_mul221`), and the exact dyadic arithmetic
`dyadic_arith221` — all Phase 221 DyadicCS.  This is the tranche form
of `KummerSignedRemainder220_of_dyadicChiSq221` restricted to `s`. -/
theorem sum_kummerSignedDev_le_of_chiSq222 {k : ℤ} (hk : k ≠ 0)
    {X : ℕ} {C : ℝ} {s : Finset ℕ} (hsub : s ⊆ levelRange169 X)
    (hX16 : 16 ≤ X) (hC : 0 ≤ C)
    (hcard : ((s.card : ℝ)) ≤ 2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)))
    (hsum4 : (∑ ℓ ∈ s, chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6)
    (hsumk : (∑ ℓ ∈ s, chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) :
    (∑ ℓ ∈ s, kummerSignedDev220 X ℓ k) ≤
      (2 * Real.sqrt (2 * C)) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have hlog1 : 1 ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  calc (∑ ℓ ∈ s, kummerSignedDev220 X ℓ k)
      ≤ ∑ ℓ ∈ s, (Real.sqrt (chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)) +
          Real.sqrt (chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k))) := by
        apply Finset.sum_le_sum
        intro ℓ hℓs
        obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp (hsub hℓs)
        exact kummerSignedDev220_le_sqrt_chiSq_add221 hℓp h3 hk X
    _ = (∑ ℓ ∈ s, Real.sqrt (chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k))) +
        (∑ ℓ ∈ s, Real.sqrt (chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k))) :=
        Finset.sum_add_distrib
    _ ≤ Real.sqrt (((s.card : ℝ)) *
          ∑ ℓ ∈ s, chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)) +
        Real.sqrt (((s.card : ℝ)) *
          ∑ ℓ ∈ s, chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) :=
        add_le_add
          (sum_sqrt_le_sqrt_card_mul221 fun ℓ _ => chiSq221_nonneg _ _ _ _ _)
          (sum_sqrt_le_sqrt_card_mul221 fun ℓ _ => chiSq221_nonneg _ _ _ _ _)
    _ ≤ (2 * Real.sqrt (2 * C)) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        dyadic_arith221 (Nat.cast_nonneg _) hC hlog1 hcard
          (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun ℓ _ => chiSq221_nonneg _ _ _ _ _)
          (Finset.sum_nonneg fun ℓ _ => chiSq221_nonneg _ _ _ _ _)
          hsum4 hsumk

/-- **Medium-range dyadic `χ²` hypothesis (Phase 222; OPEN, named):**
both summed `χ²` statistics over `mediumRange221 X` are
`≤ C·X√X/(log X)⁶`.  The medium-range form of `DyadicChiSqHyp221`. -/
def MediumChiSqHyp222 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ mediumRange221 X,
        chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 ∧
    (∑ ℓ ∈ mediumRange221 X,
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **Large-range dyadic `χ²` hypothesis (Phase 222; OPEN, named):**
both summed `χ²` statistics over `largeRange221 X` are
`≤ C·X√X/(log X)⁶`.  The large-range form of `DyadicChiSqHyp221`. -/
def LargeChiSqHyp222 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ largeRange221 X,
        chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 ∧
    (∑ ℓ ∈ largeRange221 X,
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **Large tranche from large-range `χ²` (Phase 222, Tier B):**
`LargeChiSqHyp222 k → LargeTranche221 k` (`k ≠ 0`), constant
`2√(2C)+1`, via the generic lemma with `#largeRange ≤ #levelRange ≤ 2√X·log X`
(`card_levelRange169_le`). -/
theorem largeTranche_of_largeChiSq222 {k : ℤ} (hk : k ≠ 0)
    (h : LargeChiSqHyp222 k) : LargeTranche221 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨2 * Real.sqrt (2 * C) + 1, by linarith [Real.sqrt_nonneg (2 * C)],
    max X₀ 16, fun X hX => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX16 : 16 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hsum4, hsumk⟩ := hb X hX0
  have hlog1 : 1 ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hcard : ((largeRange221 X).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
    have h1 : ((largeRange221 X).card : ℝ) ≤ ((levelRange169 X).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (largeRange221_subset_levelRange169 X)
    exact le_trans h1 (card_levelRange169_le X hX16)
  have hbound := sum_kummerSignedDev_le_of_chiSq222 hk
    (largeRange221_subset_levelRange169 X) hX16 hC hcard hsum4 hsumk
  refine hbound.trans ?_
  have hnn : (0 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
    div_nonneg (Nat.cast_nonneg X) (pow_nonneg (by linarith) 2)
  have heq : (2 * Real.sqrt (2 * C) + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
      (2 * Real.sqrt (2 * C)) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
        (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
  rw [heq]
  linarith [hnn]

/-- **Medium tranche from medium-range `χ²` (Phase 222, Tier B):**
`MediumChiSqHyp222 k →` summed deviations over `mediumRange221 X` are
`O(X/(log X)²)`, constant `2√(2C)+1`.  Cardinality:
`#medium ≤ (log X)^{1/2}+1 ≤ 2√X·log X`
(`mediumRange221_card_le` plus `(log X)^{1/2} ≤ log X ≤ √X·log X`). -/
theorem mediumTranche_of_mediumChiSq222 {k : ℤ} (hk : k ≠ 0)
    (h : MediumChiSqHyp222 k) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ mediumRange221 X, kummerSignedDev220 X ℓ k) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨2 * Real.sqrt (2 * C) + 1, by linarith [Real.sqrt_nonneg (2 * C)],
    max X₀ 16, fun X hX => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX16 : 16 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hsum4, hsumk⟩ := hb X hX0
  have hlog1 : 1 ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hcard : ((mediumRange221 X).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
    have h1 := mediumRange221_card_le hlog1
    have h2 : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) ≤ Real.log (X : ℝ) := by
      have hh := Real.rpow_le_rpow_of_exponent_le hlog1
        (show ((1 : ℝ) / 2) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at hh
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := (Real.sqrt_one).symm
        _ ≤ Real.sqrt (X : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ X))
    have hlogle : Real.log (X : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
      calc Real.log (X : ℝ) = 1 * Real.log (X : ℝ) := (one_mul _).symm
        _ ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt1 hLpos.le
    have hprod1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
      have hh := sqrt_mul_log_ge_two hX16
      linarith
    linarith [h1, h2, hlogle, hprod1]
  have hbound := sum_kummerSignedDev_le_of_chiSq222 hk
    (mediumRange221_subset_levelRange169 X) hX16 hC hcard hsum4 hsumk
  refine hbound.trans ?_
  have hnn : (0 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
    div_nonneg (Nat.cast_nonneg X) (pow_nonneg hLpos.le 2)
  have heq : (2 * Real.sqrt (2 * C) + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
      (2 * Real.sqrt (2 * C)) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
        (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
  rw [heq]
  linarith [hnn]

/-- **Large-range `χ²` from global dyadic `χ²` (Phase 222, Tier A
implication):** `DyadicChiSqHyp221 k → LargeChiSqHyp222 k`, same
constant and threshold, by monotonicity of the sum over
`largeRange221 ⊆ levelRange169` (`chiSq221` nonnegative). -/
theorem largeChiSqHyp222_of_dyadicChiSq221 {k : ℤ}
    (h : DyadicChiSqHyp221 k) : LargeChiSqHyp222 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC.le, X₀, fun X hX => ?_⟩
  obtain ⟨h4, hkk⟩ := hb X hX
  have hmono : ∀ {a : ℤ} {E : ℕ → Finset ℕ},
      (∑ ℓ ∈ largeRange221 X, chiSq221 powResidueVal169 X ℓ a (E ℓ)) ≤
        ∑ ℓ ∈ levelRange169 X, chiSq221 powResidueVal169 X ℓ a (E ℓ) :=
    fun {a E} => Finset.sum_le_sum_of_subset_of_nonneg
      (largeRange221_subset_levelRange169 X)
      (fun ℓ _ _ => chiSq221_nonneg _ _ _ _ _)
  exact ⟨le_trans hmono h4, le_trans hmono hkk⟩

/-- **Medium-range `χ²` from global dyadic `χ²` (Phase 222, Tier A
implication):** `DyadicChiSqHyp221 k → MediumChiSqHyp222 k`, by the
same monotonicity over `mediumRange221 ⊆ levelRange169`. -/
theorem mediumChiSqHyp222_of_dyadicChiSq221 {k : ℤ}
    (h : DyadicChiSqHyp221 k) : MediumChiSqHyp222 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC.le, X₀, fun X hX => ?_⟩
  obtain ⟨h4, hkk⟩ := hb X hX
  have hmono : ∀ {a : ℤ} {E : ℕ → Finset ℕ},
      (∑ ℓ ∈ mediumRange221 X, chiSq221 powResidueVal169 X ℓ a (E ℓ)) ≤
        ∑ ℓ ∈ levelRange169 X, chiSq221 powResidueVal169 X ℓ a (E ℓ) :=
    fun {a E} => Finset.sum_le_sum_of_subset_of_nonneg
      (mediumRange221_subset_levelRange169 X)
      (fun ℓ _ _ => chiSq221_nonneg _ _ _ _ _)
  exact ⟨le_trans hmono h4, le_trans hmono hkk⟩

/-- **Large tranche from global dyadic `χ²` (Phase 222, Tier B
corollary):** `DyadicChiSqHyp221 k → LargeTranche221 k` (`k ≠ 0`),
composed from the two implications above.  Note this is strictly
weaker than the global assembly `KummerSignedRemainder220_of_dyadicChiSq221`;
it isolates the large-range content. -/
theorem largeTranche_of_dyadicChiSq222 {k : ℤ} (hk : k ≠ 0)
    (h : DyadicChiSqHyp221 k) : LargeTranche221 k :=
  largeTranche_of_largeChiSq222 hk (largeChiSqHyp222_of_dyadicChiSq221 h)

/-! ## Summed trivial bound over the large range (the quantified gap) -/

/-- Harmonic bound over the large range (Tier A):
`∑_{ℓ∈large} ℓ⁻¹ ≤ 1 + log ⌊√X·log X⌋₊`, by inclusion in
`Icc 1 ⌊√X·log X⌋₊` (`levelRange169` upper bound) and
`harmonic_le221`. -/
theorem sum_inv_largeRange222 (X : ℕ) :
    (∑ ℓ ∈ largeRange221 X, (ℓ : ℝ)⁻¹) ≤
      1 + Real.log ((⌊Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌋₊ : ℕ) : ℝ) := by
  have hsub : largeRange221 X ⊆
      Finset.Icc 1 ⌊Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌋₊ := by
    intro ℓ hℓ
    obtain ⟨hℓrange, -⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨h3, -, -, hℓle⟩ := mem_levelRange169.mp hℓrange
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hℓle⟩
  calc (∑ ℓ ∈ largeRange221 X, (ℓ : ℝ)⁻¹)
      ≤ ∑ i ∈ Finset.Icc 1 ⌊Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌋₊,
          (i : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i _ _ => inv_nonneg.mpr (Nat.cast_nonneg i))
    _ ≤ 1 + Real.log
          ((⌊Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌋₊ : ℕ) : ℝ) :=
        harmonic_le221 _

/-- **Summed trivial large bound (Tier A; the gap, quantified):** for
`X ≥ 16`, `k ≠ 0`,
`∑_{ℓ∈large} dev_ℓ ≤ X·(1 + log ⌊√X·log X⌋₊) + 4√X·log X`.
From the per-level bound `dev_ℓ ≤ X/ℓ + 2` (`kummerSignedDev220_le222`),
the harmonic bound above, and `#large ≤ 2√X·log X`
(`card_levelRange169_le`).  The main term is `≍ X·log X`, exceeding the
`LargeTranche221` target `X/(log X)²` by a factor `≍ (log X)³`: this is
the precise sense in which no trivial/tail bound in tree proves the
large tranche (see header item 2). -/
theorem sum_large_dev_le_trivial222 {k : ℤ} (hk : k ≠ 0) {X : ℕ}
    (hX16 : 16 ≤ X) :
    (∑ ℓ ∈ largeRange221 X, kummerSignedDev220 X ℓ k) ≤
      (X : ℝ) * (1 + Real.log
        ((⌊Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌋₊ : ℕ) : ℝ)) +
        4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hper : ∀ ℓ ∈ largeRange221 X,
      kummerSignedDev220 X ℓ k ≤ (X : ℝ) * (ℓ : ℝ)⁻¹ + 2 := by
    intro ℓ hℓ
    obtain ⟨hℓrange, -⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓrange
    have h := kummerSignedDev220_le222 (X := X) hℓp h3 hk
    rw [div_eq_mul_inv] at h
    exact h
  have hcard : ((largeRange221 X).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
    have h1 : ((largeRange221 X).card : ℝ) ≤ ((levelRange169 X).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (largeRange221_subset_levelRange169 X)
    exact le_trans h1 (card_levelRange169_le X hX16)
  calc (∑ ℓ ∈ largeRange221 X, kummerSignedDev220 X ℓ k)
      ≤ ∑ ℓ ∈ largeRange221 X, ((X : ℝ) * (ℓ : ℝ)⁻¹ + 2) :=
        Finset.sum_le_sum hper
    _ = (X : ℝ) * (∑ ℓ ∈ largeRange221 X, (ℓ : ℝ)⁻¹) +
          2 * ((largeRange221 X).card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul]
        ring
    _ ≤ (X : ℝ) * (1 + Real.log
          ((⌊Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌋₊ : ℕ) : ℝ)) +
          4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
        have h1 : (X : ℝ) * (∑ ℓ ∈ largeRange221 X, (ℓ : ℝ)⁻¹) ≤
            (X : ℝ) * (1 + Real.log
              ((⌊Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌋₊ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_largeRange222 X) hXnn
        have h2 : 2 * ((largeRange221 X).card : ℝ) ≤
            4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
          have hh := mul_le_mul_of_nonneg_left hcard
            (show (0 : ℝ) ≤ 2 by norm_num)
          have heq : (2 : ℝ) * (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) =
              4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by ring
          rw [heq] at hh
          exact hh
        linarith [h1, h2]

/-! ## Three-tranche assembly -/

/-- **Three-tranche assembly (Phase 222, Tier B):**
`DedekindNZ222` (small, card form) + `MediumChiSqHyp222` (medium,
dyadic `χ²`) + `LargeChiSqHyp222` (large, dyadic `χ²`) ⟹
`KummerSignedRemainder220 k` (`k ≠ 0`), by the exact tranche partition
`sum_levelRange221_eq`.  This is the tranche assembly of
`KummerSignedRemainder220_of_BDH221` with each companion replaced by
its proved Phase 222 reduction; all three inputs remain named/open. -/
theorem KummerSignedRemainder220_of_tranches222 {k : ℤ} (hk : k ≠ 0)
    (hs : DedekindNZ222 k hk) (hm : MediumChiSqHyp222 k)
    (hl : LargeChiSqHyp222 k) :
    KummerSignedRemainder220 k := by
  obtain ⟨Cs, hCs, Xs, hsb⟩ := smallTranche_of_dedekindNZ222 hk hs
  obtain ⟨Cm, hCm, Xm, hmb⟩ := mediumTranche_of_mediumChiSq222 hk hm
  obtain ⟨Cl, hCl, Xl, hlb⟩ := largeTranche_of_largeChiSq222 hk hl
  refine ⟨Cs + Cm + Cl, by linarith, max (max Xs Xm) (max Xl 16), fun X hX => ?_⟩
  have hXs : Xs ≤ X :=
    le_trans (le_max_left Xs Xm) (le_trans (le_max_left _ _) hX)
  have hXm : Xm ≤ X :=
    le_trans (le_max_right Xs Xm) (le_trans (le_max_left _ _) hX)
  have hXl : Xl ≤ X :=
    le_trans (le_max_left Xl 16) (le_trans (le_max_right _ _) hX)
  have hX16 : 16 ≤ X :=
    le_trans (le_max_right Xl 16) (le_trans (le_max_right _ _) hX)
  have hlog : 1 ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hsX := hsb X hXs
  have hmX := hmb X hXm
  have hlX := hlb X hXl
  rw [sum_levelRange221_eq hlog k]
  have htot : (Cs + Cm + Cl) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
      Cs * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
        Cm * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
        Cl * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
  linarith [hsX, hmX, hlX, htot]

/-- **BDH variant of the tranche assembly (Phase 222, Tier B):** with
the medium tranche supplied by `KummerBDHHyp221` instead of dyadic
`χ²`, `DedekindNZ222` + `LargeChiSqHyp222` + BDH ⟹
`KummerSignedRemainder220 k`, by
`KummerSignedRemainder220_of_BDH221` (`Phase221MediumL.lean:551`)
composed with the two Phase 222 reductions. -/
theorem KummerSignedRemainder220_of_BDH222 {C : ℝ} {A : ℕ} {k : ℤ}
    (hC : 0 < C) (hA : 4 ≤ A) (hk : k ≠ 0)
    (hbdh : KummerBDHHyp221 C A k)
    (hs : DedekindNZ222 k hk) (hl : LargeChiSqHyp222 k) :
    KummerSignedRemainder220 k :=
  KummerSignedRemainder220_of_BDH221 hC hA hk hbdh
    (smallTranche_of_dedekindNZ222 hk hs)
    (largeTranche_of_largeChiSq222 hk hl)

end ProofGen.Erdos479
