module

public import ProofGen.Erdos479.Phase220Canonical

/-!
# Erdős Problem 479: Phase 221 — Medium-`ℓ` BDH second moment (Kummer round 3)

## Setting (Phase 220 canonical signed form)

Phase 220 (`Phase220Canonical`) replaced the choice-dependent norm sum
`kummerDev172` by the canonical signed deviation `kummerSignedDev220 X ℓ k`
(two real split-count deviations, no `powResidueVal169` choice), and
`KummerSignedRemainder220 k` is the open statement

```
∑ ℓ ∈ levelRange169 X, kummerSignedDev220 X ℓ k ≤ C · X / (log X)² .
```

Write `S_j^{(4)}`, `S_j^{(k)}` for the Kummer character sums
`kummerCharSum169 X ℓ 4 (E4' ℓ k) j`, `kummerCharSum169 X ℓ k (Ek' ℓ k) j`,
and `∑₄`, `∑_k` for the signed sums over the Phase 172 index sets
(`j ≠ 0,ℓ` resp. `j ≠ 0`).  The two components of
`kummerSignedDev220` are `‖(2ℓ)⁻¹∑₄‖` and `‖(2ℓ)⁻¹∑_k‖`
(`kummerSignedDevZ220_eq_canonical220`).

## The medium-`ℓ` BDH hypothesis (minimal form)

The medium range is `(log X)^{1/4} ≤ ℓ ≤ (log X)^{1/2}` (inside
`levelRange169 X`).  Cauchy–Schwarz over the medium levels gives

```
(∑_{med} dev_ℓ)² ≤ #med · ∑_{med} dev_ℓ²,
dev_ℓ² ≤ 2·((2ℓ)⁻¹‖∑₄‖² + (2ℓ)⁻¹‖∑_k‖²)   [proved: devSq_le221]
```

(the factor `(2ℓ)⁻¹` inside the deviation square is ≤ 1, so no `ℓ` is
lost).  With `#med ≤ (log X)^{1/2} + 1 ≤ 2 log X` (proved:
`mediumRange221_card_le`, `rpow` monotonicity) and hypothesised

```
∑_{med} (2ℓ)⁻¹‖signedSum_ℓ‖² ≤ C·X²/(log X)^{A+1}     (KummerBDHHyp221)
```

one gets, for `A ≥ 4` and `log X ≥ 1`,
`(∑_{med} dev_ℓ)² ≤ 2 log X · 2C·X²/(log X)^5 = 4C·X²/(log X)^4`, i.e.
`∑_{med} dev_ℓ ≤ 2√C·X/(log X)²` (proved: `mediumDev_le221`).  This is
why the exponent in `KummerBDHHyp221` is `A+1` with the theorem assuming
`4 ≤ A`: `A+1 ≥ 5 = 4 + 1` pays for `#med ≤ 2 log X` plus the target
`(log X)^4`.  The full remainder then follows from the medium bound plus
the two companion tranche hypotheses (small `ℓ < (log X)^{1/4}`, large
`ℓ > (log X)^{1/2}`), via the exact partition of `levelRange169 X`
(proved: `sum_levelRange221_eq`), assembled in
`KummerSignedRemainder220_of_BDH221`.  No Vaughan identity is used: the
hypothesis *is* the off-diagonal content (see audit below), and the
large-sieve/Type-II machinery of Phases 133/135/148 does not apply to
`S_j` (its coefficients are `(p,ℓ,a)`-joint; Phase 169 blocker, KUM_E/Meta
§S8/S10).  The small/large companions are named, not proved.

## Diagonal audit (what is proved vs. what is missing)

| quantity | scale (medium range) | status |
|---|---|---|
| diagonal pair count `∑_{med} N_ℓ` (`N_ℓ` = AP count, both `a`) | `≤ X·(1 + (loglog X)/2) + 2#med` | **proved** (`diagSum_mediumRange221_le`, via `apFinset169_card_le172` + harmonic `≤ 1 + log`) |
| same, vs. target scale `X/(log X)²` | exceeds it by factor `(log X)²·(1+(loglog X)/2)` (exact identity, `diagScale221_eq_gap`) | proved identity; the naive scale is the wrong one for the CS route — at the CS-needed scale `X²/(log X)^{A+1}` the diagonal fits with `√X`/polylog slack |
| BDH LHS diagonal part (Parseval, `p = p'`) | contributes `∑ 2ℓ·N_ℓ ≤ #med·(2X + 4(log X)^{1/2})` | **proved** (`diagBdhPart_le221`, needs Parseval `parseval221`) |
| BDH LHS off-diagonal part (`p ≠ p'`, summed over `ℓ`) | no orthogonality in `ℓ` exists (characters over different fields `ℚ(ζ_{2ℓ})`, KUM_A Idea 8) | **the wall**: exactly the content of `KummerBDHHyp221` beyond the proved diagonal |

So: diagonal = proved (this file); off-diagonal in `ℓ` = hypothesised
(`KummerBDHHyp221`); small/large tranches = named companions
(`SmallTranche221`, `LargeTranche221`).  `KummerSignedRemainder220`,
`KummerBDHHyp221` and Erdős 479 remain **open**; nothing here proves
infinitude.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology ComplexConjugate

/-! ## Level predicates and ranges -/

/-- Small-level predicate: `(ℓ : ℝ) < (log X)^{1/4}`. -/
def smallPred221 (X ℓ : ℕ) : Prop :=
  (ℓ : ℝ) < (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)

/-- Medium-level predicate: `(log X)^{1/4} ≤ ℓ ≤ (log X)^{1/2}`. -/
def mediumPred221 (X ℓ : ℕ) : Prop :=
  (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) ≤ (ℓ : ℝ) ∧
    (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)

/-- Large-level predicate: `(log X)^{1/2} < ℓ`. -/
def largePred221 (X ℓ : ℕ) : Prop :=
  (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) < (ℓ : ℝ)

/-- Levels below `(log X)^{1/4}` inside `levelRange169 X`. -/
noncomputable def smallRange221 (X : ℕ) : Finset ℕ :=
  (levelRange169 X).filter (smallPred221 X)

/-- **Medium levels** `(log X)^{1/4} ≤ ℓ ≤ (log X)^{1/2}` inside
`levelRange169 X`: the range of `KummerBDHHyp221`. -/
noncomputable def mediumRange221 (X : ℕ) : Finset ℕ :=
  (levelRange169 X).filter (mediumPred221 X)

/-- Levels above `(log X)^{1/2}` inside `levelRange169 X`. -/
noncomputable def largeRange221 (X : ℕ) : Finset ℕ :=
  (levelRange169 X).filter (largePred221 X)

theorem mediumRange221_subset_levelRange169 (X : ℕ) :
    mediumRange221 X ⊆ levelRange169 X :=
  Finset.filter_subset _ _

theorem smallRange221_subset_levelRange169 (X : ℕ) :
    smallRange221 X ⊆ levelRange169 X :=
  Finset.filter_subset _ _

theorem largeRange221_subset_levelRange169 (X : ℕ) :
    largeRange221 X ⊆ levelRange169 X :=
  Finset.filter_subset _ _

/-! ## Signed sums and the BDH term -/

/-- Signed sum for `a = 4`: `∑_{j≠0,ℓ} S_j^{(4)}` (unnormalised). -/
noncomputable def signedSumFour221 (X ℓ : ℕ) (k : ℤ) : ℂ :=
  ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
    kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j

/-- Signed sum for `a = k`: `∑_{j≠0} S_j^{(k)}` (unnormalised). -/
noncomputable def signedSumMk221 (X ℓ : ℕ) (k : ℤ) : ℂ :=
  ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
    kummerCharSum169 X ℓ k (Ek' ℓ k) j

/-- **BDH term at level `ℓ`:** `(2ℓ)⁻¹·(‖∑₄‖² + ‖∑_k‖²)`, the summand of
`KummerBDHHyp221`.  Note `devSq_le221`: the squared canonical deviation
is at most twice this term. -/
noncomputable def bdhTerm221 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (2 * (ℓ : ℝ))⁻¹ *
    (‖signedSumFour221 X ℓ k‖ ^ 2 + ‖signedSumMk221 X ℓ k‖ ^ 2)

/-- **Medium-`ℓ` BDH second-moment hypothesis (Phase 221):** for every
`X ≥ 2`, the summed BDH terms over the medium range are
`≤ C·X²/(log X)^{A+1}`.  With `4 ≤ A` this yields the medium tranche of
`KummerSignedRemainder220` by Cauchy–Schwarz (`mediumDev_le221`); the
content beyond the proved diagonal is the off-diagonal-in-`ℓ` bound
(see header audit).  Open/named; not proved. -/
def KummerBDHHyp221 (C : ℝ) (A : ℕ) (k : ℤ) : Prop :=
  ∀ X : ℕ, 2 ≤ X →
    (∑ ℓ ∈ mediumRange221 X, bdhTerm221 X ℓ k) ≤
      C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1)

/-- **Small-tranche companion hypothesis (Phase 221):** the summed
canonical deviations over `ℓ < (log X)^{1/4}` are `O(X/(log X)²)`.
Named/open (the Newman–Zagier range of KUM_A Idea 4). -/
def SmallTranche221 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ smallRange221 X, kummerSignedDev220 X ℓ k) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Large-tranche companion hypothesis (Phase 221):** the summed
canonical deviations over `ℓ > (log X)^{1/2}` are `O(X/(log X)²)`.
Named/open (the `Φ_d(4)`/BT range of KUM_A Idea 9; the trivial bound
loses a `log X` there, KUM_D K4). -/
def LargeTranche221 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ largeRange221 X, kummerSignedDev220 X ℓ k) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

theorem kummerSignedDev220_nonneg221 (X ℓ : ℕ) (k : ℤ) :
    0 ≤ kummerSignedDev220 X ℓ k := by
  unfold kummerSignedDev220
  positivity

/-! ## Harmonic bound and medium-range cardinality -/

/-- Harmonic bound `∑_{i≤n} 1/i ≤ 1 + log n` (induction via
`log(1+1/n) ≥ 1/(n+1)`, itself from `log_le_sub_one` at `(1+1/n)⁻¹`). -/
theorem harmonic_le221 (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, (i : ℝ)⁻¹) ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero =>
      rw [Finset.Icc_eq_empty (by omega)]
      simp
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        rw [Finset.sum_Icc_succ_top (by omega : (1 : ℕ) ≤ 0 + 1),
          Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        norm_num
      · have hnpos : (0 : ℝ) < (n : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hstep : ((n : ℝ) + 1)⁻¹ ≤
            Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
          have h1 : ((1 : ℝ) / (n : ℝ)) / (1 + 1 / (n : ℝ)) ≤
              Real.log (1 + 1 / (n : ℝ)) := by
            have hle := Real.log_le_sub_one_of_pos
              (show (0 : ℝ) < (1 + 1 / (n : ℝ))⁻¹ by positivity)
            rw [Real.log_inv] at hle
            have heq : (1 + 1 / (n : ℝ))⁻¹ - 1 =
                -(((1 : ℝ) / (n : ℝ)) / (1 + 1 / (n : ℝ))) := by
              field_simp
              ring
            linarith
          have h2 : ((1 : ℝ) / (n : ℝ)) / (1 + 1 / (n : ℝ)) =
              ((n : ℝ) + 1)⁻¹ := by
            field_simp
          have h3 : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) =
              Real.log (1 + 1 / (n : ℝ)) := by
            rw [← Real.log_div (by positivity : ((n : ℝ) + 1) ≠ 0) hnpos.ne']
            congr 1
            field_simp
          rw [h3, ← h2]
          exact h1
        rw [Finset.sum_Icc_succ_top (by omega : (1 : ℕ) ≤ n + 1)]
        push_cast at hstep ⊢
        linarith

theorem mediumRange221_card_le {X : ℕ} (hlog : 1 ≤ Real.log (X : ℝ)) :
    ((mediumRange221 X).card : ℝ) ≤
      (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) + 1 := by
  have hr0 : (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) :=
    Real.rpow_nonneg (by linarith) _
  have hsub : mediumRange221 X ⊆
      Finset.Icc 0 ⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)⌋₊ := by
    intro ℓ hℓ
    have h2 : (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) :=
      (Finset.mem_filter.mp hℓ).2.2
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le ℓ, Nat.le_floor h2⟩
  have hcard : (mediumRange221 X).card ≤
      ⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)⌋₊ + 1 := by
    have h := Finset.card_le_card hsub
    simpa [Nat.card_Icc] using h
  have hR : ((mediumRange221 X).card : ℝ) ≤
      ((⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  push_cast at hR
  have hfloor := Nat.floor_le hr0
  linarith

theorem sum_inv_mediumRange221_le {X : ℕ} (hlog : 1 ≤ Real.log (X : ℝ)) :
    (∑ ℓ ∈ mediumRange221 X, (ℓ : ℝ)⁻¹) ≤
      1 + Real.log (Real.log (X : ℝ)) / 2 := by
  have hr1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) := by
    have h := Real.rpow_le_rpow_of_exponent_le hlog
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rwa [Real.rpow_zero] at h
  have hfloor1 : 1 ≤ ⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)⌋₊ :=
    Nat.le_floor (by exact_mod_cast hr1)
  have hsub : mediumRange221 X ⊆
      Finset.Icc 1 ⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)⌋₊ := by
    intro ℓ hℓ
    have hℓ3 : 3 ≤ ℓ :=
      (mem_levelRange169.mp
        ((Finset.mem_filter.mp hℓ).1)).1
    have h2 : (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) :=
      (Finset.mem_filter.mp hℓ).2.2
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor h2⟩
  calc (∑ ℓ ∈ mediumRange221 X, (ℓ : ℝ)⁻¹)
      ≤ ∑ i ∈ Finset.Icc 1 ⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)⌋₊,
          (i : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i _ _ => inv_nonneg.mpr (Nat.cast_nonneg i))
    _ ≤ 1 + Real.log
          ((⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)⌋₊ : ℕ) : ℝ) :=
        harmonic_le221 _
    _ ≤ 1 + Real.log ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)) := by
        have hpos : (0 : ℝ) <
            ((⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)⌋₊ : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (by omega)
        have hle : ((⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)⌋₊ : ℕ) : ℝ) ≤
            (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) :=
          Nat.floor_le
            (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Real.log (X : ℝ)) _)
        have := Real.log_le_log hpos hle
        linarith
    _ = 1 + Real.log (Real.log (X : ℝ)) / 2 := by
        rw [Real.log_rpow (by linarith : (0 : ℝ) < Real.log (X : ℝ))]
        ring

/-! ## Diagonal bound (AP counts) and the gap identity -/

/-- Combined AP count at level `ℓ` (both `a = 4` and `a = k`), as a real. -/
noncomputable def diagCount221 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) +
    ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)

/-- **Diagonal bound (proved):** the summed diagonal pair counts over
the medium range are `≤ X·(1 + (loglog X)/2) + 2#med`, from the trivial
AP bound `apFinset169_card_le172` (`N_ℓ ≤ X/(2ℓ)+1`) and the harmonic
bound.  This is the `p = p'` diagonal of the Parseval/audit picture at
the level of counts. -/
theorem diagSum_mediumRange221_le {X : ℕ} (hlog : 1 ≤ Real.log (X : ℝ))
    (k : ℤ) :
    (∑ ℓ ∈ mediumRange221 X, diagCount221 X ℓ k) ≤
      (X : ℝ) * (1 + Real.log (Real.log (X : ℝ)) / 2) +
        2 * ((mediumRange221 X).card : ℝ) := by
  have hterm : ∀ ℓ ∈ mediumRange221 X,
      diagCount221 X ℓ k ≤ (X : ℝ) * (ℓ : ℝ)⁻¹ + 2 := by
    intro ℓ hℓ
    have hℓ3 : 3 ≤ ℓ :=
      (mem_levelRange169.mp ((Finset.mem_filter.mp hℓ).1)).1
    have hℓpos : 0 < ℓ := by omega
    have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓpos
    have h4 := apFinset169_card_le172 (X := X) hℓpos (E4' ℓ k)
    have hk := apFinset169_card_le172 (X := X) hℓpos (Ek' ℓ k)
    have heq : (X : ℝ) / (2 * (ℓ : ℝ)) + (X : ℝ) / (2 * (ℓ : ℝ)) =
        (X : ℝ) * (ℓ : ℝ)⁻¹ := by
      field_simp
      ring
    unfold diagCount221
    linarith
  calc (∑ ℓ ∈ mediumRange221 X, diagCount221 X ℓ k)
      ≤ ∑ ℓ ∈ mediumRange221 X, ((X : ℝ) * (ℓ : ℝ)⁻¹ + 2) :=
        Finset.sum_le_sum hterm
    _ = (X : ℝ) * (∑ ℓ ∈ mediumRange221 X, (ℓ : ℝ)⁻¹) +
          2 * ((mediumRange221 X).card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (X : ℝ) * (1 + Real.log (Real.log (X : ℝ)) / 2) +
          2 * ((mediumRange221 X).card : ℝ) := by
        have h := mul_le_mul_of_nonneg_left
          (sum_inv_mediumRange221_le hlog) (Nat.cast_nonneg X)
        linarith

/-- Diagonal scale `X·(1 + (loglog X)/2)` (the main term of
`diagSum_mediumRange221_le`, constants dropped). -/
noncomputable def diagScale221 (X : ℕ) : ℝ :=
  (X : ℝ) * (1 + Real.log (Real.log (X : ℝ)) / 2)

/-- **Gap identity (exact):** the diagonal scale exceeds the target
scale `X/(log X)²` by the factor `(log X)²·(1 + (loglog X)/2)` — the
`(loglog X)(log X)²` gap of the naive (non-CS) comparison.  At the
Cauchy–Schwarz-needed scale `X²/(log X)^{A+1}` the diagonal instead
fits with `√X`/polylog slack (header audit). -/
theorem diagScale221_eq_gap {X : ℕ} (hX : Real.log (X : ℝ) ≠ 0) :
    diagScale221 X =
      ((Real.log (X : ℝ)) ^ 2 * (1 + Real.log (Real.log (X : ℝ)) / 2)) *
        ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
  unfold diagScale221
  field_simp

/-! ## Per-level square bound and the medium Cauchy–Schwarz step -/

/-- **Per-level square bound (proved):** `dev221_ℓ² ≤ 2·bdhTerm221_ℓ`.
From `kummerSignedDev220 = ‖(2ℓ)⁻¹∑₄‖ + ‖(2ℓ)⁻¹∑_k‖` (Phase 220),
`(u+v)² ≤ 2(u²+v²)`, and `‖(2ℓ)⁻¹∑‖² = ((2ℓ)⁻¹)²‖∑‖² ≤ (2ℓ)⁻¹‖∑‖²`. -/
theorem devSq_le221 {X ℓ : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) :
    kummerSignedDev220 X ℓ k ^ 2 ≤ 2 * bdhTerm221 X ℓ k := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hdev : kummerSignedDev220 X ℓ k =
      ‖(2 * (ℓ : ℂ))⁻¹ * signedSumFour221 X ℓ k‖ +
        ‖(2 * (ℓ : ℂ))⁻¹ * signedSumMk221 X ℓ k‖ := by
    rw [← kummerSignedDevZ220_eq_canonical220
      admissible220_powResidueVal169 hℓp hℓ3 hk X]
    unfold kummerSignedDevZ220 signedSumFour221 signedSumMk221
    refine congrArg₂ _ ?_ ?_ <;> congr 1
  have haux : ∀ (s : Finset ℕ) (S : ℕ → ℂ),
      ‖(2 * (ℓ : ℂ))⁻¹ * ∑ j ∈ s, S j‖ ^ 2 ≤
        (2 * (ℓ : ℝ))⁻¹ * ‖∑ j ∈ s, S j‖ ^ 2 := by
    intro s S
    have hnorm : ‖(2 * (ℓ : ℂ))⁻¹‖ = (2 * (ℓ : ℝ))⁻¹ := by
      rw [norm_inv]
      congr 1
      rw [show (2 * (ℓ : ℂ)) = ((2 * ℓ : ℕ) : ℂ) by push_cast; ring]
      simp
    have hx0 : (0 : ℝ) ≤ (2 * (ℓ : ℝ))⁻¹ := by positivity
    have hx1 : (2 * (ℓ : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by
        have h3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
        linarith)
    have hsq : ((2 * (ℓ : ℝ))⁻¹) ^ 2 ≤ (2 * (ℓ : ℝ))⁻¹ := by
      calc ((2 * (ℓ : ℝ))⁻¹) ^ 2 = (2 * (ℓ : ℝ))⁻¹ * (2 * (ℓ : ℝ))⁻¹ :=
            pow_two _
        _ ≤ (2 * (ℓ : ℝ))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hx1 hx0
        _ = (2 * (ℓ : ℝ))⁻¹ := mul_one _
    rw [norm_mul, hnorm, mul_pow]
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  have h4 : ‖(2 * (ℓ : ℂ))⁻¹ * signedSumFour221 X ℓ k‖ ^ 2 ≤
      (2 * (ℓ : ℝ))⁻¹ * ‖signedSumFour221 X ℓ k‖ ^ 2 := haux _ _
  have hk2 : ‖(2 * (ℓ : ℂ))⁻¹ * signedSumMk221 X ℓ k‖ ^ 2 ≤
      (2 * (ℓ : ℝ))⁻¹ * ‖signedSumMk221 X ℓ k‖ ^ 2 := haux _ _
  rw [hdev]
  calc (‖(2 * (ℓ : ℂ))⁻¹ * signedSumFour221 X ℓ k‖ +
          ‖(2 * (ℓ : ℂ))⁻¹ * signedSumMk221 X ℓ k‖) ^ 2
      ≤ 2 * (‖(2 * (ℓ : ℂ))⁻¹ * signedSumFour221 X ℓ k‖ ^ 2 +
            ‖(2 * (ℓ : ℂ))⁻¹ * signedSumMk221 X ℓ k‖ ^ 2) := by
        nlinarith [sq_nonneg
          (‖(2 * (ℓ : ℂ))⁻¹ * signedSumFour221 X ℓ k‖ -
            ‖(2 * (ℓ : ℂ))⁻¹ * signedSumMk221 X ℓ k‖)]
    _ ≤ 2 * ((2 * (ℓ : ℝ))⁻¹ * ‖signedSumFour221 X ℓ k‖ ^ 2 +
            (2 * (ℓ : ℝ))⁻¹ * ‖signedSumMk221 X ℓ k‖ ^ 2) := by
        linarith
    _ = 2 * bdhTerm221 X ℓ k := by
        unfold bdhTerm221
        ring

/-- **Medium tranche from BDH (proved implication):** under
`KummerBDHHyp221 C A k` with `0 ≤ C`, `4 ≤ A`, `k ≠ 0`, the summed
canonical deviations over the medium range are
`≤ 2√C · X/(log X)²` (for `X ≥ 2`, `log X ≥ 1`).  Cauchy–Schwarz over
the medium levels; see header for the exponent bookkeeping. -/
theorem mediumDev_le221 {C : ℝ} {A : ℕ} {k : ℤ} (hC : 0 ≤ C)
    (hA : 4 ≤ A) (hk : k ≠ 0) {X : ℕ} (hX2 : 2 ≤ X)
    (hlog : 1 ≤ Real.log (X : ℝ))
    (hbdh : KummerBDHHyp221 C A k) :
    (∑ ℓ ∈ mediumRange221 X, kummerSignedDev220 X ℓ k) ≤
      (2 * Real.sqrt C) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
  have hL : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hLne : Real.log (X : ℝ) ≠ 0 := hL.ne'
  have hmem : ∀ ℓ ∈ mediumRange221 X, ℓ.Prime ∧ 3 ≤ ℓ := by
    intro ℓ hℓ
    obtain ⟨h3, -, hp, -⟩ :=
      mem_levelRange169.mp (mediumRange221_subset_levelRange169 X hℓ)
    exact ⟨hp, h3⟩
  have hCS : (∑ ℓ ∈ mediumRange221 X, kummerSignedDev220 X ℓ k) ^ 2 ≤
      ((mediumRange221 X).card : ℝ) *
        ∑ ℓ ∈ mediumRange221 X, kummerSignedDev220 X ℓ k ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (mediumRange221 X)
      (fun _ => (1 : ℝ)) (fun ℓ => kummerSignedDev220 X ℓ k)
    simpa using h
  have hS2 : (∑ ℓ ∈ mediumRange221 X, kummerSignedDev220 X ℓ k ^ 2) ≤
      2 * (C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1)) := by
    have h1 : (∑ ℓ ∈ mediumRange221 X, kummerSignedDev220 X ℓ k ^ 2) ≤
        ∑ ℓ ∈ mediumRange221 X, 2 * bdhTerm221 X ℓ k :=
      Finset.sum_le_sum (fun ℓ hℓ =>
        devSq_le221 (hmem ℓ hℓ).1 (hmem ℓ hℓ).2 hk)
    have h2 := hbdh X hX2
    rw [← Finset.mul_sum] at h1
    linarith [h1, h2]
  have hcard2 : ((mediumRange221 X).card : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have h1 := mediumRange221_card_le hlog
    have h2 : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) ≤ Real.log (X : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le hlog
        (show ((1 : ℝ) / 2) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at h
    linarith
  have hpow : (Real.log (X : ℝ)) ^ 5 ≤ (Real.log (X : ℝ)) ^ (A + 1) :=
    pow_le_pow_right₀ hlog (by omega)
  have hS2' : (∑ ℓ ∈ mediumRange221 X, kummerSignedDev220 X ℓ k ^ 2) ≤
      2 * (C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 5) := by
    have hfrac : C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) ≤
        C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 5 :=
      div_le_div_of_nonneg_left
        (mul_nonneg hC (by positivity)) (pow_pos hL 5) hpow
    linarith [hS2, hfrac]
  have hprod : ((mediumRange221 X).card : ℝ) *
        (∑ ℓ ∈ mediumRange221 X, kummerSignedDev220 X ℓ k ^ 2) ≤
      4 * C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := by
    have hnn : (0 : ℝ) ≤
        ∑ ℓ ∈ mediumRange221 X, kummerSignedDev220 X ℓ k ^ 2 :=
      Finset.sum_nonneg (fun ℓ _ => by positivity)
    have hmul := mul_le_mul hcard2 hS2' hnn
      (by linarith : (0 : ℝ) ≤ 2 * Real.log (X : ℝ))
    have h5 : (Real.log (X : ℝ)) ^ 5 =
        (Real.log (X : ℝ)) ^ 4 * Real.log (X : ℝ) := by ring
    rw [h5] at hmul
    have heq : (2 * Real.log (X : ℝ)) *
        (2 * (C * (X : ℝ) ^ 2 /
          ((Real.log (X : ℝ)) ^ 4 * Real.log (X : ℝ)))) =
        4 * C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := by
      field_simp
      ring
    linarith [hmul, heq]
  have hsq_le : (∑ ℓ ∈ mediumRange221 X, kummerSignedDev220 X ℓ k) ^ 2 ≤
      ((2 * Real.sqrt C) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)) ^ 2 := by
    have heq2 : ((2 * Real.sqrt C) *
          ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)) ^ 2 =
        4 * C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := by
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hC]
      have h4 : ((Real.log (X : ℝ)) ^ 2) ^ 2 =
          (Real.log (X : ℝ)) ^ 4 := by ring
      rw [h4]
      field_simp
      ring
    rw [heq2]
    exact le_trans hCS hprod
  have hnn1 : (0 : ℝ) ≤
      ∑ ℓ ∈ mediumRange221 X, kummerSignedDev220 X ℓ k :=
    Finset.sum_nonneg (fun ℓ _ => kummerSignedDev220_nonneg221 X ℓ k)
  have hnn2 : (0 : ℝ) ≤
      (2 * Real.sqrt C) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    positivity
  have h := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    abs_of_nonneg hnn1, abs_of_nonneg hnn2] at h

/-! ## Tranche partition and assembly -/

/-- **Exact tranche partition:** `levelRange169 X` splits into the
small/medium/large ranges (exactly one predicate per level, for
`log X ≥ 1` so `(log X)^{1/4} ≤ (log X)^{1/2}`). -/
theorem sum_levelRange221_eq {X : ℕ} (hlog : 1 ≤ Real.log (X : ℝ)) (k : ℤ) :
    (∑ ℓ ∈ levelRange169 X, kummerSignedDev220 X ℓ k) =
      (∑ ℓ ∈ smallRange221 X, kummerSignedDev220 X ℓ k) +
        (∑ ℓ ∈ mediumRange221 X, kummerSignedDev220 X ℓ k) +
        (∑ ℓ ∈ largeRange221 X, kummerSignedDev220 X ℓ k) := by
  have hr : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) ≤
      (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)
  have hpt : ∀ ℓ : ℕ, kummerSignedDev220 X ℓ k =
      (if smallPred221 X ℓ then kummerSignedDev220 X ℓ k else 0) +
        (if mediumPred221 X ℓ then kummerSignedDev220 X ℓ k else 0) +
        (if largePred221 X ℓ then kummerSignedDev220 X ℓ k else 0) := by
    intro ℓ
    by_cases hs : (ℓ : ℝ) < (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)
    · have hsm : smallPred221 X ℓ := hs
      have hm : ¬ mediumPred221 X ℓ :=
        fun h => (not_lt.mpr h.1) hs
      have hl : ¬ largePred221 X ℓ := by
        intro h
        have h' : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) < (ℓ : ℝ) := h
        linarith
      simp [hsm, hm, hl]
    · by_cases hm2 : (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)
      · have hmed : mediumPred221 X ℓ := ⟨not_lt.mp hs, hm2⟩
        have hl : ¬ largePred221 X ℓ :=
          fun h => (not_le.mpr h) hm2
        have hsm : ¬ smallPred221 X ℓ := fun h => hs h
        simp [hsm, hmed, hl]
      · have hlarge : largePred221 X ℓ := not_le.mp hm2
        have hmed : ¬ mediumPred221 X ℓ := fun h => hm2 h.2
        have hsm : ¬ smallPred221 X ℓ := fun h => hs h
        simp [hsm, hmed, hlarge]
  calc (∑ ℓ ∈ levelRange169 X, kummerSignedDev220 X ℓ k)
      = ∑ ℓ ∈ levelRange169 X,
          ((if smallPred221 X ℓ then kummerSignedDev220 X ℓ k else 0) +
            (if mediumPred221 X ℓ then kummerSignedDev220 X ℓ k else 0) +
            (if largePred221 X ℓ then kummerSignedDev220 X ℓ k else 0)) :=
        Finset.sum_congr rfl (fun ℓ _ => hpt ℓ)
    _ = (∑ ℓ ∈ levelRange169 X,
            (if smallPred221 X ℓ then kummerSignedDev220 X ℓ k else 0)) +
          (∑ ℓ ∈ levelRange169 X,
            (if mediumPred221 X ℓ then kummerSignedDev220 X ℓ k else 0)) +
          (∑ ℓ ∈ levelRange169 X,
            (if largePred221 X ℓ then kummerSignedDev220 X ℓ k else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (∑ ℓ ∈ smallRange221 X, kummerSignedDev220 X ℓ k) +
          (∑ ℓ ∈ mediumRange221 X, kummerSignedDev220 X ℓ k) +
          (∑ ℓ ∈ largeRange221 X, kummerSignedDev220 X ℓ k) := by
        unfold smallRange221 mediumRange221 largeRange221
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]

/-- **Kummer signed remainder from BDH (Phase 221, conditional):**
`KummerBDHHyp221 C A k` (with `0 < C`, `4 ≤ A`, `k ≠ 0`) plus the two
named companion tranches `SmallTranche221 k`, `LargeTranche221 k`
imply `KummerSignedRemainder220 k`.  The medium tranche is proved from
the hypothesis (`mediumDev_le221`); the companions are assumed. -/
theorem KummerSignedRemainder220_of_BDH221 {C : ℝ} {A : ℕ} {k : ℤ}
    (hC : 0 < C) (hA : 4 ≤ A) (hk : k ≠ 0)
    (hbdh : KummerBDHHyp221 C A k)
    (hsmall : SmallTranche221 k) (hlarge : LargeTranche221 k) :
    KummerSignedRemainder220 k := by
  obtain ⟨Cs, hCs, Xs, hsb⟩ := hsmall
  obtain ⟨Cl, hCl, Xl, hlb⟩ := hlarge
  refine ⟨Cs + Cl + 2 * Real.sqrt C, by
    have h := Real.sqrt_nonneg C
    linarith, max (max Xs Xl) (max 3 ⌈Real.exp 2⌉₊), fun X hX => ?_⟩
  have hXsX : Xs ≤ X :=
    le_trans (le_max_left Xs Xl) (le_trans (le_max_left _ _) hX)
  have hXlX : Xl ≤ X :=
    le_trans (le_max_right Xs Xl) (le_trans (le_max_left _ _) hX)
  have hX3 : 3 ≤ X :=
    le_trans (le_max_left 3 ⌈Real.exp 2⌉₊)
      (le_trans (le_max_right _ _) hX)
  have hceilX : ⌈Real.exp 2⌉₊ ≤ X :=
    le_trans (le_max_right 3 ⌈Real.exp 2⌉₊)
      (le_trans (le_max_right _ _) hX)
  have hlog : 1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 2 ≤ (X : ℝ) := by
      have h2 : ((⌈Real.exp 2⌉₊ : ℕ) : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast hceilX
      exact le_trans (Nat.le_ceil _) h2
    have h3 := Real.log_le_log (Real.exp_pos 2) h1
    rw [Real.log_exp] at h3
    linarith
  have hsX := hsb X hXsX
  have hlX := hlb X hXlX
  have hmX := mediumDev_le221 hC.le hA hk (by omega) hlog hbdh
  rw [sum_levelRange221_eq hlog k]
  have htot : (Cs + Cl + 2 * Real.sqrt C) * (X : ℝ) /
        (Real.log (X : ℝ)) ^ 2 =
      Cs * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
        Cl * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
        (2 * Real.sqrt C) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    ring
  linarith [hsX, hlX, hmX, htot]

/-! ## Parseval diagonal (exact identities) -/

/-- `χ²` statistic at level `ℓ`: `(2ℓ)⁻¹∑_{j≠0}‖S_j‖²` (KUM_A Idea 3). -/
noncomputable def chiSq221ML (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ) : ℝ :=
  (2 * (ℓ : ℝ))⁻¹ *
    ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
      ‖kummerCharSum169 X ℓ a E j‖ ^ 2

/-- Equal-value pairs `(p,p') ∈ AP × AP` with `z_p = z_{p'}`. -/
noncomputable def equalPairs221 (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ) : ℕ :=
  ((apFinset169 X ℓ E ×ˢ apFinset169 X ℓ E).filter
    (fun pq => powResidueVal169 pq.1 ℓ a = powResidueVal169 pq.2 ℓ a)).card

/-- Off-diagonal equal pairs: `p ≠ p'` with `z_p = z_{p'}` — the BDH wall. -/
noncomputable def offDiagPairs221 (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ) : ℕ :=
  ((apFinset169 X ℓ E ×ˢ apFinset169 X ℓ E).filter
    (fun pq => powResidueVal169 pq.1 ℓ a = powResidueVal169 pq.2 ℓ a ∧
      pq.1 ≠ pq.2)).card

theorem norm_one_of_pow_eq_one221 {z : ℂ} {n : ℕ} (hn : n ≠ 0)
    (h : z ^ n = 1) : ‖z‖ = 1 := by
  have h1 : ‖z‖ ^ n = 1 := by rw [← norm_pow, h, norm_one]
  rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
  · exfalso
    have h2 := pow_lt_pow_left₀ hlt (norm_nonneg z) hn
    rw [h1] at h2
    simp at h2
  · exact heq
  · exfalso
    have h2 := one_lt_pow₀ hgt hn
    rw [h1] at h2
    exact lt_irrefl _ h2

theorem powResidue_norm221 {p ℓ : ℕ} {a : ℤ} (hℓ : 0 < ℓ) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) (ha : (a : ZMod p) ≠ 0) :
    ‖powResidueVal169 p ℓ a‖ = 1 ∧ (powResidueVal169 p ℓ a) ^ (2 * ℓ) = 1 := by
  have hspec := (powResidueVal169_spec p ℓ a hℓ hp hdvd ha).1
  exact ⟨norm_one_of_pow_eq_one221 (by omega) hspec, hspec⟩

/-- **Parseval identity (proved):**
`∑_{j<2ℓ}‖S_j‖² = 2ℓ · #{(p,p') : z_p = z_{p'}}`, by finite Fourier
orthogonality `∑_j (z_p conj z_{p'})^j = 2ℓ` if `z_p = z_{p'}`, else `0`.
Hypotheses: `‖z_p‖ = 1` and `z_p^{2ℓ} = 1` on the AP finset (from the
Phase 169 spec via `powResidue_norm221` in applications). -/
theorem parseval221 {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ} (_hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E,
      ‖powResidueVal169 p ℓ a‖ = 1 ∧
        (powResidueVal169 p ℓ a) ^ (2 * ℓ) = 1) :
    (∑ j ∈ Finset.range (2 * ℓ), ‖kummerCharSum169 X ℓ a E j‖ ^ 2) =
      (2 * (ℓ : ℝ)) * (equalPairs221 X ℓ a E : ℝ) := by
  have hC : (∑ j ∈ Finset.range (2 * ℓ),
        ((‖kummerCharSum169 X ℓ a E j‖ ^ 2 : ℝ) : ℂ)) =
      (2 * (ℓ : ℂ)) * ((equalPairs221 X ℓ a E : ℕ) : ℂ) := by
    calc (∑ j ∈ Finset.range (2 * ℓ),
          ((‖kummerCharSum169 X ℓ a E j‖ ^ 2 : ℝ) : ℂ))
        = ∑ j ∈ Finset.range (2 * ℓ),
            kummerCharSum169 X ℓ a E j *
              conj (kummerCharSum169 X ℓ a E j) :=
          Finset.sum_congr rfl (fun j _ => by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq])
      _ = ∑ j ∈ Finset.range (2 * ℓ),
            ∑ p ∈ apFinset169 X ℓ E, ∑ p' ∈ apFinset169 X ℓ E,
              (powResidueVal169 p ℓ a *
                conj (powResidueVal169 p' ℓ a)) ^ j := by
          apply Finset.sum_congr rfl
          intro j _
          have hconj : conj (kummerCharSum169 X ℓ a E j) =
              ∑ p' ∈ apFinset169 X ℓ E,
                (conj (powResidueVal169 p' ℓ a)) ^ j := by
            unfold kummerCharSum169
            simp only [map_sum, map_pow]
          rw [hconj]
          unfold kummerCharSum169
          rw [Finset.sum_mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          apply Finset.sum_congr rfl
          intro p' _
          rw [mul_pow]
      _ = ∑ p ∈ apFinset169 X ℓ E, ∑ p' ∈ apFinset169 X ℓ E,
            ∑ j ∈ Finset.range (2 * ℓ),
              (powResidueVal169 p ℓ a *
                conj (powResidueVal169 p' ℓ a)) ^ j := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.sum_comm]
      _ = ∑ p ∈ apFinset169 X ℓ E, ∑ p' ∈ apFinset169 X ℓ E,
            (if powResidueVal169 p ℓ a = powResidueVal169 p' ℓ a
              then (2 * (ℓ : ℂ)) else 0) := by
          apply Finset.sum_congr rfl
          intro p hp
          apply Finset.sum_congr rfl
          intro p' hp'
          have hwpow : (powResidueVal169 p ℓ a *
              conj (powResidueVal169 p' ℓ a)) ^ (2 * ℓ) = 1 := by
            rw [mul_pow]
            have hc : (conj (powResidueVal169 p' ℓ a)) ^ (2 * ℓ) =
                conj ((powResidueVal169 p' ℓ a) ^ (2 * ℓ)) := by
              simp only [map_pow]
            rw [hc, (hz p' hp').2]
            simp [(hz p hp).2]
          have hw1 : (powResidueVal169 p ℓ a *
                conj (powResidueVal169 p' ℓ a) = 1) ↔
              powResidueVal169 p ℓ a = powResidueVal169 p' ℓ a := by
            have hnorm1 : powResidueVal169 p' ℓ a *
                conj (powResidueVal169 p' ℓ a) = 1 := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, (hz p' hp').1]
              norm_num
            constructor
            · intro h
              calc powResidueVal169 p ℓ a
                  = powResidueVal169 p ℓ a *
                      (powResidueVal169 p' ℓ a *
                        conj (powResidueVal169 p' ℓ a)) := by
                    rw [hnorm1, mul_one]
                _ = (powResidueVal169 p ℓ a *
                      conj (powResidueVal169 p' ℓ a)) *
                      powResidueVal169 p' ℓ a := by ring
                _ = powResidueVal169 p' ℓ a := by rw [h, one_mul]
            · intro h
              rw [h]
              exact hnorm1
          by_cases heq : powResidueVal169 p ℓ a =
              powResidueVal169 p' ℓ a
          · rw [ite_eq_left heq, hw1.mpr heq]
            simp only [one_pow, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, mul_one]
            push_cast
            ring
          · rw [ite_eq_right heq]
            have hw : powResidueVal169 p ℓ a *
                conj (powResidueVal169 p' ℓ a) ≠ 1 :=
              fun h => heq (hw1.mp h)
            have hmul := geom_sum_mul (powResidueVal169 p ℓ a *
              conj (powResidueVal169 p' ℓ a)) (2 * ℓ)
            rw [hwpow] at hmul
            have h0 : (∑ j ∈ Finset.range (2 * ℓ),
                (powResidueVal169 p ℓ a *
                  conj (powResidueVal169 p' ℓ a)) ^ j) *
                (powResidueVal169 p ℓ a *
                  conj (powResidueVal169 p' ℓ a) - 1) = 0 := by
              rw [hmul]; simp
            exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hw)
      _ = (2 * (ℓ : ℂ)) * ((equalPairs221 X ℓ a E : ℕ) : ℂ) := by
          unfold equalPairs221
          rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const,
            nsmul_eq_mul, mul_comm]
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.ofReal_pow] using hC

/-- **χ² identity (proved):**
`chiSq221ML = #{equal pairs} − N²/(2ℓ)`, i.e. diagonal `N` plus
off-diagonal equal pairs minus the mean `N²/(2ℓ)`. -/
theorem chiSq_eq221 {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E,
      ‖powResidueVal169 p ℓ a‖ = 1 ∧
        (powResidueVal169 p ℓ a) ^ (2 * ℓ) = 1) :
    chiSq221ML X ℓ a E = (equalPairs221 X ℓ a E : ℝ) -
      ((apFinset169 X ℓ E).card : ℝ) ^ 2 / (2 * (ℓ : ℝ)) := by
  have hP := parseval221 hℓ hz
  have hsplit : (∑ j ∈ Finset.range (2 * ℓ),
        ‖kummerCharSum169 X ℓ a E j‖ ^ 2) =
      ‖kummerCharSum169 X ℓ a E 0‖ ^ 2 +
        ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖kummerCharSum169 X ℓ a E j‖ ^ 2 :=
    (Finset.add_sum_erase _ _
      (Finset.mem_range.mpr (by omega))).symm
  have h0 : ‖kummerCharSum169 X ℓ a E 0‖ ^ 2 =
      ((apFinset169 X ℓ E).card : ℝ) ^ 2 := by
    simp [kummerCharSum169_zero]
  have herase : (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSum169 X ℓ a E j‖ ^ 2) =
      (2 * (ℓ : ℝ)) * (equalPairs221 X ℓ a E : ℝ) -
        ((apFinset169 X ℓ E).card : ℝ) ^ 2 := by
    linarith [hsplit, hP, h0]
  have h2ℓne : (2 * (ℓ : ℝ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hℓ.ne')
  unfold chiSq221ML
  rw [herase]
  field_simp

/-- **Diagonal/off-diagonal split (proved):**
`#{equal pairs} = N + #{off-diagonal equal pairs}`. -/
theorem equalPairs221_eq {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ} :
    equalPairs221 X ℓ a E =
      (apFinset169 X ℓ E).card + offDiagPairs221 X ℓ a E := by
  unfold equalPairs221 offDiagPairs221
  set T := (apFinset169 X ℓ E ×ˢ apFinset169 X ℓ E).filter
    (fun pq => powResidueVal169 pq.1 ℓ a = powResidueVal169 pq.2 ℓ a)
    with hT
  have hdiag : (T.filter (fun pq => pq.1 = pq.2)).card =
      (apFinset169 X ℓ E).card := by
    refine (Finset.card_bij (fun p _ => (p, p)) ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_filter]
      refine ⟨?_, rfl⟩
      rw [hT, Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr ⟨hp, hp⟩, rfl⟩
    · intro p₁ _ p₂ _ h
      exact congrArg Prod.fst h
    · intro pq hpq
      rw [Finset.mem_filter] at hpq
      have hprod := (Finset.mem_filter.mp hpq.1).1
      have hp1 : pq.1 ∈ apFinset169 X ℓ E :=
        (Finset.mem_product.mp hprod).1
      exact ⟨pq.1, hp1, Prod.ext rfl hpq.2⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := T)
    (fun pq => pq.1 = pq.2)
  have hoff : T.filter (fun pq => ¬ pq.1 = pq.2) =
      (apFinset169 X ℓ E ×ˢ apFinset169 X ℓ E).filter
        (fun pq => powResidueVal169 pq.1 ℓ a =
          powResidueVal169 pq.2 ℓ a ∧ pq.1 ≠ pq.2) := by
    rw [hT, Finset.filter_filter]
  rw [hdiag, hoff] at hsplit
  omega

/-- Cauchy–Schwarz for complex sums: `‖∑_{j∈s}S_j‖² ≤ #s·∑‖S_j‖²`. -/
theorem normSumSq_le221 (s : Finset ℕ) (S : ℕ → ℂ) :
    ‖∑ j ∈ s, S j‖ ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, ‖S j‖ ^ 2 := by
  have h1 : ‖∑ j ∈ s, S j‖ ≤ ∑ j ∈ s, ‖S j‖ := norm_sum_le _ _
  have h2 : (∑ j ∈ s, ‖S j‖) ^ 2 ≤
      (s.card : ℝ) * ∑ j ∈ s, ‖S j‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
      (fun j => ‖S j‖)
    simpa using h
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2

/-- **BDH term ≤ Parseval pairs (proved):** each signed-sum piece of
`bdhTerm221` is at most `2ℓ` times the equal-pair count, hence
`bdhTerm221_ℓ ≤ 2ℓ·(EP^{(4)}_ℓ + EP^{(k)}_ℓ)`.  The `p = p'` diagonal
inside `EP` is exactly `N_ℓ` (`equalPairs221_eq`); the off-diagonal
remainder is the BDH wall. -/
theorem bdhTerm_le221 {X ℓ : ℕ} {k : ℤ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    (hk : k ≠ 0) :
    bdhTerm221 X ℓ k ≤ (2 * (ℓ : ℝ)) *
      ((equalPairs221 X ℓ (4 : ℤ) (E4' ℓ k) : ℝ) +
        (equalPairs221 X ℓ k (Ek' ℓ k) : ℝ)) := by
  have hz4 : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k),
      ‖powResidueVal169 p ℓ (4 : ℤ)‖ = 1 ∧
        (powResidueVal169 p ℓ (4 : ℤ)) ^ (2 * ℓ) = 1 := by
    intro p hp
    obtain ⟨-, -, hp', hpE, hdvd⟩ := mem_apFinset169.mp hp
    exact powResidue_norm221 hℓp.pos hp' hdvd
      (four_intCast_ne_zero_of_not_mem_E4' hℓp k hp' hpE)
  have hzk : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k),
      ‖powResidueVal169 p ℓ k‖ = 1 ∧
        (powResidueVal169 p ℓ k) ^ (2 * ℓ) = 1 := by
    intro p hp
    obtain ⟨-, -, hp', hpE, hdvd⟩ := mem_apFinset169.mp hp
    exact powResidue_norm221 hℓp.pos hp' hdvd
      (k_intCast_ne_zero_of_not_mem_Ek' hℓp hk hp' hpE)
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have h2ℓne : (2 * (ℓ : ℝ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega : ℓ ≠ 0))
  have hterm : ∀ (a : ℤ) (E : Finset ℕ) (s : Finset ℕ),
      s ⊆ Finset.range (2 * ℓ) →
      (∀ p ∈ apFinset169 X ℓ E, ‖powResidueVal169 p ℓ a‖ = 1 ∧
        (powResidueVal169 p ℓ a) ^ (2 * ℓ) = 1) →
      (2 * (ℓ : ℝ))⁻¹ *
          ‖∑ j ∈ s, kummerCharSum169 X ℓ a E j‖ ^ 2 ≤
        (2 * (ℓ : ℝ)) * (equalPairs221 X ℓ a E : ℝ) := by
    intro a E s hs hz
    have hP := parseval221 hℓp.pos hz
    have hcard : (s.card : ℝ) ≤ 2 * (ℓ : ℝ) := by
      have h := Finset.card_le_card hs
      rw [Finset.card_range] at h
      have hR : (s.card : ℝ) ≤ ((2 * ℓ : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at hR
      exact hR
    have hsum : (∑ j ∈ s, ‖kummerCharSum169 X ℓ a E j‖ ^ 2) ≤
        ∑ j ∈ Finset.range (2 * ℓ), ‖kummerCharSum169 X ℓ a E j‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun j _ _ => by positivity)
    have hnn : (0 : ℝ) ≤ ∑ j ∈ s, ‖kummerCharSum169 X ℓ a E j‖ ^ 2 :=
      Finset.sum_nonneg (fun j _ => by positivity)
    have hmul : ‖∑ j ∈ s, kummerCharSum169 X ℓ a E j‖ ^ 2 ≤
        (2 * (ℓ : ℝ)) *
          ((2 * (ℓ : ℝ)) * (equalPairs221 X ℓ a E : ℝ)) := by
      have h1 := normSumSq_le221 s (fun j => kummerCharSum169 X ℓ a E j)
      have h2 : (s.card : ℝ) * ∑ j ∈ s, ‖kummerCharSum169 X ℓ a E j‖ ^ 2 ≤
          (2 * (ℓ : ℝ)) *
            (∑ j ∈ Finset.range (2 * ℓ),
              ‖kummerCharSum169 X ℓ a E j‖ ^ 2) :=
        mul_le_mul hcard hsum hnn (by positivity)
      rw [hP] at h2
      exact le_trans h1 h2
    calc (2 * (ℓ : ℝ))⁻¹ *
          ‖∑ j ∈ s, kummerCharSum169 X ℓ a E j‖ ^ 2
        ≤ (2 * (ℓ : ℝ))⁻¹ *
            ((2 * (ℓ : ℝ)) *
              ((2 * (ℓ : ℝ)) * (equalPairs221 X ℓ a E : ℝ))) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (2 * (ℓ : ℝ)) * (equalPairs221 X ℓ a E : ℝ) := by
          field_simp
  have h4t := hterm (4 : ℤ) (E4' ℓ k)
    (((Finset.range (2 * ℓ)).erase 0).erase ℓ)
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hz4
  have hkt := hterm k (Ek' ℓ k) ((Finset.range (2 * ℓ)).erase 0)
    (Finset.erase_subset _ _) hzk
  unfold bdhTerm221
  rw [mul_add, mul_add]
  exact add_le_add h4t hkt

/-- **Diagonal/off-diagonal split of the BDH term (proved):**
`bdhTerm221_ℓ ≤ 2ℓ·(diagonal counts) + 2ℓ·(off-diagonal equal pairs)`.
The first summand is bounded unconditionally over the medium range
(`sum_diag221_le`); the second is exactly the off-diagonal-in-`ℓ`
content hypothesised in `KummerBDHHyp221`. -/
theorem bdhTerm_split221 {X ℓ : ℕ} {k : ℤ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    (hk : k ≠ 0) :
    bdhTerm221 X ℓ k ≤ (2 * (ℓ : ℝ)) * diagCount221 X ℓ k +
      (2 * (ℓ : ℝ)) *
        ((offDiagPairs221 X ℓ (4 : ℤ) (E4' ℓ k) : ℝ) +
          (offDiagPairs221 X ℓ k (Ek' ℓ k) : ℝ)) := by
  have hle := bdhTerm_le221 (X := X) hℓp hℓ3 hk
  have e4 : (equalPairs221 X ℓ (4 : ℤ) (E4' ℓ k) : ℝ) =
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) +
        (offDiagPairs221 X ℓ (4 : ℤ) (E4' ℓ k) : ℝ) := by
    exact_mod_cast equalPairs221_eq (X := X) (ℓ := ℓ) (a := (4 : ℤ))
      (E := E4' ℓ k)
  have ek : (equalPairs221 X ℓ k (Ek' ℓ k) : ℝ) =
      ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) +
        (offDiagPairs221 X ℓ k (Ek' ℓ k) : ℝ) := by
    exact_mod_cast equalPairs221_eq (X := X) (ℓ := ℓ) (a := k)
      (E := Ek' ℓ k)
  have hring : (2 * (ℓ : ℝ)) *
        ((equalPairs221 X ℓ (4 : ℤ) (E4' ℓ k) : ℝ) +
          (equalPairs221 X ℓ k (Ek' ℓ k) : ℝ)) =
      (2 * (ℓ : ℝ)) * diagCount221 X ℓ k +
        (2 * (ℓ : ℝ)) *
          ((offDiagPairs221 X ℓ (4 : ℤ) (E4' ℓ k) : ℝ) +
            (offDiagPairs221 X ℓ k (Ek' ℓ k) : ℝ)) := by
    rw [e4, ek]
    unfold diagCount221
    ring
  linarith [hle, hring]

/-- **Medium diagonal part bound (proved):**
`∑_{med} 2ℓ·diagCount_ℓ ≤ #med·(2X + 4(log X)^{1/2})`, from
`diagCount_ℓ ≤ X/ℓ + 2` (Phase 172) and `ℓ ≤ (log X)^{1/2}`.  This is
the exact diagonal contribution to the BDH left-hand side; it fits the
BDH scale `X²/(log X)^{A+1}` with `√X`/polylog slack for large `X`. -/
theorem sum_diag221_le {X : ℕ} (k : ℤ) :
    (∑ ℓ ∈ mediumRange221 X, (2 * (ℓ : ℝ)) * diagCount221 X ℓ k) ≤
      ((mediumRange221 X).card : ℝ) *
        (2 * (X : ℝ) + 4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)) := by
  have hterm : ∀ ℓ ∈ mediumRange221 X,
      (2 * (ℓ : ℝ)) * diagCount221 X ℓ k ≤
        2 * (X : ℝ) + 4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) := by
    intro ℓ hℓ
    have hℓ3 : 3 ≤ ℓ :=
      (mem_levelRange169.mp ((Finset.mem_filter.mp hℓ).1)).1
    have hℓpos : 0 < ℓ := by omega
    have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓpos
    have hℓne : (ℓ : ℝ) ≠ 0 := hℓR.ne'
    have h2 : (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) :=
      (Finset.mem_filter.mp hℓ).2.2
    have h4 := apFinset169_card_le172 (X := X) hℓpos (E4' ℓ k)
    have hk := apFinset169_card_le172 (X := X) hℓpos (Ek' ℓ k)
    have heq : (X : ℝ) / (2 * (ℓ : ℝ)) + (X : ℝ) / (2 * (ℓ : ℝ)) =
        (X : ℝ) * (ℓ : ℝ)⁻¹ := by
      field_simp
      ring
    have hdiag : diagCount221 X ℓ k ≤ (X : ℝ) * (ℓ : ℝ)⁻¹ + 2 := by
      unfold diagCount221
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiag
      (show (0 : ℝ) ≤ 2 * (ℓ : ℝ) by positivity)
    have heq2 : (2 * (ℓ : ℝ)) * ((X : ℝ) * (ℓ : ℝ)⁻¹ + 2) =
        2 * (X : ℝ) + 4 * (ℓ : ℝ) := by
      field_simp
      ring
    rw [heq2] at hmul
    linarith
  calc (∑ ℓ ∈ mediumRange221 X, (2 * (ℓ : ℝ)) * diagCount221 X ℓ k)
      ≤ ∑ _ℓ ∈ mediumRange221 X,
          (2 * (X : ℝ) + 4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)) :=
        Finset.sum_le_sum hterm
    _ = ((mediumRange221 X).card : ℝ) *
          (2 * (X : ℝ) + 4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

end ProofGen.Erdos479
