module

public import ProofGen.Erdos479.Phase237SignedEquid
public import ProofGen.Erdos479.Phase278ClassCountBudget

/-!
# Erdős Problem 479: Phase 300 — second-moment defect bound implies the signed
positive statement, and the max-route arithmetic gate

Two small interface lemmas.

## 1. `nuFour_ge_of_classCount_secondMoment`

The exact class-count identities of Phase 237/278 say that the signed deviation is
one coordinate of the centred class-count vector:

`ν_p − m_p = N_{a_p} − ω_p/φ_p` (`nuFour_sub_mainTermFour_eq_resCount237`),
`∑_{v unit} (N_v − ω_p/φ_p) = 0` (`sum_centered_resCount237`),
`∑_{v unit} (N_v − ω_p/φ_p)² = φ_p · SM_p` (`sum_sq_centered_resCount237`),

where `SM_p = charSecondMomentTermFour k p`.  The coordinate defect bound
`signed_coord_sq_le_defect237` is their Cauchy–Schwarz consequence
`(ν_p − m_p)² ≤ (φ_p − 1) · SM_p`.  This file closes the interface: if the
weighted defect `(φ_p − 1) · (φ_p · SM_p)` is at most `(1 − c)² m_p²` and `c ≤ 1`,
then `c · m_p ≤ ν_p`.  It is a *conditional* transfer statement: it does not
discharge `BadSetPointwise257 c` for any `c > 0` (the only in-tree defect bound is
too weak to meet the required threshold), and it proves no infinitude.  Erdős 479
remains **OPEN**.

## 2. `max265_bound_lt_required`

The arithmetic gate behind the `max265` route: the concentrated within-class
maximum `m²/(φ − 1)` is strictly below the required level `m²φ(φ − 1)` once
`φ ≥ 2`, `m > 0`.  Note the literal target was stated with only `0 ≤ c`; that form
is **false** (counterexample `φ = 2`, `m = 1`, `c = 100`: `9801 < 2` fails), and the
proof of the intended bound uses `(1 − c)² ≤ 1`, i.e. `c ≤ 1`.  We prove the
corrected true form under `0 ≤ c ≤ 1` and record the refutation of the literal
form as `max265_bound_lt_required_needs_hc1`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. Second-moment defect bound ⟹ signed positive statement -/

/-- **Second-moment defect bound implies the signed positive statement.**
If the weighted per-prime defect `(φ_p − 1) · (φ_p · SM_p)` is at most
`(1 − c)² m_p²` with `c ≤ 1`, then `c · m_p ≤ ν_p`.

The proof chain is `(ν_p − m_p)² ≤ (φ_p − 1) · SM_p ≤ (φ_p − 1) · (φ_p · SM_p)
≤ (1 − c)² m_p²`, whence `|ν_p − m_p| ≤ (1 − c) m_p` and finally
`c · m_p ≤ ν_p`. -/
theorem nuFour_ge_of_classCount_secondMoment {k : ℤ} {p : ℕ} {c : ℝ}
    (hp : p ∈ admissibleFourPrimes k) [NeZero (ordFour p)] (hc : c ≤ 1)
    (h : ((Nat.totient (ordFour p) : ℝ) - 1) *
          ((Nat.totient (ordFour p) : ℝ) * charSecondMomentTermFour k p)
        ≤ (1 - c) ^ 2 * (mainTermFour k p) ^ 2) :
    c * mainTermFour k p ≤ (nuFour k p : ℝ) := by
  have hdpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hφpos : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hdpos
  have hφ1 : (1 : ℝ) ≤ (Nat.totient (ordFour p) : ℝ) := by
    have ht : (1 : ℕ) ≤ Nat.totient (ordFour p) := by
      have := Nat.totient_pos.mpr hdpos; omega
    exact_mod_cast ht
  -- The per-prime second moment is nonnegative (a sum of squared norms over `φ²`).
  have hSM : 0 ≤ charSecondMomentTermFour k p := by
    unfold charSecondMomentTermFour
    positivity
  have hm : 0 ≤ mainTermFour k p := mainTermFour_nonneg
  -- Coordinate defect bound: `(ν − m)² ≤ (φ − 1)·SM`.
  have hdef : ((nuFour k p : ℝ) - mainTermFour k p) ^ 2 ≤
      ((Nat.totient (ordFour p) : ℝ) - 1) * charSecondMomentTermFour k p :=
    signed_coord_sq_le_defect237 hp
  -- Upgrade `(φ − 1)·SM` to `(φ − 1)·(φ·SM)` using `SM ≥ 0`, `φ ≥ 1`.
  have hstep : ((Nat.totient (ordFour p) : ℝ) - 1) * charSecondMomentTermFour k p ≤
      ((Nat.totient (ordFour p) : ℝ) - 1) *
        ((Nat.totient (ordFour p) : ℝ) * charSecondMomentTermFour k p) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    calc charSecondMomentTermFour k p = 1 * charSecondMomentTermFour k p :=
          (one_mul _).symm
      _ ≤ (Nat.totient (ordFour p) : ℝ) * charSecondMomentTermFour k p :=
          mul_le_mul_of_nonneg_right hφ1 hSM
  have hsq : ((nuFour k p : ℝ) - mainTermFour k p) ^ 2 ≤
      (1 - c) ^ 2 * (mainTermFour k p) ^ 2 := le_trans hdef (le_trans hstep h)
  have hsq' : ((nuFour k p : ℝ) - mainTermFour k p) ^ 2 ≤
      ((1 - c) * mainTermFour k p) ^ 2 := by
    rw [← mul_pow] at hsq
    exact hsq
  have h1c : (0 : ℝ) ≤ 1 - c := by linarith
  have habs : |(nuFour k p : ℝ) - mainTermFour k p| ≤ (1 - c) * mainTermFour k p := by
    have h' : |(nuFour k p : ℝ) - mainTermFour k p| ≤
        |(1 - c) * mainTermFour k p| := sq_le_sq.mp hsq'
    rwa [abs_of_nonneg (mul_nonneg h1c hm)] at h'
  have hle : -((1 - c) * mainTermFour k p) ≤ (nuFour k p : ℝ) - mainTermFour k p :=
    neg_le_of_abs_le habs
  linarith

/-! ## 2. The max-route arithmetic gate -/

/-- **Max-route arithmetic gate (corrected form).**
For `φ ≥ 2`, `m > 0` and `0 ≤ c ≤ 1`:
`(1 − c)² m² / (φ − 1) < m² φ (φ − 1) = (m φ)² (φ − 1) / φ`.

The extra hypothesis `c ≤ 1` is needed: the literal statement with only `0 ≤ c`
is false (see `max265_bound_lt_required_needs_hc1`). -/
theorem max265_bound_lt_required {φ : ℕ} (hφ : 2 ≤ φ) {m c : ℝ} (hm : 0 < m)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (1 - c) ^ 2 * m ^ 2 / ((φ : ℝ) - 1) <
      (m * (φ : ℝ)) ^ 2 * ((φ : ℝ) - 1) / (φ : ℝ) := by
  have hφR : (2 : ℝ) ≤ (φ : ℝ) := by exact_mod_cast hφ
  have hφpos : (0 : ℝ) < (φ : ℝ) := by linarith
  have hφm1 : (0 : ℝ) < (φ : ℝ) - 1 := by linarith
  have hm2 : (0 : ℝ) < m ^ 2 := by positivity
  -- `(1 − c)² ≤ 1` for `0 ≤ c ≤ 1`.
  have hsq1 : (1 - c) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hc1), hc0, hc1]
  -- Left side is at most `m² / (φ − 1)`.
  have hLHS : (1 - c) ^ 2 * m ^ 2 / ((φ : ℝ) - 1) ≤ m ^ 2 / ((φ : ℝ) - 1) := by
    rw [div_le_div_iff_of_pos_right hφm1]
    simpa using mul_le_mul_of_nonneg_right hsq1 hm2.le
  -- `1 < φ (φ − 1)²` for `φ ≥ 2`.
  have hfac : (1 : ℝ) < (φ : ℝ) * ((φ : ℝ) - 1) ^ 2 := by nlinarith
  -- Hence `m² / (φ − 1) < m² · (φ (φ − 1))`.
  have hmid : m ^ 2 / ((φ : ℝ) - 1) < m ^ 2 * ((φ : ℝ) * ((φ : ℝ) - 1)) := by
    rw [div_lt_iff₀ hφm1]
    nlinarith [mul_lt_mul_of_pos_left hfac hm2]
  -- Rewrite the right side.
  have hRHS : (m * (φ : ℝ)) ^ 2 * ((φ : ℝ) - 1) / (φ : ℝ) =
      m ^ 2 * ((φ : ℝ) * ((φ : ℝ) - 1)) := by
    field_simp
  calc (1 - c) ^ 2 * m ^ 2 / ((φ : ℝ) - 1)
      ≤ m ^ 2 / ((φ : ℝ) - 1) := hLHS
    _ < m ^ 2 * ((φ : ℝ) * ((φ : ℝ) - 1)) := hmid
    _ = (m * (φ : ℝ)) ^ 2 * ((φ : ℝ) - 1) / (φ : ℝ) := hRHS.symm

/-- **The literal form without `c ≤ 1` is false.** At `φ = 2`, `m = 1`, `c = 100`
(so `2 ≤ φ`, `0 < m`, `0 ≤ c`) the left side is `9801` while the right side is `2`. -/
theorem max265_bound_lt_required_needs_hc1 :
    ¬ ((1 - (100 : ℝ)) ^ 2 * (1 : ℝ) ^ 2 / (((2 : ℕ) : ℝ) - 1) <
        ((1 : ℝ) * ((2 : ℕ) : ℝ)) ^ 2 * (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ)) := by
  norm_num

end ProofGen.Erdos479
