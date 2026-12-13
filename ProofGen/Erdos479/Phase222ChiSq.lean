module

public import ProofGen.Erdos479.Phase221DyadicCS
public import ProofGen.Erdos479.Phase221MediumL
public import ProofGen.Erdos479.Phase133Hilbert

/-!
# Erdős Problem 479: Phase 222 — The summed `χ²` bound: exact diagonal + off-diagonal reduction

Phase 221 (`Phase221DyadicCS.lean`) reduced the canonical signed Kummer
remainder to the **summed** `χ²` hypothesis `DyadicChiSqHyp221`: for both
`a = 4` (on `E4' ℓ k`) and `a = k` (on `Ek' ℓ k`),

```
∑_{ℓ ∈ levelRange169 X} χ²_ℓ ≤ C · X·√X / (log X)^6 ,
χ²_ℓ = ∑_{v ∈ μ_{2ℓ}} (N_v − N/(2ℓ))² .
```

This file attacks that summed bound directly by the Parseval pair
expansion (Phase 221 `parseval_signed221`):

```
χ²_ℓ = (2ℓ)⁻¹ ∑_{j≠0} ‖S_j‖²,     ‖S_j‖² = ∑_{p,p'} z_p^j · conj(z_{p'}^j).
```

## Corrections to the sketched diagonal arithmetic (read first)

1. **The `(2ℓ−1)` factor.** Summing the diagonal `p = p'` over *all*
   `j ≠ 0` gives `(2ℓ−1)` copies of `1` per `p`, not one.  The exact
   diagonal contribution is therefore `((2ℓ−1)/(2ℓ))·N_ℓ`, **not**
   `(2ℓ)⁻¹·N_ℓ` (the latter drops the `j`-sum).  The target scale is
   unaffected: `((2ℓ−1)/(2ℓ))·N_ℓ ≤ N_ℓ`.
2. **The AP count actually available.** The proved bound is the trivial
   `N_ℓ ≤ X/(2ℓ) + 1` (`apFinset169_card_le172`, Phase 172), which loses
   a `log X` against the true AP density `X/((ℓ−1)·log X)` (uniform
   PNT/Brun–Titchmarsh for APs to modulus `2ℓ`, `ℓ ≤ √X·log X`, is not
   in the project: Phase 135's weak BT has `√φ(q)·√(log X)` losses).
   With the trivial bound the summed diagonal is `O(X·log X)`, not
   `O(X/log X)`.  This still fits below the target `X^{3/2}/(log X)^6`
   eventually, because `4·log^7 X ≤ √X` eventually
   (`eventually_log_pow_le_sqrt172`, Phase 172) — and that eventual
   comparison with the explicit constant `1` is what is proved here
   (`diagSum_eventually_le222`).

## What is proved here

1. **Expansion** (`offDiagChiSq222_cast_eq`, tier C): for any family `z`
   with `(2ℓ)`-th-root values on the AP finset, the off-diagonal part
   `offDiagChiSq222 = χ²_ℓ − diag_ℓ` (cast to `ℂ`) equals
   `(2ℓ)⁻¹∑_p∑_{p'≠p}∑_{j≠0} z_p^j·conj(z_{p'}^j)` — the `p ≠ p'`
   contribution after interchanging the `j`- and pair-sums.  The
   diagonal part is `diagChiSq222 X ℓ E = ((2ℓ−1)/(2ℓ))·N_ℓ`.
2. **Diagonal bound** (tier B): `∑_{ℓ∈levelRange} diag_ℓ ≤ 4·X·log X`
   for `X ≥ 16`, hence `≤ X·√X/(log X)^6` eventually (both `a = 4` and
   `a = k` exception families).
3. **Reduction** (tier A): with `OffDiagChiSqHyp222 k` the named open
   hypothesis bounding `|∑_ℓ offDiagChiSq222_ℓ|` by
   `C·X√X/(log X)^6` for both `a = 4` and `a = k`,
   `DyadicChiSqHyp221_of_offDiag222` proves
   `OffDiagChiSqHyp222 k → DyadicChiSqHyp221 k` with constant `C+1`
   (the `+1` is the proved diagonal), and
   `OffDiagChiSqHyp222_of_dyadic222` proves the converse with the same
   constant — modulo the proved diagonal the two hypotheses are
   equivalent.  The content of `DyadicChiSqHyp221` beyond the diagonal
   is exactly the off-diagonal-in-`ℓ` sum: for fixed `p ≠ p'` the inner
   sum over `ℓ, j` involves `ℓ`-th power-residue characters over
   *different* fields `ℚ(ζ_{2ℓ})`, and no orthogonality in `ℓ` is
   available.
4. **Trivial off-diagonal baseline:** `∑_ℓ|off_ℓ| ≤ X²/2 + 3X·log X +
   2√X·log X` (`sum_abs_offDiag222_le`, specialised to
   `powResidueVal169` in `sum_abs_offDiag222_pow_le`), by the triangle
   inequality on the triple sum.  Its `X²/2` main term exceeds the
   target `X^{3/2}/(log X)^6` by a factor `≍ √X·(log X)^6/2` — this is
   the wall, recorded as a baseline only.

## Why the sharp large sieve (Phase 133) does not apply

`largeSieve_prim_sharp` (Phase 133) bounds
`∑_{q≤Q}∑^*_χ ‖∑_{n≤N} a_n χ(n)‖²` for coefficients `a_n` **independent
of `q`**.  Here the summand at level `ℓ` is a sum over the
`ℓ`-dependent AP finset of `(z_{p,ℓ,a})^j`: the coefficients depend
jointly on `(p, ℓ)`, the modulus itself varies with the summand, and by
Phase 220 the individual `S_j` are not even determined by the
`powResidueVal169` spec (unit twists move them).  There is no
identification with a fixed-coefficient character sum, so Phase 133
gives no bound on the off-diagonal sum; the best unconditional bound
proved here for it is the trivial triangle bound
(`sum_abs_offDiag222_le`), whose `X²/2` main term exceeds the target
scale by a factor `≍ √X·(log X)^6/2` and is recorded only as the
baseline.

`OffDiagChiSqHyp222`, `DyadicChiSqHyp221` and Erdős 479 remain **open**;
no infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## The exact diagonal and off-diagonal parts of `χ²_ℓ` -/

/-- **Exact diagonal part of `χ²_ℓ` (Phase 222):** the `p = p'`
contribution to `(2ℓ)⁻¹∑_{j≠0}‖S_j‖²`.  For each `p` and each of the
`2ℓ−1` exponents `j ≠ 0`, the diagonal pair term is
`z_p^j·conj(z_p^j) = 1`, so the contribution is `((2ℓ−1)/(2ℓ))·N_ℓ`
with `N_ℓ = #(apFinset169 X ℓ E)`.  (The sketch's `(2ℓ)⁻¹·N_ℓ` drops
the `j`-sum; see the file header.) -/
noncomputable def diagChiSq222 (X ℓ : ℕ) (E : Finset ℕ) : ℝ :=
  ((2 * (ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
    ((apFinset169 X ℓ E).card : ℝ)

/-- **Off-diagonal part of `χ²_ℓ` (Phase 222):** `χ²_ℓ − diag_ℓ`, where
`χ²_ℓ = chiSq221 z X ℓ a E` is Phase 221's class-count statistic.  By
`offDiagChiSq222_cast_eq` below this is the `p ≠ p'` pair contribution
`(2ℓ)⁻¹∑_{p≠p'}∑_{j≠0} z_p^j·conj(z_{p'}^j)` (a real number, although
the individual pair terms are complex). -/
noncomputable def offDiagChiSq222 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) : ℝ :=
  chiSq221 z X ℓ a E - diagChiSq222 X ℓ E

/-- **Per-level decomposition (Phase 222):** `χ²_ℓ = diag_ℓ + off_ℓ`
by definition of the off-diagonal part. -/
theorem chiSq221_eq_diag_add_off222 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) :
    chiSq221 z X ℓ a E =
      diagChiSq222 X ℓ E + offDiagChiSq222 z X ℓ a E := by
  rw [offDiagChiSq222]
  ring

/-- The diagonal part is nonnegative for `ℓ ≥ 1`. -/
theorem diagChiSq222_nonneg {X ℓ : ℕ} (hℓ : 0 < ℓ) (E : Finset ℕ) :
    0 ≤ diagChiSq222 X ℓ E := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  unfold diagChiSq222
  apply mul_nonneg _ (Nat.cast_nonneg _)
  apply div_nonneg _ (by positivity)
  have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  linarith

/-- The diagonal part is at most the AP count `N_ℓ` (for `ℓ ≥ 1`),
since `(2ℓ−1)/(2ℓ) ≤ 1`. -/
theorem diagChiSq222_le_card {X ℓ : ℕ} (hℓ : 0 < ℓ) (E : Finset ℕ) :
    diagChiSq222 X ℓ E ≤ ((apFinset169 X ℓ E).card : ℝ) := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hnn : (0 : ℝ) ≤ ((apFinset169 X ℓ E).card : ℝ) := Nat.cast_nonneg _
  have hfrac : (2 * (ℓ : ℝ) - 1) / (2 * (ℓ : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 : (0 : ℝ) ≤ (1 : ℝ) := by norm_num
    linarith [hℓR.le]
  unfold diagChiSq222
  calc ((2 * (ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
        ((apFinset169 X ℓ E).card : ℝ)
      ≤ 1 * ((apFinset169 X ℓ E).card : ℝ) :=
        mul_le_mul_of_nonneg_right hfrac hnn
    _ = ((apFinset169 X ℓ E).card : ℝ) := one_mul _

/-! ## The pair expansion: off-diagonal as a triple sum -/

/-- **Expansion of the off-diagonal part (Phase 222; tier C):** for a
family `z` with `(2ℓ)`-th-root values on the AP finset, the off-diagonal
part (cast to `ℂ`) is the `p ≠ p'` contribution to the Parseval pair
expansion:

```
(off_ℓ : ℂ) = (2ℓ)⁻¹ ∑_p ∑_{p'≠p} ∑_{j≠0} z_p^j · conj(z_{p'}^j).
```

Proof: `parseval_signed221` gives `(2ℓ)·χ²_ℓ = ∑_{j≠0}‖S_j‖²`; each
`‖S_j‖²` expands as the pair double sum (Phase 221 pattern); swapping
the `j`-sum innermost and splitting `p' = p` (contribution `2ℓ−1` per
`p`, since `z_p·conj(z_p) = 1`) from `p' ≠ p` gives the identity. -/
theorem offDiagChiSq222_cast_eq {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} (hℓ : 0 < ℓ)
    {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    ((offDiagChiSq222 z X ℓ a E : ℝ) : ℂ) =
      (2 * (ℓ : ℂ))⁻¹ *
        ∑ p ∈ apFinset169 X ℓ E,
          ∑ p' ∈ (apFinset169 X ℓ E).erase p,
            ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
              (z p ℓ a) ^ j * (starRingEnd ℂ) ((z p' ℓ a) ^ j) := by
  classical
  have hnorm : ∀ p ∈ apFinset169 X ℓ E, ‖z p ℓ a‖ = 1 := fun p hp =>
    Complex.norm_eq_one_of_pow_eq_one (hz p hp) (by omega)
  -- Termwise expansion of `‖S_j‖²` as a pair double sum.
  have hterm : ∀ j : ℕ,
      ((‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ apFinset169 X ℓ E, ∑ p' ∈ apFinset169 X ℓ E,
          (z p ℓ a) ^ j * (starRingEnd ℂ) ((z p' ℓ a) ^ j) := by
    intro j
    have hns : ((‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 : ℝ) : ℂ) =
        kummerCharSumZ220 z X ℓ a E j *
          (starRingEnd ℂ) (kummerCharSumZ220 z X ℓ a E j) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hns]
    unfold kummerCharSumZ220
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
  -- Diagonal inner sum over `j ≠ 0` is `2ℓ − 1`.
  have hdiagInner : ∀ p ∈ apFinset169 X ℓ E,
      (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        (z p ℓ a) ^ j * (starRingEnd ℂ) ((z p ℓ a) ^ j)) =
        (((2 * ℓ - 1 : ℕ)) : ℂ) := by
    intro p hp
    have hz1 : z p ℓ a * (starRingEnd ℂ) (z p ℓ a) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm p hp]
      norm_num
    have h1 : ∀ j : ℕ,
        (z p ℓ a) ^ j * (starRingEnd ℂ) ((z p ℓ a) ^ j) = 1 := by
      intro j
      calc (z p ℓ a) ^ j * (starRingEnd ℂ) ((z p ℓ a) ^ j)
          = ((z p ℓ a) * (starRingEnd ℂ) (z p ℓ a)) ^ j := by
            rw [map_pow, mul_pow]
        _ = 1 := by rw [hz1, one_pow]
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega : 0 < 2 * ℓ)),
      Finset.card_range, nsmul_eq_mul, mul_one]
  -- The summed pair expansion, split at `p' = p`.
  have hC : ((∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 : ℝ) : ℂ) =
      (((2 * ℓ - 1 : ℕ)) : ℂ) * ((apFinset169 X ℓ E).card : ℂ) +
        ∑ p ∈ apFinset169 X ℓ E,
          ∑ p' ∈ (apFinset169 X ℓ E).erase p,
            ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
              (z p ℓ a) ^ j * (starRingEnd ℂ) ((z p' ℓ a) ^ j) := by
    calc ((∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
            ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 : ℝ) : ℂ)
        = ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
            ∑ p ∈ apFinset169 X ℓ E, ∑ p' ∈ apFinset169 X ℓ E,
            (z p ℓ a) ^ j * (starRingEnd ℂ) ((z p' ℓ a) ^ j) := by
          push_cast
          apply Finset.sum_congr rfl
          intro j _
          rw [← Complex.ofReal_pow]
          exact hterm j
      _ = ∑ p ∈ apFinset169 X ℓ E, ∑ p' ∈ apFinset169 X ℓ E,
            ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
            (z p ℓ a) ^ j * (starRingEnd ℂ) ((z p' ℓ a) ^ j) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p _
          exact Finset.sum_comm
      _ = ∑ p ∈ apFinset169 X ℓ E,
            ((∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
                (z p ℓ a) ^ j * (starRingEnd ℂ) ((z p ℓ a) ^ j)) +
              ∑ p' ∈ (apFinset169 X ℓ E).erase p,
                ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
                (z p ℓ a) ^ j * (starRingEnd ℂ) ((z p' ℓ a) ^ j)) := by
          apply Finset.sum_congr rfl
          intro p hp
          exact (Finset.add_sum_erase _ _ hp).symm
      _ = ∑ p ∈ apFinset169 X ℓ E,
            ((((2 * ℓ - 1 : ℕ)) : ℂ) +
              ∑ p' ∈ (apFinset169 X ℓ E).erase p,
                ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
                (z p ℓ a) ^ j * (starRingEnd ℂ) ((z p' ℓ a) ^ j)) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [hdiagInner p hp]
      _ = (((2 * ℓ - 1 : ℕ)) : ℂ) * ((apFinset169 X ℓ E).card : ℂ) +
            ∑ p ∈ apFinset169 X ℓ E,
              ∑ p' ∈ (apFinset169 X ℓ E).erase p,
                ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
                (z p ℓ a) ^ j * (starRingEnd ℂ) ((z p' ℓ a) ^ j) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
  -- Parseval in cast form: `(2ℓ)·χ²` as a complex number.
  have hparseR : (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2) =
      (2 * (ℓ : ℝ)) * chiSq221 z X ℓ a E := by
    unfold chiSq221
    exact parseval_signed221 hℓ hz
  have hcast : ((∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 : ℝ) : ℂ) =
      (2 * (ℓ : ℂ)) * ((chiSq221 z X ℓ a E : ℝ) : ℂ) := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hparseR
    simpa using h
  have h2ℓneC : (2 * (ℓ : ℂ)) ≠ 0 := by
    rw [show (2 * (ℓ : ℂ)) = ((2 * ℓ : ℕ) : ℂ) by push_cast; ring]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hchiC : ((chiSq221 z X ℓ a E : ℝ) : ℂ) =
      (2 * (ℓ : ℂ))⁻¹ *
        (((2 * ℓ - 1 : ℕ)) : ℂ) * ((apFinset169 X ℓ E).card : ℂ) +
          (2 * (ℓ : ℂ))⁻¹ *
            ∑ p ∈ apFinset169 X ℓ E,
              ∑ p' ∈ (apFinset169 X ℓ E).erase p,
                ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
                  (z p ℓ a) ^ j * (starRingEnd ℂ) ((z p' ℓ a) ^ j) := by
    have hstep : ((chiSq221 z X ℓ a E : ℝ) : ℂ) =
        (2 * (ℓ : ℂ))⁻¹ *
          ((∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
            ‖kummerCharSumZ220 z X ℓ a E j‖ ^ 2 : ℝ) : ℂ) := by
      rw [hcast, ← mul_assoc, inv_mul_cancel₀ h2ℓneC, one_mul]
    rw [hstep, hC]
    ring
  -- The diagonal part in cast form.
  have hcastsubC : (((2 * ℓ - 1 : ℕ)) : ℂ) = 2 * (ℓ : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * ℓ)]
    push_cast
    ring
  have hdiagC : ((diagChiSq222 X ℓ E : ℝ) : ℂ) =
      (2 * (ℓ : ℂ))⁻¹ *
        (((2 * ℓ - 1 : ℕ)) : ℂ) * ((apFinset169 X ℓ E).card : ℂ) := by
    unfold diagChiSq222
    rw [hcastsubC]
    push_cast
    field_simp
  calc ((offDiagChiSq222 z X ℓ a E : ℝ) : ℂ)
      = ((chiSq221 z X ℓ a E : ℝ) : ℂ) - ((diagChiSq222 X ℓ E : ℝ) : ℂ) := by
        rw [offDiagChiSq222]
        exact Complex.ofReal_sub _ _
    _ = (2 * (ℓ : ℂ))⁻¹ *
          ∑ p ∈ apFinset169 X ℓ E,
            ∑ p' ∈ (apFinset169 X ℓ E).erase p,
              ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
                (z p ℓ a) ^ j * (starRingEnd ℂ) ((z p' ℓ a) ^ j) := by
        rw [hchiC, hdiagC]
        ring

/-! ## The summed diagonal bound -/

/-- **Harmonic sum over the level range (Phase 222):**
`∑_{ℓ∈levelRange169 X} ℓ⁻¹ ≤ 3·log X` for `X ≥ 16`, by
`harmonic_le221` (Phase 221 medium-`ℓ`) at `⌊√X·log X⌋₊` and
`one_add_log_sqrt_mul_log_le` (Phase 95). -/
theorem sum_inv_levelRange222 {X : ℕ} (hX16 : 16 ≤ X) :
    (∑ ℓ ∈ levelRange169 X, (ℓ : ℝ)⁻¹) ≤ 3 * Real.log (X : ℝ) := by
  have hYnn : (0 : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    apply mul_nonneg (Real.sqrt_nonneg _)
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ X)
  have hfloor2 : 2 ≤ ⌊Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌋₊ := by
    apply Nat.le_floor
    have h := sqrt_mul_log_ge_two hX16
    have hcast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hcast]
    exact h
  have hsub : levelRange169 X ⊆
      Finset.Icc 1 ⌊Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌋₊ := by
    intro ℓ hℓ
    obtain ⟨h3, -, -, hℓY⟩ := mem_levelRange169.mp hℓ
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hℓY⟩
  calc (∑ ℓ ∈ levelRange169 X, (ℓ : ℝ)⁻¹)
      ≤ ∑ i ∈ Finset.Icc 1 ⌊Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌋₊,
          (i : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i _ _ => inv_nonneg.mpr (Nat.cast_nonneg i))
    _ ≤ 1 + Real.log
          ((⌊Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌋₊ : ℕ) : ℝ) :=
        harmonic_le221 _
    _ ≤ 1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
        have hpos : (0 : ℝ) <
            ((⌊Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌋₊ : ℕ) : ℝ) := by
          have h2 : (0 : ℝ) ≤ 2 := by norm_num
          exact_mod_cast (by omega : 0 < ⌊Real.sqrt (X : ℝ) *
            Real.log (X : ℝ)⌋₊)
        have hle := Real.log_le_log hpos (Nat.floor_le hYnn)
        linarith
    _ ≤ 3 * Real.log (X : ℝ) :=
        one_add_log_sqrt_mul_log_le (by omega)

/-- **Summed diagonal bound (Phase 222; tier B):** for `X ≥ 16` and any
exception-set family `E : ℕ → Finset ℕ`,
`∑_{ℓ∈levelRange169 X} diagChiSq222 X ℓ (E ℓ) ≤ 4·X·log X`.
Proof: `diag_ℓ ≤ N_ℓ ≤ X/(2ℓ) + 1` (`diagChiSq222_le_card`,
`apFinset169_card_le172`); summing gives `(X/2)·∑ℓ⁻¹ + #levels`
`≤ (X/2)·3log X + 2√X·log X ≤ 4X·log X` (`sum_inv_levelRange222`,
`card_levelRange169_le`, `√X ≤ X`).  Note the scale is `O(X·log X)`:
the trivial AP bound loses a `log X` against the true AP density
(see the file header). -/
theorem sum_diagChiSq222_le {X : ℕ} (hX16 : 16 ≤ X) (E : ℕ → Finset ℕ) :
    (∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (E ℓ)) ≤
      4 * (X : ℝ) * Real.log (X : ℝ) := by
  have hlognn : (0 : ℝ) ≤ Real.log (X : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ X)
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hterm : ∀ ℓ ∈ levelRange169 X,
      diagChiSq222 X ℓ (E ℓ) ≤ (X : ℝ) / (2 * (ℓ : ℝ)) + 1 := by
    intro ℓ hℓ
    have hℓpos : 0 < ℓ := by
      have := (mem_levelRange169.mp hℓ).1
      omega
    exact (diagChiSq222_le_card hℓpos (E ℓ)).trans
      (apFinset169_card_le172 hℓpos (E ℓ))
  have hdiv : ∀ ℓ : ℕ, (X : ℝ) / (2 * (ℓ : ℝ)) = ((X : ℝ) / 2) * (ℓ : ℝ)⁻¹ := by
    intro ℓ
    rw [div_eq_mul_inv, mul_inv]
    ring
  have hsum_eq : (∑ ℓ ∈ levelRange169 X, ((X : ℝ) / (2 * (ℓ : ℝ)) + 1)) =
      ((X : ℝ) / 2) * (∑ ℓ ∈ levelRange169 X, (ℓ : ℝ)⁻¹) +
        ((levelRange169 X).card : ℝ) := by
    rw [Finset.sum_congr rfl (fun ℓ _ => by rw [hdiv ℓ] : ∀ ℓ ∈ levelRange169 X,
      (X : ℝ) / (2 * (ℓ : ℝ)) + 1 = ((X : ℝ) / 2) * (ℓ : ℝ)⁻¹ + 1)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hsqrt_le_X : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
    calc Real.sqrt (X : ℝ) = Real.sqrt (X : ℝ) * 1 := by ring
      _ ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ X)))
            (Real.sqrt_nonneg _)
      _ = (X : ℝ) := Real.mul_self_sqrt hXnn
  calc (∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (E ℓ))
      ≤ ∑ ℓ ∈ levelRange169 X, ((X : ℝ) / (2 * (ℓ : ℝ)) + 1) :=
        Finset.sum_le_sum hterm
    _ = ((X : ℝ) / 2) * (∑ ℓ ∈ levelRange169 X, (ℓ : ℝ)⁻¹) +
          ((levelRange169 X).card : ℝ) := hsum_eq
    _ ≤ ((X : ℝ) / 2) * (3 * Real.log (X : ℝ)) +
          2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (sum_inv_levelRange222 hX16)
            (by positivity))
          (card_levelRange169_le X hX16)
    _ ≤ 4 * (X : ℝ) * Real.log (X : ℝ) := by
        have hXL : (0 : ℝ) ≤ (X : ℝ) * Real.log (X : ℝ) :=
          mul_nonneg hXnn hlognn
        have h2 : 2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) ≤
            2 * ((X : ℝ) * Real.log (X : ℝ)) := by
          have h := mul_le_mul_of_nonneg_right hsqrt_le_X hlognn
          linarith
        have heq : ((X : ℝ) / 2) * (3 * Real.log (X : ℝ)) =
            (3 / 2) * ((X : ℝ) * Real.log (X : ℝ)) := by ring
        rw [heq]
        linarith

/-- **Eventual diagonal bound at the `DyadicChiSqHyp221` scale
(Phase 222; tier B):** eventually, both summed diagonals (for the
`E4' ℓ k` and `Ek' ℓ k` families) are `≤ X·√X/(log X)^6` (constant
`1`).  The comparison `4·X·log X ≤ X√X/(log X)^6` is
`4·(log X)^7 ≤ √X`, from `eventually_log_pow_le_sqrt172` at `n = 7`,
`ε' = 1/4`. -/
theorem diagSum_eventually_le222 (k : ℤ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (E4' ℓ k)) ≤
        (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 ∧
      (∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k)) ≤
        (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
  obtain ⟨X₂, hX₂⟩ := eventually_log_pow_le_sqrt172 (n := 7) (by norm_num)
    (ε' := 1 / 4) (by norm_num)
  refine ⟨max X₂ 16, fun X hX => ?_⟩
  have hX₂X : X₂ ≤ X := (le_max_left X₂ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₂ 16).trans hX
  obtain ⟨hlog1, hlog7⟩ := hX₂ X hX₂X
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have h4 : 4 * (Real.log (X : ℝ)) ^ 7 ≤ Real.sqrt (X : ℝ) := by linarith
  have hfit : 4 * (X : ℝ) * Real.log (X : ℝ) ≤
      (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
    have hL6 : (Real.log (X : ℝ)) ^ 6 ≠ 0 := pow_ne_zero 6 hlogpos.ne'
    calc 4 * (X : ℝ) * Real.log (X : ℝ)
        = ((X : ℝ) / (Real.log (X : ℝ)) ^ 6) * (4 * (Real.log (X : ℝ)) ^ 7) := by
          field_simp
      _ ≤ ((X : ℝ) / (Real.log (X : ℝ)) ^ 6) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_left h4
            (div_nonneg hXnn (pow_nonneg hlogpos.le 6))
      _ = (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by ring
  exact ⟨(sum_diagChiSq222_le hX16 (fun ℓ => E4' ℓ k)).trans hfit,
    (sum_diagChiSq222_le hX16 (fun ℓ => Ek' ℓ k)).trans hfit⟩

/-! ## The off-diagonal hypothesis and the reduction -/

/-- **Summed decomposition (Phase 222):** over the level range,
`∑_ℓ χ²_ℓ = ∑_ℓ diag_ℓ + ∑_ℓ off_ℓ` for any family `z`, residue `a`,
and exception-set family `E`. -/
theorem sum_chiSq221_eq_diag_add_off222 (z : ℕ → ℕ → ℤ → ℂ) (X : ℕ) (a : ℤ)
    (E : ℕ → Finset ℕ) :
    (∑ ℓ ∈ levelRange169 X, chiSq221 z X ℓ a (E ℓ)) =
      (∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (E ℓ)) +
        ∑ ℓ ∈ levelRange169 X, offDiagChiSq222 z X ℓ a (E ℓ) := by
  calc (∑ ℓ ∈ levelRange169 X, chiSq221 z X ℓ a (E ℓ))
      = ∑ ℓ ∈ levelRange169 X,
          (diagChiSq222 X ℓ (E ℓ) + offDiagChiSq222 z X ℓ a (E ℓ)) :=
        Finset.sum_congr rfl fun ℓ _ => chiSq221_eq_diag_add_off222 z X ℓ a (E ℓ)
    _ = (∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (E ℓ)) +
          ∑ ℓ ∈ levelRange169 X, offDiagChiSq222 z X ℓ a (E ℓ) :=
        Finset.sum_add_distrib

/-- **Off-diagonal `χ²` hypothesis (Phase 222; open, named):** the
summed off-diagonal parts `∑_{ℓ∈levelRange169 X} offDiagChiSq222_ℓ`
(for `powResidueVal169`, both `a = 4` on `E4' ℓ k` and `a = k` on
`Ek' ℓ k`) are `O(X√X/(log X)^6)` in absolute value.  By
`offDiagChiSq222_cast_eq` the summand is the `p ≠ p'` pair contribution
`(2ℓ)⁻¹∑_{p≠p'}∑_{j≠0} z_p^j·conj(z_{p'}^j)`; this hypothesis is
exactly the content of `DyadicChiSqHyp221` beyond the proved diagonal
(`DyadicChiSqHyp221_of_offDiag222` below), i.e. the missing
orthogonality in `ℓ` across the fields `ℚ(ζ_{2ℓ})`. -/
def OffDiagChiSqHyp222 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    |∑ ℓ ∈ levelRange169 X,
        offDiagChiSq222 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)| ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 ∧
    |∑ ℓ ∈ levelRange169 X,
        offDiagChiSq222 powResidueVal169 X ℓ k (Ek' ℓ k)| ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **Reduction (Phase 222; tier A):**
`OffDiagChiSqHyp222 k → DyadicChiSqHyp221 k`, with constant `C + 1`:
per family, `∑χ² = ∑diag + ∑off ≤ ∑diag + |∑off|
≤ X√X/(log X)^6 + C·X√X/(log X)^6`, the first bound being the proved
`diagSum_eventually_le222` (constant `1`) and the second the
hypothesis.  Exact arithmetic: `(C+1)·X·√X/(log X)^6 =
X√X/(log X)^6 + C·X√X/(log X)^6`. -/
theorem DyadicChiSqHyp221_of_offDiag222 {k : ℤ}
    (h : OffDiagChiSqHyp222 k) : DyadicChiSqHyp221 k := by
  obtain ⟨C, hC, X₀off, hoff⟩ := h
  obtain ⟨X₀diag, hdiag⟩ := diagSum_eventually_le222 k
  refine ⟨C + 1, by linarith, max X₀off X₀diag, fun X hX => ?_⟩
  have hoffX := hoff X ((le_max_left X₀off X₀diag).trans hX)
  have hdiagX := hdiag X ((le_max_right X₀off X₀diag).trans hX)
  have h4 : (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)) ≤
      (C + 1) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
    have hsum := sum_chiSq221_eq_diag_add_off222 powResidueVal169 X (4 : ℤ)
      (fun ℓ => E4' ℓ k)
    have hoff4 : (∑ ℓ ∈ levelRange169 X,
          offDiagChiSq222 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)) ≤
        |∑ ℓ ∈ levelRange169 X,
          offDiagChiSq222 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)| :=
      le_abs_self _
    calc (∑ ℓ ∈ levelRange169 X,
          chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k))
        = (∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (E4' ℓ k)) +
            ∑ ℓ ∈ levelRange169 X,
              offDiagChiSq222 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) := hsum
      _ ≤ ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) +
            C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
          linarith [hdiagX.1, hoff4, hoffX.1]
      _ = (C + 1) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
          ring
  have hk2 : (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      (C + 1) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
    have hsum := sum_chiSq221_eq_diag_add_off222 powResidueVal169 X k
      (fun ℓ => Ek' ℓ k)
    have hoffk : (∑ ℓ ∈ levelRange169 X,
          offDiagChiSq222 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
        |∑ ℓ ∈ levelRange169 X,
          offDiagChiSq222 powResidueVal169 X ℓ k (Ek' ℓ k)| :=
      le_abs_self _
    calc (∑ ℓ ∈ levelRange169 X,
          chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k))
        = (∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k)) +
            ∑ ℓ ∈ levelRange169 X,
              offDiagChiSq222 powResidueVal169 X ℓ k (Ek' ℓ k) := hsum
      _ ≤ ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) +
            C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
          linarith [hdiagX.2, hoffk, hoffX.2]
      _ = (C + 1) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
          ring
  exact ⟨h4, hk2⟩

/-- **Converse reduction (Phase 222):** `DyadicChiSqHyp221 k →
OffDiagChiSqHyp222 k`, with constant `C + 1` (the same proved diagonal
constant `1`): `|∑off| = |∑χ² − ∑diag| ≤ ∑χ² + ∑diag`
(both sums nonnegative), bounded by `C·X√X/(log X)^6 +
X√X/(log X)^6`.  Hence, modulo the proved diagonal,
`DyadicChiSqHyp221` and `OffDiagChiSqHyp222` are equivalent. -/
theorem OffDiagChiSqHyp222_of_dyadic222 {k : ℤ}
    (h : DyadicChiSqHyp221 k) : OffDiagChiSqHyp222 k := by
  obtain ⟨C, hC, X₀dyad, hdyad⟩ := h
  obtain ⟨X₀diag, hdiag⟩ := diagSum_eventually_le222 k
  refine ⟨C + 1, by linarith, max X₀dyad X₀diag, fun X hX => ?_⟩
  have hdyadX := hdyad X ((le_max_left X₀dyad X₀diag).trans hX)
  have hdiagX := hdiag X ((le_max_right X₀dyad X₀diag).trans hX)
  have hgen : ∀ (a : ℤ) (E : ℕ → Finset ℕ),
      (∑ ℓ ∈ levelRange169 X, chiSq221 powResidueVal169 X ℓ a (E ℓ)) ≤
        C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 →
      (∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (E ℓ)) ≤
        (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 →
      |∑ ℓ ∈ levelRange169 X,
          offDiagChiSq222 powResidueVal169 X ℓ a (E ℓ)| ≤
        (C + 1) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
    intro a E hchi hdiagE
    have hsum := sum_chiSq221_eq_diag_add_off222 powResidueVal169 X a E
    have hchinn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ a (E ℓ) :=
      Finset.sum_nonneg fun ℓ _ => chiSq221_nonneg _ _ _ _ _
    have hdiagnn : (0 : ℝ) ≤ ∑ ℓ ∈ levelRange169 X,
        diagChiSq222 X ℓ (E ℓ) :=
      Finset.sum_nonneg fun ℓ hℓ =>
        diagChiSq222_nonneg (by
          have := (mem_levelRange169.mp hℓ).1
          omega) _
    have hoff_eq : (∑ ℓ ∈ levelRange169 X,
          offDiagChiSq222 powResidueVal169 X ℓ a (E ℓ)) =
        (∑ ℓ ∈ levelRange169 X, chiSq221 powResidueVal169 X ℓ a (E ℓ)) -
          ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (E ℓ) := by
      linarith [hsum]
    calc |∑ ℓ ∈ levelRange169 X,
          offDiagChiSq222 powResidueVal169 X ℓ a (E ℓ)|
        = |(∑ ℓ ∈ levelRange169 X, chiSq221 powResidueVal169 X ℓ a (E ℓ)) -
            ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (E ℓ)| := by
          rw [hoff_eq]
      _ ≤ |∑ ℓ ∈ levelRange169 X, chiSq221 powResidueVal169 X ℓ a (E ℓ)| +
            |∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (E ℓ)| :=
          abs_sub _ _
      _ = (∑ ℓ ∈ levelRange169 X, chiSq221 powResidueVal169 X ℓ a (E ℓ)) +
            ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (E ℓ) := by
          rw [abs_of_nonneg hchinn, abs_of_nonneg hdiagnn]
      _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 +
            (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 :=
          add_le_add hchi hdiagE
      _ = (C + 1) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
          ring
  exact ⟨hgen (4 : ℤ) (fun ℓ => E4' ℓ k) hdyadX.1 hdiagX.1,
    hgen k (fun ℓ => Ek' ℓ k) hdyadX.2 hdiagX.2⟩

/-! ## The trivial off-diagonal bound (baseline) -/

/-- **Per-level trivial off-diagonal bound (Phase 222):**
`|off_ℓ| ≤ N_ℓ·(N_ℓ − 1)` (as a natural cast), by the triangle
inequality on the triple sum in `offDiagChiSq222_cast_eq`: each of the
`N·(N−1)·(2ℓ−1)` terms has norm `1`, and `(2ℓ)⁻¹·(2ℓ−1) ≤ 1`.  This is
the best bound obtained without cancellation in `ℓ` or `j`. -/
theorem abs_offDiagChiSq222_le {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} (hℓ : 0 < ℓ)
    {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    |offDiagChiSq222 z X ℓ a E| ≤
      (((apFinset169 X ℓ E).card * ((apFinset169 X ℓ E).card - 1) : ℕ) : ℝ) := by
  classical
  have hnorm : ∀ p ∈ apFinset169 X ℓ E, ‖z p ℓ a‖ = 1 := fun p hp =>
    Complex.norm_eq_one_of_pow_eq_one (hz p hp) (by omega)
  have htermnorm : ∀ p ∈ apFinset169 X ℓ E,
      ∀ p' ∈ (apFinset169 X ℓ E).erase p,
      ∀ j ∈ (Finset.range (2 * ℓ)).erase 0,
      ‖(z p ℓ a) ^ j * (starRingEnd ℂ) ((z p' ℓ a) ^ j)‖ = 1 := by
    intro p hp p' hp' j _
    have hp'AP : p' ∈ apFinset169 X ℓ E := Finset.mem_of_mem_erase hp'
    rw [norm_mul, norm_pow, hnorm p hp, map_pow, norm_pow, Complex.norm_conj,
      hnorm p' hp'AP]
    simp
  have htri : ‖∑ p ∈ apFinset169 X ℓ E,
        ∑ p' ∈ (apFinset169 X ℓ E).erase p,
          ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
            (z p ℓ a) ^ j * (starRingEnd ℂ) ((z p' ℓ a) ^ j)‖ ≤
      ∑ p ∈ apFinset169 X ℓ E,
        ∑ p' ∈ (apFinset169 X ℓ E).erase p,
          ∑ j ∈ (Finset.range (2 * ℓ)).erase 0, (1 : ℝ) := by
    calc ‖∑ p ∈ apFinset169 X ℓ E,
          ∑ p' ∈ (apFinset169 X ℓ E).erase p,
            ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
              (z p ℓ a) ^ j * (starRingEnd ℂ) ((z p' ℓ a) ^ j)‖
        ≤ ∑ p ∈ apFinset169 X ℓ E, ‖∑ p' ∈ (apFinset169 X ℓ E).erase p,
            ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
              (z p ℓ a) ^ j * (starRingEnd ℂ) ((z p' ℓ a) ^ j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ apFinset169 X ℓ E,
            ∑ p' ∈ (apFinset169 X ℓ E).erase p,
              ‖∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
                (z p ℓ a) ^ j * (starRingEnd ℂ) ((z p' ℓ a) ^ j)‖ :=
          Finset.sum_le_sum fun p _ => norm_sum_le _ _
      _ ≤ ∑ p ∈ apFinset169 X ℓ E,
            ∑ p' ∈ (apFinset169 X ℓ E).erase p,
              ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
                ‖(z p ℓ a) ^ j * (starRingEnd ℂ) ((z p' ℓ a) ^ j)‖ :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ =>
            norm_sum_le _ _
      _ = ∑ p ∈ apFinset169 X ℓ E,
            ∑ p' ∈ (apFinset169 X ℓ E).erase p,
              ∑ j ∈ (Finset.range (2 * ℓ)).erase 0, (1 : ℝ) :=
          Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun p' hp' =>
            Finset.sum_congr rfl fun j hj => htermnorm p hp p' hp' j hj
  have hJcard : ((Finset.range (2 * ℓ)).erase 0).card = 2 * ℓ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),
      Finset.card_range]
  have hcount : (∑ p ∈ apFinset169 X ℓ E,
        ∑ p' ∈ (apFinset169 X ℓ E).erase p,
          ∑ j ∈ (Finset.range (2 * ℓ)).erase 0, (1 : ℝ)) =
      ((apFinset169 X ℓ E).card : ℝ) *
        (((apFinset169 X ℓ E).card - 1 : ℕ) : ℝ) *
          (((2 * ℓ - 1 : ℕ)) : ℝ) := by
    have hinner : ∀ p ∈ apFinset169 X ℓ E,
        (∑ p' ∈ (apFinset169 X ℓ E).erase p,
          ∑ j ∈ (Finset.range (2 * ℓ)).erase 0, (1 : ℝ)) =
          (((apFinset169 X ℓ E).card - 1 : ℕ) : ℝ) *
            (((2 * ℓ - 1 : ℕ)) : ℝ) := by
      intro p hp
      calc (∑ p' ∈ (apFinset169 X ℓ E).erase p,
            ∑ j ∈ (Finset.range (2 * ℓ)).erase 0, (1 : ℝ))
          = ∑ p' ∈ (apFinset169 X ℓ E).erase p, (((2 * ℓ - 1 : ℕ)) : ℝ) :=
            Finset.sum_congr rfl fun p' _ => by
              rw [Finset.sum_const, hJcard, nsmul_eq_mul, mul_one]
        _ = (((apFinset169 X ℓ E).card - 1 : ℕ) : ℝ) *
              (((2 * ℓ - 1 : ℕ)) : ℝ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hp, nsmul_eq_mul]
    calc (∑ p ∈ apFinset169 X ℓ E,
          ∑ p' ∈ (apFinset169 X ℓ E).erase p,
            ∑ j ∈ (Finset.range (2 * ℓ)).erase 0, (1 : ℝ))
        = ∑ p ∈ apFinset169 X ℓ E,
            ((((apFinset169 X ℓ E).card - 1 : ℕ) : ℝ) *
              (((2 * ℓ - 1 : ℕ)) : ℝ)) :=
          Finset.sum_congr rfl hinner
      _ = ((apFinset169 X ℓ E).card : ℝ) *
            (((apFinset169 X ℓ E).card - 1 : ℕ) : ℝ) *
              (((2 * ℓ - 1 : ℕ)) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hfrac : (((2 * ℓ - 1 : ℕ)) : ℝ) / (2 * (ℓ : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hcast : (((2 * ℓ - 1 : ℕ)) : ℝ) = 2 * (ℓ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * ℓ)]
      push_cast
      ring
    rw [hcast]
    linarith [hℓR.le]
  calc |offDiagChiSq222 z X ℓ a E|
      = ‖((offDiagChiSq222 z X ℓ a E : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = (2 * (ℓ : ℝ))⁻¹ * ‖∑ p ∈ apFinset169 X ℓ E,
          ∑ p' ∈ (apFinset169 X ℓ E).erase p,
            ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
              (z p ℓ a) ^ j * (starRingEnd ℂ) ((z p' ℓ a) ^ j)‖ := by
        rw [offDiagChiSq222_cast_eq hℓ hz, norm_mul, norm_inv]
        congr 1
        rw [show (2 * (ℓ : ℂ)) = ((2 * ℓ : ℕ) : ℂ) by push_cast; ring]
        simp
    _ ≤ (2 * (ℓ : ℝ))⁻¹ * (((apFinset169 X ℓ E).card : ℝ) *
          (((apFinset169 X ℓ E).card - 1 : ℕ) : ℝ) *
            (((2 * ℓ - 1 : ℕ)) : ℝ)) :=
        mul_le_mul_of_nonneg_left (htri.trans_eq hcount) (by positivity)
    _ = (((apFinset169 X ℓ E).card * ((apFinset169 X ℓ E).card - 1) : ℕ) : ℝ) *
          ((((2 * ℓ - 1 : ℕ)) : ℝ) / (2 * (ℓ : ℝ))) := by
        push_cast [Nat.cast_mul]
        ring
    _ ≤ (((apFinset169 X ℓ E).card * ((apFinset169 X ℓ E).card - 1) : ℕ) : ℝ) *
          1 :=
        mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
    _ = (((apFinset169 X ℓ E).card * ((apFinset169 X ℓ E).card - 1) : ℕ) : ℝ) :=
        mul_one _

/-- **Inverse-square sum over the level range (Phase 222):**
`∑_{ℓ∈levelRange169 X} (ℓ⁻¹)² ≤ 2`, by Phase 133's
`sum_inv_sq_Icc_le_two` and monotonicity. -/
theorem sum_inv_sq_levelRange222 {X : ℕ} (_hX16 : 16 ≤ X) :
    (∑ ℓ ∈ levelRange169 X, ((ℓ : ℝ)⁻¹) ^ 2) ≤ 2 := by
  have hsub : levelRange169 X ⊆
      Finset.Icc 1 ⌊Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌋₊ := by
    intro ℓ hℓ
    obtain ⟨h3, -, -, hℓY⟩ := mem_levelRange169.mp hℓ
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hℓY⟩
  calc (∑ ℓ ∈ levelRange169 X, ((ℓ : ℝ)⁻¹) ^ 2)
      ≤ ∑ i ∈ Finset.Icc 1 ⌊Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌋₊,
          ((i : ℝ)⁻¹) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i _ _ => by positivity)
    _ ≤ 2 := sum_inv_sq_Icc_le_two _

/-- **Summed trivial off-diagonal bound (Phase 222; baseline):** for
`X ≥ 16`, any family `z` with `(2ℓ)`-th-root values on every level in
the range, and any exception-set family `E`,
`∑_ℓ |off_ℓ| ≤ X²/2 + 3X·log X + 2√X·log X`.
Proof: `|off_ℓ| ≤ N_ℓ(N_ℓ−1) ≤ N_ℓ² ≤ (X/(2ℓ)+1)²`
(`abs_offDiagChiSq222_le`, `apFinset169_card_le172`); expanding the
square and summing uses `∑ℓ⁻² ≤ 2` (`sum_inv_sq_levelRange222`),
`∑ℓ⁻¹ ≤ 3·log X` (`sum_inv_levelRange222`) and
`#levels ≤ 2√X·log X` (`card_levelRange169_le`).  The `X²/2` main term
exceeds the `DyadicChiSqHyp221` scale `X^{3/2}/(log X)^6` by a factor
`≍ √X·(log X)^6/2`: without cancellation in `ℓ` the off-diagonal sum
cannot reach the needed scale. -/
theorem sum_abs_offDiag222_le {z : ℕ → ℕ → ℤ → ℂ} {X : ℕ} (hX16 : 16 ≤ X)
    (a : ℤ) (E : ℕ → Finset ℕ)
    (hz : ∀ ℓ ∈ levelRange169 X, ∀ p ∈ apFinset169 X ℓ (E ℓ),
      (z p ℓ a) ^ (2 * ℓ) = 1) :
    (∑ ℓ ∈ levelRange169 X, |offDiagChiSq222 z X ℓ a (E ℓ)|) ≤
      (X : ℝ) ^ 2 / 2 + 3 * (X : ℝ) * Real.log (X : ℝ) +
        2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hterm : ∀ ℓ ∈ levelRange169 X,
      |offDiagChiSq222 z X ℓ a (E ℓ)| ≤
        (X : ℝ) ^ 2 / 4 * ((ℓ : ℝ)⁻¹) ^ 2 + (X : ℝ) * (ℓ : ℝ)⁻¹ + 1 := by
    intro ℓ hℓ
    have hℓ3 : 3 ≤ ℓ := (mem_levelRange169.mp hℓ).1
    have hℓ0 : 0 < ℓ := by omega
    have hN : ((apFinset169 X ℓ (E ℓ)).card : ℝ) ≤
        (X : ℝ) / (2 * (ℓ : ℝ)) + 1 :=
      apFinset169_card_le172 hℓ0 (E ℓ)
    have h2 : (((apFinset169 X ℓ (E ℓ)).card *
          ((apFinset169 X ℓ (E ℓ)).card - 1) : ℕ) : ℝ) ≤
        (((apFinset169 X ℓ (E ℓ)).card : ℝ)) ^ 2 := by
      have hle : (((apFinset169 X ℓ (E ℓ)).card - 1 : ℕ) : ℝ) ≤
          ((apFinset169 X ℓ (E ℓ)).card : ℝ) := by
        exact_mod_cast Nat.sub_le _ 1
      calc (((apFinset169 X ℓ (E ℓ)).card *
            ((apFinset169 X ℓ (E ℓ)).card - 1) : ℕ) : ℝ)
          = ((apFinset169 X ℓ (E ℓ)).card : ℝ) *
              (((apFinset169 X ℓ (E ℓ)).card - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_mul]
        _ ≤ ((apFinset169 X ℓ (E ℓ)).card : ℝ) *
              ((apFinset169 X ℓ (E ℓ)).card : ℝ) :=
            mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
        _ = (((apFinset169 X ℓ (E ℓ)).card : ℝ)) ^ 2 := by ring
    have h4 : ((X : ℝ) / (2 * (ℓ : ℝ)) + 1) ^ 2 =
        (X : ℝ) ^ 2 / 4 * ((ℓ : ℝ)⁻¹) ^ 2 + (X : ℝ) * (ℓ : ℝ)⁻¹ + 1 := by
      have hℓRne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
      ring
    calc |offDiagChiSq222 z X ℓ a (E ℓ)|
        ≤ (((apFinset169 X ℓ (E ℓ)).card *
            ((apFinset169 X ℓ (E ℓ)).card - 1) : ℕ) : ℝ) :=
          abs_offDiagChiSq222_le hℓ0 (hz ℓ hℓ)
      _ ≤ (((apFinset169 X ℓ (E ℓ)).card : ℝ)) ^ 2 := h2
      _ ≤ ((X : ℝ) / (2 * (ℓ : ℝ)) + 1) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
      _ = (X : ℝ) ^ 2 / 4 * ((ℓ : ℝ)⁻¹) ^ 2 + (X : ℝ) * (ℓ : ℝ)⁻¹ + 1 := h4
  calc (∑ ℓ ∈ levelRange169 X, |offDiagChiSq222 z X ℓ a (E ℓ)|)
      ≤ ∑ ℓ ∈ levelRange169 X,
          ((X : ℝ) ^ 2 / 4 * ((ℓ : ℝ)⁻¹) ^ 2 + (X : ℝ) * (ℓ : ℝ)⁻¹ + 1) :=
        Finset.sum_le_sum hterm
    _ = ((X : ℝ) ^ 2 / 4) * (∑ ℓ ∈ levelRange169 X, ((ℓ : ℝ)⁻¹) ^ 2) +
          (X : ℝ) * (∑ ℓ ∈ levelRange169 X, (ℓ : ℝ)⁻¹) +
            ((levelRange169 X).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((X : ℝ) ^ 2 / 4) * 2 + (X : ℝ) * (3 * Real.log (X : ℝ)) +
          2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (sum_inv_sq_levelRange222 hX16)
            (by positivity))
          (mul_le_mul_of_nonneg_left (sum_inv_levelRange222 hX16) hXnn))
          (card_levelRange169_le X hX16)
    _ = (X : ℝ) ^ 2 / 2 + 3 * (X : ℝ) * Real.log (X : ℝ) +
          2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by ring

/-- **Trivial off-diagonal bound for `powResidueVal169` (Phase 222;
baseline):** the summed bound `sum_abs_offDiag222_le` at `a = 4` (on
`E4' ℓ k`) and `a = k` (on `Ek' ℓ k`), with root-of-unity values from
Phase 221 (`powResidueVal169_pow_four221`, `powResidueVal169_pow_mk221`).
The `X²/2` scale is far above `X^{3/2}/(log X)^6` — this is the wall,
not progress toward it. -/
theorem sum_abs_offDiag222_pow_le {X : ℕ} (hX16 : 16 ≤ X) {k : ℤ} (hk : k ≠ 0) :
    (∑ ℓ ∈ levelRange169 X,
        |offDiagChiSq222 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)|) ≤
      (X : ℝ) ^ 2 / 2 + 3 * (X : ℝ) * Real.log (X : ℝ) +
        2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ∧
    (∑ ℓ ∈ levelRange169 X,
        |offDiagChiSq222 powResidueVal169 X ℓ k (Ek' ℓ k)|) ≤
      (X : ℝ) ^ 2 / 2 + 3 * (X : ℝ) * Real.log (X : ℝ) +
        2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hz4 : ∀ ℓ ∈ levelRange169 X, ∀ p ∈ apFinset169 X ℓ (E4' ℓ k),
      (powResidueVal169 p ℓ (4 : ℤ)) ^ (2 * ℓ) = 1 := by
    intro ℓ hℓ p hp
    exact powResidueVal169_pow_four221 (mem_levelRange169.mp hℓ).2.2.1 hp
  have hzk : ∀ ℓ ∈ levelRange169 X, ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k),
      (powResidueVal169 p ℓ k) ^ (2 * ℓ) = 1 := by
    intro ℓ hℓ p hp
    exact powResidueVal169_pow_mk221 (mem_levelRange169.mp hℓ).2.2.1 hk hp
  exact ⟨sum_abs_offDiag222_le hX16 (4 : ℤ) (fun ℓ => E4' ℓ k) hz4,
    sum_abs_offDiag222_le hX16 k (fun ℓ => Ek' ℓ k) hzk⟩

end ProofGen.Erdos479
