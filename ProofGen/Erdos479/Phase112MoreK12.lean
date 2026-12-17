module

public import ProofGen.Erdos479.Phase111MoreK11
public import ProofGen.Erdos479.Phase100MasterReduction

/-!
# Erdős Problem 479: Phase 112 — Master corollaries at `k = 134, 136, 138, 140, 144, -46`

This file extends the Phase 111 master corollaries to the six values
`k ∈ {134, 136, 138, 140, 144, -46}` by exact replication of the
Phase 102-111 template (Phase 75/82 finite-check machinery,
Phase 73 `d2arith`, Phase 76/82 `sqfInt`/`quadDisc` values).  For each
`k` it discharges unconditionally:

- `HrAll k` via an odd prime witness `r₀` with
  `padicValRat r₀ (k : ℚ) = 1` (`r₀ = 67, 17, 3, 5, 3, 23`
  respectively for `k = 134, 136, 138, 140, 144, -46`, except
  `k = 144`, where the valuation is `2` and the `Or.inr` form is used),
  using Phase 82's generic criterion `HrAll_of_val_mem`;
- `DeltaBasePosFour k` at `yB = k.natAbs`, with the exact rational
  values of `deltaSumOver k (primeSetUpTo yB)` recorded in the
  `deltaSumOver_<k>_primeSetUpTo_<yB>` theorems: primes `∤ k` are
  factored out by Phase 75's `deltaSumOver_insert_prime` (with
  `d2InvAtPrime_of_not_dvd`), leaving the base alternating sum over
  `{2} ∪ {odd p ∣ k}`, whose `arithC` terms are evaluated from the
  `d2arith` values.  For `k ≠ 144` every `quarticArith` condition is
  false: `sqfInt k = sqfInt (4k) ∉ {±1}`
  (`sqfInt = 134, 34, 138, 35, -46` respectively for
  `k = 134, 136, 138, 140, -46`).  For `k = 144`, `sqfInt 144 = 1`, so
  the taken branch is used: per-lcm `quarticArith` lemmas
  (`quarticArith112_hundredfortyfour_144_at_3`,
  `..._144_at_6` positive; the `576` cases all negative), following
  the Phase 108 `k = 100` pattern.

The `d2arith`/`arithC` numeral values below were cross-checked
against a Python mirror of the Phase 73/75 definitions before
generation; the mirror reproduces the known base sums exactly
(`k = 12 → 5/18`, `k = 60 → 289/1440` over `{2, 3, 5}`,
`k = 120 → 587/2880` over `{2, 3, 5}`, `k = 100 → 223/400`,
`k = 126 → 9217/42336` over `{2, 3, 7}`), the Phase 111
`disc`-argument sets and full `primeSetUpTo` sums, and the
`padicValRat` valuations and `sqfInt` values were verified by direct
factorization (`134 = 2·67`, `136 = 2³·17`, `138 = 2·3·23`,
`140 = 2²·5·7`, `144 = 2⁴·3²`, `-46 = -2·23`).  Each target has an
odd prime of valuation `1` or `2` as recorded above, so no `k` is
excluded here.

It then applies the Phase 100 master theorem
`A_infinite_of_uniformSplit_abc_HTAD` to obtain
`A_<k>_infinite_of_uniformSplit_abc_HTAD` under exactly the three
open named hypotheses `UniformSplitPrimeUpperHypFour k`,
`AbcConjecture`, and `HTADFour k`.

Conditional only; Erdős 479 remains open.  No infinitude is claimed
unconditionally.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## k = 134 (witness prime 67, base primes {2, 67}) -/

theorem squarefree112_hundredthirtyfour_nat_134 : Squarefree (134 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 134 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 12 := by
    by_contra h
    have hb : 12 ≤ x := by omega
    have hbb : 12 * 12 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx

theorem sqfInt112_hundredthirtyfour_base_67 : sqfInt (67 : ℤ) = 67 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 67).squarefree)
theorem sqfInt112_hundredthirtyfour_base_134 : sqfInt (134 : ℤ) = 134 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree112_hundredthirtyfour_nat_134)
theorem sqfInt112_hundredthirtyfour_self : sqfInt (134 : ℤ) = 134 := sqfInt112_hundredthirtyfour_base_134
theorem sqfInt112_hundredthirtyfour_four : sqfInt (536 : ℤ) = 134 := by
  rw [show (536 : ℤ) = (134 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt112_hundredthirtyfour_self]
theorem sqfInt112_hundredthirtyfour_134 : sqfInt (134 : ℤ) = 134 := sqfInt112_hundredthirtyfour_base_134
theorem sqfInt112_hundredthirtyfour_neg_134 : sqfInt (-134 : ℤ) = -134 := by
  rw [show (-134 : ℤ) = -(134 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtyfour_134]
theorem sqfInt112_hundredthirtyfour_268 : sqfInt (268 : ℤ) = 67 := by
  rw [show (268 : ℤ) = (67 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtyfour_base_67]
theorem sqfInt112_hundredthirtyfour_neg_268 : sqfInt (-268 : ℤ) = -67 := by
  rw [show (-268 : ℤ) = -(268 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtyfour_268]
theorem sqfInt112_hundredthirtyfour_19774909647016639332352 : sqfInt (19774909647016639332352 : ℤ) = 67 := by
  rw [show (19774909647016639332352 : ℤ) = (67 : ℤ) * (17179869184 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtyfour_base_67]
theorem sqfInt112_hundredthirtyfour_neg_19774909647016639332352 : sqfInt (-19774909647016639332352 : ℤ) = -67 := by
  rw [show (-19774909647016639332352 : ℤ) = -(19774909647016639332352 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtyfour_19774909647016639332352]
theorem sqfInt112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944 : sqfInt (32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944 : ℤ) = 134 := by
  rw [show (32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944 : ℤ) = (134 : ℤ) * (15647982294273941989707181913880520027235882335198448996127517813243904 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtyfour_base_134]
theorem sqfInt112_hundredthirtyfour_neg_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944 : sqfInt (-32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944 : ℤ) = -134 := by
  rw [show (-32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944 : ℤ) = -(32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944]
theorem sqfInt112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888 : sqfInt (65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888 : ℤ) = 67 := by
  rw [show (65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888 : ℤ) = (67 : ℤ) * (31295964588547883979414363827761040054471764670396897992255035626487808 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtyfour_base_67]
theorem sqfInt112_hundredthirtyfour_neg_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888 : sqfInt (-65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888 : ℤ) = -67 := by
  rw [show (-65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888 : ℤ) = -(65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888]

theorem disc112_hundredthirtyfour_134 : (quadDisc (sqfInt (134 : ℤ))).natAbs = 536 := by
  rw [sqfInt112_hundredthirtyfour_134]; norm_num [quadDisc]
theorem disc112_hundredthirtyfour_268 : (quadDisc (sqfInt (268 : ℤ))).natAbs = 268 := by
  rw [sqfInt112_hundredthirtyfour_268]; norm_num [quadDisc]
theorem disc112_hundredthirtyfour_19774909647016639332352 : (quadDisc (sqfInt (19774909647016639332352 : ℤ))).natAbs = 268 := by
  rw [sqfInt112_hundredthirtyfour_19774909647016639332352]; norm_num [quadDisc]
theorem disc112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944 : (quadDisc (sqfInt (32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944 : ℤ))).natAbs = 536 := by
  rw [sqfInt112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944]; norm_num [quadDisc]
theorem disc112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888 : (quadDisc (sqfInt (65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888 : ℤ))).natAbs = 268 := by
  rw [sqfInt112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888]; norm_num [quadDisc]
theorem disc112_hundredthirtyfour_neg_134 : (quadDisc (sqfInt (-134 : ℤ))).natAbs = 536 := by
  rw [sqfInt112_hundredthirtyfour_neg_134]; norm_num [quadDisc]
theorem disc112_hundredthirtyfour_neg_268 : (quadDisc (sqfInt (-268 : ℤ))).natAbs = 67 := by
  rw [sqfInt112_hundredthirtyfour_neg_268]; norm_num [quadDisc]
theorem disc112_hundredthirtyfour_neg_19774909647016639332352 : (quadDisc (sqfInt (-19774909647016639332352 : ℤ))).natAbs = 67 := by
  rw [sqfInt112_hundredthirtyfour_neg_19774909647016639332352]; norm_num [quadDisc]
theorem disc112_hundredthirtyfour_neg_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944 : (quadDisc (sqfInt (-32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944 : ℤ))).natAbs = 536 := by
  rw [sqfInt112_hundredthirtyfour_neg_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944]; norm_num [quadDisc]
theorem disc112_hundredthirtyfour_neg_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888 : (quadDisc (sqfInt (-65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888 : ℤ))).natAbs = 67 := by
  rw [sqfInt112_hundredthirtyfour_neg_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888]; norm_num [quadDisc]

theorem not_quarticArith112_hundredthirtyfour (l : ℕ) : ¬ quarticArith l (134 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt112_hundredthirtyfour_self] at h <;> norm_num at h
theorem not_quarticArith112_hundredthirtyfour_four (l : ℕ) : ¬ quarticArith l (536 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt112_hundredthirtyfour_four] at h <;> norm_num at h

theorem factorization112_hundredthirtyfour_67 : (67 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization112_hundredthirtyfour_134 : (134 : ℕ).factorization 2 = 1 := by
  rw [show (134 : ℕ) = 2 * 67 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 67) by norm_num)]
theorem factorization112_hundredthirtyfour_268 : (268 : ℕ).factorization 2 = 2 := by
  rw [show (268 : ℕ) = 2 ^ 2 * 67 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 67) by norm_num)]

theorem multiplicity112_hundredthirtyfour_134 : multiplicity 2 (134 : ℕ) = 1 := by
  rw [← Nat.factorization_def 134 Nat.prime_two]; exact factorization112_hundredthirtyfour_134
theorem multiplicity112_hundredthirtyfour_268 : multiplicity 2 (268 : ℕ) = 2 := by
  rw [← Nat.factorization_def 268 Nat.prime_two]; exact factorization112_hundredthirtyfour_268

theorem oddPart112_hundredthirtyfour_67 : oddPartN 67 = 67 := by
  unfold oddPartN; rw [factorization112_hundredthirtyfour_67]; norm_num
theorem oddPart112_hundredthirtyfour_134 : oddPartN 134 = 67 := by
  unfold oddPartN; rw [factorization112_hundredthirtyfour_134]; norm_num
theorem totient112_hundredthirtyfour_134 : (134 : ℕ).totient = 66 := by decide
set_option maxRecDepth 8192 in
theorem totient112_hundredthirtyfour_268 : (268 : ℕ).totient = 132 := by decide

theorem d2arith_hundredthirtyfour_1_1 : d2arith 1 1 (134) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyfour_134, disc112_hundredthirtyfour_268, disc112_hundredthirtyfour_19774909647016639332352, disc112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, disc112_hundredthirtyfour_neg_134, disc112_hundredthirtyfour_neg_268, disc112_hundredthirtyfour_neg_19774909647016639332352, disc112_hundredthirtyfour_neg_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_neg_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyfour_134, multiplicity112_hundredthirtyfour_268, not_quarticArith112_hundredthirtyfour, not_quarticArith112_hundredthirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyfour_1_2 : d2arith 1 2 (134) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyfour_134, disc112_hundredthirtyfour_268, disc112_hundredthirtyfour_19774909647016639332352, disc112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, disc112_hundredthirtyfour_neg_134, disc112_hundredthirtyfour_neg_268, disc112_hundredthirtyfour_neg_19774909647016639332352, disc112_hundredthirtyfour_neg_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_neg_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyfour_134, multiplicity112_hundredthirtyfour_268, not_quarticArith112_hundredthirtyfour, not_quarticArith112_hundredthirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyfour_1_67 : d2arith 1 67 (134) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyfour_134, disc112_hundredthirtyfour_268, disc112_hundredthirtyfour_19774909647016639332352, disc112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, disc112_hundredthirtyfour_neg_134, disc112_hundredthirtyfour_neg_268, disc112_hundredthirtyfour_neg_19774909647016639332352, disc112_hundredthirtyfour_neg_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_neg_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyfour_134, multiplicity112_hundredthirtyfour_268, not_quarticArith112_hundredthirtyfour, not_quarticArith112_hundredthirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyfour_1_134 : d2arith 1 134 (134) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyfour_134, disc112_hundredthirtyfour_268, disc112_hundredthirtyfour_19774909647016639332352, disc112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, disc112_hundredthirtyfour_neg_134, disc112_hundredthirtyfour_neg_268, disc112_hundredthirtyfour_neg_19774909647016639332352, disc112_hundredthirtyfour_neg_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_neg_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyfour_134, multiplicity112_hundredthirtyfour_268, not_quarticArith112_hundredthirtyfour, not_quarticArith112_hundredthirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyfour_2_1 : d2arith 2 1 (134) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyfour_134, disc112_hundredthirtyfour_268, disc112_hundredthirtyfour_19774909647016639332352, disc112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, disc112_hundredthirtyfour_neg_134, disc112_hundredthirtyfour_neg_268, disc112_hundredthirtyfour_neg_19774909647016639332352, disc112_hundredthirtyfour_neg_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_neg_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyfour_134, multiplicity112_hundredthirtyfour_268, not_quarticArith112_hundredthirtyfour, not_quarticArith112_hundredthirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyfour_2_2 : d2arith 2 2 (134) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyfour_134, disc112_hundredthirtyfour_268, disc112_hundredthirtyfour_19774909647016639332352, disc112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, disc112_hundredthirtyfour_neg_134, disc112_hundredthirtyfour_neg_268, disc112_hundredthirtyfour_neg_19774909647016639332352, disc112_hundredthirtyfour_neg_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_neg_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyfour_134, multiplicity112_hundredthirtyfour_268, not_quarticArith112_hundredthirtyfour, not_quarticArith112_hundredthirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyfour_2_67 : d2arith 2 67 (134) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyfour_134, disc112_hundredthirtyfour_268, disc112_hundredthirtyfour_19774909647016639332352, disc112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, disc112_hundredthirtyfour_neg_134, disc112_hundredthirtyfour_neg_268, disc112_hundredthirtyfour_neg_19774909647016639332352, disc112_hundredthirtyfour_neg_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_neg_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyfour_134, multiplicity112_hundredthirtyfour_268, not_quarticArith112_hundredthirtyfour, not_quarticArith112_hundredthirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyfour_2_134 : d2arith 2 134 (134) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyfour_134, disc112_hundredthirtyfour_268, disc112_hundredthirtyfour_19774909647016639332352, disc112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, disc112_hundredthirtyfour_neg_134, disc112_hundredthirtyfour_neg_268, disc112_hundredthirtyfour_neg_19774909647016639332352, disc112_hundredthirtyfour_neg_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_neg_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyfour_134, multiplicity112_hundredthirtyfour_268, not_quarticArith112_hundredthirtyfour, not_quarticArith112_hundredthirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyfour_67_1 : d2arith 67 1 (134) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyfour_134, disc112_hundredthirtyfour_268, disc112_hundredthirtyfour_19774909647016639332352, disc112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, disc112_hundredthirtyfour_neg_134, disc112_hundredthirtyfour_neg_268, disc112_hundredthirtyfour_neg_19774909647016639332352, disc112_hundredthirtyfour_neg_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_neg_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyfour_134, multiplicity112_hundredthirtyfour_268, not_quarticArith112_hundredthirtyfour, not_quarticArith112_hundredthirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyfour_67_2 : d2arith 67 2 (134) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyfour_134, disc112_hundredthirtyfour_268, disc112_hundredthirtyfour_19774909647016639332352, disc112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, disc112_hundredthirtyfour_neg_134, disc112_hundredthirtyfour_neg_268, disc112_hundredthirtyfour_neg_19774909647016639332352, disc112_hundredthirtyfour_neg_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_neg_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyfour_134, multiplicity112_hundredthirtyfour_268, not_quarticArith112_hundredthirtyfour, not_quarticArith112_hundredthirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyfour_67_67 : d2arith 67 67 (134) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyfour_134, disc112_hundredthirtyfour_268, disc112_hundredthirtyfour_19774909647016639332352, disc112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, disc112_hundredthirtyfour_neg_134, disc112_hundredthirtyfour_neg_268, disc112_hundredthirtyfour_neg_19774909647016639332352, disc112_hundredthirtyfour_neg_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_neg_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyfour_134, multiplicity112_hundredthirtyfour_268, not_quarticArith112_hundredthirtyfour, not_quarticArith112_hundredthirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyfour_67_134 : d2arith 67 134 (134) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyfour_134, disc112_hundredthirtyfour_268, disc112_hundredthirtyfour_19774909647016639332352, disc112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, disc112_hundredthirtyfour_neg_134, disc112_hundredthirtyfour_neg_268, disc112_hundredthirtyfour_neg_19774909647016639332352, disc112_hundredthirtyfour_neg_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_neg_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyfour_134, multiplicity112_hundredthirtyfour_268, not_quarticArith112_hundredthirtyfour, not_quarticArith112_hundredthirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyfour_134_1 : d2arith 134 1 (134) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyfour_134, disc112_hundredthirtyfour_268, disc112_hundredthirtyfour_19774909647016639332352, disc112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, disc112_hundredthirtyfour_neg_134, disc112_hundredthirtyfour_neg_268, disc112_hundredthirtyfour_neg_19774909647016639332352, disc112_hundredthirtyfour_neg_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_neg_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyfour_134, multiplicity112_hundredthirtyfour_268, not_quarticArith112_hundredthirtyfour, not_quarticArith112_hundredthirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyfour_134_2 : d2arith 134 2 (134) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyfour_134, disc112_hundredthirtyfour_268, disc112_hundredthirtyfour_19774909647016639332352, disc112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, disc112_hundredthirtyfour_neg_134, disc112_hundredthirtyfour_neg_268, disc112_hundredthirtyfour_neg_19774909647016639332352, disc112_hundredthirtyfour_neg_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_neg_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyfour_134, multiplicity112_hundredthirtyfour_268, not_quarticArith112_hundredthirtyfour, not_quarticArith112_hundredthirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyfour_134_67 : d2arith 134 67 (134) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyfour_134, disc112_hundredthirtyfour_268, disc112_hundredthirtyfour_19774909647016639332352, disc112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, disc112_hundredthirtyfour_neg_134, disc112_hundredthirtyfour_neg_268, disc112_hundredthirtyfour_neg_19774909647016639332352, disc112_hundredthirtyfour_neg_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_neg_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyfour_134, multiplicity112_hundredthirtyfour_268, not_quarticArith112_hundredthirtyfour, not_quarticArith112_hundredthirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyfour_134_134 : d2arith 134 134 (134) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyfour_134, disc112_hundredthirtyfour_268, disc112_hundredthirtyfour_19774909647016639332352, disc112_hundredthirtyfour_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, disc112_hundredthirtyfour_neg_134, disc112_hundredthirtyfour_neg_268, disc112_hundredthirtyfour_neg_19774909647016639332352, disc112_hundredthirtyfour_neg_32811152884176044686845714163893675726404108801896675128071321727490264934065294505509703723635300993356181655734562757735726873903374683602944, disc112_hundredthirtyfour_neg_65622305768352089373691428327787351452808217603793350256142643454980529868130589011019407447270601986712363311469125515471453747806749367205888, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyfour_134, multiplicity112_hundredthirtyfour_268, not_quarticArith112_hundredthirtyfour, not_quarticArith112_hundredthirtyfour_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredthirtyfour_1_1 : arithC (134) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyfour_1_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyfour_67, oddPart112_hundredthirtyfour_134, totient_two_val, totient_four_val, totient112_hundredthirtyfour_134, totient112_hundredthirtyfour_268]
theorem arithC_hundredthirtyfour_1_2 : arithC (134) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyfour_1_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyfour_67, oddPart112_hundredthirtyfour_134, totient_two_val, totient_four_val, totient112_hundredthirtyfour_134, totient112_hundredthirtyfour_268]
theorem arithC_hundredthirtyfour_1_67 : arithC (134) 1 67 = 1 / 8844 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyfour_1_67, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyfour_67, oddPart112_hundredthirtyfour_134, totient_two_val, totient_four_val, totient112_hundredthirtyfour_134, totient112_hundredthirtyfour_268]
theorem arithC_hundredthirtyfour_1_134 : arithC (134) 1 134 = 1 / 35376 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyfour_1_134, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyfour_67, oddPart112_hundredthirtyfour_134, totient_two_val, totient_four_val, totient112_hundredthirtyfour_134, totient112_hundredthirtyfour_268]
theorem arithC_hundredthirtyfour_2_1 : arithC (134) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyfour_2_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyfour_67, oddPart112_hundredthirtyfour_134, totient_two_val, totient_four_val, totient112_hundredthirtyfour_134, totient112_hundredthirtyfour_268]
theorem arithC_hundredthirtyfour_2_2 : arithC (134) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyfour_2_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyfour_67, oddPart112_hundredthirtyfour_134, totient_two_val, totient_four_val, totient112_hundredthirtyfour_134, totient112_hundredthirtyfour_268]
theorem arithC_hundredthirtyfour_2_67 : arithC (134) 2 67 = 1 / 17688 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyfour_2_67, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyfour_67, oddPart112_hundredthirtyfour_134, totient_two_val, totient_four_val, totient112_hundredthirtyfour_134, totient112_hundredthirtyfour_268]
theorem arithC_hundredthirtyfour_2_134 : arithC (134) 2 134 = 1 / 35376 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyfour_2_134, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyfour_67, oddPart112_hundredthirtyfour_134, totient_two_val, totient_four_val, totient112_hundredthirtyfour_134, totient112_hundredthirtyfour_268]
theorem arithC_hundredthirtyfour_67_1 : arithC (134) 67 1 = 1 / 8844 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyfour_67_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyfour_67, oddPart112_hundredthirtyfour_134, totient_two_val, totient_four_val, totient112_hundredthirtyfour_134, totient112_hundredthirtyfour_268]
theorem arithC_hundredthirtyfour_67_2 : arithC (134) 67 2 = 1 / 35376 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyfour_67_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyfour_67, oddPart112_hundredthirtyfour_134, totient_two_val, totient_four_val, totient112_hundredthirtyfour_134, totient112_hundredthirtyfour_268]
theorem arithC_hundredthirtyfour_67_67 : arithC (134) 67 67 = 1 / 592548 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyfour_67_67, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyfour_67, oddPart112_hundredthirtyfour_134, totient_two_val, totient_four_val, totient112_hundredthirtyfour_134, totient112_hundredthirtyfour_268]
theorem arithC_hundredthirtyfour_67_134 : arithC (134) 67 134 = 1 / 2370192 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyfour_67_134, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyfour_67, oddPart112_hundredthirtyfour_134, totient_two_val, totient_four_val, totient112_hundredthirtyfour_134, totient112_hundredthirtyfour_268]
theorem arithC_hundredthirtyfour_134_1 : arithC (134) 134 1 = 1 / 17688 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyfour_134_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyfour_67, oddPart112_hundredthirtyfour_134, totient_two_val, totient_four_val, totient112_hundredthirtyfour_134, totient112_hundredthirtyfour_268]
theorem arithC_hundredthirtyfour_134_2 : arithC (134) 134 2 = 1 / 35376 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyfour_134_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyfour_67, oddPart112_hundredthirtyfour_134, totient_two_val, totient_four_val, totient112_hundredthirtyfour_134, totient112_hundredthirtyfour_268]
theorem arithC_hundredthirtyfour_134_67 : arithC (134) 134 67 = 1 / 1185096 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyfour_134_67, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyfour_67, oddPart112_hundredthirtyfour_134, totient_two_val, totient_four_val, totient112_hundredthirtyfour_134, totient112_hundredthirtyfour_268]
theorem arithC_hundredthirtyfour_134_134 : arithC (134) 134 134 = 1 / 2370192 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyfour_134_134, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyfour_67, oddPart112_hundredthirtyfour_134, totient_two_val, totient_four_val, totient112_hundredthirtyfour_134, totient112_hundredthirtyfour_268]

/-- The base alternating sum over `{2, 67}` at `k = 134`: exact value `740419 / 2370192`. -/
theorem deltaSumOver_hundredthirtyfour_2_67 : deltaSumOver (134) {2, 67} = 740419 / 2370192 := by
  have hpow : ({2, 67} : Finset ℕ).powerset = {∅, {2}, {67}, {2, 67}} := by decide
  unfold deltaSumOver
  rw [hpow]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  norm_num [arithC_hundredthirtyfour_1_1, arithC_hundredthirtyfour_1_2, arithC_hundredthirtyfour_1_67, arithC_hundredthirtyfour_1_134, arithC_hundredthirtyfour_2_1, arithC_hundredthirtyfour_2_2, arithC_hundredthirtyfour_2_67, arithC_hundredthirtyfour_2_134, arithC_hundredthirtyfour_67_1, arithC_hundredthirtyfour_67_2, arithC_hundredthirtyfour_67_67, arithC_hundredthirtyfour_67_134, arithC_hundredthirtyfour_134_1, arithC_hundredthirtyfour_134_2, arithC_hundredthirtyfour_134_67, arithC_hundredthirtyfour_134_134]

theorem primeSetUpTo_hundredthirtyfour_eq : primeSetUpTo 134 = insert 3 (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))))))))))))))))))))))) := by decide

/-- The base sum at `k = 134`, `yB = 134`: exact value `308085672745865528950825815915209573709372908447372377537168331695903301054456955930889325912320778211902400601866977 / 1668325264867679928545398620532732515643464408812817156335517807291473920783019514426122834061467905928724480000000000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredthirtyfour_primeSetUpTo_134 :
    deltaSumOver (134) (primeSetUpTo 134) = 308085672745865528950825815915209573709372908447372377537168331695903301054456955930889325912320778211902400601866977 / 1668325264867679928545398620532732515643464408812817156335517807291473920783019514426122834061467905928724480000000000 := by
  have hP112_hundredthirtyfour_3 : ∀ q' ∈ (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_3 : (3 : ℕ) ∉ (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_3 : D2InvAtPrime (134 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_5 : ∀ q' ∈ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_5 : (5 : ℕ) ∉ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_5 : D2InvAtPrime (134 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_7 : ∀ q' ∈ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_7 : (7 : ℕ) ∉ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_7 : D2InvAtPrime (134 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_11 : ∀ q' ∈ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_11 : (11 : ℕ) ∉ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_11 : D2InvAtPrime (134 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_13 : ∀ q' ∈ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_13 : (13 : ℕ) ∉ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_13 : D2InvAtPrime (134 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_17 : ∀ q' ∈ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_17 : (17 : ℕ) ∉ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_17 : D2InvAtPrime (134 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_19 : ∀ q' ∈ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_19 : (19 : ℕ) ∉ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_19 : D2InvAtPrime (134 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_23 : ∀ q' ∈ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_23 : (23 : ℕ) ∉ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_23 : D2InvAtPrime (134 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_29 : ∀ q' ∈ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_29 : (29 : ℕ) ∉ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_29 : D2InvAtPrime (134 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_31 : ∀ q' ∈ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_31 : (31 : ℕ) ∉ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_31 : D2InvAtPrime (134 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_37 : ∀ q' ∈ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_37 : (37 : ℕ) ∉ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_37 : D2InvAtPrime (134 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_41 : ∀ q' ∈ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_41 : (41 : ℕ) ∉ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_41 : D2InvAtPrime (134 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_43 : ∀ q' ∈ (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_43 : (43 : ℕ) ∉ (insert 47 (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_43 : D2InvAtPrime (134 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_47 : ∀ q' ∈ (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_47 : (47 : ℕ) ∉ (insert 53 (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_47 : D2InvAtPrime (134 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_53 : ∀ q' ∈ (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_53 : (53 : ℕ) ∉ (insert 59 (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_53 : D2InvAtPrime (134 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_59 : ∀ q' ∈ (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_59 : (59 : ℕ) ∉ (insert 61 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_59 : D2InvAtPrime (134 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_61 : ∀ q' ∈ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_61 : (61 : ℕ) ∉ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_61 : D2InvAtPrime (134 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_71 : ∀ q' ∈ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_71 : (71 : ℕ) ∉ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_71 : D2InvAtPrime (134 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_73 : ∀ q' ∈ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_73 : (73 : ℕ) ∉ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_73 : D2InvAtPrime (134 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_79 : ∀ q' ∈ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_79 : (79 : ℕ) ∉ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_79 : D2InvAtPrime (134 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_83 : ∀ q' ∈ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_83 : (83 : ℕ) ∉ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_83 : D2InvAtPrime (134 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_89 : ∀ q' ∈ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_89 : (89 : ℕ) ∉ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_89 : D2InvAtPrime (134 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_97 : ∀ q' ∈ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_97 : (97 : ℕ) ∉ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_97 : D2InvAtPrime (134 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_101 : ∀ q' ∈ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_101 : (101 : ℕ) ∉ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_101 : D2InvAtPrime (134 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_103 : ∀ q' ∈ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_103 : (103 : ℕ) ∉ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67}))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_103 : D2InvAtPrime (134 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_107 : ∀ q' ∈ (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_107 : (107 : ℕ) ∉ (insert 109 (insert 113 (insert 127 (insert 131 ({2, 67})))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_107 : D2InvAtPrime (134 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_109 : ∀ q' ∈ (insert 113 (insert 127 (insert 131 ({2, 67}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_109 : (109 : ℕ) ∉ (insert 113 (insert 127 (insert 131 ({2, 67}))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_109 : D2InvAtPrime (134 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_113 : ∀ q' ∈ (insert 127 (insert 131 ({2, 67})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_113 : (113 : ℕ) ∉ (insert 127 (insert 131 ({2, 67})) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_113 : D2InvAtPrime (134 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_127 : ∀ q' ∈ (insert 131 ({2, 67}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_127 : (127 : ℕ) ∉ (insert 131 ({2, 67}) : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_127 : D2InvAtPrime (134 : ℤ) 127 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyfour_131 : ∀ q' ∈ ({2, 67} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm112_hundredthirtyfour_131 : (131 : ℕ) ∉ ({2, 67} : Finset ℕ) := by decide
  have hD2112_hundredthirtyfour_131 : D2InvAtPrime (134 : ℤ) 131 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredthirtyfour_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm112_hundredthirtyfour_3 hP112_hundredthirtyfour_3 hD2112_hundredthirtyfour_3, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm112_hundredthirtyfour_5 hP112_hundredthirtyfour_5 hD2112_hundredthirtyfour_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm112_hundredthirtyfour_7 hP112_hundredthirtyfour_7 hD2112_hundredthirtyfour_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm112_hundredthirtyfour_11 hP112_hundredthirtyfour_11 hD2112_hundredthirtyfour_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm112_hundredthirtyfour_13 hP112_hundredthirtyfour_13 hD2112_hundredthirtyfour_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm112_hundredthirtyfour_17 hP112_hundredthirtyfour_17 hD2112_hundredthirtyfour_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm112_hundredthirtyfour_19 hP112_hundredthirtyfour_19 hD2112_hundredthirtyfour_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm112_hundredthirtyfour_23 hP112_hundredthirtyfour_23 hD2112_hundredthirtyfour_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm112_hundredthirtyfour_29 hP112_hundredthirtyfour_29 hD2112_hundredthirtyfour_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm112_hundredthirtyfour_31 hP112_hundredthirtyfour_31 hD2112_hundredthirtyfour_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm112_hundredthirtyfour_37 hP112_hundredthirtyfour_37 hD2112_hundredthirtyfour_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm112_hundredthirtyfour_41 hP112_hundredthirtyfour_41 hD2112_hundredthirtyfour_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm112_hundredthirtyfour_43 hP112_hundredthirtyfour_43 hD2112_hundredthirtyfour_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm112_hundredthirtyfour_47 hP112_hundredthirtyfour_47 hD2112_hundredthirtyfour_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm112_hundredthirtyfour_53 hP112_hundredthirtyfour_53 hD2112_hundredthirtyfour_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm112_hundredthirtyfour_59 hP112_hundredthirtyfour_59 hD2112_hundredthirtyfour_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm112_hundredthirtyfour_61 hP112_hundredthirtyfour_61 hD2112_hundredthirtyfour_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm112_hundredthirtyfour_71 hP112_hundredthirtyfour_71 hD2112_hundredthirtyfour_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm112_hundredthirtyfour_73 hP112_hundredthirtyfour_73 hD2112_hundredthirtyfour_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm112_hundredthirtyfour_79 hP112_hundredthirtyfour_79 hD2112_hundredthirtyfour_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm112_hundredthirtyfour_83 hP112_hundredthirtyfour_83 hD2112_hundredthirtyfour_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm112_hundredthirtyfour_89 hP112_hundredthirtyfour_89 hD2112_hundredthirtyfour_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm112_hundredthirtyfour_97 hP112_hundredthirtyfour_97 hD2112_hundredthirtyfour_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm112_hundredthirtyfour_101 hP112_hundredthirtyfour_101 hD2112_hundredthirtyfour_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm112_hundredthirtyfour_103 hP112_hundredthirtyfour_103 hD2112_hundredthirtyfour_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm112_hundredthirtyfour_107 hP112_hundredthirtyfour_107 hD2112_hundredthirtyfour_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm112_hundredthirtyfour_109 hP112_hundredthirtyfour_109 hD2112_hundredthirtyfour_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm112_hundredthirtyfour_113 hP112_hundredthirtyfour_113 hD2112_hundredthirtyfour_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 127) (by norm_num) hnm112_hundredthirtyfour_127 hP112_hundredthirtyfour_127 hD2112_hundredthirtyfour_127, deltaSumOver_insert_prime (by norm_num : Nat.Prime 131) (by norm_num) hnm112_hundredthirtyfour_131 hP112_hundredthirtyfour_131 hD2112_hundredthirtyfour_131, deltaSumOver_hundredthirtyfour_2_67]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 134`** (`yB = 134`, value `308085672745865528950825815915209573709372908447372377537168331695903301054456955930889325912320778211902400601866977 / 1668325264867679928545398620532732515643464408812817156335517807291473920783019514426122834061467905928724480000000000` > 0). -/
theorem deltaBasePosFour_hundredthirtyfour : DeltaBasePosFour (134 : ℤ) := by
  refine ⟨134, by norm_num, ?_⟩
  rw [deltaSumOver_hundredthirtyfour_primeSetUpTo_134]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 67 (134 : ℚ) = 1`, witness prime `67` for `HrAll`. -/
theorem padicValRat_67_hundredthirtyfour : padicValRat 67 (134 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  have h2 : padicValRat 67 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 67)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (67 ∣ 2) by norm_num)]
  have hrval : padicValRat 67 (67 : ℚ) = 1 := by
    have h := padicValRat.self (p := 67) (by norm_num : (1 : ℕ) < 67)
    simpa using h
  rw [show (134 : ℚ) = 2 * 67 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h2, hrval]
  norm_num

/-- **`HrAll 134` discharged** (witness prime 67, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredthirtyfour : HrAll (134 : ℤ) :=
  HrAll_of_val_mem ⟨67, by norm_num, by norm_num, Or.inl padicValRat_67_hundredthirtyfour⟩

/-- **Master-route corollary at `k = 134`: `(A 134).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 134`, `AbcConjecture`, and `HTADFour 134`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredthirtyfour_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (134 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (134 : ℤ)) :
    (A (134 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨67, by norm_num⟩ hrAll_hundredthirtyfour deltaBasePosFour_hundredthirtyfour hU habc hhtad
/-! ## k = 136 (witness prime 17, base primes {2, 17}) -/

theorem squarefree112_hundredthirtysix_nat_34 : Squarefree (34 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 34 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 6 := by
    by_contra h
    have hb : 6 ≤ x := by omega
    have hbb : 6 * 6 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx

theorem sqfInt112_hundredthirtysix_base_17 : sqfInt (17 : ℤ) = 17 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 17).squarefree)
theorem sqfInt112_hundredthirtysix_base_34 : sqfInt (34 : ℤ) = 34 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree112_hundredthirtysix_nat_34)
theorem sqfInt112_hundredthirtysix_self : sqfInt (136 : ℤ) = 34 := by
  rw [show (136 : ℤ) = (34 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtysix_base_34]
theorem sqfInt112_hundredthirtysix_four : sqfInt (544 : ℤ) = 34 := by
  rw [show (544 : ℤ) = (136 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt112_hundredthirtysix_self]
theorem sqfInt112_hundredthirtysix_136 : sqfInt (136 : ℤ) = 34 := by
  rw [show (136 : ℤ) = (34 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtysix_base_34]
theorem sqfInt112_hundredthirtysix_neg_136 : sqfInt (-136 : ℤ) = -34 := by
  rw [show (-136 : ℤ) = -(136 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtysix_136]
theorem sqfInt112_hundredthirtysix_272 : sqfInt (272 : ℤ) = 17 := by
  rw [show (272 : ℤ) = (17 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtysix_base_17]
theorem sqfInt112_hundredthirtysix_neg_272 : sqfInt (-272 : ℤ) = -17 := by
  rw [show (-272 : ℤ) = -(272 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtysix_272]
theorem sqfInt112_hundredthirtysix_17825792 : sqfInt (17825792 : ℤ) = 17 := by
  rw [show (17825792 : ℤ) = (17 : ℤ) * (1024 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtysix_base_17]
theorem sqfInt112_hundredthirtysix_neg_17825792 : sqfInt (-17825792 : ℤ) = -17 := by
  rw [show (-17825792 : ℤ) = -(17825792 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtysix_17825792]
theorem sqfInt112_hundredthirtysix_1862779467588588887805882193879760896 : sqfInt (1862779467588588887805882193879760896 : ℤ) = 34 := by
  rw [show (1862779467588588887805882193879760896 : ℤ) = (34 : ℤ) * (234067578702528512 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtysix_base_34]
theorem sqfInt112_hundredthirtysix_neg_1862779467588588887805882193879760896 : sqfInt (-1862779467588588887805882193879760896 : ℤ) = -34 := by
  rw [show (-1862779467588588887805882193879760896 : ℤ) = -(1862779467588588887805882193879760896 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtysix_1862779467588588887805882193879760896]
theorem sqfInt112_hundredthirtysix_3725558935177177775611764387759521792 : sqfInt (3725558935177177775611764387759521792 : ℤ) = 17 := by
  rw [show (3725558935177177775611764387759521792 : ℤ) = (17 : ℤ) * (468135157405057024 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtysix_base_17]
theorem sqfInt112_hundredthirtysix_neg_3725558935177177775611764387759521792 : sqfInt (-3725558935177177775611764387759521792 : ℤ) = -17 := by
  rw [show (-3725558935177177775611764387759521792 : ℤ) = -(3725558935177177775611764387759521792 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtysix_3725558935177177775611764387759521792]

theorem disc112_hundredthirtysix_136 : (quadDisc (sqfInt (136 : ℤ))).natAbs = 136 := by
  rw [sqfInt112_hundredthirtysix_136]; norm_num [quadDisc]
theorem disc112_hundredthirtysix_272 : (quadDisc (sqfInt (272 : ℤ))).natAbs = 17 := by
  rw [sqfInt112_hundredthirtysix_272]; norm_num [quadDisc]
theorem disc112_hundredthirtysix_17825792 : (quadDisc (sqfInt (17825792 : ℤ))).natAbs = 17 := by
  rw [sqfInt112_hundredthirtysix_17825792]; norm_num [quadDisc]
theorem disc112_hundredthirtysix_1862779467588588887805882193879760896 : (quadDisc (sqfInt (1862779467588588887805882193879760896 : ℤ))).natAbs = 136 := by
  rw [sqfInt112_hundredthirtysix_1862779467588588887805882193879760896]; norm_num [quadDisc]
theorem disc112_hundredthirtysix_3725558935177177775611764387759521792 : (quadDisc (sqfInt (3725558935177177775611764387759521792 : ℤ))).natAbs = 17 := by
  rw [sqfInt112_hundredthirtysix_3725558935177177775611764387759521792]; norm_num [quadDisc]
theorem disc112_hundredthirtysix_neg_136 : (quadDisc (sqfInt (-136 : ℤ))).natAbs = 136 := by
  rw [sqfInt112_hundredthirtysix_neg_136]; norm_num [quadDisc]
theorem disc112_hundredthirtysix_neg_272 : (quadDisc (sqfInt (-272 : ℤ))).natAbs = 68 := by
  rw [sqfInt112_hundredthirtysix_neg_272]; norm_num [quadDisc]
theorem disc112_hundredthirtysix_neg_17825792 : (quadDisc (sqfInt (-17825792 : ℤ))).natAbs = 68 := by
  rw [sqfInt112_hundredthirtysix_neg_17825792]; norm_num [quadDisc]
theorem disc112_hundredthirtysix_neg_1862779467588588887805882193879760896 : (quadDisc (sqfInt (-1862779467588588887805882193879760896 : ℤ))).natAbs = 136 := by
  rw [sqfInt112_hundredthirtysix_neg_1862779467588588887805882193879760896]; norm_num [quadDisc]
theorem disc112_hundredthirtysix_neg_3725558935177177775611764387759521792 : (quadDisc (sqfInt (-3725558935177177775611764387759521792 : ℤ))).natAbs = 68 := by
  rw [sqfInt112_hundredthirtysix_neg_3725558935177177775611764387759521792]; norm_num [quadDisc]

theorem not_quarticArith112_hundredthirtysix (l : ℕ) : ¬ quarticArith l (136 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt112_hundredthirtysix_self] at h <;> norm_num at h
theorem not_quarticArith112_hundredthirtysix_four (l : ℕ) : ¬ quarticArith l (544 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt112_hundredthirtysix_four] at h <;> norm_num at h

theorem factorization112_hundredthirtysix_17 : (17 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization112_hundredthirtysix_34 : (34 : ℕ).factorization 2 = 1 := by
  rw [show (34 : ℕ) = 2 * 17 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 17) by norm_num)]
theorem factorization112_hundredthirtysix_68 : (68 : ℕ).factorization 2 = 2 := by
  rw [show (68 : ℕ) = 2 ^ 2 * 17 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 17) by norm_num)]
theorem factorization112_hundredthirtysix_136 : (136 : ℕ).factorization 2 = 3 := by
  rw [show (136 : ℕ) = 2 ^ 3 * 17 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 17) by norm_num)]
theorem factorization112_hundredthirtysix_272 : (272 : ℕ).factorization 2 = 4 := by
  rw [show (272 : ℕ) = 2 ^ 4 * 17 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 17) by norm_num)]

theorem multiplicity112_hundredthirtysix_34 : multiplicity 2 (34 : ℕ) = 1 := by
  rw [← Nat.factorization_def 34 Nat.prime_two]; exact factorization112_hundredthirtysix_34
theorem multiplicity112_hundredthirtysix_68 : multiplicity 2 (68 : ℕ) = 2 := by
  rw [← Nat.factorization_def 68 Nat.prime_two]; exact factorization112_hundredthirtysix_68
theorem multiplicity112_hundredthirtysix_136 : multiplicity 2 (136 : ℕ) = 3 := by
  rw [← Nat.factorization_def 136 Nat.prime_two]; exact factorization112_hundredthirtysix_136
theorem multiplicity112_hundredthirtysix_272 : multiplicity 2 (272 : ℕ) = 4 := by
  rw [← Nat.factorization_def 272 Nat.prime_two]; exact factorization112_hundredthirtysix_272

theorem oddPart112_hundredthirtysix_17 : oddPartN 17 = 17 := by
  unfold oddPartN; rw [factorization112_hundredthirtysix_17]; norm_num
theorem oddPart112_hundredthirtysix_34 : oddPartN 34 = 17 := by
  unfold oddPartN; rw [factorization112_hundredthirtysix_34]; norm_num
theorem totient112_hundredthirtysix_34 : (34 : ℕ).totient = 16 := by decide
theorem totient112_hundredthirtysix_68 : (68 : ℕ).totient = 32 := by decide

theorem d2arith_hundredthirtysix_1_1 : d2arith 1 1 (136) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtysix_136, disc112_hundredthirtysix_272, disc112_hundredthirtysix_17825792, disc112_hundredthirtysix_1862779467588588887805882193879760896, disc112_hundredthirtysix_3725558935177177775611764387759521792, disc112_hundredthirtysix_neg_136, disc112_hundredthirtysix_neg_272, disc112_hundredthirtysix_neg_17825792, disc112_hundredthirtysix_neg_1862779467588588887805882193879760896, disc112_hundredthirtysix_neg_3725558935177177775611764387759521792, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtysix_34, multiplicity112_hundredthirtysix_68, multiplicity112_hundredthirtysix_136, multiplicity112_hundredthirtysix_272, not_quarticArith112_hundredthirtysix, not_quarticArith112_hundredthirtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtysix_1_2 : d2arith 1 2 (136) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtysix_136, disc112_hundredthirtysix_272, disc112_hundredthirtysix_17825792, disc112_hundredthirtysix_1862779467588588887805882193879760896, disc112_hundredthirtysix_3725558935177177775611764387759521792, disc112_hundredthirtysix_neg_136, disc112_hundredthirtysix_neg_272, disc112_hundredthirtysix_neg_17825792, disc112_hundredthirtysix_neg_1862779467588588887805882193879760896, disc112_hundredthirtysix_neg_3725558935177177775611764387759521792, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtysix_34, multiplicity112_hundredthirtysix_68, multiplicity112_hundredthirtysix_136, multiplicity112_hundredthirtysix_272, not_quarticArith112_hundredthirtysix, not_quarticArith112_hundredthirtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtysix_1_17 : d2arith 1 17 (136) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtysix_136, disc112_hundredthirtysix_272, disc112_hundredthirtysix_17825792, disc112_hundredthirtysix_1862779467588588887805882193879760896, disc112_hundredthirtysix_3725558935177177775611764387759521792, disc112_hundredthirtysix_neg_136, disc112_hundredthirtysix_neg_272, disc112_hundredthirtysix_neg_17825792, disc112_hundredthirtysix_neg_1862779467588588887805882193879760896, disc112_hundredthirtysix_neg_3725558935177177775611764387759521792, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtysix_34, multiplicity112_hundredthirtysix_68, multiplicity112_hundredthirtysix_136, multiplicity112_hundredthirtysix_272, not_quarticArith112_hundredthirtysix, not_quarticArith112_hundredthirtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtysix_1_34 : d2arith 1 34 (136) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtysix_136, disc112_hundredthirtysix_272, disc112_hundredthirtysix_17825792, disc112_hundredthirtysix_1862779467588588887805882193879760896, disc112_hundredthirtysix_3725558935177177775611764387759521792, disc112_hundredthirtysix_neg_136, disc112_hundredthirtysix_neg_272, disc112_hundredthirtysix_neg_17825792, disc112_hundredthirtysix_neg_1862779467588588887805882193879760896, disc112_hundredthirtysix_neg_3725558935177177775611764387759521792, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtysix_34, multiplicity112_hundredthirtysix_68, multiplicity112_hundredthirtysix_136, multiplicity112_hundredthirtysix_272, not_quarticArith112_hundredthirtysix, not_quarticArith112_hundredthirtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtysix_2_1 : d2arith 2 1 (136) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtysix_136, disc112_hundredthirtysix_272, disc112_hundredthirtysix_17825792, disc112_hundredthirtysix_1862779467588588887805882193879760896, disc112_hundredthirtysix_3725558935177177775611764387759521792, disc112_hundredthirtysix_neg_136, disc112_hundredthirtysix_neg_272, disc112_hundredthirtysix_neg_17825792, disc112_hundredthirtysix_neg_1862779467588588887805882193879760896, disc112_hundredthirtysix_neg_3725558935177177775611764387759521792, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtysix_34, multiplicity112_hundredthirtysix_68, multiplicity112_hundredthirtysix_136, multiplicity112_hundredthirtysix_272, not_quarticArith112_hundredthirtysix, not_quarticArith112_hundredthirtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtysix_2_2 : d2arith 2 2 (136) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtysix_136, disc112_hundredthirtysix_272, disc112_hundredthirtysix_17825792, disc112_hundredthirtysix_1862779467588588887805882193879760896, disc112_hundredthirtysix_3725558935177177775611764387759521792, disc112_hundredthirtysix_neg_136, disc112_hundredthirtysix_neg_272, disc112_hundredthirtysix_neg_17825792, disc112_hundredthirtysix_neg_1862779467588588887805882193879760896, disc112_hundredthirtysix_neg_3725558935177177775611764387759521792, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtysix_34, multiplicity112_hundredthirtysix_68, multiplicity112_hundredthirtysix_136, multiplicity112_hundredthirtysix_272, not_quarticArith112_hundredthirtysix, not_quarticArith112_hundredthirtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtysix_2_17 : d2arith 2 17 (136) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtysix_136, disc112_hundredthirtysix_272, disc112_hundredthirtysix_17825792, disc112_hundredthirtysix_1862779467588588887805882193879760896, disc112_hundredthirtysix_3725558935177177775611764387759521792, disc112_hundredthirtysix_neg_136, disc112_hundredthirtysix_neg_272, disc112_hundredthirtysix_neg_17825792, disc112_hundredthirtysix_neg_1862779467588588887805882193879760896, disc112_hundredthirtysix_neg_3725558935177177775611764387759521792, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtysix_34, multiplicity112_hundredthirtysix_68, multiplicity112_hundredthirtysix_136, multiplicity112_hundredthirtysix_272, not_quarticArith112_hundredthirtysix, not_quarticArith112_hundredthirtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtysix_2_34 : d2arith 2 34 (136) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtysix_136, disc112_hundredthirtysix_272, disc112_hundredthirtysix_17825792, disc112_hundredthirtysix_1862779467588588887805882193879760896, disc112_hundredthirtysix_3725558935177177775611764387759521792, disc112_hundredthirtysix_neg_136, disc112_hundredthirtysix_neg_272, disc112_hundredthirtysix_neg_17825792, disc112_hundredthirtysix_neg_1862779467588588887805882193879760896, disc112_hundredthirtysix_neg_3725558935177177775611764387759521792, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtysix_34, multiplicity112_hundredthirtysix_68, multiplicity112_hundredthirtysix_136, multiplicity112_hundredthirtysix_272, not_quarticArith112_hundredthirtysix, not_quarticArith112_hundredthirtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtysix_17_1 : d2arith 17 1 (136) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtysix_136, disc112_hundredthirtysix_272, disc112_hundredthirtysix_17825792, disc112_hundredthirtysix_1862779467588588887805882193879760896, disc112_hundredthirtysix_3725558935177177775611764387759521792, disc112_hundredthirtysix_neg_136, disc112_hundredthirtysix_neg_272, disc112_hundredthirtysix_neg_17825792, disc112_hundredthirtysix_neg_1862779467588588887805882193879760896, disc112_hundredthirtysix_neg_3725558935177177775611764387759521792, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtysix_34, multiplicity112_hundredthirtysix_68, multiplicity112_hundredthirtysix_136, multiplicity112_hundredthirtysix_272, not_quarticArith112_hundredthirtysix, not_quarticArith112_hundredthirtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtysix_17_2 : d2arith 17 2 (136) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtysix_136, disc112_hundredthirtysix_272, disc112_hundredthirtysix_17825792, disc112_hundredthirtysix_1862779467588588887805882193879760896, disc112_hundredthirtysix_3725558935177177775611764387759521792, disc112_hundredthirtysix_neg_136, disc112_hundredthirtysix_neg_272, disc112_hundredthirtysix_neg_17825792, disc112_hundredthirtysix_neg_1862779467588588887805882193879760896, disc112_hundredthirtysix_neg_3725558935177177775611764387759521792, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtysix_34, multiplicity112_hundredthirtysix_68, multiplicity112_hundredthirtysix_136, multiplicity112_hundredthirtysix_272, not_quarticArith112_hundredthirtysix, not_quarticArith112_hundredthirtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtysix_17_17 : d2arith 17 17 (136) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtysix_136, disc112_hundredthirtysix_272, disc112_hundredthirtysix_17825792, disc112_hundredthirtysix_1862779467588588887805882193879760896, disc112_hundredthirtysix_3725558935177177775611764387759521792, disc112_hundredthirtysix_neg_136, disc112_hundredthirtysix_neg_272, disc112_hundredthirtysix_neg_17825792, disc112_hundredthirtysix_neg_1862779467588588887805882193879760896, disc112_hundredthirtysix_neg_3725558935177177775611764387759521792, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtysix_34, multiplicity112_hundredthirtysix_68, multiplicity112_hundredthirtysix_136, multiplicity112_hundredthirtysix_272, not_quarticArith112_hundredthirtysix, not_quarticArith112_hundredthirtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtysix_17_34 : d2arith 17 34 (136) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtysix_136, disc112_hundredthirtysix_272, disc112_hundredthirtysix_17825792, disc112_hundredthirtysix_1862779467588588887805882193879760896, disc112_hundredthirtysix_3725558935177177775611764387759521792, disc112_hundredthirtysix_neg_136, disc112_hundredthirtysix_neg_272, disc112_hundredthirtysix_neg_17825792, disc112_hundredthirtysix_neg_1862779467588588887805882193879760896, disc112_hundredthirtysix_neg_3725558935177177775611764387759521792, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtysix_34, multiplicity112_hundredthirtysix_68, multiplicity112_hundredthirtysix_136, multiplicity112_hundredthirtysix_272, not_quarticArith112_hundredthirtysix, not_quarticArith112_hundredthirtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtysix_34_1 : d2arith 34 1 (136) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtysix_136, disc112_hundredthirtysix_272, disc112_hundredthirtysix_17825792, disc112_hundredthirtysix_1862779467588588887805882193879760896, disc112_hundredthirtysix_3725558935177177775611764387759521792, disc112_hundredthirtysix_neg_136, disc112_hundredthirtysix_neg_272, disc112_hundredthirtysix_neg_17825792, disc112_hundredthirtysix_neg_1862779467588588887805882193879760896, disc112_hundredthirtysix_neg_3725558935177177775611764387759521792, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtysix_34, multiplicity112_hundredthirtysix_68, multiplicity112_hundredthirtysix_136, multiplicity112_hundredthirtysix_272, not_quarticArith112_hundredthirtysix, not_quarticArith112_hundredthirtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtysix_34_2 : d2arith 34 2 (136) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtysix_136, disc112_hundredthirtysix_272, disc112_hundredthirtysix_17825792, disc112_hundredthirtysix_1862779467588588887805882193879760896, disc112_hundredthirtysix_3725558935177177775611764387759521792, disc112_hundredthirtysix_neg_136, disc112_hundredthirtysix_neg_272, disc112_hundredthirtysix_neg_17825792, disc112_hundredthirtysix_neg_1862779467588588887805882193879760896, disc112_hundredthirtysix_neg_3725558935177177775611764387759521792, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtysix_34, multiplicity112_hundredthirtysix_68, multiplicity112_hundredthirtysix_136, multiplicity112_hundredthirtysix_272, not_quarticArith112_hundredthirtysix, not_quarticArith112_hundredthirtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtysix_34_17 : d2arith 34 17 (136) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtysix_136, disc112_hundredthirtysix_272, disc112_hundredthirtysix_17825792, disc112_hundredthirtysix_1862779467588588887805882193879760896, disc112_hundredthirtysix_3725558935177177775611764387759521792, disc112_hundredthirtysix_neg_136, disc112_hundredthirtysix_neg_272, disc112_hundredthirtysix_neg_17825792, disc112_hundredthirtysix_neg_1862779467588588887805882193879760896, disc112_hundredthirtysix_neg_3725558935177177775611764387759521792, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtysix_34, multiplicity112_hundredthirtysix_68, multiplicity112_hundredthirtysix_136, multiplicity112_hundredthirtysix_272, not_quarticArith112_hundredthirtysix, not_quarticArith112_hundredthirtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtysix_34_34 : d2arith 34 34 (136) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtysix_136, disc112_hundredthirtysix_272, disc112_hundredthirtysix_17825792, disc112_hundredthirtysix_1862779467588588887805882193879760896, disc112_hundredthirtysix_3725558935177177775611764387759521792, disc112_hundredthirtysix_neg_136, disc112_hundredthirtysix_neg_272, disc112_hundredthirtysix_neg_17825792, disc112_hundredthirtysix_neg_1862779467588588887805882193879760896, disc112_hundredthirtysix_neg_3725558935177177775611764387759521792, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtysix_34, multiplicity112_hundredthirtysix_68, multiplicity112_hundredthirtysix_136, multiplicity112_hundredthirtysix_272, not_quarticArith112_hundredthirtysix, not_quarticArith112_hundredthirtysix_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredthirtysix_1_1 : arithC (136) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtysix_1_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtysix_17, oddPart112_hundredthirtysix_34, totient_two_val, totient_four_val, totient112_hundredthirtysix_34, totient112_hundredthirtysix_68]
theorem arithC_hundredthirtysix_1_2 : arithC (136) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtysix_1_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtysix_17, oddPart112_hundredthirtysix_34, totient_two_val, totient_four_val, totient112_hundredthirtysix_34, totient112_hundredthirtysix_68]
theorem arithC_hundredthirtysix_1_17 : arithC (136) 1 17 = 1 / 544 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtysix_1_17, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtysix_17, oddPart112_hundredthirtysix_34, totient_two_val, totient_four_val, totient112_hundredthirtysix_34, totient112_hundredthirtysix_68]
theorem arithC_hundredthirtysix_1_34 : arithC (136) 1 34 = 1 / 2176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtysix_1_34, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtysix_17, oddPart112_hundredthirtysix_34, totient_two_val, totient_four_val, totient112_hundredthirtysix_34, totient112_hundredthirtysix_68]
theorem arithC_hundredthirtysix_2_1 : arithC (136) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtysix_2_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtysix_17, oddPart112_hundredthirtysix_34, totient_two_val, totient_four_val, totient112_hundredthirtysix_34, totient112_hundredthirtysix_68]
theorem arithC_hundredthirtysix_2_2 : arithC (136) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtysix_2_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtysix_17, oddPart112_hundredthirtysix_34, totient_two_val, totient_four_val, totient112_hundredthirtysix_34, totient112_hundredthirtysix_68]
theorem arithC_hundredthirtysix_2_17 : arithC (136) 2 17 = 1 / 1088 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtysix_2_17, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtysix_17, oddPart112_hundredthirtysix_34, totient_two_val, totient_four_val, totient112_hundredthirtysix_34, totient112_hundredthirtysix_68]
theorem arithC_hundredthirtysix_2_34 : arithC (136) 2 34 = 1 / 2176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtysix_2_34, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtysix_17, oddPart112_hundredthirtysix_34, totient_two_val, totient_four_val, totient112_hundredthirtysix_34, totient112_hundredthirtysix_68]
theorem arithC_hundredthirtysix_17_1 : arithC (136) 17 1 = 1 / 544 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtysix_17_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtysix_17, oddPart112_hundredthirtysix_34, totient_two_val, totient_four_val, totient112_hundredthirtysix_34, totient112_hundredthirtysix_68]
theorem arithC_hundredthirtysix_17_2 : arithC (136) 17 2 = 1 / 2176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtysix_17_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtysix_17, oddPart112_hundredthirtysix_34, totient_two_val, totient_four_val, totient112_hundredthirtysix_34, totient112_hundredthirtysix_68]
theorem arithC_hundredthirtysix_17_17 : arithC (136) 17 17 = 1 / 9248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtysix_17_17, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtysix_17, oddPart112_hundredthirtysix_34, totient_two_val, totient_four_val, totient112_hundredthirtysix_34, totient112_hundredthirtysix_68]
theorem arithC_hundredthirtysix_17_34 : arithC (136) 17 34 = 1 / 36992 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtysix_17_34, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtysix_17, oddPart112_hundredthirtysix_34, totient_two_val, totient_four_val, totient112_hundredthirtysix_34, totient112_hundredthirtysix_68]
theorem arithC_hundredthirtysix_34_1 : arithC (136) 34 1 = 1 / 1088 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtysix_34_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtysix_17, oddPart112_hundredthirtysix_34, totient_two_val, totient_four_val, totient112_hundredthirtysix_34, totient112_hundredthirtysix_68]
theorem arithC_hundredthirtysix_34_2 : arithC (136) 34 2 = 1 / 2176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtysix_34_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtysix_17, oddPart112_hundredthirtysix_34, totient_two_val, totient_four_val, totient112_hundredthirtysix_34, totient112_hundredthirtysix_68]
theorem arithC_hundredthirtysix_34_17 : arithC (136) 34 17 = 1 / 18496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtysix_34_17, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtysix_17, oddPart112_hundredthirtysix_34, totient_two_val, totient_four_val, totient112_hundredthirtysix_34, totient112_hundredthirtysix_68]
theorem arithC_hundredthirtysix_34_34 : arithC (136) 34 34 = 1 / 36992 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtysix_34_34, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtysix_17, oddPart112_hundredthirtysix_34, totient_two_val, totient_four_val, totient112_hundredthirtysix_34, totient112_hundredthirtysix_68]

/-- The base alternating sum over `{2, 17}` at `k = 136`: exact value `5747 / 18496`. -/
theorem deltaSumOver_hundredthirtysix_2_17 : deltaSumOver (136) {2, 17} = 5747 / 18496 := by
  have hpow : ({2, 17} : Finset ℕ).powerset = {∅, {2}, {17}, {2, 17}} := by decide
  unfold deltaSumOver
  rw [hpow]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  norm_num [arithC_hundredthirtysix_1_1, arithC_hundredthirtysix_1_2, arithC_hundredthirtysix_1_17, arithC_hundredthirtysix_1_34, arithC_hundredthirtysix_2_1, arithC_hundredthirtysix_2_2, arithC_hundredthirtysix_2_17, arithC_hundredthirtysix_2_34, arithC_hundredthirtysix_17_1, arithC_hundredthirtysix_17_2, arithC_hundredthirtysix_17_17, arithC_hundredthirtysix_17_34, arithC_hundredthirtysix_34_1, arithC_hundredthirtysix_34_2, arithC_hundredthirtysix_34_17, arithC_hundredthirtysix_34_34]

theorem primeSetUpTo_hundredthirtysix_eq : primeSetUpTo 136 = insert 3 (insert 5 (insert 7 (insert 11 (insert 13 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))))))))))))))))))))))) := by decide

/-- The base sum at `k = 136`, `yB = 136`: exact value `520868209857367668990640667977655527731287388433104978721291876081305334720764055730383292380441467778786126111 / 2816775226779945918574933259043382232861144537252216269168264116234283535179221239926458737664605552640000000000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredthirtysix_primeSetUpTo_136 :
    deltaSumOver (136) (primeSetUpTo 136) = 520868209857367668990640667977655527731287388433104978721291876081305334720764055730383292380441467778786126111 / 2816775226779945918574933259043382232861144537252216269168264116234283535179221239926458737664605552640000000000 := by
  have hP112_hundredthirtysix_3 : ∀ q' ∈ (insert 5 (insert 7 (insert 11 (insert 13 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_3 : (3 : ℕ) ∉ (insert 5 (insert 7 (insert 11 (insert 13 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_3 : D2InvAtPrime (136 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_5 : ∀ q' ∈ (insert 7 (insert 11 (insert 13 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_5 : (5 : ℕ) ∉ (insert 7 (insert 11 (insert 13 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_5 : D2InvAtPrime (136 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_7 : ∀ q' ∈ (insert 11 (insert 13 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_7 : (7 : ℕ) ∉ (insert 11 (insert 13 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_7 : D2InvAtPrime (136 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_11 : ∀ q' ∈ (insert 13 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_11 : (11 : ℕ) ∉ (insert 13 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_11 : D2InvAtPrime (136 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_13 : ∀ q' ∈ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_13 : (13 : ℕ) ∉ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_13 : D2InvAtPrime (136 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_19 : ∀ q' ∈ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_19 : (19 : ℕ) ∉ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_19 : D2InvAtPrime (136 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_23 : ∀ q' ∈ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_23 : (23 : ℕ) ∉ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_23 : D2InvAtPrime (136 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_29 : ∀ q' ∈ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_29 : (29 : ℕ) ∉ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_29 : D2InvAtPrime (136 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_31 : ∀ q' ∈ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_31 : (31 : ℕ) ∉ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_31 : D2InvAtPrime (136 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_37 : ∀ q' ∈ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_37 : (37 : ℕ) ∉ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_37 : D2InvAtPrime (136 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_41 : ∀ q' ∈ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_41 : (41 : ℕ) ∉ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_41 : D2InvAtPrime (136 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_43 : ∀ q' ∈ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_43 : (43 : ℕ) ∉ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_43 : D2InvAtPrime (136 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_47 : ∀ q' ∈ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_47 : (47 : ℕ) ∉ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_47 : D2InvAtPrime (136 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_53 : ∀ q' ∈ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_53 : (53 : ℕ) ∉ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_53 : D2InvAtPrime (136 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_59 : ∀ q' ∈ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_59 : (59 : ℕ) ∉ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_59 : D2InvAtPrime (136 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_61 : ∀ q' ∈ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_61 : (61 : ℕ) ∉ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_61 : D2InvAtPrime (136 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_67 : ∀ q' ∈ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_67 : (67 : ℕ) ∉ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_67 : D2InvAtPrime (136 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_71 : ∀ q' ∈ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_71 : (71 : ℕ) ∉ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_71 : D2InvAtPrime (136 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_73 : ∀ q' ∈ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_73 : (73 : ℕ) ∉ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_73 : D2InvAtPrime (136 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_79 : ∀ q' ∈ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_79 : (79 : ℕ) ∉ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_79 : D2InvAtPrime (136 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_83 : ∀ q' ∈ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_83 : (83 : ℕ) ∉ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_83 : D2InvAtPrime (136 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_89 : ∀ q' ∈ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_89 : (89 : ℕ) ∉ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_89 : D2InvAtPrime (136 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_97 : ∀ q' ∈ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_97 : (97 : ℕ) ∉ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_97 : D2InvAtPrime (136 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_101 : ∀ q' ∈ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_101 : (101 : ℕ) ∉ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_101 : D2InvAtPrime (136 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_103 : ∀ q' ∈ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_103 : (103 : ℕ) ∉ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17}))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_103 : D2InvAtPrime (136 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_107 : ∀ q' ∈ (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_107 : (107 : ℕ) ∉ (insert 109 (insert 113 (insert 127 (insert 131 ({2, 17})))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_107 : D2InvAtPrime (136 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_109 : ∀ q' ∈ (insert 113 (insert 127 (insert 131 ({2, 17}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_109 : (109 : ℕ) ∉ (insert 113 (insert 127 (insert 131 ({2, 17}))) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_109 : D2InvAtPrime (136 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_113 : ∀ q' ∈ (insert 127 (insert 131 ({2, 17})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_113 : (113 : ℕ) ∉ (insert 127 (insert 131 ({2, 17})) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_113 : D2InvAtPrime (136 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_127 : ∀ q' ∈ (insert 131 ({2, 17}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_127 : (127 : ℕ) ∉ (insert 131 ({2, 17}) : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_127 : D2InvAtPrime (136 : ℤ) 127 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtysix_131 : ∀ q' ∈ ({2, 17} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm112_hundredthirtysix_131 : (131 : ℕ) ∉ ({2, 17} : Finset ℕ) := by decide
  have hD2112_hundredthirtysix_131 : D2InvAtPrime (136 : ℤ) 131 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredthirtysix_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm112_hundredthirtysix_3 hP112_hundredthirtysix_3 hD2112_hundredthirtysix_3, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm112_hundredthirtysix_5 hP112_hundredthirtysix_5 hD2112_hundredthirtysix_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm112_hundredthirtysix_7 hP112_hundredthirtysix_7 hD2112_hundredthirtysix_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm112_hundredthirtysix_11 hP112_hundredthirtysix_11 hD2112_hundredthirtysix_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm112_hundredthirtysix_13 hP112_hundredthirtysix_13 hD2112_hundredthirtysix_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm112_hundredthirtysix_19 hP112_hundredthirtysix_19 hD2112_hundredthirtysix_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm112_hundredthirtysix_23 hP112_hundredthirtysix_23 hD2112_hundredthirtysix_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm112_hundredthirtysix_29 hP112_hundredthirtysix_29 hD2112_hundredthirtysix_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm112_hundredthirtysix_31 hP112_hundredthirtysix_31 hD2112_hundredthirtysix_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm112_hundredthirtysix_37 hP112_hundredthirtysix_37 hD2112_hundredthirtysix_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm112_hundredthirtysix_41 hP112_hundredthirtysix_41 hD2112_hundredthirtysix_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm112_hundredthirtysix_43 hP112_hundredthirtysix_43 hD2112_hundredthirtysix_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm112_hundredthirtysix_47 hP112_hundredthirtysix_47 hD2112_hundredthirtysix_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm112_hundredthirtysix_53 hP112_hundredthirtysix_53 hD2112_hundredthirtysix_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm112_hundredthirtysix_59 hP112_hundredthirtysix_59 hD2112_hundredthirtysix_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm112_hundredthirtysix_61 hP112_hundredthirtysix_61 hD2112_hundredthirtysix_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm112_hundredthirtysix_67 hP112_hundredthirtysix_67 hD2112_hundredthirtysix_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm112_hundredthirtysix_71 hP112_hundredthirtysix_71 hD2112_hundredthirtysix_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm112_hundredthirtysix_73 hP112_hundredthirtysix_73 hD2112_hundredthirtysix_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm112_hundredthirtysix_79 hP112_hundredthirtysix_79 hD2112_hundredthirtysix_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm112_hundredthirtysix_83 hP112_hundredthirtysix_83 hD2112_hundredthirtysix_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm112_hundredthirtysix_89 hP112_hundredthirtysix_89 hD2112_hundredthirtysix_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm112_hundredthirtysix_97 hP112_hundredthirtysix_97 hD2112_hundredthirtysix_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm112_hundredthirtysix_101 hP112_hundredthirtysix_101 hD2112_hundredthirtysix_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm112_hundredthirtysix_103 hP112_hundredthirtysix_103 hD2112_hundredthirtysix_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm112_hundredthirtysix_107 hP112_hundredthirtysix_107 hD2112_hundredthirtysix_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm112_hundredthirtysix_109 hP112_hundredthirtysix_109 hD2112_hundredthirtysix_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm112_hundredthirtysix_113 hP112_hundredthirtysix_113 hD2112_hundredthirtysix_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 127) (by norm_num) hnm112_hundredthirtysix_127 hP112_hundredthirtysix_127 hD2112_hundredthirtysix_127, deltaSumOver_insert_prime (by norm_num : Nat.Prime 131) (by norm_num) hnm112_hundredthirtysix_131 hP112_hundredthirtysix_131 hD2112_hundredthirtysix_131, deltaSumOver_hundredthirtysix_2_17]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 136`** (`yB = 136`, value `520868209857367668990640667977655527731287388433104978721291876081305334720764055730383292380441467778786126111 / 2816775226779945918574933259043382232861144537252216269168264116234283535179221239926458737664605552640000000000` > 0). -/
theorem deltaBasePosFour_hundredthirtysix : DeltaBasePosFour (136 : ℤ) := by
  refine ⟨136, by norm_num, ?_⟩
  rw [deltaSumOver_hundredthirtysix_primeSetUpTo_136]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 17 (136 : ℚ) = 1`, witness prime `17` for `HrAll`. -/
theorem padicValRat_17_hundredthirtysix : padicValRat 17 (136 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have h2 : padicValRat 17 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 17)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (17 ∣ 2) by norm_num)]
  have hrval : padicValRat 17 (17 : ℚ) = 1 := by
    have h := padicValRat.self (p := 17) (by norm_num : (1 : ℕ) < 17)
    simpa using h
  rw [show (136 : ℚ) = (2 ^ 3) * 17 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 136` discharged** (witness prime 17, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredthirtysix : HrAll (136 : ℤ) :=
  HrAll_of_val_mem ⟨17, by norm_num, by norm_num, Or.inl padicValRat_17_hundredthirtysix⟩

/-- **Master-route corollary at `k = 136`: `(A 136).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 136`, `AbcConjecture`, and `HTADFour 136`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredthirtysix_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (136 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (136 : ℤ)) :
    (A (136 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨68, by norm_num⟩ hrAll_hundredthirtysix deltaBasePosFour_hundredthirtysix hU habc hhtad
/-! ## k = -46 (witness prime 23, base primes {2, 23}) -/

theorem squarefree112_neg_fortysix_nat_46 : Squarefree (46 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 46 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 7 := by
    by_contra h
    have hb : 7 ≤ x := by omega
    have hbb : 7 * 7 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx

theorem sqfInt112_neg_fortysix_base_23 : sqfInt (23 : ℤ) = 23 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 23).squarefree)
theorem sqfInt112_neg_fortysix_base_46 : sqfInt (46 : ℤ) = 46 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree112_neg_fortysix_nat_46)
theorem sqfInt112_neg_fortysix_self : sqfInt (-46 : ℤ) = -46 := by
  rw [show (-46 : ℤ) = -(46 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_neg_fortysix_base_46]
theorem sqfInt112_neg_fortysix_four : sqfInt (-184 : ℤ) = -46 := by
  rw [show (-184 : ℤ) = (-46 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt112_neg_fortysix_self]
theorem sqfInt112_neg_fortysix_46 : sqfInt (46 : ℤ) = 46 := sqfInt112_neg_fortysix_base_46
theorem sqfInt112_neg_fortysix_neg_46 : sqfInt (-46 : ℤ) = -46 := by
  rw [show (-46 : ℤ) = -(46 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_neg_fortysix_46]
theorem sqfInt112_neg_fortysix_92 : sqfInt (92 : ℤ) = 23 := by
  rw [show (92 : ℤ) = (23 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_neg_fortysix_base_23]
theorem sqfInt112_neg_fortysix_neg_92 : sqfInt (-92 : ℤ) = -23 := by
  rw [show (-92 : ℤ) = -(92 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_neg_fortysix_92]
theorem sqfInt112_neg_fortysix_385875968 : sqfInt (385875968 : ℤ) = 23 := by
  rw [show (385875968 : ℤ) = (23 : ℤ) * (4096 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_neg_fortysix_base_23]
theorem sqfInt112_neg_fortysix_neg_385875968 : sqfInt (-385875968 : ℤ) = -23 := by
  rw [show (-385875968 : ℤ) = -(385875968 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_neg_fortysix_385875968]
theorem sqfInt112_neg_fortysix_175158060907268193674686903913845620736 : sqfInt (175158060907268193674686903913845620736 : ℤ) = 46 := by
  rw [show (175158060907268193674686903913845620736 : ℤ) = (46 : ℤ) * (1951354384207722496 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_neg_fortysix_base_46]
theorem sqfInt112_neg_fortysix_neg_175158060907268193674686903913845620736 : sqfInt (-175158060907268193674686903913845620736 : ℤ) = -46 := by
  rw [show (-175158060907268193674686903913845620736 : ℤ) = -(175158060907268193674686903913845620736 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_neg_fortysix_175158060907268193674686903913845620736]
theorem sqfInt112_neg_fortysix_350316121814536387349373807827691241472 : sqfInt (350316121814536387349373807827691241472 : ℤ) = 23 := by
  rw [show (350316121814536387349373807827691241472 : ℤ) = (23 : ℤ) * (3902708768415444992 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_neg_fortysix_base_23]
theorem sqfInt112_neg_fortysix_neg_350316121814536387349373807827691241472 : sqfInt (-350316121814536387349373807827691241472 : ℤ) = -23 := by
  rw [show (-350316121814536387349373807827691241472 : ℤ) = -(350316121814536387349373807827691241472 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_neg_fortysix_350316121814536387349373807827691241472]

theorem disc112_neg_fortysix_46 : (quadDisc (sqfInt (46 : ℤ))).natAbs = 184 := by
  rw [sqfInt112_neg_fortysix_46]; norm_num [quadDisc]
theorem disc112_neg_fortysix_92 : (quadDisc (sqfInt (92 : ℤ))).natAbs = 92 := by
  rw [sqfInt112_neg_fortysix_92]; norm_num [quadDisc]
theorem disc112_neg_fortysix_385875968 : (quadDisc (sqfInt (385875968 : ℤ))).natAbs = 92 := by
  rw [sqfInt112_neg_fortysix_385875968]; norm_num [quadDisc]
theorem disc112_neg_fortysix_175158060907268193674686903913845620736 : (quadDisc (sqfInt (175158060907268193674686903913845620736 : ℤ))).natAbs = 184 := by
  rw [sqfInt112_neg_fortysix_175158060907268193674686903913845620736]; norm_num [quadDisc]
theorem disc112_neg_fortysix_350316121814536387349373807827691241472 : (quadDisc (sqfInt (350316121814536387349373807827691241472 : ℤ))).natAbs = 92 := by
  rw [sqfInt112_neg_fortysix_350316121814536387349373807827691241472]; norm_num [quadDisc]
theorem disc112_neg_fortysix_neg_46 : (quadDisc (sqfInt (-46 : ℤ))).natAbs = 184 := by
  rw [sqfInt112_neg_fortysix_neg_46]; norm_num [quadDisc]
theorem disc112_neg_fortysix_neg_92 : (quadDisc (sqfInt (-92 : ℤ))).natAbs = 23 := by
  rw [sqfInt112_neg_fortysix_neg_92]; norm_num [quadDisc]
theorem disc112_neg_fortysix_neg_385875968 : (quadDisc (sqfInt (-385875968 : ℤ))).natAbs = 23 := by
  rw [sqfInt112_neg_fortysix_neg_385875968]; norm_num [quadDisc]
theorem disc112_neg_fortysix_neg_175158060907268193674686903913845620736 : (quadDisc (sqfInt (-175158060907268193674686903913845620736 : ℤ))).natAbs = 184 := by
  rw [sqfInt112_neg_fortysix_neg_175158060907268193674686903913845620736]; norm_num [quadDisc]
theorem disc112_neg_fortysix_neg_350316121814536387349373807827691241472 : (quadDisc (sqfInt (-350316121814536387349373807827691241472 : ℤ))).natAbs = 23 := by
  rw [sqfInt112_neg_fortysix_neg_350316121814536387349373807827691241472]; norm_num [quadDisc]

theorem not_quarticArith112_neg_fortysix (l : ℕ) : ¬ quarticArith l (-46 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt112_neg_fortysix_self] at h <;> norm_num at h
theorem not_quarticArith112_neg_fortysix_four (l : ℕ) : ¬ quarticArith l (-184 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt112_neg_fortysix_four] at h <;> norm_num at h

theorem factorization112_neg_fortysix_23 : (23 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization112_neg_fortysix_46 : (46 : ℕ).factorization 2 = 1 := by
  rw [show (46 : ℕ) = 2 * 23 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 23) by norm_num)]
theorem factorization112_neg_fortysix_92 : (92 : ℕ).factorization 2 = 2 := by
  rw [show (92 : ℕ) = 2 ^ 2 * 23 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 23) by norm_num)]

theorem multiplicity112_neg_fortysix_46 : multiplicity 2 (46 : ℕ) = 1 := by
  rw [← Nat.factorization_def 46 Nat.prime_two]; exact factorization112_neg_fortysix_46
theorem multiplicity112_neg_fortysix_92 : multiplicity 2 (92 : ℕ) = 2 := by
  rw [← Nat.factorization_def 92 Nat.prime_two]; exact factorization112_neg_fortysix_92

theorem oddPart112_neg_fortysix_23 : oddPartN 23 = 23 := by
  unfold oddPartN; rw [factorization112_neg_fortysix_23]; norm_num
theorem oddPart112_neg_fortysix_46 : oddPartN 46 = 23 := by
  unfold oddPartN; rw [factorization112_neg_fortysix_46]; norm_num
theorem totient112_neg_fortysix_46 : (46 : ℕ).totient = 22 := by decide
theorem totient112_neg_fortysix_92 : (92 : ℕ).totient = 44 := by decide

theorem d2arith_neg_fortysix_1_1 : d2arith 1 1 (-46) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_neg_fortysix_46, disc112_neg_fortysix_92, disc112_neg_fortysix_385875968, disc112_neg_fortysix_175158060907268193674686903913845620736, disc112_neg_fortysix_350316121814536387349373807827691241472, disc112_neg_fortysix_neg_46, disc112_neg_fortysix_neg_92, disc112_neg_fortysix_neg_385875968, disc112_neg_fortysix_neg_175158060907268193674686903913845620736, disc112_neg_fortysix_neg_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_neg_fortysix_46, multiplicity112_neg_fortysix_92, not_quarticArith112_neg_fortysix, not_quarticArith112_neg_fortysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fortysix_1_2 : d2arith 1 2 (-46) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_neg_fortysix_46, disc112_neg_fortysix_92, disc112_neg_fortysix_385875968, disc112_neg_fortysix_175158060907268193674686903913845620736, disc112_neg_fortysix_350316121814536387349373807827691241472, disc112_neg_fortysix_neg_46, disc112_neg_fortysix_neg_92, disc112_neg_fortysix_neg_385875968, disc112_neg_fortysix_neg_175158060907268193674686903913845620736, disc112_neg_fortysix_neg_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_neg_fortysix_46, multiplicity112_neg_fortysix_92, not_quarticArith112_neg_fortysix, not_quarticArith112_neg_fortysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fortysix_1_23 : d2arith 1 23 (-46) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_neg_fortysix_46, disc112_neg_fortysix_92, disc112_neg_fortysix_385875968, disc112_neg_fortysix_175158060907268193674686903913845620736, disc112_neg_fortysix_350316121814536387349373807827691241472, disc112_neg_fortysix_neg_46, disc112_neg_fortysix_neg_92, disc112_neg_fortysix_neg_385875968, disc112_neg_fortysix_neg_175158060907268193674686903913845620736, disc112_neg_fortysix_neg_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_neg_fortysix_46, multiplicity112_neg_fortysix_92, not_quarticArith112_neg_fortysix, not_quarticArith112_neg_fortysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fortysix_1_46 : d2arith 1 46 (-46) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_neg_fortysix_46, disc112_neg_fortysix_92, disc112_neg_fortysix_385875968, disc112_neg_fortysix_175158060907268193674686903913845620736, disc112_neg_fortysix_350316121814536387349373807827691241472, disc112_neg_fortysix_neg_46, disc112_neg_fortysix_neg_92, disc112_neg_fortysix_neg_385875968, disc112_neg_fortysix_neg_175158060907268193674686903913845620736, disc112_neg_fortysix_neg_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_neg_fortysix_46, multiplicity112_neg_fortysix_92, not_quarticArith112_neg_fortysix, not_quarticArith112_neg_fortysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fortysix_2_1 : d2arith 2 1 (-46) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_neg_fortysix_46, disc112_neg_fortysix_92, disc112_neg_fortysix_385875968, disc112_neg_fortysix_175158060907268193674686903913845620736, disc112_neg_fortysix_350316121814536387349373807827691241472, disc112_neg_fortysix_neg_46, disc112_neg_fortysix_neg_92, disc112_neg_fortysix_neg_385875968, disc112_neg_fortysix_neg_175158060907268193674686903913845620736, disc112_neg_fortysix_neg_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_neg_fortysix_46, multiplicity112_neg_fortysix_92, not_quarticArith112_neg_fortysix, not_quarticArith112_neg_fortysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fortysix_2_2 : d2arith 2 2 (-46) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_neg_fortysix_46, disc112_neg_fortysix_92, disc112_neg_fortysix_385875968, disc112_neg_fortysix_175158060907268193674686903913845620736, disc112_neg_fortysix_350316121814536387349373807827691241472, disc112_neg_fortysix_neg_46, disc112_neg_fortysix_neg_92, disc112_neg_fortysix_neg_385875968, disc112_neg_fortysix_neg_175158060907268193674686903913845620736, disc112_neg_fortysix_neg_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_neg_fortysix_46, multiplicity112_neg_fortysix_92, not_quarticArith112_neg_fortysix, not_quarticArith112_neg_fortysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fortysix_2_23 : d2arith 2 23 (-46) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_neg_fortysix_46, disc112_neg_fortysix_92, disc112_neg_fortysix_385875968, disc112_neg_fortysix_175158060907268193674686903913845620736, disc112_neg_fortysix_350316121814536387349373807827691241472, disc112_neg_fortysix_neg_46, disc112_neg_fortysix_neg_92, disc112_neg_fortysix_neg_385875968, disc112_neg_fortysix_neg_175158060907268193674686903913845620736, disc112_neg_fortysix_neg_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_neg_fortysix_46, multiplicity112_neg_fortysix_92, not_quarticArith112_neg_fortysix, not_quarticArith112_neg_fortysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fortysix_2_46 : d2arith 2 46 (-46) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_neg_fortysix_46, disc112_neg_fortysix_92, disc112_neg_fortysix_385875968, disc112_neg_fortysix_175158060907268193674686903913845620736, disc112_neg_fortysix_350316121814536387349373807827691241472, disc112_neg_fortysix_neg_46, disc112_neg_fortysix_neg_92, disc112_neg_fortysix_neg_385875968, disc112_neg_fortysix_neg_175158060907268193674686903913845620736, disc112_neg_fortysix_neg_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_neg_fortysix_46, multiplicity112_neg_fortysix_92, not_quarticArith112_neg_fortysix, not_quarticArith112_neg_fortysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fortysix_23_1 : d2arith 23 1 (-46) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_neg_fortysix_46, disc112_neg_fortysix_92, disc112_neg_fortysix_385875968, disc112_neg_fortysix_175158060907268193674686903913845620736, disc112_neg_fortysix_350316121814536387349373807827691241472, disc112_neg_fortysix_neg_46, disc112_neg_fortysix_neg_92, disc112_neg_fortysix_neg_385875968, disc112_neg_fortysix_neg_175158060907268193674686903913845620736, disc112_neg_fortysix_neg_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_neg_fortysix_46, multiplicity112_neg_fortysix_92, not_quarticArith112_neg_fortysix, not_quarticArith112_neg_fortysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fortysix_23_2 : d2arith 23 2 (-46) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_neg_fortysix_46, disc112_neg_fortysix_92, disc112_neg_fortysix_385875968, disc112_neg_fortysix_175158060907268193674686903913845620736, disc112_neg_fortysix_350316121814536387349373807827691241472, disc112_neg_fortysix_neg_46, disc112_neg_fortysix_neg_92, disc112_neg_fortysix_neg_385875968, disc112_neg_fortysix_neg_175158060907268193674686903913845620736, disc112_neg_fortysix_neg_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_neg_fortysix_46, multiplicity112_neg_fortysix_92, not_quarticArith112_neg_fortysix, not_quarticArith112_neg_fortysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fortysix_23_23 : d2arith 23 23 (-46) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_neg_fortysix_46, disc112_neg_fortysix_92, disc112_neg_fortysix_385875968, disc112_neg_fortysix_175158060907268193674686903913845620736, disc112_neg_fortysix_350316121814536387349373807827691241472, disc112_neg_fortysix_neg_46, disc112_neg_fortysix_neg_92, disc112_neg_fortysix_neg_385875968, disc112_neg_fortysix_neg_175158060907268193674686903913845620736, disc112_neg_fortysix_neg_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_neg_fortysix_46, multiplicity112_neg_fortysix_92, not_quarticArith112_neg_fortysix, not_quarticArith112_neg_fortysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fortysix_23_46 : d2arith 23 46 (-46) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_neg_fortysix_46, disc112_neg_fortysix_92, disc112_neg_fortysix_385875968, disc112_neg_fortysix_175158060907268193674686903913845620736, disc112_neg_fortysix_350316121814536387349373807827691241472, disc112_neg_fortysix_neg_46, disc112_neg_fortysix_neg_92, disc112_neg_fortysix_neg_385875968, disc112_neg_fortysix_neg_175158060907268193674686903913845620736, disc112_neg_fortysix_neg_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_neg_fortysix_46, multiplicity112_neg_fortysix_92, not_quarticArith112_neg_fortysix, not_quarticArith112_neg_fortysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fortysix_46_1 : d2arith 46 1 (-46) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_neg_fortysix_46, disc112_neg_fortysix_92, disc112_neg_fortysix_385875968, disc112_neg_fortysix_175158060907268193674686903913845620736, disc112_neg_fortysix_350316121814536387349373807827691241472, disc112_neg_fortysix_neg_46, disc112_neg_fortysix_neg_92, disc112_neg_fortysix_neg_385875968, disc112_neg_fortysix_neg_175158060907268193674686903913845620736, disc112_neg_fortysix_neg_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_neg_fortysix_46, multiplicity112_neg_fortysix_92, not_quarticArith112_neg_fortysix, not_quarticArith112_neg_fortysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fortysix_46_2 : d2arith 46 2 (-46) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_neg_fortysix_46, disc112_neg_fortysix_92, disc112_neg_fortysix_385875968, disc112_neg_fortysix_175158060907268193674686903913845620736, disc112_neg_fortysix_350316121814536387349373807827691241472, disc112_neg_fortysix_neg_46, disc112_neg_fortysix_neg_92, disc112_neg_fortysix_neg_385875968, disc112_neg_fortysix_neg_175158060907268193674686903913845620736, disc112_neg_fortysix_neg_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_neg_fortysix_46, multiplicity112_neg_fortysix_92, not_quarticArith112_neg_fortysix, not_quarticArith112_neg_fortysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fortysix_46_23 : d2arith 46 23 (-46) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_neg_fortysix_46, disc112_neg_fortysix_92, disc112_neg_fortysix_385875968, disc112_neg_fortysix_175158060907268193674686903913845620736, disc112_neg_fortysix_350316121814536387349373807827691241472, disc112_neg_fortysix_neg_46, disc112_neg_fortysix_neg_92, disc112_neg_fortysix_neg_385875968, disc112_neg_fortysix_neg_175158060907268193674686903913845620736, disc112_neg_fortysix_neg_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_neg_fortysix_46, multiplicity112_neg_fortysix_92, not_quarticArith112_neg_fortysix, not_quarticArith112_neg_fortysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fortysix_46_46 : d2arith 46 46 (-46) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_neg_fortysix_46, disc112_neg_fortysix_92, disc112_neg_fortysix_385875968, disc112_neg_fortysix_175158060907268193674686903913845620736, disc112_neg_fortysix_350316121814536387349373807827691241472, disc112_neg_fortysix_neg_46, disc112_neg_fortysix_neg_92, disc112_neg_fortysix_neg_385875968, disc112_neg_fortysix_neg_175158060907268193674686903913845620736, disc112_neg_fortysix_neg_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_neg_fortysix_46, multiplicity112_neg_fortysix_92, not_quarticArith112_neg_fortysix, not_quarticArith112_neg_fortysix_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_neg_fortysix_1_1 : arithC (-46) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fortysix_1_1, oddPartN_one_val, oddPartN_two_val, oddPart112_neg_fortysix_23, oddPart112_neg_fortysix_46, totient_two_val, totient_four_val, totient112_neg_fortysix_46, totient112_neg_fortysix_92]
theorem arithC_neg_fortysix_1_2 : arithC (-46) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fortysix_1_2, oddPartN_one_val, oddPartN_two_val, oddPart112_neg_fortysix_23, oddPart112_neg_fortysix_46, totient_two_val, totient_four_val, totient112_neg_fortysix_46, totient112_neg_fortysix_92]
theorem arithC_neg_fortysix_1_23 : arithC (-46) 1 23 = 1 / 1012 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fortysix_1_23, oddPartN_one_val, oddPartN_two_val, oddPart112_neg_fortysix_23, oddPart112_neg_fortysix_46, totient_two_val, totient_four_val, totient112_neg_fortysix_46, totient112_neg_fortysix_92]
theorem arithC_neg_fortysix_1_46 : arithC (-46) 1 46 = 1 / 4048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fortysix_1_46, oddPartN_one_val, oddPartN_two_val, oddPart112_neg_fortysix_23, oddPart112_neg_fortysix_46, totient_two_val, totient_four_val, totient112_neg_fortysix_46, totient112_neg_fortysix_92]
theorem arithC_neg_fortysix_2_1 : arithC (-46) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fortysix_2_1, oddPartN_one_val, oddPartN_two_val, oddPart112_neg_fortysix_23, oddPart112_neg_fortysix_46, totient_two_val, totient_four_val, totient112_neg_fortysix_46, totient112_neg_fortysix_92]
theorem arithC_neg_fortysix_2_2 : arithC (-46) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fortysix_2_2, oddPartN_one_val, oddPartN_two_val, oddPart112_neg_fortysix_23, oddPart112_neg_fortysix_46, totient_two_val, totient_four_val, totient112_neg_fortysix_46, totient112_neg_fortysix_92]
theorem arithC_neg_fortysix_2_23 : arithC (-46) 2 23 = 1 / 2024 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fortysix_2_23, oddPartN_one_val, oddPartN_two_val, oddPart112_neg_fortysix_23, oddPart112_neg_fortysix_46, totient_two_val, totient_four_val, totient112_neg_fortysix_46, totient112_neg_fortysix_92]
theorem arithC_neg_fortysix_2_46 : arithC (-46) 2 46 = 1 / 4048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fortysix_2_46, oddPartN_one_val, oddPartN_two_val, oddPart112_neg_fortysix_23, oddPart112_neg_fortysix_46, totient_two_val, totient_four_val, totient112_neg_fortysix_46, totient112_neg_fortysix_92]
theorem arithC_neg_fortysix_23_1 : arithC (-46) 23 1 = 1 / 1012 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fortysix_23_1, oddPartN_one_val, oddPartN_two_val, oddPart112_neg_fortysix_23, oddPart112_neg_fortysix_46, totient_two_val, totient_four_val, totient112_neg_fortysix_46, totient112_neg_fortysix_92]
theorem arithC_neg_fortysix_23_2 : arithC (-46) 23 2 = 1 / 4048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fortysix_23_2, oddPartN_one_val, oddPartN_two_val, oddPart112_neg_fortysix_23, oddPart112_neg_fortysix_46, totient_two_val, totient_four_val, totient112_neg_fortysix_46, totient112_neg_fortysix_92]
theorem arithC_neg_fortysix_23_23 : arithC (-46) 23 23 = 1 / 23276 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fortysix_23_23, oddPartN_one_val, oddPartN_two_val, oddPart112_neg_fortysix_23, oddPart112_neg_fortysix_46, totient_two_val, totient_four_val, totient112_neg_fortysix_46, totient112_neg_fortysix_92]
theorem arithC_neg_fortysix_23_46 : arithC (-46) 23 46 = 1 / 93104 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fortysix_23_46, oddPartN_one_val, oddPartN_two_val, oddPart112_neg_fortysix_23, oddPart112_neg_fortysix_46, totient_two_val, totient_four_val, totient112_neg_fortysix_46, totient112_neg_fortysix_92]
theorem arithC_neg_fortysix_46_1 : arithC (-46) 46 1 = 1 / 2024 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fortysix_46_1, oddPartN_one_val, oddPartN_two_val, oddPart112_neg_fortysix_23, oddPart112_neg_fortysix_46, totient_two_val, totient_four_val, totient112_neg_fortysix_46, totient112_neg_fortysix_92]
theorem arithC_neg_fortysix_46_2 : arithC (-46) 46 2 = 1 / 4048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fortysix_46_2, oddPartN_one_val, oddPartN_two_val, oddPart112_neg_fortysix_23, oddPart112_neg_fortysix_46, totient_two_val, totient_four_val, totient112_neg_fortysix_46, totient112_neg_fortysix_92]
theorem arithC_neg_fortysix_46_23 : arithC (-46) 46 23 = 1 / 46552 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fortysix_46_23, oddPartN_one_val, oddPartN_two_val, oddPart112_neg_fortysix_23, oddPart112_neg_fortysix_46, totient_two_val, totient_four_val, totient112_neg_fortysix_46, totient112_neg_fortysix_92]
theorem arithC_neg_fortysix_46_46 : arithC (-46) 46 46 = 1 / 93104 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fortysix_46_46, oddPartN_one_val, oddPartN_two_val, oddPart112_neg_fortysix_23, oddPart112_neg_fortysix_46, totient_two_val, totient_four_val, totient112_neg_fortysix_46, totient112_neg_fortysix_92]

/-- The base alternating sum over `{2, 23}` at `k = -46`: exact value `29005 / 93104`. -/
theorem deltaSumOver_neg_fortysix_2_23 : deltaSumOver (-46) {2, 23} = 29005 / 93104 := by
  have hpow : ({2, 23} : Finset ℕ).powerset = {∅, {2}, {23}, {2, 23}} := by decide
  unfold deltaSumOver
  rw [hpow]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  norm_num [arithC_neg_fortysix_1_1, arithC_neg_fortysix_1_2, arithC_neg_fortysix_1_23, arithC_neg_fortysix_1_46, arithC_neg_fortysix_2_1, arithC_neg_fortysix_2_2, arithC_neg_fortysix_2_23, arithC_neg_fortysix_2_46, arithC_neg_fortysix_23_1, arithC_neg_fortysix_23_2, arithC_neg_fortysix_23_23, arithC_neg_fortysix_23_46, arithC_neg_fortysix_46_1, arithC_neg_fortysix_46_2, arithC_neg_fortysix_46_23, arithC_neg_fortysix_46_46]

theorem primeSetUpTo_neg_fortysix_eq : primeSetUpTo 46 = insert 3 (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 ({2, 23})))))))))))) := by decide

/-- The base sum at `k = -46`, `yB = 46`: exact value `2397189672617602423597597885990962366317 / 12892077569349554683613378128725934080000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_neg_fortysix_primeSetUpTo_46 :
    deltaSumOver (-46) (primeSetUpTo 46) = 2397189672617602423597597885990962366317 / 12892077569349554683613378128725934080000 := by
  have hP112_neg_fortysix_3 : ∀ q' ∈ (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 ({2, 23}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_neg_fortysix_3 : (3 : ℕ) ∉ (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 ({2, 23}))))))))))) : Finset ℕ) := by decide
  have hD2112_neg_fortysix_3 : D2InvAtPrime (-46 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_neg_fortysix_5 : ∀ q' ∈ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 ({2, 23})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_neg_fortysix_5 : (5 : ℕ) ∉ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 ({2, 23})))))))))) : Finset ℕ) := by decide
  have hD2112_neg_fortysix_5 : D2InvAtPrime (-46 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_neg_fortysix_7 : ∀ q' ∈ (insert 11 (insert 13 (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 ({2, 23}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_neg_fortysix_7 : (7 : ℕ) ∉ (insert 11 (insert 13 (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 ({2, 23}))))))))) : Finset ℕ) := by decide
  have hD2112_neg_fortysix_7 : D2InvAtPrime (-46 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_neg_fortysix_11 : ∀ q' ∈ (insert 13 (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 ({2, 23})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_neg_fortysix_11 : (11 : ℕ) ∉ (insert 13 (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 ({2, 23})))))))) : Finset ℕ) := by decide
  have hD2112_neg_fortysix_11 : D2InvAtPrime (-46 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_neg_fortysix_13 : ∀ q' ∈ (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 ({2, 23}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_neg_fortysix_13 : (13 : ℕ) ∉ (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 ({2, 23}))))))) : Finset ℕ) := by decide
  have hD2112_neg_fortysix_13 : D2InvAtPrime (-46 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_neg_fortysix_17 : ∀ q' ∈ (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 ({2, 23})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_neg_fortysix_17 : (17 : ℕ) ∉ (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 ({2, 23})))))) : Finset ℕ) := by decide
  have hD2112_neg_fortysix_17 : D2InvAtPrime (-46 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_neg_fortysix_19 : ∀ q' ∈ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 ({2, 23}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_neg_fortysix_19 : (19 : ℕ) ∉ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 ({2, 23}))))) : Finset ℕ) := by decide
  have hD2112_neg_fortysix_19 : D2InvAtPrime (-46 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_neg_fortysix_29 : ∀ q' ∈ (insert 31 (insert 37 (insert 41 (insert 43 ({2, 23})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_neg_fortysix_29 : (29 : ℕ) ∉ (insert 31 (insert 37 (insert 41 (insert 43 ({2, 23})))) : Finset ℕ) := by decide
  have hD2112_neg_fortysix_29 : D2InvAtPrime (-46 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_neg_fortysix_31 : ∀ q' ∈ (insert 37 (insert 41 (insert 43 ({2, 23}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_neg_fortysix_31 : (31 : ℕ) ∉ (insert 37 (insert 41 (insert 43 ({2, 23}))) : Finset ℕ) := by decide
  have hD2112_neg_fortysix_31 : D2InvAtPrime (-46 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_neg_fortysix_37 : ∀ q' ∈ (insert 41 (insert 43 ({2, 23})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_neg_fortysix_37 : (37 : ℕ) ∉ (insert 41 (insert 43 ({2, 23})) : Finset ℕ) := by decide
  have hD2112_neg_fortysix_37 : D2InvAtPrime (-46 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_neg_fortysix_41 : ∀ q' ∈ (insert 43 ({2, 23}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm112_neg_fortysix_41 : (41 : ℕ) ∉ (insert 43 ({2, 23}) : Finset ℕ) := by decide
  have hD2112_neg_fortysix_41 : D2InvAtPrime (-46 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_neg_fortysix_43 : ∀ q' ∈ ({2, 23} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm112_neg_fortysix_43 : (43 : ℕ) ∉ ({2, 23} : Finset ℕ) := by decide
  have hD2112_neg_fortysix_43 : D2InvAtPrime (-46 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_neg_fortysix_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm112_neg_fortysix_3 hP112_neg_fortysix_3 hD2112_neg_fortysix_3, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm112_neg_fortysix_5 hP112_neg_fortysix_5 hD2112_neg_fortysix_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm112_neg_fortysix_7 hP112_neg_fortysix_7 hD2112_neg_fortysix_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm112_neg_fortysix_11 hP112_neg_fortysix_11 hD2112_neg_fortysix_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm112_neg_fortysix_13 hP112_neg_fortysix_13 hD2112_neg_fortysix_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm112_neg_fortysix_17 hP112_neg_fortysix_17 hD2112_neg_fortysix_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm112_neg_fortysix_19 hP112_neg_fortysix_19 hD2112_neg_fortysix_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm112_neg_fortysix_29 hP112_neg_fortysix_29 hD2112_neg_fortysix_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm112_neg_fortysix_31 hP112_neg_fortysix_31 hD2112_neg_fortysix_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm112_neg_fortysix_37 hP112_neg_fortysix_37 hD2112_neg_fortysix_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm112_neg_fortysix_41 hP112_neg_fortysix_41 hD2112_neg_fortysix_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm112_neg_fortysix_43 hP112_neg_fortysix_43 hD2112_neg_fortysix_43, deltaSumOver_neg_fortysix_2_23]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = -46`** (`yB = 46`, value `2397189672617602423597597885990962366317 / 12892077569349554683613378128725934080000` > 0). -/
theorem deltaBasePosFour_neg_fortysix : DeltaBasePosFour (-46 : ℤ) := by
  refine ⟨46, by norm_num, ?_⟩
  rw [deltaSumOver_neg_fortysix_primeSetUpTo_46]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 23 (-46 : ℚ) = 1`, witness prime `23` for `HrAll`. -/
theorem padicValRat_23_neg_fortysix : padicValRat 23 (-46 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have hneg : padicValRat 23 (-1 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 23)]
    simp
  have h2 : padicValRat 23 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 23)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (23 ∣ 2) by norm_num)]
  have hrval : padicValRat 23 (23 : ℚ) = 1 := by
    have h := padicValRat.self (p := 23) (by norm_num : (1 : ℕ) < 23)
    simpa using h
  rw [show (-46 : ℚ) = ((-1) * 2) * 23 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), hneg, h2, hrval]
  norm_num

/-- **`HrAll -46` discharged** (witness prime 23, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_neg_fortysix : HrAll (-46 : ℤ) :=
  HrAll_of_val_mem ⟨23, by norm_num, by norm_num, Or.inl padicValRat_23_neg_fortysix⟩

/-- **Master-route corollary at `k = -46`: `(A -46).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour -46`, `AbcConjecture`, and `HTADFour -46`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_neg_fortysix_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (-46 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (-46 : ℤ)) :
    (A (-46 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨-23, by norm_num⟩ hrAll_neg_fortysix deltaBasePosFour_neg_fortysix hU habc hhtad
/-! ## k = 138 (witness prime 3, base primes {2, 3, 23}) -/

theorem squarefree112_hundredthirtyeight_nat_69 : Squarefree (69 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 69 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 9 := by
    by_contra h
    have hb : 9 ≤ x := by omega
    have hbb : 9 * 9 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx

theorem squarefree112_hundredthirtyeight_nat_138 : Squarefree (138 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 138 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 12 := by
    by_contra h
    have hb : 12 ≤ x := by omega
    have hbb : 12 * 12 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx

theorem sqfInt112_hundredthirtyeight_base_69 : sqfInt (69 : ℤ) = 69 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree112_hundredthirtyeight_nat_69)
theorem sqfInt112_hundredthirtyeight_base_138 : sqfInt (138 : ℤ) = 138 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree112_hundredthirtyeight_nat_138)
theorem sqfInt112_hundredthirtyeight_self : sqfInt (138 : ℤ) = 138 := sqfInt112_hundredthirtyeight_base_138
theorem sqfInt112_hundredthirtyeight_four : sqfInt (552 : ℤ) = 138 := by
  rw [show (552 : ℤ) = (138 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt112_hundredthirtyeight_self]
theorem sqfInt112_hundredthirtyeight_138 : sqfInt (138 : ℤ) = 138 := sqfInt112_hundredthirtyeight_base_138
theorem sqfInt112_hundredthirtyeight_neg_138 : sqfInt (-138 : ℤ) = -138 := by
  rw [show (-138 : ℤ) = -(138 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtyeight_138]
theorem sqfInt112_hundredthirtyeight_276 : sqfInt (276 : ℤ) = 69 := by
  rw [show (276 : ℤ) = (69 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtyeight_base_69]
theorem sqfInt112_hundredthirtyeight_neg_276 : sqfInt (-276 : ℤ) = -69 := by
  rw [show (-276 : ℤ) = -(276 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtyeight_276]
theorem sqfInt112_hundredthirtyeight_1104 : sqfInt (1104 : ℤ) = 69 := by
  rw [show (1104 : ℤ) = (69 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtyeight_base_69]
theorem sqfInt112_hundredthirtyeight_neg_1104 : sqfInt (-1104 : ℤ) = -69 := by
  rw [show (-1104 : ℤ) = -(1104 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtyeight_1104]
theorem sqfInt112_hundredthirtyeight_2628072 : sqfInt (2628072 : ℤ) = 138 := by
  rw [show (2628072 : ℤ) = (138 : ℤ) * (138 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtyeight_base_138]
theorem sqfInt112_hundredthirtyeight_neg_2628072 : sqfInt (-2628072 : ℤ) = -138 := by
  rw [show (-2628072 : ℤ) = -(2628072 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtyeight_2628072]
theorem sqfInt112_hundredthirtyeight_5256144 : sqfInt (5256144 : ℤ) = 69 := by
  rw [show (5256144 : ℤ) = (69 : ℤ) * (276 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtyeight_base_69]
theorem sqfInt112_hundredthirtyeight_neg_5256144 : sqfInt (-5256144 : ℤ) = -69 := by
  rw [show (-5256144 : ℤ) = -(5256144 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtyeight_5256144]
theorem sqfInt112_hundredthirtyeight_1157627904 : sqfInt (1157627904 : ℤ) = 69 := by
  rw [show (1157627904 : ℤ) = (69 : ℤ) * (4096 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtyeight_base_69]
theorem sqfInt112_hundredthirtyeight_neg_1157627904 : sqfInt (-1157627904 : ℤ) = -69 := by
  rw [show (-1157627904 : ℤ) = -(1157627904 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtyeight_1157627904]
theorem sqfInt112_hundredthirtyeight_22045865803776 : sqfInt (22045865803776 : ℤ) = 69 := by
  rw [show (22045865803776 : ℤ) = (69 : ℤ) * (565248 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtyeight_base_69]
theorem sqfInt112_hundredthirtyeight_neg_22045865803776 : sqfInt (-22045865803776 : ℤ) = -69 := by
  rw [show (-22045865803776 : ℤ) = -(22045865803776 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtyeight_22045865803776]
theorem sqfInt112_hundredthirtyeight_81460821829501379936256 : sqfInt (81460821829501379936256 : ℤ) = 69 := by
  rw [show (81460821829501379936256 : ℤ) = (69 : ℤ) * (34359738368 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtyeight_base_69]
theorem sqfInt112_hundredthirtyeight_neg_81460821829501379936256 : sqfInt (-81460821829501379936256 : ℤ) = -69 := by
  rw [show (-81460821829501379936256 : ℤ) = -(81460821829501379936256 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtyeight_81460821829501379936256]
theorem sqfInt112_hundredthirtyeight_16489936650983507421165319458396134474220067356672 : sqfInt (16489936650983507421165319458396134474220067356672 : ℤ) = 138 := by
  rw [show (16489936650983507421165319458396134474220067356672 : ℤ) = (138 : ℤ) * (345676575099245416998912 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtyeight_base_138]
theorem sqfInt112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672 : sqfInt (-16489936650983507421165319458396134474220067356672 : ℤ) = -138 := by
  rw [show (-16489936650983507421165319458396134474220067356672 : ℤ) = -(16489936650983507421165319458396134474220067356672 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtyeight_16489936650983507421165319458396134474220067356672]
theorem sqfInt112_hundredthirtyeight_32979873301967014842330638916792268948440134713344 : sqfInt (32979873301967014842330638916792268948440134713344 : ℤ) = 69 := by
  rw [show (32979873301967014842330638916792268948440134713344 : ℤ) = (69 : ℤ) * (691353150198490833997824 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtyeight_base_69]
theorem sqfInt112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344 : sqfInt (-32979873301967014842330638916792268948440134713344 : ℤ) = -69 := by
  rw [show (-32979873301967014842330638916792268948440134713344 : ℤ) = -(32979873301967014842330638916792268948440134713344 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtyeight_32979873301967014842330638916792268948440134713344]
theorem sqfInt112_hundredthirtyeight_131919493207868059369322555667169075793760538853376 : sqfInt (131919493207868059369322555667169075793760538853376 : ℤ) = 69 := by
  rw [show (131919493207868059369322555667169075793760538853376 : ℤ) = (69 : ℤ) * (1382706300396981667995648 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtyeight_base_69]
theorem sqfInt112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376 : sqfInt (-131919493207868059369322555667169075793760538853376 : ℤ) = -69 := by
  rw [show (-131919493207868059369322555667169075793760538853376 : ℤ) = -(131919493207868059369322555667169075793760538853376 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtyeight_131919493207868059369322555667169075793760538853376]
theorem sqfInt112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448 : sqfInt (4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448 : ℤ) = 138 := by
  rw [show (4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448 : ℤ) = (138 : ℤ) * (5700184825115499866048010742219107457800329329634991698673048938939940864 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtyeight_base_138]
theorem sqfInt112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448 : sqfInt (-4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448 : ℤ) = -138 := by
  rw [show (-4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448 : ℤ) = -(4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448]
theorem sqfInt112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896 : sqfInt (8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896 : ℤ) = 69 := by
  rw [show (8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896 : ℤ) = (69 : ℤ) * (11400369650230999732096021484438214915600658659269983397346097877879881728 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredthirtyeight_base_69]
theorem sqfInt112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896 : sqfInt (-8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896 : ℤ) = -69 := by
  rw [show (-8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896 : ℤ) = -(8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896]

theorem disc112_hundredthirtyeight_138 : (quadDisc (sqfInt (138 : ℤ))).natAbs = 552 := by
  rw [sqfInt112_hundredthirtyeight_138]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_276 : (quadDisc (sqfInt (276 : ℤ))).natAbs = 69 := by
  rw [sqfInt112_hundredthirtyeight_276]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_1104 : (quadDisc (sqfInt (1104 : ℤ))).natAbs = 69 := by
  rw [sqfInt112_hundredthirtyeight_1104]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_2628072 : (quadDisc (sqfInt (2628072 : ℤ))).natAbs = 552 := by
  rw [sqfInt112_hundredthirtyeight_2628072]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_5256144 : (quadDisc (sqfInt (5256144 : ℤ))).natAbs = 69 := by
  rw [sqfInt112_hundredthirtyeight_5256144]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_1157627904 : (quadDisc (sqfInt (1157627904 : ℤ))).natAbs = 69 := by
  rw [sqfInt112_hundredthirtyeight_1157627904]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_22045865803776 : (quadDisc (sqfInt (22045865803776 : ℤ))).natAbs = 69 := by
  rw [sqfInt112_hundredthirtyeight_22045865803776]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_81460821829501379936256 : (quadDisc (sqfInt (81460821829501379936256 : ℤ))).natAbs = 69 := by
  rw [sqfInt112_hundredthirtyeight_81460821829501379936256]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672 : (quadDisc (sqfInt (16489936650983507421165319458396134474220067356672 : ℤ))).natAbs = 552 := by
  rw [sqfInt112_hundredthirtyeight_16489936650983507421165319458396134474220067356672]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344 : (quadDisc (sqfInt (32979873301967014842330638916792268948440134713344 : ℤ))).natAbs = 69 := by
  rw [sqfInt112_hundredthirtyeight_32979873301967014842330638916792268948440134713344]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376 : (quadDisc (sqfInt (131919493207868059369322555667169075793760538853376 : ℤ))).natAbs = 69 := by
  rw [sqfInt112_hundredthirtyeight_131919493207868059369322555667169075793760538853376]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448 : (quadDisc (sqfInt (4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448 : ℤ))).natAbs = 552 := by
  rw [sqfInt112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896 : (quadDisc (sqfInt (8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896 : ℤ))).natAbs = 69 := by
  rw [sqfInt112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_neg_138 : (quadDisc (sqfInt (-138 : ℤ))).natAbs = 552 := by
  rw [sqfInt112_hundredthirtyeight_neg_138]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_neg_276 : (quadDisc (sqfInt (-276 : ℤ))).natAbs = 276 := by
  rw [sqfInt112_hundredthirtyeight_neg_276]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_neg_1104 : (quadDisc (sqfInt (-1104 : ℤ))).natAbs = 276 := by
  rw [sqfInt112_hundredthirtyeight_neg_1104]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_neg_2628072 : (quadDisc (sqfInt (-2628072 : ℤ))).natAbs = 552 := by
  rw [sqfInt112_hundredthirtyeight_neg_2628072]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_neg_5256144 : (quadDisc (sqfInt (-5256144 : ℤ))).natAbs = 276 := by
  rw [sqfInt112_hundredthirtyeight_neg_5256144]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_neg_1157627904 : (quadDisc (sqfInt (-1157627904 : ℤ))).natAbs = 276 := by
  rw [sqfInt112_hundredthirtyeight_neg_1157627904]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_neg_22045865803776 : (quadDisc (sqfInt (-22045865803776 : ℤ))).natAbs = 276 := by
  rw [sqfInt112_hundredthirtyeight_neg_22045865803776]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_neg_81460821829501379936256 : (quadDisc (sqfInt (-81460821829501379936256 : ℤ))).natAbs = 276 := by
  rw [sqfInt112_hundredthirtyeight_neg_81460821829501379936256]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672 : (quadDisc (sqfInt (-16489936650983507421165319458396134474220067356672 : ℤ))).natAbs = 552 := by
  rw [sqfInt112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344 : (quadDisc (sqfInt (-32979873301967014842330638916792268948440134713344 : ℤ))).natAbs = 276 := by
  rw [sqfInt112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376 : (quadDisc (sqfInt (-131919493207868059369322555667169075793760538853376 : ℤ))).natAbs = 276 := by
  rw [sqfInt112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448 : (quadDisc (sqfInt (-4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448 : ℤ))).natAbs = 552 := by
  rw [sqfInt112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448]; norm_num [quadDisc]
theorem disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896 : (quadDisc (sqfInt (-8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896 : ℤ))).natAbs = 276 := by
  rw [sqfInt112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896]; norm_num [quadDisc]

theorem not_quarticArith112_hundredthirtyeight (l : ℕ) : ¬ quarticArith l (138 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt112_hundredthirtyeight_self] at h <;> norm_num at h
theorem not_quarticArith112_hundredthirtyeight_four (l : ℕ) : ¬ quarticArith l (552 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt112_hundredthirtyeight_four] at h <;> norm_num at h

theorem factorization112_hundredthirtyeight_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization112_hundredthirtyeight_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]
theorem factorization112_hundredthirtyeight_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]
theorem factorization112_hundredthirtyeight_23 : (23 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization112_hundredthirtyeight_46 : (46 : ℕ).factorization 2 = 1 := by
  rw [show (46 : ℕ) = 2 * 23 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 23) by norm_num)]
theorem factorization112_hundredthirtyeight_69 : (69 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization112_hundredthirtyeight_92 : (92 : ℕ).factorization 2 = 2 := by
  rw [show (92 : ℕ) = 2 ^ 2 * 23 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 23) by norm_num)]
theorem factorization112_hundredthirtyeight_138 : (138 : ℕ).factorization 2 = 1 := by
  rw [show (138 : ℕ) = 2 * 69 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 69) by norm_num)]
theorem factorization112_hundredthirtyeight_276 : (276 : ℕ).factorization 2 = 2 := by
  rw [show (276 : ℕ) = 2 ^ 2 * 69 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 69) by norm_num)]

theorem multiplicity112_hundredthirtyeight_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization112_hundredthirtyeight_6
theorem multiplicity112_hundredthirtyeight_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization112_hundredthirtyeight_12
theorem multiplicity112_hundredthirtyeight_46 : multiplicity 2 (46 : ℕ) = 1 := by
  rw [← Nat.factorization_def 46 Nat.prime_two]; exact factorization112_hundredthirtyeight_46
theorem multiplicity112_hundredthirtyeight_92 : multiplicity 2 (92 : ℕ) = 2 := by
  rw [← Nat.factorization_def 92 Nat.prime_two]; exact factorization112_hundredthirtyeight_92
theorem multiplicity112_hundredthirtyeight_138 : multiplicity 2 (138 : ℕ) = 1 := by
  rw [← Nat.factorization_def 138 Nat.prime_two]; exact factorization112_hundredthirtyeight_138
theorem multiplicity112_hundredthirtyeight_276 : multiplicity 2 (276 : ℕ) = 2 := by
  rw [← Nat.factorization_def 276 Nat.prime_two]; exact factorization112_hundredthirtyeight_276

theorem oddPart112_hundredthirtyeight_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization112_hundredthirtyeight_3]; norm_num
theorem oddPart112_hundredthirtyeight_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization112_hundredthirtyeight_6]; norm_num
theorem oddPart112_hundredthirtyeight_23 : oddPartN 23 = 23 := by
  unfold oddPartN; rw [factorization112_hundredthirtyeight_23]; norm_num
theorem oddPart112_hundredthirtyeight_46 : oddPartN 46 = 23 := by
  unfold oddPartN; rw [factorization112_hundredthirtyeight_46]; norm_num
theorem oddPart112_hundredthirtyeight_69 : oddPartN 69 = 69 := by
  unfold oddPartN; rw [factorization112_hundredthirtyeight_69]; norm_num
theorem oddPart112_hundredthirtyeight_138 : oddPartN 138 = 69 := by
  unfold oddPartN; rw [factorization112_hundredthirtyeight_138]; norm_num
theorem totient112_hundredthirtyeight_6 : (6 : ℕ).totient = 2 := by decide
theorem totient112_hundredthirtyeight_12 : (12 : ℕ).totient = 4 := by decide
theorem totient112_hundredthirtyeight_46 : (46 : ℕ).totient = 22 := by decide
theorem totient112_hundredthirtyeight_92 : (92 : ℕ).totient = 44 := by decide
theorem totient112_hundredthirtyeight_138 : (138 : ℕ).totient = 44 := by decide
set_option maxRecDepth 8192 in
theorem totient112_hundredthirtyeight_276 : (276 : ℕ).totient = 88 := by decide

theorem d2arith_hundredthirtyeight_1_1 : d2arith 1 1 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_1_2 : d2arith 1 2 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_1_3 : d2arith 1 3 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_1_6 : d2arith 1 6 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_1_23 : d2arith 1 23 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_1_46 : d2arith 1 46 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_1_69 : d2arith 1 69 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_1_138 : d2arith 1 138 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_2_1 : d2arith 2 1 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_2_2 : d2arith 2 2 (138) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_2_3 : d2arith 2 3 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_2_6 : d2arith 2 6 (138) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_2_23 : d2arith 2 23 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_2_46 : d2arith 2 46 (138) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_2_69 : d2arith 2 69 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_2_138 : d2arith 2 138 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_3_1 : d2arith 3 1 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_3_2 : d2arith 3 2 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_3_3 : d2arith 3 3 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_3_6 : d2arith 3 6 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_3_23 : d2arith 3 23 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_3_46 : d2arith 3 46 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_3_69 : d2arith 3 69 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_3_138 : d2arith 3 138 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_6_1 : d2arith 6 1 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_6_2 : d2arith 6 2 (138) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_6_3 : d2arith 6 3 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_6_6 : d2arith 6 6 (138) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_6_23 : d2arith 6 23 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_6_46 : d2arith 6 46 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_6_69 : d2arith 6 69 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_6_138 : d2arith 6 138 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_23_1 : d2arith 23 1 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_23_2 : d2arith 23 2 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_23_3 : d2arith 23 3 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_23_6 : d2arith 23 6 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_23_23 : d2arith 23 23 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_23_46 : d2arith 23 46 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_23_69 : d2arith 23 69 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_23_138 : d2arith 23 138 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_46_1 : d2arith 46 1 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_46_2 : d2arith 46 2 (138) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_46_3 : d2arith 46 3 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_46_6 : d2arith 46 6 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_46_23 : d2arith 46 23 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_46_46 : d2arith 46 46 (138) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_46_69 : d2arith 46 69 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_46_138 : d2arith 46 138 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_69_1 : d2arith 69 1 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_69_2 : d2arith 69 2 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_69_3 : d2arith 69 3 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_69_6 : d2arith 69 6 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_69_23 : d2arith 69 23 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_69_46 : d2arith 69 46 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_69_69 : d2arith 69 69 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_69_138 : d2arith 69 138 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_138_1 : d2arith 138 1 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_138_2 : d2arith 138 2 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_138_3 : d2arith 138 3 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_138_6 : d2arith 138 6 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_138_23 : d2arith 138 23 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_138_46 : d2arith 138 46 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_138_69 : d2arith 138 69 (138) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredthirtyeight_138_138 : d2arith 138 138 (138) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredthirtyeight_138, disc112_hundredthirtyeight_276, disc112_hundredthirtyeight_1104, disc112_hundredthirtyeight_2628072, disc112_hundredthirtyeight_5256144, disc112_hundredthirtyeight_1157627904, disc112_hundredthirtyeight_22045865803776, disc112_hundredthirtyeight_81460821829501379936256, disc112_hundredthirtyeight_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, disc112_hundredthirtyeight_neg_138, disc112_hundredthirtyeight_neg_276, disc112_hundredthirtyeight_neg_1104, disc112_hundredthirtyeight_neg_2628072, disc112_hundredthirtyeight_neg_5256144, disc112_hundredthirtyeight_neg_1157627904, disc112_hundredthirtyeight_neg_22045865803776, disc112_hundredthirtyeight_neg_81460821829501379936256, disc112_hundredthirtyeight_neg_16489936650983507421165319458396134474220067356672, disc112_hundredthirtyeight_neg_32979873301967014842330638916792268948440134713344, disc112_hundredthirtyeight_neg_131919493207868059369322555667169075793760538853376, disc112_hundredthirtyeight_neg_4483910771585829007363088331198559673648532686078565443788802033346431984911738385797828457417630701258107419772899861209990265748170129470755176448, disc112_hundredthirtyeight_neg_8967821543171658014726176662397119347297065372157130887577604066692863969823476771595656914835261402516214839545799722419980531496340258941510352896, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredthirtyeight_6, multiplicity112_hundredthirtyeight_12, multiplicity112_hundredthirtyeight_46, multiplicity112_hundredthirtyeight_92, multiplicity112_hundredthirtyeight_138, multiplicity112_hundredthirtyeight_276, not_quarticArith112_hundredthirtyeight, not_quarticArith112_hundredthirtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredthirtyeight_1_1 : arithC (138) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_1_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_1_2 : arithC (138) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_1_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_1_3 : arithC (138) 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_1_3, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_1_6 : arithC (138) 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_1_6, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_1_23 : arithC (138) 1 23 = 1 / 1012 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_1_23, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_1_46 : arithC (138) 1 46 = 1 / 4048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_1_46, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_1_69 : arithC (138) 1 69 = 1 / 6072 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_1_69, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_1_138 : arithC (138) 1 138 = 1 / 24288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_1_138, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_2_1 : arithC (138) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_2_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_2_2 : arithC (138) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_2_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_2_3 : arithC (138) 2 3 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_2_3, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_2_6 : arithC (138) 2 6 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_2_6, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_2_23 : arithC (138) 2 23 = 1 / 4048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_2_23, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_2_46 : arithC (138) 2 46 = 1 / 8096 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_2_46, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_2_69 : arithC (138) 2 69 = 1 / 12144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_2_69, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_2_138 : arithC (138) 2 138 = 1 / 24288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_2_138, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_3_1 : arithC (138) 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_3_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_3_2 : arithC (138) 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_3_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_3_3 : arithC (138) 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_3_3, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_3_6 : arithC (138) 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_3_6, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_3_23 : arithC (138) 3 23 = 1 / 6072 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_3_23, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_3_46 : arithC (138) 3 46 = 1 / 24288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_3_46, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_3_69 : arithC (138) 3 69 = 1 / 18216 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_3_69, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_3_138 : arithC (138) 3 138 = 1 / 72864 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_3_138, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_6_1 : arithC (138) 6 1 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_6_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_6_2 : arithC (138) 6 2 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_6_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_6_3 : arithC (138) 6 3 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_6_3, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_6_6 : arithC (138) 6 6 = 1 / 288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_6_6, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_6_23 : arithC (138) 6 23 = 1 / 12144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_6_23, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_6_46 : arithC (138) 6 46 = 1 / 24288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_6_46, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_6_69 : arithC (138) 6 69 = 1 / 36432 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_6_69, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_6_138 : arithC (138) 6 138 = 1 / 72864 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_6_138, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_23_1 : arithC (138) 23 1 = 1 / 1012 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_23_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_23_2 : arithC (138) 23 2 = 1 / 4048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_23_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_23_3 : arithC (138) 23 3 = 1 / 6072 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_23_3, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_23_6 : arithC (138) 23 6 = 1 / 24288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_23_6, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_23_23 : arithC (138) 23 23 = 1 / 23276 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_23_23, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_23_46 : arithC (138) 23 46 = 1 / 93104 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_23_46, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_23_69 : arithC (138) 23 69 = 1 / 139656 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_23_69, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_23_138 : arithC (138) 23 138 = 1 / 558624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_23_138, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_46_1 : arithC (138) 46 1 = 1 / 4048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_46_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_46_2 : arithC (138) 46 2 = 1 / 8096 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_46_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_46_3 : arithC (138) 46 3 = 1 / 12144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_46_3, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_46_6 : arithC (138) 46 6 = 1 / 24288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_46_6, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_46_23 : arithC (138) 46 23 = 1 / 93104 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_46_23, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_46_46 : arithC (138) 46 46 = 1 / 186208 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_46_46, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_46_69 : arithC (138) 46 69 = 1 / 279312 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_46_69, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_46_138 : arithC (138) 46 138 = 1 / 558624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_46_138, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_69_1 : arithC (138) 69 1 = 1 / 6072 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_69_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_69_2 : arithC (138) 69 2 = 1 / 24288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_69_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_69_3 : arithC (138) 69 3 = 1 / 18216 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_69_3, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_69_6 : arithC (138) 69 6 = 1 / 72864 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_69_6, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_69_23 : arithC (138) 69 23 = 1 / 139656 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_69_23, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_69_46 : arithC (138) 69 46 = 1 / 558624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_69_46, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_69_69 : arithC (138) 69 69 = 1 / 418968 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_69_69, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_69_138 : arithC (138) 69 138 = 1 / 1675872 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_69_138, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_138_1 : arithC (138) 138 1 = 1 / 12144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_138_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_138_2 : arithC (138) 138 2 = 1 / 24288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_138_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_138_3 : arithC (138) 138 3 = 1 / 36432 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_138_3, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_138_6 : arithC (138) 138 6 = 1 / 72864 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_138_6, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_138_23 : arithC (138) 138 23 = 1 / 279312 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_138_23, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_138_46 : arithC (138) 138 46 = 1 / 558624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_138_46, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_138_69 : arithC (138) 138 69 = 1 / 837936 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_138_69, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]
theorem arithC_hundredthirtyeight_138_138 : arithC (138) 138 138 = 1 / 1675872 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredthirtyeight_138_138, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredthirtyeight_3, oddPart112_hundredthirtyeight_6, oddPart112_hundredthirtyeight_23, oddPart112_hundredthirtyeight_46, oddPart112_hundredthirtyeight_69, oddPart112_hundredthirtyeight_138, totient_two_val, totient_four_val, totient112_hundredthirtyeight_6, totient112_hundredthirtyeight_12, totient112_hundredthirtyeight_46, totient112_hundredthirtyeight_92, totient112_hundredthirtyeight_138, totient112_hundredthirtyeight_276]

/-- The base alternating sum over `{2, 3, 23}` at `k = 138`: exact value `94165 / 418968`. -/
theorem deltaSumOver_hundredthirtyeight_2_3_23 : deltaSumOver (138) {2, 3, 23} = 94165 / 418968 := by
  have hpow : ({2, 3, 23} : Finset ℕ).powerset = {∅, {2}, {3}, {23}, {2, 3}, {2, 23}, {3, 23}, {2, 3, 23}} := by decide
  unfold deltaSumOver
  rw [hpow]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  norm_num [arithC_hundredthirtyeight_1_1, arithC_hundredthirtyeight_1_2, arithC_hundredthirtyeight_1_3, arithC_hundredthirtyeight_1_6, arithC_hundredthirtyeight_1_23, arithC_hundredthirtyeight_1_46, arithC_hundredthirtyeight_1_69, arithC_hundredthirtyeight_1_138, arithC_hundredthirtyeight_2_1, arithC_hundredthirtyeight_2_2, arithC_hundredthirtyeight_2_3, arithC_hundredthirtyeight_2_6, arithC_hundredthirtyeight_2_23, arithC_hundredthirtyeight_2_46, arithC_hundredthirtyeight_2_69, arithC_hundredthirtyeight_2_138, arithC_hundredthirtyeight_3_1, arithC_hundredthirtyeight_3_2, arithC_hundredthirtyeight_3_3, arithC_hundredthirtyeight_3_6, arithC_hundredthirtyeight_3_23, arithC_hundredthirtyeight_3_46, arithC_hundredthirtyeight_3_69, arithC_hundredthirtyeight_3_138, arithC_hundredthirtyeight_6_1, arithC_hundredthirtyeight_6_2, arithC_hundredthirtyeight_6_3, arithC_hundredthirtyeight_6_6, arithC_hundredthirtyeight_6_23, arithC_hundredthirtyeight_6_46, arithC_hundredthirtyeight_6_69, arithC_hundredthirtyeight_6_138, arithC_hundredthirtyeight_23_1, arithC_hundredthirtyeight_23_2, arithC_hundredthirtyeight_23_3, arithC_hundredthirtyeight_23_6, arithC_hundredthirtyeight_23_23, arithC_hundredthirtyeight_23_46, arithC_hundredthirtyeight_23_69, arithC_hundredthirtyeight_23_138, arithC_hundredthirtyeight_46_1, arithC_hundredthirtyeight_46_2, arithC_hundredthirtyeight_46_3, arithC_hundredthirtyeight_46_6, arithC_hundredthirtyeight_46_23, arithC_hundredthirtyeight_46_46, arithC_hundredthirtyeight_46_69, arithC_hundredthirtyeight_46_138, arithC_hundredthirtyeight_69_1, arithC_hundredthirtyeight_69_2, arithC_hundredthirtyeight_69_3, arithC_hundredthirtyeight_69_6, arithC_hundredthirtyeight_69_23, arithC_hundredthirtyeight_69_46, arithC_hundredthirtyeight_69_69, arithC_hundredthirtyeight_69_138, arithC_hundredthirtyeight_138_1, arithC_hundredthirtyeight_138_2, arithC_hundredthirtyeight_138_3, arithC_hundredthirtyeight_138_6, arithC_hundredthirtyeight_138_23, arithC_hundredthirtyeight_138_46, arithC_hundredthirtyeight_138_69, arithC_hundredthirtyeight_138_138]

theorem primeSetUpTo_hundredthirtyeight_eq : primeSetUpTo 138 = insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))))))))))))))))))))))) := by decide

/-- The base sum at `k = 138`, `yB = 138`: exact value `3586791517057049561575425318213542037879316361801690855137713916909627598113617405772975840821003018734272545682213 / 19432582095878003980053182265140521063474680452641651927617849434793979468545722349990377703845593243189248000000000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredthirtyeight_primeSetUpTo_138 :
    deltaSumOver (138) (primeSetUpTo 138) = 3586791517057049561575425318213542037879316361801690855137713916909627598113617405772975840821003018734272545682213 / 19432582095878003980053182265140521063474680452641651927617849434793979468545722349990377703845593243189248000000000 := by
  have hP112_hundredthirtyeight_5 : ∀ q' ∈ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_5 : (5 : ℕ) ∉ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_5 : D2InvAtPrime (138 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_7 : ∀ q' ∈ (insert 11 (insert 13 (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_7 : (7 : ℕ) ∉ (insert 11 (insert 13 (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_7 : D2InvAtPrime (138 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_11 : ∀ q' ∈ (insert 13 (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_11 : (11 : ℕ) ∉ (insert 13 (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_11 : D2InvAtPrime (138 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_13 : ∀ q' ∈ (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_13 : (13 : ℕ) ∉ (insert 17 (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_13 : D2InvAtPrime (138 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_17 : ∀ q' ∈ (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_17 : (17 : ℕ) ∉ (insert 19 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_17 : D2InvAtPrime (138 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_19 : ∀ q' ∈ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_19 : (19 : ℕ) ∉ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_19 : D2InvAtPrime (138 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_29 : ∀ q' ∈ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_29 : (29 : ℕ) ∉ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_29 : D2InvAtPrime (138 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_31 : ∀ q' ∈ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_31 : (31 : ℕ) ∉ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_31 : D2InvAtPrime (138 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_37 : ∀ q' ∈ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_37 : (37 : ℕ) ∉ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_37 : D2InvAtPrime (138 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_41 : ∀ q' ∈ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_41 : (41 : ℕ) ∉ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_41 : D2InvAtPrime (138 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_43 : ∀ q' ∈ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_43 : (43 : ℕ) ∉ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_43 : D2InvAtPrime (138 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_47 : ∀ q' ∈ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_47 : (47 : ℕ) ∉ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_47 : D2InvAtPrime (138 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_53 : ∀ q' ∈ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_53 : (53 : ℕ) ∉ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_53 : D2InvAtPrime (138 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_59 : ∀ q' ∈ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_59 : (59 : ℕ) ∉ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_59 : D2InvAtPrime (138 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_61 : ∀ q' ∈ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_61 : (61 : ℕ) ∉ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_61 : D2InvAtPrime (138 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_67 : ∀ q' ∈ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_67 : (67 : ℕ) ∉ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_67 : D2InvAtPrime (138 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_71 : ∀ q' ∈ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_71 : (71 : ℕ) ∉ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_71 : D2InvAtPrime (138 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_73 : ∀ q' ∈ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_73 : (73 : ℕ) ∉ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_73 : D2InvAtPrime (138 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_79 : ∀ q' ∈ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_79 : (79 : ℕ) ∉ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_79 : D2InvAtPrime (138 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_83 : ∀ q' ∈ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_83 : (83 : ℕ) ∉ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_83 : D2InvAtPrime (138 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_89 : ∀ q' ∈ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_89 : (89 : ℕ) ∉ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_89 : D2InvAtPrime (138 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_97 : ∀ q' ∈ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_97 : (97 : ℕ) ∉ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_97 : D2InvAtPrime (138 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_101 : ∀ q' ∈ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_101 : (101 : ℕ) ∉ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_101 : D2InvAtPrime (138 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_103 : ∀ q' ∈ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_103 : (103 : ℕ) ∉ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_103 : D2InvAtPrime (138 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_107 : ∀ q' ∈ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_107 : (107 : ℕ) ∉ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23}))))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_107 : D2InvAtPrime (138 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_109 : ∀ q' ∈ (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_109 : (109 : ℕ) ∉ (insert 113 (insert 127 (insert 131 (insert 137 ({2, 3, 23})))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_109 : D2InvAtPrime (138 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_113 : ∀ q' ∈ (insert 127 (insert 131 (insert 137 ({2, 3, 23}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_113 : (113 : ℕ) ∉ (insert 127 (insert 131 (insert 137 ({2, 3, 23}))) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_113 : D2InvAtPrime (138 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_127 : ∀ q' ∈ (insert 131 (insert 137 ({2, 3, 23})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_127 : (127 : ℕ) ∉ (insert 131 (insert 137 ({2, 3, 23})) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_127 : D2InvAtPrime (138 : ℤ) 127 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_131 : ∀ q' ∈ (insert 137 ({2, 3, 23}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_131 : (131 : ℕ) ∉ (insert 137 ({2, 3, 23}) : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_131 : D2InvAtPrime (138 : ℤ) 131 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredthirtyeight_137 : ∀ q' ∈ ({2, 3, 23} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm112_hundredthirtyeight_137 : (137 : ℕ) ∉ ({2, 3, 23} : Finset ℕ) := by decide
  have hD2112_hundredthirtyeight_137 : D2InvAtPrime (138 : ℤ) 137 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredthirtyeight_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm112_hundredthirtyeight_5 hP112_hundredthirtyeight_5 hD2112_hundredthirtyeight_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm112_hundredthirtyeight_7 hP112_hundredthirtyeight_7 hD2112_hundredthirtyeight_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm112_hundredthirtyeight_11 hP112_hundredthirtyeight_11 hD2112_hundredthirtyeight_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm112_hundredthirtyeight_13 hP112_hundredthirtyeight_13 hD2112_hundredthirtyeight_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm112_hundredthirtyeight_17 hP112_hundredthirtyeight_17 hD2112_hundredthirtyeight_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm112_hundredthirtyeight_19 hP112_hundredthirtyeight_19 hD2112_hundredthirtyeight_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm112_hundredthirtyeight_29 hP112_hundredthirtyeight_29 hD2112_hundredthirtyeight_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm112_hundredthirtyeight_31 hP112_hundredthirtyeight_31 hD2112_hundredthirtyeight_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm112_hundredthirtyeight_37 hP112_hundredthirtyeight_37 hD2112_hundredthirtyeight_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm112_hundredthirtyeight_41 hP112_hundredthirtyeight_41 hD2112_hundredthirtyeight_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm112_hundredthirtyeight_43 hP112_hundredthirtyeight_43 hD2112_hundredthirtyeight_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm112_hundredthirtyeight_47 hP112_hundredthirtyeight_47 hD2112_hundredthirtyeight_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm112_hundredthirtyeight_53 hP112_hundredthirtyeight_53 hD2112_hundredthirtyeight_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm112_hundredthirtyeight_59 hP112_hundredthirtyeight_59 hD2112_hundredthirtyeight_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm112_hundredthirtyeight_61 hP112_hundredthirtyeight_61 hD2112_hundredthirtyeight_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm112_hundredthirtyeight_67 hP112_hundredthirtyeight_67 hD2112_hundredthirtyeight_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm112_hundredthirtyeight_71 hP112_hundredthirtyeight_71 hD2112_hundredthirtyeight_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm112_hundredthirtyeight_73 hP112_hundredthirtyeight_73 hD2112_hundredthirtyeight_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm112_hundredthirtyeight_79 hP112_hundredthirtyeight_79 hD2112_hundredthirtyeight_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm112_hundredthirtyeight_83 hP112_hundredthirtyeight_83 hD2112_hundredthirtyeight_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm112_hundredthirtyeight_89 hP112_hundredthirtyeight_89 hD2112_hundredthirtyeight_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm112_hundredthirtyeight_97 hP112_hundredthirtyeight_97 hD2112_hundredthirtyeight_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm112_hundredthirtyeight_101 hP112_hundredthirtyeight_101 hD2112_hundredthirtyeight_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm112_hundredthirtyeight_103 hP112_hundredthirtyeight_103 hD2112_hundredthirtyeight_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm112_hundredthirtyeight_107 hP112_hundredthirtyeight_107 hD2112_hundredthirtyeight_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm112_hundredthirtyeight_109 hP112_hundredthirtyeight_109 hD2112_hundredthirtyeight_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm112_hundredthirtyeight_113 hP112_hundredthirtyeight_113 hD2112_hundredthirtyeight_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 127) (by norm_num) hnm112_hundredthirtyeight_127 hP112_hundredthirtyeight_127 hD2112_hundredthirtyeight_127, deltaSumOver_insert_prime (by norm_num : Nat.Prime 131) (by norm_num) hnm112_hundredthirtyeight_131 hP112_hundredthirtyeight_131 hD2112_hundredthirtyeight_131, deltaSumOver_insert_prime (by norm_num : Nat.Prime 137) (by norm_num) hnm112_hundredthirtyeight_137 hP112_hundredthirtyeight_137 hD2112_hundredthirtyeight_137, deltaSumOver_hundredthirtyeight_2_3_23]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 138`** (`yB = 138`, value `3586791517057049561575425318213542037879316361801690855137713916909627598113617405772975840821003018734272545682213 / 19432582095878003980053182265140521063474680452641651927617849434793979468545722349990377703845593243189248000000000` > 0). -/
theorem deltaBasePosFour_hundredthirtyeight : DeltaBasePosFour (138 : ℤ) := by
  refine ⟨138, by norm_num, ?_⟩
  rw [deltaSumOver_hundredthirtyeight_primeSetUpTo_138]
  norm_num

/-- `padicValRat 3 (138 : ℚ) = 1`, witness prime `3` for `HrAll`. -/
theorem padicValRat_3_hundredthirtyeight : padicValRat 3 (138 : ℚ) = 1 := by
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]
  have h23 : padicValRat 3 (23 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 23) by norm_num)]
  have hrval : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  rw [show (138 : ℚ) = 2 * (3 * 23) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), h2, h23, hrval]
  norm_num

/-- **`HrAll 138` discharged** (witness prime 3, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredthirtyeight : HrAll (138 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inl padicValRat_3_hundredthirtyeight⟩

/-- **Master-route corollary at `k = 138`: `(A 138).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 138`, `AbcConjecture`, and `HTADFour 138`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredthirtyeight_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (138 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (138 : ℤ)) :
    (A (138 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨69, by norm_num⟩ hrAll_hundredthirtyeight deltaBasePosFour_hundredthirtyeight hU habc hhtad
/-! ## k = 140 (witness prime 5, base primes {2, 5, 7}) -/

theorem squarefree112_hundredforty_nat_35 : Squarefree (35 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 35 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 6 := by
    by_contra h
    have hb : 6 ≤ x := by omega
    have hbb : 6 * 6 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx

theorem squarefree112_hundredforty_nat_70 : Squarefree (70 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 70 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 9 := by
    by_contra h
    have hb : 9 ≤ x := by omega
    have hbb : 9 * 9 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx

theorem sqfInt112_hundredforty_base_35 : sqfInt (35 : ℤ) = 35 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree112_hundredforty_nat_35)
theorem sqfInt112_hundredforty_base_70 : sqfInt (70 : ℤ) = 70 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree112_hundredforty_nat_70)
theorem sqfInt112_hundredforty_self : sqfInt (140 : ℤ) = 35 := by
  rw [show (140 : ℤ) = (35 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredforty_base_35]
theorem sqfInt112_hundredforty_four : sqfInt (560 : ℤ) = 35 := by
  rw [show (560 : ℤ) = (140 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt112_hundredforty_self]
theorem sqfInt112_hundredforty_140 : sqfInt (140 : ℤ) = 35 := by
  rw [show (140 : ℤ) = (35 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredforty_base_35]
theorem sqfInt112_hundredforty_neg_140 : sqfInt (-140 : ℤ) = -35 := by
  rw [show (-140 : ℤ) = -(140 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredforty_140]
theorem sqfInt112_hundredforty_280 : sqfInt (280 : ℤ) = 70 := by
  rw [show (280 : ℤ) = (70 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredforty_base_70]
theorem sqfInt112_hundredforty_neg_280 : sqfInt (-280 : ℤ) = -70 := by
  rw [show (-280 : ℤ) = -(280 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredforty_280]
theorem sqfInt112_hundredforty_4480 : sqfInt (4480 : ℤ) = 70 := by
  rw [show (4480 : ℤ) = (70 : ℤ) * (8 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredforty_base_70]
theorem sqfInt112_hundredforty_neg_4480 : sqfInt (-4480 : ℤ) = -70 := by
  rw [show (-4480 : ℤ) = -(4480 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredforty_4480]
theorem sqfInt112_hundredforty_17920 : sqfInt (17920 : ℤ) = 70 := by
  rw [show (17920 : ℤ) = (70 : ℤ) * (16 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredforty_base_70]
theorem sqfInt112_hundredforty_neg_17920 : sqfInt (-17920 : ℤ) = -70 := by
  rw [show (-17920 : ℤ) = -(17920 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredforty_17920]
theorem sqfInt112_hundredforty_53782400000 : sqfInt (53782400000 : ℤ) = 35 := by
  rw [show (53782400000 : ℤ) = (35 : ℤ) * (39200 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredforty_base_35]
theorem sqfInt112_hundredforty_neg_53782400000 : sqfInt (-53782400000 : ℤ) = -35 := by
  rw [show (-53782400000 : ℤ) = -(53782400000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredforty_53782400000]
theorem sqfInt112_hundredforty_107564800000 : sqfInt (107564800000 : ℤ) = 70 := by
  rw [show (107564800000 : ℤ) = (70 : ℤ) * (39200 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredforty_base_70]
theorem sqfInt112_hundredforty_neg_107564800000 : sqfInt (-107564800000 : ℤ) = -70 := by
  rw [show (-107564800000 : ℤ) = -(107564800000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredforty_107564800000]
theorem sqfInt112_hundredforty_4810363371520 : sqfInt (4810363371520 : ℤ) = 70 := by
  rw [show (4810363371520 : ℤ) = (70 : ℤ) * (262144 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredforty_base_70]
theorem sqfInt112_hundredforty_neg_4810363371520 : sqfInt (-4810363371520 : ℤ) = -70 := by
  rw [show (-4810363371520 : ℤ) = -(4810363371520 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredforty_4810363371520]
theorem sqfInt112_hundredforty_6884147200000 : sqfInt (6884147200000 : ℤ) = 70 := by
  rw [show (6884147200000 : ℤ) = (70 : ℤ) * (313600 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredforty_base_70]
theorem sqfInt112_hundredforty_neg_6884147200000 : sqfInt (-6884147200000 : ℤ) = -70 := by
  rw [show (-6884147200000 : ℤ) = -(6884147200000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredforty_6884147200000]
theorem sqfInt112_hundredforty_1054135040000000 : sqfInt (1054135040000000 : ℤ) = 35 := by
  rw [show (1054135040000000 : ℤ) = (35 : ℤ) * (5488000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredforty_base_35]
theorem sqfInt112_hundredforty_neg_1054135040000000 : sqfInt (-1054135040000000 : ℤ) = -35 := by
  rw [show (-1054135040000000 : ℤ) = -(1054135040000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredforty_1054135040000000]
theorem sqfInt112_hundredforty_2108270080000000 : sqfInt (2108270080000000 : ℤ) = 70 := by
  rw [show (2108270080000000 : ℤ) = (70 : ℤ) * (5488000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredforty_base_70]
theorem sqfInt112_hundredforty_neg_2108270080000000 : sqfInt (-2108270080000000 : ℤ) = -70 := by
  rw [show (-2108270080000000 : ℤ) = -(2108270080000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredforty_2108270080000000]
theorem sqfInt112_hundredforty_33732321280000000 : sqfInt (33732321280000000 : ℤ) = 70 := by
  rw [show (33732321280000000 : ℤ) = (70 : ℤ) * (21952000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredforty_base_70]
theorem sqfInt112_hundredforty_neg_33732321280000000 : sqfInt (-33732321280000000 : ℤ) = -70 := by
  rw [show (-33732321280000000 : ℤ) = -(33732321280000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredforty_33732321280000000]
theorem sqfInt112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000 : sqfInt (1301611115515614704821001641462356928102400000000000000000000000000000000000 : ℤ) = 35 := by
  rw [show (1301611115515614704821001641462356928102400000000000000000000000000000000000 : ℤ) = (35 : ℤ) * (6098269345866239180800000000000000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredforty_base_35]
theorem sqfInt112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000 : sqfInt (-1301611115515614704821001641462356928102400000000000000000000000000000000000 : ℤ) = -35 := by
  rw [show (-1301611115515614704821001641462356928102400000000000000000000000000000000000 : ℤ) = -(1301611115515614704821001641462356928102400000000000000000000000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000]
theorem sqfInt112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000 : sqfInt (2603222231031229409642003282924713856204800000000000000000000000000000000000 : ℤ) = 70 := by
  rw [show (2603222231031229409642003282924713856204800000000000000000000000000000000000 : ℤ) = (70 : ℤ) * (6098269345866239180800000000000000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredforty_base_70]
theorem sqfInt112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000 : sqfInt (-2603222231031229409642003282924713856204800000000000000000000000000000000000 : ℤ) = -70 := by
  rw [show (-2603222231031229409642003282924713856204800000000000000000000000000000000000 : ℤ) = -(2603222231031229409642003282924713856204800000000000000000000000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000]

theorem disc112_hundredforty_140 : (quadDisc (sqfInt (140 : ℤ))).natAbs = 140 := by
  rw [sqfInt112_hundredforty_140]; norm_num [quadDisc]
theorem disc112_hundredforty_280 : (quadDisc (sqfInt (280 : ℤ))).natAbs = 280 := by
  rw [sqfInt112_hundredforty_280]; norm_num [quadDisc]
theorem disc112_hundredforty_4480 : (quadDisc (sqfInt (4480 : ℤ))).natAbs = 280 := by
  rw [sqfInt112_hundredforty_4480]; norm_num [quadDisc]
theorem disc112_hundredforty_17920 : (quadDisc (sqfInt (17920 : ℤ))).natAbs = 280 := by
  rw [sqfInt112_hundredforty_17920]; norm_num [quadDisc]
theorem disc112_hundredforty_53782400000 : (quadDisc (sqfInt (53782400000 : ℤ))).natAbs = 140 := by
  rw [sqfInt112_hundredforty_53782400000]; norm_num [quadDisc]
theorem disc112_hundredforty_107564800000 : (quadDisc (sqfInt (107564800000 : ℤ))).natAbs = 280 := by
  rw [sqfInt112_hundredforty_107564800000]; norm_num [quadDisc]
theorem disc112_hundredforty_4810363371520 : (quadDisc (sqfInt (4810363371520 : ℤ))).natAbs = 280 := by
  rw [sqfInt112_hundredforty_4810363371520]; norm_num [quadDisc]
theorem disc112_hundredforty_6884147200000 : (quadDisc (sqfInt (6884147200000 : ℤ))).natAbs = 280 := by
  rw [sqfInt112_hundredforty_6884147200000]; norm_num [quadDisc]
theorem disc112_hundredforty_1054135040000000 : (quadDisc (sqfInt (1054135040000000 : ℤ))).natAbs = 140 := by
  rw [sqfInt112_hundredforty_1054135040000000]; norm_num [quadDisc]
theorem disc112_hundredforty_2108270080000000 : (quadDisc (sqfInt (2108270080000000 : ℤ))).natAbs = 280 := by
  rw [sqfInt112_hundredforty_2108270080000000]; norm_num [quadDisc]
theorem disc112_hundredforty_33732321280000000 : (quadDisc (sqfInt (33732321280000000 : ℤ))).natAbs = 280 := by
  rw [sqfInt112_hundredforty_33732321280000000]; norm_num [quadDisc]
theorem disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000 : (quadDisc (sqfInt (1301611115515614704821001641462356928102400000000000000000000000000000000000 : ℤ))).natAbs = 140 := by
  rw [sqfInt112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000]; norm_num [quadDisc]
theorem disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000 : (quadDisc (sqfInt (2603222231031229409642003282924713856204800000000000000000000000000000000000 : ℤ))).natAbs = 280 := by
  rw [sqfInt112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000]; norm_num [quadDisc]
theorem disc112_hundredforty_neg_140 : (quadDisc (sqfInt (-140 : ℤ))).natAbs = 35 := by
  rw [sqfInt112_hundredforty_neg_140]; norm_num [quadDisc]
theorem disc112_hundredforty_neg_280 : (quadDisc (sqfInt (-280 : ℤ))).natAbs = 280 := by
  rw [sqfInt112_hundredforty_neg_280]; norm_num [quadDisc]
theorem disc112_hundredforty_neg_4480 : (quadDisc (sqfInt (-4480 : ℤ))).natAbs = 280 := by
  rw [sqfInt112_hundredforty_neg_4480]; norm_num [quadDisc]
theorem disc112_hundredforty_neg_17920 : (quadDisc (sqfInt (-17920 : ℤ))).natAbs = 280 := by
  rw [sqfInt112_hundredforty_neg_17920]; norm_num [quadDisc]
theorem disc112_hundredforty_neg_53782400000 : (quadDisc (sqfInt (-53782400000 : ℤ))).natAbs = 35 := by
  rw [sqfInt112_hundredforty_neg_53782400000]; norm_num [quadDisc]
theorem disc112_hundredforty_neg_107564800000 : (quadDisc (sqfInt (-107564800000 : ℤ))).natAbs = 280 := by
  rw [sqfInt112_hundredforty_neg_107564800000]; norm_num [quadDisc]
theorem disc112_hundredforty_neg_4810363371520 : (quadDisc (sqfInt (-4810363371520 : ℤ))).natAbs = 280 := by
  rw [sqfInt112_hundredforty_neg_4810363371520]; norm_num [quadDisc]
theorem disc112_hundredforty_neg_6884147200000 : (quadDisc (sqfInt (-6884147200000 : ℤ))).natAbs = 280 := by
  rw [sqfInt112_hundredforty_neg_6884147200000]; norm_num [quadDisc]
theorem disc112_hundredforty_neg_1054135040000000 : (quadDisc (sqfInt (-1054135040000000 : ℤ))).natAbs = 35 := by
  rw [sqfInt112_hundredforty_neg_1054135040000000]; norm_num [quadDisc]
theorem disc112_hundredforty_neg_2108270080000000 : (quadDisc (sqfInt (-2108270080000000 : ℤ))).natAbs = 280 := by
  rw [sqfInt112_hundredforty_neg_2108270080000000]; norm_num [quadDisc]
theorem disc112_hundredforty_neg_33732321280000000 : (quadDisc (sqfInt (-33732321280000000 : ℤ))).natAbs = 280 := by
  rw [sqfInt112_hundredforty_neg_33732321280000000]; norm_num [quadDisc]
theorem disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000 : (quadDisc (sqfInt (-1301611115515614704821001641462356928102400000000000000000000000000000000000 : ℤ))).natAbs = 35 := by
  rw [sqfInt112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000]; norm_num [quadDisc]
theorem disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000 : (quadDisc (sqfInt (-2603222231031229409642003282924713856204800000000000000000000000000000000000 : ℤ))).natAbs = 280 := by
  rw [sqfInt112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000]; norm_num [quadDisc]

theorem not_quarticArith112_hundredforty (l : ℕ) : ¬ quarticArith l (140 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt112_hundredforty_self] at h <;> norm_num at h
theorem not_quarticArith112_hundredforty_four (l : ℕ) : ¬ quarticArith l (560 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt112_hundredforty_four] at h <;> norm_num at h

theorem factorization112_hundredforty_5 : (5 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization112_hundredforty_7 : (7 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization112_hundredforty_10 : (10 : ℕ).factorization 2 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]
theorem factorization112_hundredforty_14 : (14 : ℕ).factorization 2 = 1 := by
  rw [show (14 : ℕ) = 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]
theorem factorization112_hundredforty_20 : (20 : ℕ).factorization 2 = 2 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]
theorem factorization112_hundredforty_28 : (28 : ℕ).factorization 2 = 2 := by
  rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]
theorem factorization112_hundredforty_35 : (35 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization112_hundredforty_70 : (70 : ℕ).factorization 2 = 1 := by
  rw [show (70 : ℕ) = 2 * 35 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 35) by norm_num)]
theorem factorization112_hundredforty_140 : (140 : ℕ).factorization 2 = 2 := by
  rw [show (140 : ℕ) = 2 ^ 2 * 35 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 35) by norm_num)]
theorem factorization112_hundredforty_280 : (280 : ℕ).factorization 2 = 3 := by
  rw [show (280 : ℕ) = 2 ^ 3 * 35 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 35) by norm_num)]

theorem multiplicity112_hundredforty_10 : multiplicity 2 (10 : ℕ) = 1 := by
  rw [← Nat.factorization_def 10 Nat.prime_two]; exact factorization112_hundredforty_10
theorem multiplicity112_hundredforty_14 : multiplicity 2 (14 : ℕ) = 1 := by
  rw [← Nat.factorization_def 14 Nat.prime_two]; exact factorization112_hundredforty_14
theorem multiplicity112_hundredforty_20 : multiplicity 2 (20 : ℕ) = 2 := by
  rw [← Nat.factorization_def 20 Nat.prime_two]; exact factorization112_hundredforty_20
theorem multiplicity112_hundredforty_28 : multiplicity 2 (28 : ℕ) = 2 := by
  rw [← Nat.factorization_def 28 Nat.prime_two]; exact factorization112_hundredforty_28
theorem multiplicity112_hundredforty_70 : multiplicity 2 (70 : ℕ) = 1 := by
  rw [← Nat.factorization_def 70 Nat.prime_two]; exact factorization112_hundredforty_70
theorem multiplicity112_hundredforty_140 : multiplicity 2 (140 : ℕ) = 2 := by
  rw [← Nat.factorization_def 140 Nat.prime_two]; exact factorization112_hundredforty_140
theorem multiplicity112_hundredforty_280 : multiplicity 2 (280 : ℕ) = 3 := by
  rw [← Nat.factorization_def 280 Nat.prime_two]; exact factorization112_hundredforty_280

theorem oddPart112_hundredforty_5 : oddPartN 5 = 5 := by
  unfold oddPartN; rw [factorization112_hundredforty_5]; norm_num
theorem oddPart112_hundredforty_7 : oddPartN 7 = 7 := by
  unfold oddPartN; rw [factorization112_hundredforty_7]; norm_num
theorem oddPart112_hundredforty_10 : oddPartN 10 = 5 := by
  unfold oddPartN; rw [factorization112_hundredforty_10]; norm_num
theorem oddPart112_hundredforty_14 : oddPartN 14 = 7 := by
  unfold oddPartN; rw [factorization112_hundredforty_14]; norm_num
theorem oddPart112_hundredforty_35 : oddPartN 35 = 35 := by
  unfold oddPartN; rw [factorization112_hundredforty_35]; norm_num
theorem oddPart112_hundredforty_70 : oddPartN 70 = 35 := by
  unfold oddPartN; rw [factorization112_hundredforty_70]; norm_num
theorem totient112_hundredforty_10 : (10 : ℕ).totient = 4 := by decide
theorem totient112_hundredforty_14 : (14 : ℕ).totient = 6 := by decide
theorem totient112_hundredforty_20 : (20 : ℕ).totient = 8 := by decide
theorem totient112_hundredforty_28 : (28 : ℕ).totient = 12 := by decide
theorem totient112_hundredforty_70 : (70 : ℕ).totient = 24 := by decide
theorem totient112_hundredforty_140 : (140 : ℕ).totient = 48 := by decide

theorem d2arith_hundredforty_1_1 : d2arith 1 1 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_1_2 : d2arith 1 2 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_1_5 : d2arith 1 5 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_1_10 : d2arith 1 10 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_1_7 : d2arith 1 7 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_1_14 : d2arith 1 14 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_1_35 : d2arith 1 35 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_1_70 : d2arith 1 70 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_2_1 : d2arith 2 1 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_2_2 : d2arith 2 2 (140) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_2_5 : d2arith 2 5 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_2_10 : d2arith 2 10 (140) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_2_7 : d2arith 2 7 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_2_14 : d2arith 2 14 (140) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_2_35 : d2arith 2 35 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_2_70 : d2arith 2 70 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_5_1 : d2arith 5 1 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_5_2 : d2arith 5 2 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_5_5 : d2arith 5 5 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_5_10 : d2arith 5 10 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_5_7 : d2arith 5 7 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_5_14 : d2arith 5 14 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_5_35 : d2arith 5 35 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_5_70 : d2arith 5 70 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_10_1 : d2arith 10 1 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_10_2 : d2arith 10 2 (140) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_10_5 : d2arith 10 5 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_10_10 : d2arith 10 10 (140) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_10_7 : d2arith 10 7 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_10_14 : d2arith 10 14 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_10_35 : d2arith 10 35 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_10_70 : d2arith 10 70 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_7_1 : d2arith 7 1 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_7_2 : d2arith 7 2 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_7_5 : d2arith 7 5 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_7_10 : d2arith 7 10 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_7_7 : d2arith 7 7 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_7_14 : d2arith 7 14 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_7_35 : d2arith 7 35 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_7_70 : d2arith 7 70 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_14_1 : d2arith 14 1 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_14_2 : d2arith 14 2 (140) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_14_5 : d2arith 14 5 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_14_10 : d2arith 14 10 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_14_7 : d2arith 14 7 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_14_14 : d2arith 14 14 (140) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_14_35 : d2arith 14 35 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_14_70 : d2arith 14 70 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_35_1 : d2arith 35 1 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_35_2 : d2arith 35 2 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_35_5 : d2arith 35 5 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_35_10 : d2arith 35 10 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_35_7 : d2arith 35 7 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_35_14 : d2arith 35 14 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_35_35 : d2arith 35 35 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_35_70 : d2arith 35 70 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_70_1 : d2arith 70 1 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_70_2 : d2arith 70 2 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_70_5 : d2arith 70 5 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_70_10 : d2arith 70 10 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_70_7 : d2arith 70 7 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_70_14 : d2arith 70 14 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_70_35 : d2arith 70 35 (140) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredforty_70_70 : d2arith 70 70 (140) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredforty_140, disc112_hundredforty_280, disc112_hundredforty_4480, disc112_hundredforty_17920, disc112_hundredforty_53782400000, disc112_hundredforty_107564800000, disc112_hundredforty_4810363371520, disc112_hundredforty_6884147200000, disc112_hundredforty_1054135040000000, disc112_hundredforty_2108270080000000, disc112_hundredforty_33732321280000000, disc112_hundredforty_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_2603222231031229409642003282924713856204800000000000000000000000000000000000, disc112_hundredforty_neg_140, disc112_hundredforty_neg_280, disc112_hundredforty_neg_4480, disc112_hundredforty_neg_17920, disc112_hundredforty_neg_53782400000, disc112_hundredforty_neg_107564800000, disc112_hundredforty_neg_4810363371520, disc112_hundredforty_neg_6884147200000, disc112_hundredforty_neg_1054135040000000, disc112_hundredforty_neg_2108270080000000, disc112_hundredforty_neg_33732321280000000, disc112_hundredforty_neg_1301611115515614704821001641462356928102400000000000000000000000000000000000, disc112_hundredforty_neg_2603222231031229409642003282924713856204800000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredforty_10, multiplicity112_hundredforty_14, multiplicity112_hundredforty_20, multiplicity112_hundredforty_28, multiplicity112_hundredforty_70, multiplicity112_hundredforty_140, multiplicity112_hundredforty_280, not_quarticArith112_hundredforty, not_quarticArith112_hundredforty_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredforty_1_1 : arithC (140) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_1_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_1_2 : arithC (140) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_1_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_1_5 : arithC (140) 1 5 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_1_5, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_1_10 : arithC (140) 1 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_1_10, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_1_7 : arithC (140) 1 7 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_1_7, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_1_14 : arithC (140) 1 14 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_1_14, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_1_35 : arithC (140) 1 35 = 1 / 1680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_1_35, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_1_70 : arithC (140) 1 70 = 1 / 3360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_1_70, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_2_1 : arithC (140) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_2_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_2_2 : arithC (140) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_2_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_2_5 : arithC (140) 2 5 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_2_5, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_2_10 : arithC (140) 2 10 = 1 / 320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_2_10, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_2_7 : arithC (140) 2 7 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_2_7, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_2_14 : arithC (140) 2 14 = 1 / 672 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_2_14, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_2_35 : arithC (140) 2 35 = 1 / 3360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_2_35, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_2_70 : arithC (140) 2 70 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_2_70, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_5_1 : arithC (140) 5 1 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_5_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_5_2 : arithC (140) 5 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_5_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_5_5 : arithC (140) 5 5 = 1 / 200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_5_5, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_5_10 : arithC (140) 5 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_5_10, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_5_7 : arithC (140) 5 7 = 1 / 1680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_5_7, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_5_14 : arithC (140) 5 14 = 1 / 3360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_5_14, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_5_35 : arithC (140) 5 35 = 1 / 8400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_5_35, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_5_70 : arithC (140) 5 70 = 1 / 16800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_5_70, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_10_1 : arithC (140) 10 1 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_10_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_10_2 : arithC (140) 10 2 = 1 / 320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_10_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_10_5 : arithC (140) 10 5 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_10_5, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_10_10 : arithC (140) 10 10 = 1 / 1600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_10_10, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_10_7 : arithC (140) 10 7 = 1 / 3360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_10_7, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_10_14 : arithC (140) 10 14 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_10_14, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_10_35 : arithC (140) 10 35 = 1 / 16800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_10_35, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_10_70 : arithC (140) 10 70 = 1 / 33600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_10_70, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_7_1 : arithC (140) 7 1 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_7_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_7_2 : arithC (140) 7 2 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_7_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_7_5 : arithC (140) 7 5 = 1 / 1680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_7_5, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_7_10 : arithC (140) 7 10 = 1 / 3360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_7_10, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_7_7 : arithC (140) 7 7 = 1 / 588 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_7_7, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_7_14 : arithC (140) 7 14 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_7_14, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_7_35 : arithC (140) 7 35 = 1 / 11760 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_7_35, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_7_70 : arithC (140) 7 70 = 1 / 23520 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_7_70, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_14_1 : arithC (140) 14 1 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_14_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_14_2 : arithC (140) 14 2 = 1 / 672 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_14_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_14_5 : arithC (140) 14 5 = 1 / 3360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_14_5, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_14_10 : arithC (140) 14 10 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_14_10, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_14_7 : arithC (140) 14 7 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_14_7, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_14_14 : arithC (140) 14 14 = 1 / 4704 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_14_14, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_14_35 : arithC (140) 14 35 = 1 / 23520 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_14_35, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_14_70 : arithC (140) 14 70 = 1 / 47040 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_14_70, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_35_1 : arithC (140) 35 1 = 1 / 1680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_35_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_35_2 : arithC (140) 35 2 = 1 / 3360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_35_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_35_5 : arithC (140) 35 5 = 1 / 8400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_35_5, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_35_10 : arithC (140) 35 10 = 1 / 16800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_35_10, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_35_7 : arithC (140) 35 7 = 1 / 11760 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_35_7, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_35_14 : arithC (140) 35 14 = 1 / 23520 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_35_14, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_35_35 : arithC (140) 35 35 = 1 / 58800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_35_35, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_35_70 : arithC (140) 35 70 = 1 / 117600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_35_70, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_70_1 : arithC (140) 70 1 = 1 / 3360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_70_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_70_2 : arithC (140) 70 2 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_70_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_70_5 : arithC (140) 70 5 = 1 / 16800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_70_5, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_70_10 : arithC (140) 70 10 = 1 / 33600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_70_10, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_70_7 : arithC (140) 70 7 = 1 / 23520 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_70_7, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_70_14 : arithC (140) 70 14 = 1 / 47040 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_70_14, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_70_35 : arithC (140) 70 35 = 1 / 117600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_70_35, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]
theorem arithC_hundredforty_70_70 : arithC (140) 70 70 = 1 / 235200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredforty_70_70, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredforty_5, oddPart112_hundredforty_7, oddPart112_hundredforty_10, oddPart112_hundredforty_14, oddPart112_hundredforty_35, oddPart112_hundredforty_70, totient_two_val, totient_four_val, totient112_hundredforty_10, totient112_hundredforty_14, totient112_hundredforty_20, totient112_hundredforty_28, totient112_hundredforty_70, totient112_hundredforty_140]

/-- The base alternating sum over `{2, 5, 7}` at `k = 140`: exact value `7969 / 29400`. -/
theorem deltaSumOver_hundredforty_2_5_7 : deltaSumOver (140) {2, 5, 7} = 7969 / 29400 := by
  have hpow : ({2, 5, 7} : Finset ℕ).powerset = {∅, {2}, {5}, {7}, {2, 5}, {2, 7}, {5, 7}, {2, 5, 7}} := by decide
  unfold deltaSumOver
  rw [hpow]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  norm_num [arithC_hundredforty_1_1, arithC_hundredforty_1_2, arithC_hundredforty_1_5, arithC_hundredforty_1_10, arithC_hundredforty_1_7, arithC_hundredforty_1_14, arithC_hundredforty_1_35, arithC_hundredforty_1_70, arithC_hundredforty_2_1, arithC_hundredforty_2_2, arithC_hundredforty_2_5, arithC_hundredforty_2_10, arithC_hundredforty_2_7, arithC_hundredforty_2_14, arithC_hundredforty_2_35, arithC_hundredforty_2_70, arithC_hundredforty_5_1, arithC_hundredforty_5_2, arithC_hundredforty_5_5, arithC_hundredforty_5_10, arithC_hundredforty_5_7, arithC_hundredforty_5_14, arithC_hundredforty_5_35, arithC_hundredforty_5_70, arithC_hundredforty_10_1, arithC_hundredforty_10_2, arithC_hundredforty_10_5, arithC_hundredforty_10_10, arithC_hundredforty_10_7, arithC_hundredforty_10_14, arithC_hundredforty_10_35, arithC_hundredforty_10_70, arithC_hundredforty_7_1, arithC_hundredforty_7_2, arithC_hundredforty_7_5, arithC_hundredforty_7_10, arithC_hundredforty_7_7, arithC_hundredforty_7_14, arithC_hundredforty_7_35, arithC_hundredforty_7_70, arithC_hundredforty_14_1, arithC_hundredforty_14_2, arithC_hundredforty_14_5, arithC_hundredforty_14_10, arithC_hundredforty_14_7, arithC_hundredforty_14_14, arithC_hundredforty_14_35, arithC_hundredforty_14_70, arithC_hundredforty_35_1, arithC_hundredforty_35_2, arithC_hundredforty_35_5, arithC_hundredforty_35_10, arithC_hundredforty_35_7, arithC_hundredforty_35_14, arithC_hundredforty_35_35, arithC_hundredforty_35_70, arithC_hundredforty_70_1, arithC_hundredforty_70_2, arithC_hundredforty_70_5, arithC_hundredforty_70_10, arithC_hundredforty_70_7, arithC_hundredforty_70_14, arithC_hundredforty_70_35, arithC_hundredforty_70_70]

set_option maxRecDepth 8192 in
theorem primeSetUpTo_hundredforty_eq : primeSetUpTo 140 = insert 3 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))))))))))))))))))))))) := by decide

set_option maxRecDepth 8192 in
/-- The base sum at `k = 140`, `yB = 140`: exact value `44435539782132140842367829720344166961767298614693048953069686213300225498362177053080002388870206923335588137059444395511 / 241359373871627887343633642080926745088122429986565478310928718138196228922254519861091237762070094810079360450560000000000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredforty_primeSetUpTo_140 :
    deltaSumOver (140) (primeSetUpTo 140) = 44435539782132140842367829720344166961767298614693048953069686213300225498362177053080002388870206923335588137059444395511 / 241359373871627887343633642080926745088122429986565478310928718138196228922254519861091237762070094810079360450560000000000 := by
  have hP112_hundredforty_3 : ∀ q' ∈ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_3 : (3 : ℕ) ∉ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_3 : D2InvAtPrime (140 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_11 : ∀ q' ∈ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_11 : (11 : ℕ) ∉ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_11 : D2InvAtPrime (140 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_13 : ∀ q' ∈ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_13 : (13 : ℕ) ∉ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_13 : D2InvAtPrime (140 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_17 : ∀ q' ∈ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_17 : (17 : ℕ) ∉ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_17 : D2InvAtPrime (140 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_19 : ∀ q' ∈ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_19 : (19 : ℕ) ∉ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_19 : D2InvAtPrime (140 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_23 : ∀ q' ∈ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_23 : (23 : ℕ) ∉ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_23 : D2InvAtPrime (140 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_29 : ∀ q' ∈ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_29 : (29 : ℕ) ∉ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_29 : D2InvAtPrime (140 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_31 : ∀ q' ∈ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_31 : (31 : ℕ) ∉ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_31 : D2InvAtPrime (140 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_37 : ∀ q' ∈ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_37 : (37 : ℕ) ∉ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_37 : D2InvAtPrime (140 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_41 : ∀ q' ∈ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_41 : (41 : ℕ) ∉ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_41 : D2InvAtPrime (140 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_43 : ∀ q' ∈ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_43 : (43 : ℕ) ∉ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_43 : D2InvAtPrime (140 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_47 : ∀ q' ∈ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_47 : (47 : ℕ) ∉ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_47 : D2InvAtPrime (140 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_53 : ∀ q' ∈ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_53 : (53 : ℕ) ∉ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_53 : D2InvAtPrime (140 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_59 : ∀ q' ∈ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_59 : (59 : ℕ) ∉ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_59 : D2InvAtPrime (140 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_61 : ∀ q' ∈ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_61 : (61 : ℕ) ∉ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_61 : D2InvAtPrime (140 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_67 : ∀ q' ∈ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_67 : (67 : ℕ) ∉ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_67 : D2InvAtPrime (140 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_71 : ∀ q' ∈ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_71 : (71 : ℕ) ∉ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_71 : D2InvAtPrime (140 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_73 : ∀ q' ∈ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_73 : (73 : ℕ) ∉ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_73 : D2InvAtPrime (140 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_79 : ∀ q' ∈ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_79 : (79 : ℕ) ∉ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_79 : D2InvAtPrime (140 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_83 : ∀ q' ∈ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_83 : (83 : ℕ) ∉ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_83 : D2InvAtPrime (140 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_89 : ∀ q' ∈ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_89 : (89 : ℕ) ∉ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_89 : D2InvAtPrime (140 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_97 : ∀ q' ∈ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_97 : (97 : ℕ) ∉ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_97 : D2InvAtPrime (140 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_101 : ∀ q' ∈ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_101 : (101 : ℕ) ∉ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_101 : D2InvAtPrime (140 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_103 : ∀ q' ∈ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_103 : (103 : ℕ) ∉ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_103 : D2InvAtPrime (140 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_107 : ∀ q' ∈ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_107 : (107 : ℕ) ∉ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_107 : D2InvAtPrime (140 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_109 : ∀ q' ∈ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_109 : (109 : ℕ) ∉ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7}))))) : Finset ℕ) := by decide
  have hD2112_hundredforty_109 : D2InvAtPrime (140 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_113 : ∀ q' ∈ (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_113 : (113 : ℕ) ∉ (insert 127 (insert 131 (insert 137 (insert 139 ({2, 5, 7})))) : Finset ℕ) := by decide
  have hD2112_hundredforty_113 : D2InvAtPrime (140 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_127 : ∀ q' ∈ (insert 131 (insert 137 (insert 139 ({2, 5, 7}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_127 : (127 : ℕ) ∉ (insert 131 (insert 137 (insert 139 ({2, 5, 7}))) : Finset ℕ) := by decide
  have hD2112_hundredforty_127 : D2InvAtPrime (140 : ℤ) 127 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_131 : ∀ q' ∈ (insert 137 (insert 139 ({2, 5, 7})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_131 : (131 : ℕ) ∉ (insert 137 (insert 139 ({2, 5, 7})) : Finset ℕ) := by decide
  have hD2112_hundredforty_131 : D2InvAtPrime (140 : ℤ) 131 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_137 : ∀ q' ∈ (insert 139 ({2, 5, 7}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_137 : (137 : ℕ) ∉ (insert 139 ({2, 5, 7}) : Finset ℕ) := by decide
  have hD2112_hundredforty_137 : D2InvAtPrime (140 : ℤ) 137 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredforty_139 : ∀ q' ∈ ({2, 5, 7} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm112_hundredforty_139 : (139 : ℕ) ∉ ({2, 5, 7} : Finset ℕ) := by decide
  have hD2112_hundredforty_139 : D2InvAtPrime (140 : ℤ) 139 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredforty_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm112_hundredforty_3 hP112_hundredforty_3 hD2112_hundredforty_3, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm112_hundredforty_11 hP112_hundredforty_11 hD2112_hundredforty_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm112_hundredforty_13 hP112_hundredforty_13 hD2112_hundredforty_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm112_hundredforty_17 hP112_hundredforty_17 hD2112_hundredforty_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm112_hundredforty_19 hP112_hundredforty_19 hD2112_hundredforty_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm112_hundredforty_23 hP112_hundredforty_23 hD2112_hundredforty_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm112_hundredforty_29 hP112_hundredforty_29 hD2112_hundredforty_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm112_hundredforty_31 hP112_hundredforty_31 hD2112_hundredforty_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm112_hundredforty_37 hP112_hundredforty_37 hD2112_hundredforty_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm112_hundredforty_41 hP112_hundredforty_41 hD2112_hundredforty_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm112_hundredforty_43 hP112_hundredforty_43 hD2112_hundredforty_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm112_hundredforty_47 hP112_hundredforty_47 hD2112_hundredforty_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm112_hundredforty_53 hP112_hundredforty_53 hD2112_hundredforty_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm112_hundredforty_59 hP112_hundredforty_59 hD2112_hundredforty_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm112_hundredforty_61 hP112_hundredforty_61 hD2112_hundredforty_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm112_hundredforty_67 hP112_hundredforty_67 hD2112_hundredforty_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm112_hundredforty_71 hP112_hundredforty_71 hD2112_hundredforty_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm112_hundredforty_73 hP112_hundredforty_73 hD2112_hundredforty_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm112_hundredforty_79 hP112_hundredforty_79 hD2112_hundredforty_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm112_hundredforty_83 hP112_hundredforty_83 hD2112_hundredforty_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm112_hundredforty_89 hP112_hundredforty_89 hD2112_hundredforty_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm112_hundredforty_97 hP112_hundredforty_97 hD2112_hundredforty_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm112_hundredforty_101 hP112_hundredforty_101 hD2112_hundredforty_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm112_hundredforty_103 hP112_hundredforty_103 hD2112_hundredforty_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm112_hundredforty_107 hP112_hundredforty_107 hD2112_hundredforty_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm112_hundredforty_109 hP112_hundredforty_109 hD2112_hundredforty_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm112_hundredforty_113 hP112_hundredforty_113 hD2112_hundredforty_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 127) (by norm_num) hnm112_hundredforty_127 hP112_hundredforty_127 hD2112_hundredforty_127, deltaSumOver_insert_prime (by norm_num : Nat.Prime 131) (by norm_num) hnm112_hundredforty_131 hP112_hundredforty_131 hD2112_hundredforty_131, deltaSumOver_insert_prime (by norm_num : Nat.Prime 137) (by norm_num) hnm112_hundredforty_137 hP112_hundredforty_137 hD2112_hundredforty_137, deltaSumOver_insert_prime (by norm_num : Nat.Prime 139) (by norm_num) hnm112_hundredforty_139 hP112_hundredforty_139 hD2112_hundredforty_139, deltaSumOver_hundredforty_2_5_7]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 140`** (`yB = 140`, value `44435539782132140842367829720344166961767298614693048953069686213300225498362177053080002388870206923335588137059444395511 / 241359373871627887343633642080926745088122429986565478310928718138196228922254519861091237762070094810079360450560000000000` > 0). -/
theorem deltaBasePosFour_hundredforty : DeltaBasePosFour (140 : ℤ) := by
  refine ⟨140, by norm_num, ?_⟩
  rw [deltaSumOver_hundredforty_primeSetUpTo_140]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 5 (140 : ℚ) = 1`, witness prime `5` for `HrAll`. -/
theorem padicValRat_5_hundredforty : padicValRat 5 (140 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h2 : padicValRat 5 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 5)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (5 ∣ 2) by norm_num)]
  have h7 : padicValRat 5 (7 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 5)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (5 ∣ 7) by norm_num)]
  have hrval : padicValRat 5 (5 : ℚ) = 1 := by
    have h := padicValRat.self (p := 5) (by norm_num : (1 : ℕ) < 5)
    simpa using h
  rw [show (140 : ℚ) = (2 ^ 2) * (5 * 7) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, h7, hrval]
  norm_num

/-- **`HrAll 140` discharged** (witness prime 5, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredforty : HrAll (140 : ℤ) :=
  HrAll_of_val_mem ⟨5, by norm_num, by norm_num, Or.inl padicValRat_5_hundredforty⟩

/-- **Master-route corollary at `k = 140`: `(A 140).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 140`, `AbcConjecture`, and `HTADFour 140`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredforty_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (140 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (140 : ℤ)) :
    (A (140 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨70, by norm_num⟩ hrAll_hundredforty deltaBasePosFour_hundredforty hU habc hhtad
/-! ## k = 144 (witness prime 3, base primes {2, 3}) -/

theorem squarefree112_hundredfortyfour_nat_6 : Squarefree (6 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 6 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 3 := by
    by_contra h
    have hb : 3 ≤ x := by omega
    have hbb : 3 * 3 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx

theorem sqfInt112_hundredfortyfour_base_1 : sqfInt (1 : ℤ) = 1 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simp)
theorem sqfInt112_hundredfortyfour_base_2 : sqfInt (2 : ℤ) = 2 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using Nat.prime_two.squarefree)
theorem sqfInt112_hundredfortyfour_base_3 : sqfInt (3 : ℤ) = 3 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 3).squarefree)
theorem sqfInt112_hundredfortyfour_base_6 : sqfInt (6 : ℤ) = 6 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree112_hundredfortyfour_nat_6)
theorem sqfInt112_hundredfortyfour_self : sqfInt (144 : ℤ) = 1 := by
  rw [show (144 : ℤ) = (1 : ℤ) * (12 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredfortyfour_base_1]
theorem sqfInt112_hundredfortyfour_four : sqfInt (576 : ℤ) = 1 := by
  rw [show (576 : ℤ) = (144 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt112_hundredfortyfour_self]
theorem sqfInt112_hundredfortyfour_144 : sqfInt (144 : ℤ) = 1 := by
  rw [show (144 : ℤ) = (1 : ℤ) * (12 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredfortyfour_base_1]
theorem sqfInt112_hundredfortyfour_neg_144 : sqfInt (-144 : ℤ) = -1 := by
  rw [show (-144 : ℤ) = -(144 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredfortyfour_144]
theorem sqfInt112_hundredfortyfour_288 : sqfInt (288 : ℤ) = 2 := by
  rw [show (288 : ℤ) = (2 : ℤ) * (12 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredfortyfour_base_2]
theorem sqfInt112_hundredfortyfour_neg_288 : sqfInt (-288 : ℤ) = -2 := by
  rw [show (-288 : ℤ) = -(288 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredfortyfour_288]
theorem sqfInt112_hundredfortyfour_1152 : sqfInt (1152 : ℤ) = 2 := by
  rw [show (1152 : ℤ) = (2 : ℤ) * (24 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredfortyfour_base_2]
theorem sqfInt112_hundredfortyfour_neg_1152 : sqfInt (-1152 : ℤ) = -2 := by
  rw [show (-1152 : ℤ) = -(1152 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredfortyfour_1152]
theorem sqfInt112_hundredfortyfour_2985984 : sqfInt (2985984 : ℤ) = 1 := by
  rw [show (2985984 : ℤ) = (1 : ℤ) * (1728 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredfortyfour_base_1]
theorem sqfInt112_hundredfortyfour_neg_2985984 : sqfInt (-2985984 : ℤ) = -1 := by
  rw [show (-2985984 : ℤ) = -(2985984 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredfortyfour_2985984]
theorem sqfInt112_hundredfortyfour_5971968 : sqfInt (5971968 : ℤ) = 2 := by
  rw [show (5971968 : ℤ) = (2 : ℤ) * (1728 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredfortyfour_base_2]
theorem sqfInt112_hundredfortyfour_neg_5971968 : sqfInt (-5971968 : ℤ) = -2 := by
  rw [show (-5971968 : ℤ) = -(5971968 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredfortyfour_5971968]
theorem sqfInt112_hundredfortyfour_12 : sqfInt (12 : ℤ) = 3 := by
  rw [show (12 : ℤ) = (3 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredfortyfour_base_3]
theorem sqfInt112_hundredfortyfour_neg_12 : sqfInt (-12 : ℤ) = -3 := by
  rw [show (-12 : ℤ) = -(12 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredfortyfour_12]
theorem sqfInt112_hundredfortyfour_24 : sqfInt (24 : ℤ) = 6 := by
  rw [show (24 : ℤ) = (6 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt112_hundredfortyfour_base_6]
theorem sqfInt112_hundredfortyfour_neg_24 : sqfInt (-24 : ℤ) = -6 := by
  rw [show (-24 : ℤ) = -(24 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt112_hundredfortyfour_24]

theorem disc112_hundredfortyfour_144 : (quadDisc (sqfInt (144 : ℤ))).natAbs = 1 := by
  rw [sqfInt112_hundredfortyfour_144]; norm_num [quadDisc]
theorem disc112_hundredfortyfour_288 : (quadDisc (sqfInt (288 : ℤ))).natAbs = 8 := by
  rw [sqfInt112_hundredfortyfour_288]; norm_num [quadDisc]
theorem disc112_hundredfortyfour_1152 : (quadDisc (sqfInt (1152 : ℤ))).natAbs = 8 := by
  rw [sqfInt112_hundredfortyfour_1152]; norm_num [quadDisc]
theorem disc112_hundredfortyfour_2985984 : (quadDisc (sqfInt (2985984 : ℤ))).natAbs = 1 := by
  rw [sqfInt112_hundredfortyfour_2985984]; norm_num [quadDisc]
theorem disc112_hundredfortyfour_5971968 : (quadDisc (sqfInt (5971968 : ℤ))).natAbs = 8 := by
  rw [sqfInt112_hundredfortyfour_5971968]; norm_num [quadDisc]
theorem disc112_hundredfortyfour_neg_144 : (quadDisc (sqfInt (-144 : ℤ))).natAbs = 4 := by
  rw [sqfInt112_hundredfortyfour_neg_144]; norm_num [quadDisc]
theorem disc112_hundredfortyfour_neg_288 : (quadDisc (sqfInt (-288 : ℤ))).natAbs = 8 := by
  rw [sqfInt112_hundredfortyfour_neg_288]; norm_num [quadDisc]
theorem disc112_hundredfortyfour_neg_1152 : (quadDisc (sqfInt (-1152 : ℤ))).natAbs = 8 := by
  rw [sqfInt112_hundredfortyfour_neg_1152]; norm_num [quadDisc]
theorem disc112_hundredfortyfour_neg_2985984 : (quadDisc (sqfInt (-2985984 : ℤ))).natAbs = 4 := by
  rw [sqfInt112_hundredfortyfour_neg_2985984]; norm_num [quadDisc]
theorem disc112_hundredfortyfour_neg_5971968 : (quadDisc (sqfInt (-5971968 : ℤ))).natAbs = 8 := by
  rw [sqfInt112_hundredfortyfour_neg_5971968]; norm_num [quadDisc]
theorem disc112_hundredfortyfour_12 : (quadDisc (sqfInt (12 : ℤ))).natAbs = 12 := by
  rw [sqfInt112_hundredfortyfour_12]; norm_num [quadDisc]
theorem disc112_hundredfortyfour_neg_12 : (quadDisc (sqfInt (-12 : ℤ))).natAbs = 3 := by
  rw [sqfInt112_hundredfortyfour_neg_12]; norm_num [quadDisc]
theorem disc112_hundredfortyfour_24 : (quadDisc (sqfInt (24 : ℤ))).natAbs = 24 := by
  rw [sqfInt112_hundredfortyfour_24]; norm_num [quadDisc]
theorem disc112_hundredfortyfour_neg_24 : (quadDisc (sqfInt (-24 : ℤ))).natAbs = 24 := by
  rw [sqfInt112_hundredfortyfour_neg_24]; norm_num [quadDisc]

theorem not_quarticArith112_hundredfortyfour_144_at_1 : ¬ quarticArith 1 (144 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt112_hundredfortyfour_self] at ht
    have ht2 : t ^ 2 = 12 ^ 2 := by
      have h : t ^ 2 = 144 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 12 ∨ t = -12 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [disc112_hundredfortyfour_12, disc112_hundredfortyfour_neg_12] at hd
  · rw [sqfInt112_hundredfortyfour_self] at h2
    norm_num at h2
theorem not_quarticArith112_hundredfortyfour_144_at_2 : ¬ quarticArith 2 (144 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt112_hundredfortyfour_self] at ht
    have ht2 : t ^ 2 = 12 ^ 2 := by
      have h : t ^ 2 = 144 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 12 ∨ t = -12 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [disc112_hundredfortyfour_12, disc112_hundredfortyfour_neg_12] at hd
  · rw [sqfInt112_hundredfortyfour_self] at h2
    norm_num at h2
theorem quarticArith112_hundredfortyfour_144_at_3 : quarticArith 3 (144 : ℤ) := by
  refine ⟨12, ?_, Or.inl ⟨sqfInt112_hundredfortyfour_self, Or.inr ?_⟩⟩
  · rw [sqfInt112_hundredfortyfour_self]; norm_num
  · norm_num [disc112_hundredfortyfour_neg_12]
theorem quarticArith112_hundredfortyfour_144_at_6 : quarticArith 6 (144 : ℤ) := by
  refine ⟨12, ?_, Or.inl ⟨sqfInt112_hundredfortyfour_self, Or.inl ?_⟩⟩
  · rw [sqfInt112_hundredfortyfour_self]; norm_num
  · norm_num [disc112_hundredfortyfour_12]
theorem not_quarticArith112_hundredfortyfour_576_at_1 : ¬ quarticArith 1 (576 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt112_hundredfortyfour_four] at ht
    have ht2 : t ^ 2 = 24 ^ 2 := by
      have h : t ^ 2 = 576 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 24 ∨ t = -24 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [disc112_hundredfortyfour_24, disc112_hundredfortyfour_neg_24] at hd
  · rw [sqfInt112_hundredfortyfour_four] at h2
    norm_num at h2
theorem not_quarticArith112_hundredfortyfour_576_at_2 : ¬ quarticArith 2 (576 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt112_hundredfortyfour_four] at ht
    have ht2 : t ^ 2 = 24 ^ 2 := by
      have h : t ^ 2 = 576 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 24 ∨ t = -24 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [disc112_hundredfortyfour_24, disc112_hundredfortyfour_neg_24] at hd
  · rw [sqfInt112_hundredfortyfour_four] at h2
    norm_num at h2
theorem not_quarticArith112_hundredfortyfour_576_at_3 : ¬ quarticArith 3 (576 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt112_hundredfortyfour_four] at ht
    have ht2 : t ^ 2 = 24 ^ 2 := by
      have h : t ^ 2 = 576 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 24 ∨ t = -24 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [disc112_hundredfortyfour_24, disc112_hundredfortyfour_neg_24] at hd
  · rw [sqfInt112_hundredfortyfour_four] at h2
    norm_num at h2
theorem not_quarticArith112_hundredfortyfour_576_at_6 : ¬ quarticArith 6 (576 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt112_hundredfortyfour_four] at ht
    have ht2 : t ^ 2 = 24 ^ 2 := by
      have h : t ^ 2 = 576 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 24 ∨ t = -24 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [disc112_hundredfortyfour_24, disc112_hundredfortyfour_neg_24] at hd
  · rw [sqfInt112_hundredfortyfour_four] at h2
    norm_num at h2

theorem factorization112_hundredfortyfour_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization112_hundredfortyfour_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]
theorem factorization112_hundredfortyfour_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]
theorem factorization112_hundredfortyfour_144 : (144 : ℕ).factorization 2 = 4 := by
  rw [show (144 : ℕ) = 2 ^ 4 * 9 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 9) by norm_num)]
theorem factorization112_hundredfortyfour_288 : (288 : ℕ).factorization 2 = 5 := by
  rw [show (288 : ℕ) = 2 ^ 5 * 9 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 9) by norm_num)]

theorem multiplicity112_hundredfortyfour_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization112_hundredfortyfour_6
theorem multiplicity112_hundredfortyfour_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization112_hundredfortyfour_12
theorem multiplicity112_hundredfortyfour_144 : multiplicity 2 (144 : ℕ) = 4 := by
  rw [← Nat.factorization_def 144 Nat.prime_two]; exact factorization112_hundredfortyfour_144
theorem multiplicity112_hundredfortyfour_288 : multiplicity 2 (288 : ℕ) = 5 := by
  rw [← Nat.factorization_def 288 Nat.prime_two]; exact factorization112_hundredfortyfour_288

theorem oddPart112_hundredfortyfour_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization112_hundredfortyfour_3]; norm_num
theorem oddPart112_hundredfortyfour_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization112_hundredfortyfour_6]; norm_num
theorem totient112_hundredfortyfour_6 : (6 : ℕ).totient = 2 := by decide
theorem totient112_hundredfortyfour_12 : (12 : ℕ).totient = 4 := by decide

theorem d2arith_hundredfortyfour_1_1 : d2arith 1 1 (144) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredfortyfour_144, disc112_hundredfortyfour_288, disc112_hundredfortyfour_1152, disc112_hundredfortyfour_2985984, disc112_hundredfortyfour_5971968, disc112_hundredfortyfour_neg_144, disc112_hundredfortyfour_neg_288, disc112_hundredfortyfour_neg_1152, disc112_hundredfortyfour_neg_2985984, disc112_hundredfortyfour_neg_5971968, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredfortyfour_6, multiplicity112_hundredfortyfour_12, multiplicity112_hundredfortyfour_144, multiplicity112_hundredfortyfour_288, not_quarticArith112_hundredfortyfour_144_at_1, not_quarticArith112_hundredfortyfour_144_at_2, quarticArith112_hundredfortyfour_144_at_3, quarticArith112_hundredfortyfour_144_at_6, not_quarticArith112_hundredfortyfour_576_at_1, not_quarticArith112_hundredfortyfour_576_at_2, not_quarticArith112_hundredfortyfour_576_at_3, not_quarticArith112_hundredfortyfour_576_at_6, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfortyfour_1_2 : d2arith 1 2 (144) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredfortyfour_144, disc112_hundredfortyfour_288, disc112_hundredfortyfour_1152, disc112_hundredfortyfour_2985984, disc112_hundredfortyfour_5971968, disc112_hundredfortyfour_neg_144, disc112_hundredfortyfour_neg_288, disc112_hundredfortyfour_neg_1152, disc112_hundredfortyfour_neg_2985984, disc112_hundredfortyfour_neg_5971968, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredfortyfour_6, multiplicity112_hundredfortyfour_12, multiplicity112_hundredfortyfour_144, multiplicity112_hundredfortyfour_288, not_quarticArith112_hundredfortyfour_144_at_1, not_quarticArith112_hundredfortyfour_144_at_2, quarticArith112_hundredfortyfour_144_at_3, quarticArith112_hundredfortyfour_144_at_6, not_quarticArith112_hundredfortyfour_576_at_1, not_quarticArith112_hundredfortyfour_576_at_2, not_quarticArith112_hundredfortyfour_576_at_3, not_quarticArith112_hundredfortyfour_576_at_6, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfortyfour_1_3 : d2arith 1 3 (144) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredfortyfour_144, disc112_hundredfortyfour_288, disc112_hundredfortyfour_1152, disc112_hundredfortyfour_2985984, disc112_hundredfortyfour_5971968, disc112_hundredfortyfour_neg_144, disc112_hundredfortyfour_neg_288, disc112_hundredfortyfour_neg_1152, disc112_hundredfortyfour_neg_2985984, disc112_hundredfortyfour_neg_5971968, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredfortyfour_6, multiplicity112_hundredfortyfour_12, multiplicity112_hundredfortyfour_144, multiplicity112_hundredfortyfour_288, not_quarticArith112_hundredfortyfour_144_at_1, not_quarticArith112_hundredfortyfour_144_at_2, quarticArith112_hundredfortyfour_144_at_3, quarticArith112_hundredfortyfour_144_at_6, not_quarticArith112_hundredfortyfour_576_at_1, not_quarticArith112_hundredfortyfour_576_at_2, not_quarticArith112_hundredfortyfour_576_at_3, not_quarticArith112_hundredfortyfour_576_at_6, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfortyfour_1_6 : d2arith 1 6 (144) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredfortyfour_144, disc112_hundredfortyfour_288, disc112_hundredfortyfour_1152, disc112_hundredfortyfour_2985984, disc112_hundredfortyfour_5971968, disc112_hundredfortyfour_neg_144, disc112_hundredfortyfour_neg_288, disc112_hundredfortyfour_neg_1152, disc112_hundredfortyfour_neg_2985984, disc112_hundredfortyfour_neg_5971968, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredfortyfour_6, multiplicity112_hundredfortyfour_12, multiplicity112_hundredfortyfour_144, multiplicity112_hundredfortyfour_288, not_quarticArith112_hundredfortyfour_144_at_1, not_quarticArith112_hundredfortyfour_144_at_2, quarticArith112_hundredfortyfour_144_at_3, quarticArith112_hundredfortyfour_144_at_6, not_quarticArith112_hundredfortyfour_576_at_1, not_quarticArith112_hundredfortyfour_576_at_2, not_quarticArith112_hundredfortyfour_576_at_3, not_quarticArith112_hundredfortyfour_576_at_6, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfortyfour_2_1 : d2arith 2 1 (144) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredfortyfour_144, disc112_hundredfortyfour_288, disc112_hundredfortyfour_1152, disc112_hundredfortyfour_2985984, disc112_hundredfortyfour_5971968, disc112_hundredfortyfour_neg_144, disc112_hundredfortyfour_neg_288, disc112_hundredfortyfour_neg_1152, disc112_hundredfortyfour_neg_2985984, disc112_hundredfortyfour_neg_5971968, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredfortyfour_6, multiplicity112_hundredfortyfour_12, multiplicity112_hundredfortyfour_144, multiplicity112_hundredfortyfour_288, not_quarticArith112_hundredfortyfour_144_at_1, not_quarticArith112_hundredfortyfour_144_at_2, quarticArith112_hundredfortyfour_144_at_3, quarticArith112_hundredfortyfour_144_at_6, not_quarticArith112_hundredfortyfour_576_at_1, not_quarticArith112_hundredfortyfour_576_at_2, not_quarticArith112_hundredfortyfour_576_at_3, not_quarticArith112_hundredfortyfour_576_at_6, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfortyfour_2_2 : d2arith 2 2 (144) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredfortyfour_144, disc112_hundredfortyfour_288, disc112_hundredfortyfour_1152, disc112_hundredfortyfour_2985984, disc112_hundredfortyfour_5971968, disc112_hundredfortyfour_neg_144, disc112_hundredfortyfour_neg_288, disc112_hundredfortyfour_neg_1152, disc112_hundredfortyfour_neg_2985984, disc112_hundredfortyfour_neg_5971968, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredfortyfour_6, multiplicity112_hundredfortyfour_12, multiplicity112_hundredfortyfour_144, multiplicity112_hundredfortyfour_288, not_quarticArith112_hundredfortyfour_144_at_1, not_quarticArith112_hundredfortyfour_144_at_2, quarticArith112_hundredfortyfour_144_at_3, quarticArith112_hundredfortyfour_144_at_6, not_quarticArith112_hundredfortyfour_576_at_1, not_quarticArith112_hundredfortyfour_576_at_2, not_quarticArith112_hundredfortyfour_576_at_3, not_quarticArith112_hundredfortyfour_576_at_6, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfortyfour_2_3 : d2arith 2 3 (144) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredfortyfour_144, disc112_hundredfortyfour_288, disc112_hundredfortyfour_1152, disc112_hundredfortyfour_2985984, disc112_hundredfortyfour_5971968, disc112_hundredfortyfour_neg_144, disc112_hundredfortyfour_neg_288, disc112_hundredfortyfour_neg_1152, disc112_hundredfortyfour_neg_2985984, disc112_hundredfortyfour_neg_5971968, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredfortyfour_6, multiplicity112_hundredfortyfour_12, multiplicity112_hundredfortyfour_144, multiplicity112_hundredfortyfour_288, not_quarticArith112_hundredfortyfour_144_at_1, not_quarticArith112_hundredfortyfour_144_at_2, quarticArith112_hundredfortyfour_144_at_3, quarticArith112_hundredfortyfour_144_at_6, not_quarticArith112_hundredfortyfour_576_at_1, not_quarticArith112_hundredfortyfour_576_at_2, not_quarticArith112_hundredfortyfour_576_at_3, not_quarticArith112_hundredfortyfour_576_at_6, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfortyfour_2_6 : d2arith 2 6 (144) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredfortyfour_144, disc112_hundredfortyfour_288, disc112_hundredfortyfour_1152, disc112_hundredfortyfour_2985984, disc112_hundredfortyfour_5971968, disc112_hundredfortyfour_neg_144, disc112_hundredfortyfour_neg_288, disc112_hundredfortyfour_neg_1152, disc112_hundredfortyfour_neg_2985984, disc112_hundredfortyfour_neg_5971968, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredfortyfour_6, multiplicity112_hundredfortyfour_12, multiplicity112_hundredfortyfour_144, multiplicity112_hundredfortyfour_288, not_quarticArith112_hundredfortyfour_144_at_1, not_quarticArith112_hundredfortyfour_144_at_2, quarticArith112_hundredfortyfour_144_at_3, quarticArith112_hundredfortyfour_144_at_6, not_quarticArith112_hundredfortyfour_576_at_1, not_quarticArith112_hundredfortyfour_576_at_2, not_quarticArith112_hundredfortyfour_576_at_3, not_quarticArith112_hundredfortyfour_576_at_6, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfortyfour_3_1 : d2arith 3 1 (144) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredfortyfour_144, disc112_hundredfortyfour_288, disc112_hundredfortyfour_1152, disc112_hundredfortyfour_2985984, disc112_hundredfortyfour_5971968, disc112_hundredfortyfour_neg_144, disc112_hundredfortyfour_neg_288, disc112_hundredfortyfour_neg_1152, disc112_hundredfortyfour_neg_2985984, disc112_hundredfortyfour_neg_5971968, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredfortyfour_6, multiplicity112_hundredfortyfour_12, multiplicity112_hundredfortyfour_144, multiplicity112_hundredfortyfour_288, not_quarticArith112_hundredfortyfour_144_at_1, not_quarticArith112_hundredfortyfour_144_at_2, quarticArith112_hundredfortyfour_144_at_3, quarticArith112_hundredfortyfour_144_at_6, not_quarticArith112_hundredfortyfour_576_at_1, not_quarticArith112_hundredfortyfour_576_at_2, not_quarticArith112_hundredfortyfour_576_at_3, not_quarticArith112_hundredfortyfour_576_at_6, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfortyfour_3_2 : d2arith 3 2 (144) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredfortyfour_144, disc112_hundredfortyfour_288, disc112_hundredfortyfour_1152, disc112_hundredfortyfour_2985984, disc112_hundredfortyfour_5971968, disc112_hundredfortyfour_neg_144, disc112_hundredfortyfour_neg_288, disc112_hundredfortyfour_neg_1152, disc112_hundredfortyfour_neg_2985984, disc112_hundredfortyfour_neg_5971968, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredfortyfour_6, multiplicity112_hundredfortyfour_12, multiplicity112_hundredfortyfour_144, multiplicity112_hundredfortyfour_288, not_quarticArith112_hundredfortyfour_144_at_1, not_quarticArith112_hundredfortyfour_144_at_2, quarticArith112_hundredfortyfour_144_at_3, quarticArith112_hundredfortyfour_144_at_6, not_quarticArith112_hundredfortyfour_576_at_1, not_quarticArith112_hundredfortyfour_576_at_2, not_quarticArith112_hundredfortyfour_576_at_3, not_quarticArith112_hundredfortyfour_576_at_6, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfortyfour_3_3 : d2arith 3 3 (144) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredfortyfour_144, disc112_hundredfortyfour_288, disc112_hundredfortyfour_1152, disc112_hundredfortyfour_2985984, disc112_hundredfortyfour_5971968, disc112_hundredfortyfour_neg_144, disc112_hundredfortyfour_neg_288, disc112_hundredfortyfour_neg_1152, disc112_hundredfortyfour_neg_2985984, disc112_hundredfortyfour_neg_5971968, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredfortyfour_6, multiplicity112_hundredfortyfour_12, multiplicity112_hundredfortyfour_144, multiplicity112_hundredfortyfour_288, not_quarticArith112_hundredfortyfour_144_at_1, not_quarticArith112_hundredfortyfour_144_at_2, quarticArith112_hundredfortyfour_144_at_3, quarticArith112_hundredfortyfour_144_at_6, not_quarticArith112_hundredfortyfour_576_at_1, not_quarticArith112_hundredfortyfour_576_at_2, not_quarticArith112_hundredfortyfour_576_at_3, not_quarticArith112_hundredfortyfour_576_at_6, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfortyfour_3_6 : d2arith 3 6 (144) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredfortyfour_144, disc112_hundredfortyfour_288, disc112_hundredfortyfour_1152, disc112_hundredfortyfour_2985984, disc112_hundredfortyfour_5971968, disc112_hundredfortyfour_neg_144, disc112_hundredfortyfour_neg_288, disc112_hundredfortyfour_neg_1152, disc112_hundredfortyfour_neg_2985984, disc112_hundredfortyfour_neg_5971968, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredfortyfour_6, multiplicity112_hundredfortyfour_12, multiplicity112_hundredfortyfour_144, multiplicity112_hundredfortyfour_288, not_quarticArith112_hundredfortyfour_144_at_1, not_quarticArith112_hundredfortyfour_144_at_2, quarticArith112_hundredfortyfour_144_at_3, quarticArith112_hundredfortyfour_144_at_6, not_quarticArith112_hundredfortyfour_576_at_1, not_quarticArith112_hundredfortyfour_576_at_2, not_quarticArith112_hundredfortyfour_576_at_3, not_quarticArith112_hundredfortyfour_576_at_6, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfortyfour_6_1 : d2arith 6 1 (144) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredfortyfour_144, disc112_hundredfortyfour_288, disc112_hundredfortyfour_1152, disc112_hundredfortyfour_2985984, disc112_hundredfortyfour_5971968, disc112_hundredfortyfour_neg_144, disc112_hundredfortyfour_neg_288, disc112_hundredfortyfour_neg_1152, disc112_hundredfortyfour_neg_2985984, disc112_hundredfortyfour_neg_5971968, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredfortyfour_6, multiplicity112_hundredfortyfour_12, multiplicity112_hundredfortyfour_144, multiplicity112_hundredfortyfour_288, not_quarticArith112_hundredfortyfour_144_at_1, not_quarticArith112_hundredfortyfour_144_at_2, quarticArith112_hundredfortyfour_144_at_3, quarticArith112_hundredfortyfour_144_at_6, not_quarticArith112_hundredfortyfour_576_at_1, not_quarticArith112_hundredfortyfour_576_at_2, not_quarticArith112_hundredfortyfour_576_at_3, not_quarticArith112_hundredfortyfour_576_at_6, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfortyfour_6_2 : d2arith 6 2 (144) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredfortyfour_144, disc112_hundredfortyfour_288, disc112_hundredfortyfour_1152, disc112_hundredfortyfour_2985984, disc112_hundredfortyfour_5971968, disc112_hundredfortyfour_neg_144, disc112_hundredfortyfour_neg_288, disc112_hundredfortyfour_neg_1152, disc112_hundredfortyfour_neg_2985984, disc112_hundredfortyfour_neg_5971968, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredfortyfour_6, multiplicity112_hundredfortyfour_12, multiplicity112_hundredfortyfour_144, multiplicity112_hundredfortyfour_288, not_quarticArith112_hundredfortyfour_144_at_1, not_quarticArith112_hundredfortyfour_144_at_2, quarticArith112_hundredfortyfour_144_at_3, quarticArith112_hundredfortyfour_144_at_6, not_quarticArith112_hundredfortyfour_576_at_1, not_quarticArith112_hundredfortyfour_576_at_2, not_quarticArith112_hundredfortyfour_576_at_3, not_quarticArith112_hundredfortyfour_576_at_6, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfortyfour_6_3 : d2arith 6 3 (144) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredfortyfour_144, disc112_hundredfortyfour_288, disc112_hundredfortyfour_1152, disc112_hundredfortyfour_2985984, disc112_hundredfortyfour_5971968, disc112_hundredfortyfour_neg_144, disc112_hundredfortyfour_neg_288, disc112_hundredfortyfour_neg_1152, disc112_hundredfortyfour_neg_2985984, disc112_hundredfortyfour_neg_5971968, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredfortyfour_6, multiplicity112_hundredfortyfour_12, multiplicity112_hundredfortyfour_144, multiplicity112_hundredfortyfour_288, not_quarticArith112_hundredfortyfour_144_at_1, not_quarticArith112_hundredfortyfour_144_at_2, quarticArith112_hundredfortyfour_144_at_3, quarticArith112_hundredfortyfour_144_at_6, not_quarticArith112_hundredfortyfour_576_at_1, not_quarticArith112_hundredfortyfour_576_at_2, not_quarticArith112_hundredfortyfour_576_at_3, not_quarticArith112_hundredfortyfour_576_at_6, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfortyfour_6_6 : d2arith 6 6 (144) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc112_hundredfortyfour_144, disc112_hundredfortyfour_288, disc112_hundredfortyfour_1152, disc112_hundredfortyfour_2985984, disc112_hundredfortyfour_5971968, disc112_hundredfortyfour_neg_144, disc112_hundredfortyfour_neg_288, disc112_hundredfortyfour_neg_1152, disc112_hundredfortyfour_neg_2985984, disc112_hundredfortyfour_neg_5971968, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity112_hundredfortyfour_6, multiplicity112_hundredfortyfour_12, multiplicity112_hundredfortyfour_144, multiplicity112_hundredfortyfour_288, not_quarticArith112_hundredfortyfour_144_at_1, not_quarticArith112_hundredfortyfour_144_at_2, quarticArith112_hundredfortyfour_144_at_3, quarticArith112_hundredfortyfour_144_at_6, not_quarticArith112_hundredfortyfour_576_at_1, not_quarticArith112_hundredfortyfour_576_at_2, not_quarticArith112_hundredfortyfour_576_at_3, not_quarticArith112_hundredfortyfour_576_at_6, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredfortyfour_1_1 : arithC (144) 1 1 = 1 / 1 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfortyfour_1_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredfortyfour_3, oddPart112_hundredfortyfour_6, totient_two_val, totient_four_val, totient112_hundredfortyfour_6, totient112_hundredfortyfour_12]
theorem arithC_hundredfortyfour_1_2 : arithC (144) 1 2 = 1 / 4 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfortyfour_1_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredfortyfour_3, oddPart112_hundredfortyfour_6, totient_two_val, totient_four_val, totient112_hundredfortyfour_6, totient112_hundredfortyfour_12]
theorem arithC_hundredfortyfour_1_3 : arithC (144) 1 3 = 1 / 6 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfortyfour_1_3, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredfortyfour_3, oddPart112_hundredfortyfour_6, totient_two_val, totient_four_val, totient112_hundredfortyfour_6, totient112_hundredfortyfour_12]
theorem arithC_hundredfortyfour_1_6 : arithC (144) 1 6 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfortyfour_1_6, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredfortyfour_3, oddPart112_hundredfortyfour_6, totient_two_val, totient_four_val, totient112_hundredfortyfour_6, totient112_hundredfortyfour_12]
theorem arithC_hundredfortyfour_2_1 : arithC (144) 2 1 = 1 / 4 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfortyfour_2_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredfortyfour_3, oddPart112_hundredfortyfour_6, totient_two_val, totient_four_val, totient112_hundredfortyfour_6, totient112_hundredfortyfour_12]
theorem arithC_hundredfortyfour_2_2 : arithC (144) 2 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfortyfour_2_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredfortyfour_3, oddPart112_hundredfortyfour_6, totient_two_val, totient_four_val, totient112_hundredfortyfour_6, totient112_hundredfortyfour_12]
theorem arithC_hundredfortyfour_2_3 : arithC (144) 2 3 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfortyfour_2_3, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredfortyfour_3, oddPart112_hundredfortyfour_6, totient_two_val, totient_four_val, totient112_hundredfortyfour_6, totient112_hundredfortyfour_12]
theorem arithC_hundredfortyfour_2_6 : arithC (144) 2 6 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfortyfour_2_6, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredfortyfour_3, oddPart112_hundredfortyfour_6, totient_two_val, totient_four_val, totient112_hundredfortyfour_6, totient112_hundredfortyfour_12]
theorem arithC_hundredfortyfour_3_1 : arithC (144) 3 1 = 1 / 6 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfortyfour_3_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredfortyfour_3, oddPart112_hundredfortyfour_6, totient_two_val, totient_four_val, totient112_hundredfortyfour_6, totient112_hundredfortyfour_12]
theorem arithC_hundredfortyfour_3_2 : arithC (144) 3 2 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfortyfour_3_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredfortyfour_3, oddPart112_hundredfortyfour_6, totient_two_val, totient_four_val, totient112_hundredfortyfour_6, totient112_hundredfortyfour_12]
theorem arithC_hundredfortyfour_3_3 : arithC (144) 3 3 = 1 / 18 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfortyfour_3_3, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredfortyfour_3, oddPart112_hundredfortyfour_6, totient_two_val, totient_four_val, totient112_hundredfortyfour_6, totient112_hundredfortyfour_12]
theorem arithC_hundredfortyfour_3_6 : arithC (144) 3 6 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfortyfour_3_6, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredfortyfour_3, oddPart112_hundredfortyfour_6, totient_two_val, totient_four_val, totient112_hundredfortyfour_6, totient112_hundredfortyfour_12]
theorem arithC_hundredfortyfour_6_1 : arithC (144) 6 1 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfortyfour_6_1, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredfortyfour_3, oddPart112_hundredfortyfour_6, totient_two_val, totient_four_val, totient112_hundredfortyfour_6, totient112_hundredfortyfour_12]
theorem arithC_hundredfortyfour_6_2 : arithC (144) 6 2 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfortyfour_6_2, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredfortyfour_3, oddPart112_hundredfortyfour_6, totient_two_val, totient_four_val, totient112_hundredfortyfour_6, totient112_hundredfortyfour_12]
theorem arithC_hundredfortyfour_6_3 : arithC (144) 6 3 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfortyfour_6_3, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredfortyfour_3, oddPart112_hundredfortyfour_6, totient_two_val, totient_four_val, totient112_hundredfortyfour_6, totient112_hundredfortyfour_12]
theorem arithC_hundredfortyfour_6_6 : arithC (144) 6 6 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfortyfour_6_6, oddPartN_one_val, oddPartN_two_val, oddPart112_hundredfortyfour_3, oddPart112_hundredfortyfour_6, totient_two_val, totient_four_val, totient112_hundredfortyfour_6, totient112_hundredfortyfour_12]

/-- The base alternating sum over `{2, 3}` at `k = 144`: exact value `35 / 72`. -/
theorem deltaSumOver_hundredfortyfour_2_3 : deltaSumOver (144) {2, 3} = 35 / 72 := by
  have hpow : ({2, 3} : Finset ℕ).powerset = {∅, {2}, {3}, {2, 3}} := by decide
  unfold deltaSumOver
  rw [hpow]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  norm_num [arithC_hundredfortyfour_1_1, arithC_hundredfortyfour_1_2, arithC_hundredfortyfour_1_3, arithC_hundredfortyfour_1_6, arithC_hundredfortyfour_2_1, arithC_hundredfortyfour_2_2, arithC_hundredfortyfour_2_3, arithC_hundredfortyfour_2_6, arithC_hundredfortyfour_3_1, arithC_hundredfortyfour_3_2, arithC_hundredfortyfour_3_3, arithC_hundredfortyfour_3_6, arithC_hundredfortyfour_6_1, arithC_hundredfortyfour_6_2, arithC_hundredfortyfour_6_3, arithC_hundredfortyfour_6_6]

set_option maxRecDepth 8192 in
theorem primeSetUpTo_hundredfortyfour_eq : primeSetUpTo 144 = insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))))))))))))))))))))))) := by decide

set_option maxRecDepth 8192 in
/-- The base sum at `k = 144`, `yB = 144`: exact value `10968089691486249345832290257236413152691212997252004930441469793143624489305860492333839214318948050972656778215074303673 / 27583928442471758553558130523534485152928277712750340378391853501508140448257659412696141458522296549723355480064000000000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredfortyfour_primeSetUpTo_144 :
    deltaSumOver (144) (primeSetUpTo 144) = 10968089691486249345832290257236413152691212997252004930441469793143624489305860492333839214318948050972656778215074303673 / 27583928442471758553558130523534485152928277712750340378391853501508140448257659412696141458522296549723355480064000000000 := by
  have hP112_hundredfortyfour_5 : ∀ q' ∈ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_5 : (5 : ℕ) ∉ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_5 : D2InvAtPrime (144 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_7 : ∀ q' ∈ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_7 : (7 : ℕ) ∉ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_7 : D2InvAtPrime (144 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_11 : ∀ q' ∈ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_11 : (11 : ℕ) ∉ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_11 : D2InvAtPrime (144 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_13 : ∀ q' ∈ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_13 : (13 : ℕ) ∉ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_13 : D2InvAtPrime (144 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_17 : ∀ q' ∈ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_17 : (17 : ℕ) ∉ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_17 : D2InvAtPrime (144 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_19 : ∀ q' ∈ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_19 : (19 : ℕ) ∉ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_19 : D2InvAtPrime (144 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_23 : ∀ q' ∈ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_23 : (23 : ℕ) ∉ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_23 : D2InvAtPrime (144 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_29 : ∀ q' ∈ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_29 : (29 : ℕ) ∉ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_29 : D2InvAtPrime (144 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_31 : ∀ q' ∈ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_31 : (31 : ℕ) ∉ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_31 : D2InvAtPrime (144 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_37 : ∀ q' ∈ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_37 : (37 : ℕ) ∉ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_37 : D2InvAtPrime (144 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_41 : ∀ q' ∈ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_41 : (41 : ℕ) ∉ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_41 : D2InvAtPrime (144 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_43 : ∀ q' ∈ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_43 : (43 : ℕ) ∉ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_43 : D2InvAtPrime (144 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_47 : ∀ q' ∈ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_47 : (47 : ℕ) ∉ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_47 : D2InvAtPrime (144 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_53 : ∀ q' ∈ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_53 : (53 : ℕ) ∉ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_53 : D2InvAtPrime (144 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_59 : ∀ q' ∈ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_59 : (59 : ℕ) ∉ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_59 : D2InvAtPrime (144 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_61 : ∀ q' ∈ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_61 : (61 : ℕ) ∉ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_61 : D2InvAtPrime (144 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_67 : ∀ q' ∈ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_67 : (67 : ℕ) ∉ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_67 : D2InvAtPrime (144 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_71 : ∀ q' ∈ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_71 : (71 : ℕ) ∉ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_71 : D2InvAtPrime (144 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_73 : ∀ q' ∈ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_73 : (73 : ℕ) ∉ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_73 : D2InvAtPrime (144 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_79 : ∀ q' ∈ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_79 : (79 : ℕ) ∉ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_79 : D2InvAtPrime (144 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_83 : ∀ q' ∈ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_83 : (83 : ℕ) ∉ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_83 : D2InvAtPrime (144 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_89 : ∀ q' ∈ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_89 : (89 : ℕ) ∉ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_89 : D2InvAtPrime (144 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_97 : ∀ q' ∈ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_97 : (97 : ℕ) ∉ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_97 : D2InvAtPrime (144 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_101 : ∀ q' ∈ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_101 : (101 : ℕ) ∉ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_101 : D2InvAtPrime (144 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_103 : ∀ q' ∈ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_103 : (103 : ℕ) ∉ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_103 : D2InvAtPrime (144 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_107 : ∀ q' ∈ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_107 : (107 : ℕ) ∉ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_107 : D2InvAtPrime (144 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_109 : ∀ q' ∈ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_109 : (109 : ℕ) ∉ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3}))))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_109 : D2InvAtPrime (144 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_113 : ∀ q' ∈ (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_113 : (113 : ℕ) ∉ (insert 127 (insert 131 (insert 137 (insert 139 ({2, 3})))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_113 : D2InvAtPrime (144 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_127 : ∀ q' ∈ (insert 131 (insert 137 (insert 139 ({2, 3}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_127 : (127 : ℕ) ∉ (insert 131 (insert 137 (insert 139 ({2, 3}))) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_127 : D2InvAtPrime (144 : ℤ) 127 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_131 : ∀ q' ∈ (insert 137 (insert 139 ({2, 3})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_131 : (131 : ℕ) ∉ (insert 137 (insert 139 ({2, 3})) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_131 : D2InvAtPrime (144 : ℤ) 131 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_137 : ∀ q' ∈ (insert 139 ({2, 3}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_137 : (137 : ℕ) ∉ (insert 139 ({2, 3}) : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_137 : D2InvAtPrime (144 : ℤ) 137 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP112_hundredfortyfour_139 : ∀ q' ∈ ({2, 3} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm112_hundredfortyfour_139 : (139 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have hD2112_hundredfortyfour_139 : D2InvAtPrime (144 : ℤ) 139 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredfortyfour_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm112_hundredfortyfour_5 hP112_hundredfortyfour_5 hD2112_hundredfortyfour_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm112_hundredfortyfour_7 hP112_hundredfortyfour_7 hD2112_hundredfortyfour_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm112_hundredfortyfour_11 hP112_hundredfortyfour_11 hD2112_hundredfortyfour_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm112_hundredfortyfour_13 hP112_hundredfortyfour_13 hD2112_hundredfortyfour_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm112_hundredfortyfour_17 hP112_hundredfortyfour_17 hD2112_hundredfortyfour_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm112_hundredfortyfour_19 hP112_hundredfortyfour_19 hD2112_hundredfortyfour_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm112_hundredfortyfour_23 hP112_hundredfortyfour_23 hD2112_hundredfortyfour_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm112_hundredfortyfour_29 hP112_hundredfortyfour_29 hD2112_hundredfortyfour_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm112_hundredfortyfour_31 hP112_hundredfortyfour_31 hD2112_hundredfortyfour_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm112_hundredfortyfour_37 hP112_hundredfortyfour_37 hD2112_hundredfortyfour_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm112_hundredfortyfour_41 hP112_hundredfortyfour_41 hD2112_hundredfortyfour_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm112_hundredfortyfour_43 hP112_hundredfortyfour_43 hD2112_hundredfortyfour_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm112_hundredfortyfour_47 hP112_hundredfortyfour_47 hD2112_hundredfortyfour_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm112_hundredfortyfour_53 hP112_hundredfortyfour_53 hD2112_hundredfortyfour_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm112_hundredfortyfour_59 hP112_hundredfortyfour_59 hD2112_hundredfortyfour_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm112_hundredfortyfour_61 hP112_hundredfortyfour_61 hD2112_hundredfortyfour_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm112_hundredfortyfour_67 hP112_hundredfortyfour_67 hD2112_hundredfortyfour_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm112_hundredfortyfour_71 hP112_hundredfortyfour_71 hD2112_hundredfortyfour_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm112_hundredfortyfour_73 hP112_hundredfortyfour_73 hD2112_hundredfortyfour_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm112_hundredfortyfour_79 hP112_hundredfortyfour_79 hD2112_hundredfortyfour_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm112_hundredfortyfour_83 hP112_hundredfortyfour_83 hD2112_hundredfortyfour_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm112_hundredfortyfour_89 hP112_hundredfortyfour_89 hD2112_hundredfortyfour_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm112_hundredfortyfour_97 hP112_hundredfortyfour_97 hD2112_hundredfortyfour_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm112_hundredfortyfour_101 hP112_hundredfortyfour_101 hD2112_hundredfortyfour_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm112_hundredfortyfour_103 hP112_hundredfortyfour_103 hD2112_hundredfortyfour_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm112_hundredfortyfour_107 hP112_hundredfortyfour_107 hD2112_hundredfortyfour_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm112_hundredfortyfour_109 hP112_hundredfortyfour_109 hD2112_hundredfortyfour_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm112_hundredfortyfour_113 hP112_hundredfortyfour_113 hD2112_hundredfortyfour_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 127) (by norm_num) hnm112_hundredfortyfour_127 hP112_hundredfortyfour_127 hD2112_hundredfortyfour_127, deltaSumOver_insert_prime (by norm_num : Nat.Prime 131) (by norm_num) hnm112_hundredfortyfour_131 hP112_hundredfortyfour_131 hD2112_hundredfortyfour_131, deltaSumOver_insert_prime (by norm_num : Nat.Prime 137) (by norm_num) hnm112_hundredfortyfour_137 hP112_hundredfortyfour_137 hD2112_hundredfortyfour_137, deltaSumOver_insert_prime (by norm_num : Nat.Prime 139) (by norm_num) hnm112_hundredfortyfour_139 hP112_hundredfortyfour_139 hD2112_hundredfortyfour_139, deltaSumOver_hundredfortyfour_2_3]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 144`** (`yB = 144`, value `10968089691486249345832290257236413152691212997252004930441469793143624489305860492333839214318948050972656778215074303673 / 27583928442471758553558130523534485152928277712750340378391853501508140448257659412696141458522296549723355480064000000000` > 0). -/
theorem deltaBasePosFour_hundredfortyfour : DeltaBasePosFour (144 : ℤ) := by
  refine ⟨144, by norm_num, ?_⟩
  rw [deltaSumOver_hundredfortyfour_primeSetUpTo_144]
  norm_num

/-- `padicValRat 3 (144 : ℚ) = 2`, witness prime `3` for `HrAll`. -/
theorem padicValRat_3_hundredfortyfour : padicValRat 3 (144 : ℚ) = 2 := by
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]
  have hrval : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  rw [show (144 : ℚ) = (2 ^ 4) * (3 ^ 2) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 144` discharged** (witness prime 3, valuation `2`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredfortyfour : HrAll (144 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inr padicValRat_3_hundredfortyfour⟩

/-- **Master-route corollary at `k = 144`: `(A 144).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 144`, `AbcConjecture`, and `HTADFour 144`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredfortyfour_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (144 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (144 : ℤ)) :
    (A (144 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨72, by norm_num⟩ hrAll_hundredfortyfour deltaBasePosFour_hundredfortyfour hU habc hhtad
end ProofGen.Erdos479
