module

public import ProofGen.Erdos479.Phase311DeltaOddBatch
public import ProofGen.Erdos479.Phase111MoreK11
public import ProofGen.Erdos479.Phase112MoreK12
public import ProofGen.Erdos479.Phase113MoreK13
public import ProofGen.Erdos479.Phase114MoreK14

/-!
# Erdős Problem 479: Phase 312 — odd batch `k = 33, 35, 37, 39, 41`

Phase 311 applied the square descent `deltaSumOver_mul_four_of_sqfInt_ne`
(`Phase309DeltaMoreK.lean:155`) to odd values whose `4 * k` instance was
already proved.  This file continues that odd-`k` extension; every source
instance below was re-verified in the tree:

| `k` | source instance `4 * k` | file |
|-----|-------------------------|------|
| `33` | `deltaBasePosFour_hundredthirtytwo` (`DeltaBasePosFour 132`) | `Phase111MoreK11` |
| `35` | `deltaBasePosFour_hundredforty` (`DeltaBasePosFour 140`) | `Phase112MoreK12` |
| `37` | `deltaBasePosFour_hundredfortyeight` (`DeltaBasePosFour 148`) | `Phase113MoreK13` |
| `39` | `deltaBasePosFour_hundredfiftysix` (`DeltaBasePosFour 156`) | `Phase114MoreK14` |
| `41` | `deltaBasePosFour_hundredsixtyfour` (`DeltaBasePosFour 164`) | `Phase114MoreK14` |

Each `k` is squarefree, so `sqfInt k = k ∉ {1, -1}` and the descent
applies: the witness cutoff `yB ≥ 4 * k ≥ k` of the even instance is
already a legal cutoff for `k`, and positivity transfers along
`deltaSumOver k P = deltaSumOver (4 * k) P`.

For each `k` we also record `HrAll k`, obtained from the even instance
`HrAll (4 * k)` by the no-odd-prime square invariance
`hrAll_mul_sq_iff_of_no_odd_dvd` (`4 = 2 ^ 2`), and assemble
`SectorSplitHypFour k` via Phase 298's unconditional sector split
`sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond`.

## The blocked value `k = 25`

`25 = 5 ^ 2` has `sqfInt 25 = 1` (Phase 311's `sqfInt_twentyfive311`),
exactly the exception where the square descent fails (the counterexample
is `k = 1` versus `k = 4`).  The remaining routes are also blocked:

* Fourth-power descent (`deltaBasePosFour_of_mul_pow_four`) needs a
  proved `DeltaBasePosFour (25 * s ^ 4)` for some `s ≠ 0`.  For `s = 1`
  this is `25` itself (circular); for `s ≥ 2` the value `25 * s ^ 4`
  has odd part divisible by `25`, so it matches neither a proved even
  instance (`4 * k ≤ 264` range: `25 * 16 = 400` is not in the tree) nor
  the parametric families `2 * 3 ^ e` / `2 ^ s * 3` (odd part a power
  of `3`).
* A direct kernel computation of `deltaSumOver 25 (primeSetUpTo yB)` is
  infeasible: `yB ≥ 25` already forces nine primes, i.e. `2 ^ 18`
  `arithC` terms.
* `DeltaBasePosFour 100` exists, but the square descent from `100` back
  to `25` is precisely the unavailable step.

So `k = 25` is left open here, with the obstruction recorded.

**Scope.** These are concrete instances only.  This file proves no general
`DeltaBasePosFour`, no infinitude of any `A k`, and resolves no open
hypothesis.  Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## Squarefree kernels of the batch values -/

theorem squarefree_thirtythree312 : Squarefree (33 : ℕ) := by
  rw [show (33 : ℕ) = 3 * 11 by norm_num]
  exact (Nat.squarefree_mul (by norm_num)).mpr
    ⟨(by norm_num : Nat.Prime 3).squarefree,
      (by norm_num : Nat.Prime 11).squarefree⟩

theorem squarefree_thirtyfive312 : Squarefree (35 : ℕ) := by
  rw [show (35 : ℕ) = 5 * 7 by norm_num]
  exact (Nat.squarefree_mul (by norm_num)).mpr
    ⟨(by norm_num : Nat.Prime 5).squarefree,
      (by norm_num : Nat.Prime 7).squarefree⟩

theorem squarefree_thirtyseven312 : Squarefree (37 : ℕ) :=
  (by norm_num : Nat.Prime 37).squarefree

theorem squarefree_thirtynine312 : Squarefree (39 : ℕ) := by
  rw [show (39 : ℕ) = 3 * 13 by norm_num]
  exact (Nat.squarefree_mul (by norm_num)).mpr
    ⟨(by norm_num : Nat.Prime 3).squarefree,
      (by norm_num : Nat.Prime 13).squarefree⟩

theorem squarefree_fortyone312 : Squarefree (41 : ℕ) :=
  (by norm_num : Nat.Prime 41).squarefree

/-! ## `sqfInt` of the batch values -/

theorem sqfInt_thirtythree312 : sqfInt (33 : ℤ) = 33 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree_thirtythree312)

theorem sqfInt_thirtythree312_ne_one : sqfInt (33 : ℤ) ≠ 1 := by
  rw [sqfInt_thirtythree312]; norm_num

theorem sqfInt_thirtythree312_ne_neg_one : sqfInt (33 : ℤ) ≠ -1 := by
  rw [sqfInt_thirtythree312]; norm_num

theorem sqfInt_thirtyfive312 : sqfInt (35 : ℤ) = 35 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree_thirtyfive312)

theorem sqfInt_thirtyfive312_ne_one : sqfInt (35 : ℤ) ≠ 1 := by
  rw [sqfInt_thirtyfive312]; norm_num

theorem sqfInt_thirtyfive312_ne_neg_one : sqfInt (35 : ℤ) ≠ -1 := by
  rw [sqfInt_thirtyfive312]; norm_num

theorem sqfInt_thirtyseven312 : sqfInt (37 : ℤ) = 37 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree_thirtyseven312)

theorem sqfInt_thirtyseven312_ne_one : sqfInt (37 : ℤ) ≠ 1 := by
  rw [sqfInt_thirtyseven312]; norm_num

theorem sqfInt_thirtyseven312_ne_neg_one : sqfInt (37 : ℤ) ≠ -1 := by
  rw [sqfInt_thirtyseven312]; norm_num

theorem sqfInt_thirtynine312 : sqfInt (39 : ℤ) = 39 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree_thirtynine312)

theorem sqfInt_thirtynine312_ne_one : sqfInt (39 : ℤ) ≠ 1 := by
  rw [sqfInt_thirtynine312]; norm_num

theorem sqfInt_thirtynine312_ne_neg_one : sqfInt (39 : ℤ) ≠ -1 := by
  rw [sqfInt_thirtynine312]; norm_num

theorem sqfInt_fortyone312 : sqfInt (41 : ℤ) = 41 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree_fortyone312)

theorem sqfInt_fortyone312_ne_one : sqfInt (41 : ℤ) ≠ 1 := by
  rw [sqfInt_fortyone312]; norm_num

theorem sqfInt_fortyone312_ne_neg_one : sqfInt (41 : ℤ) ≠ -1 := by
  rw [sqfInt_fortyone312]; norm_num

/-! ## `HrAll` of the batch values, from the even instances at `4 * k` -/

/-- `HrAll` is invariant under multiplying by `4 = 2 ^ 2`: the square
factor `2` has no odd prime divisor, so `hrAll_mul_sq_iff_of_no_odd_dvd`
applies. -/
theorem hrAll_of_hrAll_mul_four312 {k : ℤ} (h : HrAll (k * 4)) : HrAll k := by
  have hodd : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ (2 : ℤ).natAbs := by
    intro r hr hr2 hd
    have hd' : r ∣ 2 := by simpa using hd
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd')
  have hiff := hrAll_mul_sq_iff_of_no_odd_dvd (k := k) (t := (2 : ℤ))
    (by norm_num) hodd
  exact hiff.mp (by simpa using h)

theorem hrAll_thirtythree312 : HrAll (33 : ℤ) :=
  hrAll_of_hrAll_mul_four312
    (by rw [show (33 : ℤ) * 4 = 132 by norm_num]; exact hrAll_hundredthirtytwo)

theorem hrAll_thirtyfive312 : HrAll (35 : ℤ) :=
  hrAll_of_hrAll_mul_four312
    (by rw [show (35 : ℤ) * 4 = 140 by norm_num]; exact hrAll_hundredforty)

theorem hrAll_thirtyseven312 : HrAll (37 : ℤ) :=
  hrAll_of_hrAll_mul_four312
    (by rw [show (37 : ℤ) * 4 = 148 by norm_num]; exact hrAll_hundredfortyeight)

theorem hrAll_thirtynine312 : HrAll (39 : ℤ) :=
  hrAll_of_hrAll_mul_four312
    (by rw [show (39 : ℤ) * 4 = 156 by norm_num]; exact hrAll_hundredfiftysix)

theorem hrAll_fortyone312 : HrAll (41 : ℤ) :=
  hrAll_of_hrAll_mul_four312
    (by rw [show (41 : ℤ) * 4 = 164 by norm_num]; exact hrAll_hundredsixtyfour)

/-! ## `DeltaBasePosFour` by square descent from `4 * k` -/

/-- **Finite base check at `k = 33`**, descended from `DeltaBasePosFour 132`
(`132 = 4 · 33`) using `deltaSumOver_mul_four_of_sqfInt_ne`. -/
theorem deltaBasePosFour_thirtythree : DeltaBasePosFour (33 : ℤ) := by
  obtain ⟨yB, hyB, hpos⟩ := deltaBasePosFour_hundredthirtytwo
  refine ⟨yB, ?_, ?_⟩
  · have h132 : (132 : ℤ).natAbs = 132 := by norm_num
    have h33 : (33 : ℤ).natAbs = 33 := by norm_num
    rw [h33] at *
    omega
  · rw [← deltaSumOver_mul_four_of_sqfInt_ne (P := primeSetUpTo yB)
      sqfInt_thirtythree312_ne_one sqfInt_thirtythree312_ne_neg_one]
    exact hpos

/-- **Finite base check at `k = 35`**, descended from `DeltaBasePosFour 140`
(`140 = 4 · 35`). -/
theorem deltaBasePosFour_thirtyfive : DeltaBasePosFour (35 : ℤ) := by
  obtain ⟨yB, hyB, hpos⟩ := deltaBasePosFour_hundredforty
  refine ⟨yB, ?_, ?_⟩
  · have h140 : (140 : ℤ).natAbs = 140 := by norm_num
    have h35 : (35 : ℤ).natAbs = 35 := by norm_num
    rw [h35] at *
    omega
  · rw [← deltaSumOver_mul_four_of_sqfInt_ne (P := primeSetUpTo yB)
      sqfInt_thirtyfive312_ne_one sqfInt_thirtyfive312_ne_neg_one]
    exact hpos

/-- **Finite base check at `k = 37`**, descended from `DeltaBasePosFour 148`
(`148 = 4 · 37`). -/
theorem deltaBasePosFour_thirtyseven : DeltaBasePosFour (37 : ℤ) := by
  obtain ⟨yB, hyB, hpos⟩ := deltaBasePosFour_hundredfortyeight
  refine ⟨yB, ?_, ?_⟩
  · have h148 : (148 : ℤ).natAbs = 148 := by norm_num
    have h37 : (37 : ℤ).natAbs = 37 := by norm_num
    rw [h37] at *
    omega
  · rw [← deltaSumOver_mul_four_of_sqfInt_ne (P := primeSetUpTo yB)
      sqfInt_thirtyseven312_ne_one sqfInt_thirtyseven312_ne_neg_one]
    exact hpos

/-- **Finite base check at `k = 39`**, descended from `DeltaBasePosFour 156`
(`156 = 4 · 39`). -/
theorem deltaBasePosFour_thirtynine : DeltaBasePosFour (39 : ℤ) := by
  obtain ⟨yB, hyB, hpos⟩ := deltaBasePosFour_hundredfiftysix
  refine ⟨yB, ?_, ?_⟩
  · have h156 : (156 : ℤ).natAbs = 156 := by norm_num
    have h39 : (39 : ℤ).natAbs = 39 := by norm_num
    rw [h39] at *
    omega
  · rw [← deltaSumOver_mul_four_of_sqfInt_ne (P := primeSetUpTo yB)
      sqfInt_thirtynine312_ne_one sqfInt_thirtynine312_ne_neg_one]
    exact hpos

/-- **Finite base check at `k = 41`**, descended from `DeltaBasePosFour 164`
(`164 = 4 · 41`). -/
theorem deltaBasePosFour_fortyone : DeltaBasePosFour (41 : ℤ) := by
  obtain ⟨yB, hyB, hpos⟩ := deltaBasePosFour_hundredsixtyfour
  refine ⟨yB, ?_, ?_⟩
  · have h164 : (164 : ℤ).natAbs = 164 := by norm_num
    have h41 : (41 : ℤ).natAbs = 41 := by norm_num
    rw [h41] at *
    omega
  · rw [← deltaSumOver_mul_four_of_sqfInt_ne (P := primeSetUpTo yB)
      sqfInt_fortyone312_ne_one sqfInt_fortyone312_ne_neg_one]
    exact hpos

/-! ## `SectorSplitHypFour` from `HrAll` and `DeltaBasePosFour` -/

theorem sectorSplitHypFour_thirtythree : SectorSplitHypFour (33 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_thirtythree312 deltaBasePosFour_thirtythree

theorem sectorSplitHypFour_thirtyfive : SectorSplitHypFour (35 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_thirtyfive312 deltaBasePosFour_thirtyfive

theorem sectorSplitHypFour_thirtyseven : SectorSplitHypFour (37 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_thirtyseven312 deltaBasePosFour_thirtyseven

theorem sectorSplitHypFour_thirtynine : SectorSplitHypFour (39 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_thirtynine312 deltaBasePosFour_thirtynine

theorem sectorSplitHypFour_fortyone : SectorSplitHypFour (41 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_fortyone312 deltaBasePosFour_fortyone

end ProofGen.Erdos479
