module

public import ProofGen.Erdos479.Phase312DeltaOddBatchThree
public import ProofGen.Erdos479.Phase115MoreK15
public import ProofGen.Erdos479.Phase116MoreK16
public import ProofGen.Erdos479.Phase117MoreK17
public import ProofGen.Erdos479.Phase118MoreK18
public import ProofGen.Erdos479.Phase119MoreK19
public import ProofGen.Erdos479.Phase120MoreK20
public import ProofGen.Erdos479.Phase121MoreK21
public import ProofGen.Erdos479.Phase122MoreK22
public import ProofGen.Erdos479.Phase123MoreK23

/-!
# Erdős Problem 479: Phase 313 — odd batch `k = 43, 45, …, 65`

Phase 309's square descent `deltaSumOver_mul_four_of_sqfInt_ne`
(`Phase309DeltaMoreK.lean:155`) reads: when `sqfInt k ≠ 1` and
`sqfInt k ≠ -1`,

```
deltaSumOver (4 * k) P = deltaSumOver k P,
```

so a finite base check at `4 * k` descends to `k`.  Phase 312 turned this
into the odd-`k` extension `k = 33, 35, 37, 39, 41`; this file continues it
with the eleven odd values below.  Every source instance was re-verified in
the tree (declaration name and statement):

| `k` | `4 * k` | `DeltaBasePosFour (4 * k)` / `HrAll (4 * k)` | file |
|-----|---------|----------------------------------------------|------|
| `43` | `172` | `deltaBasePosFour_hundredseventytwo` / `hrAll_hundredseventytwo` | `Phase115MoreK15` |
| `45` | `180` | `deltaBasePosFour_hundredeighty` / `hrAll_hundredeighty` | `Phase116MoreK16` |
| `47` | `188` | `deltaBasePosFour_hundredeightyeight188` / `hrAll_hundredeightyeight188` | `Phase117MoreK17` |
| `51` | `204` | `deltaBasePosFour_twohundredfour` / `hrAll_twohundredfour` | `Phase118MoreK18` |
| `53` | `212` | `deltaBasePosFour_twohundredtwelve` / `hrAll_twohundredtwelve` | `Phase119MoreK19` |
| `55` | `220` | `deltaBasePosFour_twohundredtwenty` / `hrAll_twohundredtwenty` | `Phase119MoreK19` |
| `57` | `228` | `deltaBasePosFour_twohundredtwentyeight` / `hrAll_twohundredtwentyeight` | `Phase120MoreK20` |
| `59` | `236` | `deltaBasePosFour_twohundredthirtysix` / `hrAll_twohundredthirtysix` | `Phase121MoreK21` |
| `61` | `244` | `deltaBasePosFour_twohundredfortyfour` / `hrAll_twohundredfortyfour` | `Phase122MoreK22` |
| `63` | `252` | `deltaBasePosFour_twohundredfiftytwo` / `hrAll_twohundredfiftytwo` | `Phase122MoreK22` |
| `65` | `260` | `deltaBasePosFour_twohundredsixty` / `hrAll_twohundredsixty` | `Phase123MoreK23` |

Naming correction recorded during verification: the `188` instance is
`deltaBasePosFour_hundredeightyeight188` (the suffix `188` distinguishes it
from `deltaBasePosFour_hundredeightyeight : DeltaBasePosFour 178` in
`Phase116MoreK16`).

**Squarefree kernels.** For every `k` in the batch `sqfInt k` is neither
`1` nor `-1`, so the descent applies:

* `k = 43, 47, 53, 59, 61` are prime, `k = 51 = 3 · 17`,
  `k = 55 = 5 · 11`, `k = 57 = 3 · 19`, `k = 65 = 5 · 13` are squarefree,
  so `sqfInt k = k`;
* `k = 45 = 5 · 3 ^ 2` has `sqfInt 45 = sqfInt 5 = 5`;
* `k = 63 = 7 · 3 ^ 2` has `sqfInt 63 = sqfInt 7 = 7`.

No value is skipped: each `4 * k` instance is proved and each `sqfInt k` is
neither `1` nor `-1`.  For each `k` we also record `HrAll k`, obtained from
`HrAll (4 * k)` by Phase 312's no-odd-prime square invariance
`hrAll_of_hrAll_mul_four312` (`4 = 2 ^ 2`), and assemble
`SectorSplitHypFour k` via Phase 298's unconditional sector split
`sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond`.

**Scope.** These are concrete instances only.  This file proves no general
`DeltaBasePosFour`, no infinitude of any `A k`, and resolves no open
hypothesis.  Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## Generic square-descent helper for `DeltaBasePosFour` -/

/-- **Square descent for `DeltaBasePosFour`.**  If `sqfInt k ≠ ±1` and the
finite base check is proved at `4 * k`, it descends to `k`: the cutoff
`yB ≥ max 2 (4 * k).natAbs` is legal for `k` as well, and positivity
transfers along `deltaSumOver (4 * k) P = deltaSumOver k P`. -/
theorem deltaBasePosFour_of_mul_four_of_sqfInt_ne {k : ℤ}
    (h1 : sqfInt k ≠ 1) (h2 : sqfInt k ≠ -1) (h : DeltaBasePosFour (4 * k)) :
    DeltaBasePosFour k := by
  obtain ⟨yB, hyB, hpos⟩ := h
  have h4 : (4 * k).natAbs = 4 * k.natAbs := by
    rw [Int.natAbs_mul]
    norm_num
  refine ⟨yB, ?_, ?_⟩
  · rw [h4] at hyB
    have hk : k.natAbs ≤ 4 * k.natAbs := by omega
    exact le_trans (max_le_max (le_refl 2) hk) hyB
  · rw [deltaSumOver_mul_four_of_sqfInt_ne (P := primeSetUpTo yB) h1 h2] at hpos
    exact hpos

/-! ## `sqfInt` of the batch values -/

theorem sqfInt_fortythree313 : sqfInt (43 : ℤ) = 43 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 43).squarefree)

theorem sqfInt_fortyfive313 : sqfInt (45 : ℤ) = 5 := by
  rw [show (45 : ℤ) = 5 * 3 ^ 2 by norm_num,
    sqfInt_mul_sq (d := 5) (t := 3) (by norm_num), sqfInt_five309]

theorem sqfInt_fortyseven313 : sqfInt (47 : ℤ) = 47 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 47).squarefree)

theorem squarefree_fiftyone313 : Squarefree (51 : ℕ) := by
  rw [show (51 : ℕ) = 3 * 17 by norm_num]
  exact (Nat.squarefree_mul (by norm_num)).mpr
    ⟨(by norm_num : Nat.Prime 3).squarefree,
      (by norm_num : Nat.Prime 17).squarefree⟩

theorem sqfInt_fiftyone313 : sqfInt (51 : ℤ) = 51 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree_fiftyone313)

theorem sqfInt_fiftythree313 : sqfInt (53 : ℤ) = 53 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 53).squarefree)

theorem squarefree_fiftyfive313 : Squarefree (55 : ℕ) := by
  rw [show (55 : ℕ) = 5 * 11 by norm_num]
  exact (Nat.squarefree_mul (by norm_num)).mpr
    ⟨(by norm_num : Nat.Prime 5).squarefree,
      (by norm_num : Nat.Prime 11).squarefree⟩

theorem sqfInt_fiftyfive313 : sqfInt (55 : ℤ) = 55 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree_fiftyfive313)

theorem squarefree_fiftyseven313 : Squarefree (57 : ℕ) := by
  rw [show (57 : ℕ) = 3 * 19 by norm_num]
  exact (Nat.squarefree_mul (by norm_num)).mpr
    ⟨(by norm_num : Nat.Prime 3).squarefree,
      (by norm_num : Nat.Prime 19).squarefree⟩

theorem sqfInt_fiftyseven313 : sqfInt (57 : ℤ) = 57 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree_fiftyseven313)

theorem sqfInt_fiftynine313 : sqfInt (59 : ℤ) = 59 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 59).squarefree)

theorem sqfInt_sixtyone313 : sqfInt (61 : ℤ) = 61 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 61).squarefree)

theorem sqfInt_seven313 : sqfInt (7 : ℤ) = 7 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 7).squarefree)

theorem sqfInt_sixtythree313 : sqfInt (63 : ℤ) = 7 := by
  rw [show (63 : ℤ) = 7 * 3 ^ 2 by norm_num,
    sqfInt_mul_sq (d := 7) (t := 3) (by norm_num), sqfInt_seven313]

theorem squarefree_sixtyfive313 : Squarefree (65 : ℕ) := by
  rw [show (65 : ℕ) = 5 * 13 by norm_num]
  exact (Nat.squarefree_mul (by norm_num)).mpr
    ⟨(by norm_num : Nat.Prime 5).squarefree,
      (by norm_num : Nat.Prime 13).squarefree⟩

theorem sqfInt_sixtyfive313 : sqfInt (65 : ℤ) = 65 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree_sixtyfive313)

/-! ## `k = 43` -/

theorem hrAll_fortythree313 : HrAll (43 : ℤ) :=
  hrAll_of_hrAll_mul_four312
    (by rw [show (43 : ℤ) * 4 = 172 by norm_num]; exact hrAll_hundredseventytwo)

theorem deltaBasePosFour_fortythree : DeltaBasePosFour (43 : ℤ) :=
  deltaBasePosFour_of_mul_four_of_sqfInt_ne
    (by rw [sqfInt_fortythree313]; norm_num)
    (by rw [sqfInt_fortythree313]; norm_num)
    (by rw [show (4 : ℤ) * 43 = 172 by norm_num]; exact deltaBasePosFour_hundredseventytwo)

theorem sectorSplitHypFour_fortythree : SectorSplitHypFour (43 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_fortythree313 deltaBasePosFour_fortythree

/-! ## `k = 45` -/

theorem hrAll_fortyfive313 : HrAll (45 : ℤ) :=
  hrAll_of_hrAll_mul_four312
    (by rw [show (45 : ℤ) * 4 = 180 by norm_num]; exact hrAll_hundredeighty)

theorem deltaBasePosFour_fortyfive : DeltaBasePosFour (45 : ℤ) :=
  deltaBasePosFour_of_mul_four_of_sqfInt_ne
    (by rw [sqfInt_fortyfive313]; norm_num)
    (by rw [sqfInt_fortyfive313]; norm_num)
    (by rw [show (4 : ℤ) * 45 = 180 by norm_num]; exact deltaBasePosFour_hundredeighty)

theorem sectorSplitHypFour_fortyfive : SectorSplitHypFour (45 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_fortyfive313 deltaBasePosFour_fortyfive

/-! ## `k = 47` -/

theorem hrAll_fortyseven313 : HrAll (47 : ℤ) :=
  hrAll_of_hrAll_mul_four312
    (by rw [show (47 : ℤ) * 4 = 188 by norm_num]; exact hrAll_hundredeightyeight188)

theorem deltaBasePosFour_fortyseven : DeltaBasePosFour (47 : ℤ) :=
  deltaBasePosFour_of_mul_four_of_sqfInt_ne
    (by rw [sqfInt_fortyseven313]; norm_num)
    (by rw [sqfInt_fortyseven313]; norm_num)
    (by rw [show (4 : ℤ) * 47 = 188 by norm_num]; exact deltaBasePosFour_hundredeightyeight188)

theorem sectorSplitHypFour_fortyseven : SectorSplitHypFour (47 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_fortyseven313 deltaBasePosFour_fortyseven

/-! ## `k = 51` -/

theorem hrAll_fiftyone313 : HrAll (51 : ℤ) :=
  hrAll_of_hrAll_mul_four312
    (by rw [show (51 : ℤ) * 4 = 204 by norm_num]; exact hrAll_twohundredfour)

theorem deltaBasePosFour_fiftyone : DeltaBasePosFour (51 : ℤ) :=
  deltaBasePosFour_of_mul_four_of_sqfInt_ne
    (by rw [sqfInt_fiftyone313]; norm_num)
    (by rw [sqfInt_fiftyone313]; norm_num)
    (by rw [show (4 : ℤ) * 51 = 204 by norm_num]; exact deltaBasePosFour_twohundredfour)

theorem sectorSplitHypFour_fiftyone : SectorSplitHypFour (51 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_fiftyone313 deltaBasePosFour_fiftyone

/-! ## `k = 53` -/

theorem hrAll_fiftythree313 : HrAll (53 : ℤ) :=
  hrAll_of_hrAll_mul_four312
    (by rw [show (53 : ℤ) * 4 = 212 by norm_num]; exact hrAll_twohundredtwelve)

theorem deltaBasePosFour_fiftythree : DeltaBasePosFour (53 : ℤ) :=
  deltaBasePosFour_of_mul_four_of_sqfInt_ne
    (by rw [sqfInt_fiftythree313]; norm_num)
    (by rw [sqfInt_fiftythree313]; norm_num)
    (by rw [show (4 : ℤ) * 53 = 212 by norm_num]; exact deltaBasePosFour_twohundredtwelve)

theorem sectorSplitHypFour_fiftythree : SectorSplitHypFour (53 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_fiftythree313 deltaBasePosFour_fiftythree

/-! ## `k = 55` -/

theorem hrAll_fiftyfive313 : HrAll (55 : ℤ) :=
  hrAll_of_hrAll_mul_four312
    (by rw [show (55 : ℤ) * 4 = 220 by norm_num]; exact hrAll_twohundredtwenty)

theorem deltaBasePosFour_fiftyfive : DeltaBasePosFour (55 : ℤ) :=
  deltaBasePosFour_of_mul_four_of_sqfInt_ne
    (by rw [sqfInt_fiftyfive313]; norm_num)
    (by rw [sqfInt_fiftyfive313]; norm_num)
    (by rw [show (4 : ℤ) * 55 = 220 by norm_num]; exact deltaBasePosFour_twohundredtwenty)

theorem sectorSplitHypFour_fiftyfive : SectorSplitHypFour (55 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_fiftyfive313 deltaBasePosFour_fiftyfive

/-! ## `k = 57` -/

theorem hrAll_fiftyseven313 : HrAll (57 : ℤ) :=
  hrAll_of_hrAll_mul_four312
    (by rw [show (57 : ℤ) * 4 = 228 by norm_num]; exact hrAll_twohundredtwentyeight)

theorem deltaBasePosFour_fiftyseven : DeltaBasePosFour (57 : ℤ) :=
  deltaBasePosFour_of_mul_four_of_sqfInt_ne
    (by rw [sqfInt_fiftyseven313]; norm_num)
    (by rw [sqfInt_fiftyseven313]; norm_num)
    (by rw [show (4 : ℤ) * 57 = 228 by norm_num]; exact deltaBasePosFour_twohundredtwentyeight)

theorem sectorSplitHypFour_fiftyseven : SectorSplitHypFour (57 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_fiftyseven313 deltaBasePosFour_fiftyseven

/-! ## `k = 59` -/

theorem hrAll_fiftynine313 : HrAll (59 : ℤ) :=
  hrAll_of_hrAll_mul_four312
    (by rw [show (59 : ℤ) * 4 = 236 by norm_num]; exact hrAll_twohundredthirtysix)

theorem deltaBasePosFour_fiftynine : DeltaBasePosFour (59 : ℤ) :=
  deltaBasePosFour_of_mul_four_of_sqfInt_ne
    (by rw [sqfInt_fiftynine313]; norm_num)
    (by rw [sqfInt_fiftynine313]; norm_num)
    (by rw [show (4 : ℤ) * 59 = 236 by norm_num]; exact deltaBasePosFour_twohundredthirtysix)

theorem sectorSplitHypFour_fiftynine : SectorSplitHypFour (59 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_fiftynine313 deltaBasePosFour_fiftynine

/-! ## `k = 61` -/

theorem hrAll_sixtyone313 : HrAll (61 : ℤ) :=
  hrAll_of_hrAll_mul_four312
    (by rw [show (61 : ℤ) * 4 = 244 by norm_num]; exact hrAll_twohundredfortyfour)

theorem deltaBasePosFour_sixtyone : DeltaBasePosFour (61 : ℤ) :=
  deltaBasePosFour_of_mul_four_of_sqfInt_ne
    (by rw [sqfInt_sixtyone313]; norm_num)
    (by rw [sqfInt_sixtyone313]; norm_num)
    (by rw [show (4 : ℤ) * 61 = 244 by norm_num]; exact deltaBasePosFour_twohundredfortyfour)

theorem sectorSplitHypFour_sixtyone : SectorSplitHypFour (61 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_sixtyone313 deltaBasePosFour_sixtyone

/-! ## `k = 63` -/

theorem hrAll_sixtythree313 : HrAll (63 : ℤ) :=
  hrAll_of_hrAll_mul_four312
    (by rw [show (63 : ℤ) * 4 = 252 by norm_num]; exact hrAll_twohundredfiftytwo)

theorem deltaBasePosFour_sixtythree : DeltaBasePosFour (63 : ℤ) :=
  deltaBasePosFour_of_mul_four_of_sqfInt_ne
    (by rw [sqfInt_sixtythree313]; norm_num)
    (by rw [sqfInt_sixtythree313]; norm_num)
    (by rw [show (4 : ℤ) * 63 = 252 by norm_num]; exact deltaBasePosFour_twohundredfiftytwo)

theorem sectorSplitHypFour_sixtythree : SectorSplitHypFour (63 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_sixtythree313 deltaBasePosFour_sixtythree

/-! ## `k = 65` -/

theorem hrAll_sixtyfive313 : HrAll (65 : ℤ) :=
  hrAll_of_hrAll_mul_four312
    (by rw [show (65 : ℤ) * 4 = 260 by norm_num]; exact hrAll_twohundredsixty)

theorem deltaBasePosFour_sixtyfive : DeltaBasePosFour (65 : ℤ) :=
  deltaBasePosFour_of_mul_four_of_sqfInt_ne
    (by rw [sqfInt_sixtyfive313]; norm_num)
    (by rw [sqfInt_sixtyfive313]; norm_num)
    (by rw [show (4 : ℤ) * 65 = 260 by norm_num]; exact deltaBasePosFour_twohundredsixty)

theorem sectorSplitHypFour_sixtyfive : SectorSplitHypFour (65 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_sixtyfive313 deltaBasePosFour_sixtyfive

end ProofGen.Erdos479
