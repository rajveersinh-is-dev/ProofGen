module

public import ProofGen.Erdos479.Phase299DeltaMulSq
public import ProofGen.Erdos479.Phase298SectorSplitGeneral
public import ProofGen.Erdos479.Phase104MoreK4
public import ProofGen.Erdos479.Phase110MoreK10
public import ProofGen.Erdos479.Phase112MoreK12
public import ProofGen.Erdos479.Phase115MoreK15
public import ProofGen.Erdos479.Phase119MoreK19
public import ProofGen.Erdos479.Phase121MoreK21

/-!
# Erdős Problem 479: Phase 301 — fourth-power descents of concrete instances

Phase 299 proved the fourth-power descent
`deltaBasePosFour_of_mul_pow_four` (`Phase299DeltaMulSq.lean:328`):

```
DeltaBasePosFour (k * s ^ 4) → DeltaBasePosFour k     (s ≠ 0)
```

and the square-invariance of `HrAll` when the square factor has no odd
prime divisor, `hrAll_mul_sq_iff_of_no_odd_dvd`.

At `s = 2` (so `s ^ 4 = 16`, `s ^ 2 = 4`) this lets us read off the odd
base `k` from each existing concrete instance at `16 * k` proved in the
Phase 102–123 batch files:

| `k`  | base instance | `16 * k` |
|------|---------------|----------|
| `3`  | `deltaBasePosFour_fortyeight`        | `48`  |
| `7`  | `deltaBasePosFour_hundredtwelve`     | `112` |
| `9`  | `deltaBasePosFour_hundredfortyfour`  | `144` |
| `11` | `deltaBasePosFour_hundredseventysix` | `176` |
| `13` | `deltaBasePosFour_twohundredeight`   | `208` |
| `15` | `deltaBasePosFour_twohundredforty`   | `240` |

Each row also yields `HrAll k` from the corresponding `HrAll (16 * k)`
(again by `hrAll_mul_sq_iff_of_no_odd_dvd`, since `4 = 2 ^ 2` has no odd
prime factor).  Together with `HrAll` and `DeltaBasePosFour` we assemble
`SectorSplitHypFour k` via the unconditional sector split
`sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond` (Phase 298).

**Scope.** These are concrete instances only.  This file proves no
general `DeltaBasePosFour`, no infinitude of any `A k`, and does not
touch any open hypothesis.  Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## Descent helpers at `s = 2` (`s ^ 4 = 16`, `s ^ 2 = 4`) -/

/-- `HrAll` is invariant under multiplying by `16 = 4 ^ 2`: the square
factor `4 = 2 ^ 2` has no odd prime divisor, so
`hrAll_mul_sq_iff_of_no_odd_dvd` applies. -/
theorem hrAll_of_hrAll_mul_sixteen {k : ℤ} (h : HrAll (k * 16)) : HrAll k := by
  have hodd : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ (4 : ℤ).natAbs := by
    intro r hr hr2 hd
    have hd4 : r ∣ 4 := by simpa using hd
    have hd2 : r ∣ 2 := by
      have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [h4] at hd4
      exact hr.dvd_of_dvd_pow hd4
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd2)
  have hiff :=
    hrAll_mul_sq_iff_of_no_odd_dvd (k := k) (t := (4 : ℤ)) (by norm_num) hodd
  exact hiff.mp (by simpa using h)

/-- `DeltaBasePosFour` descends along `16 = 2 ^ 4` by
`deltaBasePosFour_of_mul_pow_four`. -/
theorem deltaBasePosFour_of_mul_sixteen {k : ℤ} (h : DeltaBasePosFour (k * 16)) :
    DeltaBasePosFour k :=
  deltaBasePosFour_of_mul_pow_four (k := k) (s := (2 : ℤ)) (by norm_num)
    (by simpa using h)

/-! ## `k = 3` (from `48 = 3 · 2 ^ 4`) -/

/-- `HrAll 3` from `HrAll 48`.  (An equivalent statement exists upstream
as `hrAll_three249`, `Phase249Base2Instances.lean:49`; this proof avoids
importing the Phase 240 chain.) -/
theorem hrAll_three' : HrAll (3 : ℤ) :=
  hrAll_of_hrAll_mul_sixteen
    (by rw [show (3 : ℤ) * 16 = 48 by norm_num]; exact hrAll_fortyeight)

/-- `DeltaBasePosFour 3` from `DeltaBasePosFour 48 = DeltaBasePosFour (3 · 2 ^ 4)`. -/
theorem deltaBasePosFour_three : DeltaBasePosFour (3 : ℤ) :=
  deltaBasePosFour_of_mul_sixteen
    (by rw [show (3 : ℤ) * 16 = 48 by norm_num]; exact deltaBasePosFour_fortyeight)

/-- `SectorSplitHypFour 3` from `HrAll 3` and `DeltaBasePosFour 3`. -/
theorem sectorSplitHypFour_three : SectorSplitHypFour (3 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_three' deltaBasePosFour_three

/-! ## `k = 7` (from `112 = 7 · 2 ^ 4`) -/

/-- `HrAll 7` from `HrAll 112`. -/
theorem hrAll_seven301 : HrAll (7 : ℤ) :=
  hrAll_of_hrAll_mul_sixteen
    (by rw [show (7 : ℤ) * 16 = 112 by norm_num]; exact hrAll_hundredtwelve)

/-- `DeltaBasePosFour 7` from `DeltaBasePosFour 112 = DeltaBasePosFour (7 · 2 ^ 4)`. -/
theorem deltaBasePosFour_seven : DeltaBasePosFour (7 : ℤ) :=
  deltaBasePosFour_of_mul_sixteen
    (by rw [show (7 : ℤ) * 16 = 112 by norm_num]; exact deltaBasePosFour_hundredtwelve)

/-- `SectorSplitHypFour 7` from `HrAll 7` and `DeltaBasePosFour 7`. -/
theorem sectorSplitHypFour_seven : SectorSplitHypFour (7 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_seven301 deltaBasePosFour_seven

/-! ## `k = 9` (from `144 = 9 · 2 ^ 4`) -/

/-- `DeltaBasePosFour 9` from `DeltaBasePosFour 144 = DeltaBasePosFour (9 · 2 ^ 4)`.
(`HrAll 9` is already upstream as `hrAll_nine`, `Phase299DeltaMulSq.lean:55`.) -/
theorem deltaBasePosFour_nine : DeltaBasePosFour (9 : ℤ) :=
  deltaBasePosFour_of_mul_sixteen
    (by rw [show (9 : ℤ) * 16 = 144 by norm_num]; exact deltaBasePosFour_hundredfortyfour)

/-- `SectorSplitHypFour 9` from `HrAll 9` and `DeltaBasePosFour 9`. -/
theorem sectorSplitHypFour_nine : SectorSplitHypFour (9 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_nine deltaBasePosFour_nine

/-! ## `k = 11` (from `176 = 11 · 2 ^ 4`) -/

/-- `HrAll 11` from `HrAll 176`. -/
theorem hrAll_eleven301 : HrAll (11 : ℤ) :=
  hrAll_of_hrAll_mul_sixteen
    (by rw [show (11 : ℤ) * 16 = 176 by norm_num]; exact hrAll_hundredseventysix)

/-- `DeltaBasePosFour 11` from `DeltaBasePosFour 176 = DeltaBasePosFour (11 · 2 ^ 4)`. -/
theorem deltaBasePosFour_eleven : DeltaBasePosFour (11 : ℤ) :=
  deltaBasePosFour_of_mul_sixteen
    (by rw [show (11 : ℤ) * 16 = 176 by norm_num]; exact deltaBasePosFour_hundredseventysix)

/-- `SectorSplitHypFour 11` from `HrAll 11` and `DeltaBasePosFour 11`. -/
theorem sectorSplitHypFour_eleven : SectorSplitHypFour (11 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_eleven301 deltaBasePosFour_eleven

/-! ## `k = 13` (from `208 = 13 · 2 ^ 4`) -/

/-- `HrAll 13` from `HrAll 208`. -/
theorem hrAll_thirteen301 : HrAll (13 : ℤ) :=
  hrAll_of_hrAll_mul_sixteen
    (by rw [show (13 : ℤ) * 16 = 208 by norm_num]; exact hrAll_twohundredeight)

/-- `DeltaBasePosFour 13` from `DeltaBasePosFour 208 = DeltaBasePosFour (13 · 2 ^ 4)`. -/
theorem deltaBasePosFour_thirteen : DeltaBasePosFour (13 : ℤ) :=
  deltaBasePosFour_of_mul_sixteen
    (by rw [show (13 : ℤ) * 16 = 208 by norm_num]; exact deltaBasePosFour_twohundredeight)

/-- `SectorSplitHypFour 13` from `HrAll 13` and `DeltaBasePosFour 13`. -/
theorem sectorSplitHypFour_thirteen : SectorSplitHypFour (13 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_thirteen301 deltaBasePosFour_thirteen

/-! ## `k = 15` (from `240 = 15 · 2 ^ 4`) -/

/-- `HrAll 15` from `HrAll 240`. -/
theorem hrAll_fifteen301 : HrAll (15 : ℤ) :=
  hrAll_of_hrAll_mul_sixteen
    (by rw [show (15 : ℤ) * 16 = 240 by norm_num]; exact hrAll_twohundredforty)

/-- `DeltaBasePosFour 15` from `DeltaBasePosFour 240 = DeltaBasePosFour (15 · 2 ^ 4)`. -/
theorem deltaBasePosFour_fifteen : DeltaBasePosFour (15 : ℤ) :=
  deltaBasePosFour_of_mul_sixteen
    (by rw [show (15 : ℤ) * 16 = 240 by norm_num]; exact deltaBasePosFour_twohundredforty)

/-- `SectorSplitHypFour 15` from `HrAll 15` and `DeltaBasePosFour 15`. -/
theorem sectorSplitHypFour_fifteen : SectorSplitHypFour (15 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_fifteen301 deltaBasePosFour_fifteen

end ProofGen.Erdos479
