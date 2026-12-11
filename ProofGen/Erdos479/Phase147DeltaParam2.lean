module

public import ProofGen.Erdos479.Phase145DeltaParam
public import ProofGen.Erdos479.Phase137HrAllClass
public import ProofGen.Erdos479.Phase146TerminalFam

/-!
# Erdős Problem 479: Phase 147 — parametric `DeltaBasePosFour` for `k = 2 ^ s · 3`

Mirror family of Phase 145 (`k = 2 · 3 ^ e`): uniform-in-`s` replacement
for the per-`k` numerics, for `k = 2 ^ s · 3` (`s ≥ 1`).  The method and
the generic split are Phase 145's: `yB = k.natAbs`,
`primeSetUpTo yB = primeSetUpTo 3 ∪ primesBetween 3 yB`, every prime
`q > 3` does not divide `2 ^ s · 3`, so positivity reduces to the finite
base sum over `{2, 3}`.

Uniformity was checked first with a Python mirror of the Phase 73/75
definitions (`sqfInt`, `quadDisc`, `quarticArith`, `d2arith`, `arithC`,
`deltaSumOver`) for `s = 1..8`.  No uniformity failure occurs: every
`d2arith`/`arithC` value over `{1, 2, 3, 6}²` and every relevant
`sqfInt` value depends only on the parity of `s`:

- `sqfInt (2 ^ s · 3) = 3` (`s` even) / `6` (`s` odd);
- `2k`, `8k`, `k ^ 3 · 2`, `8 · k ^ 3` have the complementary kernel
  `6` (`s` even) / `3` (`s` odd), and `sqfInt (4k) = sqfInt k`, so
  `quarticArith · k` and `quarticArith · (4k)` are false in both classes
  (`sqfInt ∉ {±1}`).

Base sums over `{2, 3}` (mirror-computed, cross-checked at `s = 1`:
`k = 6`, base `35 / 144`, agreeing with Phase 145's odd class at
`k = 2 · 3 ^ 1 = 6`; and at `s = 2`: `k = 12`, base `5 / 18`, agreeing
with the Phase 76 value at `12`):

- `s` even: `d2arith` table rows `[2,4,2,2]`, `[4,8,2,4]`, `[2,2,2,2]`,
  `[2,4,2,4]`, base sum `5 / 18`;
- `s` odd: `d2arith` table rows `[2,4,2,4]`, `[4,8,2,4]`, `[2,4,2,4]`,
  `[2,4,2,4]`, base sum `35 / 144`.

`HrAll (2 ^ s · 3)` holds for every `s`: the witness `r₀ = 3` has
valuation `1` (proved directly below, Phase 145 style; this is the
`valGcd = 1` case of Phase 137's classification, via the
`padicValRat` computation rather than a `valGcd` computation).

Capstones are conditional on the same named open hypotheses as
Phases 134/141/145/146.  Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## Squarefree kernels by parity of `s` -/

theorem two_pow147_two_mul (j : ℕ) : (2 : ℤ) ^ (2 * j) = (2 ^ j) ^ 2 := by
  rw [← pow_mul]
  congr 1
  ring

theorem two_pow147_two_mul_add_one (j : ℕ) :
    (2 : ℤ) ^ (2 * j + 1) = 2 * (2 ^ j) ^ 2 := by
  rw [pow_add, two_pow147_two_mul, pow_one]
  ring

/-! ### `even` class core forms -/

theorem sqfInt147_even_k (j : ℕ) : sqfInt (2 ^ (2 * j) * 3) = 3 := by
  rw [show (2 ^ (2 * j) * 3 : ℤ) = 3 * (2 ^ j) ^ 2 by rw [two_pow147_two_mul]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_3]

theorem sqfInt147_even_coeff6 (j : ℕ) : sqfInt (6 * 2 ^ (2 * j)) = 6 := by
  rw [show (6 * 2 ^ (2 * j) : ℤ) = 6 * (2 ^ j) ^ 2 by rw [two_pow147_two_mul],
    sqfInt_mul_sq (by positivity), sqfInt145_base_6]

theorem sqfInt147_even_coeff24 (j : ℕ) : sqfInt (24 * 2 ^ (2 * j)) = 6 := by
  rw [show (24 * 2 ^ (2 * j) : ℤ) = 6 * (2 * 2 ^ j) ^ 2 by rw [two_pow147_two_mul]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_6]

theorem sqfInt147_even_coeff12 (j : ℕ) : sqfInt (12 * 2 ^ (2 * j)) = 3 := by
  rw [show (12 * 2 ^ (2 * j) : ℤ) = 3 * (2 * 2 ^ j) ^ 2 by rw [two_pow147_two_mul]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_3]

theorem sqfInt147_even_coeff54cube (j : ℕ) : sqfInt (54 * (2 ^ (2 * j)) ^ 3) = 6 := by
  rw [show (54 * (2 ^ (2 * j)) ^ 3 : ℤ) = 6 * (3 * (2 ^ j) ^ 3) ^ 2 by rw [two_pow147_two_mul]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_6]

theorem sqfInt147_even_coeff216cube (j : ℕ) : sqfInt (216 * (2 ^ (2 * j)) ^ 3) = 6 := by
  rw [show (216 * (2 ^ (2 * j)) ^ 3 : ℤ) = 6 * (6 * (2 ^ j) ^ 3) ^ 2 by rw [two_pow147_two_mul]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_6]

theorem sqfInt147_even_coeff27cube (j : ℕ) : sqfInt (27 * (2 ^ (2 * j)) ^ 3) = 3 := by
  rw [show (27 * (2 ^ (2 * j)) ^ 3 : ℤ) = 3 * (3 * (2 ^ j) ^ 3) ^ 2 by rw [two_pow147_two_mul]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_3]

theorem sqfInt147_even_mon2k (j : ℕ) : sqfInt (2 ^ (2 * j + 1) * 3) = 6 := by
  rw [show (2 ^ (2 * j + 1) * 3 : ℤ) = 6 * (2 ^ j) ^ 2 by rw [two_pow147_two_mul_add_one]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_6]

theorem sqfInt147_even_mon4k (j : ℕ) : sqfInt (2 ^ (2 * j + 2) * 3) = 3 := by
  rw [show (2 ^ (2 * j + 2) * 3 : ℤ) = 3 * (2 ^ (j + 1)) ^ 2 by rw [show 2 * j + 2 = 2 * (j + 1) by ring, two_pow147_two_mul]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_3]

theorem sqfInt147_even_mon8k (j : ℕ) : sqfInt (2 ^ (2 * j + 3) * 3) = 6 := by
  rw [show (2 ^ (2 * j + 3) * 3 : ℤ) = 6 * (2 ^ (j + 1)) ^ 2 by rw [show 2 * j + 3 = 2 * (j + 1) + 1 by ring, two_pow147_two_mul_add_one]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_6]

theorem sqfInt147_even_k_mul_two (j : ℕ) : sqfInt ((2 ^ (2 * j) * 3) * 2) = 6 := by
  rw [show ((2 ^ (2 * j) * 3) * 2 : ℤ) = (6 * 2 ^ (2 * j) : ℤ) by ring]
  exact sqfInt147_even_coeff6 j

theorem sqfInt147_even_k_mul_two_pow_one (j : ℕ) : sqfInt ((2 ^ (2 * j) * 3) * 2 ^ 1) = 6 := by
  rw [show ((2 ^ (2 * j) * 3) * 2 ^ 1 : ℤ) = (6 * 2 ^ (2 * j) : ℤ) by ring]
  exact sqfInt147_even_coeff6 j

theorem sqfInt147_even_k_mul_two_pow_three (j : ℕ) : sqfInt ((2 ^ (2 * j) * 3) * 2 ^ 3) = 6 := by
  rw [show ((2 ^ (2 * j) * 3) * 2 ^ 3 : ℤ) = (24 * 2 ^ (2 * j) : ℤ) by ring]
  exact sqfInt147_even_coeff24 j

theorem sqfInt147_even_k_mul_eight (j : ℕ) : sqfInt ((2 ^ (2 * j) * 3) * 8) = 6 := by
  rw [show ((2 ^ (2 * j) * 3) * 8 : ℤ) = (24 * 2 ^ (2 * j) : ℤ) by ring]
  exact sqfInt147_even_coeff24 j

theorem sqfInt147_even_four_k (j : ℕ) : sqfInt (4 * (2 ^ (2 * j) * 3)) = 3 := by
  rw [show (4 * (2 ^ (2 * j) * 3) : ℤ) = (12 * 2 ^ (2 * j) : ℤ) by ring]
  exact sqfInt147_even_coeff12 j

theorem sqfInt147_even_k_cube_mul_two (j : ℕ) : sqfInt ((2 ^ (2 * j) * 3) ^ 3 * 2) = 6 := by
  rw [show ((2 ^ (2 * j) * 3) ^ 3 * 2 : ℤ) = (54 * (2 ^ (2 * j)) ^ 3 : ℤ) by ring]
  exact sqfInt147_even_coeff54cube j

theorem sqfInt147_even_k_cube_mul_two_pow_one (j : ℕ) : sqfInt ((2 ^ (2 * j) * 3) ^ 3 * 2 ^ 1) = 6 := by
  rw [show ((2 ^ (2 * j) * 3) ^ 3 * 2 ^ 1 : ℤ) = (54 * (2 ^ (2 * j)) ^ 3 : ℤ) by ring]
  exact sqfInt147_even_coeff54cube j

theorem sqfInt147_even_k_cube_mul_two_pow_three (j : ℕ) : sqfInt ((2 ^ (2 * j) * 3) ^ 3 * 2 ^ 3) = 6 := by
  rw [show ((2 ^ (2 * j) * 3) ^ 3 * 2 ^ 3 : ℤ) = (216 * (2 ^ (2 * j)) ^ 3 : ℤ) by ring]
  exact sqfInt147_even_coeff216cube j

theorem sqfInt147_even_k_cube_mul_eight (j : ℕ) : sqfInt ((2 ^ (2 * j) * 3) ^ 3 * 8) = 6 := by
  rw [show ((2 ^ (2 * j) * 3) ^ 3 * 8 : ℤ) = (216 * (2 ^ (2 * j)) ^ 3 : ℤ) by ring]
  exact sqfInt147_even_coeff216cube j

theorem sqfInt147_even_k_cube (j : ℕ) : sqfInt ((2 ^ (2 * j) * 3) ^ 3) = 3 := by
  rw [sqfInt_pow_of_odd (by positivity) (by decide), sqfInt147_even_k]

/-! ### `odd` class core forms -/

theorem sqfInt147_odd_k (j : ℕ) : sqfInt (2 ^ (2 * j + 1) * 3) = 6 := by
  rw [show (2 ^ (2 * j + 1) * 3 : ℤ) = 6 * (2 ^ j) ^ 2 by rw [two_pow147_two_mul_add_one]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_6]

theorem sqfInt147_odd_coeff6 (j : ℕ) : sqfInt (6 * 2 ^ (2 * j + 1)) = 3 := by
  rw [show (6 * 2 ^ (2 * j + 1) : ℤ) = 3 * (2 * 2 ^ j) ^ 2 by rw [two_pow147_two_mul_add_one]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_3]

theorem sqfInt147_odd_coeff24 (j : ℕ) : sqfInt (24 * 2 ^ (2 * j + 1)) = 3 := by
  rw [show (24 * 2 ^ (2 * j + 1) : ℤ) = 3 * (4 * 2 ^ j) ^ 2 by rw [two_pow147_two_mul_add_one]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_3]

theorem sqfInt147_odd_coeff12 (j : ℕ) : sqfInt (12 * 2 ^ (2 * j + 1)) = 6 := by
  rw [show (12 * 2 ^ (2 * j + 1) : ℤ) = 6 * (2 * 2 ^ j) ^ 2 by rw [two_pow147_two_mul_add_one]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_6]

theorem sqfInt147_odd_coeff54cube (j : ℕ) : sqfInt (54 * (2 ^ (2 * j + 1)) ^ 3) = 3 := by
  rw [show (54 * (2 ^ (2 * j + 1)) ^ 3 : ℤ) = 3 * (12 * (2 ^ j) ^ 3) ^ 2 by rw [two_pow147_two_mul_add_one]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_3]

theorem sqfInt147_odd_coeff216cube (j : ℕ) : sqfInt (216 * (2 ^ (2 * j + 1)) ^ 3) = 3 := by
  rw [show (216 * (2 ^ (2 * j + 1)) ^ 3 : ℤ) = 3 * (24 * (2 ^ j) ^ 3) ^ 2 by rw [two_pow147_two_mul_add_one]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_3]

theorem sqfInt147_odd_coeff27cube (j : ℕ) : sqfInt (27 * (2 ^ (2 * j + 1)) ^ 3) = 6 := by
  rw [show (27 * (2 ^ (2 * j + 1)) ^ 3 : ℤ) = 6 * (6 * (2 ^ j) ^ 3) ^ 2 by rw [two_pow147_two_mul_add_one]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_6]

theorem sqfInt147_odd_mon2k (j : ℕ) : sqfInt (2 ^ (2 * j + 2) * 3) = 3 := by
  rw [show (2 ^ (2 * j + 2) * 3 : ℤ) = 3 * (2 ^ (j + 1)) ^ 2 by rw [show 2 * j + 2 = 2 * (j + 1) by ring, two_pow147_two_mul]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_3]

theorem sqfInt147_odd_mon4k (j : ℕ) : sqfInt (2 ^ (2 * j + 3) * 3) = 6 := by
  rw [show (2 ^ (2 * j + 3) * 3 : ℤ) = 6 * (2 ^ (j + 1)) ^ 2 by rw [show 2 * j + 3 = 2 * (j + 1) + 1 by ring, two_pow147_two_mul_add_one]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_6]

theorem sqfInt147_odd_mon8k (j : ℕ) : sqfInt (2 ^ (2 * j + 4) * 3) = 3 := by
  rw [show (2 ^ (2 * j + 4) * 3 : ℤ) = 3 * (2 ^ (j + 2)) ^ 2 by rw [show 2 * j + 4 = 2 * (j + 2) by ring, two_pow147_two_mul]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_3]

theorem sqfInt147_odd_k_mul_two (j : ℕ) : sqfInt ((2 ^ (2 * j + 1) * 3) * 2) = 3 := by
  rw [show ((2 ^ (2 * j + 1) * 3) * 2 : ℤ) = (6 * 2 ^ (2 * j + 1) : ℤ) by ring]
  exact sqfInt147_odd_coeff6 j

theorem sqfInt147_odd_k_mul_two_pow_one (j : ℕ) : sqfInt ((2 ^ (2 * j + 1) * 3) * 2 ^ 1) = 3 := by
  rw [show ((2 ^ (2 * j + 1) * 3) * 2 ^ 1 : ℤ) = (6 * 2 ^ (2 * j + 1) : ℤ) by ring]
  exact sqfInt147_odd_coeff6 j

theorem sqfInt147_odd_k_mul_two_pow_three (j : ℕ) : sqfInt ((2 ^ (2 * j + 1) * 3) * 2 ^ 3) = 3 := by
  rw [show ((2 ^ (2 * j + 1) * 3) * 2 ^ 3 : ℤ) = (24 * 2 ^ (2 * j + 1) : ℤ) by ring]
  exact sqfInt147_odd_coeff24 j

theorem sqfInt147_odd_k_mul_eight (j : ℕ) : sqfInt ((2 ^ (2 * j + 1) * 3) * 8) = 3 := by
  rw [show ((2 ^ (2 * j + 1) * 3) * 8 : ℤ) = (24 * 2 ^ (2 * j + 1) : ℤ) by ring]
  exact sqfInt147_odd_coeff24 j

theorem sqfInt147_odd_four_k (j : ℕ) : sqfInt (4 * (2 ^ (2 * j + 1) * 3)) = 6 := by
  rw [show (4 * (2 ^ (2 * j + 1) * 3) : ℤ) = (12 * 2 ^ (2 * j + 1) : ℤ) by ring]
  exact sqfInt147_odd_coeff12 j

theorem sqfInt147_odd_k_cube_mul_two (j : ℕ) : sqfInt ((2 ^ (2 * j + 1) * 3) ^ 3 * 2) = 3 := by
  rw [show ((2 ^ (2 * j + 1) * 3) ^ 3 * 2 : ℤ) = (54 * (2 ^ (2 * j + 1)) ^ 3 : ℤ) by ring]
  exact sqfInt147_odd_coeff54cube j

theorem sqfInt147_odd_k_cube_mul_two_pow_one (j : ℕ) : sqfInt ((2 ^ (2 * j + 1) * 3) ^ 3 * 2 ^ 1) = 3 := by
  rw [show ((2 ^ (2 * j + 1) * 3) ^ 3 * 2 ^ 1 : ℤ) = (54 * (2 ^ (2 * j + 1)) ^ 3 : ℤ) by ring]
  exact sqfInt147_odd_coeff54cube j

theorem sqfInt147_odd_k_cube_mul_two_pow_three (j : ℕ) : sqfInt ((2 ^ (2 * j + 1) * 3) ^ 3 * 2 ^ 3) = 3 := by
  rw [show ((2 ^ (2 * j + 1) * 3) ^ 3 * 2 ^ 3 : ℤ) = (216 * (2 ^ (2 * j + 1)) ^ 3 : ℤ) by ring]
  exact sqfInt147_odd_coeff216cube j

theorem sqfInt147_odd_k_cube_mul_eight (j : ℕ) : sqfInt ((2 ^ (2 * j + 1) * 3) ^ 3 * 8) = 3 := by
  rw [show ((2 ^ (2 * j + 1) * 3) ^ 3 * 8 : ℤ) = (216 * (2 ^ (2 * j + 1)) ^ 3 : ℤ) by ring]
  exact sqfInt147_odd_coeff216cube j

theorem sqfInt147_odd_k_cube (j : ℕ) : sqfInt ((2 ^ (2 * j + 1) * 3) ^ 3) = 6 := by
  rw [sqfInt_pow_of_odd (by positivity) (by decide), sqfInt147_odd_k]

/-! ### Discriminant values, `even` class -/

theorem disc147_even_k (j : ℕ) :
    (quadDisc (sqfInt (2 ^ (2 * j) * 3))).natAbs = 12 := by
  rw [sqfInt147_even_k]; norm_num [quadDisc]
theorem disc147_even_neg_k (j : ℕ) :
    (quadDisc (sqfInt (-(2 ^ (2 * j) * 3)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_k]; norm_num [quadDisc]

theorem disc147_even_coeff6 (j : ℕ) :
    (quadDisc (sqfInt (6 * 2 ^ (2 * j)))).natAbs = 24 := by
  rw [sqfInt147_even_coeff6]; norm_num [quadDisc]
theorem disc147_even_neg_coeff6 (j : ℕ) :
    (quadDisc (sqfInt (-(6 * 2 ^ (2 * j))))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_coeff6]; norm_num [quadDisc]

theorem disc147_even_coeff24 (j : ℕ) :
    (quadDisc (sqfInt (24 * 2 ^ (2 * j)))).natAbs = 24 := by
  rw [sqfInt147_even_coeff24]; norm_num [quadDisc]
theorem disc147_even_neg_coeff24 (j : ℕ) :
    (quadDisc (sqfInt (-(24 * 2 ^ (2 * j))))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_coeff24]; norm_num [quadDisc]

theorem disc147_even_coeff12 (j : ℕ) :
    (quadDisc (sqfInt (12 * 2 ^ (2 * j)))).natAbs = 12 := by
  rw [sqfInt147_even_coeff12]; norm_num [quadDisc]
theorem disc147_even_neg_coeff12 (j : ℕ) :
    (quadDisc (sqfInt (-(12 * 2 ^ (2 * j))))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_coeff12]; norm_num [quadDisc]

theorem disc147_even_coeff54cube (j : ℕ) :
    (quadDisc (sqfInt (54 * (2 ^ (2 * j)) ^ 3))).natAbs = 24 := by
  rw [sqfInt147_even_coeff54cube]; norm_num [quadDisc]
theorem disc147_even_neg_coeff54cube (j : ℕ) :
    (quadDisc (sqfInt (-(54 * (2 ^ (2 * j)) ^ 3)))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_coeff54cube]; norm_num [quadDisc]

theorem disc147_even_coeff216cube (j : ℕ) :
    (quadDisc (sqfInt (216 * (2 ^ (2 * j)) ^ 3))).natAbs = 24 := by
  rw [sqfInt147_even_coeff216cube]; norm_num [quadDisc]
theorem disc147_even_neg_coeff216cube (j : ℕ) :
    (quadDisc (sqfInt (-(216 * (2 ^ (2 * j)) ^ 3)))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_coeff216cube]; norm_num [quadDisc]

theorem disc147_even_coeff27cube (j : ℕ) :
    (quadDisc (sqfInt (27 * (2 ^ (2 * j)) ^ 3))).natAbs = 12 := by
  rw [sqfInt147_even_coeff27cube]; norm_num [quadDisc]
theorem disc147_even_neg_coeff27cube (j : ℕ) :
    (quadDisc (sqfInt (-(27 * (2 ^ (2 * j)) ^ 3)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_coeff27cube]; norm_num [quadDisc]

theorem disc147_even_mon2k (j : ℕ) :
    (quadDisc (sqfInt (2 ^ (2 * j + 1) * 3))).natAbs = 24 := by
  rw [sqfInt147_even_mon2k]; norm_num [quadDisc]
theorem disc147_even_neg_mon2k (j : ℕ) :
    (quadDisc (sqfInt (-(2 ^ (2 * j + 1) * 3)))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_mon2k]; norm_num [quadDisc]

theorem disc147_even_mon4k (j : ℕ) :
    (quadDisc (sqfInt (2 ^ (2 * j + 2) * 3))).natAbs = 12 := by
  rw [sqfInt147_even_mon4k]; norm_num [quadDisc]
theorem disc147_even_neg_mon4k (j : ℕ) :
    (quadDisc (sqfInt (-(2 ^ (2 * j + 2) * 3)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_mon4k]; norm_num [quadDisc]

theorem disc147_even_mon8k (j : ℕ) :
    (quadDisc (sqfInt (2 ^ (2 * j + 3) * 3))).natAbs = 24 := by
  rw [sqfInt147_even_mon8k]; norm_num [quadDisc]
theorem disc147_even_neg_mon8k (j : ℕ) :
    (quadDisc (sqfInt (-(2 ^ (2 * j + 3) * 3)))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_mon8k]; norm_num [quadDisc]

theorem disc147_even_k_mul_two (j : ℕ) :
    (quadDisc (sqfInt ((2 ^ (2 * j) * 3) * 2))).natAbs = 24 := by
  rw [sqfInt147_even_k_mul_two]; norm_num [quadDisc]
theorem disc147_even_neg_k_mul_two (j : ℕ) :
    (quadDisc (sqfInt (-((2 ^ (2 * j) * 3) * 2)))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_k_mul_two]; norm_num [quadDisc]

theorem disc147_even_k_mul_two_pow_one (j : ℕ) :
    (quadDisc (sqfInt ((2 ^ (2 * j) * 3) * 2 ^ 1))).natAbs = 24 := by
  rw [sqfInt147_even_k_mul_two_pow_one]; norm_num [quadDisc]
theorem disc147_even_neg_k_mul_two_pow_one (j : ℕ) :
    (quadDisc (sqfInt (-((2 ^ (2 * j) * 3) * 2 ^ 1)))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_k_mul_two_pow_one]; norm_num [quadDisc]

theorem disc147_even_k_mul_two_pow_three (j : ℕ) :
    (quadDisc (sqfInt ((2 ^ (2 * j) * 3) * 2 ^ 3))).natAbs = 24 := by
  rw [sqfInt147_even_k_mul_two_pow_three]; norm_num [quadDisc]
theorem disc147_even_neg_k_mul_two_pow_three (j : ℕ) :
    (quadDisc (sqfInt (-((2 ^ (2 * j) * 3) * 2 ^ 3)))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_k_mul_two_pow_three]; norm_num [quadDisc]

theorem disc147_even_k_mul_eight (j : ℕ) :
    (quadDisc (sqfInt ((2 ^ (2 * j) * 3) * 8))).natAbs = 24 := by
  rw [sqfInt147_even_k_mul_eight]; norm_num [quadDisc]
theorem disc147_even_neg_k_mul_eight (j : ℕ) :
    (quadDisc (sqfInt (-((2 ^ (2 * j) * 3) * 8)))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_k_mul_eight]; norm_num [quadDisc]

theorem disc147_even_four_k (j : ℕ) :
    (quadDisc (sqfInt (4 * (2 ^ (2 * j) * 3)))).natAbs = 12 := by
  rw [sqfInt147_even_four_k]; norm_num [quadDisc]
theorem disc147_even_neg_four_k (j : ℕ) :
    (quadDisc (sqfInt (-(4 * (2 ^ (2 * j) * 3))))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_four_k]; norm_num [quadDisc]

theorem disc147_even_k_cube_mul_two (j : ℕ) :
    (quadDisc (sqfInt ((2 ^ (2 * j) * 3) ^ 3 * 2))).natAbs = 24 := by
  rw [sqfInt147_even_k_cube_mul_two]; norm_num [quadDisc]
theorem disc147_even_neg_k_cube_mul_two (j : ℕ) :
    (quadDisc (sqfInt (-((2 ^ (2 * j) * 3) ^ 3 * 2)))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_k_cube_mul_two]; norm_num [quadDisc]

theorem disc147_even_k_cube_mul_two_pow_one (j : ℕ) :
    (quadDisc (sqfInt ((2 ^ (2 * j) * 3) ^ 3 * 2 ^ 1))).natAbs = 24 := by
  rw [sqfInt147_even_k_cube_mul_two_pow_one]; norm_num [quadDisc]
theorem disc147_even_neg_k_cube_mul_two_pow_one (j : ℕ) :
    (quadDisc (sqfInt (-((2 ^ (2 * j) * 3) ^ 3 * 2 ^ 1)))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_k_cube_mul_two_pow_one]; norm_num [quadDisc]

theorem disc147_even_k_cube_mul_two_pow_three (j : ℕ) :
    (quadDisc (sqfInt ((2 ^ (2 * j) * 3) ^ 3 * 2 ^ 3))).natAbs = 24 := by
  rw [sqfInt147_even_k_cube_mul_two_pow_three]; norm_num [quadDisc]
theorem disc147_even_neg_k_cube_mul_two_pow_three (j : ℕ) :
    (quadDisc (sqfInt (-((2 ^ (2 * j) * 3) ^ 3 * 2 ^ 3)))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_k_cube_mul_two_pow_three]; norm_num [quadDisc]

theorem disc147_even_k_cube_mul_eight (j : ℕ) :
    (quadDisc (sqfInt ((2 ^ (2 * j) * 3) ^ 3 * 8))).natAbs = 24 := by
  rw [sqfInt147_even_k_cube_mul_eight]; norm_num [quadDisc]
theorem disc147_even_neg_k_cube_mul_eight (j : ℕ) :
    (quadDisc (sqfInt (-((2 ^ (2 * j) * 3) ^ 3 * 8)))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_k_cube_mul_eight]; norm_num [quadDisc]

theorem disc147_even_k_cube (j : ℕ) :
    (quadDisc (sqfInt ((2 ^ (2 * j) * 3) ^ 3))).natAbs = 12 := by
  rw [sqfInt147_even_k_cube]; norm_num [quadDisc]
theorem disc147_even_neg_k_cube (j : ℕ) :
    (quadDisc (sqfInt (-((2 ^ (2 * j) * 3) ^ 3)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_even_k_cube]; norm_num [quadDisc]

/-! ### Discriminant values, `odd` class -/

theorem disc147_odd_k (j : ℕ) :
    (quadDisc (sqfInt (2 ^ (2 * j + 1) * 3))).natAbs = 24 := by
  rw [sqfInt147_odd_k]; norm_num [quadDisc]
theorem disc147_odd_neg_k (j : ℕ) :
    (quadDisc (sqfInt (-(2 ^ (2 * j + 1) * 3)))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_k]; norm_num [quadDisc]

theorem disc147_odd_coeff6 (j : ℕ) :
    (quadDisc (sqfInt (6 * 2 ^ (2 * j + 1)))).natAbs = 12 := by
  rw [sqfInt147_odd_coeff6]; norm_num [quadDisc]
theorem disc147_odd_neg_coeff6 (j : ℕ) :
    (quadDisc (sqfInt (-(6 * 2 ^ (2 * j + 1))))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_coeff6]; norm_num [quadDisc]

theorem disc147_odd_coeff24 (j : ℕ) :
    (quadDisc (sqfInt (24 * 2 ^ (2 * j + 1)))).natAbs = 12 := by
  rw [sqfInt147_odd_coeff24]; norm_num [quadDisc]
theorem disc147_odd_neg_coeff24 (j : ℕ) :
    (quadDisc (sqfInt (-(24 * 2 ^ (2 * j + 1))))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_coeff24]; norm_num [quadDisc]

theorem disc147_odd_coeff12 (j : ℕ) :
    (quadDisc (sqfInt (12 * 2 ^ (2 * j + 1)))).natAbs = 24 := by
  rw [sqfInt147_odd_coeff12]; norm_num [quadDisc]
theorem disc147_odd_neg_coeff12 (j : ℕ) :
    (quadDisc (sqfInt (-(12 * 2 ^ (2 * j + 1))))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_coeff12]; norm_num [quadDisc]

theorem disc147_odd_coeff54cube (j : ℕ) :
    (quadDisc (sqfInt (54 * (2 ^ (2 * j + 1)) ^ 3))).natAbs = 12 := by
  rw [sqfInt147_odd_coeff54cube]; norm_num [quadDisc]
theorem disc147_odd_neg_coeff54cube (j : ℕ) :
    (quadDisc (sqfInt (-(54 * (2 ^ (2 * j + 1)) ^ 3)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_coeff54cube]; norm_num [quadDisc]

theorem disc147_odd_coeff216cube (j : ℕ) :
    (quadDisc (sqfInt (216 * (2 ^ (2 * j + 1)) ^ 3))).natAbs = 12 := by
  rw [sqfInt147_odd_coeff216cube]; norm_num [quadDisc]
theorem disc147_odd_neg_coeff216cube (j : ℕ) :
    (quadDisc (sqfInt (-(216 * (2 ^ (2 * j + 1)) ^ 3)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_coeff216cube]; norm_num [quadDisc]

theorem disc147_odd_coeff27cube (j : ℕ) :
    (quadDisc (sqfInt (27 * (2 ^ (2 * j + 1)) ^ 3))).natAbs = 24 := by
  rw [sqfInt147_odd_coeff27cube]; norm_num [quadDisc]
theorem disc147_odd_neg_coeff27cube (j : ℕ) :
    (quadDisc (sqfInt (-(27 * (2 ^ (2 * j + 1)) ^ 3)))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_coeff27cube]; norm_num [quadDisc]

theorem disc147_odd_mon2k (j : ℕ) :
    (quadDisc (sqfInt (2 ^ (2 * j + 2) * 3))).natAbs = 12 := by
  rw [sqfInt147_odd_mon2k]; norm_num [quadDisc]
theorem disc147_odd_neg_mon2k (j : ℕ) :
    (quadDisc (sqfInt (-(2 ^ (2 * j + 2) * 3)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_mon2k]; norm_num [quadDisc]

theorem disc147_odd_mon4k (j : ℕ) :
    (quadDisc (sqfInt (2 ^ (2 * j + 3) * 3))).natAbs = 24 := by
  rw [sqfInt147_odd_mon4k]; norm_num [quadDisc]
theorem disc147_odd_neg_mon4k (j : ℕ) :
    (quadDisc (sqfInt (-(2 ^ (2 * j + 3) * 3)))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_mon4k]; norm_num [quadDisc]

theorem disc147_odd_mon8k (j : ℕ) :
    (quadDisc (sqfInt (2 ^ (2 * j + 4) * 3))).natAbs = 12 := by
  rw [sqfInt147_odd_mon8k]; norm_num [quadDisc]
theorem disc147_odd_neg_mon8k (j : ℕ) :
    (quadDisc (sqfInt (-(2 ^ (2 * j + 4) * 3)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_mon8k]; norm_num [quadDisc]

theorem disc147_odd_k_mul_two (j : ℕ) :
    (quadDisc (sqfInt ((2 ^ (2 * j + 1) * 3) * 2))).natAbs = 12 := by
  rw [sqfInt147_odd_k_mul_two]; norm_num [quadDisc]
theorem disc147_odd_neg_k_mul_two (j : ℕ) :
    (quadDisc (sqfInt (-((2 ^ (2 * j + 1) * 3) * 2)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_k_mul_two]; norm_num [quadDisc]

theorem disc147_odd_k_mul_two_pow_one (j : ℕ) :
    (quadDisc (sqfInt ((2 ^ (2 * j + 1) * 3) * 2 ^ 1))).natAbs = 12 := by
  rw [sqfInt147_odd_k_mul_two_pow_one]; norm_num [quadDisc]
theorem disc147_odd_neg_k_mul_two_pow_one (j : ℕ) :
    (quadDisc (sqfInt (-((2 ^ (2 * j + 1) * 3) * 2 ^ 1)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_k_mul_two_pow_one]; norm_num [quadDisc]

theorem disc147_odd_k_mul_two_pow_three (j : ℕ) :
    (quadDisc (sqfInt ((2 ^ (2 * j + 1) * 3) * 2 ^ 3))).natAbs = 12 := by
  rw [sqfInt147_odd_k_mul_two_pow_three]; norm_num [quadDisc]
theorem disc147_odd_neg_k_mul_two_pow_three (j : ℕ) :
    (quadDisc (sqfInt (-((2 ^ (2 * j + 1) * 3) * 2 ^ 3)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_k_mul_two_pow_three]; norm_num [quadDisc]

theorem disc147_odd_k_mul_eight (j : ℕ) :
    (quadDisc (sqfInt ((2 ^ (2 * j + 1) * 3) * 8))).natAbs = 12 := by
  rw [sqfInt147_odd_k_mul_eight]; norm_num [quadDisc]
theorem disc147_odd_neg_k_mul_eight (j : ℕ) :
    (quadDisc (sqfInt (-((2 ^ (2 * j + 1) * 3) * 8)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_k_mul_eight]; norm_num [quadDisc]

theorem disc147_odd_four_k (j : ℕ) :
    (quadDisc (sqfInt (4 * (2 ^ (2 * j + 1) * 3)))).natAbs = 24 := by
  rw [sqfInt147_odd_four_k]; norm_num [quadDisc]
theorem disc147_odd_neg_four_k (j : ℕ) :
    (quadDisc (sqfInt (-(4 * (2 ^ (2 * j + 1) * 3))))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_four_k]; norm_num [quadDisc]

theorem disc147_odd_k_cube_mul_two (j : ℕ) :
    (quadDisc (sqfInt ((2 ^ (2 * j + 1) * 3) ^ 3 * 2))).natAbs = 12 := by
  rw [sqfInt147_odd_k_cube_mul_two]; norm_num [quadDisc]
theorem disc147_odd_neg_k_cube_mul_two (j : ℕ) :
    (quadDisc (sqfInt (-((2 ^ (2 * j + 1) * 3) ^ 3 * 2)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_k_cube_mul_two]; norm_num [quadDisc]

theorem disc147_odd_k_cube_mul_two_pow_one (j : ℕ) :
    (quadDisc (sqfInt ((2 ^ (2 * j + 1) * 3) ^ 3 * 2 ^ 1))).natAbs = 12 := by
  rw [sqfInt147_odd_k_cube_mul_two_pow_one]; norm_num [quadDisc]
theorem disc147_odd_neg_k_cube_mul_two_pow_one (j : ℕ) :
    (quadDisc (sqfInt (-((2 ^ (2 * j + 1) * 3) ^ 3 * 2 ^ 1)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_k_cube_mul_two_pow_one]; norm_num [quadDisc]

theorem disc147_odd_k_cube_mul_two_pow_three (j : ℕ) :
    (quadDisc (sqfInt ((2 ^ (2 * j + 1) * 3) ^ 3 * 2 ^ 3))).natAbs = 12 := by
  rw [sqfInt147_odd_k_cube_mul_two_pow_three]; norm_num [quadDisc]
theorem disc147_odd_neg_k_cube_mul_two_pow_three (j : ℕ) :
    (quadDisc (sqfInt (-((2 ^ (2 * j + 1) * 3) ^ 3 * 2 ^ 3)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_k_cube_mul_two_pow_three]; norm_num [quadDisc]

theorem disc147_odd_k_cube_mul_eight (j : ℕ) :
    (quadDisc (sqfInt ((2 ^ (2 * j + 1) * 3) ^ 3 * 8))).natAbs = 12 := by
  rw [sqfInt147_odd_k_cube_mul_eight]; norm_num [quadDisc]
theorem disc147_odd_neg_k_cube_mul_eight (j : ℕ) :
    (quadDisc (sqfInt (-((2 ^ (2 * j + 1) * 3) ^ 3 * 8)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_k_cube_mul_eight]; norm_num [quadDisc]

theorem disc147_odd_k_cube (j : ℕ) :
    (quadDisc (sqfInt ((2 ^ (2 * j + 1) * 3) ^ 3))).natAbs = 24 := by
  rw [sqfInt147_odd_k_cube]; norm_num [quadDisc]
theorem disc147_odd_neg_k_cube (j : ℕ) :
    (quadDisc (sqfInt (-((2 ^ (2 * j + 1) * 3) ^ 3)))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt147_odd_k_cube]; norm_num [quadDisc]

theorem not_quarticArith147_even_k (j : ℕ) (l : ℕ) :
    ¬ quarticArith l (2 ^ (2 * j) * 3) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt147_even_k] at h <;> norm_num at h
theorem not_quarticArith147_even_four_k (j : ℕ) (l : ℕ) :
    ¬ quarticArith l (4 * (2 ^ (2 * j) * 3)) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt147_even_four_k] at h <;> norm_num at h

theorem not_quarticArith147_odd_k (j : ℕ) (l : ℕ) :
    ¬ quarticArith l (2 ^ (2 * j + 1) * 3) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt147_odd_k] at h <;> norm_num at h
theorem not_quarticArith147_odd_four_k (j : ℕ) (l : ℕ) :
    ¬ quarticArith l (4 * (2 ^ (2 * j + 1) * 3)) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt147_odd_four_k] at h <;> norm_num at h

/-- `d2arith` table, `even` class: values over `{1, 2, 3, 6}²` uniformly in `j`. -/
theorem d2arith147_even_1_1 (j : ℕ) :
    d2arith 1 1 (2 ^ (2 * j) * 3) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_even_k, disc147_even_neg_k, disc147_even_coeff6, disc147_even_neg_coeff6, disc147_even_coeff24, disc147_even_neg_coeff24, disc147_even_coeff12, disc147_even_neg_coeff12, disc147_even_coeff54cube, disc147_even_neg_coeff54cube, disc147_even_coeff216cube, disc147_even_neg_coeff216cube, disc147_even_coeff27cube, disc147_even_neg_coeff27cube, disc147_even_mon2k, disc147_even_neg_mon2k, disc147_even_mon4k, disc147_even_neg_mon4k, disc147_even_mon8k, disc147_even_neg_mon8k, disc147_even_k_mul_two, disc147_even_neg_k_mul_two, disc147_even_k_mul_two_pow_one, disc147_even_neg_k_mul_two_pow_one, disc147_even_k_mul_two_pow_three, disc147_even_neg_k_mul_two_pow_three, disc147_even_k_mul_eight, disc147_even_neg_k_mul_eight, disc147_even_four_k, disc147_even_neg_four_k, disc147_even_k_cube_mul_two, disc147_even_neg_k_cube_mul_two, disc147_even_k_cube_mul_two_pow_one, disc147_even_neg_k_cube_mul_two_pow_one, disc147_even_k_cube_mul_two_pow_three, disc147_even_neg_k_cube_mul_two_pow_three, disc147_even_k_cube_mul_eight, disc147_even_neg_k_cube_mul_eight, disc147_even_k_cube, disc147_even_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_even_k, not_quarticArith147_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_even_1_2 (j : ℕ) :
    d2arith 1 2 (2 ^ (2 * j) * 3) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_even_k, disc147_even_neg_k, disc147_even_coeff6, disc147_even_neg_coeff6, disc147_even_coeff24, disc147_even_neg_coeff24, disc147_even_coeff12, disc147_even_neg_coeff12, disc147_even_coeff54cube, disc147_even_neg_coeff54cube, disc147_even_coeff216cube, disc147_even_neg_coeff216cube, disc147_even_coeff27cube, disc147_even_neg_coeff27cube, disc147_even_mon2k, disc147_even_neg_mon2k, disc147_even_mon4k, disc147_even_neg_mon4k, disc147_even_mon8k, disc147_even_neg_mon8k, disc147_even_k_mul_two, disc147_even_neg_k_mul_two, disc147_even_k_mul_two_pow_one, disc147_even_neg_k_mul_two_pow_one, disc147_even_k_mul_two_pow_three, disc147_even_neg_k_mul_two_pow_three, disc147_even_k_mul_eight, disc147_even_neg_k_mul_eight, disc147_even_four_k, disc147_even_neg_four_k, disc147_even_k_cube_mul_two, disc147_even_neg_k_cube_mul_two, disc147_even_k_cube_mul_two_pow_one, disc147_even_neg_k_cube_mul_two_pow_one, disc147_even_k_cube_mul_two_pow_three, disc147_even_neg_k_cube_mul_two_pow_three, disc147_even_k_cube_mul_eight, disc147_even_neg_k_cube_mul_eight, disc147_even_k_cube, disc147_even_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_even_k, not_quarticArith147_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_even_1_3 (j : ℕ) :
    d2arith 1 3 (2 ^ (2 * j) * 3) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_even_k, disc147_even_neg_k, disc147_even_coeff6, disc147_even_neg_coeff6, disc147_even_coeff24, disc147_even_neg_coeff24, disc147_even_coeff12, disc147_even_neg_coeff12, disc147_even_coeff54cube, disc147_even_neg_coeff54cube, disc147_even_coeff216cube, disc147_even_neg_coeff216cube, disc147_even_coeff27cube, disc147_even_neg_coeff27cube, disc147_even_mon2k, disc147_even_neg_mon2k, disc147_even_mon4k, disc147_even_neg_mon4k, disc147_even_mon8k, disc147_even_neg_mon8k, disc147_even_k_mul_two, disc147_even_neg_k_mul_two, disc147_even_k_mul_two_pow_one, disc147_even_neg_k_mul_two_pow_one, disc147_even_k_mul_two_pow_three, disc147_even_neg_k_mul_two_pow_three, disc147_even_k_mul_eight, disc147_even_neg_k_mul_eight, disc147_even_four_k, disc147_even_neg_four_k, disc147_even_k_cube_mul_two, disc147_even_neg_k_cube_mul_two, disc147_even_k_cube_mul_two_pow_one, disc147_even_neg_k_cube_mul_two_pow_one, disc147_even_k_cube_mul_two_pow_three, disc147_even_neg_k_cube_mul_two_pow_three, disc147_even_k_cube_mul_eight, disc147_even_neg_k_cube_mul_eight, disc147_even_k_cube, disc147_even_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_even_k, not_quarticArith147_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_even_1_6 (j : ℕ) :
    d2arith 1 6 (2 ^ (2 * j) * 3) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_even_k, disc147_even_neg_k, disc147_even_coeff6, disc147_even_neg_coeff6, disc147_even_coeff24, disc147_even_neg_coeff24, disc147_even_coeff12, disc147_even_neg_coeff12, disc147_even_coeff54cube, disc147_even_neg_coeff54cube, disc147_even_coeff216cube, disc147_even_neg_coeff216cube, disc147_even_coeff27cube, disc147_even_neg_coeff27cube, disc147_even_mon2k, disc147_even_neg_mon2k, disc147_even_mon4k, disc147_even_neg_mon4k, disc147_even_mon8k, disc147_even_neg_mon8k, disc147_even_k_mul_two, disc147_even_neg_k_mul_two, disc147_even_k_mul_two_pow_one, disc147_even_neg_k_mul_two_pow_one, disc147_even_k_mul_two_pow_three, disc147_even_neg_k_mul_two_pow_three, disc147_even_k_mul_eight, disc147_even_neg_k_mul_eight, disc147_even_four_k, disc147_even_neg_four_k, disc147_even_k_cube_mul_two, disc147_even_neg_k_cube_mul_two, disc147_even_k_cube_mul_two_pow_one, disc147_even_neg_k_cube_mul_two_pow_one, disc147_even_k_cube_mul_two_pow_three, disc147_even_neg_k_cube_mul_two_pow_three, disc147_even_k_cube_mul_eight, disc147_even_neg_k_cube_mul_eight, disc147_even_k_cube, disc147_even_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_even_k, not_quarticArith147_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_even_2_1 (j : ℕ) :
    d2arith 2 1 (2 ^ (2 * j) * 3) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_even_k, disc147_even_neg_k, disc147_even_coeff6, disc147_even_neg_coeff6, disc147_even_coeff24, disc147_even_neg_coeff24, disc147_even_coeff12, disc147_even_neg_coeff12, disc147_even_coeff54cube, disc147_even_neg_coeff54cube, disc147_even_coeff216cube, disc147_even_neg_coeff216cube, disc147_even_coeff27cube, disc147_even_neg_coeff27cube, disc147_even_mon2k, disc147_even_neg_mon2k, disc147_even_mon4k, disc147_even_neg_mon4k, disc147_even_mon8k, disc147_even_neg_mon8k, disc147_even_k_mul_two, disc147_even_neg_k_mul_two, disc147_even_k_mul_two_pow_one, disc147_even_neg_k_mul_two_pow_one, disc147_even_k_mul_two_pow_three, disc147_even_neg_k_mul_two_pow_three, disc147_even_k_mul_eight, disc147_even_neg_k_mul_eight, disc147_even_four_k, disc147_even_neg_four_k, disc147_even_k_cube_mul_two, disc147_even_neg_k_cube_mul_two, disc147_even_k_cube_mul_two_pow_one, disc147_even_neg_k_cube_mul_two_pow_one, disc147_even_k_cube_mul_two_pow_three, disc147_even_neg_k_cube_mul_two_pow_three, disc147_even_k_cube_mul_eight, disc147_even_neg_k_cube_mul_eight, disc147_even_k_cube, disc147_even_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_even_k, not_quarticArith147_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_even_2_2 (j : ℕ) :
    d2arith 2 2 (2 ^ (2 * j) * 3) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_even_k, disc147_even_neg_k, disc147_even_coeff6, disc147_even_neg_coeff6, disc147_even_coeff24, disc147_even_neg_coeff24, disc147_even_coeff12, disc147_even_neg_coeff12, disc147_even_coeff54cube, disc147_even_neg_coeff54cube, disc147_even_coeff216cube, disc147_even_neg_coeff216cube, disc147_even_coeff27cube, disc147_even_neg_coeff27cube, disc147_even_mon2k, disc147_even_neg_mon2k, disc147_even_mon4k, disc147_even_neg_mon4k, disc147_even_mon8k, disc147_even_neg_mon8k, disc147_even_k_mul_two, disc147_even_neg_k_mul_two, disc147_even_k_mul_two_pow_one, disc147_even_neg_k_mul_two_pow_one, disc147_even_k_mul_two_pow_three, disc147_even_neg_k_mul_two_pow_three, disc147_even_k_mul_eight, disc147_even_neg_k_mul_eight, disc147_even_four_k, disc147_even_neg_four_k, disc147_even_k_cube_mul_two, disc147_even_neg_k_cube_mul_two, disc147_even_k_cube_mul_two_pow_one, disc147_even_neg_k_cube_mul_two_pow_one, disc147_even_k_cube_mul_two_pow_three, disc147_even_neg_k_cube_mul_two_pow_three, disc147_even_k_cube_mul_eight, disc147_even_neg_k_cube_mul_eight, disc147_even_k_cube, disc147_even_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_even_k, not_quarticArith147_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_even_2_3 (j : ℕ) :
    d2arith 2 3 (2 ^ (2 * j) * 3) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_even_k, disc147_even_neg_k, disc147_even_coeff6, disc147_even_neg_coeff6, disc147_even_coeff24, disc147_even_neg_coeff24, disc147_even_coeff12, disc147_even_neg_coeff12, disc147_even_coeff54cube, disc147_even_neg_coeff54cube, disc147_even_coeff216cube, disc147_even_neg_coeff216cube, disc147_even_coeff27cube, disc147_even_neg_coeff27cube, disc147_even_mon2k, disc147_even_neg_mon2k, disc147_even_mon4k, disc147_even_neg_mon4k, disc147_even_mon8k, disc147_even_neg_mon8k, disc147_even_k_mul_two, disc147_even_neg_k_mul_two, disc147_even_k_mul_two_pow_one, disc147_even_neg_k_mul_two_pow_one, disc147_even_k_mul_two_pow_three, disc147_even_neg_k_mul_two_pow_three, disc147_even_k_mul_eight, disc147_even_neg_k_mul_eight, disc147_even_four_k, disc147_even_neg_four_k, disc147_even_k_cube_mul_two, disc147_even_neg_k_cube_mul_two, disc147_even_k_cube_mul_two_pow_one, disc147_even_neg_k_cube_mul_two_pow_one, disc147_even_k_cube_mul_two_pow_three, disc147_even_neg_k_cube_mul_two_pow_three, disc147_even_k_cube_mul_eight, disc147_even_neg_k_cube_mul_eight, disc147_even_k_cube, disc147_even_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_even_k, not_quarticArith147_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_even_2_6 (j : ℕ) :
    d2arith 2 6 (2 ^ (2 * j) * 3) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_even_k, disc147_even_neg_k, disc147_even_coeff6, disc147_even_neg_coeff6, disc147_even_coeff24, disc147_even_neg_coeff24, disc147_even_coeff12, disc147_even_neg_coeff12, disc147_even_coeff54cube, disc147_even_neg_coeff54cube, disc147_even_coeff216cube, disc147_even_neg_coeff216cube, disc147_even_coeff27cube, disc147_even_neg_coeff27cube, disc147_even_mon2k, disc147_even_neg_mon2k, disc147_even_mon4k, disc147_even_neg_mon4k, disc147_even_mon8k, disc147_even_neg_mon8k, disc147_even_k_mul_two, disc147_even_neg_k_mul_two, disc147_even_k_mul_two_pow_one, disc147_even_neg_k_mul_two_pow_one, disc147_even_k_mul_two_pow_three, disc147_even_neg_k_mul_two_pow_three, disc147_even_k_mul_eight, disc147_even_neg_k_mul_eight, disc147_even_four_k, disc147_even_neg_four_k, disc147_even_k_cube_mul_two, disc147_even_neg_k_cube_mul_two, disc147_even_k_cube_mul_two_pow_one, disc147_even_neg_k_cube_mul_two_pow_one, disc147_even_k_cube_mul_two_pow_three, disc147_even_neg_k_cube_mul_two_pow_three, disc147_even_k_cube_mul_eight, disc147_even_neg_k_cube_mul_eight, disc147_even_k_cube, disc147_even_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_even_k, not_quarticArith147_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_even_3_1 (j : ℕ) :
    d2arith 3 1 (2 ^ (2 * j) * 3) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_even_k, disc147_even_neg_k, disc147_even_coeff6, disc147_even_neg_coeff6, disc147_even_coeff24, disc147_even_neg_coeff24, disc147_even_coeff12, disc147_even_neg_coeff12, disc147_even_coeff54cube, disc147_even_neg_coeff54cube, disc147_even_coeff216cube, disc147_even_neg_coeff216cube, disc147_even_coeff27cube, disc147_even_neg_coeff27cube, disc147_even_mon2k, disc147_even_neg_mon2k, disc147_even_mon4k, disc147_even_neg_mon4k, disc147_even_mon8k, disc147_even_neg_mon8k, disc147_even_k_mul_two, disc147_even_neg_k_mul_two, disc147_even_k_mul_two_pow_one, disc147_even_neg_k_mul_two_pow_one, disc147_even_k_mul_two_pow_three, disc147_even_neg_k_mul_two_pow_three, disc147_even_k_mul_eight, disc147_even_neg_k_mul_eight, disc147_even_four_k, disc147_even_neg_four_k, disc147_even_k_cube_mul_two, disc147_even_neg_k_cube_mul_two, disc147_even_k_cube_mul_two_pow_one, disc147_even_neg_k_cube_mul_two_pow_one, disc147_even_k_cube_mul_two_pow_three, disc147_even_neg_k_cube_mul_two_pow_three, disc147_even_k_cube_mul_eight, disc147_even_neg_k_cube_mul_eight, disc147_even_k_cube, disc147_even_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_even_k, not_quarticArith147_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_even_3_2 (j : ℕ) :
    d2arith 3 2 (2 ^ (2 * j) * 3) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_even_k, disc147_even_neg_k, disc147_even_coeff6, disc147_even_neg_coeff6, disc147_even_coeff24, disc147_even_neg_coeff24, disc147_even_coeff12, disc147_even_neg_coeff12, disc147_even_coeff54cube, disc147_even_neg_coeff54cube, disc147_even_coeff216cube, disc147_even_neg_coeff216cube, disc147_even_coeff27cube, disc147_even_neg_coeff27cube, disc147_even_mon2k, disc147_even_neg_mon2k, disc147_even_mon4k, disc147_even_neg_mon4k, disc147_even_mon8k, disc147_even_neg_mon8k, disc147_even_k_mul_two, disc147_even_neg_k_mul_two, disc147_even_k_mul_two_pow_one, disc147_even_neg_k_mul_two_pow_one, disc147_even_k_mul_two_pow_three, disc147_even_neg_k_mul_two_pow_three, disc147_even_k_mul_eight, disc147_even_neg_k_mul_eight, disc147_even_four_k, disc147_even_neg_four_k, disc147_even_k_cube_mul_two, disc147_even_neg_k_cube_mul_two, disc147_even_k_cube_mul_two_pow_one, disc147_even_neg_k_cube_mul_two_pow_one, disc147_even_k_cube_mul_two_pow_three, disc147_even_neg_k_cube_mul_two_pow_three, disc147_even_k_cube_mul_eight, disc147_even_neg_k_cube_mul_eight, disc147_even_k_cube, disc147_even_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_even_k, not_quarticArith147_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_even_3_3 (j : ℕ) :
    d2arith 3 3 (2 ^ (2 * j) * 3) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_even_k, disc147_even_neg_k, disc147_even_coeff6, disc147_even_neg_coeff6, disc147_even_coeff24, disc147_even_neg_coeff24, disc147_even_coeff12, disc147_even_neg_coeff12, disc147_even_coeff54cube, disc147_even_neg_coeff54cube, disc147_even_coeff216cube, disc147_even_neg_coeff216cube, disc147_even_coeff27cube, disc147_even_neg_coeff27cube, disc147_even_mon2k, disc147_even_neg_mon2k, disc147_even_mon4k, disc147_even_neg_mon4k, disc147_even_mon8k, disc147_even_neg_mon8k, disc147_even_k_mul_two, disc147_even_neg_k_mul_two, disc147_even_k_mul_two_pow_one, disc147_even_neg_k_mul_two_pow_one, disc147_even_k_mul_two_pow_three, disc147_even_neg_k_mul_two_pow_three, disc147_even_k_mul_eight, disc147_even_neg_k_mul_eight, disc147_even_four_k, disc147_even_neg_four_k, disc147_even_k_cube_mul_two, disc147_even_neg_k_cube_mul_two, disc147_even_k_cube_mul_two_pow_one, disc147_even_neg_k_cube_mul_two_pow_one, disc147_even_k_cube_mul_two_pow_three, disc147_even_neg_k_cube_mul_two_pow_three, disc147_even_k_cube_mul_eight, disc147_even_neg_k_cube_mul_eight, disc147_even_k_cube, disc147_even_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_even_k, not_quarticArith147_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_even_3_6 (j : ℕ) :
    d2arith 3 6 (2 ^ (2 * j) * 3) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_even_k, disc147_even_neg_k, disc147_even_coeff6, disc147_even_neg_coeff6, disc147_even_coeff24, disc147_even_neg_coeff24, disc147_even_coeff12, disc147_even_neg_coeff12, disc147_even_coeff54cube, disc147_even_neg_coeff54cube, disc147_even_coeff216cube, disc147_even_neg_coeff216cube, disc147_even_coeff27cube, disc147_even_neg_coeff27cube, disc147_even_mon2k, disc147_even_neg_mon2k, disc147_even_mon4k, disc147_even_neg_mon4k, disc147_even_mon8k, disc147_even_neg_mon8k, disc147_even_k_mul_two, disc147_even_neg_k_mul_two, disc147_even_k_mul_two_pow_one, disc147_even_neg_k_mul_two_pow_one, disc147_even_k_mul_two_pow_three, disc147_even_neg_k_mul_two_pow_three, disc147_even_k_mul_eight, disc147_even_neg_k_mul_eight, disc147_even_four_k, disc147_even_neg_four_k, disc147_even_k_cube_mul_two, disc147_even_neg_k_cube_mul_two, disc147_even_k_cube_mul_two_pow_one, disc147_even_neg_k_cube_mul_two_pow_one, disc147_even_k_cube_mul_two_pow_three, disc147_even_neg_k_cube_mul_two_pow_three, disc147_even_k_cube_mul_eight, disc147_even_neg_k_cube_mul_eight, disc147_even_k_cube, disc147_even_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_even_k, not_quarticArith147_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_even_6_1 (j : ℕ) :
    d2arith 6 1 (2 ^ (2 * j) * 3) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_even_k, disc147_even_neg_k, disc147_even_coeff6, disc147_even_neg_coeff6, disc147_even_coeff24, disc147_even_neg_coeff24, disc147_even_coeff12, disc147_even_neg_coeff12, disc147_even_coeff54cube, disc147_even_neg_coeff54cube, disc147_even_coeff216cube, disc147_even_neg_coeff216cube, disc147_even_coeff27cube, disc147_even_neg_coeff27cube, disc147_even_mon2k, disc147_even_neg_mon2k, disc147_even_mon4k, disc147_even_neg_mon4k, disc147_even_mon8k, disc147_even_neg_mon8k, disc147_even_k_mul_two, disc147_even_neg_k_mul_two, disc147_even_k_mul_two_pow_one, disc147_even_neg_k_mul_two_pow_one, disc147_even_k_mul_two_pow_three, disc147_even_neg_k_mul_two_pow_three, disc147_even_k_mul_eight, disc147_even_neg_k_mul_eight, disc147_even_four_k, disc147_even_neg_four_k, disc147_even_k_cube_mul_two, disc147_even_neg_k_cube_mul_two, disc147_even_k_cube_mul_two_pow_one, disc147_even_neg_k_cube_mul_two_pow_one, disc147_even_k_cube_mul_two_pow_three, disc147_even_neg_k_cube_mul_two_pow_three, disc147_even_k_cube_mul_eight, disc147_even_neg_k_cube_mul_eight, disc147_even_k_cube, disc147_even_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_even_k, not_quarticArith147_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_even_6_2 (j : ℕ) :
    d2arith 6 2 (2 ^ (2 * j) * 3) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_even_k, disc147_even_neg_k, disc147_even_coeff6, disc147_even_neg_coeff6, disc147_even_coeff24, disc147_even_neg_coeff24, disc147_even_coeff12, disc147_even_neg_coeff12, disc147_even_coeff54cube, disc147_even_neg_coeff54cube, disc147_even_coeff216cube, disc147_even_neg_coeff216cube, disc147_even_coeff27cube, disc147_even_neg_coeff27cube, disc147_even_mon2k, disc147_even_neg_mon2k, disc147_even_mon4k, disc147_even_neg_mon4k, disc147_even_mon8k, disc147_even_neg_mon8k, disc147_even_k_mul_two, disc147_even_neg_k_mul_two, disc147_even_k_mul_two_pow_one, disc147_even_neg_k_mul_two_pow_one, disc147_even_k_mul_two_pow_three, disc147_even_neg_k_mul_two_pow_three, disc147_even_k_mul_eight, disc147_even_neg_k_mul_eight, disc147_even_four_k, disc147_even_neg_four_k, disc147_even_k_cube_mul_two, disc147_even_neg_k_cube_mul_two, disc147_even_k_cube_mul_two_pow_one, disc147_even_neg_k_cube_mul_two_pow_one, disc147_even_k_cube_mul_two_pow_three, disc147_even_neg_k_cube_mul_two_pow_three, disc147_even_k_cube_mul_eight, disc147_even_neg_k_cube_mul_eight, disc147_even_k_cube, disc147_even_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_even_k, not_quarticArith147_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_even_6_3 (j : ℕ) :
    d2arith 6 3 (2 ^ (2 * j) * 3) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_even_k, disc147_even_neg_k, disc147_even_coeff6, disc147_even_neg_coeff6, disc147_even_coeff24, disc147_even_neg_coeff24, disc147_even_coeff12, disc147_even_neg_coeff12, disc147_even_coeff54cube, disc147_even_neg_coeff54cube, disc147_even_coeff216cube, disc147_even_neg_coeff216cube, disc147_even_coeff27cube, disc147_even_neg_coeff27cube, disc147_even_mon2k, disc147_even_neg_mon2k, disc147_even_mon4k, disc147_even_neg_mon4k, disc147_even_mon8k, disc147_even_neg_mon8k, disc147_even_k_mul_two, disc147_even_neg_k_mul_two, disc147_even_k_mul_two_pow_one, disc147_even_neg_k_mul_two_pow_one, disc147_even_k_mul_two_pow_three, disc147_even_neg_k_mul_two_pow_three, disc147_even_k_mul_eight, disc147_even_neg_k_mul_eight, disc147_even_four_k, disc147_even_neg_four_k, disc147_even_k_cube_mul_two, disc147_even_neg_k_cube_mul_two, disc147_even_k_cube_mul_two_pow_one, disc147_even_neg_k_cube_mul_two_pow_one, disc147_even_k_cube_mul_two_pow_three, disc147_even_neg_k_cube_mul_two_pow_three, disc147_even_k_cube_mul_eight, disc147_even_neg_k_cube_mul_eight, disc147_even_k_cube, disc147_even_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_even_k, not_quarticArith147_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_even_6_6 (j : ℕ) :
    d2arith 6 6 (2 ^ (2 * j) * 3) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_even_k, disc147_even_neg_k, disc147_even_coeff6, disc147_even_neg_coeff6, disc147_even_coeff24, disc147_even_neg_coeff24, disc147_even_coeff12, disc147_even_neg_coeff12, disc147_even_coeff54cube, disc147_even_neg_coeff54cube, disc147_even_coeff216cube, disc147_even_neg_coeff216cube, disc147_even_coeff27cube, disc147_even_neg_coeff27cube, disc147_even_mon2k, disc147_even_neg_mon2k, disc147_even_mon4k, disc147_even_neg_mon4k, disc147_even_mon8k, disc147_even_neg_mon8k, disc147_even_k_mul_two, disc147_even_neg_k_mul_two, disc147_even_k_mul_two_pow_one, disc147_even_neg_k_mul_two_pow_one, disc147_even_k_mul_two_pow_three, disc147_even_neg_k_mul_two_pow_three, disc147_even_k_mul_eight, disc147_even_neg_k_mul_eight, disc147_even_four_k, disc147_even_neg_four_k, disc147_even_k_cube_mul_two, disc147_even_neg_k_cube_mul_two, disc147_even_k_cube_mul_two_pow_one, disc147_even_neg_k_cube_mul_two_pow_one, disc147_even_k_cube_mul_two_pow_three, disc147_even_neg_k_cube_mul_two_pow_three, disc147_even_k_cube_mul_eight, disc147_even_neg_k_cube_mul_eight, disc147_even_k_cube, disc147_even_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_even_k, not_quarticArith147_even_four_k, Nat.odd_iff, Nat.even_iff]

/-- `d2arith` table, `odd` class: values over `{1, 2, 3, 6}²` uniformly in `j`. -/
theorem d2arith147_odd_1_1 (j : ℕ) :
    d2arith 1 1 (2 ^ (2 * j + 1) * 3) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_odd_k, disc147_odd_neg_k, disc147_odd_coeff6, disc147_odd_neg_coeff6, disc147_odd_coeff24, disc147_odd_neg_coeff24, disc147_odd_coeff12, disc147_odd_neg_coeff12, disc147_odd_coeff54cube, disc147_odd_neg_coeff54cube, disc147_odd_coeff216cube, disc147_odd_neg_coeff216cube, disc147_odd_coeff27cube, disc147_odd_neg_coeff27cube, disc147_odd_mon2k, disc147_odd_neg_mon2k, disc147_odd_mon4k, disc147_odd_neg_mon4k, disc147_odd_mon8k, disc147_odd_neg_mon8k, disc147_odd_k_mul_two, disc147_odd_neg_k_mul_two, disc147_odd_k_mul_two_pow_one, disc147_odd_neg_k_mul_two_pow_one, disc147_odd_k_mul_two_pow_three, disc147_odd_neg_k_mul_two_pow_three, disc147_odd_k_mul_eight, disc147_odd_neg_k_mul_eight, disc147_odd_four_k, disc147_odd_neg_four_k, disc147_odd_k_cube_mul_two, disc147_odd_neg_k_cube_mul_two, disc147_odd_k_cube_mul_two_pow_one, disc147_odd_neg_k_cube_mul_two_pow_one, disc147_odd_k_cube_mul_two_pow_three, disc147_odd_neg_k_cube_mul_two_pow_three, disc147_odd_k_cube_mul_eight, disc147_odd_neg_k_cube_mul_eight, disc147_odd_k_cube, disc147_odd_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_odd_k, not_quarticArith147_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_odd_1_2 (j : ℕ) :
    d2arith 1 2 (2 ^ (2 * j + 1) * 3) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_odd_k, disc147_odd_neg_k, disc147_odd_coeff6, disc147_odd_neg_coeff6, disc147_odd_coeff24, disc147_odd_neg_coeff24, disc147_odd_coeff12, disc147_odd_neg_coeff12, disc147_odd_coeff54cube, disc147_odd_neg_coeff54cube, disc147_odd_coeff216cube, disc147_odd_neg_coeff216cube, disc147_odd_coeff27cube, disc147_odd_neg_coeff27cube, disc147_odd_mon2k, disc147_odd_neg_mon2k, disc147_odd_mon4k, disc147_odd_neg_mon4k, disc147_odd_mon8k, disc147_odd_neg_mon8k, disc147_odd_k_mul_two, disc147_odd_neg_k_mul_two, disc147_odd_k_mul_two_pow_one, disc147_odd_neg_k_mul_two_pow_one, disc147_odd_k_mul_two_pow_three, disc147_odd_neg_k_mul_two_pow_three, disc147_odd_k_mul_eight, disc147_odd_neg_k_mul_eight, disc147_odd_four_k, disc147_odd_neg_four_k, disc147_odd_k_cube_mul_two, disc147_odd_neg_k_cube_mul_two, disc147_odd_k_cube_mul_two_pow_one, disc147_odd_neg_k_cube_mul_two_pow_one, disc147_odd_k_cube_mul_two_pow_three, disc147_odd_neg_k_cube_mul_two_pow_three, disc147_odd_k_cube_mul_eight, disc147_odd_neg_k_cube_mul_eight, disc147_odd_k_cube, disc147_odd_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_odd_k, not_quarticArith147_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_odd_1_3 (j : ℕ) :
    d2arith 1 3 (2 ^ (2 * j + 1) * 3) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_odd_k, disc147_odd_neg_k, disc147_odd_coeff6, disc147_odd_neg_coeff6, disc147_odd_coeff24, disc147_odd_neg_coeff24, disc147_odd_coeff12, disc147_odd_neg_coeff12, disc147_odd_coeff54cube, disc147_odd_neg_coeff54cube, disc147_odd_coeff216cube, disc147_odd_neg_coeff216cube, disc147_odd_coeff27cube, disc147_odd_neg_coeff27cube, disc147_odd_mon2k, disc147_odd_neg_mon2k, disc147_odd_mon4k, disc147_odd_neg_mon4k, disc147_odd_mon8k, disc147_odd_neg_mon8k, disc147_odd_k_mul_two, disc147_odd_neg_k_mul_two, disc147_odd_k_mul_two_pow_one, disc147_odd_neg_k_mul_two_pow_one, disc147_odd_k_mul_two_pow_three, disc147_odd_neg_k_mul_two_pow_three, disc147_odd_k_mul_eight, disc147_odd_neg_k_mul_eight, disc147_odd_four_k, disc147_odd_neg_four_k, disc147_odd_k_cube_mul_two, disc147_odd_neg_k_cube_mul_two, disc147_odd_k_cube_mul_two_pow_one, disc147_odd_neg_k_cube_mul_two_pow_one, disc147_odd_k_cube_mul_two_pow_three, disc147_odd_neg_k_cube_mul_two_pow_three, disc147_odd_k_cube_mul_eight, disc147_odd_neg_k_cube_mul_eight, disc147_odd_k_cube, disc147_odd_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_odd_k, not_quarticArith147_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_odd_1_6 (j : ℕ) :
    d2arith 1 6 (2 ^ (2 * j + 1) * 3) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_odd_k, disc147_odd_neg_k, disc147_odd_coeff6, disc147_odd_neg_coeff6, disc147_odd_coeff24, disc147_odd_neg_coeff24, disc147_odd_coeff12, disc147_odd_neg_coeff12, disc147_odd_coeff54cube, disc147_odd_neg_coeff54cube, disc147_odd_coeff216cube, disc147_odd_neg_coeff216cube, disc147_odd_coeff27cube, disc147_odd_neg_coeff27cube, disc147_odd_mon2k, disc147_odd_neg_mon2k, disc147_odd_mon4k, disc147_odd_neg_mon4k, disc147_odd_mon8k, disc147_odd_neg_mon8k, disc147_odd_k_mul_two, disc147_odd_neg_k_mul_two, disc147_odd_k_mul_two_pow_one, disc147_odd_neg_k_mul_two_pow_one, disc147_odd_k_mul_two_pow_three, disc147_odd_neg_k_mul_two_pow_three, disc147_odd_k_mul_eight, disc147_odd_neg_k_mul_eight, disc147_odd_four_k, disc147_odd_neg_four_k, disc147_odd_k_cube_mul_two, disc147_odd_neg_k_cube_mul_two, disc147_odd_k_cube_mul_two_pow_one, disc147_odd_neg_k_cube_mul_two_pow_one, disc147_odd_k_cube_mul_two_pow_three, disc147_odd_neg_k_cube_mul_two_pow_three, disc147_odd_k_cube_mul_eight, disc147_odd_neg_k_cube_mul_eight, disc147_odd_k_cube, disc147_odd_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_odd_k, not_quarticArith147_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_odd_2_1 (j : ℕ) :
    d2arith 2 1 (2 ^ (2 * j + 1) * 3) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_odd_k, disc147_odd_neg_k, disc147_odd_coeff6, disc147_odd_neg_coeff6, disc147_odd_coeff24, disc147_odd_neg_coeff24, disc147_odd_coeff12, disc147_odd_neg_coeff12, disc147_odd_coeff54cube, disc147_odd_neg_coeff54cube, disc147_odd_coeff216cube, disc147_odd_neg_coeff216cube, disc147_odd_coeff27cube, disc147_odd_neg_coeff27cube, disc147_odd_mon2k, disc147_odd_neg_mon2k, disc147_odd_mon4k, disc147_odd_neg_mon4k, disc147_odd_mon8k, disc147_odd_neg_mon8k, disc147_odd_k_mul_two, disc147_odd_neg_k_mul_two, disc147_odd_k_mul_two_pow_one, disc147_odd_neg_k_mul_two_pow_one, disc147_odd_k_mul_two_pow_three, disc147_odd_neg_k_mul_two_pow_three, disc147_odd_k_mul_eight, disc147_odd_neg_k_mul_eight, disc147_odd_four_k, disc147_odd_neg_four_k, disc147_odd_k_cube_mul_two, disc147_odd_neg_k_cube_mul_two, disc147_odd_k_cube_mul_two_pow_one, disc147_odd_neg_k_cube_mul_two_pow_one, disc147_odd_k_cube_mul_two_pow_three, disc147_odd_neg_k_cube_mul_two_pow_three, disc147_odd_k_cube_mul_eight, disc147_odd_neg_k_cube_mul_eight, disc147_odd_k_cube, disc147_odd_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_odd_k, not_quarticArith147_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_odd_2_2 (j : ℕ) :
    d2arith 2 2 (2 ^ (2 * j + 1) * 3) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_odd_k, disc147_odd_neg_k, disc147_odd_coeff6, disc147_odd_neg_coeff6, disc147_odd_coeff24, disc147_odd_neg_coeff24, disc147_odd_coeff12, disc147_odd_neg_coeff12, disc147_odd_coeff54cube, disc147_odd_neg_coeff54cube, disc147_odd_coeff216cube, disc147_odd_neg_coeff216cube, disc147_odd_coeff27cube, disc147_odd_neg_coeff27cube, disc147_odd_mon2k, disc147_odd_neg_mon2k, disc147_odd_mon4k, disc147_odd_neg_mon4k, disc147_odd_mon8k, disc147_odd_neg_mon8k, disc147_odd_k_mul_two, disc147_odd_neg_k_mul_two, disc147_odd_k_mul_two_pow_one, disc147_odd_neg_k_mul_two_pow_one, disc147_odd_k_mul_two_pow_three, disc147_odd_neg_k_mul_two_pow_three, disc147_odd_k_mul_eight, disc147_odd_neg_k_mul_eight, disc147_odd_four_k, disc147_odd_neg_four_k, disc147_odd_k_cube_mul_two, disc147_odd_neg_k_cube_mul_two, disc147_odd_k_cube_mul_two_pow_one, disc147_odd_neg_k_cube_mul_two_pow_one, disc147_odd_k_cube_mul_two_pow_three, disc147_odd_neg_k_cube_mul_two_pow_three, disc147_odd_k_cube_mul_eight, disc147_odd_neg_k_cube_mul_eight, disc147_odd_k_cube, disc147_odd_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_odd_k, not_quarticArith147_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_odd_2_3 (j : ℕ) :
    d2arith 2 3 (2 ^ (2 * j + 1) * 3) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_odd_k, disc147_odd_neg_k, disc147_odd_coeff6, disc147_odd_neg_coeff6, disc147_odd_coeff24, disc147_odd_neg_coeff24, disc147_odd_coeff12, disc147_odd_neg_coeff12, disc147_odd_coeff54cube, disc147_odd_neg_coeff54cube, disc147_odd_coeff216cube, disc147_odd_neg_coeff216cube, disc147_odd_coeff27cube, disc147_odd_neg_coeff27cube, disc147_odd_mon2k, disc147_odd_neg_mon2k, disc147_odd_mon4k, disc147_odd_neg_mon4k, disc147_odd_mon8k, disc147_odd_neg_mon8k, disc147_odd_k_mul_two, disc147_odd_neg_k_mul_two, disc147_odd_k_mul_two_pow_one, disc147_odd_neg_k_mul_two_pow_one, disc147_odd_k_mul_two_pow_three, disc147_odd_neg_k_mul_two_pow_three, disc147_odd_k_mul_eight, disc147_odd_neg_k_mul_eight, disc147_odd_four_k, disc147_odd_neg_four_k, disc147_odd_k_cube_mul_two, disc147_odd_neg_k_cube_mul_two, disc147_odd_k_cube_mul_two_pow_one, disc147_odd_neg_k_cube_mul_two_pow_one, disc147_odd_k_cube_mul_two_pow_three, disc147_odd_neg_k_cube_mul_two_pow_three, disc147_odd_k_cube_mul_eight, disc147_odd_neg_k_cube_mul_eight, disc147_odd_k_cube, disc147_odd_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_odd_k, not_quarticArith147_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_odd_2_6 (j : ℕ) :
    d2arith 2 6 (2 ^ (2 * j + 1) * 3) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_odd_k, disc147_odd_neg_k, disc147_odd_coeff6, disc147_odd_neg_coeff6, disc147_odd_coeff24, disc147_odd_neg_coeff24, disc147_odd_coeff12, disc147_odd_neg_coeff12, disc147_odd_coeff54cube, disc147_odd_neg_coeff54cube, disc147_odd_coeff216cube, disc147_odd_neg_coeff216cube, disc147_odd_coeff27cube, disc147_odd_neg_coeff27cube, disc147_odd_mon2k, disc147_odd_neg_mon2k, disc147_odd_mon4k, disc147_odd_neg_mon4k, disc147_odd_mon8k, disc147_odd_neg_mon8k, disc147_odd_k_mul_two, disc147_odd_neg_k_mul_two, disc147_odd_k_mul_two_pow_one, disc147_odd_neg_k_mul_two_pow_one, disc147_odd_k_mul_two_pow_three, disc147_odd_neg_k_mul_two_pow_three, disc147_odd_k_mul_eight, disc147_odd_neg_k_mul_eight, disc147_odd_four_k, disc147_odd_neg_four_k, disc147_odd_k_cube_mul_two, disc147_odd_neg_k_cube_mul_two, disc147_odd_k_cube_mul_two_pow_one, disc147_odd_neg_k_cube_mul_two_pow_one, disc147_odd_k_cube_mul_two_pow_three, disc147_odd_neg_k_cube_mul_two_pow_three, disc147_odd_k_cube_mul_eight, disc147_odd_neg_k_cube_mul_eight, disc147_odd_k_cube, disc147_odd_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_odd_k, not_quarticArith147_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_odd_3_1 (j : ℕ) :
    d2arith 3 1 (2 ^ (2 * j + 1) * 3) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_odd_k, disc147_odd_neg_k, disc147_odd_coeff6, disc147_odd_neg_coeff6, disc147_odd_coeff24, disc147_odd_neg_coeff24, disc147_odd_coeff12, disc147_odd_neg_coeff12, disc147_odd_coeff54cube, disc147_odd_neg_coeff54cube, disc147_odd_coeff216cube, disc147_odd_neg_coeff216cube, disc147_odd_coeff27cube, disc147_odd_neg_coeff27cube, disc147_odd_mon2k, disc147_odd_neg_mon2k, disc147_odd_mon4k, disc147_odd_neg_mon4k, disc147_odd_mon8k, disc147_odd_neg_mon8k, disc147_odd_k_mul_two, disc147_odd_neg_k_mul_two, disc147_odd_k_mul_two_pow_one, disc147_odd_neg_k_mul_two_pow_one, disc147_odd_k_mul_two_pow_three, disc147_odd_neg_k_mul_two_pow_three, disc147_odd_k_mul_eight, disc147_odd_neg_k_mul_eight, disc147_odd_four_k, disc147_odd_neg_four_k, disc147_odd_k_cube_mul_two, disc147_odd_neg_k_cube_mul_two, disc147_odd_k_cube_mul_two_pow_one, disc147_odd_neg_k_cube_mul_two_pow_one, disc147_odd_k_cube_mul_two_pow_three, disc147_odd_neg_k_cube_mul_two_pow_three, disc147_odd_k_cube_mul_eight, disc147_odd_neg_k_cube_mul_eight, disc147_odd_k_cube, disc147_odd_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_odd_k, not_quarticArith147_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_odd_3_2 (j : ℕ) :
    d2arith 3 2 (2 ^ (2 * j + 1) * 3) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_odd_k, disc147_odd_neg_k, disc147_odd_coeff6, disc147_odd_neg_coeff6, disc147_odd_coeff24, disc147_odd_neg_coeff24, disc147_odd_coeff12, disc147_odd_neg_coeff12, disc147_odd_coeff54cube, disc147_odd_neg_coeff54cube, disc147_odd_coeff216cube, disc147_odd_neg_coeff216cube, disc147_odd_coeff27cube, disc147_odd_neg_coeff27cube, disc147_odd_mon2k, disc147_odd_neg_mon2k, disc147_odd_mon4k, disc147_odd_neg_mon4k, disc147_odd_mon8k, disc147_odd_neg_mon8k, disc147_odd_k_mul_two, disc147_odd_neg_k_mul_two, disc147_odd_k_mul_two_pow_one, disc147_odd_neg_k_mul_two_pow_one, disc147_odd_k_mul_two_pow_three, disc147_odd_neg_k_mul_two_pow_three, disc147_odd_k_mul_eight, disc147_odd_neg_k_mul_eight, disc147_odd_four_k, disc147_odd_neg_four_k, disc147_odd_k_cube_mul_two, disc147_odd_neg_k_cube_mul_two, disc147_odd_k_cube_mul_two_pow_one, disc147_odd_neg_k_cube_mul_two_pow_one, disc147_odd_k_cube_mul_two_pow_three, disc147_odd_neg_k_cube_mul_two_pow_three, disc147_odd_k_cube_mul_eight, disc147_odd_neg_k_cube_mul_eight, disc147_odd_k_cube, disc147_odd_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_odd_k, not_quarticArith147_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_odd_3_3 (j : ℕ) :
    d2arith 3 3 (2 ^ (2 * j + 1) * 3) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_odd_k, disc147_odd_neg_k, disc147_odd_coeff6, disc147_odd_neg_coeff6, disc147_odd_coeff24, disc147_odd_neg_coeff24, disc147_odd_coeff12, disc147_odd_neg_coeff12, disc147_odd_coeff54cube, disc147_odd_neg_coeff54cube, disc147_odd_coeff216cube, disc147_odd_neg_coeff216cube, disc147_odd_coeff27cube, disc147_odd_neg_coeff27cube, disc147_odd_mon2k, disc147_odd_neg_mon2k, disc147_odd_mon4k, disc147_odd_neg_mon4k, disc147_odd_mon8k, disc147_odd_neg_mon8k, disc147_odd_k_mul_two, disc147_odd_neg_k_mul_two, disc147_odd_k_mul_two_pow_one, disc147_odd_neg_k_mul_two_pow_one, disc147_odd_k_mul_two_pow_three, disc147_odd_neg_k_mul_two_pow_three, disc147_odd_k_mul_eight, disc147_odd_neg_k_mul_eight, disc147_odd_four_k, disc147_odd_neg_four_k, disc147_odd_k_cube_mul_two, disc147_odd_neg_k_cube_mul_two, disc147_odd_k_cube_mul_two_pow_one, disc147_odd_neg_k_cube_mul_two_pow_one, disc147_odd_k_cube_mul_two_pow_three, disc147_odd_neg_k_cube_mul_two_pow_three, disc147_odd_k_cube_mul_eight, disc147_odd_neg_k_cube_mul_eight, disc147_odd_k_cube, disc147_odd_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_odd_k, not_quarticArith147_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_odd_3_6 (j : ℕ) :
    d2arith 3 6 (2 ^ (2 * j + 1) * 3) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_odd_k, disc147_odd_neg_k, disc147_odd_coeff6, disc147_odd_neg_coeff6, disc147_odd_coeff24, disc147_odd_neg_coeff24, disc147_odd_coeff12, disc147_odd_neg_coeff12, disc147_odd_coeff54cube, disc147_odd_neg_coeff54cube, disc147_odd_coeff216cube, disc147_odd_neg_coeff216cube, disc147_odd_coeff27cube, disc147_odd_neg_coeff27cube, disc147_odd_mon2k, disc147_odd_neg_mon2k, disc147_odd_mon4k, disc147_odd_neg_mon4k, disc147_odd_mon8k, disc147_odd_neg_mon8k, disc147_odd_k_mul_two, disc147_odd_neg_k_mul_two, disc147_odd_k_mul_two_pow_one, disc147_odd_neg_k_mul_two_pow_one, disc147_odd_k_mul_two_pow_three, disc147_odd_neg_k_mul_two_pow_three, disc147_odd_k_mul_eight, disc147_odd_neg_k_mul_eight, disc147_odd_four_k, disc147_odd_neg_four_k, disc147_odd_k_cube_mul_two, disc147_odd_neg_k_cube_mul_two, disc147_odd_k_cube_mul_two_pow_one, disc147_odd_neg_k_cube_mul_two_pow_one, disc147_odd_k_cube_mul_two_pow_three, disc147_odd_neg_k_cube_mul_two_pow_three, disc147_odd_k_cube_mul_eight, disc147_odd_neg_k_cube_mul_eight, disc147_odd_k_cube, disc147_odd_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_odd_k, not_quarticArith147_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_odd_6_1 (j : ℕ) :
    d2arith 6 1 (2 ^ (2 * j + 1) * 3) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_odd_k, disc147_odd_neg_k, disc147_odd_coeff6, disc147_odd_neg_coeff6, disc147_odd_coeff24, disc147_odd_neg_coeff24, disc147_odd_coeff12, disc147_odd_neg_coeff12, disc147_odd_coeff54cube, disc147_odd_neg_coeff54cube, disc147_odd_coeff216cube, disc147_odd_neg_coeff216cube, disc147_odd_coeff27cube, disc147_odd_neg_coeff27cube, disc147_odd_mon2k, disc147_odd_neg_mon2k, disc147_odd_mon4k, disc147_odd_neg_mon4k, disc147_odd_mon8k, disc147_odd_neg_mon8k, disc147_odd_k_mul_two, disc147_odd_neg_k_mul_two, disc147_odd_k_mul_two_pow_one, disc147_odd_neg_k_mul_two_pow_one, disc147_odd_k_mul_two_pow_three, disc147_odd_neg_k_mul_two_pow_three, disc147_odd_k_mul_eight, disc147_odd_neg_k_mul_eight, disc147_odd_four_k, disc147_odd_neg_four_k, disc147_odd_k_cube_mul_two, disc147_odd_neg_k_cube_mul_two, disc147_odd_k_cube_mul_two_pow_one, disc147_odd_neg_k_cube_mul_two_pow_one, disc147_odd_k_cube_mul_two_pow_three, disc147_odd_neg_k_cube_mul_two_pow_three, disc147_odd_k_cube_mul_eight, disc147_odd_neg_k_cube_mul_eight, disc147_odd_k_cube, disc147_odd_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_odd_k, not_quarticArith147_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_odd_6_2 (j : ℕ) :
    d2arith 6 2 (2 ^ (2 * j + 1) * 3) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_odd_k, disc147_odd_neg_k, disc147_odd_coeff6, disc147_odd_neg_coeff6, disc147_odd_coeff24, disc147_odd_neg_coeff24, disc147_odd_coeff12, disc147_odd_neg_coeff12, disc147_odd_coeff54cube, disc147_odd_neg_coeff54cube, disc147_odd_coeff216cube, disc147_odd_neg_coeff216cube, disc147_odd_coeff27cube, disc147_odd_neg_coeff27cube, disc147_odd_mon2k, disc147_odd_neg_mon2k, disc147_odd_mon4k, disc147_odd_neg_mon4k, disc147_odd_mon8k, disc147_odd_neg_mon8k, disc147_odd_k_mul_two, disc147_odd_neg_k_mul_two, disc147_odd_k_mul_two_pow_one, disc147_odd_neg_k_mul_two_pow_one, disc147_odd_k_mul_two_pow_three, disc147_odd_neg_k_mul_two_pow_three, disc147_odd_k_mul_eight, disc147_odd_neg_k_mul_eight, disc147_odd_four_k, disc147_odd_neg_four_k, disc147_odd_k_cube_mul_two, disc147_odd_neg_k_cube_mul_two, disc147_odd_k_cube_mul_two_pow_one, disc147_odd_neg_k_cube_mul_two_pow_one, disc147_odd_k_cube_mul_two_pow_three, disc147_odd_neg_k_cube_mul_two_pow_three, disc147_odd_k_cube_mul_eight, disc147_odd_neg_k_cube_mul_eight, disc147_odd_k_cube, disc147_odd_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_odd_k, not_quarticArith147_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_odd_6_3 (j : ℕ) :
    d2arith 6 3 (2 ^ (2 * j + 1) * 3) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_odd_k, disc147_odd_neg_k, disc147_odd_coeff6, disc147_odd_neg_coeff6, disc147_odd_coeff24, disc147_odd_neg_coeff24, disc147_odd_coeff12, disc147_odd_neg_coeff12, disc147_odd_coeff54cube, disc147_odd_neg_coeff54cube, disc147_odd_coeff216cube, disc147_odd_neg_coeff216cube, disc147_odd_coeff27cube, disc147_odd_neg_coeff27cube, disc147_odd_mon2k, disc147_odd_neg_mon2k, disc147_odd_mon4k, disc147_odd_neg_mon4k, disc147_odd_mon8k, disc147_odd_neg_mon8k, disc147_odd_k_mul_two, disc147_odd_neg_k_mul_two, disc147_odd_k_mul_two_pow_one, disc147_odd_neg_k_mul_two_pow_one, disc147_odd_k_mul_two_pow_three, disc147_odd_neg_k_mul_two_pow_three, disc147_odd_k_mul_eight, disc147_odd_neg_k_mul_eight, disc147_odd_four_k, disc147_odd_neg_four_k, disc147_odd_k_cube_mul_two, disc147_odd_neg_k_cube_mul_two, disc147_odd_k_cube_mul_two_pow_one, disc147_odd_neg_k_cube_mul_two_pow_one, disc147_odd_k_cube_mul_two_pow_three, disc147_odd_neg_k_cube_mul_two_pow_three, disc147_odd_k_cube_mul_eight, disc147_odd_neg_k_cube_mul_eight, disc147_odd_k_cube, disc147_odd_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_odd_k, not_quarticArith147_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith147_odd_6_6 (j : ℕ) :
    d2arith 6 6 (2 ^ (2 * j + 1) * 3) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc147_odd_k, disc147_odd_neg_k, disc147_odd_coeff6, disc147_odd_neg_coeff6, disc147_odd_coeff24, disc147_odd_neg_coeff24, disc147_odd_coeff12, disc147_odd_neg_coeff12, disc147_odd_coeff54cube, disc147_odd_neg_coeff54cube, disc147_odd_coeff216cube, disc147_odd_neg_coeff216cube, disc147_odd_coeff27cube, disc147_odd_neg_coeff27cube, disc147_odd_mon2k, disc147_odd_neg_mon2k, disc147_odd_mon4k, disc147_odd_neg_mon4k, disc147_odd_mon8k, disc147_odd_neg_mon8k, disc147_odd_k_mul_two, disc147_odd_neg_k_mul_two, disc147_odd_k_mul_two_pow_one, disc147_odd_neg_k_mul_two_pow_one, disc147_odd_k_mul_two_pow_three, disc147_odd_neg_k_mul_two_pow_three, disc147_odd_k_mul_eight, disc147_odd_neg_k_mul_eight, disc147_odd_four_k, disc147_odd_neg_four_k, disc147_odd_k_cube_mul_two, disc147_odd_neg_k_cube_mul_two, disc147_odd_k_cube_mul_two_pow_one, disc147_odd_neg_k_cube_mul_two_pow_one, disc147_odd_k_cube_mul_two_pow_three, disc147_odd_neg_k_cube_mul_two_pow_three, disc147_odd_k_cube_mul_eight, disc147_odd_neg_k_cube_mul_eight, disc147_odd_k_cube, disc147_odd_neg_k_cube, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith147_odd_k, not_quarticArith147_odd_four_k, Nat.odd_iff, Nat.even_iff]

/-- `arithC` table, `even` class (from the `d2arith` table). -/
theorem arithC147_even_1_1 (j : ℕ) :
    arithC (2 ^ (2 * j) * 3) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_even_1_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_even_1_2 (j : ℕ) :
    arithC (2 ^ (2 * j) * 3) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_even_1_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_even_1_3 (j : ℕ) :
    arithC (2 ^ (2 * j) * 3) 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_even_1_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_even_1_6 (j : ℕ) :
    arithC (2 ^ (2 * j) * 3) 1 6 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_even_1_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_even_2_1 (j : ℕ) :
    arithC (2 ^ (2 * j) * 3) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_even_2_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_even_2_2 (j : ℕ) :
    arithC (2 ^ (2 * j) * 3) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_even_2_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_even_2_3 (j : ℕ) :
    arithC (2 ^ (2 * j) * 3) 2 3 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_even_2_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_even_2_6 (j : ℕ) :
    arithC (2 ^ (2 * j) * 3) 2 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_even_2_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_even_3_1 (j : ℕ) :
    arithC (2 ^ (2 * j) * 3) 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_even_3_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_even_3_2 (j : ℕ) :
    arithC (2 ^ (2 * j) * 3) 3 2 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_even_3_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_even_3_3 (j : ℕ) :
    arithC (2 ^ (2 * j) * 3) 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_even_3_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_even_3_6 (j : ℕ) :
    arithC (2 ^ (2 * j) * 3) 3 6 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_even_3_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_even_6_1 (j : ℕ) :
    arithC (2 ^ (2 * j) * 3) 6 1 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_even_6_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_even_6_2 (j : ℕ) :
    arithC (2 ^ (2 * j) * 3) 6 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_even_6_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_even_6_3 (j : ℕ) :
    arithC (2 ^ (2 * j) * 3) 6 3 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_even_6_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_even_6_6 (j : ℕ) :
    arithC (2 ^ (2 * j) * 3) 6 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_even_6_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]

/-- `arithC` table, `odd` class (from the `d2arith` table). -/
theorem arithC147_odd_1_1 (j : ℕ) :
    arithC (2 ^ (2 * j + 1) * 3) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_odd_1_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_odd_1_2 (j : ℕ) :
    arithC (2 ^ (2 * j + 1) * 3) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_odd_1_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_odd_1_3 (j : ℕ) :
    arithC (2 ^ (2 * j + 1) * 3) 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_odd_1_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_odd_1_6 (j : ℕ) :
    arithC (2 ^ (2 * j + 1) * 3) 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_odd_1_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_odd_2_1 (j : ℕ) :
    arithC (2 ^ (2 * j + 1) * 3) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_odd_2_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_odd_2_2 (j : ℕ) :
    arithC (2 ^ (2 * j + 1) * 3) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_odd_2_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_odd_2_3 (j : ℕ) :
    arithC (2 ^ (2 * j + 1) * 3) 2 3 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_odd_2_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_odd_2_6 (j : ℕ) :
    arithC (2 ^ (2 * j + 1) * 3) 2 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_odd_2_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_odd_3_1 (j : ℕ) :
    arithC (2 ^ (2 * j + 1) * 3) 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_odd_3_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_odd_3_2 (j : ℕ) :
    arithC (2 ^ (2 * j + 1) * 3) 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_odd_3_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_odd_3_3 (j : ℕ) :
    arithC (2 ^ (2 * j + 1) * 3) 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_odd_3_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_odd_3_6 (j : ℕ) :
    arithC (2 ^ (2 * j + 1) * 3) 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_odd_3_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_odd_6_1 (j : ℕ) :
    arithC (2 ^ (2 * j + 1) * 3) 6 1 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_odd_6_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_odd_6_2 (j : ℕ) :
    arithC (2 ^ (2 * j + 1) * 3) 6 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_odd_6_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_odd_6_3 (j : ℕ) :
    arithC (2 ^ (2 * j + 1) * 3) 6 3 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_odd_6_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC147_odd_6_6 (j : ℕ) :
    arithC (2 ^ (2 * j + 1) * 3) 6 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith147_odd_6_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]

/-- Base sum over `{2, 3}`, `even` class: exact value `5 / 18`. -/
theorem deltaSumOver147_even_two_three (j : ℕ) :
    deltaSumOver (2 ^ (2 * j) * 3) {2, 3} = 5 / 18 := by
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
  norm_num [arithC147_even_1_1, arithC147_even_1_2, arithC147_even_1_3, arithC147_even_1_6, arithC147_even_2_1, arithC147_even_2_2, arithC147_even_2_3, arithC147_even_2_6, arithC147_even_3_1, arithC147_even_3_2, arithC147_even_3_3, arithC147_even_3_6, arithC147_even_6_1, arithC147_even_6_2, arithC147_even_6_3, arithC147_even_6_6]

/-- Base sum over `{2, 3}`, `odd` class: exact value `35 / 144`. -/
theorem deltaSumOver147_odd_two_three (j : ℕ) :
    deltaSumOver (2 ^ (2 * j + 1) * 3) {2, 3} = 35 / 144 := by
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
  norm_num [arithC147_odd_1_1, arithC147_odd_1_2, arithC147_odd_1_3, arithC147_odd_1_6, arithC147_odd_2_1, arithC147_odd_2_2, arithC147_odd_2_3, arithC147_odd_2_6, arithC147_odd_3_1, arithC147_odd_3_2, arithC147_odd_3_3, arithC147_odd_3_6, arithC147_odd_6_1, arithC147_odd_6_2, arithC147_odd_6_3, arithC147_odd_6_6]

/-! ## (D) `DeltaBasePosFour` uniformly in `s`

`DeltaBasePosFour k` requires a cutoff `yB ≥ max 2 k.natAbs`
(Phase 75), so `yB = 3` is unavailable.  Take `yB = k.natAbs = 2 ^ s · 3`
and split `primeSetUpTo yB = primeSetUpTo 3 ∪ primesBetween 3 yB`.
Every prime `q > 3` does not divide `2 ^ s · 3`, so
`d2InvAtPrime_of_not_dvd` and `deltaSumOver_union_prod` apply —
uniformly in `s`, with no enumeration of primes `≤ 2 ^ s · 3`. -/

theorem not_prime_dvd147_two_pow_mul_three {q s : ℕ} (hq : q.Prime)
    (hq3 : 3 < q) : ¬ q ∣ 2 ^ s * 3 := by
  intro hd
  rcases (hq.dvd_mul).mp hd with h2 | h3
  · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (hq.dvd_of_dvd_pow h2)
    omega
  · have hq_eq : q = 3 :=
      (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3
    omega

/-- Generic split: positivity at `yB = k.natAbs ≥ 3` from positivity of
the `{2, 3}` base sum, provided no prime `> 3` divides `k`. -/
theorem deltaBasePosFour147_of_base_pos {k : ℤ} {yB : ℕ} (hk : k ≠ 0)
    (hkabs : k.natAbs = yB) (hyB : 3 ≤ yB)
    (hndvd : ∀ q : ℕ, q.Prime → 3 < q → ¬ q ∣ k.natAbs)
    (hbase : 0 < deltaSumOver k {2, 3}) :
    DeltaBasePosFour k := by
  refine ⟨yB, ?_, ?_⟩
  · rw [hkabs]
    exact max_le_iff.mpr ⟨by omega, le_refl yB⟩
  · have hsplit : deltaSumOver k (primeSetUpTo yB) =
        deltaSumOver k (primeSetUpTo 3) *
          ∏ q ∈ primesBetween 3 yB, localFactor q := by
      rw [primeSetUpTo_eq_union hyB]
      apply deltaSumOver_union_prod disjoint_primeSetUpTo_primesBetween
      · intro p hp
        simp only [primeSetUpTo, Finset.mem_filter] at hp
        exact hp.2
      · intro q hq
        obtain ⟨hqprime, hqgt, -⟩ := mem_primesBetween_prime hq
        exact ⟨hqprime, by omega⟩
      · intro q hq
        obtain ⟨hqprime, hqgt, -⟩ := mem_primesBetween_prime hq
        exact d2InvAtPrime_of_not_dvd hk hqprime (by omega) (hndvd q hqprime hqgt)
    have h3eq : primeSetUpTo 3 = ({2, 3} : Finset ℕ) := by decide
    rw [hsplit]
    apply mul_pos
    · rw [h3eq]; exact hbase
    · apply Finset.prod_pos
      intro q hq
      obtain ⟨hqprime, hqgt, -⟩ := mem_primesBetween_prime hq
      exact (localFactor_spec hqprime (by omega)).2.2

theorem deltaBasePosFour147_even (j : ℕ) (_hj : 1 ≤ j) :
    DeltaBasePosFour (2 ^ (2 * j) * 3) := by
  apply deltaBasePosFour147_of_base_pos (k := (2 ^ (2 * j) * 3 : ℤ))
    (yB := 2 ^ (2 * j) * 3) (by positivity)
    (by rw [Int.natAbs_mul, Int.natAbs_pow,
      show Int.natAbs (2 : ℤ) = 2 from rfl, show Int.natAbs (3 : ℤ) = 3 from rfl])
  · have hpos : 0 < 2 ^ (2 * j) := by positivity
    omega
  · intro q hq hq3 hd
    rw [Int.natAbs_mul, Int.natAbs_pow] at hd
    change q ∣ 2 ^ (2 * j) * 3 at hd
    exact not_prime_dvd147_two_pow_mul_three hq hq3 hd
  · rw [deltaSumOver147_even_two_three]; norm_num

theorem deltaBasePosFour147_odd (j : ℕ) :
    DeltaBasePosFour (2 ^ (2 * j + 1) * 3) := by
  apply deltaBasePosFour147_of_base_pos (k := (2 ^ (2 * j + 1) * 3 : ℤ))
    (yB := 2 ^ (2 * j + 1) * 3) (by positivity)
    (by rw [Int.natAbs_mul, Int.natAbs_pow,
      show Int.natAbs (2 : ℤ) = 2 from rfl, show Int.natAbs (3 : ℤ) = 3 from rfl])
  · have hpos : 0 < 2 ^ (2 * j + 1) := by positivity
    omega
  · intro q hq hq3 hd
    rw [Int.natAbs_mul, Int.natAbs_pow] at hd
    change q ∣ 2 ^ (2 * j + 1) * 3 at hd
    exact not_prime_dvd147_two_pow_mul_three hq hq3 hd
  · rw [deltaSumOver147_odd_two_three]; norm_num

/-- **Unified parametric Delta theorem:** `DeltaBasePosFour (2 ^ s · 3)` for
every `s ≥ 1`, at cutoff `yB = 2 ^ s · 3`. -/
theorem deltaBasePosFour147 {s : ℕ} (hs : 1 ≤ s) :
    DeltaBasePosFour (2 ^ s * 3) := by
  rcases Nat.even_or_odd s with h | h
  · obtain ⟨j, hj⟩ := h
    have hj1 : 1 ≤ j := by omega
    have hsj : s = 2 * j := by omega
    subst hsj
    exact deltaBasePosFour147_even j hj1
  · obtain ⟨j, rfl⟩ := h
    exact deltaBasePosFour147_odd j

/-- Base sum by parity of `s` (wrapper form). -/
theorem deltaSumOver147_of_even {s : ℕ} (hs : Even s) :
    deltaSumOver (2 ^ s * 3) {2, 3} = 5 / 18 := by
  obtain ⟨j, hj⟩ := hs
  have hsj : s = 2 * j := by omega
  subst hsj
  exact deltaSumOver147_even_two_three j

/-- Base sum by parity of `s` (wrapper form). -/
theorem deltaSumOver147_of_odd {s : ℕ} (hs : Odd s) :
    deltaSumOver (2 ^ s * 3) {2, 3} = 35 / 144 := by
  obtain ⟨j, rfl⟩ := hs
  exact deltaSumOver147_odd_two_three j

/-- `sqfInt (2 ^ s · 3) = 3` for even `s`. -/
theorem sqfInt147_two_pow_mul_three_of_even {s : ℕ} (hs : Even s) :
    sqfInt (2 ^ s * 3) = 3 := by
  obtain ⟨j, hj⟩ := hs
  have hsj : s = 2 * j := by omega
  subst hsj
  exact sqfInt147_even_k j

/-- `sqfInt (2 ^ s · 3) = 6` for odd `s`. -/
theorem sqfInt147_two_pow_mul_three_of_odd {s : ℕ} (hs : Odd s) :
    sqfInt (2 ^ s * 3) = 6 := by
  obtain ⟨j, rfl⟩ := hs
  exact sqfInt147_odd_k j

/-! ## (E) `HrAll` for `k = 2 ^ s · 3`, and capstones

For `k = 2 ^ s · 3` the only odd prime divisor is `3`, with valuation
`1` for every `s` (so `valGcd k = 1` in Phase 137's classification).
We prove `HrAll` directly with witness `r₀ = 3`: the valuation is `1`,
hit by no odd prime `q`. -/

theorem hrAll147_two_pow_mul_three (s : ℕ) :
    HrAll (2 ^ s * 3) := by
  intro q hq hq2
  refine ⟨3, by norm_num, by norm_num, ?_⟩
  have hval : padicValRat 3 (((2 ^ s * 3 : ℤ)) : ℚ) = 1 := by
    rw [show (((2 ^ s * 3 : ℤ)) : ℚ) = (2 : ℚ) ^ s * 3 by
        push_cast; ring,
      padicValRat.mul (pow_ne_zero _ (by norm_num)) (by norm_num),
      padicValRat.pow, padicValRat_three_two, padicValRat_three_three]
    simp
  rw [hval]
  intro hdvd
  have hq1 : q ∣ 1 := by exact_mod_cast hdvd
  have hqeq := Nat.dvd_one.mp hq1
  have hq2le := hq.two_le
  omega

/-- `Even (2 ^ s · 3)` for `s ≥ 1`, witness `2 ^ (s - 1) · 3`. -/
theorem even_two_pow_mul_three147 {s : ℕ} (hs : 1 ≤ s) :
    Even (2 ^ s * 3 : ℤ) := by
  refine ⟨2 ^ (s - 1) * 3, ?_⟩
  have hpow : (2 : ℤ) ^ s = 2 * 2 ^ (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega]
    rw [pow_add, pow_one]; ring
  rw [hpow]; ring

/-! ### Capstones via the Phase 134 averaged-Chebotarev master and the
Phase 141 terminal master, with `DeltaBasePosFour (2 ^ s · 3)` and
`HrAll (2 ^ s · 3)` discharged above.  Conditional only. -/

/-- **Parametric capstone:** `(A (2 ^ s · 3)).Infinite` for `s ≥ 1`
from `AveragedChebotarevHypFour (2 ^ s · 3)`, `AbcPow10`, and
`SignedEquidHypFour (2 ^ s · 3)` (all open), with `HrAll` and
`DeltaBasePosFour` discharged above.  Direct application of Phase 134's
`A_infinite_of_averagedChebotarev_abcPow10_signed`;
`Even (2 ^ s · 3)` has witness `2 ^ (s - 1) · 3`.  Conditional only. -/
theorem A_two_pow_mul_three_infinite_of_averagedChebotarev_abcPow10_signed
    {s : ℕ} (hs : 1 ≤ s)
    (hC : AveragedChebotarevHypFour (2 ^ s * 3))
    (habc : AbcPow10)
    (hsigned : SignedEquidHypFour (2 ^ s * 3)) :
    (A (2 ^ s * 3)).Infinite := by
  have h1 : (1 : ℤ) ≤ 2 ^ s := by
    have hpos : (0 : ℤ) < 2 ^ s := by positivity
    omega
  refine A_infinite_of_averagedChebotarev_abcPow10_signed (by positivity) ?_ ?_ ?_
    (hrAll147_two_pow_mul_three s) (deltaBasePosFour147 hs) hC habc hsigned
  · intro hEq; omega
  · intro hEq; omega
  · exact even_two_pow_mul_three147 hs

/-- **Parametric terminal-form capstone:** `(A (2 ^ s · 3)).Infinite`
for `s ≥ 1` from `AveragedChebotarevHypFour (2 ^ s · 3)` (open),
`AbcPow10` (open), and `SecondMomentHypFour (2 ^ s · 3)` (Phase 138,
open — not a discharge), with `HrAll` and `DeltaBasePosFour`
discharged above.  Via the Phase 141 terminal master
`A_infinite_of_terminal`.  Conditional only. -/
theorem A_two_pow_mul_three_infinite_terminal
    {s : ℕ} (hs : 1 ≤ s)
    (hC : AveragedChebotarevHypFour (2 ^ s * 3))
    (habc : AbcPow10)
    (hM : SecondMomentHypFour (2 ^ s * 3)) :
    (A (2 ^ s * 3)).Infinite := by
  have h1 : (1 : ℤ) ≤ 2 ^ s := by
    have hpos : (0 : ℤ) < 2 ^ s := by positivity
    omega
  refine A_infinite_of_terminal (by positivity) ?_ ?_ ?_
    (hrAll147_two_pow_mul_three s) (deltaBasePosFour147 hs) hC habc hM
  · intro hEq; omega
  · intro hEq; omega
  · exact even_two_pow_mul_three147 hs

/-- **Pairs variant of the terminal capstone:** as
`A_two_pow_mul_three_infinite_terminal`, but with the stronger
`PairsSecondMomentHypFour (2 ^ s · 3)` hypothesis (Phase 138, open)
in place of `SecondMomentHypFour`.  Trivial composition with the
Phase 141 ledger implication
`pairsSecondMomentHypFour_imp_secondMomentHypFour`.  Conditional only. -/
theorem A_two_pow_mul_three_infinite_terminal_of_pairs
    {s : ℕ} (hs : 1 ≤ s)
    (hC : AveragedChebotarevHypFour (2 ^ s * 3))
    (habc : AbcPow10)
    (hPairs : PairsSecondMomentHypFour (2 ^ s * 3)) :
    (A (2 ^ s * 3)).Infinite :=
  A_two_pow_mul_three_infinite_terminal hs hC habc
    (pairsSecondMomentHypFour_imp_secondMomentHypFour hPairs)

end ProofGen.Erdos479
