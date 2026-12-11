module

public import ProofGen.Erdos479.Phase140Delta162
public import ProofGen.Erdos479.Phase137HrAllClass

/-!
# Erdős Problem 479: Phase 145 — parametric `DeltaBasePosFour` for `k = 2 · 3 ^ e`

Uniform-in-`e` replacement for the per-`k` numerics of the Phase 111–119
batches and Phase 140 (`k = 162`), for the family `k = 2 · 3 ^ e` (`e ≥ 1`).

`DeltaBasePosFour k` (Phase 75) is `∃ yB, max 2 k.natAbs ≤ yB ∧
0 < deltaSumOver k (primeSetUpTo yB)`, so `yB = 3` is *not* available for
large `k`; we take `yB = k.natAbs = 2 · 3 ^ e` and split
`primeSetUpTo yB = primeSetUpTo 3 ∪ primesBetween 3 yB`.  Every prime
`q > 3` does not divide `k`, so `d2InvAtPrime_of_not_dvd` (Phase 75) gives
the local-factor product form (`deltaSumOver_union_prod`), and positivity
reduces to the finite base sum over `{2, 3}` — no enumeration of the
primes `≤ 2 · 3 ^ e` is needed, uniformly in `e`.

Uniformity of the `d2arith`/`arithC` tables over `{1, 2, 3, 6}²` per
parity class (Python mirror of the Phase 73/75 definitions, `e = 1..8`,
validated against Phase 140 at `k = 162` and the known base `12 → 5/18`):
`d2arith m n (2·3^e)` depends on `k` only through
`(quadDisc (sqfInt ·)).natAbs ∣ 2·l` for `· ∈ {k, -k, k·2, k·8, k³·8}`
(`l = lcm m n ≤ 6`) and `quarticArith` at `k, 4k` (false since
`sqfInt k ∈ {2, 6}`).  Those `sqfInt` values depend only on the parity
of `e`: `sqfInt (2·3^e) = 2` (`e` even) / `6` (`e` odd), and
`sqfInt (2k) = sqfInt (8k) = sqfInt (8k³) = 1` / `3`.  Hence:

- `e` even: table all rows `[2, 4, 2, 4]`, base sum `13/72` (as at 162);
- `e` odd: row `m = 2` is `[4, 8, 2, 4]`, other rows `[2, 4, 2, 4]`,
  base sum `35/144`.

Capstones are stated for `e = 2 ^ s` (where `HrAll (2·3^e)` holds: the
only odd prime divisor is `3`, with valuation `e = 2^s`), conditional on
the same named open hypotheses as Phase 140.  Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## Squarefree kernels: bases `3`, `6`, and parity forms -/

theorem squarefree145_nat_6 : Squarefree (6 : ℕ) := by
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

theorem sqfInt145_base_3 : sqfInt (3 : ℤ) = 3 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 3).squarefree)

theorem sqfInt145_base_6 : sqfInt (6 : ℤ) = 6 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree145_nat_6)

theorem three_pow145_two_mul (j : ℕ) : (3 : ℤ) ^ (2 * j) = (3 ^ j) ^ 2 := by
  rw [← pow_mul]
  congr 1
  ring

theorem three_pow145_two_mul_add_one (j : ℕ) :
    (3 : ℤ) ^ (2 * j + 1) = 3 * (3 ^ j) ^ 2 := by
  rw [pow_add, three_pow145_two_mul, pow_one]
  ring

/-! ### Even exponent cores (`e = 2j`): `sqfInt k = 2`, `sqfInt (2k) =
`sqfInt (8k) = sqfInt (8k³) = 1` in normalized monomial forms. -/

theorem sqfInt145_even_k (j : ℕ) : sqfInt (2 * 3 ^ (2 * j)) = 2 := by
  rw [show (2 : ℤ) * 3 ^ (2 * j) = 2 * (3 ^ j) ^ 2 by
    rw [three_pow145_two_mul],
    sqfInt_mul_sq (by positivity), sqfInt140_hundredsixtytwo_base_2]

theorem sqfInt145_even_four (j : ℕ) : sqfInt (4 * 3 ^ (2 * j)) = 1 := by
  rw [show (4 : ℤ) * 3 ^ (2 * j) = 1 * (2 * 3 ^ j) ^ 2 by
    rw [three_pow145_two_mul]; ring,
    sqfInt_mul_sq (by positivity), sqfInt140_hundredsixtytwo_base_1]

theorem sqfInt145_even_sixteen (j : ℕ) : sqfInt (16 * 3 ^ (2 * j)) = 1 := by
  rw [show (16 : ℤ) * 3 ^ (2 * j) = 1 * (4 * 3 ^ j) ^ 2 by
    rw [three_pow145_two_mul]; ring,
    sqfInt_mul_sq (by positivity), sqfInt140_hundredsixtytwo_base_1]

theorem sqfInt145_even_sixtyfour_cube (j : ℕ) :
    sqfInt (64 * (3 ^ (2 * j)) ^ 3) = 1 := by
  rw [show (64 : ℤ) * (3 ^ (2 * j)) ^ 3 = 1 * (8 * (3 ^ j) ^ 3) ^ 2 by
    rw [three_pow145_two_mul]; ring,
    sqfInt_mul_sq (by positivity), sqfInt140_hundredsixtytwo_base_1]

/-! ### Odd exponent cores (`e = 2j+1`): `sqfInt k = 6`, others `= 3`. -/

theorem sqfInt145_odd_k (j : ℕ) : sqfInt (2 * 3 ^ (2 * j + 1)) = 6 := by
  rw [show (2 : ℤ) * 3 ^ (2 * j + 1) = 6 * (3 ^ j) ^ 2 by
    rw [three_pow145_two_mul_add_one]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_6]

theorem sqfInt145_odd_four (j : ℕ) : sqfInt (4 * 3 ^ (2 * j + 1)) = 3 := by
  rw [show (4 : ℤ) * 3 ^ (2 * j + 1) = 3 * (2 * 3 ^ j) ^ 2 by
    rw [three_pow145_two_mul_add_one]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_3]

theorem sqfInt145_odd_sixteen (j : ℕ) : sqfInt (16 * 3 ^ (2 * j + 1)) = 3 := by
  rw [show (16 : ℤ) * 3 ^ (2 * j + 1) = 3 * (4 * 3 ^ j) ^ 2 by
    rw [three_pow145_two_mul_add_one]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_3]

theorem sqfInt145_odd_sixtyfour_cube (j : ℕ) :
    sqfInt (64 * (3 ^ (2 * j + 1)) ^ 3) = 3 := by
  rw [show (64 : ℤ) * (3 ^ (2 * j + 1)) ^ 3 = 3 * (24 * (3 ^ j) ^ 3) ^ 2 by
    rw [three_pow145_two_mul_add_one]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_3]

/-! ### Discriminant values (`|disc (sqfInt ·)|`) for the core forms -/

theorem disc145_even_k (j : ℕ) :
    (quadDisc (sqfInt (2 * 3 ^ (2 * j)))).natAbs = 8 := by
  rw [sqfInt145_even_k]; norm_num [quadDisc]
theorem disc145_even_neg_k (j : ℕ) :
    (quadDisc (sqfInt (-(2 * 3 ^ (2 * j))))).natAbs = 8 := by
  rw [sqfInt_neg (by positivity), sqfInt145_even_k]; norm_num [quadDisc]
theorem disc145_even_four (j : ℕ) :
    (quadDisc (sqfInt (4 * 3 ^ (2 * j)))).natAbs = 1 := by
  rw [sqfInt145_even_four]; norm_num [quadDisc]
theorem disc145_even_neg_four (j : ℕ) :
    (quadDisc (sqfInt (-(4 * 3 ^ (2 * j))))).natAbs = 4 := by
  rw [sqfInt_neg (by positivity), sqfInt145_even_four]; norm_num [quadDisc]
theorem disc145_even_sixteen (j : ℕ) :
    (quadDisc (sqfInt (16 * 3 ^ (2 * j)))).natAbs = 1 := by
  rw [sqfInt145_even_sixteen]; norm_num [quadDisc]
theorem disc145_even_neg_sixteen (j : ℕ) :
    (quadDisc (sqfInt (-(16 * 3 ^ (2 * j))))).natAbs = 4 := by
  rw [sqfInt_neg (by positivity), sqfInt145_even_sixteen]; norm_num [quadDisc]
theorem disc145_even_sixtyfour_cube (j : ℕ) :
    (quadDisc (sqfInt (64 * (3 ^ (2 * j)) ^ 3))).natAbs = 1 := by
  rw [sqfInt145_even_sixtyfour_cube]; norm_num [quadDisc]
theorem disc145_even_neg_sixtyfour_cube (j : ℕ) :
    (quadDisc (sqfInt (-(64 * (3 ^ (2 * j)) ^ 3)))).natAbs = 4 := by
  rw [sqfInt_neg (by positivity), sqfInt145_even_sixtyfour_cube]
  norm_num [quadDisc]

theorem disc145_odd_k (j : ℕ) :
    (quadDisc (sqfInt (2 * 3 ^ (2 * j + 1)))).natAbs = 24 := by
  rw [sqfInt145_odd_k]; norm_num [quadDisc]
theorem disc145_odd_neg_k (j : ℕ) :
    (quadDisc (sqfInt (-(2 * 3 ^ (2 * j + 1))))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity), sqfInt145_odd_k]; norm_num [quadDisc]
theorem disc145_odd_four (j : ℕ) :
    (quadDisc (sqfInt (4 * 3 ^ (2 * j + 1)))).natAbs = 12 := by
  rw [sqfInt145_odd_four]; norm_num [quadDisc]
theorem disc145_odd_neg_four (j : ℕ) :
    (quadDisc (sqfInt (-(4 * 3 ^ (2 * j + 1))))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt145_odd_four]; norm_num [quadDisc]
theorem disc145_odd_sixteen (j : ℕ) :
    (quadDisc (sqfInt (16 * 3 ^ (2 * j + 1)))).natAbs = 12 := by
  rw [sqfInt145_odd_sixteen]; norm_num [quadDisc]
theorem disc145_odd_neg_sixteen (j : ℕ) :
    (quadDisc (sqfInt (-(16 * 3 ^ (2 * j + 1))))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt145_odd_sixteen]; norm_num [quadDisc]
theorem disc145_odd_sixtyfour_cube (j : ℕ) :
    (quadDisc (sqfInt (64 * (3 ^ (2 * j + 1)) ^ 3))).natAbs = 12 := by
  rw [sqfInt145_odd_sixtyfour_cube]; norm_num [quadDisc]
theorem disc145_odd_neg_sixtyfour_cube (j : ℕ) :
    (quadDisc (sqfInt (-(64 * (3 ^ (2 * j + 1)) ^ 3)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt145_odd_sixtyfour_cube]
  norm_num [quadDisc]

/-! ### `sqfInt (4k) = sqfInt k` in each parity class, and
`¬ quarticArith · k`, `¬ quarticArith · (4k)` (since `sqfInt ∉ {±1}`). -/

theorem sqfInt145_even_four_k (j : ℕ) :
    sqfInt (4 * (2 * 3 ^ (2 * j))) = 2 := by
  rw [show (4 : ℤ) * (2 * 3 ^ (2 * j)) = (2 * 3 ^ (2 * j)) * 2 ^ 2 by ring,
    sqfInt_mul_sq (by positivity), sqfInt145_even_k]
theorem sqfInt145_odd_four_k (j : ℕ) :
    sqfInt (4 * (2 * 3 ^ (2 * j + 1))) = 6 := by
  rw [show (4 : ℤ) * (2 * 3 ^ (2 * j + 1)) = (2 * 3 ^ (2 * j + 1)) * 2 ^ 2 by ring,
    sqfInt_mul_sq (by positivity), sqfInt145_odd_k]

theorem not_quarticArith145_even_k (j : ℕ) (l : ℕ) :
    ¬ quarticArith l (2 * 3 ^ (2 * j)) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt145_even_k] at h <;> norm_num at h
theorem not_quarticArith145_even_four_k (j : ℕ) (l : ℕ) :
    ¬ quarticArith l (4 * (2 * 3 ^ (2 * j))) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt145_even_four_k] at h <;> norm_num at h
theorem not_quarticArith145_odd_k (j : ℕ) (l : ℕ) :
    ¬ quarticArith l (2 * 3 ^ (2 * j + 1)) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt145_odd_k] at h <;> norm_num at h
theorem not_quarticArith145_odd_four_k (j : ℕ) (l : ℕ) :
    ¬ quarticArith l (4 * (2 * 3 ^ (2 * j + 1))) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt145_odd_four_k] at h <;> norm_num at h

theorem factorization145_two_six : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]
theorem factorization145_two_twelve : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]
theorem multiplicity145_two_six : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization145_two_six
theorem multiplicity145_two_twelve : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]
  exact factorization145_two_twelve

/-! ### Raw-form discriminant variants (as produced by `norm_num` from
`k ^ a * 2 ^ b` with numeral `a, b`) -/

theorem sqfInt145_even_k_mul_two (j : ℕ) :
    sqfInt ((2 * 3 ^ (2 * j)) * 2) = 1 := by
  rw [show ((2 : ℤ) * 3 ^ (2 * j)) * 2 = 4 * 3 ^ (2 * j) by ring]
  exact sqfInt145_even_four j
theorem sqfInt145_odd_k_mul_two (j : ℕ) :
    sqfInt ((2 * 3 ^ (2 * j + 1)) * 2) = 3 := by
  rw [show ((2 : ℤ) * 3 ^ (2 * j + 1)) * 2 = 4 * 3 ^ (2 * j + 1) by ring]
  exact sqfInt145_odd_four j
theorem sqfInt145_even_k_mul_two_pow_three (j : ℕ) :
    sqfInt ((2 * 3 ^ (2 * j)) * 2 ^ 3) = 1 := by
  rw [show ((2 : ℤ) * 3 ^ (2 * j)) * 2 ^ 3 = 16 * 3 ^ (2 * j) by ring]
  exact sqfInt145_even_sixteen j
theorem sqfInt145_odd_k_mul_two_pow_three (j : ℕ) :
    sqfInt ((2 * 3 ^ (2 * j + 1)) * 2 ^ 3) = 3 := by
  rw [show ((2 : ℤ) * 3 ^ (2 * j + 1)) * 2 ^ 3 = 16 * 3 ^ (2 * j + 1) by ring]
  exact sqfInt145_odd_sixteen j
theorem sqfInt145_even_k_mul_eight (j : ℕ) :
    sqfInt ((2 * 3 ^ (2 * j)) * 8) = 1 := by
  rw [show ((2 : ℤ) * 3 ^ (2 * j)) * 8 = 16 * 3 ^ (2 * j) by ring]
  exact sqfInt145_even_sixteen j
theorem sqfInt145_odd_k_mul_eight (j : ℕ) :
    sqfInt ((2 * 3 ^ (2 * j + 1)) * 8) = 3 := by
  rw [show ((2 : ℤ) * 3 ^ (2 * j + 1)) * 8 = 16 * 3 ^ (2 * j + 1) by ring]
  exact sqfInt145_odd_sixteen j
theorem sqfInt145_even_k_cube_mul_two_pow_three (j : ℕ) :
    sqfInt ((2 * 3 ^ (2 * j)) ^ 3 * 2 ^ 3) = 1 := by
  rw [show ((2 : ℤ) * 3 ^ (2 * j)) ^ 3 * 2 ^ 3 = 64 * (3 ^ (2 * j)) ^ 3 by ring]
  exact sqfInt145_even_sixtyfour_cube j
theorem sqfInt145_odd_k_cube_mul_two_pow_three (j : ℕ) :
    sqfInt ((2 * 3 ^ (2 * j + 1)) ^ 3 * 2 ^ 3) = 3 := by
  rw [show ((2 : ℤ) * 3 ^ (2 * j + 1)) ^ 3 * 2 ^ 3
      = 64 * (3 ^ (2 * j + 1)) ^ 3 by ring]
  exact sqfInt145_odd_sixtyfour_cube j
theorem sqfInt145_even_k_cube_mul_eight (j : ℕ) :
    sqfInt ((2 * 3 ^ (2 * j)) ^ 3 * 8) = 1 := by
  rw [show ((2 : ℤ) * 3 ^ (2 * j)) ^ 3 * 8 = 64 * (3 ^ (2 * j)) ^ 3 by ring]
  exact sqfInt145_even_sixtyfour_cube j
theorem sqfInt145_odd_k_cube_mul_eight (j : ℕ) :
    sqfInt ((2 * 3 ^ (2 * j + 1)) ^ 3 * 8) = 3 := by
  rw [show ((2 : ℤ) * 3 ^ (2 * j + 1)) ^ 3 * 8
      = 64 * (3 ^ (2 * j + 1)) ^ 3 by ring]
  exact sqfInt145_odd_sixtyfour_cube j

theorem disc145_even_k_mul_two (j : ℕ) :
    (quadDisc (sqfInt ((2 * 3 ^ (2 * j)) * 2))).natAbs = 1 := by
  rw [sqfInt145_even_k_mul_two]; norm_num [quadDisc]
theorem disc145_even_neg_k_mul_two (j : ℕ) :
    (quadDisc (sqfInt (-((2 * 3 ^ (2 * j)) * 2)))).natAbs = 4 := by
  rw [sqfInt_neg (by positivity), sqfInt145_even_k_mul_two]
  norm_num [quadDisc]
theorem disc145_odd_k_mul_two (j : ℕ) :
    (quadDisc (sqfInt ((2 * 3 ^ (2 * j + 1)) * 2))).natAbs = 12 := by
  rw [sqfInt145_odd_k_mul_two]; norm_num [quadDisc]
theorem disc145_odd_neg_k_mul_two (j : ℕ) :
    (quadDisc (sqfInt (-((2 * 3 ^ (2 * j + 1)) * 2)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt145_odd_k_mul_two]
  norm_num [quadDisc]
theorem disc145_even_k_mul_two_pow_three (j : ℕ) :
    (quadDisc (sqfInt ((2 * 3 ^ (2 * j)) * 2 ^ 3))).natAbs = 1 := by
  rw [sqfInt145_even_k_mul_two_pow_three]; norm_num [quadDisc]
theorem disc145_even_neg_k_mul_two_pow_three (j : ℕ) :
    (quadDisc (sqfInt (-((2 * 3 ^ (2 * j)) * 2 ^ 3)))).natAbs = 4 := by
  rw [sqfInt_neg (by positivity), sqfInt145_even_k_mul_two_pow_three]
  norm_num [quadDisc]
theorem disc145_odd_k_mul_two_pow_three (j : ℕ) :
    (quadDisc (sqfInt ((2 * 3 ^ (2 * j + 1)) * 2 ^ 3))).natAbs = 12 := by
  rw [sqfInt145_odd_k_mul_two_pow_three]; norm_num [quadDisc]
theorem disc145_odd_neg_k_mul_two_pow_three (j : ℕ) :
    (quadDisc (sqfInt (-((2 * 3 ^ (2 * j + 1)) * 2 ^ 3)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt145_odd_k_mul_two_pow_three]
  norm_num [quadDisc]
theorem disc145_even_k_mul_eight (j : ℕ) :
    (quadDisc (sqfInt ((2 * 3 ^ (2 * j)) * 8))).natAbs = 1 := by
  rw [sqfInt145_even_k_mul_eight]; norm_num [quadDisc]
theorem disc145_even_neg_k_mul_eight (j : ℕ) :
    (quadDisc (sqfInt (-((2 * 3 ^ (2 * j)) * 8)))).natAbs = 4 := by
  rw [sqfInt_neg (by positivity), sqfInt145_even_k_mul_eight]
  norm_num [quadDisc]
theorem disc145_odd_k_mul_eight (j : ℕ) :
    (quadDisc (sqfInt ((2 * 3 ^ (2 * j + 1)) * 8))).natAbs = 12 := by
  rw [sqfInt145_odd_k_mul_eight]; norm_num [quadDisc]
theorem disc145_odd_neg_k_mul_eight (j : ℕ) :
    (quadDisc (sqfInt (-((2 * 3 ^ (2 * j + 1)) * 8)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt145_odd_k_mul_eight]
  norm_num [quadDisc]
theorem disc145_even_k_cube_mul_two_pow_three (j : ℕ) :
    (quadDisc (sqfInt ((2 * 3 ^ (2 * j)) ^ 3 * 2 ^ 3))).natAbs = 1 := by
  rw [sqfInt145_even_k_cube_mul_two_pow_three]; norm_num [quadDisc]
theorem disc145_even_neg_k_cube_mul_two_pow_three (j : ℕ) :
    (quadDisc (sqfInt (-((2 * 3 ^ (2 * j)) ^ 3 * 2 ^ 3)))).natAbs = 4 := by
  rw [sqfInt_neg (by positivity), sqfInt145_even_k_cube_mul_two_pow_three]
  norm_num [quadDisc]
theorem disc145_odd_k_cube_mul_two_pow_three (j : ℕ) :
    (quadDisc (sqfInt ((2 * 3 ^ (2 * j + 1)) ^ 3 * 2 ^ 3))).natAbs = 12 := by
  rw [sqfInt145_odd_k_cube_mul_two_pow_three]; norm_num [quadDisc]
theorem disc145_odd_neg_k_cube_mul_two_pow_three (j : ℕ) :
    (quadDisc (sqfInt (-((2 * 3 ^ (2 * j + 1)) ^ 3 * 2 ^ 3)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt145_odd_k_cube_mul_two_pow_three]
  norm_num [quadDisc]
theorem disc145_even_k_cube_mul_eight (j : ℕ) :
    (quadDisc (sqfInt ((2 * 3 ^ (2 * j)) ^ 3 * 8))).natAbs = 1 := by
  rw [sqfInt145_even_k_cube_mul_eight]; norm_num [quadDisc]
theorem disc145_even_neg_k_cube_mul_eight (j : ℕ) :
    (quadDisc (sqfInt (-((2 * 3 ^ (2 * j)) ^ 3 * 8)))).natAbs = 4 := by
  rw [sqfInt_neg (by positivity), sqfInt145_even_k_cube_mul_eight]
  norm_num [quadDisc]
theorem disc145_odd_k_cube_mul_eight (j : ℕ) :
    (quadDisc (sqfInt ((2 * 3 ^ (2 * j + 1)) ^ 3 * 8))).natAbs = 12 := by
  rw [sqfInt145_odd_k_cube_mul_eight]; norm_num [quadDisc]
theorem disc145_odd_neg_k_cube_mul_eight (j : ℕ) :
    (quadDisc (sqfInt (-((2 * 3 ^ (2 * j + 1)) ^ 3 * 8)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt145_odd_k_cube_mul_eight]
  norm_num [quadDisc]

theorem sqfInt145_even_k_cube_mul_two (j : ℕ) :
    sqfInt ((2 * 3 ^ (2 * j)) ^ 3 * 2) = 1 := by
  rw [show ((2 : ℤ) * 3 ^ (2 * j)) ^ 3 * 2 = 1 * (4 * (3 ^ j) ^ 3) ^ 2 by
    rw [three_pow145_two_mul]; ring,
    sqfInt_mul_sq (by positivity), sqfInt140_hundredsixtytwo_base_1]
theorem sqfInt145_odd_k_cube_mul_two (j : ℕ) :
    sqfInt ((2 * 3 ^ (2 * j + 1)) ^ 3 * 2) = 3 := by
  rw [show ((2 : ℤ) * 3 ^ (2 * j + 1)) ^ 3 * 2 = 3 * (12 * (3 ^ j) ^ 3) ^ 2 by
    rw [three_pow145_two_mul_add_one]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_3]
theorem sqfInt145_even_k_cube_mul_two_pow_one (j : ℕ) :
    sqfInt ((2 * 3 ^ (2 * j)) ^ 3 * 2 ^ 1) = 1 := by
  rw [show ((2 : ℤ) * 3 ^ (2 * j)) ^ 3 * 2 ^ 1 = 1 * (4 * (3 ^ j) ^ 3) ^ 2 by
    rw [three_pow145_two_mul]; ring,
    sqfInt_mul_sq (by positivity), sqfInt140_hundredsixtytwo_base_1]
theorem sqfInt145_odd_k_cube_mul_two_pow_one (j : ℕ) :
    sqfInt ((2 * 3 ^ (2 * j + 1)) ^ 3 * 2 ^ 1) = 3 := by
  rw [show ((2 : ℤ) * 3 ^ (2 * j + 1)) ^ 3 * 2 ^ 1 = 3 * (12 * (3 ^ j) ^ 3) ^ 2 by
    rw [three_pow145_two_mul_add_one]; ring,
    sqfInt_mul_sq (by positivity), sqfInt145_base_3]

theorem disc145_even_k_cube (j : ℕ) :
    (quadDisc (sqfInt ((2 * 3 ^ (2 * j)) ^ 3))).natAbs = 8 := by
  rw [sqfInt_pow_of_odd (by positivity) (by decide), sqfInt145_even_k]
  norm_num [quadDisc]
theorem disc145_even_neg_k_cube (j : ℕ) :
    (quadDisc (sqfInt (-((2 * 3 ^ (2 * j)) ^ 3)))).natAbs = 8 := by
  rw [sqfInt_neg (by positivity),
    sqfInt_pow_of_odd (by positivity) (by decide), sqfInt145_even_k]
  norm_num [quadDisc]
theorem disc145_odd_k_cube (j : ℕ) :
    (quadDisc (sqfInt ((2 * 3 ^ (2 * j + 1)) ^ 3))).natAbs = 24 := by
  rw [sqfInt_pow_of_odd (by positivity) (by decide), sqfInt145_odd_k]
  norm_num [quadDisc]
theorem disc145_odd_neg_k_cube (j : ℕ) :
    (quadDisc (sqfInt (-((2 * 3 ^ (2 * j + 1)) ^ 3)))).natAbs = 24 := by
  rw [sqfInt_neg (by positivity),
    sqfInt_pow_of_odd (by positivity) (by decide), sqfInt145_odd_k]
  norm_num [quadDisc]
theorem disc145_even_k_cube_mul_two (j : ℕ) :
    (quadDisc (sqfInt ((2 * 3 ^ (2 * j)) ^ 3 * 2))).natAbs = 1 := by
  rw [sqfInt145_even_k_cube_mul_two]; norm_num [quadDisc]
theorem disc145_even_neg_k_cube_mul_two (j : ℕ) :
    (quadDisc (sqfInt (-((2 * 3 ^ (2 * j)) ^ 3 * 2)))).natAbs = 4 := by
  rw [sqfInt_neg (by positivity), sqfInt145_even_k_cube_mul_two]
  norm_num [quadDisc]
theorem disc145_odd_k_cube_mul_two (j : ℕ) :
    (quadDisc (sqfInt ((2 * 3 ^ (2 * j + 1)) ^ 3 * 2))).natAbs = 12 := by
  rw [sqfInt145_odd_k_cube_mul_two]; norm_num [quadDisc]
theorem disc145_odd_neg_k_cube_mul_two (j : ℕ) :
    (quadDisc (sqfInt (-((2 * 3 ^ (2 * j + 1)) ^ 3 * 2)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt145_odd_k_cube_mul_two]
  norm_num [quadDisc]
theorem disc145_even_k_cube_mul_two_pow_one (j : ℕ) :
    (quadDisc (sqfInt ((2 * 3 ^ (2 * j)) ^ 3 * 2 ^ 1))).natAbs = 1 := by
  rw [sqfInt145_even_k_cube_mul_two_pow_one]; norm_num [quadDisc]
theorem disc145_even_neg_k_cube_mul_two_pow_one (j : ℕ) :
    (quadDisc (sqfInt (-((2 * 3 ^ (2 * j)) ^ 3 * 2 ^ 1)))).natAbs = 4 := by
  rw [sqfInt_neg (by positivity), sqfInt145_even_k_cube_mul_two_pow_one]
  norm_num [quadDisc]
theorem disc145_odd_k_cube_mul_two_pow_one (j : ℕ) :
    (quadDisc (sqfInt ((2 * 3 ^ (2 * j + 1)) ^ 3 * 2 ^ 1))).natAbs = 12 := by
  rw [sqfInt145_odd_k_cube_mul_two_pow_one]; norm_num [quadDisc]
theorem disc145_odd_neg_k_cube_mul_two_pow_one (j : ℕ) :
    (quadDisc (sqfInt (-((2 * 3 ^ (2 * j + 1)) ^ 3 * 2 ^ 1)))).natAbs = 3 := by
  rw [sqfInt_neg (by positivity), sqfInt145_odd_k_cube_mul_two_pow_one]
  norm_num [quadDisc]

/-- `d2arith` table, `even` exponent class: values over `{1, 2, 3, 6}²` uniformly in `j`. -/
theorem d2arith145_even_1_1 (j : ℕ) :
    d2arith 1 1 (2 * 3 ^ (2 * j)) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_even_k, disc145_even_neg_k, disc145_even_four, disc145_even_neg_four, disc145_even_sixteen, disc145_even_neg_sixteen, disc145_even_sixtyfour_cube, disc145_even_neg_sixtyfour_cube, disc145_even_k_mul_two, disc145_even_neg_k_mul_two, disc145_even_k_mul_two_pow_three, disc145_even_neg_k_mul_two_pow_three, disc145_even_k_mul_eight, disc145_even_neg_k_mul_eight, disc145_even_k_cube_mul_two_pow_three, disc145_even_neg_k_cube_mul_two_pow_three, disc145_even_k_cube_mul_eight, disc145_even_neg_k_cube_mul_eight, disc145_even_k_cube, disc145_even_neg_k_cube, disc145_even_k_cube_mul_two, disc145_even_neg_k_cube_mul_two, disc145_even_k_cube_mul_two_pow_one, disc145_even_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_even_k, not_quarticArith145_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_even_1_2 (j : ℕ) :
    d2arith 1 2 (2 * 3 ^ (2 * j)) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_even_k, disc145_even_neg_k, disc145_even_four, disc145_even_neg_four, disc145_even_sixteen, disc145_even_neg_sixteen, disc145_even_sixtyfour_cube, disc145_even_neg_sixtyfour_cube, disc145_even_k_mul_two, disc145_even_neg_k_mul_two, disc145_even_k_mul_two_pow_three, disc145_even_neg_k_mul_two_pow_three, disc145_even_k_mul_eight, disc145_even_neg_k_mul_eight, disc145_even_k_cube_mul_two_pow_three, disc145_even_neg_k_cube_mul_two_pow_three, disc145_even_k_cube_mul_eight, disc145_even_neg_k_cube_mul_eight, disc145_even_k_cube, disc145_even_neg_k_cube, disc145_even_k_cube_mul_two, disc145_even_neg_k_cube_mul_two, disc145_even_k_cube_mul_two_pow_one, disc145_even_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_even_k, not_quarticArith145_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_even_1_3 (j : ℕ) :
    d2arith 1 3 (2 * 3 ^ (2 * j)) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_even_k, disc145_even_neg_k, disc145_even_four, disc145_even_neg_four, disc145_even_sixteen, disc145_even_neg_sixteen, disc145_even_sixtyfour_cube, disc145_even_neg_sixtyfour_cube, disc145_even_k_mul_two, disc145_even_neg_k_mul_two, disc145_even_k_mul_two_pow_three, disc145_even_neg_k_mul_two_pow_three, disc145_even_k_mul_eight, disc145_even_neg_k_mul_eight, disc145_even_k_cube_mul_two_pow_three, disc145_even_neg_k_cube_mul_two_pow_three, disc145_even_k_cube_mul_eight, disc145_even_neg_k_cube_mul_eight, disc145_even_k_cube, disc145_even_neg_k_cube, disc145_even_k_cube_mul_two, disc145_even_neg_k_cube_mul_two, disc145_even_k_cube_mul_two_pow_one, disc145_even_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_even_k, not_quarticArith145_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_even_1_6 (j : ℕ) :
    d2arith 1 6 (2 * 3 ^ (2 * j)) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_even_k, disc145_even_neg_k, disc145_even_four, disc145_even_neg_four, disc145_even_sixteen, disc145_even_neg_sixteen, disc145_even_sixtyfour_cube, disc145_even_neg_sixtyfour_cube, disc145_even_k_mul_two, disc145_even_neg_k_mul_two, disc145_even_k_mul_two_pow_three, disc145_even_neg_k_mul_two_pow_three, disc145_even_k_mul_eight, disc145_even_neg_k_mul_eight, disc145_even_k_cube_mul_two_pow_three, disc145_even_neg_k_cube_mul_two_pow_three, disc145_even_k_cube_mul_eight, disc145_even_neg_k_cube_mul_eight, disc145_even_k_cube, disc145_even_neg_k_cube, disc145_even_k_cube_mul_two, disc145_even_neg_k_cube_mul_two, disc145_even_k_cube_mul_two_pow_one, disc145_even_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_even_k, not_quarticArith145_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_even_2_1 (j : ℕ) :
    d2arith 2 1 (2 * 3 ^ (2 * j)) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_even_k, disc145_even_neg_k, disc145_even_four, disc145_even_neg_four, disc145_even_sixteen, disc145_even_neg_sixteen, disc145_even_sixtyfour_cube, disc145_even_neg_sixtyfour_cube, disc145_even_k_mul_two, disc145_even_neg_k_mul_two, disc145_even_k_mul_two_pow_three, disc145_even_neg_k_mul_two_pow_three, disc145_even_k_mul_eight, disc145_even_neg_k_mul_eight, disc145_even_k_cube_mul_two_pow_three, disc145_even_neg_k_cube_mul_two_pow_three, disc145_even_k_cube_mul_eight, disc145_even_neg_k_cube_mul_eight, disc145_even_k_cube, disc145_even_neg_k_cube, disc145_even_k_cube_mul_two, disc145_even_neg_k_cube_mul_two, disc145_even_k_cube_mul_two_pow_one, disc145_even_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_even_k, not_quarticArith145_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_even_2_2 (j : ℕ) :
    d2arith 2 2 (2 * 3 ^ (2 * j)) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_even_k, disc145_even_neg_k, disc145_even_four, disc145_even_neg_four, disc145_even_sixteen, disc145_even_neg_sixteen, disc145_even_sixtyfour_cube, disc145_even_neg_sixtyfour_cube, disc145_even_k_mul_two, disc145_even_neg_k_mul_two, disc145_even_k_mul_two_pow_three, disc145_even_neg_k_mul_two_pow_three, disc145_even_k_mul_eight, disc145_even_neg_k_mul_eight, disc145_even_k_cube_mul_two_pow_three, disc145_even_neg_k_cube_mul_two_pow_three, disc145_even_k_cube_mul_eight, disc145_even_neg_k_cube_mul_eight, disc145_even_k_cube, disc145_even_neg_k_cube, disc145_even_k_cube_mul_two, disc145_even_neg_k_cube_mul_two, disc145_even_k_cube_mul_two_pow_one, disc145_even_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_even_k, not_quarticArith145_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_even_2_3 (j : ℕ) :
    d2arith 2 3 (2 * 3 ^ (2 * j)) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_even_k, disc145_even_neg_k, disc145_even_four, disc145_even_neg_four, disc145_even_sixteen, disc145_even_neg_sixteen, disc145_even_sixtyfour_cube, disc145_even_neg_sixtyfour_cube, disc145_even_k_mul_two, disc145_even_neg_k_mul_two, disc145_even_k_mul_two_pow_three, disc145_even_neg_k_mul_two_pow_three, disc145_even_k_mul_eight, disc145_even_neg_k_mul_eight, disc145_even_k_cube_mul_two_pow_three, disc145_even_neg_k_cube_mul_two_pow_three, disc145_even_k_cube_mul_eight, disc145_even_neg_k_cube_mul_eight, disc145_even_k_cube, disc145_even_neg_k_cube, disc145_even_k_cube_mul_two, disc145_even_neg_k_cube_mul_two, disc145_even_k_cube_mul_two_pow_one, disc145_even_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_even_k, not_quarticArith145_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_even_2_6 (j : ℕ) :
    d2arith 2 6 (2 * 3 ^ (2 * j)) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_even_k, disc145_even_neg_k, disc145_even_four, disc145_even_neg_four, disc145_even_sixteen, disc145_even_neg_sixteen, disc145_even_sixtyfour_cube, disc145_even_neg_sixtyfour_cube, disc145_even_k_mul_two, disc145_even_neg_k_mul_two, disc145_even_k_mul_two_pow_three, disc145_even_neg_k_mul_two_pow_three, disc145_even_k_mul_eight, disc145_even_neg_k_mul_eight, disc145_even_k_cube_mul_two_pow_three, disc145_even_neg_k_cube_mul_two_pow_three, disc145_even_k_cube_mul_eight, disc145_even_neg_k_cube_mul_eight, disc145_even_k_cube, disc145_even_neg_k_cube, disc145_even_k_cube_mul_two, disc145_even_neg_k_cube_mul_two, disc145_even_k_cube_mul_two_pow_one, disc145_even_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_even_k, not_quarticArith145_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_even_3_1 (j : ℕ) :
    d2arith 3 1 (2 * 3 ^ (2 * j)) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_even_k, disc145_even_neg_k, disc145_even_four, disc145_even_neg_four, disc145_even_sixteen, disc145_even_neg_sixteen, disc145_even_sixtyfour_cube, disc145_even_neg_sixtyfour_cube, disc145_even_k_mul_two, disc145_even_neg_k_mul_two, disc145_even_k_mul_two_pow_three, disc145_even_neg_k_mul_two_pow_three, disc145_even_k_mul_eight, disc145_even_neg_k_mul_eight, disc145_even_k_cube_mul_two_pow_three, disc145_even_neg_k_cube_mul_two_pow_three, disc145_even_k_cube_mul_eight, disc145_even_neg_k_cube_mul_eight, disc145_even_k_cube, disc145_even_neg_k_cube, disc145_even_k_cube_mul_two, disc145_even_neg_k_cube_mul_two, disc145_even_k_cube_mul_two_pow_one, disc145_even_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_even_k, not_quarticArith145_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_even_3_2 (j : ℕ) :
    d2arith 3 2 (2 * 3 ^ (2 * j)) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_even_k, disc145_even_neg_k, disc145_even_four, disc145_even_neg_four, disc145_even_sixteen, disc145_even_neg_sixteen, disc145_even_sixtyfour_cube, disc145_even_neg_sixtyfour_cube, disc145_even_k_mul_two, disc145_even_neg_k_mul_two, disc145_even_k_mul_two_pow_three, disc145_even_neg_k_mul_two_pow_three, disc145_even_k_mul_eight, disc145_even_neg_k_mul_eight, disc145_even_k_cube_mul_two_pow_three, disc145_even_neg_k_cube_mul_two_pow_three, disc145_even_k_cube_mul_eight, disc145_even_neg_k_cube_mul_eight, disc145_even_k_cube, disc145_even_neg_k_cube, disc145_even_k_cube_mul_two, disc145_even_neg_k_cube_mul_two, disc145_even_k_cube_mul_two_pow_one, disc145_even_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_even_k, not_quarticArith145_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_even_3_3 (j : ℕ) :
    d2arith 3 3 (2 * 3 ^ (2 * j)) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_even_k, disc145_even_neg_k, disc145_even_four, disc145_even_neg_four, disc145_even_sixteen, disc145_even_neg_sixteen, disc145_even_sixtyfour_cube, disc145_even_neg_sixtyfour_cube, disc145_even_k_mul_two, disc145_even_neg_k_mul_two, disc145_even_k_mul_two_pow_three, disc145_even_neg_k_mul_two_pow_three, disc145_even_k_mul_eight, disc145_even_neg_k_mul_eight, disc145_even_k_cube_mul_two_pow_three, disc145_even_neg_k_cube_mul_two_pow_three, disc145_even_k_cube_mul_eight, disc145_even_neg_k_cube_mul_eight, disc145_even_k_cube, disc145_even_neg_k_cube, disc145_even_k_cube_mul_two, disc145_even_neg_k_cube_mul_two, disc145_even_k_cube_mul_two_pow_one, disc145_even_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_even_k, not_quarticArith145_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_even_3_6 (j : ℕ) :
    d2arith 3 6 (2 * 3 ^ (2 * j)) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_even_k, disc145_even_neg_k, disc145_even_four, disc145_even_neg_four, disc145_even_sixteen, disc145_even_neg_sixteen, disc145_even_sixtyfour_cube, disc145_even_neg_sixtyfour_cube, disc145_even_k_mul_two, disc145_even_neg_k_mul_two, disc145_even_k_mul_two_pow_three, disc145_even_neg_k_mul_two_pow_three, disc145_even_k_mul_eight, disc145_even_neg_k_mul_eight, disc145_even_k_cube_mul_two_pow_three, disc145_even_neg_k_cube_mul_two_pow_three, disc145_even_k_cube_mul_eight, disc145_even_neg_k_cube_mul_eight, disc145_even_k_cube, disc145_even_neg_k_cube, disc145_even_k_cube_mul_two, disc145_even_neg_k_cube_mul_two, disc145_even_k_cube_mul_two_pow_one, disc145_even_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_even_k, not_quarticArith145_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_even_6_1 (j : ℕ) :
    d2arith 6 1 (2 * 3 ^ (2 * j)) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_even_k, disc145_even_neg_k, disc145_even_four, disc145_even_neg_four, disc145_even_sixteen, disc145_even_neg_sixteen, disc145_even_sixtyfour_cube, disc145_even_neg_sixtyfour_cube, disc145_even_k_mul_two, disc145_even_neg_k_mul_two, disc145_even_k_mul_two_pow_three, disc145_even_neg_k_mul_two_pow_three, disc145_even_k_mul_eight, disc145_even_neg_k_mul_eight, disc145_even_k_cube_mul_two_pow_three, disc145_even_neg_k_cube_mul_two_pow_three, disc145_even_k_cube_mul_eight, disc145_even_neg_k_cube_mul_eight, disc145_even_k_cube, disc145_even_neg_k_cube, disc145_even_k_cube_mul_two, disc145_even_neg_k_cube_mul_two, disc145_even_k_cube_mul_two_pow_one, disc145_even_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_even_k, not_quarticArith145_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_even_6_2 (j : ℕ) :
    d2arith 6 2 (2 * 3 ^ (2 * j)) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_even_k, disc145_even_neg_k, disc145_even_four, disc145_even_neg_four, disc145_even_sixteen, disc145_even_neg_sixteen, disc145_even_sixtyfour_cube, disc145_even_neg_sixtyfour_cube, disc145_even_k_mul_two, disc145_even_neg_k_mul_two, disc145_even_k_mul_two_pow_three, disc145_even_neg_k_mul_two_pow_three, disc145_even_k_mul_eight, disc145_even_neg_k_mul_eight, disc145_even_k_cube_mul_two_pow_three, disc145_even_neg_k_cube_mul_two_pow_three, disc145_even_k_cube_mul_eight, disc145_even_neg_k_cube_mul_eight, disc145_even_k_cube, disc145_even_neg_k_cube, disc145_even_k_cube_mul_two, disc145_even_neg_k_cube_mul_two, disc145_even_k_cube_mul_two_pow_one, disc145_even_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_even_k, not_quarticArith145_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_even_6_3 (j : ℕ) :
    d2arith 6 3 (2 * 3 ^ (2 * j)) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_even_k, disc145_even_neg_k, disc145_even_four, disc145_even_neg_four, disc145_even_sixteen, disc145_even_neg_sixteen, disc145_even_sixtyfour_cube, disc145_even_neg_sixtyfour_cube, disc145_even_k_mul_two, disc145_even_neg_k_mul_two, disc145_even_k_mul_two_pow_three, disc145_even_neg_k_mul_two_pow_three, disc145_even_k_mul_eight, disc145_even_neg_k_mul_eight, disc145_even_k_cube_mul_two_pow_three, disc145_even_neg_k_cube_mul_two_pow_three, disc145_even_k_cube_mul_eight, disc145_even_neg_k_cube_mul_eight, disc145_even_k_cube, disc145_even_neg_k_cube, disc145_even_k_cube_mul_two, disc145_even_neg_k_cube_mul_two, disc145_even_k_cube_mul_two_pow_one, disc145_even_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_even_k, not_quarticArith145_even_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_even_6_6 (j : ℕ) :
    d2arith 6 6 (2 * 3 ^ (2 * j)) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_even_k, disc145_even_neg_k, disc145_even_four, disc145_even_neg_four, disc145_even_sixteen, disc145_even_neg_sixteen, disc145_even_sixtyfour_cube, disc145_even_neg_sixtyfour_cube, disc145_even_k_mul_two, disc145_even_neg_k_mul_two, disc145_even_k_mul_two_pow_three, disc145_even_neg_k_mul_two_pow_three, disc145_even_k_mul_eight, disc145_even_neg_k_mul_eight, disc145_even_k_cube_mul_two_pow_three, disc145_even_neg_k_cube_mul_two_pow_three, disc145_even_k_cube_mul_eight, disc145_even_neg_k_cube_mul_eight, disc145_even_k_cube, disc145_even_neg_k_cube, disc145_even_k_cube_mul_two, disc145_even_neg_k_cube_mul_two, disc145_even_k_cube_mul_two_pow_one, disc145_even_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_even_k, not_quarticArith145_even_four_k, Nat.odd_iff, Nat.even_iff]

/-- `d2arith` table, `odd` exponent class: values over `{1, 2, 3, 6}²` uniformly in `j`. -/
theorem d2arith145_odd_1_1 (j : ℕ) :
    d2arith 1 1 (2 * 3 ^ (2 * j + 1)) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_odd_k, disc145_odd_neg_k, disc145_odd_four, disc145_odd_neg_four, disc145_odd_sixteen, disc145_odd_neg_sixteen, disc145_odd_sixtyfour_cube, disc145_odd_neg_sixtyfour_cube, disc145_odd_k_mul_two, disc145_odd_neg_k_mul_two, disc145_odd_k_mul_two_pow_three, disc145_odd_neg_k_mul_two_pow_three, disc145_odd_k_mul_eight, disc145_odd_neg_k_mul_eight, disc145_odd_k_cube_mul_two_pow_three, disc145_odd_neg_k_cube_mul_two_pow_three, disc145_odd_k_cube_mul_eight, disc145_odd_neg_k_cube_mul_eight, disc145_odd_k_cube, disc145_odd_neg_k_cube, disc145_odd_k_cube_mul_two, disc145_odd_neg_k_cube_mul_two, disc145_odd_k_cube_mul_two_pow_one, disc145_odd_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_odd_k, not_quarticArith145_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_odd_1_2 (j : ℕ) :
    d2arith 1 2 (2 * 3 ^ (2 * j + 1)) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_odd_k, disc145_odd_neg_k, disc145_odd_four, disc145_odd_neg_four, disc145_odd_sixteen, disc145_odd_neg_sixteen, disc145_odd_sixtyfour_cube, disc145_odd_neg_sixtyfour_cube, disc145_odd_k_mul_two, disc145_odd_neg_k_mul_two, disc145_odd_k_mul_two_pow_three, disc145_odd_neg_k_mul_two_pow_three, disc145_odd_k_mul_eight, disc145_odd_neg_k_mul_eight, disc145_odd_k_cube_mul_two_pow_three, disc145_odd_neg_k_cube_mul_two_pow_three, disc145_odd_k_cube_mul_eight, disc145_odd_neg_k_cube_mul_eight, disc145_odd_k_cube, disc145_odd_neg_k_cube, disc145_odd_k_cube_mul_two, disc145_odd_neg_k_cube_mul_two, disc145_odd_k_cube_mul_two_pow_one, disc145_odd_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_odd_k, not_quarticArith145_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_odd_1_3 (j : ℕ) :
    d2arith 1 3 (2 * 3 ^ (2 * j + 1)) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_odd_k, disc145_odd_neg_k, disc145_odd_four, disc145_odd_neg_four, disc145_odd_sixteen, disc145_odd_neg_sixteen, disc145_odd_sixtyfour_cube, disc145_odd_neg_sixtyfour_cube, disc145_odd_k_mul_two, disc145_odd_neg_k_mul_two, disc145_odd_k_mul_two_pow_three, disc145_odd_neg_k_mul_two_pow_three, disc145_odd_k_mul_eight, disc145_odd_neg_k_mul_eight, disc145_odd_k_cube_mul_two_pow_three, disc145_odd_neg_k_cube_mul_two_pow_three, disc145_odd_k_cube_mul_eight, disc145_odd_neg_k_cube_mul_eight, disc145_odd_k_cube, disc145_odd_neg_k_cube, disc145_odd_k_cube_mul_two, disc145_odd_neg_k_cube_mul_two, disc145_odd_k_cube_mul_two_pow_one, disc145_odd_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_odd_k, not_quarticArith145_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_odd_1_6 (j : ℕ) :
    d2arith 1 6 (2 * 3 ^ (2 * j + 1)) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_odd_k, disc145_odd_neg_k, disc145_odd_four, disc145_odd_neg_four, disc145_odd_sixteen, disc145_odd_neg_sixteen, disc145_odd_sixtyfour_cube, disc145_odd_neg_sixtyfour_cube, disc145_odd_k_mul_two, disc145_odd_neg_k_mul_two, disc145_odd_k_mul_two_pow_three, disc145_odd_neg_k_mul_two_pow_three, disc145_odd_k_mul_eight, disc145_odd_neg_k_mul_eight, disc145_odd_k_cube_mul_two_pow_three, disc145_odd_neg_k_cube_mul_two_pow_three, disc145_odd_k_cube_mul_eight, disc145_odd_neg_k_cube_mul_eight, disc145_odd_k_cube, disc145_odd_neg_k_cube, disc145_odd_k_cube_mul_two, disc145_odd_neg_k_cube_mul_two, disc145_odd_k_cube_mul_two_pow_one, disc145_odd_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_odd_k, not_quarticArith145_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_odd_2_1 (j : ℕ) :
    d2arith 2 1 (2 * 3 ^ (2 * j + 1)) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_odd_k, disc145_odd_neg_k, disc145_odd_four, disc145_odd_neg_four, disc145_odd_sixteen, disc145_odd_neg_sixteen, disc145_odd_sixtyfour_cube, disc145_odd_neg_sixtyfour_cube, disc145_odd_k_mul_two, disc145_odd_neg_k_mul_two, disc145_odd_k_mul_two_pow_three, disc145_odd_neg_k_mul_two_pow_three, disc145_odd_k_mul_eight, disc145_odd_neg_k_mul_eight, disc145_odd_k_cube_mul_two_pow_three, disc145_odd_neg_k_cube_mul_two_pow_three, disc145_odd_k_cube_mul_eight, disc145_odd_neg_k_cube_mul_eight, disc145_odd_k_cube, disc145_odd_neg_k_cube, disc145_odd_k_cube_mul_two, disc145_odd_neg_k_cube_mul_two, disc145_odd_k_cube_mul_two_pow_one, disc145_odd_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_odd_k, not_quarticArith145_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_odd_2_2 (j : ℕ) :
    d2arith 2 2 (2 * 3 ^ (2 * j + 1)) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_odd_k, disc145_odd_neg_k, disc145_odd_four, disc145_odd_neg_four, disc145_odd_sixteen, disc145_odd_neg_sixteen, disc145_odd_sixtyfour_cube, disc145_odd_neg_sixtyfour_cube, disc145_odd_k_mul_two, disc145_odd_neg_k_mul_two, disc145_odd_k_mul_two_pow_three, disc145_odd_neg_k_mul_two_pow_three, disc145_odd_k_mul_eight, disc145_odd_neg_k_mul_eight, disc145_odd_k_cube_mul_two_pow_three, disc145_odd_neg_k_cube_mul_two_pow_three, disc145_odd_k_cube_mul_eight, disc145_odd_neg_k_cube_mul_eight, disc145_odd_k_cube, disc145_odd_neg_k_cube, disc145_odd_k_cube_mul_two, disc145_odd_neg_k_cube_mul_two, disc145_odd_k_cube_mul_two_pow_one, disc145_odd_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_odd_k, not_quarticArith145_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_odd_2_3 (j : ℕ) :
    d2arith 2 3 (2 * 3 ^ (2 * j + 1)) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_odd_k, disc145_odd_neg_k, disc145_odd_four, disc145_odd_neg_four, disc145_odd_sixteen, disc145_odd_neg_sixteen, disc145_odd_sixtyfour_cube, disc145_odd_neg_sixtyfour_cube, disc145_odd_k_mul_two, disc145_odd_neg_k_mul_two, disc145_odd_k_mul_two_pow_three, disc145_odd_neg_k_mul_two_pow_three, disc145_odd_k_mul_eight, disc145_odd_neg_k_mul_eight, disc145_odd_k_cube_mul_two_pow_three, disc145_odd_neg_k_cube_mul_two_pow_three, disc145_odd_k_cube_mul_eight, disc145_odd_neg_k_cube_mul_eight, disc145_odd_k_cube, disc145_odd_neg_k_cube, disc145_odd_k_cube_mul_two, disc145_odd_neg_k_cube_mul_two, disc145_odd_k_cube_mul_two_pow_one, disc145_odd_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_odd_k, not_quarticArith145_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_odd_2_6 (j : ℕ) :
    d2arith 2 6 (2 * 3 ^ (2 * j + 1)) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_odd_k, disc145_odd_neg_k, disc145_odd_four, disc145_odd_neg_four, disc145_odd_sixteen, disc145_odd_neg_sixteen, disc145_odd_sixtyfour_cube, disc145_odd_neg_sixtyfour_cube, disc145_odd_k_mul_two, disc145_odd_neg_k_mul_two, disc145_odd_k_mul_two_pow_three, disc145_odd_neg_k_mul_two_pow_three, disc145_odd_k_mul_eight, disc145_odd_neg_k_mul_eight, disc145_odd_k_cube_mul_two_pow_three, disc145_odd_neg_k_cube_mul_two_pow_three, disc145_odd_k_cube_mul_eight, disc145_odd_neg_k_cube_mul_eight, disc145_odd_k_cube, disc145_odd_neg_k_cube, disc145_odd_k_cube_mul_two, disc145_odd_neg_k_cube_mul_two, disc145_odd_k_cube_mul_two_pow_one, disc145_odd_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_odd_k, not_quarticArith145_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_odd_3_1 (j : ℕ) :
    d2arith 3 1 (2 * 3 ^ (2 * j + 1)) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_odd_k, disc145_odd_neg_k, disc145_odd_four, disc145_odd_neg_four, disc145_odd_sixteen, disc145_odd_neg_sixteen, disc145_odd_sixtyfour_cube, disc145_odd_neg_sixtyfour_cube, disc145_odd_k_mul_two, disc145_odd_neg_k_mul_two, disc145_odd_k_mul_two_pow_three, disc145_odd_neg_k_mul_two_pow_three, disc145_odd_k_mul_eight, disc145_odd_neg_k_mul_eight, disc145_odd_k_cube_mul_two_pow_three, disc145_odd_neg_k_cube_mul_two_pow_three, disc145_odd_k_cube_mul_eight, disc145_odd_neg_k_cube_mul_eight, disc145_odd_k_cube, disc145_odd_neg_k_cube, disc145_odd_k_cube_mul_two, disc145_odd_neg_k_cube_mul_two, disc145_odd_k_cube_mul_two_pow_one, disc145_odd_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_odd_k, not_quarticArith145_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_odd_3_2 (j : ℕ) :
    d2arith 3 2 (2 * 3 ^ (2 * j + 1)) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_odd_k, disc145_odd_neg_k, disc145_odd_four, disc145_odd_neg_four, disc145_odd_sixteen, disc145_odd_neg_sixteen, disc145_odd_sixtyfour_cube, disc145_odd_neg_sixtyfour_cube, disc145_odd_k_mul_two, disc145_odd_neg_k_mul_two, disc145_odd_k_mul_two_pow_three, disc145_odd_neg_k_mul_two_pow_three, disc145_odd_k_mul_eight, disc145_odd_neg_k_mul_eight, disc145_odd_k_cube_mul_two_pow_three, disc145_odd_neg_k_cube_mul_two_pow_three, disc145_odd_k_cube_mul_eight, disc145_odd_neg_k_cube_mul_eight, disc145_odd_k_cube, disc145_odd_neg_k_cube, disc145_odd_k_cube_mul_two, disc145_odd_neg_k_cube_mul_two, disc145_odd_k_cube_mul_two_pow_one, disc145_odd_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_odd_k, not_quarticArith145_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_odd_3_3 (j : ℕ) :
    d2arith 3 3 (2 * 3 ^ (2 * j + 1)) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_odd_k, disc145_odd_neg_k, disc145_odd_four, disc145_odd_neg_four, disc145_odd_sixteen, disc145_odd_neg_sixteen, disc145_odd_sixtyfour_cube, disc145_odd_neg_sixtyfour_cube, disc145_odd_k_mul_two, disc145_odd_neg_k_mul_two, disc145_odd_k_mul_two_pow_three, disc145_odd_neg_k_mul_two_pow_three, disc145_odd_k_mul_eight, disc145_odd_neg_k_mul_eight, disc145_odd_k_cube_mul_two_pow_three, disc145_odd_neg_k_cube_mul_two_pow_three, disc145_odd_k_cube_mul_eight, disc145_odd_neg_k_cube_mul_eight, disc145_odd_k_cube, disc145_odd_neg_k_cube, disc145_odd_k_cube_mul_two, disc145_odd_neg_k_cube_mul_two, disc145_odd_k_cube_mul_two_pow_one, disc145_odd_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_odd_k, not_quarticArith145_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_odd_3_6 (j : ℕ) :
    d2arith 3 6 (2 * 3 ^ (2 * j + 1)) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_odd_k, disc145_odd_neg_k, disc145_odd_four, disc145_odd_neg_four, disc145_odd_sixteen, disc145_odd_neg_sixteen, disc145_odd_sixtyfour_cube, disc145_odd_neg_sixtyfour_cube, disc145_odd_k_mul_two, disc145_odd_neg_k_mul_two, disc145_odd_k_mul_two_pow_three, disc145_odd_neg_k_mul_two_pow_three, disc145_odd_k_mul_eight, disc145_odd_neg_k_mul_eight, disc145_odd_k_cube_mul_two_pow_three, disc145_odd_neg_k_cube_mul_two_pow_three, disc145_odd_k_cube_mul_eight, disc145_odd_neg_k_cube_mul_eight, disc145_odd_k_cube, disc145_odd_neg_k_cube, disc145_odd_k_cube_mul_two, disc145_odd_neg_k_cube_mul_two, disc145_odd_k_cube_mul_two_pow_one, disc145_odd_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_odd_k, not_quarticArith145_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_odd_6_1 (j : ℕ) :
    d2arith 6 1 (2 * 3 ^ (2 * j + 1)) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_odd_k, disc145_odd_neg_k, disc145_odd_four, disc145_odd_neg_four, disc145_odd_sixteen, disc145_odd_neg_sixteen, disc145_odd_sixtyfour_cube, disc145_odd_neg_sixtyfour_cube, disc145_odd_k_mul_two, disc145_odd_neg_k_mul_two, disc145_odd_k_mul_two_pow_three, disc145_odd_neg_k_mul_two_pow_three, disc145_odd_k_mul_eight, disc145_odd_neg_k_mul_eight, disc145_odd_k_cube_mul_two_pow_three, disc145_odd_neg_k_cube_mul_two_pow_three, disc145_odd_k_cube_mul_eight, disc145_odd_neg_k_cube_mul_eight, disc145_odd_k_cube, disc145_odd_neg_k_cube, disc145_odd_k_cube_mul_two, disc145_odd_neg_k_cube_mul_two, disc145_odd_k_cube_mul_two_pow_one, disc145_odd_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_odd_k, not_quarticArith145_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_odd_6_2 (j : ℕ) :
    d2arith 6 2 (2 * 3 ^ (2 * j + 1)) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_odd_k, disc145_odd_neg_k, disc145_odd_four, disc145_odd_neg_four, disc145_odd_sixteen, disc145_odd_neg_sixteen, disc145_odd_sixtyfour_cube, disc145_odd_neg_sixtyfour_cube, disc145_odd_k_mul_two, disc145_odd_neg_k_mul_two, disc145_odd_k_mul_two_pow_three, disc145_odd_neg_k_mul_two_pow_three, disc145_odd_k_mul_eight, disc145_odd_neg_k_mul_eight, disc145_odd_k_cube_mul_two_pow_three, disc145_odd_neg_k_cube_mul_two_pow_three, disc145_odd_k_cube_mul_eight, disc145_odd_neg_k_cube_mul_eight, disc145_odd_k_cube, disc145_odd_neg_k_cube, disc145_odd_k_cube_mul_two, disc145_odd_neg_k_cube_mul_two, disc145_odd_k_cube_mul_two_pow_one, disc145_odd_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_odd_k, not_quarticArith145_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_odd_6_3 (j : ℕ) :
    d2arith 6 3 (2 * 3 ^ (2 * j + 1)) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_odd_k, disc145_odd_neg_k, disc145_odd_four, disc145_odd_neg_four, disc145_odd_sixteen, disc145_odd_neg_sixteen, disc145_odd_sixtyfour_cube, disc145_odd_neg_sixtyfour_cube, disc145_odd_k_mul_two, disc145_odd_neg_k_mul_two, disc145_odd_k_mul_two_pow_three, disc145_odd_neg_k_mul_two_pow_three, disc145_odd_k_mul_eight, disc145_odd_neg_k_mul_eight, disc145_odd_k_cube_mul_two_pow_three, disc145_odd_neg_k_cube_mul_two_pow_three, disc145_odd_k_cube_mul_eight, disc145_odd_neg_k_cube_mul_eight, disc145_odd_k_cube, disc145_odd_neg_k_cube, disc145_odd_k_cube_mul_two, disc145_odd_neg_k_cube_mul_two, disc145_odd_k_cube_mul_two_pow_one, disc145_odd_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_odd_k, not_quarticArith145_odd_four_k, Nat.odd_iff, Nat.even_iff]
theorem d2arith145_odd_6_6 (j : ℕ) :
    d2arith 6 6 (2 * 3 ^ (2 * j + 1)) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc145_odd_k, disc145_odd_neg_k, disc145_odd_four, disc145_odd_neg_four, disc145_odd_sixteen, disc145_odd_neg_sixteen, disc145_odd_sixtyfour_cube, disc145_odd_neg_sixtyfour_cube, disc145_odd_k_mul_two, disc145_odd_neg_k_mul_two, disc145_odd_k_mul_two_pow_three, disc145_odd_neg_k_mul_two_pow_three, disc145_odd_k_mul_eight, disc145_odd_neg_k_mul_eight, disc145_odd_k_cube_mul_two_pow_three, disc145_odd_neg_k_cube_mul_two_pow_three, disc145_odd_k_cube_mul_eight, disc145_odd_neg_k_cube_mul_eight, disc145_odd_k_cube, disc145_odd_neg_k_cube, disc145_odd_k_cube_mul_two, disc145_odd_neg_k_cube_mul_two, disc145_odd_k_cube_mul_two_pow_one, disc145_odd_neg_k_cube_mul_two_pow_one, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity145_two_six, multiplicity145_two_twelve, not_quarticArith145_odd_k, not_quarticArith145_odd_four_k, Nat.odd_iff, Nat.even_iff]
/-- `arithC` table, `even` exponent class (from the `d2arith` table). -/
theorem arithC145_even_1_1 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j)) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_even_1_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_even_1_2 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j)) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_even_1_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_even_1_3 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j)) 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_even_1_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_even_1_6 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j)) 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_even_1_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_even_2_1 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j)) 2 1 = 1 / 4 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_even_2_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_even_2_2 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j)) 2 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_even_2_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_even_2_3 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j)) 2 3 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_even_2_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_even_2_6 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j)) 2 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_even_2_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_even_3_1 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j)) 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_even_3_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_even_3_2 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j)) 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_even_3_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_even_3_3 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j)) 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_even_3_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_even_3_6 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j)) 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_even_3_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_even_6_1 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j)) 6 1 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_even_6_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_even_6_2 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j)) 6 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_even_6_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_even_6_3 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j)) 6 3 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_even_6_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_even_6_6 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j)) 6 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_even_6_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]

/-- `arithC` table, `odd` exponent class (from the `d2arith` table). -/
theorem arithC145_odd_1_1 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j + 1)) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_odd_1_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_odd_1_2 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j + 1)) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_odd_1_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_odd_1_3 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j + 1)) 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_odd_1_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_odd_1_6 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j + 1)) 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_odd_1_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_odd_2_1 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j + 1)) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_odd_2_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_odd_2_2 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j + 1)) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_odd_2_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_odd_2_3 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j + 1)) 2 3 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_odd_2_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_odd_2_6 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j + 1)) 2 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_odd_2_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_odd_3_1 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j + 1)) 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_odd_3_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_odd_3_2 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j + 1)) 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_odd_3_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_odd_3_3 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j + 1)) 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_odd_3_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_odd_3_6 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j + 1)) 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_odd_3_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_odd_6_1 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j + 1)) 6 1 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_odd_6_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_odd_6_2 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j + 1)) 6 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_odd_6_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_odd_6_3 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j + 1)) 6 3 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_odd_6_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC145_odd_6_6 (j : ℕ) :
    arithC (2 * 3 ^ (2 * j + 1)) 6 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith145_odd_6_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]

/-- Base sum over `{2, 3}`, `even` class: exact value `13 / 72`. -/
theorem deltaSumOver145_even_two_three (j : ℕ) :
    deltaSumOver (2 * 3 ^ (2 * j)) {2, 3} = 13 / 72 := by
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
  norm_num [arithC145_even_1_1, arithC145_even_1_2, arithC145_even_1_3, arithC145_even_1_6, arithC145_even_2_1, arithC145_even_2_2, arithC145_even_2_3, arithC145_even_2_6, arithC145_even_3_1, arithC145_even_3_2, arithC145_even_3_3, arithC145_even_3_6, arithC145_even_6_1, arithC145_even_6_2, arithC145_even_6_3, arithC145_even_6_6]

/-- Base sum over `{2, 3}`, `odd` class: exact value `35 / 144`. -/
theorem deltaSumOver145_odd_two_three (j : ℕ) :
    deltaSumOver (2 * 3 ^ (2 * j + 1)) {2, 3} = 35 / 144 := by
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
  norm_num [arithC145_odd_1_1, arithC145_odd_1_2, arithC145_odd_1_3, arithC145_odd_1_6, arithC145_odd_2_1, arithC145_odd_2_2, arithC145_odd_2_3, arithC145_odd_2_6, arithC145_odd_3_1, arithC145_odd_3_2, arithC145_odd_3_3, arithC145_odd_3_6, arithC145_odd_6_1, arithC145_odd_6_2, arithC145_odd_6_3, arithC145_odd_6_6]
/-! ## (D) `DeltaBasePosFour` uniformly in `e`

`DeltaBasePosFour k` requires a cutoff `yB ≥ max 2 k.natAbs`
(Phase 75, line 1941), so the small cutoff `yB = 3` is unavailable.
Instead take `yB = k.natAbs` and split
`primeSetUpTo yB = primeSetUpTo 3 ∪ primesBetween 3 yB`
(`primeSetUpTo_eq_union`).  Every prime `q > 3` in the tail does not
divide `k = 2·3^e`, so `d2InvAtPrime_of_not_dvd` applies and
`deltaSumOver_union_prod` factors the sum as (base over `{2, 3}`) times
a product of positive local factors — uniformly in `e`, with no
enumeration of the primes `≤ 2·3^e`. -/

theorem not_prime_dvd145_two_mul_three_pow {q e : ℕ} (hq : q.Prime)
    (hq3 : 3 < q) : ¬ q ∣ 2 * 3 ^ e := by
  intro hd
  rcases (hq.dvd_mul).mp hd with h2 | h3
  · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
    omega
  · have hq3dvd : q ∣ 3 := hq.dvd_of_dvd_pow h3
    have hq_eq : q = 3 :=
      (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq3dvd
    omega

/-- Generic split: positivity at `yB = k.natAbs ≥ 3` from positivity of
the `{2, 3}` base sum, provided no prime `> 3` divides `k`. -/
theorem deltaBasePosFour145_of_base_pos {k : ℤ} {yB : ℕ} (hk : k ≠ 0)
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

theorem deltaBasePosFour145_even (j : ℕ) (hj : 1 ≤ j) :
    DeltaBasePosFour (2 * 3 ^ (2 * j)) := by
  apply deltaBasePosFour145_of_base_pos (k := (2 * 3 ^ (2 * j) : ℤ))
    (yB := 2 * 3 ^ (2 * j)) (by positivity)
    (by rw [Int.natAbs_mul, Int.natAbs_pow,
      show Int.natAbs (2 : ℤ) = 2 from rfl, show Int.natAbs (3 : ℤ) = 3 from rfl])
  · have h9 : (9 : ℕ) ≤ 3 ^ (2 * j) := by
      calc (9 : ℕ) = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (2 * j) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · intro q hq hq3 hd
    rw [Int.natAbs_mul, Int.natAbs_pow] at hd
    change q ∣ 2 * 3 ^ (2 * j) at hd
    exact not_prime_dvd145_two_mul_three_pow hq hq3 hd
  · rw [deltaSumOver145_even_two_three]; norm_num

theorem deltaBasePosFour145_odd (j : ℕ) :
    DeltaBasePosFour (2 * 3 ^ (2 * j + 1)) := by
  apply deltaBasePosFour145_of_base_pos (k := (2 * 3 ^ (2 * j + 1) : ℤ))
    (yB := 2 * 3 ^ (2 * j + 1)) (by positivity)
    (by rw [Int.natAbs_mul, Int.natAbs_pow,
      show Int.natAbs (2 : ℤ) = 2 from rfl, show Int.natAbs (3 : ℤ) = 3 from rfl])
  · have h3le : (3 : ℕ) ≤ 3 ^ (2 * j + 1) := by
      calc (3 : ℕ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (2 * j + 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · intro q hq hq3 hd
    rw [Int.natAbs_mul, Int.natAbs_pow] at hd
    change q ∣ 2 * 3 ^ (2 * j + 1) at hd
    exact not_prime_dvd145_two_mul_three_pow hq hq3 hd
  · rw [deltaSumOver145_odd_two_three]; norm_num

/-- **Unified parametric Delta theorem:** `DeltaBasePosFour (2·3^e)` for
every `e ≥ 1`, at cutoff `yB = 2·3^e`. -/
theorem deltaBasePosFour145 {e : ℕ} (he : 1 ≤ e) :
    DeltaBasePosFour (2 * 3 ^ e) := by
  rcases Nat.even_or_odd e with h | h
  · obtain ⟨j, hj⟩ := h
    have hj1 : 1 ≤ j := by omega
    have hej : e = 2 * j := by omega
    subst hej
    exact deltaBasePosFour145_even j hj1
  · obtain ⟨j, rfl⟩ := h
    exact deltaBasePosFour145_odd j

/-- Base sum by parity of `e` (wrapper form). -/
theorem deltaSumOver145_of_even {e : ℕ} (he : Even e) :
    deltaSumOver (2 * 3 ^ e) {2, 3} = 13 / 72 := by
  obtain ⟨j, hj⟩ := he
  have hej : e = 2 * j := by omega
  subst hej
  exact deltaSumOver145_even_two_three j

/-- Base sum by parity of `e` (wrapper form). -/
theorem deltaSumOver145_of_odd {e : ℕ} (he : Odd e) :
    deltaSumOver (2 * 3 ^ e) {2, 3} = 35 / 144 := by
  obtain ⟨j, rfl⟩ := he
  exact deltaSumOver145_odd_two_three j

/-- `sqfInt (2·3^e) = 2` for even `e`. -/
theorem sqfInt145_two_mul_three_pow_of_even {e : ℕ} (he : Even e) :
    sqfInt (2 * 3 ^ e) = 2 := by
  obtain ⟨j, hj⟩ := he
  have hej : e = 2 * j := by omega
  subst hej
  exact sqfInt145_even_k j

/-- `sqfInt (2·3^e) = 6` for odd `e`. -/
theorem sqfInt145_two_mul_three_pow_of_odd {e : ℕ} (he : Odd e) :
    sqfInt (2 * 3 ^ e) = 6 := by
  obtain ⟨j, rfl⟩ := he
  exact sqfInt145_odd_k j

/-! ## (E) `HrAll` for `e = 2 ^ s`, and capstones

For `k = 2·3^(2^s)` the only odd prime divisor is `3`, with valuation
`2^s` (so `valGcd k = 2^s` in Phase 137's classification).  We prove
`HrAll` directly with witness `r₀ = 3`: no odd prime `q ≠ 2` can
divide `2^s`. -/

theorem hrAll145_two_mul_three_pow_pow_two (s : ℕ) :
    HrAll (2 * 3 ^ (2 ^ s)) := by
  intro q hq hq2
  refine ⟨3, by norm_num, by norm_num, ?_⟩
  have hval : padicValRat 3 (((2 * 3 ^ (2 ^ s) : ℤ)) : ℚ) = ((2 ^ s : ℕ) : ℤ) := by
    rw [show (((2 * 3 ^ (2 ^ s) : ℤ)) : ℚ) = (2 : ℚ) * (3 : ℚ) ^ (2 ^ s) by
        push_cast; ring,
      padicValRat.mul (by norm_num) (pow_ne_zero _ (by norm_num)),
      padicValRat.pow, padicValRat_three_two, padicValRat_three_three]
    simp
  rw [hval]
  intro hdvd
  have hqdvd : q ∣ 2 ^ s := by exact_mod_cast hdvd
  have hq2dvd : q ∣ 2 := hq.dvd_of_dvd_pow hqdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hq2dvd with h | h
  · have hqge := hq.two_le
    omega
  · exact hq2 h

/-! ### Capstones via the Phase 134 averaged-Chebotarev master
(imported through Phase 140), with `DeltaBasePosFour (2·3^e)` and,
in the second form, `HrAll` discharged.  Conditional only. -/

/-- **Parametric capstone, general `e ≥ 1`:** `(A (2·3^e)).Infinite`
from `HrAll (2·3^e)` (discharged below when `e` is a power of two),
`AveragedChebotarevHypFour (2·3^e)`, `AbcPow10`, and
`SignedEquidHypFour (2·3^e)`, all open where not discharged here;
`DeltaBasePosFour (2·3^e)` is proved above (`deltaBasePosFour145`).
Direct application of Phase 134's
`A_infinite_of_averagedChebotarev_abcPow10_signed`. -/
theorem A_two_mul_three_pow_infinite_of_averagedChebotarev_abcPow10_signed
    {e : ℕ} (he : 1 ≤ e)
    (hHr : HrAll (2 * 3 ^ e))
    (hC : AveragedChebotarevHypFour (2 * 3 ^ e))
    (habc : AbcPow10)
    (hsigned : SignedEquidHypFour (2 * 3 ^ e)) :
    (A (2 * 3 ^ e)).Infinite := by
  have h1 : (1 : ℤ) ≤ 3 ^ e := by
    have hpos : (0 : ℤ) < 3 ^ e := by positivity
    omega
  refine A_infinite_of_averagedChebotarev_abcPow10_signed (by positivity) ?_ ?_ ?_
    hHr (deltaBasePosFour145 he) hC habc hsigned
  · intro hEq; omega
  · intro hEq; omega
  · exact ⟨3 ^ e, by ring⟩

/-- **Parametric capstone at `e = 2^s`:** `(A (2·3^(2^s))).Infinite`
from `AveragedChebotarevHypFour (2·3^(2^s))`, `AbcPow10`, and
`SignedEquidHypFour (2·3^(2^s))` (all open), with `HrAll` and
`DeltaBasePosFour` discharged above.  Covers `s = 0` (`k = 6`, odd
class) and `s ≥ 1` (even class).  Conditional only. -/
theorem A_two_mul_three_pow_pow_two_infinite_of_averagedChebotarev_abcPow10_signed
    (s : ℕ)
    (hC : AveragedChebotarevHypFour (2 * 3 ^ (2 ^ s)))
    (habc : AbcPow10)
    (hsigned : SignedEquidHypFour (2 * 3 ^ (2 ^ s))) :
    (A (2 * 3 ^ (2 ^ s))).Infinite :=
  A_two_mul_three_pow_infinite_of_averagedChebotarev_abcPow10_signed
    (Nat.one_le_pow s 2 (by norm_num))
    (hrAll145_two_mul_three_pow_pow_two s) hC habc hsigned

end ProofGen.Erdos479
