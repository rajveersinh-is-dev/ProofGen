import Mathlib
#check ENat.lt_iff
#check WithTop.lt_iff
#check ENat.lt_add_one_iff
#check WithTop.lt_add_one_iff
#check ENat.add_one_le_iff
#check WithTop.add_one_le_iff
#check ENat.lt_top_iff_ne_top
#check ENat.toNat_of_ne_top
#check ENat.coe_toNat
#check ENat.toNat_eq_iff_eq_natCast
#check ENat.natCast_le_natCast
#check ENat.coe_le_coe
#check ENat.toNat_le_toNat

example {x : ℕ∞} (h : x < 4) : x ≤ 3 := by
  have h4 : (4 : ℕ∞) = (3 : ℕ∞) + 1 := by norm_num
  rw [h4] at h
  exact (ENat.lt_add_one_iff (by decide)).mp h
