import ProofGen.Erdos479.Statement

/-!
# Scratch: rigidity of the cyclotomic (Bang) lifting template

The known proofs of infinitude for `k = ±2^i` iterate `n ↦ n * p` where `p` is a
prime of *exactly known* multiplicative order `d` for `2`, supplied by Bang's
theorem applied to the cyclotomic value `2^X ∓ 1`.

This file isolates the rigidity of that template: if `ord_p(2) ∣ 2X` and
`p ∣ 2^X - u`, then `2^X ≡ ±1 (mod p)` and hence `u ≡ ±1 (mod p)`.
If moreover `ord_p(2) = 2X` (the exact order Bang supplies for `Φ_{2X}(2) = 2^X + 1`),
then `u ≡ -1 (mod p)`.  So an unbounded supply of such primes forces `u = -1`
(and, in the `d ∣ X` case, `u = 1`), i.e. exactly `k = -2^i` or `k = 2^i`.
-/

namespace ProofGen.Erdos479

/-- `(2 : ZMod p)^X` is a square root of `1` when `ord_p(2) ∣ 2X`. -/
theorem sq_eq_one_of_orderOf_two_dvd_two_mul {X p : ℕ} (_hp : p.Prime)
    (hd : orderOf (2 : ZMod p) ∣ 2 * X) :
    ((2 : ZMod p) ^ X) ^ 2 = 1 := by
  rw [sq, ← pow_add, show X + X = 2 * X by ring]
  exact orderOf_dvd_iff_pow_eq_one.mp hd

/-- If `ord_p(2) ∣ 2X` and `p ∣ 2^X - u`, then `p ∣ (u - 1) * (u + 1)`. -/
theorem prime_dvd_sub_one_mul_add_one_of_orderOf_two_dvd_two_mul {u : ℤ} {X p : ℕ}
    (hp : p.Prime) (hd : orderOf (2 : ZMod p) ∣ 2 * X)
    (hdvd : (p : ℤ) ∣ (2 : ℤ) ^ X - u) :
    (p : ℤ) ∣ (u - 1) * (u + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hsq : ((2 : ZMod p) ^ X) ^ 2 = 1 :=
    sq_eq_one_of_orderOf_two_dvd_two_mul hp hd
  have hfac : ((2 : ZMod p) ^ X - 1) * ((2 : ZMod p) ^ X + 1) = 0 := by
    have h : ((2 : ZMod p) ^ X) ^ 2 - 1 = 0 := by rw [hsq]; ring
    calc ((2 : ZMod p) ^ X - 1) * ((2 : ZMod p) ^ X + 1)
        = ((2 : ZMod p) ^ X) ^ 2 - 1 := by ring
      _ = 0 := h
  have hz : ((2 : ZMod p) ^ X - (u : ZMod p)) = 0 := by
    have hcast : (((2 : ℤ) ^ X - u : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdvd
    push_cast at hcast
    exact hcast
  have h2X : (2 : ZMod p) ^ X = (u : ZMod p) := by
    have := hz
    rw [sub_eq_zero] at this
    exact this
  rw [h2X] at hfac
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by push_cast; exact hfac)

/-- **Bang-template rigidity (negative branch):** if `ord_p(2) = 2X` (`X ≥ 1`) and
`p ∣ 2^X - u`, then `p ∣ u + 1`. -/
theorem prime_dvd_add_one_of_orderOf_two_eq_two_mul {u : ℤ} {X p : ℕ}
    (hX : 1 ≤ X) (hp : p.Prime)
    (hord : orderOf (2 : ZMod p) = 2 * X)
    (hdvd : (p : ℤ) ∣ (2 : ℤ) ^ X - u) :
    (p : ℤ) ∣ u + 1 := by
  have hd : orderOf (2 : ZMod p) ∣ 2 * X := hord ▸ dvd_rfl
  have hprod := prime_dvd_sub_one_mul_add_one_of_orderOf_two_dvd_two_mul hp hd hdvd
  have hnot : ¬ (p : ℤ) ∣ u - 1 := by
    intro h
    have h2 : (p : ℤ) ∣ (2 : ℤ) ^ X - 1 := by
      have hsub : ((2 : ℤ) ^ X - u) + (u - 1) = (2 : ℤ) ^ X - 1 := by ring
      rw [← hsub]
      exact dvd_add hdvd h
    have h2z : (2 : ZMod p) ^ X = 1 := by
      have hcast : (((2 : ℤ) ^ X - 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h2
      push_cast at hcast
      rw [sub_eq_zero] at hcast
      exact hcast
    have hordX : orderOf (2 : ZMod p) ∣ X := orderOf_dvd_iff_pow_eq_one.mpr h2z
    rw [hord] at hordX
    have : 2 * X ≤ X := Nat.le_of_dvd hX hordX
    omega
  have hnat : p ∣ ((u - 1) * (u + 1)).natAbs := Int.natCast_dvd.mp (by simpa using hprod)
  rw [Int.natAbs_mul] at hnat
  rcases hp.dvd_mul.mp hnat with h | h
  · exact absurd (Int.natCast_dvd.mpr h) hnot
  · exact Int.natCast_dvd.mpr h

/-- **Bang-template rigidity, sharp form:** under `ord_p(2) = 2X` and `p ∣ 2^X - u`,
the parameter `u` is `-1` as soon as `p > |u| + 1`. -/
theorem eq_neg_one_of_orderOf_two_eq_two_mul_of_lt {u : ℤ} {X p : ℕ}
    (hX : 1 ≤ X) (hp : p.Prime) (hord : orderOf (2 : ZMod p) = 2 * X)
    (hdvd : (p : ℤ) ∣ (2 : ℤ) ^ X - u) (hgt : u.natAbs + 1 < p) : u = -1 := by
  have hdvd1 : (p : ℤ) ∣ u + 1 := prime_dvd_add_one_of_orderOf_two_eq_two_mul hX hp hord hdvd
  by_contra hne
  have hpos : 0 < (u + 1).natAbs := Int.natAbs_pos.mpr (by omega)
  have hle : (u + 1).natAbs ≤ u.natAbs + 1 := by
    have h := Int.natAbs_add_le u 1
    simpa using h
  have hp_le : p ≤ (u + 1).natAbs := Nat.le_of_dvd hpos (Int.natCast_dvd.mp (by simpa using hdvd1))
  omega

/-- **Bang-template rigidity (positive branch):** if `ord_p(2) ∣ X` and `p ∣ 2^X - u`,
then `p ∣ u - 1`. -/
theorem prime_dvd_sub_one_of_orderOf_two_dvd {u : ℤ} {X p : ℕ} (_hp : p.Prime)
    (hd : orderOf (2 : ZMod p) ∣ X) (hdvd : (p : ℤ) ∣ (2 : ℤ) ^ X - u) :
    (p : ℤ) ∣ u - 1 := by
  have h1 : (2 : ZMod p) ^ X = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
  have hz : ((2 : ZMod p) ^ X - (u : ZMod p)) = 0 := by
    have hcast : (((2 : ℤ) ^ X - u : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdvd
    push_cast at hcast
    exact hcast
  rw [h1] at hz
  have hu : (u : ZMod p) = 1 := by
    have h := hz
    rw [sub_eq_zero] at h
    exact h.symm
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by
    push_cast
    rw [hu, sub_self])

end ProofGen.Erdos479
