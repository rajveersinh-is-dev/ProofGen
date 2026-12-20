module

public import ProofGen.A109905.Divisibility
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# OEIS A109905 — Congruence Theory and Modular Coverings

Machine-verified congruence obstructions and covering theorems:
- `P_six_mul_mod_36`: `P (6 * m) (6 * j) % 36 = 1`
- `P_six_mul_mod_72_of_odd`: `Odd m → P (6 * m) (6 * j) % 72 = 1`
- `two_dvd_P_iff`: `2 ∣ P n k ↔ Even n ∧ Odd k` (for `k ≤ n`)
- `dvd_P_iff_sq_modEq_one_of_dvd`: for `p ∣ n` and `k ≤ n`, `p ∣ P n k ↔ k ^ 2 ≡ 1 [MOD p]`
- **Theorem C (`exists_not_dvd_P`, `no_finite_covering`, `no_finite_covering_six_mul`):**
  no finite set `Q` of integers `> 1` can cover all `k : ℕ` (nor all `j : ℕ` for `n = 6 * m`)
  via `q ∣ P n k`.
-/

@[expose] public section

namespace ProofGen.A109905

/-- For every `m, j : ℕ`, `P (6 * m) (6 * j) ≡ 1 (mod 36)`. -/
theorem P_six_mul_mod_36 (m j : ℕ) : P (6 * m) (6 * j) % 36 = 1 := by
  rw [P_six_mul_eq]
  have h : 36 * j * (m - j) = 36 * (j * (m - j)) := by ring
  rw [h, Nat.mul_add_mod_self_left]

/-- When `m` is odd, `P (6 * m) (6 * j) ≡ 1 (mod 72)` for every `j : ℕ`. -/
theorem P_six_mul_mod_72_of_odd {m j : ℕ} (hm : Odd m) :
    P (6 * m) (6 * j) % 72 = 1 := by
  rw [P_six_mul_eq]
  have heven : Even (j * (m - j)) := by
    rw [Nat.even_mul]
    rcases Nat.even_or_odd j with hj | hj
    · exact Or.inl hj
    · exact Or.inr (Nat.Odd.sub_odd hm hj)
  obtain ⟨t, ht⟩ := heven
  have h : 36 * j * (m - j) = 72 * t := by
    rw [mul_assoc, ht]
    ring
  rw [h, Nat.mul_add_mod_self_left]

/-- Exact 2-adic divisibility characterization: for `k ≤ n`, `2 ∣ P n k ↔ Even n ∧ Odd k`. -/
theorem two_dvd_P_iff {n k : ℕ} (hle : k ≤ n) : 2 ∣ P n k ↔ Even n ∧ Odd k := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.even_iff, Nat.odd_iff, P]
  have hsum : n - k + k = n := Nat.sub_add_cancel hle
  have hk2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hk2 with hk2 | hk2 <;> rcases hn2 with hn2 | hn2
  · have hnk : (n - k) % 2 = 0 := by omega
    rw [Nat.add_mod, Nat.mul_mod, hk2, hnk, hn2]
    norm_num
  · have hnk : (n - k) % 2 = 1 := by omega
    rw [Nat.add_mod, Nat.mul_mod, hk2, hnk, hn2]
    norm_num
  · have hnk : (n - k) % 2 = 1 := by omega
    rw [Nat.add_mod, Nat.mul_mod, hk2, hnk, hn2]
    norm_num
  · have hnk : (n - k) % 2 = 0 := by omega
    rw [Nat.add_mod, Nat.mul_mod, hk2, hnk, hn2]
    norm_num

/-- Exact prime-modulus divisibility for `p ∣ n` and `k ≤ n`:
`p ∣ P n k ↔ k ^ 2 ≡ 1 [MOD p]`. -/
theorem dvd_P_iff_sq_modEq_one_of_dvd {p n k : ℕ} (hpn : p ∣ n) (hle : k ≤ n) :
    p ∣ P n k ↔ k ^ 2 ≡ 1 [MOD p] := by
  constructor
  · intro hd
    have hz : ((P n k : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have hident : ((P n k : ℕ) : ZMod p) = 1 - (k : ZMod p) ^ 2 := by
      unfold P
      push_cast [hle]
      have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
      rw [hn0]
      ring
    rw [hident] at hz
    have hk : (k : ZMod p) ^ 2 = 1 := (sub_eq_zero.mp hz).symm
    exact (ZMod.natCast_eq_natCast_iff (k ^ 2) 1 p).mp (by simpa using hk)
  · intro hk
    exact dvd_P_of_dvd_n_of_sq_modEq_one hpn hk hle

/-- If `q ∣ k` and `q > 1`, then `q ∤ P n k` (since `P n k ≡ 1 (mod q)`). -/
theorem not_dvd_P_of_dvd_k {q n k : ℕ} (hq : 1 < q) (hdk : q ∣ k) : ¬ q ∣ P n k := by
  intro hd
  unfold P at hd
  have h1 : q ∣ k * (n - k) := dvd_mul_of_dvd_left hdk (n - k)
  have h2 : q ∣ 1 := (Nat.dvd_add_right h1).mp hd
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd (by decide) h2)) hq

/-- Theorem C (CRT obstruction): for any `n` and any finite set `Q` of integers `> 1`,
there exists `k` (`= ∏ q ∈ Q, q`, positive) such that no `q ∈ Q` divides `P n k`. -/
theorem exists_not_dvd_P (n : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1 < q) :
    ∃ k : ℕ, 0 < k ∧ k = Q.prod id ∧ ∀ q ∈ Q, ¬ q ∣ P n k := by
  refine ⟨Q.prod id, ?_, rfl, ?_⟩
  · exact Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun q hq =>
      Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hQ q hq))
  · intro q hq
    exact not_dvd_P_of_dvd_k (hQ q hq) (Finset.dvd_prod_of_mem id hq)

/-- Corollary of Theorem C: no finite set of moduli `> 1` covers all `k : ℕ`. -/
theorem no_finite_covering (n : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1 < q) :
    ¬ ∀ k : ℕ, ∃ q ∈ Q, q ∣ P n k := by
  intro hcov
  obtain ⟨k, _, _, hnot⟩ := exists_not_dvd_P n Q hQ
  obtain ⟨q, hq, hd⟩ := hcov k
  exact hnot q hq hd

/-- Theorem C for the `6 ∣ n` reduction: no finite set of moduli `> 1` covers all
`j : ℕ` for `P (6 * m) (6 * j) = 36 * j * (m - j) + 1`. -/
theorem no_finite_covering_six_mul (m : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1 < q) :
    ¬ ∀ j : ℕ, ∃ q ∈ Q, q ∣ P (6 * m) (6 * j) := by
  intro hcov
  set j0 : ℕ := Q.prod id
  obtain ⟨q, hq, hd⟩ := hcov j0
  have hdk : q ∣ 6 * j0 := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hq) 6
  exact not_dvd_P_of_dvd_k (hQ q hq) hdk hd

/-- Exact `2`-adic mod-4 classification (Agent 2, Lemma L4):
`4 ∣ P n k ↔ 4 ∣ n ∧ Odd k` (for `k ≤ n`). -/
theorem four_dvd_P_iff {n k : ℕ} (hle : k ≤ n) : 4 ∣ P n k ↔ 4 ∣ n ∧ Odd k := by
  have hcast : ∀ a b : ℕ, (a : ZMod 4) = ((a % 4 : ℕ) : ZMod 4) := fun a _ => by
    rw [ZMod.natCast_eq_natCast_iff]; exact (Nat.mod_modEq a 4).symm
  have h4 : ∀ n' k' : ZMod 4, (k' * (n' - k') + 1 = 0) ↔ (n' = 0 ∧ (k' = 1 ∨ k' = 3)) := by
    decide
  rw [← ZMod.natCast_eq_zero_iff (P n k) 4, ← ZMod.natCast_eq_zero_iff n 4]
  have hP : ((P n k : ℕ) : ZMod 4) = (k : ZMod 4) * ((n : ZMod 4) - (k : ZMod 4)) + 1 := by
    unfold P; push_cast [hle]; ring
  rw [hP, h4]
  have hkodd : Odd k ↔ (k : ZMod 4) = 1 ∨ (k : ZMod 4) = 3 := by
    rw [Nat.odd_iff, hcast k 4, show k % 2 = (k % 4) % 2 by omega]
    have : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases this with r | r | r | r <;> (rw [r]; decide)
  exact and_congr_right fun _ => hkodd.symm

/-- Helper: every odd natural number squares to `1` in `ZMod 8`. -/
private theorem odd_sq_zmod8 {k : ℕ} (hodd : k % 2 = 1) : (k : ZMod 8) ^ 2 = 1 := by
  have hcast : (k : ZMod 8) = ((k % 8 : ℕ) : ZMod 8) := by
    rw [ZMod.natCast_eq_natCast_iff]; exact (Nat.mod_modEq k 8).symm
  rw [hcast]
  have : k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7 := by omega
  rcases this with r | r | r | r <;> (rw [r]; decide)

/-- Exact `2`-adic mod-8 classification (Agent 2, Lemma L4):
`8 ∣ P n k ↔ 8 ∣ n ∧ Odd k` (for `k ≤ n`). -/
theorem eight_dvd_P_iff {n k : ℕ} (hle : k ≤ n) : 8 ∣ P n k ↔ 8 ∣ n ∧ Odd k := by
  rw [← ZMod.natCast_eq_zero_iff (P n k) 8, ← ZMod.natCast_eq_zero_iff n 8, Nat.odd_iff]
  have hP : ((P n k : ℕ) : ZMod 8) = (k : ZMod 8) * ((n : ZMod 8) - (k : ZMod 8)) + 1 := by
    unfold P; push_cast [hle]; ring
  rw [hP]
  constructor
  · intro hkn
    have hodd : k % 2 = 1 := by
      by_contra hne
      have hk2 : k % 2 = 0 := by omega
      have h2 : 2 ∣ P n k := by
        have h8 : 8 ∣ P n k := (ZMod.natCast_eq_zero_iff (P n k) 8).mp (hP.symm ▸ hkn)
        exact dvd_trans (by decide : 2 ∣ 8) h8
      have hodd' : Odd k := ((two_dvd_P_iff hle).mp h2).2
      have := Nat.odd_iff.mp hodd'
      omega
    have hsq : (k : ZMod 8) ^ 2 = 1 := odd_sq_zmod8 hodd
    have hmul : (k : ZMod 8) * (n : ZMod 8) = 0 := by
      have hexp : (k : ZMod 8) * (n : ZMod 8) =
          ((k : ZMod 8) * ((n : ZMod 8) - (k : ZMod 8)) + 1) + ((k : ZMod 8) ^ 2 - 1) := by ring
      rw [hexp, hkn, hsq]; ring
    have hn0 : (n : ZMod 8) = 0 := by
      have := congrArg ((k : ZMod 8) * ·) hmul
      simp only [mul_zero, ← mul_assoc, ← sq, hsq, one_mul] at this
      exact this
    exact ⟨hn0, hodd⟩
  · rintro ⟨hn0, hodd⟩
    rw [hn0, ← odd_sq_zmod8 hodd]; ring

/-- Exact `f_m(j) = P (6 * m) (6 * j)` mod `72` classification (Agent 1, §2.4):
for `j ≤ m`, `P (6 * m) (6 * j) % 72 = 37 ↔ Even m ∧ Odd j` (otherwise `% 72 = 1`). -/
theorem P_six_mul_mod_72_eq_37_iff {m j : ℕ} (hjm : j ≤ m) :
    P (6 * m) (6 * j) % 72 = 37 ↔ Even m ∧ Odd j := by
  rw [P_six_mul_eq, Nat.even_iff, Nat.odd_iff]
  have h1 : 36 * j * (m - j) + 1 = 36 * (j * (m - j)) + 1 := by ring
  rw [h1]
  have hmod : (36 * (j * (m - j)) + 1) % 72 = 36 * ((j * (m - j)) % 2) + 1 := by
    have hq := Nat.div_add_mod (j * (m - j)) 2
    omega
  rw [hmod]
  have hprod : (j * (m - j)) % 2 = 1 ↔ m % 2 = 0 ∧ j % 2 = 1 := by
    rw [Nat.mul_mod]
    have hj2 : j % 2 = 0 ∨ j % 2 = 1 := by omega
    have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hj2 with hj2 | hj2 <;> rcases hm2 with hm2 | hm2
    · simp [hj2, hm2]
    · simp [hj2, hm2]
    · have hmj : (m - j) % 2 = 1 := by omega
      simp [hj2, hm2, hmj]
    · have hmj : (m - j) % 2 = 0 := by omega
      simp [hj2, hm2, hmj]
  constructor
  · intro h
    exact hprod.mp (by omega)
  · intro h
    rw [hprod.mpr h]

/-- Reduced polynomial for the family `n = 2 * 3^b`, `k = 6 * j` (`b ≥ 1`):
`P (2 * 3^b) (6 * j) = 36 * j * (3^(b - 1) - j) + 1`. -/
theorem P_two_mul_three_pow_six_mul {b j : ℕ} (hb : 1 ≤ b) :
    P (2 * 3 ^ b) (6 * j) = 36 * j * (3 ^ (b - 1) - j) + 1 := by
  have h6 : 2 * 3 ^ b = 6 * 3 ^ (b - 1) := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hb
    simp [pow_succ]; ring
  rw [h6, P_six_mul_eq]

/-- Periodic mod-5 immunity for `n = 2 * 3^b` with `b` even (`b ≥ 2`):
`5` never divides `P (2 * 3^b) (6 * j)` for any `j ≤ 3^(b - 1)` (since `3^(2b) + 1 ≡ 2 (mod 5)`,
a quadratic non-residue mod `5`). -/
theorem five_not_dvd_P_two_mul_three_pow_of_even_b {b j : ℕ} (hb : Even b) (hb2 : 2 ≤ b)
    (hj : j ≤ 3 ^ (b - 1)) : ¬ 5 ∣ P (2 * 3 ^ b) (6 * j) := by
  have h6 : 2 * 3 ^ b = 6 * 3 ^ (b - 1) := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ b by omega)
    simp [pow_succ]; ring
  rw [h6]
  have hnsq : ¬ IsSquare (((6 * 3 ^ (b - 1) : ℕ) : ZMod 5) ^ 2 + 4) := by
    obtain ⟨t, rfl⟩ := hb
    have hpow : (3 : ZMod 5) ^ (2 * (t + t)) = 1 := by
      have h4 : (3 : ZMod 5) ^ 4 = 1 := by decide
      calc (3 : ZMod 5) ^ (2 * (t + t)) = ((3 : ZMod 5) ^ 4) ^ t := by rw [← pow_mul]; ring_nf
        _ = 1 := by rw [h4, one_pow]
    have hval3 : ((6 * 3 ^ (t + t - 1) : ℕ) : ZMod 5) ^ 2 + 4 = 3 := by
      have : ((6 * 3 ^ (t + t - 1) : ℕ) : ZMod 5) = ((2 * 3 ^ (t + t) : ℕ) : ZMod 5) := by
        rw [← h6]
      rw [this]
      push_cast
      have hexp : (2 * (3 : ZMod 5) ^ (t + t)) ^ 2 + 4 =
          4 * (3 : ZMod 5) ^ (2 * (t + t)) + 4 := by rw [mul_pow, ← pow_mul]; ring
      rw [hexp, hpow]; decide
    rw [hval3]
    rintro ⟨r, hr⟩
    have : ∀ x : ZMod 5, x * x ≠ 3 := by decide
    exact this r hr.symm
  exact not_dvd_P_of_not_isSquare (by decide) (by decide) hnsq (by omega)

/-- Periodic mod-7 immunity for `n = 2 * 3^b` when `3 ∤ b` (`b ≥ 1`):
`7` never divides `P (2 * 3^b) (6 * j)` for any `j ≤ 3^(b - 1)` (since `n^2 + 4 mod 7`
is `5` when `b ≡ 1 (mod 3)` and `6` when `b ≡ 2 (mod 3)`, both non-squares mod `7`). -/
theorem seven_not_dvd_P_two_mul_three_pow_of_not_three_dvd {b j : ℕ} (hb : 1 ≤ b)
    (h3 : ¬ 3 ∣ b) (hj : j ≤ 3 ^ (b - 1)) : ¬ 7 ∣ P (2 * 3 ^ b) (6 * j) := by
  have h6 : 2 * 3 ^ b = 6 * 3 ^ (b - 1) := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hb
    simp [pow_succ]; ring
  rw [h6]
  have hpow6 : (3 : ZMod 7) ^ 6 = 1 := by decide
  have hsplit : (3 : ZMod 7) ^ (2 * b) = (3 : ZMod 7) ^ (2 * (b % 3)) := by
    have hdiv : b = 3 * (b / 3) + b % 3 := (Nat.div_add_mod b 3).symm
    have hmul : 2 * b = 6 * (b / 3) + 2 * (b % 3) := by omega
    calc (3 : ZMod 7) ^ (2 * b)
        = (3 : ZMod 7) ^ (6 * (b / 3) + 2 * (b % 3)) := by rw [hmul]
      _ = ((3 : ZMod 7) ^ 6) ^ (b / 3) * (3 : ZMod 7) ^ (2 * (b % 3)) := by
          rw [pow_add, pow_mul]
      _ = (3 : ZMod 7) ^ (2 * (b % 3)) := by rw [hpow6, one_pow, one_mul]
  have hnsq : ¬ IsSquare (((6 * 3 ^ (b - 1) : ℕ) : ZMod 7) ^ 2 + 4) := by
    have hcast : ((6 * 3 ^ (b - 1) : ℕ) : ZMod 7) = ((2 * 3 ^ b : ℕ) : ZMod 7) := by rw [← h6]
    rw [hcast]
    push_cast
    have hexp : (2 * (3 : ZMod 7) ^ b) ^ 2 + 4 = 4 * (3 : ZMod 7) ^ (2 * b) + 4 := by
      rw [mul_pow, ← pow_mul]; ring
    rw [hexp, hsplit]
    have hmod : b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases hmod with hm | hm <;> rw [hm]
    · rintro ⟨r, hr⟩
      have : ∀ x : ZMod 7, x * x ≠ 4 * (3 : ZMod 7) ^ 2 + 4 := by decide
      exact this r hr.symm
    · rintro ⟨r, hr⟩
      have : ∀ x : ZMod 7, x * x ≠ 4 * (3 : ZMod 7) ^ 4 + 4 := by decide
      exact this r hr.symm
  exact not_dvd_P_of_not_isSquare (by decide) (by decide) hnsq (by omega)

/-- Value at `j = 1` (`k = 6`) for the family `n = 2 * 3^b` (`b ≥ 1`):
`P (2 * 3^b) 6 = 4 * 3^(b + 1) - 35`. -/
theorem P_two_mul_three_pow_six_eq {b : ℕ} (hb : 1 ≤ b) :
    P (2 * 3 ^ b) 6 = 4 * 3 ^ (b + 1) - 35 := by
  have h3b : 3 ≤ 3 ^ b := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  unfold P
  have hpow : 3 ^ (b + 1) = 3 * 3 ^ b := by rw [pow_succ]; ring
  rw [hpow]
  omega

/-- Discriminant periodicity for `n = 2 * 3^b` mod any `q`:
`((2 * 3^b)^2 + 4 : ZMod q) = 4 * (9^b + 1)`. -/
theorem disc_two_mul_three_pow_zmod (b q : ℕ) :
    ((2 * 3 ^ b : ℕ) : ZMod q) ^ 2 + 4 = 4 * ((9 : ZMod q) ^ b + 1) := by
  push_cast
  have h9 : (9 : ZMod q) ^ b = (3 : ZMod q) ^ (2 * b) := by
    rw [show (9 : ZMod q) = 3 ^ 2 by norm_num, ← pow_mul]
  rw [h9, mul_pow, ← pow_mul]
  ring

/-- General periodicity of `q`-divisibility of `P (2 * 3^b) (6j)` in `b`
with period `orderOf (9 : ZMod q)`. -/
theorem isSquare_disc_two_mul_three_pow_add_orderOf (b q : ℕ) :
    IsSquare (((2 * 3 ^ (b + orderOf (9 : ZMod q)) : ℕ) : ZMod q) ^ 2 + 4) ↔
    IsSquare (((2 * 3 ^ b : ℕ) : ZMod q) ^ 2 + 4) := by
  rw [disc_two_mul_three_pow_zmod, disc_two_mul_three_pow_zmod, pow_add,
    pow_orderOf_eq_one, mul_one]

/-- Exact corollary: for any odd prime `q`, `q` divides no `P (2 * 3^(b + k * ord_q(9))) (6j)`
whenever `q` divides no `P (2 * 3^b) (6j)` (i.e., `4 * (9^b + 1)` is a QNR mod `q`). -/
theorem not_dvd_P_two_mul_three_pow_of_period {q b d j : ℕ} (hq : q.Prime) (hodd : q ≠ 2)
    (hd : d = orderOf (9 : ZMod q)) (t : ℕ)
    (hnsq : ¬ IsSquare ((4 : ZMod q) * ((9 : ZMod q) ^ b + 1)))
    (hj : 6 * j ≤ 2 * 3 ^ (b + t * d)) :
    ¬ q ∣ P (2 * 3 ^ (b + t * d)) (6 * j) := by
  apply not_dvd_P_of_not_isSquare hq hodd _ hj
  rw [disc_two_mul_three_pow_zmod, pow_add, mul_comm t d, pow_mul, hd,
    pow_orderOf_eq_one, one_pow, mul_one]
  exact hnsq

/-- Periodic mod-11 immunity for `n = 2 * 3^b` when `b % 5 ∈ {0, 1, 4}` (`b ≥ 1`):
`11` never divides `P (2 * 3^b) (6 * j)` for any `j ≤ 3^(b - 1)`. -/
theorem eleven_not_dvd_P_two_mul_three_pow_of_mod_5 {b j : ℕ} (hb : 1 ≤ b)
    (h5 : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 4) (hj : j ≤ 3 ^ (b - 1)) :
    ¬ 11 ∣ P (2 * 3 ^ b) (6 * j) := by
  have h6 : 2 * 3 ^ b = 6 * 3 ^ (b - 1) := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hb
    simp [pow_succ]; ring
  have hle : 6 * j ≤ 2 * 3 ^ b := by rw [h6]; omega
  have hpow5 : (9 : ZMod 11) ^ 5 = 1 := by decide
  have hsplit : (9 : ZMod 11) ^ b = (9 : ZMod 11) ^ (b % 5) := by
    have hmul : b = 5 * (b / 5) + b % 5 := (Nat.div_add_mod b 5).symm
    calc (9 : ZMod 11) ^ b = (9 : ZMod 11) ^ (5 * (b / 5) + b % 5) :=
            congrArg ((9 : ZMod 11) ^ ·) hmul
      _ = ((9 : ZMod 11) ^ 5) ^ (b / 5) * (9 : ZMod 11) ^ (b % 5) := by rw [pow_add, pow_mul]
      _ = (9 : ZMod 11) ^ (b % 5) := by rw [hpow5, one_pow, one_mul]
  apply not_dvd_P_of_not_isSquare (by decide) (by decide) _ hle
  rw [disc_two_mul_three_pow_zmod, hsplit]
  rcases h5 with h | h | h <;> rw [h]
  · rintro ⟨r, hr⟩; have : ∀ x : ZMod 11, x * x ≠ 4 * ((9 : ZMod 11) ^ 0 + 1) := by decide
    exact this r hr.symm
  · rintro ⟨r, hr⟩; have : ∀ x : ZMod 11, x * x ≠ 4 * ((9 : ZMod 11) ^ 1 + 1) := by decide
    exact this r hr.symm
  · rintro ⟨r, hr⟩; have : ∀ x : ZMod 11, x * x ≠ 4 * ((9 : ZMod 11) ^ 4 + 1) := by decide
    exact this r hr.symm

/-- Periodic mod-13 immunity for `n = 2 * 3^b` when `3 ∣ b` (`b ≥ 1`):
`13` never divides `P (2 * 3^b) (6 * j)` for any `j ≤ 3^(b - 1)`. -/
theorem thirteen_not_dvd_P_two_mul_three_pow_of_three_dvd {b j : ℕ} (hb : 1 ≤ b)
    (h3 : 3 ∣ b) (hj : j ≤ 3 ^ (b - 1)) : ¬ 13 ∣ P (2 * 3 ^ b) (6 * j) := by
  have h6 : 2 * 3 ^ b = 6 * 3 ^ (b - 1) := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hb
    simp [pow_succ]; ring
  have hle : 6 * j ≤ 2 * 3 ^ b := by rw [h6]; omega
  obtain ⟨t, rfl⟩ := h3
  have hpow3 : (9 : ZMod 13) ^ 3 = 1 := by decide
  apply not_dvd_P_of_not_isSquare (by decide) (by decide) _ hle
  rw [disc_two_mul_three_pow_zmod, pow_mul, hpow3, one_pow]
  rintro ⟨r, hr⟩
  have : ∀ x : ZMod 13, x * x ≠ 4 * ((1 : ZMod 13) + 1) := by decide
  exact this r hr.symm

/-- Dichotomy (Wave 3 Agent 4): for EVERY `b : ℕ`, at least one of `7` or `13` has a square
discriminant `(2 * 3^b)^2 + 4` modulo `q` (since `7` is live iff `3 ∣ b` and `13` is live
iff `3 ∤ b`). Thus `{5, 7, 11, 13}` can never be simultaneously immune on `n = 2 * 3^b`. -/
theorem seven_or_thirteen_isSquare_disc_two_mul_three_pow (b : ℕ) :
    IsSquare (((2 * 3 ^ b : ℕ) : ZMod 7) ^ 2 + 4) ∨
    IsSquare (((2 * 3 ^ b : ℕ) : ZMod 13) ^ 2 + 4) := by
  by_cases h3 : 3 ∣ b
  · left
    obtain ⟨t, rfl⟩ := h3
    rw [disc_two_mul_three_pow_zmod, pow_mul]
    have hpow : (9 : ZMod 7) ^ 3 = 1 := by decide
    rw [hpow, one_pow]
    exact ⟨1, by decide⟩
  · right
    rw [disc_two_mul_three_pow_zmod]
    have hpow3 : (9 : ZMod 13) ^ 3 = 1 := by decide
    have hsplit : (9 : ZMod 13) ^ b = (9 : ZMod 13) ^ (b % 3) := by
      have hmul : b = 3 * (b / 3) + b % 3 := (Nat.div_add_mod b 3).symm
      calc (9 : ZMod 13) ^ b = (9 : ZMod 13) ^ (3 * (b / 3) + b % 3) :=
              congrArg ((9 : ZMod 13) ^ ·) hmul
        _ = ((9 : ZMod 13) ^ 3) ^ (b / 3) * (9 : ZMod 13) ^ (b % 3) := by rw [pow_add, pow_mul]
        _ = (9 : ZMod 13) ^ (b % 3) := by rw [hpow3, one_pow, one_mul]
    rw [hsplit]
    have hm : b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases hm with hm | hm <;> rw [hm]
    · exact ⟨1, by decide⟩
    · exact ⟨4, by decide⟩

/-- Exact mod-5 survivor characterization for `n = 2 * 3^b * 5^c`, `k = 6 * j`
(`b, c ≥ 1`, `6 * j ≤ 2 * 3^b * 5^c`): `5` avoids `P n (6 * j)` iff `j % 5 ∈ {0, 2, 3}`. -/
theorem not_five_dvd_P_two_three_five_pow_iff {b c j : ℕ} (_hb : 1 ≤ b) (hc : 1 ≤ c)
    (hle : 6 * j ≤ 2 * 3 ^ b * 5 ^ c) :
    ¬ 5 ∣ P (2 * 3 ^ b * 5 ^ c) (6 * j) ↔ j % 5 = 0 ∨ j % 5 = 2 ∨ j % 5 = 3 := by
  have h5n : 5 ∣ 2 * 3 ^ b * 5 ^ c :=
    dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _
  rw [dvd_P_iff_sq_modEq_one_of_dvd h5n hle]
  have hmod : (6 * j) ^ 2 ≡ j ^ 2 [MOD 5] := by
    have : 6 * j ≡ j [MOD 5] := by
      change (6 * j) % 5 = j % 5
      omega
    exact this.pow 2
  rw [show (6 * j) ^ 2 ≡ 1 [MOD 5] ↔ j ^ 2 ≡ 1 [MOD 5] from
    ⟨fun h => hmod.symm.trans h, fun h => hmod.trans h⟩]
  have hsq : j ^ 2 ≡ 1 [MOD 5] ↔ (j % 5) ^ 2 % 5 = 1 := by
    change j ^ 2 % 5 = 1 % 5 ↔ (j % 5) ^ 2 % 5 = 1
    rw [Nat.pow_mod]
  rw [hsq]
  have hr : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
  rcases hr with r | r | r | r | r <;> simp [r]

end ProofGen.A109905
