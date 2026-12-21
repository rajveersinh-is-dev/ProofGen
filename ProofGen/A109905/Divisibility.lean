module

public import ProofGen.A109905.BasicLemmas
public import Mathlib.Data.ZMod.Basic

/-!
# OEIS A109905 — Divisibility and Modular Reduction Theorems

General structural divisibility reductions for `P_n(k) = k(n - k) + 1`:
- Parity reduction (`2 ∣ n`, `k` odd ⇒ `2 ∣ P_n(k)`, composite for `n ≥ 4`)
- Mod-3 reduction (`3 ∣ n`, `3 ∤ k` ⇒ `3 ∣ P_n(k)`, composite for `n ≥ 6`)
- Combined `6 ∣ n` reduction (any prime candidate `P_{6m}(k)` forces `6 ∣ k`)
- Reduced polynomial identity: `P (6 * m) (6 * j) = 36 * j * (m - j) + 1`
- General prime-modulus reduction: `p.Prime`, `p ∣ n`, `k^2 ≡ 1 [MOD p]` ⇒ `p ∣ P_n(k)`,
  and composite whenever `p < n`
- Odd-prime quadratic-residue characterization in `ZMod p`:
  `p ∣ P_n(k) ↔ ((n : ZMod p) - 2 * k)^2 = (n : ZMod p)^2 + 4`
- Quadratic non-residue immunity: if `n^2 + 4` is not a square mod odd prime `p`,
  then `p ∤ P_n(k)` for all `k ≤ n`.
-/

@[expose] public section

namespace ProofGen.A109905

/-- Parity reduction: if `n` is even and `k` is odd (with `k ≤ n`), then `2 ∣ P n k`. -/
theorem two_dvd_P_of_even_odd {n k : ℕ} (hn : Even n) (hk : Odd k) (hle : k ≤ n) :
    2 ∣ P n k := by
  unfold P
  rcases hn with ⟨m, rfl⟩
  rcases hk with ⟨j, rfl⟩
  have hz : (((2 * j + 1) * (m + m - (2 * j + 1)) + 1 : ℕ) : ℤ) =
      2 * ((2 * j + 1) * ((m : ℤ) - (j : ℤ) - 1) + ((j : ℤ) + 1)) := by
    push_cast [hle]
    ring
  have hd : (2 : ℤ) ∣ (((2 * j + 1) * (m + m - (2 * j + 1)) + 1 : ℕ) : ℤ) := ⟨_, hz⟩
  exact_mod_cast hd

/-- Parity compositeness: if `n ≥ 4` is even and `k` is odd in `[1, n / 2]`,
`P n k` is not prime. -/
theorem not_prime_P_of_even_odd {n k : ℕ} (hn4 : 4 ≤ n) (hn : Even n)
    (hk : Odd k) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) : ¬ (P n k).Prime := by
  have hlt : 2 < P n k := lt_of_lt_of_le (by omega) (n_le_P hk1 hk2)
  exact not_prime_of_dvd_of_lt (by decide) hlt (two_dvd_P_of_even_odd hn hk (by omega))

/-- Divisibility by 3: if `3 ∣ n` and `¬ 3 ∣ k` (with `k ≤ n`), then `3 ∣ P n k`. -/
theorem three_dvd_P_of_three_dvd_not_dvd {n k : ℕ} (hn : 3 ∣ n) (hk : ¬ 3 ∣ k) (hle : k ≤ n) :
    3 ∣ P n k := by
  unfold P
  rcases hn with ⟨m, rfl⟩
  have hr : k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hr with hr | hr
  · have hq : k * (3 * m - k) % 3 = 2 := by
      rw [Nat.mul_mod, hr, show (3 * m - k) % 3 = 2 by omega]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · have hq : k * (3 * m - k) % 3 = 2 := by
      rw [Nat.mul_mod, hr, show (3 * m - k) % 3 = 1 by omega]
    exact Nat.dvd_of_mod_eq_zero (by omega)

/-- Mod-3 compositeness: if `3 ∣ n`, `n ≥ 6`, `3 ∤ k`, `k ∈ [1, n / 2]`, `P n k` is not prime. -/
theorem not_prime_P_of_three_dvd_not_dvd {n k : ℕ} (hn6 : 6 ≤ n) (hn : 3 ∣ n)
    (hk : ¬ 3 ∣ k) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) : ¬ (P n k).Prime := by
  have hlt : 3 < P n k := lt_of_lt_of_le (by omega) (n_le_P hk1 hk2)
  exact not_prime_of_dvd_of_lt (by decide) hlt (three_dvd_P_of_three_dvd_not_dvd hn hk (by omega))

/--
Combined `6 ∣ n` reduction: for `n ≥ 6` divisible by `6`, any `k ∈ [1, n / 2]` yielding
a prime `P n k` must satisfy `6 ∣ k`.
-/
theorem six_dvd_of_prime_candidate {n k : ℕ} (hn6 : 6 ≤ n) (h6 : 6 ∣ n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) (hp : (P n k).Prime) : 6 ∣ k := by
  have heven : Even n := by
    rcases h6 with ⟨m, rfl⟩; exact ⟨3 * m, by ring⟩
  have h3n : 3 ∣ n := dvd_trans (by decide : 3 ∣ 6) h6
  have h2k : 2 ∣ k := by
    by_contra h
    have hodd : Odd k := Nat.odd_iff.mpr (by omega)
    exact not_prime_P_of_even_odd (by omega) heven hodd hk1 hk2 hp
  have h3k : 3 ∣ k := by
    by_contra h
    exact not_prime_P_of_three_dvd_not_dvd hn6 h3n h hk1 hk2 hp
  exact (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2k h3k)

/-- Reduced polynomial for `n = 6 * m`, `k = 6 * j`: `P (6 * m) (6 * j) = 36 * j * (m - j) + 1`. -/
theorem P_six_mul_eq (m j : ℕ) : P (6 * m) (6 * j) = 36 * j * (m - j) + 1 := by
  unfold P
  have : 6 * m - 6 * j = 6 * (m - j) := (Nat.mul_sub_left_distrib 6 m j).symm
  rw [this]
  ring

/-- Exact zero characterization for multiples of `6`:
`a (6 * m) = 0` iff no `36j(m-j)+1` is prime. -/
theorem a_six_mul_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) :
    a (6 * m) = 0 ↔ ∀ j ∈ Finset.Icc 1 (m / 2), ¬ (36 * j * (m - j) + 1).Prime := by
  rw [a_eq_zero_iff]
  constructor
  · intro h j hj
    rw [Finset.mem_Icc] at hj
    have hk : 6 * j ∈ Finset.Icc 1 ((6 * m) / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have := h (6 * j) hk
    rwa [P_six_mul_eq] at this
  · intro h k hk hp
    rw [Finset.mem_Icc] at hk
    have h6k : 6 ∣ k := six_dvd_of_prime_candidate (by omega) ⟨m, rfl⟩ hk.1 hk.2 hp
    rcases h6k with ⟨j, rfl⟩
    rw [P_six_mul_eq] at hp
    exact h j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hp

/-- Centered identity for `n = 6 * m`, `k = 6 * j` in `ℤ`:
`P (6m) (6j) = 9m^2 + 1 - 9(m - 2j)^2`. -/
theorem P_six_mul_centered_int {m j : ℕ} (hjm : j ≤ m) :
    (P (6 * m) (6 * j) : ℤ) = 9 * (m : ℤ) ^ 2 + 1 - 9 * ((m : ℤ) - 2 * (j : ℤ)) ^ 2 := by
  rw [P_six_mul_eq]
  push_cast [hjm]
  ring

/--
General prime-modulus congruence: for any `p` dividing `n`, `P n k ≡ 1 - k^2 (mod p)`,
so whenever `k ^ 2 ≡ 1 [MOD p]` we obtain `p ∣ P n k`.
-/
theorem dvd_P_of_dvd_n_of_sq_modEq_one {p n k : ℕ} (hpn : p ∣ n)
    (hk : k ^ 2 ≡ 1 [MOD p]) (hle : k ≤ n) : p ∣ P n k := by
  have hzmod : ((P n k : ℕ) : ZMod p) = 0 := by
    unfold P
    push_cast [hle]
    have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
    have hk1 : (k : ZMod p) ^ 2 = 1 := by
      have := (ZMod.natCast_eq_natCast_iff (k ^ 2) 1 p).mpr hk
      simpa using this
    rw [hn0, ← hk1]
    ring
  exact (ZMod.natCast_eq_zero_iff (P n k) p).mp hzmod

/--
General prime-modulus compositeness criterion: if `p` is prime, `p ∣ n`, `p < n`,
`k ∈ [1, n / 2]`, and `k ^ 2 ≡ 1 [MOD p]`, then `P n k` is composite.
-/
theorem not_prime_P_of_dvd_n_of_sq_modEq_one {p n k : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) (hpltn : p < n) (hk : k ^ 2 ≡ 1 [MOD p])
    (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) : ¬ (P n k).Prime := by
  have hlt : p < P n k := lt_of_lt_of_le hpltn (n_le_P hk1 hk2)
  exact not_prime_of_dvd_of_lt hp.one_lt hlt (dvd_P_of_dvd_n_of_sq_modEq_one hpn hk (by omega))

/--
Exact divisibility characterization for any odd prime `p`:
`p ∣ P_n(k) ↔ (n - 2k)^2 = n^2 + 4` in `ZMod p`.
-/
theorem dvd_P_iff_zmod_sq {p n k : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hle : k ≤ n) :
    p ∣ P n k ↔ ((n : ZMod p) - 2 * (k : ZMod p)) ^ 2 = (n : ZMod p) ^ 2 + 4 := by
  have h4ne : (4 : ZMod p) ≠ 0 := by
    intro h4
    have hd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h4)
    have hle4 : p ≤ 4 := Nat.le_of_dvd (by decide) hd
    have hge2 : 2 ≤ p := hp.two_le
    interval_cases p
    · exact hodd rfl
    · norm_num at hd
    · exact absurd hp (by decide)
  have hident : (4 : ZMod p) * ((P n k : ℕ) : ZMod p) =
      (n : ZMod p) ^ 2 + 4 - ((n : ZMod p) - 2 * (k : ZMod p)) ^ 2 := by
    have hz := congrArg (fun t : ℤ => (t : ZMod p)) (four_mul_P_int hle)
    simpa using hz
  constructor
  · intro hd
    have h0 : ((P n k : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (P n k) p).mpr hd
    rw [h0, mul_zero] at hident
    exact (sub_eq_zero.mp hident.symm).symm
  · intro hsq
    rw [hsq, sub_self] at hident
    have h4mul : ((4 * P n k : ℕ) : ZMod p) = 0 := by simpa using hident
    have hd4mul : p ∣ 4 * P n k := (ZMod.natCast_eq_zero_iff (4 * P n k) p).mp h4mul
    rcases hp.dvd_mul.mp hd4mul with hd4 | hdP
    · exact absurd ((ZMod.natCast_eq_zero_iff 4 p).mpr hd4) (by simpa using h4ne)
    · exact hdP

/--
Quadratic non-residue immunity: if `n^2 + 4` is not a square in `ZMod p` for an odd prime `p`,
then `p` never divides `P_n(k)` for any `k ≤ n`.
-/
theorem not_dvd_P_of_not_isSquare {p n k : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hnsq : ¬ IsSquare ((n : ZMod p) ^ 2 + 4)) (hle : k ≤ n) : ¬ p ∣ P n k := by
  intro hd
  rw [dvd_P_iff_zmod_sq hp hodd hle] at hd
  exact hnsq ⟨(n : ZMod p) - 2 * (k : ZMod p), by rw [← sq, hd]⟩

/-- Shift identity in `ℕ`: for `k₁ ≤ k₂` and `k₁ + k₂ ≤ n`,
`P n k₂ = P n k₁ + (k₂ - k₁) * (n - k₁ - k₂)`. -/
theorem P_add_mul_sub_eq {n k₁ k₂ : ℕ} (hk12 : k₁ ≤ k₂) (hsum : k₁ + k₂ ≤ n) :
    P n k₂ = P n k₁ + (k₂ - k₁) * (n - k₁ - k₂) := by
  have e1 : n - k₁ + k₁ = n := Nat.sub_add_cancel (by omega)
  have e2 : n - k₂ + k₂ = n := Nat.sub_add_cancel (by omega)
  have e3 : n - k₁ - k₂ + k₁ + k₂ = n := by omega
  have e4 : k₂ - k₁ + k₁ = k₂ := Nat.sub_add_cancel hk12
  unfold P
  nlinarith [e1, e2, e3, e4]

/-- If a prime `p` divides both `P n k₁` and `P n k₂` with `1 ≤ k₁ < k₂ ≤ n / 2`,
then `p ∣ k₂ - k₁` or `p ∣ n - k₁ - k₂`. -/
theorem dvd_sub_or_add_of_dvd_two_P {p n k₁ k₂ : ℕ} (hp : p.Prime)
    (_h1 : 1 ≤ k₁) (h12 : k₁ < k₂) (h2 : k₂ ≤ n / 2)
    (hd1 : p ∣ P n k₁) (hd2 : p ∣ P n k₂) :
    p ∣ (k₂ - k₁) ∨ p ∣ (n - k₁ - k₂) := by
  have hsum : k₁ + k₂ ≤ n := by omega
  have hid := P_add_mul_sub_eq h12.le hsum
  have hdvd : p ∣ (k₂ - k₁) * (n - k₁ - k₂) := by
    have h := Nat.dvd_sub hd2 hd1
    rwa [hid, Nat.add_sub_cancel_left] at h
  exact hp.dvd_mul.mp hdvd

/-- Pairwise coprimality for `p ≥ n`: no prime `p ≥ n` divides two distinct candidates
`P n k₁, P n k₂` with `1 ≤ k₁ < k₂ ≤ n / 2`. -/
theorem not_dvd_two_P_of_ge_n {p n k₁ k₂ : ℕ} (hp : p.Prime)
    (h1 : 1 ≤ k₁) (h12 : k₁ < k₂) (h2 : k₂ ≤ n / 2) (hpn : n ≤ p) :
    ¬ (p ∣ P n k₁ ∧ p ∣ P n k₂) := by
  rintro ⟨hd1, hd2⟩
  rcases dvd_sub_or_add_of_dvd_two_P hp h1 h12 h2 hd1 hd2 with hA | hB
  · exact absurd hA (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  · exact absurd hB (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

/-- Multiplicity rigidity for primes `p > n / 2`: if `p` divides both `P n k₁` and `P n k₂`
with `1 ≤ k₁ < k₂ ≤ n / 2`, then necessarily `k₁ + k₂ = n - p`. -/
theorem add_eq_sub_of_dvd_two_P_of_gt_half {p n k₁ k₂ : ℕ} (hp : p.Prime)
    (h1 : 1 ≤ k₁) (h12 : k₁ < k₂) (h2 : k₂ ≤ n / 2) (hgt : n / 2 < p)
    (hd1 : p ∣ P n k₁) (hd2 : p ∣ P n k₂) :
    k₁ + k₂ = n - p := by
  rcases dvd_sub_or_add_of_dvd_two_P hp h1 h12 h2 hd1 hd2 with hA | hB
  · exact absurd hA (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  · obtain ⟨t, ht⟩ := hB
    have hpos : 0 < n - k₁ - k₂ := by omega
    have hlt : n - k₁ - k₂ < 2 * p := by omega
    have ht1 : t = 1 := by nlinarith
    rw [ht1, mul_one] at ht
    omega

/-- At most 2 candidates in `[1, n / 2]` are divisible by any prime `p > n / 2`. -/
theorem card_dvd_P_le_two_of_gt_half {p n : ℕ} (hp : p.Prime) (hgt : n / 2 < p) :
    ((Finset.Icc 1 (n / 2)).filter (fun k => p ∣ P n k)).card ≤ 2 := by
  by_contra h
  push Not at h
  set S := (Finset.Icc 1 (n / 2)).filter (fun k => p ∣ P n k)
  obtain ⟨k₁, hk₁, k₂, hk₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hS2 : 0 < (S.erase k₁ |>.erase k₂).card := by
    have c1 : (S.erase k₁).card = S.card - 1 := Finset.card_erase_of_mem hk₁
    have hk2' : k₂ ∈ S.erase k₁ := Finset.mem_erase.mpr ⟨hne12.symm, hk₂⟩
    have c2 : ((S.erase k₁).erase k₂).card = (S.erase k₁).card - 1 := Finset.card_erase_of_mem hk2'
    omega
  obtain ⟨k₃, hk₃⟩ := Finset.card_pos.mp hS2
  have hne32 : k₃ ≠ k₂ := (Finset.mem_erase.mp hk₃).1
  have hk₃' : k₃ ∈ S.erase k₁ := (Finset.mem_erase.mp hk₃).2
  have hne31 : k₃ ≠ k₁ := (Finset.mem_erase.mp hk₃').1
  have hk₃S : k₃ ∈ S := (Finset.mem_erase.mp hk₃').2
  have mem : ∀ x ∈ S, 1 ≤ x ∧ x ≤ n / 2 ∧ p ∣ P n x := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  have ⟨h1a, h1b, h1c⟩ := mem k₁ hk₁
  have ⟨h2a, h2b, h2c⟩ := mem k₂ hk₂
  have ⟨h3a, h3b, h3c⟩ := mem k₃ hk₃S
  have pair : ∀ a b, 1 ≤ a → a < b → b ≤ n / 2 → p ∣ P n a → p ∣ P n b → a + b = n - p :=
    fun a b ha hab hb da db => add_eq_sub_of_dvd_two_P_of_gt_half hp ha hab hb hgt da db
  have sym : ∀ a b, 1 ≤ a → a ≤ n / 2 → 1 ≤ b → b ≤ n / 2 → a ≠ b →
      p ∣ P n a → p ∣ P n b → a + b = n - p := by
    intro a b ha1 ha2 hb1 hb2 hne da db
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact pair a b ha1 hlt hb2 da db
    · rw [add_comm]; exact pair b a hb1 hlt ha2 db da
  have e12 := sym k₁ k₂ h1a h1b h2a h2b hne12 h1c h2c
  have e13 := sym k₁ k₃ h1a h1b h3a h3b hne31.symm h1c h3c
  omega

/-- Exact prime-divisor survival characterization for `p ∣ n` (Wave 6):
for any prime `p ∣ n` and `k ≤ n`, `p ∤ P n k` iff `k` is even (for `p = 2`)
or `k % p ≠ 1 ∧ k % p ≠ p - 1` (for odd `p`). -/
theorem not_dvd_P_iff_survivor_of_prime_dvd {p n k : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hkn : k ≤ n) :
    ¬ p ∣ P n k ↔ (if p = 2 then Even k else k % p ≠ 1 ∧ k % p ≠ p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hzmod_mul : ∀ a b : ZMod p, a * b = 0 ↔ a = 0 ∨ b = 0 := by
    intro a b
    constructor
    · intro hab
      have hcast : ((a.val * b.val : ℕ) : ZMod p) = 0 := by
        push_cast
        simpa [ZMod.natCast_zmod_val] using hab
      have hd : p ∣ a.val * b.val := (ZMod.natCast_eq_zero_iff _ p).mp hcast
      rcases hp.dvd_mul.mp hd with ha | hb
      · left
        have := (ZMod.natCast_eq_zero_iff a.val p).mpr ha
        simpa [ZMod.natCast_zmod_val] using this
      · right
        have := (ZMod.natCast_eq_zero_iff b.val p).mpr hb
        simpa [ZMod.natCast_zmod_val] using this
    · rintro (rfl | rfl) <;> simp
  have hcast : ((P n k : ℕ) : ZMod p) = 1 - (k : ZMod p) ^ 2 := by
    unfold P
    push_cast [hkn]
    have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
    rw [hn0]
    ring
  rw [← ZMod.natCast_eq_zero_iff, hcast]
  split_ifs with hp2
  · subst hp2
    have hiff : ¬ ((1 : ZMod 2) - (k : ZMod 2) ^ 2 = 0) ↔ (k : ZMod 2) = 0 := by
      have hk : (k : ZMod 2) = 0 ∨ (k : ZMod 2) = 1 := by
        have := ZMod.val_lt (k : ZMod 2)
        have hval := (ZMod.natCast_zmod_val (k : ZMod 2)).symm
        match h : (k : ZMod 2).val with
        | 0 => left; rw [hval, h]; rfl
        | 1 => right; rw [hval, h]; rfl
        | m + 2 => omega
      rcases hk with h | h <;> simp [h]
    rw [hiff, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
  · have hfac : (1 : ZMod p) - (k : ZMod p) ^ 2 = (1 - (k : ZMod p)) * (1 + (k : ZMod p)) := by
      ring
    rw [hfac, hzmod_mul, not_or]
    have h1 : ¬ ((1 : ZMod p) - (k : ZMod p) = 0) ↔ k % p ≠ 1 := by
      rw [sub_eq_zero, eq_comm]
      have hne : ((1 : ℕ) : ZMod p) = (1 : ZMod p) := by simp
      rw [← hne, ZMod.natCast_eq_natCast_iff]
      simp [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt]
    have h2 : ¬ ((1 : ZMod p) + (k : ZMod p) = 0) ↔ k % p ≠ p - 1 := by
      have hsum : (1 : ZMod p) + (k : ZMod p) = 0 ↔ (k : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
        have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
          have h := Nat.sub_add_cancel hp.one_le
          have h0 : ((p - 1 + 1 : ℕ) : ZMod p) = 0 := by rw [h]; simp
          push_cast at h0
          exact eq_neg_of_add_eq_zero_left h0
        rw [hp1, add_comm]
        exact add_eq_zero_iff_eq_neg
      rw [hsum, ZMod.natCast_eq_natCast_iff]
      have hlt : p - 1 < p := Nat.sub_lt hp.pos Nat.one_pos
      simp [Nat.ModEq, Nat.mod_eq_of_lt hlt]
    exact and_congr h1 h2

open Classical in
/-- Unified exact survivor-set symmetry for all `n ≥ 2` (Wave 6 Agent 4 corrected formula):
`2 * |S(n)| + 1 = N_n + (if 4 ∣ n then 1 else 0)`.
Notice `n = 12` gives `N_12 = 2`, `4 ∣ 12`, `|S(12)| = 1` (`S(12) = {6}`). -/
theorem surv_half_card_eq {n : ℕ} (hn : 2 ≤ n) :
    2 * ((Finset.Icc 1 (n / 2)).filter fun k =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k).card + 1 =
      ((Finset.range n).filter fun k =>
        ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k).card +
        if 4 ∣ n then 1 else 0 := by
  set pred : ℕ → Prop := fun k => ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k
  set S_half := (Finset.Icc 1 (n / 2)).filter pred
  set S_hi := (Finset.Icc (n / 2 + 1) (n - 1)).filter pred
  set S_all := (Finset.range n).filter pred
  have h0 : pred 0 := by
    intro p _ hp _ hd
    unfold P at hd
    simp only [zero_mul, zero_add, Nat.dvd_one] at hd
    exact hp.ne_one hd
  have hpart : S_all = insert 0 (S_half ∪ S_hi) := by
    ext k
    simp only [S_all, S_half, S_hi, Finset.mem_filter, Finset.mem_range,
      Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    constructor
    · rintro ⟨hk, hpk⟩
      by_cases hz : k = 0
      · exact Or.inl hz
      · right
        by_cases hle : k ≤ n / 2
        · exact Or.inl ⟨⟨by omega, hle⟩, hpk⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, hpk⟩
    · rintro (rfl | ⟨⟨_, hk⟩, hpk⟩ | ⟨⟨_, hk⟩, hpk⟩)
      · exact ⟨by omega, h0⟩
      · exact ⟨by omega, hpk⟩
      · exact ⟨by omega, hpk⟩
  have h0_not : (0 : ℕ) ∉ S_half ∪ S_hi := by simp [S_half, S_hi]
  have hdisj : Disjoint S_half S_hi := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [S_half, S_hi, Finset.mem_filter, Finset.mem_Icc] at h1 h2
    omega
  have hAll_card : S_all.card = 1 + S_half.card + S_hi.card := by
    rw [hpart, Finset.card_insert_of_notMem h0_not, Finset.card_union_of_disjoint hdisj]
    omega
  have hSh : ((Finset.Icc 1 (n / 2)).filter fun k =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k) = S_half := by
    ext k; simp [S_half, pred]
  have hSa : ((Finset.range n).filter fun k =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k) = S_all := by
    ext k; simp [S_all, pred]
  rw [hSh, hSa]
  by_cases hev : Even n
  · obtain ⟨m, hm⟩ := hev
    have hndiv : n = 2 * m := by omega
    have hmid_mem : pred m ↔ 4 ∣ n := by
      constructor
      · intro hpm
        have h2 : ¬ 2 ∣ P n m :=
          hpm 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) Nat.prime_two (by omega)
        have hevm : Even m := by
          have := (not_dvd_P_iff_survivor_of_prime_dvd Nat.prime_two (by omega) (by omega)).mp h2
          simpa using this
        obtain ⟨t, ht⟩ := hevm
        omega
      · intro h4 p _ hp hpn
        rw [not_dvd_P_iff_survivor_of_prime_dvd hp hpn (by omega)]
        split_ifs with hp2
        · obtain ⟨t, ht⟩ := h4
          exact ⟨t, by omega⟩
        · have hcop : Nat.Coprime p 2 :=
            (Nat.coprime_primes hp Nat.prime_two).mpr hp2
          have hpm : p ∣ m := hcop.dvd_of_dvd_mul_left (by rwa [← hndiv])
          have hmod0 : m % p = 0 := Nat.mod_eq_zero_of_dvd hpm
          have hp3 : 3 ≤ p := by have := hp.two_le; omega
          omega
    have hS_no_mid : S_hi.card = (S_half.erase m).card := by
      refine Finset.card_bij (fun k _ => n - k) ?_ ?_ ?_
      · intro k hk
        simp only [S_hi, Finset.mem_erase, S_half, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        refine ⟨by omega, ⟨by omega, by omega⟩, ?_⟩
        intro p hpm hp hpn
        have hsym : P n (n - k) = P n k := P_symm (by omega)
        rw [hsym]
        exact hk.2 p hpm hp hpn
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [S_hi, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro k hk
        simp only [S_half, S_hi, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        refine ⟨n - k, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        intro p hpm hp hpn
        have hsym : P n (n - k) = P n k := P_symm (by omega)
        rw [hsym]
        exact hk.2.2 p hpm hp hpn
    by_cases h4 : 4 ∣ n
    · have hm_in : m ∈ S_half := by
        simp only [S_half, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hmid_mem.mpr h4⟩
      have herase := Finset.card_erase_of_mem hm_in
      rw [ite_eq_left h4, hAll_card, hS_no_mid, herase]
      have hpos : 1 ≤ S_half.card := Finset.card_pos.mpr ⟨m, hm_in⟩
      omega
    · have hm_out : m ∉ S_half := by
        simp only [S_half, Finset.mem_filter, Finset.mem_Icc]
        intro h; exact h4 (hmid_mem.mp h.2)
      rw [ite_eq_right h4, hAll_card, hS_no_mid, Finset.erase_eq_of_notMem hm_out]
      omega
  · have hnot4 : ¬ 4 ∣ n := fun h4 => hev (even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4))
    have hcard_hi : S_hi.card = S_half.card := by
      refine Finset.card_bij (fun k _ => n - k) ?_ ?_ ?_
      · intro k hk
        simp only [S_hi, S_half, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        intro p hpm hp hpn
        have hsym : P n (n - k) = P n k := P_symm (by omega)
        rw [hsym]
        exact hk.2 p hpm hp hpn
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [S_hi, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro k hk
        simp only [S_half, S_hi, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        have hne_half : 2 * k ≠ n := fun h => hev ⟨k, by omega⟩
        refine ⟨n - k, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        intro p hpm hp hpn
        have hsym : P n (n - k) = P n k := P_symm (by omega)
        rw [hsym]
        exact hk.2 p hpm hp hpn
    rw [ite_eq_right hnot4, hAll_card, hcard_hi]
    omega

/-- Negative-reciprocal coupling (Wave 7): if `q ∣ P n k` with `k ≤ n`, then
`k` and `n - k` are negative reciprocals in `ZMod q`. -/
theorem neg_recip_of_dvd_P {q n k : ℕ} (_hk : k ≤ n) (hq : q ∣ P n k) :
    (k : ZMod q) * ((n - k : ℕ) : ZMod q) = -1 := by
  have h0 : ((P n k : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq
  unfold P at h0
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- Exact small-`n` survivor classification (Wave 7):
the survivor set `S(n)` is empty for `n ∈ {1, 2, 3, 6}` and nonempty for `n ∈ {4, 5, 12}`. -/
theorem surv_zero_small :
    ((Finset.Icc 1 (1 / 2)).filter fun k =>
      ∀ p ∈ Finset.Icc 1 1, p.Prime → p ∣ 1 → ¬ p ∣ P 1 k) = ∅ ∧
    ((Finset.Icc 1 (2 / 2)).filter fun k =>
      ∀ p ∈ Finset.Icc 1 2, p.Prime → p ∣ 2 → ¬ p ∣ P 2 k) = ∅ ∧
    ((Finset.Icc 1 (3 / 2)).filter fun k =>
      ∀ p ∈ Finset.Icc 1 3, p.Prime → p ∣ 3 → ¬ p ∣ P 3 k) = ∅ ∧
    ((Finset.Icc 1 (6 / 2)).filter fun k =>
      ∀ p ∈ Finset.Icc 1 6, p.Prime → p ∣ 6 → ¬ p ∣ P 6 k) = ∅ ∧
    ((Finset.Icc 1 (4 / 2)).filter fun k =>
      ∀ p ∈ Finset.Icc 1 4, p.Prime → p ∣ 4 → ¬ p ∣ P 4 k).Nonempty ∧
    ((Finset.Icc 1 (5 / 2)).filter fun k =>
      ∀ p ∈ Finset.Icc 1 5, p.Prime → p ∣ 5 → ¬ p ∣ P 5 k).Nonempty ∧
    ((Finset.Icc 1 (12 / 2)).filter fun k =>
      ∀ p ∈ Finset.Icc 1 12, p.Prime → p ∣ 12 → ¬ p ∣ P 12 k).Nonempty := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨6, by decide⟩

open Classical in
/-- Nonemptiness of the survivor set `S(n)` whenever `4 ∣ n` and `n ≥ 4` (Wave 8):
immediate from `surv_half_card_eq` because `0` always survives in `[0, n - 1]`. -/
theorem surv_nonempty_of_four_dvd {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) :
    ((Finset.Icc 1 (n / 2)).filter fun k =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k).Nonempty := by
  have hsym := surv_half_card_eq (by omega : 2 ≤ n)
  rw [ite_eq_left h4] at hsym
  have hpos_all : 1 ≤ ((Finset.range n).filter fun k =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k).card := by
    refine Finset.card_pos.mpr ⟨0, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, fun p _ hp _ hd => ?_⟩
    unfold P at hd
    rw [zero_mul, zero_add] at hd
    exact hp.ne_one (Nat.dvd_one.mp hd)
  exact Finset.card_pos.mp (by omega)

/-- For `n = 6 * m`, `1 ≤ j ≤ m / 2`, we have `4 * P (6 * m) (6 * j) ≤ 36 * m ^ 2 + 4` (Wave 8). -/
theorem P_six_mul_four_mul_le {m j : ℕ} (hj2 : j ≤ m / 2) :
    4 * P (6 * m) (6 * j) ≤ 36 * m ^ 2 + 4 := by
  have h := four_mul_P_le (n := 6 * m) (k := 6 * j) (by omega)
  nlinarith

/-- Even-`N` reduction identity into `g₂` (Wave 8):
for `k ≤ m`, `P (2 * m) (m - k) = m ^ 2 + 1 - k ^ 2`. -/
theorem even_n_g2_eq {m k : ℕ} (hk : k ≤ m) :
    P (2 * m) (m - k) = m ^ 2 + 1 - k ^ 2 := by
  unfold P
  have hsub : 2 * m - (m - k) = m + k := by omega
  rw [hsub]
  have hk2 : k ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hk 2
  have hmul : (m - k) * (m + k) = m ^ 2 - k ^ 2 := by
    zify [hk, hk2]
    ring
  rw [hmul]
  omega

open Classical in
/-- For any prime `n ≥ 5`, `k = 2` survives all prime divisors of `n` (Wave 9):
`P n 2 = 2 * n - 3`, which is not divisible by `n`, so `S(n)` is nonempty. -/
theorem surv_nonempty_of_prime_ge_five {n : ℕ} (hn : n.Prime) (h5 : 5 ≤ n) :
    ((Finset.Icc 1 (n / 2)).filter fun k =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k).Nonempty := by
  refine ⟨2, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by norm_num, by omega⟩, ?_⟩
  intro p _ hpp hpn
  have hpe : p = n := (Nat.prime_dvd_prime_iff_eq hpp hn).mp hpn
  rw [hpe]
  have hP2 : P n 2 = 2 * n - 3 := by unfold P; omega
  rw [hP2]
  intro hd
  have h1 : n ∣ 2 * n := ⟨2, by ring⟩
  have h3 : n ∣ 3 := by
    have hsub := Nat.dvd_sub h1 hd
    have heq : 2 * n - (2 * n - 3) = 3 := by omega
    rwa [heq] at hsub
  have := Nat.le_of_dvd (by decide) h3
  omega

open Classical in
/-- For `n ≥ 2` with `¬ 4 ∣ n`, if at least `3` residues in `[0, n - 1]` survive all prime
divisors of `n`, then `S(n)` is nonempty (Wave 9, immediate from `surv_half_card_eq`). -/
theorem surv_two_mod_four_nonempty_of_card_ge_three {n : ℕ} (hn : 2 ≤ n) (h4 : ¬ 4 ∣ n)
    (hcard : 3 ≤ ((Finset.range n).filter fun k =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k).card) :
    ((Finset.Icc 1 (n / 2)).filter fun k =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k).Nonempty := by
  have hsym := surv_half_card_eq hn
  rw [ite_eq_right h4] at hsym
  exact Finset.card_pos.mp (by omega)

end ProofGen.A109905
