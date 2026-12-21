module

public import ProofGen.A109905.Statement
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

/-!
# OEIS A109905 — Basic Characterizations, Identities, and Known Values

Proves:
- Exact zero characterization: `a n = 0 ↔ ∀ k ∈ Finset.Icc 1 (n / 2), ¬ (P n k).Prime`
- Exact positive characterization: `0 < a n ↔ ∃ k ∈ Finset.Icc 1 (n / 2), (P n k).Prime`
- Lower and upper bounds on `P n k` over `1 ≤ k ≤ n / 2`
- Centered-variable identity: `4 * P n k + (n - 2 * k) ^ 2 = n ^ 2 + 4`
- Strict monotonicity of `P n k` on `[1, n / 2]`
- Explicit kernel-verified evaluations: `a 1 = 0`, `a 2 = 2`, `a 3 = 3`, `a 4 = 5`,
  `a 5 = 7`, `a 6 = 0`, `a 30 = 0`, `a 54 = 0`
- Elementary prime-forcing corollaries: `n.Prime → 0 < a n` and `n ≥ 2 → a n = 0 → ¬ n.Prime`
-/

@[expose] public section

namespace ProofGen.A109905

/-- Rewriting `a n` in terms of `P n`. -/
theorem a_eq_sup_P (n : ℕ) :
    a n = (((Finset.Icc 1 (n / 2)).image (P n)).filter Nat.Prime).sup id := by
  rfl

/-- Exact characterization of `a n = 0`: no value `P_n(k)` for `1 ≤ k ≤ ⌊n/2⌋` is prime. -/
theorem a_eq_zero_iff (n : ℕ) :
    a n = 0 ↔ ∀ k ∈ Finset.Icc 1 (n / 2), ¬ (P n k).Prime := by
  unfold a P
  constructor
  · intro h k hk hp
    have hmem : k * (n - k) + 1 ∈
        ((Finset.Icc 1 (n / 2)).image (fun k => k * (n - k) + 1)).filter Nat.Prime := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_image_of_mem _ hk, hp⟩
    have hle : k * (n - k) + 1 ≤
        (((Finset.Icc 1 (n / 2)).image (fun k => k * (n - k) + 1)).filter Nat.Prime).sup id :=
      Finset.le_sup (f := id) hmem
    rw [h] at hle
    exact (Nat.not_lt_zero _ (hp.pos.trans_le hle))
  · intro h
    have hempty :
        ((Finset.Icc 1 (n / 2)).image (fun k => k * (n - k) + 1)).filter Nat.Prime = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      rw [Finset.mem_filter, Finset.mem_image] at hm
      rcases hm with ⟨⟨k, hk, rfl⟩, hp⟩
      exact h k hk hp
    simp [hempty]

/-- Exact characterization of `0 < a n`: some `P_n(k)` for `1 ≤ k ≤ ⌊n/2⌋` is prime. -/
theorem a_pos_iff (n : ℕ) :
    0 < a n ↔ ∃ k ∈ Finset.Icc 1 (n / 2), (P n k).Prime := by
  rw [Nat.pos_iff_ne_zero, not_iff_comm, not_exists]
  simpa [not_and, not_not] using (a_eq_zero_iff n).symm

/-- Helper: if `1 < d`, `d < m`, and `d ∣ m`, then `m` is not prime. -/
theorem not_prime_of_dvd_of_lt {d m : ℕ} (hd1 : 1 < d) (hdm : d < m) (hdvd : d ∣ m) :
    ¬ m.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

/-- Value at `k = 1`: `P n 1 = n` for all `n ≥ 1`. -/
theorem P_one_eq {n : ℕ} (hn : 1 ≤ n) : P n 1 = n := by
  unfold P
  omega

/-- Value at `k = 2`: `P n 2 = 2 * n - 3` for all `n ≥ 2`. -/
theorem P_two_eq {n : ℕ} (hn : 2 ≤ n) : P n 2 = 2 * n - 3 := by
  unfold P
  omega

/-- Symmetry identity: `P n (n - k) = P n k` for `k ≤ n`. -/
theorem P_symm {n k : ℕ} (hk : k ≤ n) : P n (n - k) = P n k := by
  unfold P
  rw [Nat.sub_sub_self hk, Nat.mul_comm]

/-- Centered-variable identity in `ℕ`: `4 * P n k + (n - 2 * k) ^ 2 = n ^ 2 + 4` for `2 * k ≤ n`. -/
theorem four_mul_P_add_sq {n k : ℕ} (hk : 2 * k ≤ n) :
    4 * P n k + (n - 2 * k) ^ 2 = n ^ 2 + 4 := by
  unfold P
  zify [show k ≤ n by omega, hk]
  ring

/-- Centered-variable identity in `ℤ`: `4 * (P n k : ℤ) = (n : ℤ)^2 + 4 - ((n : ℤ) - 2 * k)^2`. -/
theorem four_mul_P_int {n k : ℕ} (hk : k ≤ n) :
    (4 : ℤ) * (P n k : ℤ) = (n : ℤ) ^ 2 + 4 - ((n : ℤ) - 2 * (k : ℤ)) ^ 2 := by
  unfold P
  push_cast [hk]
  ring

/-- Upper bound: `4 * P n k ≤ n ^ 2 + 4` for `2 * k ≤ n`. -/
theorem four_mul_P_le {n k : ℕ} (hk : 2 * k ≤ n) : 4 * P n k ≤ n ^ 2 + 4 := by
  have h := four_mul_P_add_sq hk
  omega

/-- Strict monotonicity of `P n` on `[0, n / 2]`. -/
theorem P_lt_P_of_lt {n k₁ k₂ : ℕ} (h12 : k₁ < k₂) (h2 : 2 * k₂ ≤ n) :
    P n k₁ < P n k₂ := by
  have h1 := four_mul_P_add_sq (show 2 * k₁ ≤ n by omega)
  have h2' := four_mul_P_add_sq h2
  have hsq : (n - 2 * k₂) ^ 2 < (n - 2 * k₁) ^ 2 := by
    exact Nat.pow_lt_pow_left (by omega) (by norm_num)
  omega

/-- Lower bound: `n ≤ P n k` for every `k ∈ [1, n / 2]`. -/
theorem n_le_P {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) : n ≤ P n k := by
  have hn : 1 ≤ n := by omega
  have h1 : P n 1 ≤ P n k := by
    rcases hk1.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (P_lt_P_of_lt hlt (by omega)).le
  simpa [P_one_eq hn] using h1

/-- Every candidate `P n k` is at least `2` when `n ≥ 2` and `1 ≤ k ≤ n / 2`. -/
theorem two_le_P {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) : 2 ≤ P n k :=
  hn.trans (n_le_P hk1 hk2)

/-- Equivalent composite characterization of `a n = 0` for `n ≥ 2`. -/
theorem a_eq_zero_iff_composite {n : ℕ} (hn : 2 ≤ n) :
    a n = 0 ↔ ∀ k ∈ Finset.Icc 1 (n / 2), 2 ≤ P n k ∧ ¬ (P n k).Prime := by
  rw [a_eq_zero_iff]
  constructor
  · intro h k hk
    rw [Finset.mem_Icc] at hk
    exact ⟨two_le_P hn hk.1 hk.2, h k (Finset.mem_Icc.mpr hk)⟩
  · intro h k hk
    exact (h k hk).2

/-- If `n` is prime, then `P n 1 = n` is prime, so `0 < a n`. -/
theorem a_pos_of_prime {n : ℕ} (hp : n.Prime) : 0 < a n := by
  rw [a_pos_iff]
  refine ⟨1, ?_, ?_⟩
  · rw [Finset.mem_Icc]
    have := hp.two_le
    omega
  · rwa [P_one_eq hp.one_le]

/-- Every positive zero `n ≥ 2` of `a` must be composite. -/
theorem not_prime_of_a_eq_zero {n : ℕ} (hzero : a n = 0) : ¬ n.Prime := by
  intro hp
  have hpos := a_pos_of_prime hp
  omega

/-- If `n ≥ 4` and `2 * n - 3` is prime, then `P n 2` is prime, so `0 < a n`. -/
theorem a_pos_of_two_mul_sub_three_prime {n : ℕ} (hn : 4 ≤ n) (hp : (2 * n - 3).Prime) :
    0 < a n := by
  rw [a_pos_iff]
  refine ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rwa [P_two_eq (by omega)]

/-- Explicit evaluation: `a 1 = 0`. -/
theorem a_1 : a 1 = 0 := by
  rw [a_eq_zero_iff]
  intro k hk
  simp at hk

/-- Explicit evaluation: `a 2 = 2`. -/
theorem a_2 : a 2 = 2 := by
  unfold a
  decide

/-- Explicit evaluation: `a 3 = 3`. -/
theorem a_3 : a 3 = 3 := by
  unfold a
  decide

/-- Explicit evaluation: `a 4 = 5`. -/
theorem a_4 : a 4 = 5 := by
  unfold a
  decide

/-- Explicit evaluation: `a 5 = 7`. -/
theorem a_5 : a 5 = 7 := by
  unfold a
  decide

/-- Explicit evaluation: `a 6 = 0` (`P 6 1 = 6`, `P 6 2 = 9`, `P 6 3 = 10`). -/
theorem a_6 : a 6 = 0 := by
  rw [a_eq_zero_iff]
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl | rfl
  · exact not_prime_of_dvd_of_lt (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_of_dvd_of_lt (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_dvd_of_lt (d := 2) (by decide) (by decide) (by decide)

/-- Explicit evaluation: `a 30 = 0`, proved via explicit prime-divisor certificates. -/
theorem a_30 : a 30 = 0 := by
  rw [a_eq_zero_iff]
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
      k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_of_dvd_of_lt (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_of_dvd_of_lt (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_dvd_of_lt (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_of_dvd_of_lt (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_dvd_of_lt (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_of_dvd_of_lt (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_of_dvd_of_lt (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_of_dvd_of_lt (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_dvd_of_lt (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_of_dvd_of_lt (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_dvd_of_lt (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_of_dvd_of_lt (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_of_dvd_of_lt (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_of_dvd_of_lt (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_dvd_of_lt (d := 2) (by decide) (by decide) (by decide)

/-- Explicit evaluation: `a 54 = 0`, proved via explicit prime-divisor certificates. -/
theorem a_54 : a 54 = 0 := by
  rw [a_eq_zero_iff]
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hmod2 : ∀ j : ℕ, j ≤ 54 → j % 2 = 1 → 2 ∣ P 54 j := by
    intro j hj h1
    unfold P
    have hq : j * (54 - j) % 2 = 1 := by
      rw [Nat.mul_mod, h1, show (54 - j) % 2 = 1 by omega]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hmod3 : ∀ j : ℕ, j ≤ 54 → j % 3 ≠ 0 → 3 ∣ P 54 j := by
    intro j hj h1
    unfold P
    have hr : j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hr with hr | hr
    · have hq : j * (54 - j) % 3 = 2 := by
        rw [Nat.mul_mod, hr, show (54 - j) % 3 = 2 by omega]
      exact Nat.dvd_of_mod_eq_zero (by omega)
    · have hq : j * (54 - j) % 3 = 2 := by
        rw [Nat.mul_mod, hr, show (54 - j) % 3 = 1 by omega]
      exact Nat.dvd_of_mod_eq_zero (by omega)
  by_cases h2 : k % 2 = 1
  · exact not_prime_of_dvd_of_lt (d := 2) (by decide)
      (lt_of_lt_of_le (by decide) (n_le_P hk.1 hk.2)) (hmod2 k (by omega) h2)
  · by_cases h3 : k % 3 ≠ 0
    · exact not_prime_of_dvd_of_lt (d := 3) (by decide)
        (lt_of_lt_of_le (by decide) (n_le_P hk.1 hk.2)) (hmod3 k (by omega) h3)
    · have hk' : k = 6 ∨ k = 12 ∨ k = 18 ∨ k = 24 := by omega
      rcases hk' with rfl | rfl | rfl | rfl
      · -- P 54 6 = 289 = 17 * 17
        exact not_prime_of_dvd_of_lt (d := 17) (by decide) (by decide) (by decide)
      · -- P 54 12 = 505 = 5 * 101
        exact not_prime_of_dvd_of_lt (d := 5) (by decide) (by decide) (by decide)
      · -- P 54 18 = 649 = 11 * 59
        exact not_prime_of_dvd_of_lt (d := 11) (by decide) (by decide) (by decide)
      · -- P 54 24 = 721 = 7 * 103
        exact not_prime_of_dvd_of_lt (d := 7) (by decide) (by decide) (by decide)

/-- `n^2 + 4` is never a perfect square for any positive integer `n`. -/
theorem not_isSquare_n_sq_add_four {n : ℕ} (hn : 0 < n) : ¬ IsSquare (n ^ 2 + 4) := by
  rintro ⟨s, hs⟩
  have h1 : n < s := by nlinarith
  have h2 : s < n + 2 := by
    by_contra h
    push Not at h
    have hle : (n + 2) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left h 2
    nlinarith
  have h3 : s = n + 1 := by omega
  rw [h3] at hs
  have h4 : 2 * n = 3 := by nlinarith
  omega

/-- Even-`n` centered form: `P (2 * t) k = t^2 + 1 - (t - k)^2` in `ℤ` (for `k ≤ 2 * t`). -/
theorem P_two_mul_int {t k : ℕ} (hk : k ≤ 2 * t) :
    (P (2 * t) k : ℤ) = (t : ℤ) ^ 2 + 1 - ((t : ℤ) - (k : ℤ)) ^ 2 := by
  unfold P
  push_cast [hk]
  ring

/-- Shift difference identity in `ℤ` (Agent 1, Lemma 3.1):
`P n (k + h) - P n k = h * (n - 2k - h)` whenever `k + h ≤ n`. -/
theorem P_add_sub_P_int {n k h : ℕ} (hkh : k + h ≤ n) :
    (P n (k + h) : ℤ) - (P n k : ℤ) = (h : ℤ) * ((n : ℤ) - 2 * (k : ℤ) - (h : ℤ)) := by
  unfold P
  push_cast [hkh, show k ≤ n by omega]
  ring

/-- Reflection/pairing identity in `ℤ` (Agent 1, Lemma 3.2):
`P n (k + h) + P n (k - h) = 2 * P n k - 2 * h^2` whenever `h ≤ k` and `k + h ≤ n`. -/
theorem P_add_add_P_sub_int {n k h : ℕ} (hhk : h ≤ k) (hkh : k + h ≤ n) :
    (P n (k + h) : ℤ) + (P n (k - h) : ℤ) = 2 * (P n k : ℤ) - 2 * (h : ℤ) ^ 2 := by
  unfold P
  push_cast [hhk, hkh, show k ≤ n by omega, show k - h ≤ n by omega]
  ring

/-- Bézout / resultant identity in `ℤ` (Agent 1, Theorem 3.4):
`h(2k + 3h - n) P_n(k) - h(2k - n - h) P_n(k + h) = h^2 (n^2 + 4 - h^2)`. -/
theorem P_bezout_int {n k h : ℕ} (hkh : k + h ≤ n) :
    (h : ℤ) * (2 * (k : ℤ) + 3 * (h : ℤ) - (n : ℤ)) * (P n k : ℤ) -
    (h : ℤ) * (2 * (k : ℤ) - (n : ℤ) - (h : ℤ)) * (P n (k + h) : ℤ) =
    (h : ℤ) ^ 2 * ((n : ℤ) ^ 2 + 4 - (h : ℤ) ^ 2) := by
  unfold P
  push_cast [hkh, show k ≤ n by omega]
  ring

/-- Divisor-forcing consequence of Bézout (Agent 1, Theorem 3.4):
every common divisor of `P n k` and `P n (k + h)` divides `h^2 * (n^2 + 4 - h^2)` in `ℤ`. -/
theorem dvd_bezout_of_dvd_P_pair {g n k h : ℕ} (hkh : k + h ≤ n)
    (hg1 : g ∣ P n k) (hg2 : g ∣ P n (k + h)) :
    (g : ℤ) ∣ (h : ℤ) ^ 2 * ((n : ℤ) ^ 2 + 4 - (h : ℤ) ^ 2) := by
  rw [← P_bezout_int hkh]
  have h1 : (g : ℤ) ∣ (P n k : ℤ) := Int.natCast_dvd_natCast.mpr hg1
  have h2 : (g : ℤ) ∣ (P n (k + h) : ℤ) := Int.natCast_dvd_natCast.mpr hg2
  exact Int.dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

/-- Linear-substitution discriminant identity (Agent 1, Theorem 4.1):
for `Q(j) = P_n(a j + b) = A j^2 + B j + C` with `A = -a^2`, `B = a(n - 2b)`, `C = b(n - b) + 1`,
the discriminant satisfies `B^2 - 4AC = a^2 (n^2 + 4)`. -/
theorem linear_sub_discriminant_int (n a b : ℤ) :
    (a * (n - 2 * b)) ^ 2 - 4 * (-a ^ 2) * (b * (n - b) + 1) = a ^ 2 * (n ^ 2 + 4) := by
  ring

/-- Near-square exact relations (Agent 1, Lemma 1.3):
`n^2 + 4 = (n + 1)^2 - P n 2` for `n ≥ 2`. -/
theorem n_sq_add_four_eq_succ_sq_sub_P_two {n : ℕ} (hn : 2 ≤ n) :
    n ^ 2 + 4 + P n 2 = (n + 1) ^ 2 := by
  rw [P_two_eq hn]
  zify [show 3 ≤ 2 * n by omega]
  ring

/-- Near-square exact relations (Agent 1, Lemma 1.3):
`n^2 + 4 + 4 * P n 1 = (n + 2)^2` for `n ≥ 1`. -/
theorem n_sq_add_four_eq_add_two_sq_sub_four_P_one {n : ℕ} (hn : 1 ≤ n) :
    n ^ 2 + 4 + 4 * P n 1 = (n + 2) ^ 2 := by
  rw [P_one_eq hn]
  ring

/-- Odd-`n` representation (Wave 3 Agent 1 §3): for `k ≤ t`,
`P (2 * t + 1) k + (t - k) * (t + 1 - k) = t * (t + 1) + 1`. -/
theorem P_odd_eq_sub_mul_succ {t k : ℕ} (hk : k ≤ t) :
    P (2 * t + 1) k + (t - k) * (t + 1 - k) = t * (t + 1) + 1 := by
  unfold P
  zify [hk, show k ≤ t + 1 by omega, show k ≤ 2 * t + 1 by omega]
  ring

/-- Corrected Agent 1 Theorem 4.3 (over `ℚ[X]`):
if `g ^ 2 + 4 = q ^ 2` in `Polynomial ℚ`, then `g` must be constant (`g.natDegree = 0`).
Note: unlike the original claim, infinitely many rational constants exist
(e.g. `g = 8/3, q = 10/3`). -/
theorem sq_add_four_poly_natDegree_zero (g q : Polynomial ℚ) (h : g ^ 2 + 4 = q ^ 2) :
    g.natDegree = 0 := by
  have hfac : (q - g) * (q + g) = 4 := by
    have : (q - g) * (q + g) = q ^ 2 - g ^ 2 := by ring
    rw [this, ← h]; ring
  have h4ne : (4 : Polynomial ℚ) ≠ 0 := by
    intro hz
    have := congrArg (Polynomial.eval 0) hz
    norm_num at this
  have h1ne : q - g ≠ 0 := fun hz => by rw [hz, zero_mul] at hfac; exact h4ne hfac.symm
  have h2ne : q + g ≠ 0 := fun hz => by rw [hz, mul_zero] at hfac; exact h4ne hfac.symm
  have hdeg4 : (4 : Polynomial ℚ).natDegree = 0 := by
    simp
  have hsum : (q - g).natDegree + (q + g).natDegree = 0 := by
    rw [← Polynomial.natDegree_mul h1ne h2ne, hfac, hdeg4]
  have hd1 : (q - g).natDegree = 0 := by omega
  have hd2 : (q + g).natDegree = 0 := by omega
  have h2g : Polynomial.C (2 : ℚ) * g = (q + g) - (q - g) := by
    have : Polynomial.C (2 : ℚ) = 2 := by exact Polynomial.C_ofNat 2
    rw [this]; ring
  have hd2g : (Polynomial.C (2 : ℚ) * g).natDegree = 0 := by
    rw [h2g]
    exact Nat.le_zero.mp ((Polynomial.natDegree_sub_le _ _).trans (by simp [hd1, hd2]))
  by_cases hg0 : g = 0
  · simp [hg0]
  · have hCne : Polynomial.C (2 : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr (by norm_num)
    rw [Polynomial.natDegree_mul hCne hg0, Polynomial.natDegree_C, zero_add] at hd2g
    exact hd2g

/-- Corrected Agent 1 Theorem 4.3 (over `ℤ[X]`):
if `g ^ 2 + 4 = q ^ 2` in `Polynomial ℤ`, then `g = 0`. -/
theorem sq_add_four_poly_int_eq_zero (g q : Polynomial ℤ) (h : g ^ 2 + 4 = q ^ 2) :
    g = 0 := by
  have hfac : (q - g) * (q + g) = 4 := by
    have : (q - g) * (q + g) = q ^ 2 - g ^ 2 := by ring
    rw [this, ← h]; ring
  have h4ne : (4 : Polynomial ℤ) ≠ 0 := by
    intro hz
    have := congrArg (Polynomial.eval 0) hz
    norm_num at this
  have h1ne : q - g ≠ 0 := fun hz => by rw [hz, zero_mul] at hfac; exact h4ne hfac.symm
  have h2ne : q + g ≠ 0 := fun hz => by rw [hz, mul_zero] at hfac; exact h4ne hfac.symm
  have hdeg4 : (4 : Polynomial ℤ).natDegree = 0 := by
    simp
  have hsum : (q - g).natDegree + (q + g).natDegree = 0 := by
    rw [← Polynomial.natDegree_mul h1ne h2ne, hfac, hdeg4]
  have hd1 : (q - g).natDegree = 0 := by omega
  have hd2 : (q + g).natDegree = 0 := by omega
  have h2g : Polynomial.C (2 : ℤ) * g = (q + g) - (q - g) := by
    have : Polynomial.C (2 : ℤ) = 2 := by exact Polynomial.C_ofNat 2
    rw [this]; ring
  have hdeg_g : g.natDegree = 0 := by
    by_cases hg0 : g = 0
    · simp [hg0]
    · have hCne : Polynomial.C (2 : ℤ) ≠ 0 := Polynomial.C_ne_zero.mpr (by norm_num)
      have hd2g : (Polynomial.C (2 : ℤ) * g).natDegree = 0 := by
        rw [h2g]
        exact Nat.le_zero.mp ((Polynomial.natDegree_sub_le _ _).trans (by simp [hd1, hd2]))
      rw [Polynomial.natDegree_mul hCne hg0, Polynomial.natDegree_C, zero_add] at hd2g
      exact hd2g
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_g] at h ⊢
  have hev := congrArg (Polynomial.eval 0) h
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_ofNat] at hev
  have hc0 : g.coeff 0 = 0 := by
    by_contra hne
    have hpos : 0 < (g.coeff 0).natAbs := Int.natAbs_pos.mpr hne
    have hsq : ((g.coeff 0).natAbs) ^ 2 + 4 = ((Polynomial.eval 0 q).natAbs) ^ 2 := by
      have habs : ∀ z : ℤ, |z| ^ 2 = z ^ 2 := fun z => by
        rcases abs_choice z with h | h
        · rw [h]
        · rw [h, neg_sq]
      zify
      rw [habs, habs]
      exact hev
    exact not_isSquare_n_sq_add_four hpos ⟨(Polynomial.eval 0 q).natAbs, by rw [← sq, hsq]⟩
  simp [hc0]

end ProofGen.A109905
