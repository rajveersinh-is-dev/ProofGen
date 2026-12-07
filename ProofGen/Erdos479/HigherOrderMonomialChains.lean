module

public import ProofGen.Erdos479.OrderLiftingAndShift

/-!
# Erdős Problem 479: Research Track C — Higher-Order Monomial Chains (`d ≥ 2`)

This module investigates whether the Phase 5 unconditional finiteness for the
per-prime monomial condition `ord_p(2) ∣ C * n` (the case `d = 1`) extends to
`d = 2` without a bound on `omegaO n`.  The conclusions formalized here are:

1. **Valuation triangularity** (`factorization_orderOf_two_prime_le_of_dvd_mul_pow`):
   under `ord_{oddPart n}(2) ∣ C * n ^ d`, every prime exponent of `ord_p(2)` is at
   most `v_q(C) + d * v_q(n)`.  For `d = 2` and `v_q(n) = 1` this permits
   `v_q(ord_p(2)) = 2`; there is no elementary contradiction.

2. **Index defect** (`index_dvd_mul_n_of_dvd_mul_pow_two`): for `d = 2` the local
   index `r_p = ord_p(2) / gcd (ord_p(2)) n` (which equals `ord_p(k)` for
   `n ∈ A k`) divides `C * n`, **not** the fixed constant `C`.  The extra factor
   `n` is exactly where the Phase 5 `d = 1` argument breaks.

3. **Defect propagation** (`prime_dvd_orderOf_k_prime_of_sq_dvd`): if a prime
   `q ∣ n` has `v_q(n) = 1` and `q ^ 2 ∣ ord_p(2)`, then `q ∣ ord_p(k)`.  This can
   genuinely occur in `A(k)`: the concrete example `57 ∈ A 65` has
   `3 ^ 2 ∣ ord_19(2) = 18` and `3 ∣ ord_19(65) = 6`.

4. **Finiteness under the minimal extra hypothesis** (bounded index / bounded
   excess, `finite_mem_A_of_forall_prime_index_dvd` and
   `finite_mem_A_of_sq_mul_pow_two_of_bounded_excess`): if every local index
   divides a fixed `B` — equivalently every exponent of `ord_p(2)` exceeds the
   corresponding exponent of `n` by at most that of `B` — then the `d = 2` locus
   is finite for `k ∉ {-1, 0, 1}`, with no bound on `omegaO n`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 0. Helpers: orders modulo a prime and prime factorization of monomials -/

private lemma orderOf_two_prime_pos {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    0 < orderOf (2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime 2 p).mpr hcop
  have hu2 : (u : ZMod p) = 2 := by simpa using hu
  rw [← hu2, orderOf_units]
  exact orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)

private lemma orderOf_two_prime_dvd_oddPart {n p : ℕ} (hn : 0 < n)
    (hp : p ∈ (oddPart n).primeFactors) :
    orderOf (2 : ZMod p) ∣ orderOf (2 : ZMod (oddPart n)) := by
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpo : p ∣ oddPart n := Nat.dvd_of_mem_primeFactors hp
  have : NeZero (oddPart n) := ⟨(oddPart_pos hn).ne'⟩
  have : Fact p.Prime := ⟨hp_pr⟩
  let φ := ZMod.castHom hpo (ZMod p)
  rw [orderOf_dvd_iff_pow_eq_one]
  have h1 : (2 : ZMod (oddPart n)) ^ orderOf (2 : ZMod (oddPart n)) = 1 :=
    pow_orderOf_eq_one _
  have h2 : φ ((2 : ZMod (oddPart n)) ^ orderOf (2 : ZMod (oddPart n))) = φ 1 := by rw [h1]
  rw [map_pow, map_one, map_ofNat] at h2
  exact h2

private lemma factorization_mul_pow_apply {C n d q : ℕ} (hC : C ≠ 0) (hn : n ≠ 0) :
    (C * n ^ d).factorization q = C.factorization q + d * n.factorization q := by
  rw [Nat.factorization_mul hC (pow_ne_zero d hn), Nat.factorization_pow]
  simp [Finsupp.add_apply, Finsupp.smul_apply]

private lemma factorization_div_gcd_apply {a n q : ℕ} (ha : a ≠ 0) (hn : n ≠ 0) :
    (a / Nat.gcd a n).factorization q =
      a.factorization q - min (a.factorization q) (n.factorization q) := by
  rw [Nat.factorization_div (Nat.gcd_dvd_left a n),
    Nat.factorization_gcd ha hn]
  simp [Finsupp.inf_apply]

/-! ## 1. Valuation triangularity and the `d = 2` index defect -/

/-- **Valuation triangularity:** if `ord_{oddPart n}(2) ∣ C * n ^ d` and
`p ∈ (oddPart n).primeFactors`, then for every `q`,
`(ord_p(2)).factorization q ≤ C.factorization q + d * n.factorization q`.
For `d = 2` and `v_q(n) = 1` the bound allows `v_q(ord_p(2)) = 2`. -/
theorem factorization_orderOf_two_prime_le_of_dvd_mul_pow {C d n p q : ℕ}
    (hC : 0 < C) (hn : 0 < n) (hp : p ∈ (oddPart n).primeFactors)
    (hord : orderOf (2 : ZMod (oddPart n)) ∣ C * n ^ d) :
    (orderOf (2 : ZMod p)).factorization q ≤ C.factorization q + d * n.factorization q := by
  have hdvd : orderOf (2 : ZMod p) ∣ C * n ^ d :=
    (orderOf_two_prime_dvd_oddPart hn hp).trans hord
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpo : p ∣ oddPart n := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := fun h => not_two_dvd_oddPart hn.ne' (h ▸ hpo)
  have hpos : 0 < orderOf (2 : ZMod p) := orderOf_two_prime_pos hp_pr hp2
  have hle := (Nat.factorization_le_iff_dvd hpos.ne'
    (mul_ne_zero hC.ne' (pow_ne_zero d hn.ne'))).mpr hdvd q
  rwa [factorization_mul_pow_apply hC.ne' hn.ne'] at hle

/-- **General index defect:** if `a ∣ C * n ^ d` with `1 ≤ d`, then
`a / gcd a n ∣ C * n ^ (d - 1)`.  For `d = 1` this is the fixed bound `∣ C`
(which powers Phase 5); for `d = 2` it only gives `∣ C * n`. -/
theorem div_gcd_dvd_of_dvd_mul_pow {a C n d : ℕ} (ha : 0 < a) (hC : 0 < C)
    (hn : 0 < n) (hd : 1 ≤ d) (h : a ∣ C * n ^ d) :
    a / Nat.gcd a n ∣ C * n ^ (d - 1) := by
  rcases d with _ | e
  · omega
  · have hgcd_pos : 0 < Nat.gcd a n := Nat.gcd_pos_of_pos_left n ha
    have hindex_pos : 0 < a / Nat.gcd a n :=
      Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a n)) hgcd_pos
    have hrhs_ne : C * n ^ e ≠ 0 := mul_ne_zero hC.ne' (pow_ne_zero e hn.ne')
    have hA : ∀ q : ℕ, a.factorization q ≤ C.factorization q + (e + 1) * n.factorization q := by
      intro q
      have hle := (Nat.factorization_le_iff_dvd ha.ne' (mul_ne_zero hC.ne'
        (pow_ne_zero (e + 1) hn.ne'))).mpr h q
      rwa [factorization_mul_pow_apply hC.ne' hn.ne'] at hle
    refine (Nat.factorization_le_iff_dvd hindex_pos.ne' hrhs_ne).mp fun q => ?_
    rw [factorization_div_gcd_apply ha.ne' hn.ne',
      factorization_mul_pow_apply hC.ne' hn.ne']
    have hmul : (e + 1) * n.factorization q = e * n.factorization q + n.factorization q := by
      ring
    have hq := hA q
    rw [hmul] at hq
    rcases le_total (a.factorization q) (n.factorization q) with hle | hge
    · rw [min_eq_left hle]
      simp
    · rw [min_eq_right hge]
      omega

/-- **`d = 2` index bound:** under the global condition
`ord_{oddPart n}(2) ∣ C * n ^ 2`, every local index
`ord_p(2) / gcd (ord_p(2)) n` divides `C * n` — not `C`. -/
theorem index_dvd_mul_n_of_dvd_mul_pow_two {C n p : ℕ} (hC : 0 < C) (hn : 0 < n)
    (hp : p ∈ (oddPart n).primeFactors)
    (hord : orderOf (2 : ZMod (oddPart n)) ∣ C * n ^ 2) :
    orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) n ∣ C * n := by
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpo : p ∣ oddPart n := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := fun h => not_two_dvd_oddPart hn.ne' (h ▸ hpo)
  have hdvd : orderOf (2 : ZMod p) ∣ C * n ^ 2 :=
    (orderOf_two_prime_dvd_oddPart hn hp).trans hord
  have h := div_gcd_dvd_of_dvd_mul_pow (orderOf_two_prime_pos hp_pr hp2) hC hn
    (by norm_num) hdvd
  simpa using h

/-- Per-prime exact order law: for `n ∈ A k` and prime `p ∣ n`,
`ord_p(k) = ord_p(2) / gcd (ord_p(2)) n`. -/
theorem orderOf_k_prime_eq_index {k : ℤ} {n p : ℕ} (hn : n ∈ A k) (hp : p.Prime)
    (hpn : p ∣ n) :
    orderOf (k : ZMod p) =
      orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) n := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.pos.ne'⟩
  have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ n - k :=
    (Int.natCast_dvd_natCast.mpr hpn).trans hn.2
  have h2n_k : (2 : ZMod p) ^ n = (k : ZMod p) := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd
    push_cast at hz
    exact sub_eq_zero.mp hz
  rw [← h2n_k]
  exact orderOf_pow' (2 : ZMod p) hn.1.ne'

/-- If the local index divides a fixed `B`, then `p ∣ k ^ B - 1`
(the mechanism behind Phase 5 `d = 1` finiteness). -/
theorem prime_dvd_k_pow_sub_one_of_index_dvd {k : ℤ} {B n p : ℕ} (hn : n ∈ A k)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (_hB : 0 < B)
    (hidx : orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) n ∣ B) :
    (p : ℤ) ∣ k ^ B - 1 := by
  have hord_pos : 0 < orderOf (2 : ZMod p) := orderOf_two_prime_pos hp hp2
  have hgcd_pos : 0 < Nat.gcd (orderOf (2 : ZMod p)) n :=
    Nat.gcd_pos_of_pos_left n hord_pos
  have hindex_pos : 0 <
      orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) n :=
    Nat.div_pos (Nat.le_of_dvd hord_pos (Nat.gcd_dvd_left _ _)) hgcd_pos
  have hk_r : (k : ZMod p) ^
      (orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) n) = 1 := by
    rw [← orderOf_k_prime_eq_index hn hp hpn]
    exact pow_orderOf_eq_one _
  obtain ⟨t, ht⟩ := hidx
  have hk_B : (k : ZMod p) ^ B = 1 := by
    rw [ht, pow_mul, hk_r, one_pow]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hk_B, sub_self]

/-! ## 2. Defect propagation along a square chain -/

/-- Arithmetic core of defect propagation: if `v_q(n) = 1` and `q ^ 2 ∣ a`,
then `q` divides the index `a / gcd a n`. -/
theorem prime_dvd_div_gcd_of_pow_two_dvd {a n q : ℕ} (hq : q.Prime) (ha : 0 < a)
    (hn : 0 < n) (hfac : n.factorization q = 1) (hsq : q ^ 2 ∣ a) :
    q ∣ a / Nat.gcd a n := by
  have hgcd_pos : 0 < Nat.gcd a n := Nat.gcd_pos_of_pos_left n ha
  have hindex_pos : 0 < a / Nat.gcd a n :=
    Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a n)) hgcd_pos
  have h2le : 2 ≤ a.factorization q :=
    (hq.pow_dvd_iff_le_factorization ha.ne').mp hsq
  rw [hq.dvd_iff_one_le_factorization hindex_pos.ne',
    factorization_div_gcd_apply ha.ne' hn.ne', hfac,
    min_eq_right (by omega : 1 ≤ a.factorization q)]
  omega

/-- **Defect propagation in `A(k)`:** if `n ∈ A k`, prime `p ∣ n`, prime `q`
with `v_q(n) = 1`, and `q ^ 2 ∣ ord_p(2)`, then `q ∣ ord_p(k)`.  In a chain
`p₁ < p₂` with `v_{p₁}(n) = 1` and `p₁² ∣ ord_{p₂}(2)`, therefore
`p₁ ∣ ord_{p₂}(k)` is forced — it is not a contradiction. -/
theorem prime_dvd_orderOf_k_prime_of_sq_dvd {k : ℤ} {n p q : ℕ} (hn : n ∈ A k)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hq : q.Prime)
    (hfac : n.factorization q = 1)
    (hsq : q ^ 2 ∣ orderOf (2 : ZMod p)) :
    q ∣ orderOf (k : ZMod p) := by
  have ha : 0 < orderOf (2 : ZMod p) := orderOf_two_prime_pos hp hp2
  rw [orderOf_k_prime_eq_index hn hp hpn]
  exact prime_dvd_div_gcd_of_pow_two_dvd hq ha hn.1 hfac hsq

/-! ## 3. Finiteness for `d = 2` under bounded index / bounded excess -/

/-- **Bounded-index finiteness (minimal extra hypothesis):** for
`k ∉ {-1, 0, 1}` and fixed `B ≥ 1`, only finitely many `n ∈ A k` have every
local index `ord_p(2) / gcd (ord_p(2)) n` dividing `B`.  No bound on
`omegaO n` is required.  (Bounded index is equivalent to the per-prime
`d = 1` condition `ord_p(2) ∣ B * n`, so this isolates exactly the defect
that the extra factor `n` in `d = 2` creates.) -/
theorem finite_mem_A_of_forall_prime_index_dvd {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) {B : ℕ} (hB : 0 < B) :
    { n : ℕ | n ∈ A k ∧
      ∀ p ∈ (oddPart n).primeFactors,
        orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) n ∣ B }.Finite := by
  refine (finite_mem_A_of_forall_prime_orderOf_two_dvd_mul_n hk0 hk1 hkm1 hB).subset ?_
  intro n ⟨hn, hall⟩
  refine ⟨hn, fun p hp => ?_⟩
  have hidx := hall p hp
  calc orderOf (2 : ZMod p)
      = Nat.gcd (orderOf (2 : ZMod p)) n *
          (orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) n) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    _ ∣ n * B := mul_dvd_mul (Nat.gcd_dvd_right _ _) hidx
    _ = B * n := mul_comm n B

/-- **Finiteness of the `d = 2` monomial locus under bounded index:** the
`d = 2` condition `ord_{oddPart n}(2) ∣ A * n ^ 2` together with the extra
bounded-index hypothesis (every local index divides fixed `B`) is finite
for `k ∉ {-1, 0, 1}`, without `omegaO n ≤ R`. -/
theorem finite_mem_A_of_sq_mul_pow_two_and_bounded_index {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) {Acoef B : ℕ} (hB : 0 < B) :
    { n : ℕ | n ∈ A k ∧ orderOf (2 : ZMod (oddPart n)) ∣ Acoef * n ^ 2 ∧
      ∀ p ∈ (oddPart n).primeFactors,
        orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) n ∣ B }.Finite := by
  refine (finite_mem_A_of_forall_prime_index_dvd hk0 hk1 hkm1 hB).subset ?_
  rintro n ⟨hn, _, hidx⟩
  exact ⟨hn, hidx⟩

/-- **Finiteness under bounded valuation excess (valuation form of the extra
hypothesis):** assume the global `d = 2` condition and that for every
`p ∈ (oddPart n).primeFactors` and every `q`, the exponent of `ord_p(2)` at
`q` exceeds that of `n` by at most that of the fixed `B`.  Then the locus is
finite for `k ∉ {-1, 0, 1}`, without `omegaO n ≤ R`.  The hypothesis is
exactly what fails along a square chain `p₁² ∣ ord_{p₂}(2)` with
`v_{p₁}(n) = 1` when `p₁ ∤ B`. -/
theorem finite_mem_A_of_sq_mul_pow_two_of_bounded_excess {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) {Acoef B : ℕ} (hB : 0 < B) :
    { n : ℕ | n ∈ A k ∧ orderOf (2 : ZMod (oddPart n)) ∣ Acoef * n ^ 2 ∧
      ∀ p ∈ (oddPart n).primeFactors, ∀ q : ℕ,
        (orderOf (2 : ZMod p)).factorization q ≤
          B.factorization q + n.factorization q }.Finite := by
  refine (finite_mem_A_of_forall_prime_index_dvd hk0 hk1 hkm1 hB).subset ?_
  rintro n ⟨hn, _, hexcess⟩
  refine ⟨hn, fun p hp => ?_⟩
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpo : p ∣ oddPart n := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := fun h => not_two_dvd_oddPart hn.1.ne' (h ▸ hpo)
  have hord_pos : 0 < orderOf (2 : ZMod p) := orderOf_two_prime_pos hp_pr hp2
  have hord_dvd : orderOf (2 : ZMod p) ∣ B * n := by
    refine (Nat.factorization_le_iff_dvd hord_pos.ne'
      (mul_ne_zero hB.ne' hn.1.ne')).mp fun q => ?_
    have hfact : (B * n).factorization q = B.factorization q + n.factorization q := by
      simpa using factorization_mul_pow_apply (C := B) (n := n) (d := 1) (q := q)
        hB.ne' hn.1.ne'
    rw [hfact]
    exact hexcess p hp q
  have hord_dvd1 : orderOf (2 : ZMod p) ∣ B * n ^ 1 := by simpa using hord_dvd
  have h := div_gcd_dvd_of_dvd_mul_pow (d := 1) hord_pos hB hn.1 (by norm_num) hord_dvd1
  simpa using h

/-! ## 4. The concrete length-2 square chain: `3 < 19`, `57 ∈ A 65` -/

theorem orderOf_two_zmod_nineteen : orderOf (2 : ZMod 19) = 18 := by
  have h19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  rw [orderOf_eq_iff (by norm_num : 0 < 18)]
  refine ⟨by decide, ?_⟩
  intro m hm_lt hm_pos
  interval_cases m <;> decide

theorem sq_three_dvd_orderOf_two_zmod_nineteen :
    3 ^ 2 ∣ orderOf (2 : ZMod 19) := by
  rw [orderOf_two_zmod_nineteen]
  norm_num

theorem orderOf_two_zmod_fifty_seven : orderOf (2 : ZMod 57) = 18 := by
  have h57 : NeZero 57 := ⟨by norm_num⟩
  rw [orderOf_eq_iff (by norm_num : 0 < 18)]
  refine ⟨by decide, ?_⟩
  intro m hm_lt hm_pos
  interval_cases m <;> decide

/-- The concrete chain element: `57 ∈ A 65`.  Modulo `3`, `2^57 ≡ 2`;
modulo `19`, `2^57 ≡ 2^3 = 8 ≡ 65`. -/
theorem fifty_seven_mem_A_sixty_five : (57 : ℕ) ∈ A (65 : ℤ) := by
  have hmod : (2 : ZMod 57) ^ 57 = 65 := by
    have h18 : (2 : ZMod 57) ^ 18 = 1 := by decide
    rw [show (57 : ℕ) = 18 * 3 + 3 by norm_num, pow_add, pow_mul, h18]
    decide
  refine ⟨by norm_num, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
  change (2 : ZMod 57) ^ 57 - 65 = 0
  rw [hmod, sub_self]

/-- The index at `p = 19` for `n = 57`: `ord_19(2) / gcd (ord_19(2)) 57 = 6`. -/
theorem orderOf_sixty_five_zmod_nineteen :
    orderOf ((65 : ℤ) : ZMod 19) = 6 := by
  have h19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  rw [orderOf_k_prime_eq_index fifty_seven_mem_A_sixty_five (by norm_num)
    (by norm_num), orderOf_two_zmod_nineteen]
  norm_num

/-- **No contradiction at length 2:** `3 ∣ ord_19(65)`, forced by
`3 ^ 2 ∣ ord_19(2)` and `v_3(57) = 1` via defect propagation, even though
`57 ∈ A 65` and `ord_19(2) ∣ 2 * 57 ^ 2`. -/
theorem three_dvd_orderOf_sixty_five_zmod_nineteen :
    3 ∣ orderOf ((65 : ℤ) : ZMod 19) := by
  rw [orderOf_sixty_five_zmod_nineteen]
  norm_num

theorem orderOf_two_zmod_nineteen_dvd_two_mul_fifty_seven_sq :
    orderOf (2 : ZMod 19) ∣ 2 * 57 ^ 2 := by
  rw [orderOf_two_zmod_nineteen]
  norm_num

end ProofGen.Erdos479
