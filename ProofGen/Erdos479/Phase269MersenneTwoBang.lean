module

public import ProofGen.Erdos479.Phase268MersenneRestrict

/-!
# Erdős Problem 479: Phase 269 — two Bang primes force an AP dichotomy at `m ≡ 4 (mod 8)`

Implements move V2 of `research/wave21/MERSENNE_NEXT.md` (with the mod-16
refinement and the strengthened restricted barrier form of item 3).

## Context

At a residual `m` (`MersenneResidual m`: `m` even, `m + 1` prime, `2`
primitive mod `m + 1`) with `m ≡ 4 (mod 8)` and `m ≥ 20`, put `n = m / 2`
(even, `≡ 2 mod 4`) and `n / 2 = m / 4` (odd, `≥ 5`).  Under any barrier
failure `P(2 ^ m - 1) ≤ m + i` with `i < m`, Bang's theorem at the two levels
`n` and `n / 2` produces primes of orders `n` and `n / 2` below `4n` resp.
`8(n/2)`, and the only possible values are `n + 1` and `3n + 1` at both
levels (the value `2n + 1 = m + 1` is excluded by `MersenneResidual`).
Single-valuedness of the order then forces both to be prime with
complementary orders.

## Main results

* `prime_and_orders_of_residual_failure_mod_eight_four` (V2): failure forces
  `m/2 + 1` and `3m/2 + 1` prime with `{ord(m/2 + 1), ord(3m/2 + 1)} =
  {m/2, m/4}`.
* `prime_mod_eight_of_orderOf_eq_sub_one`: a prime `q ≠ 2` on which `2` has
  full order `q - 1` is `3` or `5` mod `8` (reusable thinning).
* `gen_half_and_order_of_residual_failure_mod_sixteen_four`: at
  `m ≡ 4 (mod 16)` failure forces `Gen(m/2)` (`m/2 + 1` prime of order `m/2`)
  *and* order `m/4` at `3m/2 + 1` (Euler criterion: order `m/4` would make
  `2` a square mod `m/2 + 1 ≡ 3 (mod 8)`).
* `orders_of_residual_failure_mod_sixteen_twelve`: at `m ≡ 12 (mod 16)`
  failure forces the opposite assignment (`m/2 + 1 ≡ 7 (mod 8)`, so a full
  order there is impossible by the thinning lemma).
* `MersenneResidualAP` + `mersenneMaxPrimeFacHyp_iff_restrictedAP269`: the
  barrier is equivalent to its restriction to `m` for which the AP dichotomy
  (a necessary condition of failure) holds.

## Honest scope

Erdős 479 remains **OPEN**.  `MersenneMaxPrimeFacHyp` is not proved here: the
results only pin the *failure locus* by exact order equations and produce an
equivalent restricted form of the barrier.  Nothing here claims infinitude of
any solution set.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Reusable thinning: a full-order prime is `3` or `5` mod `8` -/

/-- **Thinning of a full-order prime.**  If `q ≠ 2` is prime and `2` has order
`q - 1` mod `q` (i.e. `2` is a primitive root), then `q ≡ 3` or `5 (mod 8)`:
if `q ≡ 1, 7 (mod 8)` then `2` is a quadratic residue, so the order divides
`q / 2 < q - 1`, contradiction.  This is `mersenneResidual_prime_mod_eight`
applied to the residual `q - 1`. -/
theorem prime_mod_eight_of_orderOf_eq_sub_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (h : orderOf (2 : ZMod q) = q - 1) : q % 8 = 3 ∨ q % 8 = 5 := by
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have heven : Even (q - 1) := by
    obtain ⟨t, ht⟩ := hqodd
    exact ⟨t, by omega⟩
  have hq1 : q - 1 + 1 = q := by
    have := hq.two_le
    omega
  have hres : MersenneResidual (q - 1) := by
    refine ⟨heven, ?_, ?_⟩
    · rwa [hq1]
    · rwa [hq1]
  have hmod := mersenneResidual_prime_mod_eight hres
  rwa [hq1] at hmod

/-! ## 2. V2: two Bang primes force the AP dichotomy -/

/-- **Two-Bang AP dichotomy** (wave-21 V2).

Let `m ∈ R` with `m ≡ 4 (mod 8)` and `m ≥ 20`.  If the Mersenne barrier fails
at `m` with margin `i < m` (`P(2 ^ m - 1) ≤ m + i`), then `n + 1` and `3n + 1`
(`n = m/2`) are both prime and their orders of `2` are the complementary pair
`{n, n/2} = {m/2, m/4}`.

Proof.  Bang at level `n` gives a prime `r` with order `n` and `r ≡ 1 (mod n)`,
`r < 4n = 2m`; writing `r = k n + 1` with `1 ≤ k ≤ 3`, the case `k = 2` gives
`r = m + 1` of order `n ≠ m`, so `r ∈ {n + 1, 3n + 1}`.  Bang at level `n/2`
(odd) gives `r'` of order `n/2`, `r' = k'(n/2) + 1` with `1 ≤ k' ≤ 7`; odd
`k'` makes `r'` an even prime `> 2` and `k' = 4` gives `r' = m + 1` of order
`n/2 ≠ m`, so `r' ∈ {n + 1, 3n + 1}`.  Since the orders `n ≠ n/2` differ,
`r ≠ r'`, so `{n + 1, 3n + 1} = {r, r'}`. -/
theorem prime_and_orders_of_residual_failure_mod_eight_four {m i : ℕ}
    (hm : 20 ≤ m) (hres : MersenneResidual m) (h8 : m % 8 = 4)
    (hfail : Nat.maxPrimeFac (2 ^ m - 1) ≤ m + i) (him : i < m) :
    (m / 2 + 1).Prime ∧ (3 * (m / 2) + 1).Prime ∧
      ((orderOf (2 : ZMod (m / 2 + 1)) = m / 2 ∧
          orderOf (2 : ZMod (3 * (m / 2) + 1)) = m / 4) ∨
        (orderOf (2 : ZMod (m / 2 + 1)) = m / 4 ∧
          orderOf (2 : ZMod (3 * (m / 2) + 1)) = m / 2)) := by
  obtain ⟨hEven, hq, hord⟩ := hres
  set n := m / 2 with hn_def
  have hnm : n * 2 = m := Nat.div_mul_cancel (even_iff_two_dvd.mp hEven)
  -- `n = 4t + 2`, so `n` is even and `n / 2` is odd.
  have hm8 : m = 8 * (m / 8) + 4 := by
    have h := Nat.div_add_mod m 8
    omega
  have hn_eq : n = 4 * (m / 8) + 2 := by
    rw [hn_def]
    conv_lhs => rw [hm8]
    have h : 8 * (m / 8) + 4 = (4 * (m / 8) + 2) * 2 := by ring
    rw [h, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
  have hn10 : 10 ≤ n := by
    rw [hn_eq]
    omega
  have hneven : Even n := by
    rw [hn_eq]
    exact ⟨2 * (m / 8) + 1, by ring⟩
  have hn2odd : Odd (n / 2) := by
    have h2 : n / 2 = 2 * (m / 8) + 1 := by
      rw [hn_eq]
      have h : 4 * (m / 8) + 2 = (2 * (m / 8) + 1) * 2 := by ring
      rw [h, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
    exact ⟨m / 8, h2⟩
  -- Bang at level `n`.
  have hn3 : 3 ≤ n := by omega
  have hn6 : n ≠ 6 := by omega
  obtain ⟨r, hr, hrdvd, hrord, hndvd, hrge⟩ :=
    exists_primitive_prime_dvd_two_pow_sub_one_and_dvd_sub_one hn3 hn6
  have hndvdm : n ∣ m := ⟨2, hnm.symm⟩
  have hdvd_pow : 2 ^ n - 1 ∣ 2 ^ m - 1 := Nat.pow_sub_one_dvd_pow_sub_one 2 hndvdm
  have hmne : 2 ^ m - 1 ≠ 0 := mersenne_two_pow_sub_one_ne_zero (by omega)
  have hrle : r ≤ Nat.maxPrimeFac (2 ^ m - 1) :=
    Nat.le_maxPrimeFac hmne hr (hrdvd.trans hdvd_pow)
  have hrlt : r < 4 * n := by
    have h1 : r ≤ m + i := le_trans hrle hfail
    have h2 : m + i < 2 * m := by omega
    have h3 : 2 * m = 4 * n := by omega
    omega
  obtain ⟨k, hk⟩ := hndvd
  have hreq : r = n * k + 1 := by omega
  have hnpos : 0 < n := by omega
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h
    · rw [h0, mul_zero] at hreq
      have := hr.two_le
      omega
    · exact h
  have hk4 : k < 4 := by
    have hlt : n * k + 1 < 4 * n := by rw [← hreq]; exact hrlt
    have h2 : n * k < n * 4 := by
      have h1 : n * k < 4 * n := by omega
      have h4 : 4 * n = n * 4 := by ring
      omega
    exact (Nat.mul_lt_mul_left hnpos).mp h2
  have hr_mem : r = n + 1 ∨ r = 3 * n + 1 := by
    interval_cases k
    · left; omega
    · exfalso
      have hrm1 : r = m + 1 := by omega
      have h1 : orderOf (2 : ZMod (m + 1)) = n := by
        rw [← hrm1]
        exact hrord
      omega
    · right
      have h3 : n * 3 = 3 * n := by ring
      omega
  -- Bang at level `n / 2`.
  have hn2_3 : 3 ≤ n / 2 := by omega
  have hn2_6 : n / 2 ≠ 6 := by
    obtain ⟨t, ht⟩ := hn2odd
    omega
  obtain ⟨r', hr', hr'dvd, hr'ord, hndvd', hr'ge⟩ :=
    exists_primitive_prime_dvd_two_pow_sub_one_and_dvd_sub_one (n := n / 2) hn2_3 hn2_6
  have hn2 : n / 2 * 2 = n := Nat.div_mul_cancel (even_iff_two_dvd.mp hneven)
  have hn2dvdn : n / 2 ∣ n := ⟨2, by omega⟩
  have hn2dvdm : n / 2 ∣ m := hn2dvdn.trans hndvdm
  have hdvd_pow' : 2 ^ (n / 2) - 1 ∣ 2 ^ m - 1 := Nat.pow_sub_one_dvd_pow_sub_one 2 hn2dvdm
  have hr'le : r' ≤ Nat.maxPrimeFac (2 ^ m - 1) :=
    Nat.le_maxPrimeFac hmne hr' (hr'dvd.trans hdvd_pow')
  have hr'lt : r' < 8 * (n / 2) := by
    have h1 : r' ≤ m + i := le_trans hr'le hfail
    have h2 : m + i < 2 * m := by omega
    have h3 : 2 * m = 8 * (n / 2) := by omega
    omega
  obtain ⟨k', hk'⟩ := hndvd'
  have hr'eq : r' = n / 2 * k' + 1 := by omega
  have hn2pos : 0 < n / 2 := by omega
  have hk'1 : 1 ≤ k' := by
    rcases Nat.eq_zero_or_pos k' with h0 | h
    · rw [h0, mul_zero] at hr'eq
      have := hr'.two_le
      omega
    · exact h
  have hk'8 : k' < 8 := by
    have hlt : n / 2 * k' + 1 < 8 * (n / 2) := by rw [← hr'eq]; exact hr'lt
    have h2 : n / 2 * k' < n / 2 * 8 := by
      have h1 : n / 2 * k' < 8 * (n / 2) := by omega
      have h8comm : 8 * (n / 2) = n / 2 * 8 := by ring
      omega
    exact (Nat.mul_lt_mul_left hn2pos).mp h2
  have hk'even : Even k' := by
    by_contra h
    have hk'odd : Odd k' := Nat.not_even_iff_odd.mp h
    have heven_r' : Even r' := by
      rw [hr'eq]
      exact (hn2odd.mul hk'odd).add_one
    rcases hr'.eq_two_or_odd' with h2 | hodd'
    · omega
    · exact absurd heven_r' (Nat.not_even_iff_odd.mpr hodd')
  have hk'cases : k' = 2 ∨ k' = 4 ∨ k' = 6 := by
    obtain ⟨t, ht⟩ := hk'even
    omega
  have hr'_mem : r' = n + 1 ∨ r' = 3 * n + 1 := by
    rcases hk'cases with h2 | h4 | h6
    · left
      rw [hr'eq, h2]
      omega
    · exfalso
      have hr'4 : r' = n * 2 + 1 := by
        rw [hr'eq, h4]
        omega
      have hrm1 : r' = m + 1 := by omega
      have h1 : orderOf (2 : ZMod (m + 1)) = n / 2 := by
        rw [← hrm1]
        exact hr'ord
      omega
    · right
      rw [hr'eq, h6]
      omega
  -- The two primes are distinct because their orders differ.
  have hne : r ≠ r' := by
    intro h
    have h1 : n = n / 2 := by
      have h2 := hrord
      have h3 := hr'ord
      rw [h] at h2
      omega
    omega
  have hmain : (n + 1).Prime ∧ (3 * n + 1).Prime ∧
      ((orderOf (2 : ZMod (n + 1)) = n ∧ orderOf (2 : ZMod (3 * n + 1)) = n / 2) ∨
        (orderOf (2 : ZMod (n + 1)) = n / 2 ∧ orderOf (2 : ZMod (3 * n + 1)) = n)) := by
    rcases hr_mem with hr1 | hr3
    · rcases hr'_mem with hr'1 | hr'3
      · exact absurd (hr1.trans hr'1.symm) hne
      · refine ⟨?_, ?_, Or.inl ⟨?_, ?_⟩⟩
        · rwa [hr1] at hr
        · rwa [hr'3] at hr'
        · rwa [hr1] at hrord
        · rwa [hr'3] at hr'ord
    · rcases hr'_mem with hr'1 | hr'3
      · refine ⟨?_, ?_, Or.inr ⟨?_, ?_⟩⟩
        · rwa [hr'1] at hr'
        · rwa [hr3] at hr
        · rwa [hr'1] at hr'ord
        · rwa [hr3] at hrord
      · exact absurd (hr3.trans hr'3.symm) hne
  have hn4 : n / 2 = m / 4 := by
    rw [hn_def, Nat.div_div_eq_div_mul]
  rw [← hn4]
  exact hmain

/-- **Three primes in AP** (corollary of V2): under the same hypotheses,
`m/2 + 1`, `m + 1` and `3m/2 + 1` are all prime (an arithmetic progression of
common difference `m/2`).  The middle term is prime because `m ∈ R`. -/
theorem three_primes_ap_of_residual_failure_mod_eight_four {m i : ℕ}
    (hm : 20 ≤ m) (hres : MersenneResidual m) (h8 : m % 8 = 4)
    (hfail : Nat.maxPrimeFac (2 ^ m - 1) ≤ m + i) (him : i < m) :
    (m / 2 + 1).Prime ∧ (m + 1).Prime ∧ (3 * (m / 2) + 1).Prime := by
  obtain ⟨hp1, hp3, -⟩ :=
    prime_and_orders_of_residual_failure_mod_eight_four hm hres h8 hfail him
  obtain ⟨-, hq, -⟩ := hres
  exact ⟨hp1, hq, hp3⟩

/-! ## 3. Mod-16 refinement -/

/-- **Mod-16 refinement at `m ≡ 4 (mod 16)`** (wave-21 V2, refinement).

Under failure, V2 gives complementary orders `{n, n/2}` at `n + 1` and
`3n + 1` (`n = m/2 ≡ 2 mod 8`, so `n + 1 ≡ 3 mod 8`).  If the order at
`n + 1` were `n/2 = ((n+1) - 1)/2`, then `2^((n+1)/2) = 1` and Euler's
criterion makes `2` a square mod `n + 1`, forcing `n + 1 ≡ 1, 7 (mod 8)`.
Hence the order at `n + 1` is `n` (so `Gen(m/2)` holds) and the order at
`3n + 1` is `n/2 = m/4`. -/
theorem gen_half_and_order_of_residual_failure_mod_sixteen_four {m i : ℕ}
    (hm : 20 ≤ m) (hres : MersenneResidual m) (h16 : m % 16 = 4)
    (hfail : Nat.maxPrimeFac (2 ^ m - 1) ≤ m + i) (him : i < m) :
    (m / 2 + 1).Prime ∧ orderOf (2 : ZMod (m / 2 + 1)) = m / 2 ∧
      (3 * (m / 2) + 1).Prime ∧ orderOf (2 : ZMod (3 * (m / 2) + 1)) = m / 4 := by
  have h8 : m % 8 = 4 := by
    have h := Nat.mod_mod_of_dvd m (by norm_num : 8 ∣ 16)
    rw [← h, h16]
  obtain ⟨hp1, hp3, hdich⟩ :=
    prime_and_orders_of_residual_failure_mod_eight_four hm hres h8 hfail him
  set n := m / 2 with hn_def
  have hn8 : n % 8 = 2 := by
    have hm2n : m = 2 * n := by omega
    have h1 : (2 * n) % 16 = 4 := by rw [← hm2n]; exact h16
    have h2 : (2 * n) % 16 = 2 * (n % 8) := by
      rw [show (16 : ℕ) = 2 * 8 by norm_num, Nat.mul_mod_mul_left]
    rw [h2] at h1
    omega
  have hn4 : n / 2 = m / 4 := by
    rw [hn_def, Nat.div_div_eq_div_mul]
  have hnot : orderOf (2 : ZMod (n + 1)) ≠ n / 2 := by
    intro hord2
    have : Fact (n + 1).Prime := ⟨hp1⟩
    have h2ne0 : (2 : ZMod (n + 1)) ≠ 0 := by
      intro hz
      have hdvd : n + 1 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (n + 1)).mp (by simpa using hz)
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      have := hp1.two_le
      omega
    have hhalf : (n + 1) / 2 = n / 2 := by omega
    have hpow : (2 : ZMod (n + 1)) ^ ((n + 1) / 2) = 1 := by
      have h1 := pow_orderOf_eq_one (2 : ZMod (n + 1))
      rw [hord2] at h1
      rwa [← hhalf] at h1
    have hsq : IsSquare (2 : ZMod (n + 1)) := (ZMod.euler_criterion (n + 1) h2ne0).mpr hpow
    rcases (ZMod.exists_sq_eq_two_iff (p := n + 1) (by omega : n + 1 ≠ 2)).mp hsq with h1 | h7
    · omega
    · omega
  rcases hdich with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨hp1, h1, hp3, h2⟩
  · rw [← hn4] at h1
    exact absurd h1 hnot

/-- **Mod-16 refinement at `m ≡ 12 (mod 16)`** (wave-21 V2, refinement).

Now `n = m/2 ≡ 6 mod 8`, so `n + 1 ≡ 7 mod 8`.  If the order at `n + 1` were
`n = (n+1) - 1`, the thinning lemma would give `n + 1 ≡ 3, 5 (mod 8)`.
Hence the order at `n + 1` is `n/2 = m/4` and the order at `3n + 1` is
`n = m/2` (the opposite assignment to the `m ≡ 4 (mod 16)` case). -/
theorem orders_of_residual_failure_mod_sixteen_twelve {m i : ℕ}
    (hm : 20 ≤ m) (hres : MersenneResidual m) (h16 : m % 16 = 12)
    (hfail : Nat.maxPrimeFac (2 ^ m - 1) ≤ m + i) (him : i < m) :
    (m / 2 + 1).Prime ∧ orderOf (2 : ZMod (m / 2 + 1)) = m / 4 ∧
      (3 * (m / 2) + 1).Prime ∧ orderOf (2 : ZMod (3 * (m / 2) + 1)) = m / 2 := by
  have h8 : m % 8 = 4 := by
    have h := Nat.mod_mod_of_dvd m (by norm_num : 8 ∣ 16)
    rw [← h, h16]
  obtain ⟨hp1, hp3, hdich⟩ :=
    prime_and_orders_of_residual_failure_mod_eight_four hm hres h8 hfail him
  set n := m / 2 with hn_def
  have hn8 : n % 8 = 6 := by
    have hm2n : m = 2 * n := by omega
    have h1 : (2 * n) % 16 = 12 := by rw [← hm2n]; exact h16
    have h2 : (2 * n) % 16 = 2 * (n % 8) := by
      rw [show (16 : ℕ) = 2 * 8 by norm_num, Nat.mul_mod_mul_left]
    rw [h2] at h1
    omega
  have hnot : orderOf (2 : ZMod (n + 1)) ≠ n := by
    intro hord1
    have hq2 : n + 1 ≠ 2 := by omega
    have h := prime_mod_eight_of_orderOf_eq_sub_one hp1 hq2 (q := n + 1) (by omega)
    omega
  rcases hdich with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd h1 hnot
  · exact ⟨hp1, h1, hp3, h2⟩

/-! ## 4. The strengthened restricted barrier -/

/-- **AP-dichotomy residual set**: `m ∈ R`, `m ≡ 4 (mod 8)`, `m/2 + 1` and
`3m/2 + 1` prime with complementary orders `{m/2, m/4}`.  By
`prime_and_orders_of_residual_failure_mod_eight_four`, any barrier failure at
`m ≥ 20` lands in this set. -/
def MersenneResidualAP (m : ℕ) : Prop :=
  MersenneResidual m ∧ m % 8 = 4 ∧
    (m / 2 + 1).Prime ∧ (3 * (m / 2) + 1).Prime ∧
      ((orderOf (2 : ZMod (m / 2 + 1)) = m / 2 ∧
          orderOf (2 : ZMod (3 * (m / 2) + 1)) = m / 4) ∨
        (orderOf (2 : ZMod (m / 2 + 1)) = m / 4 ∧
          orderOf (2 : ZMod (3 * (m / 2) + 1)) = m / 2))

/-- **The Mersenne barrier is equivalent to its restriction to the AP set**
(wave-21 V2, item 3).

Forward is monotonicity.  Backward: on the restricted class `m ≡ 4 (mod 8)`,
`m ∈ R`, either `MersenneResidualAP m` holds (then the AP-restricted
hypothesis applies), or it fails; but any barrier failure at `m ≥ 20` would
*produce* `MersenneResidualAP m` by V2, so there is no failure either.  The
`m ≡ 2 (mod 8)` class is V1 (`mersenneMaxPrimeFacHyp_iff_restricted268`). -/
theorem mersenneMaxPrimeFacHyp_iff_restrictedAP269 :
    MersenneMaxPrimeFacHyp ↔
      ∀ i : ℕ, ∃ B : ℕ, ∀ m : ℕ, B ≤ m → 3 ≤ m → MersenneResidualAP m →
        m + i < Nat.maxPrimeFac (2 ^ m - 1) := by
  constructor
  · intro h i
    obtain ⟨B, hB⟩ := h i
    exact ⟨B, fun m hBm hm3 _ => hB m hBm hm3⟩
  · intro h
    refine (mersenneMaxPrimeFacHyp_iff_restricted268).mpr ?_
    intro i
    obtain ⟨B, hB⟩ := h i
    refine ⟨max (max B (i + 1)) 20, fun m hm hm3 hres h8 => ?_⟩
    have hm20 : 20 ≤ m := by omega
    have him : i < m := by omega
    by_cases hAP : MersenneResidualAP m
    · exact hB m (by omega) hm3 hAP
    · by_contra hcon
      push Not at hcon
      have hmain :=
        prime_and_orders_of_residual_failure_mod_eight_four hm20 hres h8 hcon him
      exact hAP ⟨hres, h8, hmain⟩

end ProofGen.Erdos479
