module

public import ProofGen.Erdos479.Phase251SignedFour
public import ProofGen.Erdos479.Phase237SignedEquid2
public import ProofGen.Erdos479.Phase168TerminalRepair

/-!
# Erdős Problem 479: Phase 252 — the threshold at `k = 4`, exactly

## Scope

`SignedFourThreshold251 p` (`Phase251SignedFour.lean`) is the per-prime statement
`p admissible → m_p = ω_p / φ(ord_p(4)) < 1` to which `SignedEquidPositive237 4`
is reduced.  This file determines its exact behaviour on `p ≤ 73` and records
precisely why no size bound in the tree can prove it eventually.

1. **Exact values (§2–§4).**  For every odd prime `p ≤ 73` the value `m_p` is
   computed exactly: the retained divisors `{q > p : q ∤ ord_p(4), q ∣ 4^p − 4}`
   are determined as an explicit finite set, and `φ(ord_p(4))` is evaluated.
   The resulting failure set is exactly
   `SignedFourBadUpTo73252 = {3, 5, 13, 17, 31, 43, 73}` (§5).  The values
   include the memo values `m_31 = 5/4` and `m_73 = 3/2`
   (`research/wave9/WALL_SIGNED2.md` §2 idea 1).  Exact evaluation at `p = 73`
   needs the primality of `487824887233`; it is certified here by an order
   certificate (`orderOf 5 = 2^6·3^5·1091·28751`, §3), as are six further
   large prime divisors.
2. **The size-bound no-go (§6).**  The tree gives
   `m_p ≤ ω_p ≤ log_{p+1}(4^p + 4)` (`omegaFour_le_log168` plus `φ ≥ 1`).
   That upper bound *diverges* (`tendsto_logBound252`), so no argument of the
   available shape can ever produce `m_p < 1` eventually: the exact threshold
   cannot be reached from the size bounds.  (The memo's sharper asymptotic
   `p / (log p)^{3/2}` additionally uses `φ(n) ≥ √(n/2)`; the coarse bound
   already diverges, so it is not needed.)
3. **`SignedFourFiniteCheck252` (§5).**  The finite check that this phase
   closes: on the finite set `{p ≤ 73}`, the threshold holds exactly off
   `SignedFourBadUpTo73252`.

## What remains open (never claimed here)

`SignedFourTail252 : ∀ p, 73 < p → m_p < 1` (the threshold beyond the last
verified failure) is **not proved**: no argument in the tree bounds `m_p` near
`1` for large `p`, and the exact values show the threshold is not a
`∀`-statement (`m_13 = m_17 = m_43 = 1`, `m_31 = 5/4`, `m_73 = 3/2`).  Erdős 479
remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. Reusable tools: order criterion, primality certificates, prime sets -/

/-- **Order criterion.**  If `x ^ n = 1`, every prime divisor of `n` lies in
`s`, and `x ^ (n / r) ≠ 1` for `r ∈ s` with `r ∣ n`, then `orderOf x = n`.

Indeed if `x ^ m = 1` with `0 < m < n` then `orderOf x` divides both `m` and
`n`; for a prime `r ∣ n / orderOf x` one gets `orderOf x ∣ n / r`, hence
`x ^ (n / r) = 1`, contradiction. -/
theorem orderOf_eq_of_prime_set252 {G : Type*} [Monoid G] {x : G} {n : ℕ}
    {s : Finset ℕ} (hn : 0 < n) (hpow : x ^ n = 1)
    (hs : ∀ r, r.Prime → r ∣ n → r ∈ s)
    (hne : ∀ r ∈ s, r ∣ n → x ^ (n / r) ≠ 1) : orderOf x = n := by
  rw [orderOf_eq_iff hn]
  refine ⟨hpow, ?_⟩
  intro m hm hmpos hxm
  have hdvdm : orderOf x ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hxm
  have hdvdn : orderOf x ∣ n := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have hdle : orderOf x ≤ m := Nat.le_of_dvd hmpos hdvdm
  have hdlt : orderOf x < n := lt_of_le_of_lt hdle hm
  have hq : n / orderOf x ≠ 1 := by
    intro h1
    have hn' : n = orderOf x := by
      rw [Nat.eq_mul_of_div_eq_right hdvdn h1, mul_one]
    omega
  obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hq
  have hrdn : r ∣ n := hrd.trans (Nat.div_dvd_of_dvd hdvdn)
  have hd_dvd_nr : orderOf x ∣ n / r := by
    have h1 : n / r = orderOf x * (n / orderOf x / r) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hdvdn]
      rw [Nat.mul_div_assoc _ hrd]
    rw [h1]
    exact dvd_mul_right _ _
  have h2 : x ^ (n / r) = 1 := by
    have h3 : n / r = orderOf x * (n / r / orderOf x) :=
      (Nat.mul_div_cancel' hd_dvd_nr).symm
    rw [h3, pow_mul, pow_orderOf_eq_one, one_pow]
  exact hne r (hs r hrp hrdn) hrdn h2

/-- **Primality from a full-order element** (Lucas-style): if `2 < q`, `g` is
coprime to `q`, and `orderOf (g : ZMod q) = q − 1`, then `q` is prime.

Indeed `q − 1 ∣ φ(q) ≤ q − 1`, so `φ(q) = q − 1` and `q` is prime
(`Nat.totient_eq_iff_prime`). -/
theorem prime_of_orderOf_zmod_eq_pred252 {q g : ℕ} (hq : 2 < q)
    (hg : Nat.Coprime g q) (h : orderOf (g : ZMod q) = q - 1) : q.Prime := by
  have hq0 : NeZero q := ⟨by omega⟩
  have hcoe : ((ZMod.unitOfCoprime g hg : (ZMod q)ˣ) : ZMod q) = (g : ZMod q) :=
    ZMod.coe_unitOfCoprime g hg
  have hu : orderOf (ZMod.unitOfCoprime g hg) = q - 1 := by
    rw [← orderOf_units (y := ZMod.unitOfCoprime g hg), hcoe, h]
  have hdvd : q - 1 ∣ Nat.totient q := by
    rw [← hu]
    have hcard : orderOf (ZMod.unitOfCoprime g hg) ∣ Fintype.card (ZMod q)ˣ :=
      orderOf_dvd_card
    rwa [ZMod.card_units_eq_totient] at hcard
  have hlt : Nat.totient q < q := Nat.totient_lt q (by omega)
  have hpos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have heq : Nat.totient q = q - 1 := le_antisymm (by omega) (Nat.le_of_dvd hpos hdvd)
  exact (Nat.totient_eq_iff_prime (by omega)).mp heq

/-- A prime dividing a finite product of primes is one of the factors. -/
theorem prime_mem_of_dvd_prod252 {q : ℕ} (hq : q.Prime) {s : Finset ℕ}
    (hs : ∀ a ∈ s, a.Prime) (h : q ∣ ∏ a ∈ s, a) : q ∈ s := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd (Nat.eq_one_of_dvd_one h) hq.ne_one
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat] at h
    rcases hq.dvd_mul.mp h with h' | h'
    · have ha : a.Prime := hs a (Finset.mem_insert_self a t)
      have hqa : q = a := (Nat.prime_dvd_prime_iff_eq hq ha).mp h'
      exact hqa ▸ Finset.mem_insert_self a t
    · exact Finset.mem_insert_of_mem
        (ih (fun b hb => hs b (Finset.mem_insert_of_mem hb)) h')

/-- Same for a product of prime powers `∏ a ∈ s, a ^ e a`. -/
theorem prime_mem_of_dvd_prod_prime_pow252 {r : ℕ} (hr : r.Prime) {s : Finset ℕ}
    (hs : ∀ a ∈ s, a.Prime) {e : ℕ → ℕ} (h : r ∣ ∏ a ∈ s, a ^ e a) : r ∈ s := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd (Nat.eq_one_of_dvd_one h) hr.ne_one
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat] at h
    rcases hr.dvd_mul.mp h with h' | h'
    · have ha : a.Prime := hs a (Finset.mem_insert_self a t)
      have hra : r = a := (Nat.prime_dvd_prime_iff_eq hr ha).mp (hr.dvd_of_dvd_pow h')
      exact hra ▸ Finset.mem_insert_self a t
    · exact Finset.mem_insert_of_mem
        (ih (fun b hb => hs b (Finset.mem_insert_of_mem hb)) h')

/-- If a prime divides `∏ a ∈ t, a` with all `a ∈ t` prime and `≤ p`, then
`r ≤ p`. -/
theorem le_of_prime_dvd_prod252 {r p : ℕ} (hr : r.Prime) {t : Finset ℕ}
    (ht : ∀ a ∈ t, a.Prime) (htp : ∀ a ∈ t, a ≤ p)
    (h : r ∣ ∏ a ∈ t, a) : r ≤ p :=
  htp r (prime_mem_of_dvd_prod252 hr ht h)

/-- **Exact retained-divisor set at `k = 4`.**  Suppose
`4^p − 4 = c · ∏_{a∈s} a` where every prime factor of `c` is `≤ p`, every
`a ∈ s` is prime, `> p`, and not a divisor of `ord_p(4)`.  Then
`bigPrimeDivsFour 4 p = s`.

Every prime `q > p` dividing `4^p − 4` is coprime to `c` (all its prime factors
are `≤ p < q`), hence divides `∏_{a∈s} a` and is one of the `a`; conversely
each `a ∈ s` is a retained divisor by construction. -/
theorem bigPrimeDivsFour_eq252 {p : ℕ} (hp : p ∈ admissibleFourPrimes (4 : ℤ))
    {c : ℕ} {s : Finset ℕ}
    (hN : (4 : ℕ) ^ p - 4 = c * ∏ a ∈ s, a)
    (hc : ∀ r, r.Prime → r ∣ c → r ≤ p)
    (hs : ∀ a ∈ s, a.Prime) (hgt : ∀ a ∈ s, p < a)
    (hnd : ∀ a ∈ s, ¬ a ∣ ordFour p) :
    bigPrimeDivsFour (4 : ℤ) p = s := by
  have hp2 : 2 < p := (mem_admissibleFourPrimes_four237.mp hp).2
  have h4le : 4 ≤ (4 : ℕ) ^ p := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcast : (((4 : ℕ) ^ p - 4 : ℕ) : ℤ) = (4 : ℤ) ^ p - 4 := by
    rw [Nat.cast_sub h4le]
    push_cast
    ring
  have hN0 : (4 : ℤ) ^ p - 4 ≠ 0 := by
    have hlt : (4 : ℤ) < (4 : ℤ) ^ p := lt_self_pow₀ (by norm_num) (by omega)
    linarith
  ext q
  rw [mem_bigPrimeDivsFour_iff hN0]
  constructor
  · rintro ⟨hqprime, hqgt, hqnd, hqdvd⟩
    have hqN : q ∣ (4 : ℕ) ^ p - 4 := by
      have hZ : (q : ℤ) ∣ (((4 : ℕ) ^ p - 4 : ℕ) : ℤ) := by
        rwa [hcast]
      exact_mod_cast hZ
    rw [hN] at hqN
    have hcop : q.Coprime c := by
      rw [hqprime.coprime_iff_not_dvd]
      intro hqc
      exact absurd (hc q hqprime hqc) (by omega)
    exact prime_mem_of_dvd_prod252 hqprime hs (hcop.dvd_of_dvd_mul_left hqN)
  · intro hqs
    refine ⟨hs q hqs, hgt q hqs, hnd q hqs, ?_⟩
    have hqN : q ∣ (4 : ℕ) ^ p - 4 := by
      rw [hN]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hqs) c
    have hZ : (q : ℤ) ∣ (4 : ℤ) ^ p - 4 := by
      rw [← hcast]
      exact_mod_cast hqN
    exact hZ

/-! ## 2. The order `ord_p(4)` for every prime `p ≤ 73` -/

theorem ordFour_eleven252 : ordFour 11 = 5 := by
  unfold ordFour
  rw [orderOf_eq_iff (by norm_num : 0 < 5)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem ordFour_seventeen252 : ordFour 17 = 4 := by
  unfold ordFour
  rw [orderOf_eq_iff (by norm_num : 0 < 4)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem ordFour_nineteen252 : ordFour 19 = 9 := by
  unfold ordFour
  rw [orderOf_eq_iff (by norm_num : 0 < 9)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem ordFour_twentyThree252 : ordFour 23 = 11 := by
  unfold ordFour
  rw [orderOf_eq_iff (by norm_num : 0 < 11)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem ordFour_twentyNine252 : ordFour 29 = 14 := by
  unfold ordFour
  rw [orderOf_eq_iff (by norm_num : 0 < 14)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem ordFour_thirtyOne252 : ordFour 31 = 5 := by
  unfold ordFour
  rw [orderOf_eq_iff (by norm_num : 0 < 5)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem ordFour_thirtySeven252 : ordFour 37 = 18 := by
  unfold ordFour
  rw [orderOf_eq_iff (by norm_num : 0 < 18)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem ordFour_fortyOne252 : ordFour 41 = 10 := by
  unfold ordFour
  rw [orderOf_eq_iff (by norm_num : 0 < 10)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem ordFour_fortyThree252 : ordFour 43 = 7 := by
  unfold ordFour
  rw [orderOf_eq_iff (by norm_num : 0 < 7)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem ordFour_fortySeven252 : ordFour 47 = 23 := by
  unfold ordFour
  rw [orderOf_eq_iff (by norm_num : 0 < 23)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem ordFour_fiftyThree252 : ordFour 53 = 26 := by
  unfold ordFour
  rw [orderOf_eq_iff (by norm_num : 0 < 26)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem ordFour_fiftyNine252 : ordFour 59 = 29 := by
  unfold ordFour
  rw [orderOf_eq_iff (by norm_num : 0 < 29)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem ordFour_sixtyOne252 : ordFour 61 = 30 := by
  unfold ordFour
  rw [orderOf_eq_iff (by norm_num : 0 < 30)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem ordFour_sixtySeven252 : ordFour 67 = 33 := by
  unfold ordFour
  rw [orderOf_eq_iff (by norm_num : 0 < 33)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem ordFour_seventyOne252 : ordFour 71 = 35 := by
  unfold ordFour
  rw [orderOf_eq_iff (by norm_num : 0 < 35)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem ordFour_seventyThree252 : ordFour 73 = 9 := by
  unfold ordFour
  rw [orderOf_eq_iff (by norm_num : 0 < 9)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-! ## 3. Primality certificates for the large prime divisors -/

/-- `487824887233` is prime: `5` has full order `487824887233 - 1 = 487824887232` modulo it, and
`487824887232 = 2^6 · 3^5 · 1091 · 28751`. -/
theorem prime_487824887233_252 : Nat.Prime 487824887233 := by
  refine prime_of_orderOf_zmod_eq_pred252 (q := 487824887233) (g := 5) (by norm_num) (by decide) ?_
  refine orderOf_eq_of_prime_set252 (x := (5 : ZMod 487824887233)) (s := {2, 3, 1091, 28751})
    (hn := by norm_num) (hpow := by decide) ?_ ?_
  · intro r hr hrd
    have hprod : (487824887233 - 1 : ℕ) =
        ∏ a ∈ ({2, 3, 1091, 28751} : Finset ℕ), a ^ (if a = 2 then 6 else if a = 3 then 5 else if a = 1091 then 1 else if a = 28751 then 1 else 0) := by norm_num
    rw [hprod] at hrd
    exact prime_mem_of_dvd_prod_prime_pow252 hr (fun a ha => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> norm_num) hrd
  · intro r hr hrd
    have hr' : r = 2 ∨ r = 3 ∨ r = 1091 ∨ r = 28751 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hr
    rcases hr' with rfl | rfl | rfl | rfl <;> decide

/-- `4278255361` is prime: `23` has full order `4278255361 - 1 = 4278255360` modulo it, and
`4278255360 = 2^8 · 3 · 5 · 17 · 65537`. -/
theorem prime_4278255361_252 : Nat.Prime 4278255361 := by
  refine prime_of_orderOf_zmod_eq_pred252 (q := 4278255361) (g := 23) (by norm_num) (by decide) ?_
  refine orderOf_eq_of_prime_set252 (x := (23 : ZMod 4278255361)) (s := {2, 3, 5, 17, 65537})
    (hn := by norm_num) (hpow := by decide) ?_ ?_
  · intro r hr hrd
    have hprod : (4278255361 - 1 : ℕ) =
        ∏ a ∈ ({2, 3, 5, 17, 65537} : Finset ℕ), a ^ (if a = 2 then 8 else if a = 3 then 1 else if a = 5 then 1 else if a = 17 then 1 else if a = 65537 then 1 else 0) := by norm_num
    rw [hprod] at hrd
    exact prime_mem_of_dvd_prod_prime_pow252 hr (fun a ha => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num) hrd
  · intro r hr hrd
    have hr' : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 17 ∨ r = 65537 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hr
    rcases hr' with rfl | rfl | rfl | rfl | rfl <;> decide

/-- `308761441` is prime: `17` has full order `308761441 - 1 = 308761440` modulo it, and
`308761440 = 2^5 · 3 · 5 · 13 · 49481`. -/
theorem prime_308761441_252 : Nat.Prime 308761441 := by
  refine prime_of_orderOf_zmod_eq_pred252 (q := 308761441) (g := 17) (by norm_num) (by decide) ?_
  refine orderOf_eq_of_prime_set252 (x := (17 : ZMod 308761441)) (s := {2, 3, 5, 13, 49481})
    (hn := by norm_num) (hpow := by decide) ?_ ?_
  · intro r hr hrd
    have hprod : (308761441 - 1 : ℕ) =
        ∏ a ∈ ({2, 3, 5, 13, 49481} : Finset ℕ), a ^ (if a = 2 then 5 else if a = 3 then 1 else if a = 5 then 1 else if a = 13 then 1 else if a = 49481 then 1 else 0) := by norm_num
    rw [hprod] at hrd
    exact prime_mem_of_dvd_prod_prime_pow252 hr (fun a ha => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num) hrd
  · intro r hr hrd
    have hr' : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 13 ∨ r = 49481 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hr
    rcases hr' with rfl | rfl | rfl | rfl | rfl <;> decide

/-- `107367629` is prime: `3` has full order `107367629 - 1 = 107367628` modulo it, and
`107367628 = 2^2 · 29 · 113 · 8191`. -/
theorem prime_107367629_252 : Nat.Prime 107367629 := by
  refine prime_of_orderOf_zmod_eq_pred252 (q := 107367629) (g := 3) (by norm_num) (by decide) ?_
  refine orderOf_eq_of_prime_set252 (x := (3 : ZMod 107367629)) (s := {2, 29, 113, 8191})
    (hn := by norm_num) (hpow := by decide) ?_ ?_
  · intro r hr hrd
    have hprod : (107367629 - 1 : ℕ) =
        ∏ a ∈ ({2, 29, 113, 8191} : Finset ℕ), a ^ (if a = 2 then 2 else if a = 29 then 1 else if a = 113 then 1 else if a = 8191 then 1 else 0) := by norm_num
    rw [hprod] at hrd
    exact prime_mem_of_dvd_prod_prime_pow252 hr (fun a ha => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> norm_num) hrd
  · intro r hr hrd
    have hr' : r = 2 ∨ r = 29 ∨ r = 113 ∨ r = 8191 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hr
    rcases hr' with rfl | rfl | rfl | rfl <;> decide

/-- `536903681` is prime: `7` has full order `536903681 - 1 = 536903680` modulo it, and
`536903680 = 2^15 · 5 · 29 · 113`. -/
theorem prime_536903681_252 : Nat.Prime 536903681 := by
  refine prime_of_orderOf_zmod_eq_pred252 (q := 536903681) (g := 7) (by norm_num) (by decide) ?_
  refine orderOf_eq_of_prime_set252 (x := (7 : ZMod 536903681)) (s := {2, 5, 29, 113})
    (hn := by norm_num) (hpow := by decide) ?_ ?_
  · intro r hr hrd
    have hprod : (536903681 - 1 : ℕ) =
        ∏ a ∈ ({2, 5, 29, 113} : Finset ℕ), a ^ (if a = 2 then 15 else if a = 5 then 1 else if a = 29 then 1 else if a = 113 then 1 else 0) := by norm_num
    rw [hprod] at hrd
    exact prime_mem_of_dvd_prod_prime_pow252 hr (fun a ha => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> norm_num) hrd
  · intro r hr hrd
    have hr' : r = 2 ∨ r = 5 ∨ r = 29 ∨ r = 113 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hr
    rcases hr' with rfl | rfl | rfl | rfl <;> decide

/-- `4562284561` is prime: `11` has full order `4562284561 - 1 = 4562284560` modulo it, and
`4562284560 = 2^4 · 3 · 5 · 17 · 19 · 229 · 257`. -/
theorem prime_4562284561_252 : Nat.Prime 4562284561 := by
  refine prime_of_orderOf_zmod_eq_pred252 (q := 4562284561) (g := 11) (by norm_num) (by decide) ?_
  refine orderOf_eq_of_prime_set252 (x := (11 : ZMod 4562284561)) (s := {2, 3, 5, 17, 19, 229, 257})
    (hn := by norm_num) (hpow := by decide) ?_ ?_
  · intro r hr hrd
    have hprod : (4562284561 - 1 : ℕ) =
        ∏ a ∈ ({2, 3, 5, 17, 19, 229, 257} : Finset ℕ), a ^ (if a = 2 then 4 else if a = 3 then 1 else if a = 5 then 1 else if a = 17 then 1 else if a = 19 then 1 else if a = 229 then 1 else if a = 257 then 1 else 0) := by norm_num
    rw [hprod] at hrd
    exact prime_mem_of_dvd_prod_prime_pow252 hr (fun a ha => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hrd
  · intro r hr hrd
    have hr' : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 17 ∨ r = 19 ∨ r = 229 ∨ r = 257 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hr
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `47392381` is prime: `6` has full order `47392381 - 1 = 47392380` modulo it, and
`47392380 = 2^2 · 3^2 · 5 · 7 · 29 · 1297`. -/
theorem prime_47392381_252 : Nat.Prime 47392381 := by
  refine prime_of_orderOf_zmod_eq_pred252 (q := 47392381) (g := 6) (by norm_num) (by decide) ?_
  refine orderOf_eq_of_prime_set252 (x := (6 : ZMod 47392381)) (s := {2, 3, 5, 7, 29, 1297})
    (hn := by norm_num) (hpow := by decide) ?_ ?_
  · intro r hr hrd
    have hprod : (47392381 - 1 : ℕ) =
        ∏ a ∈ ({2, 3, 5, 7, 29, 1297} : Finset ℕ), a ^ (if a = 2 then 2 else if a = 3 then 2 else if a = 5 then 1 else if a = 7 then 1 else if a = 29 then 1 else if a = 1297 then 1 else 0) := by norm_num
    rw [hprod] at hrd
    exact prime_mem_of_dvd_prod_prime_pow252 hr (fun a ha => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hrd
  · intro r hr hrd
    have hr' : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 29 ∨ r = 1297 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hr
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `m_3 = 1`: the retained divisors of `4^3 - 4` are
`{5}`, and `φ(ord_3(4)) = φ(1) = 1`. -/
theorem mainTermFour_four_three252 : mainTermFour (4 : ℤ) 3 = 1 := by
  have hp : (3 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hset : bigPrimeDivsFour (4 : ℤ) 3 = {5} := by
    refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 12)
      (s := {5}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
    · intro r hr hrd
      have h2 : r ∣ ∏ a ∈ ({2, 3} : Finset ℕ), a :=
        hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
          (12 : ℕ) ∣ (∏ a ∈ ({2, 3} : Finset ℕ), a) ^ 3))
      exact le_of_prime_dvd_prod252 (p := 3) hr
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> norm_num)
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          omega)
        h2
    · intro a ha
      simp only [Finset.mem_singleton] at ha
      rcases ha with rfl <;> norm_num
    · intro a ha
      simp only [Finset.mem_singleton] at ha
      omega
    · intro a ha hd
      rw [ordFour_three237] at hd
      have hgt' : 3 < a := by
        simp only [Finset.mem_singleton] at ha
        omega
      have hale : a ≤ 1 := Nat.le_of_dvd (by norm_num) hd
      omega
  have homega : omegaFour (4 : ℤ) 3 = 1 := by
    unfold omegaFour
    rw [hset]
    decide
  have hφ : Nat.totient (ordFour 3) = 1 := by
    rw [ordFour_three237]
    decide
  unfold mainTermFour
  rw [homega, hφ]
  norm_num

/-- `m_5 = 1`: the retained divisors of `4^5 - 4` are
`{17}`, and `φ(ord_5(4)) = φ(2) = 1`. -/
theorem mainTermFour_four_five252 : mainTermFour (4 : ℤ) 5 = 1 := by
  have hp : (5 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hset : bigPrimeDivsFour (4 : ℤ) 5 = {17} := by
    refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 60)
      (s := {17}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
    · intro r hr hrd
      have h2 : r ∣ ∏ a ∈ ({2, 3, 5} : Finset ℕ), a :=
        hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
          (60 : ℕ) ∣ (∏ a ∈ ({2, 3, 5} : Finset ℕ), a) ^ 3))
      exact le_of_prime_dvd_prod252 (p := 5) hr
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          omega)
        h2
    · intro a ha
      simp only [Finset.mem_singleton] at ha
      rcases ha with rfl <;> norm_num
    · intro a ha
      simp only [Finset.mem_singleton] at ha
      omega
    · intro a ha hd
      rw [ordFour_five237] at hd
      have hgt' : 5 < a := by
        simp only [Finset.mem_singleton] at ha
        omega
      have hale : a ≤ 2 := Nat.le_of_dvd (by norm_num) hd
      omega
  have homega : omegaFour (4 : ℤ) 5 = 1 := by
    unfold omegaFour
    rw [hset]
    decide
  have hφ : Nat.totient (ordFour 5) = 1 := by
    rw [ordFour_five237]
    decide
  unfold mainTermFour
  rw [homega, hφ]
  norm_num

/-- `m_7 = 1 / 2`: the retained divisors of `4^7 - 4` are
`{13}`, and `φ(ord_7(4)) = φ(3) = 2`. -/
theorem mainTermFour_four_seven252 : mainTermFour (4 : ℤ) 7 = 1 / 2 := by
  have hp : (7 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hset : bigPrimeDivsFour (4 : ℤ) 7 = {13} := by
    refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 1260)
      (s := {13}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
    · intro r hr hrd
      have h2 : r ∣ ∏ a ∈ ({2, 3, 5, 7} : Finset ℕ), a :=
        hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
          (1260 : ℕ) ∣ (∏ a ∈ ({2, 3, 5, 7} : Finset ℕ), a) ^ 3))
      exact le_of_prime_dvd_prod252 (p := 7) hr
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          omega)
        h2
    · intro a ha
      simp only [Finset.mem_singleton] at ha
      rcases ha with rfl <;> norm_num
    · intro a ha
      simp only [Finset.mem_singleton] at ha
      omega
    · intro a ha hd
      rw [ordFour_seven237] at hd
      have hgt' : 7 < a := by
        simp only [Finset.mem_singleton] at ha
        omega
      have hale : a ≤ 3 := Nat.le_of_dvd (by norm_num) hd
      omega
  have homega : omegaFour (4 : ℤ) 7 = 1 := by
    unfold omegaFour
    rw [hset]
    decide
  have hφ : Nat.totient (ordFour 7) = 2 := by
    rw [ordFour_seven237]
    decide
  unfold mainTermFour
  rw [homega, hφ]
  norm_num

/-- `m_11 = 1 / 2`: the retained divisors of `4^11 - 4` are
`{31, 41}`, and `φ(ord_11(4)) = φ(5) = 4`. -/
theorem mainTermFour_four_eleven252 : mainTermFour (4 : ℤ) 11 = 1 / 2 := by
  have hp : (11 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hset : bigPrimeDivsFour (4 : ℤ) 11 = {31, 41} := by
    refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 3300)
      (s := {31, 41}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
    · intro r hr hrd
      have h2 : r ∣ ∏ a ∈ ({2, 3, 5, 11} : Finset ℕ), a :=
        hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
          (3300 : ℕ) ∣ (∏ a ∈ ({2, 3, 5, 11} : Finset ℕ), a) ^ 3))
      exact le_of_prime_dvd_prod252 (p := 11) hr
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          omega)
        h2
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · norm_num
      · norm_num
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    · intro a ha hd
      rw [ordFour_eleven252] at hd
      have hgt' : 11 < a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        omega
      have hale : a ≤ 5 := Nat.le_of_dvd (by norm_num) hd
      omega
  have homega : omegaFour (4 : ℤ) 11 = 2 := by
    unfold omegaFour
    rw [hset]
    decide
  have hφ : Nat.totient (ordFour 11) = 4 := by
    rw [ordFour_eleven252]
    decide
  unfold mainTermFour
  rw [homega, hφ]
  norm_num

/-- `m_17 = 1`: the retained divisors of `4^17 - 4` are
`{257, 65537}`, and `φ(ord_17(4)) = φ(4) = 2`. -/
theorem mainTermFour_four_seventeen252 : mainTermFour (4 : ℤ) 17 = 1 := by
  have hp : (17 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hset : bigPrimeDivsFour (4 : ℤ) 17 = {257, 65537} := by
    refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 1020)
      (s := {257, 65537}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
    · intro r hr hrd
      have h2 : r ∣ ∏ a ∈ ({2, 3, 5, 17} : Finset ℕ), a :=
        hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
          (1020 : ℕ) ∣ (∏ a ∈ ({2, 3, 5, 17} : Finset ℕ), a) ^ 3))
      exact le_of_prime_dvd_prod252 (p := 17) hr
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          omega)
        h2
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · norm_num
      · norm_num
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    · intro a ha hd
      rw [ordFour_seventeen252] at hd
      have hgt' : 17 < a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        omega
      have hale : a ≤ 4 := Nat.le_of_dvd (by norm_num) hd
      omega
  have homega : omegaFour (4 : ℤ) 17 = 2 := by
    unfold omegaFour
    rw [hset]
    decide
  have hφ : Nat.totient (ordFour 17) = 2 := by
    rw [ordFour_seventeen252]
    decide
  unfold mainTermFour
  rw [homega, hφ]
  norm_num

/-- `m_19 = 1 / 2`: the retained divisors of `4^19 - 4` are
`{37, 73, 109}`, and `φ(ord_19(4)) = φ(9) = 6`. -/
theorem mainTermFour_four_nineteen252 : mainTermFour (4 : ℤ) 19 = 1 / 2 := by
  have hp : (19 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hset : bigPrimeDivsFour (4 : ℤ) 19 = {37, 73, 109} := by
    refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 933660)
      (s := {37, 73, 109}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
    · intro r hr hrd
      have h2 : r ∣ ∏ a ∈ ({2, 3, 5, 7, 13, 19} : Finset ℕ), a :=
        hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
          (933660 : ℕ) ∣ (∏ a ∈ ({2, 3, 5, 7, 13, 19} : Finset ℕ), a) ^ 3))
      exact le_of_prime_dvd_prod252 (p := 19) hr
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          omega)
        h2
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    · intro a ha hd
      rw [ordFour_nineteen252] at hd
      have hgt' : 19 < a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        omega
      have hale : a ≤ 9 := Nat.le_of_dvd (by norm_num) hd
      omega
  have homega : omegaFour (4 : ℤ) 19 = 3 := by
    unfold omegaFour
    rw [hset]
    decide
  have hφ : Nat.totient (ordFour 19) = 6 := by
    rw [ordFour_nineteen252]
    decide
  unfold mainTermFour
  rw [homega, hφ]
  norm_num

/-- `m_23 = 2 / 5`: the retained divisors of `4^23 - 4` are
`{89, 397, 683, 2113}`, and `φ(ord_23(4)) = φ(11) = 10`. -/
theorem mainTermFour_four_twentyThree252 : mainTermFour (4 : ℤ) 23 = 2 / 5 := by
  have hp : (23 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hset : bigPrimeDivsFour (4 : ℤ) 23 = {89, 397, 683, 2113} := by
    refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 1380)
      (s := {89, 397, 683, 2113}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
    · intro r hr hrd
      have h2 : r ∣ ∏ a ∈ ({2, 3, 5, 23} : Finset ℕ), a :=
        hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
          (1380 : ℕ) ∣ (∏ a ∈ ({2, 3, 5, 23} : Finset ℕ), a) ^ 3))
      exact le_of_prime_dvd_prod252 (p := 23) hr
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          omega)
        h2
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    · intro a ha hd
      rw [ordFour_twentyThree252] at hd
      have hgt' : 23 < a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        omega
      have hale : a ≤ 11 := Nat.le_of_dvd (by norm_num) hd
      omega
  have homega : omegaFour (4 : ℤ) 23 = 4 := by
    unfold omegaFour
    rw [hset]
    decide
  have hφ : Nat.totient (ordFour 23) = 10 := by
    rw [ordFour_twentyThree252]
    decide
  unfold mainTermFour
  rw [homega, hφ]
  norm_num

/-- `m_29 = 2 / 3`: the retained divisors of `4^29 - 4` are
`{43, 113, 127, 15790321}`, and `φ(ord_29(4)) = φ(14) = 6`. -/
theorem mainTermFour_four_twentyNine252 : mainTermFour (4 : ℤ) 29 = 2 / 3 := by
  have hp : (29 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hset : bigPrimeDivsFour (4 : ℤ) 29 = {43, 113, 127, 15790321} := by
    refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 29580)
      (s := {43, 113, 127, 15790321}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
    · intro r hr hrd
      have h2 : r ∣ ∏ a ∈ ({2, 3, 5, 17, 29} : Finset ℕ), a :=
        hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
          (29580 : ℕ) ∣ (∏ a ∈ ({2, 3, 5, 17, 29} : Finset ℕ), a) ^ 3))
      exact le_of_prime_dvd_prod252 (p := 29) hr
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          omega)
        h2
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    · intro a ha hd
      rw [ordFour_twentyNine252] at hd
      have hgt' : 29 < a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        omega
      have hale : a ≤ 14 := Nat.le_of_dvd (by norm_num) hd
      omega
  have homega : omegaFour (4 : ℤ) 29 = 4 := by
    unfold omegaFour
    rw [hset]
    decide
  have hφ : Nat.totient (ordFour 29) = 6 := by
    rw [ordFour_twentyNine252]
    decide
  unfold mainTermFour
  rw [homega, hφ]
  norm_num

/-- `m_31 = 5 / 4`: the retained divisors of `4^31 - 4` are
`{41, 61, 151, 331, 1321}`, and `φ(ord_31(4)) = φ(5) = 4`. -/
theorem mainTermFour_four_thirtyOne252 : mainTermFour (4 : ℤ) 31 = 5 / 4 := by
  have hp : (31 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hset : bigPrimeDivsFour (4 : ℤ) 31 = {41, 61, 151, 331, 1321} := by
    refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 27927900)
      (s := {41, 61, 151, 331, 1321}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
    · intro r hr hrd
      have h2 : r ∣ ∏ a ∈ ({2, 3, 5, 7, 11, 13, 31} : Finset ℕ), a :=
        hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
          (27927900 : ℕ) ∣ (∏ a ∈ ({2, 3, 5, 7, 11, 13, 31} : Finset ℕ), a) ^ 3))
      exact le_of_prime_dvd_prod252 (p := 31) hr
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          omega)
        h2
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    · intro a ha hd
      rw [ordFour_thirtyOne252] at hd
      have hgt' : 31 < a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        omega
      have hale : a ≤ 5 := Nat.le_of_dvd (by norm_num) hd
      omega
  have homega : omegaFour (4 : ℤ) 31 = 5 := by
    unfold omegaFour
    rw [hset]
    decide
  have hφ : Nat.totient (ordFour 31) = 4 := by
    rw [ordFour_thirtyOne252]
    decide
  unfold mainTermFour
  rw [homega, hφ]
  norm_num

/-- `m_37 = 5 / 6`: the retained divisors of `4^37 - 4` are
`{73, 109, 241, 433, 38737}`, and `φ(ord_37(4)) = φ(18) = 6`. -/
theorem mainTermFour_four_thirtySeven252 : mainTermFour (4 : ℤ) 37 = 5 / 6 := by
  have hp : (37 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hset : bigPrimeDivsFour (4 : ℤ) 37 = {73, 109, 241, 433, 38737} := by
    refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 587272140)
      (s := {73, 109, 241, 433, 38737}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
    · intro r hr hrd
      have h2 : r ∣ ∏ a ∈ ({2, 3, 5, 7, 13, 17, 19, 37} : Finset ℕ), a :=
        hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
          (587272140 : ℕ) ∣ (∏ a ∈ ({2, 3, 5, 7, 13, 17, 19, 37} : Finset ℕ), a) ^ 3))
      exact le_of_prime_dvd_prod252 (p := 37) hr
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          omega)
        h2
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    · intro a ha hd
      rw [ordFour_thirtySeven252] at hd
      have hgt' : 37 < a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        omega
      have hale : a ≤ 18 := Nat.le_of_dvd (by norm_num) hd
      omega
  have homega : omegaFour (4 : ℤ) 37 = 5 := by
    unfold omegaFour
    rw [hset]
    decide
  have hφ : Nat.totient (ordFour 37) = 6 := by
    rw [ordFour_thirtySeven252]
    decide
  unfold mainTermFour
  rw [homega, hφ]
  norm_num

/-- `m_41 = 3 / 4`: the retained divisors of `4^41 - 4` are
`{257, 61681, 4278255361}`, and `φ(ord_41(4)) = φ(10) = 4`. -/
theorem mainTermFour_four_fortyOne252 : mainTermFour (4 : ℤ) 41 = 3 / 4 := by
  have hp : (41 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hset : bigPrimeDivsFour (4 : ℤ) 41 = {257, 61681, 4278255361} := by
    refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 71303100)
      (s := {257, 61681, 4278255361}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
    · intro r hr hrd
      have h2 : r ∣ ∏ a ∈ ({2, 3, 5, 11, 17, 31, 41} : Finset ℕ), a :=
        hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
          (71303100 : ℕ) ∣ (∏ a ∈ ({2, 3, 5, 11, 17, 31, 41} : Finset ℕ), a) ^ 3))
      exact le_of_prime_dvd_prod252 (p := 41) hr
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          omega)
        h2
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_4278255361_252
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    · intro a ha hd
      rw [ordFour_fortyOne252] at hd
      have hgt' : 41 < a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        omega
      have hale : a ≤ 10 := Nat.le_of_dvd (by norm_num) hd
      omega
  have homega : omegaFour (4 : ℤ) 41 = 3 := by
    unfold omegaFour
    rw [hset]
    decide
  have hφ : Nat.totient (ordFour 41) = 4 := by
    rw [ordFour_fortyOne252]
    decide
  unfold mainTermFour
  rw [homega, hφ]
  norm_num

/-- `m_43 = 1`: the retained divisors of `4^43 - 4` are
`{113, 127, 337, 1429, 5419, 14449}`, and `φ(ord_43(4)) = φ(7) = 6`. -/
theorem mainTermFour_four_fortyThree252 : mainTermFour (4 : ℤ) 43 = 1 := by
  have hp : (43 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hset : bigPrimeDivsFour (4 : ℤ) 43 = {113, 127, 337, 1429, 5419, 14449} := by
    refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 142981020)
      (s := {113, 127, 337, 1429, 5419, 14449}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
    · intro r hr hrd
      have h2 : r ∣ ∏ a ∈ ({2, 3, 5, 7, 13, 29, 43} : Finset ℕ), a :=
        hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
          (142981020 : ℕ) ∣ (∏ a ∈ ({2, 3, 5, 7, 13, 29, 43} : Finset ℕ), a) ^ 3))
      exact le_of_prime_dvd_prod252 (p := 43) hr
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          omega)
        h2
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    · intro a ha hd
      rw [ordFour_fortyThree252] at hd
      have hgt' : 43 < a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        omega
      have hale : a ≤ 7 := Nat.le_of_dvd (by norm_num) hd
      omega
  have homega : omegaFour (4 : ℤ) 43 = 6 := by
    unfold omegaFour
    rw [hset]
    decide
  have hφ : Nat.totient (ordFour 43) = 6 := by
    rw [ordFour_fortyThree252]
    decide
  unfold mainTermFour
  rw [homega, hφ]
  norm_num

/-- `m_47 = 3 / 11`: the retained divisors of `4^47 - 4` are
`{277, 1013, 1657, 30269, 178481, 2796203}`, and `φ(ord_47(4)) = φ(23) = 22`. -/
theorem mainTermFour_four_fortySeven252 : mainTermFour (4 : ℤ) 47 = 3 / 11 := by
  have hp : (47 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hset : bigPrimeDivsFour (4 : ℤ) 47 = {277, 1013, 1657, 30269, 178481, 2796203} := by
    refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 2820)
      (s := {277, 1013, 1657, 30269, 178481, 2796203}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
    · intro r hr hrd
      have h2 : r ∣ ∏ a ∈ ({2, 3, 5, 47} : Finset ℕ), a :=
        hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
          (2820 : ℕ) ∣ (∏ a ∈ ({2, 3, 5, 47} : Finset ℕ), a) ^ 3))
      exact le_of_prime_dvd_prod252 (p := 47) hr
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          omega)
        h2
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    · intro a ha hd
      rw [ordFour_fortySeven252] at hd
      have hgt' : 47 < a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        omega
      have hale : a ≤ 23 := Nat.le_of_dvd (by norm_num) hd
      omega
  have homega : omegaFour (4 : ℤ) 47 = 6 := by
    unfold omegaFour
    rw [hset]
    decide
  have hφ : Nat.totient (ordFour 47) = 22 := by
    rw [ordFour_fortySeven252]
    decide
  unfold mainTermFour
  rw [homega, hφ]
  norm_num

/-- `m_53 = 1 / 2`: the retained divisors of `4^53 - 4` are
`{157, 1613, 2731, 8191, 858001, 308761441}`, and `φ(ord_53(4)) = φ(26) = 12`. -/
theorem mainTermFour_four_fiftyThree252 : mainTermFour (4 : ℤ) 53 = 1 / 2 := by
  have hp : (53 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hset : bigPrimeDivsFour (4 : ℤ) 53 = {157, 1613, 2731, 8191, 858001, 308761441} := by
    refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 54060)
      (s := {157, 1613, 2731, 8191, 858001, 308761441}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
    · intro r hr hrd
      have h2 : r ∣ ∏ a ∈ ({2, 3, 5, 17, 53} : Finset ℕ), a :=
        hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
          (54060 : ℕ) ∣ (∏ a ∈ ({2, 3, 5, 17, 53} : Finset ℕ), a) ^ 3))
      exact le_of_prime_dvd_prod252 (p := 53) hr
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          omega)
        h2
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_308761441_252
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    · intro a ha hd
      rw [ordFour_fiftyThree252] at hd
      have hgt' : 53 < a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        omega
      have hale : a ≤ 26 := Nat.le_of_dvd (by norm_num) hd
      omega
  have homega : omegaFour (4 : ℤ) 53 = 6 := by
    unfold omegaFour
    rw [hset]
    decide
  have hφ : Nat.totient (ordFour 53) = 12 := by
    rw [ordFour_fiftyThree252]
    decide
  unfold mainTermFour
  rw [homega, hφ]
  norm_num

/-- `m_59 = 3 / 14`: the retained divisors of `4^59 - 4` are
`{233, 1103, 2089, 3033169, 107367629, 536903681}`, and `φ(ord_59(4)) = φ(29) = 28`. -/
theorem mainTermFour_four_fiftyNine252 : mainTermFour (4 : ℤ) 59 = 3 / 14 := by
  have hp : (59 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hset : bigPrimeDivsFour (4 : ℤ) 59 = {233, 1103, 2089, 3033169, 107367629, 536903681} := by
    refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 3540)
      (s := {233, 1103, 2089, 3033169, 107367629, 536903681}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
    · intro r hr hrd
      have h2 : r ∣ ∏ a ∈ ({2, 3, 5, 59} : Finset ℕ), a :=
        hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
          (3540 : ℕ) ∣ (∏ a ∈ ({2, 3, 5, 59} : Finset ℕ), a) ^ 3))
      exact le_of_prime_dvd_prod252 (p := 59) hr
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          omega)
        h2
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_107367629_252
      · exact prime_536903681_252
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    · intro a ha hd
      rw [ordFour_fiftyNine252] at hd
      have hgt' : 59 < a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        omega
      have hale : a ≤ 29 := Nat.le_of_dvd (by norm_num) hd
      omega
  have homega : omegaFour (4 : ℤ) 59 = 6 := by
    unfold omegaFour
    rw [hset]
    decide
  have hφ : Nat.totient (ordFour 59) = 28 := by
    rw [ordFour_fiftyNine252]
    decide
  unfold mainTermFour
  rw [homega, hφ]
  norm_num

/-- `m_61 = 3 / 4`: the retained divisors of `4^61 - 4` are
`{151, 241, 331, 1321, 61681, 4562284561}`, and `φ(ord_61(4)) = φ(30) = 8`. -/
theorem mainTermFour_four_sixtyOne252 : mainTermFour (4 : ℤ) 61 = 3 / 4 := by
  have hp : (61 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hset : bigPrimeDivsFour (4 : ℤ) 61 = {151, 241, 331, 1321, 61681, 4562284561} := by
    refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 1187410524300)
      (s := {151, 241, 331, 1321, 61681, 4562284561}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
    · intro r hr hrd
      have h2 : r ∣ ∏ a ∈ ({2, 3, 5, 7, 11, 13, 17, 31, 41, 61} : Finset ℕ), a :=
        hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
          (1187410524300 : ℕ) ∣ (∏ a ∈ ({2, 3, 5, 7, 11, 13, 17, 31, 41, 61} : Finset ℕ), a) ^ 3))
      exact le_of_prime_dvd_prod252 (p := 61) hr
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          omega)
        h2
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_4562284561_252
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    · intro a ha hd
      rw [ordFour_sixtyOne252] at hd
      have hgt' : 61 < a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        omega
      have hale : a ≤ 30 := Nat.le_of_dvd (by norm_num) hd
      omega
  have homega : omegaFour (4 : ℤ) 61 = 6 := by
    unfold omegaFour
    rw [hset]
    decide
  have hφ : Nat.totient (ordFour 61) = 8 := by
    rw [ordFour_sixtyOne252]
    decide
  unfold mainTermFour
  rw [homega, hφ]
  norm_num

/-- `m_67 = 2 / 5`: the retained divisors of `4^67 - 4` are
`{89, 397, 683, 2113, 20857, 312709, 599479, 4327489}`, and `φ(ord_67(4)) = φ(33) = 20`. -/
theorem mainTermFour_four_sixtySeven252 : mainTermFour (4 : ℤ) 67 = 2 / 5 := by
  have hp : (67 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hset : bigPrimeDivsFour (4 : ℤ) 67 = {89, 397, 683, 2113, 20857, 312709, 599479, 4327489} := by
    refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 25241580)
      (s := {89, 397, 683, 2113, 20857, 312709, 599479, 4327489}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
    · intro r hr hrd
      have h2 : r ∣ ∏ a ∈ ({2, 3, 5, 7, 13, 23, 67} : Finset ℕ), a :=
        hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
          (25241580 : ℕ) ∣ (∏ a ∈ ({2, 3, 5, 7, 13, 23, 67} : Finset ℕ), a) ^ 3))
      exact le_of_prime_dvd_prod252 (p := 67) hr
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          omega)
        h2
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    · intro a ha hd
      rw [ordFour_sixtySeven252] at hd
      have hgt' : 67 < a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        omega
      have hale : a ≤ 33 := Nat.le_of_dvd (by norm_num) hd
      omega
  have homega : omegaFour (4 : ℤ) 67 = 8 := by
    unfold omegaFour
    rw [hset]
    decide
  have hφ : Nat.totient (ordFour 67) = 20 := by
    rw [ordFour_sixtySeven252]
    decide
  unfold mainTermFour
  rw [homega, hφ]
  norm_num

/-- `m_71 = 7 / 24`: the retained divisors of `4^71 - 4` are
`{113, 127, 281, 86171, 122921, 7416361, 47392381}`, and `φ(ord_71(4)) = φ(35) = 24`. -/
theorem mainTermFour_four_seventyOne252 : mainTermFour (4 : ℤ) 71 = 7 / 24 := by
  have hp : (71 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hset : bigPrimeDivsFour (4 : ℤ) 71 = {113, 127, 281, 86171, 122921, 7416361, 47392381} := by
    refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 371350739100)
      (s := {113, 127, 281, 86171, 122921, 7416361, 47392381}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
    · intro r hr hrd
      have h2 : r ∣ ∏ a ∈ ({2, 3, 5, 11, 29, 31, 41, 43, 71} : Finset ℕ), a :=
        hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
          (371350739100 : ℕ) ∣ (∏ a ∈ ({2, 3, 5, 11, 29, 31, 41, 43, 71} : Finset ℕ), a) ^ 3))
      exact le_of_prime_dvd_prod252 (p := 71) hr
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          omega)
        h2
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_47392381_252
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    · intro a ha hd
      rw [ordFour_seventyOne252] at hd
      have hgt' : 71 < a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        omega
      have hale : a ≤ 35 := Nat.le_of_dvd (by norm_num) hd
      omega
  have homega : omegaFour (4 : ℤ) 71 = 7 := by
    unfold omegaFour
    rw [hset]
    decide
  have hφ : Nat.totient (ordFour 71) = 24 := by
    rw [ordFour_seventyOne252]
    decide
  unfold mainTermFour
  rw [homega, hφ]
  norm_num

/-- `m_73 = 3 / 2`: the retained divisors of `4^73 - 4` are
`{97, 109, 241, 257, 433, 577, 673, 38737, 487824887233}`, and `φ(ord_73(4)) = φ(9) = 6`. -/
theorem mainTermFour_four_seventyThree252 : mainTermFour (4 : ℤ) 73 = 3 / 2 := by
  have hp : (73 : ℕ) ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  have hset : bigPrimeDivsFour (4 : ℤ) 73 = {97, 109, 241, 257, 433, 577, 673, 38737, 487824887233} := by
    refine bigPrimeDivsFour_eq252 hp (hN := by norm_num) (c := 42870866220)
      (s := {97, 109, 241, 257, 433, 577, 673, 38737, 487824887233}) (hc := ?_) (hs := ?_) (hgt := ?_) (hnd := ?_)
    · intro r hr hrd
      have h2 : r ∣ ∏ a ∈ ({2, 3, 5, 7, 13, 17, 19, 37, 73} : Finset ℕ), a :=
        hr.dvd_of_dvd_pow (n := 3) (hrd.trans (by norm_num :
          (42870866220 : ℕ) ∣ (∏ a ∈ ({2, 3, 5, 7, 13, 17, 19, 37, 73} : Finset ℕ), a) ^ 3))
      exact le_of_prime_dvd_prod252 (p := 73) hr
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          omega)
        h2
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_487824887233_252
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    · intro a ha hd
      rw [ordFour_seventyThree252] at hd
      have hgt' : 73 < a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        omega
      have hale : a ≤ 9 := Nat.le_of_dvd (by norm_num) hd
      omega
  have homega : omegaFour (4 : ℤ) 73 = 9 := by
    unfold omegaFour
    rw [hset]
    decide
  have hφ : Nat.totient (ordFour 73) = 6 := by
    rw [ordFour_seventyThree252]
    decide
  unfold mainTermFour
  rw [homega, hφ]
  norm_num

/-! ## 5. The exact failure set up to `73` and the finite check -/

/-- The exact finite set of admissible primes `p ≤ 73` at which the threshold at
`k = 4` fails (`signedFourFiniteCheck252_proved`). -/
def SignedFourBadUpTo73252 : Finset ℕ := {3, 5, 13, 17, 31, 43, 73}

/-- **`SignedFourFiniteCheck252`**: the finite check closed by this phase.  On
the finite set `{p ≤ 73}` of admissible primes, the threshold at `k = 4` holds
exactly off the explicit failure set `SignedFourBadUpTo73252`. -/
def SignedFourFiniteCheck252 : Prop :=
  ∀ p : ℕ, p ≤ 73 → p ∈ admissibleFourPrimes (4 : ℤ) →
    (¬ SignedFourThreshold251 p ↔ p ∈ SignedFourBadUpTo73252)

/-- **The finite check, proved**: on `p ≤ 73` the threshold holds exactly off
`{3, 5, 13, 17, 31, 43, 73}`.  Every case is an exact value of §4. -/
theorem signedFourFiniteCheck252_proved : SignedFourFiniteCheck252 := by
  intro p hp73 _hpadm
  interval_cases p <;>
    simp only [SignedFourThreshold251, mem_admissibleFourPrimes_four237,
      SignedFourBadUpTo73252, Finset.mem_insert, Finset.mem_singleton,
      mainTermFour_four_three252, mainTermFour_four_five252,
      mainTermFour_four_seven252, mainTermFour_four_eleven252,
      mainTermFour_four_thirteen237, mainTermFour_four_seventeen252,
      mainTermFour_four_nineteen252, mainTermFour_four_twentyThree252,
      mainTermFour_four_twentyNine252, mainTermFour_four_thirtyOne252,
      mainTermFour_four_thirtySeven252, mainTermFour_four_fortyOne252,
      mainTermFour_four_fortyThree252, mainTermFour_four_fortySeven252,
      mainTermFour_four_fiftyThree252, mainTermFour_four_fiftyNine252,
      mainTermFour_four_sixtyOne252, mainTermFour_four_sixtySeven252,
      mainTermFour_four_seventyOne252, mainTermFour_four_seventyThree252] <;>
    norm_num

/-- The threshold fails at `13` (`mainTermFour_four_thirteen237`), so it is not
a `∀`-statement. -/
theorem not_forall_signedFourThreshold251 :
    ¬ ∀ p : ℕ, SignedFourThreshold251 p := by
  intro h
  have h13 := h 13 (mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩)
  rw [mainTermFour_four_thirteen237] at h13
  exact lt_irrefl 1 h13

/-! ## 6. The size bound and why it cannot reach the threshold -/

/-- **Size bound at `k = 4`:** `m_p ≤ ω_p ≤ log_{p+1}(4^p + 4)` for admissible
`p` (`omegaFour_le_log168`, and `φ ≥ 1`). -/
theorem mainTermFour_four_le_log252 {p : ℕ}
    (hp : p ∈ admissibleFourPrimes (4 : ℤ)) :
    mainTermFour (4 : ℤ) p ≤ (Nat.log (p + 1) (4 ^ p + 4) : ℝ) := by
  have hp2 : 2 < p := (mem_admissibleFourPrimes_four237.mp hp).2
  have hN : (4 : ℤ) ^ p - 4 ≠ 0 := by
    have hlt : (4 : ℤ) < (4 : ℤ) ^ p := lt_self_pow₀ (by norm_num) (by omega)
    linarith
  have hω := omegaFour_le_log168 (k := (4 : ℤ)) (p := p) (by omega) hN
  have hφ1 : (1 : ℝ) ≤ (Nat.totient (ordFour p) : ℝ) := by
    have hpos : 0 < Nat.totient (ordFour p) :=
      Nat.totient_pos.mpr (ordFour_pos_of_mem_admFour hp)
    exact_mod_cast hpos
  have hω' : (omegaFour (4 : ℤ) p : ℝ) ≤ (Nat.log (p + 1) (4 ^ p + 4) : ℝ) := by
    exact_mod_cast hω
  unfold mainTermFour
  calc (omegaFour 4 p : ℝ) / (Nat.totient (ordFour p) : ℝ) ≤ (omegaFour 4 p : ℝ) :=
        div_le_self (by positivity) hφ1
    _ ≤ (Nat.log (p + 1) (4 ^ p + 4) : ℝ) := hω'

/-- For every fixed `B`, `(p + 1) ^ B ≤ 4 ^ p` eventually: a polynomial is
eventually below an exponential (`tendsto_pow_const_div_const_pow_of_one_lt`). -/
theorem eventually_pow_le252 (B : ℕ) :
    ∀ᶠ p : ℕ in Filter.atTop, (p + 1) ^ B ≤ 4 ^ p := by
  have h : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ B / 4 ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt B (by norm_num)
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ B / 4 ^ n < (1 / 2 : ℝ) ^ B :=
    h.eventually (isOpen_Iio.mem_nhds (pow_pos (by norm_num) B))
  filter_upwards [h1, Filter.eventually_ge_atTop 1] with n hn hn1
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  rw [div_lt_iff₀ h4] at hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hstep : ((n : ℝ) + 1) ^ B ≤ (2 * (n : ℝ)) ^ B := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hmul : (2 : ℝ) ^ B * (n : ℝ) ^ B < (2 : ℝ) ^ B * ((1 / 2 : ℝ) ^ B * 4 ^ n) :=
    mul_lt_mul_of_pos_left hn (by positivity)
  have heq : (2 : ℝ) ^ B * ((1 / 2 : ℝ) ^ B * 4 ^ n) = 4 ^ n := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
  have h2n : (2 * (n : ℝ)) ^ B = (2 : ℝ) ^ B * (n : ℝ) ^ B := by rw [mul_pow]
  have hfin : ((n + 1 : ℕ) : ℝ) ^ B < ((4 : ℕ) : ℝ) ^ n := by
    calc ((n + 1 : ℕ) : ℝ) ^ B = ((n : ℝ) + 1) ^ B := by push_cast; ring
      _ ≤ (2 * (n : ℝ)) ^ B := hstep
      _ = (2 : ℝ) ^ B * (n : ℝ) ^ B := h2n
      _ < (2 : ℝ) ^ B * ((1 / 2 : ℝ) ^ B * 4 ^ n) := hmul
      _ = 4 ^ n := heq
      _ = ((4 : ℕ) : ℝ) ^ n := by push_cast; ring
  exact_mod_cast hfin.le

/-- **The upper bound on `m_p` diverges**: `log_{p+1}(4^p + 4) → ∞`. -/
theorem tendsto_logBound252 :
    Filter.Tendsto (fun p : ℕ => Nat.log (p + 1) (4 ^ p + 4)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  filter_upwards [eventually_pow_le252 B, Filter.eventually_ge_atTop 1] with p hp hp1
  exact Nat.le_log_of_pow_le (b := p + 1) (x := B) (y := 4 ^ p + 4) (by omega)
    (le_trans hp (Nat.le_add_right _ 4))

/-- **No-go: the size bound cannot reach the threshold.**  The bound
`m_p ≤ log_{p+1}(4^p + 4)` is not eventually `≤ 1`; it is unbounded.  Hence
`m_p < 1` eventually cannot be derived from the size bounds in the tree. -/
theorem not_eventually_logBound_le_one252 :
    ¬ ∀ᶠ p : ℕ in Filter.atTop, Nat.log (p + 1) (4 ^ p + 4) ≤ 1 := by
  intro h
  have h2 : ∀ᶠ p : ℕ in Filter.atTop, 2 ≤ Nat.log (p + 1) (4 ^ p + 4) :=
    tendsto_logBound252.eventually (Filter.eventually_ge_atTop 2)
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp (h.and h2)
  have hcon := hP P le_rfl
  omega

/-! ## 7. What remains: the tail statement -/

/-- The remaining open tail: the threshold from `P₀` on. -/
def SignedFourTail252 (P₀ : ℕ) : Prop :=
  ∀ p : ℕ, P₀ ≤ p → p ∈ admissibleFourPrimes (4 : ℤ) →
    mainTermFour (4 : ℤ) p < 1

/-- The threshold is equivalent to some tail statement. -/
theorem signedFourThreshold251_eventually_iff_exists_tail252 :
    (∀ᶠ p : ℕ in Filter.atTop, SignedFourThreshold251 p) ↔
      ∃ P₀ : ℕ, SignedFourTail252 P₀ := by
  rw [Filter.eventually_atTop]
  constructor
  · rintro ⟨P₀, h⟩
    exact ⟨P₀, fun p hp hpadm => h p hp hpadm⟩
  · rintro ⟨P₀, h⟩
    exact ⟨P₀, fun p hp hpadm => h p hp hpadm⟩

/-- **The threshold start is beyond `73`**: `m_73 = 3/2 > 1`.  So any `P₀` with
the tail property satisfies `P₀ ≥ 74`. -/
theorem seventyThree_lt_of_tail252 {P₀ : ℕ} (h : SignedFourTail252 P₀) : 73 < P₀ := by
  by_contra h73
  have h' := h 73 (by omega)
    (mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩)
  rw [mainTermFour_four_seventyThree252] at h'
  norm_num at h'

/-- The eventual threshold is equivalent to a tail starting beyond `73`. -/
theorem signedFourThreshold251_eventually_iff_exists_tail_gt73252 :
    (∀ᶠ p : ℕ in Filter.atTop, SignedFourThreshold251 p) ↔
      ∃ P₀ : ℕ, 73 < P₀ ∧ SignedFourTail252 P₀ := by
  rw [signedFourThreshold251_eventually_iff_exists_tail252]
  constructor
  · rintro ⟨P₀, h⟩
    exact ⟨P₀, seventyThree_lt_of_tail252 h, h⟩
  · rintro ⟨P₀, -, h⟩
    exact ⟨P₀, h⟩

/-- A tail gives the eventual threshold. -/
theorem signedFourThreshold251_eventually_of_tail252 {P₀ : ℕ}
    (h : SignedFourTail252 P₀) :
    ∀ᶠ p : ℕ in Filter.atTop, SignedFourThreshold251 p :=
  signedFourThreshold251_eventually_iff_exists_tail252.mpr ⟨P₀, h⟩

/-- **Conditional capstone**: the tail statement would give
`SignedEquidPositive237 4` (through Phase 251's reduction).  The tail is
**open**; Erdős 479 remains OPEN. -/
theorem signedEquidPositive237_four_of_tail252 {P₀ : ℕ} (h : SignedFourTail252 P₀) :
    SignedEquidPositive237 (4 : ℤ) :=
  signedEquidPositive237_four_of_threshold251
    (signedFourThreshold251_eventually_of_tail252 h)

end ProofGen.Erdos479
