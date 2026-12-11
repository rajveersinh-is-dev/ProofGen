module

public import ProofGen.Erdos479.Phase143GeneralBang

/-!
# Erdős Problem 479: Phase 144 — Bang–Zsigmondy for base `2`, remaining exponents

Phase 143 (`ProofGen.Erdos479.Phase143GeneralBang`) proves Bang's theorem
for bases `b ≥ 3` and for base `2` at prime-power exponents.  The remaining
case is base `2` at exponents `n ≥ 3` that are not prime powers (with the
genuine exception `n = 6`, where `Φ₆(2) = 3`).

This file completes base `2`: for `n ≥ 3`, `n ≠ 6`, there is a primitive
prime divisor of `2 ^ n - 1` (`exists_primitive_prime_dvd_two_pow_sub_one`).

1. **Reduction** (`exists_primitive_prime_dvd_two_pow_sub_one_of_phi_gt`):
   from the size hypothesis `n < Φ_n(2)` (named `CycloBNatAbsTwoGt n`) one
   obtains a primitive prime divisor, via Phase 143's
   `exists_prime_dvd_cycloBNatAbs_not_dvd_of_lt` and the classification
   `orderOf_b_eq_of_prime_dvd_of_not_dvd`.

2. **Positivity / parity**: `Φ_n(2) > 1` for `n ≥ 2` (from
   `(2 - 1) ^ φ(n) < Φ_n(2)`), the ℤ-evaluation at `2` is positive, and
   `Φ_n(2)` is odd (`Φ_n(2) ∣ 2 ^ n - 1`, via `prod_cycloBNatAbs_eq`).

3. **Common-prime bound and uniqueness**: if a prime `q` divides both
   `Φ_n(2)` and `n`, then `ordCompl[q] n < q` (the order of `2` modulo `q`
   is `ordCompl[q] n` and divides `q - 1`).  Consequently there is **at
   most one** prime dividing both `Φ_n(2)` and `n`
   (`eq_of_prime_dvd_cyclo_two_and_dvd`): two distinct such primes would
   each divide the other's `ordCompl`, forcing `q₁ < q₂` and `q₂ < q₁`.
   (This is the classical `gcd (Φ_n(2)) n ∈ {1, p}` phenomenon.)

4. **Mod-`p` congruence**: for `n = p ^ s * d` with `p ∤ d`, `s ≥ 1`,
   `Φ_n(2) ≡ Φ_d(2) ^ (p ^ s - p ^ (s - 1)) [MOD p]`
   (`cyclo_two_modEq_prime_pow_mul`), from Mathlib's
   `Polynomial.cyclotomic_mul_prime_pow_eq` in characteristic `p`.

5. **Size bound `n < Φ_n(2)` for non-prime-power `n ≠ 6`**
   (`lt_cycloBNatAbs_two_of_not_prime_pow`).  The congruence
   `Φ_n(2) ≡ 1 [MOD n]` is **false** in general (e.g. `Φ₁₈(2) = 57 ≡ 3`,
   `Φ₂₀(2) = 205 ≡ 5`, `Φ₂₁(2) ≡ 7 [MOD n]`), and Mathlib's lower bound
   `(2 - 1) ^ φ(n) < Φ_n(2)` is useless at base `2`; instead one picks an
   **odd** prime divisor `q ≥ 3` of `n` (one exists unless `n` is a power
   of `2`) and recurses on `n = q * m` via the `expand` identities
   (`cycloBNatAbs_expand_dvd`, `cycloBNatAbs_expand_not_dvd`, general base):
   - `q ∣ m`: `Φ_{m * q}(2) = Φ_m(2 ^ q) > (2 ^ q - 1) ^ φ(m) ≥ q * m`,
     using `m ≤ 3 ^ φ(m)` (Phase 139) and `q * 3 ^ φ ≤ (2 ^ q - 1) ^ φ`
     (`q = 3`: `3 * 3 ^ φ ≤ 7 ^ φ` for `φ ≥ 2`; `q ≥ 5`: `3 * q ≤ 2 ^ q - 1`).
   - `q ∤ m`: `Φ_m(2 ^ q) = Φ_{m * q}(2) * Φ_m(2)` with
     `Φ_m(2) ≤ 3 ^ φ(m)` (`cycloBNatAbs_two_le_three_pow`, from Mathlib's
     `cyclotomic_eval_lt_add_one_pow_totient`), so it suffices that
     `(2 ^ q - 1) ^ φ(m) ≥ m * q * 3 ^ φ(m)`: for `q = 3`, `φ(m) ≥ 8` this is
     `6 * φ ^ 2 * 3 ^ φ ≤ 7 ^ φ` with `m ≤ 2 * φ ^ 2` (Phase 139), and
     `φ(m) ≤ 7` reduces (`m ≤ 98`, `interval_cases` + `decide` on `φ`) to
     `n ∈ {12, 15, 21, 24, 30, 42}`, computed from the `expand` identities
     at prime arguments; for `q ≥ 5`, `φ(m) = 1` forces `m = 2` and
     `2 ^ q - 1 ≥ 6 * q`, while `φ(m) ≥ 2` uses `m ≤ 3 ^ φ(m)`,
     `3 * q ≤ 2 ^ q - 1`, `31 ≤ 2 ^ q - 1` and `3 * 9 ^ t ≤ 31 ^ t`.
   Prime-power exponents are handled by Phase 143, giving the main theorem.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Polynomial

/-- The size hypothesis needed for the base-`2` Bang argument at exponent
`n`: `n < Φ_n(2)`. -/
def CycloBNatAbsTwoGt (n : ℕ) : Prop :=
  n < cycloBNatAbs 2 n

/-- **Reduction.**  For `n ≥ 3` with `n < Φ_n(2)`, there is a prime
`q ∣ 2 ^ n - 1` with `orderOf (2 : ZMod q) = n`.  This is the Phase 143
assembly `exists_prime_dvd_cycloBNatAbs_not_dvd_of_lt` specialised to
`b = 2`, followed by `exists_primitive_of_exists_prime_dvd_not_dvd`. -/
theorem exists_primitive_prime_dvd_two_pow_sub_one_of_phi_gt {n : ℕ}
    (hn : 3 ≤ n) (hsize : CycloBNatAbsTwoGt n) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ n - 1 ∧ orderOf (2 : ZMod q) = n :=
  exists_primitive_of_exists_prime_dvd_not_dvd (by norm_num) (by omega)
    (exists_prime_dvd_cycloBNatAbs_not_dvd_of_lt (by norm_num) hn hsize)

/-- The ℤ-evaluation of `Φ_n` at `2` is the natural number `cycloBNatAbs 2 n`
(it is positive by `Polynomial.cyclotomic_pos'`). -/
theorem cyclotomic_eval_two_eq {n : ℕ} :
    (Polynomial.cyclotomic n ℤ).eval 2 = cycloBNatAbs 2 n := by
  have hpos : 0 < (Polynomial.cyclotomic n ℤ).eval (2 : ℤ) :=
    Polynomial.cyclotomic_pos' n (by norm_num)
  have h1 : (Polynomial.cyclotomic n ℤ).eval ((2 : ℕ) : ℤ) =
      (Polynomial.cyclotomic n ℤ).eval (2 : ℤ) := by norm_num
  have h2 : (((Polynomial.cyclotomic n ℤ).eval ((2 : ℕ) : ℤ)).natAbs : ℤ) =
      (Polynomial.cyclotomic n ℤ).eval (2 : ℤ) := by
    rw [Int.natCast_natAbs, h1, abs_of_nonneg hpos.le]
  simp only [cycloBNatAbs]
  exact h2.symm

/-- `1 < Φ_n(2)` for `n ≥ 2`, from `(2 - 1) ^ φ(n) < Φ_n(2)`. -/
theorem one_lt_cycloBNatAbs_two {n : ℕ} (hn : 2 ≤ n) :
    1 < cycloBNatAbs 2 n := by
  have h := sub_one_pow_totient_lt_cycloBNatAbs (b := 2) (d := n)
    (by norm_num) (by omega)
  simpa using h

/-- `Φ_n(2)` is odd for `n ≥ 1`: it divides the odd number `2 ^ n - 1`. -/
theorem odd_cycloBNatAbs_two {n : ℕ} (hn : 0 < n) :
    Odd (cycloBNatAbs 2 n) := by
  have hdvd : cycloBNatAbs 2 n ∣ 2 ^ n - 1 := by
    rw [← prod_cycloBNatAbs_eq (by norm_num : 2 ≤ 2) hn]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n hn.ne')
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hodd : Odd (2 ^ (n' + 1) - 1) := by
    refine ⟨2 ^ n' - 1, ?_⟩
    have h1 : 1 ≤ 2 ^ n' := Nat.one_le_pow n' 2 (by norm_num)
    have h2 : (2 : ℕ) ^ (n' + 1) = 2 * 2 ^ n' := by rw [pow_succ']
    omega
  obtain ⟨c, hc⟩ := hdvd
  rcases Nat.even_or_odd (cycloBNatAbs 2 (n' + 1)) with hev | hod
  · exfalso
    have hev2 : Even (2 ^ (n' + 1) - 1) := by
      rw [hc]
      exact hev.mul_right c
    exact (Nat.not_even_iff_odd.mpr hodd) hev2
  · exact hod

/-- **Common-prime bound.**  If a prime `q` divides both `Φ_n(2)` and `n`
(`n ≥ 1`), then `ordCompl[q] n < q`: the classification gives
`orderOf (2 : ZMod q) = ordCompl[q] n`, and that order divides `q - 1`. -/
theorem ordCompl_lt_of_prime_dvd_cyclo_two {n q : ℕ} (hn : 0 < n)
    (hq : q.Prime) (hdvd : q ∣ cycloBNatAbs 2 n) (_hqdvd : q ∣ n) :
    ordCompl[q] n < q := by
  have hord : orderOf (2 : ZMod q) = ordCompl[q] n :=
    orderOf_b_eq_ordCompl_of_prime_dvd hn hq hdvd
  have hdvdle : ordCompl[q] n ∣ q - 1 :=
    dvd_sub_one_of_orderOf_eq hq (Nat.ordCompl_pos q hn.ne') hord
  have hle : ordCompl[q] n ≤ q - 1 :=
    Nat.le_of_dvd (by have := hq.two_le; omega) hdvdle
  have := hq.two_le
  omega

/-- If `q₁ ≠ q₂` are primes both dividing `Φ_n(2)` and `n`, then
`q₂ < q₁`: indeed `q₂ ∣ ordCompl[q₁] n` (as `q₂ ∣ n` and `q₂ ∤ q₁ ^ s`),
and `ordCompl[q₁] n < q₁` by the common-prime bound. -/
theorem lt_of_prime_dvd_cyclo_two_and_dvd {n q₁ q₂ : ℕ} (hn : 0 < n)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂)
    (h₁ : q₁ ∣ cycloBNatAbs 2 n) (h₁n : q₁ ∣ n)
    (_h₂ : q₂ ∣ cycloBNatAbs 2 n) (h₂n : q₂ ∣ n) :
    q₂ < q₁ := by
  have hlt : ordCompl[q₁] n < q₁ :=
    ordCompl_lt_of_prime_dvd_cyclo_two hn hq₁ h₁ h₁n
  have hdecomp : q₁ ^ (n.factorization q₁) * ordCompl[q₁] n = n :=
    Nat.ordProj_mul_ordCompl_eq_self n q₁
  have hdvdprod : q₂ ∣ q₁ ^ (n.factorization q₁) * ordCompl[q₁] n := by
    rw [hdecomp]
    exact h₂n
  rcases (hq₂.dvd_mul.mp hdvdprod) with h | h
  · exfalso
    have hq₂q₁ : q₂ ∣ q₁ := hq₂.dvd_of_dvd_pow h
    exact hne (((Nat.prime_dvd_prime_iff_eq hq₂ hq₁).mp hq₂q₁).symm)
  · have hle : q₂ ≤ ordCompl[q₁] n :=
      Nat.le_of_dvd (Nat.ordCompl_pos q₁ hn.ne') h
    omega

/-- **Uniqueness of a common prime.**  There is at most one prime dividing
both `Φ_n(2)` and `n`. -/
theorem eq_of_prime_dvd_cyclo_two_and_dvd {n q₁ q₂ : ℕ} (hn : 0 < n)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (h₁ : q₁ ∣ cycloBNatAbs 2 n) (h₁n : q₁ ∣ n)
    (h₂ : q₂ ∣ cycloBNatAbs 2 n) (h₂n : q₂ ∣ n) :
    q₁ = q₂ := by
  by_contra hne
  have hlt1 : q₂ < q₁ :=
    lt_of_prime_dvd_cyclo_two_and_dvd hn hq₁ hq₂ hne h₁ h₁n h₂ h₂n
  have hlt2 : q₁ < q₂ :=
    lt_of_prime_dvd_cyclo_two_and_dvd hn hq₂ hq₁ (Ne.symm hne) h₂ h₂n h₁ h₁n
  omega

/-- Evaluation of `Φ_n` at `2` in `ZMod p` is the cast of `cycloBNatAbs 2 n`. -/
theorem cyclotomic_eval_two_zmod {n p : ℕ} :
    (Polynomial.cyclotomic n (ZMod p)).eval (2 : ZMod p) =
      (cycloBNatAbs 2 n : ZMod p) := by
  have h := Polynomial.cyclotomic.eval_apply (2 : ℤ) n (Int.castRingHom (ZMod p))
  have h2 : ((Int.castRingHom (ZMod p)) (2 : ℤ)) = (2 : ZMod p) := by simp
  rw [h2, cyclotomic_eval_two_eq] at h
  simpa using h

/-- **Mod-`p` congruence at `2`.**  For prime `p`, `s ≥ 1`, `p ∤ d`:
`Φ_{p^s * d}(2) ≡ Φ_d(2) ^ (p^s - p^(s-1)) [MOD p]`, from Mathlib's
`Polynomial.cyclotomic_mul_prime_pow_eq` over `ZMod p`.  Note
`p ^ s - p ^ (s - 1) = φ(p ^ s)` (`Nat.totient_prime_pow`). -/
theorem cyclo_two_modEq_prime_pow_mul {p s d : ℕ} (hp : p.Prime) (hs : 0 < s)
    (hd : ¬ p ∣ d) :
    cycloBNatAbs 2 (p ^ s * d) ≡
      (cycloBNatAbs 2 d) ^ (p ^ s - p ^ (s - 1)) [MOD p] := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpoly : Polynomial.cyclotomic (p ^ s * d) (ZMod p) =
      (Polynomial.cyclotomic d (ZMod p)) ^ (p ^ s - p ^ (s - 1)) :=
    Polynomial.cyclotomic_mul_prime_pow_eq (ZMod p) hd hs
  have hev := congrArg (fun P : (ZMod p)[X] => P.eval (2 : ZMod p)) hpoly
  simp only [Polynomial.eval_pow] at hev
  rw [cyclotomic_eval_two_zmod, cyclotomic_eval_two_zmod, ← Nat.cast_pow] at hev
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hev

/-- **Expand identity, `p ∣ m` (general base).**
`Φ_{m * p}(b) = Φ_m(b ^ p)` from
`Polynomial.cyclotomic_expand_eq_cyclotomic`. -/
theorem cycloBNatAbs_expand_dvd {b p m : ℕ} (hp : p.Prime) (hdiv : p ∣ m) :
    cycloBNatAbs (b ^ p) m = cycloBNatAbs b (m * p) := by
  have hpoly := Polynomial.cyclotomic_expand_eq_cyclotomic hp hdiv ℤ
  have hev := congrArg (fun P : ℤ[X] => P.eval (b : ℤ)) hpoly
  rw [Polynomial.expand_eval] at hev
  have hnat := congrArg Int.natAbs hev
  simp only [cycloBNatAbs]
  push_cast
  exact hnat

/-- **Expand identity, `p ∤ m` (general base).**
`Φ_m(b ^ p) = Φ_{m * p}(b) * Φ_m(b)` from
`Polynomial.cyclotomic_expand_eq_cyclotomic_mul`. -/
theorem cycloBNatAbs_expand_not_dvd {b p m : ℕ} (hp : p.Prime) (hdiv : ¬ p ∣ m) :
    cycloBNatAbs (b ^ p) m = cycloBNatAbs b (m * p) * cycloBNatAbs b m := by
  have hpoly := Polynomial.cyclotomic_expand_eq_cyclotomic_mul hp hdiv ℤ
  have hev := congrArg (fun P : ℤ[X] => P.eval (b : ℤ)) hpoly
  rw [Polynomial.expand_eval, Polynomial.eval_mul] at hev
  have hnat := congrArg Int.natAbs hev
  rw [Int.natAbs_mul] at hnat
  simpa [cycloBNatAbs] using hnat

/-- **Upper bound for `Φ_m(2)`.**  `Φ_m(2) ≤ 3 ^ φ(m)` for all `m`, transferred
from Mathlib's real bound `Polynomial.cyclotomic_eval_lt_add_one_pow_totient`
(for `m ≥ 3`); `m = 0, 1, 2` are direct. -/
theorem cycloBNatAbs_two_le_three_pow {m : ℕ} :
    cycloBNatAbs 2 m ≤ 3 ^ Nat.totient m := by
  rcases Nat.lt_or_ge m 3 with hm | hm
  · interval_cases m
    · norm_num [cycloBNatAbs, Polynomial.cyclotomic_zero]
    · rw [cycloBNatAbs_one (by norm_num : 1 ≤ 2)]
      norm_num [Nat.totient_one]
    · rw [cycloBNatAbs_two]
      norm_num [Nat.totient_prime Nat.prime_two]
  · have hreal := Polynomial.cyclotomic_eval_lt_add_one_pow_totient
      (n := m) (q := (2 : ℝ)) hm (by norm_num)
    have hposZ : ((cycloBNatAbs 2 m : ℕ) : ℤ) =
        (Polynomial.cyclotomic m ℤ).eval 2 := cyclotomic_eval_two_eq.symm
    have happ := Polynomial.cyclotomic.eval_apply (2 : ℤ) m (Int.castRingHom ℝ)
    have e1 : (Int.castRingHom ℝ) (2 : ℤ) = (2 : ℝ) := by simp
    rw [e1, ← hposZ] at happ
    have hcastR : ((cycloBNatAbs 2 m : ℕ) : ℝ) =
        (Polynomial.cyclotomic m ℝ).eval 2 := by
      rw [happ]
      simp
    norm_num at hreal
    have hleR : (cycloBNatAbs 2 m : ℝ) ≤ ((3 ^ Nat.totient m : ℕ) : ℝ) := by
      rw [hcastR]
      push_cast
      exact hreal.le
    exact_mod_cast hleR

/-- `(k + 1) ^ 2 ≤ 2 * k ^ 2` for `k ≥ 3`. -/
theorem sq_succ_le_two_mul_sq {k : ℕ} (hk : 3 ≤ k) :
    (k + 1) ^ 2 ≤ 2 * k ^ 2 := by
  calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
    _ ≤ k ^ 2 + k ^ 2 := by
        apply Nat.add_le_add_left
        calc 2 * k + 1 ≤ 3 * k := by omega
          _ ≤ k ^ 2 := by
              rw [pow_two]
              exact mul_le_mul_of_nonneg_right hk (Nat.zero_le k)
    _ = 2 * k ^ 2 := by ring

/-- `3 * 9 ^ t ≤ 31 ^ t` for `t ≥ 1`. -/
theorem three_mul_nine_pow_le_31_pow {t : ℕ} (ht : 1 ≤ t) :
    3 * 9 ^ t ≤ 31 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc 3 * 9 ^ (k + 1) = 9 * (3 * 9 ^ k) := by rw [pow_succ']; ring
      _ ≤ 9 * 31 ^ k := Nat.mul_le_mul_left 9 ih
      _ ≤ 31 * 31 ^ k := Nat.mul_le_mul_right _ (by norm_num)
      _ = 31 ^ (k + 1) := (pow_succ' 31 k).symm

/-- `3 * p ≤ 2 ^ p - 1` for `p ≥ 5`. -/
theorem three_mul_le_two_pow_sub_one {p : ℕ} (hp : 5 ≤ p) :
    3 * p ≤ 2 ^ p - 1 := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ']
    omega

/-- `6 * p ≤ 2 ^ p - 1` for `p ≥ 5`. -/
theorem six_mul_le_two_pow_sub_one {p : ℕ} (hp : 5 ≤ p) :
    6 * p ≤ 2 ^ p - 1 := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ']
    omega

/-- `3 * 3 ^ k ≤ 7 ^ k` for `k ≥ 2`. -/
theorem three_mul_three_pow_le_seven_pow {k : ℕ} (hk : 2 ≤ k) :
    3 * 3 ^ k ≤ 7 ^ k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc 3 * 3 ^ (2 + t) = 27 * 3 ^ t := by rw [pow_add]; ring
    _ ≤ 49 * 7 ^ t :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) t)
    _ = 7 ^ (2 + t) := by rw [pow_add]; ring

/-- `6 * k ^ 2 * 3 ^ k ≤ 7 ^ k` for `k ≥ 8`. -/
theorem six_mul_sq_mul_three_pow_le_seven_pow {k : ℕ} (hk : 8 ≤ k) :
    6 * k ^ 2 * 3 ^ k ≤ 7 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc 6 * (k + 1) ^ 2 * 3 ^ (k + 1)
        ≤ 6 * (2 * k ^ 2) * 3 ^ (k + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6
            (sq_succ_le_two_mul_sq (by omega)))
      _ = 6 * (6 * k ^ 2 * 3 ^ k) := by rw [pow_succ']; ring
      _ ≤ 7 * (6 * k ^ 2 * 3 ^ k) := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 7 * 7 ^ k := Nat.mul_le_mul_left 7 ih
      _ = 7 ^ (k + 1) := (pow_succ' 7 k).symm

/-- `Φ_p(b) = ∑ i < p, b ^ i` for prime `p` (the `s = 1` case of
`cycloBNatAbs_prime_pow`). -/
theorem cycloBNatAbs_prime_eq_sum {b p : ℕ} (hp : p.Prime) :
    cycloBNatAbs b p = ∑ i ∈ Finset.range p, b ^ i := by
  have h := cycloBNatAbs_prime_pow (b := b) (p := p) (s := 1) hp (by norm_num)
  simpa using h

/-- `Φ₁₂(2) = 13 > 12`, via `Φ₄(8) = Φ₁₂(2) * Φ₄(2)`, i.e. `65 = Φ₁₂(2) * 5`. -/
theorem lt_cycloBNatAbs_two_twelve : 12 < cycloBNatAbs 2 12 := by
  have hprod := cycloBNatAbs_expand_not_dvd (b := 2) (p := 3) (m := 4)
    (by norm_num) (by norm_num)
  have h8 : cycloBNatAbs (2 ^ 3) 4 = 65 := by
    have h := cycloBNatAbs_two_pow (b := 2 ^ 3) (s := 2) (by norm_num)
    norm_num at h
    exact h
  have h4 : cycloBNatAbs 2 4 = 5 := by
    have h := cycloBNatAbs_two_pow (b := 2) (s := 2) (by norm_num)
    norm_num at h
    exact h
  rw [h8, h4] at hprod
  have hprod' : 65 = cycloBNatAbs 2 12 * 5 := hprod
  omega

/-- `Φ₁₅(2) = 151 > 15`, via `Φ₅(8) = Φ₁₅(2) * Φ₅(2)`, i.e. `4681 = Φ₁₅(2) * 31`. -/
theorem lt_cycloBNatAbs_two_fifteen : 15 < cycloBNatAbs 2 15 := by
  have hprod := cycloBNatAbs_expand_not_dvd (b := 2) (p := 3) (m := 5)
    (by norm_num) (by norm_num)
  have h8 : cycloBNatAbs (2 ^ 3) 5 = 4681 := by
    rw [cycloBNatAbs_prime_eq_sum (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2v : cycloBNatAbs 2 5 = 31 := by
    rw [cycloBNatAbs_prime_eq_sum (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  rw [h8, h2v] at hprod
  have hprod' : 4681 = cycloBNatAbs 2 15 * 31 := hprod
  omega

/-- `Φ₂₁(2) = 2359 > 21`, via `Φ₇(8) = Φ₂₁(2) * Φ₇(2)`. -/
theorem lt_cycloBNatAbs_two_twentyone : 21 < cycloBNatAbs 2 21 := by
  have hprod := cycloBNatAbs_expand_not_dvd (b := 2) (p := 3) (m := 7)
    (by norm_num) (by norm_num)
  have h8 : cycloBNatAbs (2 ^ 3) 7 = 299593 := by
    rw [cycloBNatAbs_prime_eq_sum (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2v : cycloBNatAbs 2 7 = 127 := by
    rw [cycloBNatAbs_prime_eq_sum (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  rw [h8, h2v] at hprod
  have hprod' : 299593 = cycloBNatAbs 2 21 * 127 := hprod
  omega

/-- `Φ₂₄(2) = 241 > 24`, via `Φ₈(8) = Φ₂₄(2) * Φ₈(2)`, i.e. `4097 = Φ₂₄(2) * 17`. -/
theorem lt_cycloBNatAbs_two_twentyfour : 24 < cycloBNatAbs 2 24 := by
  have hprod := cycloBNatAbs_expand_not_dvd (b := 2) (p := 3) (m := 8)
    (by norm_num) (by norm_num)
  have h8 : cycloBNatAbs (2 ^ 3) 8 = 4097 := by
    have h := cycloBNatAbs_two_pow (b := 2 ^ 3) (s := 3) (by norm_num)
    norm_num at h
    exact h
  have h2v : cycloBNatAbs 2 8 = 17 := by
    have h := cycloBNatAbs_two_pow (b := 2) (s := 3) (by norm_num)
    norm_num at h
    exact h
  rw [h8, h2v] at hprod
  have hprod' : 4097 = cycloBNatAbs 2 24 * 17 := hprod
  omega

/-- `Φ₃₀(2) = 331 > 30`, via `Φ₁₀(8) = Φ₃₀(2) * Φ₁₀(2)` with
`Φ₁₀(8) = Φ₅(64) / Φ₅(8) = 3641` and `Φ₁₀(2) = Φ₅(4) / Φ₅(2) = 11`. -/
theorem lt_cycloBNatAbs_two_thirty : 30 < cycloBNatAbs 2 30 := by
  have h30 := cycloBNatAbs_expand_not_dvd (b := 2) (p := 3) (m := 10)
    (by norm_num) (by norm_num)
  have h10_8 := cycloBNatAbs_expand_not_dvd (b := 8) (p := 2) (m := 5)
    (by norm_num) (by norm_num)
  have h10_2 := cycloBNatAbs_expand_not_dvd (b := 2) (p := 2) (m := 5)
    (by norm_num) (by norm_num)
  have hv64 : cycloBNatAbs (8 ^ 2) 5 = 17043521 := by
    rw [cycloBNatAbs_prime_eq_sum (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h8v : cycloBNatAbs 8 5 = 4681 := by
    rw [cycloBNatAbs_prime_eq_sum (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have hv4 : cycloBNatAbs (2 ^ 2) 5 = 341 := by
    rw [cycloBNatAbs_prime_eq_sum (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2v : cycloBNatAbs 2 5 = 31 := by
    rw [cycloBNatAbs_prime_eq_sum (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  rw [hv64, h8v] at h10_8
  rw [hv4, h2v] at h10_2
  have h10_8' : 17043521 = cycloBNatAbs 8 10 * 4681 := h10_8
  have h10_2' : 341 = cycloBNatAbs 2 10 * 31 := h10_2
  have h30' : cycloBNatAbs 8 10 = cycloBNatAbs 2 30 * cycloBNatAbs 2 10 := h30
  have hz : cycloBNatAbs 2 10 = 11 := by omega
  have hy : cycloBNatAbs 8 10 = 3641 := by omega
  rw [hz] at h30'
  omega

/-- `Φ₄₂(2) = 5419 > 42`, via `Φ₁₄(8) = Φ₄₂(2) * Φ₁₄(2)` with
`Φ₁₄(8) = Φ₇(64) / Φ₇(8)` and `Φ₁₄(2) = Φ₇(4) / Φ₇(2) = 43`. -/
theorem lt_cycloBNatAbs_two_fortytwo : 42 < cycloBNatAbs 2 42 := by
  have h42 := cycloBNatAbs_expand_not_dvd (b := 2) (p := 3) (m := 14)
    (by norm_num) (by norm_num)
  have h14_8 := cycloBNatAbs_expand_not_dvd (b := 8) (p := 2) (m := 7)
    (by norm_num) (by norm_num)
  have h14_2 := cycloBNatAbs_expand_not_dvd (b := 2) (p := 2) (m := 7)
    (by norm_num) (by norm_num)
  have hv64 : cycloBNatAbs (8 ^ 2) 7 = 69810262081 := by
    rw [cycloBNatAbs_prime_eq_sum (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h8v : cycloBNatAbs 8 7 = 299593 := by
    rw [cycloBNatAbs_prime_eq_sum (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have hv4 : cycloBNatAbs (2 ^ 2) 7 = 5461 := by
    rw [cycloBNatAbs_prime_eq_sum (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2v : cycloBNatAbs 2 7 = 127 := by
    rw [cycloBNatAbs_prime_eq_sum (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  rw [hv64, h8v] at h14_8
  rw [hv4, h2v] at h14_2
  have h14_8' : 69810262081 = cycloBNatAbs 8 14 * 299593 := h14_8
  have h14_2' : 5461 = cycloBNatAbs 2 14 * 127 := h14_2
  have h42' : cycloBNatAbs 8 14 = cycloBNatAbs 2 42 * cycloBNatAbs 2 14 := h42
  have hz : cycloBNatAbs 2 14 = 43 := by omega
  have hy : cycloBNatAbs 8 14 = 233017 := by omega
  rw [hz] at h42'
  omega

/-- **Finite check, `p = 3`, `φ(m) ≤ 7`.**  For `2 ≤ m`, `3 ∤ m`, `m * 3 ≠ 6`
and `φ(m) ≤ 7` (hence `m ≤ 98`), one has `3 * m < Φ_{3 * m}(2)`.  The values
of `m ≤ 98` with `φ(m) ≤ 7` are `1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 18`;
filtering by `3 ∤ m` and `m * 3 ≠ 6` leaves `m = 2` (excluded) and
`m ∈ {4, 5, 7, 8, 10, 14}`, i.e. `n ∈ {12, 15, 21, 24, 30, 42}`, checked by
the concrete lemmas above. -/
theorem lt_cyclo_two_mul_three_of_totient_le_seven {m : ℕ} (hm : 2 ≤ m)
    (h3 : ¬ 3 ∣ m) (h6 : m * 3 ≠ 6) (hφ : Nat.totient m ≤ 7) :
    m * 3 < cycloBNatAbs 2 (m * 3) := by
  have hm98 : m ≤ 98 := by
    calc m ≤ 2 * (Nat.totient m) ^ 2 := le_two_mul_totient_sq (by omega)
      _ ≤ 2 * 7 ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hφ 2)
      _ = 98 := by norm_num
  interval_cases m <;>
    first
      | exact absurd h3 (by decide)
      | exact absurd hφ (by decide)
      | exact absurd (by decide) h6
      | exact lt_cycloBNatAbs_two_twelve
      | exact lt_cycloBNatAbs_two_fifteen
      | exact lt_cycloBNatAbs_two_twentyone
      | exact lt_cycloBNatAbs_two_twentyfour
      | exact lt_cycloBNatAbs_two_thirty
      | exact lt_cycloBNatAbs_two_fortytwo

/-- **Size bound, case `p ∣ m`, `p ≥ 3`.**  For prime `p ≥ 3` dividing `m ≥ 1`,
`m * p < Φ_{m * p}(2)`.  By the expand identity `Φ_{m * p}(2) = Φ_m(2 ^ p)`,
the lower bound `(2 ^ p - 1) ^ φ(m) < Φ_m(2 ^ p)`, and `m ≤ 3 ^ φ(m)`, it
suffices that `p * 3 ^ φ(m) ≤ (2 ^ p - 1) ^ φ(m)`: for `p = 3` this is
`3 * 3 ^ φ ≤ 7 ^ φ` (`φ(m) ≥ 2` since `3 ∣ m`), and for `p ≥ 5` it follows
from `3 * p ≤ 2 ^ p - 1` and `3 ≤ 2 ^ p - 1`. -/
theorem lt_cycloBNatAbs_two_of_prime_dvd_mul {p m : ℕ} (hp : p.Prime)
    (hp3 : 3 ≤ p) (hm : 0 < m) (hdiv : p ∣ m) :
    m * p < cycloBNatAbs 2 (m * p) := by
  have hpm : p ≤ m := Nat.le_of_dvd hm hdiv
  have hA := cycloBNatAbs_expand_dvd (b := 2) hp hdiv
  have h2p : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega : p ≠ 0) 2
  have hlower : (2 ^ p - 1) ^ Nat.totient m < cycloBNatAbs (2 ^ p) m :=
    sub_one_pow_totient_lt_cycloBNatAbs h2p (by omega)
  have hle3 : m ≤ 3 ^ Nat.totient m := le_three_pow_totient hm
  suffices hkey : p * 3 ^ Nat.totient m ≤ (2 ^ p - 1) ^ Nat.totient m by
    have hkey2 : p * m ≤ (2 ^ p - 1) ^ Nat.totient m :=
      le_trans (Nat.mul_le_mul_left p hle3) hkey
    rw [← hA, mul_comm m p]
    exact lt_of_le_of_lt hkey2 hlower
  by_cases hp_eq : p = 3
  · subst hp_eq
    have hφpos : 0 < Nat.totient m := Nat.totient_pos.mpr hm
    have hφne : Nat.totient m ≠ 1 := by
      intro h1
      rcases Nat.totient_eq_one_iff.mp h1 with h | h
      · have hle : 3 ≤ m := Nat.le_of_dvd hm ‹_›
        omega
      · have hle : 3 ≤ m := Nat.le_of_dvd hm ‹_›
        omega
    have hφ2 : 2 ≤ Nat.totient m := by omega
    have h7 : (2 ^ 3 - 1 : ℕ) = 7 := by norm_num
    rw [h7]
    exact three_mul_three_pow_le_seven_pow hφ2
  · have hp5 : 5 ≤ p := by
      by_contra hlt
      push Not at hlt
      interval_cases p
      · exact hp_eq rfl
      · norm_num at hp
    have h3p : 3 * p ≤ 2 ^ p - 1 := three_mul_le_two_pow_sub_one hp5
    have h3le : 3 ≤ 2 ^ p - 1 := by omega
    have hφpos : 0 < Nat.totient m := Nat.totient_pos.mpr hm
    obtain ⟨t, ht⟩ : ∃ t : ℕ, Nat.totient m = t + 1 :=
      ⟨Nat.totient m - 1, by omega⟩
    rw [ht, pow_succ', pow_succ']
    calc p * (3 * 3 ^ t) = (p * 3) * 3 ^ t := by ring
      _ ≤ (2 ^ p - 1) * (2 ^ p - 1) ^ t :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h3le t)

/-- **Size bound, case `p ∤ m`, `p ≥ 3`.**  For prime `p ≥ 3`, `m ≥ 2`, `p ∤ m`,
`m * p ≠ 6`: `m * p < Φ_{m * p}(2)`.  By the expand identity
`Φ_m(2 ^ p) = Φ_{m * p}(2) * Φ_m(2)`, the lower bound
`(2 ^ p - 1) ^ φ(m) < Φ_m(2 ^ p)` and the upper bound `Φ_m(2) ≤ 3 ^ φ(m)`, it
suffices that `(2 ^ p - 1) ^ φ(m) ≥ m * p * 3 ^ φ(m)`.  For `p = 3` and
`φ(m) ≥ 8` this is `7 ^ φ ≥ 6 * φ ^ 2 * 3 ^ φ` with `m ≤ 2 * φ ^ 2`; the case
`p = 3`, `φ(m) ≤ 7` is the finite check
`lt_cyclo_two_mul_three_of_totient_le_seven`.  For `p ≥ 5`: if `φ(m) = 1` then
`m = 2` and `2 ^ p - 1 ≥ 6 * p`; if `φ(m) ≥ 2`, writing `φ(m) = t + 1` with
`t ≥ 1`, one uses `m ≤ 3 ^ φ(m)`, `3 * p ≤ 2 ^ p - 1`, `31 ≤ 2 ^ p - 1` and
`3 * 9 ^ t ≤ 31 ^ t`. -/
theorem lt_cycloBNatAbs_two_of_prime_not_dvd_mul {p m : ℕ} (hp : p.Prime)
    (hp3 : 3 ≤ p) (hm : 2 ≤ m) (hd : ¬ p ∣ m) (h6 : m * p ≠ 6) :
    m * p < cycloBNatAbs 2 (m * p) := by
  have hmpos : 0 < m := by omega
  by_cases hsmall : p = 3 ∧ Nat.totient m ≤ 7
  · obtain ⟨rfl, hφ⟩ := hsmall
    exact lt_cyclo_two_mul_three_of_totient_le_seven hm hd h6 hφ
  have hB := cycloBNatAbs_expand_not_dvd (b := 2) hp hd
  have h2p : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega : p ≠ 0) 2
  have hlower : (2 ^ p - 1) ^ Nat.totient m < cycloBNatAbs (2 ^ p) m :=
    sub_one_pow_totient_lt_cycloBNatAbs h2p (by omega)
  have hupper : cycloBNatAbs 2 m ≤ 3 ^ Nat.totient m :=
    cycloBNatAbs_two_le_three_pow
  suffices hkey : m * p * 3 ^ Nat.totient m ≤
      (2 ^ p - 1) ^ Nat.totient m by
    have hgt : m * p * cycloBNatAbs 2 m <
        cycloBNatAbs 2 (m * p) * cycloBNatAbs 2 m := by
      rw [← hB]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hupper)
        (lt_of_le_of_lt hkey hlower)
    exact lt_of_mul_lt_mul_right hgt (Nat.zero_le _)
  by_cases hp_eq : p = 3
  · have hφ8 : 8 ≤ Nat.totient m := by
      by_contra hlt
      push Not at hlt
      exact hsmall ⟨hp_eq, by omega⟩
    subst hp_eq
    have h7 : (2 ^ 3 - 1 : ℕ) = 7 := by norm_num
    rw [h7]
    calc m * 3 * 3 ^ Nat.totient m = (3 * m) * 3 ^ Nat.totient m := by ring
      _ ≤ (3 * (2 * (Nat.totient m) ^ 2)) * 3 ^ Nat.totient m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3
            (le_two_mul_totient_sq hmpos))
      _ = 6 * (Nat.totient m) ^ 2 * 3 ^ Nat.totient m := by ring
      _ ≤ 7 ^ Nat.totient m :=
          six_mul_sq_mul_three_pow_le_seven_pow hφ8
  · have hp5 : 5 ≤ p := by
      by_contra hlt
      push Not at hlt
      interval_cases p
      · exact hp_eq rfl
      · norm_num at hp
    by_cases hφ1 : Nat.totient m = 1
    · have hm2eq : m = 2 := by
        rcases Nat.totient_eq_one_iff.mp hφ1 with h | h
        · omega
        · exact h
      subst hm2eq
      have hφ2v : Nat.totient 2 = 1 := Nat.totient_prime Nat.prime_two
      rw [hφ2v]
      simp only [pow_one]
      have h6p : 6 * p ≤ 2 ^ p - 1 := six_mul_le_two_pow_sub_one hp5
      omega
    · have hφpos : 0 < Nat.totient m := Nat.totient_pos.mpr hmpos
      have hφ2 : 2 ≤ Nat.totient m := by omega
      have hle3 : m ≤ 3 ^ Nat.totient m := le_three_pow_totient hmpos
      have h31le : 31 ≤ 2 ^ p - 1 := by
        have h32 : (32 : ℕ) ≤ 2 ^ p := by
          calc (32 : ℕ) = 2 ^ 5 := by norm_num
            _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp5
        omega
      obtain ⟨t, ht⟩ : ∃ t : ℕ, Nat.totient m = t + 1 :=
        ⟨Nat.totient m - 1, by omega⟩
      have ht1 : 1 ≤ t := by omega
      calc m * p * 3 ^ Nat.totient m
          ≤ (3 ^ Nat.totient m) * p * 3 ^ Nat.totient m :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right p hle3)
        _ = p * 9 ^ Nat.totient m := by
            have h9 : (9 : ℕ) = 3 * 3 := rfl
            rw [h9, mul_pow]
            ring
        _ ≤ (2 ^ p - 1) ^ Nat.totient m := by
            rw [ht, pow_succ' 9 t, pow_succ' (2 ^ p - 1) t]
            calc p * (9 * 9 ^ t) = (3 * p) * (3 * 9 ^ t) := by ring
              _ ≤ (2 ^ p - 1) * 31 ^ t :=
                  Nat.mul_le_mul (three_mul_le_two_pow_sub_one hp5)
                    (three_mul_nine_pow_le_31_pow ht1)
              _ ≤ (2 ^ p - 1) * (2 ^ p - 1) ^ t :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h31le t)

/-- **Size bound, base `2`, non-prime-power exponent.**  For `n ≥ 3`, `n ≠ 6`,
not a prime power: `n < Φ_n(2)`.  Such an `n` has an odd prime divisor `q ≥ 3`
(otherwise `n` would be a power of `2`); writing `n = q * m`, the cases
`q ∣ m` and `q ∤ m` are `lt_cycloBNatAbs_two_of_prime_dvd_mul` and
`lt_cycloBNatAbs_two_of_prime_not_dvd_mul`. -/
theorem lt_cycloBNatAbs_two_of_not_prime_pow {n : ℕ} (hn : 3 ≤ n) (h6 : n ≠ 6)
    (hnpp : ¬ ∃ p s : ℕ, p.Prime ∧ 1 ≤ s ∧ n = p ^ s) :
    n < cycloBNatAbs 2 n := by
  have hn1 : 0 < n := by omega
  have hex2 : ¬ ∃ k : ℕ, n = 2 ^ k := by
    rintro ⟨k, hk⟩
    apply hnpp
    refine ⟨2, k, Nat.prime_two, ?_, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · norm_num at hk
      omega
    · exact hkpos
  obtain ⟨q, hq, hqodd, hqdvd⟩ :=
    exists_odd_prime_dvd_of_not_exists_pow_two hn1 hex2
  obtain ⟨m, hmn⟩ := hqdvd
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hmn
      omega
    · exact h
  have hm2 : 2 ≤ m := by
    by_contra hlt
    push Not at hlt
    have hm1 : m = 1 := by omega
    apply hnpp
    subst hm1
    refine ⟨q, 1, hq, by norm_num, ?_⟩
    rw [hmn]
    simp
  have hq3 : 3 ≤ q := by
    obtain ⟨u, hu⟩ := hqodd
    have h2le := hq.two_le
    omega
  by_cases hdiv : q ∣ m
  · have hA := lt_cycloBNatAbs_two_of_prime_dvd_mul (p := q) (m := m)
      hq hq3 hmpos hdiv
    rw [hmn, mul_comm q m]
    exact hA
  · have h6m : m * q ≠ 6 := by
      intro hmq
      apply h6
      rw [hmn, mul_comm q m]
      exact hmq
    have hB := lt_cycloBNatAbs_two_of_prime_not_dvd_mul (p := q) (m := m)
      hq hq3 hm2 hdiv h6m
    rw [hmn, mul_comm q m]
    exact hB

/-- **Bang's theorem for base `2` (main theorem).**  For every `n ≥ 3` with
`n ≠ 6` there is a prime `q ∣ 2 ^ n - 1` with `orderOf (2 : ZMod q) = n`.
Prime-power exponents are Phase 143's
`exists_primitive_prime_dvd_two_pow_sub_one_of_prime_pow`; the remaining
exponents use `n < Φ_n(2)` (`lt_cycloBNatAbs_two_of_not_prime_pow`) and the
reduction `exists_primitive_prime_dvd_two_pow_sub_one_of_phi_gt`. -/
theorem exists_primitive_prime_dvd_two_pow_sub_one {n : ℕ} (hn : 3 ≤ n)
    (h6 : n ≠ 6) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ n - 1 ∧ orderOf (2 : ZMod q) = n := by
  by_cases hnpp : ∃ p s : ℕ, p.Prime ∧ 1 ≤ s ∧ n = p ^ s
  · obtain ⟨p, s, hp, hs, rfl⟩ := hnpp
    exact exists_primitive_prime_dvd_two_pow_sub_one_of_prime_pow hp hs
  · exact exists_primitive_prime_dvd_two_pow_sub_one_of_phi_gt hn
      (lt_cycloBNatAbs_two_of_not_prime_pow hn h6 hnpp)

/-- **Corollary.**  The primitive prime divisor for base `2` satisfies
`n ∣ q - 1`, hence `n + 1 ≤ q`. -/
theorem exists_primitive_prime_dvd_two_pow_sub_one_and_dvd_sub_one {n : ℕ}
    (hn : 3 ≤ n) (h6 : n ≠ 6) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ n - 1 ∧ orderOf (2 : ZMod q) = n ∧
      n ∣ q - 1 ∧ n + 1 ≤ q := by
  obtain ⟨q, hq, hdvd, hord⟩ :=
    exists_primitive_prime_dvd_two_pow_sub_one hn h6
  exact ⟨q, hq, hdvd, hord, dvd_sub_one_of_orderOf_eq hq (by omega) hord,
    add_one_le_of_orderOf_eq hq (by omega) hord⟩

end ProofGen.Erdos479
