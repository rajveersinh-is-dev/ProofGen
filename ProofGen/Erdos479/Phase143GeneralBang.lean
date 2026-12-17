module

public import ProofGen.Erdos479.Phase139AbcBypass
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.NumberTheory.Multiplicity

/-!
# Erdős Problem 479: Phase 143 — Bang–Zsigmondy for general base `b ≥ 2`

Generalisation of the base-`4` Bang proof in
`ProofGen.Erdos479.Phase139AbcBypass` to an arbitrary base `b ≥ 2`:
a primitive prime divisor of `b ^ n - 1` (a prime `q` with
`orderOf (b : ZMod q) = n`) exists outside the classical exceptions:

- `(b, n) = (2, 1)`: `2 ^ 1 - 1 = 1` has no prime divisor at all;
- `(b, n) = (2, 6)`: `2 ^ 6 - 1 = 63 = 3 ^ 2 * 7`, and
  `orderOf (2 : ZMod 3) = 2`, `orderOf (2 : ZMod 7) = 3`, neither is `6`
  (equivalently `Φ₆(2) = 3`, whose only prime divisor `3` divides `6`);
- `n = 2` with `b + 1` a power of `2` (i.e. `b = 2 ^ k - 1` Mersenne):
  `Φ₂(b) = b + 1 = 2 ^ k`, whose only prime divisor is `2`, and
  `orderOf (b : ZMod 2) = 1 ≠ 2` for odd `b` (and `b + 1` odd forces
  `b = 0` if `b` is even, excluded by `b ≥ 2`).

## Proof route (copy-adapted from Phase 139, base `4` → base `b`)

1. **Classification** (`orderOf_b_eq_ordCompl_of_prime_dvd`): a prime
   `q ∣ Φ_n(b)` satisfies `orderOf (b : ZMod q) = ordCompl[q] n`, via
   Mathlib's `isRoot_cyclotomic_prime_pow_mul_iff_of_charP`.  In
   particular `q ∤ n` implies `orderOf (b : ZMod q) = n`, and `q ∤ b`.
2. **Valuation bound** (`factorization_cycloBNatAbs_le`, for `n ≥ 3`):
   for prime `q ∣ n`, `v_q(Φ_n(b)) ≤ v_q(n)`.  For odd `q` this is
   Phase 139's LTE argument (`Nat.multiplicity_pow_sub_pow`) verbatim
   with base `b` (`q ∤ b` now comes from the classification).  For
   `q = 2`: if `b` is even then `2 ∤ Φ_n(b)`; if `b` is odd and
   `2 ∣ Φ_n(b)` then `ordCompl[2] n = 1`, i.e. `n = 2 ^ s`, and the
   explicit formula `Φ_{2^s}(b) = b ^ (2 ^ (s - 1)) + 1` has
   `v₂ = 1 ≤ s` for `s ≥ 2` (odd square `≡ 1 [MOD 4]`).  The bound is
   **false** for `n = 2`, `q = 2`, `b ≡ 3 [MOD 4]` (e.g. `v₂(Φ₂(3)) = 2 > 1`),
   which is exactly the `n = 2` exception above; `n = 2` is handled
   separately.
3. **Size.** If every prime divisor of `Φ_n(b)` divided `n`, the
   valuation bound gives `Φ_n(b) ∣ n`, hence `Φ_n(b) ≤ n`.  For
   `b ≥ 4` this contradicts `(b - 1) ^ φ(n) < Φ_n(b)` (Mathlib
   `sub_one_pow_totient_lt_natAbs_cyclotomic_eval`) with
   `n ≤ 3 ^ φ(n)` (Phase 139).  For `b = 3` one needs
   `n ≤ 2 ^ φ(n)` outside `n = 6` (`lt_cycloBNatAbs_of_three_le`),
   proved from `n ≤ 2 φ(n) ^ 2` (Phase 139) for `φ(n) ≥ 7` and a finite
   check for `n ≤ 72`; the case `(b, n) = (3, 6)` is given explicitly
   (`Φ₆(3) = 7`, `orderOf (3 : ZMod 7) = 6`).
   For `b = 2` the Mathlib lower bound `(2 - 1) ^ φ(n) = 1` is useless,
   so base `2` is proved here only for **prime-power** exponents
   `n = p ^ s` (`Φ_{p^s}(2) ≥ 1 + 2 ^ (p ^ (s - 1) * (p - 1)) > p ^ s`,
   from the geometric-sum formula
   `Φ_{p^s}(2) = ∑ i < p, (2 ^ (p ^ (s - 1))) ^ i`) plus the separate
   `n = 2` argument.  The remaining base-`2` exponents (`n ≥ 3`
   composite with at least two distinct prime factors, `n ≠` prime
   power) are **not** claimed here.

## What is proved

- `exists_primitive_prime_dvd_pow_sub_one_of_three_le`: for `b ≥ 3`,
  `n ≥ 1`, `¬ (n = 2 ∧ ∃ k, b + 1 = 2 ^ k)`, there is a prime
  `q ∣ b ^ n - 1` with `orderOf (b : ZMod q) = n`.
- `exists_primitive_prime_dvd_two_pow_sub_one_of_prime_pow`: for
  `n = p ^ s` (`p` prime, `s ≥ 1`), there is a prime
  `q ∣ 2 ^ n - 1` with `orderOf (2 : ZMod q) = n`.
- Corollary: such a primitive prime divisor satisfies `n ∣ q - 1`,
  hence `n + 1 ≤ q` (`dvd_sub_one_of_orderOf_eq`,
  `add_one_le_of_orderOf_eq`).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Polynomial

/-- `Φ_n(b)` absolute value as a natural number, for general base `b`. -/
noncomputable def cycloBNatAbs (b n : ℕ) : ℕ :=
  ((Polynomial.cyclotomic n ℤ).eval (b : ℤ)).natAbs

/-- `cycloBNatAbs b n > 0` for `b ≥ 2`, `n ≥ 1` (Phase 129 nonvanishing). -/
theorem cycloBNatAbs_pos {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    0 < cycloBNatAbs b n :=
  Int.natAbs_pos.mpr
    (cyclotomic_eval_ne_zero_of_two_le (a := (b : ℤ)) (by exact_mod_cast hb) hn)

/-- `Φ₁(b) = b - 1` for `b ≥ 1`. -/
theorem cycloBNatAbs_one {b : ℕ} (hb : 1 ≤ b) : cycloBNatAbs b 1 = b - 1 := by
  have hcast : (((b - 1 : ℕ) : ℤ)) = (b : ℤ) - 1 := by
    rw [Nat.cast_sub hb]; simp
  simp only [cycloBNatAbs, Polynomial.cyclotomic_one, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, ← hcast, Int.natAbs_natCast]

/-- `Φ₂(b) = b + 1`. -/
theorem cycloBNatAbs_two {b : ℕ} : cycloBNatAbs b 2 = b + 1 := by
  have hcast : (((b + 1 : ℕ) : ℤ)) = (b : ℤ) + 1 := by push_cast; ring
  simp only [cycloBNatAbs, Polynomial.cyclotomic_two, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, ← hcast, Int.natAbs_natCast]

/-- Root form of a prime divisor of `Φ_d(b)`: if `q` is prime and
`q ∣ Φ_d(b)`, then `(b : ZMod q)` is a root of `cyclotomic d (ZMod q)`. -/
theorem isRoot_cyclotomic_zmod_base_of_prime_dvd {b d q : ℕ} (hq : q.Prime)
    (hdvd : q ∣ cycloBNatAbs b d) :
    (Polynomial.cyclotomic d (ZMod q)).IsRoot (b : ZMod q) := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hdvdZ : ((q : ℕ) : ℤ) ∣ (Polynomial.cyclotomic d ℤ).eval (b : ℤ) := by
    have h1 : ((q : ℕ) : ℤ) ∣ ((cycloBNatAbs b d : ℕ) : ℤ) := by
      exact_mod_cast hdvd
    rw [cycloBNatAbs, Int.natCast_natAbs] at h1
    exact (dvd_abs _ _).mp h1
  have h0 : (((Polynomial.cyclotomic d ℤ).eval (b : ℤ) : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvdZ
  have hroot : (Polynomial.cyclotomic d (ZMod q)).eval ((b : ℤ) : ZMod q) = 0 := by
    have h := Polynomial.cyclotomic.eval_apply (b : ℤ) d (Int.castRingHom (ZMod q))
    exact h.trans h0
  rw [Polynomial.IsRoot.def]
  have hcast : ((b : ℤ) : ZMod q) = (b : ZMod q) := by simp
  rwa [hcast] at hroot

/-- **Cyclotomic classification of prime divisors of `Φ_d(b)`** (general
base).  If `q` is prime, `d ≥ 1`, and `q ∣ Φ_d(b)`, then
`orderOf (b : ZMod q) = ordCompl[q] d`. -/
theorem orderOf_b_eq_ordCompl_of_prime_dvd {b d q : ℕ} (hd : 0 < d)
    (hq : q.Prime) (hdvd : q ∣ cycloBNatAbs b d) :
    orderOf (b : ZMod q) = ordCompl[q] d := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hnotdvd : ¬ q ∣ ordCompl[q] d :=
    Nat.not_dvd_ordCompl hq hd.ne'
  haveI : NeZero ((ordCompl[q] d : ℕ) : ZMod q) :=
    NeZero.of_not_dvd (ZMod q) hnotdvd
  have hroot := isRoot_cyclotomic_zmod_base_of_prime_dvd hq hdvd
  have hdecomp : q ^ (Nat.factorization d q) * ordCompl[q] d = d :=
    Nat.ordProj_mul_ordCompl_eq_self d q
  rw [← hdecomp] at hroot
  have hprim : IsPrimitiveRoot (b : ZMod q) (ordCompl[q] d) :=
    (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP).mp hroot
  exact IsPrimitiveRoot.iff_orderOf.mp hprim

/-- **Primitive case of the classification.**  If `q` is prime, `d ≥ 1`,
`q ∣ Φ_d(b)` and `q ∤ d`, then `orderOf (b : ZMod q) = d`. -/
theorem orderOf_b_eq_of_prime_dvd_of_not_dvd {b d q : ℕ} (hd : 0 < d)
    (hq : q.Prime) (hdvd : q ∣ cycloBNatAbs b d) (hndvd : ¬ q ∣ d) :
    orderOf (b : ZMod q) = d := by
  rw [orderOf_b_eq_ordCompl_of_prime_dvd hd hq hdvd,
    Nat.ordCompl_eq_self_iff_zero_or_not_dvd d hq |>.mpr (Or.inr hndvd)]

/-- A prime divisor of `Φ_d(b)` (`d ≥ 1`) never divides the base `b`
(otherwise `orderOf 0 = 0` would equal `ordCompl[q] d ≥ 1`). -/
theorem not_dvd_base_of_prime_dvd_cycloB {b d q : ℕ} (hd : 0 < d)
    (hq : q.Prime) (hdvd : q ∣ cycloBNatAbs b d) : ¬ q ∣ b := by
  haveI : Fact q.Prime := ⟨hq⟩
  intro hqb
  have hord := orderOf_b_eq_ordCompl_of_prime_dvd hd hq hdvd
  have hb0 : (b : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff b q).mpr hqb
  rw [hb0, orderOf_zero] at hord
  have hmpos : 0 < ordCompl[q] d := Nat.ordCompl_pos q hd.ne'
  omega

/-- **Product formula.** For `b ≥ 2`, `N ≥ 1`:
`∏ d ∈ N.divisors, Φ_d(b) = b ^ N - 1` in `ℕ`. -/
theorem prod_cycloBNatAbs_eq {b N : ℕ} (hb : 2 ≤ b) (hN : 0 < N) :
    ∏ d ∈ N.divisors, cycloBNatAbs b d = b ^ N - 1 := by
  have hprodZ : ∏ d ∈ N.divisors, (Polynomial.cyclotomic d ℤ).eval (b : ℤ) =
      (b : ℤ) ^ N - 1 := by
    have h := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hN ℤ
    have hev := congrArg (fun P : ℤ[X] => P.eval (b : ℤ)) h
    simp only [Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_sub] at hev
    exact hev
  have hnatAbs := congrArg Int.natAbs hprodZ
  rw [Int.natAbs_prod] at hnatAbs
  have hge : (1 : ℕ) ≤ b ^ N := Nat.one_le_pow N b (by omega)
  have hcast : ((b ^ N - 1 : ℕ) : ℤ) = (b : ℤ) ^ N - 1 := by
    rw [Nat.cast_sub hge]
    push_cast
    ring
  have hRHS : ((b : ℤ) ^ N - 1).natAbs = b ^ N - 1 := by
    rw [← hcast, Int.natAbs_natCast]
  rw [hRHS] at hnatAbs
  exact hnatAbs

/-- **Factorization form of the product formula.** -/
theorem factorization_pow_sub_one_eq_sum {b N q : ℕ} (hb : 2 ≤ b) (hN : 0 < N) :
    (b ^ N - 1).factorization q =
      ∑ d ∈ N.divisors, (cycloBNatAbs b d).factorization q := by
  rw [← prod_cycloBNatAbs_eq hb hN]
  exact Nat.factorization_prod_apply (fun d hd =>
    (cycloBNatAbs_pos hb (Nat.pos_of_mem_divisors hd)).ne')

/-- **Lower bound for `Φ_d(b)`.**  For `b ≠ 1`, `d ≥ 2`:
`(b - 1) ^ φ(d) < Φ_d(b)` (Mathlib
`sub_one_pow_totient_lt_natAbs_cyclotomic_eval`, general base). -/
theorem sub_one_pow_totient_lt_cycloBNatAbs {b d : ℕ} (hb : 2 ≤ b) (hd : 1 < d) :
    (b - 1) ^ Nat.totient d < cycloBNatAbs b d := by
  have h := Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval
    (n := d) (q := b) hd (by omega)
  simpa [cycloBNatAbs] using h

/-- `Φ_{2^s}(b) = b ^ (2 ^ (s - 1)) + 1` for `s ≥ 1`
(`cyclotomic_prime_pow_eq_geom_sum` at `p = 2`). -/
theorem cycloBNatAbs_two_pow {b s : ℕ} (hs : 1 ≤ s) :
    cycloBNatAbs b (2 ^ s) = b ^ (2 ^ (s - 1)) + 1 := by
  have hs' : (2 : ℕ) ^ s = 2 ^ ((s - 1) + 1) := by
    congr 1
    omega
  have hpoly : Polynomial.cyclotomic (2 ^ s) ℤ = ∑ i ∈ Finset.range 2, (Polynomial.X ^ (2 ^ (s - 1))) ^ i := by
    rw [hs']
    exact Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two
  have heval : (Polynomial.cyclotomic (2 ^ s) ℤ).eval (b : ℤ) =
      (b : ℤ) ^ (2 ^ (s - 1)) + 1 := by
    rw [hpoly]
    simp [Finset.sum_range_succ]
    ring
  have hcast : ((b ^ (2 ^ (s - 1)) + 1 : ℕ) : ℤ) = (b : ℤ) ^ (2 ^ (s - 1)) + 1 := by
    push_cast
    ring
  simp only [cycloBNatAbs, heval, ← hcast, Int.natAbs_natCast]

/-- **Valuation bound for `Φ_n(b)`, odd prime case.**  For odd prime
`q ∣ n ≥ 1`, `v_q(Φ_n(b)) ≤ v_q(n)`.  Verbatim copy-adaptation of
Phase 139's `factorization_cycloFourNatAbs_le` (base `4` → base `b`;
`q ∤ b ^ m` now follows from `not_dvd_base_of_prime_dvd_cycloB`). -/
theorem factorization_cycloBNatAbs_le_of_odd {b n q : ℕ} (hb : 2 ≤ b) (hn : 0 < n)
    (hq : q.Prime) (hqodd : Odd q) (hqdvd : q ∣ n) :
    (cycloBNatAbs b n).factorization q ≤ n.factorization q := by
  by_cases hqB : q ∣ cycloBNatAbs b n
  swap
  · rw [Nat.factorization_eq_zero_of_not_dvd hqB]
    exact Nat.zero_le _
  set s := n.factorization q with hsdef
  set m := ordCompl[q] n with hmdef
  have hspos : 0 < s := hq.factorization_pos_of_dvd hn.ne' hqdvd
  have hmpos : 0 < m := Nat.ordCompl_pos q hn.ne'
  have hdecomp : q ^ s * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hordn : orderOf (b : ZMod q) = m :=
    orderOf_b_eq_ordCompl_of_prime_dvd hn hq hqB
  have hmlt : m < n := by
    have hqs : 2 ≤ q ^ s :=
      le_trans hq.two_le (Nat.le_self_pow hspos.ne' q)
    calc m = 1 * m := (one_mul m).symm
      _ < q ^ s * m := (Nat.mul_lt_mul_right hmpos).mpr (by omega)
      _ = n := hdecomp
  have hpow1 : (b : ZMod q) ^ m = 1 := by
    rw [← hordn]
    exact pow_orderOf_eq_one _
  have hdvd1 : q ∣ b ^ m - 1 := by
    have hmodeq : b ^ m ≡ 1 [MOD q] := by
      have hcast : ((b ^ m : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
        push_cast
        exact hpow1
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow m b (by omega))).mp hmodeq.symm
  have hnotdvd : ¬ q ∣ b ^ m := by
    intro hd
    exact not_dvd_base_of_prime_dvd_cycloB hn hq hqB (hq.dvd_of_dvd_pow hd)
  have hLTEfact : (b ^ n - 1).factorization q =
      (b ^ m - 1).factorization q + s := by
    haveI : Fact q.Prime := ⟨hq⟩
    have hyx : (1 : ℕ) < b ^ m := Nat.one_lt_pow hmpos.ne' (by omega)
    have hLTE := Nat.multiplicity_pow_sub_pow (p := q) (x := b ^ m) (y := 1)
      (n := q ^ s) hqodd hyx hdvd1 hnotdvd
      (pow_ne_zero s hq.ne_zero)
    have hexpEq : m * q ^ s = n := by rw [mul_comm]; exact hdecomp
    simp only [one_pow, ← pow_mul, hexpEq] at hLTE
    simp only [Nat.multiplicity_eq_factorization hq] at hLTE
    rw [Nat.factorization_pow_self hq] at hLTE
    exact hLTE
  have hqnm : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hn.ne'
  have hTotalm : (b ^ m - 1).factorization q =
      (cycloBNatAbs b m).factorization q := by
    rw [factorization_pow_sub_one_eq_sum hb hmpos]
    refine Finset.sum_eq_single m (fun d hd hdm => ?_) (fun hmnot => ?_)
    · rw [Nat.factorization_eq_zero_of_not_dvd]
      intro hdvdB
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hqnd : ¬ q ∣ d := fun hqd =>
        hqnm (dvd_trans hqd (Nat.dvd_of_mem_divisors hd))
      have hordd := orderOf_b_eq_ordCompl_of_prime_dvd hdpos hq hdvdB
      rw [Nat.ordCompl_eq_self_iff_zero_or_not_dvd d hq |>.mpr
        (Or.inr hqnd)] at hordd
      rw [hordn] at hordd
      exact hdm hordd.symm
    · exact absurd (Nat.mem_divisors_self m hmpos.ne') hmnot
  have hpair : (cycloBNatAbs b m).factorization q +
      (cycloBNatAbs b n).factorization q ≤
      (b ^ n - 1).factorization q := by
    rw [factorization_pow_sub_one_eq_sum hb hn]
    have hsub : ({m, n} : Finset ℕ) ⊆ n.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨Nat.ordCompl_dvd n q, hn.ne'⟩
      · exact Nat.mem_divisors_self _ hn.ne'
    have hle : (∑ d ∈ ({m, n} : Finset ℕ),
          (cycloBNatAbs b d).factorization q) ≤
        ∑ d ∈ n.divisors, (cycloBNatAbs b d).factorization q :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun d _ _ => Nat.zero_le _)
    rwa [Finset.sum_pair (show m ≠ n by omega)] at hle
  rw [hLTEfact, hTotalm] at hpair
  omega

/-- **Valuation bound for `Φ_n(b)`, prime `2`, `n ≥ 3`.**  If `b` is
even, `2 ∤ Φ_n(b)`.  If `b` is odd and `2 ∣ Φ_n(b)`, the classification
forces `ordCompl[2] n = 1`, i.e. `n = 2 ^ s` with `s ≥ 2`, and then
`Φ_n(b) = b ^ (2 ^ (s - 1)) + 1 ≡ 2 [MOD 4]`, so `v₂(Φ_n(b)) = 1 ≤ s`. -/
theorem factorization_cycloBNatAbs_two_le {b n : ℕ} (hb : 2 ≤ b) (hn : 3 ≤ n)
    (h2dvd : 2 ∣ n) :
    (cycloBNatAbs b n).factorization 2 ≤ n.factorization 2 := by
  by_cases hB : 2 ∣ cycloBNatAbs b n
  swap
  · rw [Nat.factorization_eq_zero_of_not_dvd hB]
    exact Nat.zero_le _
  by_cases hbEven : Even b
  · exfalso
    have hord := orderOf_b_eq_ordCompl_of_prime_dvd (by omega) (q := 2)
      Nat.prime_two hB
    have hmpos : 0 < ordCompl[2] n := Nat.ordCompl_pos 2 (by omega)
    have hb0 : (b : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff b 2).mpr (even_iff_two_dvd.mp hbEven)
    rw [hb0, orderOf_zero] at hord
    omega
  · have hbOdd : Odd b := Nat.not_even_iff_odd.mp hbEven
    have hord := orderOf_b_eq_ordCompl_of_prime_dvd (by omega) (q := 2)
      Nat.prime_two hB
    have hbcast : (b : ZMod 2) = 1 := by
      have hmod : b % 2 = 1 := Nat.odd_iff.mp hbOdd
      apply (ZMod.natCast_eq_natCast_iff b 1 2).mpr
      exact hmod
    rw [hbcast, orderOf_one] at hord
    set s := n.factorization 2 with hsdef
    have hn_eq : n = 2 ^ s := by
      have hdecomp : 2 ^ s * ordCompl[2] n = n :=
        Nat.ordProj_mul_ordCompl_eq_self n 2
      rw [← hord, mul_one] at hdecomp
      exact hdecomp.symm
    have hs2 : 2 ≤ s := by
      by_contra hlt
      push Not at hlt
      have hle2 : 2 ^ s ≤ 2 := by
        have h : (2 : ℕ) ^ s ≤ 2 ^ 1 :=
          Nat.pow_le_pow_right (by norm_num) (show s ≤ 1 by omega)
        simpa using h
      omega
    rw [hn_eq, cycloBNatAbs_two_pow (by omega : 1 ≤ s)]
    suffices hle1 : (b ^ (2 ^ (s - 1)) + 1).factorization 2 ≤ 1 by omega
    by_contra hgt
    push Not at hgt
    have hBne : b ^ (2 ^ (s - 1)) + 1 ≠ 0 := by positivity
    have hdvd4 : (2 : ℕ) ^ 2 ∣ b ^ (2 ^ (s - 1)) + 1 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hBne).mpr hgt
    have hexp : (2 : ℕ) ^ (s - 1) = 2 ^ (s - 2) * 2 := by
      rw [show s - 1 = (s - 2) + 1 by omega, pow_succ]
    have hBmod4 : ((b ^ (2 ^ (s - 1)) + 1 : ℕ) : ℤ) % 4 = 0 := by
      have hdvdZ : (((2 : ℕ) ^ 2 : ℕ) : ℤ) ∣ ((b ^ (2 ^ (s - 1)) + 1 : ℕ) : ℤ) := by
        exact_mod_cast hdvd4
      have h0 := (Int.dvd_iff_emod_eq_zero).mp hdvdZ
      simpa using h0
    have hsqInt : (((b ^ (2 ^ (s - 2)) : ℕ) : ℤ)) ^ 2 % 4 = 1 :=
      Int.sq_emod_four_eq_one_of_odd (by exact_mod_cast hbOdd.pow)
    have hcastB : ((b ^ (2 ^ (s - 1)) + 1 : ℕ) : ℤ) =
        (((b ^ (2 ^ (s - 2)) : ℕ) : ℤ)) ^ 2 + 1 := by
      push_cast
      rw [hexp, pow_mul]
    rw [hcastB, Int.add_emod, hsqInt] at hBmod4
    norm_num at hBmod4

/-- **Valuation bound for `Φ_n(b)`, `n ≥ 3` (all primes).**  For prime
`q ∣ n`, `v_q(Φ_n(b)) ≤ v_q(n)`.  (False without `n ≥ 3` at
`q = 2`, `n = 2`, `b ≡ 3 [MOD 4]`.) -/
theorem factorization_cycloBNatAbs_le {b n q : ℕ} (hb : 2 ≤ b) (hn : 3 ≤ n)
    (hq : q.Prime) (hqdvd : q ∣ n) :
    (cycloBNatAbs b n).factorization q ≤ n.factorization q := by
  by_cases hq2 : q = 2
  · subst hq2
    exact factorization_cycloBNatAbs_two_le hb hn hqdvd
  · exact factorization_cycloBNatAbs_le_of_odd hb (by omega) hq
      (hq.odd_of_ne_two hq2) hqdvd

/-- `2 * k ^ 2 ≤ 2 ^ k` for `k ≥ 7` (induction from `k = 7`). -/
theorem two_mul_sq_le_two_pow_of_seven_le {k : ℕ} (hk : 7 ≤ k) :
    2 * k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk2 : 2 * k + 1 ≤ k ^ 2 := by
      calc 2 * k + 1 ≤ 3 * k := by omega
        _ ≤ k ^ 2 := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (by omega) (Nat.zero_le k)
    have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by
      have hexp : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      omega
    calc 2 * (k + 1) ^ 2 ≤ 2 * (2 * k ^ 2) := Nat.mul_le_mul_left 2 h1
      _ ≤ 2 ^ k * 2 := by
        have h := Nat.mul_le_mul_right 2 ih
        omega
      _ = 2 ^ (k + 1) := (pow_succ 2 k).symm

/-- **Totient size bound at base `2`.**  For `n ≥ 1`,
`n ≤ 2 ^ φ(n)` unless `n = 6` (where `φ(6) = 2`, `2 ^ 2 = 4 < 6`).
For `φ(n) ≥ 7` this is `n ≤ 2 φ(n) ^ 2 ≤ 2 ^ φ(n)`
(Phase 139 `le_two_mul_totient_sq`); for `φ(n) ≤ 6` one has
`n ≤ 72` and the claim is a finite check. -/
theorem le_two_pow_totient_or_eq_six {n : ℕ} (hn : 0 < n) :
    n ≤ 2 ^ Nat.totient n ∨ n = 6 := by
  by_cases hφ : 7 ≤ Nat.totient n
  · left
    exact le_trans (le_two_mul_totient_sq hn)
      (two_mul_sq_le_two_pow_of_seven_le hφ)
  · push Not at hφ
    have hn72 : n ≤ 72 := by
      have h := le_two_mul_totient_sq hn
      have hφ2 : (Nat.totient n) ^ 2 ≤ 6 ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases n <;> decide

/-- **Size bound, base `b ≥ 3`.**  For `b ≥ 3`, `n ≥ 3`,
`(b, n) ≠ (3, 6)`: `n < Φ_n(b)`.  From `(b - 1) ^ φ(n) < Φ_n(b)`
and `n ≤ (b - 1) ^ φ(n)`: for `b ≥ 4` via `n ≤ 3 ^ φ(n)`
(Phase 139), for `b = 3` via `n ≤ 2 ^ φ(n)` outside `n = 6`. -/
theorem lt_cycloBNatAbs_of_three_le {b n : ℕ} (hb : 3 ≤ b) (hn : 3 ≤ n)
    (h6 : ¬ (b = 3 ∧ n = 6)) : n < cycloBNatAbs b n := by
  have hlt := sub_one_pow_totient_lt_cycloBNatAbs (b := b) (d := n)
    (by omega) (by omega)
  have hle : n ≤ (b - 1) ^ Nat.totient n := by
    by_cases hb3 : b = 3
    · subst hb3
      rcases le_two_pow_totient_or_eq_six (n := n) (by omega) with h | h
      · exact h
      · exfalso
        exact h6 ⟨rfl, h⟩
    · calc n ≤ 3 ^ Nat.totient n := le_three_pow_totient (by omega)
        _ ≤ (b - 1) ^ Nat.totient n :=
          Nat.pow_le_pow_left (by omega) _
  omega

/-- `Φ_{p^s}(b) = ∑ i < p, (b ^ (p ^ (s - 1))) ^ i` for prime `p`,
`s ≥ 1` (geometric-sum formula). -/
theorem cycloBNatAbs_prime_pow {b p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) :
    cycloBNatAbs b (p ^ s) = ∑ i ∈ Finset.range p, (b ^ (p ^ (s - 1))) ^ i := by
  have hps : p ^ s = p ^ ((s - 1) + 1) := by
    congr 1
    omega
  have hpoly : Polynomial.cyclotomic (p ^ s) ℤ =
      ∑ i ∈ Finset.range p, (Polynomial.X ^ (p ^ (s - 1))) ^ i := by
    rw [hps]
    exact Polynomial.cyclotomic_prime_pow_eq_geom_sum hp
  have heval : (Polynomial.cyclotomic (p ^ s) ℤ).eval (b : ℤ) =
      ((∑ i ∈ Finset.range p, (b ^ (p ^ (s - 1))) ^ i : ℕ) : ℤ) := by
    rw [hpoly]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
    push_cast
    rfl
  simp only [cycloBNatAbs, heval, Int.natAbs_natCast]

/-- `p ≤ 2 ^ (p - 1)` for `p ≥ 2`. -/
theorem le_two_pow_pred {p : ℕ} (hp : 2 ≤ p) : p ≤ 2 ^ (p - 1) := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h : (2 : ℕ) ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_succ]
      ring
    have hgoal : k + 1 ≤ 2 ^ (k + 1 - 1) := by
      rw [Nat.add_sub_cancel, h]
      omega
    exact hgoal

/-- **Size bound, base `2`, prime-power exponent.**
`p ^ s < Φ_{p^s}(2)` for prime `p`, `s ≥ 1`.  The geometric sum
`∑ i < p, (2 ^ (p ^ (s - 1))) ^ i` is at least its `i = 0` and
`i = p - 1` terms, `1 + 2 ^ (p ^ (s - 1) * (p - 1))`, and
`p ^ s ≤ 2 ^ ((p - 1) * s) ≤ 2 ^ ((p - 1) * p ^ (s - 1))` since
`p ≤ 2 ^ (p - 1)` and `s ≤ p ^ (s - 1)`. -/
theorem lt_cycloBNatAbs_two_prime_pow {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) :
    p ^ s < cycloBNatAbs 2 (p ^ s) := by
  rw [cycloBNatAbs_prime_pow hp hs]
  set T : ℕ := 2 ^ (p ^ (s - 1)) with hT
  have hsumge : 1 + T ^ (p - 1) ≤ ∑ i ∈ Finset.range p, T ^ i := by
    have hsub : ({0, p - 1} : Finset ℕ) ⊆ Finset.range p := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_range.mpr hp.pos
      · exact Finset.mem_range.mpr (by have := hp.two_le; omega)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun i => T ^ i) (fun i _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (show (0 : ℕ) ≠ p - 1 by have := hp.two_le; omega)] at hle
    simpa using hle
  have hple : p ≤ 2 ^ (p - 1) := le_two_pow_pred hp.two_le
  have hsle : s ≤ p ^ (s - 1) := by
    calc s ≤ 2 ^ (s - 1) := by
          have h := Nat.lt_two_pow_self (n := s - 1)
          omega
      _ ≤ p ^ (s - 1) := Nat.pow_le_pow_left hp.two_le _
  have hexple : (p - 1) * s ≤ p ^ (s - 1) * (p - 1) := by
    rw [mul_comm (p - 1) s]
    exact mul_le_mul_of_nonneg_right hsle (Nat.zero_le _)
  have hbound : p ^ s ≤ T ^ (p - 1) := by
    calc p ^ s ≤ (2 ^ (p - 1)) ^ s := Nat.pow_le_pow_left hple s
      _ = 2 ^ ((p - 1) * s) := (pow_mul 2 (p - 1) s).symm
      _ ≤ 2 ^ (p ^ (s - 1) * (p - 1)) :=
          Nat.pow_le_pow_right (by norm_num) hexple
      _ = T ^ (p - 1) := by rw [hT, pow_mul]
  omega

/-- `q ∣ b ^ n - 1` from `orderOf (b : ZMod q) = n`. -/
theorem dvd_pow_sub_one_of_orderOf_eq {b q n : ℕ} (hb : 2 ≤ b) (hq : q.Prime)
    (hord : orderOf (b : ZMod q) = n) : q ∣ b ^ n - 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hpow1 : (b : ZMod q) ^ n = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one _
  have hmodeq : b ^ n ≡ 1 [MOD q] := by
    have hcast : ((b ^ n : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      push_cast
      exact hpow1
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow n b (by omega))).mp hmodeq.symm

/-- **Primitive divisor congruence (general base).**  If `q` is prime,
`n > 0`, and `orderOf (b : ZMod q) = n`, then `n ∣ q - 1`. -/
theorem dvd_sub_one_of_orderOf_eq {b q n : ℕ} (hq : q.Prime)
    (hn : 0 < n) (hord : orderOf (b : ZMod q) = n) : n ∣ q - 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hbne : (b : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, orderOf_zero] at hord
    omega
  have h := ZMod.orderOf_dvd_card_sub_one hbne
  rwa [hord] at h

/-- **Primitive divisor size (general base).**  If `q` is prime,
`orderOf (b : ZMod q) = n` with `n > 0`, then `n + 1 ≤ q`. -/
theorem add_one_le_of_orderOf_eq {b q n : ℕ} (hq : q.Prime)
    (hn : 0 < n) (hord : orderOf (b : ZMod q) = n) : n + 1 ≤ q := by
  have hdvd := dvd_sub_one_of_orderOf_eq hq hn hord
  have hle : n ≤ q - 1 :=
    Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  omega

/-- **Conversion.**  A prime divisor `q` of `Φ_n(b)` with `q ∤ n` is a
primitive prime divisor of `b ^ n - 1`. -/
theorem exists_primitive_of_exists_prime_dvd_not_dvd {b n : ℕ} (hb : 2 ≤ b)
    (hn : 0 < n)
    (h : ∃ q : ℕ, q.Prime ∧ q ∣ cycloBNatAbs b n ∧ ¬ q ∣ n) :
    ∃ q : ℕ, q.Prime ∧ q ∣ b ^ n - 1 ∧ orderOf (b : ZMod q) = n := by
  obtain ⟨q, hq, hqdvd, hqndvd⟩ := h
  have hord : orderOf (b : ZMod q) = n :=
    orderOf_b_eq_of_prime_dvd_of_not_dvd hn hq hqdvd hqndvd
  exact ⟨q, hq, dvd_pow_sub_one_of_orderOf_eq hb hq hord, hord⟩

/-- **Size-contradiction step.**  For `b ≥ 2`, `n ≥ 3` with
`n < Φ_n(b)`, there is a prime divisor of `Φ_n(b)` not dividing `n`:
otherwise the valuation bound gives `Φ_n(b) ∣ n`. -/
theorem exists_prime_dvd_cycloBNatAbs_not_dvd_of_lt {b n : ℕ} (hb : 2 ≤ b)
    (hn : 3 ≤ n) (hsize : n < cycloBNatAbs b n) :
    ∃ q : ℕ, q.Prime ∧ q ∣ cycloBNatAbs b n ∧ ¬ q ∣ n := by
  by_contra hcon
  push Not at hcon
  have hdvdBn : cycloBNatAbs b n ∣ n := by
    refine (Nat.factorization_le_iff_dvd
      (cycloBNatAbs_pos hb (by omega)).ne' (by omega)).mp (fun q => ?_)
    by_cases hqprime : q.Prime
    · by_cases hqdvdB : q ∣ cycloBNatAbs b n
      · exact factorization_cycloBNatAbs_le hb hn hqprime
          (hcon q hqprime hqdvdB)
      · rw [Nat.factorization_eq_zero_of_not_dvd hqdvdB]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hqprime]
      exact Nat.zero_le _
  have hle : cycloBNatAbs b n ≤ n := Nat.le_of_dvd (by omega) hdvdBn
  omega

/-- **Case `n = 1`, `b ≥ 3`.**  `Φ₁(b) = b - 1 ≥ 2` has a prime divisor,
which automatically satisfies `q ∤ 1`. -/
theorem exists_prime_dvd_cycloBNatAbs_not_dvd_of_one {b : ℕ} (hb : 3 ≤ b) :
    ∃ q : ℕ, q.Prime ∧ q ∣ cycloBNatAbs b 1 ∧ ¬ q ∣ 1 := by
  have hne1 : cycloBNatAbs b 1 ≠ 1 := by
    rw [cycloBNatAbs_one (by omega)]
    omega
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
  exact ⟨q, hq, hqdvd, fun h => hq.ne_one (Nat.dvd_one.mp h)⟩

/-- A positive integer that is not a power of `2` has an odd prime
divisor (strong induction stripping factors of `2`). -/
theorem exists_odd_prime_dvd_of_not_exists_pow_two {m : ℕ} (hm : 0 < m)
    (hnex : ¬ ∃ k : ℕ, m = 2 ^ k) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hmEven : Even m
    · obtain ⟨m', hm'⟩ : ∃ m', m = 2 * m' := even_iff_two_dvd.mp hmEven
      have hm'pos : 0 < m' := by omega
      have hm'lt : m' < m := by omega
      have hnex' : ¬ ∃ k : ℕ, m' = 2 ^ k := by
        rintro ⟨k, hk⟩
        apply hnex
        exact ⟨k + 1, by rw [hm', hk, pow_succ, mul_comm]⟩
      obtain ⟨q, hq, hqodd, hqdvd⟩ := ih m' hm'lt hm'pos hnex'
      exact ⟨q, hq, hqodd, dvd_trans hqdvd ⟨2, by rw [hm', mul_comm]⟩⟩
    · have hm1 : m ≠ 1 := by
        rintro rfl
        exact hnex ⟨0, by norm_num⟩
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hm1
      refine ⟨q, hq, ?_, hqdvd⟩
      rcases hq.eq_two_or_odd with h2 | hodd
      · exfalso
        apply hmEven
        rw [even_iff_two_dvd, ← h2]
        exact hqdvd
      · exact Nat.odd_iff.mpr hodd

/-- **Case `n = 2`.**  If `b + 1` is not a power of `2`, it has an odd
prime divisor `q`, and `q ∤ 2`. -/
theorem exists_prime_dvd_cycloBNatAbs_not_dvd_of_two {b : ℕ} (hb : 2 ≤ b)
    (hex : ¬ ∃ k : ℕ, b + 1 = 2 ^ k) :
    ∃ q : ℕ, q.Prime ∧ q ∣ cycloBNatAbs b 2 ∧ ¬ q ∣ 2 := by
  obtain ⟨q, hq, hqodd, hqdvd⟩ :=
    exists_odd_prime_dvd_of_not_exists_pow_two (m := b + 1) (by omega) hex
  refine ⟨q, hq, by rwa [cycloBNatAbs_two], ?_⟩
  intro hq2dvd
  have hqeq : q = 2 :=
    (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2dvd
  subst hqeq
  exact absurd hqodd (by decide)

/-- `Φ₆(3) = 7`. -/
theorem cycloBNatAbs_three_six : cycloBNatAbs 3 6 = 7 := by
  norm_num [cycloBNatAbs, Polynomial.cyclotomic_six]

/-- `Φ₆(2) = 3`: the prime divisor `3` of `Φ₆(2)` divides `6`, which
is why `(b, n) = (2, 6)` is a genuine Bang exception. -/
theorem cycloBNatAbs_two_six : cycloBNatAbs 2 6 = 3 := by
  norm_num [cycloBNatAbs, Polynomial.cyclotomic_six]

/-- `orderOf (3 : ZMod 7) = 6`: the explicit primitive divisor for
`(b, n) = (3, 6)`. -/
theorem orderOf_three_zmod_seven : orderOf (3 : ZMod 7) = 6 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  intro p hp hpdvd
  have hp2 : p = 2 ∨ p = 3 := by
    have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hpdvd
    have hpos : 0 < p := hp.pos
    interval_cases p <;> norm_num at hp <;> norm_num at hpdvd <;> norm_num
  rcases hp2 with rfl | rfl <;> decide

/-- **Bang for bases `b ≥ 3` (main theorem).**  For `b ≥ 3`, `n ≥ 1`,
unless `n = 2` and `b + 1` is a power of `2`, there is a prime
`q ∣ b ^ n - 1` with `orderOf (b : ZMod q) = n`. -/
theorem exists_primitive_prime_dvd_pow_sub_one_of_three_le {b n : ℕ}
    (hb : 3 ≤ b) (hn : 1 ≤ n) (hex : ¬ (n = 2 ∧ ∃ k : ℕ, b + 1 = 2 ^ k)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ b ^ n - 1 ∧ orderOf (b : ZMod q) = n := by
  by_cases hn1 : n = 1
  · subst hn1
    exact exists_primitive_of_exists_prime_dvd_not_dvd (by omega) (by norm_num)
      (exists_prime_dvd_cycloBNatAbs_not_dvd_of_one hb)
  by_cases hn2 : n = 2
  · subst hn2
    have hex2 : ¬ ∃ k : ℕ, b + 1 = 2 ^ k := fun hk => hex ⟨rfl, hk⟩
    exact exists_primitive_of_exists_prime_dvd_not_dvd (by omega) (by norm_num)
      (exists_prime_dvd_cycloBNatAbs_not_dvd_of_two (by omega) hex2)
  · have hn3 : 3 ≤ n := by omega
    by_cases h36 : b = 3 ∧ n = 6
    · obtain ⟨rfl, rfl⟩ := h36
      exact ⟨7, by norm_num, by norm_num, orderOf_three_zmod_seven⟩
    · exact exists_primitive_of_exists_prime_dvd_not_dvd (by omega) (by omega)
        (exists_prime_dvd_cycloBNatAbs_not_dvd_of_lt (by omega) hn3
          (lt_cycloBNatAbs_of_three_le hb hn3 h36))

/-- **Corollary (C).**  The primitive prime divisor for `b ≥ 3` above
satisfies `n ∣ q - 1`, hence `n + 1 ≤ q`. -/
theorem exists_primitive_prime_dvd_pow_sub_one_and_dvd_sub_one_of_three_le
    {b n : ℕ} (hb : 3 ≤ b) (hn : 1 ≤ n)
    (hex : ¬ (n = 2 ∧ ∃ k : ℕ, b + 1 = 2 ^ k)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ b ^ n - 1 ∧ orderOf (b : ZMod q) = n ∧
      n ∣ q - 1 ∧ n + 1 ≤ q := by
  obtain ⟨q, hq, hqdvd, hord⟩ :=
    exists_primitive_prime_dvd_pow_sub_one_of_three_le hb hn hex
  exact ⟨q, hq, hqdvd, hord, dvd_sub_one_of_orderOf_eq hq (by omega) hord,
    add_one_le_of_orderOf_eq hq (by omega) hord⟩

/-- **Bang for base `2`, prime-power exponents.**  For prime `p` and
`s ≥ 1`, there is a prime `q ∣ 2 ^ (p ^ s) - 1` with
`orderOf (2 : ZMod q) = p ^ s`.  (Base-`2` exponents that are not
prime powers, `n ≥ 3`, are not claimed here: the size bound
`(b - 1) ^ φ(n) < Φ_n(b)` degenerates to `1 < Φ_n(2)` at `b = 2`.) -/
theorem exists_primitive_prime_dvd_two_pow_sub_one_of_prime_pow {p s : ℕ}
    (hp : p.Prime) (hs : 1 ≤ s) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ (p ^ s) - 1 ∧ orderOf (2 : ZMod q) = p ^ s := by
  by_cases hn2 : p ^ s = 2
  · have hnex3 : ¬ ∃ k : ℕ, 2 + 1 = 2 ^ k := by
      rintro ⟨k, hk⟩
      have hk1 : k ≤ 1 := by
        by_contra hlt
        push Not at hlt
        have hle4 : (2 : ℕ) ^ 2 ≤ 2 ^ k :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases k <;> norm_num at hk
    obtain ⟨q, hq, hqdvdB, hqndvd⟩ :=
      exists_prime_dvd_cycloBNatAbs_not_dvd_of_two (b := 2) (by norm_num) hnex3
    have hord2 : orderOf (2 : ZMod q) = 2 :=
      orderOf_b_eq_of_prime_dvd_of_not_dvd (by norm_num) hq hqdvdB hqndvd
    refine ⟨q, hq, ?_, by rw [hn2]; exact hord2⟩
    rw [hn2]
    exact dvd_pow_sub_one_of_orderOf_eq (by norm_num) hq hord2
  · have hn3 : 3 ≤ p ^ s := by
      have hge : 2 ≤ p ^ s :=
        le_trans hp.two_le (Nat.le_self_pow (show s ≠ 0 by omega) p)
      omega
    exact exists_primitive_of_exists_prime_dvd_not_dvd (by norm_num) (by omega)
      (exists_prime_dvd_cycloBNatAbs_not_dvd_of_lt (by norm_num) hn3
        (lt_cycloBNatAbs_two_prime_pow hp hs))

end ProofGen.Erdos479
