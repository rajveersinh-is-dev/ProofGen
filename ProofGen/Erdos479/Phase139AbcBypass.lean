module

public import ProofGen.Erdos479.Phase19ABC
public import ProofGen.Erdos479.Phase129TailCount
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.NumberTheory.Multiplicity

/-!
# Erdős Problem 479: Phase 139 — AbcPow10 Bypass Attempt for `k = 4 ^ a`

Gate G135 (roadmap `research/ROADMAP_Erdos479.md`, Phase 135): for a specific
family, prove `omegaFour k p > 0` eventually unconditionally, bypassing
`AbcPow10`, via primitive prime divisors of `4 ^ p - k`.

## Mathlib search (performed before proving)

- `Zsigmondy`: **no hits** in the vendored Mathlib tree.
- `primitive prime divisor` / `Primitive Prime Divisor`: **no hits**.
- `Bang`: only hit is `Lean.Parser.Tactic.simpaUsingBang` (a parser name).
- `exists_prime_and_dvd`: `Nat.exists_prime_and_dvd` /
  `Nat.exists_prime_and_dvd_and_dvd_div` (generic prime divisor existence).
- Cyclotomic APIs found and used below:
  `Polynomial.isRoot_cyclotomic_iff` (needs `NeZero (n : ZMod q)`, i.e.
  `q ∤ n`), `Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval`
  (the bound `3 ^ φ(n) < |Φ_n(4)|`), and in `Cyclotomic/Expand.lean`
  `Polynomial.cyclotomic_mul_prime_pow_eq` /
  `Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP`
  (classification of roots of `Φ_{q ^ s * m}` in characteristic `q`).

So there is **no Bang–Zsigmondy theorem in Mathlib**.  The primitive
divisor existence below (Bang for base `4`) is proved from the
cyclotomic APIs above plus LTE (`Nat.multiplicity_pow_sub_pow`).

## What this file proves

For `k = (4 : ℤ) ^ a` and admissible `p > a`, the factorisation
`4 ^ p - 4 ^ a = 4 ^ a * (4 ^ (p - a) - 1)` reduces `omegaFour k p > 0` to
the existence of a prime divisor `q > p` of `4 ^ (p - a) - 1`.  A prime
divisor with `orderOf (4 : ZMod q) = p - a` (a *primitive* divisor) satisfies
`p - a ∣ q - 1`; if moreover `q ≠ p - a + 1` (the `t = 1` case) and
`2 * a ≤ p`, then `q ≥ 2 * (p - a) + 1 > p`, so such a divisor witnesses
`0 < omegaFour ((4 : ℤ) ^ a) p` (tier-C reduction).

Bang for base `4` is proved in full (`exists_prime_dvd_cycloFourNatAbs_not_dvd`):
every prime divisor `q` of `B_n = |Φ_n(4)|` satisfies
`orderOf (4 : ZMod q) = ordCompl[q] n`, and the valuation bound
`v_q(B_n) ≤ v_q(n)` (for `q ∣ n`, via LTE on the product formula
`∏_{d∣n} B_d = 4 ^ n - 1`) plus the size bounds `3 ^ φ(n) < B_n` and
`n ≤ 3 ^ φ(n)` force a prime divisor with `q ∤ n`.  There are no Bang
exceptions for base `4` (`n = 6`: `B_6 = 13`, `orderOf (4 : ZMod 13) = 6`).

**Gate G135 outcome: tier (A) for the even subfamily.** If `a` is even
then `omegaFour_pos_eventually_four_pow_of_even` gives, unconditionally
(no `AbcPow10`), `∃ P₀, ∀ p ≥ P₀, p ∈ admissibleFourPrimes ((4:ℤ)^a) →
0 < omegaFour ((4:ℤ)^a) p` (concretely `a = 2`, `k = 16` included).
Parity is what kills the `t = 1` obstruction: for odd prime `p` and
even `a`, `n = p - a` is odd, so `n + 1` is even and `> 2` for large
`p`, hence a primitive prime divisor `q ≡ 1 [MOD n]` cannot equal
`n + 1`.

Honest scope for odd `a`: the `t = 1` case `q = n + 1` is not excluded
(`n + 1` is odd and may be prime; for `a = 1`, `n + 1 = p` itself), and
no eventually-all-admissible claim is made for odd `a`.  Computational
evidence (labelled evidence, not proof): for `k = 4` (`a = 1`), all odd
primes `p < 200` have a prime divisor `q > p` of `4 ^ (p-1) - 1`, via
non-primitive divisors when the primitive divisor is `p` itself —
but this is not proved eventually here.  The divergence transfer
(`tendsto_mainFour_four_pow_even_of_tendsto_sumInvTotient`) still assumes
divergence of `sumInvTotientFour`; only the `omegaFour ≥ 1` (i.e.
`AbcPow10`) input is discharged, for even `a` only.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Polynomial

/-- **Factorisation for `k = 4 ^ a`.** In `ℤ`, for `a ≤ p`:
`4 ^ p - 4 ^ a = 4 ^ a * (4 ^ (p - a) - 1)`. -/
theorem four_pow_sub_four_pow_eq {a p : ℕ} (h : a ≤ p) :
    (4 : ℤ) ^ p - (4 : ℤ) ^ a = (4 : ℤ) ^ a * ((4 : ℤ) ^ (p - a) - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add]
  ring

/-- **Generic reduction.** If `p` is admissible, `4 ^ p - k ≠ 0`, and some
prime `q > p` divides `4 ^ p - k`, then `0 < omegaFour k p`.  (The
`q ∤ ordFour p` filter is automatic for `q > p` by
`not_dvd_ordFour_of_gt`.) -/
theorem omegaFour_pos_of_prime_dvd_gt {k : ℤ} {p q : ℕ}
    (hp : p ∈ admissibleFourPrimes k) (hN : (4 : ℤ) ^ p - k ≠ 0)
    (hq : q.Prime) (hqp : p < q) (hdvd : (q : ℤ) ∣ (4 : ℤ) ^ p - k) :
    0 < omegaFour k p := by
  unfold omegaFour
  exact Finset.card_pos.mpr ⟨q, (mem_bigPrimeDivsFour_iff hN).mpr
    ⟨hq, hqp, not_dvd_ordFour_of_gt hp hqp, hdvd⟩⟩

/-- **Reduction for `k = 4 ^ a` (factorisation form).** For admissible `p`
with `a < p`, a prime divisor `q > p` of `4 ^ (p - a) - 1` gives
`0 < omegaFour ((4 : ℤ) ^ a) p`. -/
theorem omegaFour_pos_four_pow_of_prime_dvd_gt {a p q : ℕ}
    (hp : p ∈ admissibleFourPrimes ((4 : ℤ) ^ a)) (hap : a < p)
    (hq : q.Prime) (hqp : p < q)
    (hdvd : (q : ℤ) ∣ (4 : ℤ) ^ (p - a) - 1) :
    0 < omegaFour ((4 : ℤ) ^ a) p := by
  have hfact : (4 : ℤ) ^ p - (4 : ℤ) ^ a =
      (4 : ℤ) ^ a * ((4 : ℤ) ^ (p - a) - 1) :=
    four_pow_sub_four_pow_eq hap.le
  have hn : 0 < p - a := Nat.sub_pos_of_lt hap
  have h4n : (4 : ℤ) ≤ (4 : ℤ) ^ (p - a) := by
    calc (4 : ℤ) = (4 : ℤ) ^ 1 := (pow_one 4).symm
      _ ≤ (4 : ℤ) ^ (p - a) :=
        pow_le_pow_right₀ (by norm_num) hn
  have hN : (4 : ℤ) ^ p - (4 : ℤ) ^ a ≠ 0 := by
    rw [hfact]
    exact mul_ne_zero (by positivity) (by omega)
  refine omegaFour_pos_of_prime_dvd_gt hp hN hq hqp ?_
  rw [hfact]
  exact dvd_mul_of_dvd_right hdvd _

/-- **Primitive divisor congruence.** If `q` is prime, `n > 0`, and
`orderOf (4 : ZMod q) = n`, then `n ∣ q - 1` (so `q ≡ 1 [MOD n]`). -/
theorem dvd_sub_one_of_orderOf_four_eq {q n : ℕ} (hq : q.Prime)
    (hn : 0 < n) (hord : orderOf (4 : ZMod q) = n) : n ∣ q - 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have h4ne : (4 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, orderOf_zero] at hord
    omega
  have h := ZMod.orderOf_dvd_card_sub_one h4ne
  rwa [hord] at h

/-- **Primitive divisor size, off the `t = 1` case.** If `q` is prime,
`orderOf (4 : ZMod q) = n` with `n > 0`, and `q ≠ n + 1`, then
`2 * n + 1 ≤ q`.  (From `n ∣ q - 1`, write `q - 1 = n * t`; `t = 0` is
impossible since `q ≥ 2`, and `t = 1` is excluded by hypothesis.) -/
theorem two_mul_add_one_le_of_orderOf_four_eq_ne {q n : ℕ} (hq : q.Prime)
    (hn : 0 < n) (hord : orderOf (4 : ZMod q) = n) (hne : q ≠ n + 1) :
    2 * n + 1 ≤ q := by
  obtain ⟨t, ht⟩ := dvd_sub_one_of_orderOf_four_eq hq hn hord
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp only [mul_zero] at ht
    have hq2 : 2 ≤ q := hq.two_le
    have : q = 1 := by omega
    exact hq.ne_one this
  have ht1 : t ≠ 1 := by
    rintro rfl
    simp only [mul_one] at ht
    apply hne
    omega
  have ht2 : 2 ≤ t := by omega
  calc 2 * n + 1 ≤ t * n + 1 := by
        have h := Nat.mul_le_mul_right n ht2
        omega
    _ = q := by
        rw [mul_comm n t] at ht
        have hq2 : 2 ≤ q := hq.two_le
        omega

/-- **Tier-C reduction (primitive form).** Let `p` be admissible for
`k = (4 : ℤ) ^ a`, with `a < p` and `2 * a ≤ p`.  If `q` is a prime with
`orderOf (4 : ZMod q) = p - a` and `q ≠ p - a + 1`, then
`0 < omegaFour ((4 : ℤ) ^ a) p`.  The primitive divisor alone suffices
*except* in the excluded `t = 1` case `q = p - a + 1`. -/
theorem omegaFour_pos_four_pow_of_primitive_ne {a p q : ℕ}
    (hp : p ∈ admissibleFourPrimes ((4 : ℤ) ^ a)) (hap : a < p)
    (h2a : 2 * a ≤ p) (hq : q.Prime)
    (hord : orderOf (4 : ZMod q) = p - a) (hne : q ≠ p - a + 1) :
    0 < omegaFour ((4 : ℤ) ^ a) p := by
  have hn : 0 < p - a := Nat.sub_pos_of_lt hap
  have hqge : 2 * (p - a) + 1 ≤ q :=
    two_mul_add_one_le_of_orderOf_four_eq_ne hq hn hord hne
  have hqp : p < q := by omega
  apply omegaFour_pos_four_pow_of_prime_dvd_gt hp hap hq hqp
  haveI : Fact q.Prime := ⟨hq⟩
  have hpow : (4 : ZMod q) ^ (p - a) = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one _
  have h0 : (((4 : ℤ) ^ (p - a) - 1 : ℤ) : ZMod q) = 0 := by
    push_cast
    rw [hpow]
    simp
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0

/-- `B_d := |Φ_d(4)|` as a natural number (the cyclotomic value at the
base `4` used throughout this file). -/
noncomputable def cycloFourNatAbs (d : ℕ) : ℕ :=
  ((Polynomial.cyclotomic d ℤ).eval (4 : ℤ)).natAbs

/-- `B_d > 0` for `d ≥ 1` (Phase 129's nonvanishing). -/
theorem cycloFourNatAbs_pos {d : ℕ} (hd : 0 < d) : 0 < cycloFourNatAbs d :=
  Int.natAbs_pos.mpr
    (cyclotomic_eval_ne_zero_of_two_le (a := (4 : ℤ)) (by norm_num) hd)

/-- Root form of a prime divisor of `B_d`: if `q` is prime and `q ∣ B_d`,
then `(4 : ZMod q)` is a root of `cyclotomic d (ZMod q)`. -/
theorem isRoot_cyclotomic_zmod_of_prime_dvd {d q : ℕ} (hq : q.Prime)
    (hdvd : q ∣ cycloFourNatAbs d) :
    (Polynomial.cyclotomic d (ZMod q)).IsRoot (4 : ZMod q) := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hdvdZ : ((q : ℕ) : ℤ) ∣ (Polynomial.cyclotomic d ℤ).eval (4 : ℤ) := by
    have h1 : ((q : ℕ) : ℤ) ∣ ((cycloFourNatAbs d : ℕ) : ℤ) := by
      exact_mod_cast hdvd
    rw [cycloFourNatAbs, Int.natCast_natAbs] at h1
    exact (dvd_abs _ _).mp h1
  have h0 : (((Polynomial.cyclotomic d ℤ).eval (4 : ℤ) : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvdZ
  have hroot : (Polynomial.cyclotomic d (ZMod q)).eval ((4 : ℤ) : ZMod q) = 0 := by
    have h := Polynomial.cyclotomic.eval_apply (4 : ℤ) d (Int.castRingHom (ZMod q))
    exact h.trans h0
  rw [Polynomial.IsRoot.def]
  have hcast : ((4 : ℤ) : ZMod q) = (4 : ZMod q) := by norm_num
  rwa [hcast] at hroot

/-- **Cyclotomic classification of prime divisors of `Φ_d(4)`.** If `q` is
prime, `d ≥ 1`, and `q ∣ B_d = |Φ_d(4)|`, then
`orderOf (4 : ZMod q) = ordCompl[q] d`, i.e. `d` with all factors `q`
removed.  In particular, if `q ∤ d` then `orderOf (4 : ZMod q) = d`
(`4` is a primitive `d`-th root of unity modulo `q`).  Proof: in
characteristic `q`, `Φ_{q ^ s * m} = Φ_m ^ (q ^ s - q ^ (s - 1))`
(Mathlib `cyclotomic_mul_prime_pow_eq`, packaged as
`isRoot_cyclotomic_prime_pow_mul_iff_of_charP` in `Cyclotomic/Expand`). -/
theorem orderOf_four_eq_ordCompl_of_prime_dvd {d q : ℕ} (hd : 0 < d)
    (hq : q.Prime) (hdvd : q ∣ cycloFourNatAbs d) :
    orderOf (4 : ZMod q) = ordCompl[q] d := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hnotdvd : ¬ q ∣ ordCompl[q] d :=
    Nat.not_dvd_ordCompl hq hd.ne'
  haveI : NeZero ((ordCompl[q] d : ℕ) : ZMod q) :=
    NeZero.of_not_dvd (ZMod q) hnotdvd
  have hroot := isRoot_cyclotomic_zmod_of_prime_dvd hq hdvd
  have hdecomp : q ^ (Nat.factorization d q) * ordCompl[q] d = d :=
    Nat.ordProj_mul_ordCompl_eq_self d q
  rw [← hdecomp] at hroot
  have hprim : IsPrimitiveRoot (4 : ZMod q) (ordCompl[q] d) :=
    (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP).mp hroot
  exact IsPrimitiveRoot.iff_orderOf.mp hprim

/-- **Primitive case of the classification.** If `q` is prime, `d ≥ 1`,
`q ∣ B_d` and `q ∤ d`, then `orderOf (4 : ZMod q) = d`. -/
theorem orderOf_four_eq_of_prime_dvd_of_not_dvd {d q : ℕ} (hd : 0 < d)
    (hq : q.Prime) (hdvd : q ∣ cycloFourNatAbs d) (hndvd : ¬ q ∣ d) :
    orderOf (4 : ZMod q) = d := by
  rw [orderOf_four_eq_ordCompl_of_prime_dvd hd hq hdvd,
    Nat.ordCompl_eq_self_iff_zero_or_not_dvd d hq |>.mpr (Or.inr hndvd)]

/-- **Product formula.** For `N ≥ 1`,
`∏ d ∈ N.divisors, B_d = 4 ^ N - 1` in `ℕ`, from
`∏ i ∈ divisors N, Φ_i = X ^ N - 1` evaluated at `4`. -/
theorem prod_cycloFourNatAbs_eq {N : ℕ} (hN : 0 < N) :
    ∏ d ∈ N.divisors, cycloFourNatAbs d = 4 ^ N - 1 := by
  have hprodZ : ∏ d ∈ N.divisors, (Polynomial.cyclotomic d ℤ).eval (4 : ℤ) =
      (4 : ℤ) ^ N - 1 := by
    have h := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hN ℤ
    have hev := congrArg (fun P : ℤ[X] => P.eval (4 : ℤ)) h
    simp only [Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_sub] at hev
    exact hev
  have hnatAbs := congrArg Int.natAbs hprodZ
  rw [Int.natAbs_prod] at hnatAbs
  have hge : (1 : ℕ) ≤ 4 ^ N := Nat.one_le_pow N 4 (by norm_num)
  have hcast : ((4 ^ N - 1 : ℕ) : ℤ) = (4 : ℤ) ^ N - 1 := by
    rw [Nat.cast_sub hge]
    push_cast
    ring
  have hRHS : ((4 : ℤ) ^ N - 1).natAbs = 4 ^ N - 1 := by
    rw [← hcast, Int.natAbs_natCast]
  rw [hRHS] at hnatAbs
  exact hnatAbs

/-- **Factorization form of the product formula.** For `N ≥ 1`, the
`q`-adic exponent of `4 ^ N - 1` is the sum over divisors `d ∣ N` of the
`q`-adic exponents of the `B_d`. -/
theorem factorization_four_pow_sub_one_eq_sum {N q : ℕ} (hN : 0 < N) :
    (4 ^ N - 1).factorization q =
      ∑ d ∈ N.divisors, (cycloFourNatAbs d).factorization q := by
  rw [← prod_cycloFourNatAbs_eq hN]
  exact Nat.factorization_prod_apply (fun d hd =>
    (cycloFourNatAbs_pos (Nat.pos_of_mem_divisors hd)).ne')

/-- **Lower bound for `B_d`.** For `d ≥ 2`, `3 ^ φ(d) < B_d`
(Mathlib `sub_one_pow_totient_lt_natAbs_cyclotomic_eval` at `q = 4`). -/
theorem three_pow_totient_lt_cycloFourNatAbs {d : ℕ} (hd : 1 < d) :
    3 ^ Nat.totient d < cycloFourNatAbs d := by
  have h := Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval
    (n := d) (q := 4) hd (by norm_num)
  simpa [cycloFourNatAbs] using h

/-- `B_d ≠ 1` for `d ≥ 1` (so `B_d` has a prime divisor). -/
theorem cycloFourNatAbs_ne_one {d : ℕ} (hd : 0 < d) :
    cycloFourNatAbs d ≠ 1 := by
  by_cases hd1 : d = 1
  · subst hd1
    simp [cycloFourNatAbs, Polynomial.cyclotomic_one]
  · have hd2 : 1 < d := by omega
    have hlt := three_pow_totient_lt_cycloFourNatAbs hd2
    have hφ : 1 ≤ Nat.totient d := Nat.totient_pos.mpr hd
    have h3 : (3 : ℕ) ≤ 3 ^ Nat.totient d :=
      calc (3 : ℕ) = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ Nat.totient d := Nat.pow_le_pow_right (by norm_num) hφ
    omega

/-- Existence of a prime divisor of `B_d` (via `minFac`). -/
theorem exists_prime_dvd_cycloFourNatAbs {d : ℕ} (hd : 0 < d) :
    ∃ q : ℕ, q.Prime ∧ q ∣ cycloFourNatAbs d :=
  ⟨(cycloFourNatAbs d).minFac,
    Nat.minFac_prime (cycloFourNatAbs_ne_one hd), Nat.minFac_dvd _⟩

/-- **Valuation bound for `B_n`.** For prime `q ∣ n ≥ 1`,
`v_q(B_n) ≤ v_q(n)`.

Proof. Write `n = q ^ s * m` with `s = v_q(n) ≥ 1` and `q ∤ m`.  If
`q ∤ B_n` there is nothing to prove, and `q = 2` cannot divide the odd
number `B_n` (the classification would give `orderOf (4 : ZMod 2) ≥ 1`,
but `4 = 0` in `ZMod 2`).  For odd `q ∣ B_n`, the classification gives
`orderOf (4 : ZMod q) = m`.  LTE
(`Nat.multiplicity_pow_sub_pow` applied to `(4 ^ m) ^ (q ^ s) - 1`) gives
`v_q(4 ^ n - 1) = v_q(4 ^ m - 1) + s`.  By the product formula both sides
are sums over divisors; for `4 ^ m - 1` every divisor term other than
`d = m` vanishes (a prime divisor `q` of `B_d` with `d ∣ m` would force
`orderOf (4 : ZMod q) = d ≠ m`), so `v_q(4 ^ m - 1) = v_q(B_m)`.  The sum
for `n` contains the two distinct terms `d = m` and `d = n`, hence
`v_q(B_m) + v_q(B_n) ≤ v_q(B_m) + s`, i.e. `v_q(B_n) ≤ s = v_q(n)`. -/
theorem factorization_cycloFourNatAbs_le {n q : ℕ} (hn : 0 < n) (hq : q.Prime)
    (hqdvd : q ∣ n) :
    (cycloFourNatAbs n).factorization q ≤ n.factorization q := by
  by_cases hqB : q ∣ cycloFourNatAbs n
  swap
  · rw [Nat.factorization_eq_zero_of_not_dvd hqB]
    exact Nat.zero_le _
  by_cases hq2 : q = 2
  · subst hq2
    exfalso
    have hord := orderOf_four_eq_ordCompl_of_prime_dvd hn (q := 2)
      (by norm_num) hqB
    have hmpos : 0 < ordCompl[2] n := Nat.ordCompl_pos 2 hn.ne'
    have h4zero : (4 : ZMod 2) = 0 := by decide
    rw [h4zero, orderOf_zero] at hord
    omega
  · have hqodd : Odd q := hq.odd_of_ne_two hq2
    set s := n.factorization q with hsdef
    set m := ordCompl[q] n with hmdef
    have hspos : 0 < s := hq.factorization_pos_of_dvd hn.ne' hqdvd
    have hmpos : 0 < m := Nat.ordCompl_pos q hn.ne'
    have hdecomp : q ^ s * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
    have hordn : orderOf (4 : ZMod q) = m :=
      orderOf_four_eq_ordCompl_of_prime_dvd hn hq hqB
    have hmlt : m < n := by
      have hqs : 2 ≤ q ^ s :=
        le_trans hq.two_le (Nat.le_self_pow hspos.ne' q)
      calc m = 1 * m := (one_mul m).symm
        _ < q ^ s * m := (Nat.mul_lt_mul_right hmpos).mpr (by omega)
        _ = n := hdecomp
    have hpow1 : (4 : ZMod q) ^ m = 1 := by
      rw [← hordn]
      exact pow_orderOf_eq_one _
    have hdvd4m1 : q ∣ 4 ^ m - 1 := by
      have hmodeq : 4 ^ m ≡ 1 [MOD q] := by
        have hcast : ((4 ^ m : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
          push_cast
          exact hpow1
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow m 4 (by norm_num))).mp
        hmodeq.symm
    have hnotdvd4m : ¬ q ∣ 4 ^ m := by
      intro hdvd
      have hq4 : q ∣ 4 := hq.dvd_of_dvd_pow hdvd
      have hq4' : q ∣ 2 ^ 2 := by simpa using hq4
      have hq2dvd : q ∣ 2 := hq.dvd_of_dvd_pow hq4'
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2dvd)
    have hLTEfact : (4 ^ n - 1).factorization q =
        (4 ^ m - 1).factorization q + s := by
      haveI : Fact q.Prime := ⟨hq⟩
      have hyx : (1 : ℕ) < 4 ^ m := Nat.one_lt_pow hmpos.ne' (by norm_num)
      have hLTE := Nat.multiplicity_pow_sub_pow (p := q) (x := 4 ^ m) (y := 1)
        (n := q ^ s) hqodd hyx hdvd4m1 hnotdvd4m
        (pow_ne_zero s hq.ne_zero)
      have hexpEq : m * q ^ s = n := by rw [mul_comm]; exact hdecomp
      simp only [one_pow, ← pow_mul, hexpEq] at hLTE
      simp only [Nat.multiplicity_eq_factorization hq] at hLTE
      rw [Nat.factorization_pow_self hq] at hLTE
      exact hLTE
    have hqnm : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hn.ne'
    have hTotalm : (4 ^ m - 1).factorization q =
        (cycloFourNatAbs m).factorization q := by
      rw [factorization_four_pow_sub_one_eq_sum hmpos]
      refine Finset.sum_eq_single m (fun d hd hdm => ?_) (fun hmnot => ?_)
      · rw [Nat.factorization_eq_zero_of_not_dvd]
        intro hdvdB
        have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
        have hqnd : ¬ q ∣ d := fun hqd =>
          hqnm (dvd_trans hqd (Nat.dvd_of_mem_divisors hd))
        have hordd := orderOf_four_eq_ordCompl_of_prime_dvd hdpos hq hdvdB
        rw [Nat.ordCompl_eq_self_iff_zero_or_not_dvd d hq |>.mpr
          (Or.inr hqnd)] at hordd
        rw [hordn] at hordd
        exact hdm hordd.symm
      · exact absurd (Nat.mem_divisors_self m hmpos.ne') hmnot
    have hpair : (cycloFourNatAbs m).factorization q +
        (cycloFourNatAbs n).factorization q ≤
        (4 ^ n - 1).factorization q := by
      rw [factorization_four_pow_sub_one_eq_sum hn]
      have hsub : ({m, n} : Finset ℕ) ⊆ n.divisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.mem_divisors.mpr ⟨Nat.ordCompl_dvd n q, hn.ne'⟩
        · exact Nat.mem_divisors_self _ hn.ne'
      have hle : (∑ d ∈ ({m, n} : Finset ℕ),
            (cycloFourNatAbs d).factorization q) ≤
          ∑ d ∈ n.divisors, (cycloFourNatAbs d).factorization q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun d _ _ => Nat.zero_le _)
      rwa [Finset.sum_pair (show m ≠ n by omega)] at hle
    rw [hLTEfact, hTotalm] at hpair
    omega

/-- Helper: for a finset `S` of primes, `2 ^ (|S| - 1) ≤ ∏ p ∈ S, (p - 1)`
(each odd prime contributes a factor `≥ 2`, and at most one prime, `2`,
contributes the factor `1`). -/
theorem two_pow_card_sub_one_le_prod_sub_one {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    2 ^ (S.card - 1) ≤ ∏ p ∈ S, (p - 1) := by
  have hprod_ge : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, p ≠ 2) →
      2 ^ T.card ≤ ∏ p ∈ T, (p - 1) := by
    intro T hTprime hTne
    calc 2 ^ T.card = ∏ _p ∈ T, 2 := (Finset.prod_const 2).symm
      _ ≤ ∏ p ∈ T, (p - 1) := by
        apply Finset.prod_le_prod₀ (fun p _ => Nat.zero_le _)
        intro p hp
        have hp3 : 3 ≤ p := by
          have h2p := (hTprime p hp).two_le
          have hne2 := hTne p hp
          omega
        omega
  by_cases h2mem : 2 ∈ S
  · have hcard : (S.erase 2).card = S.card - 1 :=
      Finset.card_erase_of_mem h2mem
    have hfull : ∏ p ∈ S, (p - 1) = ∏ p ∈ S.erase 2, (p - 1) := by
      have h := Finset.mul_prod_erase S (fun p => p - 1) h2mem
      simpa using h.symm
    rw [hfull, ← hcard]
    exact hprod_ge _ (fun p hp => hS p (Finset.mem_of_mem_erase hp))
      (fun p hp hp2 => by
        have : p ∈ S.erase 2 := hp
        rw [hp2] at this
        exact (Finset.mem_erase.mp this).1 rfl)
  · calc 2 ^ (S.card - 1) ≤ 2 ^ S.card :=
        Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      _ ≤ ∏ p ∈ S, (p - 1) := hprod_ge S hS (fun p hp hp2 => h2mem (hp2 ▸ hp))

/-- **Totient lower bound (size input).** For `n ≥ 1`, `n ≤ 2 * φ(n) ^ 2`.
Indeed `φ(n) * ∏_{p∣n} p = n * ∏_{p∣n} (p - 1)`
(`Nat.totient_mul_prod_primeFactors`), `∏ p ≤ 2 ^ |S| * ∏ (p - 1)` since
`p ≤ 2 (p - 1)`, and `2 ^ |S| ≤ 2 φ(n)` since `φ(n) ≥ ∏ (p - 1) ≥
2 ^ (|S| - 1)`. -/
theorem le_two_mul_totient_sq {n : ℕ} (hn : 0 < n) :
    n ≤ 2 * (Nat.totient n) ^ 2 := by
  set S := n.primeFactors with hSdef
  set P := ∏ p ∈ S, p with hPdef
  set Q := ∏ p ∈ S, (p - 1) with hQdef
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors hp
  have hEq : Nat.totient n * P = n * Q :=
    Nat.totient_mul_prod_primeFactors n
  have hQpos : 0 < Q := by
    apply Finset.prod_pos
    intro p hp
    have := (hSprime p hp).two_le
    omega
  have hPle : P ≤ 2 ^ S.card * Q := by
    calc P ≤ ∏ p ∈ S, 2 * (p - 1) := by
          apply Finset.prod_le_prod₀ (fun p _ => Nat.zero_le _)
          intro p hp
          have h2p := (hSprime p hp).two_le
          omega
      _ = 2 ^ S.card * Q := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hφge : Q ≤ Nat.totient n := by
    have hφeq : Nat.totient n =
        ∏ p ∈ S, p ^ (n.factorization p - 1) * (p - 1) := by
      rw [Nat.totient_eq_prod_factorization hn.ne',
        Nat.prod_factorization_eq_prod_primeFactors]
    rw [hφeq]
    apply Finset.prod_le_prod₀ (fun p _ => Nat.zero_le _)
    intro p hp
    have hpprime := hSprime p hp
    have h1 : (1 : ℕ) ≤ p ^ (n.factorization p - 1) :=
      Nat.one_le_pow _ _ hpprime.pos
    calc p - 1 = 1 * (p - 1) := (one_mul _).symm
      _ ≤ p ^ (n.factorization p - 1) * (p - 1) :=
          Nat.mul_le_mul_right _ h1
  have h2card : 2 ^ S.card ≤ 2 * Nat.totient n := by
    have hge := two_pow_card_sub_one_le_prod_sub_one hSprime
    rcases Nat.eq_zero_or_pos S.card with hcard0 | hcardpos
    · rw [hcard0]
      simp only [pow_zero]
      have hφpos := Nat.totient_pos.mpr hn
      omega
    · have h2eq : 2 ^ S.card = 2 * 2 ^ (S.card - 1) := by
        conv_lhs => rw [show S.card = (S.card - 1) + 1 by omega]
        rw [pow_succ]
        ring
      rw [h2eq]
      exact Nat.mul_le_mul_left 2 (le_trans hge hφge)
  have hPle2 : P ≤ 2 * Nat.totient n * Q := by
    calc P ≤ 2 ^ S.card * Q := hPle
      _ ≤ (2 * Nat.totient n) * Q := Nat.mul_le_mul_right Q h2card
      _ = 2 * Nat.totient n * Q := by ring
  have hle : n * Q ≤ (2 * (Nat.totient n) ^ 2) * Q := by
    calc n * Q = Nat.totient n * P := hEq.symm
      _ ≤ Nat.totient n * (2 * Nat.totient n * Q) :=
          Nat.mul_le_mul_left _ hPle2
      _ = (2 * (Nat.totient n) ^ 2) * Q := by ring
  exact Nat.le_of_mul_le_mul_right hle hQpos

/-- `2 * φ ^ 2 ≤ 3 ^ φ` for all `φ` (induction; the stronger invariant
`2 * φ ^ 2 + 1 ≤ 3 ^ φ` is proved). -/
theorem two_mul_sq_add_one_le_three_pow (φ : ℕ) :
    2 * φ ^ 2 + 1 ≤ 3 ^ φ := by
  induction φ with
  | zero => norm_num
  | succ k ih =>
    have hcast : (2 * (k : ℤ) ^ 2 + 1 : ℤ) ≤ (3 : ℤ) ^ k := by exact_mod_cast ih
    have hgoal : (2 * ((k + 1 : ℕ) : ℤ) ^ 2 + 1 : ℤ) ≤ (3 : ℤ) ^ (k + 1) := by
      rw [pow_succ (3 : ℤ) k]
      push_cast
      have hk1 : (0 : ℤ) ≤ (k : ℤ) * ((k : ℤ) - 1) := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp
        · apply mul_nonneg (by exact_mod_cast Nat.zero_le k)
          have hk1' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hkpos
          linarith
      nlinarith [hcast, hk1]
    have hnat : 2 * (k + 1) ^ 2 + 1 ≤ 3 ^ (k + 1) := by
      exact_mod_cast hgoal
    exact hnat

/-- Combined size bound: `n ≤ 3 ^ φ(n)` for `n ≥ 1`. -/
theorem le_three_pow_totient {n : ℕ} (hn : 0 < n) :
    n ≤ 3 ^ Nat.totient n :=
  le_trans (le_two_mul_totient_sq hn)
    (le_trans (Nat.le_succ _) (two_mul_sq_add_one_le_three_pow _))

/-- **Bang's theorem for base `4` (primitive prime divisor).** For every
`n ≥ 1`, the number `B_n = |Φ_n(4)|` has a prime divisor `q` with
`q ∤ n`; equivalently (by the classification) a prime divisor of
`4 ^ n - 1` with `orderOf (4 : ZMod q) = n`, i.e. a primitive prime
divisor of `4 ^ n - 1`.

Proof: otherwise every prime divisor `q` of `B_n` divides `n`, so the
valuation bound `v_q(B_n) ≤ v_q(n)` for all `q` gives `B_n ∣ n`, hence
`B_n ≤ n`.  But `3 ^ φ(n) < B_n` for `n ≥ 2` (Mathlib lower bound) and
`n ≤ 3 ^ φ(n)`, a contradiction; `n = 1` is direct since `B_1 = 3`.
(There are no exceptions for base `4`: e.g. `n = 6` has `B_6 = 13` with
`orderOf (4 : ZMod 13) = 6`.) -/
theorem exists_prime_dvd_cycloFourNatAbs_not_dvd {n : ℕ} (hn : 0 < n) :
    ∃ q : ℕ, q.Prime ∧ q ∣ cycloFourNatAbs n ∧ ¬ q ∣ n := by
  by_contra hcon
  push Not at hcon
  have hdvdBn : cycloFourNatAbs n ∣ n := by
    refine (Nat.factorization_le_iff_dvd
      (cycloFourNatAbs_pos hn).ne' hn.ne').mp (fun q => ?_)
    by_cases hqprime : q.Prime
    · by_cases hqdvdB : q ∣ cycloFourNatAbs n
      · exact factorization_cycloFourNatAbs_le hn hqprime
          (hcon q hqprime hqdvdB)
      · rw [Nat.factorization_eq_zero_of_not_dvd hqdvdB]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hqprime]
      exact Nat.zero_le _
  have hle : cycloFourNatAbs n ≤ n := Nat.le_of_dvd hn hdvdBn
  by_cases hn1 : n = 1
  · subst hn1
    have hB1 : cycloFourNatAbs 1 = 3 := by
      simp [cycloFourNatAbs, Polynomial.cyclotomic_one]
    omega
  · have hn2 : 1 < n := by omega
    have hlt := three_pow_totient_lt_cycloFourNatAbs hn2
    have hle3 := le_three_pow_totient hn
    omega

/-- **Primitive prime divisor of `4 ^ n - 1` (base `4`).** For `n ≥ 1`
there is a prime `q ∤ n` with `orderOf (4 : ZMod q) = n`. -/
theorem exists_primitive_prime_dvd_four_pow_sub_one {n : ℕ} (hn : 0 < n) :
    ∃ q : ℕ, q.Prime ∧ orderOf (4 : ZMod q) = n ∧ ¬ q ∣ n := by
  obtain ⟨q, hqprime, hqdvd, hqndvd⟩ :=
    exists_prime_dvd_cycloFourNatAbs_not_dvd hn
  exact ⟨q, hqprime,
    orderOf_four_eq_of_prime_dvd_of_not_dvd hn hqprime hqdvd hqndvd,
    hqndvd⟩

/-- **Tier A (full bypass for even exponents).** Let `a` be even.  Then
eventually (for all sufficiently large admissible `p`),
`0 < omegaFour ((4 : ℤ) ^ a) p` — **unconditionally**, with no
`AbcPow10` hypothesis.

Reason: for admissible `p` (odd prime) and even `a`, the exponent
`n = p - a` is odd, so `n + 1` is even and `> 2` for large `p`; hence the
`t = 1` case `q = n + 1` of a primitive prime divisor (Bang for base
`4`, above) cannot occur, `q ≥ 2 n + 1 > p` once `2 a ≤ p`, and the
tier-C reduction applies.  (For *odd* `a` this argument breaks: `n + 1`
is odd and may be prime — for `a = 1`, `n + 1 = p` itself — so no
eventually-all-admissible conclusion is claimed for odd `a` here.) -/
theorem omegaFour_pos_eventually_four_pow_of_even {a : ℕ} (ha : Even a) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
      p ∈ admissibleFourPrimes ((4 : ℤ) ^ a) →
      0 < omegaFour ((4 : ℤ) ^ a) p := by
  refine ⟨3 * a + 2, fun p hpge hpAdm => ?_⟩
  have hpAdm0 := hpAdm
  obtain ⟨hpPrime, hp2, -, -⟩ := hpAdm
  have hap : a < p := by omega
  have h2a : 2 * a ≤ p := by omega
  have hn : 0 < p - a := Nat.sub_pos_of_lt hap
  have hn2 : 2 ≤ p - a := by omega
  obtain ⟨q, hqprime, hord, -⟩ :=
    exists_primitive_prime_dvd_four_pow_sub_one hn
  have hne : q ≠ p - a + 1 := by
    intro hq_eq
    have hpOdd : Odd p := hpPrime.odd_of_ne_two (by omega)
    have hpmod : p % 2 = 1 := Nat.odd_iff.mp hpOdd
    have hamod : a % 2 = 0 := Nat.even_iff.mp ha
    have hnOdd : Odd (p - a) := Nat.odd_iff.mpr (by omega)
    have hqEven : Even q := hq_eq ▸ hnOdd.add_one
    rcases hqprime.eq_two_or_odd with hq2 | hqOdd
    · omega
    · have h0 : q % 2 = 0 := Nat.even_iff.mp hqEven
      omega
  exact omegaFour_pos_four_pow_of_primitive_ne hpAdm0 hap h2a hqprime hord hne

/-- Tier A for the concrete family member `k = 4 ^ 2 = 16`. -/
theorem omegaFour_pos_eventually_sixteen :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
      p ∈ admissibleFourPrimes ((4 : ℤ) ^ 2) →
      0 < omegaFour ((4 : ℤ) ^ 2) p :=
  omegaFour_pos_eventually_four_pow_of_even (a := 2) ⟨1, rfl⟩

/-- **Divergence transfer for even exponents.** The `omegaFour` clause of
the Phase-20 divergence route is now unconditional for `k = 4 ^ a` with
`a` even: if moreover `sumInvTotientFour k` diverges (a separate
hypothesis, **not** proved here), then `mainFour k` diverges.  This
replaces the `AbcPow10` input (`omegaFour_pos_eventually_of_abcPow10`)
in `tendsto_mainFour_of_eventually_omegaFour_pos_of_tendsto_sumInvTotient`
for this family only; the remaining clauses of `HDPrimeHalf` (error
bound) are untouched. -/
theorem tendsto_mainFour_four_pow_even_of_tendsto_sumInvTotient {a : ℕ}
    (ha : Even a)
    (hS : Filter.Tendsto (sumInvTotientFour ((4 : ℤ) ^ a)) Filter.atTop
      Filter.atTop) :
    Filter.Tendsto (mainFour ((4 : ℤ) ^ a)) Filter.atTop Filter.atTop := by
  obtain ⟨P₀, hP₀⟩ := omegaFour_pos_eventually_four_pow_of_even ha
  exact tendsto_mainFour_of_eventually_omegaFour_pos_of_tendsto_sumInvTotient
    (B₀ := P₀) (fun p hp hpAdm => hP₀ p hp.le hpAdm) hS

end ProofGen.Erdos479
