module

public import ProofGen.Erdos479.Phase15HDBridge
public import ProofGen.Erdos479.Phase129TailCount
public import ProofGen.Erdos479.Phase139AbcBypass
public import ProofGen.Erdos479.Phase237SignedEquid2
public import ProofGen.Erdos479.Phase255SignedLinearL2

/-!
# Erdős Problem 479: Phase 277 — primitive-prime order certificates (M4.1, M4.3)

Formalises M4.1 and M4.3 of `research/wave21/SIGNED_BUDGET_NEXT.md` §M4.

For a fixed admissible prime `p` and a fixed order class `e` (a multiple of
`d_p = ord_p(4)` dividing `p - 1`), Bang's theorem supplies a prime `q` with
`ord_q(4) = e`.  If additionally no prime candidate `q ≤ p` with
`q ≡ 1 (mod e)` divides `Φ_e(4)`, then that primitive prime must satisfy
`p < q`, so it is retained by `bigPrimeDivsFour` and is an order witness:
`q ∈ hitPrimeDivsFour`.  This turns the per-divisor Bang argument
(`exists_primitive_prime_dvd_four_pow_sub_one`, Phase 139) into a per-class
certificate (M4.1).

The class `e = p - 1` is always certified (M4.3): a prime `q ≤ p` congruent to
`1` modulo `p - 1` must be `q = p`, and `p ∤ Φ_{p-1}(4)` because otherwise the
cyclotomic classification would force `ord_p(4) = p - 1`, contradicting
`ord_p(4) ∣ (p - 1) / 2` (as `4 = 2 ^ 2` and `2 ^ (p - 1) = 1`).

Erdős 479 remains **OPEN**: these are unconditional finite certificates, not
an infinitude.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **M4.1.** If no prime candidate `q ≤ p` with `q ≡ 1 (mod e)` divides
`Φ_e(4)`, then the primitive prime divisor of `4 ^ e - 1` is a retained hit
whose `4`-order is exactly `e`. -/
theorem exists_hit_of_no_small_candidate {p e : ℕ}
    (hp : p ∈ admissibleFourPrimes (4 : ℤ)) (he : e ∣ p - 1) (he1 : 1 < e)
    (hd : ordFour p ∣ e)
    (hsmall : ∀ q : ℕ, q.Prime → q ≤ p → q ≡ 1 [MOD e] →
      ¬ (q : ℤ) ∣ (Polynomial.cyclotomic e ℤ).eval (4 : ℤ)) :
    ∃ q : ℕ, q ∈ hitPrimeDivsFour (4 : ℤ) p ∧ orderOf (4 : ZMod q) = e := by
  obtain ⟨hpPrime, hp2⟩ := mem_admissibleFourPrimes_four237.mp hp
  have hp3 : 3 ≤ p := by omega
  have hepos : 0 < e := by omega
  -- Bang: a primitive prime `q` of `4 ^ e - 1`, i.e. `ord_q(4) = e` and `q ∤ e`.
  obtain ⟨q, hqprime, hord, hqndvd⟩ :=
    exists_primitive_prime_dvd_four_pow_sub_one (n := e) hepos
  -- `q ≠ 2` (in `ZMod 2`, `4 = 0` has order `0 ≠ e`).
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h4 : (4 : ZMod 2) = 0 := by decide
    rw [h4, orderOf_zero (ZMod 2)] at hord
    omega
  -- `4` is a unit modulo `q`.
  have hqnot4 : (4 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 4 := (ZMod.natCast_eq_zero_iff 4 q).mp h0
    have hq' : q ∣ 2 := hqprime.dvd_of_dvd_pow (n := 2) (by simpa using hdvd)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hqprime Nat.prime_two).mp hq')
  -- Hence `e = ord_q(4) ∣ q - 1`, i.e. `q ≡ 1 (mod e)`.
  have hdvd_q1 : e ∣ q - 1 := by
    have : Fact q.Prime := ⟨hqprime⟩
    rw [← hord]
    exact ZMod.orderOf_dvd_card_sub_one hqnot4
  have hqmod : q ≡ 1 [MOD e] :=
    ((Nat.modEq_iff_dvd' (by have := hqprime.two_le; omega : 1 ≤ q)).mpr hdvd_q1).symm
  -- The primitive prime divides `Φ_e(4)`.
  have hdvdZ : (q : ℤ) ∣ (Polynomial.cyclotomic e ℤ).eval (4 : ℤ) := by
    have hdvdAbs : q ∣ ((Polynomial.cyclotomic e ℤ).eval (4 : ℤ)).natAbs := by
      have hord' : orderOf ((4 : ℤ) : ZMod q) = e := by simpa using hord
      exact prime_dvd_natAbs_cyclotomic_eval_of_orderOf_eq hqprime hepos hord'
    have h1 : (q : ℤ) ∣ ((((Polynomial.cyclotomic e ℤ).eval (4 : ℤ)).natAbs : ℕ) : ℤ) := by
      exact_mod_cast hdvdAbs
    rw [Int.natCast_natAbs] at h1
    exact (dvd_abs _ _).mp h1
  -- `hsmall` excludes `q ≤ p`, so `p < q`.
  have hpq : p < q := by
    rcases lt_or_ge p q with h | h
    · exact h
    · exact absurd hdvdZ (hsmall q hqprime h hqmod)
  -- `q` does not divide `ord_p(4)`, since `ord_p(4) ∣ e` and `q ∤ e`.
  have hqnotdvd : ¬ q ∣ ordFour p := fun hq => hqndvd (hq.trans hd)
  -- `q` divides `4 ^ p - 4`.
  have hN : (4 : ℤ) ^ p - 4 ≠ 0 := by
    have hlt : (4 : ℤ) < (4 : ℤ) ^ p :=
      lt_self_pow₀ (by norm_num) (by omega : 1 < p)
    linarith
  have hqdvd_pow : (q : ℤ) ∣ (4 : ℤ) ^ p - 4 := by
    have hpow_e : (4 : ZMod q) ^ e = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one (4 : ZMod q)
    have hpow_p1 : (4 : ZMod q) ^ (p - 1) = 1 := by
      obtain ⟨t, ht⟩ := he
      rw [ht, pow_mul, hpow_e, one_pow]
    have hpow_p : (4 : ZMod q) ^ p = 4 := by
      conv_lhs => rw [show p = p - 1 + 1 by omega, pow_succ]
      rw [hpow_p1, one_mul]
    have h0 : (((4 : ℤ) ^ p - 4 : ℤ) : ZMod q) = 0 := by
      push_cast
      rw [hpow_p, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
  have hqbig : q ∈ bigPrimeDivsFour (4 : ℤ) p :=
    (mem_bigPrimeDivsFour_iff hN).mpr ⟨hqprime, hpq, hqnotdvd, hqdvd_pow⟩
  refine ⟨q, mem_hitPrimeDivsFour_four_of_dvd_orderOf255 hp hqbig ?_, hord⟩
  rw [hord]
  exact hd

/-- **M4.3.** The order class `e = p - 1` is always certified: Bang's primitive
prime at level `p - 1` is a retained hit with `4`-order exactly `p - 1`. -/
theorem exists_hit_at_pred_with_order {p : ℕ} (hp : p ∈ admissibleFourPrimes (4 : ℤ)) :
    ∃ q : ℕ, q ∈ hitPrimeDivsFour (4 : ℤ) p ∧ orderOf (4 : ZMod q) = p - 1 := by
  obtain ⟨hpPrime, hp2⟩ := mem_admissibleFourPrimes_four237.mp hp
  have : Fact p.Prime := ⟨hpPrime⟩
  have hp3 : 3 ≤ p := by omega
  have hpnot4 : (4 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h0
    have hp2dvd : p ∣ 2 := hpPrime.dvd_of_dvd_pow (n := 2) (by simpa using hdvd)
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hpPrime Nat.prime_two).mp hp2dvd
    omega
  refine exists_hit_of_no_small_candidate hp dvd_rfl (by omega) ?_ ?_
  · -- `ord_p(4) ∣ p - 1`
    exact ZMod.orderOf_dvd_card_sub_one hpnot4
  · -- no prime candidate `q ≤ p` with `q ≡ 1 (mod p - 1)` divides `Φ_{p-1}(4)`
    intro q hqprime hqle hqmod
    -- `q ≤ p` and `p - 1 ∣ q - 1` force `q = p`.
    have hdvd : p - 1 ∣ q - 1 :=
      (Nat.modEq_iff_dvd' (by have := hqprime.two_le; omega : 1 ≤ q)).mp hqmod.symm
    have hq0 : 0 < q - 1 := by
      have := hqprime.two_le
      omega
    have hq1le : q - 1 ≤ p - 1 := by omega
    have hple : p - 1 ≤ q - 1 := Nat.le_of_dvd hq0 hdvd
    have hqeq : q = p := by omega
    subst q
    -- `p ∤ Φ_{p-1}(4)`
    intro hpdvd
    have hdvdAbs : p ∣ cycloFourNatAbs (p - 1) := by
      have h1 : (p : ℤ) ∣
          (((Polynomial.cyclotomic (p - 1) ℤ).eval (4 : ℤ)).natAbs : ℤ) := by
        rw [Int.natCast_natAbs]
        exact (dvd_abs _ _).mpr hpdvd
      exact Int.natCast_dvd_natCast.mp h1
    -- the cyclotomic classification would then give `ord_p(4) = p - 1`
    have hpn : ¬ p ∣ p - 1 := by
      intro h
      have hle : p ≤ p - 1 := Nat.le_of_dvd (by omega) h
      omega
    have hordp : orderOf (4 : ZMod p) = p - 1 := by
      have h := orderOf_four_eq_ordCompl_of_prime_dvd (d := p - 1) (q := p)
        (by omega) hpPrime hdvdAbs
      rwa [Nat.ordCompl_eq_self_iff_zero_or_not_dvd (p - 1) hpPrime |>.mpr
        (Or.inr hpn)] at h
    -- but `ord_p(4) ∣ (p - 1) / 2`, since `4 = 2 ^ 2` and `2 ^ (p - 1) = 1`
    have hhalf : orderOf (4 : ZMod p) ∣ (p - 1) / 2 := by
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
        have : p = 2 := (Nat.prime_dvd_prime_iff_eq hpPrime Nat.prime_two).mp hdvd2
        omega
      have hfermat : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
      have hpow : (4 : ZMod p) ^ ((p - 1) / 2) = 1 := by
        have h4 : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
        rw [h4, ← pow_mul]
        have hpmod : p % 2 = 1 := Nat.odd_iff.mp (hpPrime.odd_of_ne_two (by omega))
        have h2 : 2 * ((p - 1) / 2) = p - 1 := by omega
        rw [h2, hfermat]
      exact orderOf_dvd_iff_pow_eq_one.mpr hpow
    rw [hordp] at hhalf
    have hle : p - 1 ≤ (p - 1) / 2 := Nat.le_of_dvd (by omega) hhalf
    omega

end ProofGen.Erdos479
