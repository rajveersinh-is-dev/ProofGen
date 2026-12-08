module

public import ProofGen.Erdos479.Phase9DirectSeed
public import ProofGen.Erdos479.Phase9PrimePairConstruction
public import Mathlib.Tactic.NormNum.Prime

/-!
# Erdős Problem 479: Phase 10 — Structural Identities, Adjunction Criterion & Lemma U

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module formalizes Phase 10 structural and obstruction results:

1. **Unconditional order identity:**
   `orderOf_two_pow_mod_oddPart_eq_outsideOrderIndex` — for every `M ≥ 1`,
   `orderOf ((2 : ZMod (oddPart M)) ^ M) = outsideOrderIndex M`.
   (Extracted from the hypothesis-free blocks of
   `preseed_cofactor_residue_pinning`; here proved via `M ∈ A (2^M)` and the
   Phase 6 collapse identity `orderOf_k_mod_oddPart_eq_outsideOrderIndex`.)
2. **Exact preseed prime-adjoining criterion (`e = 1`):**
   `preseed_adjoin_prime_iff`.
3. **Quantitative bound:** `mem_A_le_abs_mul_pow_outsideOrderIndex`:
   `n ∈ A k → n ≤ |k| * (|k| ^ outsideOrderIndex n + 1)`.
4. **Lemma U (discrete-log endpoint finiteness):**
   `admissibleFourPrimes_discreteLog_endpoint_finite` and
   `exists_admissible_gt_and_log_far` on `K_remaining`.
5. **Odd squarefree cross-criterion:**
   `odd_squarefree_cross_criterion`.
6. **Concrete witnesses:** `k_125_witnesses`,
   `k_neg_six_new_pair_witness`, `k_14_new_pair_witness`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Unconditional `orderOf (2^M) = outsideOrderIndex M` identity -/

/-- **Unconditional order identity:** for every `M ≥ 1`,
`orderOf ((2 : ZMod (oddPart M)) ^ M) = outsideOrderIndex M`.

Proof: `M ∈ A (2^M)` since `M ∣ 2^M - 2^M = 0`, and the Phase 6 collapse
identity `orderOf_k_mod_oddPart_eq_outsideOrderIndex` applied to `k = 2^M`
gives exactly this. (Equivalently, the `ho_dvd_pow`/`hlcm_ord` blocks of
`preseed_cofactor_residue_pinning` in Phase9DirectSeed are hypothesis-free.) -/
theorem orderOf_two_pow_mod_oddPart_eq_outsideOrderIndex {M : ℕ} (hM : 1 ≤ M) :
    orderOf ((2 : ZMod (oddPart M)) ^ M) = outsideOrderIndex M := by
  have hn : M ∈ A ((2 : ℤ) ^ M) := ⟨by omega, by simp⟩
  have h := orderOf_k_mod_oddPart_eq_outsideOrderIndex hn
  have hcast : (((2 : ℤ) ^ M : ℤ) : ZMod (oddPart M)) = (2 : ZMod (oddPart M)) ^ M := by
    push_cast
    rfl
  rwa [hcast] at h

/-! ## 2. Exact preseed prime-adjoining criterion -/

/-- **Exact preseed prime-adjoining criterion (`e = 1`):**
for `M ≥ 1` and a prime `p ∤ 2 * M`,
`M * p ∈ A k` iff `2^(v₂ M) ∣ k`, `p ∣ 2^M - k`, and
`(2^M)^p ≡ k (mod oddPart M)` (in `ZMod (oddPart M)`).

Proof is CRT over the three pairwise coprime factors `2^(v₂ M)`, `oddPart M`, `p`
of `M * p`; modulo `p` Fermat's little theorem `(2^M)^p = 2^M` is used. -/
theorem preseed_adjoin_prime_iff {k : ℤ} {M p : ℕ}
    (hM : 1 ≤ M) (hp : p.Prime) (hpn : ¬ p ∣ 2 * M) :
    M * p ∈ A k ↔
      (((2 ^ M.factorization 2 : ℕ) : ℤ) ∣ k) ∧
        ((p : ℤ) ∣ (2 : ℤ) ^ M - k) ∧
          ((2 : ZMod (oddPart M)) ^ M) ^ p = (k : ZMod (oddPart M)) := by
  have hM_pos : 0 < M := hM
  have hM_ne0 : M ≠ 0 := by omega
  have hp_ne_two : p ≠ 2 := by
    intro h
    subst h
    exact hpn (dvd_mul_right 2 M)
  have hcopTO : Nat.Coprime (2 ^ M.factorization 2) (oddPart M) :=
    coprime_two_pow_oddPart hM_ne0
  have hcopTp : Nat.Coprime (2 ^ M.factorization 2) p := by
    refine Nat.Coprime.pow_left _ ?_
    exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp_ne_two ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hcopOp : Nat.Coprime (oddPart M) p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hpo
    have hpM : p ∣ M := hpo.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd M 2))
    obtain ⟨t, ht⟩ := hpM
    exact hpn ⟨2 * t, by rw [ht]; ring⟩
  have hcopTop : Nat.Coprime (2 ^ M.factorization 2 * oddPart M) p :=
    hcopTp.mul_left hcopOp
  have h2fac_le_M : 2 ^ M.factorization 2 ≤ M :=
    calc 2 ^ M.factorization 2 ≤ 2 ^ M.factorization 2 * oddPart M :=
          Nat.le_mul_of_pos_right _ (oddPart_pos hM_pos)
      _ = M := two_pow_mul_oddPart
  have ha_le : M.factorization 2 ≤ M * p :=
    (Nat.lt_two_pow_self.le.trans h2fac_le_M).trans (Nat.le_mul_of_pos_right M hp.pos)
  constructor
  · intro hmem
    refine ⟨?_, ?_, ?_⟩
    · exact two_pow_dvd_k_of_mem_A hmem
        ((Nat.ordProj_dvd M 2).trans (dvd_mul_right M p))
    · have hp_dvd_mp : (p : ℤ) ∣ (2 : ℤ) ^ (M * p) - k :=
        (Int.natCast_dvd_natCast.mpr (dvd_mul_left p M)).trans hmem.2
      have : Fact p.Prime := ⟨hp⟩
      have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd_mp
      push_cast at hz0
      have hpow : (2 : ZMod p) ^ (M * p) = (k : ZMod p) := sub_eq_zero.mp hz0
      have hpowM : (2 : ZMod p) ^ M = (k : ZMod p) := by
        calc (2 : ZMod p) ^ M = ((2 : ZMod p) ^ M) ^ p := (ZMod.pow_card _).symm
          _ = (2 : ZMod p) ^ (M * p) := by rw [pow_mul]
          _ = (k : ZMod p) := hpow
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hpowM, sub_self]
    · have ho_dvd_mp : (oddPart M : ℤ) ∣ (2 : ℤ) ^ (M * p) - k :=
        (Int.natCast_dvd_natCast.mpr
          ((Nat.div_dvd_of_dvd (Nat.ordProj_dvd M 2)).trans (dvd_mul_right M p))).trans hmem.2
      have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (oddPart M)).2 ho_dvd_mp
      push_cast at hz0
      have hpow : (2 : ZMod (oddPart M)) ^ (M * p) = (k : ZMod (oddPart M)) :=
        sub_eq_zero.mp hz0
      rwa [pow_mul] at hpow
  · rintro ⟨hTk, hp_dvd, hO_eq⟩
    refine ⟨Nat.mul_pos hM_pos hp.pos, ?_⟩
    have hT_dvd : (((2 ^ M.factorization 2 : ℕ)) : ℤ) ∣ (2 : ℤ) ^ (M * p) - k := by
      have hpow : (((2 ^ M.factorization 2 : ℕ)) : ℤ) ∣ (2 : ℤ) ^ (M * p) := by
        push_cast
        exact pow_dvd_pow 2 ha_le
      exact dvd_sub hpow hTk
    have hO_dvd : ((oddPart M : ℕ) : ℤ) ∣ (2 : ℤ) ^ (M * p) - k := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [pow_mul, hO_eq, sub_self]
    have hp_dvd_mp : (p : ℤ) ∣ (2 : ℤ) ^ (M * p) - k := by
      have : Fact p.Prime := ⟨hp⟩
      have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd
      push_cast at hz0
      have hpowM : (2 : ZMod p) ^ M = (k : ZMod p) := sub_eq_zero.mp hz0
      have hpow : (2 : ZMod p) ^ (M * p) = (k : ZMod p) := by
        rw [pow_mul, hpowM]
        exact ZMod.pow_card _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hpow, sub_self]
    have hTO_dvd : (((2 ^ M.factorization 2 * oddPart M : ℕ)) : ℤ) ∣
        (2 : ℤ) ^ (M * p) - k := by
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.mpr hcopTO).mul_dvd hT_dvd hO_dvd
    have hMp_eq : M * p = (2 ^ M.factorization 2 * oddPart M) * p := by
      rw [two_pow_mul_oddPart]
    rw [hMp_eq] at hTO_dvd hp_dvd_mp
    rw [hMp_eq, Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcopTop).mul_dvd hTO_dvd hp_dvd_mp

/-! ## 3. Quantitative bound `n ≤ |k| * (|k| ^ X(n) + 1)` -/

/-- **Quantitative bound:** for `k ∉ {-1, 0, 1}` and `n ∈ A k`,
`n ≤ k.natAbs * (k.natAbs ^ outsideOrderIndex n + 1)`.

Proof: `oddPart n ∣ k ^ X(n) - 1` (Phase 6) gives
`oddPart n ≤ |k| ^ X(n) + 1` (the difference is nonzero since `|k| ≥ 2`),
and `2^(v₂ n) ∣ k` gives `2^(v₂ n) ≤ |k|`; multiply. -/
theorem mem_A_le_abs_mul_pow_outsideOrderIndex {k : ℤ} {n : ℕ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hn : n ∈ A k) :
    n ≤ k.natAbs * (k.natAbs ^ outsideOrderIndex n + 1) := by
  have hX_pos : 0 < outsideOrderIndex n := by
    have hL_pos := oddPrimeOrderLcm_pos hn.1
    exact Nat.div_pos (Nat.le_of_dvd hL_pos (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left n hL_pos)
  have hkX_ne : k ^ outsideOrderIndex n - 1 ≠ 0 := by
    intro h0
    have h1 : k ^ outsideOrderIndex n = 1 := sub_eq_zero.mp h0
    have habs : k.natAbs ^ outsideOrderIndex n = 1 := by
      rw [← Int.natAbs_pow, h1]
      rfl
    have habs1 : k.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right (by omega)
    rcases Int.natAbs_eq k with hpos | hneg
    · exact hk1 (by omega)
    · exact hkm1 (by omega)
  have ho_dvd : oddPart n ∣ (k ^ outsideOrderIndex n - 1).natAbs :=
    Int.natCast_dvd.mp (by simpa using oddPart_dvd_k_pow_outsideOrderIndex_sub_one hn)
  have hbound_natAbs : (k ^ outsideOrderIndex n - 1).natAbs ≤
      k.natAbs ^ outsideOrderIndex n + 1 := by
    have h := Int.natAbs_sub_le (k ^ outsideOrderIndex n) (1 : ℤ)
    simpa [Int.natAbs_pow] using h
  have ho_le : oddPart n ≤ k.natAbs ^ outsideOrderIndex n + 1 :=
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hkX_ne) ho_dvd).trans hbound_natAbs
  have h2_dvd_k : ((2 ^ n.factorization 2 : ℕ) : ℤ) ∣ k :=
    two_pow_dvd_k_of_mem_A hn (Nat.ordProj_dvd n 2)
  have h2_le : 2 ^ n.factorization 2 ≤ k.natAbs :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0))
      (Int.natCast_dvd.mp (by simpa using h2_dvd_k))
  calc n = 2 ^ n.factorization 2 * oddPart n := two_pow_mul_oddPart.symm
    _ ≤ k.natAbs * (k.natAbs ^ outsideOrderIndex n + 1) := Nat.mul_le_mul h2_le ho_le

/-! ## 4. Lemma U: discrete-log endpoint finiteness -/

/-- **Lemma U (discrete-log endpoint finiteness):**
for `k ≠ 0` such that `k ≠ 4^a` for every `a ≤ A`, the set of admissible
primes `p ∈ admissibleFourPrimes k` whose discrete log `a < ord_p(4)` with
`4^a ≡ k (mod p)` lies within `A` of either endpoint (`a ≤ A` or
`ord_p(4) - a ≤ A`) is finite.

Proof: in the first case `p ∣ 4^a - k ≠ 0`; in the second case, with
`b = ord_p(4) - a ∈ [1, A]`, `p ∣ 4^b * k - 1 ≠ 0`. A finite union of
prime-divisor sets of fixed nonzero integers is finite. -/
theorem admissibleFourPrimes_discreteLog_endpoint_finite {k : ℤ} {A : ℕ}
    (_hk0 : k ≠ 0) (hk4 : ∀ a ≤ A, k ≠ (4 : ℤ) ^ a) :
    {p ∈ admissibleFourPrimes k | ∃ a < orderOf (4 : ZMod p),
      (4 : ZMod p) ^ a = (k : ZMod p) ∧
        (a ≤ A ∨ orderOf (4 : ZMod p) - a ≤ A)}.Finite := by
  refine ((((Finset.Icc 0 A).biUnion fun a => ((4 : ℤ) ^ a - k).natAbs.primeFactors) ∪
    ((Finset.Icc 0 A).biUnion fun b =>
      ((4 : ℤ) ^ b * k - 1).natAbs.primeFactors)).finite_toSet).subset ?_
  rintro p ⟨hpAdm, a, ha_lt, ha_eq, ha_end⟩
  obtain ⟨hpPrime, -, -, -⟩ := hpAdm
  rcases ha_end with ha_le | hb_le
  · have hdvdZ : (p : ℤ) ∣ (4 : ℤ) ^ a - k := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ha_eq, sub_self]
    have hne : (4 : ℤ) ^ a - k ≠ 0 :=
      sub_ne_zero.mpr fun h => hk4 a ha_le h.symm
    have hmem : p ∈ ((4 : ℤ) ^ a - k).natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpPrime, Int.natCast_dvd.mp hdvdZ,
        Int.natAbs_ne_zero.mpr hne⟩
    exact Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨Nat.zero_le a, ha_le⟩, hmem⟩))
  · have hb_pos : 1 ≤ orderOf (4 : ZMod p) - a := by omega
    have hmod_eq : (4 : ZMod p) ^ (orderOf (4 : ZMod p) - a) * (k : ZMod p) = 1 := by
      calc (4 : ZMod p) ^ (orderOf (4 : ZMod p) - a) * (k : ZMod p)
          = (4 : ZMod p) ^ ((orderOf (4 : ZMod p) - a) + a) := by
            rw [← ha_eq, ← pow_add]
        _ = (4 : ZMod p) ^ orderOf (4 : ZMod p) := by
            congr 1
            omega
        _ = 1 := pow_orderOf_eq_one _
    have hdvdZ : (p : ℤ) ∣ (4 : ℤ) ^ (orderOf (4 : ZMod p) - a) * k - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hmod_eq, sub_self]
    have hne : (4 : ℤ) ^ (orderOf (4 : ZMod p) - a) * k - 1 ≠ 0 := by
      intro h0
      have h1 : (4 : ℤ) ^ (orderOf (4 : ZMod p) - a) * k = 1 := sub_eq_zero.mp h0
      have h4dvd : (4 : ℤ) ∣ 1 := by
        rw [← h1]
        exact dvd_mul_of_dvd_left (dvd_pow_self 4 (by omega)) k
      norm_num at h4dvd
    have hmem : p ∈ ((4 : ℤ) ^ (orderOf (4 : ZMod p) - a) * k - 1).natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpPrime, Int.natCast_dvd.mp hdvdZ,
        Int.natAbs_ne_zero.mpr hne⟩
    exact Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨orderOf (4 : ZMod p) - a,
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, hb_le⟩, hmem⟩))

/-- **Lemma U, existence form on `K_remaining`:**
for `k ∈ K_remaining` (i.e. `k ≠ 0, 1, -1` and `k ≠ ±2^i` for all `i`) and
every bound `B`, there are admissible primes `p > B` whose discrete log
`a` (with `4^a ≡ k (mod p)`, `a < ord_p(4)`) is `A`-far from both endpoints:
`A < a` and `A < ord_p(4) - a`.

Proof: `admissibleFourPrimes k` is infinite (Phase 9, Dirichlet), while the
endpoint set of Lemma U is finite; take `p` admissible outside it and use
the discrete-log existence from `orderOf (k : ZMod p) = orderOf (4 : ZMod p)`. -/
theorem exists_admissible_gt_and_log_far {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hk2p : ∀ i, k ≠ (2 : ℤ) ^ i) (_hk2n : ∀ i, k ≠ -((2 : ℤ) ^ i)) (B A : ℕ) :
    ∃ p a, B < p ∧ p ∈ admissibleFourPrimes k ∧ a < orderOf (4 : ZMod p)
      ∧ (4 : ZMod p) ^ a = (k : ZMod p) ∧ A < a ∧ A < orderOf (4 : ZMod p) - a := by
  have hk4 : ∀ a ≤ A, k ≠ (4 : ℤ) ^ a := by
    intro a _ h
    have h4eq : (4 : ℤ) ^ a = (2 : ℤ) ^ (2 * a) := by
      rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul]
    exact hk2p (2 * a) (h.trans h4eq)
  have hfin := admissibleFourPrimes_discreteLog_endpoint_finite (A := A) hk0 hk4
  have hinf := admissibleFourPrimes_infinite hk0 hk1 hkm1
  have hdiff_inf := hinf.sdiff hfin
  obtain ⟨p, hp_mem, hp_gt⟩ := hdiff_inf.exists_gt B
  obtain ⟨hpAdm, hp_not_end⟩ := hp_mem
  obtain ⟨hpPrime, hp2gt, hpk, hordEq⟩ := hpAdm
  obtain ⟨a, ha_lt, ha_eq⟩ :=
    exists_discreteLog_four_of_orderOf_dvd hpPrime (by omega) hpk (by simp [hordEq])
  refine ⟨p, a, hp_gt, ⟨hpPrime, hp2gt, hpk, hordEq⟩, ha_lt, ha_eq, ?_, ?_⟩
  · by_contra hle
    push Not at hle
    exact hp_not_end ⟨⟨hpPrime, hp2gt, hpk, hordEq⟩, a, ha_lt, ha_eq, Or.inl hle⟩
  · by_contra hle
    push Not at hle
    exact hp_not_end ⟨⟨hpPrime, hp2gt, hpk, hordEq⟩, a, ha_lt, ha_eq, Or.inr hle⟩

/-! ## 5. Odd squarefree cross-criterion -/

/-- **Odd squarefree cross-criterion:** for odd squarefree `n`,
`n ∈ A k` iff for every prime `p ∣ n`, `2^(n/p) ≡ k (mod p)`.

Proof: modulo `p`, Fermat gives `2^n = (2^(n/p))^p = 2^(n/p)`; the converse
assembles the prime divisibilities via `Nat.factorization_le_iff_dvd`,
using `n.factorization p ≤ 1` (squarefreeness) at each prime. -/
theorem odd_squarefree_cross_criterion {k : ℤ} {n : ℕ}
    (hodd : Odd n) (hsqf : Squarefree n) :
    n ∈ A k ↔ ∀ p : ℕ, p.Prime → p ∣ n → (2 : ZMod p) ^ (n / p) = (k : ZMod p) := by
  have hn_pos : 0 < n := by
    obtain ⟨m, hm⟩ := hodd
    omega
  constructor
  · intro hn p hp hpn
    have : Fact p.Prime := ⟨hp⟩
    have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ n - k :=
      (Int.natCast_dvd_natCast.mpr hpn).trans hn.2
    have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd
    push_cast at hz0
    have hpow : (2 : ZMod p) ^ n = (k : ZMod p) := sub_eq_zero.mp hz0
    calc (2 : ZMod p) ^ (n / p) = ((2 : ZMod p) ^ (n / p)) ^ p := (ZMod.pow_card _).symm
      _ = (2 : ZMod p) ^ n := by rw [← pow_mul, Nat.div_mul_cancel hpn]
      _ = (k : ZMod p) := hpow
  · intro hcrit
    refine ⟨hn_pos, ?_⟩
    by_cases hdiff : (2 : ℤ) ^ n - k = 0
    · rw [hdiff]
      exact dvd_zero _
    have hdiff_ne : ((2 : ℤ) ^ n - k).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hdiff
    have hndvd_nat : n ∣ ((2 : ℤ) ^ n - k).natAbs := by
      rw [← Nat.factorization_le_iff_dvd hn_pos.ne' hdiff_ne]
      intro p
      by_cases hp : p.Prime
      · by_cases hf0 : n.factorization p = 0
        · rw [hf0]
          exact Nat.zero_le _
        have hf_le1 : n.factorization p ≤ 1 := by
          by_contra hgt
          have h2dvd : p ^ 2 ∣ n :=
            (Nat.pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd n p)
          exact hp.ne_one (Nat.isUnit_iff.mp (hsqf p (by simpa [sq] using h2dvd)))
        have hpn : p ∣ n := (dvd_pow_self p hf0).trans (Nat.ordProj_dvd n p)
        have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ n - k := by
          have : Fact p.Prime := ⟨hp⟩
          have hpow : (2 : ZMod p) ^ n = (k : ZMod p) := by
            calc (2 : ZMod p) ^ n = ((2 : ZMod p) ^ (n / p)) ^ p := by
                    rw [← pow_mul, Nat.div_mul_cancel hpn]
              _ = (2 : ZMod p) ^ (n / p) := ZMod.pow_card _
              _ = (k : ZMod p) := hcrit p hp hpn
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [hpow, sub_self]
        have hge1 : 1 ≤ ((2 : ℤ) ^ n - k).natAbs.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hp hdiff_ne (Int.natCast_dvd.mp hp_dvd)
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime n hp]
        exact Nat.zero_le _
    exact Int.natCast_dvd.mpr hndvd_nat

/-! ## 6. Concrete witnesses -/

/-- **Concrete witnesses at `k = 125`:** `3, 39, 29991 ∈ A 125`
(`39 = 3 * 13`, `29991 = 3 * 13 * 769`), via the odd squarefree
cross-criterion: the required prime congruences are
`2^1 ≡ 125 (mod 3)`, `2^13 ≡ 125 (mod 3)`, `2^3 ≡ 125 (mod 13)`,
`2^9997 ≡ 2 (mod 3)`, `2^2307 ≡ 8 (mod 13)`, `2^39 ≡ 125 (mod 769)`. -/
theorem k_125_witnesses :
    3 ∈ A 125 ∧ 39 ∈ A 125 ∧ 29991 ∈ A 125 := by
  have hsq3 : Squarefree (3 : ℕ) := (by norm_num : Nat.Prime 3).prime.squarefree
  have hsq39 : Squarefree (39 : ℕ) := by
    rw [show (39 : ℕ) = 3 * 13 by norm_num, Nat.squarefree_mul_iff]
    exact ⟨by decide, hsq3, (by norm_num : Nat.Prime 13).prime.squarefree⟩
  have hsq29991 : Squarefree (29991 : ℕ) := by
    rw [show (29991 : ℕ) = 3 * (13 * 769) by norm_num, Nat.squarefree_mul_iff]
    refine ⟨by decide, hsq3, ?_⟩
    rw [Nat.squarefree_mul_iff]
    exact ⟨by decide, (by norm_num : Nat.Prime 13).prime.squarefree,
      (by norm_num : Nat.Prime 769).prime.squarefree⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [odd_squarefree_cross_criterion (by decide : Odd (3 : ℕ)) hsq3]
    intro p hp hpn
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hpn
    subst hp3
    decide
  · rw [odd_squarefree_cross_criterion (by decide : Odd (39 : ℕ)) hsq39]
    intro p hp hpn
    rw [show (39 : ℕ) = 3 * 13 by norm_num] at hpn
    have hp_cases : p = 3 ∨ p = 13 := by
      rcases hp.dvd_mul.mp hpn with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13)).mp h)
    rcases hp_cases with rfl | rfl
    · decide
    · decide
  · rw [odd_squarefree_cross_criterion (by decide : Odd (29991 : ℕ)) hsq29991]
    intro p hp hpn
    rw [show (29991 : ℕ) = (3 * 13) * 769 by norm_num] at hpn
    have hp_cases : p = 3 ∨ p = 13 ∨ p = 769 := by
      rcases hp.dvd_mul.mp hpn with h | h
      · rcases hp.dvd_mul.mp h with h3 | h13
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
        · exact Or.inr (Or.inl
            ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13)).mp h13))
      · exact Or.inr (Or.inr
          ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 769)).mp h))
    rcases hp_cases with rfl | rfl | rfl
    · have p2 : (2 : ZMod 3) ^ 2 = 1 := by decide
      rw [show 29991 / 3 = 2 * 4998 + 1 by norm_num, pow_add, pow_mul, p2, one_pow, one_mul]
      decide
    · have p12 : (2 : ZMod 13) ^ 12 = 1 := by decide
      rw [show 29991 / 13 = 12 * 192 + 3 by norm_num, pow_add, pow_mul, p12, one_pow, one_mul]
      decide
    · decide

/-- **New reciprocal-pair witness at `k = -6`:**
`10009593662 = 2 * 83 * 60298757 ∈ A (-6)`, realized by the anchored
reciprocal pair `(83, 60298757)`: `83 ∣ 2^(2 * 60298757) + 6` (via
`2^82 ≡ 1`, `2^32 ≡ -6 (mod 83)`) and `60298757 ∣ 2^166 + 6`
(doubling chain modulo `60298757`). -/
theorem k_neg_six_new_pair_witness :
    10009593662 ∈ A (-6) := by
  have hp : Nat.Prime 83 := by norm_num
  have hq : Nat.Prime 60298757 := by norm_num
  have hne : (83 : ℕ) ≠ 60298757 := by decide
  have hpdvd : ((83 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * 60298757) - (-6) := by
    have p82 : (2 : ZMod 83) ^ 82 = 1 := by decide
    have p32 : (2 : ZMod 83) ^ 32 = 77 := by decide
    have hpow : (2 : ZMod 83) ^ (2 * 60298757) = ((-6 : ℤ) : ZMod 83) := by
      rw [show 2 * 60298757 = 82 * 1470701 + 32 by norm_num, pow_add, pow_mul, p82,
        one_pow, one_mul, p32]
      decide
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
    exact sub_eq_zero.mpr hpow
  have hqdvd : ((60298757 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * 83) - (-6) := by
    have p2 : (2 : ZMod 60298757) ^ 2 = 4 := by decide
    have p4 : (2 : ZMod 60298757) ^ 4 = 16 := by decide
    have p8 : (2 : ZMod 60298757) ^ 8 = 256 := by decide
    have p16 : (2 : ZMod 60298757) ^ 16 = 65536 := by
      rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, p8]; decide
    have p32 : (2 : ZMod 60298757) ^ 32 = 13755549 := by
      rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul, p16]; decide
    have p64 : (2 : ZMod 60298757) ^ 64 = 40775681 := by
      rw [show (64 : ℕ) = 32 * 2 by norm_num, pow_mul, p32]; decide
    have p128 : (2 : ZMod 60298757) ^ 128 = 3347038 := by
      rw [show (128 : ℕ) = 64 * 2 by norm_num, pow_mul, p64]; decide
    have hpow : (2 : ZMod 60298757) ^ (2 * 83) = ((-6 : ℤ) : ZMod 60298757) := by
      rw [show (2 * 83 : ℕ) = 128 + (32 + (4 + 2)) by norm_num,
        pow_add, pow_add, pow_add, p128, p32, p4, p2]
      decide
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
    exact sub_eq_zero.mpr hpow
  simpa [show 2 * 83 * 60298757 = 10009593662 by norm_num] using
    reciprocalTwo_mem_A ⟨-3, by norm_num⟩ hp hq hne (by norm_num) (by norm_num) hpdvd hqdvd

/-- **New reciprocal-pair witness at `k = 14`:**
`9227438 = 2 * 11 * 419429 ∈ A 14`, realized by the anchored reciprocal
pair `(11, 419429)`: `11 ∣ 2^(2 * 419429) - 14` (via `2^10 ≡ 1`,
`2^8 ≡ 14 (mod 11)`) and `419429 ∣ 2^22 - 14` (doubling chain). -/
theorem k_14_new_pair_witness :
    9227438 ∈ A 14 := by
  have hp : Nat.Prime 11 := by norm_num
  have hq : Nat.Prime 419429 := by norm_num
  have hne : (11 : ℕ) ≠ 419429 := by decide
  have hpdvd : ((11 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * 419429) - 14 := by
    have p10 : (2 : ZMod 11) ^ 10 = 1 := by decide
    have p8 : (2 : ZMod 11) ^ 8 = 256 := by decide
    have hpow : (2 : ZMod 11) ^ (2 * 419429) = 14 := by
      rw [show 2 * 419429 = 10 * 83885 + 8 by norm_num, pow_add, pow_mul, p10,
        one_pow, one_mul, p8]
      decide
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
    simpa [sub_eq_zero] using hpow
  have hqdvd : ((419429 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * 11) - 14 := by
    have p2 : (2 : ZMod 419429) ^ 2 = 4 := by decide
    have p4 : (2 : ZMod 419429) ^ 4 = 16 := by decide
    have p8 : (2 : ZMod 419429) ^ 8 = 256 := by decide
    have p16 : (2 : ZMod 419429) ^ 16 = 65536 := by
      rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, p8]; decide
    have hpow : (2 : ZMod 419429) ^ (2 * 11) = 14 := by
      rw [show (2 * 11 : ℕ) = 16 + (4 + 2) by norm_num, pow_add, pow_add, p16, p4, p2]
      decide
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
    simpa [sub_eq_zero] using hpow
  simpa [show 2 * 11 * 419429 = 9227438 by norm_num] using
    reciprocalTwo_mem_A ⟨7, by norm_num⟩ hp hq hne (by norm_num) (by norm_num) hpdvd hqdvd

end ProofGen.Erdos479
