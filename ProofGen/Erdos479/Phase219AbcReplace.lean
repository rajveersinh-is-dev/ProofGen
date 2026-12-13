module

public import ProofGen.Erdos479.Phase171CorrectedMaster
public import ProofGen.Erdos479.Phase142OddBang
public import ProofGen.Erdos479.Phase144Base2Bang
public import Mathlib.Data.Nat.MaxPrimeFac

/-!
# Erdős Problem 479: Phase 219 — Replace `AbcPow10` by a greatest-prime-factor hypothesis

Round-2 implementation of idea E1 in
`research/breakthrough/IDEA_E_literature.md` (§7, E1): replace the
abc-strength hypothesis `AbcPow10` in the terminal package by the
greatest-prime-factor (Shorey–Tijdeman/Stewart-shaped) assertion that
eventually `4^p - k` has a prime divisor `q > p`.

## Exact consumption ledger for `AbcPow10`

`AbcPow10` is defined in `ProofGen/Erdos479/Phase19ABC.lean:40-43`
(abc at `ε = 1/10`, integer-power form).  In the live terminal package
it is consumed through exactly one lemma:

- **L** `omegaFour_pos_eventually_of_abcPow10`
  (`ProofGen/Erdos479/Phase19ABC.lean:102-105`):
  ```
  theorem omegaFour_pos_eventually_of_abcPow10 {k : ℤ} (hk : k ≠ 0)
      (habc : AbcPow10) :
      ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p ∈ admissibleFourPrimes k →
        0 < omegaFour k p
  ```
  i.e. `bigPrimeDivsFour k p` is nonempty for all large admissible `p`
  (`omegaFour k p` is its cardinality, `Phase15HDBridge.lean:61`).

Downstream of L the chain is:

- `tendsto_mainFour_of_abcPow10_of_tendsto_sumInvPrimeFour`
  (`Phase124WeakMaster.lean:302-309`), which obtains L and feeds
  `tendsto_mainFour_of_eventually_omegaFour_pos_of_tendsto_sumInvTotient`
  (`Phase15HDBridge.lean:600-609`);
- the Phase 168 generic master
  `A_infinite_of_UBAvg_abcPow10_weakSigned168`
  (`Phase168TerminalRepair.lean:620-638`), which calls the previous line;
- the Phase 171 corrected terminal master
  `A_infinite_of_KMNCharRemainder_SignedEquid_abc171`
  (`Phase171CorrectedMaster.lean:156-173`), which calls the Phase 168
  generic master.  (The older Phase 141 assembly
  `A_infinite_of_terminal`, `Phase141AssemblyV2.lean:77-84`, is dead via
  `SecondMomentHypFour`, Phases 167–168, and is not rewired here.)

No other use of `AbcPow10` occurs in this chain: the hypothesis enters
only through L.

## The weaker hypothesis

`PPowHyp219 k` below is the minimal greatest-prime-factor statement
that still proves L: for all sufficiently large *admissible* primes
`p` (exactly the primes L quantifies over — not all primes `p`), some
prime `q > p` divides `4^p - k` in `ℤ`.  The extra filter in
`bigPrimeDivsFour` (`q ∤ ordFour p`) is automatic for `q > p`
(`not_dvd_ordFour_of_gt`, `Phase15HDBridge.lean:444`), and
`4^p - k ≠ 0` is automatic once `p > k.natAbs`; hence
`PPowHyp219 k → L` is proved below from the existing generic reduction
`omegaFour_pos_of_prime_dvd_gt` (`Phase139AbcBypass.lean:91-97`).
Equivalently (proved below as `PPowHyp219_iff_maxPrimeFac219`),
`PPowHyp219 k` is the shape "`P+(4^p - k) > p` eventually over
admissible `p`", with `P+` denoting `Nat.maxPrimeFac`
(Mathlib `Mathlib/Data/Nat/MaxPrimeFac.lean:40`).

## Rewired master

`A_infinite_of_KMNCharRemainder_SignedEquid_PPowHyp219` is the
Phase 171 corrected terminal master with `AbcPow10` replaced by
`PPowHyp219 k`, proved by replicating the Phase 124 → Phase 168 →
Phase 171 chain with `L_of_PPowHyp219` in place of L.  It is still
conditional on the open hypotheses `KMNCharRemainder169 k` and
`SignedEquidHypFour k`; only the abc-strength input is weakened to a
greatest-prime-factor statement of Shorey–Tijdeman/Stewart shape.
No infinitude is proved unconditionally, and `PPowHyp219 k` is *not*
claimed proved for general `k` (that is the classical
greatest-prime-factor lower-bound problem for `4^p - k`, which is not
in Mathlib).

## Unconditional special cases (proved below)

- `k = (4:ℤ)^a` for every `a`: `PPowHyp219 ((4:ℤ)^a)` holds
  unconditionally, extracted from the proved Bang-based eventual
  positivity `omegaFour_pos_eventually_four_pow`
  (`Phase142OddBang.lean:198-208`; base-4 Bang is
  `exists_primitive_prime_dvd_four_pow_sub_one`,
  `Phase139AbcBypass.lean:587-593`).
- `k = -(4:ℤ)^a` for every `a` (in particular `k = -1` at `a = 0`):
  a primitive prime divisor of `4^(2(p-a)) - 1` of order `2(p-a)`
  divides `4^(p-a) + 1`, hence `4^p + 4^a = 4^p - k`, and is
  `≥ 2(p-a) + 1 > p` eventually.  This is the same base-4 Bang input.
- `k = ±(2:ℤ)^i` for every `i` (subsuming the `±4^a` families):
  base-2 Bang (`Phase144Base2Bang.lean:689-696`, sole exponent
  exception `6`, avoided eventually) applied at exponent `2p - i`
  (positive case) resp. `2(2p - i)` (negative case, via
  `(2:ZMod q)^(2p-i) = -1`).

Erdős 479 remains open; this file only weakens one named hypothesis
in the conditional terminal package.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## The minimal greatest-prime-factor hypothesis -/

/-- **Greatest-prime-factor hypothesis (Phase 219).** For all
sufficiently large admissible primes `p`, the integer `4^p - k` has a
prime divisor `q > p`.  This is exactly the divisor supply that the
consumption lemma L (`omegaFour_pos_eventually_of_abcPow10`,
`Phase19ABC.lean:102-105`) outputs, stripped of the
`q ∤ ordFour p` filter (automatic for `q > p`) and stated only over
admissible `p` (the quantifier L uses).  In Shorey–Tijdeman/Stewart
shape: `P+(4^p - k) > p` eventually over admissible `p`. -/
def PPowHyp219 (k : ℤ) : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, B ≤ p → p ∈ admissibleFourPrimes k →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℤ) ∣ (4 : ℤ) ^ p - k

/-- For `p > k.natAbs`, the integer `4^p - k` is nonzero. -/
theorem four_pow_sub_ne_zero_of_natAbs_add_one_le {k : ℤ} {p : ℕ}
    (hp : k.natAbs + 1 ≤ p) : (4 : ℤ) ^ p - k ≠ 0 := by
  intro h
  have hk_eq : k = (4 : ℤ) ^ p := by linear_combination -h
  have hnat : k.natAbs = 4 ^ p := by
    rw [hk_eq]
    simp
  have hlt1 : k.natAbs < p := by omega
  have hlt2 : p < 4 ^ p :=
    lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_left (by norm_num) p)
  omega

/-! ## `PPowHyp219` implies the consumption lemma L -/

/-- **L from the greatest-prime-factor hypothesis.** With the exact
`k`-parametrisation of L (`omegaFour_pos_eventually_of_abcPow10`,
`Phase19ABC.lean:102-105`): `PPowHyp219 k` implies
`∃ P₀, ∀ p ≥ P₀, p ∈ admissibleFourPrimes k → 0 < omegaFour k p`.
Proof: take `P₀ = max B (k.natAbs + 1)`; the supplied prime divisor
`q > p` of `4^p - k` puts `q ∈ bigPrimeDivsFour k p` via the existing
generic reduction `omegaFour_pos_of_prime_dvd_gt`
(`Phase139AbcBypass.lean:91-97`), and `4^p - k ≠ 0` by size. -/
theorem omegaFour_pos_eventually_of_PPowHyp219 {k : ℤ} (_hk : k ≠ 0)
    (h : PPowHyp219 k) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p ∈ admissibleFourPrimes k →
      0 < omegaFour k p := by
  obtain ⟨B, hB⟩ := h
  refine ⟨max B (k.natAbs + 1), fun p hp hpAdm => ?_⟩
  have hpB : B ≤ p := le_trans (le_max_left _ _) hp
  have hpK : k.natAbs + 1 ≤ p := le_trans (le_max_right _ _) hp
  obtain ⟨q, hq, hqp, hdvd⟩ := hB p hpB hpAdm
  exact omegaFour_pos_of_prime_dvd_gt hpAdm
    (four_pow_sub_ne_zero_of_natAbs_add_one_le hpK) hq hqp hdvd

/-- **L_of_PPowHyp219** (alias, exact name): `PPowHyp219 k` implies the
conclusion of L.  See `omegaFour_pos_eventually_of_PPowHyp219`. -/
theorem L_of_PPowHyp219 {k : ℤ} (hk : k ≠ 0) (h : PPowHyp219 k) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p ∈ admissibleFourPrimes k →
      0 < omegaFour k p :=
  omegaFour_pos_eventually_of_PPowHyp219 hk h

/-- **Converse extraction:** eventual positivity of `omegaFour`
(the conclusion of L) implies `PPowHyp219 k`, since a member of the
nonempty finite set `bigPrimeDivsFour k p` is a prime divisor `q > p`
of `4^p - k`.  Hence `PPowHyp219 k` is exactly L's conclusion, in
greatest-prime-factor form (up to the harmless `k ≠ 0`/`4^p - k ≠ 0`
size side conditions, which are automatic for large `p`). -/
theorem PPowHyp219_of_omegaFour_pos_eventually {k : ℤ}
    (h : ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p ∈ admissibleFourPrimes k →
      0 < omegaFour k p) :
    PPowHyp219 k := by
  obtain ⟨P₀, hP₀⟩ := h
  refine ⟨P₀, fun p hp hpAdm => ?_⟩
  have hω : 0 < omegaFour k p := hP₀ p hp hpAdm
  unfold omegaFour at hω
  obtain ⟨q, hqmem⟩ := Finset.card_pos.mp hω
  have hqpf := (Finset.mem_filter.mp hqmem).1
  rw [Nat.mem_primeFactors] at hqpf
  obtain ⟨-, -, hNnat⟩ := hqpf
  have hN : (4 : ℤ) ^ p - k ≠ 0 := Int.natAbs_ne_zero.mp hNnat
  obtain ⟨hqprime, hqp, -, hdvd⟩ := (mem_bigPrimeDivsFour_iff hN).mp hqmem
  exact ⟨q, hqprime, hqp, hdvd⟩

/-- **`PPowHyp219` in `Nat.maxPrimeFac` shape.** `PPowHyp219 k` holds
iff eventually (over admissible `p`) the greatest prime factor of
`|4^p - k|` exceeds `p`: `p < Nat.maxPrimeFac ((4^p - k).natAbs)`.
Forward uses `Nat.le_maxPrimeFac` (`MaxPrimeFac.lean:59-60`) once
`p > k.natAbs` forces `4^p - k ≠ 0`; backward uses
`Nat.prime_maxPrimeFac_of_one_lt` and `Nat.maxPrimeFac_dvd`
(`MaxPrimeFac.lean:45-56`). -/
theorem PPowHyp219_iff_maxPrimeFac219 {k : ℤ} :
    PPowHyp219 k ↔ ∃ B : ℕ, ∀ p : ℕ, B ≤ p →
      p ∈ admissibleFourPrimes k →
      p < Nat.maxPrimeFac (((4 : ℤ) ^ p - k).natAbs) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨max B (k.natAbs + 1), fun p hp hpAdm => ?_⟩
    have hpB : B ≤ p := le_trans (le_max_left _ _) hp
    have hpK : k.natAbs + 1 ≤ p := le_trans (le_max_right _ _) hp
    obtain ⟨q, hq, hqp, hdvd⟩ := hB p hpB hpAdm
    have hq_dvd_nat : q ∣ ((4 : ℤ) ^ p - k).natAbs :=
      Int.natCast_dvd.mp hdvd
    have hNnat : ((4 : ℤ) ^ p - k).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (four_pow_sub_ne_zero_of_natAbs_add_one_le hpK)
    exact lt_of_lt_of_le hqp
      (Nat.le_maxPrimeFac hNnat hq hq_dvd_nat)
  · rintro ⟨B, hB⟩
    refine ⟨B, fun p hp hpAdm => ?_⟩
    have hlt := hB p hp hpAdm
    have hNgt : 1 < ((4 : ℤ) ^ p - k).natAbs := by
      have hle := Nat.maxPrimeFac_le (n := ((4 : ℤ) ^ p - k).natAbs)
      obtain ⟨hpPrime, hp2, -, -⟩ := hpAdm
      omega
    refine ⟨Nat.maxPrimeFac (((4 : ℤ) ^ p - k).natAbs),
      Nat.prime_maxPrimeFac_of_one_lt hNgt, hlt, ?_⟩
    exact Int.natCast_dvd.mpr Nat.maxPrimeFac_dvd

/-! ## Rewired divergence bridge and generic master
(Phase 124 → Phase 168 chain with L replaced) -/

/-- **Divergence bridge from `PPowHyp219`** (Phase 124 form with L
replaced): `PPowHyp219 k` plus divergence of `Σ_{p∈P_k} 1/p` implies
divergence of `mainFour k`.  Proof identical to
`tendsto_mainFour_of_abcPow10_of_tendsto_sumInvPrimeFour`
(`Phase124WeakMaster.lean:302-309`) with `L_of_PPowHyp219` in place of
`omegaFour_pos_eventually_of_abcPow10`. -/
theorem tendsto_mainFour_of_PPowHyp219_of_tendsto_sumInvPrimeFour {k : ℤ}
    (hk : k ≠ 0) (hppow : PPowHyp219 k)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop) :
    Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop := by
  obtain ⟨P₀, hP₀⟩ := omegaFour_pos_eventually_of_PPowHyp219 hk hppow
  exact tendsto_mainFour_of_eventually_omegaFour_pos_of_tendsto_sumInvTotient
    (B₀ := P₀) (fun p hp hpAdm => hP₀ p hp.le hpAdm)
    (tendsto_sumInvTotientFour_of_tendsto_sumInvPrimeFour hS)

/-- **Generic weak-signed assembly with `PPowHyp219`** (Phase 168 form):
`SectorSplitHypFour` + `UBAveragedHypFour` + `PPowHyp219 k` + weak
signed (`c > 0`) ⟹ infinite.  Proof identical to
`A_infinite_of_UBAvg_abcPow10_weakSigned168`
(`Phase168TerminalRepair.lean:620-638`) with the divergence bridge
above in place of the `AbcPow10` bridge. -/
theorem A_infinite_of_UBAvg_PPowHyp219_weakSigned168 {k : ℤ} {c : ℝ}
    (hc : 0 < c)
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hk0 : k ≠ 0) (hkeven : Even k)
    (hsplit : SectorSplitHypFour k)
    (hUBAvg : UBAveragedHypFour k)
    (hppow : PPowHyp219 k)
    (hsigned : WeakSignedEquidFour168 k c) :
    (A k).Infinite := by
  have hden : SectorDensityHypFour k :=
    SectorDensityHypFour_of_SectorChebAvgHypFour hk1 hkm1 ⟨hsplit, hUBAvg⟩
  have htend : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop :=
    tendsto_sumInvPrimeFour_of_SectorDensityHypFour hden
  have hmain : Filter.Tendsto (mainFour k) Filter.atTop Filter.atTop :=
    tendsto_mainFour_of_PPowHyp219_of_tendsto_sumInvPrimeFour hk0 hppow htend
  have hnu : Filter.Tendsto (nuSumFour k) Filter.atTop Filter.atTop :=
    tendsto_nuSumFour_of_tendsto_mainFour_of_weakSigned168 hc hmain hsigned
  have hsol : (solutionSet k).Infinite :=
    solutionSet_infinite_of_tendsto_nuSumFour hkeven hk0 hnu
  rw [← solutionSet_eq_A hk1]
  exact hsol

/-! ## Rewired corrected terminal master (Phase 171, `PPowHyp219` form) -/

/-- **Corrected terminal master with `PPowHyp219` (Phase 219):** for
any `k` with `k ≠ 0, ±1`, `Even k`, and the finite-side conditions
`HrAll k` and `DeltaBasePosFour k`, the hypotheses
`KMNCharRemainder169 k`, `SignedEquidHypFour k`, and `PPowHyp219 k`
imply `(A k).Infinite`.  This is exactly the Phase 171 corrected
terminal master (`Phase171CorrectedMaster.lean:156-173`) with
`AbcPow10` replaced by the strictly weaker greatest-prime-factor
hypothesis `PPowHyp219 k`.  Conditional on the three named hypotheses;
no infinitude is claimed unconditionally. -/
theorem A_infinite_of_KMNCharRemainder_SignedEquid_PPowHyp219 {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hKMN : KMNCharRemainder169 k) (hsigned : SignedEquidHypFour k)
    (hppow : PPowHyp219 k) :
    (A k).Infinite := by
  have hUBAvg : UBAveragedHypFour k :=
    UBAveragedHypFour_of_KMNCharRemainder169 hk0 hk1 hkm1 hKMN
  have hcount := idealCountingHyp_KMN hk0
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk0) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp hk0 hcount
  have hsplit : SectorSplitHypFour k :=
    sectorSplitHypFour_of_deltaBasePosFour hk0 hHr hPIT hDelta
  have hweak : WeakSignedEquidFour168 k (1 / 2) :=
    (signedEquidHypFour_iff_weakHalf168 k).mp hsigned
  exact A_infinite_of_UBAvg_PPowHyp219_weakSigned168 (by norm_num) hk1 hkm1 hk0
    hkeven hsplit hUBAvg hppow hweak

/-- **Rewired master at `k = 6`:** finite side discharged
(`HrAll_of_HrOne hrOne_six`, `deltaBasePosFour_six`); conditional on
`KMNCharRemainder169 6`, `SignedEquidHypFour 6`, and `PPowHyp219 6`
(all open). -/
theorem A_six_infinite_of_KMNCharRemainder_SignedEquid_PPowHyp219
    (hKMN : KMNCharRemainder169 (6 : ℤ))
    (hsigned : SignedEquidHypFour (6 : ℤ)) (hppow : PPowHyp219 (6 : ℤ)) :
    (A (6 : ℤ)).Infinite :=
  A_infinite_of_KMNCharRemainder_SignedEquid_PPowHyp219 (by norm_num)
    (by norm_num) (by norm_num) ⟨3, by norm_num⟩ (HrAll_of_HrOne hrOne_six)
    deltaBasePosFour_six hKMN hsigned hppow

/-- **Rewired master at `k = 10`:** finite side discharged
(`HrAll_of_HrOne hrOne_ten`, `deltaBasePosFour_ten`); conditional on
`KMNCharRemainder169 10`, `SignedEquidHypFour 10`, and `PPowHyp219 10`
(all open). -/
theorem A_ten_infinite_of_KMNCharRemainder_SignedEquid_PPowHyp219
    (hKMN : KMNCharRemainder169 (10 : ℤ))
    (hsigned : SignedEquidHypFour (10 : ℤ)) (hppow : PPowHyp219 (10 : ℤ)) :
    (A (10 : ℤ)).Infinite :=
  A_infinite_of_KMNCharRemainder_SignedEquid_PPowHyp219 (by norm_num)
    (by norm_num) (by norm_num) ⟨5, by norm_num⟩ (HrAll_of_HrOne hrOne_ten)
    deltaBasePosFour_ten hKMN hsigned hppow

/-! ## Unconditional case `k = 4 ^ a` -/

/-- **Unconditional `PPowHyp219` at `k = (4:ℤ)^a`** (every `a`):
extracted from the proved eventual positivity
`omegaFour_pos_eventually_four_pow` (`Phase142OddBang.lean:198-208`),
which itself rests on base-4 Bang
(`exists_primitive_prime_dvd_four_pow_sub_one`,
`Phase139AbcBypass.lean:587-593`) plus the squareness exclusion of the
`t = 1` case.  No `AbcPow10` input. -/
theorem PPowHyp219_four_pow {a : ℕ} : PPowHyp219 ((4 : ℤ) ^ a) :=
  PPowHyp219_of_omegaFour_pos_eventually omegaFour_pos_eventually_four_pow

/-! ## Unconditional case `k = -(4 ^ a)` -/

/-- **Unconditional `PPowHyp219` at `k = -(4:ℤ)^a`** (every `a`; in
particular `k = -1` at `a = 0`).  For `p ≥ 3a + 2`, write `p = a + n`;
a base-4 Bang primitive prime divisor `q` of `4^(2n) - 1`
(`exists_primitive_prime_dvd_four_pow_sub_one`,
`Phase139AbcBypass.lean:587-593`) has `orderOf (4 : ZMod q) = 2n`, so
`2n ∣ q - 1`, i.e. `q ≥ 2n + 1 > p`, and `(4:ZMod q)^n ≠ 1` (else
`2n ∣ n`), hence `(4:ZMod q)^n = -1` (its square is `1`).  Thus
`q ∣ 4^n + 1` in `ℤ`, and `q ∣ 4^a * (4^n + 1) = 4^p + 4^a = 4^p - k`.
Admissibility of `p` is not needed.  No `AbcPow10` input. -/
theorem PPowHyp219_neg_four_pow {a : ℕ} : PPowHyp219 (-(4 : ℤ) ^ a) := by
  refine ⟨3 * a + 2, fun p hp _hpAdm => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ p by omega)
  have hn : 0 < n := by omega
  obtain ⟨q, hqprime, hord, -⟩ :=
    exists_primitive_prime_dvd_four_pow_sub_one (n := 2 * n) (by omega)
  -- Size: `2n ∣ q - 1` gives `q ≥ 2n + 1 > a + n = p`.
  have hdvdsub : 2 * n ∣ q - 1 :=
    dvd_sub_one_of_orderOf_four_eq hqprime (by omega) hord
  have hqge : 2 * n + 1 ≤ q := by
    have hle := Nat.le_of_dvd (show 0 < q - 1 by
      have := hqprime.two_le; omega) hdvdsub
    omega
  have hqp : a + n < q := by omega
  -- In `ZMod q`, `(4)^n = -1`: its square is `1`, and it is not `1`.
  have : Fact q.Prime := ⟨hqprime⟩
  have hpow2 : ((4 : ZMod q) ^ n) ^ 2 = 1 := by
    have h1 : ((4 : ZMod q) ^ n) ^ 2 = (4 : ZMod q) ^ (2 * n) := by
      rw [← pow_mul, mul_comm]
    rw [h1, ← hord]
    exact pow_orderOf_eq_one _
  have hpowneg : (4 : ZMod q) ^ n = -1 := by
    rcases sq_eq_one_iff.mp hpow2 with h1 | h1
    · have hdvd_n : 2 * n ∣ n := by
        have h := orderOf_dvd_of_pow_eq_one h1
        rwa [hord] at h
      have hle := Nat.le_of_dvd hn hdvd_n
      omega
    · exact h1
  -- Hence `q ∣ 4^n + 1` in `ℤ`.
  have hdvd : (q : ℤ) ∣ (4 : ℤ) ^ n + 1 := by
    have h0 : (((4 : ℤ) ^ n + 1 : ℤ) : ZMod q) = 0 := by
      push_cast
      rw [hpowneg]
      simp
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  -- Factor `4^(a+n) + 4^a = 4^a * (4^n + 1)`.
  refine ⟨q, hqprime, hqp, ?_⟩
  have hfact : (4 : ℤ) ^ (a + n) - (-(4 : ℤ) ^ a) =
      (4 : ℤ) ^ a * ((4 : ℤ) ^ n + 1) := by
    rw [pow_add]
    ring
  rw [hfact]
  exact dvd_mul_of_dvd_right hdvd _

/-- **Unconditional `PPowHyp219` at `k = -1`** (`a = 0` case). -/
theorem PPowHyp219_neg_one : PPowHyp219 (-1 : ℤ) := by
  have h := PPowHyp219_neg_four_pow (a := 0)
  simpa using h

/-- **`PPowHyp219` at `k = 0` is vacuous** (no admissible prime exists:
`p ∣ (0:ℤ)` always, contradicting the admissibility clause
`¬ (p:ℤ) ∣ k`, `Phase9PrimePairConstruction.lean:40-41`).  Recorded
only to show the `k = 0` edge is not a hidden gap in the definition;
the masters assume `k ≠ 0` anyway. -/
theorem PPowHyp219_zero : PPowHyp219 (0 : ℤ) := by
  refine ⟨0, fun p _ hpAdm => ?_⟩
  obtain ⟨-, -, hndvd, -⟩ := hpAdm
  exact absurd (dvd_zero _) hndvd

/-! ## Unconditional cases `k = ±2 ^ i` (base-2 Bang, Phase 144) -/

/-- **Unconditional `PPowHyp219` at `k = (2:ℤ)^i`** (every `i`).
For `p ≥ i + 4`, put `m = 2p - i ≥ 3`, `m ≠ 6`; base-2 Bang
(`exists_primitive_prime_dvd_two_pow_sub_one_and_dvd_sub_one`,
`Phase144Base2Bang.lean:689-696`) gives a prime `q ∣ 2^m - 1` with
`m + 1 ≤ q`, hence `q > p` (as `i ≤ p`), and
`4^p - 2^i = 2^i * (2^m - 1)`.  Admissibility is not needed. -/
theorem PPowHyp219_two_pow {i : ℕ} : PPowHyp219 ((2 : ℤ) ^ i) := by
  refine ⟨i + 4, fun p hp _hpAdm => ?_⟩
  obtain ⟨q, hqprime, hdvd_nat, -, -, hqge⟩ :=
    exists_primitive_prime_dvd_two_pow_sub_one_and_dvd_sub_one
      (n := 2 * p - i) (by omega) (by omega)
  have hqp : p < q := by omega
  have hdvd : (q : ℤ) ∣ (2 : ℤ) ^ (2 * p - i) - 1 := by
    have h1 : (q : ℤ) ∣ (((2 ^ (2 * p - i) - 1 : ℕ) : ℤ)) := by
      exact_mod_cast hdvd_nat
    have hcast : (((2 ^ (2 * p - i) - 1 : ℕ) : ℤ)) =
        (2 : ℤ) ^ (2 * p - i) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
      push_cast
      ring
    rwa [hcast] at h1
  refine ⟨q, hqprime, hqp, ?_⟩
  have hfact : (4 : ℤ) ^ p - (2 : ℤ) ^ i =
      (2 : ℤ) ^ i * ((2 : ℤ) ^ (2 * p - i) - 1) := by
    have h4 : (4 : ℤ) ^ p = (2 : ℤ) ^ (2 * p) := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hsplit : (2 : ℤ) ^ (2 * p) =
        (2 : ℤ) ^ i * (2 : ℤ) ^ (2 * p - i) := by
      rw [← pow_add]
      congr 2
      omega
    rw [h4, hsplit]
    ring
  rw [hfact]
  exact dvd_mul_of_dvd_right hdvd _

/-- **Unconditional `PPowHyp219` at `k = -(2:ℤ)^i`** (every `i`).
For `p ≥ i + 4`, put `m = 2p - i`; base-2 Bang at exponent `2m`
(`≥ 3`, `≠ 6`) gives a prime `q` with `orderOf (2 : ZMod q) = 2m`,
hence `2m + 1 ≤ q`, so `q > p`, and `(2:ZMod q)^m = -1` (square `1`,
not `1` else `2m ∣ m`).  Thus `q ∣ 2^m + 1` and
`q ∣ 2^i * (2^m + 1) = 4^p + 2^i = 4^p - k`. -/
theorem PPowHyp219_neg_two_pow {i : ℕ} : PPowHyp219 (-(2 : ℤ) ^ i) := by
  refine ⟨i + 4, fun p hp _hpAdm => ?_⟩
  obtain ⟨q, hqprime, -, hord, -, hqge⟩ :=
    exists_primitive_prime_dvd_two_pow_sub_one_and_dvd_sub_one
      (n := 2 * (2 * p - i)) (by omega) (by omega)
  have hqp : p < q := by omega
  have hm : 0 < 2 * p - i := by omega
  have hpow2 : ((2 : ZMod q) ^ (2 * p - i)) ^ 2 = 1 := by
    have h1 : ((2 : ZMod q) ^ (2 * p - i)) ^ 2 =
        (2 : ZMod q) ^ (2 * (2 * p - i)) := by
      rw [← pow_mul, mul_comm]
    rw [h1, ← hord]
    exact pow_orderOf_eq_one _
  have hpowneg : (2 : ZMod q) ^ (2 * p - i) = -1 := by
    have : Fact q.Prime := ⟨hqprime⟩
    rcases sq_eq_one_iff.mp hpow2 with h1 | h1
    · have hdvd_m : 2 * (2 * p - i) ∣ (2 * p - i) := by
        have h := orderOf_dvd_of_pow_eq_one h1
        rwa [hord] at h
      have hle := Nat.le_of_dvd hm hdvd_m
      omega
    · exact h1
  have hdvd : (q : ℤ) ∣ (2 : ℤ) ^ (2 * p - i) + 1 := by
    have h0 : (((2 : ℤ) ^ (2 * p - i) + 1 : ℤ) : ZMod q) = 0 := by
      push_cast
      rw [hpowneg]
      simp
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  refine ⟨q, hqprime, hqp, ?_⟩
  have hfact : (4 : ℤ) ^ p - (-(2 : ℤ) ^ i) =
      (2 : ℤ) ^ i * ((2 : ℤ) ^ (2 * p - i) + 1) := by
    have h4 : (4 : ℤ) ^ p = (2 : ℤ) ^ (2 * p) := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hsplit : (2 : ℤ) ^ (2 * p) =
        (2 : ℤ) ^ i * (2 : ℤ) ^ (2 * p - i) := by
      rw [← pow_add]
      congr 2
      omega
    rw [h4, hsplit]
    ring
  rw [hfact]
  exact dvd_mul_of_dvd_right hdvd _

end ProofGen.Erdos479
