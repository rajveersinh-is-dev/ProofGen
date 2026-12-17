module

public import ProofGen.Erdos479.Phase237SignedEquid2
public import ProofGen.Erdos479.Phase142OddBang
public import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Erdős Problem 479: Phase 251 — the first signed instance `k = 4`, Bang half

## Scope

This file implements idea 1 of `research/wave9/WALL_SIGNED2.md` §2 for `k = 4`
(the only `k` where the Bang class is uniformly `1`, hence the only case where a
primitive divisor of `4 ^ (p − 1) − 1` is automatically a *hit*):

1. **Bang half, unconditional (§1).**  For every admissible `p` at `k = 4`
   (equivalently every odd prime, `mem_admissibleFourPrimes_four237`) we have
   `0 < nuFour 4 p` (`nuFour_four_pos251`).  A primitive prime divisor `q` of
   `4 ^ (p − 1) − 1` (`exists_primitive_prime_dvd_four_pow_sub_one`,
   `Phase139AbcBypass.lean:587`) has `orderOf (4 : ZMod q) = p − 1`, hence
   `q ≥ 2 (p − 1) + 1 > p` (`two_mul_add_one_le_of_orderOf_four_eq`, Phase 142),
   `q ∤ ordFour p` (as `ordFour p ∣ (p − 1) / 2`, `orderOf_four_dvd_half`),
   `q ∣ 4 ^ p − 4`, and `q ≡ 1 ≡ discLogFour 4 p (mod ordFour p)`
   (`discLogFour_four237`).  So `q` is a retained divisor in the discrete-log
   class, i.e. a hit.

2. **Main-term divergence, unconditional (§2).**  `mainFour 4 → ∞`
   (`tendsto_mainFour_four251`).  By §1, `ω_p ≥ ν_p ≥ 1`, so
   `m_p = ω_p / φ_p ≥ 1 / φ_p ≥ 1 / p` (as `φ_p ≤ ordFour p ≤ (p − 1) / 2 < p`,
   `ordFour_le168`).  Hence `mainFour 4 X ≥ Σ_{odd p ≤ X} 1/p`, and that sum
   diverges because the prime reciprocal series diverges
   (`not_summable_one_div_on_primes`, Mathlib) and removing the single term
   `p = 2` only subtracts `1/2`.

3. **The reduction to the single threshold (§3).**  With
   `SignedFourThreshold251 p := (p admissible → m_p < 1)`, we prove
   `signedEquidPositive237_four_of_threshold251`:
   `(∀ᶠ p in atTop, SignedFourThreshold251 p) → SignedEquidPositive237 4`.
   Fix `P₀` from the threshold.  Every admissible `p ≥ P₀` has
   `ν_p ≥ 1 > m_p`, so it contributes `ν_p − m_p ≥ 0` to the signed sum; the
   finitely many `p < P₀` contribute at least `−mainFour 4 (P₀ − 1)`.  Since
   `mainFour 4 → ∞` (§2), eventually `mainFour 4 X ≥ 2 · mainFour 4 (P₀ − 1)`,
   which gives `(1/2) · mainFour 4 X ≤ nuSumFour 4 X`
   (`weakSignedFour168_iff_sub237`), i.e. the wall with constant `1/2`.

## What remains open (never claimed here)

The threshold `SignedFourThreshold251` itself.  It is strictly weaker than the
`∀`-good regime `m_p ≤ 1/2` studied in Phase 167/168, but it is **not provable
from the size bounds of the tree**: `ω_p ≤ log_{p+1}(4^p + 4)` and
`φ_p ≤ ordFour p ≤ (p−1)/2` only give `m_p ≲ p / (log p)^{3/2}`
(`Phase168TerminalRepair.omegaFour_le_log168`, `ordFour_le168`; see
`research/wave9/WALL_SIGNED2.md` §5).  It is also not vacuous: the exact scan
recorded in the memo gives `m_31 = 5/4` and `m_73 = 3/2` at `k = 4`, so the
threshold fails at those primes and can only be an eventual statement.  Hence
`SignedEquidPositive237 4` is **not** proved here; it is reduced to a single
named open per-prime statement.  Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. Bang at `k = 4`: every admissible prime has a hit -/

/-- The hit count is at most the reduced divisor count (`hit` is a filter of
`bigPrimeDivsFour`). -/
theorem nuFour_le_omegaFour251 (k : ℤ) (p : ℕ) : nuFour k p ≤ omegaFour k p := by
  unfold nuFour omegaFour
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- **Bang at `k = 4`**: every admissible prime has at least one hit,
`0 < nuFour 4 p`.

A primitive prime divisor `q` of `4 ^ (p − 1) − 1` has order `p − 1` modulo `q`;
it is `> p` by the squareness size bound, does not divide `ordFour p` (which is
`≤ (p − 1)/2`), divides `4 ^ p − 4`, and is `≡ 1` modulo `ordFour p`, matching
the discrete-log class `discLogFour 4 p ≡ 1`. -/
theorem nuFour_four_pos251 {p : ℕ} (hp : p ∈ admissibleFourPrimes (4 : ℤ)) :
    0 < nuFour (4 : ℤ) p := by
  obtain ⟨hpPrime, hp2⟩ := mem_admissibleFourPrimes_four237.mp hp
  have hpne2 : p ≠ 2 := by omega
  have hp3 : 3 ≤ p := by omega
  have hn : 0 < p - 1 := by omega
  -- Bang: a primitive prime divisor `q` of `4 ^ (p - 1) - 1`.
  obtain ⟨q, hqprime, hqord, _hqndvd⟩ :=
    exists_primitive_prime_dvd_four_pow_sub_one (n := p - 1) hn
  -- `q ≠ 2` (the order of `4` modulo `2` is the junk value `0`).
  have hqne2 : q ≠ 2 := by
    intro hq2
    rw [hq2] at hqord
    have h0 : (4 : ZMod 2) = 0 := by decide
    rw [h0, orderOf_zero (ZMod 2)] at hqord
    omega
  -- Size: `q ≥ 2 (p - 1) + 1 > p` (Phase 142, squareness of `4`).
  have hqge : 2 * (p - 1) + 1 ≤ q :=
    two_mul_add_one_le_of_orderOf_four_eq hqprime hqne2 hqord
  have hqgt : p < q := by omega
  -- `q ∤ ordFour p`, since `ordFour p ∣ (p - 1)/2 < q`.
  have hq_not_dvd_ord : ¬ q ∣ ordFour p := by
    intro hdvd
    have hpos : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
    have hle : q ≤ ordFour p := Nat.le_of_dvd hpos hdvd
    have hhalf : ordFour p ≤ (p - 1) / 2 := ordFour_le168 hpPrime hpne2
    omega
  -- `4 ^ p - 4 ≠ 0` for `p ≥ 3`.
  have hN : (4 : ℤ) ^ p - 4 ≠ 0 := by
    have hlt : (4 : ℤ) < (4 : ℤ) ^ p :=
      lt_self_pow₀ (by norm_num) (by omega : 1 < p)
    linarith
  -- `q ∣ 4 ^ p - 4`, via `4 ^ p - 4 = 4 * (4 ^ (p - 1) - 1)`.
  have hq_dvd : (q : ℤ) ∣ (4 : ℤ) ^ p - 4 := by
    have hpow : (4 : ZMod q) ^ (p - 1) = 1 := by
      rw [← hqord]
      exact pow_orderOf_eq_one _
    have h0 : (((4 : ℤ) ^ (p - 1) - 1 : ℤ) : ZMod q) = 0 := by
      push_cast
      rw [hpow]
      ring
    have hdvd1 : (q : ℤ) ∣ (4 : ℤ) ^ (p - 1) - 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
    have hfac : (4 : ℤ) ^ p - 4 = 4 * ((4 : ℤ) ^ (p - 1) - 1) := by
      conv_lhs => rw [show p = p - 1 + 1 by omega, pow_succ]
      ring
    rw [hfac]
    exact dvd_mul_of_dvd_right hdvd1 4
  have hqbig : q ∈ bigPrimeDivsFour (4 : ℤ) p := by
    rw [mem_bigPrimeDivsFour_iff hN]
    exact ⟨hqprime, hqgt, hq_not_dvd_ord, hq_dvd⟩
  -- `q ≡ 1 (mod p - 1)` (primitive divisor congruence), hence `≡ 1` modulo
  -- `ordFour p`, which is the discrete-log class at `k = 4`.
  have hq_mod : q ≡ 1 [MOD p - 1] := by
    have hdvd : p - 1 ∣ q - 1 := dvd_sub_one_of_orderOf_four_eq hqprime hn hqord
    exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr hdvd).symm
  have hq_mod_ord : q ≡ 1 [MOD ordFour p] := by
    have h2dvd : 2 ∣ p - 1 := by
      obtain ⟨m, hm⟩ := hpPrime.odd_of_ne_two hpne2
      exact ⟨m, by omega⟩
    have hord_dvd : ordFour p ∣ p - 1 :=
      (orderOf_four_dvd_half hpPrime hpne2).trans (Nat.div_dvd_of_dvd h2dvd)
    exact Nat.ModEq.of_dvd hord_dvd hq_mod
  have ha_mod : discLogFour (4 : ℤ) p ≡ 1 [MOD ordFour p] := by
    have h := discLogFour_four237 hp
    have h' : ((discLogFour (4 : ℤ) p : ℕ) : ZMod (ordFour p)) =
        ((1 : ℕ) : ZMod (ordFour p)) := by
      simpa using h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h'
  have hq_hit : q ∈ hitPrimeDivsFour (4 : ℤ) p := by
    rw [hitPrimeDivsFour, Finset.mem_filter]
    exact ⟨hqbig, hq_mod_ord.trans ha_mod.symm⟩
  exact Finset.card_pos.mpr ⟨q, hq_hit⟩

/-! ## 2. The main term diverges at `k = 4`

The prime reciprocal series diverges (Mathlib); after removing `p = 2` the sum
over the odd primes still diverges, and each odd prime contributes at least
`1/p` to `mainFour 4`. -/

/-- The partial sums of `1/p` over the primes diverge:
`Σ_{p prime ≤ n} 1/p → ∞`. -/
theorem tendsto_sum_range_filter_prime_one_div251 :
    Filter.Tendsto
      (fun n : ℕ => ∑ i ∈ (Finset.range n).filter (fun i => i.Prime), (1 : ℝ) / i)
      Filter.atTop Filter.atTop := by
  have hnonneg : ∀ i : ℕ,
      0 ≤ Set.indicator {p : ℕ | p.Prime} (fun i => (1 : ℝ) / i) i := by
    intro i
    rw [Set.indicator_apply]
    split
    · positivity
    · exact le_refl 0
  have hT := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg).mp
    not_summable_one_div_on_primes
  refine hT.congr' (Filter.Eventually.of_forall (fun n => ?_))
  have hsum : (∑ i ∈ Finset.range n,
      Set.indicator {p : ℕ | p.Prime} (fun i => (1 : ℝ) / i) i) =
      ∑ i ∈ Finset.range n, if i.Prime then (1 : ℝ) / i else 0 :=
    Finset.sum_congr rfl (fun i _ => by
      rw [Set.indicator_apply]
      by_cases h : i.Prime <;> simp [h])
  rw [hsum]
  exact (Finset.sum_filter (s := Finset.range n) (p := fun i => i.Prime)
    (f := fun i => (1 : ℝ) / i)).symm

/-- Splitting the prime reciprocal sum at `p = 2`:
`Σ_{p prime ≤ X+1} 1/p = 1/2 + Σ_{odd p ≤ X} 1/p` for `X ≥ 2`. -/
theorem sum_range_filter_prime_eq_half_add_sumInvPrimeFour251 {X : ℕ} (hX : 2 ≤ X) :
    ∑ i ∈ (Finset.range (X + 1)).filter (fun i => i.Prime), (1 : ℝ) / i =
      1 / 2 + sumInvPrimeFour (4 : ℤ) X := by
  have hodd : (Finset.range (X + 1)).filter (fun p => p.Prime ∧ 2 < p) =
      admLeFour (4 : ℤ) X := by
    ext p
    rw [Finset.mem_filter, Finset.mem_range, mem_admLeFour_four237]
    constructor
    · rintro ⟨hlt, hpr, hp2⟩
      exact ⟨by omega, hpr, hp2⟩
    · rintro ⟨hle, hpr, hp2⟩
      exact ⟨by omega, hpr, hp2⟩
  have hsplit : (Finset.range (X + 1)).filter (fun i => i.Prime) =
      insert 2 ((Finset.range (X + 1)).filter (fun p => p.Prime ∧ 2 < p)) := by
    ext p
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨hlt, hpr⟩
      rcases eq_or_ne p 2 with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, hpr, by have := hpr.two_le; omega⟩
    · rintro (rfl | ⟨hlt, hpr, -⟩)
      · exact ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hX), Nat.prime_two⟩
      · exact ⟨hlt, hpr⟩
  have h2not : 2 ∉ (Finset.range (X + 1)).filter (fun p => p.Prime ∧ 2 < p) := by
    simp
  rw [hsplit, Finset.sum_insert h2not, hodd]
  simp only [sumInvPrimeFour, one_div]
  norm_num

/-- **The reciprocal-prime sum over the odd primes diverges**:
`sumInvPrimeFour 4 → ∞`. -/
theorem tendsto_sumInvPrimeFour_four251 :
    Filter.Tendsto (sumInvPrimeFour (4 : ℤ)) Filter.atTop Filter.atTop := by
  have hcomp : Filter.Tendsto
      (fun X : ℕ => ∑ i ∈ (Finset.range (X + 1)).filter (fun i => i.Prime), (1 : ℝ) / i)
      Filter.atTop Filter.atTop :=
    tendsto_sum_range_filter_prime_one_div251.comp (Filter.tendsto_add_atTop_nat 1)
  have hsub : Filter.Tendsto
      (fun X : ℕ =>
        (∑ i ∈ (Finset.range (X + 1)).filter (fun i => i.Prime), (1 : ℝ) / i) - 1 / 2)
      Filter.atTop Filter.atTop := by
    have h := Filter.tendsto_atTop_add_const_right Filter.atTop (-(1 / 2)) hcomp
    simpa only [sub_eq_add_neg] using h
  exact hsub.congr' (by
    filter_upwards [Filter.eventually_ge_atTop 2] with X hX
    rw [sum_range_filter_prime_eq_half_add_sumInvPrimeFour251 hX]
    ring)

/-- **The main term diverges at `k = 4`**: `mainFour 4 → ∞`, unconditionally
(Bang hits give `ω_p ≥ 1`, and `Σ_{odd p ≤ X} 1/p` diverges). -/
theorem tendsto_mainFour_four251 :
    Filter.Tendsto (mainFour (4 : ℤ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun X => ?_) tendsto_sumInvPrimeFour_four251
  unfold sumInvPrimeFour mainFour
  apply Finset.sum_le_sum
  intro p hp
  have hpAdm : p ∈ admissibleFourPrimes (4 : ℤ) := (mem_admLeFour_iff.mp hp).2
  have hν : 0 < nuFour (4 : ℤ) p := nuFour_four_pos251 hpAdm
  have hω : 0 < omegaFour (4 : ℤ) p := lt_of_lt_of_le hν (nuFour_le_omegaFour251 4 p)
  exact le_trans (inv_le_invTotientFour hpAdm) (invTotientFour_le_mainTermFour hpAdm hω)

/-! ## 3. The single threshold and the reduction -/

/-- **The threshold left open at `k = 4`**: every admissible prime has
`m_p = ω_p/φ_p < 1`.  This is the exact per-prime statement to which
`SignedEquidPositive237 4` is reduced; it is strictly weaker than the
`∀`-good regime `m_p ≤ 1/2` of Phase 167/168, but not provable from the size
bounds in the tree (see the module docstring). -/
def SignedFourThreshold251 (p : ℕ) : Prop :=
  p ∈ admissibleFourPrimes (4 : ℤ) → mainTermFour (4 : ℤ) p < 1

/-- The `∀ᶠ` form of the threshold is exactly the `∃ P₀` form stated in
`research/wave9/WALL_SIGNED2.md` §2 idea 1. -/
theorem eventually_signedFourThreshold251_iff :
    (∀ᶠ p in Filter.atTop, SignedFourThreshold251 p) ↔
      ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p ∈ admissibleFourPrimes (4 : ℤ) →
        mainTermFour (4 : ℤ) p < 1 := by
  rw [Filter.eventually_atTop]
  rfl

/-- **Prefix bookkeeping for the threshold reduction**: assuming the threshold
from `P₀` on, the signed deficit `mainFour − nuSumFour` is bounded above by the
fixed prefix `mainFour 4 (P₀ − 1)`.

Indeed, every admissible `p ≥ P₀` contributes `m_p − ν_p ≤ 0`
(`ν_p ≥ 1 > m_p`), while for `p < P₀` we have `m_p − ν_p ≤ m_p` and the
`p < P₀` part of `admLeFour 4 X` sits inside `admLeFour 4 (P₀ − 1)`. -/
theorem mainFour_sub_nuSumFour_le_of_threshold251 {P₀ X : ℕ}
    (hP₀ : ∀ p : ℕ, P₀ ≤ p → SignedFourThreshold251 p) :
    mainFour (4 : ℤ) X - nuSumFour (4 : ℤ) X ≤ mainFour (4 : ℤ) (P₀ - 1) := by
  have hmain_sub : mainFour (4 : ℤ) X - nuSumFour (4 : ℤ) X =
      ∑ p ∈ admLeFour (4 : ℤ) X,
        (mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) := by
    unfold mainFour nuSumFour
    rw [Finset.sum_sub_distrib]
  have hsplit : ∑ p ∈ admLeFour (4 : ℤ) X,
        (mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) =
      ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => P₀ ≤ p),
          (mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) +
        ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => ¬ P₀ ≤ p),
          (mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hmain_sub, hsplit]
  -- The part from `P₀` on is nonpositive.
  have htail : ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => P₀ ≤ p),
      (mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro p hp
    obtain ⟨hpX, hpge⟩ := Finset.mem_filter.mp hp
    have hpAdm : p ∈ admissibleFourPrimes (4 : ℤ) := (mem_admLeFour_iff.mp hpX).2
    have hthr : mainTermFour (4 : ℤ) p < 1 := hP₀ p hpge hpAdm
    have hν : (1 : ℝ) ≤ (nuFour (4 : ℤ) p : ℝ) := by
      have h := nuFour_four_pos251 hpAdm
      exact_mod_cast h
    linarith
  -- The finite prefix is bounded by `mainFour 4 (P₀ - 1)`.
  have hhead : ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => ¬ P₀ ≤ p),
      (mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) ≤ mainFour (4 : ℤ) (P₀ - 1) := by
    have hsub : (admLeFour (4 : ℤ) X).filter (fun p => ¬ P₀ ≤ p) ⊆
        admLeFour (4 : ℤ) (P₀ - 1) := by
      intro p hp
      obtain ⟨hpX, hplt⟩ := Finset.mem_filter.mp hp
      rw [mem_admLeFour_iff] at hpX ⊢
      exact ⟨by omega, hpX.2⟩
    have hle : ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => ¬ P₀ ≤ p),
          (mainTermFour (4 : ℤ) p - (nuFour (4 : ℤ) p : ℝ)) ≤
        ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => ¬ P₀ ≤ p),
          mainTermFour (4 : ℤ) p := by
      apply Finset.sum_le_sum
      intro p _
      have hν : (0 : ℝ) ≤ (nuFour (4 : ℤ) p : ℝ) := by positivity
      linarith
    have hle2 : ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => ¬ P₀ ≤ p),
          mainTermFour (4 : ℤ) p ≤
        ∑ p ∈ admLeFour (4 : ℤ) (P₀ - 1), mainTermFour (4 : ℤ) p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => mainTermFour_nonneg)
    have hmain : mainFour (4 : ℤ) (P₀ - 1) =
        ∑ p ∈ admLeFour (4 : ℤ) (P₀ - 1), mainTermFour (4 : ℤ) p := rfl
    linarith
  linarith

/-- **The threshold gives the wall at `c = 1/2`**: with `P₀` from the
threshold, `mainFour 4 → ∞` (`tendsto_mainFour_four251`) gives
`mainFour 4 X ≥ 2 · mainFour 4 (P₀ − 1)` eventually, and
`mainFour_sub_nuSumFour_le_of_threshold251` gives
`mainFour 4 X − nuSumFour 4 X ≤ mainFour 4 (P₀ − 1)`; hence
`(1/2) · mainFour 4 X ≤ nuSumFour 4 X` eventually. -/
theorem weakSignedFour168_four_half_of_threshold251
    (h : ∀ᶠ p in Filter.atTop, SignedFourThreshold251 p) :
    WeakSignedEquidFour168 (4 : ℤ) (1 / 2) := by
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp h
  have hmain_ev : ∀ᶠ X : ℕ in Filter.atTop,
      2 * mainFour (4 : ℤ) (P₀ - 1) ≤ mainFour (4 : ℤ) X :=
    tendsto_mainFour_four251.eventually (Filter.eventually_ge_atTop _)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hmain_ev
  refine (weakSignedFour168_iff_sub237 (k := 4) (1 / 2)).mpr ⟨X₁, fun X hX => ?_⟩
  have h3 : 2 * mainFour (4 : ℤ) (P₀ - 1) ≤ mainFour (4 : ℤ) X := hX₁ X hX
  have h4 := mainFour_sub_nuSumFour_le_of_threshold251
    (P₀ := P₀) (X := X) (fun p hp => hP₀ p hp)
  linarith

/-- **Reduction of the first open signed instance to one threshold**:
if eventually `m_p = ω_p/φ_p < 1` for every admissible `p`, then
`SignedEquidPositive237 4` (the wall with some positive constant, here `1/2`). -/
theorem signedEquidPositive237_four_of_threshold251
    (h : ∀ᶠ p in Filter.atTop, SignedFourThreshold251 p) :
    SignedEquidPositive237 (4 : ℤ) :=
  signedEquidPositive237_of_weak (by norm_num)
    (weakSignedFour168_four_half_of_threshold251 h)

end ProofGen.Erdos479
