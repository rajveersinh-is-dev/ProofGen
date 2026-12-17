module

public import ProofGen.Erdos479.Phase258MainDivergesFourNeg
public import ProofGen.Erdos479.Phase257MainDivergesFourPos
public import ProofGen.Erdos479.Phase254MainDivergesNeg
public import ProofGen.Erdos479.Phase253APRecip
public import ProofGen.Erdos479.Phase219AbcReplace
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Data.Nat.Squarefree

/-!
# Erdős Problem 479: Phase 259 — base-4 main divergence at `-2^i` for `i ≡ 2 (mod 4)`

Implementation of rank-1 item **R2-4** of `research/wave16/WALL_ppow_R2.md` following the
plan `research/wave17/QUARTIC_ENGINE.md`:

* §1 `eight_dvd_of_two_mul_gcd_eq`: pure arithmetic (`t = 2 * gcd t n`, `4 ∣ n` ⟹ `8 ∣ t`).
* §2 quartic order engine: for a prime `p ≡ 1 (mod 16)` with `2 ^ (p / 4) = -1`, one has
  `8 ∣ ord_p(2)`; and `2 ^ (p / 4) ≠ 1` upgrades to `2 ^ (p / 4) = -1`.
* §3 the minimized named classical input `QuarticNonResidueTwoAPDiverges` at `a = 2`
  (a `Prop`, not an axiom), with modulus monotonicity and the squarefree form.
* §4 quartic admissibility: `p ≡ 1 (mod 16)`, `2 ^ (p / 4) ≠ 1`,
  `p ≡ 2 (mod oddPartN i)` and `i ≡ 2 (mod 4)` force `p ∈ admissibleFourPrimes (-2 ^ i)`.
* §5 reciprocal divergence at `k = -2 ^ i`, `i ≡ 2 (mod 4)`, from the named input.
* §6 headline `MainDivergesFour (-2 ^ i)`, conditional on the named input, via the
  Phase 257 consumer and the unconditional supply `PPowHyp219_neg_two_pow`.

Erdős 479 remains **OPEN**: `QuarticNonResidueTwoAPDiverges` is a named classical input
(quartic reciprocity for `2` plus Hecke nonvanishing on ray classes of `ℚ(i)`); no
unconditional statement is claimed for `i ≡ 2 (mod 4)`.

## Scope notes (deviations from the wave-17 plan, documented)

* The headline is stated at the **signed negative** power `-2 ^ i` (QUARTIC_ENGINE §2.5).
  The literal reading `(-2) ^ i` for `i ≡ 2 (mod 4)` is `2 ^ i` (`i` is even) and is
  already unconditional (`mainDivergesFour_two_pow`); it is recorded in §7 for clarity.
  The quartic residual is precisely the signed form `-2 ^ i`, not `(-2) ^ i`.
* `quarticAPAt_of_dvd` is proved in the direction that is actually true: *increasing*
  the modulus makes the prime filter smaller, so divergence descends from the larger
  modulus to a divisor of it. The plan's claimed direction (`QuarticAPAt M'` ⟹
  `QuarticAPAt M` for `M' ∣ M`) is false; §3 proves `¬ QuarticAPAt 4` (the filter is
  empty since `p % 16 = 1` forces `p` odd) and documents the gap. Consequently the
  squarefree form is only *implied by* the full form, not equivalent to it.
-/

@[expose] public section

open Filter
open Classical
open scoped Topology

namespace ProofGen.Erdos479

/-! ## 1. Pure arithmetic: `t = 2 * gcd t n` and `4 ∣ n` imply `8 ∣ t` -/

/-- Pure arithmetic: if `t = 2 * gcd t n` and `4 ∣ n` then `8 ∣ t`.

If `4 ∣ t` then `gcd t 4 = 4`, so `4 ∣ gcd t n` and `t = 2 * gcd t n` gives `8 ∣ t`.
Otherwise `t` is even, so `gcd t 4` is a positive divisor of `4` different from `4` and
`3`, hence equal to `2`; then `2 ∣ gcd t n`, giving `4 ∣ t`, a contradiction. -/
theorem eight_dvd_of_two_mul_gcd_eq {t n : ℕ} (hn : 4 ∣ n)
    (h : t = 2 * Nat.gcd t n) : 8 ∣ t := by
  have hg4 : Nat.gcd t 4 ∣ Nat.gcd t n :=
    Nat.dvd_gcd (Nat.gcd_dvd_left t 4) (dvd_trans (Nat.gcd_dvd_right t 4) hn)
  by_cases h4t : 4 ∣ t
  · have hg : Nat.gcd t 4 = 4 := Nat.gcd_eq_right h4t
    have h4g : 4 ∣ Nat.gcd t n := hg ▸ hg4
    obtain ⟨c, hc⟩ := h4g
    exact ⟨c, by rw [h, hc]; ring⟩
  · have ht2 : 2 ∣ t := by
      rw [h]
      exact dvd_mul_right 2 _
    have h2g : 2 ∣ Nat.gcd t 4 := Nat.dvd_gcd ht2 (by norm_num : 2 ∣ 4)
    have hgdiv4 : Nat.gcd t 4 ∣ 4 := Nat.gcd_dvd_right t 4
    have hge2 : 2 ≤ Nat.gcd t 4 :=
      Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hgdiv4 (by norm_num)) h2g
    have hle4 : Nat.gcd t 4 ≤ 4 := Nat.le_of_dvd (by norm_num) hgdiv4
    have hne4 : Nat.gcd t 4 ≠ 4 := fun heq => h4t (heq ▸ Nat.gcd_dvd_left t 4)
    have hne3 : Nat.gcd t 4 ≠ 3 := by
      intro h3
      have h34 : 3 ∣ 4 := h3 ▸ hgdiv4
      norm_num at h34
    have hg4val : Nat.gcd t 4 = 2 := by omega
    have h2g' : 2 ∣ Nat.gcd t n := hg4val ▸ hg4
    obtain ⟨c, hc⟩ := h2g'
    have h4t' : 4 ∣ t := by
      refine ⟨c, ?_⟩
      rw [h, hc]
      ring
    exact absurd h4t' h4t

/-! ## 2. Quartic order engine -/

/-- **Quartic engine.** For a prime `p ≡ 1 (mod 16)` on which `2 ^ (p/4) = -1`, the order
of `2` in `ZMod p` is divisible by `8` (so `2` is not a fourth power and `2 ^ (t/2) = -1`
with `t/2` divisible by `4`). -/
theorem eight_dvd_orderOf_two_of_pow_four_eq_neg_one {p : ℕ} (hp : p.Prime)
    (h16 : p % 16 = 1) (h : (2 : ZMod p) ^ (p / 4) = -1) :
    8 ∣ orderOf (2 : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at h16
    norm_num at h16
  have hp17 : 17 ≤ p := by
    have := hp.two_le
    omega
  have hp4 : p / 4 ≠ 0 := by omega
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  -- `ord(2^(p/4)) = ord(-1) = 2`
  have hnegord : orderOf ((2 : ZMod p) ^ (p / 4)) = 2 := by
    rw [h, orderOf_neg_one, ite_eq_right hrc]
  -- `ord(2) / gcd(ord 2)(p/4) = 2`, hence `ord 2 = 2 * gcd(ord 2)(p/4)`
  have hpow := orderOf_pow' (x := (2 : ZMod p)) (n := p / 4) hp4
  rw [hpow] at hnegord
  have hmult : (orderOf (2 : ZMod p) /
      Nat.gcd (orderOf (2 : ZMod p)) (p / 4)) *
      Nat.gcd (orderOf (2 : ZMod p)) (p / 4) = orderOf (2 : ZMod p) :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  rw [hnegord] at hmult
  have hteq : orderOf (2 : ZMod p) =
      2 * Nat.gcd (orderOf (2 : ZMod p)) (p / 4) := hmult.symm
  -- `4 ∣ p / 4` because `p = 16 * (p / 16) + 1`
  have h4 : 4 ∣ p / 4 := by
    have hp16 : p = 16 * (p / 16) + 1 := by omega
    exact ⟨p / 16, by omega⟩
  exact eight_dvd_of_two_mul_gcd_eq h4 hteq

/-- **The `≠ 1` form used by the density filter.** For a prime `p ≡ 1 (mod 16)`, if
`2 ^ (p/4) ≠ 1` then `2 ^ (p/4) = -1` (the square is `2 ^ (p/2) = 1` by Euler's criterion,
since `2` is a square mod `p` for `p ≡ 1 (mod 8)`). -/
theorem pow_four_eq_neg_one_of_ne_one {p : ℕ} (hp : p.Prime) (h16 : p % 16 = 1)
    (h : (2 : ZMod p) ^ (p / 4) ≠ 1) : (2 : ZMod p) ^ (p / 4) = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at h16
    norm_num at h16
  have hp8 : p % 8 = 1 := by omega
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have h2p := hp.two_le
    omega
  have hsq : IsSquare (2 : ZMod p) :=
    (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hp8)
  have hhalf : (2 : ZMod p) ^ (p / 2) = 1 :=
    (ZMod.euler_criterion p h2ne0).mp hsq
  have hsq2 : ((2 : ZMod p) ^ (p / 4)) ^ 2 = 1 := by
    rw [← pow_mul, show p / 4 * 2 = p / 2 by omega, hhalf]
  rcases sq_eq_one_iff.mp hsq2 with h1 | h1
  · exact absurd h1 h
  · exact h1

/-! ## 3. The minimized named input at `a = 2` -/

/-- Quartic density at one odd modulus `M`, residue `a = 2`: among primes
`p ≡ 1 (mod 16)` at which `2` is not a fourth power and `p ≡ 2 (mod M)`, the
reciprocal sum `∑ 1/p` diverges. -/
def QuarticAPAt (M : ℕ) : Prop :=
  Filter.Tendsto (fun X : ℕ => ∑ p ∈ (Finset.range (X + 1)).filter
      (fun p => p.Prime ∧ p % 16 = 1 ∧ p % M = 2 % M ∧
        (2 : ZMod p) ^ (p / 4) ≠ 1), (1 : ℝ) / p) Filter.atTop Filter.atTop

/-- **Named classical input** (open, a `Prop`, not an axiom): for every odd `M`, primes
`p ≡ 1 (mod 16)` at which `2` is not a fourth power and `p ≡ 2 (mod M)` have divergent
reciprocal sum. -/
def QuarticNonResidueTwoAPDiverges : Prop :=
  ∀ M : ℕ, Odd M → QuarticAPAt M

/-- The squarefree-modulus form of the named input (a priori weaker as a hypothesis). -/
def QuarticNonResidueTwoSqfreeAPDiverges : Prop :=
  ∀ M : ℕ, Odd M → Squarefree M → QuarticAPAt M

/-- Modulus monotonicity, in the true direction: for `M' ∣ M` the prime filter at `M` is
a sub-finset of the one at `M'` (a congruence mod `M` implies one mod any divisor), so
divergence at the **larger** modulus transfers to the divisor `M'`. -/
theorem quarticAPAt_of_dvd {M M' : ℕ} (h : M' ∣ M) (hQ : QuarticAPAt M) :
    QuarticAPAt M' := by
  unfold QuarticAPAt at hQ ⊢
  refine tendsto_atTop_mono (fun X => ?_) hQ
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_, hp.2.2.2.2⟩
  calc p % M' = p % M % M' := (Nat.mod_mod_of_dvd p h).symm
    _ = 2 % M % M' := by rw [hp.2.2.2.1]
    _ = 2 % M' := Nat.mod_mod_of_dvd 2 h

/-- The full named input implies its squarefree form.  (The converse is *not* available:
increasing the modulus shrinks the prime set, so divergence at the radical of `M` does
not give divergence at `M`; see `not_quarticAPAt_four`.) -/
theorem quarticNonResidueTwoSqfreeAPDiverges_of_all
    (h : QuarticNonResidueTwoAPDiverges) : QuarticNonResidueTwoSqfreeAPDiverges :=
  fun M hM _ => h M hM

/-- NO-GO boundary: `QuarticAPAt 4` is false.  A prime `p ≡ 1 (mod 16)` is odd, so
`p % 4 = 1 ≠ 2 = 2 % 4`: the filter is empty and the partial sums are identically `0`,
which does not tend to `atTop`.  This is exactly why the wave-17 plan's claimed
`M' ∣ M ⟹ QuarticAPAt M' ⟹ QuarticAPAt M` cannot hold. -/
theorem not_quarticAPAt_four : ¬ QuarticAPAt 4 := by
  intro h
  unfold QuarticAPAt at h
  have h0 : ∀ X : ℕ, (∑ p ∈ (Finset.range (X + 1)).filter
      (fun p => p.Prime ∧ p % 16 = 1 ∧ p % 4 = 2 % 4 ∧
        (2 : ZMod p) ^ (p / 4) ≠ 1), (1 : ℝ) / p) = 0 := by
    intro X
    refine Finset.sum_eq_zero ?_
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨-, hpp, h16, h4, -⟩ := hp
    omega
  have h1 : ∀ᶠ X : ℕ in atTop, (1 : ℝ) ≤ 0 := by
    have hge := h.eventually (eventually_ge_atTop (1 : ℝ))
    filter_upwards [hge] with X hX
    rwa [h0 X] at hX
  obtain ⟨N, hN⟩ := eventually_atTop.mp h1
  have := hN N le_rfl
  norm_num at this

/-! ## 4. Quartic admissibility: `p ≡ 1 (mod 16)`, `2^(p/4) ≠ 1`,
`p ≡ 2 (mod oddPartN i)`, `i ≡ 2 (mod 4)` -/

/-- **Admissibility at `k = -2^i`, `i ≡ 2 (mod 4)`.**

Let `t = ord_p(2)`.  From `p ≡ 1 (mod 16)` and `2^(p/4) = -1` (§2) we get `8 ∣ t`, so
`t = 8u`, `t/2 = 4u` and `2^(t/2) = -1`.  Writing `i = 4i' + 2`, the congruence
`p ≡ 2 (mod oddPartN i)` kills every odd prime of `gcd u (2i'+1)`, hence
`gcd t (2i) = 4`.  In `ZMod p`, `-2^i = 2^(i + t/2)`; the gcd `gcd t (i + t/2)` is even,
divides `4` and is not divisible by `4` (as `i + t/2 ≡ 2 (mod 4)`), hence equals `2`, and
`orderOf_pow'` gives `ord_p(-2^i) = t/2 = ord_p(4)`. -/
theorem admissibleFourPrimes_neg_two_pow_of_two_mod_four_of_modEq {i p : ℕ}
    (hi : i % 4 = 2) (hp : p.Prime) (h16 : p % 16 = 1)
    (h4 : (2 : ZMod p) ^ (p / 4) ≠ 1)
    (hpi : p % oddPartN i = 2 % oddPartN i) :
    p ∈ admissibleFourPrimes (-((2 : ℤ) ^ i)) := by
  have hp17 : 17 ≤ p := by
    have := hp.two_le
    omega
  have hp2 : 2 < p := by omega
  have hi0 : i ≠ 0 := by omega
  refine ⟨hp, hp2, ?_, ?_⟩
  · -- `p ∤ -2^i`
    rintro ⟨c, hc⟩
    have hZ : (p : ℤ) ∣ (2 : ℤ) ^ i := dvd_neg.mp ⟨c, hc⟩
    have hnat : p ∣ 2 ^ i := by
      have hZ' : (p : ℤ) ∣ ((2 ^ i : ℕ) : ℤ) := by
        push_cast
        exact hZ
      exact Int.natCast_dvd_natCast.mp hZ'
    have h2dvd : p ∣ 2 := hp.dvd_of_dvd_pow hnat
    have hle := Nat.le_of_dvd (by norm_num) h2dvd
    omega
  · haveI : Fact p.Prime := ⟨hp⟩
    have hp2' : p ≠ 2 := by omega
    have h2ne0 : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have horddvd : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
    have hneg : (2 : ZMod p) ^ (p / 4) = -1 :=
      pow_four_eq_neg_one_of_ne_one hp h16 h4
    have h8t : 8 ∣ orderOf (2 : ZMod p) :=
      eight_dvd_orderOf_two_of_pow_four_eq_neg_one hp h16 hneg
    have h2t : 2 ∣ orderOf (2 : ZMod p) := dvd_trans (by norm_num : 2 ∣ 8) h8t
    have hte : Even (orderOf (2 : ZMod p)) := even_iff_two_dvd.mpr h2t
    have hnegHalf : (2 : ZMod p) ^ (orderOf (2 : ZMod p) / 2) = -1 :=
      two_pow_half_orderOf_eq_neg_one hp hp2' hte
    obtain ⟨u, hu⟩ := h8t
    have ht2u : orderOf (2 : ZMod p) / 2 = 4 * u := by
      rw [hu]
      omega
    obtain ⟨i', hi'⟩ : ∃ i', i = 4 * i' + 2 := ⟨i / 4, by omega⟩
    have hoddv : Odd (2 * i' + 1) := ⟨i', by ring⟩
    -- Odd part of `gcd u (2i'+1)`: killed by `p ≡ 2 (mod oddPartN i)`.
    have hguv : Nat.gcd u (2 * i' + 1) = 1 := by
      by_contra hne
      obtain ⟨ℓ, hℓ, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
      have hℓu : ℓ ∣ u := dvd_trans hℓdvd (Nat.gcd_dvd_left _ _)
      have hℓv : ℓ ∣ 2 * i' + 1 := dvd_trans hℓdvd (Nat.gcd_dvd_right _ _)
      have hℓ2 : ℓ ≠ 2 := by
        rintro rfl
        obtain ⟨c, hc⟩ := hℓv
        omega
      have hℓi : ℓ ∣ i := by
        have hmul : ℓ ∣ 2 * (2 * i' + 1) := dvd_mul_of_dvd_right hℓv 2
        have heq : 2 * (2 * i' + 1) = 4 * i' + 2 := by ring
        rw [hi']
        rwa [heq] at hmul
      have hℓm : ℓ ∣ oddPartN i := dvd_oddPartN_of_dvd hℓ hℓ2 hℓi
      have hℓt : ℓ ∣ orderOf (2 : ZMod p) := by
        rw [hu]
        exact dvd_mul_of_dvd_right hℓu 8
      exact not_dvd_sub_one_of_modEq_two (i := oddPartN i) (x := p) (ℓ := ℓ)
        hpi hℓ hℓ2 hℓm (dvd_trans hℓt horddvd)
    -- Remove the factor `2` in front of `u`.
    have hgu2v : Nat.gcd (2 * u) (2 * i' + 1) = 1 := by
      refine Nat.dvd_antisymm ?_ ?_
      · have hgv : Nat.gcd (2 * u) (2 * i' + 1) ∣ 2 * i' + 1 :=
          Nat.gcd_dvd_right _ _
        have hgodd : Odd (Nat.gcd (2 * u) (2 * i' + 1)) := Odd.of_dvd_nat hoddv hgv
        have hcop : Nat.Coprime (Nat.gcd (2 * u) (2 * i' + 1)) 2 :=
          hgodd.coprime_two_right
        have hgu : Nat.gcd (2 * u) (2 * i' + 1) ∣ u :=
          hcop.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _)
        have hgg : Nat.gcd (2 * u) (2 * i' + 1) ∣ Nat.gcd u (2 * i' + 1) :=
          Nat.dvd_gcd hgu hgv
        rwa [hguv] at hgg
      · exact one_dvd _
    -- `gcd t (2i) = 4`
    have hgt2i : Nat.gcd (orderOf (2 : ZMod p)) (2 * i) = 4 := by
      have ht_eq : orderOf (2 : ZMod p) = 4 * (2 * u) := by rw [hu]; ring
      have h2i_eq : 2 * i = 4 * (2 * i' + 1) := by rw [hi']; ring
      rw [ht_eq, h2i_eq, Nat.gcd_mul_left, hgu2v, mul_one]
    -- Two-part: `gcd t (i + t/2)` is even, divides `4`, and is not divisible by `4`.
    have h2g : 2 ∣ Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) := by
      refine Nat.dvd_gcd h2t ?_
      have hie : i + orderOf (2 : ZMod p) / 2 = 2 * (2 * i' + 1 + 2 * u) := by
        rw [hi', ht2u]
        ring
      rw [hie]
      exact dvd_mul_right 2 _
    have h4g : ¬ 4 ∣ Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) := by
      intro h4gd
      have h4e : 4 ∣ i + orderOf (2 : ZMod p) / 2 := dvd_trans h4gd (Nat.gcd_dvd_right _ _)
      have hmod : (i + orderOf (2 : ZMod p) / 2) % 4 = 2 := by
        rw [hi', ht2u]
        omega
      have h0 : (i + orderOf (2 : ZMod p) / 2) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4e
      omega
    have hg4 : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣ 4 := by
      have hgt : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
          orderOf (2 : ZMod p) := Nat.gcd_dvd_left _ _
      have hges : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
          i + orderOf (2 : ZMod p) / 2 := Nat.gcd_dvd_right _ _
      have hg2e : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
          2 * (i + orderOf (2 : ZMod p) / 2) := dvd_mul_of_dvd_right hges 2
      have hsub := Nat.dvd_sub hg2e hgt
      have h2i : 2 * (i + orderOf (2 : ZMod p) / 2) - orderOf (2 : ZMod p) = 2 * i := by
        rw [hu]
        omega
      have hg2i : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣ 2 * i := by
        rwa [h2i] at hsub
      have hgg : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ∣
          Nat.gcd (orderOf (2 : ZMod p)) (2 * i) := Nat.dvd_gcd hgt hg2i
      rwa [hgt2i] at hgg
    have hgcd : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) = 2 := by
      have hle4 : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ≤ 4 :=
        Nat.le_of_dvd (by norm_num) hg4
      have hge2 : 2 ≤ Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) :=
        Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hg4 (by norm_num)) h2g
      have hne4 : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ≠ 4 :=
        fun heq => h4g (by rw [heq])
      have hne3 : Nat.gcd (orderOf (2 : ZMod p)) (i + orderOf (2 : ZMod p) / 2) ≠ 3 := by
        intro h3
        have h34 : 3 ∣ 4 := h3 ▸ hg4
        norm_num at h34
      omega
    -- Cast `-2^i` as `2^(i + t/2)` and compare orders.
    have hcast : ((-((2 : ℤ) ^ i) : ℤ) : ZMod p) =
        (2 : ZMod p) ^ (i + orderOf (2 : ZMod p) / 2) := by
      push_cast
      rw [show -((2 : ZMod p) ^ i) = (-1) * (2 : ZMod p) ^ i by ring, ← hnegHalf, ← pow_add]
      congr 1
      omega
    have h4ord : orderOf (4 : ZMod p) = orderOf (2 : ZMod p) / 2 := by
      have h4eq : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by ring
      rw [h4eq, orderOf_pow' (x := (2 : ZMod p)) (n := 2) (by norm_num)]
      rw [Nat.gcd_eq_right h2t]
    rw [hcast, orderOf_pow' (x := (2 : ZMod p))
      (by omega : i + orderOf (2 : ZMod p) / 2 ≠ 0), hgcd, h4ord]

/-! ## 5. Reciprocal divergence at `k = -2 ^ i`, `i ≡ 2 (mod 4)` -/

/-- **Admissible-set reciprocal divergence at `k = -2^i`, `i ≡ 2 (mod 4)`**, from the
named quartic input at `M = oddPartN i`: the quartic filter is a subset of the
admissible primes by §4, and all summands `1/p` are nonnegative. -/
theorem admRecipDivergesFour_neg_two_pow_of_two_mod_four {i : ℕ} (hi : i % 4 = 2)
    (hQ : QuarticNonResidueTwoAPDiverges) :
    AdmRecipDivergesFour (-((2 : ℤ) ^ i)) := by
  have hi0 : i ≠ 0 := by omega
  unfold AdmRecipDivergesFour
  refine tendsto_sum_filter_of_subset
    (T := {p : ℕ | p.Prime ∧ p % 16 = 1 ∧ p % oddPartN i = 2 % oddPartN i ∧
      (2 : ZMod p) ^ (p / 4) ≠ 1}) ?_ ?_
  · simpa [QuarticAPAt] using hQ (oddPartN i) (odd_oddPartN hi0)
  · intro p hp
    exact admissibleFourPrimes_neg_two_pow_of_two_mod_four_of_modEq hi
      hp.1 hp.2.1 hp.2.2.2 hp.2.2.1

/-! ## 6. Headline: `MainDivergesFour (-2 ^ i)` for `i ≡ 2 (mod 4)` -/

/-- **Main-term divergence at the signed power `k = -2^i`, `i ≡ 2 (mod 4)`**,
conditional on the named quartic input: the Phase 257 consumer applied to the
unconditional supply `PPowHyp219_neg_two_pow` and the density of §5. -/
theorem mainDivergesFour_neg_two_pow_of_two_mod_four {i : ℕ} (hi : i % 4 = 2)
    (hQ : QuarticNonResidueTwoAPDiverges) :
    MainDivergesFour (-((2 : ℤ) ^ i)) :=
  mainDivergesFour_of_ppowHyp_admRecip257 (PPowHyp219_neg_two_pow (i := i))
    (admRecipDivergesFour_neg_two_pow_of_two_mod_four hi hQ)

/-! ## 7. Remark: the literal form `(-2) ^ i` is unconditional -/

/-- For `i ≡ 2 (mod 4)` the literal power `(-2) ^ i` equals `2 ^ i` (`i` is even), so its
main-term divergence is Phase 257's unconditional `mainDivergesFour_two_pow`.  This is
**not** the quartic residual: the residual is the signed form `-2 ^ i` of §6, which is
not implied by this. -/
theorem mainDivergesFour_literal_neg_two_pow_of_two_mod_four {i : ℕ} (hi : i % 4 = 2) :
    MainDivergesFour ((-2 : ℤ) ^ i) := by
  have h2 : (-2 : ℤ) ^ i = (2 : ℤ) ^ i := by
    obtain ⟨j, hj⟩ : ∃ j, i = 2 * j := ⟨i / 2, by omega⟩
    rw [hj, pow_mul, pow_mul]
    norm_num
  rw [h2]
  exact mainDivergesFour_two_pow (by omega)

end ProofGen.Erdos479
