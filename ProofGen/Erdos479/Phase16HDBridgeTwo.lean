module

public import ProofGen.Erdos479.Phase16OddInfinitude
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Erdős Problem 479: Phase 16 — Base-2 Averaged Bridge (HD′½, odd track)

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module is the base-2 analogue of Phase15HDBridge:
exists_discreteLog_two_of_orderOf_dvd, concrete HD′ definitions for base 2,
the orthogonality bound, and hdPrimeHalfTwo_reciprocalTwoPrimeSupply:
HDPrimeHalfTwo k implies ReciprocalTwoPrimeSupply k, hence (A k).Infinite.
HDPrimeHalfTwo remains an open analytic hypothesis.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- Auxiliary: 2 is nonzero modulo an odd prime. -/
private lemma phase16_two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro hz
  have hh := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)

/-- Auxiliary: the order of 2 modulo an odd prime is positive. -/
private lemma phase16_orderOf_two_pos {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    0 < orderOf (2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  exact Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one
    (phase16_two_ne_zero_zmod hp hp2)) (Nat.sub_pos_of_lt hp.one_lt)

/-- Subgroup characterization: if `¬ (r : ℤ) ∣ k` and `orderOf (k : ZMod r) ∣ orderOf (2 : ZMod r)`,
then there exists a unique `a < orderOf (2 : ZMod r)` with `(2 : ZMod r)^a = (k : ZMod r)`. -/
theorem exists_discreteLog_two_of_orderOf_dvd {k : ℤ} {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hrk : ¬ (r : ℤ) ∣ k) (hord : orderOf (k : ZMod r) ∣ orderOf (2 : ZMod r)) :
    ∃ a : ℕ, a < orderOf (2 : ZMod r) ∧ (2 : ZMod r) ^ a = (k : ZMod r) := by
  have : Fact r.Prime := ⟨hr⟩
  have h4ne0 : (2 : ZMod r) ≠ 0 := phase16_two_ne_zero_zmod hr hr2
  have hkne0 : (k : ZMod r) ≠ 0 := fun hz =>
    hrk ((ZMod.intCast_zmod_eq_zero_iff_dvd k r).1 hz)
  set d := orderOf (2 : ZMod r) with hd_def
  have hd_pos : 0 < d := phase16_orderOf_two_pos hr hr2
  have hk_pow_d : (k : ZMod r) ^ d = 1 := by
    obtain ⟨t, ht⟩ := hord
    rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
  by_cases hd1 : d = 1
  · refine ⟨0, hd1 ▸ Nat.zero_lt_one, ?_⟩
    rw [pow_zero]
    rw [hd1, pow_one] at hk_pow_d
    exact hk_pow_d.symm
  let u2 : (ZMod r)ˣ := Units.mk0 (2 : ZMod r) h4ne0
  let uk : (ZMod r)ˣ := Units.mk0 (k : ZMod r) hkne0
  have hu2_ord : orderOf u2 = d := by rw [hd_def, ← orderOf_units]; rfl
  have huk_d : uk ^ d = 1 := by ext; simpa [uk] using hk_pow_d
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
  have hg_pos : 0 < orderOf g := orderOf_pos g
  have hmem_nat : ∀ y : (ZMod r)ˣ, ∃ t : ℕ, g ^ t = y := by
    intro y
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
    refine ⟨Int.toNat (z % orderOf g), ?_⟩
    have hposZ : (0 : ℤ) < orderOf g := Int.natCast_pos.mpr hg_pos
    have hmod : g ^ (z % orderOf g) = g ^ z := by
      have hdiv : g ^ ((orderOf g : ℤ) * (z / orderOf g) + z % orderOf g) = g ^ z := by
        rw [Int.mul_ediv_add_emod]
      rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul] at hdiv
      exact hdiv
    have hnonneg : 0 ≤ z % orderOf g := Int.emod_nonneg z hposZ.ne'
    rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, hmod, hz]
  obtain ⟨u, hu⟩ := hmem_nat u2
  obtain ⟨v, hv⟩ := hmem_nat uk
  have hd_dvd_g : d ∣ orderOf g := by
    rw [← hu2_ord, ← hu]
    exact orderOf_pow_dvd (n := u)
  let m := orderOf g / d
  have hmd : m * d = orderOf g := Nat.div_mul_cancel hd_dvd_g
  have hu_pos : u ≠ 0 := by
    rintro rfl
    have : u2 = 1 := by simpa using hu.symm
    have hd_eq1 : d = 1 := by rw [← hu2_ord, this, orderOf_one]
    exact hd1 hd_eq1
  have hm_eq_gcd : Nat.gcd (orderOf g) u = m := by
    have hord_u : d = orderOf g / Nat.gcd (orderOf g) u := by
      rw [← hu2_ord, ← hu]
      exact orderOf_pow' g hu_pos
    have hg_dvd : Nat.gcd (orderOf g) u ∣ orderOf g := Nat.gcd_dvd_left _ _
    have hmul : Nat.gcd (orderOf g) u * d = orderOf g := by
      rw [hord_u]; exact Nat.mul_div_cancel' hg_dvd
    exact (Nat.div_eq_of_eq_mul_left hd_pos hmul.symm).symm
  have hm_dvd_u : m ∣ u := hm_eq_gcd ▸ Nat.gcd_dvd_right (orderOf g) u
  have hm_dvd_v : m ∣ v := by
    have hg_dvd_vd : orderOf g ∣ v * d := by
      rw [orderOf_dvd_iff_pow_eq_one, pow_mul, hv]
      exact huk_d
    rw [← hmd] at hg_dvd_vd
    exact (Nat.mul_dvd_mul_iff_right hd_pos).mp hg_dvd_vd
  obtain ⟨u', hu'⟩ := hm_dvd_u
  obtain ⟨v', hv'⟩ := hm_dvd_v
  have hcop_du' : Nat.Coprime d u' := by
    have hg1 : m * Nat.gcd d u' = m * 1 := by
      calc m * Nat.gcd d u' = Nat.gcd (m * d) (m * u') := (Nat.gcd_mul_left m d u').symm
        _ = Nat.gcd (orderOf g) u := by rw [hmd, ← hu']
        _ = m * 1 := by rw [hm_eq_gcd, mul_one]
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hg_pos hd_dvd_g) hd_pos
    exact Nat.mul_left_cancel hm_pos hg1
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hu'_inv : (u' : ZMod d) * (u' : ZMod d)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime u' d).mpr hcop_du'.symm)
  let a := ((u' : ZMod d)⁻¹ * (v' : ZMod d)).val
  have ha_lt : a < d := ZMod.val_lt _
  have ha_mod : (u' * a) % d = v' % d := by
    have hz : ((u' * a : ℕ) : ZMod d) = ((v' : ℕ) : ZMod d) := by
      push_cast
      dsimp [a]
      rw [ZMod.natCast_zmod_val, ← mul_assoc, hu'_inv, one_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ d).1 hz
  have hbmod : d ∣ Int.natAbs ((u' * a : ℤ) - v') := by
    change u' * a ≡ v' [MOD d] at ha_mod
    rw [← Int.natCast_modEq_iff] at ha_mod
    have hsub : (d : ℤ) ∣ (u' * a : ℤ) - v' := Int.modEq_iff_dvd.mp ha_mod.symm
    exact Int.natCast_dvd.mp (by simpa using hsub.trans Int.dvd_natAbs_self)
  have hpow_g : g ^ (u * a) = g ^ v := by
    have hdiff : ((u * a : ℤ) - v : ℤ) = (m : ℤ) * ((u' * a : ℤ) - v') := by
      rw [hu', hv']; push_cast; ring
    have hdvd_g : (orderOf g : ℤ) ∣ (u * a : ℤ) - v := by
      have h1 : ((m * d : ℕ) : ℤ) ∣ (m : ℤ) * ((u' * a : ℤ) - v') := by
        push_cast
        refine mul_dvd_mul_left (m : ℤ) ?_
        have h2 : (d : ℤ) ∣ (Int.natAbs ((u' * a : ℤ) - v') : ℤ) :=
          Int.natCast_dvd_natCast.mpr hbmod
        exact h2.trans (Int.natAbs_dvd.mpr (dvd_refl _))
      rwa [hmd, ← hdiff] at h1
    have hmodeq : u * a ≡ v [MOD orderOf g] :=
      Int.natCast_modEq_iff.mp (Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdvd_g))
    have h1 : (g : (ZMod r)ˣ) ^ (u * a) = g ^ ((u * a) % orderOf g) := by
      conv_lhs =>
        rw [← Nat.div_add_mod (u * a) (orderOf g), pow_add, pow_mul,
          pow_orderOf_eq_one, one_pow, one_mul]
    have h2 : (g : (ZMod r)ˣ) ^ v = g ^ (v % orderOf g) := by
      conv_lhs =>
        rw [← Nat.div_add_mod v (orderOf g), pow_add, pow_mul,
          pow_orderOf_eq_one, one_pow, one_mul]
    rw [h1, h2, hmodeq]
  refine ⟨a, ha_lt, ?_⟩
  have hu_eq : u2 ^ a = uk := by rw [← hu, ← pow_mul, hpow_g, hv]
  exact congrArg (fun x : (ZMod r)ˣ => (x : ZMod r)) hu_eq

open Classical

/-- Boolean test for admissibility (avoids decidability friction in filters). -/
noncomputable def admTwoBool (k : ℤ) (p : ℕ) : Bool :=
  decide (p.Prime ∧ 2 < p ∧ ¬ (p : ℤ) ∣ k ∧
    orderOf (k : ZMod p) = orderOf (2 : ZMod p))

/-- Admissible primes up to `X`. -/
noncomputable def admLeTwo (k : ℤ) (X : ℕ) : Finset ℕ :=
  (Finset.Icc 0 X).filter fun p => admTwoBool k p = true

/-- The order of `4` modulo `p`. -/
noncomputable def ordTwo (p : ℕ) : ℕ := orderOf (2 : ZMod p)

/-- A chosen discrete logarithm of `k` base `4` modulo `p` (junk value `0` outside
the existence case; all lemmas are stated under admissibility). -/
noncomputable def discLogTwo (k : ℤ) (p : ℕ) : ℕ :=
  if h : ∃ a : ℕ, a < ordTwo p ∧ (2 : ZMod p) ^ a = (k : ZMod p)
  then Classical.choose h else 0

/-- Large prime divisors of `4 ^ p - k` not dividing the order modulus. -/
noncomputable def bigPrimeDivsTwo (k : ℤ) (p : ℕ) : Finset ℕ :=
  (((2 : ℤ) ^ p - k).natAbs.primeFactors).filter fun q => p < q ∧ ¬ q ∣ ordTwo p

/-- The reduced large-prime-divisor count `ω(p)`. -/
noncomputable def omegaTwo (k : ℤ) (p : ℕ) : ℕ := (bigPrimeDivsTwo k p).card

/-- Prime divisors in the supply class `a_p (mod d_p)`. -/
noncomputable def hitPrimeDivsTwo (k : ℤ) (p : ℕ) : Finset ℕ :=
  (bigPrimeDivsTwo k p).filter fun q => q ≡ discLogTwo k p [MOD ordTwo p]

/-- The hit count `ν(p)`. -/
noncomputable def nuTwo (k : ℤ) (p : ℕ) : ℕ := (hitPrimeDivsTwo k p).card

/-- Character sum `T_p(χ)` over the reduced large prime divisors. -/
noncomputable def charSumTwo (k : ℤ) (p : ℕ)
    (χ : DirichletCharacter ℂ (ordTwo p)) : ℂ :=
  ∑ q ∈ bigPrimeDivsTwo k p, χ (q : ZMod (ordTwo p))

/-- Main term `ω(p) / φ(d_p)`. -/
noncomputable def mainTermTwo (k : ℤ) (p : ℕ) : ℝ :=
  (omegaTwo k p : ℝ) / (Nat.totient (ordTwo p) : ℝ)

/-- Error term `(1 / φ(d_p)) ∑_{χ ≠ 1} ‖T_p(χ)‖`. -/
noncomputable def errTwo (k : ℤ) (p : ℕ) : ℝ :=
  (Nat.totient (ordTwo p) : ℝ)⁻¹ *
    ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
      ‖charSumTwo k p χ‖

/-- Summed main term up to `X`. -/
noncomputable def mainTwo (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeTwo k X, mainTermTwo k p

/-- Summed error term up to `X`. -/
noncomputable def errSumTwo (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeTwo k X, errTwo k p

/-- Summed hit count up to `X`, as a real number. -/
noncomputable def nuSumTwo (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeTwo k X, (nuTwo k p : ℝ)

/-- The per-prime character bound (orthogonality step), isolated as a hypothesis. -/
def HDPerPrimeBoundTwo (k : ℤ) : Prop :=
  ∀ p ∈ admissibleTwoPrimes k,
    mainTermTwo k p - errTwo k p ≤ (nuTwo k p : ℝ)

/-- **HD′½**: divergence of the main term and eventual error at most half the main
term. Assumed, not proved, for `k ∈ K_remaining`. -/
def HDPrimeHalfTwo (k : ℤ) : Prop :=
  Filter.Tendsto (mainTwo k) Filter.atTop Filter.atTop ∧
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → errSumTwo k X ≤ (1 / 2) * mainTwo k X

theorem mem_admLeTwo_iff {k : ℤ} {X p : ℕ} :
    p ∈ admLeTwo k X ↔ p ≤ X ∧ p ∈ admissibleTwoPrimes k := by
  simp [admLeTwo, admTwoBool, admissibleTwoPrimes]

theorem admLeTwo_mono {k : ℤ} {X Y : ℕ} (hXY : X ≤ Y) :
    admLeTwo k X ⊆ admLeTwo k Y := by
  intro p hp
  rw [mem_admLeTwo_iff] at hp ⊢
  exact ⟨hp.1.trans hXY, hp.2⟩

theorem discLogTwo_spec {k : ℤ} {p : ℕ} (hp : p ∈ admissibleTwoPrimes k) :
    discLogTwo k p < ordTwo p ∧ (2 : ZMod p) ^ discLogTwo k p = (k : ZMod p) := by
  obtain ⟨hpPrime, hp2gt, hpk, hord⟩ := hp
  have hp_ne2 : p ≠ 2 := by omega
  have horddvd : orderOf (k : ZMod p) ∣ orderOf (2 : ZMod p) := by
    rw [hord]
  have hex : ∃ a : ℕ, a < ordTwo p ∧ (2 : ZMod p) ^ a = (k : ZMod p) :=
    exists_discreteLog_two_of_orderOf_dvd hpPrime hp_ne2 hpk horddvd
  unfold discLogTwo
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem ordTwo_pos_of_mem_admFour {k : ℤ} {p : ℕ} (hp : p ∈ admissibleTwoPrimes k) :
    0 < ordTwo p := by
  obtain ⟨hpPrime, hp2gt, -, -⟩ := hp
  have : Fact p.Prime := ⟨hpPrime⟩
  have hp_ne2 : p ≠ 2 := by omega
  have h2ne0 : (2 : ZMod p) ≠ 0 := phase16_two_ne_zero_zmod hpPrime hp_ne2
  exact Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one h2ne0)
    (Nat.sub_pos_of_lt hpPrime.one_lt)

theorem discLogTwo_coprime {k : ℤ} {p : ℕ} (hp : p ∈ admissibleTwoPrimes k) :
    Nat.Coprime (discLogTwo k p) (ordTwo p) := by
  obtain ⟨-, ha_eq⟩ := discLogTwo_spec hp
  obtain ⟨hpPrime, hp2gt, -, hord⟩ := hp
  exact gcd_two_discreteLog_orderOf hpPrime (by omega) hord ha_eq

theorem mem_bigPrimeDivsTwo_iff {k : ℤ} {p q : ℕ}
    (hN : (2 : ℤ) ^ p - k ≠ 0) :
    q ∈ bigPrimeDivsTwo k p ↔ q.Prime ∧ p < q ∧ ¬ q ∣ ordTwo p ∧
      (q : ℤ) ∣ (2 : ℤ) ^ p - k := by
  simp only [bigPrimeDivsTwo, Finset.mem_filter, Nat.mem_primeFactors, ne_eq,
    Int.natCast_dvd]
  constructor
  · rintro ⟨⟨hprime, hdvd, _⟩, hlt, hndvd⟩
    exact ⟨hprime, hlt, hndvd, hdvd⟩
  · rintro ⟨hprime, hlt, hndvd, hdvd⟩
    exact ⟨⟨hprime, hdvd, Int.natAbs_ne_zero.mpr hN⟩, hlt, hndvd⟩

/-- Every retained prime divisor is a unit modulo `ordTwo p`. -/
theorem isUnit_cast_of_mem_bigPrimeDivsTwo {k : ℤ} {p q : ℕ}
    (hq : q ∈ bigPrimeDivsTwo k p) : IsUnit (q : ZMod (ordTwo p)) := by
  obtain ⟨hqmem, -, hndvd⟩ := Finset.mem_filter.mp hq
  rw [Nat.mem_primeFactors] at hqmem
  exact (ZMod.isUnit_iff_coprime q (ordTwo p)).mpr
    ((hqmem.1.coprime_iff_not_dvd).mpr hndvd)

/-- The principal character sum is the reduced divisor count. -/
theorem charSumTwo_one {k : ℤ} {p : ℕ} :
    charSumTwo k p 1 = (omegaTwo k p : ℂ) := by
  unfold charSumTwo omegaTwo
  calc (∑ q ∈ bigPrimeDivsTwo k p, (1 : DirichletCharacter ℂ (ordTwo p)) (q : ZMod (ordTwo p)))
      = ∑ _q ∈ bigPrimeDivsTwo k p, (1 : ℂ) :=
        Finset.sum_congr rfl (fun q hq => MulChar.one_apply (isUnit_cast_of_mem_bigPrimeDivsTwo hq))
    _ = ((bigPrimeDivsTwo k p).card : ℂ) := by simp

/-- A positive hit count yields a supply divisor at `p`. -/
theorem exists_prime_of_zero_lt_nuTwo {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleTwoPrimes k) (h : 0 < nuTwo k p) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℤ) ∣ (2 : ℤ) ^ p - k ∧
      q ≡ discLogTwo k p [MOD ordTwo p] := by
  obtain ⟨q, hqhit⟩ := Finset.card_pos.mp h
  have hqbig : q ∈ bigPrimeDivsTwo k p := Finset.mem_filter.mp hqhit |>.1
  have hqmod : q ≡ discLogTwo k p [MOD ordTwo p] := Finset.mem_filter.mp hqhit |>.2
  obtain ⟨hqmem, hq_lt, -⟩ := Finset.mem_filter.mp hqbig
  rw [Nat.mem_primeFactors] at hqmem
  obtain ⟨hprime, hqdvd, hN⟩ := hqmem
  exact ⟨q, hprime, hq_lt, Int.natCast_dvd.mpr hqdvd, hqmod⟩

/-- **Per-prime character bound.** For admissible `p`,
`mainTermTwo k p - errTwo k p ≤ ν(p)`, by Dirichlet-character orthogonality.
This discharges `HDPerPrimeBoundTwo` (see `hdPerPrimeBoundTwo_all` below). -/
theorem mainTermTwo_sub_errTwo_le {k : ℤ} {p : ℕ} (hp : p ∈ admissibleTwoPrimes k) :
    mainTermTwo k p - errTwo k p ≤ (nuTwo k p : ℝ) := by
  have hspec := discLogTwo_spec hp
  have hcop : Nat.Coprime (discLogTwo k p) (ordTwo p) := discLogTwo_coprime hp
  have hdpos : 0 < ordTwo p := ordTwo_pos_of_mem_admFour hp
  haveI : NeZero (ordTwo p) := ⟨hdpos.ne'⟩
  have haunit : IsUnit ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have hainv_unit : IsUnit (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) :=
    IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ haunit)
  have htotpos : 0 < Nat.totient (ordTwo p) := Nat.totient_pos.mpr hdpos
  have htotneC : (Nat.totient (ordTwo p) : ℂ) ≠ 0 := by
    exact_mod_cast htotpos.ne'
  have horth : ∀ q ∈ bigPrimeDivsTwo k p,
      (∑ χ : DirichletCharacter ℂ (ordTwo p),
        χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * χ (q : ZMod (ordTwo p))) =
      if ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) = (q : ZMod (ordTwo p))
      then (Nat.totient (ordTwo p) : ℂ) else 0 := by
    intro q _
    exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ haunit _
  have hfilter : hitPrimeDivsTwo k p =
      (bigPrimeDivsTwo k p).filter (fun q : ℕ =>
        ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) = (q : ZMod (ordTwo p))) := by
    unfold hitPrimeDivsTwo
    apply Finset.filter_congr
    intro q _
    constructor
    · intro h
      rw [ZMod.natCast_eq_natCast_iff]
      exact h.symm
    · intro h
      have h' : discLogTwo k p ≡ q [MOD ordTwo p] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp h
      exact h'.symm
  have hsum_id : (nuTwo k p : ℂ) * (Nat.totient (ordTwo p) : ℂ) =
      ∑ χ : DirichletCharacter ℂ (ordTwo p),
        χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ := by
    calc (nuTwo k p : ℂ) * (Nat.totient (ordTwo p) : ℂ)
        = ∑ _q ∈ hitPrimeDivsTwo k p, (Nat.totient (ordTwo p) : ℂ) := by
          simp [nuTwo, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ q ∈ bigPrimeDivsTwo k p,
            (if ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) = (q : ZMod (ordTwo p))
             then (Nat.totient (ordTwo p) : ℂ) else 0) := by
          rw [hfilter, Finset.sum_filter]
      _ = ∑ q ∈ bigPrimeDivsTwo k p,
            ∑ χ : DirichletCharacter ℂ (ordTwo p),
              χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) *
                χ (q : ZMod (ordTwo p)) :=
          Finset.sum_congr rfl (fun q hq => (horth q hq).symm)
      _ = ∑ χ : DirichletCharacter ℂ (ordTwo p),
            ∑ q ∈ bigPrimeDivsTwo k p,
              χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) *
                χ (q : ZMod (ordTwo p)) := Finset.sum_comm
      _ = ∑ χ : DirichletCharacter ℂ (ordTwo p),
            χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ := by
          apply Finset.sum_congr rfl
          intro χ _
          rw [charSumTwo, Finset.mul_sum]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun χ : DirichletCharacter ℂ (ordTwo p) =>
      χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ)
    (Finset.mem_univ (1 : DirichletCharacter ℂ (ordTwo p)))
  have hmainχ : (1 : DirichletCharacter ℂ (ordTwo p))
        (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p 1 =
      (omegaTwo k p : ℂ) := by
    rw [charSumTwo_one, MulChar.one_apply hainv_unit, one_mul]
  have htot_eq : (nuTwo k p : ℂ) * (Nat.totient (ordTwo p) : ℂ) =
      (omegaTwo k p : ℂ) + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
        χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ := by
    rw [hsum_id, ← hsplit, hmainχ]
  have hnu_eq : (nuTwo k p : ℂ) =
      (omegaTwo k p : ℂ) / (Nat.totient (ordTwo p) : ℂ) +
        (Nat.totient (ordTwo p) : ℂ)⁻¹ *
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
            χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ := by
    have hdiv : (nuTwo k p : ℂ) =
        ((omegaTwo k p : ℂ) + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
          χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ) /
          (Nat.totient (ordTwo p) : ℂ) := by
      rw [eq_div_iff htotneC]
      exact htot_eq
    rw [hdiv, add_div, div_eq_inv_mul, div_eq_inv_mul]
  have hS_le : ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
        χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ‖ ≤
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
        ‖charSumTwo k p χ‖ := by
    calc ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
          χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ‖
        ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
            ‖χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
            ‖charSumTwo k p χ‖ := by
          apply Finset.sum_le_sum
          intro χ _
          rw [norm_mul]
          calc ‖χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹)‖ *
                ‖charSumTwo k p χ‖
              ≤ 1 * ‖charSumTwo k p χ‖ := by
                gcongr
                exact DirichletCharacter.norm_le_one _ _
            _ = ‖charSumTwo k p χ‖ := one_mul _
  have hcast_main : ((mainTermTwo k p : ℝ) : ℂ) =
      (omegaTwo k p : ℂ) / (Nat.totient (ordTwo p) : ℂ) := by
    simp [mainTermTwo]
  have hdiffC : (((nuTwo k p : ℝ) - mainTermTwo k p : ℝ) : ℂ) =
      (Nat.totient (ordTwo p) : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
          χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ := by
    push_cast
    rw [hnu_eq, hcast_main]
    ring
  have hnormdiff : ‖(((nuTwo k p : ℝ) - mainTermTwo k p : ℝ) : ℂ)‖ ≤ errTwo k p := by
    rw [hdiffC]
    unfold errTwo
    calc ‖(Nat.totient (ordTwo p) : ℂ)⁻¹ *
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
            χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ‖
        = (Nat.totient (ordTwo p) : ℝ)⁻¹ *
            ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
              χ (((discLogTwo k p : ℕ) : ZMod (ordTwo p))⁻¹) * charSumTwo k p χ‖ := by
          rw [norm_mul]
          congr 1
          simp [norm_inv]
      _ ≤ (Nat.totient (ordTwo p) : ℝ)⁻¹ *
            ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordTwo p)),
              ‖charSumTwo k p χ‖ :=
          mul_le_mul_of_nonneg_left hS_le (by positivity)
  rw [Complex.norm_real] at hnormdiff
  have habs := (abs_le.mp hnormdiff).1
  linarith

/-- The per-prime character bound holds unconditionally (orthogonality). -/
theorem hdPerPrimeBoundTwo_all (k : ℤ) : HDPerPrimeBoundTwo k :=
  fun _ hp => mainTermTwo_sub_errTwo_le hp

/-- Summed bridge inequality, assuming the per-prime character bound. -/
theorem mainTwo_sub_errSumTwo_le_nuSumTwo {k : ℤ} (hper : HDPerPrimeBoundTwo k) (X : ℕ) :
    mainTwo k X - errSumTwo k X ≤ nuSumTwo k X := by
  unfold mainTwo errSumTwo nuSumTwo
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p hp
  exact hper p (mem_admLeTwo_iff.mp hp).2

/-- The hit sum is eventually constant if all large hits vanish. -/
theorem nuSumTwo_eq_of_forall_zero_gt {k : ℤ} {B₀ : ℕ}
    (h : ∀ p > B₀, p ∈ admissibleTwoPrimes k → nuTwo k p = 0) :
    ∀ X ≥ B₀, nuSumTwo k X = nuSumTwo k B₀ := by
  intro X hX
  unfold nuSumTwo
  exact (Finset.sum_subset (admLeTwo_mono hX) (fun p hpX hpB => by
    have hpAdm : p ∈ admissibleTwoPrimes k := (mem_admLeTwo_iff.mp hpX).2
    have hp_gt : B₀ < p := by
      by_contra hple
      push Not at hple
      exact hpB (mem_admLeTwo_iff.mpr ⟨hple, hpAdm⟩)
    rw [h p hp_gt hpAdm]
    simp)).symm

/-- **Averaged hits are unbounded** under `HDPerPrimeBoundTwo` and `HDPrimeHalfTwo`. -/
theorem hdPrimeHalfTwo_unbounded {k : ℤ} (hper : HDPerPrimeBoundTwo k) (H : HDPrimeHalfTwo k) :
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p ∈ admissibleTwoPrimes k ∧ 0 < nuTwo k p := by
  intro B
  by_contra hcon
  push Not at hcon
  have hzero : ∀ p > B, p ∈ admissibleTwoPrimes k → nuTwo k p = 0 := by
    intro p hpB hpAdm
    have hle : nuTwo k p ≤ 0 := hcon p hpB hpAdm
    omega
  obtain ⟨X0, hX0⟩ := H.2
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp
    (H.1.eventually_gt_atTop (2 * nuSumTwo k B))
  set X := max (max X0 B) X1 with hXdef
  have hX0le : X0 ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
  have hBle : B ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hX1le : X1 ≤ X := le_max_right _ _
  have hmain : 2 * nuSumTwo k B < mainTwo k X := hX1 X hX1le
  have herr : errSumTwo k X ≤ (1 / 2) * mainTwo k X := hX0 X hX0le
  have hineq : mainTwo k X - errSumTwo k X ≤ nuSumTwo k X :=
    mainTwo_sub_errSumTwo_le_nuSumTwo hper X
  have hconst : nuSumTwo k X = nuSumTwo k B := nuSumTwo_eq_of_forall_zero_gt hzero X hBle
  linarith

/-- **Conditional bridge:** per-prime character bound plus `HDPrimeHalfTwo` implies the
master supply `ReciprocalTwoPrimeSupply`. The per-prime bound and `HDPrimeHalfTwo`
are hypotheses, not theorems proved here. -/
theorem hdPrimeHalfTwo_reciprocalTwoPrimeSupply_of_perPrimeBound {k : ℤ}
    (hper : HDPerPrimeBoundTwo k) (H : HDPrimeHalfTwo k) :
    ReciprocalTwoPrimeSupply k := by
  intro B
  obtain ⟨p, hBp, hpAdm, hnu⟩ := hdPrimeHalfTwo_unbounded hper H B
  obtain ⟨q, hqprime, hpq, hqdvd, hqmod⟩ := exists_prime_of_zero_lt_nuTwo hpAdm hnu
  obtain ⟨ha_lt, ha_eq⟩ := discLogTwo_spec hpAdm
  obtain ⟨hp, hp2, -, -⟩ := hpAdm
  exact ⟨p, q, discLogTwo k p, hBp, hpq, hp, hqprime, hp2, ha_lt, ha_eq, hqdvd, hqmod⟩

/-- **Conditional HD′ bridge (final form).** `HDPrimeHalfTwo k` alone implies
`ReciprocalTwoPrimeSupply k`: the per-prime character bound is discharged by
orthogonality (`hdPerPrimeBoundTwo_all`). `HDPrimeHalfTwo` itself remains an open
analytic hypothesis. -/
theorem hdPrimeHalfTwo_reciprocalTwoPrimeSupply {k : ℤ} (H : HDPrimeHalfTwo k) :
    ReciprocalTwoPrimeSupply k :=
  hdPrimeHalfTwo_reciprocalTwoPrimeSupply_of_perPrimeBound (hdPerPrimeBoundTwo_all k) H

/-- **Final conditional form (base `2`).** `HDPrimeHalfTwo k` implies
`(A k).Infinite` via the odd-track supply bridge. -/
theorem hdPrimeHalfTwo_infinite {k : ℤ} (H : HDPrimeHalfTwo k) : (A k).Infinite :=
  reciprocalTwoPrimeSupply_implies_infinite (hdPrimeHalfTwo_reciprocalTwoPrimeSupply H)

/-- **Final conditional form (base `2`, solutionSet).** `HDPrimeHalfTwo k` implies
`(solutionSet k).Infinite` for `k ≠ 1`. -/
theorem hdPrimeHalfTwo_solutionSet_infinite {k : ℤ} (hk1 : k ≠ 1)
    (H : HDPrimeHalfTwo k) : (solutionSet k).Infinite :=
  reciprocalTwoPrimeSupply_implies_solutionSet_infinite hk1
    (hdPrimeHalfTwo_reciprocalTwoPrimeSupply H)

/-- Error terms are nonnegative. -/
theorem errTwo_nonneg {k : ℤ} {p : ℕ} : 0 ≤ errTwo k p := by
  unfold errTwo
  positivity

/-- Main terms are nonnegative. -/
theorem mainTermTwo_nonneg {k : ℤ} {p : ℕ} : 0 ≤ mainTermTwo k p := by
  unfold mainTermTwo
  positivity

/-- Summed error terms are nonnegative. -/
theorem errSumTwo_nonneg {k : ℤ} {X : ℕ} : 0 ≤ errSumTwo k X := by
  unfold errSumTwo
  exact Finset.sum_nonneg (fun p _ => errTwo_nonneg)

/-- Summed main terms are nonnegative. -/
theorem mainTwo_nonneg {k : ℤ} {X : ℕ} : 0 ≤ mainTwo k X := by
  unfold mainTwo
  exact Finset.sum_nonneg (fun p _ => mainTermTwo_nonneg)

/-- **Little-o implies the half bound.** If `errSumTwo k =o[atTop] mainTwo k`,
then eventually `errSumTwo k X ≤ (1 / 2) * mainTwo k X`. -/
theorem eventually_errSumTwo_le_half_of_isLittleO {k : ℤ}
    (h : Asymptotics.IsLittleO Filter.atTop (errSumTwo k) (mainTwo k)) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → errSumTwo k X ≤ (1 / 2) * mainTwo k X := by
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (h.bound (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨X₀, fun X hX => ?_⟩
  have hnorm := hX₀ X hX
  rwa [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg errSumTwo_nonneg, abs_of_nonneg mainTwo_nonneg] at hnorm

/-! ## Phase 17: redundancy, smoothness reformulation, and the dichotomy -/

/-- **Redundancy of the reduced condition.** For admissible `p`, every prime
`q > p` automatically satisfies `¬ q ∣ ordTwo p`, because
`ordTwo p ∣ p - 1 < p < q` and `ordTwo p > 0`. Hence the `q ∤ d_p`
filter in `bigPrimeDivsTwo` is redundant on the `q > p` range. -/
theorem not_dvd_ordTwo_of_gt {k : ℤ} {p q : ℕ} (hp : p ∈ admissibleTwoPrimes k)
    (hq : p < q) : ¬ q ∣ ordTwo p := by
  have hpos : 0 < ordTwo p := ordTwo_pos_of_mem_admFour hp
  obtain ⟨hpPrime, hp2gt, -, -⟩ := hp
  intro hqdvd
  have hle1 : q ≤ ordTwo p := Nat.le_of_dvd hpos hqdvd
  have hle2 : ordTwo p ≤ p - 1 := by
    have : Fact p.Prime := ⟨hpPrime⟩
    have h2ne0 : (2 : ZMod p) ≠ 0 := phase16_two_ne_zero_zmod hpPrime (by omega)
    exact Nat.le_of_dvd (by omega) (ZMod.orderOf_dvd_card_sub_one h2ne0)
  omega

/-- **Smoothness reformulation.** For admissible `p` with `4 ^ p ≠ k`,
`omegaTwo k p = 0` iff every prime divisor of `2 ^ p - k` is at most `p`
(i.e. `2 ^ p - k` is `p`-smooth). -/
theorem omegaTwo_eq_zero_iff_smooth {k : ℤ} {p : ℕ} (hp : p ∈ admissibleTwoPrimes k)
    (hN : (2 : ℤ) ^ p - k ≠ 0) :
    omegaTwo k p = 0 ↔ ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (2 : ℤ) ^ p - k → q ≤ p := by
  constructor
  · intro hω q hqprime hqdvd
    by_contra hgt
    push Not at hgt
    have hqmem : q ∈ bigPrimeDivsTwo k p := by
      rw [mem_bigPrimeDivsTwo_iff hN]
      exact ⟨hqprime, hgt, not_dvd_ordTwo_of_gt hp hgt, hqdvd⟩
    have hpos : 0 < omegaTwo k p := Finset.card_pos.mpr ⟨q, hqmem⟩
    omega
  · intro hsmooth
    unfold omegaTwo
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro q hqmem
    obtain ⟨hqprime, hq_lt, -, hqdvd⟩ := (mem_bigPrimeDivsTwo_iff hN).mp hqmem
    exact absurd (hsmooth q hqprime hqdvd) (by omega)

/-- **Per-prime dichotomy.** If `p` is admissible and not a hit (`ν(p) = 0`),
then its main term is dominated by its error term. -/
theorem mainTermTwo_le_errTwo_of_nuTwo_eq_zero {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleTwoPrimes k) (hν : nuTwo k p = 0) :
    mainTermTwo k p ≤ errTwo k p := by
  have h := mainTermTwo_sub_errTwo_le hp
  rw [hν] at h
  simp only [Nat.cast_zero] at h
  linarith

/-- **Summed dichotomy.** If all large admissible primes are non-hits, the main
sum is at most the error sum plus a fixed finite prefix. -/
theorem mainTwo_le_errSumTwo_add_of_forall_nuTwo_eq_zero {k : ℤ} {B₀ : ℕ}
    (h : ∀ p > B₀, p ∈ admissibleTwoPrimes k → nuTwo k p = 0) {X : ℕ} (hX : B₀ ≤ X) :
    mainTwo k X ≤ errSumTwo k X + nuSumTwo k B₀ := by
  have hle := mainTwo_sub_errSumTwo_le_nuSumTwo (hdPerPrimeBoundTwo_all k) X
  have hconst : nuSumTwo k X = nuSumTwo k B₀ :=
    nuSumTwo_eq_of_forall_zero_gt h X hX
  linarith

/-- **Necessity of divergence.** If hits are bounded and the error is eventually
at most half the main term, then the main sum is bounded. Contrapositively, the
divergence clause of `HDPrimeHalfTwo` is necessary for unbounded hits under the
error clause. -/
theorem bounded_mainTwo_of_bounded_hits {k : ℤ} {B₀ X₀ : ℕ}
    (hν : ∀ p > B₀, p ∈ admissibleTwoPrimes k → nuTwo k p = 0)
    (herr : ∀ X ≥ X₀, errSumTwo k X ≤ (1 / 2) * mainTwo k X) :
    ∃ C : ℝ, ∀ X ≥ max B₀ X₀, mainTwo k X ≤ C := by
  refine ⟨2 * nuSumTwo k B₀, fun X hX => ?_⟩
  have hBX : B₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX0X : X₀ ≤ X := le_trans (le_max_right _ _) hX
  have h1 := mainTwo_le_errSumTwo_add_of_forall_nuTwo_eq_zero hν hBX
  have h2 := herr X hX0X
  linarith


/-! ## Phase 18: divergence packaging -/

/-- The reciprocal-totient summand. -/
noncomputable def invTotientTwo (k : ℤ) (p : ℕ) : ℝ :=
  ((Nat.totient (ordTwo p) : ℝ))⁻¹

/-- Summed reciprocal totients over admissible primes up to X (the S(X) of
the divergence clause). -/
noncomputable def sumInvTotientTwo (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeTwo k X, invTotientTwo k p

theorem invTotientTwo_nonneg {k : ℤ} {p : ℕ} : 0 ≤ invTotientTwo k p := by
  unfold invTotientTwo
  positivity

theorem sumInvTotientTwo_nonneg {k : ℤ} {X : ℕ} : 0 ≤ sumInvTotientTwo k X := by
  unfold sumInvTotientTwo
  exact Finset.sum_nonneg (fun p _ => invTotientTwo_nonneg)

/-- **Term comparison.** If ω(p) ≥ 1 then 1 / φ(d_p) ≤ mainTermTwo k p. -/
theorem invTotientTwo_le_mainTermTwo {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleTwoPrimes k) (hω : 0 < omegaTwo k p) :
    invTotientTwo k p ≤ mainTermTwo k p := by
  have hφpos : (0 : ℝ) < (Nat.totient (ordTwo p) : ℝ) := by
    have h := Nat.totient_pos.mpr (ordTwo_pos_of_mem_admFour hp)
    exact_mod_cast h
  have hωge : (1 : ℝ) ≤ (omegaTwo k p : ℝ) := by exact_mod_cast hω
  unfold invTotientTwo mainTermTwo
  rw [inv_eq_one_div, div_le_div_iff_of_pos_right hφpos]
  exact hωge

theorem disjoint_admLeTwo_filter_gt {k : ℤ} {B₀ X : ℕ} :
    Disjoint (admLeTwo k B₀) ((admLeTwo k X).filter (fun p => B₀ < p)) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  have ha_le : a ≤ B₀ := (mem_admLeTwo_iff.mp ha).1
  have hb_gt : B₀ < a := (Finset.mem_filter.mp hb).2
  omega

/-- **Prefix comparison.** The reciprocal-totient sum up to X is at most the main
sum plus the fixed prefix up to B₀, assuming ω(p) ≥ 1 beyond B₀. -/
theorem sumInvTotientTwo_le_mainTwo_add_prefix {k : ℤ} {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p)
    {X : ℕ} (hX : B₀ ≤ X) :
    sumInvTotientTwo k X ≤ mainTwo k X + sumInvTotientTwo k B₀ := by
  have hsplit : admLeTwo k X =
      admLeTwo k B₀ ∪ ((admLeTwo k X).filter (fun p => B₀ < p)) := by
    ext p
    simp only [mem_admLeTwo_iff, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hpX, hpAdm⟩
      by_cases hple : p ≤ B₀
      · exact Or.inl ⟨hple, hpAdm⟩
      · exact Or.inr ⟨⟨hpX, hpAdm⟩, by omega⟩
    · rintro (⟨hple, hpAdm⟩ | ⟨⟨hpX, hpAdm⟩, -⟩)
      · exact ⟨le_trans hple hX, hpAdm⟩
      · exact ⟨hpX, hpAdm⟩
  have htail : (∑ p ∈ (admLeTwo k X).filter (fun p => B₀ < p), invTotientTwo k p) ≤
      ∑ p ∈ (admLeTwo k X).filter (fun p => B₀ < p), mainTermTwo k p := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpX, hp_gt⟩ := Finset.mem_filter.mp hp
    have hpAdm : p ∈ admissibleTwoPrimes k := (mem_admLeTwo_iff.mp hpX).2
    exact invTotientTwo_le_mainTermTwo hpAdm (hω p hp_gt hpAdm)
  have hprefix_nonneg : 0 ≤ ∑ p ∈ admLeTwo k B₀, mainTermTwo k p :=
    Finset.sum_nonneg (fun _ _ => mainTermTwo_nonneg)
  have hsum_split : sumInvTotientTwo k X =
      sumInvTotientTwo k B₀ +
        ∑ p ∈ (admLeTwo k X).filter (fun p => B₀ < p), invTotientTwo k p := by
    have h1 : (∑ p ∈ admLeTwo k X, invTotientTwo k p)
        = ∑ p ∈ admLeTwo k B₀ ∪ ((admLeTwo k X).filter (fun p => B₀ < p)),
            invTotientTwo k p := by
      conv_lhs => rw [hsplit]
    unfold sumInvTotientTwo
    rw [h1, Finset.sum_union disjoint_admLeTwo_filter_gt]
  have hmain_split : mainTwo k X =
      (∑ p ∈ admLeTwo k B₀, mainTermTwo k p) +
        ∑ p ∈ (admLeTwo k X).filter (fun p => B₀ < p), mainTermTwo k p := by
    have h1 : (∑ p ∈ admLeTwo k X, mainTermTwo k p)
        = ∑ p ∈ admLeTwo k B₀ ∪ ((admLeTwo k X).filter (fun p => B₀ < p)),
            mainTermTwo k p := by
      conv_lhs => rw [hsplit]
    unfold mainTwo
    rw [h1, Finset.sum_union disjoint_admLeTwo_filter_gt]
  rw [hsum_split, hmain_split]
  linarith

/-- **Divergence transfer.** If ω(p) ≥ 1 beyond some bound and the reciprocal-totient
sum diverges, then the main sum diverges. -/
theorem tendsto_mainTwo_of_eventually_omegaTwo_pos_of_tendsto_sumInvTotient {k : ℤ} {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p)
    (hS : Filter.Tendsto (sumInvTotientTwo k) Filter.atTop Filter.atTop) :
    Filter.Tendsto (mainTwo k) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop] at hS ⊢
  intro b
  filter_upwards [hS (b + sumInvTotientTwo k B₀ + 1),
    Filter.eventually_ge_atTop B₀] with X hX hBX
  have hle := sumInvTotientTwo_le_mainTwo_add_prefix hω hBX
  linarith


end ProofGen.Erdos479
