module

public import ProofGen.Erdos479.Phase40Sector

/-!
# Erdős Problem 479: Phase 41 — Möbius Identity and the Averaged-Chebotarev Input (UB)

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

**Unconditional identity (proved).** The j=2 sector count has an exact
double-Möbius expansion over level counts:
`(sectorLeFour k X).card = Σ_{m,n} μ(m)μ(n) · levelCountFour k X m n`,
where `levelCountFour` counts primes p≤X with `m,n ∣ (p−1)/2` and
`4^{(p−1)/(2m)} ≡ k^{(p−1)/(2n)} ≡ 1 (mod p)`. The per-prime indicator
identity is `Σ_{m∣t} μ(m)[g^{t/m}=1] = [orderOf g = t]` (t=(p−1)/2).

**Named analytic inputs (open).** `SectorUBHypFour` packages the
FinPass route (Phase 41 S1: the absolute-tail route via the Möbius
identity is obstructed by divisor multiplicity — a prime bad at r
levels counts 2^r times in the tail — so the correct decomposition is
`sector = FinPass_{y₀} ∖ ⋃_{ℓ>y₀} Bad_ℓ`):
- FinPass main term ≥ δ·π(X) (finite-field Chebotarev; unconditional
  as a theorem, absent from Mathlib);
- per-prime UB `BadFour ≪ π(X)/ℓ²` for y₀<ℓ≤√X·log X (summed via
  Σ_{ℓ>y₀}1/ℓ² ≤ 1/y₀, proved here);
- large-level tail ≤ ε·π(X) (Φ_d counting, unconditional in principle).

**Derivation (proved).** SectorUBHypFour ⟹ SectorDensityHypFour ⟹
Σ_{P_k}1/p→∞ (Phase 39/40 chain). UB itself remains **open**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- Σ_{d∣N} μ(d) = [N=1] for N≥1 (via product over prime factors). -/
theorem sum_divisors_moebius_eq {N : ℕ} (hN : 1 ≤ N) :
    (∑ d ∈ N.divisors, ArithmeticFunction.moebius d) =
      if N = 1 then (1 : ℤ) else 0 := by
  have h2 : ((ArithmeticFunction.moebius * ArithmeticFunction.zeta :
        ArithmeticFunction ℤ) N) = (1 : ArithmeticFunction ℤ) N := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h2
  exact h2

/-- Per-element Möbius indicator: `Σ_{m∣t} μ(m)[g^{t/m}=1] = [orderOf g = t]`. -/
theorem moebius_indicator_eq {p : ℕ} (g : ZMod p) {t : ℕ} (ht : 1 ≤ t) :
    (∑ m ∈ t.divisors, ArithmeticFunction.moebius m *
      (if g ^ (t / m) = 1 then (1 : ℤ) else 0)) =
      if orderOf g = t then (1 : ℤ) else 0 := by
  by_cases hd0 : orderOf g = 0
  · rw [if_neg (by omega : ¬ orderOf g = t)]
    apply Finset.sum_eq_zero
    intro m hm
    have hmt : m ∣ t := (Nat.mem_divisors.mp hm).1
    have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmt (by omega)
    have hge : 1 ≤ t / m := Nat.div_pos (Nat.le_of_dvd (by omega) hmt) hmpos
    have hne : g ^ (t / m) ≠ 1 := by
      intro hpow
      have hfin : IsOfFinOrder g :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨t / m, hge, hpow⟩
      exact (orderOf_eq_zero_iff.mp hd0) hfin
    simp [hne]
  · have hdpos : 0 < orderOf g := Nat.pos_of_ne_zero hd0
    by_cases hdt : orderOf g ∣ t
    · have hterm : ∀ m ∈ t.divisors, ArithmeticFunction.moebius m *
            (if g ^ (t / m) = 1 then (1 : ℤ) else 0) =
          (if m ∣ t / orderOf g then ArithmeticFunction.moebius m else 0) := by
        intro m hm
        have hmt : m ∣ t := (Nat.mem_divisors.mp hm).1
        have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmt (by omega)
        have hiff : (g ^ (t / m) = 1) ↔ m ∣ t / orderOf g := by
          rw [← orderOf_dvd_iff_pow_eq_one]
          constructor
          · intro hdvd
            obtain ⟨c, rfl⟩ := hmt
            rw [Nat.mul_div_cancel_left c hmpos] at hdvd
            obtain ⟨e, rfl⟩ := hdvd
            rw [show m * (orderOf g * e) = orderOf g * (m * e) from by ring,
              Nat.mul_div_cancel_left _ hdpos]
            exact dvd_mul_right m e
          · intro hdvd
            obtain ⟨e, he⟩ := hdvd
            obtain ⟨c, rfl⟩ := hdt
            rw [Nat.mul_div_cancel_left c hdpos] at he
            subst he
            rw [show orderOf g * (m * e) = m * (orderOf g * e) from by ring,
              Nat.mul_div_cancel_left _ hmpos]
            exact dvd_mul_right _ _
        by_cases hcase : m ∣ t / orderOf g
        · rw [if_pos (hiff.mpr hcase), if_pos hcase, mul_one]
        · rw [if_neg (fun h => hcase (hiff.mp h)), if_neg hcase, mul_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilter : t.divisors.filter (fun m => m ∣ t / orderOf g) =
          (t / orderOf g).divisors := by
        ext m
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨-, -⟩, hmd⟩
          exact ⟨hmd, (Nat.div_pos (Nat.le_of_dvd (by omega) hdt) hdpos).ne'⟩
        · rintro ⟨hmd, -⟩
          exact ⟨⟨dvd_trans hmd (Nat.div_dvd_of_dvd hdt), by omega⟩, hmd⟩
      rw [hfilter, sum_divisors_moebius_eq (Nat.div_pos
        (Nat.le_of_dvd (by omega) hdt) hdpos)]
      by_cases hdt_eq : t / orderOf g = 1
      · have hdeq : orderOf g = t := by
          obtain ⟨e, he⟩ := hdt
          rw [he, Nat.mul_div_cancel_left _ hdpos] at hdt_eq
          rw [he, hdt_eq, mul_one]
        rw [if_pos hdt_eq, if_pos hdeq]
      · have hne : orderOf g ≠ t := by
          intro hdeq
          apply hdt_eq
          rw [← hdeq]
          exact Nat.div_self (by omega)
        rw [if_neg hdt_eq, if_neg hne]
    · have hne : orderOf g ≠ t := by
        rintro rfl
        exact hdt (dvd_refl _)
      rw [if_neg hne]
      apply Finset.sum_eq_zero
      intro m hm
      have hmt : m ∣ t := (Nat.mem_divisors.mp hm).1
      have hne : g ^ (t / m) ≠ 1 := by
        intro hpow
        have hdvd : orderOf g ∣ t / m := orderOf_dvd_iff_pow_eq_one.mpr hpow
        exact hdt (dvd_trans hdvd (Nat.div_dvd_of_dvd hmt))
      simp [hne]

/-- Level counts `M_{m,n}(X)`: primes p≤X (p≥3) with `m,n ∣ (p-1)/2` and
`4^{(p-1)/(2m)} ≡ k^{(p-1)/(2n)} ≡ 1 (mod p)`. -/
noncomputable def levelCountFour (k : ℤ) (X m n : ℕ) : ℕ :=
  ((Finset.Icc 3 X).filter (fun p => p.Prime ∧ m ∣ (p - 1) / 2 ∧ n ∣ (p - 1) / 2 ∧
    (4 : ZMod p) ^ (((p - 1) / 2) / m) = 1 ∧
    (k : ZMod p) ^ (((p - 1) / 2) / n) = 1)).card

/-- Per-prime sector indicator as a double divisor sum (then extended). -/
theorem sector_indicator_eq_sum {k : ℤ} {X p : ℕ} (hp3 : 3 ≤ p) (hpX : p ≤ X) :
    (if sectorTwoFour k p then (1 : ℤ) else 0) =
    ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
      ArithmeticFunction.moebius m * ArithmeticFunction.moebius n *
      (if p.Prime ∧ m ∣ (p - 1) / 2 ∧ n ∣ (p - 1) / 2 ∧
        (4 : ZMod p) ^ (((p - 1) / 2) / m) = 1 ∧
        (k : ZMod p) ^ (((p - 1) / 2) / n) = 1 then (1 : ℤ) else 0) := by
  classical
  set t : ℕ := (p - 1) / 2 with htdef
  have ht : 1 ≤ t := by omega
  have htX : t ≤ X := by omega
  -- divisor form
  have hA : (if sectorTwoFour k p then (1 : ℤ) else 0) =
      ∑ m ∈ t.divisors, ∑ n ∈ t.divisors,
        ArithmeticFunction.moebius m * ArithmeticFunction.moebius n *
        (if p.Prime ∧ (4 : ZMod p) ^ (t / m) = 1 ∧
          (k : ZMod p) ^ (t / n) = 1 then (1 : ℤ) else 0) := by
    by_cases hprime : p.Prime
    · have hfact : (∑ m ∈ t.divisors, ∑ n ∈ t.divisors,
            ArithmeticFunction.moebius m * ArithmeticFunction.moebius n *
            (if p.Prime ∧ (4 : ZMod p) ^ (t / m) = 1 ∧
              (k : ZMod p) ^ (t / n) = 1 then (1 : ℤ) else 0)) =
          (∑ m ∈ t.divisors, ArithmeticFunction.moebius m *
            (if (4 : ZMod p) ^ (t / m) = 1 then (1 : ℤ) else 0)) *
          (∑ n ∈ t.divisors, ArithmeticFunction.moebius n *
            (if (k : ZMod p) ^ (t / n) = 1 then (1 : ℤ) else 0)) := by
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr rfl
        intro n _
        by_cases h4 : (4 : ZMod p) ^ (t / m) = 1 <;>
          by_cases hk : (k : ZMod p) ^ (t / n) = 1 <;> simp [hprime, h4, hk]
      rw [hfact, moebius_indicator_eq (4 : ZMod p) ht,
        moebius_indicator_eq (k : ZMod p) ht]
      have hodd : 2 * t = p - 1 := by
        obtain ⟨u, hu⟩ := hprime.odd_of_ne_two (by omega : p ≠ 2)
        omega
      by_cases hsec : sectorTwoFour k p
      · rw [if_pos hsec]
        have h4eq : orderOf (4 : ZMod p) = t := by
          have h2 : 2 * orderOf (4 : ZMod p) = p - 1 := hsec.2
          omega
        have hk_eq : orderOf (k : ZMod p) = t := by
          obtain ⟨-, -, -, hord⟩ := hsec.1
          rw [hord]
          exact h4eq
        rw [if_pos h4eq, if_pos hk_eq, mul_one]
      · rw [if_neg hsec]
        by_cases h4eq : orderOf (4 : ZMod p) = t
        · have hkne : orderOf (k : ZMod p) ≠ t := by
            intro hk_eq
            apply hsec
            refine ⟨⟨hprime, by omega, ?_, ?_⟩, ?_⟩
            · intro hdvd
              have hk0 : (k : ZMod p) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr hdvd
              have hpow : (k : ZMod p) ^ t = 1 := by
                have h1 := pow_orderOf_eq_one (k : ZMod p)
                rwa [hk_eq] at h1
              rw [hk0, zero_pow (by omega : t ≠ 0)] at hpow
              haveI : Fact (1 < p) := ⟨by omega⟩
              exact zero_ne_one hpow
            · rw [hk_eq, h4eq]
            · show 2 * orderOf (4 : ZMod p) = p - 1
              rw [h4eq]
              exact hodd
          rw [if_pos h4eq, if_neg hkne, mul_zero]
        · rw [if_neg h4eq, zero_mul]
    · have hsec : ¬ sectorTwoFour k p := fun h => hprime h.1.1
      rw [if_neg hsec]
      symm
      apply Finset.sum_eq_zero
      intro m _
      apply Finset.sum_eq_zero
      intro n _
      simp [hprime]
  -- extend divisor sums to Icc 1 X
  have hdivIcc : t.divisors ⊆ Finset.Icc 1 X := by
    intro m hm
    have hmt : m ∣ t := (Nat.mem_divisors.mp hm).1
    have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmt (by omega)
    simp only [Finset.mem_Icc]
    exact ⟨hmpos, le_trans (Nat.le_of_dvd ht hmt) htX⟩
  rw [hA]
  symm
  calc (∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
        ArithmeticFunction.moebius m * ArithmeticFunction.moebius n *
        (if p.Prime ∧ m ∣ t ∧ n ∣ t ∧
          (4 : ZMod p) ^ (t / m) = 1 ∧ (k : ZMod p) ^ (t / n) = 1 then (1 : ℤ) else 0))
      = ∑ m ∈ t.divisors, ∑ n ∈ Finset.Icc 1 X,
        ArithmeticFunction.moebius m * ArithmeticFunction.moebius n *
        (if p.Prime ∧ m ∣ t ∧ n ∣ t ∧
          (4 : ZMod p) ^ (t / m) = 1 ∧ (k : ZMod p) ^ (t / n) = 1 then (1 : ℤ) else 0) := by
        symm
        apply Finset.sum_subset hdivIcc
        intro m _ hmdiv
        have hmt : ¬ m ∣ t := by
          intro hmt
          exact hmdiv (Nat.mem_divisors.mpr ⟨hmt, by omega⟩)
        apply Finset.sum_eq_zero
        intro n _
        simp [show ¬ (p.Prime ∧ m ∣ t ∧ n ∣ t ∧
          (4 : ZMod p) ^ (t / m) = 1 ∧ (k : ZMod p) ^ (t / n) = 1) from
          fun h => hmt h.2.1]
    _ = ∑ m ∈ t.divisors, ∑ n ∈ t.divisors,
        ArithmeticFunction.moebius m * ArithmeticFunction.moebius n *
        (if p.Prime ∧ m ∣ t ∧ n ∣ t ∧
          (4 : ZMod p) ^ (t / m) = 1 ∧ (k : ZMod p) ^ (t / n) = 1 then (1 : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro m _
        symm
        apply Finset.sum_subset hdivIcc
        intro n _ hndiv
        have hnt : ¬ n ∣ t := by
          intro hnt
          exact hndiv (Nat.mem_divisors.mpr ⟨hnt, by omega⟩)
        simp [show ¬ (p.Prime ∧ m ∣ t ∧ n ∣ t ∧
          (4 : ZMod p) ^ (t / m) = 1 ∧ (k : ZMod p) ^ (t / n) = 1) from
          fun h => hnt h.2.2.1]
    _ = ∑ m ∈ t.divisors, ∑ n ∈ t.divisors,
        ArithmeticFunction.moebius m * ArithmeticFunction.moebius n *
        (if p.Prime ∧ (4 : ZMod p) ^ (t / m) = 1 ∧
          (k : ZMod p) ^ (t / n) = 1 then (1 : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro m hm
        apply Finset.sum_congr rfl
        intro n hn
        have hmt : m ∣ t := (Nat.mem_divisors.mp hm).1
        have hnt : n ∣ t := (Nat.mem_divisors.mp hn).1
        by_cases hcond : p.Prime ∧ (4 : ZMod p) ^ (t / m) = 1 ∧
            (k : ZMod p) ^ (t / n) = 1
        · rw [if_pos ⟨hcond.1, hmt, hnt, hcond.2.1, hcond.2.2⟩, if_pos hcond]
        · rw [if_neg (fun h => hcond ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩), if_neg hcond]

/-- **Summed double-Möbius identity for the sector count (unconditional).** -/
theorem sectorCard_eq_moebius (k : ℤ) (X : ℕ) :
    ((sectorLeFour k X).card : ℤ) =
    ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
      ArithmeticFunction.moebius m * ArithmeticFunction.moebius n *
      (levelCountFour k X m n : ℤ) := by
  classical
  have hsecIcc : sectorLeFour k X =
      (Finset.Icc 3 X).filter (sectorTwoFour k) := by
    ext p
    simp only [sectorLeFour, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨-, hpX⟩, hpsec⟩
      obtain ⟨-, hp2, -, -⟩ := hpsec.1
      exact ⟨⟨by omega, hpX⟩, hpsec⟩
    · rintro ⟨⟨-, hpX⟩, hpsec⟩
      exact ⟨⟨Nat.zero_le _, hpX⟩, hpsec⟩
  have hcard : ((sectorLeFour k X).card : ℤ) =
      ∑ p ∈ Finset.Icc 3 X, (if sectorTwoFour k p then (1 : ℤ) else 0) := by
    rw [hsecIcc]
    have h := congrArg (Nat.cast (R := ℤ))
      (Finset.card_filter (s := Finset.Icc 3 X) (p := sectorTwoFour k))
    push_cast at h
    exact h
  rw [hcard]
  have hstep : ∀ p ∈ Finset.Icc 3 X,
      (if sectorTwoFour k p then (1 : ℤ) else 0) =
      ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
        ArithmeticFunction.moebius m * ArithmeticFunction.moebius n *
        (if p.Prime ∧ m ∣ (p - 1) / 2 ∧ n ∣ (p - 1) / 2 ∧
          (4 : ZMod p) ^ (((p - 1) / 2) / m) = 1 ∧
          (k : ZMod p) ^ (((p - 1) / 2) / n) = 1 then (1 : ℤ) else 0) := by
    intro p hp
    obtain ⟨hp3, hpX⟩ := Finset.mem_Icc.mp hp
    exact sector_indicator_eq_sum hp3 hpX
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  have hlevel : (levelCountFour k X m n : ℤ) =
      ∑ p ∈ Finset.Icc 3 X,
        (if p.Prime ∧ m ∣ (p - 1) / 2 ∧ n ∣ (p - 1) / 2 ∧
          (4 : ZMod p) ^ (((p - 1) / 2) / m) = 1 ∧
          (k : ZMod p) ^ (((p - 1) / 2) / n) = 1 then (1 : ℤ) else 0) := by
    unfold levelCountFour
    have h := congrArg (Nat.cast (R := ℤ))
      (Finset.card_filter (s := Finset.Icc 3 X)
        (p := fun p => p.Prime ∧ m ∣ (p - 1) / 2 ∧ n ∣ (p - 1) / 2 ∧
          (4 : ZMod p) ^ (((p - 1) / 2) / m) = 1 ∧
          (k : ZMod p) ^ (((p - 1) / 2) / n) = 1))
    push_cast at h
    exact h
  rw [hlevel, Finset.mul_sum]

/-- Bad4 set at level ℓ: primes ≤X with `ℓ ∣ (p-1)/2` and `4^{(p-1)/(2ℓ)}=1`. -/
noncomputable def bad4SetFour (k : ℤ) (X ℓ : ℕ) : Finset ℕ :=
  (Finset.Icc 3 X).filter (fun p => p.Prime ∧ ℓ ∣ (p - 1) / 2 ∧
    (4 : ZMod p) ^ (((p - 1) / 2) / ℓ) = 1)

/-- Badk set at level ℓ: primes ≤X with `ℓ ∣ (p-1)/2` and `k^{(p-1)/(2ℓ)}=1`. -/
noncomputable def badkSetFour (k : ℤ) (X ℓ : ℕ) : Finset ℕ :=
  (Finset.Icc 3 X).filter (fun p => p.Prime ∧ ℓ ∣ (p - 1) / 2 ∧
    (k : ZMod p) ^ (((p - 1) / 2) / ℓ) = 1)

/-- Combined bad count at level ℓ. -/
noncomputable def badFour (k : ℤ) (X ℓ : ℕ) : ℕ :=
  (bad4SetFour k X ℓ).card + (badkSetFour k X ℓ).card

/-- Large bad set: primes with a bad prime level ℓ > √X·log X. -/
noncomputable def largeBadSetFour (k : ℤ) (X : ℕ) : Finset ℕ :=
  (Finset.Icc 3 X).filter (fun p => p.Prime ∧
    ∃ ℓ : ℕ, (Real.sqrt X * Real.log X) < (ℓ : ℝ) ∧ ℓ.Prime ∧
      ℓ ∣ (p - 1) / 2 ∧ ((4 : ZMod p) ^ (((p - 1) / 2) / ℓ) = 1 ∨
        (k : ZMod p) ^ (((p - 1) / 2) / ℓ) = 1))

/-- Finite pass set: residue conditions + no bad small prime levels ≤y₀. -/
noncomputable def finPassFour (k : ℤ) (X y₀ : ℕ) : Finset ℕ :=
  (Finset.Icc 3 X).filter (fun p => p.Prime ∧
    (4 : ZMod p) ^ ((p - 1) / 2) = 1 ∧ (k : ZMod p) ^ ((p - 1) / 2) = 1 ∧
    ∀ ℓ : ℕ, ℓ ≤ y₀ → ℓ.Prime →
      ¬ (ℓ ∣ (p - 1) / 2 ∧ (4 : ZMod p) ^ (((p - 1) / 2) / ℓ) = 1) ∧
      ¬ (ℓ ∣ (p - 1) / 2 ∧ (k : ZMod p) ^ (((p - 1) / 2) / ℓ) = 1))

/-- Telescoping: `Σ_{i<k} (f(a+i) - f(a+i+1)) = f a - f (a+k)`. -/
theorem telescope_sub_eq (f : ℕ → ℝ) (a k : ℕ) :
    (∑ i ∈ Finset.range k, (f (a + i) - f (a + i + 1))) = f a - f (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih,
      show a + (k + 1) = a + k + 1 from by ring]
    ring

/-- `Σ_{ℓ=y₀+1}^{M} 1/ℓ² ≤ 1/y₀` (telescoping domination). -/
theorem sum_inv_sq_le {y₀ M : ℕ} (hy₀ : 1 ≤ y₀) :
    (∑ ℓ ∈ Finset.Icc (y₀ + 1) M, (1 : ℝ) / (ℓ : ℝ) ^ 2) ≤ 1 / (y₀ : ℝ) := by
  have hterm : ∀ ℓ ∈ Finset.Icc (y₀ + 1) M,
      (1 : ℝ) / (ℓ : ℝ) ^ 2 ≤ 1 / ((ℓ : ℝ) - 1) - 1 / (ℓ : ℝ) := by
    intro ℓ hℓ
    have hℓ2 : 2 ≤ ℓ := by
      have := (Finset.mem_Icc.mp hℓ).1
      omega
    have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
    have hpos1 : (0 : ℝ) < (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by nlinarith
    have hle : (ℓ : ℝ) * ((ℓ : ℝ) - 1) ≤ (ℓ : ℝ) ^ 2 := by nlinarith
    have heq : (1 : ℝ) / ((ℓ : ℝ) - 1) - 1 / (ℓ : ℝ) =
        1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
      have hne1 : ((ℓ : ℝ) - 1) ≠ 0 := by linarith
      have hne0 : (ℓ : ℝ) ≠ 0 := by linarith
      rw [div_sub_div 1 1 hne1 hne0, mul_comm ((ℓ : ℝ) - 1) (ℓ : ℝ)]
      congr 1
      ring
    rw [heq]
    exact one_div_le_one_div_of_le hpos1 hle
  refine le_trans (Finset.sum_le_sum hterm) ?_
  have hIccIco : Finset.Icc (y₀ + 1) M = Finset.Ico (y₀ + 1) (M + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIccIco, Finset.sum_Ico_eq_sum_range]
  have hcong : (∑ i ∈ Finset.range (M + 1 - (y₀ + 1)),
        (1 / (((y₀ + 1 + i : ℕ) : ℝ) - 1) - 1 / ((y₀ + 1 + i : ℕ) : ℝ))) =
      ∑ i ∈ Finset.range (M + 1 - (y₀ + 1)),
        ((fun n : ℕ => (1 : ℝ) / (n : ℝ)) (y₀ + i) -
          (fun n : ℕ => (1 : ℝ) / (n : ℝ)) (y₀ + i + 1)) := by
    apply Finset.sum_congr rfl
    intro i _
    have hcast : (((y₀ + 1 + i : ℕ) : ℝ) - 1) = ((y₀ + i : ℕ) : ℝ) := by
      have h2 : ((y₀ + 1 + i : ℕ) : ℝ) = ((y₀ + i : ℕ) : ℝ) + 1 := by
        push_cast
        ring
      linarith
    rw [hcast]
    show (1 : ℝ) / ((y₀ + i : ℕ) : ℝ) - (1 : ℝ) / ((y₀ + 1 + i : ℕ) : ℝ) =
      (1 : ℝ) / ((y₀ + i : ℕ) : ℝ) - (1 : ℝ) / ((y₀ + i + 1 : ℕ) : ℝ)
    rw [show y₀ + i + 1 = y₀ + 1 + i from by ring]
  rw [hcong, telescope_sub_eq (fun n : ℕ => (1 : ℝ) / (n : ℝ)) y₀]
  have hnn : (0 : ℝ) ≤ (1 : ℝ) / ((y₀ + (M + 1 - (y₀ + 1)) : ℕ) : ℝ) :=
    one_div_nonneg.mpr (Nat.cast_nonneg _)
  show (1 : ℝ) / ((y₀ : ℕ) : ℝ) - (1 : ℝ) / ((y₀ + (M + 1 - (y₀ + 1)) : ℕ) : ℝ) ≤
    1 / (y₀ : ℝ)
  linarith [hnn]

/-- FinPass primes are sector primes or bad at some prime level > y₀. -/
theorem mem_finPassFour_cases {k : ℤ} {X y₀ p : ℕ} (hp : p ∈ finPassFour k X y₀) :
    sectorTwoFour k p ∨
    (∃ ℓ : ℕ, y₀ < ℓ ∧ ℓ.Prime ∧ ℓ ∣ (p - 1) / 2 ∧
      (4 : ZMod p) ^ (((p - 1) / 2) / ℓ) = 1) ∨
    (∃ ℓ : ℕ, y₀ < ℓ ∧ ℓ.Prime ∧ ℓ ∣ (p - 1) / 2 ∧
      (k : ZMod p) ^ (((p - 1) / 2) / ℓ) = 1) := by
  classical
  obtain ⟨hpIcc, hprime, h4t, hkt, hsmall⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp3, hpX⟩ := Finset.mem_Icc.mp hpIcc
  set t : ℕ := (p - 1) / 2 with htdef
  have ht1 : 1 ≤ t := by omega
  have hodd2t : 2 * t = p - 1 := by
    obtain ⟨u, hu⟩ := hprime.odd_of_ne_two (by omega : p ≠ 2)
    omega
  have hord4 : orderOf (4 : ZMod p) ∣ t := orderOf_dvd_iff_pow_eq_one.mpr h4t
  have hordk : orderOf (k : ZMod p) ∣ t := orderOf_dvd_iff_pow_eq_one.mpr hkt
  have hord4pos : 0 < orderOf (4 : ZMod p) :=
    Nat.pos_of_dvd_of_pos hord4 (by omega)
  have hordkpos : 0 < orderOf (k : ZMod p) :=
    Nat.pos_of_dvd_of_pos hordk (by omega)
  by_cases h4eq : orderOf (4 : ZMod p) = t
  · by_cases hkeq : orderOf (k : ZMod p) = t
    · left
      refine ⟨⟨hprime, by omega, ?_, ?_⟩, ?_⟩
      · intro hdvd
        have hk0 : (k : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr hdvd
        rw [hk0, zero_pow (by omega : t ≠ 0)] at hkt
        haveI : Fact (1 < p) := ⟨by omega⟩
        exact zero_ne_one hkt
      · rw [hkeq, h4eq]
      · show 2 * orderOf (4 : ZMod p) = p - 1
        rw [h4eq]
        exact hodd2t
    · right
      right
      -- j_k = t / ord_k ≥ 2 has a prime factor ℓ with k^{t/ℓ}=1
      have hj1 : t / orderOf (k : ZMod p) ≠ 1 := by
        intro hj
        apply hkeq
        obtain ⟨e, he⟩ := hordk
        rw [he, Nat.mul_div_cancel_left _ hordkpos] at hj
        rw [he, hj, mul_one]
      obtain ⟨ℓ, hℓprime, hℓdvd⟩ := Nat.exists_prime_and_dvd hj1
      have hℓt : ℓ ∣ t := dvd_trans hℓdvd (Nat.div_dvd_of_dvd hordk)
      have hkdvd : orderOf (k : ZMod p) ∣ t / ℓ := by
        obtain ⟨s, hs⟩ := hℓdvd
        have ht_eq : t = ℓ * (orderOf (k : ZMod p) * s) := by
          have h1 : orderOf (k : ZMod p) * (t / orderOf (k : ZMod p)) = t :=
            Nat.mul_div_cancel' hordk
          rw [hs] at h1
          rw [← h1]
          ring
        rw [ht_eq, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hℓprime.ne_zero)]
        exact dvd_mul_right _ _
      have hkpow : (k : ZMod p) ^ (t / ℓ) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp hkdvd
      by_cases hℓy : ℓ ≤ y₀
      · exact absurd ⟨hℓt, hkpow⟩ (hsmall ℓ hℓy hℓprime).2
      · exact ⟨ℓ, by omega, hℓprime, hℓt, hkpow⟩
  · right
    left
    have hj1 : t / orderOf (4 : ZMod p) ≠ 1 := by
      intro hj
      apply h4eq
      obtain ⟨e, he⟩ := hord4
      rw [he, Nat.mul_div_cancel_left _ hord4pos] at hj
      rw [he, hj, mul_one]
    obtain ⟨ℓ, hℓprime, hℓdvd⟩ := Nat.exists_prime_and_dvd hj1
    have hℓt : ℓ ∣ t := dvd_trans hℓdvd (Nat.div_dvd_of_dvd hord4)
    have h4dvd : orderOf (4 : ZMod p) ∣ t / ℓ := by
      obtain ⟨s, hs⟩ := hℓdvd
      have ht_eq : t = ℓ * (orderOf (4 : ZMod p) * s) := by
        have h1 : orderOf (4 : ZMod p) * (t / orderOf (4 : ZMod p)) = t :=
          Nat.mul_div_cancel' hord4
        rw [hs] at h1
        rw [← h1]
        ring
      rw [ht_eq, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hℓprime.ne_zero)]
      exact dvd_mul_right _ _
    have h4pow : (4 : ZMod p) ^ (t / ℓ) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp h4dvd
    by_cases hℓy : ℓ ≤ y₀
    · exact absurd ⟨hℓt, h4pow⟩ (hsmall ℓ hℓy hℓprime).1
    · exact ⟨ℓ, by omega, hℓprime, hℓt, h4pow⟩

/-- **FinPass card bound**: finPass ≤ sector + Σ_{y₀<ℓ≤Z} bad + large bad. -/
theorem finPass_card_le (k : ℤ) (X y₀ : ℕ) :
    ((finPassFour k X y₀).card : ℝ) ≤ ((sectorLeFour k X).card : ℝ) +
      (∑ ℓ ∈ (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
        (ℓ : ℝ) ≤ Real.sqrt X * Real.log X), (badFour k X ℓ : ℝ)) +
      ((largeBadSetFour k X).card : ℝ) := by
  classical
  have hsubset : finPassFour k X y₀ ⊆ sectorLeFour k X ∪
      (((Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
        (ℓ : ℝ) ≤ Real.sqrt X * Real.log X)).biUnion
        (fun ℓ => bad4SetFour k X ℓ ∪ badkSetFour k X ℓ)) ∪
      largeBadSetFour k X := by
    intro p hp
    obtain ⟨hpIcc, hprime, -, -, -⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp3, hpX⟩ := Finset.mem_Icc.mp hpIcc
    rcases mem_finPassFour_cases hp with hsec | hbad4 | hbadk
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (mem_sectorLeFour_iff.mpr ⟨hpX, hsec⟩))
    · obtain ⟨ℓ, hℓgt, hℓprime, hℓdvd, hℓpow⟩ := hbad4
      by_cases hℓZ : (ℓ : ℝ) ≤ Real.sqrt X * Real.log X
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hℓprime, hℓZ⟩, ?_⟩
        · exact le_trans (Nat.le_of_dvd (by omega) hℓdvd) (by omega)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨hpIcc, hprime, hℓdvd, hℓpow⟩)
      · refine Finset.mem_union_right _ ?_
        exact Finset.mem_filter.mpr ⟨hpIcc, hprime, ℓ,
          lt_of_not_ge hℓZ, hℓprime, hℓdvd, Or.inl hℓpow⟩
    · obtain ⟨ℓ, hℓgt, hℓprime, hℓdvd, hℓpow⟩ := hbadk
      by_cases hℓZ : (ℓ : ℝ) ≤ Real.sqrt X * Real.log X
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hℓprime, hℓZ⟩, ?_⟩
        · exact le_trans (Nat.le_of_dvd (by omega) hℓdvd) (by omega)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hpIcc, hprime, hℓdvd, hℓpow⟩)
      · refine Finset.mem_union_right _ ?_
        exact Finset.mem_filter.mpr ⟨hpIcc, hprime, ℓ,
          lt_of_not_ge hℓZ, hℓprime, hℓdvd, Or.inr hℓpow⟩
  have hnat : (finPassFour k X y₀).card ≤ (sectorLeFour k X).card +
      (∑ ℓ ∈ (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
        (ℓ : ℝ) ≤ Real.sqrt X * Real.log X), badFour k X ℓ) +
      (largeBadSetFour k X).card := by
    have hbi : (((Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
          (ℓ : ℝ) ≤ Real.sqrt X * Real.log X)).biUnion
          (fun ℓ => bad4SetFour k X ℓ ∪ badkSetFour k X ℓ)).card ≤
        ∑ ℓ ∈ (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
          (ℓ : ℝ) ≤ Real.sqrt X * Real.log X), badFour k X ℓ :=
      le_trans Finset.card_biUnion_le
        (Finset.sum_le_sum fun ℓ _ => by
          unfold badFour
          exact Finset.card_union_le _ _)
    calc (finPassFour k X y₀).card
        ≤ (sectorLeFour k X ∪
            (((Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
              (ℓ : ℝ) ≤ Real.sqrt X * Real.log X)).biUnion
              (fun ℓ => bad4SetFour k X ℓ ∪ badkSetFour k X ℓ)) ∪
            largeBadSetFour k X).card := Finset.card_le_card hsubset
      _ ≤ (sectorLeFour k X ∪
            (((Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
              (ℓ : ℝ) ≤ Real.sqrt X * Real.log X)).biUnion
              (fun ℓ => bad4SetFour k X ℓ ∪ badkSetFour k X ℓ))).card +
            (largeBadSetFour k X).card := Finset.card_union_le _ _
      _ ≤ ((sectorLeFour k X).card +
            (((Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
              (ℓ : ℝ) ≤ Real.sqrt X * Real.log X)).biUnion
              (fun ℓ => bad4SetFour k X ℓ ∪ badkSetFour k X ℓ)).card) +
            (largeBadSetFour k X).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ ((sectorLeFour k X).card +
            (∑ ℓ ∈ (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
              (ℓ : ℝ) ≤ Real.sqrt X * Real.log X), badFour k X ℓ)) +
            (largeBadSetFour k X).card :=
          Nat.add_le_add_right (Nat.add_le_add_left hbi _) _
  have hcast := (by exact_mod_cast hnat : (((finPassFour k X y₀).card : ℝ)) ≤
    (((sectorLeFour k X).card +
      (∑ ℓ ∈ (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
        (ℓ : ℝ) ≤ Real.sqrt X * Real.log X), badFour k X ℓ) +
      (largeBadSetFour k X).card : ℕ) : ℝ))
  push_cast at hcast
  exact hcast

/-- **Per-prime averaged Chebotarev input (UB)**: bad counts ≪ π(X)/ℓ². -/
def UBPerPrimeHypFour (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ y₀ X₀ : ℕ, 1 ≤ y₀ ∧ ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime →
    y₀ < ℓ → (ℓ : ℝ) ≤ Real.sqrt X * Real.log X →
    (badFour k X ℓ : ℝ) ≤ C * (Nat.primeCounting X : ℝ) / (ℓ : ℝ) ^ 2

/-- **Finite-pass main term**: FinPass density ≥ δ (finite Chebotarev). -/
def FinPassHypFour (k : ℤ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ y₀ X₀ : ℕ, ∀ X ≥ X₀,
    δ * (Nat.primeCounting X : ℝ) ≤ ((finPassFour k X y₀).card : ℝ)

/-- **Large-level tail**: large bad set density → 0 (Φ_d counting). -/
def LargeTailHypFour (k : ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ((largeBadSetFour k X).card : ℝ) ≤ ε * (Nat.primeCounting X : ℝ)

/-- **Packaged UB input**: FinPass main term + per-prime UB + large tail. -/
def SectorUBHypFour (k : ℤ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ y₀ : ℕ, ∃ C : ℝ, 0 < C ∧ 1 ≤ y₀ ∧ C / (y₀ : ℝ) < δ / 4 ∧
    (∃ X₀ : ℕ, ∀ X ≥ X₀,
      δ * (Nat.primeCounting X : ℝ) ≤ ((finPassFour k X y₀).card : ℝ)) ∧
    (∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → y₀ < ℓ →
      (ℓ : ℝ) ≤ Real.sqrt X * Real.log X →
      (badFour k X ℓ : ℝ) ≤ C * (Nat.primeCounting X : ℝ) / (ℓ : ℝ) ^ 2) ∧
    LargeTailHypFour k

/-- **UB ⟹ sector density** (FinPass route; bad-sum via Σ1/ℓ² ≤ 1/y₀). -/
theorem SectorDensityHypFour_of_SectorUBHypFour {k : ℤ}
    (h : SectorUBHypFour k) : SectorDensityHypFour k := by
  classical
  obtain ⟨δ, hδ, y₀, C, hC, hy₀, hCδ, ⟨X₀, hFin⟩, ⟨X₁, hUB⟩, hLarge⟩ := h
  obtain ⟨X₂, hX₂⟩ := hLarge (δ / 4) (by linarith)
  refine ⟨δ / 2, by linarith, max X₀ (max X₁ X₂), fun X hX => ?_⟩
  have hX0 : X ≥ X₀ := le_trans (le_max_left _ _) hX
  have hX1 : X ≥ X₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX2 : X ≥ X₂ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hπnn : (0 : ℝ) ≤ (Nat.primeCounting X : ℝ) := Nat.cast_nonneg _
  have hFinX := hFin X hX0
  have hLargeX := hX₂ X hX2
  have hbadsum : (∑ ℓ ∈ (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
        (ℓ : ℝ) ≤ Real.sqrt X * Real.log X),
        (badFour k X ℓ : ℝ)) ≤ (δ / 4) * (Nat.primeCounting X : ℝ) := by
    have hle1 : (∑ ℓ ∈ (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
          (ℓ : ℝ) ≤ Real.sqrt X * Real.log X), (badFour k X ℓ : ℝ)) ≤
        ∑ ℓ ∈ (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
          (ℓ : ℝ) ≤ Real.sqrt X * Real.log X),
          C * (Nat.primeCounting X : ℝ) / (ℓ : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro ℓ hℓ
      obtain ⟨hℓIcc, hℓprime, hℓZ⟩ := Finset.mem_filter.mp hℓ
      exact hUB X hX1 ℓ hℓprime (Finset.mem_Icc.mp hℓIcc).1 hℓZ
    refine le_trans hle1 ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun ℓ _ _ => by positivity)) ?_
    have heq : ∀ ℓ : ℕ, C * (Nat.primeCounting X : ℝ) / (ℓ : ℝ) ^ 2 =
        (C * (Nat.primeCounting X : ℝ)) * ((1 : ℝ) / (ℓ : ℝ) ^ 2) := by
      intro ℓ
      rw [div_eq_mul_inv, one_div]
    rw [Finset.sum_congr rfl (fun ℓ _ => heq ℓ), ← Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (sum_inv_sq_le hy₀)
      (mul_nonneg hC.le hπnn)) ?_
    have heq2 : C * (Nat.primeCounting X : ℝ) * (1 / (y₀ : ℝ)) =
        (C / (y₀ : ℝ)) * (Nat.primeCounting X : ℝ) := by ring
    rw [heq2]
    exact mul_le_mul_of_nonneg_right hCδ.le hπnn
  have hbound := finPass_card_le k X y₀
  have hsec : (δ / 2) * (Nat.primeCounting X : ℝ) ≤
      ((sectorLeFour k X).card : ℝ) := by
    linarith [hFinX, hbadsum, hLargeX, hbound]
  exact hsec

/-- **UB ⟹ reciprocal divergence** (composed with Phase 39/40 chain). -/
theorem tendsto_sumInvPrimeFour_of_SectorUBHyp {k : ℤ}
    (h : SectorUBHypFour k) :
    Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop :=
  tendsto_sumInvPrimeFour_of_SectorDensityHypFour
    (SectorDensityHypFour_of_SectorUBHypFour h)

end ProofGen.Erdos479
