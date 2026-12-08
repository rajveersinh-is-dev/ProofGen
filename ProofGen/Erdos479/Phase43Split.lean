module

public import ProofGen.Erdos479.Phase42LargeTail

/-!
# Erdős Problem 479: Phase 43 — Complete-Splitting Densities for FinPass

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

**Unconditional identity (proved).** Finite inclusion–exclusion over
prime levels ℓ≤y₀ (no tail):
`FinPass(X) = Σ_{S₄,Sₖ⊆primes≤y₀} (-1)^{|S₄|+|Sₖ|} levelCount(rad S₄, rad Sₖ)`,
via `∩_{ℓ∈S} Bad4_ℓ = {rad(S) ∣ t ∧ 4^{t/rad(S)}=1}` (`radCondEquiv`).

**Named analytic input (open).** `SectorSplitHypFour`: complete-splitting
densities `levelCountFour k X m n ~ c_{m,n}·π(X)` uniformly for m,n≤M,
with `c_{m,n}>0`, plus uniform positivity of the alternating FinPass sum
(δ(y₁) ≥ δ > 0 for all large cutoffs y₁; δ(y₁) ↓ δ_{k,2} > 0).

**Derivation (proved).** SectorSplitHypFour ⟹ FinPassHypFour (finite
ε-management over powerset pairs), hence `SectorChebUBHypFour`
(split densities + intermediate per-prime UB) yields sector density
after discharging the large tail (Phase 42). Split densities themselves
remain **open** — abelian Chebotarev-identity density, absent from Mathlib.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- Bad conditions at all ℓ∈S ⟺ radical conditions (given g^t=1). -/
theorem radCondEquiv {p t : ℕ} (g : ZMod p) (ht : g ^ t = 1)
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ((∀ ℓ ∈ S, ℓ ∣ t ∧ g ^ (t / ℓ) = 1) ↔
      (∏ ℓ ∈ S, ℓ) ∣ t ∧ g ^ (t / (∏ ℓ ∈ S, ℓ)) = 1) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp
  · have hdvd : orderOf g ∣ t := orderOf_dvd_iff_pow_eq_one.mpr ht
    have hdpos : 0 < orderOf g := Nat.pos_of_dvd_of_pos hdvd (by omega)
    obtain ⟨j, hj⟩ := hdvd
    have hjpos : 0 < j := by
      by_contra hj0
      have hjz : j = 0 := by omega
      rw [hjz] at hj
      simp at hj
      exact ht0 hj
    have hℓj : ∀ ℓ ∈ S, (ℓ ∣ t ∧ g ^ (t / ℓ) = 1) ↔ ℓ ∣ j := by
      intro ℓ hℓS
      have hℓprime : ℓ.Prime := hS ℓ hℓS
      constructor
      · rintro ⟨hℓt, hℓpow⟩
        obtain ⟨c, hc⟩ := orderOf_dvd_iff_pow_eq_one.mpr hℓpow
        have h1 : t = ℓ * (orderOf g * c) := by
          have h2 := Nat.div_mul_cancel hℓt
          rw [hc] at h2
          rw [← h2]
          ring
        have h4 : j = ℓ * c := by
          have h5 : orderOf g * (ℓ * c) = orderOf g * j := by
            rw [← hj, h1]
            ring
          exact (Nat.mul_left_cancel hdpos h5).symm
        exact ⟨c, h4⟩
      · intro hℓj'
        obtain ⟨c, hc⟩ := hℓj'
        have hℓt : ℓ ∣ t := by
          rw [hj, hc]
          exact ⟨orderOf g * c, by ring⟩
        refine ⟨hℓt, ?_⟩
        rw [← orderOf_dvd_iff_pow_eq_one]
        have h1 : t / ℓ = orderOf g * c := by
          rw [hj, hc, show orderOf g * (ℓ * c) = ℓ * (orderOf g * c) from by ring,
            Nat.mul_div_cancel_left _ hℓprime.pos]
        rw [h1]
        exact dvd_mul_right _ _
    have hprod_dvd_j : ∀ (hall : ∀ ℓ ∈ S, ℓ ∣ j), (∏ ℓ ∈ S, ℓ) ∣ j := by
      intro hall
      have key : ∀ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) → (∀ ℓ ∈ T, ℓ ∣ j) →
          (∏ ℓ ∈ T, ℓ) ∣ j := by
        intro T
        induction T using Finset.induction with
        | empty =>
          intro _ _
          simp
        | insert a T haS ih =>
          intro hprime hdvd
          rw [Finset.prod_insert haS]
          have hpa : a.Prime := hprime a (Finset.mem_insert_self a T)
          have hprime_dvd_prod : ∀ (U : Finset ℕ), a ∣ ∏ ℓ ∈ U, ℓ →
              ∃ ℓ ∈ U, a ∣ ℓ := by
            intro U
            induction U using Finset.induction with
            | empty =>
              intro hdvd
              simp only [Finset.prod_empty] at hdvd
              have h2 := hpa.two_le
              have h3 := Nat.le_of_dvd (by norm_num) hdvd
              omega
            | insert b U hbS ih2 =>
              intro hdvdU
              rw [Finset.prod_insert hbS] at hdvdU
              rcases (Nat.Prime.dvd_mul hpa).mp hdvdU with h | h
              · exact ⟨b, Finset.mem_insert_self b U, h⟩
              · obtain ⟨ℓ, hℓU, hℓdvd⟩ := ih2 h
                exact ⟨ℓ, Finset.mem_insert_of_mem hℓU, hℓdvd⟩
          apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
          · rw [hpa.coprime_iff_not_dvd]
            intro hdvdprod
            obtain ⟨ℓ, hℓT, hℓdvd⟩ := hprime_dvd_prod T hdvdprod
            have hℓprime : ℓ.Prime := hprime ℓ (Finset.mem_insert_of_mem hℓT)
            have heq : a = ℓ := (Nat.prime_dvd_prime_iff_eq hpa hℓprime).mp hℓdvd
            exact haS (heq ▸ hℓT)
          · exact hdvd a (Finset.mem_insert_self a T)
          · exact ih (fun ℓ hℓ => hprime ℓ (Finset.mem_insert_of_mem hℓ))
              (fun ℓ hℓ => hdvd ℓ (Finset.mem_insert_of_mem hℓ))
      exact key S hS hall
    constructor
    · intro hall
      have hRj : (∏ ℓ ∈ S, ℓ) ∣ j :=
        hprod_dvd_j (fun ℓ hℓS => (hℓj ℓ hℓS).mp (hall ℓ hℓS))
      have hRt : (∏ ℓ ∈ S, ℓ) ∣ t := by
        rw [hj]
        exact dvd_trans hRj ⟨orderOf g, by ring⟩
      refine ⟨hRt, ?_⟩
      rw [← orderOf_dvd_iff_pow_eq_one]
      obtain ⟨c, hc⟩ := hRj
      have h1 : t / (∏ ℓ ∈ S, ℓ) = orderOf g * c := by
        rw [hj, hc, show orderOf g * ((∏ ℓ ∈ S, ℓ) * c) =
          (∏ ℓ ∈ S, ℓ) * (orderOf g * c) from by ring,
          Nat.mul_div_cancel_left _ (Finset.prod_pos (fun ℓ hℓ => (hS ℓ hℓ).pos))]
      rw [h1]
      exact dvd_mul_right _ _
    · rintro ⟨hRt, hpow⟩
      have hdvdR : orderOf g ∣ t / (∏ ℓ ∈ S, ℓ) :=
        orderOf_dvd_iff_pow_eq_one.mpr hpow
      obtain ⟨c, hc⟩ := hdvdR
      have hRj : (∏ ℓ ∈ S, ℓ) ∣ j := by
        have h1 : t = (∏ ℓ ∈ S, ℓ) * (orderOf g * c) := by
          have h2 := Nat.div_mul_cancel hRt
          rw [hc] at h2
          rw [← h2]
          ring
        have h3 : (∏ ℓ ∈ S, ℓ) * c = j := by
          have h4 : orderOf g * ((∏ ℓ ∈ S, ℓ) * c) = orderOf g * j := by
            rw [← hj, h1]
            ring
          exact Nat.mul_left_cancel hdpos h4
        exact ⟨c, h3.symm⟩
      intro ℓ hℓS
      exact (hℓj ℓ hℓS).mpr (dvd_trans (Finset.dvd_prod_of_mem _ hℓS) hRj)

/-- Powerset expansion of ∏(1-f). -/
theorem prod_one_sub_eq_sum_powerset {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ ℓ ∈ s, (1 - f ℓ)) =
      ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * ∏ ℓ ∈ t, f ℓ := by
  calc (∏ ℓ ∈ s, (1 - f ℓ)) = ∏ ℓ ∈ s, (-(f ℓ) + 1) := by
        apply Finset.prod_congr rfl
        intro ℓ _
        ring
    _ = ∑ t ∈ s.powerset, (∏ ℓ ∈ t, -(f ℓ)) * ∏ ℓ ∈ s \ t, (1 : ℤ) :=
        Finset.prod_add _ _ _
    _ = ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * ∏ ℓ ∈ t, f ℓ := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.prod_const_one, mul_one,
          show (∏ ℓ ∈ t, -(f ℓ)) = ∏ ℓ ∈ t, (-1 : ℤ) * f ℓ from
            Finset.prod_congr rfl (fun ℓ _ => (neg_one_mul _).symm),
          Finset.prod_mul_distrib, Finset.prod_const]

/-- Per-prime FinPass indicator as finite inclusion–exclusion sum. -/
theorem finPass_indicator_eq {k : ℤ} {X y₀ p : ℕ} (hp3 : 3 ≤ p) (hpX : p ≤ X) :
    (if p ∈ finPassFour k X y₀ then (1 : ℤ) else 0) =
    ∑ S4 ∈ ((Finset.Icc 2 y₀).filter Nat.Prime).powerset,
    ∑ Sk ∈ ((Finset.Icc 2 y₀).filter Nat.Prime).powerset,
      (-1 : ℤ) ^ (S4.card + Sk.card) *
      (if p.Prime ∧ (∏ ℓ ∈ S4, ℓ) ∣ (p - 1) / 2 ∧ (∏ ℓ ∈ Sk, ℓ) ∣ (p - 1) / 2 ∧
        (4 : ZMod p) ^ (((p - 1) / 2) / (∏ ℓ ∈ S4, ℓ)) = 1 ∧
        (k : ZMod p) ^ (((p - 1) / 2) / (∏ ℓ ∈ Sk, ℓ)) = 1 then (1 : ℤ) else 0) := by
  classical
  set t : ℕ := (p - 1) / 2 with htdef
  have ht1 : 1 ≤ t := by omega
  by_cases hprime : p.Prime
  · by_cases hbase : (4 : ZMod p) ^ t = 1 ∧ (k : ZMod p) ^ t = 1
    · obtain ⟨h4t, hkt⟩ := hbase
      have hmem : p ∈ finPassFour k X y₀ ↔
          ∀ ℓ ∈ ((Finset.Icc 2 y₀).filter Nat.Prime), ¬ (ℓ ∣ t ∧ (4 : ZMod p) ^ (t / ℓ) = 1) ∧
            ¬ (ℓ ∣ t ∧ (k : ZMod p) ^ (t / ℓ) = 1) := by
        constructor
        · intro h
          obtain ⟨-, -, -, -, hsmall⟩ := Finset.mem_filter.mp h
          intro ℓ hℓP
          obtain ⟨hℓIcc, hℓprime⟩ := Finset.mem_filter.mp hℓP
          obtain ⟨hℓ2, hℓy⟩ := Finset.mem_Icc.mp hℓIcc
          exact hsmall ℓ hℓy hℓprime
        · intro hsmall
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hpX⟩, hprime,
            h4t, hkt, ?_⟩
          intro ℓ hℓy hℓprime
          exact hsmall ℓ (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hℓprime.two_le, hℓy⟩, hℓprime⟩)
      -- indicator of membership = product form
      have hprod_eq : (if p ∈ finPassFour k X y₀ then (1 : ℤ) else 0) =
          (∏ ℓ ∈ ((Finset.Icc 2 y₀).filter Nat.Prime), (1 - (if ℓ ∣ t ∧ (4 : ZMod p) ^ (t / ℓ) = 1 then (1 : ℤ) else 0))) *
          (∏ ℓ ∈ ((Finset.Icc 2 y₀).filter Nat.Prime), (1 - (if ℓ ∣ t ∧ (k : ZMod p) ^ (t / ℓ) = 1 then (1 : ℤ) else 0))) := by
        by_cases hall : ∀ ℓ ∈ ((Finset.Icc 2 y₀).filter Nat.Prime), ¬ (ℓ ∣ t ∧ (4 : ZMod p) ^ (t / ℓ) = 1) ∧
            ¬ (ℓ ∣ t ∧ (k : ZMod p) ^ (t / ℓ) = 1)
        · rw [if_pos (hmem.mpr hall)]
          rw [Finset.prod_eq_one (fun ℓ hℓ => by
            rw [if_neg (hall ℓ hℓ).1]; simp),
            Finset.prod_eq_one (fun ℓ hℓ => by
            rw [if_neg (hall ℓ hℓ).2]; simp)]
          simp
        · rw [if_neg (fun h => hall (hmem.mp h))]
          push Not at hall
          obtain ⟨ℓ, hℓS, hbad⟩ := hall
          by_cases hA : ℓ ∣ t ∧ (4 : ZMod p) ^ (t / ℓ) = 1
          · have h0 : (∏ ℓ ∈ ((Finset.Icc 2 y₀).filter Nat.Prime),
                (1 - (if ℓ ∣ t ∧ (4 : ZMod p) ^ (t / ℓ) = 1 then (1 : ℤ) else 0))) = 0 := by
              apply Finset.prod_eq_zero hℓS
              rw [if_pos hA]
              simp
            rw [h0]
            simp
          · have h0 : (∏ ℓ ∈ ((Finset.Icc 2 y₀).filter Nat.Prime),
                (1 - (if ℓ ∣ t ∧ (k : ZMod p) ^ (t / ℓ) = 1 then (1 : ℤ) else 0))) = 0 := by
              apply Finset.prod_eq_zero hℓS
              rw [if_pos (hbad (fun hℓt h4eq => hA ⟨hℓt, h4eq⟩))]
              simp
            rw [h0]
            simp
      rw [hprod_eq, prod_one_sub_eq_sum_powerset, prod_one_sub_eq_sum_powerset,
        Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro S4 hS4
      apply Finset.sum_congr rfl
      intro Sk hSk
      have hS4sub : S4 ⊆ ((Finset.Icc 2 y₀).filter Nat.Prime) := Finset.mem_powerset.mp hS4
      have hSksub : Sk ⊆ ((Finset.Icc 2 y₀).filter Nat.Prime) := Finset.mem_powerset.mp hSk
      have hprimeS4 : ∀ ℓ ∈ S4, ℓ.Prime :=
        fun ℓ hℓ => (Finset.mem_filter.mp (hS4sub hℓ)).2
      have hprimeSk : ∀ ℓ ∈ Sk, ℓ.Prime :=
        fun ℓ hℓ => (Finset.mem_filter.mp (hSksub hℓ)).2
      have hprod4 : (∏ ℓ ∈ S4, (if ℓ ∣ t ∧ (4 : ZMod p) ^ (t / ℓ) = 1 then (1 : ℤ) else 0)) =
          if (∏ ℓ ∈ S4, ℓ) ∣ t ∧ (4 : ZMod p) ^ (t / (∏ ℓ ∈ S4, ℓ)) = 1 then (1 : ℤ) else 0 := by
        by_cases hallR : (∏ ℓ ∈ S4, ℓ) ∣ t ∧ (4 : ZMod p) ^ (t / (∏ ℓ ∈ S4, ℓ)) = 1
        · rw [if_pos hallR]
          exact Finset.prod_eq_one (fun ℓ hℓ =>
            if_pos ((radCondEquiv (4 : ZMod p) h4t hprimeS4).mpr hallR ℓ hℓ))
        · rw [if_neg hallR]
          have hna : ¬ ∀ ℓ ∈ S4, ℓ ∣ t ∧ (4 : ZMod p) ^ (t / ℓ) = 1 :=
            fun hall => hallR ((radCondEquiv (4 : ZMod p) h4t hprimeS4).mp hall)
          push Not at hna
          obtain ⟨ℓ, hℓS, hℓbad⟩ := hna
          exact Finset.prod_eq_zero hℓS (if_neg (fun h => hℓbad h.1 h.2))
      have hprodk : (∏ ℓ ∈ Sk, (if ℓ ∣ t ∧ (k : ZMod p) ^ (t / ℓ) = 1 then (1 : ℤ) else 0)) =
          if (∏ ℓ ∈ Sk, ℓ) ∣ t ∧ (k : ZMod p) ^ (t / (∏ ℓ ∈ Sk, ℓ)) = 1 then (1 : ℤ) else 0 := by
        by_cases hallR : (∏ ℓ ∈ Sk, ℓ) ∣ t ∧ (k : ZMod p) ^ (t / (∏ ℓ ∈ Sk, ℓ)) = 1
        · rw [if_pos hallR]
          exact Finset.prod_eq_one (fun ℓ hℓ =>
            if_pos ((radCondEquiv (k : ZMod p) hkt hprimeSk).mpr hallR ℓ hℓ))
        · rw [if_neg hallR]
          have hna : ¬ ∀ ℓ ∈ Sk, ℓ ∣ t ∧ (k : ZMod p) ^ (t / ℓ) = 1 :=
            fun hall => hallR ((radCondEquiv (k : ZMod p) hkt hprimeSk).mp hall)
          push Not at hna
          obtain ⟨ℓ, hℓS, hℓbad⟩ := hna
          exact Finset.prod_eq_zero hℓS (if_neg (fun h => hℓbad h.1 h.2))
      rw [hprod4, hprodk, pow_add]
      by_cases hA : (∏ ℓ ∈ S4, ℓ) ∣ t ∧ (4 : ZMod p) ^ (t / (∏ ℓ ∈ S4, ℓ)) = 1 <;>
        by_cases hB : (∏ ℓ ∈ Sk, ℓ) ∣ t ∧ (k : ZMod p) ^ (t / (∏ ℓ ∈ Sk, ℓ)) = 1 <;>
        simp only [hprime, hA, hB, if_true, if_false, true_and, and_true, false_and,
          and_false, mul_one, mul_zero, zero_mul] <;> try ring <;>
          rw [if_neg (fun h => by
            rcases h with ⟨h1, h2, h3, h4⟩
            tauto)] <;> ring
    · have hmem : p ∉ finPassFour k X y₀ := by
        intro h
        exact hbase ⟨(Finset.mem_filter.mp h).2.2.1, (Finset.mem_filter.mp h).2.2.2.1⟩
      rw [if_neg hmem]
      symm
      apply Finset.sum_eq_zero
      intro S4 _
      apply Finset.sum_eq_zero
      intro Sk _
      have hkey : ∀ (g : ZMod p) (m : ℕ), m ∣ t → g ^ (t / m) = 1 → g ^ t = 1 := by
        intro g m hm hg
        rw [← Nat.div_mul_cancel hm, pow_mul, hg, one_pow]
      have hcondfalse : ¬ (p.Prime ∧ (∏ ℓ ∈ S4, ℓ) ∣ t ∧ (∏ ℓ ∈ Sk, ℓ) ∣ t ∧
          (4 : ZMod p) ^ (t / (∏ ℓ ∈ S4, ℓ)) = 1 ∧
          (k : ZMod p) ^ (t / (∏ ℓ ∈ Sk, ℓ)) = 1) := by
        intro h
        exact hbase ⟨hkey (4 : ZMod p) _ h.2.1 h.2.2.2.1,
          hkey (k : ZMod p) _ h.2.2.1 h.2.2.2.2⟩
      simp [hcondfalse]
  · have hmem : p ∉ finPassFour k X y₀ :=
      fun h => hprime (Finset.mem_filter.mp h).2.1
    rw [if_neg hmem]
    symm
    apply Finset.sum_eq_zero
    intro S4 _
    apply Finset.sum_eq_zero
    intro Sk _
    simp [hprime]

/-- **FinPass finite inclusion–exclusion identity (unconditional).** -/
theorem finPassCard_eq_sum_split {k : ℤ} (X y₀ : ℕ) :
    ((finPassFour k X y₀).card : ℤ) =
    ∑ S4 ∈ ((Finset.Icc 2 y₀).filter Nat.Prime).powerset,
    ∑ Sk ∈ ((Finset.Icc 2 y₀).filter Nat.Prime).powerset,
      (-1 : ℤ) ^ (S4.card + Sk.card) *
      (levelCountFour k X (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) : ℤ) := by
  classical
  have hcard : ((finPassFour k X y₀).card : ℤ) =
      ∑ p ∈ Finset.Icc 3 X, (if p ∈ finPassFour k X y₀ then (1 : ℤ) else 0) := by
    unfold finPassFour
    have h := congrArg (Nat.cast (R := ℤ))
      (Finset.card_filter (s := Finset.Icc 3 X)
        (p := fun p => p.Prime ∧ (4 : ZMod p) ^ ((p - 1) / 2) = 1 ∧
          (k : ZMod p) ^ ((p - 1) / 2) = 1 ∧
          ∀ ℓ ≤ y₀, ℓ.Prime →
            ¬ (ℓ ∣ (p - 1) / 2 ∧ (4 : ZMod p) ^ (((p - 1) / 2) / ℓ) = 1) ∧
            ¬ (ℓ ∣ (p - 1) / 2 ∧ (k : ZMod p) ^ (((p - 1) / 2) / ℓ) = 1)))
    push_cast at h
    rw [h]
    apply Finset.sum_congr rfl
    intro p hpIcc
    simp only [Finset.mem_filter, hpIcc, true_and]
  rw [hcard]
  have hstep : ∀ p ∈ Finset.Icc 3 X,
      (if p ∈ finPassFour k X y₀ then (1 : ℤ) else 0) =
      ∑ S4 ∈ ((Finset.Icc 2 y₀).filter Nat.Prime).powerset,
      ∑ Sk ∈ ((Finset.Icc 2 y₀).filter Nat.Prime).powerset,
        (-1 : ℤ) ^ (S4.card + Sk.card) *
        (if p.Prime ∧ (∏ ℓ ∈ S4, ℓ) ∣ (p - 1) / 2 ∧ (∏ ℓ ∈ Sk, ℓ) ∣ (p - 1) / 2 ∧
          (4 : ZMod p) ^ (((p - 1) / 2) / (∏ ℓ ∈ S4, ℓ)) = 1 ∧
          (k : ZMod p) ^ (((p - 1) / 2) / (∏ ℓ ∈ Sk, ℓ)) = 1 then (1 : ℤ) else 0) := by
    intro p hp
    obtain ⟨hp3, hpX⟩ := Finset.mem_Icc.mp hp
    exact finPass_indicator_eq hp3 hpX
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S4 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro Sk _
  have hlevel : (levelCountFour k X (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) : ℤ) =
      ∑ p ∈ Finset.Icc 3 X,
        (if p.Prime ∧ (∏ ℓ ∈ S4, ℓ) ∣ (p - 1) / 2 ∧ (∏ ℓ ∈ Sk, ℓ) ∣ (p - 1) / 2 ∧
          (4 : ZMod p) ^ (((p - 1) / 2) / (∏ ℓ ∈ S4, ℓ)) = 1 ∧
          (k : ZMod p) ^ (((p - 1) / 2) / (∏ ℓ ∈ Sk, ℓ)) = 1 then (1 : ℤ) else 0) := by
    unfold levelCountFour
    have h := congrArg (Nat.cast (R := ℤ))
      (Finset.card_filter (s := Finset.Icc 3 X)
        (p := fun p => p.Prime ∧ (∏ ℓ ∈ S4, ℓ) ∣ (p - 1) / 2 ∧
          (∏ ℓ ∈ Sk, ℓ) ∣ (p - 1) / 2 ∧
          (4 : ZMod p) ^ (((p - 1) / 2) / (∏ ℓ ∈ S4, ℓ)) = 1 ∧
          (k : ZMod p) ^ (((p - 1) / 2) / (∏ ℓ ∈ Sk, ℓ)) = 1))
    push_cast at h
    exact h
  rw [hlevel, Finset.mul_sum]

/-- **Complete-splitting density hypothesis**: level counts have positive
densities `c_{m,n}` uniformly on finite ranges, and the FinPass
alternating sum stays ≥δ>0 at all large cutoffs. -/
def SectorSplitHypFour (k : ℤ) : Prop :=
  ∃ c : ℕ → ℕ → ℝ, (∀ m n, 1 ≤ m → 1 ≤ n → 0 < c m n) ∧
  (∀ M : ℕ, ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ m ≤ M, ∀ n ≤ M,
    |(levelCountFour k X m n : ℝ) - c m n * (Nat.primeCounting X : ℝ)| ≤
      ε * (Nat.primeCounting X : ℝ)) ∧
  (∃ δ : ℝ, 0 < δ ∧ ∃ y₀s : ℕ, 1 ≤ y₀s ∧ ∀ y₁ ≥ y₀s, δ ≤
    ∑ S4 ∈ ((Finset.Icc 2 y₁).filter Nat.Prime).powerset,
    ∑ Sk ∈ ((Finset.Icc 2 y₁).filter Nat.Prime).powerset,
      (-1 : ℝ) ^ (S4.card + Sk.card) * c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ))

/-- **Split densities ⟹ FinPass lower bound** at every large cutoff. -/
theorem finPass_lower_bound_of_SectorSplitHypFour {k : ℤ}
    (h : SectorSplitHypFour k) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ y₀s : ℕ, 1 ≤ y₀s ∧ ∀ y₁ ≥ y₀s, ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (δ / 2) * (Nat.primeCounting X : ℝ) ≤
        ((finPassFour k X y₁).card : ℝ) := by
  classical
  obtain ⟨c, hcpos, hlim, δ, hδ, y₀s, hy₀s, hδsum⟩ := h
  refine ⟨δ, hδ, y₀s, hy₀s, fun y₁ hy₁ => ?_⟩
  set Pset : Finset ℕ := (Finset.Icc 2 y₁).filter Nat.Prime with hPdef
  set M : ℕ := ∏ ℓ ∈ Pset, ℓ with hMdef
  have hMpos : 0 < M := Finset.prod_pos (fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2.pos)
  have hradle : ∀ S ∈ Pset.powerset, ∏ ℓ ∈ S, ℓ ≤ M := by
    intro S hS
    have hdvd : (∏ ℓ ∈ S, ℓ) ∣ M :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hS)
    exact Nat.le_of_dvd hMpos hdvd
  obtain ⟨X₀, hX₀⟩ := hlim M (δ / (2 * (2 : ℝ) ^ (2 * Pset.card))) (by positivity)
  refine ⟨X₀, fun X hX => ?_⟩
  have hπnn : (0 : ℝ) ≤ (Nat.primeCounting X : ℝ) := Nat.cast_nonneg _
  have hidR : ((finPassFour k X y₁).card : ℝ) =
      ∑ S4 ∈ Pset.powerset, ∑ Sk ∈ Pset.powerset,
        (-1 : ℝ) ^ (S4.card + Sk.card) *
          (levelCountFour k X (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) : ℝ) := by
    have h2 := congrArg (Int.cast (R := ℝ)) (finPassCard_eq_sum_split (k := k) X y₁)
    push_cast at h2
    exact h2
  have hsplit : ((finPassFour k X y₁).card : ℝ) =
      (∑ S4 ∈ Pset.powerset, ∑ Sk ∈ Pset.powerset,
        (-1 : ℝ) ^ (S4.card + Sk.card) *
          (c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) * (Nat.primeCounting X : ℝ))) +
      (∑ S4 ∈ Pset.powerset, ∑ Sk ∈ Pset.powerset,
        (-1 : ℝ) ^ (S4.card + Sk.card) *
          ((levelCountFour k X (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) : ℝ) -
            c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) * (Nat.primeCounting X : ℝ))) := by
    rw [hidR, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S4 _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro Sk _
    ring
  have hmain : (∑ S4 ∈ Pset.powerset, ∑ Sk ∈ Pset.powerset,
        (-1 : ℝ) ^ (S4.card + Sk.card) *
          (c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) * (Nat.primeCounting X : ℝ))) =
      (∑ S4 ∈ Pset.powerset, ∑ Sk ∈ Pset.powerset,
        (-1 : ℝ) ^ (S4.card + Sk.card) * c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ)) *
        (Nat.primeCounting X : ℝ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S4 _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro Sk _
    ring
  have herr : |(∑ S4 ∈ Pset.powerset, ∑ Sk ∈ Pset.powerset,
        (-1 : ℝ) ^ (S4.card + Sk.card) *
          ((levelCountFour k X (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) : ℝ) -
            c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) * (Nat.primeCounting X : ℝ)))| ≤
      (δ / 2) * (Nat.primeCounting X : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc (∑ S4 ∈ Pset.powerset, |∑ Sk ∈ Pset.powerset,
          (-1 : ℝ) ^ (S4.card + Sk.card) *
            ((levelCountFour k X (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) : ℝ) -
              c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) * (Nat.primeCounting X : ℝ))|)
        ≤ ∑ S4 ∈ Pset.powerset, ∑ Sk ∈ Pset.powerset,
            (δ / (2 * (2 : ℝ) ^ (2 * Pset.card))) * (Nat.primeCounting X : ℝ) := by
          apply Finset.sum_le_sum
          intro S4 hS4
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          apply Finset.sum_le_sum
          intro Sk hSk
          have h1 := hX₀ X hX (∏ ℓ ∈ S4, ℓ) (hradle S4 hS4)
            (∏ ℓ ∈ Sk, ℓ) (hradle Sk hSk)
          have h2 : |(-1 : ℝ) ^ (S4.card + Sk.card) *
              ((levelCountFour k X (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) : ℝ) -
                c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) * (Nat.primeCounting X : ℝ))| =
              |(levelCountFour k X (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) : ℝ) -
                c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) * (Nat.primeCounting X : ℝ)| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          rw [h2]
          exact h1
      _ = (δ / 2) * (Nat.primeCounting X : ℝ) := by
          have hne : ((2 : ℝ) ^ (2 * Pset.card)) ≠ 0 := pow_ne_zero _ (by norm_num)
          have hpow2 : (2 : ℝ) ^ Pset.card * (2 : ℝ) ^ Pset.card =
              (2 : ℝ) ^ (2 * Pset.card) := by
            rw [← pow_add]
            congr 1
            ring
          simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
          push_cast
          rw [← mul_assoc, hpow2]
          field_simp
  have hδle := hδsum y₁ hy₁
  have hge : δ * (Nat.primeCounting X : ℝ) ≤
      (∑ S4 ∈ Pset.powerset, ∑ Sk ∈ Pset.powerset,
        (-1 : ℝ) ^ (S4.card + Sk.card) * c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ)) *
        (Nat.primeCounting X : ℝ) :=
    mul_le_mul_of_nonneg_right hδle hπnn
  have herr2 := (abs_le.mp herr).1
  rw [hsplit, hmain]
  linarith [hge, herr2]

/-- **Chebotarev package**: split densities + intermediate per-prime UB. -/
def SectorChebUBHypFour (k : ℤ) : Prop :=
  SectorSplitHypFour k ∧
  (∃ C : ℝ, 0 < C ∧ ∃ y₀ X₀ : ℕ, 1 ≤ y₀ ∧ ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime →
    y₀ < ℓ → (ℓ : ℝ) ≤ Real.sqrt X * Real.log X →
    (badFour k X ℓ : ℝ) ≤ C * (Nat.primeCounting X : ℝ) / (ℓ : ℝ) ^ 2)

/-- **Sector density from split densities + UB** (large tail discharged). -/
theorem SectorDensityHypFour_of_SectorChebUBHypFour {k : ℤ}
    (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (h : SectorChebUBHypFour k) :
    SectorDensityHypFour k := by
  classical
  obtain ⟨hsplit, C, hC, y₀u, X₀u, hy₀u, hUB⟩ := h
  obtain ⟨δ, hδ, y₀s, hy₀s, hfinLB⟩ :=
    finPass_lower_bound_of_SectorSplitHypFour hsplit
  set y₀ : ℕ := max y₀s (max y₀u (⌈8 * C / δ⌉₊ + 1)) with hy₀def
  have hy₀1 : 1 ≤ y₀ := le_trans hy₀s (le_max_left _ _)
  have hy₀s_le : y₀s ≤ y₀ := le_max_left _ _
  have hy₀u_le : y₀u ≤ y₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCδ : C / (y₀ : ℝ) < (δ / 2) / 4 := by
    have hy₀pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast (by omega : 0 < y₀)
    have hgt : (8 * C / δ) < (y₀ : ℝ) := by
      have h1 : (8 * C / δ) ≤ (⌈8 * C / δ⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈8 * C / δ⌉₊ + 1 : ℕ) : ℝ) ≤ (y₀ : ℝ) := by
        rw [hy₀def]
        exact_mod_cast le_trans (le_max_right y₀u _) (le_max_right y₀s _)
      have h3 : (8 * C / δ) < ((⌈8 * C / δ⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [h1]
      linarith [h2, h3]
    rw [div_lt_iff₀ hy₀pos]
    have h4 : 8 * C < (y₀ : ℝ) * δ := by
      have := (div_lt_iff₀ hδ).mp hgt
      linarith [this]
    nlinarith [h4]
  obtain ⟨X₀fin, hfin⟩ := hfinLB y₀ hy₀s_le
  exact SectorDensityHypFour_of_SectorUBHypFour' hk1 hkm1
    ⟨δ / 2, by linarith, y₀, C, hC, hy₀1, hCδ, ⟨X₀fin, hfin⟩,
      ⟨X₀u, fun X hX ℓ hℓprime hℓgt hℓZ =>
        hUB X hX ℓ hℓprime (lt_of_le_of_lt hy₀u_le hℓgt) hℓZ⟩⟩

end ProofGen.Erdos479