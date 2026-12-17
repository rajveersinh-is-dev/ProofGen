module

public import ProofGen.Erdos479.Phase45Isolation
public import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Erdős Problem 479: Phase 46 — ζ_K Euler Product over Rational Primes

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

**Step 2 of the Dedekind-zeta route (proved).** For a number field K and
`Re s > 1`:
- `idealCountMul`: ideal counting function is multiplicative on coprime
  arguments (unique factorization of ideals, split by rational primes below).
- Summability of `‖a(n)·n^{-s}‖` from ideal-counting asymptotics
  (`NumberField.Ideal.tendsto_norm_le_div_atTop`).
- **Rational Euler product**: `dedekindZeta K s =
  ∏' (p : Primes), ∑' e, a(p^e)·(p^e)^{-s}` via Mathlib's
  `EulerProduct.eulerProduct_tprod`.

Remaining for PIT: local factor identity over prime ideals, analytic
continuation + nonvanishing (Phase 44 S1 roadmap), Λ_K + Wiener–Ikehara.
K_{m,n} construction audited separately (S1).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

variable (K : Type*) [Field K] [NumberField K]

/-- Ideal counting function: #{ideals of norm n} as a complex number. -/
noncomputable def idealCount (n : ℕ) : ℂ :=
  (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)

/-- dedekindZeta as a tsum of ideal-count terms. -/
theorem dedekindZeta_eq_tsum (s : ℂ) :
    NumberField.dedekindZeta K s =
      ∑' n : ℕ, (if n = 0 then (0 : ℂ) else idealCount K n * (n : ℂ) ^ (-s)) := by
  unfold NumberField.dedekindZeta LSeries idealCount
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term]
  · simp only [LSeries.term, hn, if_false, Complex.cpow_neg, div_eq_mul_inv]

/-- (factors I).prod = I for nonzero ideals. -/
theorem prod_factors_eq {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (UniqueFactorizationMonoid.factors I).prod = I := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hI
  have hu1 : (u : Ideal (𝓞 K)) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
  calc (UniqueFactorizationMonoid.factors I).prod
      = (UniqueFactorizationMonoid.factors I).prod * ⊤ := (Ideal.mul_top _).symm
    _ = I := by rw [← hu1]; exact hu

/-- Prime factors of an ideal are nonzero prime ideals. -/
theorem factors_prime {I : Ideal (𝓞 K)} {𝔭 : Ideal (𝓞 K)}
    (h𝔭 : 𝔭 ∈ UniqueFactorizationMonoid.factors I) :
    𝔭.IsPrime ∧ 𝔭 ≠ ⊥ := by
  have hirr : Irreducible 𝔭 :=
    UniqueFactorizationMonoid.irreducible_of_factor 𝔭 h𝔭
  refine ⟨Ideal.isPrime_of_prime
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr), ?_⟩
  intro hbot
  subst hbot
  obtain ⟨-, hfac⟩ := hirr
  have h2 := hfac (show (⊥ : Ideal (𝓞 K)) = ⊥ * ⊥ by simp)
  rcases h2 with h | h <;> exact bot_ne_top (Ideal.isUnit_iff.mp h)

/-- absNorm over prime factors. -/
theorem hfac_absNorm {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    Ideal.absNorm I =
      ((UniqueFactorizationMonoid.factors I).map Ideal.absNorm).prod := by
  have h := congrArg Ideal.absNorm (prod_factors_eq K hI).symm
  rwa [map_multiset_prod] at h

/-- Multiset factorization of a product. -/
theorem factorization_multiset_prod {s : Multiset ℕ} (hs : ∀ x ∈ s, x ≠ 0) :
    s.prod.factorization = (s.map (fun x => x.factorization)).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, x ≠ 0 := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      Nat.factorization_mul ha (Multiset.prod_ne_zero (fun hx0 => hs' 0 hx0 rfl)),
      ih hs']

/-- Applied multiset sum of factorizations. -/
theorem multiset_sum_factorization_apply (s : Multiset (Ideal (𝓞 K))) (q : ℕ) :
    (((s.map (fun 𝔭 => (Ideal.absNorm 𝔭).factorization)).sum) q) =
      ((s.map (fun 𝔭 => (Ideal.absNorm 𝔭).factorization q)).sum) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply, ih]

/-- Divisibility of the d-part norm by prime factorization exponents. -/
theorem absNorm_part_dvd {d e : ℕ} (hde : Nat.Coprime d e) {I : Ideal (𝓞 K)}
    (hI : I ≠ ⊥) (hdvd : Ideal.absNorm I ∣ d * e) :
    ((UniqueFactorizationMonoid.factors I).filter
        (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) ∣ d)).prod.absNorm ∣ d := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    have he1 : e = 1 := by simpa using hde
    subst he1
    rw [Multiset.filter_eq_self.mpr (fun 𝔭 _ => dvd_zero _), map_multiset_prod,
      ← hfac_absNorm K hI]
    exact dvd_zero _
  · by_cases he0 : e = 0
    · subst he0
      have hd1 : d = 1 := by simpa using hde
      subst hd1
      have hempty : (UniqueFactorizationMonoid.factors I).filter
          (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) ∣ 1) = 0 := by
        apply Multiset.filter_eq_nil.mpr
        intro 𝔭 h𝔭
        obtain ⟨hprime, hnebot⟩ := factors_prime K h𝔭
        haveI : 𝔭.IsPrime := hprime
        haveI : NeZero 𝔭 := ⟨hnebot⟩
        exact (Nat.absNorm_under_prime 𝔭).not_dvd_one
      rw [hempty]
      simp
    · have hterm_eq : ∀ 𝔭 ∈ UniqueFactorizationMonoid.factors I, ∀ q : ℕ,
          (Ideal.absNorm 𝔭).factorization q =
            if Ideal.absNorm (𝔭.under ℤ) = q then 𝔭.inertiaDeg ℤ else 0 := by
        intro 𝔭 h𝔭 q
        obtain ⟨hprime, hnebot⟩ := factors_prime K h𝔭
        haveI : 𝔭.IsPrime := hprime
        haveI : NeZero 𝔭 := ⟨hnebot⟩
        have hSprime : (Ideal.absNorm (𝔭.under ℤ)).Prime :=
          Nat.absNorm_under_prime 𝔭
        haveI : 𝔭.LiesOver (Ideal.span {(Ideal.absNorm (𝔭.under ℤ) : ℤ)}) :=
          ⟨Int.ideal_span_absNorm_eq_self (𝔭.under ℤ)⟩
        have hpow : Ideal.absNorm 𝔭 =
            (Ideal.absNorm (𝔭.under ℤ)) ^ (𝔭.inertiaDeg ℤ) :=
          (Ideal.pow_inertiaDeg (p := Ideal.absNorm (𝔭.under ℤ)) (P := 𝔭)).symm
        rw [hpow, Nat.factorization_pow, Finsupp.smul_apply, hSprime.factorization,
          Finsupp.single_apply]
        by_cases hq : Ideal.absNorm (𝔭.under ℤ) = q <;> simp [hq]
      have hfact_part : ∀ q : ℕ,
          (Ideal.absNorm (((UniqueFactorizationMonoid.factors I).filter
            (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) ∣ d)).prod)).factorization q =
            (((UniqueFactorizationMonoid.factors I).filter
              (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) ∣ d)).map
              (fun 𝔭 => (Ideal.absNorm 𝔭).factorization)).sum q := by
        intro q
        rw [map_multiset_prod, factorization_multiset_prod (fun x hx => by
          obtain ⟨𝔭, h𝔭, rfl⟩ := Multiset.mem_map.mp hx
          obtain ⟨hprime, hnebot⟩ := factors_prime K (Multiset.mem_filter.mp h𝔭).1
          have := absNorm_prime_ge_two K hprime hnebot
          omega)]
        simp only [Multiset.map_map, Function.comp_apply]
      have hfact_all : ∀ q : ℕ,
          (Ideal.absNorm I).factorization q =
            (((UniqueFactorizationMonoid.factors I).map
              (fun 𝔭 => (Ideal.absNorm 𝔭).factorization)).sum) q := by
        intro q
        rw [hfac_absNorm K hI, factorization_multiset_prod (fun x hx => by
          obtain ⟨𝔭, h𝔭, rfl⟩ := Multiset.mem_map.mp hx
          obtain ⟨hprime, hnebot⟩ := factors_prime K h𝔭
          have := absNorm_prime_ge_two K hprime hnebot
          omega)]
        simp only [Multiset.map_map, Function.comp_apply]
      rw [← Nat.factorization_le_iff_dvd (by
        rw [map_multiset_prod]
        exact Multiset.prod_ne_zero (fun hx0 => by
          obtain ⟨𝔭, h𝔭, habs⟩ := Multiset.mem_map.mp hx0
          obtain ⟨hprime, hnebot⟩ :=
            factors_prime K (Multiset.mem_filter.mp h𝔭).1
          have := absNorm_prime_ge_two K hprime hnebot
          omega)) (by simpa using hd0)]
      intro q
      rw [hfact_part q]
      by_cases hqprime : q.Prime
      · by_cases hqd : q ∣ d
        · have hsum_le : ((((UniqueFactorizationMonoid.factors I).filter
                (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) ∣ d)).map
                (fun 𝔭 => (Ideal.absNorm 𝔭).factorization)).sum) q ≤
              (((UniqueFactorizationMonoid.factors I).map
                (fun 𝔭 => (Ideal.absNorm 𝔭).factorization)).sum) q := by
            have h1 : ∀ 𝔭 ∈ UniqueFactorizationMonoid.factors I,
                (if Ideal.absNorm (𝔭.under ℤ) ∣ d then
                  (Ideal.absNorm 𝔭).factorization q else 0) ≤
                (Ideal.absNorm 𝔭).factorization q := by
              intro 𝔭 _
              by_cases hc : Ideal.absNorm (𝔭.under ℤ) ∣ d
              · rw [if_pos hc]
              · rw [if_neg hc]
                exact Nat.zero_le _
            have hsum_mono : ∀ (s : Multiset (Ideal (𝓞 K)))
                  (f g : Ideal (𝓞 K) → ℕ), (∀ 𝔭 ∈ s, f 𝔭 ≤ g 𝔭) →
                  (s.map f).sum ≤ (s.map g).sum := by
              intro s f g hfg
              induction s using Multiset.induction with
              | empty => simp
              | cons a s ih =>
                simp only [Multiset.map_cons, Multiset.sum_cons]
                exact Nat.add_le_add (hfg a (Multiset.mem_cons_self a s))
                  (ih (fun 𝔭 h𝔭 => hfg 𝔭 (Multiset.mem_cons_of_mem h𝔭)))
            have h2 := hsum_mono _ _ _ h1
            have hfilter_sum : ∀ (s : Multiset (Ideal (𝓞 K)))
                  (P : Ideal (𝓞 K) → Prop) [DecidablePred P]
                  (g : Ideal (𝓞 K) → ℕ),
                ((s.filter P).map g).sum =
                  (s.map (fun 𝔭 => if P 𝔭 then g 𝔭 else 0)).sum := by
              intro s P _ g
              induction s using Multiset.induction with
              | empty => simp
              | cons a s ih =>
                by_cases ha : P a <;>
                  simp [Multiset.filter_cons, ha, ih]
            rw [← hfilter_sum] at h2
            rw [multiset_sum_factorization_apply, multiset_sum_factorization_apply]
            exact h2
          refine le_trans hsum_le ?_
          rw [← hfact_all q]
          have hle1 : (Ideal.absNorm I).factorization q ≤ (d * e).factorization q :=
            (Nat.factorization_le_iff_dvd (by
              have h1 : (1 : ℕ) ≤ Ideal.absNorm I := by
                by_cases hdvd0 : Ideal.absNorm I = 0
                · rw [hdvd0] at hdvd
                  simp at hdvd
                  omega
                · omega
              omega) (by positivity)).mpr hdvd q
          refine le_trans hle1 ?_
          have hqe : ¬ q ∣ e := by
            intro hqe
            have hd2 : q ∣ Nat.gcd d e := Nat.dvd_gcd hqd hqe
            have hgcd : Nat.gcd d e = 1 := hde
            rw [hgcd] at hd2
            have : q = 1 := Nat.eq_one_of_dvd_one hd2
            exact hqprime.ne_one this
          rw [Nat.factorization_mul hd0 he0, Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hqe, add_zero]
        · -- q ∤ d: LHS sum = 0
          have hsum0 : ((((UniqueFactorizationMonoid.factors I).filter
                (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) ∣ d)).map
                (fun 𝔭 => (Ideal.absNorm 𝔭).factorization)).sum) q = 0 := by
            rw [multiset_sum_factorization_apply]
            apply Multiset.sum_eq_zero
            intro x hx
            obtain ⟨𝔭, h𝔭, rfl⟩ := Multiset.mem_map.mp hx
            obtain ⟨hmem, hdvdq⟩ := Multiset.mem_filter.mp h𝔭
            rw [hterm_eq 𝔭 hmem q]
            rw [if_neg (fun h => hqd (by rw [← h]; exact hdvdq))]
          calc ((((UniqueFactorizationMonoid.factors I).filter
                  (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) ∣ d)).map
                  (fun 𝔭 => (Ideal.absNorm 𝔭).factorization)).sum) q = 0 := hsum0
            _ ≤ d.factorization q := Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hqprime,
          multiset_sum_factorization_apply]
        exact (Multiset.sum_eq_zero (fun x hx => by
          obtain ⟨𝔭, h𝔭, rfl⟩ := Multiset.mem_map.mp hx
          exact Nat.factorization_eq_zero_of_not_prime _ hqprime)).le

/-- Ideal counting function is multiplicative on coprime arguments. -/
theorem idealCount_mul {m n : ℕ} (hmn : Nat.Coprime m n) :
    idealCount K (m * n) = idealCount K m * idealCount K n := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    have hn1 : n = 1 := by simpa using hmn
    subst hn1
    have hcard0 : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} = 1 := by
      haveI : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} :=
        ⟨⟨⊥, by simp⟩, fun I => Subtype.ext (Ideal.absNorm_eq_zero_iff.mp I.2)⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_unique]
    have hcard1 : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} = 1 := by
      haveI : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} :=
        ⟨⟨⊤, by simp⟩, fun I => Subtype.ext (Ideal.absNorm_eq_one_iff.mp I.2)⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_unique]
    unfold idealCount
    rw [hcard0, hcard1]
    simp
  · by_cases hn0 : n = 0
    · subst hn0
      have hm1 : m = 1 := by simpa using hmn
      subst hm1
      have hcard0 : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} = 1 := by
        haveI : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} :=
          ⟨⟨⊥, by simp⟩, fun I => Subtype.ext (Ideal.absNorm_eq_zero_iff.mp I.2)⟩
        rw [Nat.card_eq_fintype_card, Fintype.card_unique]
      have hcard1 : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} = 1 := by
        haveI : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} :=
          ⟨⟨⊤, by simp⟩, fun I => Subtype.ext (Ideal.absNorm_eq_one_iff.mp I.2)⟩
        rw [Nat.card_eq_fintype_card, Fintype.card_unique]
      unfold idealCount
      rw [hcard0, hcard1]
      simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      -- splitting maps
      set S : Ideal (𝓞 K) → ℕ := fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) with hSdef
      have hSprime : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → 𝔭 ≠ ⊥ → (S 𝔭).Prime := by
        intro 𝔭 h𝔭 h𝔭0
        haveI : 𝔭.IsPrime := h𝔭
        haveI : NeZero 𝔭 := ⟨h𝔭0⟩
        rw [hSdef]
        exact Nat.absNorm_under_prime 𝔭
      have hSdvd : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → 𝔭 ≠ ⊥ →
          S 𝔭 ∣ Ideal.absNorm 𝔭 := by
        intro 𝔭 h𝔭 h𝔭0
        haveI : 𝔭.IsPrime := h𝔭
        haveI : NeZero 𝔭 := ⟨h𝔭0⟩
        rw [hSdef]
        exact Int.absNorm_under_dvd_absNorm 𝔭
      let partM : Ideal (𝓞 K) → Ideal (𝓞 K) := fun I =>
        ((UniqueFactorizationMonoid.factors I).filter (fun 𝔭 => S 𝔭 ∣ m)).prod
      let partN : Ideal (𝓞 K) → Ideal (𝓞 K) := fun I =>
        ((UniqueFactorizationMonoid.factors I).filter (fun 𝔭 => S 𝔭 ∣ n)).prod
      have hpart_abs : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → Ideal.absNorm I = m * n →
          Ideal.absNorm (partM I) = m ∧ Ideal.absNorm (partN I) = n ∧
          partM I * partN I = I := by
        intro I hI hnormI
        have hdvd : Ideal.absNorm I ∣ m * n := hnormI ▸ dvd_rfl
        have hdvdM : ∀ 𝔭 ∈ UniqueFactorizationMonoid.factors I, S 𝔭 ∣ m ∨ S 𝔭 ∣ n := by
          intro 𝔭 h𝔭
          obtain ⟨hprime, hnebot⟩ := factors_prime K h𝔭
          have hd1 : Ideal.absNorm 𝔭 ∣ Ideal.absNorm I := by
            rw [hfac_absNorm K hI]
            exact Multiset.dvd_prod (Multiset.mem_map.mpr ⟨𝔭, h𝔭, rfl⟩)
          have hd2 : S 𝔭 ∣ m * n :=
            dvd_trans (hSdvd 𝔭 hprime hnebot) (dvd_trans hd1 hdvd)
          exact ((hSprime 𝔭 hprime hnebot).dvd_mul).mp hd2
        have hfilter_eq : (UniqueFactorizationMonoid.factors I).filter
              (fun 𝔭 => ¬ S 𝔭 ∣ m) =
            (UniqueFactorizationMonoid.factors I).filter (fun 𝔭 => S 𝔭 ∣ n) := by
          apply Multiset.filter_congr
          intro 𝔭 h𝔭
          constructor
          · intro hnotm
            rcases hdvdM 𝔭 h𝔭 with h | h
            · exact absurd h hnotm
            · exact h
          · intro hn hnotm
            obtain ⟨hprime, hnebot⟩ := factors_prime K h𝔭
            have hpS : (S 𝔭).Prime := hSprime 𝔭 hprime hnebot
            have hdvd1 : S 𝔭 ∣ Nat.gcd m n := Nat.dvd_gcd hnotm hn
            have hgcd : Nat.gcd m n = 1 := hmn
            rw [hgcd] at hdvd1
            have : S 𝔭 = 1 := Nat.eq_one_of_dvd_one hdvd1
            exact absurd this hpS.ne_one
        have hmul_eq : partM I * partN I = I := by
          unfold partM partN
          rw [← hfilter_eq, Multiset.prod_filter_mul_prod_filter_not,
            prod_factors_eq K hI]
        have hprod_split : Ideal.absNorm (partM I) * Ideal.absNorm (partN I) =
            Ideal.absNorm I := by
          nth_rewrite 3 [← hmul_eq]
          rw [map_mul]
        have hdvdM' : Ideal.absNorm (partM I) ∣ m :=
          absNorm_part_dvd K hmn hI hdvd
        have hdvdN' : Ideal.absNorm (partN I) ∣ n := by
          have h := absNorm_part_dvd (K := K) (d := n) (e := m) hmn.symm hI
            (by rw [mul_comm n m]; exact hdvd)
          exact h
        obtain ⟨u, hu⟩ := hdvdM'
        obtain ⟨v, hv⟩ := hdvdN'
        have hprod_eq : Ideal.absNorm (partM I) * Ideal.absNorm (partN I) = m * n := by
          rw [hprod_split, hnormI]
        have huv : u * v = 1 := by
          have hpos : 0 < Ideal.absNorm (partM I) * Ideal.absNorm (partN I) := by
            rw [hprod_eq]
            positivity
          have h2 : (Ideal.absNorm (partM I) * Ideal.absNorm (partN I)) * (u * v) =
              (Ideal.absNorm (partM I) * Ideal.absNorm (partN I)) * 1 := by
            calc (Ideal.absNorm (partM I) * Ideal.absNorm (partN I)) * (u * v)
                = (Ideal.absNorm (partM I) * u) * (Ideal.absNorm (partN I) * v) := by ring
              _ = m * n := by rw [← hu, ← hv]
              _ = (Ideal.absNorm (partM I) * Ideal.absNorm (partN I)) * 1 := by
                  rw [hprod_eq, mul_one]
          exact Nat.mul_left_cancel hpos h2
        have hu1 : u = 1 := by
          have h1 : u ∣ 1 := ⟨v, huv.symm⟩
          have h2 : u ≤ 1 := Nat.le_of_dvd (by norm_num) h1
          have h3 : u ≠ 0 := by
            intro hu0
            rw [hu0] at huv
            simp at huv
          omega
        have hv1 : v = 1 := by
          have h1 : v ∣ 1 := ⟨u, by rw [mul_comm]; exact huv.symm⟩
          have h2 : v ≤ 1 := Nat.le_of_dvd (by norm_num) h1
          have h3 : v ≠ 0 := by
            intro hv0
            rw [hv0] at huv
            simp at huv
          omega
        have hM1 : Ideal.absNorm (partM I) = m := by
          rw [hu1, mul_one] at hu
          exact hu.symm
        have hN1 : Ideal.absNorm (partN I) = n := by
          rw [hv1, mul_one] at hv
          exact hv.symm
        exact ⟨hM1, hN1, hmul_eq⟩
      -- the equivalence of subtypes
      have hI0_of_norm : ∀ {a : ℕ} (ha : a ≠ 0) {I : Ideal (𝓞 K)},
          Ideal.absNorm I = a → I ≠ ⊥ := by
        intro a ha I hnorm hbot
        rw [hbot] at hnorm
        simp at hnorm
        exact ha hnorm.symm
      let equivMN : {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} ≃
          {I : Ideal (𝓞 K) // Ideal.absNorm I = m} ×
            {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
        { toFun := fun I =>
            let h := hpart_abs I.val (hI0_of_norm (by positivity) I.property) I.property
            (⟨partM I.val, h.1⟩, ⟨partN I.val, h.2.1⟩)
          invFun := fun p => ⟨p.1.val * p.2.val, by rw [map_mul, p.1.property, p.2.property]⟩
          left_inv := fun I => by
            have h := hpart_abs I.val (hI0_of_norm (by positivity) I.property) I.property
            exact Subtype.ext h.2.2
          right_inv := fun p => by
            have hmk_inj : Function.Injective
                (Associates.mk : Ideal (𝓞 K) → Associates (Ideal (𝓞 K))) := by
              intro x y hxy
              have hassoc : Associated x y := Associates.mk_eq_mk_iff_associated.mp hxy
              obtain ⟨u, hu⟩ := hassoc
              have hu1 : (u : Ideal (𝓞 K)) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
              rw [hu1, Ideal.mul_top] at hu
              exact hu
            have hfacmul : UniqueFactorizationMonoid.factors (p.1.val * p.2.val) =
                UniqueFactorizationMonoid.factors p.1.val +
                  UniqueFactorizationMonoid.factors p.2.val := by
              have hfac' : Associates.factors' (p.1.val * p.2.val) =
                  Associates.factors' p.1.val + Associates.factors' p.2.val := by
                have h2 : ((Associates.factors' (p.1.val * p.2.val) :
                    Associates.FactorSet (Ideal (𝓞 K)))) =
                    ((Associates.factors' p.1.val :
                      Associates.FactorSet (Ideal (𝓞 K)))) +
                    ((Associates.factors' p.2.val :
                      Associates.FactorSet (Ideal (𝓞 K)))) := by
                  rw [← Associates.factors_mk _
                    (hI0_of_norm (by positivity : m * n ≠ 0)
                      (by rw [map_mul, p.1.property, p.2.property])),
                    ← Associates.mk_mul_mk, Associates.factors_mul,
                    Associates.factors_mk _
                      (hI0_of_norm (by omega : m ≠ 0) p.1.property),
                    Associates.factors_mk _
                      (hI0_of_norm (by omega : n ≠ 0) p.2.property)]
                rw [← WithTop.coe_add] at h2
                exact WithTop.coe_eq_coe.mp h2
              have hmap_eq : (UniqueFactorizationMonoid.factors
                    (p.1.val * p.2.val)).map Associates.mk =
                  ((UniqueFactorizationMonoid.factors p.1.val) +
                    (UniqueFactorizationMonoid.factors p.2.val)).map Associates.mk := by
                calc (UniqueFactorizationMonoid.factors
                      (p.1.val * p.2.val)).map Associates.mk
                    = (Associates.factors' (p.1.val * p.2.val)).map Subtype.val :=
                      (Associates.map_subtype_coe_factors').symm
                  _ = ((Associates.factors' p.1.val) +
                        (Associates.factors' p.2.val)).map Subtype.val :=
                      congrArg (Multiset.map Subtype.val) hfac'
                  _ = (Associates.factors' p.1.val).map Subtype.val +
                        (Associates.factors' p.2.val).map Subtype.val :=
                      Multiset.map_add _ _ _
                  _ = (UniqueFactorizationMonoid.factors p.1.val).map Associates.mk +
                        (UniqueFactorizationMonoid.factors p.2.val).map Associates.mk := by
                      rw [Associates.map_subtype_coe_factors',
                        Associates.map_subtype_coe_factors']
                  _ = ((UniqueFactorizationMonoid.factors p.1.val) +
                        (UniqueFactorizationMonoid.factors p.2.val)).map Associates.mk :=
                      (Multiset.map_add ..).symm
              exact Multiset.map_injective hmk_inj hmap_eq
            have h1 : partM (p.1.val * p.2.val) = p.1.val := by
              unfold partM
              rw [hfacmul, Multiset.filter_add]
              have hf1 : (UniqueFactorizationMonoid.factors p.1.val).filter
                  (fun 𝔭 => S 𝔭 ∣ m) =
                  UniqueFactorizationMonoid.factors p.1.val := by
                apply Multiset.filter_eq_self.mpr
                intro 𝔭 h𝔭
                obtain ⟨hprime, hnebot⟩ := factors_prime K h𝔭
                have hd1 : Ideal.absNorm 𝔭 ∣ m := by
                  rw [← p.1.property, hfac_absNorm K
                    (hI0_of_norm (by omega : m ≠ 0) p.1.property)]
                  exact Multiset.dvd_prod (Multiset.mem_map.mpr ⟨𝔭, h𝔭, rfl⟩)
                exact dvd_trans (hSdvd 𝔭 hprime hnebot) hd1
              have hf2 : (UniqueFactorizationMonoid.factors p.2.val).filter
                  (fun 𝔭 => S 𝔭 ∣ m) = 0 := by
                apply Multiset.filter_eq_nil.mpr
                intro 𝔭 h𝔭 hdvdpm
                obtain ⟨hprime, hnebot⟩ := factors_prime K h𝔭
                have hpS : (S 𝔭).Prime := hSprime 𝔭 hprime hnebot
                have hd1 : Ideal.absNorm 𝔭 ∣ n := by
                  rw [← p.2.property, hfac_absNorm K
                    (hI0_of_norm (by omega : n ≠ 0) p.2.property)]
                  exact Multiset.dvd_prod (Multiset.mem_map.mpr ⟨𝔭, h𝔭, rfl⟩)
                have hd2 : S 𝔭 ∣ n := dvd_trans (hSdvd 𝔭 hprime hnebot) hd1
                have hdvd1 : S 𝔭 ∣ Nat.gcd m n := Nat.dvd_gcd hdvdpm hd2
                have hgcd : Nat.gcd m n = 1 := hmn
                rw [hgcd] at hdvd1
                have : S 𝔭 = 1 := Nat.eq_one_of_dvd_one hdvd1
                exact absurd this hpS.ne_one
              rw [hf1, hf2, Multiset.prod_add, Multiset.prod_zero,
                prod_factors_eq K (hI0_of_norm (by omega : m ≠ 0) p.1.property),
                mul_one]
            have h2 : partN (p.1.val * p.2.val) = p.2.val := by
              unfold partN
              rw [hfacmul, Multiset.filter_add]
              have hf1 : (UniqueFactorizationMonoid.factors p.1.val).filter
                  (fun 𝔭 => S 𝔭 ∣ n) = 0 := by
                apply Multiset.filter_eq_nil.mpr
                intro 𝔭 h𝔭 hdvdpm
                obtain ⟨hprime, hnebot⟩ := factors_prime K h𝔭
                have hpS : (S 𝔭).Prime := hSprime 𝔭 hprime hnebot
                have hd1 : Ideal.absNorm 𝔭 ∣ m := by
                  rw [← p.1.property, hfac_absNorm K
                    (hI0_of_norm (by omega : m ≠ 0) p.1.property)]
                  exact Multiset.dvd_prod (Multiset.mem_map.mpr ⟨𝔭, h𝔭, rfl⟩)
                have hd2 : S 𝔭 ∣ m := dvd_trans (hSdvd 𝔭 hprime hnebot) hd1
                have hdvd1 : S 𝔭 ∣ Nat.gcd m n := Nat.dvd_gcd hd2 hdvdpm
                have hgcd : Nat.gcd m n = 1 := hmn
                rw [hgcd] at hdvd1
                have : S 𝔭 = 1 := Nat.eq_one_of_dvd_one hdvd1
                exact absurd this hpS.ne_one
              have hf2 : (UniqueFactorizationMonoid.factors p.2.val).filter
                  (fun 𝔭 => S 𝔭 ∣ n) =
                  UniqueFactorizationMonoid.factors p.2.val := by
                apply Multiset.filter_eq_self.mpr
                intro 𝔭 h𝔭
                obtain ⟨hprime, hnebot⟩ := factors_prime K h𝔭
                have hd1 : Ideal.absNorm 𝔭 ∣ n := by
                  rw [← p.2.property, hfac_absNorm K
                    (hI0_of_norm (by omega : n ≠ 0) p.2.property)]
                  exact Multiset.dvd_prod (Multiset.mem_map.mpr ⟨𝔭, h𝔭, rfl⟩)
                exact dvd_trans (hSdvd 𝔭 hprime hnebot) hd1
              rw [hf1, hf2, Multiset.prod_add, Multiset.prod_zero,
                prod_factors_eq K (hI0_of_norm (by omega : n ≠ 0) p.2.property),
                one_mul]
            exact Prod.ext (Subtype.ext h1) (Subtype.ext h2) }
      have hcard : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} =
          Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} *
            Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
        rw [Nat.card_congr equivMN, Nat.card_prod]
      unfold idealCount
      rw [hcard]
      push_cast
      ring

/-- Counting ideals by norm: card{≤n} = 1 + Σ_{k=1}^n card{=k}. -/
theorem card_le_eq_one_add_sum (n : ℕ) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ n} : ℝ) =
      1 + ∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ) := by
  classical
  haveI : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) n).fintype
  have h1 : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ n} =
      ∑ k ∈ Finset.Icc 0 n, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} := by
    calc Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ n}
        = (Finset.univ : Finset {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ n}).card := by
          rw [Nat.card_eq_fintype_card, Finset.card_univ]
      _ = ∑ k ∈ Finset.Icc 0 n,
            ((Finset.univ.filter
              (fun I : {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ n} =>
                I.val.absNorm = k)).card) :=
          Finset.card_eq_sum_card_fiberwise (fun I _ =>
            Finset.mem_Icc.mpr ⟨Nat.zero_le _, I.property⟩)
      _ = ∑ k ∈ Finset.Icc 0 n, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
          apply Nat.card_congr
          exact (Equiv.subtypeSubtypeEquivSubtypeInter
              (fun I : Ideal (𝓞 K) => Ideal.absNorm I ≤ n)
              (fun I => Ideal.absNorm I = k)).trans
            (Equiv.subtypeEquivRight
              (p := fun I : Ideal (𝓞 K) => Ideal.absNorm I ≤ n ∧ Ideal.absNorm I = k)
              (q := fun I : Ideal (𝓞 K) => Ideal.absNorm I = k)
              (fun I => ⟨fun h => h.2, fun h => ⟨le_trans h.le (Finset.mem_Icc.mp hk).2, h⟩⟩))
  have hcast : (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ n} : ℝ) =
      ∑ k ∈ Finset.Icc 0 n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ) := by
    exact_mod_cast h1
  have hIcc0 : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have ha0 : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} = 1 := by
    haveI : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} :=
      ⟨⟨⊥, by simp⟩, fun I => Subtype.ext (Ideal.absNorm_eq_zero_iff.mp I.2)⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_unique]
  rw [hcast, hIcc0, Finset.sum_insert (by simp), ha0]
  simp

open NumberField.InfinitePlace NumberField.Units in
/-- Summability of ideal-count Dirichlet terms for Re s > 1. -/
theorem summable_norm_idealCount_term {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖(if n = 0 then (0 : ℂ)
      else idealCount K n * (n : ℂ) ^ (-s))‖) := by
  classical
  have hκpos : 0 < (2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
      regulator K * NumberField.classNumber K) /
      (torsionOrder K * Real.sqrt |(NumberField.discr K : ℝ)|) := by
    rw [← NumberField.dedekindZeta_residue_def]
    exact NumberField.dedekindZeta_residue_pos K
  have hcount : Filter.Tendsto
      (fun n : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ n} : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 ((2 ^ nrRealPlaces K *
        (2 * Real.pi) ^ nrComplexPlaces K * regulator K *
        NumberField.classNumber K) /
        (torsionOrder K * Real.sqrt |(NumberField.discr K : ℝ)|))) := by
    have h := (NumberField.Ideal.tendsto_norm_le_div_atTop K).comp
      tendsto_natCast_atTop_atTop
    refine Filter.Tendsto.congr (fun n => ?_) h
    show (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ (n : ℝ)} : ℝ) / (n : ℝ) =
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ n} : ℝ) / (n : ℝ)
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun I => Nat.cast_le))]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n,
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ))
      =O[Filter.atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound
      (2 * ((2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
        regulator K * NumberField.classNumber K) /
        (torsionOrder K * Real.sqrt |(NumberField.discr K : ℝ)|))) ?_
    have hlt := hcount.eventually_lt_const (show ((2 ^ nrRealPlaces K *
        (2 * Real.pi) ^ nrComplexPlaces K * regulator K *
        NumberField.classNumber K) /
        (torsionOrder K * Real.sqrt |(NumberField.discr K : ℝ)|)) <
        2 * ((2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
        regulator K * NumberField.classNumber K) /
        (torsionOrder K * Real.sqrt |(NumberField.discr K : ℝ)|)) by linarith [hκpos])
    filter_upwards [hlt, Filter.eventually_ge_atTop 1] with n hn hn1
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hcard_le : (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ n} : ℝ) ≤
        2 * ((2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
          regulator K * NumberField.classNumber K) /
          (torsionOrder K * Real.sqrt |(NumberField.discr K : ℝ)|)) * (n : ℝ) := by
      have := (div_lt_iff₀ hnR).mp hn
      linarith [this]
    have hsum_le : (∑ k ∈ Finset.Icc 1 n,
          (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ)) ≤
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ n} : ℝ) := by
      rw [card_le_eq_one_add_sum K n]
      exact le_add_of_nonneg_left zero_le_one
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun k _ => Nat.cast_nonneg _)),
      Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ)),
      Real.rpow_one]
    refine le_trans hsum_le ?_
    calc (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ n} : ℝ)
        ≤ 2 * ((2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
          regulator K * NumberField.classNumber K) /
          (torsionOrder K * Real.sqrt |(NumberField.discr K : ℝ)|)) * (n : ℝ) :=
        hcard_le
      _ = (2 * ((2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
          regulator K * NumberField.classNumber K) /
          (torsionOrder K * Real.sqrt |(NumberField.discr K : ℝ)|))) * (n : ℝ) := by ring
  have hLSS : LSeriesSummable (fun n : ℕ =>
      ((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) : ℂ)) s :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg hO
      (fun n => Nat.cast_nonneg _) (by norm_num) hs
  have hnorm : Summable (fun n : ℕ =>
      ‖LSeries.term (fun n : ℕ => ((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) : ℂ))
        s n‖) :=
    summable_norm_iff.mpr hLSS
  refine hnorm.congr (fun n => ?_)
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn]
    have hcast : ((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) : ℂ) =
        idealCount K n := by
      simp [idealCount]
    rw [hcast, if_neg hn, div_eq_mul_inv, Complex.cpow_neg]

/-- **Rational Euler product for dedekindZeta** at Re s > 1. -/
theorem dedekindZeta_eq_eulerProduct {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K s =
      ∏' p : Nat.Primes, ∑' e : ℕ,
        idealCount K ((p : ℕ) ^ e) * (((p : ℕ) ^ e : ℕ) : ℂ) ^ (-s) := by
  classical
  have hf1 : (fun n : ℕ => if n = 0 then (0 : ℂ) else idealCount K n * (n : ℂ) ^ (-s)) 1 = 1 := by
    have hcard1 : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} = 1 := by
      haveI : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} :=
        ⟨⟨⊤, by simp⟩, fun I => Subtype.ext (Ideal.absNorm_eq_one_iff.mp I.2)⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_unique]
    simp [idealCount, hcard1]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n →
      (fun n : ℕ => if n = 0 then (0 : ℂ) else idealCount K n * (n : ℂ) ^ (-s)) (m * n) =
      (fun n : ℕ => if n = 0 then (0 : ℂ) else idealCount K n * (n : ℂ) ^ (-s)) m *
        (fun n : ℕ => if n = 0 then (0 : ℂ) else idealCount K n * (n : ℂ) ^ (-s)) n := by
    intro m n hmn
    by_cases hm0 : m = 0
    · subst hm0
      have hn1 : n = 1 := by simpa using hmn
      subst hn1
      simp
    · by_cases hn0 : n = 0
      · subst hn0
        have hm1 : m = 1 := by simpa using hmn
        subst hm1
        simp
      · have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
        simp only [hmn0, hm0, hn0, if_false]
        rw [idealCount_mul K hmn, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
        ring
  have hf0 : (fun n : ℕ => if n = 0 then (0 : ℂ) else idealCount K n * (n : ℂ) ^ (-s)) 0 = 0 :=
    if_pos rfl
  have heuler := EulerProduct.eulerProduct_tprod
    (f := fun n : ℕ => if n = 0 then (0 : ℂ) else idealCount K n * (n : ℂ) ^ (-s))
    hf1 hmul (summable_norm_idealCount_term K hs) hf0
  rw [dedekindZeta_eq_tsum, ← heuler]
  apply tprod_congr
  intro p
  apply tsum_congr
  intro e
  rw [if_neg (pow_ne_zero e p.property.pos.ne')]

end ProofGen.Erdos479
