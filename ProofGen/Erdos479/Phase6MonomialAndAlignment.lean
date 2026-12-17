module

public import ProofGen.Erdos479.Phase6LiftingDichotomy
public import ProofGen.Erdos479.Phase6PrimePowerGap
public import ProofGen.Erdos479.ReductionAudit

/-!
# Erdős Problem 479: Phase 6 — LTE Valuation Law, `d ≥ 0` Excess-Height Theorem & Alignment

This module formalizes Phase 6 Research Tracks C, D, and F theorems:

1. **Exact `p`-adic Valuation Law via LTE (Track F):**
   - `padicVal_two_pow_sub_k_dvd_of_mem_A`: for `k ∉ {-1, 1}`, odd prime `p ∣ n ∈ A k`,
     `h = orderOf (2 : ZMod p)`, `e = orderOf (k : ZMod p)`:
     `e ∣ h`, `h / e = Nat.gcd h n`, `n.factorization p ≤ (k ^ e - 1).natAbs.factorization p`, and
     `p ^ min ((2 ^ h - 1).factorization p + n.factorization p) ((k ^ e - 1).natAbs.factorization p) ∣ 2 ^ n - k`.
2. **Higher-Order Monomial Excess-Height Finiteness for ALL `d : ℕ` (Track C):**
   - `ExcessEdge`, `ExcessChainBound`: excess edges `q → p` inside `oddPart n`.
   - `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_excessChainBound_le`:
     for `k ∉ {-1, 0, 1}`, `C ≥ 1`, `d, H : ℕ`,
     `{n ∈ A k | orderOf (2 : ZMod (oddPart n)) ∣ C * n ^ d ∧ ExcessChainBound C n H}.Finite`,
     strictly generalizing both Phase 4 (`ω_o ≤ R`) and Phase 5 (`d = 1`).
3. **Dynamical Step & Block Criteria + Non-AP / Recurrence Alignment (Tracks D & F):**
   - `GoodPrimeStep`, `mem_A_mul_prime_iff`, `GoodBlockStep`, `infinite_of_goodBlockStep`.
   - `NAPBare` (plus `bare_NAP_of_odd_mem_A` refuting bare `NAPBare → Infinite`),
     `NAPUnbounded`, `RecurrenceAlign`, `NAPUnbounded_implies_infinite`,
     `RecurrenceAlign_implies_infinite`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Exact `p`-adic Valuation Law via LTE (Track F) -/

/-- **Exact `p`-adic LTE Law on `A(k)`:**
For `k ∉ {-1, 1}`, odd prime `p`, and `p ∣ n ∈ A k`, setting `h := orderOf (2 : ZMod p)` and
`e := orderOf (k : ZMod p)`:
1) `e ∣ h`,
2) `h / e = Nat.gcd h n` (so `h / e ∣ n`),
3) `n.factorization p ≤ (k ^ e - 1).natAbs.factorization p`,
4) `p ^ min ((2 ^ h - 1).factorization p + n.factorization p) ((k ^ e - 1).natAbs.factorization p) ∣ 2 ^ n - k`. -/
theorem padicVal_two_pow_sub_k_dvd_of_mem_A {k : ℤ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hn : n ∈ A k) :
    let h := orderOf (2 : ZMod p)
    let e := orderOf (k : ZMod p)
    e ∣ h ∧ h / e = Nat.gcd h n ∧
      n.factorization p ≤ (k ^ e - 1).natAbs.factorization p ∧
      ((p ^ min ((2 ^ h - 1).factorization p + n.factorization p)
          ((k ^ e - 1).natAbs.factorization p) : ℕ) : ℤ) ∣ (2 : ℤ) ^ n - k := by
  intro h e
  have : Fact p.Prime := ⟨hp⟩
  have hpk : ¬ (p : ℤ) ∣ k := fun hpk =>
    not_dvd_of_mem_A_of_odd_prime_dvd_k hp hp2 hpk hn hpn
  have hkne0 : (k : ZMod p) ≠ 0 := fun h0 => hpk ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).1 h0)
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h0 => hp2 (by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have he_pos : 0 < e := by
    obtain ⟨u, hu⟩ := Ne.isUnit hkne0
    have hpos_u : 0 < orderOf u := orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
    change 0 < orderOf (k : ZMod p)
    rw [← hu, orderOf_units]
    exact hpos_u
  have hh_pos : 0 < h := by
    obtain ⟨u, hu⟩ := Ne.isUnit h2ne0
    have hpos_u : 0 < orderOf u := orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
    change 0 < orderOf (2 : ZMod p)
    rw [← hu, orderOf_units]
    exact hpos_u
  have he_eq : e = h / Nat.gcd h n := orderOf_k_mod_prime_of_mem_A hn hp hp2 hpn
  have he_dvd_h : e ∣ h := by rw [he_eq]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left h n)
  have h_div_e : h / e = Nat.gcd h n := by
    have hmul : e * Nat.gcd h n = h := by
      rw [he_eq]
      exact Nat.div_mul_cancel (Nat.gcd_dvd_left h n)
    calc h / e = (e * Nat.gcd h n) / e := by rw [hmul]
      _ = Nat.gcd h n := Nat.mul_div_cancel_left _ he_pos
  have hke_ne0 : k ^ e - 1 ≠ 0 := by
    intro h0
    have h1 : k ^ e = 1 := sub_eq_zero.mp h0
    have habs : k.natAbs ^ e = 1 := by rw [← Int.natAbs_pow, h1]; rfl
    have habs1 : k.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right he_pos.ne'
    rcases Int.natAbs_eq k with hpos | hneg
    · exact hk1 (by omega)
    · exact hkm1 (by omega)
  have hvp_pos : 1 ≤ n.factorization p := Nat.Prime.factorization_pos_of_dvd hp hn.1.ne' hpn
  have hpe_dvd_k := odd_prime_pow_dvd_k_pow_orderOf_sub_one hp hp2 hvp_pos (Nat.ordProj_dvd n p) hn
  have hpe_nat_k : p ^ n.factorization p ∣ (k ^ e - 1).natAbs :=
    Int.natCast_dvd.mp (by simpa [e] using hpe_dvd_k)
  have hle_beta : n.factorization p ≤ (k ^ e - 1).natAbs.factorization p :=
    (Nat.Prime.pow_dvd_iff_le_factorization hp (Int.natAbs_ne_zero.mpr hke_ne0)).mp hpe_nat_k
  refine ⟨he_dvd_h, h_div_e, hle_beta, ?_⟩
  let α := (2 ^ h - 1).factorization p
  let β := (k ^ e - 1).natAbs.factorization p
  let v := n.factorization p
  let M := min (α + v) β
  have h2h_ge2 : 2 ≤ 2 ^ h := Nat.le_self_pow hh_pos.ne' 2
  have h2h_sub_pos : 0 < 2 ^ h - 1 := by omega
  have hα_pos : 1 ≤ α := by
    have hp_dvd_2h : p ∣ 2 ^ h - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega)]
      push_cast
      rw [pow_orderOf_eq_one, sub_self]
    exact Nat.Prime.factorization_pos_of_dvd hp h2h_sub_pos.ne' hp_dvd_2h
  have hα_dvd : ((p ^ α : ℕ) : ℤ) ∣ (2 : ℤ) ^ h - 1 := by
    have h1 := Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd (2 ^ h - 1) p)
    rw [Nat.cast_sub (by omega)] at h1
    simpa [α] using h1
  have hmod_2h : (2 : ℤ) ^ h ≡ 1 [ZMOD ((p ^ α : ℕ) : ℤ)] :=
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr hα_dvd)
  have hlift := modEq_pow_prime_pow_from_ge hp hα_pos hmod_2h v
  have h_not_p_h : ¬ p ∣ h := by
    intro hph
    have hle := Nat.le_of_dvd (by have := hp.two_le; omega)
      (hph.trans (ZMod.orderOf_dvd_card_sub_one h2ne0))
    have := hp.two_le
    omega
  have hg_dvd_n : Nat.gcd h n ∣ n := Nat.gcd_dvd_right h n
  have hg_dvd_h : Nat.gcd h n ∣ h := Nat.gcd_dvd_left h n
  have h_not_p_g : ¬ p ∣ Nat.gcd h n := fun hpg => h_not_p_h (hpg.trans hg_dvd_h)
  let m := n / Nat.gcd h n
  have hm_mul : Nat.gcd h n * m = n := Nat.mul_div_cancel' hg_dvd_n
  have hpv_dvd_m : p ^ v ∣ m := by
    have hcop : Nat.Coprime (p ^ v) (Nat.gcd h n) :=
      (hp.coprime_iff_not_dvd.mpr h_not_p_g).pow_left v
    have h1 : p ^ v ∣ Nat.gcd h n * m := by rw [hm_mul]; exact Nat.ordProj_dvd n p
    exact hcop.dvd_of_dvd_mul_left h1
  obtain ⟨u, hu⟩ := hpv_dvd_m
  have hne_mul : n * e = (h * p ^ v) * u := by
    have hm_eq : n = Nat.gcd h n * (p ^ v * u) := by rw [← hu]; exact hm_mul.symm
    have he_mul : Nat.gcd h n * e = h := by rw [← h_div_e, Nat.div_mul_cancel he_dvd_h]
    calc n * e = (Nat.gcd h n * (p ^ v * u)) * e := by conv_lhs => rw [hm_eq]
      _ = (Nat.gcd h n * e) * p ^ v * u := by ring
      _ = (h * p ^ v) * u := by rw [he_mul]
  have h2ne_mod : (2 : ℤ) ^ (n * e) ≡ 1 [ZMOD ((p ^ (α + v) : ℕ) : ℤ)] := by
    have h1 := hlift.pow u
    rw [one_pow, ← pow_mul, ← pow_mul, ← mul_assoc h (p ^ v) u, ← hne_mul] at h1
    simpa using h1
  have hβ_dvd : ((p ^ β : ℕ) : ℤ) ∣ k ^ e - 1 := by
    have h1 := Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd (k ^ e - 1).natAbs p)
    exact h1.trans (Int.natAbs_dvd.mpr dvd_rfl)
  have hke_mod : k ^ e ≡ 1 [ZMOD ((p ^ β : ℕ) : ℤ)] :=
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr hβ_dvd)
  have hM_dvd_av : ((p ^ M : ℕ) : ℤ) ∣ ((p ^ (α + v) : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (min_le_left _ _))
  have hM_dvd_β : ((p ^ M : ℕ) : ℤ) ∣ ((p ^ β : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (min_le_right _ _))
  have hdiff_pow : ((p ^ M : ℕ) : ℤ) ∣ ((2 : ℤ) ^ n) ^ e - k ^ e := by
    have h1 := h2ne_mod.of_dvd hM_dvd_av
    have h2 := hke_mod.of_dvd hM_dvd_β
    rw [pow_mul] at h1
    exact (h1.trans h2.symm).symm.dvd
  let S : ℤ := ∑ i ∈ Finset.range e, ((2 : ℤ) ^ n) ^ i * k ^ (e - 1 - i)
  have hgeom : ((2 : ℤ) ^ n) ^ e - k ^ e = ((2 : ℤ) ^ n - k) * S := by
    have hgeom_gen : ∀ (x y : ℤ) (m : ℕ),
        (x - y) * ∑ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i) = x ^ m - y ^ m := by
      intro x y m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
        have hsum_eq : ∑ i ∈ Finset.range m, x ^ i * y ^ (m - i) =
            y * ∑ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have him : i < m := Finset.mem_range.mp hi
          have hpow : m - i = (m - 1 - i) + 1 := by omega
          rw [hpow, pow_succ']
          ring
        rw [hsum_eq, mul_add, ← mul_assoc, mul_comm (x - y) y, mul_assoc, ih]
        ring
    exact (hgeom_gen ((2 : ℤ) ^ n) k e).symm
  have hS_mod : (S : ZMod p) = (e : ZMod p) * (k : ZMod p) ^ (e - 1) := by
    have h2n_k : (2 : ZMod p) ^ n = (k : ZMod p) := by
      have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ n - k := (Int.natCast_dvd_natCast.mpr hpn).trans hn.2
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hp_dvd
      push_cast at hz
      exact sub_eq_zero.mp hz
    dsimp [S]
    push_cast
    have hcon : ∀ i ∈ Finset.range e,
        ((2 : ZMod p) ^ n) ^ i * (k : ZMod p) ^ (e - 1 - i) = (k : ZMod p) ^ (e - 1) := by
      intro i hi
      have hi_lt : i < e := Finset.mem_range.mp hi
      rw [h2n_k, ← pow_add, show i + (e - 1 - i) = e - 1 by omega]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hp_not_e : ¬ p ∣ e := by
    intro hpe
    have hle := Nat.le_of_dvd (by have := hp.two_le; omega)
      (hpe.trans (he_dvd_h.trans (ZMod.orderOf_dvd_card_sub_one h2ne0)))
    have := hp.two_le
    omega
  have he_zmod_ne0 : (e : ZMod p) ≠ 0 := fun h0 =>
    hp_not_e ((ZMod.natCast_eq_zero_iff e p).1 h0)
  have hS_zmod_ne0 : (S : ZMod p) ≠ 0 := by
    rw [hS_mod]
    exact mul_ne_zero he_zmod_ne0 (pow_ne_zero _ hkne0)
  have hp_not_S : ¬ (p : ℤ) ∣ S := fun hpS =>
    hS_zmod_ne0 ((ZMod.intCast_zmod_eq_zero_iff_dvd S p).2 hpS)
  have hcop_pM_S : IsCoprime ((p ^ M : ℕ) : ℤ) S := by
    have hcop_nat : Nat.Coprime (p ^ M) S.natAbs :=
      (hp.coprime_iff_not_dvd.mpr fun hpS =>
        hp_not_S (Int.dvd_natAbs.mp (Int.natCast_dvd.mpr hpS))).pow_left M
    have hcopZ := Nat.isCoprime_iff_coprime.mpr hcop_nat
    rcases Int.natAbs_eq S with hpos | hneg
    · exact hpos ▸ hcopZ
    · obtain ⟨a, b, hab⟩ := hcopZ
      refine ⟨a, -b, ?_⟩
      calc a * ((p ^ M : ℕ) : ℤ) + -b * S
          = a * ((p ^ M : ℕ) : ℤ) + -b * (- (S.natAbs : ℤ)) := by conv_lhs => rw [hneg]
        _ = a * ((p ^ M : ℕ) : ℤ) + b * (S.natAbs : ℤ) := by ring
        _ = 1 := hab
  rw [hgeom] at hdiff_pow
  exact hcop_pM_S.dvd_of_dvd_mul_right hdiff_pow

/-! ## 2. Higher-Order Monomial Excess-Height Finiteness (`d : ℕ`, Track C) -/

/-- Excess edge `q → p` inside `oddPart n`: `q, p ∈ (oddPart n).primeFactors` and
`C.factorization q + n.factorization q < (orderOf (2 : ZMod p)).factorization q`. -/
def ExcessEdge (C n q p : ℕ) : Prop :=
  q ∈ (oddPart n).primeFactors ∧ p ∈ (oddPart n).primeFactors ∧
    C.factorization q + n.factorization q < (orderOf (2 : ZMod p)).factorization q

/-- Excess chain along a list of primes. -/
inductive ExcessChain (C n : ℕ) : List ℕ → Prop
  | nil : ExcessChain C n []
  | singleton (a : ℕ) : ExcessChain C n [a]
  | cons {a b : ℕ} {l : List ℕ} :
      ExcessEdge C n a b → ExcessChain C n (b :: l) → ExcessChain C n (a :: b :: l)

/-- Excess chain height bound: every chain of excess edges has length `≤ H`. -/
def ExcessChainBound (C n H : ℕ) : Prop :=
  ∀ l : List ℕ, ExcessChain C n l → l.length ≤ H

private lemma orderOf_two_mod_prime_dvd_oddPart_p6 {n p : ℕ} (hn : 0 < n)
    (hp : p ∈ (oddPart n).primeFactors) :
    orderOf (2 : ZMod p) ∣ orderOf (2 : ZMod (oddPart n)) := by
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hpo := Nat.dvd_of_mem_primeFactors hp
  have : NeZero (oddPart n) := ⟨(oddPart_pos hn).ne'⟩
  have : Fact p.Prime := ⟨hp_pr⟩
  let φ := ZMod.castHom hpo (ZMod p)
  rw [orderOf_dvd_iff_pow_eq_one]
  have h1 : (2 : ZMod (oddPart n)) ^ orderOf (2 : ZMod (oddPart n)) = 1 := pow_orderOf_eq_one _
  have h2 : φ ((2 : ZMod (oddPart n)) ^ orderOf (2 : ZMod (oddPart n))) = φ 1 := by rw [h1]
  rw [map_pow, map_one, map_ofNat] at h2
  exact h2

private lemma pow_sub_one_natAbs_pos_m6 {k : ℤ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    {e : ℕ} (he : 1 ≤ e) : 0 < (k ^ e - 1).natAbs := by
  rw [Int.natAbs_pos]
  intro h0
  have h1 : k ^ e = 1 := sub_eq_zero.mp h0
  have habs : k.natAbs ^ e = 1 := by rw [← Int.natAbs_pow, h1]; rfl
  have habs1 : k.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right (by omega)
  rcases Int.natAbs_eq k with hpos | hneg
  · exact hk1 (by omega)
  · exact hkm1 (by omega)

private lemma excessChain_append_singleton {C n : ℕ} {l : List ℕ} {a b : ℕ}
    (hl : ExcessChain C n l) (hlast : l.getLast? = some a) (hab : ExcessEdge C n a b) :
    ExcessChain C n (l ++ [b]) := by
  induction hl with
  | nil => simp at hlast
  | singleton x =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    exact ExcessChain.cons hab (ExcessChain.singleton b)
  | cons hxy hrest ih =>
    rw [List.cons_append]
    refine ExcessChain.cons hxy (ih ?_)
    simpa using hlast

/-- **Track C General Excess-Height Finiteness (All `d : ℕ`):**
For `k ∉ {-1, 0, 1}`, `C ≥ 1`, and ANY `d, H : ℕ`,
`{n ∈ A k | orderOf (2 : ZMod (oddPart n)) ∣ C * n ^ d ∧ ExcessChainBound C n H}.Finite`.
This strictly unifies and generalizes both Phase 4 (`ω_o ≤ R`) and Phase 5 (`d = 1`). -/
theorem finite_mem_A_of_orderOf_two_dvd_mul_pow_of_excessChainBound_le {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) {C : ℕ} (hC : 1 ≤ C) (d H : ℕ) :
    { n : ℕ | n ∈ A k ∧
      orderOf (2 : ZMod (oddPart n)) ∣ C * n ^ d ∧
      ExcessChainBound C n H }.Finite := by
  have hk_abs_pos : 0 < k.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)
  let v2k := k.natAbs.factorization 2
  have h_step : ∀ h : ℕ, ∃ (P : Finset ℕ) (E : ℕ),
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ∀ n ∈ A k, orderOf (2 : ZMod (oddPart n)) ∣ C * n ^ d →
        ∀ p ∈ (oddPart n).primeFactors,
          (∀ l : List ℕ, ExcessChain C n l → l.getLast? = some p → l.length ≤ h) →
          p ∈ P ∧ n.factorization p ≤ E := by
    intro h
    induction h with
    | zero =>
      refine ⟨∅, 0, fun _ hp => absurd hp (Finset.notMem_empty _), ?_⟩
      intro n _ _ p _ hlen
      have hbad := hlen [p] (ExcessChain.singleton p) rfl
      simp at hbad
    | succ h ih =>
      obtain ⟨Ph, Eh, hPh_pr, hih⟩ := ih
      let B : ℕ :=
        2 ^ (C.factorization 2 + d * v2k) *
          (∏ q ∈ C.primeFactors.erase 2, q ^ (C.factorization q + d * Eh)) *
          (∏ q ∈ Ph, q ^ (C.factorization q + d * Eh))
      have hB_pos : 0 < B := by
        dsimp [B]
        refine Nat.mul_pos (Nat.mul_pos (by positivity) ?_) ?_
        · exact Finset.prod_pos fun q hq =>
            pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2).pos _
        · exact Finset.prod_pos fun q hq => pow_pos (hPh_pr q hq).1.pos _
      let P' : Finset ℕ := ((Finset.Icc 1 B).biUnion fun e =>
        (k ^ e - 1).natAbs.primeFactors).filter (fun p => p ≠ 2)
      let E' : ℕ := Finset.sup (Finset.Icc 1 B) fun e =>
        Finset.sup P' fun p => (k ^ e - 1).natAbs.factorization p
      refine ⟨P', E', ?_, ?_⟩
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_biUnion] at hp
        exact ⟨Nat.prime_of_mem_primeFactors hp.1.choose_spec.2, hp.2⟩
      · intro n hn hord p hp hlen
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hpo := Nat.dvd_of_mem_primeFactors hp
        have hp2 : p ≠ 2 := fun h2 => not_two_dvd_oddPart hn.1.ne' (h2 ▸ hpo)
        have hpn : p ∣ n := hpo.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))
        have hord_p_dvd : orderOf (2 : ZMod p) ∣ C * n ^ d :=
          (orderOf_two_mod_prime_dvd_oddPart_p6 hn.1 hp).trans hord
        have h2ne0 : (2 : ZMod p) ≠ 0 := by
          have : Fact p.Prime := ⟨hp_pr⟩
          intro h0
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_two).mp
            ((ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)))
        have hdp_pos : 0 < orderOf (2 : ZMod p) := by
          have : Fact p.Prime := ⟨hp_pr⟩
          obtain ⟨u, hu⟩ := Ne.isUnit h2ne0
          have hpos_u : 0 < orderOf u := orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
          change 0 < orderOf (2 : ZMod p)
          rw [← hu, orderOf_units]
          exact hpos_u
        have hek_eq := orderOf_k_mod_prime_of_mem_A hn hp_pr hp2 hpn
        have hek_pos : 0 < orderOf (k : ZMod p) := by
          rw [hek_eq]
          exact Nat.div_pos (Nat.le_of_dvd hdp_pos (Nat.gcd_dvd_left _ _))
            (Nat.gcd_pos_of_pos_left n hdp_pos)
        have hek_dvd_B : orderOf (k : ZMod p) ∣ B := by
          refine (Nat.factorization_le_iff_dvd hek_pos.ne' hB_pos.ne').mp fun q => ?_
          by_cases hq_pr : q.Prime
          · have hCnd_ne0 : C * n ^ d ≠ 0 :=
              Nat.mul_ne_zero (by omega) (pow_ne_zero d hn.1.ne')
            have hq_ord_le : (orderOf (2 : ZMod p)).factorization q ≤
                C.factorization q + d * n.factorization q := by
              have h1 := (Nat.factorization_le_iff_dvd hdp_pos.ne' hCnd_ne0).mpr hord_p_dvd q
              rw [Nat.factorization_mul (by omega) (pow_ne_zero d hn.1.ne'), Finsupp.add_apply,
                Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h1
              exact h1
            have hq_k_eq : (orderOf (k : ZMod p)).factorization q =
                (orderOf (2 : ZMod p)).factorization q -
                  min ((orderOf (2 : ZMod p)).factorization q) (n.factorization q) := by
              have hg_pos : 0 < Nat.gcd (orderOf (2 : ZMod p)) n :=
                Nat.gcd_pos_of_pos_left n hdp_pos
              have hg_dvd : Nat.gcd (orderOf (2 : ZMod p)) n ∣ orderOf (2 : ZMod p) :=
                Nat.gcd_dvd_left _ _
              have hmul : orderOf (k : ZMod p) * Nat.gcd (orderOf (2 : ZMod p)) n =
                  orderOf (2 : ZMod p) := by
                rw [hek_eq]; exact Nat.div_mul_cancel hg_dvd
              have hfac : (orderOf (2 : ZMod p)).factorization q =
                  (orderOf (k : ZMod p)).factorization q +
                    (Nat.gcd (orderOf (2 : ZMod p)) n).factorization q := by
                conv_lhs => rw [← hmul]
                rw [Nat.factorization_mul hek_pos.ne' hg_pos.ne', Finsupp.add_apply]
              have hgcd_fac : (Nat.gcd (orderOf (2 : ZMod p)) n).factorization q =
                  min ((orderOf (2 : ZMod p)).factorization q) (n.factorization q) := by
                apply le_antisymm
                · refine le_min ?_ ?_
                  · exact (Nat.factorization_le_iff_dvd hg_pos.ne' hdp_pos.ne').mpr
                      (Nat.gcd_dvd_left _ _) q
                  · exact (Nat.factorization_le_iff_dvd hg_pos.ne' hn.1.ne').mpr
                      (Nat.gcd_dvd_right _ _) q
                · exact (Nat.Prime.pow_dvd_iff_le_factorization hq_pr hg_pos.ne').mp
                    (Nat.dvd_gcd
                      ((Nat.pow_dvd_pow q (min_le_left _ _)).trans (Nat.ordProj_dvd _ q))
                      ((Nat.pow_dvd_pow q (min_le_right _ _)).trans (Nat.ordProj_dvd _ q)))
              omega
            by_cases hq2 : q = 2
            · subst hq2
              have h2_dvd_k : 2 ^ n.factorization 2 ∣ k.natAbs :=
                Int.natCast_dvd.mp (by simpa using two_pow_dvd_k_of_mem_A hn (Nat.ordProj_dvd n 2))
              have hv2_le : n.factorization 2 ≤ v2k :=
                (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hk_abs_pos.ne').mp h2_dvd_k
              have h2_dvd_B : 2 ^ (C.factorization 2 + d * v2k) ∣ B := by
                dsimp [B]
                exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
              have hle_B := (Nat.factorization_le_iff_dvd
                (by positivity) hB_pos.ne').mpr h2_dvd_B 2
              rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                Nat.Prime.factorization_self Nat.prime_two, mul_one] at hle_B
              have h1 : (orderOf (k : ZMod p)).factorization 2 ≤
                  (orderOf (2 : ZMod p)).factorization 2 := by omega
              have h2 : (orderOf (2 : ZMod p)).factorization 2 ≤ C.factorization 2 + d * v2k := by
                have := Nat.mul_le_mul_left d hv2_le
                omega
              omega
            · have h_C_le_B : C.factorization q ≤ B.factorization q := by
                by_cases hqC : q ∣ C
                · have hq_mem_C : q ∈ C.primeFactors.erase 2 :=
                    Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq_pr, hqC, by omega⟩⟩
                  have hq_dvd_prod : q ^ (C.factorization q + d * Eh) ∣
                      ∏ r ∈ C.primeFactors.erase 2, r ^ (C.factorization r + d * Eh) :=
                    Finset.dvd_prod_of_mem _ hq_mem_C
                  have hq_dvd_B : q ^ (C.factorization q + d * Eh) ∣ B := by
                    dsimp [B]
                    exact hq_dvd_prod.trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
                  have hle_B := (Nat.factorization_le_iff_dvd
                    (pow_pos hq_pr.pos _).ne' hB_pos.ne').mpr hq_dvd_B q
                  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                    hq_pr.factorization_self, mul_one] at hle_B
                  omega
                · rw [Nat.factorization_eq_zero_of_not_dvd hqC]
                  exact Nat.zero_le _
              by_cases hq_odd : q ∈ (oddPart n).primeFactors
              · by_cases hex : C.factorization q + n.factorization q <
                    (orderOf (2 : ZMod p)).factorization q
                · have hedge : ExcessEdge C n q p := ⟨hq_odd, hp, hex⟩
                  have hlen_q : ∀ l : List ℕ, ExcessChain C n l →
                      l.getLast? = some q → l.length ≤ h := by
                    intro l hl hlast
                    have hchain := excessChain_append_singleton hl hlast hedge
                    have hle_succ := hlen (l ++ [p]) hchain (by simp)
                    simp only [List.length_append, List.length_singleton] at hle_succ
                    omega
                  obtain ⟨hqPh, hqn_le⟩ := hih n hn hord q hq_odd hlen_q
                  have hq_dvd_prod : q ^ (C.factorization q + d * Eh) ∣
                      ∏ r ∈ Ph, r ^ (C.factorization r + d * Eh) :=
                    Finset.dvd_prod_of_mem _ hqPh
                  have hq_dvd_B : q ^ (C.factorization q + d * Eh) ∣ B := by
                    dsimp [B]
                    exact hq_dvd_prod.trans (dvd_mul_left _ _)
                  have hle_B := (Nat.factorization_le_iff_dvd
                    (pow_pos hq_pr.pos _).ne' hB_pos.ne').mpr hq_dvd_B q
                  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                    hq_pr.factorization_self, mul_one] at hle_B
                  have h1 : (orderOf (k : ZMod p)).factorization q ≤
                      (orderOf (2 : ZMod p)).factorization q := by omega
                  have h2 : (orderOf (2 : ZMod p)).factorization q ≤ C.factorization q + d * Eh := by
                    have := Nat.mul_le_mul_left d hqn_le
                    omega
                  omega
                · have h1 : (orderOf (k : ZMod p)).factorization q ≤ C.factorization q := by omega
                  exact h1.trans h_C_le_B
              · have hqn0 : n.factorization q = 0 := by
                  refine Nat.factorization_eq_zero_of_not_dvd fun hqn => hq_odd ?_
                  have hcop : Nat.Coprime (2 ^ n.factorization 2) q :=
                    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2q =>
                      hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_pr).mp h2q).symm).pow_left _
                  have hqo : q ∣ oddPart n :=
                    hcop.symm.dvd_of_dvd_mul_left (by rw [two_pow_mul_oddPart]; exact hqn)
                  exact Nat.mem_primeFactors.mpr ⟨hq_pr, hqo, (oddPart_pos hn.1).ne'⟩
                have h1 : (orderOf (k : ZMod p)).factorization q ≤ C.factorization q := by
                  rw [hqn0, mul_zero, add_zero] at hq_ord_le
                  omega
                exact h1.trans h_C_le_B
          · simp [Nat.factorization_eq_zero_of_not_prime _ hq_pr]
        have hek_le_B : orderOf (k : ZMod p) ≤ B := Nat.le_of_dvd hB_pos hek_dvd_B
        have hek_mem_Icc : orderOf (k : ZMod p) ∈ Finset.Icc 1 B :=
          Finset.mem_Icc.mpr ⟨hek_pos, hek_le_B⟩
        have hvp_pos : 1 ≤ n.factorization p := Nat.Prime.factorization_pos_of_dvd hp_pr hn.1.ne' hpn
        have hp_dvd_k := odd_prime_pow_dvd_k_pow_orderOf_sub_one hp_pr hp2 hvp_pos
          (Nat.ordProj_dvd n p) hn
        have hke_ne0 : k ^ orderOf (k : ZMod p) - 1 ≠ 0 :=
          fun h0 => by
            have := pow_sub_one_natAbs_pos_m6 hk1 hkm1 hek_pos
            rw [h0, Int.natAbs_zero] at this
            omega
        have hp_mem_pf : p ∈ (k ^ orderOf (k : ZMod p) - 1).natAbs.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_pr,
            (dvd_pow_self p (Nat.ne_of_gt hvp_pos)).trans (Int.natCast_dvd.mp (by simpa using hp_dvd_k)),
            Int.natAbs_ne_zero.mpr hke_ne0⟩
        have hp_mem_P' : p ∈ P' :=
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨orderOf (k : ZMod p), hek_mem_Icc, hp_mem_pf⟩, hp2⟩
        have hle_fac : n.factorization p ≤ (k ^ orderOf (k : ZMod p) - 1).natAbs.factorization p :=
          (Nat.Prime.pow_dvd_iff_le_factorization hp_pr (Int.natAbs_ne_zero.mpr hke_ne0)).mp
            (Int.natCast_dvd.mp (by simpa using hp_dvd_k))
        have hle_E' : (k ^ orderOf (k : ZMod p) - 1).natAbs.factorization p ≤ E' := by
          dsimp [E']
          exact le_trans (Finset.le_sup hp_mem_P')
            (Finset.le_sup (f := fun e => Finset.sup P' fun r => (k ^ e - 1).natAbs.factorization r)
              hek_mem_Icc)
        exact ⟨hp_mem_P', hle_fac.trans hle_E'⟩
  obtain ⟨PH, EH, hPH_pr, hPH⟩ := h_step H
  let Mbound : ℕ := k.natAbs * ∏ p ∈ PH, p ^ EH
  refine (Set.finite_Iic Mbound).subset ?_
  rintro n ⟨hn, hord, hbound⟩
  change n ≤ Mbound
  have ho_pos : 0 < oddPart n := oddPart_pos hn.1
  have h2_le : 2 ^ n.factorization 2 ≤ k.natAbs :=
    Nat.le_of_dvd hk_abs_pos (Int.natCast_dvd.mp (by simpa using two_pow_dvd_k_of_mem_A hn (Nat.ordProj_dvd n 2)))
  have hodd_prod : oddPart n = ∏ p ∈ (oddPart n).primeFactors, p ^ (oddPart n).factorization p :=
    Nat.prod_primeFactors_pow_factorization ho_pos.ne'
  have ho_sub : (oddPart n).primeFactors ⊆ PH := fun p hp =>
    (hPH n hn hord p hp fun l hl _ => hbound l hl).1
  have hterm : ∀ p ∈ (oddPart n).primeFactors, p ^ (oddPart n).factorization p ≤ p ^ EH := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun h2 => not_two_dvd_oddPart hn.1.ne' (h2 ▸ Nat.dvd_of_mem_primeFactors hp)
    have hfac_eq : (oddPart n).factorization p = n.factorization p := by
      conv_rhs => rw [← two_pow_mul_oddPart (n := n)]
      rw [Nat.factorization_mul (by positivity) ho_pos.ne', Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization Nat.prime_two]
      simp [hp2]
    rw [hfac_eq]
    exact Nat.pow_le_pow_right hp_pr.pos (hPH n hn hord p hp fun l hl _ => hbound l hl).2
  have ho_le : oddPart n ≤ ∏ p ∈ PH, p ^ EH := by
    calc oddPart n = ∏ p ∈ (oddPart n).primeFactors, p ^ (oddPart n).factorization p := hodd_prod
      _ ≤ ∏ p ∈ (oddPart n).primeFactors, p ^ EH := Finset.prod_le_prod hterm
      _ ≤ ∏ p ∈ PH, p ^ EH := Finset.prod_le_prod_of_subset_of_one_le ho_sub
          fun p hp _ => Nat.one_le_pow _ _ (hPH_pr p hp).1.pos
  rw [← two_pow_mul_oddPart (n := n)]
  exact Nat.mul_le_mul h2_le ho_le

/-! ## 3. Dynamical Step & Block Criteria (Track F) -/

/-- Exact one-prime dynamical step predicate for odd `m ∈ A k`. -/
def GoodPrimeStep (k : ℤ) (m p : ℕ) : Prop :=
  p.Prime ∧ ¬ p ∣ m ∧ (p : ℤ) ∣ (2 : ℤ) ^ m - k ∧
    p ≡ 1 [MOD orderOf (k : ZMod (oddPart m))]

/-- For odd `m ∈ A k` and prime `p ∤ m`, `m * p ∈ A k ↔ GoodPrimeStep k m p`. -/
theorem mem_A_mul_prime_iff {k : ℤ} {m p : ℕ} (_hm_odd : Odd m) (hm : m ∈ A k)
    (hp : p.Prime) (hpm : ¬ p ∣ m) :
    m * p ∈ A k ↔ GoodPrimeStep k m p := by
  have hcop : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr hpm).symm
  rw [adjoin_coprime_iff hm hp.pos hcop, pow_modEq_self_mem_A_iff_orderOf hm hp.pos]
  constructor
  · rintro ⟨hord, hpdvd⟩
    refine ⟨hp, hpm, ?_, (Nat.modEq_iff_dvd' hp.one_lt.le).mpr hord |>.symm⟩
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpdvd
    push_cast at hz ⊢
    rwa [mul_comm m p, pow_mul, ZMod.pow_card] at hz
  · rintro ⟨_, _, hpdvd, hmod⟩
    refine ⟨(Nat.modEq_iff_dvd' hp.one_lt.le).mp hmod.symm, ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpdvd
    push_cast at hz ⊢
    rwa [mul_comm m p, pow_mul, ZMod.pow_card]

/-- Squarefree block dynamical step predicate `GoodBlockStep k m Q`. -/
def GoodBlockStep (k : ℤ) (m Q : ℕ) : Prop :=
  1 < Q ∧ Odd Q ∧ Squarefree Q ∧ Nat.Coprime m Q ∧
    orderOf (k : ZMod (oddPart m)) ∣ Q - 1 ∧
    ∀ p : ℕ, p.Prime → p ∣ Q → (p : ℤ) ∣ (2 : ℤ) ^ (m * (Q / p)) - k

/-- Soundness of `GoodBlockStep`: `m ∈ A k ∧ GoodBlockStep k m Q → m * Q ∈ A k`. -/
theorem mem_A_mul_of_goodBlockStep {k : ℤ} {m Q : ℕ} (hm : m ∈ A k) (hQ : GoodBlockStep k m Q) :
    m * Q ∈ A k := by
  rcases hQ with ⟨hQ1, hQodd, hQsq, hcop, hord, hdiv⟩
  have hQ_pos : 0 < Q := by omega
  have hQ_eq : Q = ∏ p ∈ Q.primeFactors, p := by
    have hprod := Nat.prod_primeFactors_pow_factorization hQ_pos.ne'
    have h1 : ∀ p ∈ Q.primeFactors, p ^ Q.factorization p = p := fun p hp => by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hle1 : Q.factorization p ≤ 1 := by
        by_contra hgt
        have h2 : p ^ 2 ∣ Q := (Nat.pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd Q p)
        exact hpr.ne_one (Nat.isUnit_iff.mp (hQsq p (by simpa [sq] using h2)))
      have hge1 : 1 ≤ Q.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hpr hQ_pos.ne' (Nat.dvd_of_mem_primeFactors hp)
      have heq1 : Q.factorization p = 1 := by omega
      rw [heq1, pow_one]
    conv_lhs => rw [hprod]
    exact Finset.prod_congr rfl h1
  rw [hQ_eq] at hcop hord ⊢
  rw [adjoin_squarefree_finset_iff hm (fun p hp => Nat.prime_of_mem_primeFactors hp)
    fun p hp hpm => by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ ∏ q ∈ Q.primeFactors, q := Finset.dvd_prod_of_mem _ hp
      exact hpr.ne_one (Nat.dvd_one.mp ((Nat.dvd_gcd hpm hpdvd).trans hcop.dvd))]
  refine ⟨(pow_modEq_self_mem_A_iff_orderOf hm (by rw [← hQ_eq]; exact hQ1.le)).mpr hord, ?_⟩
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  rw [← hQ_eq]
  exact hdiv p hpr (Nat.dvd_of_mem_primeFactors hp)

/-- Infinite block-step chains imply `(solutionSet k).Infinite`. -/
theorem infinite_of_goodBlockStep {k : ℤ} (hk : k ≠ 1)
    (hm0 : ∃ m₀ : ℕ, m₀ ∈ A k)
    (hstep : ∀ m : ℕ, m ∈ A k → ∃ Q : ℕ, GoodBlockStep k m Q) :
    (solutionSet k).Infinite := by
  refine H_seeded_noncoprime_adjoin_implies_infinite hk ⟨A k, hm0, Set.Subset.rfl, fun m hm => ?_⟩
  obtain ⟨Q, hQ⟩ := hstep m hm
  exact ⟨Q, hQ.1, mem_A_mul_of_goodBlockStep hm hQ⟩

/-! ## 4. Non-AP (`NAPBare` Refutation, `NAPUnbounded`) & Recurrence Alignment (Track D) -/

/-- Bare non-AP condition (without unbounded `Q`): satisfied trivially whenever `A k` has ANY
odd element `Q₀` (with constant `Q = Q₀` and `s_t = Q₀ + t * ord_{Q₀}(2)`). -/
def NAPBare (k : ℤ) : Prop :=
  ∃ S : Set ℕ, S.Infinite ∧ ∀ s ∈ S, ∃ Q : ℕ,
    Odd Q ∧ (Q : ℤ) ∣ (2 : ℤ) ^ s - k ∧
    ∀ p e : ℕ, p.Prime → p ≠ 2 → 1 ≤ e → p ^ e ∣ Q →
      Q ≡ s [MOD orderOf (2 : ZMod (p ^ e))]

/-- Refutation of bare `NAPBare` sufficiency: any single odd `Q ∈ A k` (even if `A k` were finite!)
witnesses `NAPBare k` via the AP `s_t = Q + t * orderOf (2 : ZMod Q)`. -/
theorem bare_NAP_of_odd_mem_A {k : ℤ} {Q : ℕ} (hQodd : Odd Q) (hQA : Q ∈ A k) :
    NAPBare k := by
  have hQpos : 0 < Q := hQodd.pos
  have : NeZero Q := ⟨hQpos.ne'⟩
  let d := orderOf (2 : ZMod Q)
  have hcop2Q : Nat.Coprime 2 Q :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 => by obtain ⟨u, hu⟩ := hQodd; omega
  have hd_pos : 0 < d := by
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime 2 Q).mpr hcop2Q
    have hpos_u : 0 < orderOf u := orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
    dsimp [d]
    rw [← show (u : ZMod Q) = 2 from hu, orderOf_units]
    exact hpos_u
  refine ⟨Set.range (fun t : ℕ => Q + d * t), ?_, ?_⟩
  · have hinj : Function.Injective (fun t : ℕ => Q + d * t) := fun x y hxy =>
      Nat.mul_left_cancel hd_pos (Nat.add_left_cancel hxy)
    exact Set.infinite_range_of_injective hinj
  · rintro _ ⟨t, rfl⟩
    refine ⟨Q, hQodd, ?_, ?_⟩
    · have h2_eq : (2 : ZMod Q) ^ (Q + d * t) = (2 : ZMod Q) ^ Q := by
        rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).2 hQA.2
      push_cast at hz ⊢
      rwa [h2_eq]
    · intro p e hp hp2 he hpe
      have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
      have : NeZero (p ^ e) := ⟨hpe_pos.ne'⟩
      have hdpe_dvd : orderOf (2 : ZMod (p ^ e)) ∣ d := by
        rw [orderOf_dvd_iff_pow_eq_one]
        let φ := ZMod.castHom hpe (ZMod (p ^ e))
        have h1 : (2 : ZMod Q) ^ d = 1 := pow_orderOf_eq_one _
        have h2 : φ ((2 : ZMod Q) ^ d) = φ 1 := by rw [h1]
        rw [map_pow, map_one, map_ofNat] at h2
        exact h2
      have hmod_d : Q ≡ Q + d * t [MOD d] :=
        Nat.ModEq.symm (by change (Q + d * t) % d = Q % d; rw [Nat.add_mul_mod_self_left])
      exact hmod_d.of_dvd hdpe_dvd

/-- Repaired non-AP unbounded exponent-first criterion `NAPUnbounded k`. -/
def NAPUnbounded (k : ℤ) : Prop :=
  ∀ B : ℕ, ∃ s Q : ℕ, Odd Q ∧ B < Q ∧ (Q : ℤ) ∣ (2 : ℤ) ^ s - k ∧
    ∀ p e : ℕ, p.Prime → p ≠ 2 → 1 ≤ e → p ^ e ∣ Q →
      Q ≡ s [MOD orderOf (2 : ZMod (p ^ e))]

/-- Recurrence alignment criterion `RecurrenceAlign k` (SubQ's `R(k)`):
recursive prime extension `Q_{t+1} = Q_t * q_{t+1}` along `s_{t+1} = s_t + orderOf (2 : ZMod Q_t)`. -/
def RecurrenceAlign (k : ℤ) : Prop :=
  ∃ (s Q : ℕ → ℕ),
    Odd (Q 0) ∧ 1 < Q 0 ∧ (Q 0 : ℤ) ∣ (2 : ℤ) ^ (s 0) - k ∧
    Q 0 ≡ s 0 [MOD orderOf (2 : ZMod (Q 0))] ∧
    ∀ t : ℕ, ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ ¬ q ∣ Q t ∧
      s (t + 1) = s t + orderOf (2 : ZMod (Q t)) ∧
      Q (t + 1) = Q t * q ∧
      (q : ℤ) ∣ (2 : ℤ) ^ (s (t + 1)) - k ∧
      q ≡ 1 [MOD orderOf (2 : ZMod (Q t))] ∧
      Q t ≡ s (t + 1) [MOD orderOf (2 : ZMod q)]

private lemma odd_mem_A_of_prime_pow_align {k : ℤ} {Q s : ℕ} (hQodd : Odd Q)
    (hQdvd : (Q : ℤ) ∣ (2 : ℤ) ^ s - k)
    (halign : ∀ p e : ℕ, p.Prime → p ≠ 2 → 1 ≤ e → p ^ e ∣ Q →
      Q ≡ s [MOD orderOf (2 : ZMod (p ^ e))]) :
    Q ∈ A k := by
  have hQ_pos : 0 < Q := hQodd.pos
  refine ⟨hQ_pos, ?_⟩
  have hprod_dvd : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, ((p ^ Q.factorization p : ℕ) : ℤ) ∣ (2 : ℤ) ^ Q - k) →
      ((∏ p ∈ P, p ^ Q.factorization p : ℕ) : ℤ) ∣ (2 : ℤ) ^ Q - k := by
    intro P
    induction P using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert r u hru ih =>
      intro hPr hall
      have hr := hPr r (Finset.mem_insert_self r u)
      have hu : ∀ p ∈ u, p.Prime := fun p hp => hPr p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime (r ^ Q.factorization r) (∏ p ∈ u, p ^ Q.factorization p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hne : r ≠ p := by rintro rfl; exact hru hp
        exact ((Nat.coprime_primes hr (hu p hp)).mpr hne).pow _ _
      rw [Finset.prod_insert hru, Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd
        (hall r (Finset.mem_insert_self r u))
        (ih hu fun p hp => hall p (Finset.mem_insert_of_mem hp))
  have hQ_eq := Nat.prod_primeFactors_pow_factorization hQ_pos.ne'
  conv_lhs => rw [hQ_eq]
  refine hprod_dvd Q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2Q : 2 ∣ Q := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨u, hu⟩ := hQodd; omega
  have he_pos : 1 ≤ Q.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hpr hQ_pos.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hpe_dvd : p ^ Q.factorization p ∣ Q := Nat.ordProj_dvd Q p
  have hmod := halign p (Q.factorization p) hpr hp2 he_pos hpe_dvd
  have : NeZero (p ^ Q.factorization p) := ⟨(pow_pos hpr.pos _).ne'⟩
  have hcop2p : Nat.Coprime 2 (p ^ Q.factorization p) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2p).symm).pow_right (Q.factorization p)
  have h2_eq : (2 : ZMod (p ^ Q.factorization p)) ^ Q =
      (2 : ZMod (p ^ Q.factorization p)) ^ s := by
    let d := orderOf (2 : ZMod (p ^ Q.factorization p))
    have hd_pos : 0 < d := by
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime 2 (p ^ Q.factorization p)).mpr hcop2p
      have hu2 : (u : ZMod (p ^ Q.factorization p)) = 2 := by simpa using hu
      have hpos_u : 0 < orderOf u := orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
      dsimp [d]
      rw [← hu2, orderOf_units]
      exact hpos_u
    have hpow_d : (2 : ZMod (p ^ Q.factorization p)) ^ d = 1 := pow_orderOf_eq_one _
    have hred : ∀ m : ℕ, (2 : ZMod (p ^ Q.factorization p)) ^ m =
        (2 : ZMod (p ^ Q.factorization p)) ^ (m % d) := by
      intro m
      conv_lhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, hpow_d, one_pow, one_mul]
    rw [hred Q, show Q % d = s % d from hmod, ← hred]
  have hpe_dvd_s : ((p ^ Q.factorization p : ℕ) : ℤ) ∣ (2 : ℤ) ^ s - k :=
    (Int.natCast_dvd_natCast.mpr hpe_dvd).trans hQdvd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ Q.factorization p)).2 hpe_dvd_s
  push_cast at hz
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rwa [h2_eq]

/-- `ExpFamAP k → NAPUnbounded k`. -/
theorem ExpFamAP_implies_NAPUnbounded {k : ℤ} (h : ExpFamAP k) : NAPUnbounded k := by
  rcases h with ⟨D, s₀, _, hstep⟩
  intro B
  obtain ⟨Q, hQodd, hB_lt, hQdvd, halign⟩ := hstep B
  exact ⟨s₀ + D * B, Q, hQodd, lt_of_le_of_lt (Nat.lt_two_pow_self.le) hB_lt, hQdvd, halign⟩

/-- `NAPUnbounded k → (solutionSet k).Infinite`. -/
theorem NAPUnbounded_implies_infinite {k : ℤ} (hk : k ≠ 1) (h : NAPUnbounded k) :
    (solutionSet k).Infinite := by
  rw [solutionSet_eq_A hk]
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  obtain ⟨s, Q, hQodd, hB_lt, hQdvd, halign⟩ := h B
  exact ⟨Q, odd_mem_A_of_prime_pow_align hQodd hQdvd halign, hB_lt⟩

/-- `RecurrenceAlign k → (solutionSet k).Infinite`. -/
theorem RecurrenceAlign_implies_infinite {k : ℤ} (hk : k ≠ 1) (h : RecurrenceAlign k) :
    (solutionSet k).Infinite := by
  rcases h with ⟨s, Q, hQ0_odd, hQ0_gt1, hQ0_dvd, hQ0_mod, hstep⟩
  have hQ_mem : ∀ t : ℕ, Odd (Q t) ∧ 1 < Q t ∧ Q t < Q (t + 1) ∧
      (Q t : ℤ) ∣ (2 : ℤ) ^ (s t) - k ∧ Q t ≡ s t [MOD orderOf (2 : ZMod (Q t))] := by
    intro t
    induction t with
    | zero =>
      obtain ⟨q, hq, hq2, _, _, hQ1, _, _, _⟩ := hstep 0
      have hq_ge3 : 3 ≤ q := by have := hq.two_le; omega
      exact ⟨hQ0_odd, hQ0_gt1, by rw [hQ1]; exact lt_mul_of_one_lt_right hQ0_odd.pos (by omega),
        hQ0_dvd, hQ0_mod⟩
    | succ t ih =>
      rcases ih with ⟨hQt_odd, _, _, hQt_dvd, hQt_mod⟩
      obtain ⟨q, hq, hq2, hq_not_dvd, hs_eq, hQ_eq, hq_dvd, hq_mod1, hQt_mod_q⟩ := hstep t
      have hq_odd : Odd q := hq.odd_of_ne_two hq2
      have hQt1_odd : Odd (Q (t + 1)) := by rw [hQ_eq]; exact hQt_odd.mul hq_odd
      have hQt1_gt1 : 1 < Q (t + 1) := by
        rw [hQ_eq]
        have := hq.two_le
        nlinarith [hQt_odd.pos]
      have hQt1_lt : Q (t + 1) < Q (t + 1 + 1) := by
        obtain ⟨q', hq', _, _, _, hQ2, _, _, _⟩ := hstep (t + 1)
        have hq'_ge3 : 3 ≤ q' := by have := hq'.two_le; omega
        rw [hQ2]
        exact lt_mul_of_one_lt_right hQt1_odd.pos (by omega)
      have hcop : Nat.Coprime (Q t) q := (hq.coprime_iff_not_dvd.mpr hq_not_dvd).symm
      have hQt_dvd_next : (Q t : ℤ) ∣ (2 : ℤ) ^ (s (t + 1)) - k := by
        have hQt_pos : 0 < Q t := hQt_odd.pos
        have : NeZero (Q t) := ⟨hQt_pos.ne'⟩
        have h2_eq : (2 : ZMod (Q t)) ^ (s (t + 1)) = (2 : ZMod (Q t)) ^ (s t) := by
          rw [hs_eq, pow_add, pow_orderOf_eq_one, mul_one]
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (Q t)).2 hQt_dvd
        push_cast at hz ⊢
        rwa [h2_eq]
      have hQt1_dvd : (Q (t + 1) : ℤ) ∣ (2 : ℤ) ^ (s (t + 1)) - k := by
        rw [hQ_eq, Nat.cast_mul]
        exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd hQt_dvd_next hq_dvd
      have hQt1_mod : Q (t + 1) ≡ s (t + 1) [MOD orderOf (2 : ZMod (Q (t + 1)))] := by
        have : NeZero (Q t) := ⟨hQt_odd.pos.ne'⟩
        have : Fact q.Prime := ⟨hq⟩
        have : NeZero (Q (t + 1)) := ⟨hQt1_odd.pos.ne'⟩
        let d1 := orderOf (2 : ZMod (Q t))
        let d2 := orderOf (2 : ZMod q)
        let d := orderOf (2 : ZMod (Q (t + 1)))
        have hd_dvd_lcm : d ∣ Nat.lcm d1 d2 := by
          dsimp [d]
          rw [orderOf_dvd_iff_pow_eq_one]
          have hdvd_Z : (Q (t + 1) : ℤ) ∣ (2 : ℤ) ^ Nat.lcm d1 d2 - 1 := by
            rw [hQ_eq, Nat.cast_mul]
            refine (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd ?_ ?_
            · obtain ⟨a, ha⟩ := Nat.dvd_lcm_left d1 d2
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast
              rw [ha, pow_mul, pow_orderOf_eq_one, one_pow, sub_self]
            · obtain ⟨a, ha⟩ := Nat.dvd_lcm_right d1 d2
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast
              rw [ha, pow_mul, pow_orderOf_eq_one, one_pow, sub_self]
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (Q (t + 1))).2 hdvd_Z
          push_cast at hz
          exact sub_eq_zero.mp hz
        have hmod_d1 : Q (t + 1) ≡ s (t + 1) [MOD d1] := by
          rw [hQ_eq]
          have h1 : Q t ≡ s (t + 1) [MOD d1] := by
            have hs_mod : s (t + 1) ≡ s t [MOD d1] := by
              rw [hs_eq]
              change (s t + d1) % d1 = s t % d1
              exact Nat.add_mod_right (s t) d1
            exact hQt_mod.trans hs_mod.symm
          simpa [mul_one] using h1.mul hq_mod1
        have hmod_d2 : Q (t + 1) ≡ s (t + 1) [MOD d2] := by
          rw [hQ_eq]
          have h2ne0 : (2 : ZMod q) ≠ 0 := fun h0 => hq2 (by
            have := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h0)
            exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
          have hd2_dvd_q1 : d2 ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
          have hq_mod1_d2 : q ≡ 1 [MOD d2] := ((Nat.modEq_iff_dvd' hq.one_lt.le).mpr hd2_dvd_q1).symm
          simpa [mul_one] using hQt_mod_q.mul hq_mod1_d2
        rw [Nat.modEq_iff_dvd] at hmod_d1 hmod_d2 ⊢
        have hlcm_nat : Nat.lcm d1 d2 ∣ ((s (t + 1) : ℤ) - Q (t + 1)).natAbs := by
          refine Nat.lcm_dvd ?_ ?_
          · exact Int.natCast_dvd.mp hmod_d1
          · exact Int.natCast_dvd.mp hmod_d2
        exact (Int.natCast_dvd_natCast.mpr (hd_dvd_lcm.trans hlcm_nat)).trans
          (Int.natAbs_dvd.mpr (dvd_refl _))
      exact ⟨hQt1_odd, hQt1_gt1, hQt1_lt, hQt1_dvd, hQt1_mod⟩
  have hQ_in_A : ∀ t : ℕ, Q t ∈ A k := by
    intro t
    obtain ⟨hQt_odd, _, _, hQt_dvd, hQt_mod⟩ := hQ_mem t
    have : NeZero (Q t) := ⟨hQt_odd.pos.ne'⟩
    refine ⟨hQt_odd.pos, ?_⟩
    have h2_eq : (2 : ZMod (Q t)) ^ Q t = (2 : ZMod (Q t)) ^ s t := by
      let d := orderOf (2 : ZMod (Q t))
      have hcop2Q : Nat.Coprime 2 (Q t) :=
        Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 => by obtain ⟨u, hu⟩ := hQt_odd; omega
      have hd_pos : 0 < d := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime 2 (Q t)).mpr hcop2Q
        have hpos_u : 0 < orderOf u := orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
        dsimp [d]
        rw [← show (u : ZMod (Q t)) = 2 from hu, orderOf_units]
        exact hpos_u
      have hpow_d : (2 : ZMod (Q t)) ^ d = 1 := pow_orderOf_eq_one _
      have hred : ∀ m : ℕ, (2 : ZMod (Q t)) ^ m = (2 : ZMod (Q t)) ^ (m % d) := by
        intro m
        conv_lhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, hpow_d, one_pow, one_mul]
      rw [hred (Q t), show Q t % d = s t % d from hQt_mod, ← hred]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (Q t)).2 hQt_dvd
    push_cast at hz ⊢
    rwa [h2_eq]
  refine H_seeded_noncoprime_adjoin_implies_infinite hk ⟨Set.range Q, ⟨Q 0, 0, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩; exact hQ_in_A t
  · rintro _ ⟨t, rfl⟩
    obtain ⟨q, hq, hq2, _, _, hQ_eq, _, _, _⟩ := hstep t
    have hq_ge3 : 3 ≤ q := by have := hq.two_le; omega
    exact ⟨q, by omega, ⟨t + 1, hQ_eq⟩⟩

end ProofGen.Erdos479
