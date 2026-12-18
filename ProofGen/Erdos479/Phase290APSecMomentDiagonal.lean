module

public import ProofGen.Erdos479.Phase270APSecMoment
public import ProofGen.Erdos479.Phase271PsiRateGeneral
public import ProofGen.Erdos479.Phase174ConductorGroup
public import ProofGen.Erdos479.Phase173PsiRate
public import ProofGen.Erdos479.Phase148CentralTypeII

/-!
# Erdős Problem 479: Phase 290 — the principal (diagonal) part of the AP second moment

## What is proved here

For `q ≥ 2`, let `S_q = ∑_{a ∈ unitsIcc q} ψ(X; q, a)` be the principal-character
AP sum and let `R_q = ∑_{n ≤ X, ¬(n,q)=1} Λ(n)` be the von Mangoldt mass carried
by the numbers sharing a prime with `q`.  We prove:

1. `sum_psiAP_eq_psiNat_sub290`: **exactly** `S_q = ψ(X) − R_q`
   (via `psiChi_one_eq_sum_psiAP_general270`, the prime-level character
   computation `psiChi_one_eq_sum_coprime290`, and the split of `ψ(X)` by
   coprimality).
2. `notCoprimeMass_nonneg290`, `notCoprimeMass_le_log290`:
   `0 ≤ R_q ≤ ω(q)·log X` (`sum_vonMangoldt_filter_not_coprime_le174`).
3. `sum_psiAP_sub_sq_le290`:
   `(S_q − X)² ≤ 2(ψ(X) − X)² + 2(ω(q) log X)²`.
4. `sum_inv_totient_le290`: `∑_{q ≤ Q} 1/φ(q) ≤ (1 + log Q)²`
   (via `q ≤ φ(q)·#divisors(q)` and the divisor-sum swap
   `sum_Icc_divisors_eq_sum_Icc_div`).
5. `sq_card_primeFactors_le290`: `ω(q)² ≤ 2q`.
6. `sum_principal_sq_div_totient_le`: from a ψ-rate
   `|ψ(X) − X| ≤ C_ψ X/log⁴X`,
   `∑_{q ≤ levelCut172 X} (S_q − X)²/φ(q)
      ≤ 8 (max C_ψ 1)² X²/log⁴X + 2 X²/log⁴X`.
7. `sum_principal_sq_div_totient_le_unconditional`: the same with the constant
   absorbed, from the unconditional `psiRate_general_proved271 4`.

## What is NOT proved here

This is only the **diagonal** term of the exact split
`apSecMoment_eq_primMass_add_principal270`.  The primitive-character mass
`∑_q (1/φ(q)) ∑_{χ ≠ 1} ‖ψ(X, χ)‖²` is the open Barban–Davenport–Halberstam
(BDH) wall; it is not touched here.  Erdős 479 remains OPEN.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

noncomputable section

/-! ## 1. The principal AP sum is `ψ(X)` minus the primes dividing `q` -/

/-- The von Mangoldt mass `∑_{n ≤ X, ¬(n,q)=1} Λ(n)` removed from `ψ(X)` by the
primes dividing `q`. -/
noncomputable def notCoprimeMass290 (q X : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q),
    ArithmeticFunction.vonMangoldt n

theorem notCoprimeMass_nonneg290 (q X : ℕ) : 0 ≤ notCoprimeMass290 q X :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem notCoprimeMass_le_log290 {q X : ℕ} (hq : 2 ≤ q) :
    notCoprimeMass290 q X ≤ (q.primeFactors.card : ℝ) * Real.log (X : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  exact sum_vonMangoldt_filter_not_coprime_le174

/-- The principal character `ψ(X)`-sum at level `q` is the Λ-mass of the
integers coprime to `q`. -/
theorem psiChi_one_eq_sum_coprime290 {q X : ℕ} :
    psiChi X (1 : DirichletCharacter ℂ q)
      = ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.Coprime q),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
  unfold psiChi
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  have hpt : (1 : DirichletCharacter ℂ q) (n : ZMod q)
      = if n.Coprime q then (1 : ℂ) else 0 := by
    by_cases h : n.Coprime q
    · rw [ite_eq_left h]
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr h)
    · rw [ite_eq_right h]
      exact MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime n q).not.mpr h)
  rw [hpt]
  by_cases h : n.Coprime q
  · rw [ite_eq_left h, ite_eq_left h, mul_one]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- **Principal AP sum, exact form:** `∑_a ψ(X; q, a) = ψ(X) − R_q`. -/
theorem sum_psiAP_eq_psiNat_sub290 {q X : ℕ} (hq : 2 ≤ q) :
    ∑ a ∈ unitsIcc q, psiAP X q a = psiNat173 X - notCoprimeMass290 q X := by
  have hcast := psiChi_one_eq_sum_psiAP_general270 (X := X) hq
  rw [psiChi_one_eq_sum_coprime290] at hcast
  have hpsiNat : ((psiNat173 X : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 X, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
    rw [psiNat173]
    push_cast
    rfl
  have hR : ((notCoprimeMass290 q X : ℝ) : ℂ) =
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
    rw [notCoprimeMass290, Complex.ofReal_sum]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.Icc 1 X)
    (p := fun n => n.Coprime q)
    (f := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
  have hkey : ((∑ a ∈ unitsIcc q, psiAP X q a : ℝ) : ℂ) =
      ((psiNat173 X - notCoprimeMass290 q X : ℝ) : ℂ) := by
    rw [hcast]
    push_cast
    rw [hpsiNat, hR]
    rw [eq_sub_iff_add_eq]
    exact hsplit
  exact Complex.ofReal_inj.mp hkey

/-! ## 2. The pointwise square bound -/

theorem sq_sub_sq_le290 (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

/-- **Pointwise diagonal bound:** `(S_q − X)² ≤ 2(ψ(X) − X)² + 2(ω(q) log X)²`. -/
theorem sum_psiAP_sub_sq_le290 {q X : ℕ} (hq : 2 ≤ q) :
    ((∑ a ∈ unitsIcc q, psiAP X q a) - (X : ℝ)) ^ 2
      ≤ 2 * (psiNat173 X - (X : ℝ)) ^ 2
        + 2 * ((q.primeFactors.card : ℝ) * Real.log (X : ℝ)) ^ 2 := by
  have hR0 := notCoprimeMass_nonneg290 q X
  have hR1 := notCoprimeMass_le_log290 (X := X) hq
  have hM0 : 0 ≤ (q.primeFactors.card : ℝ) * Real.log (X : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg X)
  have hRsq : (notCoprimeMass290 q X) ^ 2
      ≤ ((q.primeFactors.card : ℝ) * Real.log (X : ℝ)) ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul hR1 hR1 hR0 hM0
  rw [sum_psiAP_eq_psiNat_sub290 hq]
  calc ((psiNat173 X - notCoprimeMass290 q X) - (X : ℝ)) ^ 2
      = ((psiNat173 X - (X : ℝ)) - notCoprimeMass290 q X) ^ 2 := by ring_nf
    _ ≤ 2 * (psiNat173 X - (X : ℝ)) ^ 2 + 2 * (notCoprimeMass290 q X) ^ 2 :=
        sq_sub_sq_le290 _ _
    _ ≤ 2 * (psiNat173 X - (X : ℝ)) ^ 2
          + 2 * ((q.primeFactors.card : ℝ) * Real.log (X : ℝ)) ^ 2 := by linarith

/-! ## 3. Harmonic-type weight bounds -/

theorem sq_le_two_pow_succ290 (k : ℕ) : k ^ 2 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.lt_or_ge n 3 with hn | hn
    · interval_cases n <;> norm_num
    · have hstep : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
      calc (n + 1) ^ 2 ≤ 2 * n ^ 2 := hstep
        _ ≤ 2 * 2 ^ (n + 1) := by linarith
        _ = 2 ^ (n + 2) := by
            rw [show n + 2 = n + 1 + 1 by ring, pow_succ]
            ring

theorem two_pow_card_primeFactors_le290 {q : ℕ} (hq : q ≠ 0) :
    2 ^ q.primeFactors.card ≤ q := by
  calc 2 ^ q.primeFactors.card = ∏ p ∈ q.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ q.primeFactors, p := by
        apply Finset.prod_le_prod
        intro p hp
        exact (Nat.mem_primeFactors.mp hp).1.two_le
    _ ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.prod_primeFactors_dvd q)

/-- `ω(q)² ≤ 2q`. -/
theorem sq_card_primeFactors_le290 (q : ℕ) :
    ((q.primeFactors.card : ℕ) : ℝ) ^ 2 ≤ 2 * (q : ℝ) := by
  have hnat : q.primeFactors.card ^ 2 ≤ 2 * q := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · have h2 := two_pow_card_primeFactors_le290 hq
      calc q.primeFactors.card ^ 2 ≤ 2 ^ (q.primeFactors.card + 1) := sq_le_two_pow_succ290 _
        _ = 2 ^ q.primeFactors.card * 2 := by rw [pow_succ]
        _ ≤ q * 2 := Nat.mul_le_mul_right 2 h2
        _ = 2 * q := by ring
  calc ((q.primeFactors.card : ℕ) : ℝ) ^ 2 = ((q.primeFactors.card ^ 2 : ℕ) : ℝ) := by
        push_cast; ring
    _ ≤ ((2 * q : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = 2 * (q : ℝ) := by push_cast; ring

theorem prod_primeFactors_le290 (q : ℕ) :
    ∏ p ∈ q.primeFactors, p
      ≤ (∏ p ∈ q.primeFactors, (p - 1)) * 2 ^ q.primeFactors.card := by
  calc ∏ p ∈ q.primeFactors, p ≤ ∏ p ∈ q.primeFactors, (2 * (p - 1)) := by
        apply Finset.prod_le_prod
        intro p hp
        have h2 := (Nat.mem_primeFactors.mp hp).1.two_le
        omega
    _ = (∏ p ∈ q.primeFactors, (p - 1)) * 2 ^ q.primeFactors.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
        ring

theorem pow_two_card_le_card_divisors290 {q : ℕ} (hq : q ≠ 0) :
    2 ^ q.primeFactors.card ≤ q.divisors.card := by
  rw [Nat.card_divisors hq]
  calc 2 ^ q.primeFactors.card = ∏ p ∈ q.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ q.primeFactors, (q.factorization p + 1) := by
        apply Finset.prod_le_prod
        intro p hp
        have hpp := (Nat.mem_primeFactors.mp hp).1
        have hdvd := (Nat.mem_primeFactors.mp hp).2.1
        have := hpp.factorization_pos_of_dvd hq hdvd
        omega

/-- `q ≤ φ(q) · #divisors(q)`. -/
theorem le_totient_mul_card_divisors290 {q : ℕ} (hq : q ≠ 0) :
    q ≤ q.totient * q.divisors.card := by
  have hT : 0 < ∏ p ∈ q.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hp => by
      have h2 := (Nat.mem_primeFactors.mp hp).1.two_le
      omega
  have hchain : q * (∏ p ∈ q.primeFactors, (p - 1))
      ≤ (q.totient * q.divisors.card) * (∏ p ∈ q.primeFactors, (p - 1)) := by
    calc q * (∏ p ∈ q.primeFactors, (p - 1))
        = q.totient * ∏ p ∈ q.primeFactors, p := by
          rw [Nat.totient_mul_prod_primeFactors]
      _ ≤ q.totient * ((∏ p ∈ q.primeFactors, (p - 1)) * 2 ^ q.primeFactors.card) :=
          Nat.mul_le_mul_left _ (prod_primeFactors_le290 q)
      _ ≤ q.totient * ((∏ p ∈ q.primeFactors, (p - 1)) * q.divisors.card) := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul_left _ (pow_two_card_le_card_divisors290 hq)
      _ = (q.totient * q.divisors.card) * (∏ p ∈ q.primeFactors, (p - 1)) := by ring
  exact Nat.le_of_mul_le_mul_right hchain hT

theorem inv_totient_le_card_divisors_div290 {q : ℕ} (hq : q ≠ 0) :
    (1 : ℝ) / (q.totient : ℝ) ≤ (q.divisors.card : ℝ) / (q : ℝ) := by
  have h := le_totient_mul_card_divisors290 hq
  have h' : (q : ℝ) ≤ (q.totient : ℝ) * (q.divisors.card : ℝ) := by exact_mod_cast h
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hφpos : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)
  calc (1 : ℝ) / (q.totient : ℝ) = 1 / (q : ℝ) * ((q : ℝ) / (q.totient : ℝ)) := by
        field_simp
    _ ≤ 1 / (q : ℝ) * (q.divisors.card : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ hφpos]
        linarith
    _ = (q.divisors.card : ℝ) / (q : ℝ) := by ring

/-- **Harmonic weight bound:** `∑_{q ≤ Q} 1/φ(q) ≤ (1 + log Q)²`. -/
theorem sum_inv_totient_le290 (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)
      ≤ (1 + Real.log (Q : ℝ)) ^ 2 := by
  have hstep1 : ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)
      ≤ ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) / (q : ℝ) := by
    apply Finset.sum_le_sum
    intro q hq
    exact inv_totient_le_card_divisors_div290 (by have := (Finset.mem_Icc.mp hq).1; omega)
  have hstep2 : ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) / (q : ℝ)
      = ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)
          * ∑ k ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (k : ℝ) := by
    have hterm : ∀ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) / (q : ℝ)
        = ∑ d ∈ q.divisors, (1 : ℝ) / (d : ℝ) * ((1 : ℝ) / ((q / d : ℕ) : ℝ)) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hq0 : q ≠ 0 := by omega
      have hcard : (q.divisors.card : ℝ) = ∑ _d ∈ q.divisors, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨hdvd, -⟩ := Nat.mem_divisors.mp hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hkpos : 0 < q / d :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hdvd) hdpos
      have hqeq : (d : ℝ) * ((q / d : ℕ) : ℝ) = (q : ℝ) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
      rw [← hqeq, div_mul_div_comm, one_mul]
    rw [Finset.sum_congr rfl hterm,
      sum_Icc_divisors_eq_sum_Icc_div (fun d k => (1 : ℝ) / (d : ℝ) * ((1 : ℝ) / (k : ℝ))) Q]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
  have hstep3 : ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)
        * ∑ k ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (k : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) * (1 + Real.log (Q : ℝ)) := by
    apply Finset.sum_le_sum
    intro d hd
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hk1 : ∑ k ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (k : ℝ)
        ≤ 1 + Real.log ((Q / d : ℕ) : ℝ) := by
      have h := harmonic_le_one_add_log (Q / d)
      have heq : ((harmonic (Q / d) : ℚ) : ℝ)
          = ∑ k ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (k : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp [one_div]
      rw [← heq]
      exact h
    have hlog : Real.log ((Q / d : ℕ) : ℝ) ≤ Real.log (Q : ℝ) := by
      apply Real.log_le_log
      · have h1 : 1 ≤ Q / d :=
          Nat.one_le_div_iff (by have := (Finset.mem_Icc.mp hd).1; omega)
            |>.mpr (Finset.mem_Icc.mp hd).2
        exact_mod_cast h1
      · exact_mod_cast Nat.div_le_self Q d
    linarith
  have hstep4 : ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) * (1 + Real.log (Q : ℝ))
      = (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) * (1 + Real.log (Q : ℝ)) := by
    rw [Finset.sum_mul]
  have hstep5 : ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (Q : ℝ) := by
    have h := harmonic_le_one_add_log Q
    have heq : ((harmonic Q : ℚ) : ℝ) = ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp [one_div]
    rw [← heq]
    exact h
  have hnn : 0 ≤ 1 + Real.log (Q : ℝ) := by
    have := Real.log_natCast_nonneg Q
    linarith
  calc ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)
      ≤ ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) / (q : ℝ) := hstep1
    _ = ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)
          * ∑ k ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (k : ℝ) := hstep2
    _ ≤ ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) * (1 + Real.log (Q : ℝ)) := hstep3
    _ = (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) * (1 + Real.log (Q : ℝ)) := hstep4
    _ ≤ (1 + Real.log (Q : ℝ)) * (1 + Real.log (Q : ℝ)) := by
        apply mul_le_mul_of_nonneg_right hstep5 hnn
    _ = (1 + Real.log (Q : ℝ)) ^ 2 := by ring

/-! ## 4. The diagonal second-moment bound -/

theorem sum_principal_sq_div_totient_le {Cψ : ℝ} {X0 : ℕ}
    (hψ : ∀ X : ℕ, X0 ≤ X →
      |psiNat173 X - (X : ℝ)| ≤ Cψ * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    {X : ℕ} (hX : 3 ≤ X) (hXX0 : X0 ≤ X) :
    (∑ q ∈ Finset.Icc 2 (levelCut172 X),
        ((∑ a ∈ unitsIcc q, psiAP X q a) - (X : ℝ)) ^ 2 / (q.totient : ℝ))
      ≤ 8 * (max Cψ 1) ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4
        + 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := by
  set L : ℝ := Real.log (X : ℝ) with hL
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hL1 : 1 ≤ L := by
    rw [hL]
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
      _ ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) h3
  have hLpos : 0 < L := by linarith
  -- the cutoff level
  have hQle : ((levelCut172 X : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) / L ^ 3 := by
    rw [levelCut172, ← hL]
    exact Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hLpos.le 3))
  have hQle_sqrt : ((levelCut172 X : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL1
    calc ((levelCut172 X : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) / L ^ 3 := hQle
      _ ≤ Real.sqrt (X : ℝ) / 1 := by
          apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) zero_lt_one hL3
      _ = Real.sqrt (X : ℝ) := by rw [div_one]
  have hlogQ : Real.log ((levelCut172 X : ℕ) : ℝ) ≤ L / 2 := by
    rcases Nat.eq_zero_or_pos (levelCut172 X) with hQ0 | hQpos
    · rw [hQ0]
      simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · have hpos : (0 : ℝ) < (levelCut172 X : ℕ) := by exact_mod_cast hQpos
      have h := Real.log_le_log hpos hQle_sqrt
      rw [Real.log_sqrt (by positivity)] at h
      rw [hL]
      linarith
  have hQ2 : ((levelCut172 X : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) / L ^ 6 := by
    have h0 : (0 : ℝ) ≤ (levelCut172 X : ℕ) := Nat.cast_nonneg _
    calc ((levelCut172 X : ℕ) : ℝ) ^ 2 ≤ (Real.sqrt (X : ℝ) / L ^ 3) ^ 2 :=
          pow_le_pow_left₀ h0 hQle 2
      _ = (X : ℝ) / L ^ 6 := by
          rw [div_pow, Real.sq_sqrt (by positivity)]
          have h6 : (L ^ 3) ^ 2 = L ^ 6 := by ring
          rw [h6]
  -- the ψ-rate, squared
  have hCmax : Cψ ≤ max Cψ 1 := le_max_left _ _
  have hpsi : (psiNat173 X - (X : ℝ)) ^ 2 ≤ (max Cψ 1) ^ 2 * (X : ℝ) ^ 2 / L ^ 8 := by
    have h := hψ X hXX0
    rw [← hL] at h
    have hle : |psiNat173 X - (X : ℝ)| ≤ max Cψ 1 * ((X : ℝ) / L ^ 4) := by
      calc |psiNat173 X - (X : ℝ)| ≤ Cψ * (X : ℝ) / L ^ 4 := h
        _ = Cψ * ((X : ℝ) / L ^ 4) := by ring
        _ ≤ max Cψ 1 * ((X : ℝ) / L ^ 4) :=
            mul_le_mul_of_nonneg_right hCmax (by positivity)
    have h3 : (psiNat173 X - (X : ℝ)) ^ 2 = |psiNat173 X - (X : ℝ)| ^ 2 := by
      rw [sq_abs]
    rw [h3]
    calc |psiNat173 X - (X : ℝ)| ^ 2 ≤ (max Cψ 1 * ((X : ℝ) / L ^ 4)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ = (max Cψ 1) ^ 2 * ((X : ℝ) / L ^ 4) ^ 2 := by ring
      _ = (max Cψ 1) ^ 2 * (X : ℝ) ^ 2 / L ^ 8 := by
          rw [div_pow]
          have h8 : (L ^ 4) ^ 2 = L ^ 8 := by ring
          rw [h8]
          ring
  have hcoef : 0 ≤ 2 * (max Cψ 1) ^ 2 * (X : ℝ) ^ 2 / L ^ 8 := by positivity
  -- per-term bound
  have hterm : ∀ q ∈ Finset.Icc 2 (levelCut172 X),
      ((∑ a ∈ unitsIcc q, psiAP X q a) - (X : ℝ)) ^ 2 / (q.totient : ℝ)
        ≤ (2 * (max Cψ 1) ^ 2 * (X : ℝ) ^ 2 / L ^ 8) * (1 / (q.totient : ℝ))
          + (2 * L ^ 2) * (((q.primeFactors.card : ℝ) ^ 2) / (q.totient : ℝ)) := by
    intro q hq
    have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
    have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
    have hsq := sum_psiAP_sub_sq_le290 (X := X) hq2
    have hfirst : 2 * (psiNat173 X - (X : ℝ)) ^ 2 / (q.totient : ℝ)
        ≤ 2 * ((max Cψ 1) ^ 2 * (X : ℝ) ^ 2 / L ^ 8) / (q.totient : ℝ) := by
      apply div_le_div_of_nonneg_right _ hφpos.le
      linarith [hpsi]
    calc ((∑ a ∈ unitsIcc q, psiAP X q a) - (X : ℝ)) ^ 2 / (q.totient : ℝ)
        ≤ (2 * (psiNat173 X - (X : ℝ)) ^ 2
            + 2 * ((q.primeFactors.card : ℝ) * Real.log (X : ℝ)) ^ 2) / (q.totient : ℝ) :=
          div_le_div_of_nonneg_right hsq hφpos.le
      _ = 2 * (psiNat173 X - (X : ℝ)) ^ 2 / (q.totient : ℝ)
            + 2 * ((q.primeFactors.card : ℝ) * L) ^ 2 / (q.totient : ℝ) := by
          rw [← hL]
          ring
      _ ≤ 2 * ((max Cψ 1) ^ 2 * (X : ℝ) ^ 2 / L ^ 8) / (q.totient : ℝ)
            + 2 * ((q.primeFactors.card : ℝ) * L) ^ 2 / (q.totient : ℝ) := by
          linarith [hfirst]
      _ = (2 * (max Cψ 1) ^ 2 * (X : ℝ) ^ 2 / L ^ 8) * (1 / (q.totient : ℝ))
            + (2 * L ^ 2) * (((q.primeFactors.card : ℝ) ^ 2) / (q.totient : ℝ)) := by
          ring
  -- weights
  have hweight1 : (∑ q ∈ Finset.Icc 2 (levelCut172 X), (1 : ℝ) / (q.totient : ℝ))
      ≤ (1 + L / 2) ^ 2 := by
    have hsub : (∑ q ∈ Finset.Icc 2 (levelCut172 X), (1 : ℝ) / (q.totient : ℝ))
        ≤ ∑ q ∈ Finset.Icc 1 (levelCut172 X), (1 : ℝ) / (q.totient : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hq
        exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      · intro q _ _
        positivity
    have hb0 : 0 ≤ 1 + Real.log ((levelCut172 X : ℕ) : ℝ) := by
      have := Real.log_natCast_nonneg (levelCut172 X)
      linarith
    calc (∑ q ∈ Finset.Icc 2 (levelCut172 X), (1 : ℝ) / (q.totient : ℝ))
        ≤ ∑ q ∈ Finset.Icc 1 (levelCut172 X), (1 : ℝ) / (q.totient : ℝ) := hsub
      _ ≤ (1 + Real.log ((levelCut172 X : ℕ) : ℝ)) ^ 2 := sum_inv_totient_le290 _
      _ ≤ (1 + L / 2) ^ 2 := pow_le_pow_left₀ hb0 (by linarith [hlogQ]) 2
  have hweight2 : (∑ q ∈ Finset.Icc 2 (levelCut172 X),
        ((q.primeFactors.card : ℝ) ^ 2) / (q.totient : ℝ))
      ≤ 2 * ((levelCut172 X : ℕ) : ℝ) ^ 2 := by
    have hstep : ∀ q ∈ Finset.Icc 2 (levelCut172 X),
        ((q.primeFactors.card : ℝ) ^ 2) / (q.totient : ℝ) ≤ 2 * (q : ℝ) := by
      intro q hq
      have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
      have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by
        have h : 0 < q.totient := Nat.totient_pos.mpr (by omega)
        exact_mod_cast h
      calc ((q.primeFactors.card : ℝ) ^ 2) / (q.totient : ℝ)
          ≤ ((q.primeFactors.card : ℝ) ^ 2) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hφ1
        _ = ((q.primeFactors.card : ℝ)) ^ 2 := by ring
        _ ≤ 2 * (q : ℝ) := sq_card_primeFactors_le290 q
    calc (∑ q ∈ Finset.Icc 2 (levelCut172 X),
          ((q.primeFactors.card : ℝ) ^ 2) / (q.totient : ℝ))
        ≤ ∑ q ∈ Finset.Icc 2 (levelCut172 X), 2 * (q : ℝ) := Finset.sum_le_sum hstep
      _ = 2 * ∑ q ∈ Finset.Icc 2 (levelCut172 X), (q : ℝ) := by rw [Finset.mul_sum]
      _ ≤ 2 * ∑ q ∈ Finset.Icc 1 (levelCut172 X), (q : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro q hq
            obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hq
            exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
          · intro q _ _
            positivity
      _ ≤ 2 * ((levelCut172 X : ℕ) : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          calc ∑ q ∈ Finset.Icc 1 (levelCut172 X), (q : ℝ)
              ≤ ∑ q ∈ Finset.Icc 1 (levelCut172 X), ((levelCut172 X : ℕ) : ℝ) := by
                apply Finset.sum_le_sum
                intro q hq
                exact_mod_cast (Finset.mem_Icc.mp hq).2
            _ = ((Finset.Icc 1 (levelCut172 X)).card : ℝ) * ((levelCut172 X : ℕ) : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((levelCut172 X : ℕ) : ℝ) ^ 2 := by
                have hc : (Finset.Icc 1 (levelCut172 X)).card = levelCut172 X := by
                  rw [Nat.card_Icc]; omega
                rw [hc, sq]
  -- the two final summands
  have hkey : (1 + L / 2) ^ 2 ≤ 4 * L ^ 4 := by
    have hLle4 : L ≤ L ^ 4 := by
      have h := pow_le_pow_right₀ hL1 (show 1 ≤ 4 by norm_num)
      simpa using h
    have hL2le4 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (show 2 ≤ 4 by norm_num)
    have h1le4 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ hL1
    nlinarith [hLle4, hL2le4, h1le4]
  have hfirst : (2 * (max Cψ 1) ^ 2 * (X : ℝ) ^ 2 / L ^ 8) * (1 + L / 2) ^ 2
      ≤ 8 * (max Cψ 1) ^ 2 * (X : ℝ) ^ 2 / L ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hkey hcoef
    calc (2 * (max Cψ 1) ^ 2 * (X : ℝ) ^ 2 / L ^ 8) * (1 + L / 2) ^ 2
        ≤ (2 * (max Cψ 1) ^ 2 * (X : ℝ) ^ 2 / L ^ 8) * (4 * L ^ 4) := hmul
      _ = 8 * (max Cψ 1) ^ 2 * (X : ℝ) ^ 2 / L ^ 4 := by
          field_simp
          ring
  have hsecond : (2 * L ^ 2) * (2 * ((levelCut172 X : ℕ) : ℝ) ^ 2) ≤ 2 * (X : ℝ) ^ 2 / L ^ 4 := by
    have h1 : (2 * L ^ 2) * (2 * ((levelCut172 X : ℕ) : ℝ) ^ 2)
        = 4 * L ^ 2 * ((levelCut172 X : ℕ) : ℝ) ^ 2 := by ring
    rw [h1]
    have h2 : 4 * L ^ 2 * ((levelCut172 X : ℕ) : ℝ) ^ 2 ≤ 4 * L ^ 2 * ((X : ℝ) / L ^ 6) :=
      mul_le_mul_of_nonneg_left hQ2 (by positivity)
    have h3 : 4 * L ^ 2 * ((X : ℝ) / L ^ 6) = 4 * (X : ℝ) / L ^ 4 := by
      field_simp
    have h4 : 4 * (X : ℝ) / L ^ 4 ≤ 2 * (X : ℝ) ^ 2 / L ^ 4 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hX3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      nlinarith
    linarith
  -- assemble
  calc (∑ q ∈ Finset.Icc 2 (levelCut172 X),
        ((∑ a ∈ unitsIcc q, psiAP X q a) - (X : ℝ)) ^ 2 / (q.totient : ℝ))
      ≤ ∑ q ∈ Finset.Icc 2 (levelCut172 X),
          ((2 * (max Cψ 1) ^ 2 * (X : ℝ) ^ 2 / L ^ 8) * (1 / (q.totient : ℝ))
            + (2 * L ^ 2) * (((q.primeFactors.card : ℝ) ^ 2) / (q.totient : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = (2 * (max Cψ 1) ^ 2 * (X : ℝ) ^ 2 / L ^ 8)
          * (∑ q ∈ Finset.Icc 2 (levelCut172 X), (1 : ℝ) / (q.totient : ℝ))
        + (2 * L ^ 2)
          * (∑ q ∈ Finset.Icc 2 (levelCut172 X),
              ((q.primeFactors.card : ℝ) ^ 2) / (q.totient : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (2 * (max Cψ 1) ^ 2 * (X : ℝ) ^ 2 / L ^ 8) * (1 + L / 2) ^ 2
        + (2 * L ^ 2) * (2 * ((levelCut172 X : ℕ) : ℝ) ^ 2) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hweight1 hcoef
        · exact mul_le_mul_of_nonneg_left hweight2 (by positivity)
    _ ≤ 8 * (max Cψ 1) ^ 2 * (X : ℝ) ^ 2 / L ^ 4 + 2 * (X : ℝ) ^ 2 / L ^ 4 := by
        linarith [hfirst, hsecond]

/-- **Unconditional diagonal second-moment bound**, with the constant absorbed,
from `psiRate_general_proved271 4`. -/
theorem sum_principal_sq_div_totient_le_unconditional :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, max 3 X₀ ≤ X →
      (∑ q ∈ Finset.Icc 2 (levelCut172 X),
        ((∑ a ∈ unitsIcc q, psiAP X q a) - (X : ℝ)) ^ 2 / (q.totient : ℝ))
      ≤ C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := by
  obtain ⟨Cψ, hCψ, X₀, hX₀⟩ := psiRate_general_proved271 4
  have hCpos : 0 < 8 * (max Cψ 1) ^ 2 + 2 := by
    have h1 : (0 : ℝ) < max Cψ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    nlinarith [sq_nonneg (max Cψ 1)]
  refine ⟨8 * (max Cψ 1) ^ 2 + 2, hCpos, X₀, fun X hX => ?_⟩
  have h3 : 3 ≤ X := le_trans (le_max_left _ _) hX
  have hXX0 : X₀ ≤ X := le_trans (le_max_right _ _) hX
  have h := sum_principal_sq_div_totient_le (Cψ := Cψ) (X0 := X₀)
    (fun Y hY => hX₀ Y hY) h3 hXX0
  calc (∑ q ∈ Finset.Icc 2 (levelCut172 X),
        ((∑ a ∈ unitsIcc q, psiAP X q a) - (X : ℝ)) ^ 2 / (q.totient : ℝ))
      ≤ 8 * (max Cψ 1) ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4
          + 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := h
    _ = (8 * (max Cψ 1) ^ 2 + 2) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4 := by ring

end

end ProofGen.Erdos479
