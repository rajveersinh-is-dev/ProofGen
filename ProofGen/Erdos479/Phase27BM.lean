module

public import ProofGen.Erdos479.Phase26LSQ

/-!
# Erdős Problem 479: Phase 27 — Bilinear First-Moment Hypothesis (BMHyp)

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

An explicit large-sieve-strength **first-moment** hypothesis over admLe
primes, in bilinear form:

`BMHypFour k`: for every coefficient system `β : ℕ → ℂ` with `‖β q‖ ≤ 1`,
`Σ_{p≤X} Σ_{q∈big(p)} β(q)·(1[q≡a_p] − 1/φ(d_p)) = o(Main(X))`.

Formalized here: the double-sum definition, the specialization identity at
`β ≡ 1` (inner sum `= ν_p − main_p`), hence **BMHyp ⟹ HT-AD**, and complete
chains from BMHyp in both tracks.

**Honest labeling (Phase 27 audits):** BMHyp is *stronger* than HT-AD
(uniform over β; HT-AD is the β≡1 case). Its heuristic truth under
adversarial per-q phases is doubtful (S2/S3): the derivation BMHyp⟹HT-AD
is specialization, and BMHyp's analytic content is strictly greater than
HT-AD's. No claim is made that BMHyp is provable or plausible — it
pinpoints exactly where uniformity over phases breaks the large-sieve
analogy. See `PHASE27_BM_DESIGN.md` / `PHASE27_BM_REDTEAM.md`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- Bilinear double sum (base 4) with coefficient system `β`. -/
noncomputable def bmSumFour (β : ℕ → ℂ) (k : ℤ) (X : ℕ) : ℂ :=
  ∑ p ∈ admLeFour k X, ∑ q ∈ bigPrimeDivsFour k p, β q *
    (((if (q : ZMod (ordFour p)) =
      ((discLogFour k p : ℕ) : ZMod (ordFour p)) then (1 : ℂ) else 0)) -
      (Nat.totient (ordFour p) : ℂ)⁻¹)

/-- Bilinear double sum (base 2). -/
noncomputable def bmSumTwo (β : ℕ → ℂ) (k : ℤ) (X : ℕ) : ℂ :=
  ∑ p ∈ admLeTwo k X, ∑ q ∈ bigPrimeDivsTwo k p, β q *
    (((if (q : ZMod (ordTwo p)) =
      ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) then (1 : ℂ) else 0)) -
      (Nat.totient (ordTwo p) : ℂ)⁻¹)

/-- **Bilinear mean-value hypothesis (base 4).** Uniform over bounded
coefficient systems `β`. Stronger than HT-AD (see module doc). -/
def BMHypFour (k : ℤ) : Prop :=
  ∀ β : ℕ → ℂ, (∀ q, ‖β q‖ ≤ 1) →
    Asymptotics.IsLittleO Filter.atTop (bmSumFour β k)
      (fun X => ((mainFour k X : ℝ) : ℂ))

/-- **Bilinear mean-value hypothesis (base 2).** -/
def BMHypTwo (k : ℤ) : Prop :=
  ∀ β : ℕ → ℂ, (∀ q, ‖β q‖ ≤ 1) →
    Asymptotics.IsLittleO Filter.atTop (bmSumTwo β k)
      (fun X => ((mainTwo k X : ℝ) : ℂ))

/-- Per-prime inner sum at `β ≡ 1` (base 4): `Σ_q (1[q≡a_p] − 1/φ_p) = ν_p − main_p`. -/
theorem bmSumFour_one_per_prime {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k) :
    (∑ q ∈ bigPrimeDivsFour k p,
      (((if (q : ZMod (ordFour p)) =
        ((discLogFour k p : ℕ) : ZMod (ordFour p)) then (1 : ℂ) else 0)) -
        (Nat.totient (ordFour p) : ℂ)⁻¹)) =
    (((nuFour k p : ℝ) - mainTermFour k p : ℝ) : ℂ) := by
  have hfilter : (bigPrimeDivsFour k p).filter (fun q : ℕ =>
        (q : ZMod (ordFour p)) =
          ((discLogFour k p : ℕ) : ZMod (ordFour p))) =
      hitPrimeDivsFour k p := by
    unfold hitPrimeDivsFour
    apply Finset.filter_congr
    intro q _
    constructor
    · intro h
      have h' : discLogFour k p ≡ q [MOD ordFour p] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp h.symm
      exact h'.symm
    · intro h
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ q ∈ bigPrimeDivsFour k p,
        ((if (q : ZMod (ordFour p)) =
          ((discLogFour k p : ℕ) : ZMod (ordFour p)) then (1 : ℂ) else 0))) =
      ((nuFour k p : ℝ) : ℂ) := by
    rw [Finset.sum_boole, hfilter]
    rfl
  rw [h1]
  have h2 : (∑ _q ∈ bigPrimeDivsFour k p, (Nat.totient (ordFour p) : ℂ)⁻¹) =
      ((mainTermFour k p : ℝ) : ℂ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold mainTermFour omegaFour
    push_cast
    rw [div_eq_mul_inv]
  rw [h2]
  push_cast
  ring

/-- Per-prime inner sum at `β ≡ 1` (base 2). -/
theorem bmSumTwo_one_per_prime {k : ℤ} {p : ℕ} (hp : p ∈ admissibleTwoPrimes k) :
    (∑ q ∈ bigPrimeDivsTwo k p,
      (((if (q : ZMod (ordTwo p)) =
        ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) then (1 : ℂ) else 0)) -
        (Nat.totient (ordTwo p) : ℂ)⁻¹)) =
    (((nuTwo k p : ℝ) - mainTermTwo k p : ℝ) : ℂ) := by
  have hfilter : (bigPrimeDivsTwo k p).filter (fun q : ℕ =>
        (q : ZMod (ordTwo p)) =
          ((discLogTwo k p : ℕ) : ZMod (ordTwo p))) =
      hitPrimeDivsTwo k p := by
    unfold hitPrimeDivsTwo
    apply Finset.filter_congr
    intro q _
    constructor
    · intro h
      have h' : discLogTwo k p ≡ q [MOD ordTwo p] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp h.symm
      exact h'.symm
    · intro h
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ q ∈ bigPrimeDivsTwo k p,
        ((if (q : ZMod (ordTwo p)) =
          ((discLogTwo k p : ℕ) : ZMod (ordTwo p)) then (1 : ℂ) else 0))) =
      ((nuTwo k p : ℝ) : ℂ) := by
    rw [Finset.sum_boole, hfilter]
    rfl
  rw [h1]
  have h2 : (∑ _q ∈ bigPrimeDivsTwo k p, (Nat.totient (ordTwo p) : ℂ)⁻¹) =
      ((mainTermTwo k p : ℝ) : ℂ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold mainTermTwo omegaTwo
    push_cast
    rw [div_eq_mul_inv]
  rw [h2]
  push_cast
  ring

/-- Summed specialization (base 4): `bmSum` at `β≡1` equals cast of `νSum−Main`. -/
theorem bmSumFour_one (k : ℤ) (X : ℕ) :
    bmSumFour (fun _ => 1) k X = (((nuSumFour k X - mainFour k X : ℝ)) : ℂ) := by
  unfold bmSumFour nuSumFour mainFour
  rw [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have h := bmSumFour_one_per_prime (mem_admLeFour_iff.mp hp).2
  simp only [one_mul]
  rw [h]
  push_cast
  ring

/-- Summed specialization (base 2). -/
theorem bmSumTwo_one (k : ℤ) (X : ℕ) :
    bmSumTwo (fun _ => 1) k X = (((nuSumTwo k X - mainTwo k X : ℝ)) : ℂ) := by
  unfold bmSumTwo nuSumTwo mainTwo
  rw [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have h := bmSumTwo_one_per_prime (mem_admLeTwo_iff.mp hp).2
  simp only [one_mul]
  rw [h]
  push_cast
  ring

/-- **BMHyp ⟹ HT-AD (base 4)** by specialization at `β ≡ 1`. -/
theorem HTADFour_of_BMHypFour {k : ℤ} (h : BMHypFour k) : HTADFour k := by
  have h1 := h (fun _ => 1) (fun q => by simp)
  unfold HTADFour
  rw [Asymptotics.isLittleO_iff] at h1 ⊢
  intro c hc
  filter_upwards [h1 hc] with X hX
  rw [bmSumFour_one, Complex.norm_real, Complex.norm_real] at hX
  exact hX

/-- **BMHyp ⟹ HT-AD (base 2).** -/
theorem HTADTwo_of_BMHypTwo {k : ℤ} (h : BMHypTwo k) : HTADTwo k := by
  have h1 := h (fun _ => 1) (fun q => by simp)
  unfold HTADTwo
  rw [Asymptotics.isLittleO_iff] at h1 ⊢
  intro c hc
  filter_upwards [h1 hc] with X hX
  rw [bmSumTwo_one, Complex.norm_real, Complex.norm_real] at hX
  exact hX

/-- **Complete BM chain (base 4, even k).** -/
theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_BMHypFour
    {k : ℤ} (hk_even : Even k) (hk : k ≠ 0)
    (habc : AbcConjecture)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop)
    (hbm : BMHypFour k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_HTADFour
    hk_even hk habc hS (HTADFour_of_BMHypFour hbm)

/-- **Complete BM chain (base 2).** -/
theorem solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_BMHypTwo
    {k : ℤ} (hk1 : k ≠ 1) {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleTwoPrimes k → 0 < omegaTwo k p)
    (hS : Filter.Tendsto (sumInvPrimeTwo k) Filter.atTop Filter.atTop)
    (hbm : BMHypTwo k) :
    (solutionSet k).Infinite :=
  solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_HTADTwo
    hk1 hω hS (HTADTwo_of_BMHypTwo hbm)

/-- **k=6 census alias:** `6611474 = 2·211·15667 ∈ A 6` — the unique
certified seed for k=6 in box p≤10⁶, q≤10⁷ (Phase 27 S1, already formalized
in Phase 9 as `even_six_anchored_witness`). -/
theorem mem_A_6_6611474 : 6611474 ∈ A 6 :=
  even_six_anchored_witness.2

end ProofGen.Erdos479
