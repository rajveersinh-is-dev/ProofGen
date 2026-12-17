module

public import ProofGen.Erdos479.Phase174ConductorGroup

/-!
# Erdős Problem 479: Phase 175 — G3: two-sided `π ↔ ψ` conversion at modulus `q`

## What is proved

Let `θ(X; q, a) = ∑_{p ≤ X, p prime, p ≡ a [MOD q]} log p` (`thetaAP`) and
`ψ(X; q, a)` be Phase 135's `psiAP`.

1. **AP theta and the exact prime-power correction**
   (`psiAP_eq_thetaAP_add_ppCorr175`):
   `ψ(X;q,a) = θ(X;q,a) + ∑_{p^k ≤ X, k ≥ 2, p^k ≡ a} log p`, with the
   correction nonnegative and bounded by `√X log X`
   (`ppCorr175_le_sqrt_mul_log`).
2. **Exact AP Abel identity** (`piAP_eq_thetaAP_div_log_add_integral175`),
   the AP analogue of Mathlib's
   `Chebyshev.primeCounting_eq_theta_div_log_add_integral`:
   `π(X;q,a) = θ(X;q,a)/log X + ∫_2^X θ(t;q,a)/(t log²t) dt`
   (the integral is the Abel sum, via the general summation-by-parts lemma
   `sum_mul_eq_sub_integral_mul₁` from `Mathlib.NumberTheory.AbelSummation`).
3. **Two-sided conversion** (`piAP_sub_main_le175`): if
   `|ψ(n;q,a) − n/φ(q)| ≤ E` for all `n ≤ X` (`PsiAPDevBound175 X q a E`)
   and `q ≥ 1`, `X ≥ 4`, then
   `|π(X;q,a) − X/(φ(q) log X)| ≤ E/log X + E/log 2 + 4X/log²X + 6√X`.
   Unlike Phase 135's one-sided `piAP_le_of_psiAP_le` there is no `√X`
   loss from splitting at `√X`; the `√X` terms come only from the
   prime-power correction and the elementary bound `∫_2^X dt/log²t =
   O(X/log²X)` (`integral_one_div_log_sq_le175`).
4. **Honest limits.** The conversion has a residual `O(X/log²X)` term and
   a `√X` term per level; summing the per-level conversion with the
   `ℓ⁻¹` weights of `apDev172` over `ℓ ≤ levelCut172 X` produces
   `X/log X`-type terms from the `1/ℓ` harmonic weight, so `APDevSmallHyp172`
   does *not* follow from the conversion alone (the per-level main term of
   `ψ(X;2ℓ,1)` is `X/(ℓ−1)`, which helps, but the `ℓ`-independent residuals
   do not). `APDevSmallHyp172` remains open and is not claimed here.

No `sorry`/`admit`/`axiom`/`native_decide` is used. Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped ArithmeticFunction Topology

/-! ## Definitions -/

/-- **AP theta function (Phase 175):**
`θ(X; q, a) = ∑_{p ≤ X, p prime, p ≡ a [MOD q]} log p`. -/
noncomputable def thetaAP (X q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.Prime ∧ n ≡ a [MOD q]), Real.log (n : ℝ)

/-- **Prime-power correction (Phase 175):** `ψ(X;q,a) − θ(X;q,a)`, i.e.
`∑_{p^k ≤ X, k ≥ 2, p^k ≡ a [MOD q]} log p`. -/
noncomputable def ppCorr175 (X q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 X).filter (fun n => IsPrimePow n ∧ ¬ n.Prime ∧ n ≡ a [MOD q]),
    ArithmeticFunction.vonMangoldt n

/-- **ψ-deviation bound (named input, Phase 175):**
`|ψ(n; q, a) − n/φ(q)| ≤ E` for all `n ≤ X`. This is the ψ-rate the
conversion consumes; it is not proved here. -/
def PsiAPDevBound175 (X q a : ℕ) (E : ℝ) : Prop :=
  ∀ n ∈ Finset.Icc 1 X, |psiAP n q a - (n : ℝ) / (q.totient : ℝ)| ≤ E

/-! ## The elementary log estimates used throughout -/

/-- `1/2 ≤ log 2` (since `exp(1/2)² = exp 1 < 3 < 4`). -/
theorem log_two_ge_half175 : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hlt : Real.exp (1 / 2) < 2 := by nlinarith
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr hlt.le

/-- `2 ≤ log 10` (since `exp 2 = (exp 1)² < 9 < 10`). -/
theorem log_ten_ge_two175 : (2 : ℝ) ≤ Real.log 10 := by
  have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlt : Real.exp 2 < 10 := by
    rw [hsq]
    nlinarith
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr hlt.le

/-! ## `ψ = θ` plus the prime-power correction -/

/-- **θ is a sub-sum of ψ (Phase 175):** `θ(X;q,a) ≤ ψ(X;q,a)` since
`Λ(p) = log p` at primes and `Λ ≥ 0`. -/
theorem thetaAP_le_psiAP (X q a : ℕ) : thetaAP X q a ≤ psiAP X q a := by
  have hsub : (Finset.Icc 1 X).filter (fun n => n.Prime ∧ n ≡ a [MOD q])
      ⊆ (Finset.Icc 1 X).filter (fun n => n ≡ a [MOD q]) := by
    intro n hn
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2.2⟩
  calc thetaAP X q a
      = ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.Prime ∧ n ≡ a [MOD q]),
          ArithmeticFunction.vonMangoldt n := by
        unfold thetaAP
        apply Finset.sum_congr rfl
        intro n hn
        exact (ArithmeticFunction.vonMangoldt_apply_prime
          (Finset.mem_filter.mp hn).2.1).symm

    _ ≤ psiAP X q a := by
        unfold psiAP
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)

/-- **Exact prime-power correction (Phase 175):**
`ψ(X;q,a) = θ(X;q,a) + ∑_{p^k ≤ X, k ≥ 2, p^k ≡ a} log p`. -/
theorem psiAP_eq_thetaAP_add_ppCorr175 (X q a : ℕ) :
    psiAP X q a = thetaAP X q a + ppCorr175 X q a := by
  have hsplit : psiAP X q a
      = ∑ n ∈ ((Finset.Icc 1 X).filter (fun n => n ≡ a [MOD q])).filter
            (fun n => n.Prime), ArithmeticFunction.vonMangoldt n
        + ∑ n ∈ ((Finset.Icc 1 X).filter (fun n => n ≡ a [MOD q])).filter
            (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n := by
    unfold psiAP
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h1 : ∑ n ∈ ((Finset.Icc 1 X).filter (fun n => n ≡ a [MOD q])).filter
        (fun n => n.Prime), ArithmeticFunction.vonMangoldt n = thetaAP X q a := by
    rw [thetaAP]
    apply Finset.sum_congr _ _
    · ext n
      simp only [Finset.mem_filter]
      tauto
    · intro n hn
      exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2.1
  have h2 : ∑ n ∈ ((Finset.Icc 1 X).filter (fun n => n ≡ a [MOD q])).filter
        (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n = ppCorr175 X q a := by
    rw [ppCorr175]
    have hsupp : ∑ n ∈ (((Finset.Icc 1 X).filter (fun n => n ≡ a [MOD q])).filter
          (fun n => ¬ n.Prime)).filter (fun n => IsPrimePow n),
          ArithmeticFunction.vonMangoldt n
        = ∑ n ∈ ((Finset.Icc 1 X).filter (fun n => n ≡ a [MOD q])).filter
            (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro n _ hn
      rw [Finset.mem_filter] at hn
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (by tauto)
    rw [← hsupp]
    apply Finset.sum_congr _ _
    · ext n
      simp only [Finset.mem_filter]
      tauto
    · exact fun _ _ => rfl
  rw [hsplit, h1, h2]

/-- The prime-power correction is nonnegative. -/
theorem ppCorr175_nonneg (X q a : ℕ) : 0 ≤ ppCorr175 X q a :=
  Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)

/-- **Prime-power correction bound (Phase 175):**
`ψ(X;q,a) − θ(X;q,a) ≤ √X · log X`.
Grouping the correction by `p = n.minFac` and counting exponents
`k ∈ [1, log_p X]` gives `log_p X · log p ≤ log X` per prime
`p ≤ √X`, and there are at most `√X` such primes. -/
theorem ppCorr175_le_sqrt_mul_log (X q a : ℕ) :
    ppCorr175 X q a ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  rcases Nat.eq_zero_or_pos X with hX | hX
  · subst hX
    simp [ppCorr175]
  have hX0 : X ≠ 0 := by omega
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  set S : Finset ℕ := (Finset.Icc 1 X).filter
    (fun n => IsPrimePow n ∧ ¬ n.Prime ∧ n ≡ a [MOD q]) with hSdef
  have hmaps : ∀ n ∈ S, n.minFac ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun p => p.Prime) := by
    intro n hn
    rw [hSdef] at hn
    obtain ⟨hnI, hnpp, hnp, -⟩ := Finset.mem_filter.mp hn
    have hnX : n ≤ X := (Finset.mem_Icc.mp hnI).2
    have hminPrime : n.minFac.Prime := Nat.minFac_prime hnpp.ne_one
    have hpow : n.minFac ^ n.factorization n.minFac = n :=
      IsPrimePow.minFac_pow_factorization_eq hnpp
    have hk2 : 2 ≤ n.factorization n.minFac := by
      rcases Nat.lt_or_ge (n.factorization n.minFac) 2 with h | h
      · exfalso
        have hkpos : 0 < n.factorization n.minFac := by
          rcases Nat.eq_zero_or_pos (n.factorization n.minFac) with h0 | hp
          · rw [h0, pow_zero] at hpow
            exact absurd hpow.symm hnpp.ne_one
          · exact hp
        have hk1 : n.factorization n.minFac = 1 := by omega
        rw [hk1, pow_one] at hpow
        exact hnp (hpow ▸ hminPrime)
      · exact h
    have hsq : n.minFac * n.minFac ≤ X := by
      calc n.minFac * n.minFac = n.minFac ^ 2 := by ring
        _ ≤ n.minFac ^ n.factorization n.minFac :=
            pow_le_pow_right₀ hminPrime.one_le hk2
        _ = n := hpow
        _ ≤ X := hnX
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hminPrime.one_le, Nat.le_sqrt.mpr hsq⟩, hminPrime⟩
  have hfib : ∀ p ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun p => p.Prime),
      ((S.filter (fun n => n.minFac = p)).card : ℝ) ≤ (Nat.log p X : ℝ) := by
    intro p hp
    have hpprime : p.Prime := (Finset.mem_filter.mp hp).2
    have hmaps3 : Set.MapsTo (fun n : ℕ => n.factorization p)
        ((S.filter (fun n => n.minFac = p) : Finset ℕ) : Set ℕ)
        (((Finset.Icc 1 (Nat.log p X)) : Finset ℕ) : Set ℕ) := by
      intro n hn
      have hn' := Finset.mem_coe.mp hn
      obtain ⟨hn'', hmin⟩ := Finset.mem_filter.mp hn'
      rw [hSdef] at hn''
      obtain ⟨hnI, hnpp, -, -⟩ := Finset.mem_filter.mp hn''
      exact factorization_mem_Icc_log174 hpprime (Finset.mem_Icc.mp hnI).2 hnpp hmin
    have hinj2 : Set.InjOn (fun n : ℕ => n.factorization p)
        ((S.filter (fun n => n.minFac = p) : Finset ℕ) : Set ℕ) := by
      intro n hn m hm heq
      have hn' := Finset.mem_coe.mp hn
      have hm' := Finset.mem_coe.mp hm
      obtain ⟨hn'', hminn⟩ := Finset.mem_filter.mp hn'
      obtain ⟨hm'', hminm⟩ := Finset.mem_filter.mp hm'
      rw [hSdef] at hn'' hm''
      have hpn : p ^ n.factorization p = n := by
        rw [← hminn]
        exact IsPrimePow.minFac_pow_factorization_eq (Finset.mem_filter.mp hn'').2.1
      have hpm : p ^ m.factorization p = m := by
        rw [← hminm]
        exact IsPrimePow.minFac_pow_factorization_eq (Finset.mem_filter.mp hm'').2.1
      exact hpn.symm.trans ((congrArg (fun k => p ^ k) heq).trans hpm)
    have hcard' := Finset.card_le_card_of_injOn
      (s := S.filter (fun n => n.minFac = p))
      (t := Finset.Icc 1 (Nat.log p X))
      (fun n => n.factorization p) hmaps3 hinj2
    have hcard'' : (S.filter (fun n => n.minFac = p)).card ≤ Nat.log p X := by
      have := hcard'
      simpa [Nat.card_Icc] using this
    exact_mod_cast hcard''
  have hpp1 : ppCorr175 X q a
      = ∑ p ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun p => p.Prime),
          ∑ n ∈ S.filter (fun n => n.minFac = p), ArithmeticFunction.vonMangoldt n := by
    have hpp : ppCorr175 X q a = ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
      simp only [ppCorr175, hSdef]
    rw [hpp]
    exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hpp2 : (∑ p ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun p => p.Prime),
        ∑ n ∈ S.filter (fun n => n.minFac = p), ArithmeticFunction.vonMangoldt n)
      = ∑ p ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun p => p.Prime),
          ∑ n ∈ S.filter (fun n => n.minFac = p), Real.log (p : ℝ) := by
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn', hmin⟩ := Finset.mem_filter.mp hn
    rw [hSdef] at hn'
    obtain ⟨-, hnpp, -⟩ := Finset.mem_filter.mp hn'
    rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hnpp, hmin]
  have hpp3 : (∑ p ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun p => p.Prime),
        ∑ n ∈ S.filter (fun n => n.minFac = p), Real.log (p : ℝ))
      = ∑ p ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun p => p.Prime),
          ((S.filter (fun n => n.minFac = p)).card : ℝ) * Real.log (p : ℝ) := by
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_const, nsmul_eq_mul]
  have hpp4 : (∑ p ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun p => p.Prime),
        ((S.filter (fun n => n.minFac = p)).card : ℝ) * Real.log (p : ℝ))
      ≤ ∑ p ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun p => p.Prime),
          (Nat.log p X : ℝ) * Real.log (p : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_right (hfib p hp)
      (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
  have hpp5 : (∑ p ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun p => p.Prime),
        (Nat.log p X : ℝ) * Real.log (p : ℝ))
      ≤ ∑ p ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun p => p.Prime), Real.log (X : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    have hpprime : p.Prime := (Finset.mem_filter.mp hp).2
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
    have hpow : p ^ Nat.log p X ≤ X := Nat.pow_log_le_self p hX0
    calc (Nat.log p X : ℝ) * Real.log (p : ℝ)
        = Real.log ((p : ℝ) ^ Nat.log p X) := by rw [Real.log_pow]
      _ ≤ Real.log (X : ℝ) :=
          Real.log_le_log (pow_pos hpR _) (by exact_mod_cast hpow)
  have hpp6 : (∑ p ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun p => p.Prime), Real.log (X : ℝ))
      = ((((Finset.Icc 1 (Nat.sqrt X)).filter (fun p => p.Prime)).card : ℕ) : ℝ)
          * Real.log (X : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hpp7 : ((((Finset.Icc 1 (Nat.sqrt X)).filter (fun p => p.Prime)).card : ℕ) : ℝ)
        * Real.log (X : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    apply mul_le_mul_of_nonneg_right _ hlogX
    have hcardle : ((Finset.Icc 1 (Nat.sqrt X)).filter (fun p => p.Prime)).card
        ≤ Nat.sqrt X := by
      calc ((Finset.Icc 1 (Nat.sqrt X)).filter (fun p => p.Prime)).card
          ≤ (Finset.Icc 1 (Nat.sqrt X)).card := Finset.card_filter_le _ _
        _ = Nat.sqrt X := by rw [Nat.card_Icc]; omega
    have hcast : ((((Finset.Icc 1 (Nat.sqrt X)).filter
        (fun p => p.Prime)).card : ℕ) : ℝ) ≤ (Nat.sqrt X : ℝ) := by
      exact_mod_cast hcardle
    exact hcast.trans Real.nat_sqrt_le_real_sqrt
  exact (hpp1.trans (hpp2.trans hpp3)).trans_le
    (hpp4.trans (hpp5.trans (hpp6.trans_le hpp7)))

/-! ## The exact AP Abel identity -/

/-- **Exact AP Abel identity (Phase 175):** for `X ≥ 2`,
`π(X;q,a) = θ(X;q,a)/log X + ∫_2^X θ(t;q,a)/(t log² t) dt`,
the AP analogue of `Chebyshev.primeCounting_eq_theta_div_log_add_integral`.
Proof: `sum_mul_eq_sub_integral_mul₁` with `c n = [n prime ∧ n ≡ a] log n`
and `f t = (log t)⁻¹`, whose derivative is `−t⁻¹/log² t`. -/
theorem piAP_eq_thetaAP_div_log_add_integral175 {X q a : ℕ} (hX : 2 ≤ X) :
    (piAP X q a : ℝ) = thetaAP X q a / Real.log (X : ℝ)
      + ∫ t in (2 : ℝ)..(X : ℝ), thetaAP ⌊t⌋₊ q a / (t * Real.log t ^ 2) := by
  set c : ℕ → ℝ := fun n => if n.Prime ∧ n ≡ a [MOD q] then Real.log (n : ℝ) else 0
    with hcdef
  set f : ℝ → ℝ := fun t => (Real.log t)⁻¹ with hfdef
  have hc0 : c 0 = 0 := by simp [hcdef]
  have hc1 : c 1 = 0 := by simp [hcdef]
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hderiv_pt : ∀ t ∈ Set.Icc (2 : ℝ) (X : ℝ), deriv f t = -t⁻¹ / (Real.log t) ^ 2 := by
    intro t ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    rw [hfdef]
    exact ((Real.hasDerivAt_log htpos.ne').inv hlog).deriv
  have hf_diff : ∀ t ∈ Set.Icc (2 : ℝ) (X : ℝ), DifferentiableAt ℝ f t := by
    intro t ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    rw [hfdef]
    exact DifferentiableAt.inv (Real.differentiableAt_log htpos.ne') hlog
  have hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc (2 : ℝ) (X : ℝ)) := by
    have hcont : ContinuousOn (fun t => -t⁻¹ / (Real.log t) ^ 2) (Set.Icc (2 : ℝ) (X : ℝ)) := by
      intro t ht
      have htpos : (0 : ℝ) < t := by linarith [ht.1]
      have hlog : Real.log t ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
      have hlog2 : (Real.log t) ^ 2 ≠ 0 := pow_ne_zero _ hlog
      exact ContinuousAt.continuousWithinAt <|
        (ContinuousAt.div ((continuousAt_id.inv₀ htpos.ne').neg)
          ((Real.continuousAt_log htpos.ne').pow 2) hlog2)
    refine (hcont.integrableOn_Icc).congr_fun ?_ measurableSet_Icc
    intro t ht
    exact (hderiv_pt t ht).symm
  have habel := sum_mul_eq_sub_integral_mul₁ (c := c) (f := f) hc0 hc1 (X : ℝ)
    hf_diff hf_int
  have hLHS : (∑ k ∈ Finset.Icc 0 X, f k * c k) = (piAP X q a : ℝ) := by
    have hIcc : Finset.Icc 0 X = insert 0 (Finset.Icc 1 X) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), hc0, mul_zero, zero_add]
    have hterm : ∀ k ∈ Finset.Icc 1 X,
        f k * c k = if k.Prime ∧ k ≡ a [MOD q] then (1 : ℝ) else 0 := by
      intro k hk
      rw [hfdef, hcdef]
      simp only
      by_cases h : k.Prime ∧ k ≡ a [MOD q]
      · rw [ite_eq_left h, ite_eq_left h]
        have hk1 : (0 : ℝ) < (k : ℝ) := by
          exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 0 < k)
        have hkne1 : (k : ℝ) ≠ 1 := by
          exact_mod_cast (by have := h.1.two_le; omega : k ≠ 1)
        exact inv_mul_cancel₀ (Real.log_ne_zero_of_pos_of_ne_one hk1 hkne1)
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    have hpi : piAP X q a
        = ((Finset.Icc 1 X).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD q])).card := rfl
    rw [hpi]
  have hsum_c : ∀ N : ℕ, (∑ k ∈ Finset.Icc 0 N, c k) = thetaAP N q a := by
    intro N
    have hIcc : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), hc0, zero_add, thetaAP, Finset.sum_filter]
  have hint_eq : (∫ t in Set.Ioc (2 : ℝ) (X : ℝ),
        deriv f t * thetaAP ⌊t⌋₊ q a)
      = - ∫ t in (2 : ℝ)..(X : ℝ), thetaAP ⌊t⌋₊ q a / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_of_le hX2]
    rw [show (∫ t in (2 : ℝ)..(X : ℝ), deriv f t * thetaAP ⌊t⌋₊ q a)
        = ∫ t in (2 : ℝ)..(X : ℝ),
            - (thetaAP ⌊t⌋₊ q a / (t * Real.log t ^ 2)) from by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hX2] at ht
      show deriv f t * thetaAP ⌊t⌋₊ q a
        = - (thetaAP ⌊t⌋₊ q a / (t * Real.log t ^ 2))
      rw [hderiv_pt t ht]
      ring]
    rw [intervalIntegral.integral_neg]
  rw [Nat.floor_natCast] at habel
  rw [hLHS] at habel
  simp only [hsum_c] at habel
  have hfX : f (X : ℝ) = (Real.log (X : ℝ))⁻¹ := rfl
  rw [hfX, hint_eq] at habel
  rw [habel]
  have hmul : (Real.log (X : ℝ))⁻¹ * thetaAP X q a
      = thetaAP X q a / Real.log (X : ℝ) := by ring
  rw [hmul]
  ring

/-! ## Coefficient sums for `θ` and `ψ` over `Icc 0 N` -/

/-- The `θ` coefficients summed over `Icc 0 N`. -/
theorem sum_Icc_zero_thetaAP175 (N q a : ℕ) :
    (∑ k ∈ Finset.Icc 0 N,
        (if k.Prime ∧ k ≡ a [MOD q] then Real.log (k : ℝ) else 0))
      = thetaAP N q a := by
  have hIcc : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  simp only [Nat.not_prime_zero, false_and, ite_false, zero_add]
  rw [thetaAP, Finset.sum_filter]

/-- `Λ 0 = 0`. -/
theorem lam_zero175 : ArithmeticFunction.vonMangoldt 0 = 0 :=
  ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (by
    rintro ⟨p, k, hp, hk, hpk⟩
    exact pow_ne_zero k hp.ne_zero hpk)

/-- The `ψ` coefficients summed over `Icc 0 N`. -/
theorem sum_Icc_zero_psiAP175 (N q a : ℕ) :
    (∑ k ∈ Finset.Icc 0 N, (if k ≡ a [MOD q] then ArithmeticFunction.vonMangoldt k else 0))
      = psiAP N q a := by
  have hIcc : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), lam_zero175]
  rw [show (if 0 ≡ a [MOD q] then (0 : ℝ) else 0) = 0 from by split_ifs <;> rfl, zero_add]
  rw [psiAP, Finset.sum_filter]

/-! ## Integral bounds -/

/-- **Integral of `1/(t log²t)` (Phase 175):** for `x ≥ 2`,
`∫_2^x dt/(t log²t) = 1/log 2 − 1/log x ≤ 1/log 2`, by FTC with
antiderivative `−1/log t`. -/
theorem integral_one_div_mul_log_sq_le175 {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / (t * Real.log t ^ 2) ≤ 1 / Real.log 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun t => -(Real.log t)⁻¹) (1 / (t * Real.log t ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    have h2 := (Real.hasDerivAt_log htpos.ne').inv hlog
    have h3 := h2.neg
    have hv : -(-t⁻¹ / (Real.log t) ^ 2) = 1 / (t * Real.log t ^ 2) := by
      field_simp
    rw [hv] at h3
    exact h3
  have hint : IntervalIntegrable (fun t => 1 / (t * Real.log t ^ 2))
      MeasureTheory.volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    intro t ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    have hden : t * Real.log t ^ 2 ≠ 0 :=
      mul_ne_zero htpos.ne' (pow_ne_zero _ hlog)
    exact ContinuousAt.continuousWithinAt <|
      ContinuousAt.div continuousAt_const
        (continuousAt_id.mul ((Real.continuousAt_log htpos.ne').pow 2)) hden
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hle : (Real.log x)⁻¹ ≤ (Real.log 2)⁻¹ := by
    rw [inv_le_inv₀ (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))]
    exact Real.log_le_log (by norm_num) hx
  have hxinv : (0 : ℝ) ≤ (Real.log x)⁻¹ :=
    inv_nonneg.mpr (Real.log_pos (by linarith)).le
  have he : -(Real.log x)⁻¹ - -(Real.log 2)⁻¹ = (Real.log 2)⁻¹ - (Real.log x)⁻¹ := by
    ring
  rw [he, one_div]
  linarith

/-! ## Integrability of the Abel step function -/

/-- **Step-function integrability (Phase 175):** for any coefficient sequence
`c : ℕ → ℝ`, the Abel step function `t ↦ (∑_{k ≤ ⌊t⌋} c k)/(t log²t)` is
interval integrable on `[2,X]`. This is `locallyIntegrableOn_mul_sum_Icc`
(`Mathlib.NumberTheory.AbelSummation`) with `g t = 1/(t log²t)`. -/
theorem intervalIntegrable_abelStep175 (c : ℕ → ℝ) {X : ℕ} (hX : 2 ≤ X) :
    IntervalIntegrable
      (fun t : ℝ => (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) / (t * Real.log t ^ 2))
      MeasureTheory.volume (2 : ℝ) (X : ℝ) := by
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hg : MeasureTheory.LocallyIntegrableOn
      (fun t : ℝ => 1 / (t * Real.log t ^ 2)) (Set.Ici (2 : ℝ)) := by
    apply ContinuousOn.locallyIntegrableOn
    · intro t ht
      have ht2 : (2 : ℝ) ≤ t := ht
      have htpos : (0 : ℝ) < t := by linarith
      have hlog : Real.log t ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith)
      have hden : t * Real.log t ^ 2 ≠ 0 :=
        mul_ne_zero htpos.ne' (pow_ne_zero _ hlog)
      exact ContinuousAt.continuousWithinAt <|
        ContinuousAt.div continuousAt_const
          (continuousAt_id.mul ((Real.continuousAt_log htpos.ne').pow 2)) hden
    · exact measurableSet_Ici
  have hloc := locallyIntegrableOn_mul_sum_Icc (c := c) (a := (2 : ℝ)) (m := 0)
    (by norm_num) hg
  have hint' : MeasureTheory.IntegrableOn
      (fun t : ℝ => (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) / (t * Real.log t ^ 2))
      (Set.Icc (2 : ℝ) (X : ℝ)) := by
    have hmem : Set.Icc (2 : ℝ) (X : ℝ) ⊆ Set.Ici (2 : ℝ) := fun t ht => ht.1
    have h := hloc.integrableOn_compact_subset hmem isCompact_Icc
    convert h using 1
    funext t
    ring
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hX2).mpr hint'

/-- `θ(X;q,a) ≥ 0`. -/
theorem thetaAP_nonneg (X q a : ℕ) : 0 ≤ thetaAP X q a :=
  Finset.sum_nonneg fun n hn =>
    Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hn).2.1.one_le)

end ProofGen.Erdos479
