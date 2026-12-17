module

public import ProofGen.Erdos479.Phase172RemainderSplit
public import ProofGen.Erdos479.Phase199PsiRateAssembly
public import ProofGen.Erdos479.Phase183APDevSmall
public import ProofGen.Erdos479.Phase219APDevSmall
public import ProofGen.Erdos479.Phase237PsiRateCorrected

/-!
# Erdős Problem 479: Phase 239 — `APDevSmallHyp172` directly from `psiRate173` + `BVLevelSum183`

## Target

`research/wave6/WALL_A_apdev.md`, reduction **A1** (discovery class 1, difficulty 3,
marked `[would be proved]`):

`APDevSmallHyp172 k` follows from `psiRate173` and `BVLevelSum183 CBV primT219` **alone**.
The graded `∀ n ≤ X` input `GradedPsiAPDevHyp183` (hence `PrimTIncrement219`) is not needed.

## Mechanism

The Phase 183/219 route consumes the graded hypothesis only through
`piAP_sub_main_le_phi176`, i.e. through the Abel integral
`∫_2^X θ_AP(⌊t⌋)/(t log² t) dt`.  The graded hypothesis bounds the deviation at every
`n ≤ X`; `PrimTIncrement219` is exactly what is needed to transfer the endpoint bound at
each `n` to the endpoint bound at `X`.

The observation of the memo is that `θ_AP` is **monotone** in its argument
(`thetaAP_mono219`) while the Abel weight is a *fixed* decreasing function: on each unit
interval `[n, n+1)` the step function `θ_AP(⌊t⌋)` is constant equal to `θ_AP(n)`, so the
integral is an exact Riemann sum

  `∫_2^X θ_AP(⌊t⌋) w(t) dt = Σ_{n=2}^{X-1} θ_AP(n) · A_n`,  `A_n = ∫_n^{n+1} w`,

and the deviation at every grid point `n` (not at `X`) is available from `psiRate173` at
`n` (endpoint ψ-deviation `psiAP_two_mul_prime_dev219`) and from `BVLevelSum183` at `n`
(the `ℓ`-sum is extracted at the *same* grid point, which is why the graded input is not
needed).  Comparing with the main term `∫ t/φ · w = (1/φ)∫ dt/log²t` gives, per level `ℓ`,

  `|∫_2^X (θ_AP(⌊t⌋) − t/φ) w| ≤ Σ_n |θ_AP(n) − n/φ| A_n + (1/φ)∫_2^X w`,

and each of the summand families is estimated separately:

* `ψ`-rate part: `Σ_n n/(φ log²n) A_n ≤ (1/φ) Σ_n 1/log⁴n ≤ C·X/log⁴X`;
* BV part: at grid point `n`, `Σ_ℓ ℓ⁻¹ primT219 n ℓ ≤ CBV·n/log²n` on `apLevels183 n`,
  and `primT219 n ℓ ≤ 12n` off it; the total is `O(X/log²X)`;
* prime-power correction `√n log n`, `log`-terms and the small-`n` trivial region are
  `o(X/log²X)`.

## Honest caveat

This is a *conditional* reduction: both `psiRate173` and `BVLevelSum183 CBV primT219`
are open named inputs (see `Phase173PsiRate` and `Phase183APDevSmall`).  The content proved
here is only the implication.  Erdős 479 is OPEN; no infinitude is claimed.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped Topology

/-! ## 1. The Abel weight `1/(t log² t)` and its unit-interval masses `A n` -/

/-- The Abel weight `w(t) = 1/(t log² t)` of the `π ↔ θ` identity
(`piAP_eq_thetaAP_div_log_add_integral175`). -/
noncomputable def abelW239 (t : ℝ) : ℝ := (t * (Real.log t) ^ 2)⁻¹

/-- The mass of the Abel weight over one unit interval, `A n = ∫_n^{n+1} w`. -/
noncomputable def abelA239 (n : ℕ) : ℝ :=
  ∫ t in (n : ℝ)..((n : ℝ) + 1), abelW239 t

theorem abelW239_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ abelW239 t := by
  unfold abelW239
  exact inv_nonneg.mpr (mul_nonneg ht (sq_nonneg _))

theorem abelW239_pos {t : ℝ} (ht : 1 < t) : 0 < abelW239 t := by
  unfold abelW239
  have h1 : (0 : ℝ) < t := by linarith
  have h2 : 0 < Real.log t := Real.log_pos ht
  exact inv_pos.mpr (mul_pos h1 (pow_pos h2 2))

theorem abelW239_continuousOn : ContinuousOn abelW239 (Set.Ioi 1) := by
  intro t ht
  have ht1 : (1 : ℝ) < t := ht
  have h1 : (0 : ℝ) < t := by linarith
  have h2 : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one h1 (by linarith)
  refine ContinuousAt.continuousWithinAt ?_
  unfold abelW239
  exact (continuousAt_id.mul ((Real.continuousAt_log h1.ne').pow 2)).inv₀
    (mul_ne_zero h1.ne' (pow_ne_zero 2 h2))

theorem abelA239_nonneg (n : ℕ) : 0 ≤ abelA239 n := by
  unfold abelA239
  refine intervalIntegral.integral_nonneg (by linarith) (fun t ht => ?_)
  exact abelW239_nonneg_of_nonneg (le_trans (Nat.cast_nonneg n) ht.1)

/-- On `[n, n+1]` both factors of the denominator of `w` grow, so `w t ≤ w n`. -/
theorem abelW239_le_of_mem {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1)) : abelW239 t ≤ abelW239 n := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnt : (n : ℝ) ≤ t := ht.1
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have htpos : (0 : ℝ) < t := by linarith
  have hlognt : Real.log (n : ℝ) ≤ Real.log t := Real.log_le_log hnpos hnt
  have hlogn : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hlognpos : (0 : ℝ) < Real.log (n : ℝ) := by
    apply Real.log_pos
    linarith
  have hden : (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ t * (Real.log t) ^ 2 :=
    mul_le_mul hnt (by apply pow_le_pow_left₀ hlogn hlognt) (by positivity) (by linarith)
  have h := one_div_le_one_div_of_le (a := (n : ℝ) * (Real.log (n : ℝ)) ^ 2)
    (b := t * (Real.log t) ^ 2) (by positivity) hden
  unfold abelW239
  simpa only [one_div] using h

/-- `A n ≤ w n`: the unit-interval mass is at most the left endpoint value. -/
theorem abelA239_le {n : ℕ} (hn : 2 ≤ n) : abelA239 n ≤ abelW239 n := by
  unfold abelA239
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlen : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hint : IntervalIntegrable abelW239 MeasureTheory.volume (n : ℝ) ((n : ℝ) + 1) := by
    apply ContinuousOn.intervalIntegrable
    exact abelW239_continuousOn.mono (fun x hx => by
      rw [Set.uIcc_of_le hlen] at hx
      exact Set.mem_Ioi.mpr (by linarith [hx.1, hn2]))
  calc ∫ t in (n : ℝ)..((n : ℝ) + 1), abelW239 t
      ≤ ∫ _t in (n : ℝ)..((n : ℝ) + 1), abelW239 n := by
        apply intervalIntegral.integral_mono_on hlen hint intervalIntegrable_const
        intro t ht
        exact abelW239_le_of_mem hn ht
    _ = abelW239 n := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring_nf

/-- The masses tile the Abel integral: `Σ_{i<X-2} A (2+i) = ∫_2^X w`. -/
theorem sum_range_abelA239 (X : ℕ) (hX : 2 ≤ X) :
    ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i) =
      ∫ t in (2 : ℝ)..(X : ℝ), abelW239 t := by
  have hint : ∀ k < X - 2, IntervalIntegrable abelW239 MeasureTheory.volume
      (((2 + k : ℕ) : ℝ)) (((2 + (k + 1) : ℕ) : ℝ)) := by
    intro k hk
    have hk2 : 2 + (k + 1) ≤ X := by omega
    have hlen : (((2 + k : ℕ) : ℝ)) ≤ (((2 + (k + 1) : ℕ) : ℝ)) := by
      push_cast
      linarith
    apply ContinuousOn.intervalIntegrable
    exact abelW239_continuousOn.mono (fun x hx => by
      rw [Set.uIcc_of_le hlen] at hx
      push_cast at hx
      exact Set.mem_Ioi.mpr (by linarith [hx.1]))
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => ((2 + k : ℕ) : ℝ)) (n := X - 2) (f := abelW239)
    (μ := MeasureTheory.volume) hint
  have hX2 : ((2 + (X - 2) : ℕ) : ℝ) = (X : ℝ) := by
    rw [show 2 + (X - 2) = X by omega]
  rw [hX2] at h
  have h' : ∑ k ∈ Finset.range (X - 2), ∫ (x : ℝ) in ((2 + k : ℕ) : ℝ)..((2 + (k + 1) : ℕ) : ℝ),
      abelW239 x = ∫ t in (2 : ℝ)..(X : ℝ), abelW239 t := by
    simpa only [Nat.cast_ofNat, Nat.add_zero] using h
  rw [← h']
  apply Finset.sum_congr rfl
  intro i _
  unfold abelA239
  congr 1
  push_cast
  ring

/-- Exact value: `∫_2^X w = 1/log 2 − 1/log X` (antiderivative `−1/log t`). -/
theorem integral_abelW239_eq {X : ℕ} (hX : 2 ≤ X) :
    ∫ t in (2 : ℝ)..(X : ℝ), abelW239 t =
      (Real.log 2)⁻¹ - (Real.log (X : ℝ))⁻¹ := by
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) (X : ℝ),
      HasDerivAt (fun t : ℝ => -(Real.log t)⁻¹) (abelW239 t) t := by
    intro t ht
    rw [Set.uIcc_of_le hX2] at ht
    have ht1 : (1 : ℝ) < t := by linarith [ht.1]
    have htpos : (0 : ℝ) < t := by linarith
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith)
    have h := (Real.hasDerivAt_log htpos.ne').inv hlog
    have h' := h.neg
    refine h'.congr_deriv ?_
    unfold abelW239
    field_simp
  have hint : IntervalIntegrable abelW239 MeasureTheory.volume (2 : ℝ) (X : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    exact abelW239_continuousOn.mono (fun x hx => by
      rw [Set.uIcc_of_le hX2] at hx
      exact Set.mem_Ioi.mpr (by linarith [hx.1]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- `∫_2^X w ≤ 1/log 2`. -/
theorem integral_abelW239_le {X : ℕ} (hX : 2 ≤ X) :
    ∫ t in (2 : ℝ)..(X : ℝ), abelW239 t ≤ (Real.log 2)⁻¹ := by
  rw [integral_abelW239_eq hX]
  have hlogX : (0 : ℝ) ≤ (Real.log (X : ℝ))⁻¹ := by
    apply inv_nonneg.mpr
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  linarith

/-! ## 2. The exact Riemann step identity for the Abel integral -/

/-- On the half-open unit interval `(n, n+1]` the floor is `n` almost everywhere. -/
theorem ae_floor_eq_unit239 (n : ℕ) :
    ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      t ∈ Set.uIoc (n : ℝ) ((n : ℝ) + 1) → ⌊t⌋₊ = n := by
  have hnull : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ≠ (n : ℝ) + 1 := by
    rw [MeasureTheory.ae_iff]
    have hset : {t : ℝ | ¬ t ≠ (n : ℝ) + 1} = {(n : ℝ) + 1} := by
      ext t
      simp
    rw [hset]
    exact Real.volume_singleton
  filter_upwards [hnull] with t ht hmem
  rw [Set.uIoc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1), Set.mem_Ioc] at hmem
  obtain ⟨h1, h2⟩ := hmem
  have hlt : t < (n : ℝ) + 1 := by
    rcases lt_or_eq_of_le h2 with h | h
    · exact h
    · exact absurd h ht
  rw [Nat.floor_eq_iff (show (0 : ℝ) ≤ t by linarith)]
  exact ⟨h1.le, hlt⟩

/-- The Abel integrand against `θ_AP(⌊t⌋)` over one unit interval: since
`⌊t⌋ = n` a.e. on `(n, n+1]`, the integral is `θ_AP(n) · A n`. -/
theorem integral_unit_thetaAP_abel239 (q a n : ℕ) :
    ∫ t in (n : ℝ)..((n : ℝ) + 1), thetaAP ⌊t⌋₊ q a * abelW239 t
      = thetaAP n q a * abelA239 n := by
  have hcongr : ∫ t in (n : ℝ)..((n : ℝ) + 1), thetaAP ⌊t⌋₊ q a * abelW239 t
      = ∫ t in (n : ℝ)..((n : ℝ) + 1), thetaAP n q a * abelW239 t :=
    intervalIntegral.integral_congr_ae (by
      filter_upwards [ae_floor_eq_unit239 n] with t ht hmem
      rw [ht hmem])
  rw [hcongr, intervalIntegral.integral_const_mul, abelA239]

/-- **Exact step-function identity:** the Abel integral of `θ_AP(⌊t⌋)` is the
Riemann sum over the unit partition,
`∫_2^X θ_AP(⌊t⌋) w = Σ_{i<X−2} θ_AP(2+i) · A(2+i)`. -/
theorem integral_thetaAP_abel_step239 (q a : ℕ) {X : ℕ} (hX : 2 ≤ X) :
    ∫ t in (2 : ℝ)..(X : ℝ), thetaAP ⌊t⌋₊ q a * abelW239 t
      = ∑ i ∈ Finset.range (X - 2), thetaAP (2 + i) q a * abelA239 (2 + i) := by
  have hint : ∀ k < X - 2, IntervalIntegrable (fun t : ℝ => thetaAP ⌊t⌋₊ q a * abelW239 t)
      MeasureTheory.volume (((2 + k : ℕ) : ℝ)) (((2 + (k + 1) : ℕ) : ℝ)) := by
    intro k hk
    have hcast : (((2 + (k + 1) : ℕ)) : ℝ) = ((2 + k : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [hcast]
    have h2k : (2 : ℝ) ≤ ((2 + k : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right 2 k
    have hw : IntervalIntegrable abelW239 MeasureTheory.volume
        ((2 + k : ℕ) : ℝ) (((2 + k : ℕ) : ℝ) + 1) := by
      apply ContinuousOn.intervalIntegrable
      exact abelW239_continuousOn.mono (fun x hx => by
        rw [Set.uIcc_of_le (by linarith)] at hx
        exact Set.mem_Ioi.mpr (by linarith [hx.1]))
    refine (hw.const_mul (thetaAP (2 + k) q a)).congr_ae ?_
    filter_upwards [(MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (ae_floor_eq_unit239 (2 + k))] with t ht
    rw [ht]
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => ((2 + k : ℕ) : ℝ)) (n := X - 2)
    (f := fun t : ℝ => thetaAP ⌊t⌋₊ q a * abelW239 t) (μ := MeasureTheory.volume) hint
  have h0 : ((2 + 0 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  have hX' : ((2 + (X - 2) : ℕ) : ℝ) = (X : ℝ) := by
    rw [show 2 + (X - 2) = X by omega]
  rw [h0, hX'] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (((2 + (i + 1) : ℕ)) : ℝ) = (((2 + i : ℕ) : ℝ) + 1) by push_cast; ring]
  exact integral_unit_thetaAP_abel239 q a (2 + i)

/-! ## 3. The deviation integral against a per-grid-point bound -/

/-- Integrability of the deviation integrand `(θ(⌊t⌋) − t/φ) · w` on `[2,X]`. -/
theorem intervalIntegrable_thetaAP_sub_main239 (q a : ℕ) {X : ℕ} (hX : 2 ≤ X) :
    IntervalIntegrable
      (fun t : ℝ => (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t)
      MeasureTheory.volume (2 : ℝ) (X : ℝ) := by
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hθ : IntervalIntegrable (fun t : ℝ => thetaAP ⌊t⌋₊ q a * abelW239 t)
      MeasureTheory.volume (2 : ℝ) (X : ℝ) :=
    (intervalIntegrable_thetaAP_abel176 X q a hX).congr (fun t _ => by
      unfold abelW239
      rw [div_eq_mul_inv])
  have hT : IntervalIntegrable (fun t : ℝ => t / (q.totient : ℝ) * abelW239 t)
      MeasureTheory.volume (2 : ℝ) (X : ℝ) :=
    ((intervalIntegrable_log_sq_inv176 (by norm_num) (by linarith)).const_mul
      ((q.totient : ℝ)⁻¹)).congr (fun t ht => by
        rw [Set.uIoc_of_le hX2] at ht
        have htpos : (0 : ℝ) < t := by linarith [ht.1]
        have hlog : Real.log t ≠ 0 :=
          Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
        unfold abelW239
        rw [div_mul_eq_mul_div, one_div]
        field_simp)
  exact (hθ.sub hT).congr (fun t _ => by ring)

/-- **One unit interval:** on `(n, n+1]`, `|(θ(n) − t/φ) w| ≤ (E + 1/φ) w` when
`|θ(n) − n/φ| ≤ E`, so the integral is at most `(E + 1/φ) · A n`. -/
theorem integral_unit_abs_dev_le239 (q a n : ℕ) (hq : 1 ≤ q) (hn : 2 ≤ n) {E : ℝ}
    (hEn : |thetaAP n q a - (n : ℝ) / (q.totient : ℝ)| ≤ E) :
    ∫ t in (n : ℝ)..((n : ℝ) + 1),
        |(thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t|
      ≤ E * abelA239 n + (1 / (q.totient : ℝ)) * abelA239 n := by
  have hφ0 : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcongr : ∫ t in (n : ℝ)..((n : ℝ) + 1),
        |(thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t|
      = ∫ t in (n : ℝ)..((n : ℝ) + 1),
        |thetaAP n q a - t / (q.totient : ℝ)| * abelW239 t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_floor_eq_unit239 n] with t ht hmem
    have hmem' : (n : ℝ) < t ∧ t ≤ (n : ℝ) + 1 := by
      rwa [Set.uIoc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1), Set.mem_Ioc] at hmem
    have hw : 0 ≤ abelW239 t := abelW239_nonneg_of_nonneg (by linarith [hmem'.1])
    rw [ht hmem, abs_mul, abs_of_nonneg hw]
  rw [hcongr]
  have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hmono : ∫ t in (n : ℝ)..((n : ℝ) + 1),
        |thetaAP n q a - t / (q.totient : ℝ)| * abelW239 t
      ≤ ∫ t in (n : ℝ)..((n : ℝ) + 1), (E + 1 / (q.totient : ℝ)) * abelW239 t := by
    apply intervalIntegral.integral_mono_on hle
    · -- integrability of the left side
      apply ContinuousOn.intervalIntegrable
      intro t ht
      rw [Set.uIcc_of_le hle] at ht
      have htpos : (0 : ℝ) < t := by linarith [ht.1]
      have hlog : Real.log t ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
      have hden : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero htpos.ne' (pow_ne_zero _ hlog)
      have hw : ContinuousAt abelW239 t := by
        unfold abelW239
        exact ContinuousAt.inv₀ (continuousAt_id.mul ((Real.continuousAt_log htpos.ne').pow 2)) hden
      exact ContinuousAt.continuousWithinAt <|
        (continuousAt_const.sub (continuousAt_id.div_const _)).abs.mul hw
    · exact (abelW239_continuousOn.mono (fun x hx => by
        rw [Set.uIcc_of_le hle] at hx
        exact Set.mem_Ioi.mpr (by linarith [hx.1]))).intervalIntegrable.const_mul _
    · intro t ht
      have ht1 : (n : ℝ) ≤ t := ht.1
      have ht2 : t ≤ (n : ℝ) + 1 := ht.2
      have hdev : |thetaAP n q a - t / (q.totient : ℝ)|
          ≤ E + 1 / (q.totient : ℝ) := by
        have hsplit : thetaAP n q a - t / (q.totient : ℝ)
            = (thetaAP n q a - (n : ℝ) / (q.totient : ℝ))
              + ((n : ℝ) - t) / (q.totient : ℝ) := by
          field_simp
          ring
        rw [hsplit]
        have h2 : |((n : ℝ) - t) / (q.totient : ℝ)| ≤ 1 / (q.totient : ℝ) := by
          rw [abs_div, abs_of_pos hφ0, div_le_div_iff_of_pos_right hφ0]
          rw [abs_le]
          constructor <;> linarith
        calc |(thetaAP n q a - (n : ℝ) / (q.totient : ℝ))
              + ((n : ℝ) - t) / (q.totient : ℝ)|
            ≤ |thetaAP n q a - (n : ℝ) / (q.totient : ℝ)|
              + |((n : ℝ) - t) / (q.totient : ℝ)| := abs_add_le _ _
          _ ≤ E + 1 / (q.totient : ℝ) := add_le_add hEn h2
      exact mul_le_mul_of_nonneg_right hdev (abelW239_nonneg_of_nonneg (by linarith))
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul]
  have heq : (E + 1 / (q.totient : ℝ)) * ∫ t in (n : ℝ)..((n : ℝ) + 1), abelW239 t
      = E * abelA239 n + (1 / (q.totient : ℝ)) * abelA239 n := by
    rw [abelA239]
    ring
  exact heq.le

/-- **Deviation integral with a per-grid-point bound:** if at every grid point
`n ∈ [2,X]` the θ-deviation from the main term `n/φ` is at most `E n`, then the
Abel integral of the deviation is at most `Σ E n·A n + (1/φ)·(log 2)⁻¹`. -/
theorem integral_thetaAP_sub_main_le239 (q a : ℕ) (hq : 1 ≤ q) {X : ℕ} (hX : 2 ≤ X)
    {E : ℕ → ℝ}
    (hE : ∀ n ∈ Finset.Icc 2 X, |thetaAP n q a - (n : ℝ) / (q.totient : ℝ)| ≤ E n) :
    |∫ t in (2 : ℝ)..(X : ℝ),
        (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t|
      ≤ (∑ i ∈ Finset.range (X - 2), E (2 + i) * abelA239 (2 + i))
        + (1 / (q.totient : ℝ)) * (Real.log 2)⁻¹ := by
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hφ0 : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hFint := intervalIntegrable_thetaAP_sub_main239 (q := q) (a := a) hX
  have hAint : IntervalIntegrable
      (fun t : ℝ => |(thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t|)
      MeasureTheory.volume (2 : ℝ) (X : ℝ) := hFint.abs
  -- abs bound
  have h1 : |∫ t in (2 : ℝ)..(X : ℝ),
        (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t|
      ≤ ∫ t in (2 : ℝ)..(X : ℝ),
        |(thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t| :=
    intervalIntegral.abs_integral_le_integral_abs hX2
  -- tiling
  have htile : ∫ t in (2 : ℝ)..(X : ℝ),
        |(thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t|
      = ∑ i ∈ Finset.range (X - 2),
        ∫ t in (((2 + i : ℕ) : ℝ))..((((2 + i : ℕ) : ℝ)) + 1),
          |(thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t| := by
    have hint : ∀ k < X - 2, IntervalIntegrable
        (fun t : ℝ => |(thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t|)
        MeasureTheory.volume (((2 + k : ℕ) : ℝ)) (((2 + (k + 1) : ℕ) : ℝ)) := by
      intro k hk
      have hk3 : 2 + (k + 1) ≤ X := by omega
      have hcast : (((2 + (k + 1) : ℕ)) : ℝ) = ((2 + k : ℕ) : ℝ) + 1 := by
        push_cast
        ring
      rw [hcast]
      exact hAint.mono_set (by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        rw [Set.uIcc_of_le hX2]
        refine ⟨?_, ?_⟩
        · have : (2 : ℝ) ≤ ((2 + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 2 k
          linarith [hx.1]
        · have : (((2 + k : ℕ)) : ℝ) + 1 ≤ (X : ℝ) := by
            have h2 : ((2 + k : ℕ) : ℝ) + 1 = ((2 + (k + 1) : ℕ) : ℝ) := by push_cast; ring
            rw [h2]
            exact_mod_cast hk3
          linarith [hx.2])
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => ((2 + k : ℕ) : ℝ)) (n := X - 2)
      (f := fun t : ℝ => |(thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t|)
      (μ := MeasureTheory.volume) hint
    have h0 : ((2 + 0 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    have hX' : ((2 + (X - 2) : ℕ) : ℝ) = (X : ℝ) := by
      rw [show 2 + (X - 2) = X by omega]
    rw [h0, hX'] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (((2 + (i + 1) : ℕ)) : ℝ) = (((2 + i : ℕ) : ℝ) + 1) by push_cast; ring]
  rw [htile] at h1
  -- per-unit bound
  have hper : ∀ i ∈ Finset.range (X - 2),
      ∫ t in (((2 + i : ℕ) : ℝ))..((((2 + i : ℕ) : ℝ)) + 1),
        |(thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t|
      ≤ E (2 + i) * abelA239 (2 + i) + (1 / (q.totient : ℝ)) * abelA239 (2 + i) := by
    intro i hi
    have hiX : 2 + i ≤ X := by
      have := Finset.mem_range.mp hi
      omega
    exact integral_unit_abs_dev_le239 q a (2 + i) hq (Nat.le_add_right 2 i)
      (hE (2 + i) (Finset.mem_Icc.mpr ⟨Nat.le_add_right 2 i, hiX⟩))
  have hsum : (∑ i ∈ Finset.range (X - 2),
        ∫ t in (((2 + i : ℕ) : ℝ))..((((2 + i : ℕ) : ℝ)) + 1),
          |(thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t|)
      ≤ (∑ i ∈ Finset.range (X - 2), E (2 + i) * abelA239 (2 + i))
        + (1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), abelW239 t := by
    calc (∑ i ∈ Finset.range (X - 2),
          ∫ t in (((2 + i : ℕ) : ℝ))..((((2 + i : ℕ) : ℝ)) + 1),
            |(thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t|)
        ≤ ∑ i ∈ Finset.range (X - 2),
            (E (2 + i) * abelA239 (2 + i) + (1 / (q.totient : ℝ)) * abelA239 (2 + i)) :=
          Finset.sum_le_sum hper
      _ = (∑ i ∈ Finset.range (X - 2), E (2 + i) * abelA239 (2 + i))
            + (1 / (q.totient : ℝ)) * ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ i ∈ Finset.range (X - 2), E (2 + i) * abelA239 (2 + i))
            + (1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), abelW239 t := by
          rw [sum_range_abelA239 X hX]
  refine h1.trans (hsum.trans ?_)
  have hwle : ∫ t in (2 : ℝ)..(X : ℝ), abelW239 t ≤ (Real.log 2)⁻¹ := by
    have hwval := integral_abelW239_eq hX
    have hlogXnn : (0 : ℝ) ≤ (Real.log (X : ℝ))⁻¹ :=
      inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X)))
    linarith
  have hφinv : (0 : ℝ) ≤ 1 / (q.totient : ℝ) := by positivity
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hwle hφinv)

/-! ## 4. Sum estimates over the unit-interval masses -/

/-- Tiling of an integral over `[2,X]` by the unit partition. -/
theorem integral_eq_sum_unit239 (f : ℝ → ℝ) {X : ℕ} (hX : 2 ≤ X)
    (hint : ∀ k < X - 2, IntervalIntegrable f MeasureTheory.volume
      ((2 + k : ℕ) : ℝ) (((2 + k : ℕ) : ℝ) + 1)) :
    ∫ t in (2 : ℝ)..(X : ℝ), f t
      = ∑ i ∈ Finset.range (X - 2),
        ∫ t in (((2 + i : ℕ) : ℝ))..((((2 + i : ℕ) : ℝ)) + 1), f t := by
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => ((2 + k : ℕ) : ℝ)) (n := X - 2) (f := f) (μ := MeasureTheory.volume) ?_
  · have h0 : ((2 + 0 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    have hX' : ((2 + (X - 2) : ℕ) : ℝ) = (X : ℝ) := by
      rw [show 2 + (X - 2) = X by omega]
    rw [h0, hX'] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (((2 + (i + 1) : ℕ)) : ℝ) = (((2 + i : ℕ) : ℝ) + 1) by push_cast; ring]
  · intro k hk
    have hcast : (((2 + (k + 1) : ℕ)) : ℝ) = ((2 + k : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [hcast]
    exact hint k hk

/-- A function continuous on `(1,∞)` is interval integrable on every unit
interval `[n, n+1]` with `n ≥ 2`. -/
theorem intervalIntegrable_unit_of_continuousOn_Ioi239 {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi 1)) {n : ℕ} (hn : 2 ≤ n) :
    IntervalIntegrable f MeasureTheory.volume (n : ℝ) ((n : ℝ) + 1) := by
  apply ContinuousOn.intervalIntegrable
  exact hf.mono (fun x hx => by
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact Set.mem_Ioi.mpr (by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [hx.1]))

/-- `t · w t = 1/log²t` for `t > 1`, and `t · w` is continuous there. -/
theorem continuousOn_mul_abelW239 : ContinuousOn (fun t : ℝ => t * abelW239 t) (Set.Ioi 1) := by
  intro t ht
  have ht1 : (1 : ℝ) < t := ht
  have htpos : (0 : ℝ) < t := by linarith
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith)
  have hden : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero htpos.ne' (pow_ne_zero _ hlog)
  have hw : ContinuousAt abelW239 t := by
    unfold abelW239
    exact ContinuousAt.inv₀ (continuousAt_id.mul ((Real.continuousAt_log htpos.ne').pow 2)) hden
  exact ContinuousAt.continuousWithinAt (continuousAt_id.mul hw)

/-- `∫_2^X w ≤ 1/log 2`. -/
theorem integral_abelW239_le_log239 {X : ℕ} (hX : 2 ≤ X) :
    ∫ t in (2 : ℝ)..(X : ℝ), abelW239 t ≤ (Real.log 2)⁻¹ := by
  have hwval := integral_abelW239_eq hX
  have hlogXnn : (0 : ℝ) ≤ (Real.log (X : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X)))
  linarith

/-- **`Σ n·A n ≤ 4X/log²X + 4√X`:** compare with `∫_2^X t·w = ∫_2^X dt/log²t`. -/
theorem sum_range_mul_abelA239 (X : ℕ) (hX : 2 ≤ X) :
    ∑ i ∈ Finset.range (X - 2), ((2 + i : ℕ) : ℝ) * abelA239 (2 + i)
      ≤ 4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 4 * Real.sqrt (X : ℝ) := by
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hstep : ∀ i ∈ Finset.range (X - 2),
      ((2 + i : ℕ) : ℝ) * abelA239 (2 + i)
      ≤ ∫ t in (((2 + i : ℕ) : ℝ))..((((2 + i : ℕ) : ℝ)) + 1), t * abelW239 t := by
    intro i hi
    have hn : 2 ≤ 2 + i := Nat.le_add_right 2 i
    have hn2 : (2 : ℝ) ≤ ((2 + i : ℕ) : ℝ) := by exact_mod_cast hn
    have hlen : ((2 + i : ℕ) : ℝ) ≤ ((2 + i : ℕ) : ℝ) + 1 := by linarith
    have hleft : IntervalIntegrable (fun t : ℝ => ((2 + i : ℕ) : ℝ) * abelW239 t)
        MeasureTheory.volume (((2 + i : ℕ) : ℝ)) (((2 + i : ℕ) : ℝ) + 1) :=
      (intervalIntegrable_unit_of_continuousOn_Ioi239 abelW239_continuousOn hn).const_mul _
    have hright : IntervalIntegrable (fun t : ℝ => t * abelW239 t)
        MeasureTheory.volume (((2 + i : ℕ) : ℝ)) (((2 + i : ℕ) : ℝ) + 1) :=
      intervalIntegrable_unit_of_continuousOn_Ioi239 continuousOn_mul_abelW239 hn
    rw [abelA239, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hlen hleft hright
    intro t ht
    exact mul_le_mul_of_nonneg_right ht.1 (abelW239_nonneg_of_nonneg (by linarith [ht.1]))
  have hint : ∀ k < X - 2, IntervalIntegrable (fun t : ℝ => t * abelW239 t)
      MeasureTheory.volume ((2 + k : ℕ) : ℝ) (((2 + k : ℕ) : ℝ) + 1) :=
    fun k _ => intervalIntegrable_unit_of_continuousOn_Ioi239 continuousOn_mul_abelW239
      (Nat.le_add_right 2 k)
  calc ∑ i ∈ Finset.range (X - 2), ((2 + i : ℕ) : ℝ) * abelA239 (2 + i)
      ≤ ∑ i ∈ Finset.range (X - 2),
          ∫ t in (((2 + i : ℕ) : ℝ))..((((2 + i : ℕ) : ℝ)) + 1), t * abelW239 t :=
        Finset.sum_le_sum hstep
    _ = ∫ t in (2 : ℝ)..(X : ℝ), t * abelW239 t := (integral_eq_sum_unit239 _ hX hint).symm
    _ = ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hX2] at ht
        have htpos : (0 : ℝ) < t := by linarith [ht.1]
        have hlog : Real.log t ≠ 0 :=
          Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
        unfold abelW239
        field_simp
    _ ≤ 4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 4 * Real.sqrt (X : ℝ) :=
        integral_log_sq_le176 hX2

/-- **`Σ (n/log²n)·A n ≤ (1/log²2)(4X/log²X + 4√X)`**, since `log n ≥ log 2`. -/
theorem sum_range_abelA239_div_log_sq239 (X : ℕ) (hX : 2 ≤ X) :
    ∑ i ∈ Finset.range (X - 2),
        (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2) * abelA239 (2 + i)
      ≤ (1 / (Real.log 2) ^ 2) *
        (4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 4 * Real.sqrt (X : ℝ)) := by
  have h := sum_range_mul_abelA239 X hX
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hle : ∀ i ∈ Finset.range (X - 2),
      (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2) * abelA239 (2 + i)
      ≤ (1 / (Real.log 2) ^ 2) * (((2 + i : ℕ) : ℝ) * abelA239 (2 + i)) := by
    intro i _
    have hn2 : (2 : ℝ) ≤ ((2 + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 2 i
    have hlogn : Real.log 2 ≤ Real.log ((2 + i : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) hn2
    have h1 : 1 / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2 ≤ 1 / (Real.log 2) ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hlog2 2) (pow_le_pow_left₀ hlog2.le hlogn 2)
    calc (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2) * abelA239 (2 + i)
        = (((2 + i : ℕ) : ℝ) * abelA239 (2 + i))
            * (1 / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2) := by ring
      _ ≤ (((2 + i : ℕ) : ℝ) * abelA239 (2 + i)) * (1 / (Real.log 2) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg _) (abelA239_nonneg _))
      _ = (1 / (Real.log 2) ^ 2) * (((2 + i : ℕ) : ℝ) * abelA239 (2 + i)) := by ring
  calc ∑ i ∈ Finset.range (X - 2),
        (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2) * abelA239 (2 + i)
      ≤ ∑ i ∈ Finset.range (X - 2),
          (1 / (Real.log 2) ^ 2) * (((2 + i : ℕ) : ℝ) * abelA239 (2 + i)) :=
        Finset.sum_le_sum hle
    _ = (1 / (Real.log 2) ^ 2) *
          ∑ i ∈ Finset.range (X - 2), ((2 + i : ℕ) : ℝ) * abelA239 (2 + i) := by
        rw [Finset.mul_sum]
    _ ≤ (1 / (Real.log 2) ^ 2) *
          (4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 4 * Real.sqrt (X : ℝ)) :=
        mul_le_mul_of_nonneg_left h (by
          have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
          positivity)

/-- **`Σ log n · A n ≤ log X / log 2`:** `log n ≤ log X` and the masses tile. -/
theorem sum_range_abelA239_mul_log239 (X : ℕ) (hX : 2 ≤ X) :
    ∑ i ∈ Finset.range (X - 2), Real.log ((2 + i : ℕ) : ℝ) * abelA239 (2 + i)
      ≤ Real.log (X : ℝ) * (Real.log 2)⁻¹ := by
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogXnn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
  calc ∑ i ∈ Finset.range (X - 2), Real.log ((2 + i : ℕ) : ℝ) * abelA239 (2 + i)
      ≤ ∑ i ∈ Finset.range (X - 2), Real.log (X : ℝ) * abelA239 (2 + i) :=
        Finset.sum_le_sum (fun i hi => by
          have hiX : 2 + i ≤ X := by
            have := Finset.mem_range.mp hi
            omega
          have h1 : Real.log ((2 + i : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hiX)
          exact mul_le_mul_of_nonneg_right h1 (abelA239_nonneg _))
    _ = Real.log (X : ℝ) * ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i) := by
        rw [Finset.mul_sum]
    _ = Real.log (X : ℝ) * ∫ t in (2 : ℝ)..(X : ℝ), abelW239 t := by
        rw [sum_range_abelA239 X hX]
    _ ≤ Real.log (X : ℝ) * (Real.log 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (integral_abelW239_le_log239 hX) hlogXnn

/-- **`Σ √n log n · A n ≤ √X · log X / log 2`:** `√n ≤ √X` and `Σ log n A n`. -/
theorem sum_range_abelA239_mul_sqrt_log239 (X : ℕ) (hX : 2 ≤ X) :
    ∑ i ∈ Finset.range (X - 2),
        Real.sqrt ((2 + i : ℕ) : ℝ) * Real.log ((2 + i : ℕ) : ℝ) * abelA239 (2 + i)
      ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ) * (Real.log 2)⁻¹) := by
  have hle : ∀ i ∈ Finset.range (X - 2),
      Real.sqrt ((2 + i : ℕ) : ℝ) * Real.log ((2 + i : ℕ) : ℝ) * abelA239 (2 + i)
      ≤ Real.sqrt (X : ℝ) * (Real.log ((2 + i : ℕ) : ℝ) * abelA239 (2 + i)) := by
    intro i hi
    have hiX : 2 + i ≤ X := by
      have := Finset.mem_range.mp hi
      omega
    have hsq : Real.sqrt ((2 + i : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hiX)
    calc Real.sqrt ((2 + i : ℕ) : ℝ) * Real.log ((2 + i : ℕ) : ℝ) * abelA239 (2 + i)
        = Real.sqrt ((2 + i : ℕ) : ℝ) * (Real.log ((2 + i : ℕ) : ℝ) * abelA239 (2 + i)) := by
          ring
      _ ≤ Real.sqrt (X : ℝ) * (Real.log ((2 + i : ℕ) : ℝ) * abelA239 (2 + i)) :=
          mul_le_mul_of_nonneg_right hsq (mul_nonneg
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 + i)))
            (abelA239_nonneg _))
  calc ∑ i ∈ Finset.range (X - 2),
        Real.sqrt ((2 + i : ℕ) : ℝ) * Real.log ((2 + i : ℕ) : ℝ) * abelA239 (2 + i)
      ≤ ∑ i ∈ Finset.range (X - 2),
          Real.sqrt (X : ℝ) * (Real.log ((2 + i : ℕ) : ℝ) * abelA239 (2 + i)) :=
        Finset.sum_le_sum hle
    _ = Real.sqrt (X : ℝ) *
          ∑ i ∈ Finset.range (X - 2), Real.log ((2 + i : ℕ) : ℝ) * abelA239 (2 + i) := by
        rw [Finset.mul_sum]
    _ ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ) * (Real.log 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (sum_range_abelA239_mul_log239 X hX) (Real.sqrt_nonneg _)

/-! ## 5. Per-grid-point θ-deviation from `psiRate173` -/

/-- **Per-grid-point θ-deviation from `psiRate173`:** at every `n ≥ X₀`, prime `ℓ ≥ 3`,
`|θ(n;2ℓ,1) − n/φ(2ℓ)| ≤ Cψ·n/((ℓ−1)log²n) + primT219 n ℓ + 3 log n + √n log n`. -/
theorem thetaAP_dev_le_of_psiRate239 (hpsi : psiRate173) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ∀ n ≥ X₀,
      |thetaAP n (2 * ℓ) 1 - (n : ℝ) / ((2 * ℓ).totient : ℝ)| ≤
        C * (n : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (n : ℝ)) ^ 2)
          + primT219 n ℓ + 3 * Real.log (n : ℝ) + Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  obtain ⟨Cψ, hCψ, X₀ψ, hdev⟩ := psiAP_two_mul_prime_dev219 hpsi
  refine ⟨Cψ, hCψ, max X₀ψ 2, fun ℓ hℓ hℓ3 n hn => ?_⟩
  have hnX₀ : X₀ψ ≤ n := le_trans (le_max_left _ _) hn
  have hψ := hdev ℓ hℓ hℓ3 n hnX₀
  have hθ := thetaAP_dev_le_of_psiAP_dev219 (n := n) (q := 2 * ℓ) (a := 1) hψ
  have hφ : ((2 * ℓ).totient : ℝ) = (ℓ : ℝ) - 1 := by
    rw [totient_two_mul_prime172 hℓ hℓ3, Nat.cast_sub hℓ.one_le]
    norm_num
  rw [hφ] at hθ ⊢
  simpa only [add_assoc] using hθ

/-! ## 6. Per-level `π`-deviation through the Abel step identity -/

/-- **Per-level `π`-deviation with a per-grid-point majorant (Phase 239):** for
`X ≥ 2`, `1 ≤ q`, if `|θ(n;q,a) − n/φ(q)| ≤ E n` at every grid point `n ∈ [2,X]`
and `|θ(X;q,a) − X/φ(q)| ≤ Eφ`, then
`|π(X;q,a) − X/(φ log X)| ≤ Eφ/log X + Σ E(2+i)A(2+i) + (1/φ)/log 2
+ (4/φ)·X/log²X + (4/φ)·√X`.

Proof: the exact Abel identity `piAP_eq_thetaAP_div_log_add_integral175`, the split
`θ/(t log²t) = (θ − t/φ)·w + (1/φ)/log²t`, the deviation integral bound
`integral_thetaAP_sub_main_le239` and `∫_2^X dt/log²t ≤ 4X/log²X + 4√X`. -/
theorem piAP_sub_main_le239 (q a : ℕ) (hq : 1 ≤ q) {X : ℕ} (hX : 2 ≤ X)
    {Eφ : ℝ} (hEφ : |thetaAP X q a - (X : ℝ) / (q.totient : ℝ)| ≤ Eφ)
    {E : ℕ → ℝ}
    (hE : ∀ n ∈ Finset.Icc 2 X, |thetaAP n q a - (n : ℝ) / (q.totient : ℝ)| ≤ E n) :
    |(piAP X q a : ℝ) - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))| ≤
      Eφ / Real.log (X : ℝ)
        + ((∑ i ∈ Finset.range (X - 2), E (2 + i) * abelA239 (2 + i))
          + (1 / (q.totient : ℝ)) * (Real.log 2)⁻¹)
        + 4 / (q.totient : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
        + 4 / (q.totient : ℝ) * Real.sqrt (X : ℝ) := by
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hφ0 : (0 : ℝ) < (q.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega : 0 < q))
  have hlogXpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have habel := piAP_eq_thetaAP_div_log_add_integral175 (q := q) (a := a) hX
  -- integrability of the three pieces
  have hdevint := intervalIntegrable_thetaAP_sub_main239 q a hX
  have hlogint : IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 2)
      MeasureTheory.volume (2 : ℝ) (X : ℝ) :=
    intervalIntegrable_log_sq_inv176 (by norm_num) (by linarith)
  -- split the Abel integral into deviation + main part
  have hsplit : ∫ t in (2 : ℝ)..(X : ℝ), thetaAP ⌊t⌋₊ q a / (t * Real.log t ^ 2)
      = (∫ t in (2 : ℝ)..(X : ℝ),
          (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t)
        + (1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hdevint (hlogint.const_mul _)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hX2] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    unfold abelW239
    field_simp
    ring
  -- rewrite the π-deviation
  have hEq : (piAP X q a : ℝ) - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))
      = (thetaAP X q a - (X : ℝ) / (q.totient : ℝ)) / Real.log (X : ℝ)
        + (∫ t in (2 : ℝ)..(X : ℝ),
            (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t)
        + (1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2 := by
    rw [habel, hsplit]
    ring
  -- nonnegativity of the main integral
  have hmainint_nonneg : 0 ≤ ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2 :=
    intervalIntegral.integral_nonneg hX2 (fun t ht => by
      have htpos : (0 : ℝ) < t := by linarith [ht.1]
      have hlog : (0 : ℝ) < Real.log t := Real.log_pos (by linarith [ht.1])
      positivity)
  -- the three bounds
  have h1 : |(thetaAP X q a - (X : ℝ) / (q.totient : ℝ)) / Real.log (X : ℝ)|
      ≤ Eφ / Real.log (X : ℝ) := by
    rw [abs_div, abs_of_pos hlogXpos]
    exact div_le_div_of_nonneg_right hEφ hlogXpos.le
  have h2 : |∫ t in (2 : ℝ)..(X : ℝ),
        (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t|
      ≤ (∑ i ∈ Finset.range (X - 2), E (2 + i) * abelA239 (2 + i))
        + (1 / (q.totient : ℝ)) * (Real.log 2)⁻¹ :=
    integral_thetaAP_sub_main_le239 q a hq hX hE
  have h3 : |(1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2|
      ≤ 4 / (q.totient : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
        + 4 / (q.totient : ℝ) * Real.sqrt (X : ℝ) := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) hmainint_nonneg)]
    have hle := mul_le_mul_of_nonneg_left (integral_log_sq_le176 hX2) (by positivity : (0 : ℝ) ≤ 1 / (q.totient : ℝ))
    calc (1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2
        ≤ (1 / (q.totient : ℝ)) *
            (4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 4 * Real.sqrt (X : ℝ)) := hle
      _ = 4 / (q.totient : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
            + 4 / (q.totient : ℝ) * Real.sqrt (X : ℝ) := by ring
  rw [hEq]
  have htri : |(thetaAP X q a - (X : ℝ) / (q.totient : ℝ)) / Real.log (X : ℝ)
        + (∫ t in (2 : ℝ)..(X : ℝ),
            (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t)
        + (1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2|
      ≤ |(thetaAP X q a - (X : ℝ) / (q.totient : ℝ)) / Real.log (X : ℝ)|
        + |∫ t in (2 : ℝ)..(X : ℝ),
            (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t|
        + |(1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2| := by
    have hAB := abs_add_le ((thetaAP X q a - (X : ℝ) / (q.totient : ℝ)) / Real.log (X : ℝ))
      (∫ t in (2 : ℝ)..(X : ℝ), (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t)
    have hABC := abs_add_le ((thetaAP X q a - (X : ℝ) / (q.totient : ℝ)) / Real.log (X : ℝ)
        + (∫ t in (2 : ℝ)..(X : ℝ),
            (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) * abelW239 t))
      ((1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2)
    linarith
  refine htri.trans ?_
  linarith [h1, h2, h3]

/-! ## 7. The `BV` extraction: Abel masses against the primitive character term -/

/-- `n · A n ≤ ∫_n^{n+1} 1/log²t` for `n ≥ 2`: on `[n,n+1]` the factor `n/t` is `≤ 1`. -/
theorem mul_abelA239_le_integral_log_sq239 {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * abelA239 n ≤ ∫ t in (n : ℝ)..((n : ℝ) + 1), 1 / (Real.log t) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlen : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hcont : ContinuousOn (fun t : ℝ => 1 / (Real.log t) ^ 2) (Set.Ioi 1) := by
    intro t ht
    have ht1 : (1 : ℝ) < t := ht
    have htpos : (0 : ℝ) < t := by linarith
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith)
    exact ContinuousAt.continuousWithinAt <|
      ContinuousAt.div continuousAt_const ((Real.continuousAt_log htpos.ne').pow 2)
        (pow_ne_zero _ hlog)
  rw [abelA239, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hlen ?_ ?_ ?_
  · exact (intervalIntegrable_unit_of_continuousOn_Ioi239 abelW239_continuousOn hn).const_mul _
  · exact intervalIntegrable_unit_of_continuousOn_Ioi239 hcont hn
  · intro t ht
    have ht1 : (1 : ℝ) < t := by linarith [ht.1, hn2]
    have hlogpos : (0 : ℝ) < Real.log t := Real.log_pos ht1
    have hnle : (n : ℝ) ≤ t := ht.1
    unfold abelW239
    rw [show (n : ℝ) * (t * (Real.log t) ^ 2)⁻¹ = (n : ℝ) / (t * (Real.log t) ^ 2) by
      rw [div_eq_mul_inv]]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hnle (sq_nonneg (Real.log t))
    linarith

/-- Integrability of `1/√t` on `[a,b]` for `0 < a ≤ b`. -/
theorem intervalIntegrable_inv_sqrt239 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt t) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  have htpos : (0 : ℝ) < t := lt_of_lt_of_le ha ht.1
  exact ContinuousAt.continuousWithinAt <|
    ContinuousAt.div continuousAt_const Real.continuous_sqrt.continuousAt
      (Real.sqrt_pos.mpr htpos).ne'

/-- `∫_a^b dt/√t = 2√b − 2√a` for `0 < a ≤ b` (antiderivative `2√t`). -/
theorem integral_inv_sqrt239 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / Real.sqrt t = 2 * Real.sqrt b - 2 * Real.sqrt a := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => 2 * Real.sqrt t) (1 / Real.sqrt t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le ha ht.1
    have h := (Real.hasDerivAt_sqrt htpos.ne').const_mul 2
    have heq : 2 * (1 / (2 * Real.sqrt t)) = 1 / Real.sqrt t := by field_simp
    rwa [heq] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_inv_sqrt239 ha hab)]

/-- Integrability of `1/(√t log²t)` on intervals with endpoints `> 1`. -/
theorem intervalIntegrable_sqrt_inv_log_sq239 {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ => 1 / (Real.sqrt t * (Real.log t) ^ 2))
      MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have h1 : (1 : ℝ) < t := lt_of_lt_of_le (lt_inf_iff.mpr ⟨ha, hb⟩) ht.1
  have htpos : (0 : ℝ) < t := by linarith
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith)
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.div continuousAt_const ?_ ?_
  · exact Real.continuous_sqrt.continuousAt.mul ((Real.continuousAt_log htpos.ne').pow 2)
  · exact mul_ne_zero (Real.sqrt_pos.mpr htpos).ne' (pow_ne_zero _ hlog)

/-- **`∫_2^X dt/(√t log²t) ≤ 2√(√X)/log²2 + 8√X/log²X`** (Phase 239): split at `√X`;
on the head `log²t ≥ log²2`, on the tail `log²t ≥ log²X/4`. -/
theorem integral_sqrt_inv_log_sq_le239 {X : ℕ} (hX : 4 ≤ X) :
    ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.sqrt t * (Real.log t) ^ 2)
      ≤ 2 / (Real.log 2) ^ 2 * Real.sqrt (Real.sqrt (X : ℝ))
        + 8 * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2 ≤ X)
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogXpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hsqrtX2 : (2 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have h4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hsqrtX1 : (1 : ℝ) < Real.sqrt (X : ℝ) := by linarith
  have hsqrtXle : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg X),
      Real.sqrt_nonneg (X : ℝ), hX2]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sqrt_inv_log_sq239 (a := 2) (b := Real.sqrt (X : ℝ))
      (by norm_num) hsqrtX1)
    (intervalIntegrable_sqrt_inv_log_sq239 (a := Real.sqrt (X : ℝ)) (b := (X : ℝ))
      hsqrtX1 (by linarith))
  rw [← hsplit]
  have hhead : ∫ t in (2 : ℝ)..Real.sqrt (X : ℝ),
        1 / (Real.sqrt t * (Real.log t) ^ 2)
      ≤ 2 / (Real.log 2) ^ 2 * Real.sqrt (Real.sqrt (X : ℝ)) := by
    have hmono : ∫ t in (2 : ℝ)..Real.sqrt (X : ℝ),
          1 / (Real.sqrt t * (Real.log t) ^ 2)
        ≤ ∫ t in (2 : ℝ)..Real.sqrt (X : ℝ), 1 / (Real.log 2) ^ 2 * (1 / Real.sqrt t) := by
      apply intervalIntegral.integral_mono_on hsqrtX2
      · exact intervalIntegrable_sqrt_inv_log_sq239 (a := 2) (b := Real.sqrt (X : ℝ))
          (by norm_num) hsqrtX1
      · exact (intervalIntegrable_inv_sqrt239 (a := 2) (b := Real.sqrt (X : ℝ))
          (by norm_num) hsqrtX2).const_mul _
      · intro t ht
        have ht2 : (2 : ℝ) ≤ t := ht.1
        have htpos : (0 : ℝ) < t := by linarith
        have hlog2t : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
        have hlog_sq : 1 / (Real.log t) ^ 2 ≤ 1 / (Real.log 2) ^ 2 := by
          apply one_div_le_one_div_of_le (by positivity)
          exact pow_le_pow_left₀ hlog2pos.le hlog2t 2
        calc 1 / (Real.sqrt t * (Real.log t) ^ 2)
            = 1 / Real.sqrt t * (1 / (Real.log t) ^ 2) := by field_simp
          _ ≤ 1 / Real.sqrt t * (1 / (Real.log 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hlog_sq (by positivity)
          _ = 1 / (Real.log 2) ^ 2 * (1 / Real.sqrt t) := by ring
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_inv_sqrt239 (by norm_num) hsqrtX2]
    have hkey : 2 * Real.sqrt (Real.sqrt (X : ℝ)) - 2 * Real.sqrt 2
        ≤ 2 * Real.sqrt (Real.sqrt (X : ℝ)) := by
      linarith [Real.sqrt_nonneg 2]
    calc 1 / (Real.log 2) ^ 2 * (2 * Real.sqrt (Real.sqrt (X : ℝ)) - 2 * Real.sqrt 2)
        ≤ 1 / (Real.log 2) ^ 2 * (2 * Real.sqrt (Real.sqrt (X : ℝ))) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = 2 / (Real.log 2) ^ 2 * Real.sqrt (Real.sqrt (X : ℝ)) := by ring
  have htail : ∫ t in Real.sqrt (X : ℝ)..(X : ℝ),
        1 / (Real.sqrt t * (Real.log t) ^ 2)
      ≤ 4 / (Real.log (X : ℝ)) ^ 2 *
          (2 * Real.sqrt (X : ℝ) - 2 * Real.sqrt (Real.sqrt (X : ℝ))) := by
    have hmono : ∫ t in Real.sqrt (X : ℝ)..(X : ℝ),
          1 / (Real.sqrt t * (Real.log t) ^ 2)
        ≤ ∫ t in Real.sqrt (X : ℝ)..(X : ℝ),
            4 / (Real.log (X : ℝ)) ^ 2 * (1 / Real.sqrt t) := by
      apply intervalIntegral.integral_mono_on hsqrtXle
      · exact intervalIntegrable_sqrt_inv_log_sq239 (a := Real.sqrt (X : ℝ)) (b := (X : ℝ))
          hsqrtX1 (by linarith)
      · exact (intervalIntegrable_inv_sqrt239 (a := Real.sqrt (X : ℝ)) (b := (X : ℝ))
          (by linarith) hsqrtXle).const_mul _
      · intro t ht
        have htpos : (0 : ℝ) < t := by
          linarith [Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < X), ht.1]
        have hlog_le : Real.log (Real.sqrt (X : ℝ)) ≤ Real.log t :=
          Real.log_le_log (by linarith) ht.1
        have hlogsqrt : Real.log (Real.sqrt (X : ℝ)) = Real.log (X : ℝ) / 2 :=
          Real.log_sqrt (by linarith)
        have hlogt : Real.log (X : ℝ) / 2 ≤ Real.log t := by
          rw [← hlogsqrt]; exact hlog_le
        have hlog_sq : 1 / (Real.log t) ^ 2 ≤ 4 / (Real.log (X : ℝ)) ^ 2 := by
          have hlogtpos : (0 : ℝ) < Real.log t := by linarith
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq : (Real.log (X : ℝ)) ^ 2 / 4 ≤ (Real.log t) ^ 2 := by nlinarith
          linarith
        calc 1 / (Real.sqrt t * (Real.log t) ^ 2)
            = 1 / Real.sqrt t * (1 / (Real.log t) ^ 2) := by field_simp
          _ ≤ 1 / Real.sqrt t * (4 / (Real.log (X : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hlog_sq (by positivity)
          _ = 4 / (Real.log (X : ℝ)) ^ 2 * (1 / Real.sqrt t) := by ring
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_inv_sqrt239 (by linarith) hsqrtXle]
  refine (add_le_add hhead htail).trans ?_
  have htail2 : 4 / (Real.log (X : ℝ)) ^ 2 *
        (2 * Real.sqrt (X : ℝ) - 2 * Real.sqrt (Real.sqrt (X : ℝ)))
      ≤ 8 * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have h0 : (0 : ℝ) ≤ Real.sqrt (Real.sqrt (X : ℝ)) := Real.sqrt_nonneg _
    rw [show 8 * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 2
        = 4 / (Real.log (X : ℝ)) ^ 2 * (2 * Real.sqrt (X : ℝ)) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity : (0 : ℝ) ≤ 4 / (Real.log (X : ℝ)) ^ 2)
    linarith
  linarith [htail2]

/-! ## 8. The `log(X/n)`-weighted Abel mass sum -/

/-- Eventual power bounds for `log X` against `√X` (Phase 239): for large `X`,
`1 ≤ log X`, `(log X)³ ≤ √X/20` and `(log X)⁷ ≤ √X/4`. -/
theorem exists_log_bounds239 :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (1 : ℝ) ≤ Real.log (X : ℝ) ∧
      (Real.log (X : ℝ)) ^ 3 ≤ (1 / 20) * Real.sqrt (X : ℝ) ∧
      (Real.log (X : ℝ)) ^ 7 ≤ (1 / 4) * Real.sqrt (X : ℝ) := by
  obtain ⟨Xa, hXa⟩ := eventually_log_pow_le_sqrt172 (n := 7) (by norm_num)
    (ε' := 1 / 4) (by norm_num)
  obtain ⟨Xb, hXb⟩ := eventually_log_pow_le_sqrt172 (n := 3) (by norm_num)
    (ε' := 1 / 20) (by norm_num)
  exact ⟨max Xa Xb, fun X hX =>
    ⟨(hXb X (le_trans (le_max_right _ _) hX)).1,
     (hXb X (le_trans (le_max_right _ _) hX)).2,
     (hXa X (le_trans (le_max_left _ _) hX)).2⟩⟩

/-- `log(X/t)/log²t` is interval integrable on any interval with endpoints `> 1`
(for `X > 0`). -/
theorem intervalIntegrable_log_div_log_sq239 {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (X : ℝ) (hX : 0 < X) :
    IntervalIntegrable (fun t : ℝ => Real.log (X / t) / (Real.log t) ^ 2)
      MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have h1 : (1 : ℝ) < t := lt_of_lt_of_le (lt_inf_iff.mpr ⟨ha, hb⟩) ht.1
  have htpos : (0 : ℝ) < t := by linarith
  have hXt : (0 : ℝ) < X / t := div_pos hX htpos
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith)
  exact ContinuousAt.continuousWithinAt <|
    ContinuousAt.div
      ((Real.continuousAt_log hXt.ne').comp
        (continuousAt_const.div continuousAt_id htpos.ne'))
      ((Real.continuousAt_log htpos.ne').pow 2) (pow_ne_zero 2 hlog)

/-- `∫_2^X log(X/t)/log²t dt ≤ 17·X/log²X` for large `X`: split at `√X`;
on the head `log(X/t) ≤ log X`, on the tail `log(X/t) ≤ 2√(X/t)` and
`log²t ≥ log²X/4`. -/
theorem integral_log_div_log_sq_le239 :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∫ t in (2 : ℝ)..(X : ℝ), Real.log ((X : ℝ) / t) / (Real.log t) ^ 2
        ≤ 17 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨Xa, hXa⟩ := exists_log_bounds239
  refine ⟨max Xa 256, fun X hX => ?_⟩
  have hX256 : 256 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hlog1, hlog3, hlog7⟩ := hXa X (le_trans (le_max_left _ _) hX)
  have hlogXpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2 ≤ X)
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 4 ≤ X)
    linarith
  have hsqrtXle : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg X), Real.sqrt_nonneg (X : ℝ), hX2]
  have hsqrtpos : (0 : ℝ) < Real.sqrt (X : ℝ) := by linarith
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1X : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have h1sqrt : (1 : ℝ) < Real.sqrt (X : ℝ) := by linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_log_div_log_sq239 (a := 2) (b := Real.sqrt (X : ℝ))
      (X := (X : ℝ)) (by norm_num) h1sqrt hXpos)
    (intervalIntegrable_log_div_log_sq239 (a := Real.sqrt (X : ℝ)) (b := (X : ℝ))
      (X := (X : ℝ)) h1sqrt h1X hXpos)
  rw [← hsplit]
  -- head: `t ≤ √X`
  have hhead : ∫ t in (2 : ℝ)..Real.sqrt (X : ℝ), Real.log ((X : ℝ) / t) / (Real.log t) ^ 2
      ≤ Real.log (X : ℝ) * ∫ t in (2 : ℝ)..Real.sqrt (X : ℝ), 1 / (Real.log t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hsqrt2
    · exact intervalIntegrable_log_div_log_sq239 (by norm_num) h1sqrt (X : ℝ) hXpos
    · exact (intervalIntegrable_log_sq_inv176 (by norm_num) h1sqrt).const_mul _
    · intro t ht
      have ht1 : (1 : ℝ) ≤ t := by linarith [ht.1]
      have htpos : (0 : ℝ) < t := by linarith
      have hXt : Real.log ((X : ℝ) / t) ≤ Real.log (X : ℝ) := by
        apply Real.log_le_log (by positivity)
        rw [div_le_iff₀ htpos]
        nlinarith [ht.1]
      have hw : (0 : ℝ) ≤ 1 / (Real.log t) ^ 2 := by positivity
      calc Real.log ((X : ℝ) / t) / (Real.log t) ^ 2
          = Real.log ((X : ℝ) / t) * (1 / (Real.log t) ^ 2) := by ring
        _ ≤ Real.log (X : ℝ) * (1 / (Real.log t) ^ 2) := mul_le_mul_of_nonneg_right hXt hw
  have hhead2 : Real.log (X : ℝ) * ∫ t in (2 : ℝ)..Real.sqrt (X : ℝ), 1 / (Real.log t) ^ 2
      ≤ 16 * Real.sqrt (X : ℝ) / Real.log (X : ℝ) + 4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    have hint := integral_log_sq_le176 (x := Real.sqrt (X : ℝ)) hsqrt2
    have hmul := mul_le_mul_of_nonneg_left hint hlogXpos.le
    refine hmul.trans ?_
    rw [Real.log_sqrt (Nat.cast_nonneg X)]
    have hsqrt_le : Real.sqrt (Real.sqrt (X : ℝ)) ≤ Real.sqrt (X : ℝ) := by
      apply Real.sqrt_le_sqrt
      linarith [Real.one_le_sqrt.mpr (by linarith : (1 : ℝ) ≤ (X : ℝ))]
    have hcalc : Real.log (X : ℝ) *
          (4 * Real.sqrt (X : ℝ) / (Real.log (X : ℝ) / 2) ^ 2
            + 4 * Real.sqrt (Real.sqrt (X : ℝ)))
        = 16 * Real.sqrt (X : ℝ) / Real.log (X : ℝ)
          + 4 * Real.sqrt (Real.sqrt (X : ℝ)) * Real.log (X : ℝ) := by
      field_simp
      ring
    rw [hcalc]
    have h4 : 4 * Real.sqrt (Real.sqrt (X : ℝ)) * Real.log (X : ℝ)
        ≤ 4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hlogXpos.le
      linarith
    linarith
  have hhead3 : 16 * Real.sqrt (X : ℝ) / Real.log (X : ℝ)
        + 4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ)
      ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have h20 : 20 * (Real.log (X : ℝ)) ^ 3 ≤ Real.sqrt (X : ℝ) := by nlinarith
    have h1 : 16 * Real.sqrt (X : ℝ) / Real.log (X : ℝ)
        ≤ 16 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
      rw [div_le_iff₀ hlogXpos]
      have h2 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith
      nlinarith [Real.sqrt_nonneg (X : ℝ)]
    have h2 : 20 * Real.sqrt (X : ℝ) * Real.log (X : ℝ)
        ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hsqX := Real.sq_sqrt (Nat.cast_nonneg X)
      nlinarith [h20, Real.sqrt_nonneg (X : ℝ)]
    linarith
  -- tail: `t ≥ √X`
  have htail : ∫ t in Real.sqrt (X : ℝ)..(X : ℝ), Real.log ((X : ℝ) / t) / (Real.log t) ^ 2
      ≤ 16 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have hmono : ∫ t in Real.sqrt (X : ℝ)..(X : ℝ),
          Real.log ((X : ℝ) / t) / (Real.log t) ^ 2
        ≤ ∫ t in Real.sqrt (X : ℝ)..(X : ℝ),
            (8 * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 2) * (1 / Real.sqrt t) := by
      apply intervalIntegral.integral_mono_on hsqrtXle
      · exact intervalIntegrable_log_div_log_sq239 (by linarith) h1X (X : ℝ) hXpos
      · exact (intervalIntegrable_inv_sqrt239 (by linarith) hsqrtXle).const_mul _
      · intro t ht
        have htpos : (0 : ℝ) < t := by linarith [hsqrtpos, ht.1]
        have hlogt : Real.log (X : ℝ) / 2 ≤ Real.log t := by
          have h1 : Real.log (Real.sqrt (X : ℝ)) ≤ Real.log t :=
            Real.log_le_log (by linarith) ht.1
          rwa [Real.log_sqrt (Nat.cast_nonneg X)] at h1
        have hlogtpos : (0 : ℝ) < Real.log t := by linarith
        have hlogsq : (1 : ℝ) / (Real.log t) ^ 2 ≤ 4 / (Real.log (X : ℝ)) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hu1 : (1 : ℝ) ≤ (X : ℝ) / t := by
          rw [le_div_iff₀ htpos]
          nlinarith [ht.2]
        have hu0 : (0 : ℝ) < (X : ℝ) / t := by linarith
        have hlog2 : Real.log ((X : ℝ) / t) ≤ 2 * Real.sqrt ((X : ℝ) / t) := by
          have hsq : Real.sqrt ((X : ℝ) / t) ^ 2 = (X : ℝ) / t := Real.sq_sqrt hu0.le
          have hlogeq : Real.log ((X : ℝ) / t) = 2 * Real.log (Real.sqrt ((X : ℝ) / t)) := by
            conv_lhs => rw [← hsq]
            rw [Real.log_pow]
            push_cast
            ring
          rw [hlogeq]
          have hs1 : (0 : ℝ) < Real.sqrt ((X : ℝ) / t) := Real.sqrt_pos.mpr hu0
          nlinarith [Real.log_le_sub_one_of_pos hs1]
        have hsqrtdiv : Real.sqrt ((X : ℝ) / t) = Real.sqrt (X : ℝ) / Real.sqrt t := by
          rw [Real.sqrt_div (by linarith : (0 : ℝ) ≤ (X : ℝ))]
        calc Real.log ((X : ℝ) / t) / (Real.log t) ^ 2
            = Real.log ((X : ℝ) / t) * (1 / (Real.log t) ^ 2) := by ring
          _ ≤ (2 * Real.sqrt ((X : ℝ) / t)) * (4 / (Real.log (X : ℝ)) ^ 2) := by
              apply mul_le_mul hlog2 hlogsq (by positivity) (by positivity)
          _ = (8 * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 2) * (1 / Real.sqrt t) := by
              rw [hsqrtdiv]
              field_simp
              ring
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul,
      integral_inv_sqrt239 (by linarith) hsqrtXle]
    have hkey : 2 * Real.sqrt (X : ℝ) - 2 * Real.sqrt (Real.sqrt (X : ℝ))
        ≤ 2 * Real.sqrt (X : ℝ) := by
      linarith [Real.sqrt_nonneg (Real.sqrt (X : ℝ))]
    calc (8 * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 2) *
          (2 * Real.sqrt (X : ℝ) - 2 * Real.sqrt (Real.sqrt (X : ℝ)))
        ≤ (8 * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 2) * (2 * Real.sqrt (X : ℝ)) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = 16 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
          have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg X)
          calc (8 * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 2) * (2 * Real.sqrt (X : ℝ))
              = 16 * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) / (Real.log (X : ℝ)) ^ 2 := by
                ring
            _ = 16 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by rw [hsq]
  have h13 : ∫ t in (2 : ℝ)..Real.sqrt (X : ℝ), Real.log ((X : ℝ) / t) / (Real.log t) ^ 2
      ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := hhead.trans (hhead2.trans hhead3)
  have htail' : ∫ t in Real.sqrt (X : ℝ)..(X : ℝ), Real.log ((X : ℝ) / t) / (Real.log t) ^ 2
      ≤ 16 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    rw [show 16 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
      = 16 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) by ring] at htail
    exact htail
  have hfin1 : (∫ x in (2 : ℝ)..Real.sqrt (X : ℝ), Real.log ((X : ℝ) / x) / (Real.log x) ^ 2)
        + ∫ x in Real.sqrt (X : ℝ)..(X : ℝ), Real.log ((X : ℝ) / x) / (Real.log x) ^ 2
      ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 16 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
    add_le_add h13 htail'
  have hfin2 : (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 16 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
      = 17 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
  exact hfin1.trans hfin2.le

/-- **`Σ n·A(n)·log(X/n) = O(X/log²X)` (Phase 239):** via
`n·A(n) ≤ ∫_n^{n+1} dt/log²t` and `log(X/n) ≤ log(X/t) + log 2` on `[n,n+1]`,
the sum is bounded by `∫_2^X log(X/t)/log²t + log2·∫_2^X dt/log²t`. -/
theorem sum_range_abelA239_mul_log_div239 :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∑ i ∈ Finset.range (X - 2), ((2 + i : ℕ) : ℝ) * abelA239 (2 + i)
        * Real.log ((X : ℝ) / ((2 + i : ℕ) : ℝ)) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨X₁, hX₁⟩ := integral_log_div_log_sq_le239
  obtain ⟨X₂, hX₂⟩ := exists_log_bounds239
  refine ⟨25, by norm_num, max (max X₁ X₂) 256, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2' : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX256 : 256 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hlog1, hlog3, hlog7⟩ := hX₂ X hX2'
  have hlogXpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hX2 : 2 ≤ X := by omega
  have hX2R : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- pointwise: `n·A n·log(X/n) ≤ ∫_n^{n+1} (log(X/t)+log2)/log²t`
  have hstep : ∀ i ∈ Finset.range (X - 2),
      ((2 + i : ℕ) : ℝ) * abelA239 (2 + i) * Real.log ((X : ℝ) / ((2 + i : ℕ) : ℝ))
      ≤ ∫ t in (((2 + i : ℕ) : ℝ))..((((2 + i : ℕ) : ℝ)) + 1),
          (Real.log ((X : ℝ) / t) + Real.log 2) / (Real.log t) ^ 2 := by
    intro i hi
    have hn : 2 ≤ 2 + i := Nat.le_add_right 2 i
    have hiX : 2 + i ≤ X - 1 := by
      have := Finset.mem_range.mp hi
      omega
    have hnR : (2 : ℝ) ≤ ((2 + i : ℕ) : ℝ) := by exact_mod_cast hn
    have hnX : ((2 + i : ℕ) : ℝ) ≤ (X : ℝ) := by
      have : 2 + i ≤ X := by omega
      exact_mod_cast this
    have hnpos : (0 : ℝ) < ((2 + i : ℕ) : ℝ) := by linarith
    have hbase := mul_abelA239_le_integral_log_sq239 hn
    have hlognn : (0 : ℝ) ≤ Real.log ((X : ℝ) / ((2 + i : ℕ) : ℝ)) := by
      apply Real.log_nonneg
      rw [one_le_div hnpos]
      exact hnX
    calc ((2 + i : ℕ) : ℝ) * abelA239 (2 + i) * Real.log ((X : ℝ) / ((2 + i : ℕ) : ℝ))
        = (((2 + i : ℕ) : ℝ) * abelA239 (2 + i))
            * Real.log ((X : ℝ) / ((2 + i : ℕ) : ℝ)) := by ring
      _ ≤ (∫ t in (((2 + i : ℕ) : ℝ))..((((2 + i : ℕ) : ℝ)) + 1), 1 / (Real.log t) ^ 2)
            * Real.log ((X : ℝ) / ((2 + i : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hbase hlognn
      _ = ∫ t in (((2 + i : ℕ) : ℝ))..((((2 + i : ℕ) : ℝ)) + 1),
            1 / (Real.log t) ^ 2 * Real.log ((X : ℝ) / ((2 + i : ℕ) : ℝ)) := by
          rw [intervalIntegral.integral_mul_const]
      _ ≤ ∫ t in (((2 + i : ℕ) : ℝ))..((((2 + i : ℕ) : ℝ)) + 1),
            (Real.log ((X : ℝ) / t) + Real.log 2) / (Real.log t) ^ 2 := by
          apply intervalIntegral.integral_mono_on (by linarith)
          · have hcont : ContinuousOn
                (fun t : ℝ => 1 / (Real.log t) ^ 2
                  * Real.log ((X : ℝ) / ((2 + i : ℕ) : ℝ))) (Set.Ioi 1) := by
              intro t ht
              have ht1 : (1 : ℝ) < t := ht
              have htpos : (0 : ℝ) < t := by linarith
              have hlog : Real.log t ≠ 0 :=
                Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith)
              exact ContinuousAt.continuousWithinAt <|
                (ContinuousAt.div continuousAt_const
                  ((Real.continuousAt_log htpos.ne').pow 2) (pow_ne_zero 2 hlog)).mul_const _
            exact intervalIntegrable_unit_of_continuousOn_Ioi239 hcont hn
          · have hcont : ContinuousOn
                (fun t : ℝ => (Real.log ((X : ℝ) / t) + Real.log 2) / (Real.log t) ^ 2)
                (Set.Ioi 1) := by
              intro t ht
              have ht1 : (1 : ℝ) < t := ht
              have htpos : (0 : ℝ) < t := by linarith
              have hlog : Real.log t ≠ 0 :=
                Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith)
              have h1c : ContinuousAt (fun t : ℝ => Real.log ((X : ℝ) / t)) t :=
                (Real.continuousAt_log (by positivity : ((X : ℝ) / t) ≠ 0)).comp
                  (continuousAt_const.div continuousAt_id htpos.ne')
              exact ContinuousAt.continuousWithinAt <|
                (h1c.add continuousAt_const).div
                  ((Real.continuousAt_log htpos.ne').pow 2) (pow_ne_zero 2 hlog)
            exact intervalIntegrable_unit_of_continuousOn_Ioi239 hcont hn
          · intro t ht
            have htmem : t ∈ Set.Icc ((2 + i : ℕ) : ℝ) (((2 + i : ℕ) : ℝ) + 1) := ht
            have htpos : (0 : ℝ) < t := by linarith [htmem.1, hnpos]
            have htn : t / ((2 + i : ℕ) : ℝ) ≤ 2 := by
              rw [div_le_iff₀ hnpos]
              linarith [htmem.2]
            have hlogeq : Real.log ((X : ℝ) / ((2 + i : ℕ) : ℝ))
                = Real.log ((X : ℝ) / t) + Real.log (t / ((2 + i : ℕ) : ℝ)) := by
              rw [← Real.log_mul (by positivity) (by positivity)]
              congr 1
              field_simp
            have hlogt : Real.log (t / ((2 + i : ℕ) : ℝ)) ≤ Real.log 2 :=
              Real.log_le_log (by positivity) htn
            have hw : (0 : ℝ) ≤ 1 / (Real.log t) ^ 2 := by positivity
            rw [hlogeq]
            calc 1 / (Real.log t) ^ 2
                  * (Real.log ((X : ℝ) / t) + Real.log (t / ((2 + i : ℕ) : ℝ)))
                ≤ 1 / (Real.log t) ^ 2 * (Real.log ((X : ℝ) / t) + Real.log 2) :=
                  mul_le_mul_of_nonneg_left (by linarith) hw
              _ = (Real.log ((X : ℝ) / t) + Real.log 2) / (Real.log t) ^ 2 := by ring
  -- tiling of the integral
  have hf : ContinuousOn
      (fun t : ℝ => (Real.log ((X : ℝ) / t) + Real.log 2) / (Real.log t) ^ 2)
      (Set.Ioi 1) := by
    intro t ht
    have ht1 : (1 : ℝ) < t := ht
    have htpos : (0 : ℝ) < t := by linarith
    have hlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith)
    have h1c : ContinuousAt (fun t : ℝ => Real.log ((X : ℝ) / t)) t :=
      (Real.continuousAt_log (by positivity : ((X : ℝ) / t) ≠ 0)).comp
        (continuousAt_const.div continuousAt_id htpos.ne')
    exact ContinuousAt.continuousWithinAt <|
      (h1c.add continuousAt_const).div
        ((Real.continuousAt_log htpos.ne').pow 2) (pow_ne_zero 2 hlog)
  have htiling : (∑ i ∈ Finset.range (X - 2),
        ∫ t in (((2 + i : ℕ) : ℝ))..((((2 + i : ℕ) : ℝ)) + 1),
          (Real.log ((X : ℝ) / t) + Real.log 2) / (Real.log t) ^ 2)
      = ∫ t in (2 : ℝ)..(X : ℝ),
          (Real.log ((X : ℝ) / t) + Real.log 2) / (Real.log t) ^ 2 :=
    (integral_eq_sum_unit239 _ hX2 (fun k _ =>
      intervalIntegrable_unit_of_continuousOn_Ioi239 hf (Nat.le_add_right 2 k))).symm
  have hsplit2 : ∫ t in (2 : ℝ)..(X : ℝ),
        (Real.log ((X : ℝ) / t) + Real.log 2) / (Real.log t) ^ 2
      = (∫ t in (2 : ℝ)..(X : ℝ), Real.log ((X : ℝ) / t) / (Real.log t) ^ 2)
        + Real.log 2 * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2 := by
    have h1 : ∫ t in (2 : ℝ)..(X : ℝ),
          (Real.log ((X : ℝ) / t) + Real.log 2) / (Real.log t) ^ 2
        = ∫ t in (2 : ℝ)..(X : ℝ),
            (Real.log ((X : ℝ) / t) / (Real.log t) ^ 2
              + Real.log 2 * (1 / (Real.log t) ^ 2)) := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    rw [h1, intervalIntegral.integral_add
      (intervalIntegrable_log_div_log_sq239 (a := 2) (b := (X : ℝ))
        (X := (X : ℝ)) (by norm_num) (by linarith) hXpos)
      ((intervalIntegrable_log_sq_inv176 (by norm_num) (by linarith)).const_mul _),
      intervalIntegral.integral_const_mul]
  have hint_log := integral_log_sq_le176 (x := (X : ℝ)) hX2R
  have hmain := hX₁ X hX1
  have hsqrt_le : Real.sqrt (X : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hlog2le : (Real.log (X : ℝ)) ^ 2 ≤ Real.sqrt (X : ℝ) := by
      calc (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 7 :=
            pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ (1 / 4) * Real.sqrt (X : ℝ) := hlog7
        _ ≤ Real.sqrt (X : ℝ) := by linarith [Real.sqrt_nonneg (X : ℝ)]
    nlinarith [hlog2le, Real.sqrt_nonneg (X : ℝ), Real.mul_self_sqrt (Nat.cast_nonneg X)]
  have hlog2le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hfin : Real.log 2 *
        (4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 4 * Real.sqrt (X : ℝ))
      ≤ 8 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have h2 : 4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 4 * Real.sqrt (X : ℝ)
        ≤ 8 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      have h4 : 4 * Real.sqrt (X : ℝ) ≤ 4 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      have e1 : 4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
          = 4 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
      have e2 : 8 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
          = 8 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
      rw [e1, e2]
      calc 4 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) + 4 * Real.sqrt (X : ℝ)
          ≤ 4 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
            + 4 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := add_le_add le_rfl h4
        _ = 8 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
    calc Real.log 2 *
          (4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 4 * Real.sqrt (X : ℝ))
        ≤ 1 * (4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 4 * Real.sqrt (X : ℝ)) := by
          apply mul_le_mul hlog2le1 le_rfl (by positivity) (by norm_num)
      _ = 4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 4 * Real.sqrt (X : ℝ) := by ring
      _ ≤ 8 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := h2
  calc ∑ i ∈ Finset.range (X - 2), ((2 + i : ℕ) : ℝ) * abelA239 (2 + i)
        * Real.log ((X : ℝ) / ((2 + i : ℕ) : ℝ))
      ≤ ∑ i ∈ Finset.range (X - 2),
          ∫ t in (((2 + i : ℕ) : ℝ))..((((2 + i : ℕ) : ℝ)) + 1),
            (Real.log ((X : ℝ) / t) + Real.log 2) / (Real.log t) ^ 2 :=
        Finset.sum_le_sum hstep
    _ = ∫ t in (2 : ℝ)..(X : ℝ),
          (Real.log ((X : ℝ) / t) + Real.log 2) / (Real.log t) ^ 2 := htiling
    _ = (∫ t in (2 : ℝ)..(X : ℝ), Real.log ((X : ℝ) / t) / (Real.log t) ^ 2)
          + Real.log 2 * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2 := hsplit2
    _ ≤ 17 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
          + Real.log 2 * (4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 4 * Real.sqrt (X : ℝ)) :=
        add_le_add hmain (mul_le_mul_of_nonneg_left hint_log hlog2pos.le)
    _ ≤ 17 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 8 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        add_le_add le_rfl hfin
    _ = 25 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-! ## 9. The level set: harmonic tail of the difference -/

/-- `y/2 ≤ ⌊y⌋₊` for `y ≥ 1` (Phase 239): for `y ∈ [1,2)` the floor is `1 ≥ y/2`,
and for `y ≥ 2`, `y − 1 < ⌊y⌋` gives `y/2 ≤ y − 1 < ⌊y⌋`. -/
theorem half_le_floor239 {y : ℝ} (hy : 1 ≤ y) : y / 2 ≤ (⌊y⌋₊ : ℝ) := by
  rcases le_total y 2 with h | h
  · have h1 : (1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
      have := Nat.le_floor (n := 1) (show ((1 : ℕ) : ℝ) ≤ y by exact_mod_cast hy)
      exact_mod_cast this
    linarith
  · have h1 : y - 1 < (⌊y⌋₊ : ℝ) := Nat.sub_one_lt_floor y
    linarith

/-- **Harmonic tail of the level set (Phase 239):** for `3 ≤ n ≤ X` with
`1 ≤ levelCut172 n`,
`∑_{ℓ ∈ apLevels183 X \ apLevels183 n} 1/ℓ ≤ ½ log(X/n) + 4`.

Every `ℓ` in the difference is a level at `X` but not at `n`; if `ℓ ≤ levelCut172 n`
then `ℓ` would be a level at `n` as well (`3 ≤ ℓ`, `ℓ ≤ levelCut172 n ≤ √n ≤ n`,
`log n ≥ 1`), so the difference is contained in the interval
`(levelCut172 n, levelCut172 X]` and the sum is bounded by a harmonic tail:

`H_{levelCut X} − H_{levelCut n} ≤ 1 + log(levelCut X) − log(levelCut n)`,

and the two floors satisfy `levelCut X ≤ √X/log³X`,
`levelCut n ≥ √n/(2·log³n)`, whose logarithms differ by at most
`½log(X/n) + log 2`. -/
theorem sum_inv_apLevels_sdiff_le239 {n X : ℕ} (hn : 3 ≤ n) (hM : 1 ≤ levelCut172 n)
    (hnX : n ≤ X) :
    ∑ ℓ ∈ apLevels183 X \ apLevels183 n, (ℓ : ℝ)⁻¹ ≤
      (1 / 2) * Real.log ((X : ℝ) / (n : ℝ)) + 4 := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hXR : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogn : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn
  have hlognpos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hlogX : Real.log (n : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hnpos hXR
  have hlogXpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  -- the difference is contained in `(levelCut n, levelCut X]`
  have hsub : apLevels183 X \ apLevels183 n ⊆
      Finset.Icc (levelCut172 n + 1) (levelCut172 X) := by
    intro ℓ hℓ
    obtain ⟨hℓX, hℓn⟩ := Finset.mem_sdiff.mp hℓ
    obtain ⟨h3, -, hprime, -, hℓcut⟩ := mem_apLevels183.mp hℓX
    refine Finset.mem_Icc.mpr ⟨?_, hℓcut⟩
    by_contra hcon
    -- `ℓ ≤ levelCut n` would put `ℓ` into `apLevels183 n`
    have hℓM : ℓ ≤ levelCut172 n := by omega
    apply hℓn
    have hMsqrt : ((levelCut172 n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have h1 : ((levelCut172 n : ℕ) : ℝ) ≤
          Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 3 :=
        Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (by positivity))
      have h2 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
        calc (1 : ℝ) = 1 ^ 3 := by norm_num
          _ ≤ (Real.log (n : ℝ)) ^ 3 := pow_le_pow_left₀ zero_le_one hlogn 3
      have h3 : Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 3 ≤ Real.sqrt (n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      linarith
    have hℓn' : ℓ ≤ n := by
      have h1 : (ℓ : ℝ) ≤ (n : ℝ) := by
        have : (ℓ : ℝ) ≤ levelCut172 n := by exact_mod_cast hℓM
        have h2 : ((levelCut172 n : ℕ) : ℝ) ≤ (n : ℝ) := by
          have := hMsqrt
          have h3 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
            nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n : ℝ), hnR]
          linarith
        linarith
      exact_mod_cast h1
    refine mem_apLevels183.mpr ⟨h3, hℓn', hprime, ?_, hℓM⟩
    have hℓR : (ℓ : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : (ℓ : ℝ) ≤ levelCut172 n := by exact_mod_cast hℓM
      linarith [hMsqrt]
    nlinarith [hℓR, Real.sqrt_nonneg (n : ℝ), hlogn]
  rcases le_total (levelCut172 X) (levelCut172 n) with hle | hle
  · -- the interval is empty, so the difference is empty
    have hempty : apLevels183 X \ apLevels183 n = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ
      have h := hsub hℓ
      rw [Finset.mem_Icc] at h
      omega
    rw [hempty, Finset.sum_empty]
    have hnn : (0 : ℝ) ≤ (1 / 2) * Real.log ((X : ℝ) / (n : ℝ)) := by
      apply mul_nonneg (by norm_num)
      apply Real.log_nonneg
      rw [one_le_div hnpos]
      exact hXR
    linarith
  · -- harmonic tail
    have hMnX : levelCut172 n ≤ levelCut172 X := hle
    have h1Mn : 1 ≤ levelCut172 n := hM
    have hunion : Finset.Icc 1 (levelCut172 X) =
        Finset.Icc 1 (levelCut172 n) ∪ Finset.Icc (levelCut172 n + 1) (levelCut172 X) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (levelCut172 n))
        (Finset.Icc (levelCut172 n + 1) (levelCut172 X)) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      rw [Finset.mem_Icc] at hi hi'
      omega
    have hsum_eq : ∑ ℓ ∈ Finset.Icc (levelCut172 n + 1) (levelCut172 X), (ℓ : ℝ)⁻¹
        = harmonic (levelCut172 X) - harmonic (levelCut172 n) := by
      have h := Finset.sum_union (f := fun ℓ : ℕ => (ℓ : ℝ)⁻¹) hdisj
      rw [← hunion] at h
      have hX : (∑ ℓ ∈ Finset.Icc 1 (levelCut172 X), (ℓ : ℝ)⁻¹)
          = (harmonic (levelCut172 X) : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
      have hn' : (∑ ℓ ∈ Finset.Icc 1 (levelCut172 n), (ℓ : ℝ)⁻¹)
          = (harmonic (levelCut172 n) : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
      rw [hX, hn'] at h
      linarith
    -- `log(levelCut X) ≤ ½log X − 3log log X`
    have hMXlog : Real.log (levelCut172 X : ℝ) ≤
        (1 / 2) * Real.log (X : ℝ) - 3 * Real.log (Real.log (X : ℝ)) := by
      have hMXpos : (0 : ℝ) < (levelCut172 X : ℝ) := by
        have : (0 : ℕ) < levelCut172 X := by omega
        exact_mod_cast this
      have h1 : (levelCut172 X : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 :=
        Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (by positivity))
      have h2 : Real.log (levelCut172 X : ℝ)
          ≤ Real.log (Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3) :=
        Real.log_le_log hMXpos h1
      have h3 : Real.log (Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3)
          = (1 / 2) * Real.log (X : ℝ) - 3 * Real.log (Real.log (X : ℝ)) := by
        rw [Real.log_div (Real.sqrt_pos.mpr hXpos).ne' (by positivity),
          Real.log_sqrt hXpos.le, Real.log_pow]
        push_cast
        ring
      linarith
    -- `½log n − 3log log n − log 2 ≤ log(levelCut n)`
    have hMnlog : (1 / 2) * Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ))
          - Real.log 2 ≤ Real.log (levelCut172 n : ℝ) := by
      have hy1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
        have h1 : (1 : ℝ) ≤ (levelCut172 n : ℝ) := by exact_mod_cast hM
        have h2 : ((levelCut172 n : ℕ) : ℝ) ≤
            Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 3 :=
          Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (by positivity))
        linarith
      have hhalf : Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 3 / 2
          ≤ (levelCut172 n : ℝ) := half_le_floor239 hy1
      have hpos : (0 : ℝ) < Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 3 / 2 := by linarith
      have hMnpos : (0 : ℝ) < (levelCut172 n : ℝ) := by
        have : (0 : ℕ) < levelCut172 n := by omega
        exact_mod_cast this
      have hlog := Real.log_le_log hpos hhalf
      have heq : Real.log (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 3 / 2)
          = (1 / 2) * Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ)) - Real.log 2 := by
        rw [Real.log_div (by positivity) (by norm_num),
          Real.log_div (Real.sqrt_pos.mpr hnpos).ne' (by positivity),
          Real.log_sqrt hnpos.le, Real.log_pow]
        push_cast
        ring
      linarith
    -- `H_MX − H_Mn ≤ 1 + log MX − log Mn`
    have hHle : harmonic (levelCut172 X) - harmonic (levelCut172 n) ≤
        1 + Real.log (levelCut172 X : ℝ) - Real.log (levelCut172 n : ℝ) := by
      have h1 := harmonic_le_one_add_log (levelCut172 X)
      have h2 := log_add_one_le_harmonic (levelCut172 n)
      push_cast at h2
      have h3 : Real.log (levelCut172 n : ℝ) ≤ Real.log ((levelCut172 n : ℝ) + 1) := by
        apply Real.log_le_log (by positivity)
        linarith
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hmain : harmonic (levelCut172 X) - harmonic (levelCut172 n) ≤
        (1 / 2) * Real.log ((X : ℝ) / (n : ℝ)) + 4 := by
      have h3 : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
        Real.log_le_log hlognpos hlogX
      have h4 : Real.log ((X : ℝ) / (n : ℝ)) = Real.log (X : ℝ) - Real.log (n : ℝ) :=
        Real.log_div hXpos.ne' hnpos.ne'
      rw [h4]
      linarith
    calc ∑ ℓ ∈ apLevels183 X \ apLevels183 n, (ℓ : ℝ)⁻¹
        ≤ ∑ ℓ ∈ Finset.Icc (levelCut172 n + 1) (levelCut172 X), (ℓ : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = harmonic (levelCut172 X) - harmonic (levelCut172 n) := hsum_eq
      _ ≤ (1 / 2) * Real.log ((X : ℝ) / (n : ℝ)) + 4 := hmain

/-- **`Σ A(n)·n/log²n = O(X/log²X)` (Phase 239).** The Abel-mass weighted sum
of `n/log²n` is at most `(log 2)⁻¹·X/log²X` for all large `X`.

For `n ≥ 16`, `n/log²n` is monotone in `n` (`div_log_sq_mono219`), and the
finitely many `n ≤ 15` terms are dominated by `√X ≤ X/log²X`; the masses sum
to `∫_2^X w ≤ 1/log 2`. Refactored from the inline `hfin` of
`bvLevelSum_abel239` so that §11 can reuse it. -/
theorem sum_range_abelA239_mul_div_log_sq_le239 :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i)
          * (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2)
        ≤ (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
  obtain ⟨Xl, hXl⟩ := eventually_log_pow_le_sqrt172 (n := 2) (by norm_num)
    (ε' := 1) (by norm_num)
  refine ⟨max Xl 256, fun X hX => ?_⟩
  have hXl' : Xl ≤ X := le_trans (le_max_left _ _) hX
  have hX256 : 256 ≤ X := le_trans (le_max_right _ _) hX
  have hX2 : 2 ≤ X := by omega
  obtain ⟨hlog1, hlog2sq⟩ := hXl X hXl'
  have hlogXpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hXlog_ge_sqrt : Real.sqrt (X : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg X), Real.sqrt_nonneg (X : ℝ), hlog2sq]
  have hsqrt16 : (16 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have h : (256 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX256
    norm_num
    linarith
  have hmass : ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i) ≤ (Real.log 2)⁻¹ := by
    rw [sum_range_abelA239 X hX2]
    exact integral_abelW239_le hX2
  have hpoint : ∀ i ∈ Finset.range (X - 2),
      abelA239 (2 + i) * (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2)
      ≤ abelA239 (2 + i) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (abelA239_nonneg _)
    have hnX : 2 + i ≤ X := by
      have hi' : i < X - 2 := Finset.mem_range.mp hi
      have h1 : i + 2 < X := by
        have h2 := Nat.add_lt_add_right hi' 2
        rwa [Nat.sub_add_cancel hX2] at h2
      omega
    rcases le_total 16 (2 + i) with h16 | h16
    · exact div_log_sq_mono219 h16 hnX
    · -- `2 + i ≤ 16`: the term is a constant `≤ 8`, dominated by `√X`
      have hn16 : 2 + i ≤ 16 := by omega
      rcases eq_or_lt_of_le (show 2 ≤ 2 + i by omega) with h2 | h2
      · -- `n = 2`: `2/log²2 ≤ 8 ≤ √X ≤ X/log²X`
        have h1 : ((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2 ≤ 8 := by
          have hn2 : 2 + i = 2 := h2.symm
          rw [hn2]
          have hlog : (2 : ℝ) / (Real.log 2) ^ 2 ≤ 8 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [log_two_ge_half175]
          simpa using hlog
        linarith [hXlog_ge_sqrt, hsqrt16]
      · -- `n ≥ 3`: `n/log²n ≤ n ≤ 16 ≤ √X ≤ X/log²X`
        have hn3 : 3 ≤ 2 + i := by omega
        have hlog1' : (1 : ℝ) ≤ Real.log ((2 + i : ℕ) : ℝ) :=
          one_le_log_of_three_le hn3
        have hlog2' : (1 : ℝ) ≤ (Real.log ((2 + i : ℕ) : ℝ)) ^ 2 := by nlinarith
        have h1 : ((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2 ≤ 16 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [show (0 : ℝ) ≤ ((2 + i : ℕ) : ℝ) by positivity,
            show ((2 + i : ℕ) : ℝ) ≤ 16 by exact_mod_cast hn16]
        linarith [hXlog_ge_sqrt, hsqrt16]
  calc ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i)
        * (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2)
      ≤ ∑ i ∈ Finset.range (X - 2),
          abelA239 (2 + i) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
        Finset.sum_le_sum hpoint
    _ = (∑ i ∈ Finset.range (X - 2), abelA239 (2 + i))
          * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by rw [Finset.sum_mul]
    _ ≤ (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hmass (by positivity)

/-! ## 10. The Abel-weighted `BV` level sum -/

/-- **Primitive character term is `O(X)` (Phase 239):** `primT219 X ℓ ≤ 12X` for
prime `ℓ`. There are `ℓ − 1 = φ(ℓ)` characters mod `ℓ`, each with
`‖ψ(X,χ)‖ ≤ 12X` (`psiChi_norm_le` + `psiAP_le219`), so the sum over the primitive
ones, divided by `ℓ − 1`, is at most `12X`. -/
theorem primT219_le_twelve_mul239 {ℓ : ℕ} (hℓ : ℓ.Prime) (X : ℕ) :
    primT219 X ℓ ≤ 12 * (X : ℝ) := by
  have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.two_le
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hterm : ∀ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
      ‖psiChi X ψ‖ ≤ 12 * (X : ℝ) := by
    intro ψ _
    refine (psiChi_norm_le X ψ).trans ?_
    have h := psiAP_le219 X 1 0
    have hEq : psiAP X 1 0 = ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n := by
      unfold psiAP
      rw [Finset.filter_true_of_mem]
      intro n _
      rw [Nat.modEq_iff_dvd]
      exact one_dvd _
    linarith [hEq ▸ h]
  have hcard : ((Finset.univ.filter
        (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card : ℝ) ≤ (ℓ : ℝ) - 1 := by
    have h1 : (Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card
        ≤ Fintype.card (DirichletCharacter ℂ ℓ) := Finset.card_filter_le _ _
    have h2 : Fintype.card (DirichletCharacter ℂ ℓ) = ℓ.totient := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ ℓ
    rw [h2, Nat.totient_prime hℓ] at h1
    have h3 : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
      rw [Nat.cast_sub hℓ.one_le]
      norm_num
    have h4 : ((Finset.univ.filter
        (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by
      exact_mod_cast h1
    rwa [h3] at h4
  unfold primT219 primCharSum219
  rw [div_le_iff₀ hℓ1]
  calc ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
        ‖psiChi X ψ‖
      ≤ ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive),
          (12 * (X : ℝ)) := Finset.sum_le_sum hterm
    _ = ((Finset.univ.filter
          (fun ψ : DirichletCharacter ℂ ℓ => ψ.IsPrimitive)).card : ℝ) * (12 * (X : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((ℓ : ℝ) - 1) * (12 * (X : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 12 * (X : ℝ) * ((ℓ : ℝ) - 1) := by ring

/-- **The Abel-weighted `BV` level sum (Phase 239):** under
`BVLevelSum183 CBV primT219` the Abel-mass weighted sum of the per-grid-point
level sums is `O(X/log²X)`:
`Σ_i A(2+i)·Σ_{ℓ ∈ apLevels183 (2+i)} ℓ⁻¹·primT219 (2+i) ℓ ≤ C·X/log²X`.

Each inner sum is `≤ CBV·n/log²n` (`hBV`); `n/log²n ≤ X/log²X` for `n ≥ 16`
(`div_log_sq_mono219`) and the finitely many `n ≤ 15` terms are `≤ 1/log⁴2`,
and `Σ A(2+i) = ∫_2^X w ≤ 1/log 2`. -/
theorem bvLevelSum_abel239 {CBV : ℝ} (hCBV : 0 ≤ CBV) (hBV : BVLevelSum183 CBV primT219) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i) *
          (∑ ℓ ∈ apLevels183 (2 + i), (ℓ : ℝ)⁻¹ * primT219 (2 + i) ℓ)
        ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨Xl, hXl⟩ := eventually_log_pow_le_sqrt172 (n := 2) (by norm_num)
    (ε' := 1) (by norm_num)
  obtain ⟨XA, hXA⟩ := sum_range_abelA239_mul_div_log_sq_le239
  refine ⟨CBV * (Real.log 2)⁻¹ + 32, by positivity, max Xl (max 256 XA), fun X hX => ?_⟩
  have hXl' : Xl ≤ X := le_trans (le_max_left _ _) hX
  have hX256 : 256 ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXA' : XA ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX2 : 2 ≤ X := by omega
  obtain ⟨hlog1, hlog2sq⟩ := hXl X hXl'
  have hlogXpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- `√X ≤ X/log²X` and `15 ≤ √X`
  have hXlog_ge_sqrt : Real.sqrt (X : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg X), Real.sqrt_nonneg (X : ℝ), hlog2sq]
  have hsqrt16 : (16 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have h : (256 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX256
    norm_num
    linarith
  have hstep : ∀ i ∈ Finset.range (X - 2),
      abelA239 (2 + i) * (∑ ℓ ∈ apLevels183 (2 + i), (ℓ : ℝ)⁻¹ * primT219 (2 + i) ℓ)
      ≤ abelA239 (2 + i) * (CBV * ((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2) :=
    fun i _ => mul_le_mul_of_nonneg_left (hBV (2 + i)) (abelA239_nonneg _)
  refine (Finset.sum_le_sum hstep).trans ?_
  have hsplit : ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i) *
        (CBV * ((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2)
      = CBV * ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i) *
          (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsplit]
  have hfin : ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i) *
        (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2)
      ≤ (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := hXA X hXA'
  calc CBV * ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i) *
        (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2)
      ≤ CBV * ((Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hfin hCBV
    _ ≤ (CBV * (Real.log 2)⁻¹ + 32) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        have hXlog_nonneg : (0 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by positivity
        calc CBV * ((Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
            = (CBV * (Real.log 2)⁻¹) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
          _ ≤ (CBV * (Real.log 2)⁻¹ + 32) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
              apply mul_le_mul_of_nonneg_right _ hXlog_nonneg
              linarith
          _ = (CBV * (Real.log 2)⁻¹ + 32) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-! ## 11. Direct assembly of `APDevSmallHyp172` from `psiRate173` + `BVLevelSum183` -/

/-- **Endpoint θ-majorant (Phase 239):** the ψ-rate bound at the endpoint `X`
converted to `θ` (no trivial `14n` term: at the endpoint it would contribute
`42X`). -/
noncomputable def apEndpt239 (Cψ : ℝ) (X ℓ : ℕ) : ℝ :=
  Cψ * (X : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (X : ℝ)) ^ 2)
    + primT219 X ℓ + 3 * Real.log (X : ℝ) + Real.sqrt (X : ℝ) * Real.log (X : ℝ)

/-- **Per-grid-point θ-majorant (Phase 239):** the ψ-rate bound at `n`, plus
the trivial `14·X₀` term which absorbs every `n < X₀` (there
`|θ(n) − n/φ| ≤ 13n + √n log n ≤ 14n ≤ 14X₀`). -/
noncomputable def apDevE239 (Cψ : ℝ) (X₀ n ℓ : ℕ) : ℝ :=
  Cψ * (n : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (n : ℝ)) ^ 2)
    + primT219 n ℓ + 3 * Real.log (n : ℝ) + Real.sqrt (n : ℝ) * Real.log (n : ℝ)
    + 14 * (X₀ : ℝ)

/-- **Abel-mass weighted grid majorant (Phase 239):**
`Σ_i A(2+i)·apDevE239 (2+i)`. -/
noncomputable def abelE239 (Cψ : ℝ) (X₀ X ℓ : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i) * apDevE239 Cψ X₀ (2 + i) ℓ

/-- **`BVLevelSum183 C primT219` forces `0 ≤ C`** (Phase 239): at `X = 16` the
left side is a sum of nonnegative terms and `16/(log 16)² > 0`. -/
theorem bvLevelSum183_const_nonneg {C : ℝ} (h : BVLevelSum183 C primT219) : 0 ≤ C := by
  have h16 := h 16
  have h0 : (0 : ℝ) ≤ ∑ ℓ ∈ apLevels183 16, (ℓ : ℝ)⁻¹ * primT219 16 ℓ :=
    Finset.sum_nonneg fun ℓ hℓ =>
      mul_nonneg (by positivity) (primT219_nonneg_of_three_le (three_le_of_mem_apLevels183 hℓ) 16)
  have hlog : (0 : ℝ) < (Real.log (16 : ℝ)) ^ 2 := by
    have h2 : (0 : ℝ) < Real.log 16 := Real.log_pos (by norm_num)
    positivity
  have hprod : (0 : ℝ) ≤ C * (16 : ℝ) / (Real.log (16 : ℝ)) ^ 2 := le_trans h0 h16
  rcases div_nonneg_iff.mp hprod with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact nonneg_of_mul_nonneg_left h1 (by norm_num : (0 : ℝ) < 16)
  · exact absurd h2 (not_le.mpr hlog)

/-- `(log 2)⁻¹ ≤ 2` (Phase 239), from `1/2 ≤ log 2`. -/
theorem inv_log_two_le_two239 : (Real.log 2)⁻¹ ≤ 2 := by
  have hpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)]
  have h2 : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  rw [h2]
  exact log_two_ge_half175

/-- **`log X ≤ X/log²X` when `log³X ≤ √X`** (Phase 239): multiply up, use
`log X ≥ 0` and `√X ≤ X`. -/
theorem log_le_div_log_sq239 {X : ℕ} (hX : 3 ≤ X)
    (hlog3 : (Real.log (X : ℝ)) ^ 3 ≤ Real.sqrt (X : ℝ)) :
    Real.log (X : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hsqrtX : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg X), Real.sqrt_nonneg (X : ℝ), hX1]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [hlog3, hsqrtX, hlogpos]

/-- **`√X ≤ X/log²X` when `log⁴X ≤ √X`** (Phase 239): `log²X ≤ √X`, then
`√X·log²X ≤ √X·√X = X`. -/
theorem sqrt_le_div_log_sq239 {X : ℕ} (hX : 3 ≤ X)
    (hlog4 : (Real.log (X : ℝ)) ^ 4 ≤ Real.sqrt (X : ℝ)) :
    Real.sqrt (X : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_three_le hX
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg X)
  have hlog2le4 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 4 := by
    have h2 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith
    calc (Real.log (X : ℝ)) ^ 2 = (Real.log (X : ℝ)) ^ 2 * 1 := by ring
      _ ≤ (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (Real.log (X : ℝ)) ^ 4 := by ring
  have hle : (Real.log (X : ℝ)) ^ 2 ≤ Real.sqrt (X : ℝ) := le_trans hlog2le4 hlog4
  rw [le_div_iff₀ (by positivity)]
  nlinarith [hle, hsq, Real.sqrt_nonneg (X : ℝ)]

/-- **BV at the grid point `n`, extended to the `X`-levels (Phase 239):** under
`BVLevelSum183 CBV primT219`, for `n ≥ 3` with `1 ≤ levelCut172 n` and `n ≤ X`,
`Σ_{ℓ ∈ apLevels183 X} ℓ⁻¹·primT219 n ℓ ≤ CBV·n/log²n + 12n(½log(X/n) + 4)`.

The levels at `n` are controlled by `BVLevelSum183`; the excess
`apLevels183 X \ apLevels183 n` is bounded by `12n·Σ 1/ℓ` with the harmonic
tail `sum_inv_apLevels_sdiff_le239`. -/
theorem sum_inv_apLevels_mul_primT_le239 {CBV : ℝ} (hBV : BVLevelSum183 CBV primT219)
    {n X : ℕ} (hn : 3 ≤ n) (hM : 1 ≤ levelCut172 n) (hnX : n ≤ X) :
    ∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 n ℓ
      ≤ CBV * (n : ℝ) / (Real.log (n : ℝ)) ^ 2
        + 12 * (n : ℝ) * ((1 / 2) * Real.log ((X : ℝ) / (n : ℝ)) + 4) := by
  have hnn : ∀ ℓ ∈ apLevels183 n, (0 : ℝ) ≤ (ℓ : ℝ)⁻¹ * primT219 n ℓ := fun ℓ hℓ =>
    mul_nonneg (by positivity) (primT219_nonneg_of_three_le (three_le_of_mem_apLevels183 hℓ) n)
  have hsum := Finset.sum_inter_add_sum_sdiff (apLevels183 X) (apLevels183 n)
    (fun ℓ => (ℓ : ℝ)⁻¹ * primT219 n ℓ)
  rw [← hsum]
  have h1 : ∑ ℓ ∈ apLevels183 X ∩ apLevels183 n, (ℓ : ℝ)⁻¹ * primT219 n ℓ
      ≤ CBV * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun ℓ hℓ _ => hnn ℓ hℓ)).trans (hBV n)
  have h2 : ∑ ℓ ∈ apLevels183 X \ apLevels183 n, (ℓ : ℝ)⁻¹ * primT219 n ℓ
      ≤ 12 * (n : ℝ) * ((1 / 2) * Real.log ((X : ℝ) / (n : ℝ)) + 4) := by
    have hle : ∑ ℓ ∈ apLevels183 X \ apLevels183 n, (ℓ : ℝ)⁻¹ * primT219 n ℓ
        ≤ ∑ ℓ ∈ apLevels183 X \ apLevels183 n, (ℓ : ℝ)⁻¹ * (12 * (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro ℓ hℓ
      have hℓX : ℓ ∈ apLevels183 X := (Finset.mem_sdiff.mp hℓ).1
      exact mul_le_mul_of_nonneg_left
        (primT219_le_twelve_mul239 (prime_of_mem_apLevels183 hℓX) n) (by positivity)
    calc ∑ ℓ ∈ apLevels183 X \ apLevels183 n, (ℓ : ℝ)⁻¹ * primT219 n ℓ
        ≤ ∑ ℓ ∈ apLevels183 X \ apLevels183 n, (ℓ : ℝ)⁻¹ * (12 * (n : ℝ)) := hle
      _ = (∑ ℓ ∈ apLevels183 X \ apLevels183 n, (ℓ : ℝ)⁻¹) * (12 * (n : ℝ)) := by
          rw [Finset.sum_mul]
      _ ≤ ((1 / 2) * Real.log ((X : ℝ) / (n : ℝ)) + 4) * (12 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_inv_apLevels_sdiff_le239 hn hM hnX) (by positivity)
      _ = 12 * (n : ℝ) * ((1 / 2) * Real.log ((X : ℝ) / (n : ℝ)) + 4) := by ring
  linarith [h1, h2]

/-- **`1 ≤ X/log²X` when `log³X ≤ √X`** (Phase 239): `log²X ≤ log³X ≤ √X ≤ X`. -/
theorem one_le_div_log_sq239 {X : ℕ} (hX : 3 ≤ X)
    (hlog3 : (Real.log (X : ℝ)) ^ 3 ≤ Real.sqrt (X : ℝ)) :
    (1 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_three_le hX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  rw [le_div_iff₀ (by positivity)]
  have h2 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 3 := by
    calc (Real.log (X : ℝ)) ^ 2 = (Real.log (X : ℝ)) ^ 2 * 1 := by ring
      _ ≤ (Real.log (X : ℝ)) ^ 2 * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_left hlog1 (by positivity)
      _ = (Real.log (X : ℝ)) ^ 3 := by ring
  have h3 : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg X), Real.sqrt_nonneg (X : ℝ), hX1]
  linarith [h2, hlog3, h3]

/-- **The endpoint group (Phase 239):**
`Σ_ℓ (3/(2ℓ))·apEndpt239 Cψ X ℓ / log X ≤ (3Cψ + 3CBV/2 + 9 + 3)·X/log²X`. -/
theorem sum_inv_apEndpt_le239 {Cψ CBV : ℝ} (hCψ : 0 ≤ Cψ) (hCBV : 0 ≤ CBV)
    (hBV : BVLevelSum183 CBV primT219) {X : ℕ} (_hX : 2 ≤ X) (hX8 : 8 ≤ X)
    (hLX1 : 1 ≤ Real.log (X : ℝ))
    (hlog3 : (Real.log (X : ℝ)) ^ 3 ≤ Real.sqrt (X : ℝ)) :
    ∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * (apEndpt239 Cψ X ℓ / Real.log (X : ℝ))
      ≤ (3 * Cψ + 3 * CBV / 2 + 9 + 3) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
  have hLXpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hSXnn : (0 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  have heq : ∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * (apEndpt239 Cψ X ℓ / Real.log (X : ℝ))
      = (3 * Cψ / 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 3)
          * (∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹)
        + (3 / (2 * Real.log (X : ℝ))) * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 X ℓ)
        + (9 / 2) * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹)
        + (3 / 2) * Real.sqrt (X : ℝ) * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    have hℓ0 : (ℓ : ℝ) ≠ 0 := by
      have : 0 < ℓ := by have := three_le_of_mem_apLevels183 hℓ; omega
      exact_mod_cast this.ne'
    have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast three_le_of_mem_apLevels183 hℓ
      linarith
    unfold apEndpt239
    field_simp
    ring
  rw [heq]
  have hs1 : ∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹ ≤ 2 := sum_inv_mul_pred_one183
  have hs2 : ∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ ≤ 2 * Real.log (X : ℝ) :=
    sum_inv_apLevels_le183 hX8
  have hs3 : ∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 X ℓ
      ≤ CBV * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have h := hBV X
    rwa [mul_div_assoc] at h
  have hXl3 : (X : ℝ) / (Real.log (X : ℝ)) ^ 3 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 3 := by
      calc (Real.log (X : ℝ)) ^ 2 = (Real.log (X : ℝ)) ^ 2 * 1 := by ring
        _ ≤ (Real.log (X : ℝ)) ^ 2 * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_left hLX1 (by positivity)
        _ = (Real.log (X : ℝ)) ^ 3 := by ring
    nlinarith [show (0 : ℝ) ≤ (X : ℝ) by positivity, h]
  have hsqrtLX : Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hlog3, Real.sqrt_nonneg (X : ℝ), Real.sq_sqrt (Nat.cast_nonneg X)]
  have hfin : (3 * Cψ / 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 3) * 2
        + (3 / (2 * Real.log (X : ℝ))) * (CBV * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
        + (9 / 2) * (2 * Real.log (X : ℝ))
        + (3 / 2) * Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ))
      ≤ (3 * Cψ + 3 * CBV / 2 + 9 + 3) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have h1 : (3 * Cψ / 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 3) * 2
        ≤ 3 * Cψ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hXl3 (by positivity : (0 : ℝ) ≤ 3 * Cψ)
      nlinarith [h]
    have h2 : (3 / (2 * Real.log (X : ℝ))) * (CBV * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
        ≤ 3 * CBV / 2 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      have hinv : 3 / (2 * Real.log (X : ℝ)) ≤ 3 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hLX1]
      calc (3 / (2 * Real.log (X : ℝ))) * (CBV * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
          = ((3 / (2 * Real.log (X : ℝ))) * CBV) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
            ring
        _ ≤ ((3 / 2) * CBV) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv hCBV) hSXnn
        _ = 3 * CBV / 2 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
    have h3 : (9 / 2) * (2 * Real.log (X : ℝ))
        ≤ 9 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      have hLXle : Real.log (X : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        log_le_div_log_sq239 (by omega) hlog3
      nlinarith [hLXle]
    have h4 : (3 / 2) * Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ))
        ≤ 3 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      nlinarith [hsqrtLX]
    linarith [h1, h2, h3, h4]
  calc (3 * Cψ / 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 3)
          * (∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹)
        + (3 / (2 * Real.log (X : ℝ))) * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 X ℓ)
        + (9 / 2) * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹)
        + (3 / 2) * Real.sqrt (X : ℝ) * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹)
      ≤ (3 * Cψ / 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 3) * 2
        + (3 / (2 * Real.log (X : ℝ))) * (CBV * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
        + (9 / 2) * (2 * Real.log (X : ℝ))
        + (3 / 2) * Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ)) := by
        have h1 : (3 * Cψ / 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 3)
            * (∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹)
            ≤ (3 * Cψ / 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 3) * 2 :=
          mul_le_mul_of_nonneg_left hs1 (by positivity)
        have h2 : (3 / (2 * Real.log (X : ℝ))) * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 X ℓ)
            ≤ (3 / (2 * Real.log (X : ℝ))) * (CBV * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hs3 (by positivity)
        have h3 : (9 / 2) * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹) ≤ (9 / 2) * (2 * Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left hs2 (by norm_num)
        have h4 : (3 / 2) * Real.sqrt (X : ℝ) * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹)
            ≤ (3 / 2) * Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left hs2 (by positivity)
        linarith [h1, h2, h3, h4]
    _ ≤ _ := hfin

/-- **The `(ℓ−1)⁻¹(log 2)⁻¹` group (Phase 239):**
`Σ_ℓ (3/(2ℓ))·(ℓ−1)⁻¹(log 2)⁻¹ ≤ 3(log 2)⁻¹·X/log²X`. -/
theorem sum_inv_pred_mul_inv_log_two_le239 {X : ℕ} (hX : 3 ≤ X)
    (hlog3 : (Real.log (X : ℝ)) ^ 3 ≤ Real.sqrt (X : ℝ)) :
    ∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * (((ℓ : ℝ) - 1)⁻¹ * (Real.log 2)⁻¹)
      ≤ 3 * (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
  have hSX1 : (1 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := one_le_div_log_sq239 hX hlog3
  have heq : ∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * (((ℓ : ℝ) - 1)⁻¹ * (Real.log 2)⁻¹)
      = (3 / 2 * (Real.log 2)⁻¹) * ∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    have hℓ0 : (ℓ : ℝ) ≠ 0 := by
      have : 0 < ℓ := by have := three_le_of_mem_apLevels183 hℓ; omega
      exact_mod_cast this.ne'
    have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast three_le_of_mem_apLevels183 hℓ
      linarith
    field_simp
  rw [heq]
  have h := mul_le_mul_of_nonneg_left (sum_inv_mul_pred_one183 (X := X))
    (by positivity : (0 : ℝ) ≤ 3 / 2 * (Real.log 2)⁻¹)
  have hc : 3 / 2 * (Real.log 2)⁻¹ * 2 = 3 * (Real.log 2)⁻¹ := by ring
  have h2 : 3 / 2 * (Real.log 2)⁻¹ * (∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹)
      ≤ 3 * (Real.log 2)⁻¹ := by
    have h1 : 3 / 2 * (Real.log 2)⁻¹ * (∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹)
        ≤ 3 / 2 * (Real.log 2)⁻¹ * 2 := h
    linarith [h1, hc]
  have h3 : 3 * (Real.log 2)⁻¹ ≤ 3 * (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    calc 3 * (Real.log 2)⁻¹ = 3 * (Real.log 2)⁻¹ * 1 := by ring
      _ ≤ 3 * (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hSX1 (by positivity)
  linarith [h2, h3]

/-- **The `4/(ℓ−1)·X/log²X` group (Phase 239):**
`Σ_ℓ (3/(2ℓ))·(4/(ℓ−1))·X/log²X ≤ 12·X/log²X`. -/
theorem sum_inv_pred_mul_abel_div_log_sq_le239 (X : ℕ) :
    ∑ ℓ ∈ apLevels183 X,
        (3 / (2 * (ℓ : ℝ))) * (4 / ((ℓ : ℝ) - 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2)
      ≤ 12 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
  have heq : ∑ ℓ ∈ apLevels183 X,
        (3 / (2 * (ℓ : ℝ))) * (4 / ((ℓ : ℝ) - 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2)
      = (6 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
        * ∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    have hℓ0 : (ℓ : ℝ) ≠ 0 := by
      have : 0 < ℓ := by have := three_le_of_mem_apLevels183 hℓ; omega
      exact_mod_cast this.ne'
    have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast three_le_of_mem_apLevels183 hℓ
      linarith
    field_simp
    ring
  rw [heq]
  have h := mul_le_mul_of_nonneg_left (sum_inv_mul_pred_one183 (X := X))
    (by positivity : (0 : ℝ) ≤ 6 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
  have h2 : 12 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
      = 6 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * 2 := by ring
  rw [h2]
  exact h

/-- **The `4/(ℓ−1)·√X` group (Phase 239):**
`Σ_ℓ (3/(2ℓ))·(4/(ℓ−1))·√X ≤ 12·X/log²X` (after `√X ≤ X/log²X`). -/
theorem sum_inv_pred_mul_abel_sqrt_le239 {X : ℕ} (hX : 3 ≤ X)
    (hlog4 : (Real.log (X : ℝ)) ^ 4 ≤ Real.sqrt (X : ℝ)) :
    ∑ ℓ ∈ apLevels183 X,
        (3 / (2 * (ℓ : ℝ))) * (4 / ((ℓ : ℝ) - 1) * Real.sqrt (X : ℝ))
      ≤ 12 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
  have hsqr_le : Real.sqrt (X : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
    sqrt_le_div_log_sq239 hX hlog4
  have heq : ∑ ℓ ∈ apLevels183 X,
        (3 / (2 * (ℓ : ℝ))) * (4 / ((ℓ : ℝ) - 1) * Real.sqrt (X : ℝ))
      = (6 * Real.sqrt (X : ℝ))
        * ∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    have hℓ0 : (ℓ : ℝ) ≠ 0 := by
      have : 0 < ℓ := by have := three_le_of_mem_apLevels183 hℓ; omega
      exact_mod_cast this.ne'
    have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast three_le_of_mem_apLevels183 hℓ
      linarith
    field_simp
    ring
  rw [heq]
  have h := mul_le_mul_of_nonneg_left (sum_inv_mul_pred_one183 (X := X))
    (by positivity : (0 : ℝ) ≤ 6 * Real.sqrt (X : ℝ))
  have h2 : 12 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
      = 6 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * 2 := by ring
  have h3 : 6 * Real.sqrt (X : ℝ) * 2 ≤ 12 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have h4 : Real.sqrt (X : ℝ) * 2 ≤ ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * 2 :=
      mul_le_mul_of_nonneg_right hsqr_le (by norm_num)
    nlinarith [h4]
  linarith [h, h3]

/-- **The `4+ω` group (Phase 239):** `Σ_ℓ (3/(2ℓ))·(4+w) ≤ 3(4+w)·X/log²X` for
`w ≥ 0`, since `Σ 1/ℓ ≤ 2 log X ≤ 2 X/log²X`. -/
theorem sum_inv_mul_four_add_le239 (w : ℝ) (_hw : 0 ≤ w) {X : ℕ} (hX8 : 8 ≤ X)
    (hlog3 : (Real.log (X : ℝ)) ^ 3 ≤ Real.sqrt (X : ℝ)) :
    ∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * (4 + w)
      ≤ 3 * (4 + w) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
  have hX3 : 3 ≤ X := by omega
  have hLXle : Real.log (X : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
    log_le_div_log_sq239 hX3 hlog3
  have heq : ∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * (4 + w)
      = (3 / 2 * (4 + w)) * ∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ℓ _
    ring
  rw [heq]
  have h := mul_le_mul_of_nonneg_left (sum_inv_apLevels_le183 hX8)
    (by positivity : (0 : ℝ) ≤ 3 / 2 * (4 + w))
  refine h.trans ?_
  have h2 : 3 / 2 * (4 + w) * (2 * Real.log (X : ℝ)) = 3 * (4 + w) * Real.log (X : ℝ) := by
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_left hLXle (by positivity)

/-! ## 12. The BV grid bound: level sum at `n` against levels at `X` -/

/-- **`log x ≤ √x` (Phase 239):** with `s = √x`, `log x = 2 log s ≤ 2(s−1) ≤ s`
when `s ≤ 2`; otherwise `log x = 4 log x^{1/4} ≤ 4(x^{1/4}−1) ≤ √x`. -/
theorem log_le_sqrt239 {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hs : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]
    ring
  by_cases h2 : Real.sqrt x ≤ 2
  · have h := Real.log_le_sub_one_of_pos hs
    linarith
  · have h2' : (2 : ℝ) < Real.sqrt x := lt_of_not_ge h2
    have hss : (0 : ℝ) < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs
    have hlog4 : Real.log x = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by
      have h2' : Real.log (Real.sqrt x) = 2 * Real.log (Real.sqrt (Real.sqrt x)) := by
        have := Real.log_sqrt hs.le
        linarith
      rw [hlog, h2']
      ring
    have h := Real.log_le_sub_one_of_pos hss
    have hv : Real.sqrt (Real.sqrt x) ^ 2 = Real.sqrt x := Real.sq_sqrt hs.le
    have hsq : (0 : ℝ) ≤ (Real.sqrt (Real.sqrt x) - 2) ^ 2 := sq_nonneg _
    linarith

/-- **`√n·log n ≤ n` (Phase 239):** from `log n ≤ √n`. -/
theorem sqrt_mul_log_le_self239 (n : ℕ) :
    Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h
    have hlog := log_le_sqrt239 hpos
    have hsq := Real.sq_sqrt hpos.le
    nlinarith [Real.sqrt_nonneg (n : ℝ)]

/-- **Trivial θ-deviation (Phase 239):** `|θ(n;q,a) − n/φ(q)| ≤ 14n` for `q ≥ 1`:
the ψ trivial bound `13n` plus the prime-power correction `√n log n ≤ n`. -/
theorem thetaAP_dev_trivial_le239 {q : ℕ} (hq : 1 ≤ q) (a n : ℕ) :
    |thetaAP n q a - (n : ℝ) / (q.totient : ℝ)| ≤ 14 * (n : ℝ) := by
  have hψ := abs_psiAP_sub_div_le_trivial219 hq a n
  have hθ := thetaAP_dev_le_of_psiAP_dev219 (n := n) (q := q) (a := a) hψ
  have hsqrt := sqrt_mul_log_le_self239 n
  linarith

/-- **The per-grid-point majorant is valid (Phase 239):** under the per-point
ψ-rate bound `hdev` at every `n ≥ X₀`, for prime `ℓ ≥ 3` and `2 ≤ n ≤ X`,
`|θ(n;2ℓ,1) − n/(ℓ−1)| ≤ apDevE239 Cψ X₀ n ℓ`; the trivial `14n ≤ 14X₀` bound
covers `n < X₀`. -/
theorem apDevE239_spec {Cψ : ℝ} (hCψ : 0 ≤ Cψ) {X₀ : ℕ}
    (hdev : ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ∀ n ≥ X₀,
      |thetaAP n (2 * ℓ) 1 - (n : ℝ) / ((2 * ℓ).totient : ℝ)| ≤
        Cψ * (n : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (n : ℝ)) ^ 2)
          + primT219 n ℓ + 3 * Real.log (n : ℝ) + Real.sqrt (n : ℝ) * Real.log (n : ℝ))
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) {X n : ℕ} (hn : n ∈ Finset.Icc 2 X) :
    |thetaAP n (2 * ℓ) 1 - (n : ℝ) / ((2 * ℓ).totient : ℝ)| ≤ apDevE239 Cψ X₀ n ℓ := by
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
  have hφ : ((2 * ℓ).totient : ℝ) = (ℓ : ℝ) - 1 := by
    rw [totient_two_mul_prime172 hℓ hℓ3, Nat.cast_sub hℓ.one_le]
    norm_num
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hlogn : (0 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  by_cases hnX₀ : n < X₀
  · -- trivial region: `|θ − n/φ| ≤ 14n ≤ 14X₀`
    have htriv := thetaAP_dev_trivial_le239 (q := 2 * ℓ) (by omega) 1 n
    have hn14 : 14 * (n : ℝ) ≤ 14 * (X₀ : ℝ) := by
      have : (n : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast hnX₀.le
      linarith
    have h1 : (0 : ℝ) ≤ Cψ * (n : ℝ) / (((ℓ : ℝ) - 1) * (Real.log (n : ℝ)) ^ 2) :=
      div_nonneg (mul_nonneg hCψ (Nat.cast_nonneg n)) (by positivity)
    have h2 : (0 : ℝ) ≤ primT219 n ℓ := primT219_nonneg_of_three_le hℓ3 n
    have h3 : (0 : ℝ) ≤ 3 * Real.log (n : ℝ) := by linarith
    have h4 : (0 : ℝ) ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) hlogn
    unfold apDevE239
    linarith
  · push_neg at hnX₀
    have h := hdev ℓ hℓ hℓ3 n hnX₀
    rw [hφ] at h ⊢
    unfold apDevE239
    linarith [show (0 : ℝ) ≤ 14 * (X₀ : ℝ) by positivity]

/-- **Grid majorant for the BV level sum (Phase 239):** the per-grid-point bound
valid for *every* `n ≤ X`: the BV/level-set bound
`CBV·n/log²n + 12n(½log(X/n)+4)` on the levels of `n`, plus a crude
`24·Xlog·log X` absorbing every `n < Xlog` (where `BVLevelSum183 n` is not
informative because the level set of `n` is too small). -/
noncomputable def bvGrid239 (CBV : ℝ) (Xlog n X : ℕ) : ℝ :=
  CBV * (n : ℝ) / (Real.log (n : ℝ)) ^ 2
    + 12 * (n : ℝ) * ((1 / 2) * Real.log ((X : ℝ) / (n : ℝ)) + 4)
    + if n < Xlog then 24 * (Xlog : ℝ) * Real.log (X : ℝ) else 0

/-- **The BV level sum at the grid point `n`, against the levels at `X`
(Phase 239):** for `n ≤ X`, `X ≥ 8` and a threshold `Xlog` beyond which
`log³ ≤ √·/20`, `Σ_{ℓ ∈ apLevels183 X} ℓ⁻¹·primT219 n ℓ ≤ bvGrid239 CBV Xlog n X`.

For `Xlog ≤ n` one has `1 ≤ levelCut172 n` (from `log³n ≤ √n/20` via
`Nat.le_floor`) and `sum_inv_apLevels_mul_primT_le239` applies; for `n < Xlog`
the crude `primT219 n ℓ ≤ 12n` and `Σ 1/ℓ ≤ 2 log X` give the constant term. -/
theorem sum_inv_apLevels_mul_primT_le_grid239 {CBV : ℝ} (hBV : BVLevelSum183 CBV primT219)
    {Xlog : ℕ} (hXlog3 : 3 ≤ Xlog)
    (hXlog : ∀ m ≥ Xlog, (Real.log (m : ℝ)) ^ 3 ≤ (1 / 20) * Real.sqrt (m : ℝ))
    {n X : ℕ} (hnX : n ≤ X) (hX8 : 8 ≤ X) :
    ∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 n ℓ ≤ bvGrid239 CBV Xlog n X := by
  have hCBV : 0 ≤ CBV := bvLevelSum183_const_nonneg hBV
  have hXL : (0 : ℝ) ≤ Real.log (X : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ X)
  by_cases hn : n < Xlog
  · -- small `n`: crude bound and the constant `24·Xlog·log X`
    have hle : ∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 n ℓ
        ≤ ∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * (12 * (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro ℓ hℓ
      exact mul_le_mul_of_nonneg_left
        (primT219_le_twelve_mul239 (prime_of_mem_apLevels183 hℓ) n) (by positivity)
    have hsum : ∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * (12 * (n : ℝ))
        = 12 * (n : ℝ) * ∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ℓ _
      ring
    have hlog := sum_inv_apLevels_le183 (X := X) hX8
    have hnR : (n : ℝ) ≤ (Xlog : ℝ) := by exact_mod_cast hn.le
    have hbound : 12 * (n : ℝ) * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹)
        ≤ 24 * (Xlog : ℝ) * Real.log (X : ℝ) := by
      have h1 : 12 * (n : ℝ) * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹)
          ≤ 12 * (n : ℝ) * (2 * Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have h2 : 12 * (n : ℝ) * (2 * Real.log (X : ℝ))
          ≤ 24 * (Xlog : ℝ) * Real.log (X : ℝ) := by
        have h3 : 12 * (n : ℝ) * 2 ≤ 24 * (Xlog : ℝ) := by linarith
        nlinarith [mul_le_mul_of_nonneg_right h3 hXL]
      linarith
    have hgrid : bvGrid239 CBV Xlog n X
        = CBV * (n : ℝ) / (Real.log (n : ℝ)) ^ 2
          + 12 * (n : ℝ) * ((1 / 2) * Real.log ((X : ℝ) / (n : ℝ)) + 4)
          + 24 * (Xlog : ℝ) * Real.log (X : ℝ) := by
      unfold bvGrid239
      rw [if_pos hn]
    rw [hgrid]
    have h1 : (0 : ℝ) ≤ CBV * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
      div_nonneg (mul_nonneg hCBV (Nat.cast_nonneg n)) (by positivity)
    have h2 : (0 : ℝ) ≤ 12 * (n : ℝ) * ((1 / 2) * Real.log ((X : ℝ) / (n : ℝ)) + 4) := by
      have hlogX : (0 : ℝ) ≤ Real.log ((X : ℝ) / (n : ℝ)) := by
        rcases Nat.eq_zero_or_pos n with h | h
        · simp [h]
        · have h1' : (1 : ℝ) ≤ (X : ℝ) / (n : ℝ) := by
            rw [one_le_div (by exact_mod_cast h)]
            exact_mod_cast hnX
          exact Real.log_nonneg h1'
      have h3 : (0 : ℝ) ≤ (1 / 2) * Real.log ((X : ℝ) / (n : ℝ)) + 4 := by linarith
      exact mul_nonneg (by positivity) h3
    linarith [hle, hsum, hbound]
  · -- large `n`: the level set of `n` is nonempty, apply BV at `n`
    push_neg at hn
    have hn3 : 3 ≤ n := le_trans hXlog3 hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    have hlognpos : (0 : ℝ) < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog3n : (Real.log (n : ℝ)) ^ 3 ≤ (1 / 20) * Real.sqrt (n : ℝ) := hXlog n hn
    have hM : 1 ≤ levelCut172 n := by
      have h20 : (20 : ℝ) ≤ Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        linarith [hlog3n]
      have hfloor : 20 ≤ levelCut172 n := Nat.le_floor h20
      omega
    have h := sum_inv_apLevels_mul_primT_le239 hBV hn3 hM hnX
    have hgrid : bvGrid239 CBV Xlog n X
        = CBV * (n : ℝ) / (Real.log (n : ℝ)) ^ 2
          + 12 * (n : ℝ) * ((1 / 2) * Real.log ((X : ℝ) / (n : ℝ)) + 4) := by
      unfold bvGrid239
      rw [if_neg (by omega : ¬ n < Xlog), add_zero]
    rw [hgrid]
    exact h

/-! ## 13. The per-grid-point majorant summed against `1/ℓ` -/

/-- **Per-grid-point majorant sum (Phase 239):** for `2 ≤ n ≤ X`, `X ≥ 8`,
the `(3/(2ℓ))`-weighted sum of `apDevE239` over the levels of `X` is at most
`3Cψ·n/log²n + (3/2)·bvGrid + (9/2·log n + 3/2·√n·log n + 21X₀)·2log X`,
using `Σ 1/(ℓ(ℓ−1)) ≤ 2`, the grid bound and `Σ 1/ℓ ≤ 2 log X`. -/
theorem sum_inv_mul_apDevE_le239 {Cψ CBV : ℝ} (hCψ : 0 ≤ Cψ)
    (hBV : BVLevelSum183 CBV primT219)
    {Xlog X₀ n X : ℕ} (hXlog3 : 3 ≤ Xlog)
    (hXlog : ∀ m ≥ Xlog, (Real.log (m : ℝ)) ^ 3 ≤ (1 / 20) * Real.sqrt (m : ℝ))
    (hn : 2 ≤ n) (hnX : n ≤ X) (hX8 : 8 ≤ X) :
    ∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * apDevE239 Cψ X₀ n ℓ
      ≤ 3 * Cψ * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)
        + (3 / 2) * bvGrid239 CBV Xlog n X
        + (9 / 2 * Real.log (n : ℝ) + 3 / 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)
            + 21 * (X₀ : ℝ)) * (2 * Real.log (X : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlognpos : (0 : ℝ) < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hXLnn : (0 : ℝ) ≤ Real.log (X : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ X)
  have heq : ∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * apDevE239 Cψ X₀ n ℓ
      = (3 * Cψ / 2) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)
          * (∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹)
        + (3 / 2) * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 n ℓ)
        + (9 / 2 * Real.log (n : ℝ) + 3 / 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)
            + 21 * (X₀ : ℝ)) * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    have hℓ0 : (ℓ : ℝ) ≠ 0 := by
      have : 0 < ℓ := by have := three_le_of_mem_apLevels183 hℓ; omega
      exact_mod_cast this.ne'
    have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast three_le_of_mem_apLevels183 hℓ
      linarith
    have hlogn0 : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlognpos
    unfold apDevE239
    field_simp
    ring
  rw [heq]
  have hS1 := sum_inv_mul_pred_one183 (X := X)
  have hS2 := sum_inv_apLevels_mul_primT_le_grid239 hBV hXlog3 hXlog hnX hX8
  have hS3 := sum_inv_apLevels_le183 (X := X) hX8
  have h1 : (3 * Cψ / 2) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)
        * (∑ ℓ ∈ apLevels183 X, ((ℓ : ℝ) * ((ℓ : ℝ) - 1))⁻¹)
      ≤ 3 * Cψ * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
    have h0 : (0 : ℝ) ≤ 3 * Cψ / 2 * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
      have : (0 : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
        div_nonneg (Nat.cast_nonneg n) (by positivity)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hS1 h0]
  have h2 : (3 / 2) * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ * primT219 n ℓ)
      ≤ (3 / 2) * bvGrid239 CBV Xlog n X := by linarith
  have h3 : (9 / 2 * Real.log (n : ℝ) + 3 / 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)
        + 21 * (X₀ : ℝ)) * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹)
      ≤ (9 / 2 * Real.log (n : ℝ) + 3 / 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)
        + 21 * (X₀ : ℝ)) * (2 * Real.log (X : ℝ)) := by
    apply mul_le_mul_of_nonneg_left hS3
    positivity
  linarith [h1, h2, h3]

/-! ## 14. The Abel-mass weighted pieces of the grid majorant -/

/-- **`Σ A(n)·bvGrid(n) = O(X/log²X)` (Phase 239):** expanding `bvGrid`, each
piece is an existing Abel-mass bound: `Σ A·n/log²n` (`hXA`), `Σ A·n·log(X/n)`,
`Σ A·n` and `Σ A`; the crude branch is `≤ 24·Xlog·log X·Σ A`. -/
theorem sum_abelA239_mul_bvGrid_le239 {CBV : ℝ} (hCBV : 0 ≤ CBV) {Xlog : ℕ} :
    ∃ K : ℝ, 0 < K ∧ ∃ X₀' : ℕ, ∀ X ≥ X₀',
      ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i) * bvGrid239 CBV Xlog (2 + i) X
        ≤ K * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
  obtain ⟨XA, hXA⟩ := sum_range_abelA239_mul_div_log_sq_le239
  obtain ⟨CL, hCL, XL, hXL⟩ := sum_range_abelA239_mul_log_div239
  obtain ⟨XM, hXM⟩ := exists_log_bounds239
  refine ⟨CBV * (Real.log 2)⁻¹ + 6 * CL + 384 + 24 * (Xlog : ℝ) * (Real.log 2)⁻¹ + 1,
    by positivity, max (max XA XL) (max XM 16), fun X hX => ?_⟩
  have hXA' : XA ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXL' : XL ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXM' : XM ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX16 : 16 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX2 : 2 ≤ X := by omega
  have hX3 : 3 ≤ X := by omega
  obtain ⟨hlog1, hlog3half, hlog7half⟩ := hXM X hXM'
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hlog3 : (Real.log (X : ℝ)) ^ 3 ≤ Real.sqrt (X : ℝ) := by
    linarith [Real.sqrt_nonneg (X : ℝ)]
  have hlog7 : (Real.log (X : ℝ)) ^ 7 ≤ Real.sqrt (X : ℝ) := by
    linarith [Real.sqrt_nonneg (X : ℝ)]
  have hlog4 : (Real.log (X : ℝ)) ^ 4 ≤ Real.sqrt (X : ℝ) := by
    calc (Real.log (X : ℝ)) ^ 4 ≤ (Real.log (X : ℝ)) ^ 7 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ Real.sqrt (X : ℝ) := hlog7
  have hP : (0 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hlogP : Real.log (X : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
    log_le_div_log_sq239 hX3 hlog3
  have hsqrtP : Real.sqrt (X : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
    sqrt_le_div_log_sq239 hX3 hlog4
  -- per-term majorant
  have hbv : ∀ i ∈ Finset.range (X - 2),
      abelA239 (2 + i) * bvGrid239 CBV Xlog (2 + i) X
      ≤ abelA239 (2 + i) * (CBV * ((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2)
        + 6 * (((2 + i : ℕ) : ℝ) * abelA239 (2 + i)
            * Real.log ((X : ℝ) / ((2 + i : ℕ) : ℝ)))
        + 48 * (((2 + i : ℕ) : ℝ) * abelA239 (2 + i))
        + 24 * (Xlog : ℝ) * Real.log (X : ℝ) * abelA239 (2 + i) := by
    intro i hi
    have hnX : 2 + i ≤ X := by
      have := Finset.mem_range.mp hi
      omega
    have hA := abelA239_nonneg (2 + i)
    have hnpos : (0 : ℝ) < ((2 + i : ℕ) : ℝ) := by positivity
    have hlogXn : (0 : ℝ) ≤ Real.log ((X : ℝ) / ((2 + i : ℕ) : ℝ)) := by
      apply Real.log_nonneg
      rw [one_le_div hnpos]
      exact_mod_cast hnX
    have hif : (if 2 + i < Xlog then 24 * (Xlog : ℝ) * Real.log (X : ℝ) else 0)
        ≤ 24 * (Xlog : ℝ) * Real.log (X : ℝ) := by
      split_ifs with h
      · exact le_rfl
      · have h0 : (0 : ℝ) ≤ (Xlog : ℝ) := Nat.cast_nonneg Xlog
        have h1 : (0 : ℝ) ≤ Real.log (X : ℝ) := hlogpos.le
        positivity
    have hmul : abelA239 (2 + i) *
          (if 2 + i < Xlog then 24 * (Xlog : ℝ) * Real.log (X : ℝ) else 0)
        ≤ abelA239 (2 + i) * (24 * (Xlog : ℝ) * Real.log (X : ℝ)) :=
      mul_le_mul_of_nonneg_left hif hA
    have h12 : 12 * ((2 + i : ℕ) : ℝ) *
          ((1 / 2) * Real.log ((X : ℝ) / ((2 + i : ℕ) : ℝ)) + 4)
        = 6 * (((2 + i : ℕ) : ℝ) * Real.log ((X : ℝ) / ((2 + i : ℕ) : ℝ)))
          + 48 * ((2 + i : ℕ) : ℝ) := by ring
    unfold bvGrid239
    rw [h12]
    have h1 : abelA239 (2 + i) *
          (CBV * ((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2
            + (6 * (((2 + i : ℕ) : ℝ) * Real.log ((X : ℝ) / ((2 + i : ℕ) : ℝ)))
              + 48 * ((2 + i : ℕ) : ℝ))
            + (if 2 + i < Xlog then 24 * (Xlog : ℝ) * Real.log (X : ℝ) else 0))
        = abelA239 (2 + i) * (CBV * ((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2)
          + (6 * (((2 + i : ℕ) : ℝ) * abelA239 (2 + i)
              * Real.log ((X : ℝ) / ((2 + i : ℕ) : ℝ)))
            + 48 * (((2 + i : ℕ) : ℝ) * abelA239 (2 + i)))
          + abelA239 (2 + i) *
            (if 2 + i < Xlog then 24 * (Xlog : ℝ) * Real.log (X : ℝ) else 0) := by ring
    rw [h1]
    linarith [hmul]
  have hsum := Finset.sum_le_sum hbv
  have hs1 : (∑ i ∈ Finset.range (X - 2),
        abelA239 (2 + i) * (CBV * ((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2))
      = CBV * (∑ i ∈ Finset.range (X - 2),
          abelA239 (2 + i) * (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hs2 : (∑ i ∈ Finset.range (X - 2),
        6 * (((2 + i : ℕ) : ℝ) * abelA239 (2 + i)
          * Real.log ((X : ℝ) / ((2 + i : ℕ) : ℝ))))
      = 6 * (∑ i ∈ Finset.range (X - 2),
          ((2 + i : ℕ) : ℝ) * abelA239 (2 + i)
            * Real.log ((X : ℝ) / ((2 + i : ℕ) : ℝ))) := by
    rw [Finset.mul_sum]
  have hs3 : (∑ i ∈ Finset.range (X - 2), 48 * (((2 + i : ℕ) : ℝ) * abelA239 (2 + i)))
      = 48 * (∑ i ∈ Finset.range (X - 2), ((2 + i : ℕ) : ℝ) * abelA239 (2 + i)) := by
    rw [Finset.mul_sum]
  have hs4 : (∑ i ∈ Finset.range (X - 2),
        24 * (Xlog : ℝ) * Real.log (X : ℝ) * abelA239 (2 + i))
      = 24 * (Xlog : ℝ) * Real.log (X : ℝ) *
          (∑ i ∈ Finset.range (X - 2), abelA239 (2 + i)) := by
    rw [Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hs1, hs2, hs3, hs4] at hsum
  have hT1 : CBV * (∑ i ∈ Finset.range (X - 2),
        abelA239 (2 + i) * (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2))
      ≤ CBV * ((Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)) :=
    mul_le_mul_of_nonneg_left (hXA X hXA') hCBV
  have hT2 : 6 * (∑ i ∈ Finset.range (X - 2),
        ((2 + i : ℕ) : ℝ) * abelA239 (2 + i)
          * Real.log ((X : ℝ) / ((2 + i : ℕ) : ℝ)))
      ≤ 6 * (CL * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)) := by
    have h := mul_le_mul_of_nonneg_left (hXL X hXL') (by norm_num : (0 : ℝ) ≤ 6)
    have hrw : CL * ↑X / Real.log ↑X ^ 2 = CL * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
    rwa [hrw] at h
  have hT3 : 48 * (∑ i ∈ Finset.range (X - 2), ((2 + i : ℕ) : ℝ) * abelA239 (2 + i))
      ≤ 48 * (4 * ↑X / Real.log ↑X ^ 2 + 4 * Real.sqrt ↑X) :=
    mul_le_mul_of_nonneg_left (sum_range_mul_abelA239 X hX2) (by norm_num)
  have hT3' : 48 * (4 * ↑X / Real.log ↑X ^ 2 + 4 * Real.sqrt ↑X)
      ≤ 48 * (4 * (↑X / Real.log ↑X ^ 2) + 4 * (↑X / Real.log ↑X ^ 2)) := by
    have h4 : 4 * Real.sqrt ↑X ≤ 4 * (↑X / Real.log ↑X ^ 2) :=
      mul_le_mul_of_nonneg_left hsqrtP (by norm_num : (0 : ℝ) ≤ 4)
    have hrw : 4 * ↑X / Real.log ↑X ^ 2 = 4 * (↑X / Real.log ↑X ^ 2) := by ring
    rw [hrw]
    have h5 : 4 * (↑X / Real.log ↑X ^ 2) + 4 * Real.sqrt ↑X
        ≤ 4 * (↑X / Real.log ↑X ^ 2) + 4 * (↑X / Real.log ↑X ^ 2) := by linarith
    exact mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 48)
  have hmass : ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i) ≤ (Real.log 2)⁻¹ := by
    rw [sum_range_abelA239 X hX2]
    exact integral_abelW239_le hX2
  have hT4 : 24 * (Xlog : ℝ) * Real.log (X : ℝ) *
        (∑ i ∈ Finset.range (X - 2), abelA239 (2 + i))
      ≤ 24 * (Xlog : ℝ) * Real.log (X : ℝ) * (Real.log 2)⁻¹ := by
    apply mul_le_mul_of_nonneg_left hmass
    have h0 : (0 : ℝ) ≤ (Xlog : ℝ) := Nat.cast_nonneg Xlog
    have h1 : (0 : ℝ) ≤ Real.log (X : ℝ) := hlogpos.le
    positivity
  have hT4' : 24 * (Xlog : ℝ) * Real.log (X : ℝ) * (Real.log 2)⁻¹
      ≤ 24 * (Xlog : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * (Real.log 2)⁻¹ := by
    have h0 : (0 : ℝ) ≤ 24 * (Xlog : ℝ) * (Real.log 2)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_left hlogP h0
    nlinarith [this]
  have hK : CBV * ((Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
        + 6 * (CL * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
        + 48 * (4 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
          + 4 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
        + 24 * (Xlog : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * (Real.log 2)⁻¹
      ≤ (CBV * (Real.log 2)⁻¹ + 6 * CL + 384 + 24 * (Xlog : ℝ) * (Real.log 2)⁻¹ + 1)
        * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have heq : (CBV * (Real.log 2)⁻¹ + 6 * CL + 384 + 24 * (Xlog : ℝ) * (Real.log 2)⁻¹ + 1)
          * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
        = CBV * ((Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
          + 6 * (CL * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
          + 48 * (4 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
            + 4 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
          + 24 * (Xlog : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * (Real.log 2)⁻¹
          + 1 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
    rw [heq]
    linarith [hP]
  have hchain : (∑ i ∈ Finset.range (X - 2), abelA239 (2 + i) * bvGrid239 CBV Xlog (2 + i) X)
      ≤ CBV * ((Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
        + 6 * (CL * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
        + 48 * (4 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
          + 4 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
        + 24 * (Xlog : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * (Real.log 2)⁻¹ :=
    hsum.trans (add_le_add (add_le_add (add_le_add hT1 hT2) (hT3.trans hT3'))
      (hT4.trans hT4'))
  exact hchain.trans hK

/-! ## 15. The `log`/`√·log` Abel-mass group and the summed grid majorant -/

/-- **The scaled `log`/`√·log` Abel-mass group (Phase 239):**
`2 log X · Σ A(n)·(9/2·log n + 3/2·√n·log n) ≤ 12·(log 2)⁻¹·X/log²X` for
`X ≥ 16` with `log⁴X ≤ √X`. Combines `Σ A·log n ≤ log X/log 2` and
`Σ A·√n log n ≤ √X·log X/log 2`, then absorbs `log²X ≤ X/log²X` and
`√X·log²X ≤ X/log²X` (each equivalent to a power of `log X` against `√X`). -/
theorem sum_abelA239_mul_log_sqrt_le239 {X : ℕ} (hX : 16 ≤ X)
    (hlog4 : (Real.log (X : ℝ)) ^ 4 ≤ Real.sqrt (X : ℝ)) :
    2 * Real.log (X : ℝ) * (∑ i ∈ Finset.range (X - 2),
        abelA239 (2 + i)
          * (9 / 2 * Real.log ((2 + i : ℕ) : ℝ)
            + 3 / 2 * Real.sqrt ((2 + i : ℕ) : ℝ) * Real.log ((2 + i : ℕ) : ℝ)))
      ≤ 12 * (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
  have hX2 : 2 ≤ X := by omega
  have hX3 : 3 ≤ X := by omega
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlog3 : (Real.log (X : ℝ)) ^ 3 ≤ Real.sqrt (X : ℝ) := by
    have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_three_le hX3
    have hmono : (Real.log (X : ℝ)) ^ 3 ≤ (Real.log (X : ℝ)) ^ 4 := by
      calc (Real.log (X : ℝ)) ^ 3 = (Real.log (X : ℝ)) ^ 3 * 1 := by ring
        _ ≤ (Real.log (X : ℝ)) ^ 3 * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_left hlog1 (by positivity)
        _ = (Real.log (X : ℝ)) ^ 4 := by ring
    exact hmono.trans hlog4
  -- `log²X ≤ X/log²X` and `√X·log²X ≤ X/log²X`
  have hlog_sq_le : (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    have hsqrtX : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg X), Real.sqrt_nonneg (X : ℝ), hX1]
    nlinarith [hlog4, hsqrtX]
  have hsqrt_log_sq_le : Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2
      ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hlog4 (Real.sqrt_nonneg (X : ℝ))
    have hsq := Real.sq_sqrt (Nat.cast_nonneg X)
    nlinarith [hmul, hsq]
  have h1 := sum_range_abelA239_mul_log239 X hX2
  have h2 := sum_range_abelA239_mul_sqrt_log239 X hX2
  have hL : ∑ i ∈ Finset.range (X - 2),
        abelA239 (2 + i)
          * (9 / 2 * Real.log ((2 + i : ℕ) : ℝ)
            + 3 / 2 * Real.sqrt ((2 + i : ℕ) : ℝ) * Real.log ((2 + i : ℕ) : ℝ))
      = 9 / 2 * (∑ i ∈ Finset.range (X - 2),
          Real.log ((2 + i : ℕ) : ℝ) * abelA239 (2 + i))
        + 3 / 2 * (∑ i ∈ Finset.range (X - 2),
            Real.sqrt ((2 + i : ℕ) : ℝ) * Real.log ((2 + i : ℕ) : ℝ) * abelA239 (2 + i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hL]
  have hmain : 9 / 2 * (∑ i ∈ Finset.range (X - 2),
        Real.log ((2 + i : ℕ) : ℝ) * abelA239 (2 + i))
      + 3 / 2 * (∑ i ∈ Finset.range (X - 2),
          Real.sqrt ((2 + i : ℕ) : ℝ) * Real.log ((2 + i : ℕ) : ℝ) * abelA239 (2 + i))
      ≤ 9 / 2 * (Real.log (X : ℝ) * (Real.log 2)⁻¹)
        + 3 / 2 * (Real.sqrt (X : ℝ) * (Real.log (X : ℝ) * (Real.log 2)⁻¹)) :=
    add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
      (mul_le_mul_of_nonneg_left h2 (by norm_num))
  have h2log : (0 : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith
  refine (mul_le_mul_of_nonneg_left hmain h2log).trans ?_
  have heq : 2 * Real.log (X : ℝ) * (9 / 2 * (Real.log (X : ℝ) * (Real.log 2)⁻¹)
        + 3 / 2 * (Real.sqrt (X : ℝ) * (Real.log (X : ℝ) * (Real.log 2)⁻¹)))
      = 9 * (Real.log 2)⁻¹ * (Real.log (X : ℝ)) ^ 2
        + 3 * (Real.log 2)⁻¹ * (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) := by ring
  rw [heq]
  have h9 : 9 * (Real.log 2)⁻¹ * (Real.log (X : ℝ)) ^ 2
      ≤ 9 * (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)
  have h3 : 3 * (Real.log 2)⁻¹ * (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2)
      ≤ 3 * (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_left hsqrt_log_sq_le (by positivity)
  linarith [h9, h3]

/-- **The summed Abel grid majorant against `1/ℓ` (Phase 239):**
`Σ_ℓ (3/(2ℓ))·abelE239 Cψ X₀ X ℓ = O(X/log²X)`. After swapping the two sums
(`Finset.sum_comm`), each grid point `n = 2+i` contributes
`sum_inv_mul_apDevE_le239`; the four groups are then bounded by
`sum_range_abelA239_mul_div_log_sq_le239`, `sum_abelA239_mul_bvGrid_le239`,
`sum_abelA239_mul_log_sqrt_le239` and the mass bound `Σ A ≤ 1/log 2`. -/
theorem sum_abelE_le239 {Cψ CBV : ℝ} (hCψ : 0 ≤ Cψ) (hBV : BVLevelSum183 CBV primT219)
    {Xlog X₀ : ℕ} (hXlog3 : 3 ≤ Xlog)
    (hXlog : ∀ m ≥ Xlog, (Real.log (m : ℝ)) ^ 3 ≤ (1 / 20) * Real.sqrt (m : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∃ X₁ : ℕ, ∀ X ≥ X₁,
      ∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * abelE239 Cψ X₀ X ℓ
        ≤ K * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
  have hCBV : 0 ≤ CBV := bvLevelSum183_const_nonneg hBV
  obtain ⟨XA, hXA⟩ := sum_range_abelA239_mul_div_log_sq_le239
  obtain ⟨KB, hKB, XB, hXB⟩ := sum_abelA239_mul_bvGrid_le239 (Xlog := Xlog) hCBV
  obtain ⟨XM, hXM⟩ := exists_log_bounds239
  refine ⟨3 * Cψ * (Real.log 2)⁻¹ + 3 / 2 * KB + 12 * (Real.log 2)⁻¹
      + 42 * (X₀ : ℝ) * (Real.log 2)⁻¹ + 1, by positivity,
    max (max XA XB) (max XM 16), fun X hX => ?_⟩
  have hXA' : XA ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXB' : XB ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXM' : XM ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX16 : 16 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX8 : 8 ≤ X := by omega
  have hX2 : 2 ≤ X := by omega
  have hX3 : 3 ≤ X := by omega
  obtain ⟨hlog1, hlog3half, hlog7half⟩ := hXM X hXM'
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hlog3 : (Real.log (X : ℝ)) ^ 3 ≤ Real.sqrt (X : ℝ) := by
    linarith [Real.sqrt_nonneg (X : ℝ)]
  have hlog7 : (Real.log (X : ℝ)) ^ 7 ≤ Real.sqrt (X : ℝ) := by
    linarith [Real.sqrt_nonneg (X : ℝ)]
  have hlog4 : (Real.log (X : ℝ)) ^ 4 ≤ Real.sqrt (X : ℝ) := by
    calc (Real.log (X : ℝ)) ^ 4 ≤ (Real.log (X : ℝ)) ^ 7 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ Real.sqrt (X : ℝ) := hlog7
  have hP : (0 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hmass : ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i) ≤ (Real.log 2)⁻¹ := by
    rw [sum_range_abelA239 X hX2]
    exact integral_abelW239_le hX2
  -- swap the two sums: `ℓ` outer becomes `i` outer
  have hswap : ∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * abelE239 Cψ X₀ X ℓ
      = ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i) *
          ∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * apDevE239 Cψ X₀ (2 + i) ℓ := by
    unfold abelE239
    calc ∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * ∑ i ∈ Finset.range (X - 2),
            abelA239 (2 + i) * apDevE239 Cψ X₀ (2 + i) ℓ
        = ∑ ℓ ∈ apLevels183 X, ∑ i ∈ Finset.range (X - 2),
            (3 / (2 * (ℓ : ℝ))) * (abelA239 (2 + i) * apDevE239 Cψ X₀ (2 + i) ℓ) := by
          apply Finset.sum_congr rfl
          intro ℓ _
          rw [Finset.mul_sum]
      _ = ∑ i ∈ Finset.range (X - 2), ∑ ℓ ∈ apLevels183 X,
            (3 / (2 * (ℓ : ℝ))) * (abelA239 (2 + i) * apDevE239 Cψ X₀ (2 + i) ℓ) :=
          Finset.sum_comm
      _ = ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i) *
            ∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * apDevE239 Cψ X₀ (2 + i) ℓ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ℓ _
          ring
  rw [hswap]
  -- per-grid-point bound
  have hstep : ∀ i ∈ Finset.range (X - 2),
      abelA239 (2 + i) *
          (∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * apDevE239 Cψ X₀ (2 + i) ℓ)
      ≤ abelA239 (2 + i) *
          (3 * Cψ * (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2)
            + (3 / 2) * bvGrid239 CBV Xlog (2 + i) X
            + (9 / 2 * Real.log ((2 + i : ℕ) : ℝ)
                + 3 / 2 * Real.sqrt ((2 + i : ℕ) : ℝ) * Real.log ((2 + i : ℕ) : ℝ)
                + 21 * (X₀ : ℝ)) * (2 * Real.log (X : ℝ))) := by
    intro i hi
    have hn2 : 2 ≤ 2 + i := Nat.le_add_right 2 i
    have hnX : 2 + i ≤ X := by
      have := Finset.mem_range.mp hi
      omega
    exact mul_le_mul_of_nonneg_left
      (sum_inv_mul_apDevE_le239 hCψ hBV hXlog3 hXlog hn2 hnX hX8) (abelA239_nonneg _)
  refine (Finset.sum_le_sum hstep).trans ?_
  -- split the four groups
  have hsplit : ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i) *
        (3 * Cψ * (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2)
          + (3 / 2) * bvGrid239 CBV Xlog (2 + i) X
          + (9 / 2 * Real.log ((2 + i : ℕ) : ℝ)
              + 3 / 2 * Real.sqrt ((2 + i : ℕ) : ℝ) * Real.log ((2 + i : ℕ) : ℝ)
              + 21 * (X₀ : ℝ)) * (2 * Real.log (X : ℝ)))
      = (∑ i ∈ Finset.range (X - 2),
            abelA239 (2 + i)
              * (3 * Cψ * (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2)))
        + (∑ i ∈ Finset.range (X - 2),
            abelA239 (2 + i) * ((3 / 2) * bvGrid239 CBV Xlog (2 + i) X))
        + (∑ i ∈ Finset.range (X - 2),
            abelA239 (2 + i)
              * ((9 / 2 * Real.log ((2 + i : ℕ) : ℝ)
                  + 3 / 2 * Real.sqrt ((2 + i : ℕ) : ℝ) * Real.log ((2 + i : ℕ) : ℝ))
                * (2 * Real.log (X : ℝ))))
        + (∑ i ∈ Finset.range (X - 2),
            abelA239 (2 + i) * (21 * (X₀ : ℝ) * (2 * Real.log (X : ℝ)))) := by
    have h1 : ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i) *
          (3 * Cψ * (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2)
            + (3 / 2) * bvGrid239 CBV Xlog (2 + i) X
            + (9 / 2 * Real.log ((2 + i : ℕ) : ℝ)
                + 3 / 2 * Real.sqrt ((2 + i : ℕ) : ℝ) * Real.log ((2 + i : ℕ) : ℝ)
                + 21 * (X₀ : ℝ)) * (2 * Real.log (X : ℝ)))
        = ∑ i ∈ Finset.range (X - 2),
            (abelA239 (2 + i)
                * (3 * Cψ * (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2))
              + abelA239 (2 + i) * ((3 / 2) * bvGrid239 CBV Xlog (2 + i) X)
              + abelA239 (2 + i)
                * ((9 / 2 * Real.log ((2 + i : ℕ) : ℝ)
                    + 3 / 2 * Real.sqrt ((2 + i : ℕ) : ℝ) * Real.log ((2 + i : ℕ) : ℝ))
                  * (2 * Real.log (X : ℝ)))
              + abelA239 (2 + i) * (21 * (X₀ : ℝ) * (2 * Real.log (X : ℝ)))) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hsplit]
  -- bound each group
  have hsum1 : ∑ i ∈ Finset.range (X - 2),
        abelA239 (2 + i)
          * (3 * Cψ * (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2))
      ≤ 3 * Cψ * ((Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)) := by
    have hfac : ∑ i ∈ Finset.range (X - 2),
          abelA239 (2 + i)
            * (3 * Cψ * (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2))
        = 3 * Cψ * ∑ i ∈ Finset.range (X - 2),
            abelA239 (2 + i) * (((2 + i : ℕ) : ℝ) / (Real.log ((2 + i : ℕ) : ℝ)) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left (hXA X hXA') (by positivity)
  have hsum2 : ∑ i ∈ Finset.range (X - 2),
        abelA239 (2 + i) * ((3 / 2) * bvGrid239 CBV Xlog (2 + i) X)
      ≤ (3 / 2) * (KB * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)) := by
    have hfac : ∑ i ∈ Finset.range (X - 2),
          abelA239 (2 + i) * ((3 / 2) * bvGrid239 CBV Xlog (2 + i) X)
        = (3 / 2) * ∑ i ∈ Finset.range (X - 2),
            abelA239 (2 + i) * bvGrid239 CBV Xlog (2 + i) X := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left (hXB X hXB') (by norm_num)
  have hsum3 : ∑ i ∈ Finset.range (X - 2),
        abelA239 (2 + i)
          * ((9 / 2 * Real.log ((2 + i : ℕ) : ℝ)
              + 3 / 2 * Real.sqrt ((2 + i : ℕ) : ℝ) * Real.log ((2 + i : ℕ) : ℝ))
            * (2 * Real.log (X : ℝ)))
      ≤ 12 * (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have hfac : ∑ i ∈ Finset.range (X - 2),
          abelA239 (2 + i)
            * ((9 / 2 * Real.log ((2 + i : ℕ) : ℝ)
                + 3 / 2 * Real.sqrt ((2 + i : ℕ) : ℝ) * Real.log ((2 + i : ℕ) : ℝ))
              * (2 * Real.log (X : ℝ)))
        = 2 * Real.log (X : ℝ) * ∑ i ∈ Finset.range (X - 2),
            abelA239 (2 + i)
              * (9 / 2 * Real.log ((2 + i : ℕ) : ℝ)
                + 3 / 2 * Real.sqrt ((2 + i : ℕ) : ℝ) * Real.log ((2 + i : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hfac]
    exact sum_abelA239_mul_log_sqrt_le239 hX16 hlog4
  have hsum4 : ∑ i ∈ Finset.range (X - 2),
        abelA239 (2 + i) * (21 * (X₀ : ℝ) * (2 * Real.log (X : ℝ)))
      ≤ 42 * (X₀ : ℝ) * (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have hfac : ∑ i ∈ Finset.range (X - 2),
          abelA239 (2 + i) * (21 * (X₀ : ℝ) * (2 * Real.log (X : ℝ)))
        = 42 * (X₀ : ℝ) * Real.log (X : ℝ) * ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hfac]
    have hlog_le : Real.log (X : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
      log_le_div_log_sq239 hX3 hlog3
    calc 42 * (X₀ : ℝ) * Real.log (X : ℝ) * ∑ i ∈ Finset.range (X - 2), abelA239 (2 + i)
        ≤ 42 * (X₀ : ℝ) * Real.log (X : ℝ) * (Real.log 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = 42 * (X₀ : ℝ) * (Real.log 2)⁻¹ * Real.log (X : ℝ) := by ring
      _ ≤ 42 * (X₀ : ℝ) * (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
  -- assemble
  have hK : 3 * Cψ * ((Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
        + (3 / 2) * (KB * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
        + 12 * (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
        + 42 * (X₀ : ℝ) * (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
      ≤ (3 * Cψ * (Real.log 2)⁻¹ + 3 / 2 * KB + 12 * (Real.log 2)⁻¹
          + 42 * (X₀ : ℝ) * (Real.log 2)⁻¹ + 1)
        * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have heq : (3 * Cψ * (Real.log 2)⁻¹ + 3 / 2 * KB + 12 * (Real.log 2)⁻¹
          + 42 * (X₀ : ℝ) * (Real.log 2)⁻¹ + 1)
          * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
        = 3 * Cψ * ((Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
          + (3 / 2) * (KB * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
          + 12 * (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
          + 42 * (X₀ : ℝ) * (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
          + 1 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
    rw [heq]
    linarith [hP]
  exact (add_le_add (add_le_add (add_le_add hsum1 hsum2) hsum3) hsum4).trans hK

/-- **Direct assembly (Phase 239): `APDevSmallHyp172 k` from `psiRate173` and
`BVLevelSum183 CBV primT219` alone** (no graded `∀ n ≤ X` input). -/
theorem apDevSmallHyp172_of_psiRate_bvLevelSum239 {k : ℤ} (hk : k ≠ 0)
    (hpsi : psiRate173) (hBV : ∃ CBV, BVLevelSum183 CBV primT219) :
    APDevSmallHyp172 k := by
  obtain ⟨Cψ, hCψ, X₀, hdev⟩ := thetaAP_dev_le_of_psiRate239 hpsi
  obtain ⟨CBV, hBV'⟩ := hBV
  have hCBV : 0 ≤ CBV := bvLevelSum183_const_nonneg hBV'
  obtain ⟨XM, hXM⟩ := exists_log_bounds239
  have hXlog3 : 3 ≤ max XM 3 := le_max_right _ _
  have hXlog : ∀ m ≥ max XM 3, (Real.log (m : ℝ)) ^ 3 ≤ (1 / 20) * Real.sqrt (m : ℝ) :=
    fun m hm => (hXM m (le_trans (le_max_left _ _) hm)).2.1
  obtain ⟨KE, hKE, XE, hXE⟩ := sum_abelE_le239 hCψ.le hBV' hXlog3 hXlog
  refine ⟨(3 * Cψ + 3 * CBV / 2 + 9 + 3) + 42 * (X₀ : ℝ) + KE
      + 3 * (Real.log 2)⁻¹ + 12 + 12 + 3 * (4 + (k.natAbs.primeFactors.card : ℝ)) + 1,
    by positivity, max XE (max XM 16), fun X hX => ?_⟩
  have hXE' : XE ≤ X := le_trans (le_max_left _ _) hX
  have hXM' : XM ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX16 : 16 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX8 : 8 ≤ X := by omega
  have hX2 : 2 ≤ X := by omega
  have hX3 : 3 ≤ X := by omega
  obtain ⟨hlog1, hlog3half, hlog7half⟩ := hXM X hXM'
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hlog3 : (Real.log (X : ℝ)) ^ 3 ≤ Real.sqrt (X : ℝ) := by
    linarith [Real.sqrt_nonneg (X : ℝ)]
  have hlog7 : (Real.log (X : ℝ)) ^ 7 ≤ Real.sqrt (X : ℝ) := by
    linarith [Real.sqrt_nonneg (X : ℝ)]
  have hlog4 : (Real.log (X : ℝ)) ^ 4 ≤ Real.sqrt (X : ℝ) := by
    calc (Real.log (X : ℝ)) ^ 4 ≤ (Real.log (X : ℝ)) ^ 7 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ Real.sqrt (X : ℝ) := hlog7
  have hP : (0 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hP1 : (1 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := one_le_div_log_sq239 hX3 hlog3
  -- per-level bound: `π`-conversion + `apDev172_le_conv183`
  have hper : ∀ ℓ ∈ apLevels183 X, apDev172 X ℓ k ≤
      (3 / (2 * (ℓ : ℝ)))
          * ((apEndpt239 Cψ X ℓ / Real.log (X : ℝ) + 14 * (X₀ : ℝ) / Real.log (X : ℝ))
            + (abelE239 Cψ X₀ X ℓ + ((ℓ : ℝ) - 1)⁻¹ * (Real.log 2)⁻¹)
            + 4 / ((ℓ : ℝ) - 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
            + 4 / ((ℓ : ℝ) - 1) * Real.sqrt (X : ℝ))
        + (3 / (2 * (ℓ : ℝ))) * (4 + (k.natAbs.primeFactors.card : ℝ)) := by
    intro ℓ hℓ
    have hℓprime := prime_of_mem_apLevels183 hℓ
    have hℓ3 := three_le_of_mem_apLevels183 hℓ
    have hφ : ((2 * ℓ).totient : ℝ) = (ℓ : ℝ) - 1 := by
      rw [totient_two_mul_prime172 hℓprime hℓ3, Nat.cast_sub hℓprime.one_le]
      norm_num
    have hE : ∀ n ∈ Finset.Icc 2 X,
        |thetaAP n (2 * ℓ) 1 - (n : ℝ) / ((2 * ℓ).totient : ℝ)| ≤ apDevE239 Cψ X₀ n ℓ :=
      fun n hn => apDevE239_spec hCψ.le hdev hℓprime hℓ3 hn
    have hEφ : |thetaAP X (2 * ℓ) 1 - (X : ℝ) / ((2 * ℓ).totient : ℝ)| ≤ apDevE239 Cψ X₀ X ℓ :=
      apDevE239_spec hCψ.le hdev hℓprime hℓ3 (Finset.mem_Icc.mpr ⟨hX2, le_rfl⟩)
    have hpi := piAP_sub_main_le239 (2 * ℓ) 1 (by omega) hX2 hEφ hE
    rw [hφ, one_div] at hpi
    have h1 : apDevE239 Cψ X₀ X ℓ / Real.log (X : ℝ)
        = apEndpt239 Cψ X ℓ / Real.log (X : ℝ) + 14 * (X₀ : ℝ) / Real.log (X : ℝ) := by
      unfold apDevE239 apEndpt239
      field_simp
    have h2 : abelE239 Cψ X₀ X ℓ
        = ∑ i ∈ Finset.range (X - 2), apDevE239 Cψ X₀ (2 + i) ℓ * abelA239 (2 + i) := by
      unfold abelE239
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1, ← h2] at hpi
    exact apDev172_le_conv183 hℓprime hℓ3 hk hpi
  -- sum the per-level bound
  have hAP : ∑ ℓ ∈ apLevels183 X, apDev172 X ℓ k
      ≤ (∑ ℓ ∈ apLevels183 X,
          (3 / (2 * (ℓ : ℝ)))
            * ((apEndpt239 Cψ X ℓ / Real.log (X : ℝ) + 14 * (X₀ : ℝ) / Real.log (X : ℝ))
              + (abelE239 Cψ X₀ X ℓ + ((ℓ : ℝ) - 1)⁻¹ * (Real.log 2)⁻¹)
              + 4 / ((ℓ : ℝ) - 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
              + 4 / ((ℓ : ℝ) - 1) * Real.sqrt (X : ℝ)))
        + (∑ ℓ ∈ apLevels183 X,
            (3 / (2 * (ℓ : ℝ))) * (4 + (k.natAbs.primeFactors.card : ℝ))) := by
    have h := Finset.sum_le_sum hper
    rwa [Finset.sum_add_distrib] at h
  -- the six groups of `E`
  have hEbound : ∑ ℓ ∈ apLevels183 X,
        (3 / (2 * (ℓ : ℝ)))
          * ((apEndpt239 Cψ X ℓ / Real.log (X : ℝ) + 14 * (X₀ : ℝ) / Real.log (X : ℝ))
            + (abelE239 Cψ X₀ X ℓ + ((ℓ : ℝ) - 1)⁻¹ * (Real.log 2)⁻¹)
            + 4 / ((ℓ : ℝ) - 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
            + 4 / ((ℓ : ℝ) - 1) * Real.sqrt (X : ℝ))
      ≤ ((((3 * Cψ + 3 * CBV / 2 + 9 + 3) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
            + 42 * (X₀ : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
          + (KE * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
            + 3 * (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)))
          + 12 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
        + 12 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have hsplitE : ∑ ℓ ∈ apLevels183 X,
          (3 / (2 * (ℓ : ℝ)))
            * ((apEndpt239 Cψ X ℓ / Real.log (X : ℝ) + 14 * (X₀ : ℝ) / Real.log (X : ℝ))
              + (abelE239 Cψ X₀ X ℓ + ((ℓ : ℝ) - 1)⁻¹ * (Real.log 2)⁻¹)
              + 4 / ((ℓ : ℝ) - 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
              + 4 / ((ℓ : ℝ) - 1) * Real.sqrt (X : ℝ))
        = ((((∑ ℓ ∈ apLevels183 X,
              (3 / (2 * (ℓ : ℝ))) * (apEndpt239 Cψ X ℓ / Real.log (X : ℝ)))
            + (∑ ℓ ∈ apLevels183 X,
                (3 / (2 * (ℓ : ℝ))) * (14 * (X₀ : ℝ) / Real.log (X : ℝ))))
            + ((∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * abelE239 Cψ X₀ X ℓ)
              + (∑ ℓ ∈ apLevels183 X,
                  (3 / (2 * (ℓ : ℝ))) * (((ℓ : ℝ) - 1)⁻¹ * (Real.log 2)⁻¹))))
            + (∑ ℓ ∈ apLevels183 X,
                (3 / (2 * (ℓ : ℝ))) * (4 / ((ℓ : ℝ) - 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2)))
          + (∑ ℓ ∈ apLevels183 X,
              (3 / (2 * (ℓ : ℝ))) * (4 / ((ℓ : ℝ) - 1) * Real.sqrt (X : ℝ))) := by
      have h1 : ∑ ℓ ∈ apLevels183 X,
            (3 / (2 * (ℓ : ℝ)))
              * ((apEndpt239 Cψ X ℓ / Real.log (X : ℝ) + 14 * (X₀ : ℝ) / Real.log (X : ℝ))
                + (abelE239 Cψ X₀ X ℓ + ((ℓ : ℝ) - 1)⁻¹ * (Real.log 2)⁻¹)
                + 4 / ((ℓ : ℝ) - 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
                + 4 / ((ℓ : ℝ) - 1) * Real.sqrt (X : ℝ))
          = ∑ ℓ ∈ apLevels183 X,
              ((3 / (2 * (ℓ : ℝ))) * (apEndpt239 Cψ X ℓ / Real.log (X : ℝ))
                + (3 / (2 * (ℓ : ℝ))) * (14 * (X₀ : ℝ) / Real.log (X : ℝ))
                + (3 / (2 * (ℓ : ℝ))) * abelE239 Cψ X₀ X ℓ
                + (3 / (2 * (ℓ : ℝ))) * (((ℓ : ℝ) - 1)⁻¹ * (Real.log 2)⁻¹)
                + (3 / (2 * (ℓ : ℝ)))
                    * (4 / ((ℓ : ℝ) - 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2)
                + (3 / (2 * (ℓ : ℝ))) * (4 / ((ℓ : ℝ) - 1) * Real.sqrt (X : ℝ))) :=
        Finset.sum_congr rfl (fun ℓ _ => by ring)
      rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    have hGa : ∑ ℓ ∈ apLevels183 X,
          (3 / (2 * (ℓ : ℝ))) * (apEndpt239 Cψ X ℓ / Real.log (X : ℝ))
        ≤ (3 * Cψ + 3 * CBV / 2 + 9 + 3) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
      sum_inv_apEndpt_le239 hCψ.le hCBV hBV' hX2 hX8 hlog1 hlog3
    have hGb : ∑ ℓ ∈ apLevels183 X,
          (3 / (2 * (ℓ : ℝ))) * (14 * (X₀ : ℝ) / Real.log (X : ℝ))
        ≤ 42 * (X₀ : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      have hfac : ∑ ℓ ∈ apLevels183 X,
            (3 / (2 * (ℓ : ℝ))) * (14 * (X₀ : ℝ) / Real.log (X : ℝ))
          = 21 * (X₀ : ℝ) / Real.log (X : ℝ) * ∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ℓ _
        ring
      rw [hfac]
      have hsum := sum_inv_apLevels_le183 hX8
      have hstep : 21 * (X₀ : ℝ) / Real.log (X : ℝ) * (∑ ℓ ∈ apLevels183 X, (ℓ : ℝ)⁻¹)
          ≤ 21 * (X₀ : ℝ) / Real.log (X : ℝ) * (2 * Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      have h2 : 21 * (X₀ : ℝ) / Real.log (X : ℝ) * (2 * Real.log (X : ℝ))
          = 42 * (X₀ : ℝ) := by
        have hne : Real.log (X : ℝ) ≠ 0 := ne_of_gt hlogpos
        field_simp
        ring
      rw [h2] at hstep
      refine hstep.trans ?_
      calc 42 * (X₀ : ℝ) = 42 * (X₀ : ℝ) * 1 := by ring
        _ ≤ 42 * (X₀ : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hP1 (by positivity)
    have hGc : ∑ ℓ ∈ apLevels183 X, (3 / (2 * (ℓ : ℝ))) * abelE239 Cψ X₀ X ℓ
        ≤ KE * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
      hXE X hXE'
    have hGd : ∑ ℓ ∈ apLevels183 X,
          (3 / (2 * (ℓ : ℝ))) * (((ℓ : ℝ) - 1)⁻¹ * (Real.log 2)⁻¹)
        ≤ 3 * (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
      sum_inv_pred_mul_inv_log_two_le239 hX3 hlog3
    have hGe : ∑ ℓ ∈ apLevels183 X,
          (3 / (2 * (ℓ : ℝ))) * (4 / ((ℓ : ℝ) - 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2)
        ≤ 12 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
      sum_inv_pred_mul_abel_div_log_sq_le239 X
    have hGf : ∑ ℓ ∈ apLevels183 X,
          (3 / (2 * (ℓ : ℝ))) * (4 / ((ℓ : ℝ) - 1) * Real.sqrt (X : ℝ))
        ≤ 12 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
      sum_inv_pred_mul_abel_sqrt_le239 hX3 hlog4
    rw [hsplitE]
    exact add_le_add (add_le_add (add_le_add (add_le_add hGa hGb) (add_le_add hGc hGd)) hGe) hGf
  -- the `(4+ω)` group
  have h7bound : ∑ ℓ ∈ apLevels183 X,
        (3 / (2 * (ℓ : ℝ))) * (4 + (k.natAbs.primeFactors.card : ℝ))
      ≤ 3 * (4 + (k.natAbs.primeFactors.card : ℝ)) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
    sum_inv_mul_four_add_le239 _ (by positivity) hX8 hlog3
  -- final constant comparison
  have hfinal : (((((3 * Cψ + 3 * CBV / 2 + 9 + 3) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
            + 42 * (X₀ : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
          + (KE * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
            + 3 * (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)))
          + 12 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
        + 12 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
        + 3 * (4 + (k.natAbs.primeFactors.card : ℝ)) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
      ≤ ((3 * Cψ + 3 * CBV / 2 + 9 + 3) + 42 * (X₀ : ℝ) + KE
          + 3 * (Real.log 2)⁻¹ + 12 + 12 + 3 * (4 + (k.natAbs.primeFactors.card : ℝ)) + 1)
        * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have heq : ((3 * Cψ + 3 * CBV / 2 + 9 + 3) + 42 * (X₀ : ℝ) + KE
          + 3 * (Real.log 2)⁻¹ + 12 + 12 + 3 * (4 + (k.natAbs.primeFactors.card : ℝ)) + 1)
          * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
        = (((((3 * Cψ + 3 * CBV / 2 + 9 + 3) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
              + 42 * (X₀ : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
            + (KE * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
              + 3 * (Real.log 2)⁻¹ * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)))
            + 12 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
          + 12 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))
          + 3 * (4 + (k.natAbs.primeFactors.card : ℝ)) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
          + 1 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
    rw [heq]
    linarith [hP]
  have hgoal : ∑ ℓ ∈ apLevels183 X, apDev172 X ℓ k
      ≤ ((3 * Cψ + 3 * CBV / 2 + 9 + 3) + 42 * (X₀ : ℝ) + KE
          + 3 * (Real.log 2)⁻¹ + 12 + 12 + 3 * (4 + (k.natAbs.primeFactors.card : ℝ)) + 1)
        * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
    hAP.trans ((add_le_add hEbound h7bound).trans hfinal)
  simpa only [mul_div_assoc, apLevels183] using hgoal

end ProofGen.Erdos479
