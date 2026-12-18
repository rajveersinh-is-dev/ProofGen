module

public import ProofGen.Erdos479.Phase53LocalFactor
public import ProofGen.Erdos479.Phase79Continuation
public import ProofGen.Erdos479.Phase90IdealCounting
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Field
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Erdős Problem 479: Phase 292 — Dedekind-vs-Riemann zeta comparison

For a number field `K` of degree `d = [K : ℚ]`, we prove the Euler-product
comparison

`‖ζ_K(σ)‖ ≤ ‖ζ(σ)‖ ^ d`   for real `σ > 1`,

by regrouping the prime-ideal Euler product of `ζ_K` over the rational primes
(`dedekindZeta_eq_eulerProduct_primeIdeals`, `Phase53LocalFactor.lean`), using
`#(primes over p) ≤ d` (`natCard_primesOver_le_finrank`, `Phase45Isolation.lean`)
and `N 𝔭 = p ^ f_𝔭` with `f_𝔭 ≥ 1`, so each local factor is dominated by the
Riemann factor `(1 - p^{-σ})⁻¹`.

At `σ = 2` this gives `‖ζ_K(2)‖ ≤ 2 ^ d` (using `ζ(2) = π²/6 ≤ 2`), which is
exactly the `ζ_K(2) ≤ 2^{d_K}` comparison flagged as missing at
`Phase223UniformDedekind.lean:56`.

We also discharge the `ζ_K` continuation/nonvanishing hypotheses for every
number field from ideal counting (`ZetaKContinuationHyp_of_idealCountingHyp`,
`idealCountingHyp_proved`) and 3-4-1 (`ZetaKNonvanishingHyp_of_continuation`).

Erdős 479 itself remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

variable (K : Type*) [Field K] [NumberField K]

/-! ## Local factors -/

/-- Complex local factor `(1 - N𝔭^{-s})⁻¹` of a prime ideal. -/
noncomputable def localFactorC (s : ℂ) (𝔭 : Ideal (𝓞 K)) : ℂ :=
  (1 - ((Ideal.absNorm 𝔭 : ℕ) : ℂ) ^ (-s))⁻¹

/-- Real local factor `(1 - N𝔭^{-σ})⁻¹` of a prime ideal at a real exponent. -/
noncomputable def localFactorR (σ : ℝ) (𝔭 : Ideal (𝓞 K)) : ℝ :=
  (1 - ((Ideal.absNorm 𝔭 : ℕ) : ℝ) ^ (-σ))⁻¹

/-- Riemann local factor `(1 - p^{-σ})⁻¹` at a rational prime. -/
noncomputable def primeFactorR (σ : ℝ) (p : Nat.Primes) : ℝ :=
  (1 - ((p : ℕ) : ℝ) ^ (-σ))⁻¹

/-! ## Elementary bounds on `n^{-σ}` for `n ≥ 2` -/

/-- For `n ≥ 2` and `σ > 1`, `n^{-σ} ≤ 1 / 2`. -/
theorem nat_rpow_neg_le_half {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 1 < σ) :
    (n : ℝ) ^ (-σ) ≤ 1 / 2 := by
  have hN : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc (n : ℝ) ^ (-σ)
      ≤ (2 : ℝ) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hN (by linarith)
    _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 1 / 2 := by norm_num

/-- A nonzero prime ideal has norm at least `2`. -/
theorem absNorm_ge_two_of_isPrime {𝔭 : Ideal (𝓞 K)} (hprime : 𝔭.IsPrime)
    (hne : 𝔭 ≠ ⊥) : 2 ≤ Ideal.absNorm 𝔭 := by
  have h0 : Ideal.absNorm 𝔭 ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have h1 : Ideal.absNorm 𝔭 ≠ 1 :=
    fun h => hprime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

/-- For any prime ideal and `σ > 1`, `N𝔭^{-σ} ≤ 1 / 2`. -/
theorem absNorm_rpow_neg_le_half {σ : ℝ} (hσ : 1 < σ) {𝔭 : Ideal (𝓞 K)}
    (hprime : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) :
    ((Ideal.absNorm 𝔭 : ℕ) : ℝ) ^ (-σ) ≤ 1 / 2 :=
  nat_rpow_neg_le_half (absNorm_ge_two_of_isPrime K hprime hne) hσ

/-- A prime ideal over a rational prime `p` is nonzero. -/
theorem primesOver_ne_bot {p : ℕ} (hp : p.Prime) {𝔭 : Ideal (𝓞 K)}
    (h𝔭 : 𝔭 ∈ primesOverFinsetP K p hp) : 𝔭 ≠ ⊥ := by
  intro hbot
  have hprime : 𝔭.IsPrime := ((mem_primesOverFinsetP_iff K hp).mp h𝔭).1
  have hmem_p : (p : 𝓞 K) ∈ 𝔭 :=
    (mem_liesOver_span_iff K hp hprime).mp ((mem_primesOverFinsetP_iff K hp).mp h𝔭).2
  rw [hbot] at hmem_p
  exact (Nat.cast_ne_zero.mpr hp.pos.ne') (Ideal.mem_bot.mp hmem_p)

/-- The real local factor is nonnegative at a nonzero prime ideal. -/
theorem localFactorR_nonneg {σ : ℝ} (hσ : 1 < σ) {𝔭 : Ideal (𝓞 K)}
    (hprime : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) : 0 ≤ localFactorR K σ 𝔭 := by
  have hhalf := absNorm_rpow_neg_le_half K hσ hprime hne
  have hpos : 0 < 1 - ((Ideal.absNorm 𝔭 : ℕ) : ℝ) ^ (-σ) := by linarith
  exact (inv_pos.mpr hpos).le

/-- Norm of the complex local factor equals the real local factor. -/
theorem norm_localFactorC {σ : ℝ} (hσ : 1 < σ) {𝔭 : Ideal (𝓞 K)}
    (hprime : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) :
    ‖localFactorC K (σ : ℂ) 𝔭‖ = localFactorR K σ 𝔭 := by
  have hhalf : ((Ideal.absNorm 𝔭 : ℕ) : ℝ) ^ (-σ) ≤ 1 / 2 :=
    absNorm_rpow_neg_le_half K hσ hprime hne
  have hNpos : (0 : ℝ) < ((Ideal.absNorm 𝔭 : ℕ) : ℝ) := by
    have := absNorm_ge_two_of_isPrime K hprime hne
    exact_mod_cast (by omega : 0 < Ideal.absNorm 𝔭)
  have hx : 0 < 1 - ((Ideal.absNorm 𝔭 : ℕ) : ℝ) ^ (-σ) := by linarith
  have hcast : ((Ideal.absNorm 𝔭 : ℕ) : ℂ)
      = (((Ideal.absNorm 𝔭 : ℕ) : ℝ) : ℂ) := by norm_cast
  have hcpow : (((Ideal.absNorm 𝔭 : ℕ) : ℝ) : ℂ) ^ (-(σ : ℂ))
      = (((Ideal.absNorm 𝔭 : ℕ) : ℝ) ^ (-σ) : ℝ) := by
    rw [show (-(σ : ℂ)) = ((-σ : ℝ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_cpow (le_of_lt hNpos) (-σ)).symm
  simp only [localFactorC, localFactorR, hcast, hcpow]
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sub,
    ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hx)]

/-! ## Cardinality of the primes over a rational prime -/

/-- Number of prime ideals over `p` is at most the degree `[K : ℚ]`. -/
theorem card_primesOverFinsetP_le_finrank (p : ℕ) (hp : p.Prime) :
    (primesOverFinsetP K p hp).card ≤ Module.finrank ℚ K := by
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hp.pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.pos.ne'])
  have hpb : (Ideal.span {(p : ℤ)}) ≠ ⊥ := by simp [hp.pos.ne']
  have hcoe : ((primesOverFinsetP K p hp : Finset _) : Set _) =
      (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) :=
    IsDedekindDomain.coe_primesOverFinset hpb (𝓞 K)
  have hcard : (primesOverFinsetP K p hp).card =
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard := by
    rw [← Set.ncard_coe_finset, hcoe]
  rw [hcard, ← Nat.card_coe_set_eq]
  exact natCard_primesOver_le_finrank K p hp

/-! ## Riemann local factor -/

/-- Norm of the Riemann local factor `(1 - p^{-s})⁻¹` at `s = σ` real. -/
theorem norm_riemannLocalFactor {σ : ℝ} (hσ : 1 < σ) (p : Nat.Primes) :
    ‖(1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹‖ = primeFactorR σ p := by
  have hp2 : 2 ≤ p.1 := p.2.two_le
  have hhalf : ((p : ℕ) : ℝ) ^ (-σ) ≤ 1 / 2 := nat_rpow_neg_le_half hp2 hσ
  have hpR : (0 : ℝ) < ((p : ℕ) : ℝ) := by
    have : 0 < p.1 := by omega
    exact_mod_cast this
  have hx : 0 < 1 - ((p : ℕ) : ℝ) ^ (-σ) := by linarith
  have hcast : (p : ℂ) = (((p : ℕ) : ℝ) : ℂ) := by
    push_cast
    ring
  have hcpow : (((p : ℕ) : ℝ) : ℂ) ^ (-(σ : ℂ)) = ((((p : ℕ) : ℝ) ^ (-σ)) : ℝ) := by
    rw [show (-(σ : ℂ)) = ((-σ : ℝ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_cpow (le_of_lt hpR) (-σ)).symm
  simp only [primeFactorR, hcast, hcpow]
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sub,
    ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hx)]

/-- The Riemann local factor is at least `1`. -/
theorem one_le_primeFactorR {σ : ℝ} (hσ : 1 < σ) (p : Nat.Primes) :
    1 ≤ primeFactorR σ p := by
  simp only [primeFactorR]
  refine (one_le_inv₀ ?_).mpr ?_
  · have := nat_rpow_neg_le_half p.2.two_le hσ
    linarith
  · have : 0 ≤ ((p.1 : ℕ) : ℝ) ^ (-σ) := Real.rpow_nonneg (by positivity) _
    linarith

/-! ## The comparison -/

/-- **Dedekind-vs-Riemann comparison.** For a number field `K` and real
`σ > 1`, `‖ζ_K(σ)‖ ≤ ‖ζ(σ)‖ ^ [K : ℚ]`. -/
theorem norm_dedekindZeta_le_riemannZeta_pow {σ : ℝ} (hσ : 1 < σ) :
    ‖NumberField.dedekindZeta K (σ : ℂ)‖
      ≤ ‖riemannZeta (σ : ℂ)‖ ^ Module.finrank ℚ K := by
  have hsC : 1 < ((σ : ℂ)).re := by simpa using hσ
  -- (1) Euler product for `ζ_K`.
  have hEuler : NumberField.dedekindZeta K (σ : ℂ)
      = ∏' v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), localFactorC K (σ : ℂ) v.asIdeal :=
    dedekindZeta_eq_eulerProduct_primeIdeals K hsC
  -- (2) Multipliability of the complex local factors over the height-one spectrum.
  have hMultC : Multipliable
      (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => localFactorC K (σ : ℂ) v.asIdeal) := by
    have h1 : Multipliable
        ((fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => localFactorC K (σ : ℂ) v.asIdeal)
          ∘ (primeIdealsEquiv K)) := by
      exact multipliable_sigma_local K hsC
    exact (Equiv.multipliable_iff (primeIdealsEquiv K)).mp h1
  -- (3) Multipliability of the real local factors.
  have hMultR : Multipliable
      (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => localFactorR K σ v.asIdeal) := by
    have h := Multipliable.norm hMultC
    convert h using 1
    ext v
    exact (norm_localFactorC K hσ v.isPrime v.ne_bot).symm
  -- (4) `‖ζ_K(σ)‖` is the product of the real local factors.
  have hnorm : ‖NumberField.dedekindZeta K (σ : ℂ)‖
      = ∏' v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), localFactorR K σ v.asIdeal := by
    rw [hEuler, Multipliable.norm_tprod hMultC]
    exact tprod_congr (fun v => norm_localFactorC K hσ v.isPrime v.ne_bot)
  -- (5) Regroup over rational primes.
  have hMultSigma : Multipliable
      (fun x : (Σ p : Nat.Primes, (primesOverFinsetP K p.1 p.2)) =>
        localFactorR K σ x.2.1) := by
    have h := (Equiv.multipliable_iff (primeIdealsEquiv K)).mpr hMultR
    exact h
  have hSigmaEq : ∏' v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), localFactorR K σ v.asIdeal
      = ∏' p : Nat.Primes,
          ∏' 𝔭 : (primesOverFinsetP K p.1 p.2), localFactorR K σ 𝔭.1 := by
    rw [← (Equiv.tprod_eq (primeIdealsEquiv K) (fun v => localFactorR K σ v.asIdeal))]
    exact Multipliable.tprod_sigma' (fun p => (hasProd_fintype _).multipliable) hMultSigma
  -- (6) Per-rational-prime comparison.
  have hPerP : ∀ p : Nat.Primes,
      ∏' 𝔭 : (primesOverFinsetP K p.1 p.2), localFactorR K σ 𝔭.1
        ≤ (primeFactorR σ p) ^ Module.finrank ℚ K := by
    intro p
    have hcard := card_primesOverFinsetP_le_finrank K p.1 p.2
    have hfiberEq : ∏' 𝔭 : (primesOverFinsetP K p.1 p.2), localFactorR K σ 𝔭.1
        = ∏ 𝔭 ∈ (primesOverFinsetP K p.1 p.2), localFactorR K σ 𝔭 := by
      rw [tprod_fintype, Finset.prod_coe_sort]
    rw [hfiberEq]
    have hterm : ∀ 𝔭 ∈ (primesOverFinsetP K p.1 p.2),
        localFactorR K σ 𝔭 ≤ primeFactorR σ p := by
      intro 𝔭 h𝔭
      have hprime : 𝔭.IsPrime := ((mem_primesOverFinsetP_iff K p.2).mp h𝔭).1
      have hne : 𝔭 ≠ ⊥ := primesOver_ne_bot K p.2 h𝔭
      have hnorm : Ideal.absNorm 𝔭 = p.1 ^ (𝔭.inertiaDeg ℤ) :=
        absNorm_eq_pow_inertiaDeg_of_mem K p.2 h𝔭
      haveI : 𝔭.IsPrime := hprime
      have hfpos : 0 < 𝔭.inertiaDeg ℤ := 𝔭.inertiaDeg_pos ℤ
      have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.one_le
      have hNp : (p.1 : ℝ) ≤ ((Ideal.absNorm 𝔭 : ℕ) : ℝ) := by
        rw [hnorm]
        push_cast
        calc (p.1 : ℝ) = (p.1 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (p.1 : ℝ) ^ (𝔭.inertiaDeg ℤ) := pow_le_pow_right₀ hp1 (by omega)
      have hle : ((Ideal.absNorm 𝔭 : ℕ) : ℝ) ^ (-σ) ≤ ((p.1 : ℕ) : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by exact_mod_cast p.2.pos) hNp (by linarith)
      have hx1 : 0 < 1 - ((p.1 : ℕ) : ℝ) ^ (-σ) := by
        have := nat_rpow_neg_le_half p.2.two_le hσ
        linarith
      have hx2 : 1 - ((p.1 : ℕ) : ℝ) ^ (-σ)
          ≤ 1 - ((Ideal.absNorm 𝔭 : ℕ) : ℝ) ^ (-σ) := by linarith
      simp only [localFactorR, primeFactorR]
      exact inv_anti₀ hx1 hx2
    have hnonneg : ∀ 𝔭 ∈ (primesOverFinsetP K p.1 p.2), 0 ≤ localFactorR K σ 𝔭 :=
      fun 𝔭 h𝔭 => localFactorR_nonneg K hσ ((mem_primesOverFinsetP_iff K p.2).mp h𝔭).1
        (primesOver_ne_bot K p.2 h𝔭)
    calc ∏ 𝔭 ∈ (primesOverFinsetP K p.1 p.2), localFactorR K σ 𝔭
        ≤ ∏ _𝔭 ∈ (primesOverFinsetP K p.1 p.2), primeFactorR σ p :=
          Finset.prod_le_prod₀ hnonneg hterm
      _ = (primeFactorR σ p) ^ (primesOverFinsetP K p.1 p.2).card := by
          rw [Finset.prod_const]
      _ ≤ (primeFactorR σ p) ^ Module.finrank ℚ K := by
          apply pow_le_pow_right₀ _ hcard
          exact one_le_primeFactorR hσ p
  -- (7) The Riemann Euler product.
  have hBaseMultC : Multipliable (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹) :=
    (riemannZeta_eulerProduct_hasProd hsC).multipliable
  have hBaseMultR : Multipliable (primeFactorR σ) := by
    have h := Multipliable.norm hBaseMultC
    convert h using 1
    ext p
    exact (norm_riemannLocalFactor hσ p).symm
  have hbaseVal : ∏' p : Nat.Primes, primeFactorR σ p = ‖riemannZeta (σ : ℂ)‖ := by
    have h := Multipliable.norm_tprod hBaseMultC
    rw [riemannZeta_eulerProduct_tprod hsC] at h
    rw [h]
    exact tprod_congr (fun p => (norm_riemannLocalFactor hσ p).symm)
  -- (8) Assemble.
  have hFiberMult : Multipliable
      (fun p : Nat.Primes => ∏' 𝔭 : (primesOverFinsetP K p.1 p.2), localFactorR K σ 𝔭.1) :=
    Multipliable.sigma' hMultSigma (fun p => (hasProd_fintype _).multipliable)
  have hle : ∏' p : Nat.Primes,
        ∏' 𝔭 : (primesOverFinsetP K p.1 p.2), localFactorR K σ 𝔭.1
      ≤ (∏' p : Nat.Primes, primeFactorR σ p) ^ Module.finrank ℚ K := by
    apply hasProd_le_of_prod_le hFiberMult.hasProd
    intro S
    have hfiberNonneg : ∀ p : Nat.Primes,
        0 ≤ ∏' 𝔭 : (primesOverFinsetP K p.1 p.2), localFactorR K σ 𝔭.1 := by
      intro p
      exact tprod_nonneg (fun 𝔭 => localFactorR_nonneg K hσ
        ((mem_primesOverFinsetP_iff K p.2).mp 𝔭.2).1 (primesOver_ne_bot K p.2 𝔭.2))
    calc ∏ p ∈ S, ∏' 𝔭 : (primesOverFinsetP K p.1 p.2), localFactorR K σ 𝔭.1
        ≤ ∏ p ∈ S, (primeFactorR σ p) ^ Module.finrank ℚ K :=
          Finset.prod_le_prod₀ (fun p _ => hfiberNonneg p) (fun p _ => hPerP p)
      _ = (∏ p ∈ S, primeFactorR σ p) ^ Module.finrank ℚ K :=
          Finset.prod_pow S (Module.finrank ℚ K) (primeFactorR σ)
      _ ≤ (∏' p : Nat.Primes, primeFactorR σ p) ^ Module.finrank ℚ K := by
          apply pow_le_pow_left₀
          · exact Finset.prod_nonneg (fun p _ => zero_le_one.trans (one_le_primeFactorR hσ p))
          · exact Multipliable.prod_le_tprod_of_nonneg
              (fun p _ => zero_le_one.trans (one_le_primeFactorR hσ p))
              (fun p _ => one_le_primeFactorR hσ p) hBaseMultR
  calc ‖NumberField.dedekindZeta K (σ : ℂ)‖
      = ∏' v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), localFactorR K σ v.asIdeal := hnorm
    _ = ∏' p : Nat.Primes,
          ∏' 𝔭 : (primesOverFinsetP K p.1 p.2), localFactorR K σ 𝔭.1 := hSigmaEq
    _ ≤ (∏' p : Nat.Primes, primeFactorR σ p) ^ Module.finrank ℚ K := hle
    _ = ‖riemannZeta (σ : ℂ)‖ ^ Module.finrank ℚ K := by rw [hbaseVal]

/-- **At `σ = 2`:** `‖ζ_K(2)‖ ≤ 2 ^ [K : ℚ]` (using `ζ(2) = π²/6 ≤ 2`). -/
theorem norm_dedekindZeta_two_le_two_pow :
    ‖NumberField.dedekindZeta K (2 : ℂ)‖ ≤ (2 : ℝ) ^ Module.finrank ℚ K := by
  have h := norm_dedekindZeta_le_riemannZeta_pow K (σ := 2) (by norm_num)
  have hζ2 : ‖riemannZeta (2 : ℂ)‖ = Real.pi ^ 2 / 6 := by
    rw [riemannZeta_two]
    simp only [Complex.norm_div, Complex.norm_pow, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
  have hpi2 : Real.pi ^ 2 / 6 ≤ 2 := by
    have hπ : Real.pi < 3.15 := Real.pi_lt_d2
    have hπ0 : 0 < Real.pi := Real.pi_pos
    nlinarith
  calc ‖NumberField.dedekindZeta K (2 : ℂ)‖
      ≤ ‖riemannZeta (2 : ℂ)‖ ^ Module.finrank ℚ K := h
    _ = (Real.pi ^ 2 / 6) ^ Module.finrank ℚ K := by rw [hζ2]
    _ ≤ (2 : ℝ) ^ Module.finrank ℚ K := pow_le_pow_left₀ (by positivity) hpi2 _

/-! ## Continuation and nonvanishing for every number field -/

/-- `ζ_K` continues to `Re s ≥ 1` for every number field (from ideal counting). -/
theorem zetaKContinuationHyp_all : ZetaKContinuationHyp K :=
  ZetaKContinuationHyp_of_idealCountingHyp K
    (θ := 1 - (Module.finrank ℚ K : ℝ)⁻¹)
    (by
      have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
        exact_mod_cast Module.finrank_pos
      have := inv_pos.mpr hd
      linarith)
    (idealCountingHyp_proved K)

/-- `ζ_K` does not vanish on `Re s = 1`, `Im s ≠ 0`, for every number field. -/
theorem zetaKNonvanishingHyp_all : ZetaKNonvanishingHyp K :=
  ZetaKNonvanishingHyp_of_continuation K (zetaKContinuationHyp_all K)

end ProofGen.Erdos479
