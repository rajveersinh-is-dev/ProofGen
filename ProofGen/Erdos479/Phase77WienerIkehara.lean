module

public import ProofGen.Erdos479.Phase53LocalFactor
public import Mathlib.NumberTheory.LSeries.WienerIkehara
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Erdős Problem 479: Phase 77 — PIT from ζ_K continuation + nonvanishing

Phase 44 roadmap (iii)+(iv): reduce `PrimeIdealTheoremHyp K`
(`psiK K x / x → 1`, Phase 44) to the two classical analytic inputs
for the Dedekind zeta function `NumberField.dedekindZeta K`
(Mathlib's `LSeries` of the ideal-counting function; Euler product
over prime ideals proved in Phase 53):

* `ZetaKContinuationHyp K` — `(s − 1) ζ_K(s)` extends to a function
  `H` holomorphic across `{Re s ≥ 1}`, `H(1) = κ > 0` (the residue;
  its actual value is irrelevant, see below);
* `ZetaKNonvanishingHyp K` — `H(1 + it) ≠ 0` for `t ≠ 0`.

Both are **OPEN**: Mathlib has no continuation theorem for `ζ_K`
off the half-plane `Re s > 1` (only the real-axis residue,
`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`).

Assembly route: with `Λ_K` the prime-ideal von Mangoldt function
(`Λ_K(n) = Σ_{N𝔭^k = n} log N𝔭`), the logarithmic-derivative
identity `LSeries Λ_K = −ζ_K'/ζ_K` for `Re s > 1`, and
`G(s) := −H'(s)/H(s)`, one has `G = LSeries Λ_K − 1/(s−1)` on
`Re s > 1` (the residue of `−ζ_K'/ζ_K` at the simple pole `s = 1`
is `1`, whatever `κ` is: `ζ_K'/ζ_K = H'/H − 1/(s−1)`), and `G` is
continuous on `{Re s ≥ 1}` by continuation + nonvanishing.  This is
exactly the input shape of Mathlib's Wiener–Ikehara theorem
`WienerIkehara.tendsto_sum_div`
(`Mathlib/NumberTheory/LSeries/WienerIkehara.lean`), whose
hypotheses are: `bound : ∀ n, ∑ i ∈ range n, f i ≤ C * n`,
`hG : ContinuousOn G {s | 1 ≤ s.re}`,
`hG' : EqOn G (fun s ↦ LSeries f s − A/(s−1)) {s | 1 < s.re}`,
`hpos : 0 ≤ f`.  The `bound` here is the Chebyshev bound
`Λ_K(n) ≤ d·Λ(n)` pointwise (`d = [K:ℚ]`), summed via Mathlib's
`Chebyshev.sum_range_vonMangoldt_le`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

variable (K : Type*) [Field K] [NumberField K]

/-- The prime-ideal von Mangoldt function of `K`:
`Λ_K(n) = Σ_{𝔭, k ≥ 1, N𝔭^k = n} log N𝔭` (Phase 44 (iv)).
The sum is over the finite set of prime ideals of norm `≤ n`; for
`N𝔭^k = n` with `k ≥ 1` automatically `N𝔭 ≤ n`.  For fixed `𝔭` at
most one `k` occurs (`N𝔭 ≥ 2`). -/
noncomputable def LambdaK (n : ℕ) : ℝ :=
  ∑ 𝔭 ∈ primeIdealsLe K n,
    if ∃ k, 1 ≤ k ∧ Ideal.absNorm 𝔭 ^ k = n then Real.log (Ideal.absNorm 𝔭) else 0

theorem LambdaK_nonneg (n : ℕ) : 0 ≤ LambdaK K n := by
  unfold LambdaK
  apply Finset.sum_nonneg
  intro 𝔭 h𝔭
  split_ifs with h
  · obtain ⟨hprime, hnebot, -⟩ := (mem_primeIdealsLe K).mp h𝔭
    have hN2 : 2 ≤ Ideal.absNorm 𝔭 := absNorm_prime_ge_two K hprime hnebot
    exact Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 2) hN2))
  · exact le_refl 0

theorem LambdaK_eq_sum_primeLe {n x : ℕ} (hnx : n ≤ x) :
    LambdaK K n =
      ∑ 𝔭 ∈ primeIdealsLe K x,
        if ∃ k, 1 ≤ k ∧ Ideal.absNorm 𝔭 ^ k = n then Real.log (Ideal.absNorm 𝔭) else 0 := by
  unfold LambdaK
  apply Finset.sum_subset
  · intro 𝔭 h𝔭
    rw [mem_primeIdealsLe] at h𝔭 ⊢
    exact ⟨h𝔭.1, h𝔭.2.1, le_trans h𝔭.2.2 hnx⟩
  · intro 𝔭 hx hxnot
    rw [mem_primeIdealsLe] at hx hxnot
    by_cases h : ∃ k, 1 ≤ k ∧ Ideal.absNorm 𝔭 ^ k = n
    · exfalso
      obtain ⟨k, hk1, hk⟩ := h
      have hN2 : 2 ≤ Ideal.absNorm 𝔭 := absNorm_prime_ge_two K hx.1 hx.2.1
      have hNle : Ideal.absNorm 𝔭 ≤ n := by
        calc Ideal.absNorm 𝔭 = Ideal.absNorm 𝔭 ^ 1 := (pow_one _).symm
          _ ≤ Ideal.absNorm 𝔭 ^ k :=
              Nat.pow_le_pow_right (by omega) hk1
          _ = n := hk
      exact hxnot ⟨hx.1, hx.2.1, hNle⟩
    · simp [h]

/-- Inner-sum identity: summing the `Λ_K` indicator over `n ≤ x`
counts, for each prime ideal `𝔭`, the exponents `e ≥ 1` with `N𝔭^e ≤ x`. -/
theorem sum_Icc_indicator_eq {x : ℕ} {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭.IsPrime)
    (h𝔭0 : 𝔭 ≠ ⊥) :
    (∑ n ∈ Finset.Icc 0 x,
      if ∃ k, 1 ≤ k ∧ Ideal.absNorm 𝔭 ^ k = n then Real.log (Ideal.absNorm 𝔭) else 0) =
      ∑ _e ∈ Finset.Icc 1 (Nat.log (Ideal.absNorm 𝔭) x), Real.log (Ideal.absNorm 𝔭) := by
  have hN2 : 2 ≤ Ideal.absNorm 𝔭 := absNorm_prime_ge_two K h𝔭 h𝔭0
  have hfilter : (Finset.Icc 0 x).filter
        (fun n => ∃ k, 1 ≤ k ∧ Ideal.absNorm 𝔭 ^ k = n) =
      (Finset.Icc 1 (Nat.log (Ideal.absNorm 𝔭) x)).image (fun e => Ideal.absNorm 𝔭 ^ e) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨-, hnx⟩, k, hk1, hk⟩
      refine ⟨k, ⟨hk1, ?_⟩, hk⟩
      exact Nat.le_log_of_pow_le (by omega) (hk ▸ hnx)
    · rintro ⟨e, ⟨he1, he2⟩, rfl⟩
      have hx0 : x ≠ 0 := by
        intro hx0
        rw [hx0] at he2
        simp at he2
        omega
      have hle : Ideal.absNorm 𝔭 ^ e ≤ x :=
        (Nat.le_log_iff_pow_le (by omega) hx0).mp he2
      exact ⟨⟨Nat.zero_le _, hle⟩, e, he1, rfl⟩
  calc (∑ n ∈ Finset.Icc 0 x,
        if ∃ k, 1 ≤ k ∧ Ideal.absNorm 𝔭 ^ k = n then Real.log (Ideal.absNorm 𝔭) else 0)
      = ∑ n ∈ (Finset.Icc 0 x).filter
          (fun n => ∃ k, 1 ≤ k ∧ Ideal.absNorm 𝔭 ^ k = n), Real.log (Ideal.absNorm 𝔭) :=
        (Finset.sum_filter _ _).symm
    _ = ∑ n ∈ (Finset.Icc 1 (Nat.log (Ideal.absNorm 𝔭) x)).image
          (fun e => Ideal.absNorm 𝔭 ^ e), Real.log (Ideal.absNorm 𝔭) := by rw [hfilter]
    _ = ∑ e ∈ Finset.Icc 1 (Nat.log (Ideal.absNorm 𝔭) x),
          Real.log (Ideal.absNorm 𝔭) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact Nat.pow_right_injective hN2 hab

/-- `ψ_K(x) = Σ_{n ≤ x} Λ_K(n)`: the Phase 44 `psiK` is the summatory
function of `Λ_K`. -/
theorem psiK_eq_sum_LambdaK (x : ℕ) :
    psiK K x = ∑ n ∈ Finset.Icc 0 x, LambdaK K n := by
  unfold psiK
  calc (∑ 𝔭 ∈ primeIdealsLe K x,
        ∑ e ∈ Finset.Icc 1 (Nat.log (Ideal.absNorm 𝔭) x), Real.log (Ideal.absNorm 𝔭))
      = ∑ 𝔭 ∈ primeIdealsLe K x, ∑ n ∈ Finset.Icc 0 x,
          if ∃ k, 1 ≤ k ∧ Ideal.absNorm 𝔭 ^ k = n then Real.log (Ideal.absNorm 𝔭) else 0 := by
        apply Finset.sum_congr rfl
        intro 𝔭 h𝔭
        obtain ⟨hprime, hnebot, -⟩ := (mem_primeIdealsLe K).mp h𝔭
        exact (sum_Icc_indicator_eq K hprime hnebot).symm
    _ = ∑ n ∈ Finset.Icc 0 x, ∑ 𝔭 ∈ primeIdealsLe K x,
          if ∃ k, 1 ≤ k ∧ Ideal.absNorm 𝔭 ^ k = n then Real.log (Ideal.absNorm 𝔭) else 0 :=
        Finset.sum_comm
    _ = ∑ n ∈ Finset.Icc 0 x, LambdaK K n := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [Finset.mem_Icc] at hn
        exact (LambdaK_eq_sum_primeLe K hn.2).symm

/-- **Pointwise Chebyshev bound** (Phase 44 (iv)):
`Λ_K(n) ≤ [K:ℚ] · Λ(n)`.  If `Λ_K(n) ≠ 0` then `n = p^(jk)` for the
rational prime `p` below any contributing prime ideal, every
contributing `𝔭` lies over `p` with `log N𝔭 = f_𝔭 log p`, and
`Σ f_𝔭 ≤ Σ e_𝔭 f_𝔭 = [K:ℚ]` (Phase 45 `sum_ef_eq_finrank`). -/
theorem LambdaK_le_finrank_mul_vonMangoldt (n : ℕ) :
    LambdaK K n ≤
      (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n := by
  by_cases hex : ∃ 𝔭 ∈ primeIdealsLe K n, ∃ k, 1 ≤ k ∧ Ideal.absNorm 𝔭 ^ k = n
  · obtain ⟨𝔭0, h𝔭0mem, k0, hk01, hk0⟩ := hex
    obtain ⟨h𝔭0prime, h𝔭0ne, -⟩ := (mem_primeIdealsLe K).mp h𝔭0mem
    haveI : 𝔭0.IsMaximal := h𝔭0prime.isMaximal h𝔭0ne
    obtain ⟨p0, j0, hj0pos, hp0mem, hp0prime, hN0⟩ :=
      Ideal.exists_prime_and_absNorm_eq_pow 𝔭0
    have hn_eq : n = p0 ^ (j0 * k0) := by
      rw [← hk0, hN0, ← pow_mul]
    have hΛn : ArithmeticFunction.vonMangoldt n = Real.log (p0 : ℝ) := by
      rw [hn_eq, ArithmeticFunction.vonMangoldt_apply_pow
        (Nat.mul_ne_zero hj0pos.ne' (by omega : k0 ≠ 0)),
        ArithmeticFunction.vonMangoldt_apply_prime hp0prime]
    -- Key computation for each contributing prime ideal.
    have key : ∀ 𝔭 ∈ (primeIdealsLe K n).filter
          (fun 𝔭 => ∃ k, 1 ≤ k ∧ Ideal.absNorm 𝔭 ^ k = n),
        Ideal.absNorm 𝔭 = p0 ^ (𝔭.inertiaDeg ℤ) ∧
          𝔭 ∈ primesOverFinsetP K p0 hp0prime := by
      intro 𝔭 h𝔭
      rw [Finset.mem_filter] at h𝔭
      obtain ⟨h𝔭mem, k, hk1, hk⟩ := h𝔭
      obtain ⟨h𝔭prime, h𝔭ne, -⟩ := (mem_primeIdealsLe K).mp h𝔭mem
      haveI : 𝔭.IsMaximal := h𝔭prime.isMaximal h𝔭ne
      obtain ⟨p1, j1, hj1pos, hp1mem, hp1prime, hN1⟩ :=
        Ideal.exists_prime_and_absNorm_eq_pow 𝔭
      have hp1dvd : p1 ∣ n := by
        have h1 : p1 ∣ Ideal.absNorm 𝔭 := by
          rw [hN1]
          exact dvd_pow_self p1 hj1pos.ne'
        have h2 : Ideal.absNorm 𝔭 ∣ n := by
          rw [← hk]
          exact dvd_pow_self _ (by omega : k ≠ 0)
        exact dvd_trans h1 h2
      have hp1eq : p1 = p0 := by
        rw [hn_eq] at hp1dvd
        exact (Nat.prime_dvd_prime_iff_eq hp1prime hp0prime).mp
          (hp1prime.dvd_of_dvd_pow hp1dvd)
      have hp0mem𝔭 : (p0 : 𝓞 K) ∈ 𝔭 := hp1eq ▸ hp1mem
      have hlies : 𝔭.LiesOver (Ideal.span {(p0 : ℤ)}) :=
        (mem_liesOver_span_iff K hp0prime h𝔭prime).mpr hp0mem𝔭
      haveI := hlies
      haveI := h𝔭prime
      refine ⟨?_, (mem_primesOverFinsetP_iff K hp0prime).mpr ⟨h𝔭prime, hlies⟩⟩
      exact absNorm_eq_pow_inertiaDeg_of_mem K hp0prime
        ((mem_primesOverFinsetP_iff K hp0prime).mpr ⟨h𝔭prime, hlies⟩)
    have hlogp : 0 ≤ Real.log (p0 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp0prime.one_le)
    have hΛK_eq : LambdaK K n =
        ∑ 𝔭 ∈ (primeIdealsLe K n).filter
          (fun 𝔭 => ∃ k, 1 ≤ k ∧ Ideal.absNorm 𝔭 ^ k = n),
          (𝔭.inertiaDeg ℤ : ℝ) * Real.log (p0 : ℝ) := by
      unfold LambdaK
      rw [← Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro 𝔭 h𝔭
      rw [Finset.mem_filter] at h𝔭
      rw [(key 𝔭 (Finset.mem_filter.mpr h𝔭)).1, Nat.cast_pow, Real.log_pow]
    rw [hΛK_eq, hΛn]
    haveI : Fintype ((Ideal.span {(p0 : ℤ)}).primesOver (𝓞 K)) :=
      fintypePrimesOverSpanInt K p0
    have hsumfin : (∑ 𝔭 ∈ primesOverFinsetP K p0 hp0prime,
          ((𝔭.ramificationIdx ℤ * 𝔭.inertiaDeg ℤ : ℕ) : ℝ)) =
        (Module.finrank ℚ K : ℝ) := by
      have h1 : (∑ 𝔭 ∈ primesOverFinsetP K p0 hp0prime,
            ((𝔭.ramificationIdx ℤ * 𝔭.inertiaDeg ℤ : ℕ) : ℝ)) =
          ∑ q : (primesOverFinsetP K p0 hp0prime),
            ((q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ : ℕ) : ℝ) :=
        (Finset.sum_attach _ _).symm
      rw [h1]
      have hequiv : (∑ q : (primesOverFinsetP K p0 hp0prime),
            ((q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ : ℕ) : ℝ)) =
          ∑ q : (Ideal.span {(p0 : ℤ)}).primesOver (𝓞 K),
            ((q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ : ℕ) : ℝ) :=
        Equiv.sum_comp
          (Equiv.subtypeEquivRight
            (fun 𝔭 => mem_primesOverFinsetP_iff K hp0prime (𝔭 := 𝔭)))
          (fun q : (Ideal.span {(p0 : ℤ)}).primesOver (𝓞 K) =>
            ((q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ : ℕ) : ℝ))
      rw [hequiv, ← Nat.cast_sum, sum_ef_eq_finrank K p0 hp0prime]
    calc (∑ 𝔭 ∈ (primeIdealsLe K n).filter
            (fun 𝔭 => ∃ k, 1 ≤ k ∧ Ideal.absNorm 𝔭 ^ k = n),
            (𝔭.inertiaDeg ℤ : ℝ) * Real.log (p0 : ℝ))
        ≤ ∑ 𝔭 ∈ primesOverFinsetP K p0 hp0prime,
            (𝔭.inertiaDeg ℤ : ℝ) * Real.log (p0 : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro 𝔭 h𝔭
            exact (key 𝔭 h𝔭).2
          · intro 𝔭 _ _
            exact mul_nonneg (Nat.cast_nonneg _) hlogp
      _ ≤ ∑ 𝔭 ∈ primesOverFinsetP K p0 hp0prime,
            ((𝔭.ramificationIdx ℤ * 𝔭.inertiaDeg ℤ : ℕ) : ℝ) * Real.log (p0 : ℝ) := by
          apply Finset.sum_le_sum
          intro 𝔭 h𝔭
          obtain ⟨h𝔭prime, hlies⟩ := (mem_primesOverFinsetP_iff K hp0prime).mp h𝔭
          haveI := hlies
          haveI := h𝔭prime
          have he : 0 < 𝔭.ramificationIdx ℤ := 𝔭.ramificationIdx_pos ℤ
          have hle : (𝔭.inertiaDeg ℤ : ℝ) ≤
              ((𝔭.ramificationIdx ℤ * 𝔭.inertiaDeg ℤ : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_mul_of_pos_left _ he
          exact mul_le_mul_of_nonneg_right hle hlogp
      _ = (Module.finrank ℚ K : ℝ) * Real.log (p0 : ℝ) := by
          rw [← Finset.sum_mul, hsumfin]
  · have h0 : LambdaK K n = 0 := by
      unfold LambdaK
      apply Finset.sum_eq_zero
      intro 𝔭 h𝔭
      have hnex : ¬∃ k, 1 ≤ k ∧ Ideal.absNorm 𝔭 ^ k = n :=
        fun hP => hex ⟨𝔭, h𝔭, hP⟩
      rw [ite_eq_right hnex]
    rw [h0]
    exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg

/-- Summed Chebyshev bound in the exact shape of Wiener–Ikehara's
`bound` hypothesis: `Σ_{i < N} Λ_K(i) ≤ C·N` with
`C = [K:ℚ]·(log 4 + 4)`. -/
theorem sum_range_LambdaK_le (N : ℕ) :
    ∑ i ∈ Finset.range N, LambdaK K i ≤
      ((Module.finrank ℚ K : ℝ) * (Real.log 4 + 4)) * (N : ℝ) := by
  have hd : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  calc ∑ i ∈ Finset.range N, LambdaK K i
      ≤ ∑ i ∈ Finset.range N,
          (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt i :=
        Finset.sum_le_sum fun i _ => LambdaK_le_finrank_mul_vonMangoldt K i
    _ = (Module.finrank ℚ K : ℝ) *
          ∑ i ∈ Finset.range N, ArithmeticFunction.vonMangoldt i := by
        rw [Finset.mul_sum]
    _ ≤ (Module.finrank ℚ K : ℝ) * ((Real.log 4 + 4) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (Chebyshev.sum_range_vonMangoldt_le N) hd
    _ = ((Module.finrank ℚ K : ℝ) * (Real.log 4 + 4)) * (N : ℝ) := by ring

/-! ## Analytic preliminaries for `ζ_K` on `Re s > 1` -/

theorem norm_absNorm_cpow_heightOne {s : ℂ} (hs : 1 < s.re)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ =
      ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) ∧
      ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
  have hge2 : 2 ≤ Ideal.absNorm v.asIdeal :=
    absNorm_prime_ge_two K v.isPrime v.ne_bot
  have hnorm : ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ =
      ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) := by
    have hcast : (((Ideal.absNorm v.asIdeal : ℕ)) : ℂ) =
        ((Ideal.absNorm v.asIdeal : ℝ) : ℂ) := by norm_cast
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos
      (show (0 : ℝ) < ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) by
        exact_mod_cast (show 0 < Ideal.absNorm v.asIdeal by omega)),
      Complex.neg_re]
  refine ⟨hnorm, ?_⟩
  rw [hnorm]
  calc ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re)
      ≤ ((2 : ℕ) : ℝ) ^ (-s.re) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num)]
        apply inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hge2) (by linarith)
    _ ≤ ((2 : ℕ) : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 1 / 2 := by norm_num [Real.rpow_neg_one]

/-- `LSeriesSummable` for the ideal-counting sequence at `Re s > 1`
(Phase 46 `summable_norm_idealCount_term`). -/
theorem lseriesSummable_idealCount {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => idealCount K n) s := by
  have h := summable_norm_idealCount_term K hs
  rw [LSeriesSummable]
  refine summable_norm_iff.mp (h.congr (fun n => ?_))
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term_zero]
  · simp [LSeries.term_of_ne_zero hn, hn, div_eq_mul_inv, Complex.cpow_neg]

/-- The abscissa of absolute convergence of the ideal-counting
sequence is `≤ 1`. -/
theorem abscissaOfAbsConv_idealCount_le_one :
    LSeries.abscissaOfAbsConv (fun n : ℕ => idealCount K n) ≤ 1 := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro y hy
  exact lseriesSummable_idealCount K (s := (y : ℂ)) (by simpa using hy)

/-- `dedekindZeta K` is differentiable at every `s` with `Re s > 1`. -/
theorem differentiableAt_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (NumberField.dedekindZeta K) s := by
  have habs : LSeries.abscissaOfAbsConv (fun n : ℕ => idealCount K n) < s.re :=
    lt_of_le_of_lt (abscissaOfAbsConv_idealCount_le_one K) (by exact_mod_cast hs)
  have h := (LSeries_hasDerivAt habs).differentiableAt
  unfold NumberField.dedekindZeta
  exact h

/-- `ζ_K(s) ≠ 0` for `Re s > 1`, from the Phase 53 Euler product. -/
theorem dedekindZeta_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K s ≠ 0 := by
  rw [dedekindZeta_eq_eulerProduct_primeIdeals K hs]
  have hnormhalf : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 2 :=
    fun v => (norm_absNorm_cpow_heightOne K hs v).2
  have h1sub : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (1 : ℂ) - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) ≠ 0 := by
    intro v hv
    have h1 : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) = 1 := by
      have := sub_eq_zero.mp hv
      exact this.symm
    have hle := hnormhalf v
    rw [h1] at hle
    norm_num at hle
  have hfactor : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹ =
        1 + ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) *
          (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹ := by
    intro v
    have hz : (1 : ℂ) - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) ≠ 0 := h1sub v
    calc (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹
        = ((((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) +
            (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))) *
          (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹ := by
          rw [show (((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) +
              (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) = (1 : ℂ) by ring, one_mul]
      _ = 1 + ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) *
            (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹ := by
          rw [add_mul, mul_inv_cancel₀ hz, add_comm]
  rw [tprod_congr hfactor]
  apply tprod_one_add_ne_zero_of_summable
  · intro v
    rw [← hfactor v]
    exact inv_ne_zero (h1sub v)
  · -- summability of the norms, bounded by `2 * Nv^{-Re s}`
    have hbound : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) *
          (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹‖ ≤
          2 * ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) := by
      intro v
      have hinv : ‖(1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹‖ ≤ 2 := by
        have hhalf := hnormhalf v
        have h1 : (0 : ℝ) < 1 - ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ := by
          linarith
        have h2 : (1 : ℝ) - ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ ≤
            ‖(1 : ℂ) - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ := by
          have h := norm_sub_norm_le (1 : ℂ) (((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))
          simpa using h
        calc ‖(1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹‖
            = ‖(1 : ℂ) - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖⁻¹ := norm_inv _
          _ ≤ (1 - ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖)⁻¹ :=
              inv_anti₀ h1 h2
          _ ≤ 2 := by
              rw [inv_le_iff_one_le_mul₀ h1]
              linarith
      calc ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) *
            (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹‖
          = ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ *
              ‖(1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹‖ := norm_mul _ _
        _ ≤ ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ * 2 :=
            mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
        _ = 2 * ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) := by
            rw [(norm_absNorm_cpow_heightOne K hs v).1]; ring
    exact Summable.of_nonneg_of_le (fun v => norm_nonneg _)
      (fun v => hbound v) ((summable_norm_heightOne K hs).mul_left 2)

/-! ## The logarithmic-derivative identity for `Λ_K` (Phase 44 (iv))

Proof route: `ζ_K(s) = exp(LSeries b s)` for `Re s > 1`, where
`b(n) = Λ_K(n) / log n`, via the Phase 53 Euler product and
`-log(1-z) = Σ_k z^{k+1}/(k+1)` regrouped by `n = N𝔭^{k+1}`;
then `deriv` of the `L`-series (`LSeries_deriv`) gives
`ζ_K'/ζ_K = deriv(LSeries b)/exp(LSeries b) = -LSeries Λ_K`,
since `logMul b = Λ_K`. -/

theorem LambdaK_zero : LambdaK K 0 = 0 := by
  unfold LambdaK
  apply Finset.sum_eq_zero
  intro 𝔭 h𝔭
  obtain ⟨hprime, hnebot, hle⟩ := (mem_primeIdealsLe K).mp h𝔭
  have hN2 : 2 ≤ Ideal.absNorm 𝔭 := absNorm_prime_ge_two K hprime hnebot
  omega

theorem LambdaK_one : LambdaK K 1 = 0 := by
  unfold LambdaK
  apply Finset.sum_eq_zero
  intro 𝔭 h𝔭
  obtain ⟨hprime, hnebot, -⟩ := (mem_primeIdealsLe K).mp h𝔭
  have hN2 : 2 ≤ Ideal.absNorm 𝔭 := absNorm_prime_ge_two K hprime hnebot
  rw [ite_eq_right]
  rintro ⟨k, hk1, hk⟩
  have hle : Ideal.absNorm 𝔭 ≤ Ideal.absNorm 𝔭 ^ k := by
    calc Ideal.absNorm 𝔭 = Ideal.absNorm 𝔭 ^ 1 := (pow_one _).symm
      _ ≤ Ideal.absNorm 𝔭 ^ k := Nat.pow_le_pow_right (by omega) hk1
  omega

theorem one_sub_absNorm_cpow_ne_zero {s : ℂ} (hs : 1 < s.re)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (1 : ℂ) - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) ≠ 0 := by
  intro hv
  have h1 : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) = 1 :=
    (sub_eq_zero.mp hv).symm
  have hle := (norm_absNorm_cpow_heightOne K hs v).2
  rw [h1] at hle
  norm_num at hle

theorem summable_absNorm_cpow_heightOne {s : ℂ} (hs : 1 < s.re) :
    Summable (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
      ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
  refine summable_norm_iff.mp ?_
  exact (summable_norm_heightOne K hs).congr
    (fun v => (norm_absNorm_cpow_heightOne K hs v).1.symm)

/-- `b(n) = Λ_K(n) / log n` (complex-valued, junk `0` at `n = 0, 1`
since `Λ_K` vanishes there). -/
noncomputable def LambdaKOverLog (n : ℕ) : ℂ :=
  ((LambdaK K n : ℝ) : ℂ) / Complex.log (n : ℂ)

/-- Prime-power term `(N𝔭^{-s})^{k+1} / (k+1)` over pairs
`(𝔭, k)` (height-one prime, `k : ℕ`). -/
noncomputable def primePowTerm (s : ℂ) (p : Σ _v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ℕ) : ℂ :=
  (((Ideal.absNorm p.1.asIdeal : ℕ) : ℂ) ^ (-s)) ^ (p.2 + 1) / ((p.2 + 1 : ℕ) : ℂ)

/-- Norm of a prime power: `N𝔭^{k+1}`. -/
noncomputable def primePowNorm (p : Σ _v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ℕ) : ℕ :=
  Ideal.absNorm p.1.asIdeal ^ (p.2 + 1)

theorem LambdaK_eq_sum_filter (n : ℕ) :
    LambdaK K n = ∑ 𝔭 ∈ (primeIdealsLe K n).filter
      (fun 𝔭 => ∃ k, 1 ≤ k ∧ Ideal.absNorm 𝔭 ^ k = n), Real.log (Ideal.absNorm 𝔭) := by
  unfold LambdaK
  exact (Finset.sum_filter _ _).symm

theorem primePowNorm_ge_two (p : Σ _v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ℕ) :
    2 ≤ primePowNorm K p := by
  have hN2 : 2 ≤ Ideal.absNorm p.1.asIdeal :=
    absNorm_prime_ge_two K p.1.isPrime p.1.ne_bot
  unfold primePowNorm
  calc (2 : ℕ) ≤ Ideal.absNorm p.1.asIdeal := hN2
    _ = Ideal.absNorm p.1.asIdeal ^ 1 := (pow_one _).symm
    _ ≤ Ideal.absNorm p.1.asIdeal ^ (p.2 + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.succ_pos _)

/-- **Fiber computation**: summing the prime-power terms over the
fiber `N𝔭^{k+1} = n` gives the `n`-th term of `LSeries (Λ_K / log)`. -/
theorem tsum_fiber_primePowTerm {s : ℂ} (n : ℕ) :
    (∑' b : {b // primePowNorm K b = n}, primePowTerm K s b.1) =
      LSeries.term (LambdaKOverLog K) s n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · haveI : IsEmpty {b // primePowNorm K b = 0} :=
      ⟨fun b => by have h := primePowNorm_ge_two K b.1; omega⟩
    simp [LSeries.term_zero]
  rcases eq_or_ne n 1 with rfl | hn1
  · haveI : IsEmpty {b // primePowNorm K b = 1} :=
      ⟨fun b => by have h := primePowNorm_ge_two K b.1; have h2 := b.2; omega⟩
    simp [LSeries.term_of_ne_zero (show (1 : ℕ) ≠ 0 by norm_num), LambdaKOverLog,
      LambdaK_one K]
  have hn2 : 2 ≤ n := by omega
  set S := (primeIdealsLe K n).filter
    (fun 𝔭 => ∃ k, 1 ≤ k ∧ Ideal.absNorm 𝔭 ^ k = n) with hSdef
  have hmemS : ∀ 𝔭 : Ideal (𝓞 K), 𝔭 ∈ S ↔
      𝔭 ∈ primeIdealsLe K n ∧ ∃ k, 1 ≤ k ∧ Ideal.absNorm 𝔭 ^ k = n :=
    fun 𝔭 => Finset.mem_filter
  -- chosen exponent for each `𝔭 ∈ S`
  have hexp : ∀ x : S, ∃ m, 1 ≤ m ∧ Ideal.absNorm x.1 ^ m = n :=
    fun x => (Finset.mem_filter.mp x.2).2
  choose m hm1 hm using hexp
  have hprime_of_mem : ∀ x : S, x.1.IsPrime ∧ x.1 ≠ ⊥ ∧ Ideal.absNorm x.1 ≤ n := by
    intro x
    exact (mem_primeIdealsLe K).mp (Finset.mem_filter.mp x.2).1
  -- membership facts for elements of the fiber
  have hmem1 : ∀ b : {b // primePowNorm K b = n},
      b.1.1.asIdeal ∈ primeIdealsLe K n := by
    intro b
    rw [mem_primeIdealsLe]
    refine ⟨b.1.1.isPrime, b.1.1.ne_bot, ?_⟩
    have hN2 : 2 ≤ Ideal.absNorm b.1.1.asIdeal :=
      absNorm_prime_ge_two K b.1.1.isPrime b.1.1.ne_bot
    have hb2 := b.2
    have hle : Ideal.absNorm b.1.1.asIdeal ≤ primePowNorm K b.1 := by
      unfold primePowNorm
      calc Ideal.absNorm b.1.1.asIdeal = Ideal.absNorm b.1.1.asIdeal ^ 1 :=
            (pow_one _).symm
        _ ≤ Ideal.absNorm b.1.1.asIdeal ^ (b.1.2 + 1) :=
            Nat.pow_le_pow_right (by omega) (Nat.succ_pos _)
    omega
  have hmem2 : ∀ b : {b // primePowNorm K b = n},
      b.1.2 + 1 ∈ Finset.Icc 1 n := by
    intro b
    rw [Finset.mem_Icc]
    have hN2 : 2 ≤ Ideal.absNorm b.1.1.asIdeal :=
      absNorm_prime_ge_two K b.1.1.isPrime b.1.1.ne_bot
    have hb2 := b.2
    have h2pow : 2 ^ (b.1.2 + 1) ≤ n := by
      have hle : 2 ^ (b.1.2 + 1) ≤ primePowNorm K b.1 := by
        unfold primePowNorm
        exact Nat.pow_le_pow_left hN2 _
      omega
    have hklt : b.1.2 + 1 < 2 ^ (b.1.2 + 1) := Nat.lt_two_pow_self
    omega
  -- finite fiber
  have hfin : Finite {b // primePowNorm K b = n} := by
    apply Finite.of_injective
      (f := fun b : {b // primePowNorm K b = n} =>
        ((⟨b.1.1.asIdeal, hmem1 b⟩ : ↥(primeIdealsLe K n)),
          (⟨b.1.2 + 1, hmem2 b⟩ : ↥(Finset.Icc 1 n))))
    intro a b hab
    have h1 : a.1.1.asIdeal = b.1.1.asIdeal := congrArg (fun p => p.1.1) hab
    have h2 : a.1.2 + 1 = b.1.2 + 1 := congrArg (fun p => p.2.1) hab
    apply Subtype.ext
    apply Sigma.ext_iff.mpr
    exact ⟨IsDedekindDomain.HeightOneSpectrum.ext h1,
      heq_of_eq (Nat.succ.inj h2)⟩
  haveI : Fintype {b // primePowNorm K b = n} := Fintype.ofFinite _
  -- equivalence between the fiber and `S`
  set e : S ≃ {b // primePowNorm K b = n} := {
    toFun := fun x => ⟨⟨⟨x.1, (hprime_of_mem x).1, (hprime_of_mem x).2.1⟩, m x - 1⟩, by
      unfold primePowNorm
      rw [Nat.sub_add_cancel (hm1 x)]
      exact hm x⟩
    invFun := fun b => ⟨b.1.1.asIdeal,
      Finset.mem_filter.mpr ⟨hmem1 b, b.1.2 + 1, Nat.succ_pos _, b.2⟩⟩
    left_inv := fun x => rfl
    right_inv := fun b => by
      apply Subtype.ext
      apply Sigma.ext_iff.mpr
      refine ⟨IsDedekindDomain.HeightOneSpectrum.ext rfl, ?_⟩
      apply heq_of_eq
      show m ⟨b.1.1.asIdeal,
          Finset.mem_filter.mpr ⟨hmem1 b, b.1.2 + 1, Nat.succ_pos _, b.2⟩⟩ - 1 = b.1.2
      have hN2 : 2 ≤ Ideal.absNorm b.1.1.asIdeal :=
        absNorm_prime_ge_two K b.1.1.isPrime b.1.1.ne_bot
      have heq : m ⟨b.1.1.asIdeal,
            Finset.mem_filter.mpr ⟨hmem1 b, b.1.2 + 1, Nat.succ_pos _, b.2⟩⟩ =
          b.1.2 + 1 := by
        apply Nat.pow_right_injective hN2
        have e1 := hm ⟨b.1.1.asIdeal,
          Finset.mem_filter.mpr ⟨hmem1 b, b.1.2 + 1, Nat.succ_pos _, b.2⟩⟩
        have e2 := b.2
        unfold primePowNorm at e2
        exact e1.trans e2.symm
      have hge := hm1 ⟨b.1.1.asIdeal,
        Finset.mem_filter.mpr ⟨hmem1 b, b.1.2 + 1, Nat.succ_pos _, b.2⟩⟩
      omega } with hedef
  have hsum_eq : (∑' b : {b // primePowNorm K b = n}, primePowTerm K s b.1) =
      ∑ x : S, primePowTerm K s (e x).1 := by
    rw [tsum_fintype]
    exact (Equiv.sum_comp e (fun b : {b // primePowNorm K b = n} =>
      primePowTerm K s b.1)).symm
  have hterm : ∀ x : S, primePowTerm K s (e x).1 = ((n : ℂ) ^ (-s)) / ((m x : ℕ) : ℂ) := by
    intro x
    unfold primePowTerm
    have he_fst : (e x).1.1.asIdeal = x.1 := rfl
    have he_snd : (e x).1.2 = m x - 1 := rfl
    rw [he_fst, he_snd, Nat.sub_add_cancel (hm1 x), ← Complex.cpow_nat_mul,
      Complex.natCast_cpow_natCast_mul, ← Nat.cast_pow, hm x]
  have hRHS : LSeries.term (LambdaKOverLog K) s n =
      ((n : ℂ) ^ (-s)) * (((LambdaK K n : ℝ) : ℂ) / Complex.log (n : ℂ)) := by
    rw [LSeries.term_of_ne_zero hn0]
    unfold LambdaKOverLog
    rw [Complex.cpow_neg]
    ring
  have hterm2 : ∀ x : S, (((m x : ℕ) : ℂ))⁻¹ =
      ((Real.log (Ideal.absNorm x.1 : ℕ) : ℝ) : ℂ) / Complex.log (n : ℂ) := by
    intro x
    have hN2 : 2 ≤ Ideal.absNorm x.1 :=
      absNorm_prime_ge_two K (hprime_of_mem x).1 (hprime_of_mem x).2.1
    have hlogcast : ∀ a : ℕ, Complex.log (a : ℂ) = ((Real.log (a : ℝ)) : ℂ) := by
      intro a
      rw [show ((a : ℕ) : ℂ) = (((a : ℕ) : ℝ) : ℂ) by norm_cast,
        ← Complex.ofReal_log (show (0 : ℝ) ≤ (a : ℝ) by positivity)]
    have hlogn : Complex.log (n : ℂ) =
        ((m x : ℕ) : ℂ) * ((Real.log (Ideal.absNorm x.1 : ℕ) : ℝ) : ℂ) := by
      rw [hlogcast n, ← hm x, Nat.cast_pow, Real.log_pow]
      push_cast
      ring
    have hmne : (((m x : ℕ) : ℂ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (show m x ≠ 0 by have h := hm1 x; omega)
    have hlogne : ((Real.log (Ideal.absNorm x.1 : ℕ) : ℝ) : ℂ) ≠ 0 := by
      have hpos : 0 < Real.log (Ideal.absNorm x.1 : ℕ) :=
        Real.log_pos (by exact_mod_cast hN2)
      exact_mod_cast hpos.ne'
    rw [hlogn]
    field_simp
  have hsum_inv : (∑ x : S, (((m x : ℕ) : ℂ))⁻¹) =
      ((LambdaK K n : ℝ) : ℂ) / Complex.log (n : ℂ) := by
    calc (∑ x : S, (((m x : ℕ) : ℂ))⁻¹)
        = ∑ x : S, ((Real.log (Ideal.absNorm x.1 : ℕ) : ℝ) : ℂ) /
            Complex.log (n : ℂ) :=
          Finset.sum_congr rfl (fun x _ => hterm2 x)
      _ = ∑ 𝔭 ∈ S, ((Real.log (Ideal.absNorm 𝔭 : ℕ) : ℝ) : ℂ) /
            Complex.log (n : ℂ) :=
          Finset.sum_coe_sort S
            (fun 𝔭 => ((Real.log (Ideal.absNorm 𝔭 : ℕ) : ℝ) : ℂ) /
              Complex.log (n : ℂ))
      _ = (∑ 𝔭 ∈ S, ((Real.log (Ideal.absNorm 𝔭 : ℕ) : ℝ) : ℂ)) /
            Complex.log (n : ℂ) := (Finset.sum_div _ _ _).symm
      _ = ((LambdaK K n : ℝ) : ℂ) / Complex.log (n : ℂ) := by
          rw [hSdef, LambdaK_eq_sum_filter K n]
          push_cast
          rfl
  rw [hsum_eq]
  simp only [hterm]
  rw [hRHS]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.mul_sum, hsum_inv]
  simp only [div_eq_mul_inv]

theorem summable_primePowTerm {s : ℂ} (hs : 1 < s.re) :
    Summable (primePowTerm K s) := by
  have hbound : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ),
      ‖primePowTerm K s ⟨v, k⟩‖ ≤ ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ ^ (k + 1) := by
    intro v k
    unfold primePowTerm
    rw [norm_div, norm_pow]
    have hnormcast : ‖(((k + 1 : ℕ)) : ℂ)‖ = ((k + 1 : ℕ) : ℝ) :=
      Complex.norm_natCast _
    rw [hnormcast]
    exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos k)
  have hgeom : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      Summable (fun k : ℕ => ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ ^ (k + 1)) := by
    intro v
    have hr : ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ < 1 :=
      lt_of_le_of_lt (norm_absNorm_cpow_heightOne K hs v).2 (by norm_num)
    have heq : (fun k : ℕ => ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ ^ (k + 1)) =
        fun k : ℕ => ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ *
          ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ ^ k :=
      funext fun k => by rw [pow_succ']
    rw [heq]
    exact (summable_geometric_of_lt_one (norm_nonneg _) hr).mul_left _
  have hfib : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      Summable (fun k : ℕ => ‖primePowTerm K s ⟨v, k⟩‖) :=
    fun v => Summable.of_nonneg_of_le (fun k => norm_nonneg _) (hbound v) (hgeom v)
  refine summable_norm_iff.mp ?_
  rw [summable_sigma_of_nonneg (fun p => norm_nonneg _)]
  refine ⟨hfib, ?_⟩
  refine Summable.of_nonneg_of_le (fun v => tsum_nonneg (fun k => norm_nonneg _)) ?_
    ((summable_norm_heightOne K hs).mul_left 2)
  intro v
  have hr_eq : ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ =
      ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) :=
    (norm_absNorm_cpow_heightOne K hs v).1
  have hrhalf : ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 2 :=
    (norm_absNorm_cpow_heightOne K hs v).2
  have hrnn : 0 ≤ ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ := norm_nonneg _
  have hr1 : ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ < 1 :=
    lt_of_le_of_lt hrhalf (by norm_num)
  calc (∑' k : ℕ, ‖primePowTerm K s ⟨v, k⟩‖)
      ≤ ∑' k : ℕ, ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ ^ (k + 1) :=
        Summable.tsum_le_tsum (hbound v) (hfib v) (hgeom v)
    _ = ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ *
          ∑' k : ℕ, ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ ^ k := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro k
        rw [pow_succ']
    _ = ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ *
          (1 - ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖)⁻¹ := by
        rw [tsum_geometric_of_lt_one hrnn hr1]
    _ ≤ 2 * ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) := by
        have hinv : (1 - ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖)⁻¹ ≤ 2 := by
          rw [inv_le_iff_one_le_mul₀ (by linarith : (0 : ℝ) <
            1 - ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖)]
          linarith
        calc ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ *
              (1 - ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖)⁻¹
            ≤ ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ * 2 :=
              mul_le_mul_of_nonneg_left hinv hrnn
          _ = 2 * ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) := by
              rw [hr_eq]; ring

/-- `LSeries (Λ_K / log) s = ∑'_𝔭 −log(1 − N𝔭^{−s})` for `Re s > 1`:
Taylor expansion of `-log` regrouped by fibers `N𝔭^{k+1} = n`. -/
theorem lseries_LambdaKOverLog_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (LambdaKOverLog K) s =
      ∑' v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        -Complex.log (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
  have hsumm := summable_primePowTerm K hs
  have hfiber := hsumm.hasSum.tsum_fiberwise (primePowNorm K)
  unfold LSeries
  calc (∑' n : ℕ, LSeries.term (LambdaKOverLog K) s n)
      = ∑' n : ℕ, ∑' b : {b // primePowNorm K b = n}, primePowTerm K s b.1 :=
        tsum_congr (fun n => (tsum_fiber_primePowTerm K n).symm)
    _ = ∑' p : (Σ _v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ℕ),
          primePowTerm K s p := hfiber.tsum_eq
    _ = ∑' v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
          ∑' k : ℕ, primePowTerm K s ⟨v, k⟩ :=
        hsumm.tsum_sigma' (fun v => hsumm.sigma_factor v)
    _ = ∑' v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
          -Complex.log (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
        apply tsum_congr
        intro v
        have hlt : ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ < 1 :=
          lt_of_le_of_lt (norm_absNorm_cpow_heightOne K hs v).2 (by norm_num)
        refine (tsum_congr fun k => ?_).trans
          (Complex.hasSum_taylorSeries_neg_log' hlt).tsum_eq
        simp [primePowTerm]

/-- `ζ_K(s) = exp(LSeries (Λ_K/log) s)` for `Re s > 1`. -/
theorem exp_lseries_LambdaKOverLog_eq {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (LSeries (LambdaKOverLog K) s) =
      NumberField.dedekindZeta K s := by
  rw [lseries_LambdaKOverLog_eq K hs, dedekindZeta_eq_eulerProduct_primeIdeals K hs]
  have hsumm := summable_absNorm_cpow_heightOne K hs
  have hsumlog : Summable (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
      -Complex.log (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))) :=
    hsumm.clog_one_sub.neg
  rw [← hsumlog.hasSum.cexp.tprod_eq]
  apply tprod_congr
  intro v
  simp only [Function.comp_apply, Complex.exp_neg,
    Complex.exp_log (one_sub_absNorm_cpow_ne_zero K hs v)]

/-- `logMul (Λ_K/log) = Λ_K` (as complex sequences). -/
theorem logMul_LambdaKOverLog :
    LSeries.logMul (LambdaKOverLog K) = fun n : ℕ => ((LambdaK K n : ℝ) : ℂ) := by
  funext n
  by_cases hn : Complex.log (n : ℂ) = 0
  · have hcast : ((Real.log (n : ℝ)) : ℂ) = 0 := by
      have heq : Complex.log (n : ℂ) = ((Real.log (n : ℝ)) : ℂ) := by
        rw [show ((n : ℕ) : ℂ) = (((n : ℕ) : ℝ) : ℂ) by norm_cast,
          ← Complex.ofReal_log (show (0 : ℝ) ≤ (n : ℝ) by positivity)]
      rw [heq] at hn
      exact hn
    have hreal : Real.log (n : ℝ) = 0 := by exact_mod_cast hcast
    have hn01 : n = 0 ∨ n = 1 := by
      rcases Real.log_eq_zero.mp hreal with h | h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
      · exfalso
        have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
        linarith
    rcases hn01 with rfl | rfl
    · simp [LSeries.logMul, LambdaKOverLog, LambdaK_zero K]
    · simp [LSeries.logMul, LambdaKOverLog, LambdaK_one K]
  · unfold LSeries.logMul LambdaKOverLog
    rw [mul_div_cancel₀ _ hn]

/-- `LSeriesSummable` for `Λ_K` (complex) at `Re s > 1`, by comparison
with the rational von Mangoldt function via the pointwise bound. -/
theorem lseriesSummable_LambdaK {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => ((LambdaK K n : ℝ) : ℂ)) s := by
  have hΛ : LSeriesSummable (fun n : ℕ =>
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  refine summable_norm_iff.mp ?_
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_
    ((summable_norm_iff.mpr hΛ).mul_left (Module.finrank ℚ K : ℝ))
  intro n
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
      ← mul_div_assoc]
    have hpos : (0 : ℝ) < ‖((n : ℕ) : ℂ) ^ s‖ :=
      norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr
        (Or.inl (Nat.cast_ne_zero.mpr hn)))
    refine (div_le_div_iff_of_pos_right hpos).mpr ?_
    simp only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (LambdaK_nonneg K n), abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact LambdaK_le_finrank_mul_vonMangoldt K n

/-- The abscissa of absolute convergence of `Λ_K` (complex) is `≤ 1`. -/
theorem abscissaOfAbsConv_LambdaK_le_one :
    LSeries.abscissaOfAbsConv (fun n : ℕ => ((LambdaK K n : ℝ) : ℂ)) ≤ 1 := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro y hy
  exact lseriesSummable_LambdaK K (s := (y : ℂ)) (by simpa using hy)

/-! ## The named analytic inputs (continuation + nonvanishing OPEN;
log-derivative identity proved at the end of this file) -/

/-- Extension data for `(s − 1)ζ_K(s)` to the closed half-plane
`Re s ≥ 1`: a function `H` agreeing with `(s−1)·dedekindZeta K s`
for `Re s > 1`, continuous on `{Re s ≥ 1}` together with its
derivative, differentiable at every point of `{Re s ≥ 1}`, with
`H(1) = κ > 0`.  This is the `(s−1)ζ_K` form of the meromorphic
continuation of `ζ_K` with a simple pole at `s = 1`; formulating it
via `H` (rather than `ζ_K` itself) is what Wiener–Ikehara consumes,
since `−ζ_K'/ζ_K − 1/(s−1) = −H'/H` extends continuously across
`s = 1` (`H'/H = ζ_K'/ζ_K + 1/(s−1)`), for *every* `κ ≠ 0`. -/
def IsZetaKRightExtension (H : ℂ → ℂ) (κ : ℝ) : Prop :=
  (∀ s, 1 < s.re → H s = (s - 1) * NumberField.dedekindZeta K s) ∧
  ContinuousOn H {s | 1 ≤ s.re} ∧
  (∀ s, 1 ≤ s.re → DifferentiableAt ℂ H s) ∧
  ContinuousOn (deriv H) {s | 1 ≤ s.re} ∧
  H 1 = (κ : ℂ) ∧ 0 < κ

/-- **Continuation hypothesis for `ζ_K`** (Phase 44 (ii), OPEN):
`(s−1)ζ_K(s)` extends holomorphically across `{Re s ≥ 1}` with
value `κ > 0` at `s = 1`.  No such theorem exists in Mathlib. -/
def ZetaKContinuationHyp : Prop :=
  ∃ H κ, IsZetaKRightExtension K H κ

/-- **Nonvanishing hypothesis for `ζ_K`** (Phase 44 (iii), OPEN):
every right-half-plane extension `H` of `(s−1)ζ_K` is nonzero at
`1 + it`, `t ≠ 0` (equivalently the continued `ζ_K(1+it) ≠ 0`).
Extensions agree on `{Re s ≥ 1}` by the identity theorem/
continuity from `Re s > 1`, so the choice of `H` is immaterial. -/
def ZetaKNonvanishingHyp : Prop :=
  ∀ H κ, IsZetaKRightExtension K H κ →
    ∀ t : ℝ, t ≠ 0 → H (1 + (t : ℂ) * Complex.I) ≠ 0

/-- **Logarithmic-derivative identity** for `Λ_K` (Phase 44 (iv)):
`LSeries Λ_K = −ζ_K'/ζ_K` on `Re s > 1`.  **Proved in this file**
(`zetaKLogDerivHyp_proved`, via the Euler exp/log route); kept as a
named Prop because the Wiener–Ikehara assembly is naturally stated
against it. -/
def ZetaKLogDerivHyp : Prop :=
  ∀ s, 1 < s.re →
    LSeries (fun n : ℕ => ((LambdaK K n : ℝ) : ℂ)) s =
      -deriv (NumberField.dedekindZeta K) s / NumberField.dedekindZeta K s

/-! ## Wiener–Ikehara assembly -/

/-- **Assembly** (Phase 44 (iv)+(v)): continuation + nonvanishing +
the `Λ_K` log-derivative identity imply the prime ideal theorem,
via `WienerIkehara.tendsto_sum_div` with `A = 1` (residue of
`−ζ_K'/ζ_K` at its simple pole). -/
theorem primeIdealTheoremHyp_of_continuation_nonvanishing_logderiv
    (hcont : ZetaKContinuationHyp K) (hnonv : ZetaKNonvanishingHyp K)
    (hlog : ZetaKLogDerivHyp K) :
    PrimeIdealTheoremHyp K := by
  obtain ⟨H, κ, hHext⟩ := hcont
  have hHextcopy := hHext
  obtain ⟨hHeq, hHcont, -, hHderivcont, hH1, hκpos⟩ := hHext
  have hHne : ∀ s, 1 ≤ s.re → H s ≠ 0 := by
    intro s hs
    rcases eq_or_ne s 1 with rfl | hs1
    · rw [hH1]
      exact Complex.ofReal_ne_zero.mpr hκpos.ne'
    by_cases hre : 1 < s.re
    · rw [hHeq s hre]
      apply mul_ne_zero _ (dedekindZeta_ne_zero_of_one_lt_re K hre)
      intro hsub
      exact hs1 (sub_eq_zero.mp hsub)
    · have hre1 : s.re = 1 := le_antisymm (not_lt.mp hre) hs
      have him : s.im ≠ 0 := by
        intro him
        apply hs1
        apply Complex.ext <;> simp [hre1, him]
      have hsform : s = 1 + (s.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hre1]
      rw [hsform]
      exact hnonv H κ hHextcopy s.im him
  set G : ℂ → ℂ := fun s => -deriv H s / H s with hGdef
  have hGcont : ContinuousOn G {s | 1 ≤ s.re} := by
    apply ContinuousOn.div hHderivcont.neg hHcont
    intro s hs
    exact hHne s hs
  have hGeq : Set.EqOn G
      (fun s => LSeries (fun n : ℕ => ((LambdaK K n : ℝ) : ℂ)) s -
        ((1 : ℝ) : ℂ) / (s - 1)) {s | 1 < s.re} := by
    intro s hs
    have hζdiff : DifferentiableAt ℂ (NumberField.dedekindZeta K) s :=
      differentiableAt_dedekindZeta K hs
    have hev : H =ᶠ[𝓝 s] (fun z => (z - 1) * NumberField.dedekindZeta K z) := by
      have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
      filter_upwards [hmem] with z hz using hHeq z hz
    have hderivH : deriv H s =
        NumberField.dedekindZeta K s +
          (s - 1) * deriv (NumberField.dedekindZeta K) s := by
      rw [hev.deriv_eq]
      have h2 : HasDerivAt (fun z : ℂ => (z - 1) * NumberField.dedekindZeta K z)
          (NumberField.dedekindZeta K s +
            (s - 1) * deriv (NumberField.dedekindZeta K) s) s := by
        have hmul := ((hasDerivAt_id' s).sub_const (1 : ℂ)).mul hζdiff.hasDerivAt
        have hfun : (fun z : ℂ => (z - 1) * NumberField.dedekindZeta K z) =
            (fun z : ℂ => z - 1) * NumberField.dedekindZeta K := rfl
        rw [hfun]
        simpa using hmul
      exact h2.deriv
    have hs1 : s - 1 ≠ 0 := by
      intro hsub
      have hre : s.re = 1 := by
        have h := congrArg Complex.re hsub
        simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at h
        linarith
      have hs' : (1 : ℝ) < s.re := hs
      linarith
    have hζne : NumberField.dedekindZeta K s ≠ 0 :=
      dedekindZeta_ne_zero_of_one_lt_re K hs
    show -deriv H s / H s =
      LSeries (fun n : ℕ => ((LambdaK K n : ℝ) : ℂ)) s - ((1 : ℝ) : ℂ) / (s - 1)
    rw [hderivH, hHeq s hs, hlog s hs]
    field_simp
    push_cast
    ring
  have hWI := WienerIkehara.tendsto_sum_div (f := LambdaK K)
    (C := (Module.finrank ℚ K : ℝ) * (Real.log 4 + 4)) (A := 1) (G := G)
    (sum_range_LambdaK_le K) hGcont hGeq (LambdaK_nonneg K)
  have hnat : Filter.Tendsto
      (fun x : ℕ => (∑ n ∈ Finset.Icc 0 x, LambdaK K n) / (x : ℝ))
      Filter.atTop (𝓝 1) := by
    have hcomp := hWI.comp tendsto_natCast_atTop_atTop
    refine hcomp.congr (fun x => ?_)
    simp
  unfold PrimeIdealTheoremHyp
  refine hnat.congr (fun x => ?_)
  rw [psiK_eq_sum_LambdaK]

/-- KMN specialization, in the exact `@PrimeIdealTheoremHyp` binder
form consumed by Phases 74–76: under continuation, nonvanishing and
the log-derivative identity at `KMN m n k`, PIT holds there. -/
theorem primeIdealTheoremHyp_KMN_of_continuation_nonvanishing_logderiv
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0)
    (hcont : @ZetaKContinuationHyp (KMN m n k) _ (numberField_KMN hm hn hk))
    (hnonv : @ZetaKNonvanishingHyp (KMN m n k) _ (numberField_KMN hm hn hk))
    (hlog : @ZetaKLogDerivHyp (KMN m n k) _ (numberField_KMN hm hn hk)) :
    @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk) :=
  @primeIdealTheoremHyp_of_continuation_nonvanishing_logderiv (KMN m n k) _
    (numberField_KMN hm hn hk) hcont hnonv hlog

/-- **The logarithmic-derivative identity** (Phase 44 (iv), proved):
`LSeries Λ_K = −ζ_K'/ζ_K` on `Re s > 1`. -/
theorem zetaKLogDerivHyp_proved : ZetaKLogDerivHyp K := by
  intro s hs
  have habs_b : LSeries.abscissaOfAbsConv (LambdaKOverLog K) < s.re := by
    have h1 : LSeries.abscissaOfAbsConv (LambdaKOverLog K) =
        LSeries.abscissaOfAbsConv (fun n : ℕ => ((LambdaK K n : ℝ) : ℂ)) := by
      rw [← LSeries.abscissaOfAbsConv_logMul, logMul_LambdaKOverLog K]
    rw [h1]
    exact lt_of_le_of_lt (abscissaOfAbsConv_LambdaK_le_one K)
      (by exact_mod_cast hs)
  have hζev : (NumberField.dedekindZeta K) =ᶠ[𝓝 s]
      (fun z => Complex.exp (LSeries (LambdaKOverLog K) z)) := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [hmem] with z hz using (exp_lseries_LambdaKOverLog_eq K hz).symm
  have hderiv_exp := (LSeries_hasDerivAt habs_b).cexp
  have hderiv_ζ := hderiv_exp.congr_of_eventuallyEq hζev
  have hζne : NumberField.dedekindZeta K s ≠ 0 :=
    dedekindZeta_ne_zero_of_one_lt_re K hs
  rw [hderiv_ζ.deriv, logMul_LambdaKOverLog K, ← exp_lseries_LambdaKOverLog_eq K hs]
  field_simp

/-- **Headline assembly** (Phase 44 (iii)+(iv)+(v)): continuation +
nonvanishing imply the prime ideal theorem.  The third analytic
input (`ZetaKLogDerivHyp`) is proved above, not assumed. -/
theorem primeIdealTheoremHyp_of_continuation_nonvanishing
    (hcont : ZetaKContinuationHyp K) (hnonv : ZetaKNonvanishingHyp K) :
    PrimeIdealTheoremHyp K :=
  primeIdealTheoremHyp_of_continuation_nonvanishing_logderiv K hcont hnonv
    (zetaKLogDerivHyp_proved K)

/-- KMN specialization of the headline assembly, in the exact
`@PrimeIdealTheoremHyp` binder form consumed by Phases 74–76. -/
theorem primeIdealTheoremHyp_KMN_of_continuation_nonvanishing
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ} (hk : k ≠ 0)
    (hcont : @ZetaKContinuationHyp (KMN m n k) _ (numberField_KMN hm hn hk))
    (hnonv : @ZetaKNonvanishingHyp (KMN m n k) _ (numberField_KMN hm hn hk)) :
    @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk) :=
  @primeIdealTheoremHyp_of_continuation_nonvanishing (KMN m n k) _
    (numberField_KMN hm hn hk) hcont hnonv

end ProofGen.Erdos479
