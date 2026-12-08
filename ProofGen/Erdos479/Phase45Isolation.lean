module

public import ProofGen.Erdos479.Phase44SplitDensity
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Ideal.Int

/-!
# Erdős Problem 479: Phase 45 — Split-Prime Isolation from PIT (Galois case)

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

**Isolation theorem.** For a Galois number field K with
`PrimeIdealTheoremHyp K` (ψ_K(x)~x, Phase 44), completely split primes
have density `1/[K:ℚ]`:
`#{p ≤ X split} / π(X) → 1/[K:ℚ]`.
Proof route (Phase 44 S3): group ψ_K by rational prime fibers
`Ψ_p(x)`; split primes contribute `n·log p` (fiber card = n via
Σef=n with e=f=1) plus prime-power error `≤ n·log x` supported on
p≤√x; unramified nonsplit primes (Galois-uniform f≥2) contribute 0 for
p>√x; ramified primes (p∣discr, finite) contribute O(log x) each.
Hence ψ_K(x) = n·θ_split(x) + O(√x log x), θ_split ~ x/n, and
π_split/π → 1/n via Mathlib's subset θ→π little-o lemma.

PIT itself remains **open** (ζ_K continuation blocked, Phase 44 S1);
this module completes the isolation step conditional on PIT.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- Complete splitting (membership form): e = f = 1 above p. -/
def splitCompletely (p : ℕ) : Prop :=
  p.Prime ∧ ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → (p : 𝓞 K) ∈ 𝔭 →
    𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1

/-- Split primes ≤ X, in the shape of Mathlib's Chebyshev subset lemma. -/
noncomputable def splitPrimesLe (X : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 X).filter (fun p => p.Prime ∧ splitCompletely K p)

/-- Discharge helper: Fintype for primes over a rational prime. -/
noncomputable def fintypePrimesOverSpanInt (p : ℕ) :
    Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
  (Algebra.QuasiFinite.finite_primesOver _).fintype

theorem sum_ef_eq_finrank (p : ℕ) (hp : p.Prime)
    [Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))] :
    ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ
      = Module.finrank ℚ K := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Ideal.sum_ramification_inertia_eq_finrank, NumberField.RingOfIntegers.rank]

theorem natCard_primesOver_le_finrank (p : ℕ) (hp : p.Prime) :
    Nat.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
      ≤ Module.finrank ℚ K := by
  letI := fintypePrimesOverSpanInt K p
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
      = ∑ _q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), 1 := by simp
    _ ≤ ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
          q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
        apply Finset.sum_le_sum
        intro q _
        have he : 0 < q.1.ramificationIdx ℤ := q.1.ramificationIdx_pos ℤ
        have hf : 0 < q.1.inertiaDeg ℤ := q.1.inertiaDeg_pos ℤ
        have hpos := Nat.mul_pos he hf
        omega
    _ = Module.finrank ℚ K := sum_ef_eq_finrank K p hp

theorem mem_liesOver_span_iff {p : ℕ} (hp : p.Prime) {𝔭 : Ideal (𝓞 K)}
    (h𝔭 : 𝔭.IsPrime) :
    𝔭.LiesOver (Ideal.span {(p : ℤ)}) ↔ (p : 𝓞 K) ∈ 𝔭 := by
  have h := Ideal.liesOver_span_iff (R := ℤ) (S := 𝓞 K) h𝔭.ne_top'
    (Nat.prime_iff_prime_int.mp hp)
  rw [h]
  simp

theorem dvd_discr_of_two_le_ramificationIdx {p : ℕ} (hp : p.Prime)
    {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭.IsPrime) (hmem : (p : 𝓞 K) ∈ 𝔭)
    (he : 2 ≤ 𝔭.ramificationIdx ℤ) :
    (p : ℤ) ∣ NumberField.discr K := by
  by_contra hdvd
  rw [NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K)
    (Nat.prime_iff_prime_int.mp hp)] at hdvd
  have hmem' : ((p : ℤ) : 𝓞 K) ∈ 𝔭 := by simpa using hmem
  have hunr : Algebra.IsUnramifiedAt ℤ 𝔭 := hdvd 𝔭 h𝔭 hmem'
  have h1 : 𝔭.ramificationIdx ℤ = 1 :=
    @Ideal.ramificationIdx_eq_one_of_isUnramifiedAt ℤ (𝓞 K) _ _ _ 𝔭 _ hunr _
  omega

/-- The rational prime below a nonzero prime ideal. -/
theorem under_prime_and_dvd {𝔭 : Ideal (𝓞 K)} [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥) :
    Nat.Prime (Ideal.absNorm (𝔭.under ℤ)) ∧
      Ideal.absNorm (𝔭.under ℤ) ∣ Ideal.absNorm 𝔭 := by
  have : NeZero 𝔭 := ⟨h𝔭⟩
  exact ⟨Nat.absNorm_under_prime 𝔭, Int.absNorm_under_dvd_absNorm 𝔭⟩

/-- (log_p x)·log p ≤ log x (single-term bound). -/
theorem log_mul_le {N x : ℕ} (hN : 2 ≤ N) (hNx : N ≤ x) :
    (Nat.log N x : ℝ) * Real.log (N : ℝ) ≤ Real.log (x : ℝ) := by
  have hpow : N ^ Nat.log N x ≤ x := Nat.pow_log_le_self N (by omega)
  have h := Real.log_le_log (show (0 : ℝ) < (N ^ Nat.log N x : ℕ) by positivity)
    (show ((N ^ Nat.log N x : ℕ) : ℝ) ≤ (x : ℝ) by exact_mod_cast hpow)
  rwa [Nat.cast_pow, Real.log_pow] at h

/-- ((log_N x) - 1)·log N ≤ log x (power-excess bound). -/
theorem log_mul_sub_one_le {N x : ℕ} (hN : 2 ≤ N) (hNx : N ≤ x) :
    ((Nat.log N x : ℝ) - 1) * Real.log (N : ℝ) ≤ Real.log (x : ℝ) := by
  have hlog := log_mul_le hN hNx
  have hlognn : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hN))
  have hk1 : (1 : ℝ) ≤ (Nat.log N x : ℝ) := by
    exact_mod_cast Nat.log_pos hN hNx
  nlinarith [hlog, hlognn, hk1]

/-- If the power count is ≥ 2 then N ≤ √x. -/
theorem le_sqrt_of_two_le_log {N x : ℕ} (hN : 2 ≤ N) (h : 2 ≤ Nat.log N x) :
    N ≤ Nat.sqrt x := by
  rw [Nat.le_sqrt']
  calc N ^ 2 ≤ N ^ Nat.log N x :=
        Nat.pow_le_pow_right (by omega) h
    _ ≤ x := Nat.pow_log_le_self N (by rintro rfl; simp at h)

/-- ψ_K single-sum form equals the double-sum form of Phase 44. -/
theorem psiK_eq_singleSum (x : ℕ) :
    psiK K x = ∑ 𝔭 ∈ primeIdealsLe K x,
      (Nat.log (Ideal.absNorm 𝔭) x : ℝ) * Real.log (Ideal.absNorm 𝔭) := by
  unfold psiK
  apply Finset.sum_congr rfl
  intro 𝔭 _
  rw [Finset.sum_const, Nat.card_Icc]
  simp [nsmul_eq_mul]

/-- Fiber map: rational prime below 𝔭 lies in primesLE x. -/
theorem absNorm_under_mem {x : ℕ} {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭 ∈ primeIdealsLe K x) :
    Ideal.absNorm (𝔭.under ℤ) ∈ (Finset.Ioc 0 x).filter Nat.Prime := by
  obtain ⟨hprime, hnebot, hnormle⟩ := (mem_primeIdealsLe K).mp h𝔭
  haveI : 𝔭.IsPrime := hprime
  obtain ⟨hprimep, hdvd⟩ := under_prime_and_dvd K hnebot
  have hNpos : 0 < Ideal.absNorm 𝔭 :=
    lt_of_lt_of_le (by norm_num) (absNorm_prime_ge_two K hprime hnebot)
  have hle : Ideal.absNorm (𝔭.under ℤ) ≤ x :=
    le_trans (Nat.le_of_dvd hNpos hdvd) hnormle
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hprimep.pos, hle⟩, hprimep⟩

/-- ψ_K grouped by rational prime fibers. -/
theorem psiK_eq_sum_fiber (x : ℕ) :
    psiK K x = ∑ p ∈ (Finset.Ioc 0 x).filter Nat.Prime,
      ∑ 𝔭 ∈ (primeIdealsLe K x).filter
          (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p),
        (Nat.log (Ideal.absNorm 𝔭) x : ℝ) * Real.log (Ideal.absNorm 𝔭) := by
  rw [psiK_eq_singleSum]
  exact (Finset.sum_fiberwise_of_maps_to (fun 𝔭 h𝔭 => absNorm_under_mem K h𝔭) _).symm

/-- Fiber primes lie over the rational prime below. -/
theorem mem_of_fiber {x p : ℕ} {𝔭 : Ideal (𝓞 K)}
    (h𝔭 : 𝔭 ∈ (primeIdealsLe K x).filter
      (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p)) :
    (p : 𝓞 K) ∈ 𝔭 ∧ 𝔭.IsPrime ∧ Ideal.absNorm (𝔭.under ℤ) = p := by
  obtain ⟨hmem, hpeq⟩ := Finset.mem_filter.mp h𝔭
  obtain ⟨hprime, hnebot, -⟩ := (mem_primeIdealsLe K).mp hmem
  have hlies : 𝔭.LiesOver (Ideal.span {(p : ℤ)}) := by
    have hunder : 𝔭.under ℤ = Ideal.span {(p : ℤ)} := by
      rw [← Int.ideal_span_absNorm_eq_self (𝔭.under ℤ), hpeq]
    exact ⟨hunder.symm⟩
  have hpprime : p.Prime := by
    haveI : 𝔭.IsPrime := hprime
    haveI : NeZero 𝔭 := ⟨hnebot⟩
    rw [← hpeq]
    exact Nat.absNorm_under_prime 𝔭
  exact ⟨(mem_liesOver_span_iff K hpprime hprime).mp hlies, hprime, hpeq⟩

/-- Fiber cardinality ≤ finrank. -/
theorem card_fiber_le {x p : ℕ} (hp : p.Prime) :
    ((primeIdealsLe K x).filter
      (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p)).card ≤ Module.finrank ℚ K := by
  classical
  letI := fintypePrimesOverSpanInt K p
  have hsub : (primeIdealsLe K x).filter
        (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p) ⊆
      (Finset.univ : Finset ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))).image Subtype.val := by
    intro 𝔭 h𝔭
    obtain ⟨hmemp, hprime, -⟩ := mem_of_fiber K h𝔭
    have hlies : 𝔭.LiesOver (Ideal.span {(p : ℤ)}) :=
      (mem_liesOver_span_iff K hp hprime).mpr hmemp
    exact Finset.mem_image.mpr ⟨⟨𝔭, hprime, hlies⟩, Finset.mem_univ _, rfl⟩
  calc ((primeIdealsLe K x).filter
          (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p)).card
      ≤ ((Finset.univ : Finset ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))).image Subtype.val).card := Finset.card_le_card hsub
    _ = Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
    _ = Nat.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
        (Nat.card_eq_fintype_card).symm
    _ ≤ Module.finrank ℚ K := natCard_primesOver_le_finrank K p hp

/-- Fiber cardinality = finrank for split primes. -/
theorem card_fiber_eq_of_split {x p : ℕ} (hp : p.Prime) (hpx : p ≤ x)
    (hsplit : splitCompletely K p) :
    ((primeIdealsLe K x).filter
      (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p)).card = Module.finrank ℚ K := by
  classical
  letI := fintypePrimesOverSpanInt K p
  have hEq : (primeIdealsLe K x).filter
        (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p) =
      (Finset.univ : Finset ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))).image Subtype.val := by
    ext 𝔭
    constructor
    · intro h𝔭
      obtain ⟨hmemp, hprime, -⟩ := mem_of_fiber K h𝔭
      have hlies : 𝔭.LiesOver (Ideal.span {(p : ℤ)}) :=
        (mem_liesOver_span_iff K hp hprime).mpr hmemp
      exact Finset.mem_image.mpr ⟨⟨𝔭, hprime, hlies⟩, Finset.mem_univ _, rfl⟩
    · intro h𝔭
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp h𝔭
      have hprime : q.val.IsPrime := q.property.1
      have hlies : q.val.LiesOver (Ideal.span {(p : ℤ)}) := q.property.2
      have hmemp : (p : 𝓞 K) ∈ q.val := (mem_liesOver_span_iff K hp hprime).mp hlies
      obtain ⟨-, hf1⟩ := hsplit.2 q.val hprime hmemp
      have hnorm : Ideal.absNorm q.val = p := by
        haveI : q.val.LiesOver (Ideal.span {(p : ℤ)}) := hlies
        have h := Ideal.pow_inertiaDeg (p := p) (P := q.val)
        rw [hf1, pow_one] at h
        exact h.symm
      have hunder : Ideal.absNorm (q.val.under ℤ) = p := by
        haveI : q.val.LiesOver (Ideal.span {(p : ℤ)}) := hlies
        have h1 : q.val.under ℤ = Ideal.span {(p : ℤ)} := hlies.over.symm
        rw [h1, Ideal.absNorm_eq_natCard, Int.card_ideal_quot]
      have hnebot : q.val ≠ ⊥ := by
        intro hbot
        rw [hbot] at hmemp
        have h0 : (p : 𝓞 K) = 0 := Ideal.mem_bot.mp hmemp
        have hp0 : p = 0 := by exact_mod_cast h0
        have hp2 := hp.two_le
        omega
      exact Finset.mem_filter.mpr
        ⟨(mem_primeIdealsLe K).mpr ⟨hprime, hnebot, by rw [hnorm]; exact hpx⟩,
          hunder⟩
  rw [hEq, Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
  have hsum := sum_ef_eq_finrank K p hp
  rw [← hsum]
  calc Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
      = ∑ _q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), (1 : ℕ) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    _ = ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
          q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
        apply Finset.sum_congr rfl
        intro q _
        have hprime : q.val.IsPrime := q.property.1
        have hlies : q.val.LiesOver (Ideal.span {(p : ℤ)}) := q.property.2
        have hmemp : (p : 𝓞 K) ∈ q.val := (mem_liesOver_span_iff K hp hprime).mp hlies
        obtain ⟨he1, hf1⟩ := hsplit.2 q.val hprime hmemp
        rw [he1, hf1]

/-- Generic fiber bound: Ψ_p(x) ≤ finrank · log x (for x ≥ 1). -/
theorem psiFiber_le {x p : ℕ} (hp : p.Prime) (hx1 : 1 ≤ x) :
    (∑ 𝔭 ∈ (primeIdealsLe K x).filter
        (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p),
      (Nat.log (Ideal.absNorm 𝔭) x : ℝ) * Real.log (Ideal.absNorm 𝔭)) ≤
    (Module.finrank ℚ K : ℝ) * Real.log (x : ℝ) := by
  have hlognn : (0 : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hx1)
  have hterm : ∀ 𝔭 ∈ (primeIdealsLe K x).filter
        (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p),
      (Nat.log (Ideal.absNorm 𝔭) x : ℝ) * Real.log (Ideal.absNorm 𝔭) ≤
        Real.log (x : ℝ) := by
    intro 𝔭 h𝔭
    obtain ⟨hmem, -⟩ := Finset.mem_filter.mp h𝔭
    obtain ⟨hprime, hnebot, hnormle⟩ := (mem_primeIdealsLe K).mp hmem
    exact log_mul_le (absNorm_prime_ge_two K hprime hnebot) hnormle
  refine le_trans (Finset.sum_le_card_nsmul _ _ _ hterm) ?_
  rw [nsmul_eq_mul]
  have hcard : (((primeIdealsLe K x).filter
      (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p)).card : ℝ) ≤
      (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast card_fiber_le K hp
  exact mul_le_mul_of_nonneg_right hcard hlognn

/-- Split fiber: Ψ_p(x) = n·log p + R_p with explicit R_p. -/
theorem psiFiber_eq_of_split {x p : ℕ} (hp : p.Prime) (hpx : p ≤ x)
    (hsplit : splitCompletely K p) :
    (∑ 𝔭 ∈ (primeIdealsLe K x).filter
        (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p),
      (Nat.log (Ideal.absNorm 𝔭) x : ℝ) * Real.log (Ideal.absNorm 𝔭)) =
    (Module.finrank ℚ K : ℝ) * Real.log (p : ℝ) +
      (Module.finrank ℚ K : ℝ) * (((Nat.log p x : ℝ) - 1) * Real.log (p : ℝ)) := by
  have hterm : ∀ 𝔭 ∈ (primeIdealsLe K x).filter
        (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p),
      (Nat.log (Ideal.absNorm 𝔭) x : ℝ) * Real.log (Ideal.absNorm 𝔭) =
        (Nat.log p x : ℝ) * Real.log (p : ℝ) := by
    intro 𝔭 h𝔭
    obtain ⟨hmemp, hprime, -⟩ := mem_of_fiber K h𝔭
    obtain ⟨-, hf1⟩ := hsplit.2 𝔭 hprime hmemp
    have hnorm : Ideal.absNorm 𝔭 = p := by
      haveI : 𝔭.LiesOver (Ideal.span {(p : ℤ)}) :=
        (mem_liesOver_span_iff K hp hprime).mpr hmemp
      have h := Ideal.pow_inertiaDeg (p := p) (P := 𝔭)
      rw [hf1, pow_one] at h
      exact h.symm
    rw [hnorm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    card_fiber_eq_of_split K hp hpx hsplit, nsmul_eq_mul]
  push_cast
  ring

/-- R_p bound: 0 ≤ R_p ≤ n·log x for split p. -/
theorem splitError_nonneg_le {x p : ℕ} (hp : p.Prime) (hpx : p ≤ x) :
    0 ≤ (Module.finrank ℚ K : ℝ) * (((Nat.log p x : ℝ) - 1) * Real.log (p : ℝ)) ∧
    (Module.finrank ℚ K : ℝ) * (((Nat.log p x : ℝ) - 1) * Real.log (p : ℝ)) ≤
      (Module.finrank ℚ K : ℝ) * Real.log (x : ℝ) := by
  have hlogp1 : (1 : ℝ) ≤ (Nat.log p x : ℝ) := by
    exact_mod_cast Nat.log_pos hp.two_le hpx
  have hlogpnn : (0 : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hnn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  constructor
  · apply mul_nonneg hnn
    exact mul_nonneg (by linarith) hlogpnn
  · have hle := log_mul_sub_one_le hp.two_le hpx
    have hmul := mul_le_mul_of_nonneg_left hle hnn
    calc (Module.finrank ℚ K : ℝ) * (((Nat.log p x : ℝ) - 1) * Real.log (p : ℝ))
        ≤ (Module.finrank ℚ K : ℝ) * Real.log (x : ℝ) := hmul

/-- R_p vanishes for split p > √x. -/
theorem splitError_eq_zero_of_gt_sqrt {x p : ℕ} (hp : p.Prime) (hpx : p ≤ x)
    (hgt : Nat.sqrt x < p) :
    (Module.finrank ℚ K : ℝ) * (((Nat.log p x : ℝ) - 1) * Real.log (p : ℝ)) = 0 := by
  have hlog1 : Nat.log p x = 1 := by
    have hge1 : 1 ≤ Nat.log p x := Nat.log_pos hp.two_le hpx
    have hlt2 : Nat.log p x < 2 := by
      by_contra hcon
      push Not at hcon
      have := le_sqrt_of_two_le_log hp.two_le hcon
      omega
    omega
  rw [hlog1]
  simp

/-- Finite ramified set: prime divisors of the discriminant. -/
noncomputable def ramifiedPrimes (K : Type*) [Field K] [NumberField K] : Finset ℕ :=
  (NumberField.discr K).natAbs.divisors

theorem mem_ramifiedPrimes_of_dvd_discr {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ NumberField.discr K) :
    p ∈ ramifiedPrimes K := by
  have hnat : p ∣ (NumberField.discr K).natAbs := by
    have h1 : (p : ℤ).natAbs ∣ (NumberField.discr K).natAbs :=
      Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using h1
  exact Nat.mem_divisors.mpr ⟨hnat,
    Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)⟩

/-- θ_split(x) = Σ_{split p ≤ x} log p. -/
noncomputable def thetaSplitK (x : ℕ) : ℝ :=
  ∑ p ∈ splitPrimesLe K x, Real.log (p : ℝ)

/-- Nonsplit unramified fiber vanishes above √x (Galois uniformity). -/
theorem psiFiber_eq_zero_of_nonsplit {x p : ℕ} [IsGalois ℚ K]
    (hp : p.Prime) (hpx : p ≤ x) (hgt : Nat.sqrt x < p)
    (hnotsplit : ¬ splitCompletely K p) (hnotD : p ∉ ramifiedPrimes K) :
    (∑ 𝔭 ∈ (primeIdealsLe K x).filter
        (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p),
      (Nat.log (Ideal.absNorm 𝔭) x : ℝ) * Real.log (Ideal.absNorm 𝔭)) = 0 := by
  classical
  have hempty : (primeIdealsLe K x).filter
        (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p) = ∅ := by
    apply Finset.filter_false_of_mem
    intro 𝔭 h𝔭 hpeq
    have h𝔭f : 𝔭 ∈ (primeIdealsLe K x).filter
        (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p) :=
      Finset.mem_filter.mpr ⟨h𝔭, hpeq⟩
    obtain ⟨hmemp, hprime, -⟩ := mem_of_fiber K h𝔭f
    have hnormle : Ideal.absNorm 𝔭 ≤ x :=
      ((mem_primeIdealsLe K).mp (Finset.mem_filter.mp h𝔭f).1).2.2
    haveI : 𝔭.IsPrime := hprime
    haveI : 𝔭.LiesOver (Ideal.span {(p : ℤ)}) :=
      (mem_liesOver_span_iff K hp hprime).mpr hmemp
    have he1 : ∀ 𝔮 : Ideal (𝓞 K), 𝔮.IsPrime → (p : 𝓞 K) ∈ 𝔮 →
        𝔮.ramificationIdx ℤ = 1 := by
      intro 𝔮 h𝔮prime h𝔮mem
      have hepos : 0 < 𝔮.ramificationIdx ℤ := by
        haveI : 𝔮.IsPrime := h𝔮prime
        exact 𝔮.ramificationIdx_pos ℤ
      by_contra hne
      have hge2 : 2 ≤ 𝔮.ramificationIdx ℤ := by omega
      exact hnotD (mem_ramifiedPrimes_of_dvd_discr K hp
        (dvd_discr_of_two_le_ramificationIdx K hp h𝔮prime h𝔮mem hge2))
    have hfge2 : 2 ≤ 𝔭.inertiaDeg ℤ := by
      have hfpos : 0 < 𝔭.inertiaDeg ℤ := 𝔭.inertiaDeg_pos ℤ
      by_contra hlt
      push Not at hlt
      have hf1 : 𝔭.inertiaDeg ℤ = 1 := by omega
      apply hnotsplit
      refine ⟨hp, fun 𝔮 h𝔮prime h𝔮mem => ⟨he1 𝔮 h𝔮prime h𝔮mem, ?_⟩⟩
      haveI : 𝔮.IsPrime := h𝔮prime
      haveI : 𝔮.LiesOver (Ideal.span {(p : ℤ)}) :=
        (mem_liesOver_span_iff K hp h𝔮prime).mpr h𝔮mem
      have huni := Ideal.inertiaDeg_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)})
        𝔭 𝔮 Gal(K/ℚ)
      rw [hf1] at huni
      exact huni.symm
    have hnormeq : Ideal.absNorm 𝔭 = p ^ 𝔭.inertiaDeg ℤ :=
      (Ideal.pow_inertiaDeg (p := p) (P := 𝔭)).symm
    have hple2 : p ^ 2 ≤ Ideal.absNorm 𝔭 := by
      rw [hnormeq]
      exact Nat.pow_le_pow_right hp.pos hfge2
    have hpx2 : x < p ^ 2 := Nat.sqrt_lt'.mp hgt
    omega
  rw [hempty]
  simp

open Filter Asymptotics
open scoped Topology

/-- Ramified primes are divisors of the discriminant (finite). -/
theorem card_ramifiedPrimes_le :
    (ramifiedPrimes K).card ≤ (NumberField.discr K).natAbs := by
  refine le_trans (Finset.card_le_card (s := ramifiedPrimes K)
    (t := Finset.Icc 1 (NumberField.discr K).natAbs) ?_) ?_
  · intro p hp
    have hdvd : p ∣ (NumberField.discr K).natAbs := (Nat.mem_divisors.mp hp).1
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd
      (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)), Nat.le_of_dvd
      (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) hdvd⟩
  · simp [Nat.card_Icc]

/-- Decomposition bound: |ψ_K(x) − n·θ_split(x)| ≤ (2n√x + n|D|)·log x. -/
theorem psiK_decomp_bound [IsGalois ℚ K] {x : ℕ} (hx1 : 1 ≤ x) :
    |psiK K x - (Module.finrank ℚ K : ℝ) * thetaSplitK K x| ≤
      (2 * (Module.finrank ℚ K : ℝ) * (Nat.sqrt x : ℝ) +
        (Module.finrank ℚ K : ℝ) * (ramifiedPrimes K).card) * Real.log (x : ℝ) := by
  classical
  set n : ℝ := (Module.finrank ℚ K : ℝ) with hndef
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hlogx : (0 : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hx1)
  have hsqrtx : (Nat.sqrt x : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast Nat.sqrt_le_self x
  -- Ψ_p notation via the fiber sum expression
  set Ψ : ℕ → ℝ := fun p => ∑ 𝔭 ∈ (primeIdealsLe K x).filter
    (fun 𝔭 => Ideal.absNorm (𝔭.under ℤ) = p),
      (Nat.log (Ideal.absNorm 𝔭) x : ℝ) * Real.log (Ideal.absNorm 𝔭) with hΨdef
  have hΨnn : ∀ p, 0 ≤ Ψ p := by
    intro p
    rw [hΨdef]
    apply Finset.sum_nonneg
    intro 𝔭 h𝔭
    obtain ⟨hmem, -⟩ := Finset.mem_filter.mp h𝔭
    obtain ⟨hprime, hnebot, -⟩ := (mem_primeIdealsLe K).mp hmem
    have hN2 := absNorm_prime_ge_two K hprime hnebot
    exact mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 2) hN2)))
  have hΨle : ∀ p : ℕ, p.Prime → Ψ p ≤ n * Real.log (x : ℝ) := by
    intro p hp
    rw [hΨdef]
    have h := psiFiber_le K hp hx1
    rw [← hndef] at h
    exact h
  have hdecomp : psiK K x =
      ∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter (splitCompletely K),
        Ψ p +
      ∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
          (fun p => ¬ splitCompletely K p ∧ p ∈ ramifiedPrimes K), Ψ p +
      ∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
          (fun p => ¬ splitCompletely K p ∧ p ∉ ramifiedPrimes K), Ψ p := by
    have step1 : psiK K x =
        ∑ p ∈ (Finset.Ioc 0 x).filter Nat.Prime, Ψ p :=
      psiK_eq_sum_fiber K x
    have step2 : (∑ p ∈ (Finset.Ioc 0 x).filter Nat.Prime, Ψ p) =
        (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter (splitCompletely K), Ψ p) +
        (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
          (fun p => ¬ splitCompletely K p), Ψ p) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have step3 : (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
          (fun p => ¬ splitCompletely K p), Ψ p) =
        (∑ p ∈ (((Finset.Ioc 0 x).filter Nat.Prime).filter
            (fun p => ¬ splitCompletely K p)).filter
            (fun p => p ∈ ramifiedPrimes K), Ψ p) +
        (∑ p ∈ (((Finset.Ioc 0 x).filter Nat.Prime).filter
            (fun p => ¬ splitCompletely K p)).filter
            (fun p => p ∉ ramifiedPrimes K), Ψ p) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have e2 : (((Finset.Ioc 0 x).filter Nat.Prime).filter
          (fun p => ¬ splitCompletely K p)).filter
          (fun p => p ∈ ramifiedPrimes K) =
        ((Finset.Ioc 0 x).filter Nat.Prime).filter
          (fun p => ¬ splitCompletely K p ∧ p ∈ ramifiedPrimes K) :=
      Finset.filter_filter _ _ _
    have e3 : (((Finset.Ioc 0 x).filter Nat.Prime).filter
          (fun p => ¬ splitCompletely K p)).filter
          (fun p => p ∉ ramifiedPrimes K) =
        ((Finset.Ioc 0 x).filter Nat.Prime).filter
          (fun p => ¬ splitCompletely K p ∧ p ∉ ramifiedPrimes K) :=
      Finset.filter_filter _ _ _
    rw [step1, step2, step3, e2, e3, add_assoc]
  -- split part decomposition
  have hsplit_decomp : (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
        (splitCompletely K), Ψ p) =
      n * thetaSplitK K x +
      ∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter (splitCompletely K),
        n * (((Nat.log p x : ℝ) - 1) * Real.log (p : ℝ)) := by
    have hterm : ∀ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter (splitCompletely K),
        Ψ p = n * Real.log (p : ℝ) +
          n * (((Nat.log p x : ℝ) - 1) * Real.log (p : ℝ)) := by
      intro p hp
      obtain ⟨hpIoc, hpsplit⟩ := Finset.mem_filter.mp hp
      obtain ⟨-, hpprime⟩ := Finset.mem_filter.mp hpIoc
      have hpx : p ≤ x := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
      rw [hΨdef]
      dsimp only
      have h := psiFiber_eq_of_split K hpprime hpx hpsplit
      rw [← hndef] at h
      rw [h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    have hseteq : ((Finset.Ioc 0 x).filter Nat.Prime).filter (splitCompletely K) =
        splitPrimesLe K x := by
      unfold splitPrimesLe
      rw [Finset.filter_filter]
    rw [hseteq]
    unfold thetaSplitK
    rw [Finset.mul_sum]
  -- bound Σ_split R_p ≤ √x · n · log x
  have hRbound : (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter (splitCompletely K),
        n * (((Nat.log p x : ℝ) - 1) * Real.log (p : ℝ))) ≤
      (Nat.sqrt x : ℝ) * (n * Real.log (x : ℝ)) := by
    have hterm2 : ∀ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter (splitCompletely K),
        n * (((Nat.log p x : ℝ) - 1) * Real.log (p : ℝ)) ≤
          if p ≤ Nat.sqrt x then n * Real.log (x : ℝ) else 0 := by
      intro p hp
      obtain ⟨hpIoc, hpsplit⟩ := Finset.mem_filter.mp hp
      obtain ⟨-, hpprime⟩ := Finset.mem_filter.mp hpIoc
      have hpx : p ≤ x := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpIoc).1).2
      by_cases hple : p ≤ Nat.sqrt x
      · rw [if_pos hple]
        exact (splitError_nonneg_le K hpprime hpx).2
      · rw [if_neg hple]
        have hgt : Nat.sqrt x < p := by omega
        exact (splitError_eq_zero_of_gt_sqrt K hpprime hpx hgt).le
    refine le_trans (Finset.sum_le_sum hterm2) ?_
    rw [← Finset.sum_filter]
    have hcardle : (((((Finset.Ioc 0 x).filter Nat.Prime).filter
        (splitCompletely K)).filter (fun p => p ≤ Nat.sqrt x)).card : ℝ) ≤
        (Nat.sqrt x : ℝ) := by
      have hsub : (((Finset.Ioc 0 x).filter Nat.Prime).filter
            (splitCompletely K)).filter (fun p => p ≤ Nat.sqrt x) ⊆
          Finset.Icc 1 (Nat.sqrt x) := by
        intro p hp
        obtain ⟨hp1, hple2⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpIoc, -⟩ := Finset.mem_filter.mp hp1
        have hp0 : 0 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpIoc).1).1
        exact Finset.mem_Icc.mpr ⟨hp0, hple2⟩
      have hcast : (((Finset.Icc 1 (Nat.sqrt x)).card : ℕ) : ℝ) = (Nat.sqrt x : ℝ) := by
        rw [Nat.card_Icc]
        simp
      rw [← hcast]
      exact_mod_cast Finset.card_le_card hsub
    rw [Finset.sum_const, nsmul_eq_mul]
    have hnn2 : (0 : ℝ) ≤ n * Real.log (x : ℝ) := mul_nonneg hnn hlogx
    calc ((((((Finset.Ioc 0 x).filter Nat.Prime).filter (splitCompletely K)).filter
          (fun p => p ≤ Nat.sqrt x)).card : ℝ)) * (n * Real.log (x : ℝ))
        ≤ (Nat.sqrt x : ℝ) * (n * Real.log (x : ℝ)) :=
          mul_le_mul_of_nonneg_right hcardle hnn2
      _ = (Nat.sqrt x : ℝ) * (n * Real.log (x : ℝ)) := rfl
  -- bound Σ_ram Ψ ≤ |D| · n · log x
  have hRambound : (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
        (fun p => ¬ splitCompletely K p ∧ p ∈ ramifiedPrimes K), Ψ p) ≤
      ((ramifiedPrimes K).card : ℝ) * (n * Real.log (x : ℝ)) := by
    have hterm3 : ∀ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
          (fun p => ¬ splitCompletely K p ∧ p ∈ ramifiedPrimes K),
        Ψ p ≤ n * Real.log (x : ℝ) := by
      intro p hp
      obtain ⟨hpIoc, -⟩ := Finset.mem_filter.mp hp
      obtain ⟨-, hpprime⟩ := Finset.mem_filter.mp hpIoc
      exact hΨle p hpprime
    refine le_trans (Finset.sum_le_card_nsmul _ _ _ hterm3) ?_
    rw [nsmul_eq_mul]
    have hcardle : ((((Finset.Ioc 0 x).filter Nat.Prime).filter
          (fun p => ¬ splitCompletely K p ∧ p ∈ ramifiedPrimes K)).card : ℝ) ≤
        ((ramifiedPrimes K).card : ℝ) := by
      have hsub : ((Finset.Ioc 0 x).filter Nat.Prime).filter
            (fun p => ¬ splitCompletely K p ∧ p ∈ ramifiedPrimes K) ⊆
          ramifiedPrimes K := by
        intro p hp
        exact (Finset.mem_filter.mp hp).2.2
      exact_mod_cast Finset.card_le_card hsub
    have hnn2 : (0 : ℝ) ≤ n * Real.log (x : ℝ) := mul_nonneg hnn hlogx
    exact mul_le_mul_of_nonneg_right hcardle hnn2
  -- bound Σ_else Ψ ≤ √x · n · log x
  have hElsebound : (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
        (fun p => ¬ splitCompletely K p ∧ p ∉ ramifiedPrimes K), Ψ p) ≤
      (Nat.sqrt x : ℝ) * (n * Real.log (x : ℝ)) := by
    have hterm4 : ∀ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
          (fun p => ¬ splitCompletely K p ∧ p ∉ ramifiedPrimes K),
        Ψ p ≤ if p ≤ Nat.sqrt x then n * Real.log (x : ℝ) else 0 := by
      intro p hp
      obtain ⟨hpIoc, hnot⟩ := Finset.mem_filter.mp hp
      obtain ⟨-, hpprime⟩ := Finset.mem_filter.mp hpIoc
      have hpx : p ≤ x := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpIoc).1).2
      by_cases hple : p ≤ Nat.sqrt x
      · rw [if_pos hple]
        exact hΨle p hpprime
      · rw [if_neg hple]
        have hgt : Nat.sqrt x < p := by omega
        have h0 := psiFiber_eq_zero_of_nonsplit K hpprime hpx hgt hnot.1 hnot.2
        exact h0.le
    refine le_trans (Finset.sum_le_sum hterm4) ?_
    rw [← Finset.sum_filter]
    have hcardle : (((((Finset.Ioc 0 x).filter Nat.Prime).filter
          (fun p => ¬ splitCompletely K p ∧ p ∉ ramifiedPrimes K)).filter
          (fun p => p ≤ Nat.sqrt x)).card : ℝ) ≤ (Nat.sqrt x : ℝ) := by
      have hsub : (((Finset.Ioc 0 x).filter Nat.Prime).filter
            (fun p => ¬ splitCompletely K p ∧ p ∉ ramifiedPrimes K)).filter
            (fun p => p ≤ Nat.sqrt x) ⊆ Finset.Icc 1 (Nat.sqrt x) := by
        intro p hp
        obtain ⟨hp1, hple2⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpIoc, -⟩ := Finset.mem_filter.mp hp1
        have hp0 : 0 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpIoc).1).1
        exact Finset.mem_Icc.mpr ⟨hp0, hple2⟩
      have hcast : (((Finset.Icc 1 (Nat.sqrt x)).card : ℕ) : ℝ) = (Nat.sqrt x : ℝ) := by
        rw [Nat.card_Icc]
        simp
      rw [← hcast]
      exact_mod_cast Finset.card_le_card hsub
    rw [Finset.sum_const, nsmul_eq_mul]
    have hnn2 : (0 : ℝ) ≤ n * Real.log (x : ℝ) := mul_nonneg hnn hlogx
    exact mul_le_mul_of_nonneg_right hcardle hnn2
  -- combine
  have hRnn : 0 ≤ ∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter (splitCompletely K),
      n * (((Nat.log p x : ℝ) - 1) * Real.log (p : ℝ)) := by
    apply Finset.sum_nonneg
    intro p hp
    obtain ⟨hpIoc, -⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hpprime⟩ := Finset.mem_filter.mp hpIoc
    have hpx : p ≤ x := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpIoc).1).2
    exact (splitError_nonneg_le K hpprime hpx).1
  have hRamnn : 0 ≤ ∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
      (fun p => ¬ splitCompletely K p ∧ p ∈ ramifiedPrimes K), Ψ p :=
    Finset.sum_nonneg (fun p _ => hΨnn p)
  have hElenn : 0 ≤ ∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
      (fun p => ¬ splitCompletely K p ∧ p ∉ ramifiedPrimes K), Ψ p :=
    Finset.sum_nonneg (fun p _ => hΨnn p)
  have heq : (2 * n * (Nat.sqrt x : ℝ) + n * ((ramifiedPrimes K).card : ℝ)) *
        Real.log (x : ℝ) =
      (Nat.sqrt x : ℝ) * (n * Real.log (x : ℝ)) +
      (((ramifiedPrimes K).card : ℝ) * (n * Real.log (x : ℝ))) +
      (Nat.sqrt x : ℝ) * (n * Real.log (x : ℝ)) := by ring
  rw [hdecomp, hsplit_decomp]
  have habs : |n * thetaSplitK K x +
        (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter (splitCompletely K),
          n * (((Nat.log p x : ℝ) - 1) * Real.log (p : ℝ))) +
      (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
        (fun p => ¬ splitCompletely K p ∧ p ∈ ramifiedPrimes K), Ψ p) +
      (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
        (fun p => ¬ splitCompletely K p ∧ p ∉ ramifiedPrimes K), Ψ p) -
      n * thetaSplitK K x| ≤
      (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter (splitCompletely K),
        n * (((Nat.log p x : ℝ) - 1) * Real.log (p : ℝ))) +
      (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
        (fun p => ¬ splitCompletely K p ∧ p ∈ ramifiedPrimes K), Ψ p) +
      (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
        (fun p => ¬ splitCompletely K p ∧ p ∉ ramifiedPrimes K), Ψ p) := by
    have h1 : n * thetaSplitK K x +
          (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter (splitCompletely K),
            n * (((Nat.log p x : ℝ) - 1) * Real.log (p : ℝ))) +
        (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
          (fun p => ¬ splitCompletely K p ∧ p ∈ ramifiedPrimes K), Ψ p) +
        (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
          (fun p => ¬ splitCompletely K p ∧ p ∉ ramifiedPrimes K), Ψ p) -
        n * thetaSplitK K x =
      (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter (splitCompletely K),
        n * (((Nat.log p x : ℝ) - 1) * Real.log (p : ℝ))) +
      (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
        (fun p => ¬ splitCompletely K p ∧ p ∈ ramifiedPrimes K), Ψ p) +
      (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
        (fun p => ¬ splitCompletely K p ∧ p ∉ ramifiedPrimes K), Ψ p) := by ring
    have hsumNN : (0 : ℝ) ≤ (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
          (splitCompletely K),
        n * (((Nat.log p x : ℝ) - 1) * Real.log (p : ℝ))) +
      (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
        (fun p => ¬ splitCompletely K p ∧ p ∈ ramifiedPrimes K), Ψ p) +
      (∑ p ∈ ((Finset.Ioc 0 x).filter Nat.Prime).filter
        (fun p => ¬ splitCompletely K p ∧ p ∉ ramifiedPrimes K), Ψ p) :=
      add_nonneg (add_nonneg hRnn hRamnn) hElenn
    rw [h1, abs_of_nonneg hsumNN]
  refine le_trans habs ?_
  linarith [hRbound, hRambound, hElsebound, heq]

/-- ℕ-indexed subset θ→π little-o (Mathlib Chebyshev lemma, composed). -/
theorem isLittleO_card_split_mul_log_sub_sum_log_nat (P : ℕ → Prop) [DecidablePred P] :
    (fun X : ℕ => ((Finset.Ioc 0 X).filter (fun p => p.Prime ∧ P p)).card * Real.log X
        - ∑ p ∈ (Finset.Ioc 0 X).filter (fun p => p.Prime ∧ P p), Real.log (p : ℝ))
      =o[atTop] fun X : ℕ => (X : ℝ) := by
  have h := Chebyshev.isLittleO_card_prime_with_mul_log_sum_prime_log_with P
  have h2 := h.comp_tendsto tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h2

/-- ℕ-indexed PNT: π(X)·log X / X → 1. -/
theorem tendsto_primeCounting_mul_log_div_nat :
    Tendsto (fun X : ℕ => (Nat.primeCounting X : ℝ) * Real.log X / (X : ℝ))
      atTop (𝓝 1) := by
  have heq0 := Nat.isEquivalent_primeCounting.comp_tendsto tendsto_natCast_atTop_atTop
  have hz : ∀ᶠ X : ℕ in atTop, ((X : ℝ) / Real.log (X : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with X hX
    have hX0 : (X : ℝ) ≠ 0 := by
      have hpos : 0 < X := by omega
      exact_mod_cast hpos.ne'
    have hlog : Real.log (X : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < X))).ne'
    exact div_ne_zero hX0 hlog
  refine ((Asymptotics.isEquivalent_iff_tendsto_one
    (u := fun X : ℕ => (Nat.primeCounting X : ℝ)) hz).mp ?_).congr' ?_
  · simpa [Function.comp_def] using heq0
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hX0 : (X : ℝ) ≠ 0 := by
      have hpos : 0 < X := by omega
      exact_mod_cast hpos.ne'
    have hlog : Real.log (X : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < X))).ne'
    simp only [Pi.div_apply]
    field_simp

/-- log x / √x → 0 along ℕ. -/
theorem tendsto_log_div_sqrt_nat :
    Tendsto (fun x : ℕ => Real.log (x : ℝ) / Real.sqrt (x : ℝ)) atTop (𝓝 0) := by
  have h1 := (Real.isLittleO_log_id_atTop.comp_tendsto
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).tendsto_div_nhds_zero
  have heq : (fun x : ℕ => Real.log (x : ℝ) / Real.sqrt (x : ℝ)) =
      fun x : ℕ => 2 * (Real.log (Real.sqrt (x : ℝ)) / Real.sqrt (x : ℝ)) := by
    funext x
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · have hne : Real.sqrt (x : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < x))).ne'
      rw [Real.log_sqrt (Nat.cast_nonneg x)]
      field_simp
  rw [heq]
  simpa using h1.const_mul 2

/-- θ_split(x)/x → 1/n from PIT (Galois case). -/
theorem thetaSplit_div_tendsto_of_PIT [IsGalois ℚ K]
    (hPIT : PrimeIdealTheoremHyp K) :
    Tendsto (fun x : ℕ => thetaSplitK K x / (x : ℝ)) atTop
      (𝓝 (1 / (Module.finrank ℚ K : ℝ))) := by
  classical
  set n : ℝ := (Module.finrank ℚ K : ℝ) with hndef
  have hn0 : (0 : ℝ) < n := by
    rw [hndef]
    exact_mod_cast Module.finrank_pos
  have hE0 : Tendsto (fun x : ℕ => (psiK K x - n * thetaSplitK K x) / (x : ℝ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun x => norm_nonneg _) (fun x => ?_)
      (by simpa using tendsto_log_div_sqrt_nat.const_mul (2 * n + n * ((ramifiedPrimes K).card : ℝ)))
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · have hx1 : 1 ≤ x := by omega
      have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
      have hsqrtpos : (0 : ℝ) < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hxpos
      have hlogx : (0 : ℝ) ≤ Real.log (x : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hx1)
      have hb := psiK_decomp_bound K hx1
      rw [← hndef] at hb
      have hbound2 : ((2 * n * (Nat.sqrt x : ℝ) + n * ((ramifiedPrimes K).card : ℝ)) *
            Real.log (x : ℝ)) / (x : ℝ) ≤
          (2 * n + n * ((ramifiedPrimes K).card : ℝ)) *
            (Real.log (x : ℝ) / Real.sqrt (x : ℝ)) := by
        have hsqrt_le : Real.sqrt (x : ℝ) ≤ (x : ℝ) := by
          have h1 : (1 : ℝ) ≤ Real.sqrt (x : ℝ) :=
            Real.one_le_sqrt.mpr (by exact_mod_cast hx1)
          calc Real.sqrt (x : ℝ) = Real.sqrt (x : ℝ) * 1 := (mul_one _).symm
            _ ≤ Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) :=
                mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
            _ = (x : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg x)
        have hnnD : (0 : ℝ) ≤ n * ((ramifiedPrimes K).card : ℝ) * Real.log (x : ℝ) :=
          mul_nonneg (mul_nonneg hn0.le (Nat.cast_nonneg _)) hlogx
        have hle : (n * ((ramifiedPrimes K).card : ℝ) * Real.log (x : ℝ)) *
            Real.sqrt (x : ℝ) ≤
            (n * ((ramifiedPrimes K).card : ℝ) * Real.log (x : ℝ)) * (x : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_le hnnD
        have hsq : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg x)
        have hs_le : ((Nat.sqrt x : ℕ) : ℝ) ≤ Real.sqrt (x : ℝ) := by
          have h1 : ((Nat.sqrt x : ℕ) : ℝ) ^ 2 ≤ (x : ℝ) := by
            have h2 : (Nat.sqrt x) ^ 2 ≤ x := Nat.le_sqrt'.mp (le_refl _)
            exact_mod_cast h2
          exact Real.le_sqrt_of_sq_le h1
        have hsqrt_le_succ : Real.sqrt (x : ℝ) ≤ ((Nat.sqrt x : ℕ) : ℝ) + 1 := by
          rw [Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ ((Nat.sqrt x : ℕ) : ℝ) + 1)]
          have h1 : x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := Nat.lt_succ_sqrt x
          have h2 : ((x : ℕ) : ℝ) ≤ (((Nat.sqrt x + 1) * (Nat.sqrt x + 1) : ℕ) : ℝ) := by
            exact_mod_cast h1.le
          push_cast at h2
          nlinarith [h2]
        have hs1 : ((Nat.sqrt x : ℕ) : ℝ) * Real.sqrt (x : ℝ) ≤ (x : ℝ) := by
          calc ((Nat.sqrt x : ℕ) : ℝ) * Real.sqrt (x : ℝ)
              ≤ Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) :=
                mul_le_mul_of_nonneg_right hs_le (Real.sqrt_nonneg _)
            _ = (x : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg x)
        have hterm1 : (2 * n * Real.log (x : ℝ)) *
            (((Nat.sqrt x : ℕ) : ℝ) * Real.sqrt (x : ℝ)) ≤
            (2 * n * Real.log (x : ℝ)) * (x : ℝ) :=
          mul_le_mul_of_nonneg_left hs1 (by positivity)
        rw [← mul_div_assoc, div_le_div_iff₀ hxpos hsqrtpos]
        nlinarith [hsq, hle, hs1, hterm1, hsqrt_le_succ,
          mul_nonneg hn0.le hlogx]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hxpos]
      refine le_trans ?_ hbound2
      gcongr
  have heq : (fun x : ℕ => (psiK K x / (x : ℝ) -
        (psiK K x - n * thetaSplitK K x) / (x : ℝ)) / n) =ᶠ[atTop]
      (fun x : ℕ => thetaSplitK K x / (x : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with x hx1
    have hxne : (x : ℝ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
    have hnne : n ≠ 0 := hn0.ne'
    field_simp
    ring
  have hlim : Tendsto (fun x : ℕ => (psiK K x / (x : ℝ) -
        (psiK K x - n * thetaSplitK K x) / (x : ℝ)) / n) atTop
      (𝓝 ((1 - 0) / n)) :=
    (hPIT.sub hE0).div_const n
  exact Tendsto.congr' heq (by simpa only [sub_zero, hndef] using hlim)

/-- **Isolation theorem**: PIT + Galois ⟹ split-prime density 1/[K:ℚ]. -/
theorem tendsto_split_density [IsGalois ℚ K]
    (hPIT : PrimeIdealTheoremHyp K) :
    Tendsto (fun X : ℕ => ((splitPrimesLe K X).card : ℝ) /
      (Nat.primeCounting X : ℝ)) atTop
      (𝓝 (1 / (Module.finrank ℚ K : ℝ))) := by
  classical
  have hθ := thetaSplit_div_tendsto_of_PIT K hPIT
  have hlittle := (isLittleO_card_split_mul_log_sub_sum_log_nat (splitCompletely K)).tendsto_div_nhds_zero
  have hπθ : Tendsto (fun X : ℕ => ((splitPrimesLe K X).card : ℝ) * Real.log (X : ℝ) / (X : ℝ))
      atTop (𝓝 (1 / (Module.finrank ℚ K : ℝ))) := by
    have heq : (fun X : ℕ => thetaSplitK K X / (X : ℝ) +
          (((splitPrimesLe K X).card : ℝ) * Real.log (X : ℝ) -
            thetaSplitK K X) / (X : ℝ)) =ᶠ[atTop]
        (fun X : ℕ => ((splitPrimesLe K X).card : ℝ) * Real.log (X : ℝ) / (X : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with X hX1
      have hxne : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
      field_simp
      unfold thetaSplitK splitPrimesLe
      ring
    exact Tendsto.congr' heq (by simpa [thetaSplitK, splitPrimesLe] using hθ.add hlittle)
  have hπpos : ∀ᶠ X : ℕ in atTop, (0 : ℝ) < (Nat.primeCounting X : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with X hX
    have h1 : 0 < Nat.primeCounting X := by
      have h2 : Nat.primeCounting 2 = 1 := by decide
      have h3 := Nat.monotone_primeCounting hX
      omega
    exact_mod_cast h1
  have heq2 : (fun X : ℕ => (((splitPrimesLe K X).card : ℝ) * Real.log (X : ℝ) / (X : ℝ)) /
        ((Nat.primeCounting X : ℝ) * Real.log (X : ℝ) / (X : ℝ))) =ᶠ[atTop]
      (fun X : ℕ => ((splitPrimesLe K X).card : ℝ) / (Nat.primeCounting X : ℝ)) := by
    filter_upwards [hπpos, eventually_ge_atTop 2] with X hπX hX2
    have hxne : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
    have hlogne : Real.log (X : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < X))).ne'
    have hπne : (Nat.primeCounting X : ℝ) ≠ 0 := ne_of_gt hπX
    field_simp
  have hdiv := hπθ.div tendsto_primeCounting_mul_log_div_nat one_ne_zero
  exact Tendsto.congr' heq2 (by simpa only [Pi.div_def, div_one] using hdiv)

end ProofGen.Erdos479
