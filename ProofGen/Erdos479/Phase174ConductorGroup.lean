module

public import ProofGen.Erdos479.Phase172RemainderSplit

/-!
# Erdős Problem 479: Phase 174 — Conductor grouping (gap G2)

## Mathlib inventory used (exact names, verified in the vendored tree)

- `DirichletCharacter`: `changeLevel` (`hm : n ∣ m`),
  `changeLevel_eq_cast_of_dvd'` (`(changeLevel hm χ) a = χ a` for `a : ℤ`,
  `IsCoprime a m`), `changeLevel_injective`, `conductor_dvd_level`,
  `conductor_changeLevel`, `primitiveCharacter`, `changeLevel_primitiveCharacter`,
  `primitiveCharacter_isPrimitive`, `apply_eq_zero_iff`
  (`χ a = 0 ↔ ¬ IsCoprime a n`), `apply_ne_zero_iff`,
  `card_eq_totient_of_hasEnoughRootsOfUnity`.
- `MulChar`: `norm_le_one`, `map_pow` (`MulChar.Basic`, `MulChar.Lemmas`).
- Project: `changeLevel_natCast` (Phase 131a),
  `sum_conductor_filter_eq_sum_primitive` (Phase 131a),
  `sum_char_eq_sum_primitive` (Phase 131a),
  `psiChi`, `psiAP`, `psiAP_eq_sum_char` (Phase 135),
  `totient_two_mul_prime172` (Phase 172).
- Von Mangoldt (`ArithmeticFunction.VonMangoldt`): `vonMangoldt_apply`,
  `vonMangoldt_ne_zero_iff` (`Λ n ≠ 0 ↔ IsPrimePow n`),
  `vonMangoldt_eq_zero_iff`, `vonMangoldt_apply_pow`,
  `vonMangoldt_apply_prime`, `vonMangoldt_nonneg`.
- `IsPrimePow` / `Nat`: `IsPrimePow.minFac_pow_factorization_eq`,
  `IsPrimePow.pow`, `Prime.isPrimePow`, `Prime.minFac_eq`,
  `Nat.minFac_prime`, `Nat.minFac_dvd`, `Nat.pow_minFac`,
  `Nat.pow_right_injective`, `Nat.pow_log_le_self`, `Nat.le_log_of_pow_le`,
  `Nat.log_pos_iff`, `pow_le_pow_right₀`, `Nat.mem_primeFactors`,
  `Nat.prime_dvd_prime_iff_eq`, `Nat.Prime.dvd_of_dvd_pow`,
  `Nat.coprime_iff_gcd_eq_one`, `Nat.mem_divisors`, `Nat.totient_pos`,
  `Nat.Prime.dvd_mul`, `Nat.dvd_gcd`, `dvd_pow_self`, `Finset.sum_fiberwise_of_maps_to`,
  `Finset.sum_bij`, `Finset.sum_image`, `Finset.card_le_card_of_injOn`,
  `Finset.card_insert_le`.

## G3 assessment (two-sided π ↔ ψ)

After G1/G2, `APDevSmallHyp172` still needs a two-sided π ↔ ψ conversion at
modulus `2ℓ` at the `(log X)⁻²` scale. `piAP_le_of_psiAP_le` (Phase 135) is
one-sided and splits at `√X`, losing a factor `2` in `log p`; that yields
`π ≤ √X + 2ψ/log X`, i.e. an `O(X/log X)` error after the trivial `ψ` bound,
which is useless at the `(log X)⁻²` scale. The reverse direction
(`ψ` from `π`) is partial summation: `ψ(X) = Σ_{p≤X} log p + O(√X log X)`; it is
reversible in principle given a ψ-rate, but needs (i) an AP-aware
prime-power error `O(√X log X)` (absent), (ii) a threshold `Y_ℓ` so that
small primes are counted separately (`Y_ℓ = X/(ℓ (log X)²)`-type), and
(iii) a two-sided bound `|π − main| ≤ A` from `|ψ − main| ≤ B` with explicit
`A, B` at modulus `2ℓ`. Phase 175 would need to formalise (i)–(iii); no such
conversion exists in the tree today.

## What is proved

1. **Induced-character identity (exact)** `psiChi_changeLevel_eq_sub_correction174`:
   for `d ∣ q`, `ψ : DirichletCharacter ℂ d` and `χ = ψ.changeLevel hd`,
   `psiChi X χ = psiChi X ψ − Σ_{n ≤ X, ¬(n,q)=1} Λ(n) ψ(n)`.
   Its explicit prime-power form `correction_eq_primePowers174` /
   `psiChi_changeLevel_eq_sub_primePowers174`:
   `psiChi X χ = psiChi X ψ − Σ_{p ∣ q} Σ_{1 ≤ a ≤ log_p X} log p · ψ(p)^a`
   (for `p ∣ d` the term is `0` since `ψ(p) = 0`), the G2 target identity.
2. **Correction bound** `correction_norm_le174`:
   `‖Σ_{n ≤ X, ¬(n,q)=1} Λ(n) ψ(n)‖ ≤ ω(q) · log X`, where `ω(q)` is
   `q.primeFactors.card`, via the prime-power mass bound
   `sum_vonMangoldt_filter_not_coprime_le174` (fibrewise grouping by `minFac`,
   `log_p X · log p ≤ log X`).
3. **Conductor grouping** `sum_eq_sum_primitive_of_lift174` (any additive
   summand) / `sum_psiChi_eq_sum_primitive174`:
   `Σ_{χ mod q} ψ(X,χ) = Σ_{d ∣ q} Σ_{ψ prim. mod d} ψ(X, liftChar174 q d ψ)`,
   and the count identity `sum_card_primitive_eq_totient174`:
   `Σ_{d ∣ q} #{ψ prim. mod d} = φ(q)`.
4. **AP form** `psiAP_one_eq_avg_sum_char174` (from `psiAP_eq_sum_char` at
   `a = 1`), the grouped forms `psiAP_eq_grouped174` /
   `psiAP_eq_grouped_correction174`, the primitive split
   `psiAP_sub_primitive_eq_neg_correction174`, and the `q = 2ℓ` corollaries
   `psiAP_two_mul_prime_eq_grouped174` (exact) and
   `psiAP_two_mul_prime_correction_norm_le174`:
   `‖ψ(X; 2ℓ, 1) − φ(2ℓ)⁻¹ Σ_{d ∣ 2ℓ} Σ_{ψ prim. mod d} ψ(X, ψ)‖ ≤ 3 log X`.

Tier: A (exact grouping identity and correction bound, general `q`;
`q = 2ℓ` specialization with `ω(2ℓ) ≤ 3`).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped ArithmeticFunction

/-! ## The induced-character identity for `ψ(X, χ)` -/

/-- **Induced-character identity (G2, exact):** for `d ∣ q` and
`ψ : DirichletCharacter ℂ d` with `χ = ψ.changeLevel hd : DirichletCharacter ℂ q`,
`ψ(X, χ) = ψ(X, ψ) − Σ_{n ≤ X, ¬(n,q)=1} Λ(n) ψ(n)`.

Indeed `χ(n) = 0` when `¬(n,q) = 1` (`DirichletCharacter.apply_eq_zero_iff`), and
`χ(n) = ψ(n)` when `(n,q) = 1` (`changeLevel_eq_cast_of_dvd'`); `ψ(n)` already
vanishes when `¬(n,d) = 1`. -/
theorem psiChi_changeLevel_eq_sub_correction174 {d q : ℕ} [NeZero q] (hd : d ∣ q)
    (ψ : DirichletCharacter ℂ d) (X : ℕ) :
    psiChi X (DirichletCharacter.changeLevel hd ψ)
      = psiChi X ψ - ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ (n : ZMod d) := by
  have hstep : ∀ n ∈ Finset.Icc 1 X,
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          * (DirichletCharacter.changeLevel hd ψ) (n : ZMod q)
        = if n.Coprime q then
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ (n : ZMod d) else 0 := by
    intro n _
    by_cases hn : n.Coprime q
    · rw [ite_eq_left hn, changeLevel_natCast hd hn ψ]
    · have h0 : (DirichletCharacter.changeLevel hd ψ) (n : ZMod q) = 0 := by
        rw [show (n : ZMod q) = ((n : ℤ) : ZMod q) from (Int.cast_natCast n).symm]
        exact (DirichletCharacter.apply_eq_zero_iff _ (n : ℤ)).mpr
          (fun h => hn (Nat.isCoprime_iff_coprime.mp h))
      rw [ite_eq_right hn, h0, mul_zero]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := Finset.Icc 1 X) (p := fun n => n.Coprime q)
    (f := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ (n : ZMod d))
  unfold psiChi
  calc ∑ n ∈ Finset.Icc 1 X, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
        * (DirichletCharacter.changeLevel hd ψ) (n : ZMod q)
      = ∑ n ∈ Finset.Icc 1 X,
          if n.Coprime q then
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ (n : ZMod d) else 0 :=
        Finset.sum_congr rfl hstep
    _ = ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.Coprime q),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ (n : ZMod d) :=
        (Finset.sum_filter _ _).symm
    _ = ∑ n ∈ Finset.Icc 1 X,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ (n : ZMod d)
        - ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ (n : ZMod d) := by
        rw [← hsplit]
        ring

/-! ## The correction sum and its bound -/

/-- **The prime-power correction (Phase 174):** the difference between
`ψ(X, χ)` for `χ = ψ.changeLevel` and `ψ(X, ψ)`,
`Σ_{n ≤ X, ¬(n,q)=1} Λ(n) ψ(n)`. It is the sum of the prime-power terms of
`ψ(X, ψ)` whose prime divides `q`. -/
noncomputable def correction174 {d : ℕ} (q : ℕ) (ψ : DirichletCharacter ℂ d)
    (X : ℕ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q),
    ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ (n : ZMod d)

/-- The smallest prime factor of a prime power sharing a factor with `q`
divides `q`. -/
theorem minFac_mem_primeFactors174 {q n : ℕ} [NeZero q] (hn : IsPrimePow n)
    (hcop : ¬ n.Coprime q) : n.minFac ∈ q.primeFactors := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hminPrime : n.minFac.Prime := Nat.minFac_prime hn.ne_one
  refine Nat.mem_primeFactors.mpr ⟨hminPrime, ?_, hq0⟩
  have hgcd : n.gcd q ≠ 1 := fun h =>
    hcop (Nat.coprime_iff_gcd_eq_one.mpr h)
  have hrPrime : (n.gcd q).minFac.Prime := Nat.minFac_prime hgcd
  have hrdvd : (n.gcd q).minFac ∣ n :=
    (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hpow : n.minFac ^ n.factorization n.minFac = n :=
    IsPrimePow.minFac_pow_factorization_eq hn
  have hrp : (n.gcd q).minFac ∣ n.minFac := by
    apply hrPrime.dvd_of_dvd_pow (n := n.factorization n.minFac)
    rw [hpow]
    exact hrdvd
  have heq : (n.gcd q).minFac = n.minFac :=
    (Nat.prime_dvd_prime_iff_eq hrPrime hminPrime).mp hrp
  rw [← heq]
  exact (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right n q)

/-- For a prime power `n = p^k ≤ X` (`p = n.minFac` prime, `k ≥ 1`), the
exponent `k` lies in `Icc 1 (Nat.log p X)`: `p ^ k = n ≤ X`. -/
theorem factorization_mem_Icc_log174 {p X n : ℕ} (hp : p.Prime)
    (hnX : n ≤ X) (hnpp : IsPrimePow n) (hmin : n.minFac = p) :
    n.factorization p ∈ Finset.Icc 1 (Nat.log p X) := by
  have hpow : p ^ n.factorization p = n := by
    rw [← hmin]
    exact IsPrimePow.minFac_pow_factorization_eq hnpp
  have hk1 : 1 ≤ n.factorization p := by
    rcases Nat.eq_zero_or_pos (n.factorization p) with h0 | hpos
    · rw [h0, pow_zero] at hpow
      exact absurd hpow.symm hnpp.ne_one
    · exact hpos
  have hklog : n.factorization p ≤ Nat.log p X :=
    Nat.le_log_of_pow_le hp.one_lt (by rw [hpow]; exact hnX)
  exact Finset.mem_Icc.mpr ⟨hk1, hklog⟩

/-- **Norm bound:** `‖correction174 q ψ X‖ ≤ Σ_{n ≤ X, ¬(n,q)=1} Λ(n)`
(every character value has norm at most one, `Λ ≥ 0`). -/
theorem norm_correction_le_sum_vonMangoldt174 {d q : ℕ} (ψ : DirichletCharacter ℂ d)
    (X : ℕ) :
    ‖correction174 q ψ X‖ ≤
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q),
        ArithmeticFunction.vonMangoldt n := by
  unfold correction174
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  calc ArithmeticFunction.vonMangoldt n * ‖ψ (n : ZMod d)‖
      ≤ ArithmeticFunction.vonMangoldt n * 1 :=
        mul_le_mul_of_nonneg_left (ψ.norm_le_one _)
          ArithmeticFunction.vonMangoldt_nonneg
    _ = ArithmeticFunction.vonMangoldt n := mul_one _

/-- **Prime-power mass bound (Phase 174):** the von Mangoldt mass of the
`n ≤ X` sharing a prime with `q` is at most `ω(q) · log X`, where
`ω(q) = q.primeFactors.card`:
`Σ_{n ≤ X, ¬(n,q)=1} Λ(n) ≤ ω(q) log X`.
Grouping by `p = n.minFac` over the prime powers `n = p^k ≤ X` gives, per
`p ∣ q`, at most `log_p X` exponents `k`, each contributing `log p`, and
`log_p X · log p ≤ log X`. -/
theorem sum_vonMangoldt_filter_not_coprime_le174 {q X : ℕ} [NeZero q] :
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q),
        ArithmeticFunction.vonMangoldt n
      ≤ (q.primeFactors.card : ℝ) * Real.log X := by
  rcases Nat.eq_zero_or_pos X with hX | hX
  · subst hX
    simp
  have hX0 : X ≠ 0 := by omega
  -- restrict to prime powers (Λ vanishes elsewhere)
  have hsupp : (∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q),
        ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ ((Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q)).filter
          (fun n => IsPrimePow n),
        ArithmeticFunction.vonMangoldt n := by
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : IsPrimePow n
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h
  rw [hsupp]
  -- group the prime-power mass by smallest prime factor
  have hmaps : ∀ n ∈ ((Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q)).filter
      (fun n => IsPrimePow n), n.minFac ∈ q.primeFactors := by
    intro n hn
    obtain ⟨hnS, hnpp⟩ := Finset.mem_filter.mp hn
    exact minFac_mem_primeFactors174 hnpp (Finset.mem_filter.mp hnS).2
  calc ∑ n ∈ ((Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q)).filter
          (fun n => IsPrimePow n), ArithmeticFunction.vonMangoldt n
      = ∑ p ∈ q.primeFactors,
          ∑ n ∈ (((Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q)).filter
              (fun n => IsPrimePow n)).filter (fun n => n.minFac = p),
            ArithmeticFunction.vonMangoldt n :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ p ∈ q.primeFactors,
          ∑ n ∈ (((Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q)).filter
              (fun n => IsPrimePow n)).filter (fun n => n.minFac = p),
            Real.log p := by
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro n hn
        obtain ⟨hnS', hmin⟩ := Finset.mem_filter.mp hn
        obtain ⟨-, hnpp⟩ := Finset.mem_filter.mp hnS'
        rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hnpp, hmin]
    _ = ∑ p ∈ q.primeFactors,
          ((((Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q)).filter
              (fun n => IsPrimePow n)).filter (fun n => n.minFac = p)).card
            * Real.log p := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ q.primeFactors, (Nat.log p X : ℝ) * Real.log p := by
        apply Finset.sum_le_sum
        intro p hp
        have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
        have hlogp : (0 : ℝ) ≤ Real.log p :=
          Real.log_nonneg (by exact_mod_cast hpprime.one_le)
        have hcard : (((((Finset.Icc 1 X).filter
              (fun n => ¬ n.Coprime q)).filter (fun n => IsPrimePow n)).filter
              (fun n => n.minFac = p)).card : ℝ) ≤ (Nat.log p X : ℝ) := by
          have hmaps2 : Set.MapsTo (fun n => n.factorization p)
              (((((Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q)).filter
                (fun n => IsPrimePow n)).filter (fun n => n.minFac = p)) : Set ℕ)
              ((Finset.Icc 1 (Nat.log p X)) : Set ℕ) := by
            intro n hn
            have hn' := Finset.mem_coe.mp hn
            obtain ⟨hnS', hmin⟩ := Finset.mem_filter.mp hn'
            obtain ⟨hnS, hnpp⟩ := Finset.mem_filter.mp hnS'
            exact factorization_mem_Icc_log174 hpprime
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hnS).1).2 hnpp hmin
          have hinj : Set.InjOn (fun n => n.factorization p)
              (((((Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q)).filter
                (fun n => IsPrimePow n)).filter (fun n => n.minFac = p)) : Set ℕ) := by
            intro n hn m hm heq
            have hn' := Finset.mem_coe.mp hn
            have hm' := Finset.mem_coe.mp hm
            obtain ⟨hnS', hminn⟩ := Finset.mem_filter.mp hn'
            obtain ⟨hmS', hminm⟩ := Finset.mem_filter.mp hm'
            have hpn : p ^ n.factorization p = n := by
              rw [← hminn]
              exact IsPrimePow.minFac_pow_factorization_eq
                (Finset.mem_filter.mp hnS').2
            have hpm : p ^ m.factorization p = m := by
              rw [← hminm]
              exact IsPrimePow.minFac_pow_factorization_eq
                (Finset.mem_filter.mp hmS').2
            exact hpn.symm.trans ((congrArg (fun k => p ^ k) heq).trans hpm)
          have hcard' := Finset.card_le_card_of_injOn
            (s := ((((Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q)).filter
              (fun n => IsPrimePow n)).filter (fun n => n.minFac = p)))
            (t := Finset.Icc 1 (Nat.log p X))
            (fun n => n.factorization p) hmaps2 hinj
          simpa using hcard'
        exact mul_le_mul_of_nonneg_right hcard hlogp
    _ ≤ ∑ p ∈ q.primeFactors, Real.log X := by
        apply Finset.sum_le_sum
        intro p hp
        have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
        have hpR : (0 : ℝ) < (p : ℝ) := by
          exact_mod_cast hpprime.pos
        have hpow : p ^ Nat.log p X ≤ X := Nat.pow_log_le_self p hX0
        calc (Nat.log p X : ℝ) * Real.log p
            = Real.log ((p : ℝ) ^ Nat.log p X) := by
              rw [Real.log_pow]
          _ ≤ Real.log X := by
              apply Real.log_le_log (by positivity)
              exact_mod_cast hpow
    _ = (q.primeFactors.card : ℝ) * Real.log X := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Correction bound (G2, Phase 174):** for any `ψ` and `q ≥ 1`,
`‖correction174 q ψ X‖ ≤ ω(q) · log X`. -/
theorem correction_norm_le174 {d q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ d)
    (X : ℕ) :
    ‖correction174 q ψ X‖ ≤ (q.primeFactors.card : ℝ) * Real.log X :=
  (norm_correction_le_sum_vonMangoldt174 ψ X).trans
    sum_vonMangoldt_filter_not_coprime_le174

/-! ## Explicit prime-power form of the correction -/

/-- The prime-power fibre: for `p ∈ q.primeFactors`, the prime powers `n ≤ X`
whose smallest prime factor is `p` are exactly `p ^ a`, `1 ≤ a ≤ log_p X`. -/
theorem filter_IsPrimePow_minFac_eq_image174 {q X p : ℕ} [NeZero q]
    (hp : p ∈ q.primeFactors) :
    (((Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q)).filter (fun n => IsPrimePow n)).filter
        (fun n => n.minFac = p)
      = (Finset.Icc 1 (Nat.log p X)).image (fun a => p ^ a) := by
  have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hpdvd : p ∣ q := (Nat.mem_primeFactors.mp hp).2.1
  have hq0 : q ≠ 0 := NeZero.ne q
  ext n
  constructor
  · intro hn
    obtain ⟨hnS', hmin⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnS, hnpp⟩ := Finset.mem_filter.mp hnS'
    obtain ⟨hnIcc, -⟩ := Finset.mem_filter.mp hnS
    refine Finset.mem_image.mpr ⟨n.factorization p, ?_, ?_⟩
    · exact factorization_mem_Icc_log174 hpprime (Finset.mem_Icc.mp hnIcc).2 hnpp hmin
    · rw [← hmin]
      exact IsPrimePow.minFac_pow_factorization_eq hnpp
  · intro hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨ha1, haK⟩ := Finset.mem_Icc.mp ha
    have ha0 : a ≠ 0 := by omega
    have hp1 : 1 ≤ p := hpprime.one_le
    have hX0 : X ≠ 0 := by
      have hpos : 0 < Nat.log p X := by omega
      have hle : p ≤ X := (Nat.log_pos_iff.mp hpos).1
      omega
    have hpX : p ^ a ≤ X := (pow_le_pow_right₀ hp1 haK).trans (Nat.pow_log_le_self p hX0)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨?_, hpX⟩, ?_⟩, ?_⟩, ?_⟩
    · exact pow_pos hpprime.pos a
    · -- `¬ Coprime (p ^ a) q`: the prime `p` divides both
      intro hcop
      have hpgcd : p ∣ (p ^ a).gcd q := Nat.dvd_gcd (dvd_pow_self p ha0) hpdvd
      have h1 : (p ^ a).gcd q = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
      rw [h1] at hpgcd
      exact hpprime.ne_one (Nat.dvd_one.mp hpgcd)
    · exact hpprime.prime.isPrimePow.pow ha0
    · rw [Nat.pow_minFac ha0, hpprime.minFac_eq]

/-- **Explicit prime-power form of the correction (G2, exact):**
`Σ_{n ≤ X, ¬(n,q)=1} Λ(n) ψ(n) = Σ_{p ∣ q} Σ_{1 ≤ a ≤ log_p X} log p · ψ(p)^a`,
i.e. the `ψ(X, ψ)` terms removed when passing from level `d` to level `q` are
exactly the prime powers `p^a ≤ X` with `p ∣ q` and `p ∤ d`
(`ψ(p) = 0` when `p ∣ d`). -/
theorem correction_eq_primePowers174 {d q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ d)
    (X : ℕ) :
    correction174 q ψ X =
      ∑ p ∈ q.primeFactors, ∑ a ∈ Finset.Icc 1 (Nat.log p X),
        (Real.log p : ℂ) * ψ (p : ZMod d) ^ a := by
  have hsupp : (∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ (n : ZMod d)) =
      ∑ n ∈ ((Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q)).filter
          (fun n => IsPrimePow n),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ (n : ZMod d) := by
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : IsPrimePow n
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]
      simp
  have hmaps : ∀ n ∈ ((Finset.Icc 1 X).filter (fun n => ¬ n.Coprime q)).filter
      (fun n => IsPrimePow n), n.minFac ∈ q.primeFactors := by
    intro n hn
    obtain ⟨hnS, hnpp⟩ := Finset.mem_filter.mp hn
    exact minFac_mem_primeFactors174 hnpp (Finset.mem_filter.mp hnS).2
  unfold correction174
  rw [hsupp, ← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro p hp
  have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  rw [filter_IsPrimePow_minFac_eq_image174 hp,
    Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hpprime.two_le h)]
  apply Finset.sum_congr rfl
  intro a ha
  have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; omega
  rw [ArithmeticFunction.vonMangoldt_apply_pow ha0,
    ArithmeticFunction.vonMangoldt_apply_prime hpprime,
    Nat.cast_pow, map_pow]

/-- **G2 target identity (Phase 174):** for `d ∣ q`, `ψ : DirichletCharacter ℂ d`
and `χ = ψ.changeLevel`,
`ψ(X, χ) = ψ(X, ψ) − Σ_{p ∣ q} Σ_{1 ≤ a ≤ log_p X} log p · ψ(p)^a`.
This is the exact conductor correction: the removed terms are exactly the prime
powers `p^a ≤ X` with `p ∣ q`; for `p ∣ d` the term is `0` since `ψ(p) = 0`. -/
theorem psiChi_changeLevel_eq_sub_primePowers174 {d q : ℕ} [NeZero q] (hd : d ∣ q)
    (ψ : DirichletCharacter ℂ d) (X : ℕ) :
    psiChi X (DirichletCharacter.changeLevel hd ψ) =
      psiChi X ψ - ∑ p ∈ q.primeFactors,
        ∑ a ∈ Finset.Icc 1 (Nat.log p X),
          (Real.log p : ℂ) * ψ (p : ZMod d) ^ a := by
  rw [psiChi_changeLevel_eq_sub_correction174 hd ψ X]
  change psiChi X ψ - correction174 q ψ X =
    psiChi X ψ - ∑ p ∈ q.primeFactors,
      ∑ a ∈ Finset.Icc 1 (Nat.log p X), (Real.log p : ℂ) * ψ (p : ZMod d) ^ a
  rw [correction_eq_primePowers174]

/-! ## Conductor grouping of sums over all characters mod `q` -/

/-- Lift a Dirichlet character of level `d` to level `q` when `d ∣ q`
(junk value `1` otherwise). On divisors this is `changeLevel`. -/
noncomputable def liftChar174 (q d : ℕ) (ψ : DirichletCharacter ℂ d) :
    DirichletCharacter ℂ q :=
  if h : d ∣ q then DirichletCharacter.changeLevel h ψ else 1

/-- On a divisor `d ∣ q`, `liftChar174 q d` is `changeLevel`. -/
theorem liftChar174_eq {q d : ℕ} (h : d ∣ q) (ψ : DirichletCharacter ℂ d) :
    liftChar174 q d ψ = DirichletCharacter.changeLevel h ψ :=
  dite_eq_left h

/-- **Conductor grouping (Phase 174):** any sum over all characters mod `q`
regroups over conductors `d ∣ q` and primitive characters mod `d`:
`Σ_{χ mod q} F χ = Σ_{d ∣ q} Σ_{ψ prim. mod d} F (liftChar174 q d ψ)`.
The fibre of `χ ↦ χ.conductor` at `d` is the image of the primitive characters mod
`d` under `changeLevel` (bijective: `conductor_changeLevel`,
`changeLevel_injective`, `changeLevel_primitiveCharacter`). -/
theorem sum_eq_sum_primitive_of_lift174 {q : ℕ} [NeZero q] {M : Type*}
    [AddCommMonoid M] (F : DirichletCharacter ℂ q → M) :
    (∑ χ : DirichletCharacter ℂ q, F χ) =
      ∑ d ∈ q.divisors,
        ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
          F (liftChar174 q d ψ) := by
  have hmaps : ∀ χ : DirichletCharacter ℂ q,
      χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) →
        χ.conductor ∈ q.divisors := fun χ _ =>
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩
  calc (∑ χ : DirichletCharacter ℂ q, F χ)
      = ∑ d ∈ q.divisors, ∑ χ ∈ Finset.univ.filter
            (fun χ : DirichletCharacter ℂ q => χ.conductor = d), F χ :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ d ∈ q.divisors,
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            F (liftChar174 q d ψ) := by
        apply Finset.sum_congr rfl
        intro d hdmem
        have hd : d ∣ q := (Nat.mem_divisors.mp hdmem).1
        refine (Finset.sum_bij
          (i := fun ψ _ => DirichletCharacter.changeLevel hd ψ) ?_ ?_ ?_ ?_).symm
        · intro ψ hψ
          obtain ⟨-, hprim⟩ := Finset.mem_filter.mp hψ
          have hcond : (DirichletCharacter.changeLevel hd ψ).conductor = d := by
            rw [DirichletCharacter.conductor_changeLevel]
            exact hprim
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩
        · intro ψ₁ _ ψ₂ _ h
          exact DirichletCharacter.changeLevel_injective hd h
        · intro χ hχ
          obtain ⟨-, hcond⟩ := Finset.mem_filter.mp hχ
          obtain rfl : d = χ.conductor := hcond.symm
          exact ⟨χ.primitiveCharacter,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              χ.primitiveCharacter_isPrimitive⟩,
            DirichletCharacter.changeLevel_primitiveCharacter χ⟩
        · intro ψ _
          rw [liftChar174_eq hd ψ]

/-- **Conductor grouping for `ψ(X, χ)` (G2, Phase 174):**
`Σ_{χ mod q} ψ(X,χ) = Σ_{d ∣ q} Σ_{ψ prim. mod d} ψ(X, liftChar174 q d ψ)`. -/
theorem sum_psiChi_eq_sum_primitive174 {q : ℕ} [NeZero q] (X : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, psiChi X χ) =
      ∑ d ∈ q.divisors,
        ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
          psiChi X (liftChar174 q d ψ) :=
  sum_eq_sum_primitive_of_lift174 (fun χ => psiChi X χ)

/-- **Number of characters by conductor:** `Σ_{d ∣ q} #{ψ prim. mod d} = φ(q)`
(the grouping identity applied to the constant function `1`). -/
theorem sum_card_primitive_eq_totient174 {q : ℕ} [NeZero q] :
    (∑ d ∈ q.divisors,
        (Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive)).card) =
      q.totient := by
  have h := sum_eq_sum_primitive_of_lift174 (q := q) (M := ℕ) (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h
  push_cast at h
  rw [← h, Fintype.card_eq_nat_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]

/-! ## The arithmetic-progression form `ψ(X; q, 1)` -/

/-- **`ψ(X; q, 1)` as the character average:** from `psiAP_eq_sum_char` at
`a = 1` (`χ 1 = 1`, `conj 1 = 1`),
`ψ(X; q, 1) = φ(q)⁻¹ Σ_χ ψ(X, χ)`. -/
theorem psiAP_one_eq_avg_sum_char174 {q : ℕ} [NeZero q] (X : ℕ) :
    ((psiAP X q 1 : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, psiChi X χ := by
  have h := psiAP_eq_sum_char (q := q) (a := 1) (X := X)
    (show IsUnit ((1 : ℕ) : ZMod q) by rw [Nat.cast_one]; exact isUnit_one)
  simpa using h

/-- **Grouped AP form (G2, Phase 174):**
`ψ(X; q, 1) = φ(q)⁻¹ Σ_{d ∣ q} Σ_{ψ prim. mod d} ψ(X, liftChar174 q d ψ)`. -/
theorem psiAP_eq_grouped174 {q : ℕ} [NeZero q] (X : ℕ) :
    ((psiAP X q 1 : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ *
        ∑ d ∈ q.divisors,
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            psiChi X (liftChar174 q d ψ) := by
  rw [psiAP_one_eq_avg_sum_char174, sum_psiChi_eq_sum_primitive174]

/-- **Grouped AP form with the correction split (G2, Phase 174):**
`ψ(X; q, 1) = φ(q)⁻¹ Σ_{d ∣ q} Σ_{ψ prim. mod d} (ψ(X, ψ) − correction174 q ψ X)`,
where the correction is supported on prime powers whose prime divides `q`
and has norm `≤ ω(q) log X`. -/
theorem psiAP_eq_grouped_correction174 {q : ℕ} [NeZero q] (X : ℕ) :
    ((psiAP X q 1 : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ *
        ∑ d ∈ q.divisors,
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            (psiChi X ψ - correction174 q ψ X) := by
  rw [psiAP_eq_grouped174]
  congr 1
  apply Finset.sum_congr rfl
  intro d hdmem
  apply Finset.sum_congr rfl
  intro ψ _
  rw [liftChar174_eq (Nat.mem_divisors.mp hdmem).1 ψ]
  exact psiChi_changeLevel_eq_sub_correction174 _ ψ X

/-! ## Norm bound for the grouped correction, and the case `q = 2ℓ` -/

/-- Split the grouped sum of `ψ(X, ψ) − correction` into its two parts. -/
theorem sum_primitive_correction_split174 {q : ℕ} [NeZero q] (X : ℕ) :
    (∑ d ∈ q.divisors,
        ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
          (psiChi X ψ - correction174 q ψ X))
      = (∑ d ∈ q.divisors,
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            psiChi X ψ)
        - ∑ d ∈ q.divisors,
            ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
              correction174 q ψ X := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_sub_distrib]

/-- **AP minus primitive part = grouped correction (Phase 174):**
`ψ(X; q, 1) − φ(q)⁻¹ Σ_{d ∣ q} Σ_{ψ prim. mod d} ψ(X, ψ)
 = −φ(q)⁻¹ Σ_{d ∣ q} Σ_{ψ prim. mod d} correction174 q ψ X`. -/
theorem psiAP_sub_primitive_eq_neg_correction174 {q : ℕ} [NeZero q] (X : ℕ) :
    ((psiAP X q 1 : ℝ) : ℂ) -
      (q.totient : ℂ)⁻¹ *
        ∑ d ∈ q.divisors,
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            psiChi X ψ =
      -((q.totient : ℂ)⁻¹ *
        ∑ d ∈ q.divisors,
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            correction174 q ψ X) := by
  rw [psiAP_eq_grouped_correction174, sum_primitive_correction_split174]
  ring

/-- **Grouped correction is `≤ φ(q) · ω(q) · log X` (Phase 174):** the
correction terms are bounded individually by `ω(q) log X`
(`correction_norm_le174`) and there are `φ(q)` primitive characters in total
(`sum_card_primitive_eq_totient174`). -/
theorem norm_sum_primitive_correction_le174 {q : ℕ} [NeZero q] (X : ℕ) :
    ‖∑ d ∈ q.divisors,
      ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
        correction174 q ψ X‖
      ≤ (q.totient : ℝ) * ((q.primeFactors.card : ℝ) * Real.log X) := by
  calc ‖∑ d ∈ q.divisors,
        ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
          correction174 q ψ X‖
      ≤ ∑ d ∈ q.divisors,
          ‖∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            correction174 q ψ X‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ q.divisors,
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            ‖correction174 q ψ X‖ := by
        apply Finset.sum_le_sum
        intro d _
        exact norm_sum_le _ _
    _ ≤ ∑ d ∈ q.divisors,
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            ((q.primeFactors.card : ℝ) * Real.log X) := by
        apply Finset.sum_le_sum
        intro d _
        apply Finset.sum_le_sum
        intro ψ _
        exact correction_norm_le174 ψ X
    _ = (q.totient : ℝ) * ((q.primeFactors.card : ℝ) * Real.log X) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.sum_mul]
        rw [show (∑ d ∈ q.divisors,
            ((Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive)).card : ℝ))
            = (q.totient : ℝ) from by
          rw [← Nat.cast_sum, sum_card_primitive_eq_totient174]]

/-- `ω(2ℓ) ≤ 3` for prime `ℓ`: every prime dividing `2ℓ` is `2` or `ℓ`. -/
theorem primeFactors_two_mul_prime_card_le174 {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (2 * ℓ).primeFactors.card ≤ 3 := by
  have hsub : (2 * ℓ).primeFactors ⊆ ({2, ℓ} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpp, hpdvd, -⟩ := Nat.mem_primeFactors.mp hp
    rcases hpp.dvd_mul.mp hpdvd with h | h
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h
      simp [hp2]
    · have hpe : p = ℓ := (Nat.prime_dvd_prime_iff_eq hpp hℓ).mp h
      simp [hpe]
  calc (2 * ℓ).primeFactors.card ≤ ({2, ℓ} : Finset ℕ).card :=
        Finset.card_le_card hsub
    _ ≤ 3 := by
        have h2 : ({2, ℓ} : Finset ℕ).card ≤ 2 := by
          simpa using Finset.card_insert_le 2 ({ℓ} : Finset ℕ)
        omega

/-- **G2 at `q = 2ℓ`, exact form (Phase 174):** for prime `ℓ` (the intended
case is odd `ℓ`),
`ψ(X; 2ℓ, 1) = φ(2ℓ)⁻¹ Σ_{d ∣ 2ℓ} Σ_{ψ prim. mod d}
(ψ(X, ψ) − correction174 (2ℓ) ψ X)`. -/
theorem psiAP_two_mul_prime_eq_grouped174 {ℓ : ℕ} (hℓ : ℓ.Prime) (X : ℕ) :
    ((psiAP X (2 * ℓ) 1 : ℝ) : ℂ) =
      ((2 * ℓ).totient : ℂ)⁻¹ *
        ∑ d ∈ (2 * ℓ).divisors,
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            (psiChi X ψ - correction174 (2 * ℓ) ψ X) := by
  have hne2ℓ : NeZero (2 * ℓ) := ⟨by have := hℓ.two_le; omega⟩
  exact psiAP_eq_grouped_correction174 X

/-- **G2 at `q = 2ℓ`, bound form (Phase 174):** for prime `ℓ` (intended: odd),
`‖ψ(X; 2ℓ, 1) − φ(2ℓ)⁻¹ Σ_{d ∣ 2ℓ} Σ_{ψ prim. mod d} ψ(X, ψ)‖ ≤ 3 log X`.
The conductor grouping collapses the character sum to primitive ones at cost
`ω(2ℓ) log X ≤ 3 log X`. -/
theorem psiAP_two_mul_prime_correction_norm_le174 {ℓ : ℕ} (hℓ : ℓ.Prime) (X : ℕ) :
    ‖((psiAP X (2 * ℓ) 1 : ℝ) : ℂ) -
      ((2 * ℓ).totient : ℂ)⁻¹ *
        ∑ d ∈ (2 * ℓ).divisors,
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            psiChi X ψ‖ ≤ 3 * Real.log X := by
  have hne2ℓ : NeZero (2 * ℓ) := ⟨by have := hℓ.two_le; omega⟩
  rw [psiAP_sub_primitive_eq_neg_correction174, norm_neg, norm_mul, norm_inv,
    Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_primitive_correction_le174 X)
    (by positivity : (0 : ℝ) ≤ ((2 * ℓ).totient : ℝ)⁻¹)).trans ?_
  have hφpos : (0 : ℝ) < ((2 * ℓ).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by have := hℓ.two_le; omega)
  have hω : ((2 * ℓ).primeFactors.card : ℝ) ≤ 3 := by
    exact_mod_cast primeFactors_two_mul_prime_card_le174 hℓ
  rcases Nat.eq_zero_or_pos X with hX | hX
  · subst hX
    simp [Real.log_zero]
  · have hlog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
    calc ((2 * ℓ).totient : ℝ)⁻¹ *
          (((2 * ℓ).totient : ℝ) * (((2 * ℓ).primeFactors.card : ℝ) * Real.log X))
        = ((2 * ℓ).primeFactors.card : ℝ) * Real.log X := by
          field_simp
      _ ≤ 3 * Real.log X := mul_le_mul_of_nonneg_right hω hlog

end ProofGen.Erdos479
