module

public import ProofGen.Erdos479.Phase96Exceptions
public import ProofGen.Erdos479.Phase92SignedCapstone

/-!
# Erdős Problem 479: Phase 97 — Explicit Discriminant Conductors

Phase 96 controlled the discriminant prime divisors in the Phase 95
exceptional finsets `E4`/`Ek`, leaving the chosen Phase 57 conductors
`conductorM4`/`conductorMk` (Classical.choose witnesses) as the residual:
their specification is scale-invariant, so prime-divisor control of
`|Norm d|` does not follow from it.

This file discharges that residual by re-choosing the conductors
explicitly as discriminant denominators: for a one-step extension
`E = F⟮x⟯` with `x^N = c` (`c ∈ ℤ`), we take
`d = Algebra.discr F (power basis of x)`, viewed in `𝓞F`.

- **Denominator:** Mathlib's `Algebra.discr_mul_isIntegral_mem_adjoin`
  gives `d • 𝓞E ⊆ 𝓞F[x]`, exactly the denominator property consumed by
  Phase 57's conductor bound (via `mem_conductor_iff`).
- **Prime control:** by `Algebra.discr_powerBasis_eq_norm`,
  `d = ±Norm_{E/F}(f'(x))` for `f = minpoly`. Differentiating
  `X^N − c = f·h` at `x` shows `f'(x) ∣ N·x^(N−1)` in `𝓞E`; taking
  norms over `ℚ` gives: every prime dividing `|Norm_{F/ℚ} d|` divides
  `N` or `c`. For the two steps (`N = 2ℓ`, `c = 4` resp. `c = k`) this
  puts the norm primes in `{2, ℓ}` resp. `{2, ℓ} ∪ pf(k)`.

The Phase 95 splitting lemmas and assembly are then reproved verbatim
with the explicit conductors, giving exception finsets `E4'`/`Ek'`
with `|E4'| ≤ 2`, `|Ek'| ≤ 2 + ω(k)`, hence
`ExceptionBoundHypFour'` unconditionally (for `k ≠ 0`) and
`UBAveragedHypFour` from `UniformPrimeIdealUpperHypFour` alone. The
remaining named hypotheses downstream are only
`UniformPrimeIdealUpperHypFour`, `abc`, and `HTADFour`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-- **Explicit discriminant conductor (generic one-step form).**
For `E = F⟮x⟯` with `x^N = c` (`c ∈ ℤ`), the discriminant of the power
basis of `x` gives a nonzero `d ∈ 𝓞F` with:

- the denominator property `d • 𝓞E ⊆ 𝓞F[x]`;
- the Phase 57 coprimality conclusion away from `|Norm d|`;
- prime control: every prime dividing `|Norm d|` divides `N` or `c`. -/
theorem exists_explicit_conductor {F E : Type*} [Field F] [Field E]
    [NumberField F] [NumberField E] [Algebra F E] {x : 𝓞 E}
    (hEgen : IntermediateField.adjoin F {x.1} = ⊤)
    {N : ℕ} {c : ℤ} (hN : N ≠ 0)
    (hxpow : x ^ N = algebraMap (𝓞 F) (𝓞 E) ((c : 𝓞 F))) :
    ∃ d : 𝓞 F, d ≠ 0 ∧
      (∀ y : 𝓞 E, algebraMap (𝓞 F) (𝓞 E) d * y ∈ Algebra.adjoin (𝓞 F) {x}) ∧
      (∀ {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 F)} [P.IsPrime]
        (hP : P.LiesOver (Ideal.span {(p : ℤ)})),
        ¬ p ∣ (Algebra.norm ℤ d).natAbs →
        (conductor (𝓞 F) x).comap (algebraMap (𝓞 F) (𝓞 E)) ⊔ P = ⊤) ∧
      (∀ p : ℕ, p.Prime → p ∣ (Algebra.norm ℤ d).natAbs →
        p ∣ N ∨ p ∣ c.natAbs) := by
  classical
  have hxF : IsIntegral F (x : E) := x.2.tower_top
  have hxOF : IsIntegral (𝓞 F) (x : E) := x.2.tower_top
  have hxO : IsIntegral (𝓞 F) x := Algebra.IsIntegral.isIntegral x
  have hgenAlg : Algebra.adjoin F {(x : E)} = ⊤ := by
    have h := algebra_adjoin_eq_top_of_adjoin_eq_top hEgen
    simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using h
  set pb : PowerBasis F E := PowerBasis.ofAdjoinEqTop hxF hgenAlg with hpb
  have hpbgen : pb.gen = (x : E) := PowerBasis.ofAdjoinEqTop_gen hxF hgenAlg
  set dF : F := Algebra.discr F pb.basis with hdF
  have hdint : IsIntegral ℤ dF :=
    Algebra.discr_isIntegral F (fun i => by
      rw [pb.basis_eq_pow i, hpbgen]
      exact x.2.pow _)
  set d : 𝓞 F := ⟨dF, hdint⟩ with hd
  have hd0 : d ≠ 0 := by
    intro h0
    have hval : dF = 0 := by
      have h := congrArg (fun y : 𝓞 F => (y : F)) h0
      rw [hd] at h
      exact h
    exact Algebra.discr_not_zero_of_basis F pb.basis hval
  -- Denominator property, from `Algebra.discr_mul_isIntegral_mem_adjoin`.
  have hdenom : ∀ y : 𝓞 E,
      algebraMap (𝓞 F) (𝓞 E) d * y ∈ Algebra.adjoin (𝓞 F) {x} := by
    intro y
    have hyOF : IsIntegral (𝓞 F) (y : E) := y.2.tower_top
    have hmemE : dF • (y : E) ∈ Algebra.adjoin (𝓞 F) {pb.gen} :=
      Algebra.discr_mul_isIntegral_mem_adjoin F (B := pb)
        (by rw [hpbgen]; exact hxOF) hyOF
    rw [hpbgen, Algebra.adjoin_singleton_eq_range_aeval] at hmemE
    obtain ⟨p, hp⟩ := hmemE
    have hmem : Polynomial.aeval x p ∈ Algebra.adjoin (𝓞 F) {x} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨p, rfl⟩
    have heq : algebraMap (𝓞 F) (𝓞 E) d * y = Polynomial.aeval x p := by
      apply Subtype.ext
      have hcoe : ((algebraMap (𝓞 F) (𝓞 E) d * y : 𝓞 E) : E) = dF • (y : E) := by
        rw [hd]
        simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_mul,
          ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
          IsScalarTower.algebraMap_apply (𝓞 F) F E,
          ← NumberField.RingOfIntegers.coe_eq_algebraMap, Algebra.smul_def]
        congr 1
      refine hcoe.trans ?_
      rw [← hp, NumberField.RingOfIntegers.coe_eq_algebraMap]
      exact Polynomial.aeval_algebraMap_apply E x p
    rw [heq]
    exact hmem
  have hdmem : d ∈ (conductor (𝓞 F) x).comap (algebraMap (𝓞 F) (𝓞 E)) := by
    rw [Ideal.mem_comap, mem_conductor_iff]
    exact hdenom
  -- Coprimality conclusion, mirroring `exists_conductor_bound` (Phase 57).
  have hsup : ∀ {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 F)} [P.IsPrime]
      (hP : P.LiesOver (Ideal.span {(p : ℤ)})),
      ¬ p ∣ (Algebra.norm ℤ d).natAbs →
      (conductor (𝓞 F) x).comap (algebraMap (𝓞 F) (𝓞 E)) ⊔ P = ⊤ := by
    intro p hp P _ hP hpnorm
    haveI : Fact p.Prime := ⟨hp⟩
    haveI := hP
    have hmem_p : ((p : ℕ) : 𝓞 F) ∈ P :=
      (mem_liesOver_span_iff F hp (inferInstance : P.IsPrime)).mp hP
    have hPne : P ≠ ⊥ := by
      intro hbot
      rw [hbot] at hmem_p
      exact (Nat.cast_ne_zero.mpr hp.pos.ne') (Ideal.mem_bot.mp hmem_p)
    haveI : P.IsMaximal := (inferInstance : P.IsPrime).isMaximal hPne
    have hdP : d ∉ P := fun hdmemP =>
      hpnorm (dvd_norm_natAbs_of_mem_liesOver hp hP hdmemP)
    exact conductor_sup_eq_top_of_mem_not_mem hdmem hdP
  -- Prime control of the norm.
  have hprime : ∀ p : ℕ, p.Prime → p ∣ (Algebra.norm ℤ d).natAbs →
      p ∣ N ∨ p ∣ c.natAbs := by
    -- Factor `X^N − c = f · h` over `𝓞F` and differentiate at `x`.
    have haevalg : aeval x (X ^ N - C ((c : 𝓞 F)) : (𝓞 F)[X]) = 0 := by
      simp only [map_sub, aeval_X_pow, aeval_C]
      rw [hxpow, sub_self]
    obtain ⟨hfac, hhfac⟩ := minpoly.isIntegrallyClosed_dvd hxO haevalg
    set a𝓞 : 𝓞 E := Polynomial.aeval x (derivative (minpoly (𝓞 F) x)) with ha𝓞
    have hadvd : a𝓞 ∣ ((N : 𝓞 E)) * x ^ (N - 1) := by
      refine ⟨Polynomial.aeval x hfac, ?_⟩
      have h1 : aeval x (derivative (X ^ N - C ((c : 𝓞 F)) : (𝓞 F)[X])) =
          aeval x (derivative (minpoly (𝓞 F) x)) * aeval x hfac := by
        rw [hhfac, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval,
          zero_mul, add_zero]
      have h2 : aeval x (derivative (X ^ N - C ((c : 𝓞 F)) : (𝓞 F)[X])) =
          ((N : 𝓞 E)) * x ^ (N - 1) := by
        rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul,
          aeval_C, aeval_X_pow]
        simp
      rw [← h2, h1]
    -- Identify `f'(x)` over `F` with the coe of `a𝓞`.
    have hminF : minpoly F (x : E) =
        (minpoly (𝓞 F) x).map (algebraMap (𝓞 F) F) := by
      have h := minpoly.isIntegrallyClosed_eq_field_fractions F E hxO
      simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using h
    have haE : (a𝓞 : E) =
        Polynomial.aeval (x : E) (derivative (minpoly F (x : E))) := by
      rw [ha𝓞, hminF, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
      simp only [← Polynomial.aeval_algebraMap_apply E x,
        NumberField.RingOfIntegers.coe_eq_algebraMap]
    -- `dF = ± Norm_{E/F}(f'(x))`.
    have hdiscr : dF = (-1) ^ (Module.finrank F E * (Module.finrank F E - 1) / 2) *
        Algebra.norm F (a𝓞 : E) := by
      rw [hdF, Algebra.discr_powerBasis_eq_norm F pb, hpbgen, ← haE]
    -- Norms over `ℚ`: `|Norm d| = |Norm a𝓞|`.
    have hnatAbs : (Algebra.norm ℤ d).natAbs = (Algebra.norm ℤ a𝓞).natAbs := by
      have h1 : (Algebra.norm ℤ d : ℚ) =
          (((-1 : ℚ) ^ (Module.finrank F E * (Module.finrank F E - 1) / 2)) ^
            (Module.finrank ℚ F)) * (Algebra.norm ℤ a𝓞 : ℚ) := by
        rw [Algebra.coe_norm_int]
        have hdcoe : (d : F) = dF := rfl
        rw [hdcoe, hdiscr]
        have hnormsign : Algebra.norm ℚ
            (((-1 : F) ^ (Module.finrank F E * (Module.finrank F E - 1) / 2)) :
              F) = ((-1 : ℚ) ^
                (Module.finrank F E * (Module.finrank F E - 1) / 2)) ^
                  (Module.finrank ℚ F) := by
          have hcast : (((-1 : F) ^
                (Module.finrank F E * (Module.finrank F E - 1) / 2)) : F) =
              algebraMap ℚ F ((-1 : ℚ) ^
                (Module.finrank F E * (Module.finrank F E - 1) / 2)) := by
            simp
          rw [hcast, Algebra.norm_algebraMap]
        rw [map_mul, hnormsign, Algebra.norm_norm]
        congr 1
        exact (Algebra.coe_norm_int a𝓞).symm
      have hsign : (((-1 : ℚ) ^ (Module.finrank F E * (Module.finrank F E - 1) / 2)) ^
            (Module.finrank ℚ F)) = 1 ∨
          (((-1 : ℚ) ^ (Module.finrank F E * (Module.finrank F E - 1) / 2)) ^
            (Module.finrank ℚ F)) = -1 := by
        rw [← pow_mul]
        rcases Nat.even_or_odd
          ((Module.finrank F E * (Module.finrank F E - 1) / 2) *
            Module.finrank ℚ F) with h | h
        · exact Or.inl h.neg_one_pow
        · exact Or.inr h.neg_one_pow
      rcases hsign with h | h
      · rw [h, one_mul] at h1
        have h2 : Algebra.norm ℤ d = Algebra.norm ℤ a𝓞 := by exact_mod_cast h1
        rw [h2]
      · rw [h] at h1
        have h2 : Algebra.norm ℤ d = -Algebra.norm ℤ a𝓞 := by
          have h1' : (Algebra.norm ℤ d : ℚ) =
              ((-Algebra.norm ℤ a𝓞 : ℤ) : ℚ) := by push_cast; linarith [h1]
          exact_mod_cast h1'
        rw [h2, Int.natAbs_neg]
    -- Norm computations for `N` and `x`.
    have hfinpos : 0 < Module.finrank ℚ E := Module.finrank_pos
    have hnormN : Algebra.norm ℤ ((N : 𝓞 E)) = (N : ℤ) ^ (Module.finrank ℚ E) := by
      have h1 : ((Algebra.norm ℤ ((N : 𝓞 E)) : ℤ) : ℚ) =
          ((N : ℚ)) ^ (Module.finrank ℚ E) := by
        rw [Algebra.coe_norm_int]
        have hcast : (((N : 𝓞 E) : 𝓞 E) : E) = algebraMap ℚ E (N : ℚ) := by simp
        rw [hcast, Algebra.norm_algebraMap]
      have h2 : (((N : ℤ) ^ (Module.finrank ℚ E) : ℤ) : ℚ) =
          ((N : ℚ)) ^ (Module.finrank ℚ E) := by push_cast; ring
      rw [← h2] at h1
      exact_mod_cast h1
    have hnormx : (Algebra.norm ℤ x) ^ N = (c : ℤ) ^ (Module.finrank ℚ E) := by
      have hxEc : ((x : E)) ^ N = algebraMap ℚ E (c : ℚ) := by
        have h := congrArg (fun y : 𝓞 E => (y : E)) hxpow
        show ((x ^ N : 𝓞 E) : E) = algebraMap ℚ E (c : ℚ)
        rw [h]
        simp [IsScalarTower.algebraMap_apply (𝓞 F) F E,
          NumberField.RingOfIntegers.coe_eq_algebraMap]
      have h1 : (((Algebra.norm ℤ x) ^ N : ℤ) : ℚ) =
          ((c : ℚ)) ^ (Module.finrank ℚ E) := by
        have hcast : (((Algebra.norm ℤ x) ^ N : ℤ) : ℚ) =
            (Algebra.norm ℚ (x : E)) ^ N := by
          push_cast
          rw [Algebra.coe_norm_int]
        rw [hcast, ← map_pow, hxEc, Algebra.norm_algebraMap]
      have h2 : (((c : ℤ) ^ (Module.finrank ℚ E) : ℤ) : ℚ) =
          ((c : ℚ)) ^ (Module.finrank ℚ E) := by push_cast; ring
      rw [← h2] at h1
      exact_mod_cast h1
    intro p hp hpdvd
    rw [hnatAbs] at hpdvd
    have hnormdvd : (Algebra.norm ℤ a𝓞).natAbs ∣
        ((N : ℤ) ^ (Module.finrank ℚ E) * (Algebra.norm ℤ x) ^ (N - 1)).natAbs := by
      obtain ⟨w, hw⟩ := hadvd
      have hzz : Algebra.norm ℤ a𝓞 ∣
          Algebra.norm ℤ (((N : 𝓞 E)) * x ^ (N - 1)) :=
        ⟨Algebra.norm ℤ w, by rw [hw, map_mul]⟩
      rw [map_mul, map_pow, hnormN] at hzz
      exact Int.natAbs_dvd_natAbs.mpr hzz
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow] at hnormdvd
    simp only [Int.natAbs_natCast] at hnormdvd
    rcases (hp.dvd_mul.mp (dvd_trans hpdvd hnormdvd)) with hNp | hxp
    · exact Or.inl (hp.dvd_of_dvd_pow hNp)
    · right
      have hpx : p ∣ (Algebra.norm ℤ x).natAbs := hp.dvd_of_dvd_pow hxp
      have hpxN : p ∣ ((Algebra.norm ℤ x) ^ N).natAbs := by
        rw [Int.natAbs_pow]
        exact dvd_trans hpx (dvd_pow_self _ hN)
      rw [hnormx, Int.natAbs_pow] at hpxN
      exact hp.dvd_of_dvd_pow hpxN
  exact ⟨d, hd0, hdenom, hsup, hprime⟩

/-- Explicit discriminant conductor for the `M4` step: the discriminant
of the power basis of `α` over `Fcyc` (Phase 97, cf. `conductorM4`). -/
noncomputable def discrConductorM4 (ℓ : ℕ) (k : ℤ) : 𝓞 (Fcyc ℓ 1 k) :=
  if h : ℓ ≠ 0 then
    Classical.choose (exists_explicit_conductor (F := Fcyc ℓ 1 k) (E := Falpha ℓ 1 k)
      (x := alphaO ℓ 1 k h) (N := 2 * ℓ) (c := 4)
      (adjoin_alphaFa_eq_top ℓ 1 h k) (by omega)
      (by simpa using alphaO_pow h one_ne_zero k))
  else 0

/-- Specification of `discrConductorM4` (same shape as `conductorM4_spec`). -/
theorem discrConductorM4_spec {ℓ : ℕ} (hℓ : ℓ ≠ 0) (k : ℤ) :
    discrConductorM4 ℓ k ≠ 0 ∧ ∀ {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 (Fcyc ℓ 1 k))}
      [P.IsPrime] (hP : P.LiesOver (Ideal.span {(p : ℤ)})),
      ¬ p ∣ (Algebra.norm ℤ (discrConductorM4 ℓ k)).natAbs →
      (conductor (𝓞 (Fcyc ℓ 1 k)) (alphaO ℓ 1 k hℓ)).comap
        (algebraMap (𝓞 (Fcyc ℓ 1 k)) (𝓞 (Falpha ℓ 1 k))) ⊔ P = ⊤ := by
  have hex := exists_explicit_conductor (F := Fcyc ℓ 1 k) (E := Falpha ℓ 1 k)
    (x := alphaO ℓ 1 k hℓ) (N := 2 * ℓ) (c := 4)
    (adjoin_alphaFa_eq_top ℓ 1 hℓ k) (by omega)
    (by simpa using alphaO_pow hℓ one_ne_zero k)
  rw [discrConductorM4, dif_pos hℓ]
  exact ⟨(Classical.choose_spec hex).1, (Classical.choose_spec hex).2.2.1⟩

/-- Prime control for `discrConductorM4`: primes dividing its norm
divide `2ℓ` or `4`. -/
theorem discrConductorM4_primeControl {ℓ : ℕ} (hℓ : ℓ ≠ 0) (k : ℤ) (p : ℕ)
    (hp : p.Prime)
    (hpdvd : p ∣ (Algebra.norm ℤ (discrConductorM4 ℓ k)).natAbs) :
    p ∣ 2 * ℓ ∨ p ∣ 4 := by
  have hex := exists_explicit_conductor (F := Fcyc ℓ 1 k) (E := Falpha ℓ 1 k)
    (x := alphaO ℓ 1 k hℓ) (N := 2 * ℓ) (c := 4)
    (adjoin_alphaFa_eq_top ℓ 1 hℓ k) (by omega)
    (by simpa using alphaO_pow hℓ one_ne_zero k)
  rw [discrConductorM4, dif_pos hℓ] at hpdvd
  have h := (Classical.choose_spec hex).2.2.2 p hp hpdvd
  simpa using h

/-- Explicit discriminant conductor for the `Mk` step: the discriminant
of the power basis of `β` over `Fcyc` (Phase 97, cf. `conductorMk`). -/
noncomputable def discrConductorMk (ℓ : ℕ) (k : ℤ) : 𝓞 (Fcyc 1 ℓ k) :=
  if h : ℓ ≠ 0 ∧ k ≠ 0 then
    Classical.choose (exists_explicit_conductor (F := Fcyc 1 ℓ k) (E := Mk ℓ k)
      (x := betaOMk ℓ k h.1 h.2) (N := 2 * ℓ) (c := k)
      (adjoin_betaMk_eq_top h.1 h.2) (by omega)
      (betaOMk_pow h.1 h.2))
  else 0

/-- Specification of `discrConductorMk` (same shape as `conductorMk_spec`). -/
theorem discrConductorMk_spec {ℓ : ℕ} (hℓ : ℓ ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    discrConductorMk ℓ k ≠ 0 ∧ ∀ {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 (Fcyc 1 ℓ k))}
      [P.IsPrime] (hP : P.LiesOver (Ideal.span {(p : ℤ)})),
      ¬ p ∣ (Algebra.norm ℤ (discrConductorMk ℓ k)).natAbs →
      (conductor (𝓞 (Fcyc 1 ℓ k)) (betaOMk ℓ k hℓ hk)).comap
        (algebraMap (𝓞 (Fcyc 1 ℓ k)) (𝓞 (Mk ℓ k))) ⊔ P = ⊤ := by
  have hex := exists_explicit_conductor (F := Fcyc 1 ℓ k) (E := Mk ℓ k)
    (x := betaOMk ℓ k hℓ hk) (N := 2 * ℓ) (c := k)
    (adjoin_betaMk_eq_top hℓ hk) (by omega) (betaOMk_pow hℓ hk)
  rw [discrConductorMk, dif_pos ⟨hℓ, hk⟩]
  exact ⟨(Classical.choose_spec hex).1, (Classical.choose_spec hex).2.2.1⟩

/-- Prime control for `discrConductorMk`: primes dividing its norm
divide `2ℓ` or `k`. -/
theorem discrConductorMk_primeControl {ℓ : ℕ} (hℓ : ℓ ≠ 0) {k : ℤ} (hk : k ≠ 0)
    (p : ℕ) (hp : p.Prime)
    (hpdvd : p ∣ (Algebra.norm ℤ (discrConductorMk ℓ k)).natAbs) :
    p ∣ 2 * ℓ ∨ p ∣ k.natAbs := by
  have hex := exists_explicit_conductor (F := Fcyc 1 ℓ k) (E := Mk ℓ k)
    (x := betaOMk ℓ k hℓ hk) (N := 2 * ℓ) (c := k)
    (adjoin_betaMk_eq_top hℓ hk) (by omega) (betaOMk_pow hℓ hk)
  rw [discrConductorMk, dif_pos ⟨hℓ, hk⟩] at hpdvd
  exact (Classical.choose_spec hex).2.2.2 p hp hpdvd

/-- Exceptional primes for the `M4` splitting characterization with the
explicit discriminant conductor: prime divisors of
`2ℓ · |Norm dα| · |discr M4|`. -/
noncomputable def E4' (ℓ : ℕ) (k : ℤ) : Finset ℕ :=
  ((2 * ℓ) * (Algebra.norm ℤ (discrConductorM4 ℓ k)).natAbs *
    (NumberField.discr (Falpha ℓ 1 k)).natAbs).primeFactors

/-- Exceptional primes for the `Mk` splitting characterization with the
explicit discriminant conductor: prime divisors of
`2ℓ · |Norm dβ| · |discr Mk| · |k|`. -/
noncomputable def Ek' (ℓ : ℕ) (k : ℤ) : Finset ℕ :=
  ((2 * ℓ) * (Algebra.norm ℤ (discrConductorMk ℓ k)).natAbs *
    (NumberField.discr (Mk ℓ k)).natAbs * k.natAbs).primeFactors

/-- The `M4'` exception integer is nonzero. -/
theorem excInt4'_ne_zero {ℓ : ℕ} (hℓ : ℓ ≠ 0) (k : ℤ) :
    (2 * ℓ) * (Algebra.norm ℤ (discrConductorM4 ℓ k)).natAbs *
      (NumberField.discr (Falpha ℓ 1 k)).natAbs ≠ 0 := by
  refine Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) hℓ) ?_) ?_
  · exact Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr (discrConductorM4_spec hℓ k).1)
  · exact Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero _)

/-- The `Mk'` exception integer is nonzero (for `k ≠ 0`). -/
theorem excIntk'_ne_zero {ℓ : ℕ} (hℓ : ℓ ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    (2 * ℓ) * (Algebra.norm ℤ (discrConductorMk ℓ k)).natAbs *
      (NumberField.discr (Mk ℓ k)).natAbs * k.natAbs ≠ 0 := by
  refine Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero
    (Nat.mul_ne_zero (by norm_num) hℓ) ?_) ?_) ?_
  · exact Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr (discrConductorMk_spec hℓ hk).1)
  · exact Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero _)
  · exact Int.natAbs_ne_zero.mpr hk

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **One-step splitting for `M4` (explicit conductor version).**
Outside `E4' ℓ k`, `M4 ℓ k` splits completely at `p` iff the level
conditions `ℓ ∣ (p-1)/2 ∧ 4^{(p-1)/(2ℓ)} = 1` hold. Proof: the Phase 95
proof with `discrConductorM4_spec` in place of `conductorM4_spec`. -/
theorem splitCompletely_M4_iff' {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    ∀ p : ℕ, p.Prime → p ∉ E4' ℓ k →
      (splitCompletely (M4 ℓ k) p ↔
        ℓ ∣ (p - 1) / 2 ∧ (4 : ZMod p) ^ (((p - 1) / 2) / ℓ) = 1) := by
  classical
  intro p hp hpE
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hp.pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.pos.ne'])
  have hN4 : (2 * ℓ) * (Algebra.norm ℤ (discrConductorM4 ℓ k)).natAbs *
      (NumberField.discr (Falpha ℓ 1 k)).natAbs ≠ 0 := excInt4'_ne_zero hℓ0 k
  have hmem_of_dvd : p ∣ (2 * ℓ) * (Algebra.norm ℤ (discrConductorM4 ℓ k)).natAbs *
        (NumberField.discr (Falpha ℓ 1 k)).natAbs → p ∈ E4' ℓ k := by
    intro ha
    rw [E4', Nat.mem_primeFactors]
    exact ⟨hp, ha, hN4⟩
  have hp2l : ¬ p ∣ 2 * ℓ := fun h => hpE (hmem_of_dvd
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _))
  have hdαp : ¬ p ∣ (Algebra.norm ℤ (discrConductorM4 ℓ k)).natAbs := fun h => hpE
    (hmem_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have hdiscrN : ¬ p ∣ (NumberField.discr (Falpha ℓ 1 k)).natAbs := fun h => hpE
    (hmem_of_dvd (dvd_mul_of_dvd_right h _))
  have hdiscr : ¬ (p : ℤ) ∣ NumberField.discr (Falpha ℓ 1 k) := by
    intro hd
    exact hdiscrN (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
  have hp2ne : p ≠ 2 := by
    intro h
    apply hp2l
    rw [h]
    exact dvd_mul_right 2 _
  have hp4 : ¬ p ∣ 4 := by
    intro hdvd
    apply hp2l
    have hp2 : p = 2 := by
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      have hge := hp.two_le
      interval_cases p
      · rfl
      · norm_num at hdvd
      · norm_num at hp
    rw [hp2]
    exact dvd_mul_right 2 _
  have h4ne : (4 : ZMod p) ≠ 0 :=
    fun h0 => hp4 ((ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h0))
  have h2dvdp1 : 2 ∣ p - 1 := by
    obtain ⟨c, hc⟩ := hp.odd_of_ne_two hp2ne
    exact ⟨c, by omega⟩
  have ht_eq : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' h2dvdp1
  constructor
  · -- Forward: splitting ⟹ level conditions.
    intro hsplit
    have hsplitAll : ∀ (Q : Ideal (𝓞 (M4 ℓ k))), Q.IsPrime →
        ((p : 𝓞 (M4 ℓ k))) ∈ Q →
        Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1 := hsplit.2
    have hsplit_ef : ∀ (Q : Ideal (𝓞 (M4 ℓ k))), Q.IsPrime →
        Q.LiesOver (Ideal.span {(p : ℤ)}) →
        Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1 := fun Q hQ hQL =>
      hsplitAll Q hQ ((mem_liesOver_span_iff (M4 ℓ k) hp hQ).mp hQL)
    have hcyc : ∀ 𝔓 : Ideal (𝓞 (Fcyc ℓ 1 k)), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 := by
      intro 𝔓 hprime hlie
      haveI := hprime
      haveI := hlie
      have h𝔓ne : 𝔓 ≠ ⊥ := by
        have hmem_p : ((p : ℕ) : 𝓞 (Fcyc ℓ 1 k)) ∈ 𝔓 :=
          (mem_liesOver_span_iff (Fcyc ℓ 1 k) hp hprime).mp hlie
        intro hb
        rw [hb] at hmem_p
        exact (Nat.cast_ne_zero.mpr hp.pos.ne') (Ideal.mem_bot.mp hmem_p)
      haveI : 𝔓.IsMaximal := hprime.isMaximal h𝔓ne
      obtain ⟨Q, hQmax, hQlie⟩ :=
        Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (Falpha ℓ 1 k)) 𝔓
      haveI := hQmax
      haveI := hQlie
      haveI hQspan : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff, ← Ideal.under_under (B := 𝓞 (Fcyc ℓ 1 k)),
          ← Ideal.LiesOver.over (A := 𝓞 (Fcyc ℓ 1 k)) (B := 𝓞 (Falpha ℓ 1 k)) (P := Q)
            (p := 𝔓),
          ← Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (Fcyc ℓ 1 k)) (P := 𝔓)
            (p := Ideal.span {(p : ℤ)})]
      obtain ⟨heQ, hfQ⟩ := hsplit_ef Q hQmax.isPrime hQspan
      have hfchain := inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc ℓ 1 k)
        (E := Falpha ℓ 1 k) (p := p) Q hfQ
      have hechain := ramificationIdx_eq_one_and_eq_one_of_tower (F := Fcyc ℓ 1 k)
        (E := Falpha ℓ 1 k) (p := p) Q heQ
      have hunder : Q.under (𝓞 (Fcyc ℓ 1 k)) = 𝔓 :=
        (Ideal.LiesOver.over (A := 𝓞 (Fcyc ℓ 1 k)) (B := 𝓞 (Falpha ℓ 1 k)) (P := Q)
          (p := 𝔓)).symm
      rw [hunder] at hfchain hechain
      exact ⟨hechain.1, hfchain.1⟩
    have h2l : 2 * ℓ ∣ p - 1 := by
      have h := (forall_ramificationInertia_fcyc_iff hℓ0 one_ne_zero k hp
        (by simpa using hp2l)).mp hcyc
      rwa [Nat.lcm_one_right] at h
    obtain ⟨Q₀, hQ₀max, hQ₀lie⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (Falpha ℓ 1 k))
        (Ideal.span {(p : ℤ)})
    haveI := hQ₀max
    haveI := hQ₀lie
    obtain ⟨heQ₀, hfQ₀⟩ := hsplit_ef Q₀ hQ₀max.isPrime hQ₀lie
    have hfchain0 := inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc ℓ 1 k)
      (E := Falpha ℓ 1 k) (p := p) Q₀ hfQ₀
    haveI h𝔓₀lie : (Q₀.under (𝓞 (Fcyc ℓ 1 k))).LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff, Ideal.under_under]
      exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (Falpha ℓ 1 k)) (P := Q₀)
        (p := Ideal.span {(p : ℤ)})
    have hαstep : ∀ 𝔭α : Ideal (𝓞 (Falpha ℓ 1 k)), 𝔭α.IsPrime →
        𝔭α.LiesOver (Q₀.under (𝓞 (Fcyc ℓ 1 k))) →
        𝔭α.ramificationIdx (𝓞 (Fcyc ℓ 1 k)) = 1 ∧
          𝔭α.inertiaDeg (𝓞 (Fcyc ℓ 1 k)) = 1 := by
      intro 𝔭α hprime hlie
      haveI := hprime
      haveI := hlie
      haveI h𝔭span : 𝔭α.LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff, ← Ideal.under_under (B := 𝓞 (Fcyc ℓ 1 k)),
          ← Ideal.LiesOver.over (A := 𝓞 (Fcyc ℓ 1 k)) (B := 𝓞 (Falpha ℓ 1 k))
            (P := 𝔭α) (p := Q₀.under (𝓞 (Fcyc ℓ 1 k))),
          Ideal.under_under (B := 𝓞 (Fcyc ℓ 1 k)),
          ← Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (Falpha ℓ 1 k)) (P := Q₀)
            (p := Ideal.span {(p : ℤ)})]
      obtain ⟨he𝔭, hf𝔭⟩ := hsplit_ef 𝔭α hprime h𝔭span
      exact ⟨(ramificationIdx_eq_one_and_eq_one_of_tower (F := Fcyc ℓ 1 k)
          (E := Falpha ℓ 1 k) (p := p) 𝔭α he𝔭).2,
        (inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc ℓ 1 k)
          (E := Falpha ℓ 1 k) (p := p) 𝔭α hf𝔭).2⟩
    have hrootα : ∃ r : 𝓞 (Fcyc ℓ 1 k) ⧸ (Q₀.under (𝓞 (Fcyc ℓ 1 k))),
        r ^ (2 * ℓ) = Ideal.Quotient.mk (Q₀.under (𝓞 (Fcyc ℓ 1 k)))
          (4 : 𝓞 (Fcyc ℓ 1 k)) := by
      haveI : (Q₀.under (𝓞 (Fcyc ℓ 1 k))).IsPrime := inferInstance
      have hcond := (discrConductorM4_spec hℓ0 k).2 hp h𝔓₀lie hdαp
      have ha4 : ((4 : ℤ) : 𝓞 (Fcyc ℓ 1 k)) ∉ Q₀.under (𝓞 (Fcyc ℓ 1 k)) :=
        intCast_not_mem_of_not_dvd (by simpa using hp4) h𝔓₀lie
      have ha4' : (4 : 𝓞 (Fcyc ℓ 1 k)) ∉ Q₀.under (𝓞 (Fcyc ℓ 1 k)) := by
        simpa using ha4
      exact (lemmaR hp (alphaO_pow hℓ0 one_ne_zero k) (by positivity)
        hp2l h2l h𝔓₀lie hfchain0.1 hcond ha4').mp hαstep
    obtain ⟨eα⟩ := quotientEquivZModOfInertiaDegEqOne hp h𝔓₀lie hfchain0.1
    have hrootαZ : ∃ r : ZMod p, r ^ (2 * ℓ) = (4 : ZMod p) :=
      exists_pow_of_equiv' eα (by simp only [map_ofNat]) hrootα
    have hpow4 : (4 : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 :=
      (exists_pow_zmod_iff hp (by positivity) h2l h4ne).mp hrootαZ
    refine ⟨?_, by rw [Nat.div_div_eq_div_mul]; exact hpow4⟩
    obtain ⟨c, hc⟩ := h2l
    have hcc : 2 * ((p - 1) / 2) = 2 * (ℓ * c) := by
      rw [ht_eq, hc]; ring
    exact ⟨c, Nat.mul_left_cancel (by norm_num) hcc⟩
  · -- Reverse: level conditions ⟹ splitting.
    intro hlevel
    obtain ⟨hmt, hpow4'⟩ := hlevel
    rw [Nat.div_div_eq_div_mul] at hpow4'
    have h2l : 2 * ℓ ∣ p - 1 := by
      obtain ⟨c, hc⟩ := hmt
      refine ⟨c, ?_⟩
      rw [← ht_eq, hc]; ring
    have hcyc : ∀ 𝔓 : Ideal (𝓞 (Fcyc ℓ 1 k)), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 :=
      (forall_ramificationInertia_fcyc_iff hℓ0 one_ne_zero k hp
        (by simpa using hp2l)).mpr (by rwa [Nat.lcm_one_right])
    have hαall : ∀ (𝔓 : Ideal (𝓞 (Fcyc ℓ 1 k))), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        ∀ 𝔭α : Ideal (𝓞 (Falpha ℓ 1 k)), 𝔭α.IsPrime →
          𝔭α.LiesOver 𝔓 →
          𝔭α.ramificationIdx (𝓞 (Fcyc ℓ 1 k)) = 1 ∧
            𝔭α.inertiaDeg (𝓞 (Fcyc ℓ 1 k)) = 1 := by
      intro 𝔓 hprime hlie
      haveI := hprime
      haveI := hlie
      have hf𝔓 : 𝔓.inertiaDeg ℤ = 1 := (hcyc 𝔓 hprime hlie).2
      have hcond := (discrConductorM4_spec hℓ0 k).2 hp hlie hdαp
      have ha4 : ((4 : ℤ) : 𝓞 (Fcyc ℓ 1 k)) ∉ 𝔓 :=
        intCast_not_mem_of_not_dvd (by simpa using hp4) hlie
      have ha4' : (4 : 𝓞 (Fcyc ℓ 1 k)) ∉ 𝔓 := by simpa using ha4
      have hrootαZ : ∃ r : ZMod p, r ^ (2 * ℓ) = (4 : ZMod p) :=
        (exists_pow_zmod_iff hp (by positivity) h2l h4ne).mpr hpow4'
      obtain ⟨eα⟩ := quotientEquivZModOfInertiaDegEqOne hp hlie hf𝔓
      have hrootα : ∃ r : 𝓞 (Fcyc ℓ 1 k) ⧸ 𝔓,
          r ^ (2 * ℓ) = Ideal.Quotient.mk 𝔓 (4 : 𝓞 (Fcyc ℓ 1 k)) :=
        exists_pow_of_equiv eα (by simp only [map_ofNat]) hrootαZ
      exact (lemmaR hp (alphaO_pow hℓ0 one_ne_zero k) (by positivity)
        hp2l h2l hlie hf𝔓 hcond ha4').mpr hrootα
    refine ⟨hp, fun Q hprime hmem => ?_⟩
    haveI := hprime
    have hQlie : Q.LiesOver (Ideal.span {(p : ℤ)}) :=
      (mem_liesOver_span_iff (M4 ℓ k) hp hprime).mpr hmem
    haveI := hQlie
    haveI h𝔓₀lie : (Q.under (𝓞 (Fcyc ℓ 1 k))).LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff, Ideal.under_under]
      exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (M4 ℓ k)) (P := Q)
        (p := Ideal.span {(p : ℤ)})
    have hfQ : Q.inertiaDeg ℤ = 1 := by
      have ht : Q.inertiaDeg ℤ =
          (Q.under (𝓞 (Fcyc ℓ 1 k))).inertiaDeg ℤ *
            Q.inertiaDeg (𝓞 (Fcyc ℓ 1 k)) :=
        Ideal.inertiaDeg_tower (Q.under (𝓞 (Fcyc ℓ 1 k))) Q
      rw [(hcyc _ inferInstance h𝔓₀lie).2,
        (hαall _ inferInstance h𝔓₀lie Q hprime inferInstance).2, mul_one] at ht
      exact ht
    have hne : Q ≠ ⊥ := by
      intro hb
      rw [hb, Ideal.mem_bot] at hmem
      exact (Nat.cast_ne_zero.mpr hp.pos.ne') hmem
    haveI : NeZero Q := ⟨hne⟩
    have hepos : 0 < Q.ramificationIdx ℤ := Q.ramificationIdx_pos ℤ
    have hnotge : ¬ 2 ≤ Q.ramificationIdx ℤ := fun hge =>
      hdiscr (dvd_discr_of_two_le_ramificationIdx (M4 ℓ k) hp hprime hmem hge)
    exact ⟨by omega, hfQ⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **One-step splitting for `Mk` (explicit conductor version).**
Outside `Ek' ℓ k`, `Mk ℓ k` splits completely at `p` iff
`ℓ ∣ (p-1)/2 ∧ k^{(p-1)/(2ℓ)} = 1`. Proof: the Phase 95 proof with
`discrConductorMk_spec` in place of `conductorMk_spec`. -/
theorem splitCompletely_Mk_iff' {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    ∀ p : ℕ, p.Prime → p ∉ Ek' ℓ k →
      (splitCompletely (Mk ℓ k) p ↔
        ℓ ∣ (p - 1) / 2 ∧ ((k : ℤ) : ZMod p) ^ (((p - 1) / 2) / ℓ) = 1) := by
  classical
  intro p hp hpE
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hp.pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.pos.ne'])
  have hNk : (2 * ℓ) * (Algebra.norm ℤ (discrConductorMk ℓ k)).natAbs *
      (NumberField.discr (Mk ℓ k)).natAbs * k.natAbs ≠ 0 := excIntk'_ne_zero hℓ0 hk
  have hmem_of_dvd : p ∣ (2 * ℓ) * (Algebra.norm ℤ (discrConductorMk ℓ k)).natAbs *
        (NumberField.discr (Mk ℓ k)).natAbs * k.natAbs → p ∈ Ek' ℓ k := by
    intro ha
    rw [Ek', Nat.mem_primeFactors]
    exact ⟨hp, ha, hNk⟩
  have hp2l : ¬ p ∣ 2 * ℓ := fun h => hpE (hmem_of_dvd
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _))
  have hdβp : ¬ p ∣ (Algebra.norm ℤ (discrConductorMk ℓ k)).natAbs := fun h => hpE
    (hmem_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  have hdiscrN : ¬ p ∣ (NumberField.discr (Mk ℓ k)).natAbs := fun h => hpE
    (hmem_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have hpk : ¬ p ∣ k.natAbs := fun h => hpE
    (hmem_of_dvd (dvd_mul_of_dvd_right h _))
  have hdiscr : ¬ (p : ℤ) ∣ NumberField.discr (Mk ℓ k) := by
    intro hd
    exact hdiscrN (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
  have hp2ne : p ≠ 2 := by
    intro h
    apply hp2l
    rw [h]
    exact dvd_mul_right 2 _
  have hkne : ((k : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp (by simpa using h0)
    exact hpk (by simpa using Int.natAbs_dvd_natAbs.mpr hdvd)
  have h2dvdp1 : 2 ∣ p - 1 := by
    obtain ⟨c, hc⟩ := hp.odd_of_ne_two hp2ne
    exact ⟨c, by omega⟩
  have ht_eq : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' h2dvdp1
  constructor
  · -- Forward: splitting ⟹ level conditions.
    intro hsplit
    have hsplitAll : ∀ (Q : Ideal (𝓞 (Mk ℓ k))), Q.IsPrime →
        ((p : 𝓞 (Mk ℓ k))) ∈ Q →
        Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1 := hsplit.2
    have hsplit_ef : ∀ (Q : Ideal (𝓞 (Mk ℓ k))), Q.IsPrime →
        Q.LiesOver (Ideal.span {(p : ℤ)}) →
        Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1 := fun Q hQ hQL =>
      hsplitAll Q hQ ((mem_liesOver_span_iff (Mk ℓ k) hp hQ).mp hQL)
    have hcyc : ∀ 𝔓 : Ideal (𝓞 (Fcyc 1 ℓ k)), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 := by
      intro 𝔓 hprime hlie
      haveI := hprime
      haveI := hlie
      have h𝔓ne : 𝔓 ≠ ⊥ := by
        have hmem_p : ((p : ℕ) : 𝓞 (Fcyc 1 ℓ k)) ∈ 𝔓 :=
          (mem_liesOver_span_iff (Fcyc 1 ℓ k) hp hprime).mp hlie
        intro hb
        rw [hb] at hmem_p
        exact (Nat.cast_ne_zero.mpr hp.pos.ne') (Ideal.mem_bot.mp hmem_p)
      haveI : 𝔓.IsMaximal := hprime.isMaximal h𝔓ne
      obtain ⟨Q, hQmax, hQlie⟩ :=
        Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (Mk ℓ k)) 𝔓
      haveI := hQmax
      haveI := hQlie
      haveI hQspan : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff, ← Ideal.under_under (B := 𝓞 (Fcyc 1 ℓ k)),
          ← Ideal.LiesOver.over (A := 𝓞 (Fcyc 1 ℓ k)) (B := 𝓞 (Mk ℓ k)) (P := Q)
            (p := 𝔓),
          ← Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (Fcyc 1 ℓ k)) (P := 𝔓)
            (p := Ideal.span {(p : ℤ)})]
      obtain ⟨heQ, hfQ⟩ := hsplit_ef Q hQmax.isPrime hQspan
      have hfchain := inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc 1 ℓ k)
        (E := Mk ℓ k) (p := p) Q hfQ
      have hechain := ramificationIdx_eq_one_and_eq_one_of_tower (F := Fcyc 1 ℓ k)
        (E := Mk ℓ k) (p := p) Q heQ
      have hunder : Q.under (𝓞 (Fcyc 1 ℓ k)) = 𝔓 :=
        (Ideal.LiesOver.over (A := 𝓞 (Fcyc 1 ℓ k)) (B := 𝓞 (Mk ℓ k)) (P := Q)
          (p := 𝔓)).symm
      rw [hunder] at hfchain hechain
      exact ⟨hechain.1, hfchain.1⟩
    have h2l : 2 * ℓ ∣ p - 1 := by
      have h := (forall_ramificationInertia_fcyc_iff one_ne_zero hℓ0 k hp
        (by simpa using hp2l)).mp hcyc
      rwa [Nat.lcm_one_left] at h
    obtain ⟨Q₀, hQ₀max, hQ₀lie⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (Mk ℓ k))
        (Ideal.span {(p : ℤ)})
    haveI := hQ₀max
    haveI := hQ₀lie
    obtain ⟨heQ₀, hfQ₀⟩ := hsplit_ef Q₀ hQ₀max.isPrime hQ₀lie
    have hfchain0 := inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc 1 ℓ k)
      (E := Mk ℓ k) (p := p) Q₀ hfQ₀
    haveI h𝔓₀lie : (Q₀.under (𝓞 (Fcyc 1 ℓ k))).LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff, Ideal.under_under]
      exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (Mk ℓ k)) (P := Q₀)
        (p := Ideal.span {(p : ℤ)})
    have hβstep : ∀ Q : Ideal (𝓞 (Mk ℓ k)), Q.IsPrime →
        Q.LiesOver (Q₀.under (𝓞 (Fcyc 1 ℓ k))) →
        Q.ramificationIdx (𝓞 (Fcyc 1 ℓ k)) = 1 ∧
          Q.inertiaDeg (𝓞 (Fcyc 1 ℓ k)) = 1 := by
      intro Q hprime hlie
      haveI := hprime
      haveI := hlie
      haveI hQspan : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff, ← Ideal.under_under (B := 𝓞 (Fcyc 1 ℓ k)),
          ← Ideal.LiesOver.over (A := 𝓞 (Fcyc 1 ℓ k)) (B := 𝓞 (Mk ℓ k))
            (P := Q) (p := Q₀.under (𝓞 (Fcyc 1 ℓ k))),
          Ideal.under_under (B := 𝓞 (Fcyc 1 ℓ k)),
          ← Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (Mk ℓ k)) (P := Q₀)
            (p := Ideal.span {(p : ℤ)})]
      obtain ⟨heQ, hfQ⟩ := hsplit_ef Q hprime hQspan
      exact ⟨(ramificationIdx_eq_one_and_eq_one_of_tower (F := Fcyc 1 ℓ k)
          (E := Mk ℓ k) (p := p) Q heQ).2,
        (inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc 1 ℓ k)
          (E := Mk ℓ k) (p := p) Q hfQ).2⟩
    have hrootβ : ∃ r : 𝓞 (Fcyc 1 ℓ k) ⧸ (Q₀.under (𝓞 (Fcyc 1 ℓ k))),
        r ^ (2 * ℓ) = Ideal.Quotient.mk (Q₀.under (𝓞 (Fcyc 1 ℓ k)))
          (k : 𝓞 (Fcyc 1 ℓ k)) := by
      haveI : (Q₀.under (𝓞 (Fcyc 1 ℓ k))).IsPrime := inferInstance
      have hcond := (discrConductorMk_spec hℓ0 hk).2 hp h𝔓₀lie hdβp
      have hak : (k : 𝓞 (Fcyc 1 ℓ k)) ∉ Q₀.under (𝓞 (Fcyc 1 ℓ k)) :=
        intCast_not_mem_of_not_dvd hpk h𝔓₀lie
      exact (lemmaR hp (betaOMk_pow hℓ0 hk) (by positivity)
        hp2l h2l h𝔓₀lie hfchain0.1 hcond hak).mp hβstep
    obtain ⟨eβ⟩ := quotientEquivZModOfInertiaDegEqOne hp h𝔓₀lie hfchain0.1
    have hrootβZ : ∃ r : ZMod p, r ^ (2 * ℓ) = ((k : ℤ) : ZMod p) :=
      exists_pow_of_equiv' eβ (by simp only [map_intCast]) hrootβ
    have hpowk : ((k : ℤ) : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 :=
      (exists_pow_zmod_iff hp (by positivity) h2l hkne).mp hrootβZ
    refine ⟨?_, by rw [Nat.div_div_eq_div_mul]; exact hpowk⟩
    obtain ⟨c, hc⟩ := h2l
    have hcc : 2 * ((p - 1) / 2) = 2 * (ℓ * c) := by
      rw [ht_eq, hc]; ring
    exact ⟨c, Nat.mul_left_cancel (by norm_num) hcc⟩
  · -- Reverse: level conditions ⟹ splitting.
    intro hlevel
    obtain ⟨hmt, hpowk'⟩ := hlevel
    rw [Nat.div_div_eq_div_mul] at hpowk'
    have h2l : 2 * ℓ ∣ p - 1 := by
      obtain ⟨c, hc⟩ := hmt
      refine ⟨c, ?_⟩
      rw [← ht_eq, hc]; ring
    have hcyc : ∀ 𝔓 : Ideal (𝓞 (Fcyc 1 ℓ k)), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 :=
      (forall_ramificationInertia_fcyc_iff one_ne_zero hℓ0 k hp
        (by simpa using hp2l)).mpr (by rwa [Nat.lcm_one_left])
    have hβall : ∀ (𝔓 : Ideal (𝓞 (Fcyc 1 ℓ k))), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        ∀ Q : Ideal (𝓞 (Mk ℓ k)), Q.IsPrime →
          Q.LiesOver 𝔓 →
          Q.ramificationIdx (𝓞 (Fcyc 1 ℓ k)) = 1 ∧
            Q.inertiaDeg (𝓞 (Fcyc 1 ℓ k)) = 1 := by
      intro 𝔓 hprime hlie
      haveI := hprime
      haveI := hlie
      have hf𝔓 : 𝔓.inertiaDeg ℤ = 1 := (hcyc 𝔓 hprime hlie).2
      have hcond := (discrConductorMk_spec hℓ0 hk).2 hp hlie hdβp
      have hak : (k : 𝓞 (Fcyc 1 ℓ k)) ∉ 𝔓 :=
        intCast_not_mem_of_not_dvd hpk hlie
      have hrootβZ : ∃ r : ZMod p, r ^ (2 * ℓ) = ((k : ℤ) : ZMod p) :=
        (exists_pow_zmod_iff hp (by positivity) h2l hkne).mpr hpowk'
      obtain ⟨eβ⟩ := quotientEquivZModOfInertiaDegEqOne hp hlie hf𝔓
      have hrootβ : ∃ r : 𝓞 (Fcyc 1 ℓ k) ⧸ 𝔓,
          r ^ (2 * ℓ) = Ideal.Quotient.mk 𝔓 (k : 𝓞 (Fcyc 1 ℓ k)) :=
        exists_pow_of_equiv eβ (by simp only [map_intCast]) hrootβZ
      exact (lemmaR hp (betaOMk_pow hℓ0 hk) (by positivity)
        hp2l h2l hlie hf𝔓 hcond hak).mpr hrootβ
    refine ⟨hp, fun Q hprime hmem => ?_⟩
    haveI := hprime
    have hQlie : Q.LiesOver (Ideal.span {(p : ℤ)}) :=
      (mem_liesOver_span_iff (Mk ℓ k) hp hprime).mpr hmem
    haveI := hQlie
    haveI h𝔓₀lie : (Q.under (𝓞 (Fcyc 1 ℓ k))).LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff, Ideal.under_under]
      exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (Mk ℓ k)) (P := Q)
        (p := Ideal.span {(p : ℤ)})
    have hfQ : Q.inertiaDeg ℤ = 1 := by
      have ht : Q.inertiaDeg ℤ =
          (Q.under (𝓞 (Fcyc 1 ℓ k))).inertiaDeg ℤ *
            Q.inertiaDeg (𝓞 (Fcyc 1 ℓ k)) :=
        Ideal.inertiaDeg_tower (Q.under (𝓞 (Fcyc 1 ℓ k))) Q
      rw [(hcyc _ inferInstance h𝔓₀lie).2,
        (hβall _ inferInstance h𝔓₀lie Q hprime inferInstance).2, mul_one] at ht
      exact ht
    have hne : Q ≠ ⊥ := by
      intro hb
      rw [hb, Ideal.mem_bot] at hmem
      exact (Nat.cast_ne_zero.mpr hp.pos.ne') hmem
    haveI : NeZero Q := ⟨hne⟩
    have hepos : 0 < Q.ramificationIdx ℤ := Q.ramificationIdx_pos ℤ
    have hnotge : ¬ 2 ≤ Q.ramificationIdx ℤ := fun hge =>
      hdiscr (dvd_discr_of_two_le_ramificationIdx (Mk ℓ k) hp hprime hmem hge)
    exact ⟨by omega, hfQ⟩

/-- **Bridge (`4`-side, explicit conductor):** the bad-`4` primes at
level `ℓ` are split primes of `M4` up to `E4'`. -/
theorem card_bad4SetFour'_le {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    (bad4SetFour k X ℓ).card ≤ (splitPrimesLe (M4 ℓ k) X).card + (E4' ℓ k).card := by
  classical
  have hsub : bad4SetFour k X ℓ ⊆ splitPrimesLe (M4 ℓ k) X ∪ E4' ℓ k := by
    intro p hp
    simp only [bad4SetFour, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨hp3, hpX⟩, hpprime, hℓdvd, hpow⟩ := hp
    by_cases hpE : p ∈ E4' ℓ k
    · exact Finset.mem_union_right _ hpE
    · refine Finset.mem_union_left _ ?_
      show p ∈ (Finset.Ioc 0 X).filter (fun p => p.Prime ∧ splitCompletely (M4 ℓ k) p)
      refine Finset.mem_filter.mpr ⟨?_, hpprime, ?_⟩
      · exact Finset.mem_Ioc.mpr ⟨by omega, hpX⟩
      · exact (splitCompletely_M4_iff' hℓ hk p hpprime hpE).mpr ⟨hℓdvd, hpow⟩
  calc (bad4SetFour k X ℓ).card ≤ (splitPrimesLe (M4 ℓ k) X ∪ E4' ℓ k).card :=
        Finset.card_le_card hsub
    _ ≤ (splitPrimesLe (M4 ℓ k) X).card + (E4' ℓ k).card := Finset.card_union_le _ _

/-- **Bridge (`k`-side, explicit conductor):** the bad-`k` primes at
level `ℓ` are split primes of `Mk` up to `Ek'`. -/
theorem card_badkSetFour'_le {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    (badkSetFour k X ℓ).card ≤ (splitPrimesLe (Mk ℓ k) X).card + (Ek' ℓ k).card := by
  classical
  have hsub : badkSetFour k X ℓ ⊆ splitPrimesLe (Mk ℓ k) X ∪ Ek' ℓ k := by
    intro p hp
    simp only [badkSetFour, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨hp3, hpX⟩, hpprime, hℓdvd, hpow⟩ := hp
    by_cases hpE : p ∈ Ek' ℓ k
    · exact Finset.mem_union_right _ hpE
    · refine Finset.mem_union_left _ ?_
      show p ∈ (Finset.Ioc 0 X).filter (fun p => p.Prime ∧ splitCompletely (Mk ℓ k) p)
      refine Finset.mem_filter.mpr ⟨?_, hpprime, ?_⟩
      · exact Finset.mem_Ioc.mpr ⟨by omega, hpX⟩
      · exact (splitCompletely_Mk_iff' hℓ hk p hpprime hpE).mpr ⟨hℓdvd, hpow⟩
  calc (badkSetFour k X ℓ).card ≤ (splitPrimesLe (Mk ℓ k) X ∪ Ek' ℓ k).card :=
        Finset.card_le_card hsub
    _ ≤ (splitPrimesLe (Mk ℓ k) X).card + (Ek' ℓ k).card := Finset.card_union_le _ _
/-- Prime divisors of `|Norm discrConductorM4|` lie in `{2, ℓ}`
(from `discrConductorM4_primeControl`: primes dividing the norm divide
`2ℓ` or `4`). -/
theorem primeFactors_norm_discrConductorM4_subset {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ}
    (hk : k ≠ 0) :
    (Algebra.norm ℤ (discrConductorM4 ℓ k)).natAbs.primeFactors ⊆ {2, ℓ} := by
  intro p hpMem
  obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hpMem
  rcases discrConductorM4_primeControl hℓ.pos.ne' k p hpprime hpdvd with h | h
  · rcases eq_two_or_eq_of_prime_dvd_two_mul hpprime hℓ h with rfl | rfl
    · simp
    · simp
  · have h2 : p = 2 := by
      have h' : p ∣ 2 ^ 2 := by norm_num at h ⊢; exact h
      have hp2 : p ∣ 2 := hpprime.dvd_of_dvd_pow h'
      exact (Nat.prime_dvd_prime_iff_eq hpprime (by norm_num)).mp hp2
    subst h2
    simp

/-- Prime divisors of `|Norm discrConductorMk|` lie in
`{2, ℓ} ∪ pf(k)` (from `discrConductorMk_primeControl`). -/
theorem primeFactors_norm_discrConductorMk_subset {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ}
    (hk : k ≠ 0) :
    (Algebra.norm ℤ (discrConductorMk ℓ k)).natAbs.primeFactors ⊆
      {2, ℓ} ∪ k.natAbs.primeFactors := by
  intro p hpMem
  obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hpMem
  rcases discrConductorMk_primeControl hℓ.pos.ne' hk p hpprime hpdvd with h | h
  · rcases eq_two_or_eq_of_prime_dvd_two_mul hpprime hℓ h with rfl | rfl
    · simp
    · simp
  · exact Finset.mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨hpprime, h, Int.natAbs_ne_zero.mpr hk⟩)

/-- **Unconditional inclusion (`E4'`):** `E4' ⊆ {2, ℓ}`. The `2ℓ`
factors give `{2,ℓ}`, the conductor-norm factors `{2,ℓ}` (explicit
discriminant conductor, Phase 97), and the discriminant factors
`{2,ℓ}` (Phase 96, (D4)). -/
theorem E4'_subset {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    E4' ℓ k ⊆ {2, ℓ} := by
  intro p hpE
  rw [E4', Nat.mem_primeFactors] at hpE
  obtain ⟨hpprime, hpdvd, -⟩ := hpE
  rcases (hpprime.dvd_mul.mp hpdvd) with h | h
  · rcases (hpprime.dvd_mul.mp h) with h2l | hN
    · rcases eq_two_or_eq_of_prime_dvd_two_mul hpprime hℓ h2l with rfl | rfl
      · simp
      · simp
    · have hmem : p ∈
          (Algebra.norm ℤ (discrConductorM4 ℓ k)).natAbs.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpprime, hN,
          Int.natAbs_ne_zero.mpr
            (Algebra.norm_ne_zero_iff.mpr (discrConductorM4_spec hℓ.pos.ne' k).1)⟩
      exact primeFactors_norm_discrConductorM4_subset hℓ hk hmem
  · have hmem : p ∈ (NumberField.discr (M4 ℓ k)).natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpprime, h,
        Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero _)⟩
    exact primeFactors_discr_M4_subset hℓ hk hmem

/-- **Unconditional inclusion (`Ek'`):** `Ek' ⊆ {2, ℓ} ∪ pf(k)`. -/
theorem Ek'_subset {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    Ek' ℓ k ⊆ {2, ℓ} ∪ k.natAbs.primeFactors := by
  intro p hpE
  rw [Ek', Nat.mem_primeFactors] at hpE
  obtain ⟨hpprime, hpdvd, -⟩ := hpE
  rcases (hpprime.dvd_mul.mp hpdvd) with h | hk2
  · rcases (hpprime.dvd_mul.mp h) with h | hdiscr
    · rcases (hpprime.dvd_mul.mp h) with h2l | hN
      · rcases eq_two_or_eq_of_prime_dvd_two_mul hpprime hℓ h2l with rfl | rfl
        · simp
        · simp
      · have hmem : p ∈
            (Algebra.norm ℤ (discrConductorMk ℓ k)).natAbs.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpprime, hN,
            Int.natAbs_ne_zero.mpr
              (Algebra.norm_ne_zero_iff.mpr (discrConductorMk_spec hℓ.pos.ne' hk).1)⟩
        have hsub := primeFactors_norm_discrConductorMk_subset hℓ hk hmem
        rcases Finset.mem_union.mp hsub with hleft | hright
        · exact Finset.mem_union_left _ hleft
        · exact Finset.mem_union_right _ hright
    · have hmem : p ∈ (NumberField.discr (Mk ℓ k)).natAbs.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpprime, hdiscr,
          Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero _)⟩
      exact primeFactors_discr_Mk_subset hℓ hk hmem
  · exact Finset.mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨hpprime, hk2, Int.natAbs_ne_zero.mpr hk⟩)

/-- Unconditional cardinal bound: `(E4').card ≤ 2`. -/
theorem card_E4'_le {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    (E4' ℓ k).card ≤ 2 :=
  le_trans (Finset.card_le_card (E4'_subset hℓ hk)) (card_pair_le_two ℓ)

/-- Unconditional cardinal bound: `(Ek').card ≤ 2 + ω(k)`. -/
theorem card_Ek'_le {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    (Ek' ℓ k).card ≤ 2 + k.natAbs.primeFactors.card := by
  calc (Ek' ℓ k).card
      ≤ ({2, ℓ} ∪ k.natAbs.primeFactors).card :=
        Finset.card_le_card (Ek'_subset hℓ hk)
    _ ≤ ({2, ℓ} : Finset ℕ).card + k.natAbs.primeFactors.card :=
        Finset.card_union_le _ _
    _ ≤ 2 + k.natAbs.primeFactors.card :=
        Nat.add_le_add_right (card_pair_le_two ℓ) _

/-- Cardinal bound for the explicit exceptional finsets:
`(E4').card + (Ek').card ≤ 4 + ω(k)`, unconditionally for `k ≠ 0`. -/
theorem card_E4'_add_card_Ek'_le {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    (E4' ℓ k).card + (Ek' ℓ k).card ≤ 4 + k.natAbs.primeFactors.card := by
  have h4 := card_E4'_le hℓ hk
  have hk2 := card_Ek'_le hℓ hk
  omega

/-- **Exceptional-set bound for the explicit conductors** (mirror of
Phase 95's `ExceptionBoundHypFour`, with `E4'`/`Ek'`). -/
def ExceptionBoundHypFour' (k : ℤ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
    (((E4' ℓ k).card + (Ek' ℓ k).card : ℕ) : ℝ) ≤ C * (1 + Real.log (ℓ : ℝ))

/-- **`ExceptionBoundHypFour'` proved unconditionally** (for `k ≠ 0`):
with `C = 4 + ω(k)`, since `1 + log ℓ ≥ 2` for `ℓ ≥ 3`. This
discharges the Phase 96 conductor residual `ConductorPrimeDivisorsBound`
for the explicit discriminant conductors. -/
theorem exceptionBoundHypFour'_proved {k : ℤ} (hk : k ≠ 0) :
    ExceptionBoundHypFour' k := by
  refine ⟨(((4 + k.natAbs.primeFactors.card : ℕ)) : ℝ), by positivity,
    fun ℓ hℓ h3 => ?_⟩
  have hnat := card_E4'_add_card_Ek'_le hℓ hk
  have hlog : (1 : ℝ) ≤ Real.log (ℓ : ℝ) := one_le_log_of_three_le h3
  calc (((E4' ℓ k).card + (Ek' ℓ k).card : ℕ) : ℝ)
      ≤ ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) := by exact_mod_cast hnat
    _ ≤ ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) * (1 + Real.log (ℓ : ℝ)) := by
        apply le_mul_of_one_le_right (by positivity)
        linarith

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Sufficiency reduction (explicit conductors):** the uniform
prime-ideal upper bound `UniformPrimeIdealUpperHypFour` alone implies
`UBAveragedHypFour` (Phase 80): the exceptional-set bound is discharged
unconditionally by `exceptionBoundHypFour'_proved` for the explicit
discriminant conductors. Proof: the Phase 95 proof of
`UBAveragedHypFour_of_uniform` with `E4'`/`Ek'` bridges substituted. -/
theorem UBAveragedHypFour_of_uniformPrimeIdealUpperHypFour' {k : ℤ}
    (hk : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hU : UniformPrimeIdealUpperHypFour k) :
    UBAveragedHypFour k := by
  classical
  obtain ⟨C, hC, X₀u, hU⟩ := hU
  obtain ⟨CE, hCE, hExc⟩ := exceptionBoundHypFour'_proved hk
  intro ε hε
  set y₀ : ℕ := max (max k.natAbs 3) (⌈16 * C / ε⌉₊ + 1) with hy₀def
  have hy₀3 : 3 ≤ y₀ := le_trans (le_max_right k.natAbs 3) (le_max_left _ _)
  have hy₀1 : 1 ≤ y₀ := by omega
  have hy₀natAbs : k.natAbs ≤ y₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hy₀pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast (by omega : 0 < y₀)
  have hCε : C / (y₀ : ℝ) ≤ ε / 16 := by
    have hgt : (16 * C / ε) < (y₀ : ℝ) := by
      have h1 : (16 * C / ε) ≤ (⌈16 * C / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈16 * C / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (y₀ : ℝ) := by
        rw [hy₀def]
        exact_mod_cast le_max_right _ _
      have h3 : (16 * C / ε) < ((⌈16 * C / ε⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [h1]
      linarith [h2, h3]
    have hlt : C / (y₀ : ℝ) < ε / 16 := by
      rw [div_lt_iff₀ hy₀pos]
      have h4 : 16 * C < (y₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
      nlinarith [h4]
    exact hlt.le
  obtain ⟨X₁, hX₁⟩ := exists_forall_primeCounting_ge
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℕ, ∀ X ≥ X₂, (1 : ℝ) ≤ Real.log (X : ℝ) ∧
      (Real.log (X : ℝ)) ^ 3 ≤
        (if CE = 0 then (1 : ℝ) else ε / (24 * CE)) * Real.sqrt (X : ℝ) := by
    by_cases hCE0 : CE = 0
    · rw [if_pos hCE0]
      exact eventually_log_cube_le (by norm_num)
    · rw [if_neg hCE0]
      have hCEpos : (0 : ℝ) < CE := lt_of_le_of_ne hCE (Ne.symm hCE0)
      exact eventually_log_cube_le (by positivity)
  refine ⟨y₀, max X₀u (max X₁ X₂), hy₀1, fun X hX => ?_⟩
  have hXu : X₀u ≤ X := le_trans (le_max_left _ _) hX
  have hX1' : X₁ ≤ X := le_trans (le_max_left X₁ X₂)
    (le_trans (le_max_right X₀u _) hX)
  have hX2' : X₂ ≤ X := le_trans (le_max_right X₁ X₂)
    (le_trans (le_max_right X₀u _) hX)
  obtain ⟨hX16, hπX⟩ := hX₁ X hX1'
  obtain ⟨hlog1, hlogcube⟩ := hX₂ X hX2'
  have hlogX : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hsqrtlog2 : (2 : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
    sqrt_mul_log_ge_two hX16
  have hπnn : (0 : ℝ) ≤ (Nat.primeCounting X : ℝ) := Nat.cast_nonneg _
  have hXlog_le : (X : ℝ) / Real.log (X : ℝ) ≤ 2 * (Nat.primeCounting X : ℝ) := by
    have heq : (X : ℝ) / (2 * Real.log (X : ℝ)) =
        (1 / 2) * ((X : ℝ) / Real.log (X : ℝ)) := by
      field_simp
    rw [heq] at hπX
    linarith
  set S := (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
    (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ)) with hSdef
  have hA_nonneg : (0 : ℝ) ≤ C * (X : ℝ) / Real.log (X : ℝ) :=
    div_nonneg (mul_nonneg hC.le (by exact_mod_cast Nat.zero_le X)) hlogX.le
  have hper : ∀ ℓ ∈ S, (badFour k X ℓ : ℝ) ≤
      (4 * (C * (X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2) +
        CE * (1 + Real.log (ℓ : ℝ)) := by
    intro ℓ hℓS
    rw [hSdef, Finset.mem_filter, Finset.mem_Icc] at hℓS
    obtain ⟨⟨hℓge, hℓX⟩, hℓprime, hℓZ⟩ := hℓS
    have hℓ3 : 3 ≤ ℓ := by omega
    have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓprime.pos
    have hkpowℓ : ∀ t : ℚ, t ^ ℓ ≠ (k : ℚ) := by
      intro t ht
      have hle := le_natAbs_of_pow_eq hk hk1 hkm1 ht
      omega
    have hd4 : ((ℓ : ℝ) ^ 2) / 2 ≤ (Module.finrank ℚ (M4 ℓ k) : ℝ) := by
      have h := le_finrank_M4 hℓprime hℓ3 hk
      have hcast : (ℓ : ℝ) * ((ℓ : ℝ) - 1) ≤ (Module.finrank ℚ (M4 ℓ k) : ℝ) := by
        have h1 : ((ℓ * (ℓ - 1) : ℕ) : ℝ) ≤ (Module.finrank ℚ (M4 ℓ k) : ℝ) := by
          exact_mod_cast h
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at h1
        exact h1
      have hℓR2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 2 ≤ ℓ)
      nlinarith [hcast, mul_nonneg hℓR.le (by linarith : (0 : ℝ) ≤ (ℓ : ℝ) - 2)]
    have hdK : ((ℓ : ℝ) ^ 2) / 2 ≤ (Module.finrank ℚ (Mk ℓ k) : ℝ) := by
      have h := le_finrank_Mk hℓprime hℓ3 hk hkpowℓ
      have hcast : (ℓ : ℝ) * ((ℓ : ℝ) - 1) ≤ (Module.finrank ℚ (Mk ℓ k) : ℝ) := by
        have h1 : ((ℓ * (ℓ - 1) : ℕ) : ℝ) ≤ (Module.finrank ℚ (Mk ℓ k) : ℝ) := by
          exact_mod_cast h
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at h1
        exact h1
      have hℓR2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 2 ≤ ℓ)
      nlinarith [hcast, mul_nonneg hℓR.le (by linarith : (0 : ℝ) ≤ (ℓ : ℝ) - 2)]
    have hsplit4 : ((splitPrimesLe (M4 ℓ k) X).card : ℝ) ≤
        2 * (C * (X : ℝ) / Real.log (X : ℝ)) / (ℓ : ℝ) ^ 2 := by
      have hcnt4 : ((splitPrimesLe (M4 ℓ k) X).card : ℝ) *
            (Module.finrank ℚ (M4 ℓ k) : ℝ) ≤
          C * (X : ℝ) / Real.log (X : ℝ) := by
        have h1 := card_splitPrimesLe_mul_finrank_le (K := M4 ℓ k) X
        have h2 := (hU X hXu ℓ hℓprime hℓ3 hℓZ).1
        have h1R : ((splitPrimesLe (M4 ℓ k) X).card : ℝ) *
              (Module.finrank ℚ (M4 ℓ k) : ℝ) ≤
            ((primeIdealsLe (M4 ℓ k) X).card : ℝ) := by
          exact_mod_cast h1
        exact le_trans h1R h2
      have hdpos : (0 : ℝ) < (Module.finrank ℚ (M4 ℓ k) : ℝ) :=
        lt_of_lt_of_le (by positivity : (0 : ℝ) < (ℓ : ℝ) ^ 2 / 2) hd4
      have hepos : (0 : ℝ) < (ℓ : ℝ) ^ 2 / 2 := by positivity
      calc ((splitPrimesLe (M4 ℓ k) X).card : ℝ)
          ≤ (C * (X : ℝ) / Real.log (X : ℝ)) / (Module.finrank ℚ (M4 ℓ k) : ℝ) :=
            (le_div_iff₀ hdpos).mpr hcnt4
        _ ≤ (C * (X : ℝ) / Real.log (X : ℝ)) / ((ℓ : ℝ) ^ 2 / 2) := by
            rw [div_le_div_iff₀ hdpos hepos]
            exact mul_le_mul_of_nonneg_left hd4 hA_nonneg
        _ = 2 * (C * (X : ℝ) / Real.log (X : ℝ)) / (ℓ : ℝ) ^ 2 := by
            rw [div_div_eq_mul_div]
            ring
    have hsplitk : ((splitPrimesLe (Mk ℓ k) X).card : ℝ) ≤
        2 * (C * (X : ℝ) / Real.log (X : ℝ)) / (ℓ : ℝ) ^ 2 := by
      have hcntk : ((splitPrimesLe (Mk ℓ k) X).card : ℝ) *
            (Module.finrank ℚ (Mk ℓ k) : ℝ) ≤
          C * (X : ℝ) / Real.log (X : ℝ) := by
        have h1 := card_splitPrimesLe_mul_finrank_le (K := Mk ℓ k) X
        have h2 := (hU X hXu ℓ hℓprime hℓ3 hℓZ).2
        have h1R : ((splitPrimesLe (Mk ℓ k) X).card : ℝ) *
              (Module.finrank ℚ (Mk ℓ k) : ℝ) ≤
            ((primeIdealsLe (Mk ℓ k) X).card : ℝ) := by
          exact_mod_cast h1
        exact le_trans h1R h2
      have hdpos : (0 : ℝ) < (Module.finrank ℚ (Mk ℓ k) : ℝ) :=
        lt_of_lt_of_le (by positivity : (0 : ℝ) < (ℓ : ℝ) ^ 2 / 2) hdK
      have hepos : (0 : ℝ) < (ℓ : ℝ) ^ 2 / 2 := by positivity
      calc ((splitPrimesLe (Mk ℓ k) X).card : ℝ)
          ≤ (C * (X : ℝ) / Real.log (X : ℝ)) / (Module.finrank ℚ (Mk ℓ k) : ℝ) :=
            (le_div_iff₀ hdpos).mpr hcntk
        _ ≤ (C * (X : ℝ) / Real.log (X : ℝ)) / ((ℓ : ℝ) ^ 2 / 2) := by
            rw [div_le_div_iff₀ hdpos hepos]
            exact mul_le_mul_of_nonneg_left hdK hA_nonneg
        _ = 2 * (C * (X : ℝ) / Real.log (X : ℝ)) / (ℓ : ℝ) ^ 2 := by
            rw [div_div_eq_mul_div]
            ring
    have e1 : ((bad4SetFour k X ℓ).card : ℝ) ≤
        2 * (C * (X : ℝ) / Real.log (X : ℝ)) / (ℓ : ℝ) ^ 2 + ((E4' ℓ k).card : ℝ) := by
      have h1R : ((bad4SetFour k X ℓ).card : ℝ) ≤
          ((splitPrimesLe (M4 ℓ k) X).card : ℝ) + ((E4' ℓ k).card : ℝ) := by
        exact_mod_cast card_bad4SetFour'_le hℓprime hk X
      linarith [hsplit4, h1R]
    have e2 : ((badkSetFour k X ℓ).card : ℝ) ≤
        2 * (C * (X : ℝ) / Real.log (X : ℝ)) / (ℓ : ℝ) ^ 2 + ((Ek' ℓ k).card : ℝ) := by
      have h1R : ((badkSetFour k X ℓ).card : ℝ) ≤
          ((splitPrimesLe (Mk ℓ k) X).card : ℝ) + ((Ek' ℓ k).card : ℝ) := by
        exact_mod_cast card_badkSetFour'_le hℓprime hk X
      linarith [hsplitk, h1R]
    have e3 : ((E4' ℓ k).card : ℝ) + ((Ek' ℓ k).card : ℝ) ≤
        CE * (1 + Real.log (ℓ : ℝ)) := by
      exact_mod_cast hExc ℓ hℓprime hℓ3
    rw [badFour]
    push_cast
    have h4A : (2 * (C * (X : ℝ) / Real.log (X : ℝ)) / (ℓ : ℝ) ^ 2) +
          (2 * (C * (X : ℝ) / Real.log (X : ℝ)) / (ℓ : ℝ) ^ 2) =
        (4 * (C * (X : ℝ) / Real.log (X : ℝ))) * (1 / (ℓ : ℝ) ^ 2) := by ring
    linarith [e1, e2, e3, h4A]
  have hsum1 : (∑ ℓ ∈ S, (badFour k X ℓ : ℝ)) ≤
      (4 * (C * (X : ℝ) / Real.log (X : ℝ))) * (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) +
        ∑ ℓ ∈ S, CE * (1 + Real.log (ℓ : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hper
  have hinv : (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) ≤ 1 / (y₀ : ℝ) := by
    rw [hSdef]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun ℓ _ _ => by positivity)) ?_
    exact sum_inv_sq_le hy₀1
  have hfirst : (4 * (C * (X : ℝ) / Real.log (X : ℝ))) *
        (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) ≤
      (ε / 2) * (Nat.primeCounting X : ℝ) := by
    have hle : (4 * (C * (X : ℝ) / Real.log (X : ℝ))) *
          (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) ≤
        (4 * (C * (X : ℝ) / Real.log (X : ℝ))) * (1 / (y₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    refine le_trans hle ?_
    calc (4 * (C * (X : ℝ) / Real.log (X : ℝ))) * (1 / (y₀ : ℝ))
        = 4 * (C / (y₀ : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
      _ ≤ 4 * (C / (y₀ : ℝ)) * (2 * (Nat.primeCounting X : ℝ)) :=
          mul_le_mul_of_nonneg_left hXlog_le (by positivity)
      _ = 8 * (C / (y₀ : ℝ)) * (Nat.primeCounting X : ℝ) := by ring
      _ ≤ 8 * (ε / 16) * (Nat.primeCounting X : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hCε (by norm_num)) hπnn
      _ = (ε / 2) * (Nat.primeCounting X : ℝ) := by ring
  have hScard : (S.card : ℝ) ≤ 2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
    have hsub : S ⊆ Finset.range (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1) := by
      intro ℓ hℓ
      rw [hSdef, Finset.mem_filter] at hℓ
      obtain ⟨-, -, hℓZ⟩ := hℓ
      rw [Finset.mem_range]
      have hle : ℓ ≤ ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ := by
        have h1 : (ℓ : ℝ) ≤ (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ : ℝ) :=
          le_trans hℓZ (Nat.le_ceil _)
        exact_mod_cast h1
      omega
    have hcard1 : S.card ≤ ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 := by
      calc S.card ≤ (Finset.range (⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1)).card :=
            Finset.card_le_card hsub
        _ = ⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 := Finset.card_range _
    have hceil : ((⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ : ℕ) : ℝ) ≤
        Real.sqrt (X : ℝ) * Real.log (X : ℝ) + 1 := by
      have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
        Real.sqrt (X : ℝ) * Real.log (X : ℝ) from
        mul_nonneg (Real.sqrt_nonneg _) hlogX.le)
      linarith [h.le]
    have hcard1R : (S.card : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) + 2 := by
      have h1 : (S.card : ℝ) ≤
          ((⌈Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard1
      push_cast at h1
      linarith [h1, hceil]
    linarith [hcard1R, hsqrtlog2]
  have hexcsum_le : (∑ ℓ ∈ S, CE * (1 + Real.log (ℓ : ℝ))) ≤
      (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
        (CE * (1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)))) := by
    have hterm : ∀ ℓ ∈ S, CE * (1 + Real.log (ℓ : ℝ)) ≤
        CE * (1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) := by
      intro ℓ hℓ
      rw [hSdef, Finset.mem_filter] at hℓ
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.2.1.pos
      exact mul_le_mul_of_nonneg_left (by
        have hle := Real.log_le_log hℓpos hℓ.2.2
        linarith) hCE
    calc (∑ ℓ ∈ S, CE * (1 + Real.log (ℓ : ℝ)))
        ≤ S.card • (CE * (1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)))) :=
          Finset.sum_le_card_nsmul S _ _ hterm
      _ = (S.card : ℝ) *
            (CE * (1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)))) := by
          rw [nsmul_eq_mul]
      _ ≤ (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
            (CE * (1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)))) :=
          mul_le_mul_of_nonneg_right hScard (by
            have h1 : (0 : ℝ) ≤
                1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
              have h2 : (0 : ℝ) ≤
                  Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
                Real.log_nonneg (by linarith [hsqrtlog2])
              linarith
            exact mul_nonneg hCE h1)
  have hexc_final : (∑ ℓ ∈ S, CE * (1 + Real.log (ℓ : ℝ))) ≤
      (ε / 2) * (Nat.primeCounting X : ℝ) := by
    refine le_trans hexcsum_le ?_
    by_cases hCE0 : CE = 0
    · rw [hCE0]
      simp only [zero_mul, mul_zero]
      exact mul_nonneg (by linarith [hε.le]) hπnn
    · have hCEpos : (0 : ℝ) < CE := lt_of_le_of_ne hCE (Ne.symm hCE0)
      have hlogcube' := hlogcube
      rw [if_neg hCE0] at hlogcube'
      have h1L : 1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) ≤
          3 * Real.log (X : ℝ) :=
        one_add_log_sqrt_mul_log_le (by omega)
      have hsnn : (0 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
      have hkey : (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
            (CE * (1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ))))
          ≤ 6 * CE * (Real.log (X : ℝ)) ^ 2 * Real.sqrt (X : ℝ) := by
        calc (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
              (CE * (1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ))))
            ≤ (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
                (CE * (3 * Real.log (X : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1L hCE) (by positivity)
          _ = 6 * CE * (Real.log (X : ℝ)) ^ 2 * Real.sqrt (X : ℝ) := by ring
      refine le_trans hkey ?_
      have hs2 : (Real.sqrt (X : ℝ)) ^ 2 = (X : ℝ) :=
        Real.sq_sqrt (by exact_mod_cast Nat.zero_le X)
      have hstep : (6 * CE * (Real.log (X : ℝ)) ^ 2 * Real.sqrt (X : ℝ)) ≤
          (ε / 2) * ((X : ℝ) / (2 * Real.log (X : ℝ))) := by
        have heq2 : (ε / 2) * ((X : ℝ) / (2 * Real.log (X : ℝ))) =
            ((ε / 2) * (X : ℝ)) / (2 * Real.log (X : ℝ)) := by ring
        rw [heq2, le_div_iff₀ (by linarith [hlogX] : (0 : ℝ) < 2 * Real.log (X : ℝ))]
        have h12 : 6 * CE * (Real.log (X : ℝ)) ^ 2 * Real.sqrt (X : ℝ) *
              (2 * Real.log (X : ℝ)) =
            12 * CE * (Real.log (X : ℝ)) ^ 3 * Real.sqrt (X : ℝ) := by ring
        rw [h12]
        calc 12 * CE * (Real.log (X : ℝ)) ^ 3 * Real.sqrt (X : ℝ)
            ≤ 12 * CE * ((ε / (24 * CE)) * Real.sqrt (X : ℝ)) *
                Real.sqrt (X : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlogcube'
                  (mul_nonneg (by norm_num) hCE)) hsnn
          _ = (ε / 2) * (X : ℝ) := by
              have heq3 : 12 * CE * ((ε / (24 * CE)) * Real.sqrt (X : ℝ)) *
                    Real.sqrt (X : ℝ) =
                  (ε / 2) * (Real.sqrt (X : ℝ)) ^ 2 := by
                field_simp
                ring
              rw [heq3, hs2]
      exact le_trans hstep (mul_le_mul_of_nonneg_left hπX (by linarith [hε.le]))
  calc (∑ ℓ ∈ S, (badFour k X ℓ : ℝ))
      ≤ (4 * (C * (X : ℝ) / Real.log (X : ℝ))) * (∑ ℓ ∈ S, (1 : ℝ) / (ℓ : ℝ) ^ 2) +
          ∑ ℓ ∈ S, CE * (1 + Real.log (ℓ : ℝ)) := hsum1
    _ ≤ (ε / 2) * (Nat.primeCounting X : ℝ) +
          (ε / 2) * (Nat.primeCounting X : ℝ) := add_le_add hfirst hexc_final
    _ = ε * (Nat.primeCounting X : ℝ) := by ring

/-- **Conditional capstone at `k = 6` with reduced hypotheses:**
`A 6` infinite from `UniformPrimeIdealUpperHypFour 6`, `abc`, and
`HTADFour 6` only (the Phase 96 conductor residual is discharged).
Composition of the Phase 92 capstone with
`UBAveragedHypFour_of_uniformPrimeIdealUpperHypFour'`. -/
theorem A_six_infinite_of_uniform_abc_HTAD'
    (hU : UniformPrimeIdealUpperHypFour (6 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (6 : ℤ)) :
    (A (6 : ℤ)).Infinite :=
  A_six_infinite_of_UBAvg_abc_HTAD
    (UBAveragedHypFour_of_uniformPrimeIdealUpperHypFour'
      (by norm_num) (by norm_num) (by norm_num) hU) habc hhtad

end ProofGen.Erdos479
