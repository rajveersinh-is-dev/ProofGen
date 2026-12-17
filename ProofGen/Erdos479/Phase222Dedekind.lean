module

public import ProofGen.Erdos479.Phase221DedekindRate
public import ProofGen.Erdos479.Phase96Exceptions
public import ProofGen.Erdos479.Phase90IdealCounting
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.DedekindDomain.Different

/-!
# Erdős Problem 479: Phase 222 — Dedekind NZ inputs for `M4 ℓ k`: ramified divisor bound (R4) proved, ψ-rate (R1) conditional

Phase 221 (`Phase221DedekindRate.lean`) packaged the two open uniform inputs
`DedekindNZHyp221` (R1: `|psiK (M4 ℓ k) X - X| ≤ C·ℓ²·X/(log X)³`; R4:
`#(ramifiedPrimes (M4 ℓ k)) ≤ ℓ⁴`) and proved the `thetaSplitK` assembly from
them. This file attacks the two requirements separately.

## §1–2. R4 proved here (Tier A, unconditional)

The trap in R4: `ramifiedPrimes K` (`Phase45Isolation.lean:349`) is the finset
of **all divisors** of `discr K`, not the prime divisors. Phase 96 controls
only the support (`primeFactors_discr_M4_subset`: prime divisors of
`discr (M4 ℓ k)` lie in `{2, ℓ}`). The divisor count is therefore
`(v₂+1)(v_ℓ+1)`, and bounding it needs **exponent** bounds on `discr (M4 ℓ k)`,
which are proved here:

* tower formula (`NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow`):
  `|discr (M4 ℓ k)| = |N(differentIdeal (𝓞F) (𝓞E))| · |discr F|^[E:F]` for
  `F = Fcyc ℓ 1 k`, `E = M4 ℓ k`;
* `|discr F| ∣ (2ℓ)^(ℓ-1)` from Mathlib's cyclotomic discriminant formula
  (`IsCyclotomicExtension.Rat.natAbs_discr` at `n = 2ℓ`, `φ(2ℓ) = ℓ-1`);
* the relative different divides the norm of `f'(α)`, where `f` is the
  minpoly of `α = alphaO ℓ 1 k` over `𝓞F`: `f'(α) ∈ differentIdeal` gives
  `|N(different)| ∣ |Norm_{E/ℚ} f'(α)|` (`Ideal.absNorm_dvd_norm_of_mem`), and
  `f'(α) ∣ (2ℓ)·α^(2ℓ-1)` (differentiate `X^(2ℓ) - 4 = f·h` at `α`, the
  Phase 96 `hderiv` computation), whence
  `Norm_{E/F} f'(α) ∣ (2ℓ)^[E:F]·(Norm α)^(2ℓ-1) ∣ (8ℓ)^[E:F]` in `𝓞F`
  (using `(Norm α)^(2ℓ) = Norm(α^(2ℓ)) = 4^[E:F]`), and norming down to `ℤ`
  raises to `[F:ℚ] = ℓ-1`.

Combined: `|discr (M4 ℓ k)| ∣ (16·ℓ²)^(2ℓ²)`, so `v₂ ≤ 8ℓ²`, `v_ℓ ≤ 4ℓ²`, and

  `#(ramifiedPrimes (M4 ℓ k)) = τ(|discr|) ≤ (8ℓ²+1)(4ℓ²+1) ≤ 32·ℓ⁴`

(`card_ramifiedPrimes_M4_le222D`). This is R4 with an explicit constant `32`
in place of Phase 221's constant `1`: the literal `≤ ℓ⁴` is **not** claimed
(the crude exponent bounds above give `≈32ℓ⁴`, and the sharp exponents are
not computed here). In the Phase 221 assembly the constant is absorbed into
`C₁`, so `32ℓ⁴` is the usable form.

Also proved: `[M4 ℓ k : Fcyc ℓ 1 k] ≤ 2ℓ` and `[M4 ℓ k : ℚ] ≤ 2ℓ²`
(`finrank_M4_over_Fcyc_le222D`, `finrank_M4_le222D`), via
`IntermediateField.adjoin.finrank` and `minpoly ∣ X^(2ℓ) - 4`.
`log |discr (M4 ℓ k)| ≤ 2ℓ²·log(16ℓ²)` follows from the divisibility.

## §5. R1: the uniformity gap, named precisely (Tier B/C audit + conditional)

Phase 90's `idealCountingHyp_proved` gives, per field, *some* `κ_K, C_K`;
the audit (reproved as `exists_counting_M4_222D`) is that no bound on
`κ_K, C_K` in terms of `d_K, |discr K|` is stated there, and inspecting its
proof (`class_abs_sub_le`, Phase 90:217) shows the constant is a sum over
class representatives `J_C` of tube constants `Ctube(J)` divided by
`torsionOrder · covolume`, times `absNorm(J_C)^θ`: bounding it in terms of
`d_K, |discr K|` would require effective bounds on the class number,
Minkowski-bound representatives, regulators/covolumes and the
fundamental-domain diameter `R(J)` feeding the Phase 89 tube constant —
none of which is in tree. Phase 78's nonvanishing is likewise qualitative
(`ZetaKNonvanishingHyp` is `≠ 0` at `1+it`, no
`(log(|t|+2))^{-B}` lower bound).

So R1 is proved here **conditionally** on two named packages:

* `UniformZetaInputs222D k P B` (OPEN, named): there are counting constants
  `κ_ℓ, C_ℓ ≤ ℓ^P` with the Phase 90 counting estimate at
  `θ_ℓ = 1 - 1/[M4_ℓ:ℚ]`, **and** a quantitative lower bound
  `(log(|t|+2))^{-B} ≤ ‖zetaExtension (M4 ℓ k) (κ_ℓ) (1+it)‖` on `Re s = 1`
  with `B` independent of `ℓ`.
* `NewmanBridge222D k P B Q c` (OPEN, named): the Newman–Zagier analytic
  theorem for `ζ_{M4_ℓ}` — from `UniformZetaInputs222D` it produces the
  effective rate `|psiK (M4 ℓ k) X - X| ≤ C₀·ℓ^Q·X·exp(-c·√(log X / d_ℓ))`
  with `d_ℓ = [M4_ℓ:ℚ]`, `C₀, X₀` independent of `ℓ`. No such theorem for
  `ζ_K` is in tree (Phase 154's interpolation lemma is generic-entire for
  `ζ` only), and formalising it is out of scope here; it is isolated as the
  exact missing analytic input, not smuggled in.

From these, **proved here**: a uniform upper bound on the extension
(`norm_zetaExtension_M4_le222D`, the `ℓ`-uniform form of Phase 221 §1, with
constant `ℓ^P` in place of the existential `C_K·d_K`), and the absorption of
the Newman rate into R1's `X/(log X)³` form for `ℓ ≤ (log X)^A` whenever
`0 < A < 1/2` (`exp(-c√(log X)/ℓ·) ≤ (log X)^{-3}` once
`(1/2 - A) > 0` and `d_ℓ ≤ 2ℓ²`, `ℓ^Q ≤ (log X)^{AQ}`; the `A < 1/2` range
is the range of the ψ-rate absorption). Hence
`DedekindNZHyp222D k hk A` — DedekindNZHyp221 with R4 replaced by the proved
`32ℓ⁴` — follows from `UniformZetaInputs222D + NewmanBridge222D + R4`
(`dedekindNZHyp_of_uniformZetaInputs222D`), for every `0 < A < 1/2`.
Intersecting with Phase 221's assembly range `A < 1/4` (forced by the
ramified term `(log X)^{4A}·log X`, Phase 221 §4) gives the usable range
`0 < A < 1/4` for the `thetaSplitK` conclusion; §6 formalises that
assembly in the `32ℓ⁴` form (`thetaSplitK_M4_dev_le_of_dedekindNZ222D`,
`sum_thetaSplitK_M4_dev_le_of_dedekindNZ222D`), and
`sum_thetaSplitK_of_uniform222D` composes everything.

Nothing here proves R1, `DedekindNZHyp221` as literally stated (constant `1`
in R4), `KummerCharRemainder172`, or any piece of Erdős 479.
No `sorry`/`admit`/`native_decide`/custom axiom is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal
open scoped NumberField Topology
open Filter Asymptotics

set_option linter.style.haveILetI false

/-! ## 1. Degree bounds for `M4 ℓ k` over `Fcyc ℓ 1 k` -/

/-- `[Fcyc ℓ 1 k : ℚ] = ℓ - 1` for prime `ℓ ≥ 3` (Phase 95 pattern:
`finrank_fcyc` + `totient_two_mul_eq_sub_one`). -/
theorem finrank_Fcyc_M4_222D {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (k : ℤ) :
    Module.finrank ℚ (Fcyc ℓ 1 k) = ℓ - 1 := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  rw [finrank_fcyc hℓ0 one_ne_zero k, Nat.lcm_one_right]
  exact totient_two_mul_eq_sub_one hℓ h3

/-- `[M4 ℓ k : Fcyc ℓ 1 k] ≤ 2ℓ`: `M4 = Fcyc(α)` (`adjoin_alphaFa_eq_top`),
`α` satisfies `X^(2ℓ) - 4`, so `[Fcyc(α) : Fcyc] = deg(minpoly) ≤ 2ℓ`
(`IntermediateField.adjoin.finrank`). -/
theorem finrank_M4_over_Fcyc_le222D {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} :
    Module.finrank (Fcyc ℓ 1 k) (M4 ℓ k) ≤ 2 * ℓ := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  haveI : NumberField (Fcyc ℓ 1 k) := numberField_fcyc hℓ0 one_ne_zero k
  have hαint : IsIntegral (Fcyc ℓ 1 k) (alphaFa ℓ 1 k) :=
    (isIntegral_alphaFa ℓ 1 hℓ0 k).tower_top
  have hfin : Module.finrank (Fcyc ℓ 1 k) (M4 ℓ k) =
      (minpoly (Fcyc ℓ 1 k) (alphaFa ℓ 1 k)).natDegree := by
    have h := IntermediateField.adjoin.finrank hαint
    rw [adjoin_alphaFa_eq_top ℓ 1 hℓ0 k, IntermediateField.finrank_top'] at h
    exact h
  rw [hfin]
  have hroot : aeval (alphaFa ℓ 1 k) (X ^ (2 * ℓ) - C (4 : Fcyc ℓ 1 k)) = 0 := by
    simp only [map_sub, aeval_X_pow, aeval_C]
    rw [alphaFa_pow_two_mul hℓ0 k, sub_self]
  have hdvd : minpoly (Fcyc ℓ 1 k) (alphaFa ℓ 1 k) ∣
      X ^ (2 * ℓ) - C (4 : Fcyc ℓ 1 k) :=
    minpoly.dvd _ _ hroot
  have hne : (X ^ (2 * ℓ) - C (4 : Fcyc ℓ 1 k)) ≠ 0 :=
    (monic_X_pow_sub_C (4 : Fcyc ℓ 1 k) (by simp [hℓ0] : 2 * ℓ ≠ 0)).ne_zero
  refine le_trans (natDegree_le_of_dvd hdvd hne) ?_
  rw [natDegree_X_pow_sub_C]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- `[M4 ℓ k : ℚ] ≤ 2ℓ²` (tower: `(ℓ-1)·(2ℓ) ≤ 2ℓ²`). -/
theorem finrank_M4_le222D {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    Module.finrank ℚ (M4 ℓ k) ≤ 2 * ℓ ^ 2 := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  haveI : NumberField (Fcyc ℓ 1 k) := numberField_fcyc hℓ0 one_ne_zero k
  have htower : Module.finrank ℚ (M4 ℓ k) =
      Module.finrank ℚ (Fcyc ℓ 1 k) * Module.finrank (Fcyc ℓ 1 k) (M4 ℓ k) :=
    (Module.finrank_mul_finrank ℚ (Fcyc ℓ 1 k) (M4 ℓ k)).symm
  rw [htower, finrank_Fcyc_M4_222D hℓ h3 k]
  have h1 : ℓ - 1 ≤ ℓ := Nat.sub_le _ _
  have h2 := finrank_M4_over_Fcyc_le222D hℓ (k := k)
  calc (ℓ - 1) * Module.finrank (Fcyc ℓ 1 k) (M4 ℓ k)
      ≤ ℓ * (2 * ℓ) := Nat.mul_le_mul h1 h2
    _ = 2 * ℓ ^ 2 := by ring

/-! ## 2. Discriminant of the cyclotomic step divides `(2ℓ)^(ℓ-1)` -/

/-- `|discr (Fcyc ℓ 1 k)| ∣ (2ℓ)^(ℓ-1)`: Mathlib's cyclotomic discriminant
formula at `n = 2ℓ` (`IsCyclotomicExtension.Rat.natAbs_discr`) expresses it as
`(2ℓ)^φ(2ℓ)` divided by a product dividing `(2ℓ)^φ(2ℓ)`; the quotient
therefore divides `(2ℓ)^φ(2ℓ) = (2ℓ)^(ℓ-1)`. -/
theorem natAbs_discr_Fcyc_dvd222D {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} :
    (NumberField.discr (Fcyc ℓ 1 k)).natAbs ∣ (2 * ℓ) ^ (ℓ - 1) := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  haveI : NumberField (Fcyc ℓ 1 k) := numberField_fcyc hℓ0 one_ne_zero k
  haveI : NeZero (2 * ℓ) := ⟨by simp [hℓ0]⟩
  haveI : IsCyclotomicExtension {2 * ℓ} ℚ (Fcyc ℓ 1 k) := by
    have h := isCyclotomicExtension_fcyc hℓ0 one_ne_zero k
    simpa [Nat.lcm_one_right] using h
  have hform := IsCyclotomicExtension.Rat.natAbs_discr (2 * ℓ) (Fcyc ℓ 1 k)
  rw [totient_two_mul_eq_sub_one hℓ h3] at hform
  obtain ⟨c, hc⟩ := Nat.prod_primeFactors_pow_totient_ediv_dvd (2 * ℓ)
  rw [totient_two_mul_eq_sub_one hℓ h3] at hc
  have hdenom : 0 < ∏ p ∈ (2 * ℓ).primeFactors, p ^ ((ℓ - 1) / (p - 1)) :=
    Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hdisc : (NumberField.discr (Fcyc ℓ 1 k)).natAbs = c := by
    rw [hform, hc, Nat.mul_div_cancel_left _ hdenom]
  rw [hdisc]
  exact ⟨∏ p ∈ (2 * ℓ).primeFactors, p ^ ((ℓ - 1) / (p - 1)), by
    rw [hc, mul_comm]⟩

/-! ## 3. The relative different divides an explicit power of `8ℓ` -/

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **Relative different bound (Phase 222D):**
`|N_{E/ℚ}(differentIdeal (𝓞F) (𝓞E))| ∣ (8ℓ)^((ℓ-1)·[E:F])` for
`F = Fcyc ℓ 1 k`, `E = M4 ℓ k`.

Route: with `α = alphaO ℓ 1 k`, `f = minpoly (𝓞F) α`, the element
`β = f'(α)` lies in the different ideal, so its norm is divisible by
`|N(different)|` (`Ideal.absNorm_dvd_norm_of_mem`). Since `f ∣ X^(2ℓ) - 4`
over `𝓞F`, differentiating at `α` gives `β ∣ (2ℓ)·α^(2ℓ-1)` (the Phase 96
`hderiv` computation). Norming to `𝓞F`:
`N_{E/F}(β) ∣ (2ℓ)^[E:F]·(N_{E/F} α)^(2ℓ-1)`, and
`(N_{E/F} α)^(2ℓ) = N_{E/F}(α^(2ℓ)) = 4^[E:F]`, so
`N_{E/F}(β) ∣ (8ℓ)^[E:F]` in `𝓞F`. Norming to `ℤ` (tower
`Algebra.norm_norm`) raises to `[F:ℚ] = ℓ-1`. -/
theorem absNorm_different_M4_dvd222D {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ}
    (_hk : k ≠ 0) :
    Ideal.absNorm (differentIdeal (𝓞 (Fcyc ℓ 1 k)) (𝓞 (M4 ℓ k))) ∣
      (8 * ℓ) ^ ((ℓ - 1) * Module.finrank (Fcyc ℓ 1 k) (M4 ℓ k)) := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  haveI : NumberField (Fcyc ℓ 1 k) := numberField_fcyc hℓ0 one_ne_zero k
  -- abbreviations (plain terms below; `α` is the designated generator)
  set α : 𝓞 (M4 ℓ k) := alphaO ℓ 1 k hℓ0 with hαdef
  set β : 𝓞 (M4 ℓ k) := aeval α (derivative (minpoly (𝓞 (Fcyc ℓ 1 k)) α)) with hβdef
  have hgen : Algebra.adjoin (Fcyc ℓ 1 k)
      {algebraMap (𝓞 (M4 ℓ k)) (M4 ℓ k) α} = ⊤ :=
    algebra_adjoin_eq_top_of_adjoin_eq_top (adjoin_alphaFa_eq_top ℓ 1 hℓ0 k)
  have hβmem : β ∈ differentIdeal (𝓞 (Fcyc ℓ 1 k)) (𝓞 (M4 ℓ k)) :=
    aeval_derivative_mem_differentIdeal (𝓞 (Fcyc ℓ 1 k)) (Fcyc ℓ 1 k) (M4 ℓ k) α hgen
  have hαpow : α ^ (2 * ℓ) =
      algebraMap (𝓞 (Fcyc ℓ 1 k)) (𝓞 (M4 ℓ k)) (4 : 𝓞 (Fcyc ℓ 1 k)) :=
    alphaO_pow hℓ0 one_ne_zero k
  -- `f'(α) ∣ (2ℓ)·α^(2ℓ-1)` in `𝓞E`
  have haevalg : aeval α (X ^ (2 * ℓ) - C ((4 : ℤ) : 𝓞 (Fcyc ℓ 1 k)) :
      (𝓞 (Fcyc ℓ 1 k))[X]) = 0 := by
    simp only [map_sub, aeval_X_pow, aeval_C]
    rw [hαpow]
    simp
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd
    (Algebra.IsIntegral.isIntegral α) haevalg
  have h1 : aeval α (derivative (X ^ (2 * ℓ) - C ((4 : ℤ) : 𝓞 (Fcyc ℓ 1 k)) :
        (𝓞 (Fcyc ℓ 1 k))[X])) = β * aeval α h := by
    rw [hh, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul,
      add_zero, hβdef]
  have h2 : aeval α (derivative (X ^ (2 * ℓ) - C ((4 : ℤ) : 𝓞 (Fcyc ℓ 1 k)) :
        (𝓞 (Fcyc ℓ 1 k))[X])) =
      ((2 * ℓ : ℕ) : 𝓞 (M4 ℓ k)) * α ^ (2 * ℓ - 1) := by
    rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul,
      aeval_C, aeval_X_pow]
    simp only [map_natCast]
  have hβdvd : β ∣ ((2 * ℓ : ℕ) : 𝓞 (M4 ℓ k)) * α ^ (2 * ℓ - 1) :=
    ⟨aeval α h, h2.symm.trans h1⟩
  -- norm to `𝓞F` via `RingOfIntegers.norm` (field norm restricted; no
  -- freeness of `𝓞E` over `𝓞F` is needed or available)
  have hnormαpow : (NumberField.RingOfIntegers.norm (Fcyc ℓ 1 k) α) ^ (2 * ℓ) =
      (4 : 𝓞 (Fcyc ℓ 1 k)) ^ Module.finrank (Fcyc ℓ 1 k) (M4 ℓ k) := by
    calc (NumberField.RingOfIntegers.norm (Fcyc ℓ 1 k) α) ^ (2 * ℓ)
        = NumberField.RingOfIntegers.norm (Fcyc ℓ 1 k) (α ^ (2 * ℓ)) :=
          (map_pow _ _ _).symm
      _ = NumberField.RingOfIntegers.norm (Fcyc ℓ 1 k)
            (algebraMap (𝓞 (Fcyc ℓ 1 k)) (𝓞 (M4 ℓ k)) (4 : 𝓞 (Fcyc ℓ 1 k))) := by
          rw [hαpow]
      _ = (4 : 𝓞 (Fcyc ℓ 1 k)) ^ Module.finrank (Fcyc ℓ 1 k) (M4 ℓ k) :=
          NumberField.RingOfIntegers.norm_algebraMap _ _
  have hnormnat : NumberField.RingOfIntegers.norm (Fcyc ℓ 1 k)
        (((2 * ℓ : ℕ)) : 𝓞 (M4 ℓ k)) =
      (((2 * ℓ : ℕ)) : 𝓞 (Fcyc ℓ 1 k)) ^
        Module.finrank (Fcyc ℓ 1 k) (M4 ℓ k) := by
    rw [← map_natCast (algebraMap (𝓞 (Fcyc ℓ 1 k)) (𝓞 (M4 ℓ k)))]
    exact NumberField.RingOfIntegers.norm_algebraMap _ _
  have hnormβdvdF : NumberField.RingOfIntegers.norm (Fcyc ℓ 1 k) β ∣
      ((8 * ℓ : ℕ) : 𝓞 (Fcyc ℓ 1 k)) ^
        Module.finrank (Fcyc ℓ 1 k) (M4 ℓ k) := by
    obtain ⟨c, hc⟩ := hβdvd
    have hnormdvd : NumberField.RingOfIntegers.norm (Fcyc ℓ 1 k) β ∣
        (((2 * ℓ : ℕ)) : 𝓞 (Fcyc ℓ 1 k)) ^
          Module.finrank (Fcyc ℓ 1 k) (M4 ℓ k) *
          (NumberField.RingOfIntegers.norm (Fcyc ℓ 1 k) α) ^ (2 * ℓ - 1) := by
      refine ⟨NumberField.RingOfIntegers.norm (Fcyc ℓ 1 k) c, ?_⟩
      rw [← map_mul, ← hc, map_mul, map_pow, hnormnat]
    refine hnormdvd.trans ?_
    have hle : (NumberField.RingOfIntegers.norm (Fcyc ℓ 1 k) α) ^ (2 * ℓ - 1) ∣
        (4 : 𝓞 (Fcyc ℓ 1 k)) ^ Module.finrank (Fcyc ℓ 1 k) (M4 ℓ k) := by
      rw [← hnormαpow]
      exact pow_dvd_pow _ (by have := hℓ.pos; omega)
    refine (mul_dvd_mul_left _ hle).trans ?_
    have h84 : (((2 * ℓ : ℕ)) : 𝓞 (Fcyc ℓ 1 k)) * 4 =
        ((8 * ℓ : ℕ) : 𝓞 (Fcyc ℓ 1 k)) := by
      push_cast
      ring
    rw [← mul_pow, h84]
  -- norm to `ℤ`: `Algebra.norm ℤ β = Algebra.norm ℤ (N_{E/F} β)` by casting
  -- to `ℚ` and using the field norm tower (`Algebra.norm_norm` over fields)
  have hfO : Module.finrank ℤ (𝓞 (Fcyc ℓ 1 k)) = ℓ - 1 := by
    have h := IsFractionRing.finrank_eq ℤ ℚ (𝓞 (Fcyc ℓ 1 k)) (Fcyc ℓ 1 k)
    rw [finrank_Fcyc_M4_222D hℓ h3 k] at h
    exact h.symm
  have htower : Algebra.norm ℤ β =
      Algebra.norm ℤ (NumberField.RingOfIntegers.norm (Fcyc ℓ 1 k) β) := by
    suffices hcast : ((Algebra.norm ℤ β : ℤ) : ℚ) =
        ((Algebra.norm ℤ (NumberField.RingOfIntegers.norm (Fcyc ℓ 1 k) β) : ℤ) : ℚ) by
      exact_mod_cast hcast
    rw [Algebra.coe_norm_int, Algebra.coe_norm_int,
      NumberField.RingOfIntegers.coe_norm, Algebra.norm_norm]
  have hzdvd : ((Ideal.absNorm (differentIdeal (𝓞 (Fcyc ℓ 1 k)) (𝓞 (M4 ℓ k))) : ℤ)) ∣
      (((8 * ℓ : ℕ) : ℤ)) ^ ((ℓ - 1) * Module.finrank (Fcyc ℓ 1 k) (M4 ℓ k)) := by
    have h1dvd : ((Ideal.absNorm (differentIdeal (𝓞 (Fcyc ℓ 1 k)) (𝓞 (M4 ℓ k))) : ℤ)) ∣
        Algebra.norm ℤ β :=
      Ideal.absNorm_dvd_norm_of_mem hβmem
    refine h1dvd.trans ?_
    rw [htower]
    obtain ⟨c, hc⟩ := hnormβdvdF
    refine ⟨Algebra.norm ℤ c, ?_⟩
    rw [← map_mul, ← hc, map_pow, Algebra.norm_natCast, hfO, ← pow_mul]
  have hnat := Int.natAbs_dvd_natAbs.mpr hzdvd
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hnat
  have h8 : (((8 * ℓ : ℕ) : ℤ)).natAbs = 8 * ℓ := Int.natAbs_natCast _
  rw [h8] at hnat
  exact hnat

/-! ## 4. Exponent bounds on `discr (M4 ℓ k)` and the ramified divisor count (R4) -/

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **Discriminant divisibility (Phase 222D):**
`|discr (M4 ℓ k)| ∣ (16ℓ²)^((ℓ-1)·2ℓ)`, by the tower formula
`|discr E| = |N(different_{F/E})|·|discr F|^[E:F]|` (§3 and §2). -/
theorem natAbs_discr_M4_dvd222D {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) :
    (NumberField.discr (M4 ℓ k)).natAbs ∣ (16 * ℓ ^ 2) ^ ((ℓ - 1) * (2 * ℓ)) := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  haveI : NumberField (Fcyc ℓ 1 k) := numberField_fcyc hℓ0 one_ne_zero k
  have htower := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    (Fcyc ℓ 1 k) (𝓞 (Fcyc ℓ 1 k)) (M4 ℓ k) (𝓞 (M4 ℓ k))
  rw [htower]
  have hA := absNorm_different_M4_dvd222D hℓ h3 hk
  have hB : (NumberField.discr (Fcyc ℓ 1 k)).natAbs ^
        Module.finrank (Fcyc ℓ 1 k) (M4 ℓ k) ∣
      ((2 * ℓ) ^ (ℓ - 1)) ^ Module.finrank (Fcyc ℓ 1 k) (M4 ℓ k) :=
    pow_dvd_pow_of_dvd (natAbs_discr_Fcyc_dvd222D hℓ h3) _
  refine (mul_dvd_mul hA hB).trans ?_
  have heq : (8 * ℓ) ^ ((ℓ - 1) * Module.finrank (Fcyc ℓ 1 k) (M4 ℓ k)) *
        ((2 * ℓ) ^ (ℓ - 1)) ^ Module.finrank (Fcyc ℓ 1 k) (M4 ℓ k) =
      (16 * ℓ ^ 2) ^ ((ℓ - 1) * Module.finrank (Fcyc ℓ 1 k) (M4 ℓ k)) := by
    rw [← pow_mul, ← mul_pow, show (8 * ℓ) * (2 * ℓ) = 16 * ℓ ^ 2 by ring]
  rw [heq]
  exact pow_dvd_pow _ (Nat.mul_le_mul_left _ (finrank_M4_over_Fcyc_le222D hℓ))

/-- **Exponent bounds (Phase 222D):** `v₂(|discr (M4 ℓ k)|) + 1 ≤ 8ℓ²` and
`v_ℓ(|discr (M4 ℓ k)|) + 1 ≤ 4ℓ²`, from the divisibility in
`natAbs_discr_M4_dvd222D` (factorization of `(16ℓ²)^e` at `2` is `4e`, at `ℓ`
is `2e`, with `e = (ℓ-1)·2ℓ`). -/
theorem factorization_discr_M4_add_one_le222D {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) :
    (NumberField.discr (M4 ℓ k)).natAbs.factorization 2 + 1 ≤ 8 * ℓ ^ 2 ∧
      (NumberField.discr (M4 ℓ k)).natAbs.factorization ℓ + 1 ≤ 4 * ℓ ^ 2 := by
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  have hℓ2 : ℓ ≠ 2 := by omega
  have hn0 : (NumberField.discr (M4 ℓ k)).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero _)
  have hm0 : (16 * ℓ ^ 2) ^ ((ℓ - 1) * (2 * ℓ)) ≠ 0 := by positivity
  have hle := (Nat.factorization_le_iff_dvd hn0 hm0).mpr
    (natAbs_discr_M4_dvd222D hℓ h3 hk)
  have hfact16 : ((16 * ℓ ^ 2).factorization) 2 = 4 ∧
      ((16 * ℓ ^ 2).factorization) ℓ = 2 := by
    have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
    have hfact2 : (16 : ℕ).factorization = Finsupp.single 2 4 := by
      rw [h16, Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2)]
    have hℓfact : ℓ.factorization = Finsupp.single ℓ 1 := hℓ.factorization
    rw [Nat.factorization_mul (by norm_num) (by simp [hℓ0])]
    constructor
    · simp only [Finsupp.add_apply, Nat.factorization_pow, hfact2, hℓfact,
        Finsupp.single_apply]
      simp [hℓ2]
    · simp only [Finsupp.add_apply, Nat.factorization_pow, hfact2, hℓfact,
        Finsupp.single_apply]
      simp [show (2 : ℕ) ≠ ℓ by omega]
  have hfactpow : ∀ p : ℕ, ((16 * ℓ ^ 2) ^ ((ℓ - 1) * (2 * ℓ))).factorization p =
      ((ℓ - 1) * (2 * ℓ)) * (16 * ℓ ^ 2).factorization p := by
    intro p
    rw [Nat.factorization_pow]
    simp [Finsupp.smul_apply, smul_eq_mul]
  have h2le : (NumberField.discr (M4 ℓ k)).natAbs.factorization 2 ≤
      4 * ((ℓ - 1) * (2 * ℓ)) := by
    have h := hle 2
    rw [hfactpow 2, hfact16.1] at h
    omega
  have hℓle : (NumberField.discr (M4 ℓ k)).natAbs.factorization ℓ ≤
      2 * ((ℓ - 1) * (2 * ℓ)) := by
    have h := hle ℓ
    rw [hfactpow ℓ, hfact16.2] at h
    omega
  have hℓ1 : 1 ≤ ℓ := hℓ.one_le
  have hsub : ℓ * (ℓ - 1) = ℓ ^ 2 - ℓ := by
    rw [pow_two, Nat.mul_sub_left_distrib, mul_one]
  constructor
  · refine le_trans (Nat.add_le_add_right h2le 1) ?_
    have e1 : 4 * ((ℓ - 1) * (2 * ℓ)) + 1 = 8 * (ℓ * (ℓ - 1)) + 1 := by ring
    rw [e1, hsub]
    have h8 : 8 * ℓ ≥ 1 := by omega
    have hℓsq : ℓ ≤ ℓ ^ 2 := Nat.le_self_pow (by norm_num : 2 ≠ 0) ℓ
    omega
  · refine le_trans (Nat.add_le_add_right hℓle 1) ?_
    have e1 : 2 * ((ℓ - 1) * (2 * ℓ)) + 1 = 4 * (ℓ * (ℓ - 1)) + 1 := by ring
    rw [e1, hsub]
    have h4 : 4 * ℓ ≥ 1 := by omega
    have hℓsq : ℓ ≤ ℓ ^ 2 := Nat.le_self_pow (by norm_num : 2 ≠ 0) ℓ
    omega

/-- **R4 (Phase 222D, Tier A unconditional):**
`#(ramifiedPrimes (M4 ℓ k)) ≤ 32·ℓ⁴` for prime `ℓ ≥ 3`.
`ramifiedPrimes` is the finset of divisors of `discr` (Phase 45:349), its
cardinal is `∏_{p ∣ discr} (v_p + 1)` (`Nat.card_divisors`), the product runs
over a subset of `{2, ℓ}` (Phase 96), and the exponents are bounded by
`factorization_discr_M4_add_one_le222D`. This replaces the constant `1` in
Phase 221's R4 by the explicit constant `32` (absorbed into `C₁` in the
Phase 221 assembly). -/
theorem card_ramifiedPrimes_M4_le222D {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ}
    (hk : k ≠ 0) :
    (ramifiedPrimes (M4 ℓ k)).card ≤ 32 * ℓ ^ 4 := by
  have hℓ2 : (2 : ℕ) ≠ ℓ := by omega
  have hn0 : (NumberField.discr (M4 ℓ k)).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero _)
  obtain ⟨hf2, hfℓ⟩ := factorization_discr_M4_add_one_le222D hℓ h3 hk
  have hcard : (ramifiedPrimes (M4 ℓ k)).card =
      ∏ p ∈ (NumberField.discr (M4 ℓ k)).natAbs.primeFactors,
        ((NumberField.discr (M4 ℓ k)).natAbs.factorization p + 1) := by
    unfold ramifiedPrimes
    exact Nat.card_divisors hn0
  rw [hcard]
  have hsub := primeFactors_discr_M4_subset hℓ hk
  have hprodle : (∏ p ∈ (NumberField.discr (M4 ℓ k)).natAbs.primeFactors,
        ((NumberField.discr (M4 ℓ k)).natAbs.factorization p + 1)) ≤
      ∏ p ∈ ({2, ℓ} : Finset ℕ),
        ((NumberField.discr (M4 ℓ k)).natAbs.factorization p + 1) :=
    Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun i _ _ => Nat.succ_le_succ (Nat.zero_le _))
  refine hprodle.trans ?_
  have hpair : (∏ p ∈ ({2, ℓ} : Finset ℕ),
        ((NumberField.discr (M4 ℓ k)).natAbs.factorization p + 1)) =
      ((NumberField.discr (M4 ℓ k)).natAbs.factorization 2 + 1) *
        ((NumberField.discr (M4 ℓ k)).natAbs.factorization ℓ + 1) := by
    rw [Finset.prod_insert (by simp [hℓ2]), Finset.prod_singleton]
  rw [hpair]
  calc ((NumberField.discr (M4 ℓ k)).natAbs.factorization 2 + 1) *
        ((NumberField.discr (M4 ℓ k)).natAbs.factorization ℓ + 1)
      ≤ (8 * ℓ ^ 2) * (4 * ℓ ^ 2) := Nat.mul_le_mul hf2 hfℓ
    _ = 32 * ℓ ^ 4 := by ring

/-- R4 in real form (the shape consumed by Phase 221 §5): -/
theorem card_ramifiedPrimes_M4_le_real222D {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) :
    ((ramifiedPrimes (M4 ℓ k)).card : ℝ) ≤ 32 * (ℓ : ℝ) ^ 4 := by
  have h := card_ramifiedPrimes_M4_le222D hℓ h3 hk
  have h' : (((ramifiedPrimes (M4 ℓ k)).card : ℕ) : ℝ) ≤ ((32 * ℓ ^ 4 : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  exact h'

/-- `log |discr (M4 ℓ k)| ≤ (ℓ-1)·2ℓ·log(16ℓ²)` (from the divisibility:
`|discr| ≤ (16ℓ²)^e`). -/
theorem log_natAbs_discr_M4_le222D {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ}
    (hk : k ≠ 0) :
    Real.log ((NumberField.discr (M4 ℓ k)).natAbs : ℝ) ≤
      (((ℓ - 1) * (2 * ℓ) : ℕ) : ℝ) * Real.log ((16 * ℓ ^ 2 : ℕ) : ℝ) := by
  have hn0 : (0 : ℕ) < (NumberField.discr (M4 ℓ k)).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)
  have hle : (NumberField.discr (M4 ℓ k)).natAbs ≤ (16 * ℓ ^ 2) ^ ((ℓ - 1) * (2 * ℓ)) :=
    Nat.le_of_dvd (by positivity) (natAbs_discr_M4_dvd222D hℓ h3 hk)
  have hleR : ((NumberField.discr (M4 ℓ k)).natAbs : ℝ) ≤
      (((16 * ℓ ^ 2) ^ ((ℓ - 1) * (2 * ℓ)) : ℕ) : ℝ) := by exact_mod_cast hle
  refine (Real.log_le_log (by exact_mod_cast hn0) hleR).trans ?_
  rw [Nat.cast_pow, Real.log_pow]

/-! ## 5. R1: the uniformity gap, named, and the conditional ψ-rate

Audit summary (see header): Phase 90 gives per-field existential
`κ_K, C_K` with no bound in terms of `d_K, |discr K|`
(`exists_counting_M4_222D` below is exactly that content for `M4 ℓ k`);
Phase 78's nonvanishing is qualitative. The two packages below are the
exact missing inputs. -/

/-- **Audit (Phase 222D):** Phase 90's counting for `M4 ℓ k` in existential
form — some `κ, C` per level, **no bound** on them in terms of `ℓ`
(cf. `idealCountingHyp_proved`). The uniformity gap for R1 is precisely
that the bounds `κ_ℓ, C_ℓ ≤ ℓ^P` in `UniformZetaInputs222D` are not
available from this. -/
theorem exists_counting_M4_222D (ℓ : ℕ) (k : ℤ) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      |idealSummatory (M4 ℓ k) x - κ * x| ≤
        C * x ^ (1 - (Module.finrank ℚ (M4 ℓ k) : ℝ)⁻¹) := by
  obtain ⟨κ, hκ, C, hC, hb⟩ := idealCountingHyp_proved (K := M4 ℓ k)
  exact ⟨κ, C, hκ, hC, hb⟩

/-- **Uniform zeta inputs (OPEN, named).** Counting constants
`κ_ℓ, C_ℓ ≤ ℓ^P` satisfying the Phase 90 estimate at
`θ_ℓ = 1 - 1/[M4_ℓ:ℚ]` for every prime `ℓ ≥ 3`, together with a
quantitative nonvanishing lower bound
`(log(|t|+2))^{-B} ≤ ‖zetaExtension (M4 ℓ k) (κ_ℓ) (1+it)‖` on `Re s = 1`
with `B` independent of `ℓ`. Neither the polynomial bounds nor the
quantitative lower bound is in tree (Phase 90 is existential, Phase 78
qualitative); this package is the exact uniformity R1 needs. -/
def UniformZetaInputs222D (k : ℤ) (P B : ℕ) : Prop :=
  ∃ κ C : ℕ → ℝ,
    (∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      0 < κ ℓ ∧ κ ℓ ≤ (ℓ : ℝ) ^ P ∧ 0 ≤ C ℓ ∧ C ℓ ≤ (ℓ : ℝ) ^ P) ∧
    (∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ∀ x : ℝ, 1 ≤ x →
      |idealSummatory (M4 ℓ k) x - κ ℓ * x| ≤
        C ℓ * x ^ (1 - (Module.finrank ℚ (M4 ℓ k) : ℝ)⁻¹)) ∧
    (∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ∀ t : ℝ,
      ((Real.log (|t| + 2)) ^ (B : ℝ))⁻¹ ≤
        ‖zetaExtension (M4 ℓ k) (κ ℓ) (1 + (t : ℂ) * Complex.I)‖)

/-- **Newman bridge (OPEN, named).** The quantitative Newman–Zagier theorem
for `ζ_{M4_ℓ}`: from `UniformZetaInputs222D k P B` it would produce the
effective ψ-rate
`|psiK (M4 ℓ k) X - X| ≤ C₀·ℓ^Q·X·exp(-c·√(log X / d_ℓ))` with `C₀, X₀`
independent of `ℓ`. No such theorem for `ζ_K` is in tree; this is isolated
as the missing analytic input (not assumed elsewhere). -/
def NewmanBridge222D (k : ℤ) (P B Q : ℕ) (c : ℝ) : Prop :=
  UniformZetaInputs222D k P B →
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      |psiK (M4 ℓ k) X - (X : ℝ)| ≤
        C₀ * (ℓ : ℝ) ^ Q * (X : ℝ) *
          Real.exp (-c * Real.sqrt (Real.log (X : ℝ) /
            (Module.finrank ℚ (M4 ℓ k) : ℝ)))

/-- **Dedekind NZ hypothesis, `32ℓ⁴` form (Phase 222D):** `DedekindNZHyp221`
with R4's constant `1` replaced by the proved constant `32`
(`card_ramifiedPrimes_M4_le222D`). The `32` is absorbed into the assembly
constant in Phase 221 §5. -/
def DedekindNZHyp222D (k : ℤ) (_hk : k ≠ 0) (A : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
    (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
    |psiK (M4 ℓ k) X - (X : ℝ)| ≤ C * (ℓ : ℝ) ^ 2 * (X : ℝ) /
        (Real.log (X : ℝ)) ^ 3 ∧
      ((ramifiedPrimes (M4 ℓ k)).card : ℝ) ≤ 32 * (ℓ : ℝ) ^ 4

/-- **Uniform upper bound on the extension (Phase 222D):** under
`UniformZetaInputs222D k P B`, the Phase 221 bound
(`norm_zetaExtension_le221`) becomes `ℓ`-uniform: on `Re s ≥ 1`,
`‖zetaExtension (M4 ℓ k) (κ_ℓ) s‖ ≤ ‖s‖·ℓ^P + ‖s-1‖·‖s‖·ℓ^P·2ℓ²`,
using `C_ℓ/(1-θ_ℓ) = C_ℓ·d_ℓ` and `d_ℓ ≤ 2ℓ²` (`finrank_M4_le222D`). -/
theorem norm_zetaExtension_M4_le_of_uniform222D {k : ℤ} {P B : ℕ}
    (hU : UniformZetaInputs222D k P B) :
    ∃ κ C : ℕ → ℝ,
      (∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
        0 < κ ℓ ∧ κ ℓ ≤ (ℓ : ℝ) ^ P ∧ 0 ≤ C ℓ ∧ C ℓ ≤ (ℓ : ℝ) ^ P) ∧
      ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → ∀ s : ℂ, 1 ≤ s.re →
        ‖zetaExtension (M4 ℓ k) (κ ℓ) s‖ ≤
          ‖s‖ * (ℓ : ℝ) ^ P +
            ‖s - 1‖ * ‖s‖ * ((ℓ : ℝ) ^ P * (2 * (ℓ : ℝ) ^ 2)) := by
  obtain ⟨κ, C, hbounds, hcount, _hlower⟩ := hU
  refine ⟨κ, C, hbounds, fun ℓ hℓ h3 s hs => ?_⟩
  obtain ⟨hκpos, hκle, hCnn, hCle⟩ := hbounds ℓ hℓ h3
  set d : ℝ := (Module.finrank ℚ (M4 ℓ k) : ℝ) with hddef
  have hdpos : (0 : ℝ) < d := by
    rw [hddef]
    exact_mod_cast Module.finrank_pos
  have hdle : d ≤ 2 * (ℓ : ℝ) ^ 2 := by
    have h := finrank_M4_le222D hℓ h3 (k := k)
    have h' : (Module.finrank ℚ (M4 ℓ k) : ℝ) ≤ ((2 * ℓ ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  set θ : ℝ := 1 - d⁻¹ with hθdef
  have hθ : θ < 1 := by
    rw [hθdef]
    have := inv_pos.mpr hdpos
    linarith
  have hboundNorm : ∀ x : ℝ, 1 ≤ x →
      ‖idealError (M4 ℓ k) (κ ℓ) x‖ ≤ C ℓ * x ^ θ := by
    intro x hx
    rw [norm_idealError]
    exact hcount ℓ hℓ h3 x hx
  have h221 := norm_zetaExtension_le221 (M4 ℓ k) hθ hCnn hboundNorm hs
  have hCθ : C ℓ / (1 - θ) = C ℓ * d := by
    rw [hθdef]
    simp [div_inv_eq_mul]
  rw [hCθ] at h221
  refine h221.trans (add_le_add ?_ ?_)
  · rw [abs_of_pos hκpos]
    exact mul_le_mul_of_nonneg_left hκle (norm_nonneg _)
  · have hCd : C ℓ * d ≤ (ℓ : ℝ) ^ P * (2 * (ℓ : ℝ) ^ 2) :=
      mul_le_mul hCle hdle hdpos.le
        (pow_nonneg (Nat.cast_nonneg ℓ) P)
    calc ‖s - 1‖ * ‖s‖ * (C ℓ * d)
        ≤ ‖s - 1‖ * ‖s‖ * ((ℓ : ℝ) ^ P * (2 * (ℓ : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hCd
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖s - 1‖ * ‖s‖ * ((ℓ : ℝ) ^ P * (2 * (ℓ : ℝ) ^ 2)) := rfl

/-- **Absorption (Phase 222D):** for `0 < A < 1/2`, eventually in `X`, for all
prime `ℓ ≥ 3` with `ℓ ≤ (log X)^A`,
`ℓ^Q · exp(-c·√(log X/(2ℓ²))) ≤ 1/(log X)³`.
Mechanism: `√(log X/(2ℓ²)) ≥ (log X)^{1/2-A}/√2` (using `ℓ ≤ (log X)^A`),
`ℓ^Q ≤ (log X)^{AQ}`, and `log u = o(u^{1/2-A})`
(`isLittleO_log_rpow_atTop`, `1/2-A > 0`) absorbs `(AQ+3)·log(log X)`.
The range restriction is exactly `A < 1/2`. -/
theorem eventually_ell_pow_mul_exp_neg_sqrt_le222D {Q : ℕ} {c A : ℝ}
    (hc : 0 < c) (hA0 : 0 < A) (hA : A < 1 / 2) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
      (ℓ : ℝ) ^ Q * Real.exp (-c * Real.sqrt (Real.log (X : ℝ) /
        (2 * (ℓ : ℝ) ^ 2))) ≤ 1 / (Real.log (X : ℝ)) ^ 3 := by
  set δ : ℝ := 1 / 2 - A with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set K : ℝ := A * (Q : ℝ) + 3 with hKdef
  have hK : 0 < K := by
    rw [hKdef]
    have h1 : (0 : ℝ) ≤ A * (Q : ℝ) :=
      mul_nonneg hA0.le (Nat.cast_nonneg Q)
    linarith
  set c' : ℝ := c / Real.sqrt 2 with hc'def
  have hc' : 0 < c' := by
    rw [hc'def]
    positivity
  have hlit : (fun X : ℕ => Real.log (Real.log (X : ℝ))) =o[Filter.atTop]
      (fun X : ℕ => (Real.log (X : ℝ)) ^ δ) := by
    have h := (isLittleO_log_rpow_atTop hδ).comp_tendsto
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def] using h
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      ‖Real.log (Real.log (X : ℝ))‖ ≤ (c' / K) * ‖(Real.log (X : ℝ)) ^ δ‖ :=
    Asymptotics.isLittleO_iff.mp hlit (div_pos hc' hK)
  filter_upwards [hev, Filter.eventually_ge_atTop 3] with X hXlittle hX3
  intro ℓ hℓ h3 hℓA
  set u : ℝ := Real.log (X : ℝ) with hudef
  have hupos : 0 < u := by
    rw [hudef]
    have : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hu1 : (1 : ℝ) ≤ u := one_le_log_nat221 hX3
  have hlogu : (0 : ℝ) ≤ Real.log u := Real.log_nonneg hu1
  have hℓnn : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  have hℓposR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.pos
  -- key: `K·log u ≤ c'·u^δ`
  have hkey : K * Real.log u ≤ c' * u ^ δ := by
    have hnorm := hXlittle
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlogu,
      abs_of_nonneg (Real.rpow_nonneg hupos.le δ)] at hnorm
    have hmul := mul_le_mul_of_nonneg_left hnorm hK.le
    refine hmul.trans (le_of_eq ?_)
    field_simp [hK.ne']
  -- `√(u/(2ℓ²)) ≥ u^δ/√2`
  have hsqrtge : u ^ δ / Real.sqrt 2 ≤ Real.sqrt (u / (2 * (ℓ : ℝ) ^ 2)) := by
    rw [Real.sqrt_div hupos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq hℓnn]
    have huδ : u ^ δ = Real.sqrt u / u ^ A := by
      rw [Real.sqrt_eq_rpow u, ← Real.rpow_sub hupos]
    rw [huδ, div_div]
    apply div_le_div_of_nonneg_left (Real.sqrt_nonneg u)
    · exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) hℓposR
    · rw [mul_comm (u ^ A) (Real.sqrt 2)]
      exact mul_le_mul_of_nonneg_left hℓA (Real.sqrt_nonneg 2)
  have hℓQ : (ℓ : ℝ) ^ Q ≤ u ^ (A * (Q : ℝ)) := by
    have h1 := pow_le_pow_left₀ hℓnn hℓA Q
    refine h1.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast (u ^ A) Q, ← Real.rpow_mul hupos.le]
  have hexp : Real.exp (-c * Real.sqrt (u / (2 * (ℓ : ℝ) ^ 2))) ≤
      Real.exp (-(c * (u ^ δ / Real.sqrt 2))) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hsqrtge hc.le
    simpa only [← neg_mul] using neg_le_neg hmul
  calc (ℓ : ℝ) ^ Q * Real.exp (-c * Real.sqrt (u / (2 * (ℓ : ℝ) ^ 2)))
      ≤ u ^ (A * (Q : ℝ)) * Real.exp (-(c * (u ^ δ / Real.sqrt 2))) :=
        mul_le_mul hℓQ hexp (Real.exp_nonneg _) (Real.rpow_nonneg hupos.le _)
    _ = Real.exp ((A * (Q : ℝ)) * Real.log u) *
          Real.exp (-(c' * u ^ δ)) := by
        have earg : -(c * (u ^ δ / Real.sqrt 2)) = -(c' * u ^ δ) := by
          rw [hc'def]; ring
        rw [Real.rpow_def_of_pos hupos, earg, mul_comm (Real.log u) (A * (Q : ℝ))]
    _ = Real.exp ((A * (Q : ℝ)) * Real.log u - c' * u ^ δ) := by
        rw [← Real.exp_add]
        congr 1
    _ ≤ Real.exp (-3 * Real.log u) := by
        apply Real.exp_le_exp.mpr
        rw [hKdef] at hkey
        linarith [hkey]
    _ = 1 / u ^ 3 := by
        have hexp3 : Real.exp (-3 * Real.log u) = (u ^ 3)⁻¹ := by
          rw [show (-3 : ℝ) * Real.log u = -(((3 : ℕ) : ℝ) * Real.log u) by
            push_cast; ring, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hupos]
        rw [hexp3, one_div]

/-- **Main conditional (Phase 222D, Tier B):**
`UniformZetaInputs222D k P B + NewmanBridge222D k P B Q c ⟹ DedekindNZHyp222D k hk A`
for every `0 < A < 1/2`, with `C = C₀` from the bridge. R4 is the
unconditional `card_ramifiedPrimes_M4_le222D`; R1 comes from the bridge
rate absorbed by `eventually_ell_pow_mul_exp_neg_sqrt_le222D` (using
`d_ℓ ≤ 2ℓ²` to replace `√(log X/d_ℓ)` by `√(log X/(2ℓ²))`, and `ℓ² ≥ 1`).
Intersecting with Phase 221's assembly range `A < 1/4` (ramified term)
gives the usable range `0 < A < 1/4` for the `thetaSplitK` conclusion. -/
theorem dedekindNZHyp_of_uniformZetaInputs222D {k : ℤ} (hk : k ≠ 0)
    {P B Q : ℕ} {c A : ℝ} (hc : 0 < c) (hA0 : 0 < A) (hA : A < 1 / 2)
    (hU : UniformZetaInputs222D k P B)
    (hbridge : NewmanBridge222D k P B Q c) :
    DedekindNZHyp222D k hk A := by
  obtain ⟨C₀, hC₀, X₀, hX₀⟩ := hbridge hU
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    (eventually_ell_pow_mul_exp_neg_sqrt_le222D hc hA0 hA (Q := Q))
  refine ⟨C₀, hC₀, max (max X₀ X₁) 3, fun X hX ℓ hℓ h3 hℓA => ⟨?_,
    card_ramifiedPrimes_M4_le_real222D hℓ h3 hk⟩⟩
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : X₀ ≤ X := le_trans (le_max_of_le_left (le_max_left _ _)) hX
  have hX1 : X₁ ≤ X := le_trans (le_max_of_le_left (le_max_right _ _)) hX
  have hb := hX₀ X hX0 ℓ hℓ h3
  have habs := hX₁ X hX1 ℓ hℓ h3 hℓA
  have hupos : (0 : ℝ) < Real.log (X : ℝ) := by
    have hu1 := one_le_log_nat221 hX3
    linarith
  have hlognn : (0 : ℝ) ≤ Real.log (X : ℝ) := hupos.le
  have hdpos : (0 : ℝ) < (Module.finrank ℚ (M4 ℓ k) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  have hdle : (Module.finrank ℚ (M4 ℓ k) : ℝ) ≤ 2 * (ℓ : ℝ) ^ 2 := by
    have h := finrank_M4_le222D hℓ h3 (k := k)
    have h' : (Module.finrank ℚ (M4 ℓ k) : ℝ) ≤ ((2 * ℓ ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  have hsqrtge : Real.sqrt (Real.log (X : ℝ) / (2 * (ℓ : ℝ) ^ 2)) ≤
      Real.sqrt (Real.log (X : ℝ) / (Module.finrank ℚ (M4 ℓ k) : ℝ)) := by
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_left hlognn hdpos hdle
  have hexp : Real.exp (-c * Real.sqrt (Real.log (X : ℝ) /
        (Module.finrank ℚ (M4 ℓ k) : ℝ))) ≤
      Real.exp (-c * Real.sqrt (Real.log (X : ℝ) / (2 * (ℓ : ℝ) ^ 2))) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hsqrtge hc.le
    simpa only [← neg_mul] using neg_le_neg hmul
  have hℓnn : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  have hℓ2ge : (1 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
    have h3R : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
    nlinarith
  calc |psiK (M4 ℓ k) X - (X : ℝ)|
      ≤ C₀ * (ℓ : ℝ) ^ Q * (X : ℝ) *
          Real.exp (-c * Real.sqrt (Real.log (X : ℝ) /
            (Module.finrank ℚ (M4 ℓ k) : ℝ))) := hb
    _ ≤ C₀ * (ℓ : ℝ) ^ Q * (X : ℝ) *
          Real.exp (-c * Real.sqrt (Real.log (X : ℝ) / (2 * (ℓ : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left hexp
          (mul_nonneg (mul_nonneg hC₀ (pow_nonneg hℓnn Q)) (Nat.cast_nonneg X))
    _ = C₀ * (X : ℝ) * ((ℓ : ℝ) ^ Q *
          Real.exp (-c * Real.sqrt (Real.log (X : ℝ) / (2 * (ℓ : ℝ) ^ 2)))) := by
        ring
    _ ≤ C₀ * (X : ℝ) * (1 / (Real.log (X : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left habs
          (mul_nonneg hC₀ (Nat.cast_nonneg X))
    _ ≤ C₀ * (ℓ : ℝ) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
        have hfactor : (0 : ℝ) ≤ C₀ * (X : ℝ) * (1 / (Real.log (X : ℝ)) ^ 3) := by
          positivity
        have hle := le_mul_of_one_le_left hfactor hℓ2ge
        refine hle.trans (le_of_eq ?_)
        ring

/-! ## 6. Generalized assembly: `DedekindNZHyp222D` ⟹ `thetaSplitK` deviation

Phase 221 §5 verbatim with R4's constant `32` in place of `1` (absorbed:
`C₁ = (3/2)C + 33` instead of `(3/2)C + 2`). The range is `0 < A < 1/4`:
the `A < 1/4` is forced by the ramified absorption
`(log X)^{4A}·log X ≤ X/((log X)^A·(log X)²)`
(`eventually_rpow_mul_log_le221`), not by the ψ-rate (which held to
`A < 1/2` in §5). -/

set_option linter.style.haveILetI false in
/-- **Per-level conditional θ deviation, `32ℓ⁴` form (Phase 222D):**
`DedekindNZHyp222D` ⟹ `|thetaSplitK (M4 ℓ k) X − X/[M4_ℓ:ℚ]| ≤
C₁·X/((log X)^A·(log X)²)` eventually, for prime `ℓ ≥ 3` with
`ℓ ≤ (log X)^A`, `0 < A < 1/4`. Proof: Phase 221's
`thetaSplitK_M4_dev_le_of_dedekindNZ221` with the ramified bound
`32ℓ⁴` (`hram_part` gains a factor `32`, absorbed into `C₁`). -/
theorem thetaSplitK_M4_dev_le_of_dedekindNZ222D {k : ℤ} (hk : k ≠ 0)
    {A : ℝ} (hA0 : 0 < A) (hA : A < 1 / 4)
    (hNZ : DedekindNZHyp222D k hk A) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
      |thetaSplitK (M4 ℓ k) X -
          (X : ℝ) / (Module.finrank ℚ (M4 ℓ k) : ℝ)| ≤
        C₁ * (X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2) := by
  obtain ⟨C, hC, XNZ, hNZ'⟩ := hNZ
  have hsqrt_ev := eventually_two_sqrt_mul_log_le221 hA
  have hram_ev := eventually_rpow_mul_log_le221 hA0 hA
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.1 hsqrt_ev
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.1 hram_ev
  refine ⟨(3 / 2) * C + 33, by positivity, max (max XNZ (max X₁ X₂)) 3,
    fun X hX ℓ hℓ h3 hℓA => ?_⟩
  have hXNZ : XNZ ≤ X := by omega
  have hX1 : X₁ ≤ X := by omega
  have hX2 : X₂ ≤ X := by omega
  have hX3 : 3 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hL1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_nat221 hX3
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := zero_lt_one.trans_le hL1
  haveI : IsGalois ℚ (M4 ℓ k) := isGalois_M4 hℓ hk
  obtain ⟨hpsi, hram⟩ := hNZ' X hXNZ ℓ hℓ h3 hℓA
  have hx1 : 1 ≤ X := by omega
  have hgen := thetaSplitK_dev_le_of_psi221 (M4 ℓ k) hx1 hpsi
  refine hgen.trans ?_
  have hdpos : (0 : ℝ) < (Module.finrank ℚ (M4 ℓ k) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  have hdge : (ℓ : ℝ) * ((ℓ : ℝ) - 1) ≤ (Module.finrank ℚ (M4 ℓ k) : ℝ) := by
    have h := le_finrank_M4 hℓ h3 hk
    have hcast : ((ℓ * (ℓ - 1) : ℕ) : ℝ) ≤
        (Module.finrank ℚ (M4 ℓ k) : ℝ) := by exact_mod_cast h
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
    rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at hcast
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.pos
  have hℓ3R : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
  have hl2d : (ℓ : ℝ) ^ 2 / (Module.finrank ℚ (M4 ℓ k) : ℝ) ≤ 3 / 2 := by
    rw [div_le_iff₀ hdpos]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hdge (by norm_num : (0 : ℝ) ≤ 3 / 2))
    nlinarith [hℓR, hℓ3R]
  have hEd : (C * (ℓ : ℝ) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 3) /
        (Module.finrank ℚ (M4 ℓ k) : ℝ)
      ≤ (3 / 2) * C * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
    have heq : (C * (ℓ : ℝ) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 3) /
          (Module.finrank ℚ (M4 ℓ k) : ℝ)
        = C * ((ℓ : ℝ) ^ 2 / (Module.finrank ℚ (M4 ℓ k) : ℝ)) *
            ((X : ℝ) / (Real.log (X : ℝ)) ^ 3) := by ring
    rw [heq]
    have hnn1 : (0 : ℝ) ≤ C := hC
    have hnn2 : (0 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 3 :=
      div_nonneg hXpos.le (pow_nonneg hLpos.le 3)
    have hmul := mul_le_mul_of_nonneg_right hl2d hnn2
    calc C * ((ℓ : ℝ) ^ 2 / (Module.finrank ℚ (M4 ℓ k) : ℝ)) *
            ((X : ℝ) / (Real.log (X : ℝ)) ^ 3)
        = C * (((ℓ : ℝ) ^ 2 / (Module.finrank ℚ (M4 ℓ k) : ℝ)) *
            ((X : ℝ) / (Real.log (X : ℝ)) ^ 3)) := by ring
      _ ≤ C * ((3 / 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 3)) :=
          mul_le_mul_of_nonneg_left hmul hnn1
      _ = (3 / 2) * C * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by ring
  have hpsi_part : (3 / 2) * C * (X : ℝ) / (Real.log (X : ℝ)) ^ 3
      ≤ (3 / 2) * C * (X : ℝ) /
          ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) _ _
    · exact mul_pos (Real.rpow_pos_of_pos hLpos A) (pow_pos hLpos 2)
    · have hA1 : (Real.log (X : ℝ)) ^ A ≤ Real.log (X : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : A ≤ 1)
        rwa [Real.rpow_one] at h
      calc (Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2
          ≤ Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hA1 (pow_nonneg hLpos.le 2)
        _ = (Real.log (X : ℝ)) ^ 3 := by ring
  have hsqrt_part : 2 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ)
      ≤ (X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2) := hX₁ X hX1
  have hram_part : ((ramifiedPrimes (M4 ℓ k)).card : ℝ) * Real.log (X : ℝ)
      ≤ 32 * ((X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2)) := by
    have hℓ4 : (ℓ : ℝ) ^ 4 ≤ (Real.log (X : ℝ)) ^ (4 * A) := by
      have h := pow_le_pow_left₀ hℓR.le hℓA 4
      refine h.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast ((Real.log (X : ℝ)) ^ A) 4,
        ← Real.rpow_mul hLpos.le]
      congr 1
      push_cast
      ring
    have hmul : ((ramifiedPrimes (M4 ℓ k)).card : ℝ) * Real.log (X : ℝ)
        ≤ 32 * ((Real.log (X : ℝ)) ^ (4 * A) * Real.log (X : ℝ)) := by
      calc ((ramifiedPrimes (M4 ℓ k)).card : ℝ) * Real.log (X : ℝ)
          ≤ (32 * (ℓ : ℝ) ^ 4) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right hram hLpos.le
        _ = 32 * ((ℓ : ℝ) ^ 4 * Real.log (X : ℝ)) := by ring
        _ ≤ 32 * ((Real.log (X : ℝ)) ^ (4 * A) * Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hℓ4 hLpos.le) (by norm_num)
    exact hmul.trans (mul_le_mul_of_nonneg_left (hX₂ X hX2) (by norm_num))
  have hdecomp : (2 * (Nat.sqrt X : ℝ) + ((ramifiedPrimes (M4 ℓ k)).card : ℝ)) *
        Real.log (X : ℝ)
      ≤ 33 * ((X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2)) := by
    rw [add_mul]
    linarith [hsqrt_part, hram_part]
  refine (add_le_add hEd hdecomp).trans ?_
  have h2 : (33 : ℝ) * ((X : ℝ) / ((Real.log (X : ℝ)) ^ A *
        (Real.log (X : ℝ)) ^ 2))
      = 33 * (X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2) := by
    ring
  rw [h2] at *
  have e : ((3 / 2) * C + 33) * (X : ℝ) /
        ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2)
      = (3 / 2) * C * (X : ℝ) /
          ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2) +
        33 * (X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2) := by
    ring
  rw [e]
  exact add_le_add hpsi_part le_rfl

/-- **Summed small-ℓ conditional deviation, `32ℓ⁴` form (Phase 222D):**
`DedekindNZHyp222D` ⟹ the `thetaSplitK`-deviation summed over prime levels
`ℓ ≤ (log X)^A` in `levelRange169 X` is `O(X/(log X)²)`, for `0 < A < 1/4`.
(Phase 221's `sum_thetaSplitK_M4_dev_le_of_dedekindNZ221` with the proved
`32ℓ⁴` ramified bound; the `#levels ≤ 2(log X)^A` bound forces the per-level
gain of `(log X)^{-A}`.) -/
theorem sum_thetaSplitK_M4_dev_le_of_dedekindNZ222D {k : ℤ} (hk : k ≠ 0)
    {A : ℝ} (hA0 : 0 < A) (hA : A < 1 / 4)
    (hNZ : DedekindNZHyp222D k hk A) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ (levelRange169 X).filter
          (fun ℓ : ℕ => (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ A),
        |thetaSplitK (M4 ℓ k) X -
            (X : ℝ) / (Module.finrank ℚ (M4 ℓ k) : ℝ)|) ≤
        C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C₁, hC₁, X₁, hper⟩ := thetaSplitK_M4_dev_le_of_dedekindNZ222D hk hA0 hA hNZ
  refine ⟨2 * C₁, by positivity, max X₁ 3, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := by omega
  have hX3 : 3 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hL1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_nat221 hX3
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := zero_lt_one.trans_le hL1
  have hrpow1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ A :=
    Real.one_le_rpow hL1 hA0.le
  have hrpowpos : (0 : ℝ) < (Real.log (X : ℝ)) ^ A := Real.rpow_pos_of_pos hLpos A
  set S := (levelRange169 X).filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ A)
    with hSdef
  have hper' : ∀ ℓ ∈ S,
      |thetaSplitK (M4 ℓ k) X - (X : ℝ) / (Module.finrank ℚ (M4 ℓ k) : ℝ)|
        ≤ C₁ * (X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2) := by
    intro ℓ hℓS
    have hℓmem := Finset.mem_filter.mp hℓS
    have hℓrange := (mem_levelRange169).mp hℓmem.1
    exact hper X hX1 ℓ hℓrange.2.2.1 hℓrange.1 hℓmem.2
  have hcard : ((S.card : ℝ)) ≤ 2 * (Real.log (X : ℝ)) ^ A := by
    have hsub : S ⊆ Finset.range (⌊(Real.log (X : ℝ)) ^ A⌋₊ + 1) := by
      intro ℓ hℓS
      have hℓmem := Finset.mem_filter.mp hℓS
      rw [Finset.mem_range]
      have hle : ℓ ≤ ⌊(Real.log (X : ℝ)) ^ A⌋₊ :=
        Nat.le_floor hℓmem.2
      omega
    have hcardle : S.card ≤ ⌊(Real.log (X : ℝ)) ^ A⌋₊ + 1 := by
      refine le_trans (Finset.card_le_card hsub) ?_
      rw [Finset.card_range]
    have hfloor : ((⌊(Real.log (X : ℝ)) ^ A⌋₊ : ℝ)) ≤ (Real.log (X : ℝ)) ^ A :=
      Nat.floor_le hrpowpos.le
    have hcast : ((S.card : ℝ)) ≤ ((⌊(Real.log (X : ℝ)) ^ A⌋₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcardle
    push_cast at hcast
    linarith [hfloor, hrpow1]
  calc (∑ ℓ ∈ S, |thetaSplitK (M4 ℓ k) X -
            (X : ℝ) / (Module.finrank ℚ (M4 ℓ k) : ℝ)|)
      ≤ ∑ _ℓ ∈ S, (C₁ * (X : ℝ) / ((Real.log (X : ℝ)) ^ A *
          (Real.log (X : ℝ)) ^ 2)) :=
        Finset.sum_le_sum hper'
    _ = (S.card : ℝ) * (C₁ * (X : ℝ) / ((Real.log (X : ℝ)) ^ A *
          (Real.log (X : ℝ)) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Real.log (X : ℝ)) ^ A) * (C₁ * (X : ℝ) /
          ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2)) := by
        apply mul_le_mul_of_nonneg_right hcard
        exact div_nonneg (mul_nonneg hC₁ hXpos.le) (by positivity)
    _ = (2 * C₁) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        field_simp

/-- **Headline conditional (Phase 222D):** `UniformZetaInputs222D +
NewmanBridge222D` ⟹ the summed `thetaSplitK` deviation over
`ℓ ≤ (log X)^A` in `levelRange169 X` is `O(X/(log X)²)`, for
`0 < A < 1/4` (the ψ-rate holds to `A < 1/2`; the ramified absorption
forces `A < 1/4`). R4 is unconditional (`32ℓ⁴`); the two named packages
are the only remaining inputs. -/
theorem sum_thetaSplitK_of_uniform222D {k : ℤ} (hk : k ≠ 0)
    {P B Q : ℕ} {c A : ℝ} (hc : 0 < c) (hA0 : 0 < A) (hA : A < 1 / 4)
    (hU : UniformZetaInputs222D k P B)
    (hbridge : NewmanBridge222D k P B Q c) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ (levelRange169 X).filter
          (fun ℓ : ℕ => (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ A),
        |thetaSplitK (M4 ℓ k) X -
            (X : ℝ) / (Module.finrank ℚ (M4 ℓ k) : ℝ)|) ≤
        C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
  sum_thetaSplitK_M4_dev_le_of_dedekindNZ222D hk hA0 hA
    (dedekindNZHyp_of_uniformZetaInputs222D hk hc hA0 (by linarith) hU hbridge)

end ProofGen.Erdos479
