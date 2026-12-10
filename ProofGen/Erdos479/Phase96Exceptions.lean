module

public import ProofGen.Erdos479.Phase95SubfieldBridge

/-!
# Erdős Problem 479: Phase 96 — Exceptional Primes: Ramified-Prime Control

Phase 95 reduced the averaged upper bound to `UniformPrimeIdealUpperHypFour`
plus `ExceptionBoundHypFour`, the bound
`(E4 ℓ k).card + (Ek ℓ k).card ≤ C·(1 + log ℓ)` where `E4`/`Ek` are the
prime divisors of `2ℓ·|Norm(conductor)|·|discr|` (and `|k|` for `Ek`).

This file proves the discriminant part of the exceptional-set control
completely:

- **(D4)** prime divisors of `discr (M4 ℓ k)` are among `{2, ℓ}`;
- **(Dk)** prime divisors of `discr (Mk ℓ k)` are among `{2, ℓ} ∪ pf(k)`.

Route: `p ∤ 2ℓ` and `p ∤ c` (where the generator satisfies `x^(2ℓ) = c`)
imply unramifiedness of `p` in the one-step extension: the cyclotomic lower
step is unramified at `p`, and if the upper step ramified at `𝔭` then
`𝔭` would divide the different ideal, so `f'(x) ∈ 𝔭` for
`f = minpoly (𝓞F) x`. Since `f ∣ X^(2ℓ) − c`, evaluating gives
`f'(x) ∣ 2ℓ·x^(2ℓ−1)` in `𝓞E`, hence `2ℓ·x^(2ℓ−1) ∈ 𝔭`, so `p ∣ 2ℓ`
or `x ∈ 𝔭`, the latter forcing `c ∈ 𝔭` and `p ∣ c` — both contradictions.
Unramifiedness at every `𝔭` over `p` then gives `p ∤ discr` via
`NumberField.not_dvd_discr_iff_isUnramifiedIn`.

The conductor factors `|Norm(conductorM4)|`, `|Norm(conductorMk)|` are the
residual: the Phase 57/95 specification of the chosen conductor only says
that away from `|Norm d|` the conductor is coprime to `𝔓`. That
specification is preserved when the witness `d` is multiplied by an
arbitrary prime (see `conductorBound_spec_mul_natCast`), so prime-divisor
control of the *chosen* `d` does not follow from the specification alone.
Accordingly `ExceptionBoundHypFour` is discharged here under the explicit
named residual hypothesis `ConductorPrimeDivisorsBound k`, and the
unconditional inclusions proved are
`E4 ⊆ {2,ℓ} ∪ pf(|Norm conductorM4|)` and
`Ek ⊆ {2,ℓ} ∪ pf(k) ∪ pf(|Norm conductorMk|)`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-- Generation as a subalgebra from generation as an intermediate field,
for an integral generator. -/
theorem algebra_adjoin_eq_top_of_adjoin_eq_top {F E : Type*} [Field F] [Field E]
    [NumberField F] [NumberField E] [Algebra F E] {x : 𝓞 E}
    (h : IntermediateField.adjoin F {((x : E))} = ⊤) :
    Algebra.adjoin F {algebraMap (𝓞 E) E x} = ⊤ := by
  have halg : IsAlgebraic F ((x : E)) := by
    have hxint : IsIntegral ℤ ((x : E)) := x.2
    have hxF : IsIntegral F ((x : E)) := hxint.tower_top
    exact hxF.isAlgebraic
  have hh := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (S := {((x : E))})
    (fun z hz => by rw [Set.mem_singleton_iff] at hz; rw [hz]; exact halg)
  rw [h] at hh
  show Algebra.adjoin F {((x : E))} = ⊤
  rw [← hh]
  rfl

/-- **Core ramification lemma.** Let `E/F` be a number-field extension,
`x ∈ 𝓞E` generating `E` over `F` with `x^N = c` (`c ∈ 𝓞F` an integer
cast), `2 ≤ N`. If `P` is a prime of `𝓞E` over the rational prime `p`
with `p ∤ N`, `p ∤ c.natAbs`, and `P` unramified over `ℤ` in the lower
step (`(P.under 𝓞F).ramificationIdx ℤ = 1`), then `P` is unramified over
`ℤ` in `E` (`P.ramificationIdx ℤ = 1`). -/
theorem ramificationIdx_eq_one_of_pow_eq {F E : Type*} [Field F] [Field E]
    [NumberField F] [NumberField E] [Algebra F E]
    {x : 𝓞 E} {N : ℕ} (hN : N ≠ 0) (hN2 : 2 ≤ N) {c : ℤ}
    (hxpow : x ^ N = algebraMap (𝓞 F) (𝓞 E) ((c : 𝓞 F)))
    (hgen : Algebra.adjoin F {algebraMap (𝓞 E) E x} = ⊤)
    {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) (hpc : ¬ p ∣ c.natAbs)
    (P : Ideal (𝓞 E)) [P.IsPrime] (hP : P.LiesOver (Ideal.span {(p : ℤ)}))
    (hlower : (P.under (𝓞 F)).ramificationIdx ℤ = 1) :
    P.ramificationIdx ℤ = 1 := by
  classical
  have := hP
  have hmem_p : ((p : ℕ) : 𝓞 E) ∈ P :=
    (mem_liesOver_span_iff E hp (inferInstance : P.IsPrime)).mp hP
  have hPne : P ≠ ⊥ := by
    intro hb
    rw [hb] at hmem_p
    exact (Nat.cast_ne_zero.mpr hp.pos.ne') (Ideal.mem_bot.mp hmem_p)
  have : NeZero P := ⟨hPne⟩
  have htower : P.ramificationIdx ℤ =
      (P.under (𝓞 F)).ramificationIdx ℤ * P.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_tower (P.under (𝓞 F)) P
  rw [hlower, one_mul] at htower
  rw [htower]
  -- It suffices to show the upper ramification index is `1`.
  have hpos : 0 < P.ramificationIdx (𝓞 F) := P.ramificationIdx_pos _
  by_contra hne1
  have hge : 2 ≤ P.ramificationIdx (𝓞 F) := by omega
  have hnotunr : ¬ Algebra.IsUnramifiedAt (𝓞 F) P := by
    intro hunr
    have := hunr
    have h1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt (p := P) (R := 𝓞 F)
    omega
  -- Hence `P` divides the different ideal, so `f'(x) ∈ 𝔭`.
  let : Algebra (FractionRing (𝓞 F)) (FractionRing (𝓞 E)) :=
    FractionRing.liftAlgebra _ _
  have : Algebra.IsSeparable (FractionRing (𝓞 F)) (FractionRing (𝓞 E)) :=
    Algebra.IsSeparable.of_equiv_equiv
      (FractionRing.algEquiv (𝓞 F) F).symm.toRingEquiv
      (FractionRing.algEquiv (𝓞 E) E).symm.toRingEquiv (by
        ext _
        exact IsFractionRing.algEquiv_commutes (FractionRing.algEquiv (𝓞 F) F).symm
          (FractionRing.algEquiv (𝓞 E) E).symm _)
  have hdvd : P ∣ differentIdeal (𝓞 F) (𝓞 E) := dvd_differentIdeal_iff.mpr hnotunr
  have hmemdiff : aeval x (derivative (minpoly (𝓞 F) x)) ∈ differentIdeal (𝓞 F) (𝓞 E) :=
    aeval_derivative_mem_differentIdeal (𝓞 F) F E x hgen
  have hmemQ : aeval x (derivative (minpoly (𝓞 F) x)) ∈ P :=
    Ideal.dvd_iff_le.mp hdvd hmemdiff
  -- The minimal polynomial divides `X^N − c` over `𝓞F`.
  have hxO : IsIntegral (𝓞 F) x := Algebra.IsIntegral.isIntegral x
  have haevalg : aeval x (X ^ N - C ((c : 𝓞 F)) : (𝓞 F)[X]) = 0 := by
    simp only [map_sub, aeval_X_pow, aeval_C]
    rw [hxpow, sub_self]
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd hxO haevalg
  -- Evaluate the derivative identity at `x`.
  have hderiv : ((N : 𝓞 E)) * x ^ (N - 1) ∈ P := by
    have h1 : aeval x (derivative (X ^ N - C ((c : 𝓞 F)) : (𝓞 F)[X])) =
        aeval x (derivative (minpoly (𝓞 F) x)) * aeval x h := by
      rw [hh, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul,
        add_zero]
    have h2 : aeval x (derivative (X ^ N - C ((c : 𝓞 F)) : (𝓞 F)[X])) =
        ((N : 𝓞 E)) * x ^ (N - 1) := by
      rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul,
        aeval_C, aeval_X_pow]
      simp
    rw [← h2, h1]
    exact Ideal.mul_mem_right _ _ hmemQ
  -- Primality: `N ∈ 𝔭` or `x^(N-1) ∈ 𝔭`.
  rcases (inferInstance : P.IsPrime).mem_or_mem hderiv with hNP | hxP
  · have hNℤ : (((N : ℤ)) : 𝓞 E) ∈ P := by
      have hcast : ((N : 𝓞 E)) = (((N : ℤ)) : 𝓞 E) := by norm_cast
      rw [hcast] at hNP
      exact hNP
    exact intCast_not_mem_of_not_dvd (by simpa using hpN) hP hNℤ
  · have hxmem : x ∈ P :=
      ((inferInstance : P.IsPrime).pow_mem_iff_mem (N - 1) (by omega)).mp hxP
    have hxNmem : x ^ N ∈ P := by
      have hdecomp : x ^ N = x ^ (N - 1) * x := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ N from Nat.pos_of_ne_zero hN)]
        rw [pow_succ]
      rw [hdecomp]
      exact Ideal.mul_mem_left _ _ hxmem
    rw [hxpow] at hxNmem
    have hcmem : ((c : ℤ) : 𝓞 E) ∈ P := by
      have hcast : algebraMap (𝓞 F) (𝓞 E) ((c : 𝓞 F)) = ((c : ℤ) : 𝓞 E) := by
        simp
      rwa [hcast] at hxNmem
    exact intCast_not_mem_of_not_dvd hpc hP hcmem

/-- The cyclotomic lower step is unramified at `p ∤ 2·lm`: the prime below
`P` in `Fcyc m n k` has ramification index `1` over `ℤ`. -/
theorem ramificationIdx_under_fcyc_eq_one {m n : ℕ} {k : ℤ} {E : Type*} [Field E]
    [NumberField E] [Algebra (Fcyc m n k) E] [Algebra (𝓞 (Fcyc m n k)) (𝓞 E)]
    (hm : m ≠ 0) (hn : n ≠ 0)
    {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ 2 * Nat.lcm m n)
    (P : Ideal (𝓞 E)) [P.IsPrime] (hP : P.LiesOver (Ideal.span {(p : ℤ)})) :
    (P.under (𝓞 (Fcyc m n k))).ramificationIdx ℤ = 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : (P.under (𝓞 (Fcyc m n k))).LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.liesOver_iff, Ideal.under_under]
    exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 E) (P := P)
      (p := Ideal.span {(p : ℤ)})
  have : NeZero (2 * Nat.lcm m n) := ⟨by
    simp [Nat.lcm_eq_zero_iff, hm, hn]⟩
  have : IsCyclotomicExtension {2 * Nat.lcm m n} ℚ (Fcyc m n k) :=
    isCyclotomicExtension_fcyc hm hn k
  have : NumberField (Fcyc m n k) := numberField_fcyc hm hn k
  exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p (Fcyc m n k)
    (P.under (𝓞 (Fcyc m n k))) hpN

/-- **Discriminant control (`M4`).** A prime `p ∤ 2ℓ` does not divide
`discr (M4 ℓ k)`: every prime above `p` is unramified (cyclotomic lower
step unramified, and the `α`-step unramified by the core lemma with
`α^(2ℓ) = 4`). -/
theorem not_int_dvd_discr_M4 {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (_hk : k ≠ 0)
    {p : ℕ} (hp : p.Prime) (hp2l : ¬ p ∣ 2 * ℓ) :
    ¬ (p : ℤ) ∣ NumberField.discr (M4 ℓ k) := by
  classical
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  have : Fact p.Prime := ⟨hp⟩
  rw [NumberField.not_dvd_discr_iff_isUnramifiedIn (M4 ℓ k) (𝓞 (M4 ℓ k))
      (Nat.prime_iff_prime_int.mp hp),
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro P _ hP
  refine ramificationIdx_eq_one_of_pow_eq (F := Fcyc ℓ 1 k) (E := M4 ℓ k)
    (x := alphaO ℓ 1 k hℓ0) (N := 2 * ℓ) (c := 4) (by omega)
    (by have := hℓ.pos; omega) ?_ ?_ hp hp2l ?_ P hP ?_
  · simpa using alphaO_pow hℓ0 one_ne_zero k
  · exact algebra_adjoin_eq_top_of_adjoin_eq_top (adjoin_alphaFa_eq_top ℓ 1 hℓ0 k)
  · intro hdvd
    have hdvd2 : p ∣ 2 ^ 2 := by simpa using hdvd
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
      (hp.dvd_of_dvd_pow hdvd2)
    exact hp2l (by rw [hp2]; exact dvd_mul_right 2 ℓ)
  · exact ramificationIdx_under_fcyc_eq_one hℓ0 one_ne_zero hp
      (by simpa [Nat.lcm_one_right] using hp2l) P hP

/-- **Discriminant control (`Mk`).** A prime `p ∤ 2ℓ` with `p ∤ |k|` does
not divide `discr (Mk ℓ k)` (core lemma with `β^(2ℓ) = k`). -/
theorem not_int_dvd_discr_Mk {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {p : ℕ} (hp : p.Prime) (hp2l : ¬ p ∣ 2 * ℓ) (hpk : ¬ p ∣ k.natAbs) :
    ¬ (p : ℤ) ∣ NumberField.discr (Mk ℓ k) := by
  classical
  have hℓ0 : ℓ ≠ 0 := hℓ.pos.ne'
  have : Fact p.Prime := ⟨hp⟩
  rw [NumberField.not_dvd_discr_iff_isUnramifiedIn (Mk ℓ k) (𝓞 (Mk ℓ k))
      (Nat.prime_iff_prime_int.mp hp),
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro P _ hP
  refine ramificationIdx_eq_one_of_pow_eq (F := Fcyc 1 ℓ k) (E := Mk ℓ k)
    (x := betaOMk ℓ k hℓ0 hk) (N := 2 * ℓ) (c := k) (by omega)
    (by have := hℓ.pos; omega) ?_ ?_ hp hp2l hpk P hP ?_
  · exact betaOMk_pow hℓ0 hk
  · exact algebra_adjoin_eq_top_of_adjoin_eq_top (adjoin_betaMk_eq_top hℓ0 hk)
  · exact ramificationIdx_under_fcyc_eq_one one_ne_zero hℓ0 hp
      (by simpa [Nat.lcm_one_left] using hp2l) P hP

/-- A prime dividing `2·ℓ` equals `2` or `ℓ`. -/
theorem eq_two_or_eq_of_prime_dvd_two_mul {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (h : p ∣ 2 * ℓ) : p = 2 ∨ p = ℓ := by
  rcases (hp.dvd_mul.mp h) with h2 | hℓ'
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp hℓ')

/-- **(D4) Prime divisors of `discr (M4 ℓ k)` lie in `{2, ℓ}`.** -/
theorem primeFactors_discr_M4_subset {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    (NumberField.discr (M4 ℓ k)).natAbs.primeFactors ⊆ {2, ℓ} := by
  intro p hpMem
  obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hpMem
  by_contra hnot
  have hp2l : ¬ p ∣ 2 * ℓ := by
    intro h
    apply hnot
    rcases eq_two_or_eq_of_prime_dvd_two_mul hpprime hℓ h with rfl | rfl
    · simp
    · simp
  exact not_int_dvd_discr_M4 hℓ hk hpprime hp2l
    (Int.natAbs_dvd_natAbs.mp (by simpa using hpdvd))

/-- **(Dk) Prime divisors of `discr (Mk ℓ k)` lie in
`{2, ℓ} ∪ pf(k)`.** -/
theorem primeFactors_discr_Mk_subset {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    (NumberField.discr (Mk ℓ k)).natAbs.primeFactors ⊆
      {2, ℓ} ∪ k.natAbs.primeFactors := by
  intro p hpMem
  obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hpMem
  by_contra hnot
  have hp2l : ¬ p ∣ 2 * ℓ := by
    intro h
    apply hnot
    rcases eq_two_or_eq_of_prime_dvd_two_mul hpprime hℓ h with rfl | rfl
    · simp
    · simp
  have hpk : ¬ p ∣ k.natAbs := by
    intro h
    apply hnot
    exact Finset.mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨hpprime, h, Int.natAbs_ne_zero.mpr hk⟩)
  exact not_int_dvd_discr_Mk hℓ hk hpprime hp2l hpk
    (Int.natAbs_dvd_natAbs.mp (by simpa using hpdvd))

/-- Cardinality of the pair finset bound. -/
theorem card_pair_le_two (ℓ : ℕ) : ({2, ℓ} : Finset ℕ).card ≤ 2 := by
  calc ({2, ℓ} : Finset ℕ).card ≤ ({ℓ} : Finset ℕ).card + 1 :=
        Finset.card_insert_le _ _
    _ = 2 := by simp

/-- At most two prime divisors of `discr (M4 ℓ k)`. -/
theorem card_primeFactors_discr_M4_le {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    (NumberField.discr (M4 ℓ k)).natAbs.primeFactors.card ≤ 2 :=
  le_trans (Finset.card_le_card (primeFactors_discr_M4_subset hℓ hk))
    (card_pair_le_two ℓ)

/-- Prime divisors of `discr (Mk ℓ k)`: at most `2 + ω(k)`. -/
theorem card_primeFactors_discr_Mk_le {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    (NumberField.discr (Mk ℓ k)).natAbs.primeFactors.card ≤
      2 + k.natAbs.primeFactors.card := by
  calc (NumberField.discr (Mk ℓ k)).natAbs.primeFactors.card
      ≤ ({2, ℓ} ∪ k.natAbs.primeFactors).card :=
        Finset.card_le_card (primeFactors_discr_Mk_subset hℓ hk)
    _ ≤ ({2, ℓ} : Finset ℕ).card + k.natAbs.primeFactors.card :=
        Finset.card_union_le _ _
    _ ≤ 2 + k.natAbs.primeFactors.card :=
        Nat.add_le_add_right (card_pair_le_two ℓ) _

/-- **Unconditional decomposition (`E4`).** The exception integer's prime
divisors are `{2,ℓ}`, the conductor-norm primes, or the discriminant
primes (the last controlled by (D4)). -/
theorem E4_subset {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    E4 ℓ k ⊆ {2, ℓ} ∪ (Algebra.norm ℤ (conductorM4 ℓ k)).natAbs.primeFactors := by
  intro p hpE
  rw [E4, Nat.mem_primeFactors] at hpE
  obtain ⟨hpprime, hpdvd, -⟩ := hpE
  rcases (hpprime.dvd_mul.mp hpdvd) with h | h
  · rcases (hpprime.dvd_mul.mp h) with h2l | hN
    · rcases eq_two_or_eq_of_prime_dvd_two_mul hpprime hℓ h2l with rfl | rfl
      · simp
      · simp
    · exact Finset.mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨hpprime, hN,
          Int.natAbs_ne_zero.mpr
            (Algebra.norm_ne_zero_iff.mpr (conductorM4_spec hℓ.pos.ne' k).1)⟩)
  · have hmem : p ∈ (NumberField.discr (M4 ℓ k)).natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpprime, h,
        Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero _)⟩
    have hsub := primeFactors_discr_M4_subset hℓ hk hmem
    exact Finset.mem_union_left _ hsub

/-- **Unconditional decomposition (`Ek`).** Prime divisors of the `Mk`
exception integer are `{2,ℓ}`, `pf(k)`, the conductor-norm primes, or
the discriminant primes (the last controlled by (Dk)). -/
theorem Ek_subset {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    Ek ℓ k ⊆ ({2, ℓ} ∪ k.natAbs.primeFactors) ∪
      (Algebra.norm ℤ (conductorMk ℓ k)).natAbs.primeFactors := by
  intro p hpE
  rw [Ek, Nat.mem_primeFactors] at hpE
  obtain ⟨hpprime, hpdvd, -⟩ := hpE
  rcases (hpprime.dvd_mul.mp hpdvd) with h | hk2
  · rcases (hpprime.dvd_mul.mp h) with h | hdiscr
    · rcases (hpprime.dvd_mul.mp h) with h2l | hN
      · rcases eq_two_or_eq_of_prime_dvd_two_mul hpprime hℓ h2l with rfl | rfl
        · simp
        · simp
      · exact Finset.mem_union_right _
          (Nat.mem_primeFactors.mpr ⟨hpprime, hN,
            Int.natAbs_ne_zero.mpr
              (Algebra.norm_ne_zero_iff.mpr (conductorMk_spec hℓ.pos.ne' hk).1)⟩)
    · have hmem : p ∈ (NumberField.discr (Mk ℓ k)).natAbs.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpprime, hdiscr,
          Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero _)⟩
      have hsub := primeFactors_discr_Mk_subset hℓ hk hmem
      rcases Finset.mem_union.mp hsub with hleft | hright
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hleft)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hright)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨hpprime, hk2, Int.natAbs_ne_zero.mpr hk⟩))

/-- Unconditional cardinal bound for `E4`: only the conductor-norm
prime factors are uncontrolled. -/
theorem card_E4_le {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    (E4 ℓ k).card ≤ 2 +
      (Algebra.norm ℤ (conductorM4 ℓ k)).natAbs.primeFactors.card := by
  calc (E4 ℓ k).card
      ≤ ({2, ℓ} ∪ (Algebra.norm ℤ (conductorM4 ℓ k)).natAbs.primeFactors).card :=
        Finset.card_le_card (E4_subset hℓ hk)
    _ ≤ ({2, ℓ} : Finset ℕ).card +
          (Algebra.norm ℤ (conductorM4 ℓ k)).natAbs.primeFactors.card :=
        Finset.card_union_le _ _
    _ ≤ 2 + (Algebra.norm ℤ (conductorM4 ℓ k)).natAbs.primeFactors.card :=
        Nat.add_le_add_right (card_pair_le_two ℓ) _

/-- Unconditional cardinal bound for `Ek`: only the conductor-norm
prime factors are uncontrolled (besides `ω(k)`). -/
theorem card_Ek_le {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    (Ek ℓ k).card ≤ 2 + k.natAbs.primeFactors.card +
      (Algebra.norm ℤ (conductorMk ℓ k)).natAbs.primeFactors.card := by
  calc (Ek ℓ k).card
      ≤ (({2, ℓ} ∪ k.natAbs.primeFactors) ∪
          (Algebra.norm ℤ (conductorMk ℓ k)).natAbs.primeFactors).card :=
        Finset.card_le_card (Ek_subset hℓ hk)
    _ ≤ ({2, ℓ} ∪ k.natAbs.primeFactors).card +
          (Algebra.norm ℤ (conductorMk ℓ k)).natAbs.primeFactors.card :=
        Finset.card_union_le _ _
    _ ≤ (2 + k.natAbs.primeFactors.card) +
          (Algebra.norm ℤ (conductorMk ℓ k)).natAbs.primeFactors.card := by
        apply Nat.add_le_add_right
        calc ({2, ℓ} ∪ k.natAbs.primeFactors).card
            ≤ ({2, ℓ} : Finset ℕ).card + k.natAbs.primeFactors.card :=
              Finset.card_union_le _ _
          _ ≤ 2 + k.natAbs.primeFactors.card :=
              Nat.add_le_add_right (card_pair_le_two ℓ) _
    _ = 2 + k.natAbs.primeFactors.card +
          (Algebra.norm ℤ (conductorMk ℓ k)).natAbs.primeFactors.card := by ring

/-- **Named residual (conductor prime divisors).** Every prime divisor
of `|Norm(conductorM4)|` is `2` or `ℓ`, and every prime divisor of
`|Norm(conductorMk)|` is `2`, `ℓ`, or a prime divisor of `k`. This is
*not* implied by the Phase 57/95 conductor specification alone (see
`conductorBound_spec_mul`), so it is kept as an explicit hypothesis. -/
def ConductorPrimeDivisorsBound (k : ℤ) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
    (∀ p : ℕ, p.Prime →
      p ∣ (Algebra.norm ℤ (conductorM4 ℓ k)).natAbs → p = 2 ∨ p = ℓ) ∧
    (∀ p : ℕ, p.Prime →
      p ∣ (Algebra.norm ℤ (conductorMk ℓ k)).natAbs →
        p = 2 ∨ p = ℓ ∨ p ∈ k.natAbs.primeFactors)

/-- Under the conductor residual, `E4 ⊆ {2, ℓ}`. -/
theorem E4_subset_of_conductorBound {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (hcond : ConductorPrimeDivisorsBound k) :
    E4 ℓ k ⊆ {2, ℓ} := by
  intro p hpE
  rcases Finset.mem_union.mp (E4_subset hℓ hk hpE) with hleft | hright
  · exact hleft
  · obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hright
    rcases (hcond ℓ hℓ h3).1 p hpprime hpdvd with rfl | rfl
    · simp
    · simp

/-- Under the conductor residual, `Ek ⊆ {2, ℓ} ∪ pf(k)`. -/
theorem Ek_subset_of_conductorBound {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (hcond : ConductorPrimeDivisorsBound k) :
    Ek ℓ k ⊆ {2, ℓ} ∪ k.natAbs.primeFactors := by
  intro p hpE
  rcases Finset.mem_union.mp (Ek_subset hℓ hk hpE) with hleft | hright
  · exact hleft
  · obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hright
    rcases (hcond ℓ hℓ h3).2 p hpprime hpdvd with h2 | hℓ' | hmem
    · subst h2; simp
    · subst hℓ'; simp
    · exact Finset.mem_union_right _ hmem

/-- Cardinal bound under the conductor residual:
`(E4).card + (Ek).card ≤ 4 + ω(k)`. -/
theorem card_E4_add_card_Ek_le_of_conductorBound {ℓ : ℕ} (hℓ : ℓ.Prime)
    (h3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) (hcond : ConductorPrimeDivisorsBound k) :
    (E4 ℓ k).card + (Ek ℓ k).card ≤ 4 + k.natAbs.primeFactors.card := by
  have h4 : (E4 ℓ k).card ≤ 2 :=
    le_trans (Finset.card_le_card (E4_subset_of_conductorBound hℓ h3 hk hcond))
      (card_pair_le_two ℓ)
  have hk2 : (Ek ℓ k).card ≤ 2 + k.natAbs.primeFactors.card := by
    calc (Ek ℓ k).card
        ≤ ({2, ℓ} ∪ k.natAbs.primeFactors).card :=
          Finset.card_le_card (Ek_subset_of_conductorBound hℓ h3 hk hcond)
      _ ≤ ({2, ℓ} : Finset ℕ).card + k.natAbs.primeFactors.card :=
          Finset.card_union_le _ _
      _ ≤ 2 + k.natAbs.primeFactors.card :=
          Nat.add_le_add_right (card_pair_le_two ℓ) _
  omega

/-- **`ExceptionBoundHypFour` discharge (conditional on the named
conductor residual).** With `C = 4 + ω(k)`, the bound holds since
`1 + log ℓ ≥ 2` for `ℓ ≥ 3`. -/
theorem exceptionBoundHypFour_of_conductorBound {k : ℤ} (hk : k ≠ 0)
    (hcond : ConductorPrimeDivisorsBound k) :
    ExceptionBoundHypFour k := by
  refine ⟨(((4 + k.natAbs.primeFactors.card : ℕ)) : ℝ), by positivity,
    fun ℓ hℓ h3 => ?_⟩
  have hnat := card_E4_add_card_Ek_le_of_conductorBound hℓ h3 hk hcond
  have hlog : (1 : ℝ) ≤ Real.log (ℓ : ℝ) := one_le_log_of_three_le h3
  calc (((E4 ℓ k).card + (Ek ℓ k).card : ℕ) : ℝ)
      ≤ ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) := by exact_mod_cast hnat
    _ ≤ ((4 + k.natAbs.primeFactors.card : ℕ) : ℝ) * (1 + Real.log (ℓ : ℝ)) := by
        apply le_mul_of_one_le_right (by positivity)
        linarith

/-- **Averaged upper bound from the uniform hypothesis alone aside from
the named conductor residual:** `UBAveragedHypFour` follows from
`UniformPrimeIdealUpperHypFour` plus `ConductorPrimeDivisorsBound`. -/
theorem UBAveragedHypFour_of_uniformPrimeIdealUpperHypFour {k : ℤ}
    (hk : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hU : UniformPrimeIdealUpperHypFour k)
    (hcond : ConductorPrimeDivisorsBound k) :
    UBAveragedHypFour k :=
  UBAveragedHypFour_of_uniform hk hk1 hkm1 hU
    (exceptionBoundHypFour_of_conductorBound hk hcond)

/-- **Sharpness of the conductor specification.** The Phase 57
conductor-bound specification (coprimality away from `|Norm d|`) is
preserved when the witness is multiplied by an arbitrary natural cast:
`¬ p ∣ |Norm(q·d)| → ¬ p ∣ |Norm d|`. Hence prime-divisor control of a
witness cannot be derived from that specification alone — any prime
`q` can be scaled into the witness. This is why
`ConductorPrimeDivisorsBound` remains a named residual for the
`Classical.choose`-selected conductors of Phase 95. -/
theorem conductorBound_spec_mul {F E : Type*} [Field F] [Field E]
    [NumberField F] [NumberField E] [Algebra F E] {x : 𝓞 E} {d : 𝓞 F}
    (hd : ∀ {p : ℕ} (_hp : p.Prime) {P : Ideal (𝓞 F)} [P.IsPrime]
      (_hP : P.LiesOver (Ideal.span {(p : ℤ)})),
      ¬ p ∣ (Algebra.norm ℤ d).natAbs →
      (conductor (𝓞 F) x).comap (algebraMap (𝓞 F) (𝓞 E)) ⊔ P = ⊤)
    (q : ℕ) :
    ∀ {p : ℕ} (_hp : p.Prime) {P : Ideal (𝓞 F)} [P.IsPrime]
      (_hP : P.LiesOver (Ideal.span {(p : ℤ)})),
      ¬ p ∣ (Algebra.norm ℤ ((q : 𝓞 F) * d)).natAbs →
      (conductor (𝓞 F) x).comap (algebraMap (𝓞 F) (𝓞 E)) ⊔ P = ⊤ := by
  intro p hp P _ hP hpnorm
  refine hd hp hP (fun hpdvd => hpnorm ?_)
  have hmul : Algebra.norm ℤ ((q : 𝓞 F) * d) =
      Algebra.norm ℤ ((q : 𝓞 F)) * Algebra.norm ℤ d :=
    map_mul (Algebra.norm ℤ) _ _
  rw [hmul, Int.natAbs_mul]
  exact dvd_mul_of_dvd_right hpdvd _

end ProofGen.Erdos479

