module

public import ProofGen.Erdos479.Phase225ThreeExact
public import ProofGen.Erdos479.Phase224HeckeUniform
public import ProofGen.Erdos479.Phase53LocalFactor
public import ProofGen.Erdos479.Phase219LogPrincipal
public import ProofGen.Erdos479.Phase200PsiRateWired
public import ProofGen.Erdos479.Phase221DedekindRate
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# Erdős Problem 479: Phase 226 — Dedekind zeta factorization for `ℚ(ω)` and the `ℓ = 3` Hecke rate

## Factorization (Tier A, proved for `1 < Re s`)

For `K₃ = CyclotomicField 3 ℚ = ℚ(ω)` and the explicit quadratic Dirichlet
character `chi3Dir226` mod `3` constructed in §1,

`NumberField.dedekindZeta K₃ s = riemannZeta s * DirichletCharacter.LFunction chi3Dir226 s`
(`dedekindZeta_three_factorization226`, §4), for `1 < s.re`.

Route, all in tree/Mathlib:
* Phase 53 `localFactor_eq`: the rational local factor at `p` is
  `∏_{𝔭∣p} (1 - N𝔭^{-s})⁻¹` (`Phase53LocalFactor.lean:524`).
* §2 classification in `K₃`: for prime `p ≠ 3`, every `𝔭 ∣ p` has
  `ramificationIdx = 1` and `inertiaDeg = orderOf (p : ZMod 3)`
  (Mathlib `IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd` /
  `ramificationIdx_eq_of_not_dvd`,
  `Mathlib/NumberTheory/NumberField/Cyclotomic/Ideal.lean:293,309`),
  and `#primes over p` is `2` if `p ≡ 1 (mod 3)`, `1` if `p ≡ 2 (mod 3)`
  (Galois `efg` formula); for `p = 3` there is one prime of inertia
  degree `1` (`ncard_primesOver_of_prime`, ibid.:252).
* §3 local factor identity per rational prime, by cases on `p % 3`:
  split `(1-p^{-s})^{-2}`, inert `(1-p^{-2s})^{-1} = (1-p^{-s})^{-1}(1+p^{-s})^{-1}`,
  ramified at `3`: `(1-3^{-s})^{-1}`.
* §4 assembly with Mathlib's Euler products
  `riemannZeta_eulerProduct_hasProd` and
  `DirichletCharacter.LSeries_eulerProduct_hasProd`
  (`Mathlib/NumberTheory/EulerProduct/DirichletLSeries.lean:91,114`)
  and `DirichletCharacter.LFunction_eq_LSeries` (Re `s > 1`).

The restriction `1 < Re s` is essential: Mathlib's `dedekindZeta` is the
`LSeries` of ideal counts (`Mathlib/NumberTheory/NumberField/DedekindZeta.lean:50`),
zero outside its summability range, while `riemannZeta`/`LFunction` are the
analytic continuations. No all-of-`ℂ` equality is claimed (and for the
`LSeries` definition it would be false).

## What the factorization does and does not give for the Hecke rate

The factorization is the character decomposition of `ζ_{K₃}` under
`Gal(K₃/ℚ) ≅ C₂`: trivial character (`ζ`) times quadratic `χ₃` over `ℚ`.
It controls split/inert statistics (§5: the Dedekind `ψ_{K₃}` rate from the
Riemann `ψ` rate plus the `χ₃`-twisted rate, modulo the explicit fiber
identity `SplitPsiIdentity226`), and hence the split-prime weighted count
`thetaSplitK K₃`.

It does **not** by itself prove `HeckeThreeRate225` (Phase 225): the cubic
character over `K₃` in `KummerReciprocity223` is a ray-class character over
`ℚ(ω)`, not `χ₃` over `ℚ`. Concretely at `p = 7` (split, `χ₃(7) = 1`), the
cubic value for `a = 4` is `≠ 1` (`7` is not a cubic residue mod `7`;
`powResidueValC220_three_four_eq_one226` in §6), so `χ₃` cannot separate
the values `ω, ω²` in the cubic sum `S₁`. A rate for `HeckeThreeRate225`
needs a prime-ideal rate for that cubic Hecke character over `K₃`
(`CubicHeckePsiRate226`, §6, OPEN), not only `DirichletL3Rate226`.

## Rate inputs (§5, §7)

* `DirichletL3Rate226`: the `χ₃`-twisted `ψ` rate
  `‖∑_{n≤X} χ₃(n)Λ(n)‖ ≤ C·X/(log X)²`. OPEN. Mathlib provides for
  `DirichletCharacter.LFunction`: continuation/differentiability for
  nontrivial `χ` (`Mathlib/NumberTheory/LSeries/DirichletContinuation.lean:97`),
  agreement with `LSeries` for `Re s > 1` (`:74`), and nonvanishing on
  `Re s ≥ 1` (`LFunction_ne_zero_of_one_le_re`,
  `Mathlib/NumberTheory/LSeries/Nonvanishing.lean`) — all instantiated for
  `chi3Dir226` in §1. No Perron/`ψ`-rate for a Dirichlet `L` function is in
  Mathlib or the tree; the tree's Perron machinery (Phases 178–200) is for
  `riemannZeta` only.
* `psiRate173` (Riemann): OPEN. Phase 219 proves `SharpWidth173 c₂`
  unconditionally for `ζ` (`exists_sharpWidth173_unconditional226` restates
  it), but `psiRate_of_named200` (`Phase200PsiRateWired.lean:667`) still
  needs `VerticalLogDerivBound199` (`Phase199PsiRateAssembly.lean:122`:
  a `c/log²` zero-free region — which *does* follow from the sharp width,
  proved in §7 — plus the vertical integral bound, which does not),
  `SmallStripZeroFree200`, and `HorizontalEdgeBound200`. Hence no
  `ψ(X) - X = O(X·exp(-c√log X))` (which would imply `psiRate173`) is
  obtained from `SharpWidth173` by the tree's Perron machinery either:
  the vertical/horizontal log-derivative bounds are the same blockers.

Tier summary: **A** = §1–§4 factorization (classification, local factors,
global identity on `Re s > 1`), §5 conditional ψ-rate reduction from the
named inputs, §7 sharp-width restatement and its `c/log²` consequence;
**B** = named open inputs `DirichletL3Rate226`, `SplitPsiIdentity226`,
`CubicHeckePsiRate226`, and (via `psiRate_of_named200`)
`VerticalLogDerivBound199`/`SmallStripZeroFree200`/`HorizontalEdgeBound200`;
**C** = Mathlib API audit in §1/§5. Erdős 479 remains open.
-/

set_option linter.style.haveILetI false
set_option linter.style.openClassical false

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter
open scoped NumberField Topology

/-! ## 1. The quadratic character mod 3 and its Mathlib `L`-function facts -/

/-- Every element of `ZMod 3` is `0`, `1` or `2` (Phase 226). -/
theorem zmod3_cases226 (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  revert a
  decide

/-- **The quadratic Dirichlet character mod 3 (Phase 226):**
`χ₃(0) = 0`, `χ₃(1) = 1`, `χ₃(2) = -1` as a `MulChar (ZMod 3) ℂ`. -/
noncomputable def chi3Dir226 : DirichletCharacter ℂ 3 where
  toFun x := if x = 0 then 0 else if x = 1 then 1 else -1
  map_one' := by norm_num
  map_mul' x y := by
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    have h22 : (2 : ZMod 3) * 2 = 1 := by decide
    rcases zmod3_cases226 x with rfl | rfl | rfl <;>
      rcases zmod3_cases226 y with rfl | rfl | rfl <;> simp [h20, h21, h22]
  map_nonunit' := by
    intro a ha
    rcases zmod3_cases226 a with rfl | rfl | rfl
    · norm_num
    · exact absurd isUnit_one ha
    · exfalso
      apply ha
      exact ⟨⟨2, 2, by decide, by decide⟩, rfl⟩

/-- Values of `chi3Dir226` on `ZMod 3` (Phase 226, definitional). -/
theorem chi3Dir226_apply (a : ZMod 3) :
    chi3Dir226 a = if a = 0 then 0 else if a = 1 then 1 else -1 :=
  rfl

/-- `χ₃(1) = 1` (Phase 226). -/
theorem chi3Dir226_one : chi3Dir226 (1 : ZMod 3) = 1 := by
  rw [chi3Dir226_apply]
  norm_num

/-- `χ₃(2) = -1` (Phase 226). -/
theorem chi3Dir226_two : chi3Dir226 (2 : ZMod 3) = -1 := by
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  rw [chi3Dir226_apply]
  simp [h20, h21]

/-- `χ₃(0) = 0` (Phase 226). -/
theorem chi3Dir226_zero : chi3Dir226 (0 : ZMod 3) = 0 := by
  rw [chi3Dir226_apply]
  norm_num

/-- `chi3Dir226` is nontrivial (Phase 226): it takes the value `-1` at `2`,
whereas the trivial character takes value `1` at the unit `2`. -/
theorem chi3Dir226_ne_one : chi3Dir226 ≠ 1 := by
  intro h
  have h2 : chi3Dir226 (2 : ZMod 3) = (1 : DirichletCharacter ℂ 3) (2 : ZMod 3) := by
    congr 1
  have hunit : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
  rw [chi3Dir226_two, MulChar.one_apply hunit] at h2
  norm_num at h2

/-- **Values of `χ₃` on naturals (Phase 226, proved):**
`χ₃(n) = 1` if `n % 3 = 1`, `-1` if `n % 3 = 2`, and `0` if `n % 3 = 0`. -/
theorem chi3Dir226_natCast (n : ℕ) :
    chi3Dir226 (n : ZMod 3) =
      if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0 := by
  have hcast : (n : ZMod 3) = ((n % 3 : ℕ) : ZMod 3) :=
    (ZMod.natCast_mod n 3).symm
  have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  rw [hcast]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> rw [h]
  · norm_num [chi3Dir226_zero]
  · norm_num [chi3Dir226_one]
  · norm_num [chi3Dir226_two]

/-- `χ₃(p) = 1` for `p % 3 = 1` (Phase 226). -/
theorem chi3Dir226_prime_of_mod_one {p : ℕ} (h : p % 3 = 1) :
    chi3Dir226 (p : ZMod 3) = 1 := by
  simp [chi3Dir226_natCast, h]

/-- `χ₃(p) = -1` for `p % 3 = 2` (Phase 226). -/
theorem chi3Dir226_prime_of_mod_two {p : ℕ} (h : p % 3 = 2) :
    chi3Dir226 (p : ZMod 3) = -1 := by
  rw [chi3Dir226_natCast]
  simp [h]

/-- `χ₃(3) = 0` (Phase 226). -/
theorem chi3Dir226_three : chi3Dir226 ((3 : ℕ) : ZMod 3) = 0 := by
  rw [chi3Dir226_natCast]
  norm_num

/-- **Mathlib nonvanishing for `L(s, χ₃)` on `Re s ≥ 1` (Phase 226,
instantiation):** `DirichletCharacter.LFunction_ne_zero_of_one_le_re`
(`Mathlib/NumberTheory/LSeries/Nonvanishing.lean`) at the nontrivial
`chi3Dir226`. This is qualitative nonvanishing only — no quantitative
strip or Perron rate is provided by Mathlib (see §5). -/
theorem chi3Dir226_LFunction_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunction chi3Dir226 s ≠ 0 :=
  DirichletCharacter.LFunction_ne_zero_of_one_le_re chi3Dir226
    (Or.inl chi3Dir226_ne_one) hs

/-- **Mathlib differentiability for `L(s, χ₃)` (Phase 226, instantiation):**
`χ₃` nontrivial, so its `L`-function is differentiable everywhere
(`DirichletCharacter.differentiable_LFunction`). -/
theorem chi3Dir226_differentiable_LFunction :
    Differentiable ℂ (DirichletCharacter.LFunction chi3Dir226) :=
  DirichletCharacter.differentiable_LFunction chi3Dir226_ne_one

/-- **Mathlib `L`-series agreement for `L(s, χ₃)` (Phase 226,
instantiation):** for `1 < Re s`, `LFunction χ₃ s = LSeries χ₃ s`. -/
theorem chi3Dir226_LFunction_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction chi3Dir226 s =
      LSeries (fun n : ℕ => chi3Dir226 (n : ZMod 3)) s :=
  DirichletCharacter.LFunction_eq_LSeries chi3Dir226 hs

/-! ## 2. Splitting classification in `K₃ = ℚ(ω)` -/

/-- `K₃` has degree `2` over `ℚ` (Phase 226, from Phase 224). -/
theorem finrank_three226 :
    Module.finrank ℚ (CyclotomicField 3 ℚ) = 2 := by
  have h := finrank_cyclotomic_prime224 (ℓ := 3) (by norm_num)
  norm_num at h ⊢
  exact h

/-- `K₃` is Galois over `ℚ` (Phase 226, from Phase 224). -/
theorem isGalois_three226 : IsGalois ℚ (CyclotomicField 3 ℚ) :=
  isGalois_cyclotomic224 (by norm_num)

/-- `orderOf (p : ZMod 3) = 1` when `p % 3 = 1` (Phase 226). -/
theorem orderOf_zmod3_of_mod_one {p : ℕ} (h : p % 3 = 1) :
    orderOf (p : ZMod 3) = 1 := by
  have hcast : (p : ZMod 3) = 1 := by
    rw [← ZMod.natCast_mod p 3, h]
    norm_num
  rw [hcast, orderOf_one]

/-- `orderOf (p : ZMod 3) = 2` when `p % 3 = 2` (Phase 226). -/
theorem orderOf_zmod3_of_mod_two {p : ℕ} (h : p % 3 = 2) :
    orderOf (p : ZMod 3) = 2 := by
  have hcast : (p : ZMod 3) = 2 := by
    rw [← ZMod.natCast_mod p 3, h]
    norm_num
  rw [hcast]
  have h2 : (2 : ZMod 3) ^ 2 = 1 := by decide
  have hdvd : orderOf (2 : ZMod 3) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr h2
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
  · exfalso
    have h1' : (2 : ZMod 3) ^ 1 = 1 := orderOf_eq_one_iff.mp h1
    rw [pow_one] at h1'
    have hne : (2 : ZMod 3) ≠ 1 := by decide
    exact hne h1'
  · exact h2'

/-- For a prime `p ≠ 3`, `p % 3 ∈ {1, 2}` (Phase 226). -/
theorem prime_mod_three_eq_one_or_two226 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  have hndvd : ¬ (3 : ℕ) ∣ p := by
    intro hdvd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdvd
    exact hp3 this.symm
  have hne0 : p % 3 ≠ 0 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hndvd
    exact hndvd
  omega

/-- **Inertia degree in `K₃`, unramified case (Phase 226):** for prime
`p ≠ 3` and `𝔭` above `p`, `inertiaDeg 𝔭 = orderOf (p : ZMod 3)`, i.e.
`1` if `p ≡ 1 (mod 3)` and `2` if `p ≡ 2 (mod 3)`. From Mathlib
`IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd`. -/
theorem inertiaDeg_three226_of_mod_one {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hmod : p % 3 = 1) (P : Ideal (𝓞 (CyclotomicField 3 ℚ)))
    [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    P.inertiaDeg ℤ = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  have hm : ¬ p ∣ 3 := by
    intro hdvd
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)
  rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p
    (CyclotomicField 3 ℚ) P hm, orderOf_zmod3_of_mod_one hmod]

/-- **Inertia degree in `K₃`, inert case (Phase 226):** for prime
`p ≡ 2 (mod 3)` and `𝔭` above `p`, `inertiaDeg 𝔭 = 2`. -/
theorem inertiaDeg_three226_of_mod_two {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hmod : p % 3 = 2) (P : Ideal (𝓞 (CyclotomicField 3 ℚ)))
    [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    P.inertiaDeg ℤ = 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  have hm : ¬ p ∣ 3 := by
    intro hdvd
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)
  rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p
    (CyclotomicField 3 ℚ) P hm, orderOf_zmod3_of_mod_two hmod]

/-- **Inertia degree above `3` in `K₃` (Phase 226):** the unique prime
above `3` has inertia degree `1`. From Mathlib
`IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime` at `p = 3`. -/
theorem inertiaDeg_three226_at_three (P : Ideal (𝓞 (CyclotomicField 3 ℚ)))
    [P.IsPrime] [P.LiesOver (Ideal.span {((3 : ℕ) : ℤ)})] :
    P.inertiaDeg ℤ = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  exact IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime 3
    (CyclotomicField 3 ℚ) P

/-- **Inertia degree in the `In` form, split case (Phase 226):**
`(span {p}).inertiaDegIn (𝓞 K₃) = 1` for `p ≡ 1 (mod 3)`, `p ≠ 3` prime. -/
theorem inertiaDegIn_three226_of_mod_one {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hmod : p % 3 = 1) :
    (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 (CyclotomicField 3 ℚ)) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  have hm : ¬ p ∣ 3 := by
    intro hdvd
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)
  rw [IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p
    (CyclotomicField 3 ℚ) hm, orderOf_zmod3_of_mod_one hmod]

/-- **Inertia degree in the `In` form, inert case (Phase 226).** -/
theorem inertiaDegIn_three226_of_mod_two {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hmod : p % 3 = 2) :
    (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 (CyclotomicField 3 ℚ)) = 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  have hm : ¬ p ∣ 3 := by
    intro hdvd
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)
  rw [IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p
    (CyclotomicField 3 ℚ) hm, orderOf_zmod3_of_mod_two hmod]

/-- **Ramification in `K₃`, unramified primes (Phase 226):**
`(span {p}).ramificationIdxIn (𝓞 K₃) = 1` for prime `p ≠ 3`. -/
theorem ramificationIdxIn_three226 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 (CyclotomicField 3 ℚ)) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  have hm : ¬ p ∣ 3 := by
    intro hdvd
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)
  exact IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p
    (CyclotomicField 3 ℚ) hm

/-- **Galois `efg` count in `K₃` (Phase 226):** for prime `p ≠ 3`,
`#(primes over p) * inertiaDegIn = 2`. From
`Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn` and
`Nat.card Gal(K₃/ℚ) = finrank = 2`. -/
theorem ncard_primesOver_three226_mul {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hmod : p % 3 = 1) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (CyclotomicField 3 ℚ))).ncard = 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsGalois ℚ (CyclotomicField 3 ℚ) := isGalois_three226
  haveI : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have hmain := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (Ideal.span {(p : ℤ)}) (𝓞 (CyclotomicField 3 ℚ)) Gal((CyclotomicField 3 ℚ)/ℚ)
  rw [ramificationIdxIn_three226 hp hp3, inertiaDegIn_three226_of_mod_one hp hp3 hmod,
    IsGalois.card_aut_eq_finrank ℚ (CyclotomicField 3 ℚ), finrank_three226] at hmain
  omega

/-- **Number of primes over `p` in `K₃`, inert case (Phase 226):** one
prime over `p ≡ 2 (mod 3)`. -/
theorem ncard_primesOver_three226_of_mod_two {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hmod : p % 3 = 2) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (CyclotomicField 3 ℚ))).ncard = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsGalois ℚ (CyclotomicField 3 ℚ) := isGalois_three226
  haveI : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have hmain := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (Ideal.span {(p : ℤ)}) (𝓞 (CyclotomicField 3 ℚ)) Gal((CyclotomicField 3 ℚ)/ℚ)
  rw [ramificationIdxIn_three226 hp hp3, inertiaDegIn_three226_of_mod_two hp hp3 hmod,
    IsGalois.card_aut_eq_finrank ℚ (CyclotomicField 3 ℚ), finrank_three226] at hmain
  omega

/-- **Number of primes over `3` in `K₃` (Phase 226):** one prime. From
Mathlib `IsCyclotomicExtension.Rat.ncard_primesOver_of_prime` at `p = 3`. -/
theorem ncard_primesOver_three226_at_three :
    ((Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 (CyclotomicField 3 ℚ))).ncard = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  exact IsCyclotomicExtension.Rat.ncard_primesOver_of_prime 3
    (CyclotomicField 3 ℚ)

/-- **Cardinality of the Phase 53 prime finset, split case (Phase 226):**
`#(primesOverFinsetP K₃ p) = 2` for prime `p ≡ 1 (mod 3)`, `p ≠ 3`. -/
theorem card_primesOverFinsetP_three226_of_mod_one {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hmod : p % 3 = 1) :
    (primesOverFinsetP (CyclotomicField 3 ℚ) p hp).card = 2 := by
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hp.pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.pos.ne'])
  have hpb : (Ideal.span {(p : ℤ)}) ≠ ⊥ := by simp [hp.pos.ne']
  have hcoe : ((primesOverFinsetP (CyclotomicField 3 ℚ) p hp : Finset _) : Set _) =
      (Ideal.span {(p : ℤ)}).primesOver (𝓞 (CyclotomicField 3 ℚ)) :=
    IsDedekindDomain.coe_primesOverFinset hpb (𝓞 (CyclotomicField 3 ℚ))
  have hcard : (primesOverFinsetP (CyclotomicField 3 ℚ) p hp).card =
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (CyclotomicField 3 ℚ))).ncard := by
    rw [← Set.ncard_coe_finset, hcoe]
  rw [hcard]
  exact ncard_primesOver_three226_mul hp hp3 hmod

/-- **Cardinality of the Phase 53 prime finset, inert case (Phase 226).** -/
theorem card_primesOverFinsetP_three226_of_mod_two {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hmod : p % 3 = 2) :
    (primesOverFinsetP (CyclotomicField 3 ℚ) p hp).card = 1 := by
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hp.pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.pos.ne'])
  have hpb : (Ideal.span {(p : ℤ)}) ≠ ⊥ := by simp [hp.pos.ne']
  have hcoe : ((primesOverFinsetP (CyclotomicField 3 ℚ) p hp : Finset _) : Set _) =
      (Ideal.span {(p : ℤ)}).primesOver (𝓞 (CyclotomicField 3 ℚ)) :=
    IsDedekindDomain.coe_primesOverFinset hpb (𝓞 (CyclotomicField 3 ℚ))
  have hcard : (primesOverFinsetP (CyclotomicField 3 ℚ) p hp).card =
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (CyclotomicField 3 ℚ))).ncard := by
    rw [← Set.ncard_coe_finset, hcoe]
  rw [hcard]
  exact ncard_primesOver_three226_of_mod_two hp hp3 hmod

/-- **Cardinality of the Phase 53 prime finset above `3` (Phase 226).** -/
theorem card_primesOverFinsetP_three226_at_three :
    (primesOverFinsetP (CyclotomicField 3 ℚ) 3 (by norm_num)).card = 1 := by
  have hp : (3 : ℕ).Prime := by norm_num
  haveI : (Ideal.span {((3 : ℕ) : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hp.pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp)
  have hpb : (Ideal.span {((3 : ℕ) : ℤ)}) ≠ ⊥ := by simp
  have hcoe : ((primesOverFinsetP (CyclotomicField 3 ℚ) 3 hp : Finset _) : Set _) =
      (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 (CyclotomicField 3 ℚ)) :=
    IsDedekindDomain.coe_primesOverFinset hpb (𝓞 (CyclotomicField 3 ℚ))
  have hcard : (primesOverFinsetP (CyclotomicField 3 ℚ) 3 hp).card =
      ((Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 (CyclotomicField 3 ℚ))).ncard := by
    rw [← Set.ncard_coe_finset, hcoe]
  rw [hcard]
  exact ncard_primesOver_three226_at_three

/-! ## 3. Local factor identity at each rational prime -/

/-- For prime `p` and `1 < Re s`, `‖(p:ℂ)^{-s}‖ < 1` (Phase 226). -/
theorem norm_prime_cpow_neg_lt_one226 {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 1 < s.re) : ‖(p : ℂ) ^ (-s)‖ < 1 := by
  have hcast : ((p : ℂ)) = ((p : ℝ) : ℂ) := by norm_cast
  rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos
    (show (0 : ℝ) < (p : ℝ) by exact_mod_cast hp.pos), Complex.neg_re,
    Real.rpow_neg (Nat.cast_nonneg p)]
  refine inv_lt_one_of_one_lt₀ ?_
  exact Real.one_lt_rpow (by exact_mod_cast hp.one_lt) (by linarith)

/-- **Product over the Phase 53 prime finset, constant-factor form
(Phase 226):** if every local factor over `primesOverFinsetP K₃ p` equals
`c`, the subtype product is `c ^ #(primes over p)`. -/
theorem prod_primesOverFinsetP_three226_pow {p : ℕ} (hp : p.Prime) {s : ℂ} {c : ℂ}
    (h : ∀ 𝔭 ∈ primesOverFinsetP (CyclotomicField 3 ℚ) p hp,
      (1 - ((Ideal.absNorm 𝔭 : ℕ) : ℂ) ^ (-s))⁻¹ = c) :
    (∏ 𝔭 : (primesOverFinsetP (CyclotomicField 3 ℚ) p hp),
        (1 - ((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) ^ (-s))⁻¹) =
      c ^ (primesOverFinsetP (CyclotomicField 3 ℚ) p hp).card := by
  calc (∏ 𝔭 : (primesOverFinsetP (CyclotomicField 3 ℚ) p hp),
          (1 - ((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) ^ (-s))⁻¹)
      = ∏ 𝔭 ∈ (primesOverFinsetP (CyclotomicField 3 ℚ) p hp).attach,
          (1 - ((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) ^ (-s))⁻¹ := by
        rw [Finset.univ_eq_attach]
    _ = ∏ 𝔭 ∈ primesOverFinsetP (CyclotomicField 3 ℚ) p hp,
          (1 - ((Ideal.absNorm 𝔭 : ℕ) : ℂ) ^ (-s))⁻¹ :=
        Finset.prod_attach _ (fun 𝔭 : Ideal (𝓞 (CyclotomicField 3 ℚ)) =>
          (1 - ((Ideal.absNorm 𝔭 : ℕ) : ℂ) ^ (-s))⁻¹)
    _ = ∏ _𝔭 ∈ primesOverFinsetP (CyclotomicField 3 ℚ) p hp, c :=
        Finset.prod_congr rfl h
    _ = c ^ (primesOverFinsetP (CyclotomicField 3 ℚ) p hp).card :=
        Finset.prod_const c

/-- Every prime over `p ≡ 1 (mod 3)` in `K₃` has norm `p` (Phase 226). -/
theorem absNorm_eq_prime_of_mod_one226 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hmod : p % 3 = 1) {𝔭 : Ideal (𝓞 (CyclotomicField 3 ℚ))}
    (hmem : 𝔭 ∈ primesOverFinsetP (CyclotomicField 3 ℚ) p hp) :
    Ideal.absNorm 𝔭 = p := by
  obtain ⟨hprime, hlies⟩ := (mem_primesOverFinsetP_iff _ hp).mp hmem
  haveI : 𝔭.IsPrime := hprime
  haveI : 𝔭.LiesOver (Ideal.span {(p : ℤ)}) := hlies
  rw [absNorm_eq_pow_inertiaDeg_of_mem _ hp hmem,
    inertiaDeg_three226_of_mod_one hp hp3 hmod 𝔭, pow_one]

/-- Every prime over `p ≡ 2 (mod 3)` in `K₃` has norm `p²` (Phase 226). -/
theorem absNorm_eq_prime_sq_of_mod_two226 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hmod : p % 3 = 2) {𝔭 : Ideal (𝓞 (CyclotomicField 3 ℚ))}
    (hmem : 𝔭 ∈ primesOverFinsetP (CyclotomicField 3 ℚ) p hp) :
    Ideal.absNorm 𝔭 = p ^ 2 := by
  obtain ⟨hprime, hlies⟩ := (mem_primesOverFinsetP_iff _ hp).mp hmem
  haveI : 𝔭.IsPrime := hprime
  haveI : 𝔭.LiesOver (Ideal.span {(p : ℤ)}) := hlies
  rw [absNorm_eq_pow_inertiaDeg_of_mem _ hp hmem,
    inertiaDeg_three226_of_mod_two hp hp3 hmod 𝔭]

/-- Every prime over `3` in `K₃` has norm `3` (Phase 226). -/
theorem absNorm_eq_three_of_mem226 {𝔭 : Ideal (𝓞 (CyclotomicField 3 ℚ))}
    (hmem : 𝔭 ∈ primesOverFinsetP (CyclotomicField 3 ℚ) 3 (by norm_num)) :
    Ideal.absNorm 𝔭 = 3 := by
  obtain ⟨hprime, hlies⟩ :=
    (mem_primesOverFinsetP_iff _ (by norm_num : Nat.Prime 3)).mp hmem
  haveI : 𝔭.IsPrime := hprime
  haveI : 𝔭.LiesOver (Ideal.span {((3 : ℕ) : ℤ)}) := hlies
  rw [absNorm_eq_pow_inertiaDeg_of_mem _ (by norm_num : Nat.Prime 3) hmem,
    inertiaDeg_three226_at_three 𝔭, pow_one]

/-- **Local factor at a split prime (Phase 226, proved):** for prime
`p ≡ 1 (mod 3)`, `p ≠ 3`,
`∑'_e a(p^e)(p^e)^{-s} = (1-p^{-s})^{-1} · (1-χ₃(p)p^{-s})^{-1}`
(both factors equal, `χ₃(p) = 1`). -/
theorem localFactor_three_of_mod_one226 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hmod : p % 3 = 1) {s : ℂ} (hs : 1 < s.re) :
    (∑' e : ℕ, idealCount (CyclotomicField 3 ℚ) (p ^ e) *
        (((p ^ e : ℕ) : ℂ)) ^ (-s)) =
      (1 - (p : ℂ) ^ (-s))⁻¹ *
        (1 - chi3Dir226 (p : ZMod 3) * (p : ℂ) ^ (-s))⁻¹ := by
  rw [localFactor_eq _ hp hs]
  have hterm : ∀ 𝔭 ∈ primesOverFinsetP (CyclotomicField 3 ℚ) p hp,
      (1 - ((Ideal.absNorm 𝔭 : ℕ) : ℂ) ^ (-s))⁻¹ = (1 - (p : ℂ) ^ (-s))⁻¹ := by
    intro 𝔭 h𝔭
    rw [absNorm_eq_prime_of_mod_one226 hp hp3 hmod h𝔭]
  rw [prod_primesOverFinsetP_three226_pow hp hterm,
    card_primesOverFinsetP_three226_of_mod_one hp hp3 hmod,
    chi3Dir226_prime_of_mod_one hmod]
  simp [pow_two]

/-- **Local factor at an inert prime (Phase 226, proved):** for prime
`p ≡ 2 (mod 3)`, `p ≠ 3`,
`∑'_e a(p^e)(p^e)^{-s} = (1-p^{-s})^{-1} · (1-χ₃(p)p^{-s})^{-1}`,
using `(1-p^{-2s})^{-1} = (1-p^{-s})^{-1}(1+p^{-s})^{-1}` and `χ₃(p) = -1`. -/
theorem localFactor_three_of_mod_two226 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hmod : p % 3 = 2) {s : ℂ} (hs : 1 < s.re) :
    (∑' e : ℕ, idealCount (CyclotomicField 3 ℚ) (p ^ e) *
        (((p ^ e : ℕ) : ℂ)) ^ (-s)) =
      (1 - (p : ℂ) ^ (-s))⁻¹ *
        (1 - chi3Dir226 (p : ZMod 3) * (p : ℂ) ^ (-s))⁻¹ := by
  rw [localFactor_eq _ hp hs]
  have hterm : ∀ 𝔭 ∈ primesOverFinsetP (CyclotomicField 3 ℚ) p hp,
      (1 - ((Ideal.absNorm 𝔭 : ℕ) : ℂ) ^ (-s))⁻¹ =
        (1 - (((p ^ 2 : ℕ)) : ℂ) ^ (-s))⁻¹ := by
    intro 𝔭 h𝔭
    rw [absNorm_eq_prime_sq_of_mod_two226 hp hp3 hmod h𝔭]
  rw [prod_primesOverFinsetP_three226_pow hp hterm,
    card_primesOverFinsetP_three226_of_mod_two hp hp3 hmod, pow_one,
    chi3Dir226_prime_of_mod_two hmod]
  set z : ℂ := (p : ℂ) ^ (-s) with hzdef
  have hzlt : ‖z‖ < 1 := norm_prime_cpow_neg_lt_one226 hp hs
  have hz1 : (1 : ℂ) - z ≠ 0 := by
    intro h
    have hz1eq : z = 1 := by linear_combination -h
    rw [hz1eq, norm_one] at hzlt
    exact lt_irrefl 1 hzlt
  have hz2 : (1 : ℂ) + z ≠ 0 := by
    intro h
    have hzme1 : z = -1 := by linear_combination h
    rw [hzme1, norm_neg, norm_one] at hzlt
    exact lt_irrefl 1 hzlt
  have hpowcast : (((p ^ 2 : ℕ)) : ℂ) ^ (-s) = z ^ 2 := by
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  rw [hpowcast]
  have hfact : (1 : ℂ) - z ^ 2 = (1 - z) * (1 + z) := by ring
  have hchi : (1 : ℂ) - (-1) * z = 1 + z := by ring
  rw [hfact, mul_inv_rev, hchi, mul_comm]

/-- **Local factor at the ramified prime `3` (Phase 226, proved):**
`∑'_e a(3^e)(3^e)^{-s} = (1-3^{-s})^{-1} · (1-χ₃(3)3^{-s})^{-1}`
(the second factor is `1`, `χ₃(3) = 0`). -/
theorem localFactor_three_at_three226 {s : ℂ} (hs : 1 < s.re) :
    (∑' e : ℕ, idealCount (CyclotomicField 3 ℚ) (3 ^ e) *
        (((3 ^ e : ℕ) : ℂ)) ^ (-s)) =
      (1 - (3 : ℂ) ^ (-s))⁻¹ *
        (1 - chi3Dir226 ((3 : ℕ) : ZMod 3) * (3 : ℂ) ^ (-s))⁻¹ := by
  have hp : Nat.Prime 3 := by norm_num
  rw [localFactor_eq _ hp hs]
  have hterm : ∀ 𝔭 ∈ primesOverFinsetP (CyclotomicField 3 ℚ) 3 hp,
      (1 - ((Ideal.absNorm 𝔭 : ℕ) : ℂ) ^ (-s))⁻¹ = (1 - (3 : ℂ) ^ (-s))⁻¹ := by
    intro 𝔭 h𝔭
    have hN : Ideal.absNorm 𝔭 = 3 := absNorm_eq_three_of_mem226 h𝔭
    rw [hN]
    norm_num
  rw [prod_primesOverFinsetP_three226_pow hp hterm,
    card_primesOverFinsetP_three226_at_three, pow_one, chi3Dir226_three]
  simp

/-- **Unified local factor identity (Phase 226, proved):** for every
rational prime `p` and `1 < Re s`, the `K₃` local factor equals the
Riemann factor times the `χ₃` Dirichlet factor at `p`. -/
theorem localFactor_three_factorization226 {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 1 < s.re) :
    (∑' e : ℕ, idealCount (CyclotomicField 3 ℚ) (p ^ e) *
        (((p ^ e : ℕ) : ℂ)) ^ (-s)) =
      (1 - (p : ℂ) ^ (-s))⁻¹ *
        (1 - chi3Dir226 (p : ZMod 3) * (p : ℂ) ^ (-s))⁻¹ := by
  by_cases hp3 : p = 3
  · subst hp3
    exact localFactor_three_at_three226 hs
  · rcases prime_mod_three_eq_one_or_two226 hp hp3 with h | h
    · exact localFactor_three_of_mod_one226 hp hp3 h hs
    · exact localFactor_three_of_mod_two226 hp hp3 h hs

/-! ## 4. Global factorization for `1 < Re s` -/

/-- **Dedekind zeta factorization for `ℚ(ω)` (Phase 226, proved,
1 < Re s):**
`NumberField.dedekindZeta (CyclotomicField 3 ℚ) s
  = riemannZeta s * DirichletCharacter.LFunction chi3Dir226 s`.
See the module header for the restriction's necessity. -/
theorem dedekindZeta_three_factorization226 {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta (CyclotomicField 3 ℚ) s =
      riemannZeta s * DirichletCharacter.LFunction chi3Dir226 s := by
  have hriem : Multipliable (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-s))⁻¹) :=
    (riemannZeta_eulerProduct_hasProd hs).multipliable
  have hdir : Multipliable
      (fun p : Nat.Primes =>
        (1 - chi3Dir226 ((p : ℕ) : ZMod 3) * (p : ℂ) ^ (-s))⁻¹) :=
    (DirichletCharacter.LSeries_eulerProduct_hasProd chi3Dir226 hs).multipliable
  calc NumberField.dedekindZeta (CyclotomicField 3 ℚ) s
      = ∏' p : Nat.Primes, ∑' e : ℕ,
          idealCount (CyclotomicField 3 ℚ) (((p : ℕ)) ^ e) *
            ((((p : ℕ)) ^ e : ℕ) : ℂ) ^ (-s) :=
        dedekindZeta_eq_eulerProduct _ hs
    _ = ∏' p : Nat.Primes,
          ((1 - (p : ℂ) ^ (-s))⁻¹ *
            (1 - chi3Dir226 ((p : ℕ) : ZMod 3) * (p : ℂ) ^ (-s))⁻¹) :=
        tprod_congr (fun p => localFactor_three_factorization226 p.2 hs)
    _ = (∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹) *
          ∏' p : Nat.Primes,
            (1 - chi3Dir226 ((p : ℕ) : ZMod 3) * (p : ℂ) ^ (-s))⁻¹ :=
        Multipliable.tprod_mul hriem hdir
    _ = riemannZeta s *
          LSeries (fun n : ℕ => chi3Dir226 (n : ZMod 3)) s := by
        rw [riemannZeta_eulerProduct_tprod hs,
          DirichletCharacter.LSeries_eulerProduct_tprod chi3Dir226 hs]
    _ = riemannZeta s * DirichletCharacter.LFunction chi3Dir226 s := by
        rw [chi3Dir226_LFunction_eq_LSeries hs]

/-! ## 5. The `χ₃`-twisted ψ rate and the conditional Dedekind ψ reduction -/

/-- **The `χ₃`-twisted Chebyshev sum (Phase 226):**
`ψ_{χ₃}(X) = ∑_{n≤X} χ₃(n)·Λ(n)` as a complex number (in fact real-valued). -/
noncomputable def psiChi3_226 (X : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X,
    chi3Dir226 (n : ZMod 3) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)

/-- **Dirichlet `χ₃` ψ-rate (Phase 226; OPEN, named):**
`‖ψ_{χ₃}(X)‖ ≤ C·X/(log X)²` eventually. Mathlib gives nonvanishing of
`L(s,χ₃)` on `Re s ≥ 1` and differentiability (§1), but no Perron rate;
the tree's Perron machinery is `riemannZeta`-specific. This is the exact
Dirichlet input the factorization reduction consumes. -/
def DirichletL3Rate226 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ‖psiChi3_226 X‖ ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Fiber identity for `ψ_{K₃}` (Phase 226; OPEN, named):**
`ψ_{K₃}(X) = ψ(X) + Re ψ_{χ₃}(X)`. This is the elementary prime-fiber
identity following from the §2 split/inert/ramified classification
(split fibers contribute `2Ψ_p`, inert fibers `2∑_{even e≤} log p`,
the `3`-fiber `Ψ₃`; cf. Phase 45 `psiK_eq_sum_fiber`): the proof is a
fiber-grouping argument over rational primes that is not formalized
here, so it is named rather than asserted. -/
def SplitPsiIdentity226 : Prop :=
  ∀ X : ℕ, psiK (CyclotomicField 3 ℚ) X =
    psiNat173 X + (psiChi3_226 X).re

/-- **Dedekind ψ-rate for `K₃` (Phase 226):**
`|ψ_{K₃}(X) - X| ≤ C·X/(log X)²` eventually. -/
def DedekindPsiRate226 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    |psiK (CyclotomicField 3 ℚ) X - (X : ℝ)| ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Dedekind ψ-rate from the two rates (Phase 226, proved conditional):**
`psiRate173` + `DirichletL3Rate226` + `SplitPsiIdentity226` imply
`DedekindPsiRate226`, by the triangle inequality. This is the exact
reduction the `ζ_{K₃} = ζ·L(χ₃)` factorization provides at the ψ level:
the trivial character over `K₃` splits into the Riemann term and the
`χ₃` term. -/
theorem dedekindPsiRate_of_rates226 (hR : psiRate173) (hD : DirichletL3Rate226)
    (hId : SplitPsiIdentity226) : DedekindPsiRate226 := by
  obtain ⟨C₁, hC₁, X₁, hR'⟩ := hR
  obtain ⟨C₂, hC₂, X₂, hD'⟩ := hD
  refine ⟨C₁ + C₂, by linarith, max X₁ X₂, fun X hX => ?_⟩
  have hX₁ : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX₂ : X₂ ≤ X := le_trans (le_max_right _ _) hX
  have heq : psiK (CyclotomicField 3 ℚ) X - (X : ℝ) =
      (psiNat173 X - (X : ℝ)) + (psiChi3_226 X).re := by
    rw [hId X]
    ring
  calc |psiK (CyclotomicField 3 ℚ) X - (X : ℝ)|
      = |(psiNat173 X - (X : ℝ)) + (psiChi3_226 X).re| := by rw [heq]
    _ ≤ |psiNat173 X - (X : ℝ)| + |(psiChi3_226 X).re| := abs_add_le _ _
    _ ≤ C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        add_le_add (hR' X hX₁)
          (le_trans (Complex.abs_re_le_norm _) (hD' X hX₂))
    _ = (C₁ + C₂) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-- **Absorption of the Phase 45 isolation error (Phase 226, proved):**
for any fixed constant `R`, eventually
`(2√X + R)·log X ≤ 2X/(log X)²`. -/
theorem eventually_isolation_error_le226 (R : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (2 * (Nat.sqrt X : ℝ) + (R : ℝ)) * Real.log (X : ℝ) ≤
        2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have hsqrt_ev := eventually_two_sqrt_mul_log_le221 (A := (1 : ℝ) / 8) (by norm_num)
  have htend : Filter.Tendsto
      (fun X : ℕ => (R : ℝ) * (Real.log (X : ℝ)) ^ 3 / (X : ℝ))
      Filter.atTop (𝓝 0) := by
    have h := ((Real.isLittleO_pow_log_id_atTop (n := 3)).comp_tendsto
      tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero
    have h2 : Filter.Tendsto
        (fun X : ℕ => (R : ℝ) * ((Real.log (X : ℝ)) ^ 3 / (X : ℝ)))
        Filter.atTop (𝓝 0) := by
      simpa using h.const_mul (R : ℝ)
    exact h2.congr (fun X => by ring)
  have hlt : ∀ᶠ X : ℕ in Filter.atTop,
      (R : ℝ) * (Real.log (X : ℝ)) ^ 3 / (X : ℝ) < 1 :=
    (tendsto_order.1 htend).2 1 one_pos
  filter_upwards [hsqrt_ev, hlt, Filter.eventually_ge_atTop 3] with X hsqrt hXlt hX3
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_nat221 hX3
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := zero_lt_one.trans_le hlog1
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hsqrt_le : 2 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ) ≤
      (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    refine le_trans hsqrt ?_
    have hpow : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) :=
      Real.one_le_rpow hlog1 (by norm_num)
    have hden : (Real.log (X : ℝ)) ^ 2 ≤
        (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) * (Real.log (X : ℝ)) ^ 2 := by
      calc (Real.log (X : ℝ)) ^ 2
          = 1 * (Real.log (X : ℝ)) ^ 2 := (one_mul _).symm
        _ ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) * (Real.log (X : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hpow (pow_nonneg hlogpos.le 2)
    exact div_le_div_of_nonneg_left hXpos.le (pow_pos hlogpos 2) hden
  have hram_le : (R : ℝ) * Real.log (X : ℝ) ≤
      (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hlogpos 2)]
    have h3 : (R : ℝ) * (Real.log (X : ℝ)) ^ 3 < (X : ℝ) :=
      (div_lt_one hXpos).mp hXlt
    calc (R : ℝ) * Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ 2
        = (R : ℝ) * (Real.log (X : ℝ)) ^ 3 := by ring
      _ ≤ (X : ℝ) := h3.le
  calc (2 * (Nat.sqrt X : ℝ) + (R : ℝ)) * Real.log (X : ℝ)
      = 2 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ) + (R : ℝ) * Real.log (X : ℝ) := by
        ring
    _ ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        add_le_add hsqrt_le hram_le
    _ = 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-- **Split-prime weighted rate for `K₃` (Phase 226, proved conditional):**
`DedekindPsiRate226` implies
`|thetaSplitK K₃ X - X/2| ≤ C·X/(log X)²` eventually, via Phase 221's
generic isolation bound (`thetaSplitK_dev_le_of_psi221`) at degree `2`
plus the absorption lemma above. `thetaSplitK K₃` is
`∑_{p split in K₃, p ≤ X} log p` (Phase 45), i.e. over `p ≡ 1 (mod 3)`
by §2. -/
theorem thetaSplitRate_three226_of_dedekind (h : DedekindPsiRate226) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      |thetaSplitK (CyclotomicField 3 ℚ) X - (X : ℝ) / 2| ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, X₀, hψ⟩ := h
  obtain ⟨Xa, hXa⟩ := Filter.eventually_atTop.1
    (eventually_isolation_error_le226 (ramifiedPrimes (CyclotomicField 3 ℚ)).card)
  refine ⟨C / 2 + 2, by linarith, max X₀ (max Xa 3), fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hXa' : Xa ≤ X :=
    le_trans (le_max_left Xa 3) (le_trans (le_max_right X₀ (max Xa 3)) hX)
  have hX3 : 3 ≤ X := le_trans (le_max_right Xa 3) (le_trans (le_max_right X₀ (max Xa 3)) hX)
  haveI : IsGalois ℚ (CyclotomicField 3 ℚ) := isGalois_three226
  have hgen := thetaSplitK_dev_le_of_psi221 (CyclotomicField 3 ℚ)
    (show (1 : ℕ) ≤ X by omega) (hψ X hX₀)
  simp only [finrank_three226, Nat.cast_ofNat] at hgen
  refine hgen.trans ?_
  have habs := hXa X hXa'
  calc C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 / 2 +
          (2 * (Nat.sqrt X : ℝ) +
            ((ramifiedPrimes (CyclotomicField 3 ℚ)).card : ℝ)) * Real.log (X : ℝ)
      ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 / 2 +
          2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        add_le_add le_rfl habs
    _ = (C / 2 + 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-- **Split-prime weighted rate from the two ψ rates (Phase 226, proved
conditional):** `psiRate173` + `DirichletL3Rate226` +
`SplitPsiIdentity226` imply the `thetaSplitK K₃` rate. This is the
full extent of what the `ζ_{K₃} = ζ·L(χ₃)` factorization gives at the
counting level; the cubic Hecke sum needs §6. -/
theorem thetaSplitRate_three226_of_rates (hR : psiRate173) (hD : DirichletL3Rate226)
    (hId : SplitPsiIdentity226) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      |thetaSplitK (CyclotomicField 3 ℚ) X - (X : ℝ) / 2| ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
  thetaSplitRate_three226_of_dedekind (dedekindPsiRate_of_rates226 hR hD hId)

/-! ## 6. The cubic gap: `χ₃` does not control the cubic Hecke sum -/

/-- At `p = 7`: `χ₃(7) = 1` (Phase 226, proved). -/
theorem chi3Dir226_seven : chi3Dir226 ((7 : ℕ) : ZMod 3) = 1 :=
  chi3Dir226_prime_of_mod_one (by norm_num)

/-- At `p = 7`: the canonical cubic value at `a = 4` is `≠ 1`
(Phase 226, proved): `7` is not a cubic residue mod `7`
(`cubicResidueTwo223 7` fails by `decide`, Phase 223), and
`powResidueValC220_three_four_eq_one_iff223` identifies the value `1`
with cubic residuacity. So the `p = 7` term of the cubic sum `S₁` is a
nontrivial cube root of unity although `χ₃(7) = 1`: the factorization
characters (trivial, `χ₃`) cannot separate it. -/
theorem powResidueValC220_three_four_ne_one_at_seven226 :
    powResidueValC220 7 3 (4 : ℤ) ≠ 1 := by
  intro hval
  have ha : (((4 : ℤ)) : ZMod 7) ≠ 0 := by decide
  have hiff := powResidueValC220_three_four_eq_one_iff223 (by norm_num)
    (by norm_num) ha
  have hres : cubicResidueTwo223 7 := hiff.mp hval
  have h7 : ¬ cubicResidueTwo223 7 := by
    change ¬ (2 : ZMod 7) ^ ((7 - 1) / 3) = 1
    decide
  exact h7 hres

/-- **Cubic Hecke ψ-rate over `K₃` (Phase 226; OPEN, named):** for a
reciprocity choice (`IsRecipChoice224`, Phase 224) at `ℓ = 3`, the
`log p`-weighted cubic Hecke sum
`∑_{p∈AP} log p · (supp_p(a)·χ(𝔭_p)²)` is `O(X/(log X)²)`. This is a
prime-ideal rate for the cubic ray-class character over `ℚ(ω)` —
the analytic input `HeckeThreeRate225` actually needs (together with
Abel summation from the weighted to the unweighted sum). It is *not*
a consequence of `DirichletL3Rate226`: `χ₃` is a character over `ℚ`,
this is a character over `K₃`; see the `p = 7` witness above. -/
def CubicHeckePsiRate226 (a : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ E : Finset ℕ,
    ∀ χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ))
        (CyclotomicField 3 ℚ),
    ∀ vchoice : ∀ p : ℕ, p ∈ apFinset169 X 3 E →
        IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField 3 ℚ)),
    IsRecipChoice224 a χ vchoice →
    ‖∑ x ∈ (apFinset169 X 3 E).attach,
        ((Real.log (x.1 : ℝ) : ℝ) : ℂ) *
          (supplementary223 x.1 a * (χ.localValue (vchoice x.1 x.2)) ^ 2)‖ ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-! ## 7. Sharp width audit: what `SharpWidth173` does and does not give -/

/-- **Unconditional sharp width (Phase 226 restatement of Phase 219):**
`∃ c₂ > 0, SharpWidth173 c₂` for `riemannZeta`
(`exists_sharpWidth173_unconditional219`). -/
theorem exists_sharpWidth173_unconditional226 :
    ∃ c2 : ℝ, 0 < c2 ∧ SharpWidth173 c2 :=
  exists_sharpWidth173_unconditional219

/-- **`c/(log)²` zero-free region from the sharp width (Phase 226,
proved):** `SharpWidth173 c'` implies the zero-free conjunct of
`VerticalLogDerivBound199` at the same constant `c'`: the region
`Re s ≥ 1 - c'/(log(|Im s|+2))²` is contained in the sharp region
since `log ≥ 1` there. This is exactly the part of
`VerticalLogDerivBound199` that the sharp width discharges; its
vertical-integral conjunct (`Phase199PsiRateAssembly.lean:122-129`)
is not implied and remains the blocker for `psiRate173`. -/
theorem exists_zfr_log_sq_of_sharpWidth226 {c' : ℝ} (hc' : 0 < c')
    (h : SharpWidth173 c') :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re → riemannZeta s ≠ 0 := by
  refine ⟨c', hc', fun s ht hreg => ?_⟩
  have hlog1 : (1 : ℝ) ≤ Real.log (|s.im| + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg s.im] : (0 : ℝ) < |s.im| + 2)]
    linarith [Real.exp_one_lt_d9, ht]
  have hlogpos : (0 : ℝ) < Real.log (|s.im| + 2) := zero_lt_one.trans_le hlog1
  have hsq : Real.log (|s.im| + 2) ≤ (Real.log (|s.im| + 2)) ^ 2 := by
    calc Real.log (|s.im| + 2) = Real.log (|s.im| + 2) * 1 := (mul_one _).symm
      _ ≤ Real.log (|s.im| + 2) * Real.log (|s.im| + 2) :=
          mul_le_mul_of_nonneg_left hlog1 hlogpos.le
      _ = (Real.log (|s.im| + 2)) ^ 2 := by ring
  have hdiv : c' / (Real.log (|s.im| + 2)) ^ 2 ≤
      c' / Real.log (|s.im| + 2) :=
    div_le_div_of_nonneg_left hc'.le hlogpos hsq
  exact h.2 s ht (by linarith)

/-- **`psiRate173` from the three Phase 200 named inputs (Phase 226
restatement):** `psiRate_of_named200`. In particular the
`O(X·exp(-c√log X))` strengthening sometimes quoted from the sharp
width is *not* available from `SharpWidth173` alone in the tree: the
Perron balance in Phases 199–200 consumes `VerticalLogDerivBound199`
(vertical integral on the shifted line) and `HorizontalEdgeBound200`
(pointwise bounds on the horizontal edges), neither of which follows
from a zero-free region statement alone. -/
theorem psiRate173_of_named226 {Cv c0 Ch : ℝ} (hc0 : 0 < c0)
    (hV : VerticalLogDerivBound199 Cv) (hSmall : SmallStripZeroFree200 c0)
    (hH : HorizontalEdgeBound200 Ch) :
    psiRate173 :=
  psiRate_of_named200 hc0 hV hSmall hH

end ProofGen.Erdos479
