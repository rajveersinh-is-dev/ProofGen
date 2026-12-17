module

public import ProofGen.Erdos479.Phase58Split
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-!
# Erdős Problem 479: Phase 59 — Cyclotomic Step + Tower Packaging

For `Fcyc = ℚ(ζ_{2l})`: every prime over `p` has `e = f = 1` iff
`2l ∣ p - 1` (when `p ∤ 2l`), via Mathlib's cyclotomic
`f`/`e` formulas (`Cyclotomic/Ideal.lean`) and the
`orderOf (p : ZMod (2l)) = 1 ↔ 2l ∣ p-1` glue. Plus tower
packaging lemmas for the assembly: inertia/ramification indices
equal to `1` in a tower split into `1` at both steps.
(Phase 46 audit §3.2–3.3.)
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

/-- Glue: `orderOf (p : ZMod N) = 1 ↔ N ∣ p - 1` for prime `p∤N`. -/
theorem orderOf_zmod_eq_one_iff {p N : ℕ} (hp : p.Prime) (hN : ¬ p ∣ N) :
    orderOf (p : ZMod N) = 1 ↔ N ∣ p - 1 := by
  rw [orderOf_eq_one_iff, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  constructor
  · intro h
    have h' : p ≡ 1 [MOD N] := h
    have := (Nat.modEq_iff_dvd' hp.one_lt.le).mp h'.symm
    exact this
  · intro h
    exact ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr h).symm

/-- **Cyclotomic step.** For `Fcyc = ℚ(ζ_{2l})` and `p ∤ 2l`: every
prime over `p` has `e = f = 1` iff `2l ∣ p - 1`. -/
theorem forall_ramificationInertia_fcyc_iff {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (k : ℤ) {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ 2 * Nat.lcm m n) :
    (∀ 𝔓 : Ideal (𝓞 (Fcyc m n k)), 𝔓.IsPrime →
        𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1) ↔
      2 * Nat.lcm m n ∣ p - 1 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (2 * Nat.lcm m n) := ⟨by
    simp [Nat.lcm_eq_zero_iff, hm, hn]⟩
  haveI : IsCyclotomicExtension {2 * Nat.lcm m n} ℚ (Fcyc m n k) :=
    isCyclotomicExtension_fcyc hm hn k
  haveI : NumberField (Fcyc m n k) := numberField_fcyc hm hn k
  constructor
  · intro hall
    haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime (by exact_mod_cast hp.pos.ne')).mpr
        (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.pos.ne'])
    obtain ⟨𝔓, h𝔓max, h𝔓lie⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (Fcyc m n k))
        (Ideal.span {(p : ℤ)})
    haveI := h𝔓max
    haveI := h𝔓lie
    have hf1 := (hall 𝔓 h𝔓max.isPrime h𝔓lie).2
    rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p (Fcyc m n k) 𝔓 hpN] at hf1
    exact (orderOf_zmod_eq_one_iff hp hpN).mp hf1
  · intro h 𝔓 hprime hlie
    haveI := hprime
    haveI := hlie
    refine ⟨IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p (Fcyc m n k) 𝔓 hpN, ?_⟩
    rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p (Fcyc m n k) 𝔓 hpN]
    exact (orderOf_zmod_eq_one_iff hp hpN).mpr h

/-- Tower packaging (`f`): total inertia degree `1` forces `1` at
both steps. -/
theorem inertiaDeg_eq_one_and_eq_one_of_tower {F E : Type*} [Field F] [Field E]
    [NumberField F] [NumberField E] [Algebra F E] {p : ℕ}
    (𝔭 : Ideal (𝓞 E)) [𝔭.IsPrime] [𝔭.LiesOver (Ideal.span {(p : ℤ)})]
    (hf : 𝔭.inertiaDeg ℤ = 1) :
    (𝔭.under (𝓞 F)).inertiaDeg ℤ = 1 ∧ 𝔭.inertiaDeg (𝓞 F) = 1 := by
  haveI : (𝔭.under (𝓞 F)).LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.liesOver_iff, Ideal.under_under]
    exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 E) (P := 𝔭)
      (p := Ideal.span {(p : ℤ)})
  have h : 𝔭.inertiaDeg ℤ =
      (𝔭.under (𝓞 F)).inertiaDeg ℤ * 𝔭.inertiaDeg (𝓞 F) :=
    Ideal.inertiaDeg_tower (𝔭.under (𝓞 F)) 𝔭
  rw [hf] at h
  exact ⟨Nat.dvd_one.mp ⟨𝔭.inertiaDeg (𝓞 F), h⟩,
    Nat.dvd_one.mp ⟨(𝔭.under (𝓞 F)).inertiaDeg ℤ, by rw [mul_comm]; exact h⟩⟩

/-- Tower packaging (`e`): total ramification index `1` forces `1`
at both steps. -/
theorem ramificationIdx_eq_one_and_eq_one_of_tower {F E : Type*} [Field F] [Field E]
    [NumberField F] [NumberField E] [Algebra F E] {p : ℕ}
    (𝔭 : Ideal (𝓞 E)) [𝔭.IsPrime] [𝔭.LiesOver (Ideal.span {(p : ℤ)})]
    [Module.Flat (𝓞 F) (𝓞 E)]
    (he : 𝔭.ramificationIdx ℤ = 1) :
    (𝔭.under (𝓞 F)).ramificationIdx ℤ = 1 ∧ 𝔭.ramificationIdx (𝓞 F) = 1 := by
  haveI : (𝔭.under (𝓞 F)).LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.liesOver_iff, Ideal.under_under]
    exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 E) (P := 𝔭)
      (p := Ideal.span {(p : ℤ)})
  have h : 𝔭.ramificationIdx ℤ =
      (𝔭.under (𝓞 F)).ramificationIdx ℤ * 𝔭.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_tower (𝔭.under (𝓞 F)) 𝔭
  rw [he] at h
  exact ⟨Nat.dvd_one.mp ⟨𝔭.ramificationIdx (𝓞 F), h⟩,
    Nat.dvd_one.mp ⟨(𝔭.under (𝓞 F)).ramificationIdx ℤ, by rw [mul_comm]; exact h⟩⟩

end ProofGen.Erdos479
