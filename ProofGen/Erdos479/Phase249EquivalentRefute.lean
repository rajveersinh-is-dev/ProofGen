module

public import ProofGen.Erdos479.Phase249OrbitCheap
public import ProofGen.Erdos479.Phase237OrbitImplies
public import ProofGen.Erdos479.Phase237FourChiSqSplit
public import ProofGen.Erdos479.Phase237ChoiceFree
public import ProofGen.Erdos479.Phase230WeakFour

/-!
# Erdős 479: Phase 249 — propagating the sixth-power orbit refutation

## Source

`not_orbitKLogFive237_sixth_pow237` (`Phase249OrbitCheap.lean:907`):
`¬ OrbitKLogFive237 (t ^ 6)` for every `t ≠ 0` (and hence also at `k = 1`).

## What this file adds

The refutation is propagated to every named form that is *proved to imply*
`OrbitKLogFive237`:

* `TwistedKChiSqLogFive237`, the twisted `χ²` equivalent
  (`twistedKChiSqLogFive237_iff_orbitKLogFive237`, `Phase249OrbitCheap.lean:557`);
* `WeakK229` (`orbitKLogFive237_of_weakK229`, `Phase237OrbitImplies.lean:171`);
* `SummedChiSqK229` (`orbitKLogFive237_of_summedChiSqK229`, `:154`);
* `WeakKummerHyp228` (through `weakK229_of_weak228229`,
  `Phase229WeakKummer.lean:243`);
* `MixedWeak229` and `MixedWeak230` (their `a = k` conjunct is `WeakK229`;
  `MixedWeak229 := WeakK229 ∧ FourRepChiSq225`,
  `MixedWeak230 := WeakK229 ∧ WeakFour230`).

The upstream refutations `not_orbitKLogFive237_sixth_pow237` and
`not_fourRepChiSq225CF_sixth_pow237` (`Phase249OrbitCheap.lean:907,919`) are
not restated here.

## What does NOT propagate (and why)

`¬ OrbitKLogFive237` refutes only statements that *imply*
`OrbitKLogFive237`.  The `a = 4` side and the Kummer remainder sit downstream
of `OrbitKLogFive237`, not upstream, so the equivalences in the tree cannot be
run backwards:

* `OrbitFourLogFive237`: `a = 4` orbit aggregate, `k`-independent for `k ≠ 0`
  (`orbitFourLogFive237_iff237`, `Phase249OrbitCheap.lean:77`).  It is only a
  *conjunct* of `FourRepChiSq225CF = OrbitKLogFive237 ∧ OrbitFourLogFive237`
  (`Phase237ChoiceFree.lean:425`), so `¬ FourRepChiSq225CF` is
  `¬ OrbitK ∨ ¬ OrbitFour`, not `¬ OrbitFour`.
* `WithinFourLogFive237`: `a = 4` within-orbit aggregate; only *implied by*
  `FourChiSqLogFive230`/`FourRepChiSq225` (`Phase237FourChiSqSplit.lean:131,139`);
  no relation to `OrbitKLogFive237`.
* `FourChiSqLogFive230`: `⟺ OrbitFourLogFive237 ∧ WithinFourLogFive237`
  (`Phase237FourChiSqSplit.lean:173`), both `a = 4`; also `k`-independent for
  `k ≠ 0` (`fourChiSqLogFive230_iff237`, `Phase249OrbitCheap.lean:104`).
* `FourRepChiSq225`: `a = 4` `χ²` input; `k`-independent for `k ≠ 0`
  (`fourRepChiSq225_iff237`, `Phase237RefuteFour.lean:204`).  It implies
  `FourChiSqLogFive230` and `WeakFour230` (`Phase230WeakFour.lean:252,268`),
  never `OrbitKLogFive237`.
* `WeakFour230`: implied by `FourChiSqLogFive230` (`Phase230WeakFour.lean:199`)
  and by `FourRepChiSq225` (`:268`); no proved implication to
  `OrbitKLogFive237`.
* `KummerSignedRemainder220`: a *consequence* of the orbit pair
  (`kummerSignedRemainder220_of_orbit`, `Phase237OrbitWithin.lean:562`), so
  `¬ OrbitKLogFive237` does not touch it.  It is refuted at `k = 4`
  (`Phase237RefuteFourB.lean:409`), and `4` is not a sixth power.
* `KSignedRemainder221SC`: a consequence of `OrbitKLogFive237`
  (`KSignedRemainder221SC_of_orbitK237`, `Phase237OrbitWithin.lean:497`),
  one-way only.

Erdős 479 remains **OPEN**: no infinitude of any `A(k)` is claimed, and no
open named hypothesis other than those listed above is refuted.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. The equivalent twisted form -/

/-- **`TwistedKChiSqLogFive237 (t^6)` is false** for `t ≠ 0`: it is equivalent
to `OrbitKLogFive237` (`Phase249OrbitCheap.lean:557`), refuted at sixth powers
(`:907`). -/
theorem not_twistedKChiSqLogFive237_sixth_pow249 {t : ℤ} (ht : t ≠ 0) :
    ¬ TwistedKChiSqLogFive237 (t ^ 6) := by
  intro h
  exact not_orbitKLogFive237_sixth_pow237 ht
    ((twistedKChiSqLogFive237_iff_orbitKLogFive237 (pow_ne_zero 6 ht)).mp h)

/-! ## 2. The weak `a = k` chain -/

/-- **`WeakK229 (t^6)` is false** for `t ≠ 0`: `WeakK229` implies
`OrbitKLogFive237` (`Phase237OrbitImplies.lean:171`), refuted at sixth powers. -/
theorem not_weakK229_sixth_pow249 {t : ℤ} (ht : t ≠ 0) :
    ¬ WeakK229 (t ^ 6) := by
  intro h
  exact not_orbitKLogFive237_sixth_pow237 ht
    (orbitKLogFive237_of_weakK229 (pow_ne_zero 6 ht) h)

/-- **`SummedChiSqK229 (t^6)` is false** for `t ≠ 0`: it implies
`OrbitKLogFive237` (`Phase237OrbitImplies.lean:154`), refuted at sixth powers.
(Equivalently it is `WeakK229` by `weakK229_iff_summedChiSqK229`.) -/
theorem not_summedChiSqK229_sixth_pow249 {t : ℤ} (ht : t ≠ 0) :
    ¬ SummedChiSqK229 (t ^ 6) := by
  intro h
  exact not_orbitKLogFive237_sixth_pow237 ht
    (orbitKLogFive237_of_summedChiSqK229 (pow_ne_zero 6 ht) h)

/-- **`WeakKummerHyp228 (t^6)` is false** for `t ≠ 0`: its `a = k` conjunct is
`WeakK229` (`weakK229_of_weak228229`, `Phase229WeakKummer.lean:243`). -/
theorem not_weakKummerHyp228_sixth_pow249 {t : ℤ} (ht : t ≠ 0) :
    ¬ WeakKummerHyp228 (t ^ 6) :=
  fun h => not_weakK229_sixth_pow249 ht (weakK229_of_weak228229 h)

/-! ## 3. The mixed inputs -/

/-- **`MixedWeak229 (t^6)` is false** for `t ≠ 0`: its `a = k` conjunct is
`WeakK229` (`Phase229WeakKummer.lean:707`). -/
theorem not_mixedWeak229_sixth_pow249 {t : ℤ} (ht : t ≠ 0) :
    ¬ MixedWeak229 (t ^ 6) :=
  fun h => not_weakK229_sixth_pow249 ht h.1

/-- **`MixedWeak230 (t^6)` is false** for `t ≠ 0`: its `a = k` conjunct is
`WeakK229` (`Phase230WeakFour.lean:278`). -/
theorem not_mixedWeak230_sixth_pow249 {t : ℤ} (ht : t ≠ 0) :
    ¬ MixedWeak230 (t ^ 6) :=
  fun h => not_weakK229_sixth_pow249 ht h.1

end ProofGen.Erdos479
