module

public import ProofGen.Erdos479.Phase225SignedAssembly
public import ProofGen.Erdos479.Phase226KChiSq
public import ProofGen.Erdos479.Phase227EqualValueK
public import ProofGen.Erdos479.Phase228Discover4
public import ProofGen.Erdos479.Phase229WeakKummer
public import ProofGen.Erdos479.Phase230WeakFour

/-!
# Erdős Problem 479: Phase 237 — the `χ²` cluster is refuted at `k = 4`

## Target

`research/wave2/DISC_B_kummer.md`, Idea 3 ("Refutation at `k = 4`") and
Idea 4 ("`k`-independence of the whole `a = 4` half").

At `k = 4` the two Kummer families coincide: `a = k = 4`.  The exception
finsets satisfy

* `E4' ℓ 4 ⊆ {2, ℓ}` (`E4'_subset`, Phase 97),
* `Ek' ℓ 4 ⊆ {2, ℓ} ∪ (4).primeFactors = {2, ℓ}`
  (`Ek'_subset`, Phase 97, and `Nat.primeFactors 4 = {2}`),

and no prime `p` counted by `apFinset169 X ℓ E` can be `2` or `ℓ`
(it satisfies `2ℓ ∣ p − 1`).  Hence for every prime level `ℓ`

`apFinset169 X ℓ (Ek' ℓ 4) = apFinset169 X ℓ ∅ = apFinset169 X ℓ (E4' ℓ 4)`,

so the `a = k` statistic `KChiSqOnly225 4` is *literally* the old `a = 4`
statistic already refuted by `not_exists_sumFourChiSq_le225`
(Phase 225).  This refutes, at `k = 4`:

* `KChiSqOnly225 4`, `SummedChiSqK229 4`, `SignedKummerInput225 4`,
* `WeakK229 4`, `WeakKummerHyp228 4`, `MixedWeak229 4`, `MixedWeak230 4`,
* `EqualValueKHyp226 4`, `UniformEquidK227 4`.

It does **not** refute the repaired `a = 4` statistic
`FourRepChiSq225 4` (which has structural floor `0`), nor
`KummerSignedRemainder220 4`, which remains open.  This kills a route,
not the conjecture: `A(4)` is expected infinite (census evidence).  Erdős
479 is **OPEN**; nothing here proves an infinitude.

## `k`-independence of the `a = 4` half

Since `E4' ℓ k ⊆ {2, ℓ}` for every `k ≠ 0`, the AP finset is the same for
all nonzero `k`, and every `a = 4` statistic (`chiRepFour225`,
`apCardFour228`, `centeredRepFour228`, `FourRepChiSq225`, `WeakFour229`,
`SummedChiRepFour229`, `UniformEquidFour229`) takes the same value /
truth value at every `k ≠ 0` (`fourRepChiSq225_iff237` and friends).
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. The AP finset only sees `E` through the primes `2` and `ℓ` -/

/-- If `E ⊆ {2, ℓ}` with `ℓ` prime, then `E` removes no prime from the AP
finset: every `p` counted satisfies `2ℓ ∣ p − 1`, which excludes `p = 2`
and `p = ℓ`. -/
theorem apFinset169_eq_of_subset_pair237 {X ℓ : ℕ} (hℓ : ℓ.Prime)
    {E : Finset ℕ} (hE : E ⊆ {2, ℓ}) :
    apFinset169 X ℓ E = apFinset169 X ℓ ∅ := by
  ext p
  rw [mem_apFinset169, mem_apFinset169]
  constructor
  · rintro ⟨h2, hX, hp, -, hdvd⟩
    exact ⟨h2, hX, hp, Finset.notMem_empty p, hdvd⟩
  · rintro ⟨h2, hX, hp, -, hdvd⟩
    refine ⟨h2, hX, hp, ?_, hdvd⟩
    intro hpE
    have hp12 : p = 2 ∨ p = ℓ := by
      have h := hE hpE
      simpa using h
    rcases hp12 with hp2 | hpℓ
    · rw [hp2] at hdvd
      have hle : 2 * ℓ ≤ 2 - 1 := Nat.le_of_dvd (by norm_num) hdvd
      have h2ℓ : 2 ≤ ℓ := hℓ.two_le
      omega
    · rw [hpℓ] at hdvd
      have hpos : 0 < ℓ - 1 := by have h := hℓ.two_le; omega
      have hle : 2 * ℓ ≤ ℓ - 1 := Nat.le_of_dvd hpos hdvd
      omega

/-- `Nat.primeFactors 4 = {2}`. -/
theorem primeFactors_four237 : (4 : ℕ).primeFactors = {2} := by
  have h := Nat.primeFactors_prime_pow (p := 2) (k := 2) (by norm_num) Nat.prime_two
  rwa [show (2 : ℕ) ^ 2 = 4 from by norm_num] at h

/-- `Ek' ℓ 4 ⊆ {2, ℓ}`: the only prime dividing `4` is `2`, already in
`{2, ℓ}`. -/
theorem Ek_four_subset_pair237 {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Ek' ℓ (4 : ℤ) ⊆ {2, ℓ} := by
  intro p hp
  have h := Ek'_subset hℓ (by norm_num : (4 : ℤ) ≠ 0) hp
  have h4 : ((4 : ℤ).natAbs) = 4 := by norm_num
  rw [h4, primeFactors_four237] at h
  simpa using h

/-! ## 2. `KChiSqOnly225 4` is the old `a = 4` statistic -/

/-- `chiSq221` depends on `E` only through `apFinset169 X ℓ E`. -/
theorem chiSq221_eq_of_apFinset_eq237 {X ℓ : ℕ} {a : ℤ} {E E' : Finset ℕ}
    (h : apFinset169 X ℓ E = apFinset169 X ℓ E') :
    chiSq221 powResidueVal169 X ℓ a E = chiSq221 powResidueVal169 X ℓ a E' := by
  unfold chiSq221 residueCount221
  rw [h]

/-- At `k = 4` the `a = k` statistic equals the old `a = 4` statistic:
`Ek' ℓ 4` and `E4' ℓ 4` are both contained in `{2, ℓ}`. -/
theorem chiSq221_Ek_four_eq237 {X ℓ : ℕ} (hℓ : ℓ.Prime) :
    chiSq221 powResidueVal169 X ℓ (4 : ℤ) (Ek' ℓ (4 : ℤ)) =
      chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ (4 : ℤ)) := by
  apply chiSq221_eq_of_apFinset_eq237
  rw [apFinset169_eq_of_subset_pair237 hℓ (Ek_four_subset_pair237 hℓ),
    apFinset169_eq_of_subset_pair237 hℓ
      (E4'_subset hℓ (by norm_num : (4 : ℤ) ≠ 0))]

/-- **`KChiSqOnly225 4` is false**: at `k = 4` it is the old `a = 4`
statistic, refuted by `not_exists_sumFourChiSq_le225`. -/
theorem not_KChiSqOnly225_four237 : ¬ KChiSqOnly225 (4 : ℤ) := by
  rintro ⟨C, hC, X₀, hb⟩
  apply not_exists_sumFourChiSq_le225 (k := (4 : ℤ)) (by norm_num)
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  calc (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ (4 : ℤ)))
      = ∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ (4 : ℤ) (Ek' ℓ (4 : ℤ)) := by
        apply Finset.sum_congr rfl
        intro ℓ hℓ
        exact (chiSq221_Ek_four_eq237 (mem_levelRange169.mp hℓ).2.2.1).symm
    _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := hb X hX

/-! ## 3. The dependants at `k = 4` -/

theorem not_WeakK229_four237 : ¬ WeakK229 (4 : ℤ) :=
  fun h => not_KChiSqOnly225_four237 (KChiSqOnly225_of_weakK229 (by norm_num) h)

theorem not_SummedChiSqK229_four237 : ¬ SummedChiSqK229 (4 : ℤ) :=
  fun h => not_WeakK229_four237 ((weakK229_iff_summedChiSqK229 (by norm_num)).mpr h)

theorem not_WeakKummerHyp228_four237 : ¬ WeakKummerHyp228 (4 : ℤ) :=
  fun h => not_WeakK229_four237 (weakK229_of_weak228229 h)

theorem not_EqualValueKHyp226_four237 : ¬ EqualValueKHyp226 (4 : ℤ) :=
  fun h => not_KChiSqOnly225_four237
    ((kChiSqOnly225_iff_equalValueKHyp226 (by norm_num)).mpr h)

theorem not_UniformEquidK227_four237 : ¬ UniformEquidK227 (4 : ℤ) :=
  fun h => not_KChiSqOnly225_four237 (KChiSqOnly225_of_uniformEquid227 (by norm_num) h)

theorem not_MixedWeak229_four237 : ¬ MixedWeak229 (4 : ℤ) :=
  fun h => not_WeakK229_four237 h.1

theorem not_MixedWeak230_four237 : ¬ MixedWeak230 (4 : ℤ) :=
  fun h => not_WeakK229_four237 h.1

theorem not_SignedKummerInput225_four237 : ¬ SignedKummerInput225 (4 : ℤ) :=
  fun h => not_KChiSqOnly225_four237 (KChiSqOnly225_of_signedInput225 h)

/-! ## 4. `k`-independence of the whole `a = 4` half -/

theorem kummerCharSum169_eq_of_apFinset_eq237 {X ℓ : ℕ} {a : ℤ} {E E' : Finset ℕ}
    (j : ℕ) (h : apFinset169 X ℓ E = apFinset169 X ℓ E') :
    kummerCharSum169 X ℓ a E j = kummerCharSum169 X ℓ a E' j := by
  unfold kummerCharSum169
  rw [h]

theorem chiRepFour225_eq_of_apFinset_eq237 {X ℓ : ℕ} {k k' : ℤ}
    (h : apFinset169 X ℓ (E4' ℓ k) = apFinset169 X ℓ (E4' ℓ k')) :
    chiRepFour225 X ℓ k = chiRepFour225 X ℓ k' := by
  unfold chiRepFour225
  have h' : ∀ j, kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j =
      kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k') j := fun j =>
    kummerCharSum169_eq_of_apFinset_eq237 j h
  simp only [h']

/-- **`k`-independence of `chiRepFour225`**: for every nonzero `k`, `k'`
the repaired `a = 4` statistic is the same. -/
theorem chiRepFour225_eq237 {X ℓ : ℕ} (hℓ : ℓ.Prime) {k k' : ℤ}
    (hk : k ≠ 0) (hk' : k' ≠ 0) :
    chiRepFour225 X ℓ k = chiRepFour225 X ℓ k' :=
  chiRepFour225_eq_of_apFinset_eq237 (by
    rw [apFinset169_eq_of_subset_pair237 hℓ (E4'_subset hℓ hk),
      apFinset169_eq_of_subset_pair237 hℓ (E4'_subset hℓ hk')])

theorem sum_chiRepFour225_eq237 {X : ℕ} {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    (∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) =
      ∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k' := by
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  exact chiRepFour225_eq237 (mem_levelRange169.mp hℓ).2.2.1 hk hk'

theorem fourRepChiSq225_imp237 {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0)
    (h : FourRepChiSq225 k) : FourRepChiSq225 k' := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  rw [← sum_chiRepFour225_eq237 hk hk']
  exact hb X hX

/-- **`k`-independence of `FourRepChiSq225`**: the repaired `a = 4`
hypothesis is one proposition for every `k ≠ 0`. -/
theorem fourRepChiSq225_iff237 {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    FourRepChiSq225 k ↔ FourRepChiSq225 k' :=
  ⟨fourRepChiSq225_imp237 hk hk', fourRepChiSq225_imp237 hk' hk⟩

theorem apCardFour228_eq237 {X ℓ : ℕ} (hℓ : ℓ.Prime) {k k' : ℤ}
    (hk : k ≠ 0) (hk' : k' ≠ 0) :
    apCardFour228 X ℓ k = apCardFour228 X ℓ k' := by
  unfold apCardFour228
  rw [apFinset169_eq_of_subset_pair237 hℓ (E4'_subset hℓ hk),
    apFinset169_eq_of_subset_pair237 hℓ (E4'_subset hℓ hk')]

theorem offEqFour228D4_eq237 {X ℓ : ℕ} (hℓ : ℓ.Prime) {k k' : ℤ}
    (hk : k ≠ 0) (hk' : k' ≠ 0) :
    offEqFour228D4 X ℓ k = offEqFour228D4 X ℓ k' := by
  unfold offEqFour228D4 offDiagPairs221
  rw [apFinset169_eq_of_subset_pair237 hℓ (E4'_subset hℓ hk),
    apFinset169_eq_of_subset_pair237 hℓ (E4'_subset hℓ hk')]

theorem harmRepFour228_eq237 {X ℓ : ℕ} (hℓ : ℓ.Prime) {k k' : ℤ}
    (hk : k ≠ 0) (hk' : k' ≠ 0) :
    harmRepFour228 X ℓ k = harmRepFour228 X ℓ k' := by
  unfold harmRepFour228
  rw [apCardFour228_eq237 hℓ hk hk']

theorem diagRepFour228_eq237 {X ℓ : ℕ} (hℓ : ℓ.Prime) {k k' : ℤ}
    (hk : k ≠ 0) (hk' : k' ≠ 0) :
    diagRepFour228 X ℓ k = diagRepFour228 X ℓ k' := by
  unfold diagRepFour228
  rw [apCardFour228_eq237 hℓ hk hk']

theorem centeredRepFour228_eq237 {X ℓ : ℕ} (hℓ : ℓ.Prime) {k k' : ℤ}
    (hk : k ≠ 0) (hk' : k' ≠ 0) :
    centeredRepFour228 X ℓ k = centeredRepFour228 X ℓ k' := by
  unfold centeredRepFour228
  rw [offEqFour228D4_eq237 hℓ hk hk', harmRepFour228_eq237 hℓ hk hk']

theorem summedChiRepFour229_imp237 {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0)
    (h : SummedChiRepFour229 k) : SummedChiRepFour229 k' := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  rw [← sum_chiRepFour225_eq237 hk hk']
  exact hb X hX

theorem summedChiRepFour229_iff237 {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    SummedChiRepFour229 k ↔ SummedChiRepFour229 k' :=
  ⟨summedChiRepFour229_imp237 hk hk', summedChiRepFour229_imp237 hk' hk⟩

/-- `WeakFour229` is `k`-independent through its exact equivalence with
`SummedChiRepFour229` (`weakFour229_iff_summedChiRepFour229`). -/
theorem weakFour229_iff237 {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    WeakFour229 k ↔ WeakFour229 k' := by
  rw [weakFour229_iff_summedChiRepFour229, weakFour229_iff_summedChiRepFour229]
  exact summedChiRepFour229_iff237 hk hk'

theorem uniformEquidFour229_imp237 {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0)
    (h : UniformEquidFour229 k) : UniformEquidFour229 k' := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX ℓ hℓ => ?_⟩
  have hℓp : ℓ.Prime := (mem_levelRange169.mp hℓ).2.2.1
  rw [← chiRepFour225_eq237 hℓp hk hk', ← apCardFour228_eq237 hℓp hk hk']
  exact hb X hX ℓ hℓ

theorem uniformEquidFour229_iff237 {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    UniformEquidFour229 k ↔ UniformEquidFour229 k' :=
  ⟨uniformEquidFour229_imp237 hk hk', uniformEquidFour229_imp237 hk' hk⟩

end ProofGen.Erdos479
