module

public import ProofGen.Erdos479.Phase240K2MNSplit
public import ProofGen.Erdos479.Phase96Exceptions
public import ProofGen.Erdos479.Phase249KummerTwo

/-!
# Erdős Problem 479: Phase 250 — the base-2 exception budget

The base-2 Kummer remainder `KummerSignedRemainderTwo k` is fed (R2,
`KummerSignedRemainderTwo_of_uniformSplit249`, `Phase249KummerTwo.lean:691`)
by a uniform split-prime remainder and the level-uniform exception budget
`UniformExcBoundTwo C` (`Phase249KummerTwo.lean:658`).  The exception constant
produced by R1 (`exists_kummerSignedDevTwo_le_splitDev249`) is the cardinality
of

`E_ℓ = pf(2·lcm ℓ ℓ) ∪ pf(k) ∪ pf(Norm dα) ∪ pf(Norm dβ) ∪ pf(discr (K2MN ℓ ℓ k))`

from `exists_abs_levelCountTwo_sub_split_card_le`
(`Phase240K2MNDensity.lean:180`).  This file removes the discriminant term from
the list of unknowns:

* `primeFactors_discr_K2MN_subset`: every prime dividing
  `discr (K2MN m n k)` lies in `{2} ∪ pf(lcm m n) ∪ pf(k)` — the base-2 mirror
  of `primeFactors_discr_M4_subset` / `_Mk_subset` (`Phase96Exceptions.lean`);
* `UniformExcBoundTwo_of_le_mul_log`: a per-level exception bound
  `C ℓ ≤ K·(1 + log ℓ)` implies the level-uniform budget
  `UniformExcBoundTwo C`, since `#levelRangeTwo X ≤ √X·log X` and
  `∑_{ℓ ≤ √X log X} log ℓ = O(√X log²X) = o(X/log²X)`.

The main ramification input is the tower `ℚ ⊆ Fcyc2 ⊆ Fα₂ ⊆ K2MN`
(`Phase240K2MNSplit`): a prime `p ∤ 2·lcm m n`, `p ∤ k` is unramified at the
cyclotomic step (`IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd`),
and the two radical steps are unramified by `ramificationIdx_eq_one_of_pow_eq`
(`Phase96Exceptions.lean`) applied to `(2^{1/m})^m = 2` and `(k^{1/n})^n = k`.

No infinitude claim is made: Erdős 479 is **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open Ideal UniqueFactorizationMonoid
open scoped NumberField Topology

-- `haveI` is used deliberately to install `NumberField` instances; the style
-- linter's `have`/`let` suggestion would not register them as instances.
set_option linter.style.haveILetI false

/-! ## 1. The cyclotomic lower step at `Fcyc2 = ℚ(ζ_l)` -/

/-- The cyclotomic lower step is unramified at `p ∤ l`: the prime below
`P` in `Fcyc2 m n k = ℚ(ζ_l)`, `l = lcm m n`, has ramification index `1`
over `ℤ`.  Base-2 mirror of `ramificationIdx_under_fcyc_eq_one`
(`Phase96Exceptions.lean:163`) with `2l → l`. -/
theorem ramificationIdx_under_fcyc2_eq_one {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (k : ℤ)
    {E : Type*} [Field E] [NumberField E] [Algebra (Fcyc2 m n k) E]
    [Algebra (𝓞 (Fcyc2 m n k)) (𝓞 E)]
    {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ Nat.lcm m n)
    (P : Ideal (𝓞 E)) [P.IsPrime] (hP : P.LiesOver (Ideal.span {(p : ℤ)})) :
    (P.under (𝓞 (Fcyc2 m n k))).ramificationIdx ℤ = 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : (P.under (𝓞 (Fcyc2 m n k))).LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.liesOver_iff, Ideal.under_under]
    exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 E) (P := P)
      (p := Ideal.span {(p : ℤ)})
  have : NeZero (Nat.lcm m n) := ⟨by
    simp [Nat.lcm_eq_zero_iff, hm, hn]⟩
  have : IsCyclotomicExtension {Nat.lcm m n} ℚ (Fcyc2 m n k) :=
    isCyclotomicExtension_fcyc2 hm hn k
  have : NumberField (Fcyc2 m n k) := numberField_fcyc2 hm hn k
  exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p (Fcyc2 m n k)
    (P.under (𝓞 (Fcyc2 m n k))) hpN

/-! ## 2. Discriminant control for `K2MN` (the core case `2 ≤ m`, `2 ≤ n`) -/

/-- **Discriminant control (`K2MN`, core case).** A prime
`p ∤ 2·lcm m n`, `p ∤ k` does not divide `discr (K2MN m n k)` when `2 ≤ m`,
`2 ≤ n`: the cyclotomic lower step is unramified, and the `α`/`β` radical
steps are unramified by the core lemma with `(2^{1/m})^m = 2` and
`(k^{1/n})^n = k`. -/
theorem not_int_dvd_discr_K2MN_of_two_le {m n : ℕ} (hm2 : 2 ≤ m) (hn2 : 2 ≤ n)
    {k : ℤ} (hk : k ≠ 0) [NumberField (K2MN m n k)]
    {p : ℕ} (hp : p.Prime) (hp2l : ¬ p ∣ 2 * Nat.lcm m n)
    (hpk : ¬ p ∣ k.natAbs) :
    ¬ (p : ℤ) ∣ NumberField.discr (K2MN m n k) := by
  classical
  have hm : m ≠ 0 := by omega
  have hn : n ≠ 0 := by omega
  haveI : NumberField (Fcyc2 m n k) := numberField_fcyc2 hm hn k
  haveI : NumberField (Falpha2 m n k) := numberField_falpha2 hm hn hk
  have hpNl : ¬ p ∣ Nat.lcm m n := fun h => hp2l (dvd_mul_of_dvd_right h 2)
  have hpm : ¬ p ∣ m := fun h => hpNl (h.trans (Nat.dvd_lcm_left m n))
  have hpn : ¬ p ∣ n := fun h => hpNl (h.trans (Nat.dvd_lcm_right m n))
  have hp2 : ¬ p ∣ 2 := fun h => hp2l (dvd_mul_of_dvd_left h (Nat.lcm m n))
  rw [NumberField.not_dvd_discr_iff_isUnramifiedIn (K2MN m n k) (𝓞 (K2MN m n k))
      (Nat.prime_iff_prime_int.mp hp),
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro P _ hP
  -- The `α`-step: `Fcyc2 → Fα₂` is unramified at `p ∤ 2·lcm m n`.
  have hα : (P.under (𝓞 (Falpha2 m n k))).ramificationIdx ℤ = 1 := by
    have hlie : (P.under (𝓞 (Falpha2 m n k))).LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff, Ideal.under_under]
      exact Ideal.LiesOver.over (A := ℤ) (B := 𝓞 (K2MN m n k)) (P := P)
        (p := Ideal.span {(p : ℤ)})
    refine ramificationIdx_eq_one_of_pow_eq (F := Fcyc2 m n k) (E := Falpha2 m n k)
      (x := twoO m n k hm) (N := m) (c := 2) hm hm2 ?_ ?_ hp hpm hp2 _
      hlie ?_
    · exact twoO_pow hm hn k
    · exact algebra_adjoin_eq_top_of_adjoin_eq_top (adjoin_twoFa_eq_top m n hm k)
    · exact ramificationIdx_under_fcyc2_eq_one hm hn k hp hpNl _ hlie
  -- The `β`-step: `Fα₂ → K2MN` is unramified at `p ∤ k·lcm m n`.
  refine ramificationIdx_eq_one_of_pow_eq (F := Falpha2 m n k) (E := K2MN m n k)
    (x := kO m n k hn hk) (N := n) (c := k) hn hn2 ?_ ?_ hp hpn hpk P hP hα
  · exact kO_pow hm hn hk
  · exact algebra_adjoin_eq_top_of_adjoin_eq_top (adjoin_kK_eq_top hm hn hk)

/-- **Prime divisors of `discr (K2MN m n k)` (core case).** They lie in
`{2} ∪ pf(lcm m n) ∪ pf(k)` for `2 ≤ m`, `2 ≤ n`. -/
theorem primeFactors_discr_K2MN_subset_of_two_le {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {k : ℤ} (hk : k ≠ 0) [NumberField (K2MN m n k)] :
    (NumberField.discr (K2MN m n k)).natAbs.primeFactors ⊆
      {2} ∪ (Nat.lcm m n).primeFactors ∪ k.natAbs.primeFactors := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hl0 : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm0, hn0]
  have hk0 : k.natAbs ≠ 0 := fun h => hk (Int.natAbs_eq_zero.mp h)
  intro p hpMem
  obtain ⟨hpprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hpMem
  by_cases hp2 : p = 2
  · simp [hp2]
  by_cases hpl : p ∈ (Nat.lcm m n).primeFactors
  · simp [hpl]
  by_cases hpk : p ∈ k.natAbs.primeFactors
  · simp [hpk]
  exfalso
  have hp2l : ¬ p ∣ 2 * Nat.lcm m n := by
    intro h
    rcases hpprime.dvd_mul.mp h with h2 | hl
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpprime Nat.prime_two).mp h2)
    · exact hpl (Nat.mem_primeFactors.mpr ⟨hpprime, hl, hl0⟩)
  have hpk' : ¬ p ∣ k.natAbs := fun h =>
    hpk (Nat.mem_primeFactors.mpr ⟨hpprime, h, hk0⟩)
  exact not_int_dvd_discr_K2MN_of_two_le hm hn hk hpprime hp2l hpk'
    (Int.natAbs_dvd_natAbs.mp (by simpa using hpdvd))

/-! ## TEMP tests -/

/-! ## 3. Power identities for the canonical roots -/

/-- `2^{1/m}` is a power of `2^{1/l}` when `m ∣ l` and `l ≠ 0`.  The
hypothesis `l ≠ 0` is needed: at `l = 0` the right-hand side is
`(twoC 0)^0 = 1` while `twoC m ≠ 1` for `m ≠ 0`. -/
theorem twoC_pow_div {m l : ℕ} (hm : m ≠ 0) (hml : m ∣ l) (hl : l ≠ 0) :
    twoC m = twoC l ^ (l / m) := by
  have hlC : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hcast : ((l / m : ℕ) : ℂ) = (l : ℂ) / (m : ℂ) := Nat.cast_div hml hmC
  unfold twoC
  rw [← Complex.exp_nat_mul, hcast]
  congr 1
  field_simp

/-- `k^{1/n}` is a power of `k^{1/l}` when `n ∣ l` and `l ≠ 0`. -/
theorem kC_pow_div {n l : ℕ} (hn : n ≠ 0) (hnl : n ∣ l) (hl : l ≠ 0) (k : ℤ) :
    kC n k = kC l k ^ (l / n) := by
  have hlC : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hcast : ((l / n : ℕ) : ℂ) = (l : ℂ) / (n : ℂ) := Nat.cast_div hnl hnC
  unfold kC
  rw [← Complex.exp_nat_mul, hcast]
  congr 1
  field_simp

/-! ## 4. Inclusion of the `K2MN` fields -/

/-- `K2MN m n k ≤ K2MN M N k` when `m ∣ M`, `n ∣ N` and the cyclotomic
fields agree: the `m`-th and `n`-th roots are powers of the `M`-th and
`N`-th ones. -/
theorem K2MN_le_K2MN_of_dvd {m n M N : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {k : ℤ}
    (hmM : m ∣ M) (hnN : n ∣ N) (hMN : Nat.lcm m n = Nat.lcm M N) :
    K2MN m n k ≤ K2MN M N k := by
  have hl0 : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hM0 : M ≠ 0 := by
    rintro rfl
    exact hl0 (hMN.trans (Nat.lcm_zero_left N))
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hl0 (hMN.trans (Nat.lcm_zero_right M))
  rw [K2MN, IntermediateField.adjoin_le_iff]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · rw [hMN]
    exact IntermediateField.subset_adjoin ℚ _ (by simp)
  · rw [twoC_pow_div hm hmM hM0]
    exact pow_mem (IntermediateField.subset_adjoin ℚ _ (by simp)) _
  · rw [kC_pow_div hn hnN hN0]
    exact pow_mem (IntermediateField.subset_adjoin ℚ _ (by simp)) _

/-- `K2MN m n k ≤ K2MN l l k` with `l = lcm m n`. -/
theorem K2MN_le_K2MN_lcm {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (k : ℤ) :
    K2MN m n k ≤ K2MN (Nat.lcm m n) (Nat.lcm m n) k :=
  K2MN_le_K2MN_of_dvd hm hn (Nat.dvd_lcm_left m n) (Nat.dvd_lcm_right m n)
    (Nat.lcm_self _).symm

/-- `K2MN 1 1 k ≤ K2MN 2 2 k` (both cyclotomic parts are `ℚ`). -/
theorem K2MN_one_one_le_two_two {k : ℤ} (hk : k ≠ 0) : K2MN 1 1 k ≤ K2MN 2 2 k := by
  rw [K2MN, IntermediateField.adjoin_le_iff]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · have h1 : zeta2C (Nat.lcm 1 1) = 1 := by
      have := (zeta2C_prim (by norm_num : (1 : ℕ) ≠ 0)).pow_eq_one
      simpa using this
    rw [h1]
    exact one_mem _
  · have h4 : ((twoK 2 2 k : K2MN 2 2 k) : ℂ) ^ 2 = 2 := by
      change twoC 2 ^ 2 = 2
      exact twoC_pow (by norm_num : (2 : ℕ) ≠ 0)
    have h2 : twoC 1 = ((twoK 2 2 k : K2MN 2 2 k) : ℂ) ^ 2 := by
      rw [h4]
      simpa using twoC_pow (m := 1) (by norm_num : (1 : ℕ) ≠ 0)
    rw [h2]
    exact pow_mem (twoK 2 2 k).2 2
  · have h4 : ((kK 2 2 k : K2MN 2 2 k) : ℂ) ^ 2 = (k : ℂ) := by
      change kC 2 k ^ 2 = (k : ℂ)
      exact kC_pow (by norm_num : (2 : ℕ) ≠ 0) hk
    have h2 : kC 1 k = ((kK 2 2 k : K2MN 2 2 k) : ℂ) ^ 2 := by
      rw [h4]
      simpa using kC_pow (n := 1) (by norm_num : (1 : ℕ) ≠ 0) hk
    rw [h2]
    exact pow_mem (kK 2 2 k).2 2

/-! ## 5. General discriminant support -/

/-- Discriminant prime support shrinks along field inclusions
(`discr K ∣ discr L`). -/
theorem primeFactors_discr_subset_of_le {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    (NumberField.discr K).natAbs.primeFactors ⊆ (NumberField.discr L).natAbs.primeFactors :=
  Nat.primeFactors_mono (Int.natAbs_dvd_natAbs.mpr (NumberField.discr_dvd_discr K L))
    (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero L))

/-- **Prime divisors of `discr (K2MN m n k)` lie in `{2} ∪ pf(lcm m n) ∪ pf(k)`**:
reduce to `K2MN l l k`, `l = lcm m n`, where the tower argument applies
(`primeFactors_discr_K2MN_subset_of_two_le`), and transfer along the
inclusion by `discr K ∣ discr L`. -/
theorem primeFactors_discr_K2MN_subset {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {k : ℤ} (hk : k ≠ 0) [NumberField (K2MN m n k)] :
    (NumberField.discr (K2MN m n k)).natAbs.primeFactors ⊆
      {2} ∪ (Nat.lcm m n).primeFactors ∪ k.natAbs.primeFactors := by
  by_cases hl : Nat.lcm m n = 1
  · have hm1 : m = 1 := Nat.dvd_one.mp (hl ▸ Nat.dvd_lcm_left m n)
    have hn1 : n = 1 := Nat.dvd_one.mp (hl ▸ Nat.dvd_lcm_right m n)
    subst hm1
    subst hn1
    have hle : K2MN 1 1 k ≤ K2MN 2 2 k := K2MN_one_one_le_two_two hk
    haveI : NumberField (K2MN 2 2 k) := numberField_K2MN (by norm_num) (by norm_num) hk
    haveI : Algebra ↥(K2MN 1 1 k) ↥(K2MN 2 2 k) :=
      (Subalgebra.inclusion hle).toRingHom.toAlgebra
    have hdvd := primeFactors_discr_subset_of_le (K := ↥(K2MN 1 1 k)) (L := ↥(K2MN 2 2 k))
    have hmain := primeFactors_discr_K2MN_subset_of_two_le (m := 2) (n := 2)
      (by norm_num) (by norm_num) hk
    have hpf2 : Nat.primeFactors 2 = {2} := by
      simpa using Nat.primeFactors_prime_pow (p := 2) (k := 1) (by norm_num) Nat.prime_two
    exact hdvd.trans (by simpa [hpf2] using hmain)
  · have hl0 : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
    have hl2 : 2 ≤ Nat.lcm m n := by
      have hpos : 0 < Nat.lcm m n := Nat.pos_of_ne_zero hl0
      omega
    have hle : K2MN m n k ≤ K2MN (Nat.lcm m n) (Nat.lcm m n) k :=
      K2MN_le_K2MN_lcm hm hn k
    haveI : NumberField (K2MN (Nat.lcm m n) (Nat.lcm m n) k) :=
      numberField_K2MN hl0 hl0 hk
    haveI : Algebra ↥(K2MN m n k) ↥(K2MN (Nat.lcm m n) (Nat.lcm m n) k) :=
      (Subalgebra.inclusion hle).toRingHom.toAlgebra
    have hdvd := primeFactors_discr_subset_of_le (K := ↥(K2MN m n k))
      (L := ↥(K2MN (Nat.lcm m n) (Nat.lcm m n) k))
    have hmain := primeFactors_discr_K2MN_subset_of_two_le (m := Nat.lcm m n)
      (n := Nat.lcm m n) hl2 hl2 hk
    exact hdvd.trans (by simpa [Nat.lcm_self] using hmain)

/-! ## 6. From a per-level exception bound to the uniform budget -/

/-- **`UniformExcBoundTwo` from a logarithmic per-level bound.** If the
exception constants satisfy `C ℓ ≤ K·(1 + log ℓ)` at every prime level
`ℓ ≥ 3`, then the level sum is `O(√X log²X) = O(X/log²X)`:
`#levelRangeTwo X ≤ 2√X·logX` and `1 + log ℓ ≤ 3 log X` on the range. -/
theorem UniformExcBoundTwo_of_le_mul_log {C : ℕ → ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hC : ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ → (C ℓ : ℝ) ≤ K * (1 + Real.log (ℓ : ℝ))) :
    UniformExcBoundTwo C := by
  classical
  obtain ⟨X₁, hX₁⟩ := eventually_log_pow_le_sqrt172 (n := 4) (by norm_num)
    (ε' := 1 / (6 * K + 6)) (by positivity)
  refine ⟨1, one_pos, max X₁ 16, fun X hX => ?_⟩
  have hXX₁ : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX16 : 16 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hlog1, hlog4⟩ := hX₁ X hXX₁
  have hlogX : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hYpos : (0 : ℝ) < Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr hXpos) hlogX
  -- `√X·logX ≥ 1` on the range, hence its log is nonnegative
  have hY1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    have h4 : (4 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      have h : Real.sqrt 16 ≤ Real.sqrt (X : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hX16)
      have h16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [h16] at h
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
          mul_le_mul (by linarith) hlog1 (by norm_num) (by linarith)
  have hlogY0 : 0 ≤ 1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
    have := Real.log_nonneg hY1
    linarith
  -- `log(√X logX) ≤ 2 logX`
  have hlogY : Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
    rw [Real.log_mul (Real.sqrt_pos.mpr hXpos).ne' hlogX.ne', Real.log_sqrt hXpos.le]
    have hlt : Real.log (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
      have := Real.log_le_sub_one_of_pos hlogX
      linarith
    linarith
  -- `1 + log(√X logX) ≤ 3 logX`
  have hlogY3 : 1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) ≤
      3 * Real.log (X : ℝ) := by linarith
  -- per-level bound
  have hper : ∀ ℓ ∈ levelRangeTwo X,
      (C ℓ : ℝ) ≤ K * (1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) := by
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, hℓY⟩ := mem_levelRangeTwo.mp hℓ
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by
      exact_mod_cast (by omega : 0 < ℓ)
    have hlogℓ : Real.log (ℓ : ℝ) ≤ Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
      Real.log_le_log hℓpos hℓY
    calc (C ℓ : ℝ) ≤ K * (1 + Real.log (ℓ : ℝ)) := hC ℓ hℓp h3
      _ ≤ K * (1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hK
          linarith
  -- summed bound
  have hsum : (∑ ℓ ∈ levelRangeTwo X, (C ℓ : ℝ)) ≤
      6 * K * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    calc (∑ ℓ ∈ levelRangeTwo X, (C ℓ : ℝ))
        ≤ ∑ _ℓ ∈ levelRangeTwo X,
            K * (1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) :=
          Finset.sum_le_sum hper
      _ = ((levelRangeTwo X).card : ℝ) *
            (K * (1 + Real.log (Real.sqrt (X : ℝ) * Real.log (X : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) * (K * (3 * Real.log (X : ℝ))) := by
          apply mul_le_mul _ _ _ (by positivity)
          · have hlr : levelRangeTwo X = levelRange169 X := rfl
            rw [hlr]
            exact card_levelRange169_le X hX16
          · apply mul_le_mul_of_nonneg_left _ hK
            linarith
          · exact mul_nonneg hK hlogY0
      _ = 6 * K * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
  -- the log-power gain
  have hkey : 6 * K * (Real.log (X : ℝ)) ^ 4 ≤ Real.sqrt (X : ℝ) := by
    have h1 : 6 * K * (Real.log (X : ℝ)) ^ 4 ≤
        6 * K * ((1 / (6 * K + 6)) * Real.sqrt (X : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog4 (by positivity)
    have h2 : 6 * K * ((1 / (6 * K + 6)) * Real.sqrt (X : ℝ)) ≤ Real.sqrt (X : ℝ) := by
      rw [← mul_assoc, mul_one_div]
      have h3 : 6 * K / (6 * K + 6) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      calc 6 * K / (6 * K + 6) * Real.sqrt (X : ℝ)
          ≤ 1 * Real.sqrt (X : ℝ) :=
            mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
        _ = Real.sqrt (X : ℝ) := one_mul _
    linarith
  -- final division
  have hfin : 6 * K * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤
      (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hlogX 2)]
    calc 6 * K * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 *
          (Real.log (X : ℝ)) ^ 2
        = Real.sqrt (X : ℝ) * (6 * K * (Real.log (X : ℝ)) ^ 4) := by ring
      _ ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_left hkey (Real.sqrt_nonneg _)
      _ = (X : ℝ) := Real.mul_self_sqrt hXpos.le
  simpa using le_trans hsum hfin

end ProofGen.Erdos479

