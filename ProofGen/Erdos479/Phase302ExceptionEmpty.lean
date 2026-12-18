module

public import ProofGen.Erdos479.Phase281UniformSplitBridge
public import ProofGen.Erdos479.Phase128SplitChar
public import ProofGen.Erdos479.Phase59Cyclotomic
public import ProofGen.Erdos479.Phase45Isolation
public import Mathlib.Data.Nat.MaxPrimeFac

/-!
# Erdős Problem 479: Phase 302 — the exception conjuncts are empty

The named hypothesis `PerLevelKummerDevFour k`
(`Phase281UniformSplitBridge.lean`) bounds the sum of six nonnegative
terms, two of which are the exceptional split counts
`#(split(M4 ℓ k) ∩ E4' ℓ k)` and `#(split(Mk ℓ k) ∩ Ek' ℓ k)`.
Phase 291 bounded these counts by `(4 + ω(k)) · X / (ℓ² log X)` on the
bounded range `ℓ ≤ levelCut172 X`, using only the cardinal bounds
`card_E4'_add_card_Ek'_le` and the scale fact `1 ≤ X/(ℓ² log X)`.

This phase improves the two exception conjuncts to *empty* intersections
on the full range (no restriction `ℓ ≤ levelCut172 X`):

- `card_splitPrimesLe_inter_E4'_eq_zero`: for `k ≠ 0`, the `M4` count is
  exactly `0`;
- `card_splitPrimesLe_inter_Ek'_eq_zero_of_maxPrimeFac_lt`: for `k ≠ 0`
  with `maxPrimeFac k.natAbs < ℓ`, the `Mk` count is exactly `0`.

The mechanism is the unconditional inclusion of the explicit exception
sets, `E4' ⊆ {2, ℓ}` and `Ek' ⊆ {2, ℓ} ∪ pf(k)`
(`Phase97ExplicitConductor.lean:872,894`), together with the fact that
neither `2` nor `ℓ` splits completely in the one-step subfields:

- at `p = ℓ` the cyclotomic base `Fcyc = ℚ(ζ_{2ℓ})` is ramified,
  `e = ℓ - 1 ≥ 2` (`IsCyclotomicExtension.Rat.ramificationIdx_eq` with
  `2ℓ = ℓ · 2`), and `e = 1` would descend along the tower
  `Fcyc ⊆ M4` (`ramificationIdx_eq_one_and_eq_one_of_tower`);
- at `p = 2` the cyclotomic base has inertia degree
  `f = orderOf (2 : ZMod ℓ) ≠ 1` (`...inertiaDeg_eq` with `2ℓ = 2 · ℓ`),
  and `f = 1` would descend along the tower
  (`inertiaDeg_eq_one_and_eq_one_of_tower`);
- a further prime `p ∈ pf(k)` can only split in `Mk` if it splits in
  `Fcyc`, which forces `2ℓ ∣ p - 1`, hence `p ≥ 2ℓ + 1 > ℓ`; under
  `maxPrimeFac k.natAbs < ℓ` this is impossible.

These results improve the exception terms of the per-level split target
on the full range. They do **not** prove `PerLevelKummerDevFour`: the AP
and Kummer terms remain open, and no infinitude is claimed.
Erdős 479 remains **OPEN**.
-/

-- `haveI` is used deliberately to install local instances (factorisation
-- witnesses, cyclotomic extensions); the style linter's `have` preference
-- does not apply to instance binders in this file.
set_option linter.style.haveILetI false
-- Some cyclotomic hypotheses (`hℓ : ℓ.Prime`) are kept for statement
-- uniformity even where a proof only needs `3 ≤ ℓ`.
set_option linter.unusedVariables false

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## Elementary order fact -/

/-- For a prime `ℓ ≥ 3`, the class of `2` in `ZMod ℓ` has order `≠ 1`
(indeed `orderOf (2 : ZMod ℓ) = 1` would force `ℓ ∣ 1`). -/
theorem orderOf_two_zmod_ne_one {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    orderOf (2 : ZMod ℓ) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod ℓ) = 1 := orderOf_eq_one_iff.mp h
  haveI : Fact (1 < ℓ) := ⟨by omega⟩
  have hv := congrArg ZMod.val h2
  rw [ZMod.val_ofNat, ZMod.val_one] at hv
  have h2' : 2 % ℓ = 2 := Nat.mod_eq_of_lt (by omega)
  omega

/-! ## Cyclotomic `e`/`f` at the two exceptional primes in `Fcyc` -/

/-- **Inertia degree at `2` in `Fcyc`.**  For `2 ∤ ℓ` and
`Fcyc m n k = ℚ(ζ_{2ℓ})`, the inertia degree of `2` is
`orderOf (2 : ZMod ℓ)` (Mathlib cyclotomic formula with `2ℓ = 2 · ℓ`). -/
theorem fcyc_inertiaDeg_two_of_lcm {m n ℓ : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (hN : Nat.lcm m n = ℓ) (k : ℤ)
    (𝔓 : Ideal (𝓞 (Fcyc m n k))) [𝔓.IsPrime]
    [𝔓.LiesOver (Ideal.span {(2 : ℤ)})] :
    𝔓.inertiaDeg ℤ = orderOf (2 : ZMod ℓ) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : IsCyclotomicExtension {2 * ℓ} ℚ (Fcyc m n k) := by
    have h := isCyclotomicExtension_fcyc (m := m) (n := n) hm hn k
    rwa [hN] at h
  have hm2 : ¬ 2 ∣ ℓ := by
    intro h
    have h2 : ℓ = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓ).mp h).symm
    omega
  exact IsCyclotomicExtension.Rat.inertiaDeg_eq (n := 2 * ℓ) (m := ℓ) (p := 2) (k := 0)
    (K := Fcyc m n k) (P := 𝔓) (by ring) hm2

/-- **Ramification index at `ℓ` in `Fcyc`.**  For `Fcyc m n k = ℚ(ζ_{2ℓ})`,
the ramification index of `ℓ` is `ℓ - 1` (Mathlib cyclotomic formula with
`2ℓ = ℓ · 2`). -/
theorem fcyc_ramificationIdx_ell_of_lcm {m n ℓ : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (hN : Nat.lcm m n = ℓ) (k : ℤ)
    (𝔓 : Ideal (𝓞 (Fcyc m n k))) [𝔓.IsPrime]
    [𝔓.LiesOver (Ideal.span {(ℓ : ℤ)})] :
    𝔓.ramificationIdx ℤ = ℓ - 1 := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  haveI : IsCyclotomicExtension {2 * ℓ} ℚ (Fcyc m n k) := by
    have h := isCyclotomicExtension_fcyc (m := m) (n := n) hm hn k
    rwa [hN] at h
  have hm2 : ¬ ℓ ∣ 2 := by
    intro h
    have hle := Nat.le_of_dvd (by norm_num) h
    omega
  have h : 𝔓.ramificationIdx ℤ = ℓ ^ 0 * (ℓ - 1) :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq (n := 2 * ℓ) (m := 2) (p := ℓ) (k := 0)
      (K := Fcyc m n k) (P := 𝔓) (by rw [pow_one]; ring) hm2
  simpa using h

/-! ## `2` and `ℓ` do not split completely in `M4` -/

/-- **`2` does not split completely in `M4 ℓ k`.**  The cyclotomic base
has inertia degree `orderOf (2 : ZMod ℓ) ≠ 1`, which descends along the
tower `Fcyc ⊆ M4`. -/
theorem not_splitCompletely_M4_two {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (k : ℤ) :
    ¬ splitCompletely (M4 ℓ k) 2 := by
  intro hs
  obtain ⟨-, hall⟩ := hs
  haveI : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by norm_num)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_two)).isMaximal (by norm_num)
  obtain ⟨Q, hQmax, hQlie⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (M4 ℓ k)) (Ideal.span {(2 : ℤ)})
  haveI := hQmax
  haveI := hQlie
  have hmem : (2 : 𝓞 (M4 ℓ k)) ∈ Q :=
    (mem_liesOver_span_iff (M4 ℓ k) Nat.prime_two hQmax.isPrime).mp hQlie
  obtain ⟨-, hfQ⟩ := hall Q hQmax.isPrime hmem
  have hfchain := inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc ℓ 1 k)
    (E := M4 ℓ k) (p := 2) Q hfQ
  have hfcyc : (Q.under (𝓞 (Fcyc ℓ 1 k))).inertiaDeg ℤ = orderOf (2 : ZMod ℓ) :=
    fcyc_inertiaDeg_two_of_lcm hℓ.pos.ne' one_ne_zero hℓ h3 (by rw [Nat.lcm_one_right]) k _
  rw [hfcyc] at hfchain
  exact orderOf_two_zmod_ne_one hℓ h3 hfchain.1

/-- **`ℓ` does not split completely in `M4 ℓ k`.**  The cyclotomic base
is ramified at `ℓ` with index `ℓ - 1 ≥ 2`, which descends along the tower
`Fcyc ⊆ M4`. -/
theorem not_splitCompletely_M4_ell {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (k : ℤ) :
    ¬ splitCompletely (M4 ℓ k) ℓ := by
  intro hs
  obtain ⟨-, hall⟩ := hs
  haveI : (Ideal.span {(ℓ : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hℓ.pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp hℓ)).isMaximal (by simp [hℓ.pos.ne'])
  obtain ⟨Q, hQmax, hQlie⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (M4 ℓ k)) (Ideal.span {(ℓ : ℤ)})
  haveI := hQmax
  haveI := hQlie
  have hmem : (ℓ : 𝓞 (M4 ℓ k)) ∈ Q :=
    (mem_liesOver_span_iff (M4 ℓ k) hℓ hQmax.isPrime).mp hQlie
  obtain ⟨heQ, -⟩ := hall Q hQmax.isPrime hmem
  have hechain := ramificationIdx_eq_one_and_eq_one_of_tower (F := Fcyc ℓ 1 k)
    (E := M4 ℓ k) (p := ℓ) Q heQ
  have hecyc : (Q.under (𝓞 (Fcyc ℓ 1 k))).ramificationIdx ℤ = ℓ - 1 :=
    fcyc_ramificationIdx_ell_of_lcm hℓ.pos.ne' one_ne_zero hℓ h3 (by rw [Nat.lcm_one_right]) k _
  rw [hecyc] at hechain
  have hne : ℓ - 1 ≠ 1 := by omega
  exact hne hechain.1

/-! ## The `M4` exception conjunct is empty -/

/-- **Exception conjunct for `M4` (Phase 302).**  For `k ≠ 0`, the
exceptional split count is exactly zero on the full range:
`E4' ⊆ {2, ℓ}` and neither `2` nor `ℓ` splits completely in `M4 ℓ k`.
This improves Phase 291's `(4 + ω(k)) · X / (ℓ² log X)` bound (proved only
on `ℓ ≤ levelCut172 X`) to an exact zero, with no range restriction. -/
theorem card_splitPrimesLe_inter_E4'_eq_zero {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    ((splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k).card : ℝ) = 0 := by
  have hempty : splitPrimesLe (M4 ℓ k) X ∩ E4' ℓ k = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Finset.mem_inter] at hp
    obtain ⟨hps, hpE⟩ := hp
    obtain ⟨-, hpprime, hpsplit⟩ := Finset.mem_filter.mp hps
    have hp2ℓ : p ∈ ({2, ℓ} : Finset ℕ) := E4'_subset hℓ hk hpE
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp2ℓ
    rcases hp2ℓ with rfl | rfl
    · exact not_splitCompletely_M4_two hℓ h3 k hpsplit
    · exact not_splitCompletely_M4_ell hℓ h3 k hpsplit
  rw [hempty]
  simp

/-! ## `2` and `ℓ` do not split completely in `Mk` -/

/-- **`2` does not split completely in `Mk ℓ k`** (same cyclotomic
inertia-degree argument as for `M4`). -/
theorem not_splitCompletely_Mk_two {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (k : ℤ) :
    ¬ splitCompletely (Mk ℓ k) 2 := by
  intro hs
  obtain ⟨-, hall⟩ := hs
  haveI : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by norm_num)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_two)).isMaximal (by norm_num)
  obtain ⟨Q, hQmax, hQlie⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (Mk ℓ k)) (Ideal.span {(2 : ℤ)})
  haveI := hQmax
  haveI := hQlie
  have hmem : (2 : 𝓞 (Mk ℓ k)) ∈ Q :=
    (mem_liesOver_span_iff (Mk ℓ k) Nat.prime_two hQmax.isPrime).mp hQlie
  obtain ⟨-, hfQ⟩ := hall Q hQmax.isPrime hmem
  have hfchain := inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc 1 ℓ k)
    (E := Mk ℓ k) (p := 2) Q hfQ
  have hfcyc : (Q.under (𝓞 (Fcyc 1 ℓ k))).inertiaDeg ℤ = orderOf (2 : ZMod ℓ) :=
    fcyc_inertiaDeg_two_of_lcm one_ne_zero hℓ.pos.ne' hℓ h3 (by rw [Nat.lcm_one_left]) k _
  rw [hfcyc] at hfchain
  exact orderOf_two_zmod_ne_one hℓ h3 hfchain.1

/-- **`ℓ` does not split completely in `Mk ℓ k`** (same ramification
argument as for `M4`). -/
theorem not_splitCompletely_Mk_ell {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (k : ℤ) :
    ¬ splitCompletely (Mk ℓ k) ℓ := by
  intro hs
  obtain ⟨-, hall⟩ := hs
  haveI : (Ideal.span {(ℓ : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hℓ.pos.ne')).mpr
      (Nat.prime_iff_prime_int.mp hℓ)).isMaximal (by simp [hℓ.pos.ne'])
  obtain ⟨Q, hQmax, hQlie⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (Mk ℓ k)) (Ideal.span {(ℓ : ℤ)})
  haveI := hQmax
  haveI := hQlie
  have hmem : (ℓ : 𝓞 (Mk ℓ k)) ∈ Q :=
    (mem_liesOver_span_iff (Mk ℓ k) hℓ hQmax.isPrime).mp hQlie
  obtain ⟨heQ, -⟩ := hall Q hQmax.isPrime hmem
  have hechain := ramificationIdx_eq_one_and_eq_one_of_tower (F := Fcyc 1 ℓ k)
    (E := Mk ℓ k) (p := ℓ) Q heQ
  have hecyc : (Q.under (𝓞 (Fcyc 1 ℓ k))).ramificationIdx ℤ = ℓ - 1 :=
    fcyc_ramificationIdx_ell_of_lcm one_ne_zero hℓ.pos.ne' hℓ h3 (by rw [Nat.lcm_one_left]) k _
  rw [hecyc] at hechain
  have hne : ℓ - 1 ≠ 1 := by omega
  exact hne hechain.1

/-! ## Splitting in `Mk` descends to `Fcyc` -/

/-- **Tower descent for `Mk`.**  If `Mk ℓ k` splits completely at `p`,
then every prime of `Fcyc = ℚ(ζ_{2ℓ})` above `p` has `e = f = 1`. -/
theorem fcyc_split_of_Mk_split {ℓ p : ℕ} (hℓ : Nat.Prime ℓ) (hp : p.Prime) (k : ℤ)
    (hs : splitCompletely (Mk ℓ k) p) :
    ∀ 𝔓 : Ideal (𝓞 (Fcyc 1 ℓ k)), 𝔓.IsPrime →
      𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
      𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 := by
  intro 𝔓 hprime hlie
  haveI := hprime
  haveI := hlie
  have hspan_ne : (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    intro h
    have h0 : (p : ℤ) = 0 := Ideal.span_singleton_eq_bot.mp h
    have hp0 : p = 0 := by exact_mod_cast h0
    exact hp.pos.ne' hp0
  have h𝔓ne : 𝔓 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hspan_ne 𝔓
  haveI : 𝔓.IsMaximal := hprime.isMaximal h𝔓ne
  obtain ⟨Q, hQmax, hQlie⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (Mk ℓ k)) 𝔓
  haveI := hQmax
  haveI := hQlie
  haveI hQspan : Q.LiesOver (Ideal.span {(p : ℤ)}) :=
    Ideal.LiesOver.trans Q 𝔓 (Ideal.span {(p : ℤ)})
  have hmem : (p : 𝓞 (Mk ℓ k)) ∈ Q :=
    (mem_liesOver_span_iff (Mk ℓ k) hp hQmax.isPrime).mp hQspan
  obtain ⟨heQ, hfQ⟩ := hs.2 Q hQmax.isPrime hmem
  have hfchain := inertiaDeg_eq_one_and_eq_one_of_tower (F := Fcyc 1 ℓ k)
    (E := Mk ℓ k) (p := p) Q hfQ
  have hechain := ramificationIdx_eq_one_and_eq_one_of_tower (F := Fcyc 1 ℓ k)
    (E := Mk ℓ k) (p := p) Q heQ
  have hunder : Q.under (𝓞 (Fcyc 1 ℓ k)) = 𝔓 := hQlie.over.symm
  rw [hunder] at hfchain hechain
  exact ⟨hechain.1, hfchain.1⟩

/-! ## The `Mk` exception conjunct is empty -/

/-- **Exception conjunct for `Mk` (Phase 302).**  For `k ≠ 0` with
`maxPrimeFac k.natAbs < ℓ`, the exceptional split count is exactly zero
on the full range.  Indeed `Ek' ⊆ {2, ℓ} ∪ pf(k)`: `2` and `ℓ` do not
split, and a prime `p ∈ pf(k)` that split in `Mk` would split in
`Fcyc = ℚ(ζ_{2ℓ})`, forcing `2ℓ ∣ p - 1`, hence `p ≥ 2ℓ + 1 > ℓ`,
contradicting `p ≤ maxPrimeFac k.natAbs < ℓ`. -/
theorem card_splitPrimesLe_inter_Ek'_eq_zero_of_maxPrimeFac_lt {ℓ : ℕ} (hℓ : ℓ.Prime)
    (h3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) (hk' : Nat.maxPrimeFac k.natAbs < ℓ) (X : ℕ) :
    ((splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k).card : ℝ) = 0 := by
  have hempty : splitPrimesLe (Mk ℓ k) X ∩ Ek' ℓ k = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Finset.mem_inter] at hp
    obtain ⟨hps, hpE⟩ := hp
    obtain ⟨hIoc, hpprime, hpsplit⟩ := Finset.mem_filter.mp hps
    have hpk : p ∈ ({2, ℓ} ∪ k.natAbs.primeFactors : Finset ℕ) := Ek'_subset hℓ hk hpE
    rcases Finset.mem_union.mp hpk with hp2ℓ | hpf
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp2ℓ
      rcases hp2ℓ with rfl | rfl
      · exact not_splitCompletely_Mk_two hℓ h3 k hpsplit
      · exact not_splitCompletely_Mk_ell hℓ h3 k hpsplit
    · -- `p ∈ pf(k)`, hence `p < ℓ`
      have hpprime' : p.Prime := Nat.prime_of_mem_primeFactors hpf
      have hp_dvd : p ∣ k.natAbs := Nat.dvd_of_mem_primeFactors hpf
      have hk0 : k.natAbs ≠ 0 := (Nat.mem_primeFactors.mp hpf).2.2
      have hple : p ≤ Nat.maxPrimeFac k.natAbs := Nat.le_maxPrimeFac hk0 hpprime' hp_dvd
      have hplt : p < ℓ := lt_of_le_of_lt hple hk'
      by_cases hp2 : p = 2
      · subst hp2
        exact not_splitCompletely_Mk_two hℓ h3 k hpsplit
      · -- `p ∤ 2ℓ`, so splitting in `Mk` forces splitting in `Fcyc`
        have hpN : ¬ p ∣ 2 * Nat.lcm 1 ℓ := by
          have hlcm : Nat.lcm 1 ℓ = ℓ := by simp
          rw [hlcm]
          intro h
          rcases hpprime'.dvd_mul.mp h with h2 | hell
          · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpprime' Nat.prime_two).mp h2)
          · exact (by omega : p ≠ ℓ) ((Nat.prime_dvd_prime_iff_eq hpprime' hℓ).mp hell)
        have hall : ∀ 𝔓 : Ideal (𝓞 (Fcyc 1 ℓ k)), 𝔓.IsPrime →
            𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
            𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 :=
          fcyc_split_of_Mk_split hℓ hpprime' k hpsplit
        have h2l : 2 * ℓ ∣ p - 1 := by
          have h := (forall_ramificationInertia_fcyc_iff (m := 1) (n := ℓ) (k := k)
            one_ne_zero hℓ.pos.ne' hpprime' hpN).mp hall
          simpa using h
        have hpos : 0 < p - 1 := by have := hpprime'.two_le; omega
        have hle : 2 * ℓ ≤ p - 1 := Nat.le_of_dvd hpos h2l
        omega
  rw [hempty]
  simp

end ProofGen.Erdos479
