module

public import ProofGen.Erdos479.Phase97ExplicitConductor

/-!
# Erdős Problem 479: Phase 128 — Elementary Split Characterization

Gate G128: rephrase the one-step subfield splitting criteria for

- `M4 ℓ k = ℚ(ζ_{2ℓ}, 4^{1/(2ℓ)})` (the `Falpha` of `K_{ℓ,1}`, Phase 95), and
- `Mk ℓ k = ℚ(ζ_{2ℓ}, k^{1/(2ℓ)})` (one Kummer step over `Fcyc` inside
  `K_{1,ℓ}`, Phase 95),

in the elementary shape

  split completely  ↔  `2ℓ ∣ p - 1 ∧ a^{(p-1)/(2ℓ)} = 1`   (`a = 4` resp. `a = k`),

and in the `splitPrimesLe` membership shape consumed downstream.

**Existing infrastructure reused (no new Kummer theory).**

- Phase 60 (`splitCompletely_KMN_iff_level`, `levelPred`) is the two-step
  `K_{m,n}` criterion.  It is *not* needed here: Phase 95 already proved
  the one-step adaptations directly (`splitCompletely_M4_iff` outside
  `E4 ℓ k`, `splitCompletely_Mk_iff` outside `Ek ℓ k`), and Phase 97
  reproved them with explicit discriminant conductors
  (`splitCompletely_M4_iff'`, `splitCompletely_Mk_iff'`, outside the
  primed exception finsets `E4' ℓ k` / `Ek' ℓ k`, together with the
  bridges `card_bad4SetFour'_le` / `card_badkSetFour'_le`).  This file
  consumes the Phase 97 primed forms.
- The Phase 95/97 forms use `ℓ ∣ (p-1)/2 ∧ a^{((p-1)/2)/ℓ} = 1`.
  For odd `p` this is equivalent to the `2ℓ ∣ p-1` form above:
  `((p-1)/2)/ℓ = (p-1)/(2ℓ)` by `Nat.div_div_eq_div_mul`, and
  `ℓ ∣ (p-1)/2 ↔ 2ℓ ∣ p-1` when `2 ∣ p-1` (`dvd_div_two_iff_two_mul_dvd`).
  Oddness follows from `p ∉ E4' ℓ k` (resp. `Ek'`), since `2` lies in
  both exception finsets (`two_mem_E4prime`, `two_mem_Ekprime`).
- The exception hypotheses are exactly `p ∉ E4' ℓ k` / `p ∉ Ek' ℓ k`
  (prime divisors of `2ℓ · |Norm discrConductor| · |discr|` resp.
  `· |k|`), matching Phase 97.  No separate coprimality hypotheses
  (`p ∤ discr`, `p ∤ |Norm conductor|`) are needed: they are bundled
  into `E4'`/`Ek'`.  For `Mk`, `Ek'` contains the prime divisors of
  `|k|`, so `p ∉ Ek' ℓ k` also excludes `(k : ZMod p) = 0`.
- Since Phase 97 gives `E4' ℓ k ⊆ {2, ℓ}` and
  `Ek' ℓ k ⊆ {2, ℓ} ∪ pf(k)` unconditionally (`E4'_subset`,
  `Ek'_subset`), the `_of_ne` corollaries below also give the
  elementary exception form: for `M4`, `p ≠ 2 ∧ p ≠ ℓ` suffices; for
  `Mk`, additionally `¬ p ∣ k.natAbs`.
- Hypotheses are exactly those of the Phase 97 sources: `ℓ` prime
  (no `3 ≤ ℓ` is needed for these characterizations, though
  downstream applications impose it) and `k ≠ 0`.

Deliverables: `splitCompletely_M4_iff_twoMul`, `splitCompletely_Mk_iff_twoMul`,
their `splitPrimesLe`-membership forms, the `orderOf` rephrasings
(via `orderOf_dvd_iff_pow_eq_one`), and the `_of_ne` corollaries.
Both directions of every iff are proved.  No infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-- Arithmetic conversion: for `2 ∣ p - 1`, `ℓ ∣ (p-1)/2` iff
`2ℓ ∣ p - 1`. -/
theorem dvd_div_two_iff_two_mul_dvd {ℓ p : ℕ} (h2 : 2 ∣ p - 1) :
    (ℓ ∣ (p - 1) / 2 ↔ 2 * ℓ ∣ p - 1) := by
  have ht : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' h2
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    calc p - 1 = 2 * ((p - 1) / 2) := ht.symm
      _ = 2 * (ℓ * c) := by rw [hc]
      _ = (2 * ℓ) * c := by ring
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    exact Nat.mul_left_cancel (by norm_num : (0 : ℕ) < 2) (by rw [ht, hc]; ring)

/-- The prime `2` lies in `E4' ℓ k` (it divides the `2ℓ` factor of
the exception integer, which is nonzero for prime `ℓ`). -/
theorem two_mem_E4prime {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℤ) :
    2 ∈ E4' ℓ k := by
  rw [E4', Nat.mem_primeFactors]
  refine ⟨Nat.prime_two, ?_, excInt4'_ne_zero hℓ.pos.ne' k⟩
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 ℓ) _) _

/-- The prime `2` lies in `Ek' ℓ k` (for `k ≠ 0`). -/
theorem two_mem_Ekprime {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    2 ∈ Ek' ℓ k := by
  rw [Ek', Nat.mem_primeFactors]
  refine ⟨Nat.prime_two, ?_, excIntk'_ne_zero hℓ.pos.ne' hk⟩
  exact dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 ℓ) _) _) _

/-- **Elementary split characterization for `M4`.** Outside the
Phase 97 exception finset `E4' ℓ k`, `M4 ℓ k = ℚ(ζ_{2ℓ}, 4^{1/(2ℓ)})`
splits completely at the prime `p` iff `2ℓ ∣ p - 1` and
`4^{(p-1)/(2ℓ)} = 1` in `ZMod p`.  Conversion of
`splitCompletely_M4_iff'` (Phase 97). -/
theorem splitCompletely_M4_iff_twoMul {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {p : ℕ} (hp : p.Prime) (hpE : p ∉ E4' ℓ k) :
    splitCompletely (M4 ℓ k) p ↔
      2 * ℓ ∣ p - 1 ∧ (4 : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hpE (two_mem_E4prime hℓ k)
  have h2dvd : 2 ∣ p - 1 := by
    obtain ⟨c, hc⟩ := hp.odd_of_ne_two hp2
    exact ⟨c, by omega⟩
  have hold := splitCompletely_M4_iff' hℓ hk p hp hpE
  rw [hold]
  constructor
  · rintro ⟨h1, h2⟩
    rw [Nat.div_div_eq_div_mul] at h2
    exact ⟨(dvd_div_two_iff_two_mul_dvd h2dvd).mp h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(dvd_div_two_iff_two_mul_dvd h2dvd).mpr h1, ?_⟩
    rw [Nat.div_div_eq_div_mul]
    exact h2

/-- **Elementary split characterization for `Mk`.** Outside the
Phase 97 exception finset `Ek' ℓ k`, `Mk ℓ k = ℚ(ζ_{2ℓ}, k^{1/(2ℓ)})`
splits completely at the prime `p` iff `2ℓ ∣ p - 1` and
`k^{(p-1)/(2ℓ)} = 1` in `ZMod p`.  Conversion of
`splitCompletely_Mk_iff'` (Phase 97); no separate hypothesis
`p ∤ k` is needed, since `Ek'` contains the prime divisors of `|k|`. -/
theorem splitCompletely_Mk_iff_twoMul {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {p : ℕ} (hp : p.Prime) (hpE : p ∉ Ek' ℓ k) :
    splitCompletely (Mk ℓ k) p ↔
      2 * ℓ ∣ p - 1 ∧ (k : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hpE (two_mem_Ekprime hℓ hk)
  have h2dvd : 2 ∣ p - 1 := by
    obtain ⟨c, hc⟩ := hp.odd_of_ne_two hp2
    exact ⟨c, by omega⟩
  have hold := splitCompletely_Mk_iff' hℓ hk p hp hpE
  rw [hold]
  constructor
  · rintro ⟨h1, h2⟩
    rw [Nat.div_div_eq_div_mul] at h2
    exact ⟨(dvd_div_two_iff_two_mul_dvd h2dvd).mp h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(dvd_div_two_iff_two_mul_dvd h2dvd).mpr h1, ?_⟩
    rw [Nat.div_div_eq_div_mul]
    exact h2

/-- **Membership form for `M4`.** Outside `E4' ℓ k`, membership in
`splitPrimesLe (M4 ℓ k) X` is the elementary condition
`p.Prime ∧ p ≤ X ∧ 2ℓ ∣ p - 1 ∧ 4^{(p-1)/(2ℓ)} = 1`. -/
theorem mem_splitPrimesLe_M4_iff {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {X p : ℕ} (hpE : p ∉ E4' ℓ k) :
    p ∈ splitPrimesLe (M4 ℓ k) X ↔
      p.Prime ∧ p ≤ X ∧ 2 * ℓ ∣ p - 1 ∧ (4 : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 := by
  constructor
  · intro hm
    have hm' : p ∈ (Finset.Ioc 0 X).filter
        (fun p => p.Prime ∧ splitCompletely (M4 ℓ k) p) := hm
    obtain ⟨hmem, hp, hsplit⟩ := Finset.mem_filter.mp hm'
    have hpX : p ≤ X := (Finset.mem_Ioc.mp hmem).2
    obtain ⟨h1, h2⟩ := (splitCompletely_M4_iff_twoMul hℓ hk hp hpE).mp hsplit
    exact ⟨hp, hpX, h1, h2⟩
  · rintro ⟨hp, hpX, h1, h2⟩
    have hsplit := (splitCompletely_M4_iff_twoMul hℓ hk hp hpE).mpr ⟨h1, h2⟩
    have hm' : p ∈ (Finset.Ioc 0 X).filter
        (fun p => p.Prime ∧ splitCompletely (M4 ℓ k) p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.pos, hpX⟩, hp, hsplit⟩
    exact hm'

/-- **Membership form for `Mk`.** Outside `Ek' ℓ k`, membership in
`splitPrimesLe (Mk ℓ k) X` is the elementary condition
`p.Prime ∧ p ≤ X ∧ 2ℓ ∣ p - 1 ∧ k^{(p-1)/(2ℓ)} = 1`. -/
theorem mem_splitPrimesLe_Mk_iff {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {X p : ℕ} (hpE : p ∉ Ek' ℓ k) :
    p ∈ splitPrimesLe (Mk ℓ k) X ↔
      p.Prime ∧ p ≤ X ∧ 2 * ℓ ∣ p - 1 ∧ (k : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 := by
  constructor
  · intro hm
    have hm' : p ∈ (Finset.Ioc 0 X).filter
        (fun p => p.Prime ∧ splitCompletely (Mk ℓ k) p) := hm
    obtain ⟨hmem, hp, hsplit⟩ := Finset.mem_filter.mp hm'
    have hpX : p ≤ X := (Finset.mem_Ioc.mp hmem).2
    obtain ⟨h1, h2⟩ := (splitCompletely_Mk_iff_twoMul hℓ hk hp hpE).mp hsplit
    exact ⟨hp, hpX, h1, h2⟩
  · rintro ⟨hp, hpX, h1, h2⟩
    have hsplit := (splitCompletely_Mk_iff_twoMul hℓ hk hp hpE).mpr ⟨h1, h2⟩
    have hm' : p ∈ (Finset.Ioc 0 X).filter
        (fun p => p.Prime ∧ splitCompletely (Mk ℓ k) p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.pos, hpX⟩, hp, hsplit⟩
    exact hm'

/-- **`orderOf` rephrasing for `M4`.** Outside `E4' ℓ k`,
`M4 ℓ k` splits completely at `p` iff `2ℓ ∣ p - 1` and
`orderOf (4 : ZMod p) ∣ (p-1)/(2ℓ)`. -/
theorem splitCompletely_M4_iff_orderOf {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {p : ℕ} (hp : p.Prime) (hpE : p ∉ E4' ℓ k) :
    splitCompletely (M4 ℓ k) p ↔
      2 * ℓ ∣ p - 1 ∧ orderOf (4 : ZMod p) ∣ (p - 1) / (2 * ℓ) := by
  rw [splitCompletely_M4_iff_twoMul hℓ hk hp hpE]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, orderOf_dvd_iff_pow_eq_one.mpr h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, orderOf_dvd_iff_pow_eq_one.mp h2⟩

/-- **`orderOf` rephrasing for `Mk`.** Outside `Ek' ℓ k`,
`Mk ℓ k` splits completely at `p` iff `2ℓ ∣ p - 1` and
`orderOf (k : ZMod p) ∣ (p-1)/(2ℓ)`. -/
theorem splitCompletely_Mk_iff_orderOf {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {p : ℕ} (hp : p.Prime) (hpE : p ∉ Ek' ℓ k) :
    splitCompletely (Mk ℓ k) p ↔
      2 * ℓ ∣ p - 1 ∧ orderOf (k : ZMod p) ∣ (p - 1) / (2 * ℓ) := by
  rw [splitCompletely_Mk_iff_twoMul hℓ hk hp hpE]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, orderOf_dvd_iff_pow_eq_one.mpr h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, orderOf_dvd_iff_pow_eq_one.mp h2⟩

/-- **`orderOf` membership form for `M4`.** Outside `E4' ℓ k`,
membership in `splitPrimesLe (M4 ℓ k) X` is
`p.Prime ∧ p ≤ X ∧ 2ℓ ∣ p - 1 ∧ orderOf (4 : ZMod p) ∣ (p-1)/(2ℓ)`. -/
theorem mem_splitPrimesLe_M4_iff_orderOf {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {X p : ℕ} (hpE : p ∉ E4' ℓ k) :
    p ∈ splitPrimesLe (M4 ℓ k) X ↔
      p.Prime ∧ p ≤ X ∧ 2 * ℓ ∣ p - 1 ∧
        orderOf (4 : ZMod p) ∣ (p - 1) / (2 * ℓ) := by
  rw [mem_splitPrimesLe_M4_iff hℓ hk hpE]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, orderOf_dvd_iff_pow_eq_one.mpr h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, orderOf_dvd_iff_pow_eq_one.mp h4⟩

/-- **`orderOf` membership form for `Mk`.** Outside `Ek' ℓ k`,
membership in `splitPrimesLe (Mk ℓ k) X` is
`p.Prime ∧ p ≤ X ∧ 2ℓ ∣ p - 1 ∧ orderOf (k : ZMod p) ∣ (p-1)/(2ℓ)`. -/
theorem mem_splitPrimesLe_Mk_iff_orderOf {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {X p : ℕ} (hpE : p ∉ Ek' ℓ k) :
    p ∈ splitPrimesLe (Mk ℓ k) X ↔
      p.Prime ∧ p ≤ X ∧ 2 * ℓ ∣ p - 1 ∧
        orderOf (k : ZMod p) ∣ (p - 1) / (2 * ℓ) := by
  rw [mem_splitPrimesLe_Mk_iff hℓ hk hpE]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, orderOf_dvd_iff_pow_eq_one.mpr h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, orderOf_dvd_iff_pow_eq_one.mp h4⟩

/-- **Elementary exception form for `M4`.** Since
`E4' ℓ k ⊆ {2, ℓ}` (Phase 97), the hypotheses `p ≠ 2` and `p ≠ ℓ`
already imply `p ∉ E4' ℓ k`, so they suffice for the `2ℓ`-form
characterization. -/
theorem splitCompletely_M4_iff_twoMul_of_ne {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpℓ : p ≠ ℓ) :
    splitCompletely (M4 ℓ k) p ↔
      2 * ℓ ∣ p - 1 ∧ (4 : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 := by
  have hpE : p ∉ E4' ℓ k := by
    intro hpE'
    have hmem := E4'_subset hℓ hk hpE'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact hp2 h
    · exact hpℓ h
  exact splitCompletely_M4_iff_twoMul hℓ hk hp hpE

/-- **Elementary exception form for `Mk`.** Since
`Ek' ℓ k ⊆ {2, ℓ} ∪ pf(k)` (Phase 97), the hypotheses `p ≠ 2`,
`p ≠ ℓ` and `¬ p ∣ k.natAbs` already imply `p ∉ Ek' ℓ k`, so they
suffice for the `2ℓ`-form characterization. -/
theorem splitCompletely_Mk_iff_twoMul_of_ne {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpℓ : p ≠ ℓ) (hpk : ¬ p ∣ k.natAbs) :
    splitCompletely (Mk ℓ k) p ↔
      2 * ℓ ∣ p - 1 ∧ (k : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 := by
  have hpE : p ∉ Ek' ℓ k := by
    intro hpE'
    have hmem := Ek'_subset hℓ hk hpE'
    rcases Finset.mem_union.mp hmem with hleft | hright
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hleft
      rcases hleft with h | h
      · exact hp2 h
      · exact hpℓ h
    · exact hpk (Nat.mem_primeFactors.mp hright).2.1
  exact splitCompletely_Mk_iff_twoMul hℓ hk hp hpE

/-- **Elementary membership form for `M4`.** With only
`p ≠ 2 ∧ p ≠ ℓ` (instead of `p ∉ E4' ℓ k`), membership in
`splitPrimesLe (M4 ℓ k) X` is the elementary condition. -/
theorem mem_splitPrimesLe_M4_iff_of_ne {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {X p : ℕ} (hp2 : p ≠ 2) (hpℓ : p ≠ ℓ) :
    p ∈ splitPrimesLe (M4 ℓ k) X ↔
      p.Prime ∧ p ≤ X ∧ 2 * ℓ ∣ p - 1 ∧ (4 : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 := by
  have hpE : p ∉ E4' ℓ k := by
    intro hpE'
    have hmem := E4'_subset hℓ hk hpE'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact hp2 h
    · exact hpℓ h
  exact mem_splitPrimesLe_M4_iff hℓ hk hpE

/-- **Elementary membership form for `Mk`.** With only
`p ≠ 2 ∧ p ≠ ℓ ∧ ¬ p ∣ k.natAbs` (instead of `p ∉ Ek' ℓ k`),
membership in `splitPrimesLe (Mk ℓ k) X` is the elementary
condition. -/
theorem mem_splitPrimesLe_Mk_iff_of_ne {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {X p : ℕ} (hp2 : p ≠ 2) (hpℓ : p ≠ ℓ) (hpk : ¬ p ∣ k.natAbs) :
    p ∈ splitPrimesLe (Mk ℓ k) X ↔
      p.Prime ∧ p ≤ X ∧ 2 * ℓ ∣ p - 1 ∧ (k : ZMod p) ^ ((p - 1) / (2 * ℓ)) = 1 := by
  have hpE : p ∉ Ek' ℓ k := by
    intro hpE'
    have hmem := Ek'_subset hℓ hk hpE'
    rcases Finset.mem_union.mp hmem with hleft | hright
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hleft
      rcases hleft with h | h
      · exact hp2 h
      · exact hpℓ h
    · exact hpk (Nat.mem_primeFactors.mp hright).2.1
  exact mem_splitPrimesLe_Mk_iff hℓ hk hpE

end ProofGen.Erdos479
