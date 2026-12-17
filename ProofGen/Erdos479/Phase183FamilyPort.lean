module

public import ProofGen.Erdos479.Phase172RemainderSplit
public import ProofGen.Erdos479.Phase145DeltaParam
public import ProofGen.Erdos479.Phase147DeltaParam2

/-!
# Erdős Problem 479: Phase 183 — parametric-family capstones on the corrected master

Wall-1 structural lead L01 (`research/wall1_leads/LEADS_STRUCTURAL.md`):
port the parametric-family capstones `k = 2 · 3 ^ e` (`e = 2 ^ s`) and
`k = 2 ^ s · 3` (`s ≥ 1`) from the dead Phase 141 terminal package
(`A_infinite_of_terminal`) to the corrected masters

- `A_infinite_of_KMNCharRemainder_SignedEquid_abc171`
  (Phase 171; the three named open hypotheses `KMNCharRemainder169 k`,
  `SignedEquidHypFour k`, `AbcPow10`), and
- `A_infinite_of_APDevSmall_Kummer_SignedEquid_abc172`
  (Phase 172; the split remainder `APDevSmallHyp172 k` +
  `KummerCharRemainder172 k` in place of `KMNCharRemainder169 k`,
  bridged by `KMNCharRemainder169_of_APDevSmall_Kummer172`).

The Phase 141 package is dead: its `SecondMomentHypFour` component is
false in the good regime
(`not_secondMomentHypFour_of_eventually_forall_good167`) and its
`AveragedChebotarevHypFour` main term is incompatible with the exact
character expansion (`not_corrected_and_original169`).

## Finite side discharged here from the Phase 145/147 uniform tables

- `k = 2 · 3 ^ e`: `DeltaBasePosFour k` for every `e ≥ 1`
  (`deltaBasePosFour145`, uniform over the parity of `e`: base sum
  `13/72` for even `e`, `35/144` for odd `e`), `HrAll k` at `e = 2 ^ s`
  (`hrAll145_two_mul_three_pow_pow_two`, witness `r₀ = 3` with valuation
  `2 ^ s`), and `Even k` with witness `3 ^ e`. The general-`e` capstones
  keep `HrAll (2 · 3 ^ e)` as a hypothesis.
- `k = 2 ^ s · 3`: `DeltaBasePosFour k` and `Even k` for `s ≥ 1`
  (`deltaBasePosFour147`, base sum `5/18` for even `s`, `35/144` for odd
  `s`; `even_two_pow_mul_three147`), `HrAll k` for every `s`
  (`hrAll147_two_pow_mul_three`, witness `r₀ = 3` with valuation `1`).

`s = 0` in the second family gives `k = 3`, which is odd, so `Even k`
fails and the corrected master does not apply; that capstone is stated
for `s ≥ 1` (`HrAll 3` itself holds).

Conditional only: `KMNCharRemainder169`, `APDevSmallHyp172`,
`KummerCharRemainder172`, `SignedEquidHypFour`, and `AbcPow10` all
remain open. Erdős 479 remains open; no infinitude is claimed
unconditionally.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## Family `k = 2 · 3 ^ e` with `e = 2 ^ s`: finite side -/

/-- `DeltaBasePosFour (2 · 3 ^ (2 ^ s))` from Phase 145's uniform
parametric theorem at `e = 2 ^ s ≥ 1`. -/
theorem deltaBasePosFour_two_mul_three_pow_two183 (s : ℕ) :
    DeltaBasePosFour (2 * 3 ^ (2 ^ s)) :=
  deltaBasePosFour145 (e := 2 ^ s) (Nat.one_le_pow s 2 (by norm_num))

/-- `HrAll (2 · 3 ^ (2 ^ s))` from Phase 145 (witness `r₀ = 3`, whose
valuation is `2 ^ s`). -/
theorem hrAll_two_mul_three_pow_two183 (s : ℕ) :
    HrAll (2 * 3 ^ (2 ^ s)) :=
  hrAll145_two_mul_three_pow_pow_two s

/-- `Even (2 · 3 ^ (2 ^ s))`, witness `3 ^ (2 ^ s)`. -/
theorem even_two_mul_three_pow_two183 (s : ℕ) :
    Even (2 * 3 ^ (2 ^ s) : ℤ) :=
  ⟨3 ^ (2 ^ s), by ring⟩

/-! ### Capstones for `k = 2 · 3 ^ e` -/

/-- **Parametric-family capstone for `k = 2 · 3 ^ e`, general `e ≥ 1`
(corrected master, Phase 171 form):** `(A (2·3^e)).Infinite` from
`HrAll (2·3^e)`, `KMNCharRemainder169 (2·3^e)`, `SignedEquidHypFour
(2·3^e)`, and `AbcPow10` (all open where not discharged), with
`DeltaBasePosFour (2·3^e)` discharged by `deltaBasePosFour145` and
`Even (2·3^e)` by the witness `3 ^ e`. Conditional only. -/
theorem A_two_mul_three_pow_infinite_of_KMNCharRemainder_SignedEquid_abc183
    {e : ℕ} (he : 1 ≤ e) (hHr : HrAll (2 * 3 ^ e))
    (hKMN : KMNCharRemainder169 (2 * 3 ^ e))
    (hsigned : SignedEquidHypFour (2 * 3 ^ e)) (habc : AbcPow10) :
    (A (2 * 3 ^ e)).Infinite := by
  have h1 : (1 : ℤ) ≤ 3 ^ e := by
    have hpos : (0 : ℤ) < 3 ^ e := by positivity
    omega
  refine A_infinite_of_KMNCharRemainder_SignedEquid_abc171 (by positivity) ?_ ?_
    ⟨3 ^ e, by ring⟩ hHr (deltaBasePosFour145 he) hKMN hsigned habc
  · intro hEq; omega
  · intro hEq; omega

/-- **Parametric-family capstone for `k = 2 · 3 ^ e`, general `e ≥ 1`
(corrected split master, Phase 172 form):** as the Phase 171 form but
with `APDevSmallHyp172 (2·3^e)` and `KummerCharRemainder172 (2·3^e)`
in place of `KMNCharRemainder169 (2·3^e)`. Conditional only. -/
theorem A_two_mul_three_pow_infinite_of_APDevSmall_Kummer_SignedEquid_abc183
    {e : ℕ} (he : 1 ≤ e) (hHr : HrAll (2 * 3 ^ e))
    (hAP : APDevSmallHyp172 (2 * 3 ^ e))
    (hKum : KummerCharRemainder172 (2 * 3 ^ e))
    (hsigned : SignedEquidHypFour (2 * 3 ^ e)) (habc : AbcPow10) :
    (A (2 * 3 ^ e)).Infinite := by
  have h1 : (1 : ℤ) ≤ 3 ^ e := by
    have hpos : (0 : ℤ) < 3 ^ e := by positivity
    omega
  refine A_infinite_of_APDevSmall_Kummer_SignedEquid_abc172 (by positivity) ?_ ?_
    ⟨3 ^ e, by ring⟩ hHr (deltaBasePosFour145 he) hAP hKum hsigned habc
  · intro hEq; omega
  · intro hEq; omega

/-- **Family capstone at `e = 2 ^ s` (Phase 171 form):**
`(A (2·3^(2^s))).Infinite` under exactly the three named open
hypotheses `KMNCharRemainder169`, `SignedEquidHypFour`, `AbcPow10`;
`HrAll` is `hrAll145_two_mul_three_pow_pow_two`, and
`DeltaBasePosFour`/`Even` are discharged in the general form. Covers
`s = 0` (`k = 6`). Conditional only. -/
theorem A_infinite_of_KMNCharRemainder_SignedEquid_abc_family2_3pow183 (s : ℕ)
    (hKMN : KMNCharRemainder169 (2 * 3 ^ (2 ^ s)))
    (hsigned : SignedEquidHypFour (2 * 3 ^ (2 ^ s))) (habc : AbcPow10) :
    (A (2 * 3 ^ (2 ^ s))).Infinite :=
  A_two_mul_three_pow_infinite_of_KMNCharRemainder_SignedEquid_abc183
    (Nat.one_le_pow s 2 (by norm_num))
    (hrAll_two_mul_three_pow_two183 s) hKMN hsigned habc

/-- **Family capstone at `e = 2 ^ s` (Phase 172 split form):**
`(A (2·3^(2^s))).Infinite` from `APDevSmallHyp172`,
`KummerCharRemainder172`, `SignedEquidHypFour`, and `AbcPow10` (all
open), finite side discharged as above. Conditional only. -/
theorem A_infinite_of_APDevSmall_Kummer_SignedEquid_abc_family2_3pow183 (s : ℕ)
    (hAP : APDevSmallHyp172 (2 * 3 ^ (2 ^ s)))
    (hKum : KummerCharRemainder172 (2 * 3 ^ (2 ^ s)))
    (hsigned : SignedEquidHypFour (2 * 3 ^ (2 ^ s))) (habc : AbcPow10) :
    (A (2 * 3 ^ (2 ^ s))).Infinite :=
  A_two_mul_three_pow_infinite_of_APDevSmall_Kummer_SignedEquid_abc183
    (Nat.one_le_pow s 2 (by norm_num))
    (hrAll_two_mul_three_pow_two183 s) hAP hKum hsigned habc

/-! ## Family `k = 2 ^ s · 3`, `s ≥ 1`: finite side -/

/-- `DeltaBasePosFour (2 ^ s · 3)` for `s ≥ 1`, from Phase 147 (uniform
in `s`; base sum `5/18` for even `s`, `35/144` for odd `s`). -/
theorem deltaBasePosFour_two_pow_mul_three183 {s : ℕ} (hs : 1 ≤ s) :
    DeltaBasePosFour (2 ^ s * 3) :=
  deltaBasePosFour147 hs

/-- `HrAll (2 ^ s · 3)` for every `s`, from Phase 147 (witness
`r₀ = 3`, whose valuation is `1`). -/
theorem hrAll_two_pow_mul_three183 (s : ℕ) :
    HrAll (2 ^ s * 3) :=
  hrAll147_two_pow_mul_three s

/-- `Even (2 ^ s · 3)` for `s ≥ 1`, witness `2 ^ (s - 1) · 3`. -/
theorem even_two_pow_mul_three183 {s : ℕ} (hs : 1 ≤ s) :
    Even (2 ^ s * 3 : ℤ) :=
  even_two_pow_mul_three147 hs

/-! ### Capstones for `k = 2 ^ s · 3` -/

/-- **Family capstone for `k = 2 ^ s · 3`, `s ≥ 1` (Phase 171 form):**
`(A (2^s·3)).Infinite` under exactly the three named open hypotheses
`KMNCharRemainder169`, `SignedEquidHypFour`, `AbcPow10`; `HrAll`,
`DeltaBasePosFour`, and `Even` are discharged above. Conditional
only (`s = 0`, `k = 3`, is excluded by `Even`). -/
theorem A_infinite_of_KMNCharRemainder_SignedEquid_abc_family2pow3_183
    {s : ℕ} (hs : 1 ≤ s)
    (hKMN : KMNCharRemainder169 (2 ^ s * 3))
    (hsigned : SignedEquidHypFour (2 ^ s * 3)) (habc : AbcPow10) :
    (A (2 ^ s * 3)).Infinite := by
  have h1 : (1 : ℤ) ≤ 2 ^ s := by
    have hpos : (0 : ℤ) < 2 ^ s := by positivity
    omega
  refine A_infinite_of_KMNCharRemainder_SignedEquid_abc171 (by positivity) ?_ ?_
    (even_two_pow_mul_three183 hs) (hrAll_two_pow_mul_three183 s)
    (deltaBasePosFour_two_pow_mul_three183 hs) hKMN hsigned habc
  · intro hEq; omega
  · intro hEq; omega

/-- **Family capstone for `k = 2 ^ s · 3`, `s ≥ 1` (Phase 172 split
form):** `(A (2^s·3)).Infinite` from `APDevSmallHyp172`,
`KummerCharRemainder172`, `SignedEquidHypFour`, and `AbcPow10` (all
open), finite side discharged above. Conditional only. -/
theorem A_infinite_of_APDevSmall_Kummer_SignedEquid_abc_family2pow3_183
    {s : ℕ} (hs : 1 ≤ s)
    (hAP : APDevSmallHyp172 (2 ^ s * 3))
    (hKum : KummerCharRemainder172 (2 ^ s * 3))
    (hsigned : SignedEquidHypFour (2 ^ s * 3)) (habc : AbcPow10) :
    (A (2 ^ s * 3)).Infinite := by
  have h1 : (1 : ℤ) ≤ 2 ^ s := by
    have hpos : (0 : ℤ) < 2 ^ s := by positivity
    omega
  refine A_infinite_of_APDevSmall_Kummer_SignedEquid_abc172 (by positivity) ?_ ?_
    (even_two_pow_mul_three183 hs) (hrAll_two_pow_mul_three183 s)
    (deltaBasePosFour_two_pow_mul_three183 hs) hAP hKum hsigned habc
  · intro hEq; omega
  · intro hEq; omega

end ProofGen.Erdos479
