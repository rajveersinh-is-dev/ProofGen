module

public import ProofGen.Erdos479.Phase170NotAvgCheb
public import ProofGen.Erdos479.Phase168TerminalRepair

/-!
# Erdős Problem 479: Phase 171 — Corrected Terminal Master Assembly

## Status table: dead packages vs live corrected package

**Dead / vacuous (Phases 166–170 refutations):**

- **`SecondMomentHypFour` via Cauchy–Schwarz — refuted in the good
  regime.** Phase 167 proved the corrected second-moment bound
  `W_X ≤ PairsSumFour − mainFour`, and Phase 168 quantified the
  obstruction: in the ∀-good regime (`φ_p ≥ 2`, `m_p = ω_p/φ_p ≤ 1/2`)
  the CS budget needed for `SignedEquidHypFour` fails by a factor `≥ 4`,
  and *every* nontrivial budget `N_X·B ≤ (δ·mainFour)²` with `δ < 1`
  fails, for both `B = W_X` and `B = PairsSumFour − mainFour`
  (`Phase168TerminalRepair.lean:309-349`). Hence the Phase 141 terminal
  master consumed via `SecondMomentHypFour` is vacuous in the good
  regime. Honest label: the barrier is conditional on the ∀-good
  regime (the `φ_p ≥ 2` part is unconditional for `p > 5`; eventual
  `m_p ≤ 1/2` is open, Phase 168 header).
- **Phase 134 `AveragedChebotarevHypFour` (original) — incompatible
  with the corrected mains; `¬AC` only conditionally.**
  The original main term `X/(ℓ²·logX)` for both `M4 ℓ k` and `Mk ℓ k`
  (`Phase134AvgChebotarev.lean:67-75`) differs from the character-
  expansion mains `X/(ℓ(ℓ-1)·logX)` (`M4`, two principal characters)
  and `X/(2ℓ(ℓ-1)·logX)` (`Mk`, one principal character) already at
  `ℓ = 3` (`1/6` vs `1/9` for `M4`). Phase 169 proved the corrected
  statement and the original **cannot both hold**
  (`not_corrected_and_original169`, `Phase169AvgCheb.lean:1273`).
  Phase 170 proved `¬AveragedChebotarevHypFour k` **conditionally**
  from the named lower bound `ℓ3SplitLowerHyp170 k` (Tier B), whose
  remaining obstruction is the cubic character sums `S_j`, `j ∈ {1,2,4,5}`
  at `ℓ = 3` — no cubic reciprocity / Chebotarev density in Mathlib
  (`Phase170NotAvgCheb.lean:70-120`). So the original `AC` is dead as
  an upstream hypothesis for the corrected route, and its falsity is
  conditional, not unconditional.
- **BV ⟹ AC — does not imply.** Phase 166 proved Bombieri–Vinogradov
  for arithmetic progressions does not imply `AveragedChebotarevHypFour`:
  the split density is not the AP density `1/φ(2ℓ)`, the range is
  `ℓ ≤ √X·logX` (beyond BV's `Q ≤ √X/(logX)^{A+1}`), and the count is
  `π`-type, not `ψ`-type (`Phase169AvgCheb.lean:30-33`).

**Live corrected package (this phase, conditional on three named
open hypotheses):**

`KMNCharRemainder169 k` (Phase 169: summed weighted AP deviations +
Kummer character-sum norms `= O(X/(logX)²)` over `3 ≤ ℓ ≤ √X·logX`;
BDH/GRH-strength, open) + `SignedEquidHypFour k` (sharp constant
`1/2`, fixed in the def; open) + `AbcPow10` (open), together with the
finite side `HrAll k`, `DeltaBasePosFour k` (proved at the covered
values, e.g. `6` and `10` below) and `k ≠ 0, ±1`, `Even k`.

## Chain audit (exact consumer statements)

1. **`UBAveragedHypFour` coefficient form — no fixed constant.**
   (`Phase80AvgUB.lean:56-60`):
   ```
   def UBAveragedHypFour (k : ℤ) : Prop :=
     ∀ ε : ℝ, 0 < ε → ∃ y₀ X₀ : ℕ, 1 ≤ y₀ ∧ ∀ X ≥ X₀,
       (∑ ℓ ∈ (Finset.Icc (y₀ + 1) X).filter (fun ℓ : ℕ => ℓ.Prime ∧
           (ℓ : ℝ) ≤ Real.sqrt X * Real.log X), (badFour k X ℓ : ℝ)) ≤
         ε * (Nat.primeCounting X : ℝ)
   ```
   There is **no** fixed coefficient `2` (or any constant) in the def:
   the bound is `∀ε>0, ∃y₀X₀, … ≤ ε·π(X)`. Phase 134's proof realized
   total main-term coefficient `2`; Phase 169's corrected proof
   realizes `3/2 + 1 = 5/2` and absorbs it by choosing the cutoff
   `y₀` with `1/y₀ ≤ ε/20` (`Phase169AvgCheb.lean:923-935`). The
   concluded statement is syntactically `UBAveragedHypFour k`:
   ```
   theorem UBAveragedHypFour_of_KMNCharRemainder169 {k : ℤ}
       (hk : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
       (h : KMNCharRemainder169 k) : UBAveragedHypFour k
   ```
   (`Phase169AvgCheb.lean:1379-1384`, via
   `corrected169_of_KMNCharRemainder169`). **No adjusted variant is
   needed**: the `5/2` lives only inside Phase 169's proof, not in
   the conclusion. (Consistent with the other consumers: Phase 80
   capstones `A_six/ten_infinite_of_idealCountingHyp_UBAvg_abc`
   consume this same `∀ε∃y₀` form.)
2. **Generic weak-signed consuming master** (`Phase168TerminalRepair.lean:620-626`):
   ```
   theorem A_infinite_of_UBAvg_abcPow10_weakSigned168 {k : ℤ} {c : ℝ} (hc : 0 < c)
       (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hk0 : k ≠ 0) (hkeven : Even k)
       (hsplit : SectorSplitHypFour k) (hUBAvg : UBAveragedHypFour k)
       (habc : AbcPow10) (hsigned : WeakSignedEquidFour168 k c) :
       (A k).Infinite
   ```
   Its finite/analytic side conditions are exactly: `k ≠ 0, ±1`,
   `Even k`, `SectorSplitHypFour k`, `UBAveragedHypFour k`,
   `AbcPow10`, `WeakSignedEquidFour168 k c` with `c > 0`.
3. **Signed ⟹ weak bridge** (`Phase168TerminalRepair.lean:149-152`):
   `signedEquidHypFour_iff_weakHalf168 (k) :
    SignedEquidHypFour k ↔ WeakSignedEquidFour168 k (1/2)`, with
   `0 < (1/2 : ℝ)` by `norm_num`. So the sharp `SignedEquidHypFour`
   discharges the weak master at `c = 1/2`.
4. **`SectorSplitHypFour` from the finite side + proved counting**
   (the Phase 168 pattern, `Phase168TerminalRepair.lean:654-659`):
   `idealCountingHyp_KMN hk0` (Phase 90, unconditional for every `K`
   with `k ≠ 0`), then
   `forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp hk0 hcount`,
   then `sectorSplitHypFour_of_deltaBasePosFour hk0 hHr hPIT hDelta`
   from `HrAll k` + `DeltaBasePosFour k`. Thus `IdealCountingHyp` is
   **discharged upstream (Phase 90)** and is not a hypothesis of the
   Phase 171 master.
5. **Finite side at `k = 6, 10`** (mirroring Phase 168:667-685):
   `HrAll_of_HrOne hrOne_six`, `deltaBasePosFour_six`
   (`Phase76Capstone.lean:494,514`); `HrAll_of_HrOne hrOne_ten`,
   `deltaBasePosFour_ten` (`Phase76Capstone.lean:983,1002`);
   `Even (6:ℤ)` by `⟨3, by norm_num⟩`, `Even (10:ℤ)` by
   `⟨5, by norm_num⟩`.

## Headline (Tier A)

`A_infinite_of_KMNCharRemainder_SignedEquid_abc171`: for every `k`
with `k ≠ 0, ±1`, `Even k`, `HrAll k`, `DeltaBasePosFour k`,
`KMNCharRemainder169 k → SignedEquidHypFour k → AbcPow10 → (A k).Infinite`,
by the chain (1)–(4) above. Corollaries at `k = 6` and `k = 10` under
exactly the three named open hypotheses. A weak-signed variant with
any `c > 0` is also proved below (same chain, `c` in place of `1/2`).

**Honest labelling:** this master is **conditional** on
`KMNCharRemainder169 k`, `SignedEquidHypFour k` (resp. its weak
`c > 0` form), and `AbcPow10` — all open. No infinitude is proved;
Erdős 479 remains open. No Phase 134/141 statement is edited; the
corrected master lives only in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## Tier A: corrected terminal master (generic finite side) -/

/-- **Corrected terminal master (Phase 171, Tier A):** for any `k`
with `k ≠ 0, ±1`, `Even k`, and the finite-side conditions
`HrAll k` and `DeltaBasePosFour k`, the three named open hypotheses
`KMNCharRemainder169 k`, `SignedEquidHypFour k`, and `AbcPow10`
imply `(A k).Infinite`.

Proof chain: `KMNCharRemainder169 k → UBAveragedHypFour k`
(Phase 169, coefficient `5/2` absorbed by the `∀ε∃y₀` cutoff in the
def, so the conclusion matches `UBAveragedHypFour` syntactically);
`SignedEquidHypFour k → WeakSignedEquidFour168 k (1/2)` (Phase 168
bridge); `SectorSplitHypFour k` from `HrAll` + `DeltaBasePosFour`
via the unconditional Phase 90 counting hypothesis; then the
Phase 168 generic weak-signed master. Conditional on the three
named hypotheses; no infinitude is claimed unconditionally. -/
theorem A_infinite_of_KMNCharRemainder_SignedEquid_abc171 {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hKMN : KMNCharRemainder169 k) (hsigned : SignedEquidHypFour k)
    (habc : AbcPow10) :
    (A k).Infinite := by
  have hUBAvg : UBAveragedHypFour k :=
    UBAveragedHypFour_of_KMNCharRemainder169 hk0 hk1 hkm1 hKMN
  have hcount := idealCountingHyp_KMN hk0
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk0) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp hk0 hcount
  have hsplit : SectorSplitHypFour k :=
    sectorSplitHypFour_of_deltaBasePosFour hk0 hHr hPIT hDelta
  have hweak : WeakSignedEquidFour168 k (1 / 2) :=
    (signedEquidHypFour_iff_weakHalf168 k).mp hsigned
  exact A_infinite_of_UBAvg_abcPow10_weakSigned168 (by norm_num) hk1 hkm1 hk0
    hkeven hsplit hUBAvg habc hweak

/-- **Weak-signed variant (Phase 171):** the same corrected master
with `SignedEquidHypFour k` weakened to `WeakSignedEquidFour168 k c`
for any `c > 0` (the form the Phase 168 generic master consumes
directly). Conditional on `KMNCharRemainder169 k`,
`WeakSignedEquidFour168 k c` with `0 < c`, and `AbcPow10`. -/
theorem A_infinite_of_KMNCharRemainder_WeakSigned_abc171 {k : ℤ} {c : ℝ}
    (hc : 0 < c)
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (hkeven : Even k)
    (hHr : HrAll k) (hDelta : DeltaBasePosFour k)
    (hKMN : KMNCharRemainder169 k) (hsigned : WeakSignedEquidFour168 k c)
    (habc : AbcPow10) :
    (A k).Infinite := by
  have hUBAvg : UBAveragedHypFour k :=
    UBAveragedHypFour_of_KMNCharRemainder169 hk0 hk1 hkm1 hKMN
  have hcount := idealCountingHyp_KMN hk0
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk0) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp hk0 hcount
  have hsplit : SectorSplitHypFour k :=
    sectorSplitHypFour_of_deltaBasePosFour hk0 hHr hPIT hDelta
  exact A_infinite_of_UBAvg_abcPow10_weakSigned168 hc hk1 hkm1 hk0
    hkeven hsplit hUBAvg habc hsigned

/-! ## Corollaries at `k = 6` and `k = 10` (finite side discharged) -/

/-- **Corrected master at `k = 6`:** finite side discharged
(`HrAll_of_HrOne hrOne_six`, `deltaBasePosFour_six`); conditional on
`KMNCharRemainder169 6`, `SignedEquidHypFour 6`, and `AbcPow10`
(all open). -/
theorem A_six_infinite_of_KMNCharRemainder_SignedEquid_abc171
    (hKMN : KMNCharRemainder169 (6 : ℤ))
    (hsigned : SignedEquidHypFour (6 : ℤ)) (habc : AbcPow10) :
    (A (6 : ℤ)).Infinite :=
  A_infinite_of_KMNCharRemainder_SignedEquid_abc171 (by norm_num) (by norm_num)
    (by norm_num) ⟨3, by norm_num⟩ (HrAll_of_HrOne hrOne_six)
    deltaBasePosFour_six hKMN hsigned habc

/-- **Corrected master at `k = 10`:** finite side discharged
(`HrAll_of_HrOne hrOne_ten`, `deltaBasePosFour_ten`); conditional on
`KMNCharRemainder169 10`, `SignedEquidHypFour 10`, and `AbcPow10`
(all open). -/
theorem A_ten_infinite_of_KMNCharRemainder_SignedEquid_abc171
    (hKMN : KMNCharRemainder169 (10 : ℤ))
    (hsigned : SignedEquidHypFour (10 : ℤ)) (habc : AbcPow10) :
    (A (10 : ℤ)).Infinite :=
  A_infinite_of_KMNCharRemainder_SignedEquid_abc171 (by norm_num) (by norm_num)
    (by norm_num) ⟨5, by norm_num⟩ (HrAll_of_HrOne hrOne_ten)
    deltaBasePosFour_ten hKMN hsigned habc

end ProofGen.Erdos479
