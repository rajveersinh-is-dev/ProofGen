module

public import ProofGen.Erdos479.Phase75Delta
public import ProofGen.Erdos479.Phase80AvgUB
public import ProofGen.Erdos479.Phase90IdealCounting
public import ProofGen.Erdos479.Phase128SplitChar

/-!
# Erdős Problem 479: Phase 219 — SectorSplitHypFour vs finite-level input (E3 audit)

Round-2 audit of idea E3 (`research/breakthrough/IDEA_E_literature.md`,
lines 315–339): *shrink `SectorSplitHypFour`'s `∀`-PIT to the finite
Delta base, using fixed-field Chebotarev / Dirichlet AP equidistribution
for `ℚ(ζ_{4ℓ})` (resp. `ℚ(ζ_{2ℓ})`) instead of PIT for all KMN fields.*

## Verdict: E3 as intended is not viable; its true content is already in the tree

1. **The `∀`-PIT input is already discharged, pointwise, with no
   uniformity or rate.** Phase 90 proves ideal counting for *every*
   number field `K` (`idealCountingHyp_proved`,
   `Phase90IdealCounting.lean:363`, variable `K`), packaged for KMN
   fields as `idealCountingHyp_KMN` (`:407`). Phase 79 turns counting
   (`θ < 1`) into PIT per field
   (`primeIdealTheoremHyp_KMN_of_idealCountingHyp`,
   `Phase79Continuation.lean:480`), and Phase 80 repackages this as the
   `∀ m n` form (`forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp`,
   `Phase80AvgUB.lean:206`). The terminal master already consumes it
   this way (`Phase171CorrectedMaster.lean:164-169`). So "PIT for all
   `K_{m,n}`" is a proved theorem scheme instantiated pointwise, not an
   open uniform hypothesis. **Tier A below removes it from the
   statement entirely.**

2. **Why no uniformity is ever needed (exact quantifier audit).**
   `SectorSplitHypFour` (`Phase43Split.lean:368-376`) has three
   components for a density function `c`:
   - positivity of `c`;
   - clause 2: `∀ M ε>0, ∃ X₀, ∀ X ≥ X₀, ∀ m ≤ M, ∀ n ≤ M,
     |levelCountFour k X m n − c m n·π(X)| ≤ ε·π(X)`;
   - clause 3: the `δ`-alternating-sum lower bound over all prime
     subsets up to `y₁ ≥ y₀s`.
   PIT is consumed *only* in clause 2, via the per-pair limit
   `tendsto_levelCountFour_div_primeCounting`
   (`Phase74SectorDensity.lean:156-210`, from Phase 45 isolation).
   Clause 2's `∃ X₀` sits inside `∀ M`, and for each fixed `M` only
   finitely many pairs `(m,n) ∈ [1,M]²` occur, so Phase 74 takes a
   finite maximum of field-dependent thresholds
   (`sectorDensityUniform_ratio_of_forall_primeIdealTheoremHyp_KMN`,
   `Phase74SectorDensity.lean:242-270`, `Finset.eventually_all`).
   No rate uniform in `(m,n)`, and no effective error term, is used.
   Clause 3 consumes *no* PIT at all: with `c = finC`, `finC = arithC`
   on squarefree pairs is the Phase 73 degree formula under `HrAll`
   (`Phase75Delta.lean:208-218`), and `δ`-positivity factorises over
   primes `q > yB` into local factors `L_q ∈ (0,1)`
   (`Phase75Delta.lean:862-915`), leaving only the finite base sum
   `DeltaBasePosFour` (`Phase75Delta.lean:1940-1941`).

3. **Finite-base-only PIT would not prove clause 2 as stated.**
   Clause 2 ranges over *all* `m, n ≤ M` for arbitrary `M`, including
   prime levels `ℓ > yB`. PIT at base levels `ℓ ∈ P` only (E3's
   intended form) says nothing about the density of
   `levelCountFour k X ℓ ℓ` for `ℓ > yB`; clause 2 for `M ≥ ℓ` would
   remain unproved. What suffices — and is already available — is PIT
   at *each fixed* field `K_{m,n}`, with threshold depending on the
   field. That is exactly the proved Phase 90 scheme.

4. **Cyclotomic/AP-only Chebotarev does not suffice (proved below).**
   For `M4 ℓ k = ℚ(ζ_{2ℓ}, 4^{1/(2ℓ)})` and
   `Mk ℓ k = ℚ(ζ_{2ℓ}, k^{1/(2ℓ)})`, complete splitting at `p` is
   `2ℓ ∣ p − 1 ∧ a^{(p−1)/(2ℓ)} = 1` in `ZMod p`
   (`Phase128SplitChar.lean:101-104` resp. `:128-131`, `a = 4` resp.
   `k`). The first conjunct is an AP condition mod `2ℓ` (density
   `1/φ(2ℓ)` by PNT-AP); the second is an `ℓ`-th power-residue
   condition *modulo `p`*, not determined by `p` modulo any fixed
   modulus. Proved witnesses at `ℓ = 3`, `k = 6`: `p = 7` and `p = 31`
   are both `≡ 7 (mod 12)` (hence both `≡ 1 (mod 6)`), yet `31`
   splits completely in `M4 3 6` and `7` does not; likewise `7` vs
   `139` for `Mk 3 6`. So AP equidistribution mod `4ℓ` (or `2ℓ`)
   cannot produce the split density `1/[M4 ℓ k : ℚ]`; the Kummer
   step `ℚ(ζ_{2ℓ}, a^{1/(2ℓ)})` is essential. The conductor grouping
   G2 (Phase 174) concerns the AP `ψ`-remainder for the *upper-bound*
   side (`APDevSmallHyp172`/`KMNCharRemainder169`) and does not
   remove this Kummer step from clause 2 either.

## What is proved here

- `forall_primeIdealTheoremHyp_KMN_proved219`: the `∀`-PIT consumed by
  Phases 74–76, proved unconditionally from Phase 90 counting.
- `sectorSplitHypFour_of_finiteLevel219` (**Tier A**, strictly stronger
  than E3's target): `SectorSplitHypFour k` from `k ≠ 0`, `HrAll k`,
  `DeltaBasePosFour k` alone — the finite-level input is per-field PIT,
  already proved; no analytic hypothesis remains. Plus the `HrOne`
  variant.
- `apMod12_not_determine_M4split219` / `apMod12_not_determine_Mksplit219`
  (**Tier B** refutation witnesses): the AP class mod `4ℓ` at `ℓ = 3`
  does not determine complete splitting in `M4 3 6` / `Mk 3 6`.

No infinitude is claimed; Erdős 479 remains open. The live terminal
package is unchanged (`KMNCharRemainder169` + signed equidistribution
+ `AbcPow10` + finite side); this phase only records that the sector
lower bound never needed a uniform-in-field PIT.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-- **∀-PIT for KMN fields, proved unconditionally (Phase 219).**
Phase 90 ideal counting (`idealCountingHyp_KMN`, every field `K`)
through Phase 79 per-field PIT and the Phase 80 repackaging. This is
the exact `∀ m n` form consumed by Phases 74–76 and by the Phase 171
master; no uniformity in `(m,n)` is asserted or needed. -/
theorem forall_primeIdealTheoremHyp_KMN_proved219 {k : ℤ} (hk : k ≠ 0) :
    ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk) :=
  forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp hk
    (idealCountingHyp_KMN hk)

/-- **Sector split density from finite side alone (Phase 219, Tier A).**
`SectorSplitHypFour k` from `k ≠ 0`, `HrAll k`, and the finite base
positivity `DeltaBasePosFour k` — with *no* analytic hypothesis. The
per-field PIT needed for clause 2 of `SectorSplitHypFour`
(`Phase43Split.lean:368-376`) is supplied pointwise by
`forall_primeIdealTheoremHyp_KMN_proved219` (Phase 90 counting);
clause 2's finite uniformity over `m, n ≤ M` is Phase 74's finite
maximum of thresholds, and clause 3 is Phase 75's arithmetic
factorisation. Strictly stronger than
`sectorSplitHypFour_of_deltaBasePosFour` in its hypothesis list: the
`∀`-PIT argument is discharged, not weakened to a finite base. -/
theorem sectorSplitHypFour_of_finiteLevel219 {k : ℤ} (hk : k ≠ 0)
    (hrk : HrAll k) (hbase : DeltaBasePosFour k) :
    SectorSplitHypFour k :=
  sectorSplitHypFour_of_deltaBasePosFour hk hrk
    (forall_primeIdealTheoremHyp_KMN_proved219 hk) hbase

/-- **HrOne variant (Phase 219, Tier A):** `SectorSplitHypFour k` from
`k ≠ 0`, `HrOne k`, and `DeltaBasePosFour k` alone. -/
theorem sectorSplitHypFour_of_hrOne_finiteLevel219 {k : ℤ} (hk : k ≠ 0)
    (hrk : HrOne k) (hbase : DeltaBasePosFour k) :
    SectorSplitHypFour k :=
  sectorSplitHypFour_of_deltaBasePosFour hk (HrAll_of_HrOne hrk)
    (forall_primeIdealTheoremHyp_KMN_proved219 hk) hbase

/-- **AP class mod `4ℓ` does not determine `M4`-splitting (Phase 219,
Tier B witness, ℓ = 3).** Both `7` and `31` are prime, `≡ 7 (mod 12)`,
and `≡ 1 (mod 6)`; by the Phase 128 criterion
(`splitCompletely_M4_iff_twoMul_of_ne`), `31` splits completely in
`M4 3 6` since `4^5 = 1024 ≡ 1 (mod 31)`, while `7` does not since
`4^1 = 4 ≢ 1 (mod 7)`. Hence no fixed-modulus AP condition (in
particular PNT-AP mod `4ℓ = 12` or mod `2ℓ = 6`) decides the split
density in `M4`; the Kummer power-residue conjunct is essential. -/
theorem apMod12_not_determine_M4split219 :
    ¬ splitCompletely (M4 3 (6 : ℤ)) 7 ∧ splitCompletely (M4 3 (6 : ℤ)) 31 ∧
      (7 : ℕ) ≡ 31 [MOD 12] := by
  have h7 : ¬ (4 : ZMod 7) ^ ((7 - 1) / (2 * 3)) = 1 := by decide
  have h31 : (4 : ZMod 31) ^ ((31 - 1) / (2 * 3)) = 1 := by decide
  refine ⟨?_, ?_, by decide⟩
  · intro hsplit
    have h := (splitCompletely_M4_iff_twoMul_of_ne (ℓ := 3) (by norm_num)
      (k := (6 : ℤ)) (by norm_num) (p := 7) (by norm_num) (by norm_num)
      (by norm_num)).mp hsplit
    exact h7 h.2
  · exact (splitCompletely_M4_iff_twoMul_of_ne (ℓ := 3) (by norm_num)
      (k := (6 : ℤ)) (by norm_num) (p := 31) (by norm_num) (by norm_num)
      (by norm_num)).mpr ⟨by norm_num, h31⟩

/-- **AP class mod `4ℓ` does not determine `Mk`-splitting (Phase 219,
Tier B witness, ℓ = 3, k = 6).** `7` and `139` are prime, both
`≡ 7 (mod 12)`; by the Phase 128 criterion
(`splitCompletely_Mk_iff_twoMul_of_ne`), `139` splits completely in
`Mk 3 6` since `6^23 ≡ 1 (mod 139)`, while `7` does not since
`6^1 = 6 ≢ 1 (mod 7)` (and `7 ∤ 6`). The `k`-power-residue conjunct
is not AP-determined either. -/
theorem apMod12_not_determine_Mksplit219 :
    ¬ splitCompletely (Mk 3 (6 : ℤ)) 7 ∧ splitCompletely (Mk 3 (6 : ℤ)) 139 ∧
      (7 : ℕ) ≡ 139 [MOD 12] := by
  have h7 : ¬ (6 : ZMod 7) ^ ((7 - 1) / (2 * 3)) = 1 := by decide
  have h139 : (6 : ZMod 139) ^ ((139 - 1) / (2 * 3)) = 1 := by decide
  have hpk7 : ¬ (7 : ℕ) ∣ (6 : ℤ).natAbs := by norm_num
  have hpk139 : ¬ (139 : ℕ) ∣ (6 : ℤ).natAbs := by norm_num
  refine ⟨?_, ?_, by decide⟩
  · intro hsplit
    have h := (splitCompletely_Mk_iff_twoMul_of_ne (ℓ := 3) (by norm_num)
      (k := (6 : ℤ)) (by norm_num) (p := 7) (by norm_num) (by norm_num)
      (by norm_num) hpk7).mp hsplit
    exact h7 h.2
  · exact (splitCompletely_Mk_iff_twoMul_of_ne (ℓ := 3) (by norm_num)
      (k := (6 : ℤ)) (by norm_num) (p := 139) (by norm_num) (by norm_num)
      (by norm_num) hpk139).mpr ⟨by norm_num, h139⟩

end ProofGen.Erdos479
