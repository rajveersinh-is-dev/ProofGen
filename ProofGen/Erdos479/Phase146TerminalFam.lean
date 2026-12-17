module

public import ProofGen.Erdos479.Phase141AssemblyV2
public import ProofGen.Erdos479.Phase145DeltaParam

/-!
# Erdős Problem 479: Phase 146 — terminal-form family corollaries for `k = 2 · 3 ^ e`

Upgrade of the Phase 145 capstones from the `SignedEquidHypFour` package
(Phase 134 master) to the Phase 141 terminal package
(`A_infinite_of_terminal`): the signed-equidistribution hypothesis is
replaced by `SecondMomentHypFour` (Phase 138).  `SecondMomentHypFour`
remains **OPEN** and unproved — Phase 138's honest labelling applies (it
repackages `SignedEquidHypFour` at exactly the strength the proved
Cauchy–Schwarz steps consume; it is not a discharge).  `AbcPow10` and
`AveragedChebotarevHypFour` likewise remain open.  Erdős 479 remains open;
no infinitude is proved unconditionally.

Discharged finite checks, reused verbatim from Phase 145:

- `DeltaBasePosFour (2·3^e)` for `e ≥ 1` (`deltaBasePosFour145`);
- `HrAll (2·3^(2^s))` for every `s` (`hrAll145_two_mul_three_pow_pow_two`).

The Pairs variant (`_of_pairs`) is the trivial composition with the
Phase 141 ledger implication
`pairsSecondMomentHypFour_imp_secondMomentHypFour`
(`PairsSecondMomentHypFour ⟹ SecondMomentHypFour`); both packages remain
open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-- **Parametric terminal-form family corollary, general `e ≥ 1`:**
`(A (2·3^e)).Infinite` from `HrAll (2·3^e)`,
`AveragedChebotarevHypFour (2·3^e)` (Phase 134, open), `AbcPow10`
(open), and `SecondMomentHypFour (2·3^e)` (Phase 138, open — not a
discharge; see the file header), with `DeltaBasePosFour (2·3^e)`
discharged by `deltaBasePosFour145`.  Direct application of the
Phase 141 terminal master `A_infinite_of_terminal`; the elementary
side conditions `2·3^e ≠ 0, 1, -1` follow by positivity/`omega`, and
`Even (2·3^e)` has witness `3^e`.  Conditional only. -/
theorem A_two_mul_three_pow_infinite_terminal_of_hrAll {e : ℕ} (he : 1 ≤ e)
    (hHr : HrAll (2 * 3 ^ e))
    (hC : AveragedChebotarevHypFour (2 * 3 ^ e))
    (habc : AbcPow10)
    (hM : SecondMomentHypFour (2 * 3 ^ e)) :
    (A (2 * 3 ^ e)).Infinite := by
  have h1 : (1 : ℤ) ≤ 3 ^ e := by
    have hpos : (0 : ℤ) < 3 ^ e := by positivity
    omega
  refine A_infinite_of_terminal (by positivity) ?_ ?_ ?_
    hHr (deltaBasePosFour145 he) hC habc hM
  · intro hEq; omega
  · intro hEq; omega
  · exact ⟨3 ^ e, by ring⟩

/-- **Terminal-form family corollary at `e = 2^s`:** `(A (2·3^(2^s))).Infinite`
from `AveragedChebotarevHypFour (2·3^(2^s))` (open), `AbcPow10` (open),
and `SecondMomentHypFour (2·3^(2^s))` (Phase 138, open — not a
discharge), with `HrAll (2·3^(2^s))` discharged by
`hrAll145_two_mul_three_pow_pow_two` and `DeltaBasePosFour` by
`deltaBasePosFour145` (applicable since `1 ≤ 2^s`).  Via
`A_two_mul_three_pow_infinite_terminal_of_hrAll`, hence via the
Phase 141 terminal master.  Covers `s = 0` (`k = 6`) and `s ≥ 1`.
Conditional only. -/
theorem A_two_mul_three_pow_pow_two_infinite_terminal (s : ℕ)
    (hC : AveragedChebotarevHypFour (2 * 3 ^ (2 ^ s)))
    (habc : AbcPow10)
    (hM : SecondMomentHypFour (2 * 3 ^ (2 ^ s))) :
    (A (2 * 3 ^ (2 ^ s))).Infinite :=
  A_two_mul_three_pow_infinite_terminal_of_hrAll
    (Nat.one_le_pow s 2 (by norm_num))
    (hrAll145_two_mul_three_pow_pow_two s) hC habc hM

/-- **Pairs variant of the `e = 2^s` terminal corollary:** as
`A_two_mul_three_pow_pow_two_infinite_terminal`, but with the stronger
`PairsSecondMomentHypFour (2·3^(2^s))` hypothesis (Phase 138, open)
in place of `SecondMomentHypFour`.  Trivial composition with the
Phase 141 ledger implication
`pairsSecondMomentHypFour_imp_secondMomentHypFour`.  Conditional only. -/
theorem A_two_mul_three_pow_pow_two_infinite_terminal_of_pairs (s : ℕ)
    (hC : AveragedChebotarevHypFour (2 * 3 ^ (2 ^ s)))
    (habc : AbcPow10)
    (hPairs : PairsSecondMomentHypFour (2 * 3 ^ (2 ^ s))) :
    (A (2 * 3 ^ (2 ^ s))).Infinite :=
  A_two_mul_three_pow_pow_two_infinite_terminal s hC habc
    (pairsSecondMomentHypFour_imp_secondMomentHypFour hPairs)

end ProofGen.Erdos479
