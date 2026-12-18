module

public import ProofGen.Erdos479.Phase250TypeIIL2Collapse
public import ProofGen.Erdos479.Phase239APDevSmallDirect
public import ProofGen.Erdos479.Phase249RectangleShift

/-!
# Erdős Problem 479: Phase 283 -- `APDevSmallHyp172` from the AP second moment

This file composes three existing results into one implication, removing the
intermediate `BVLevelSum183` name from the consumer's signature:

* `exists_bvLevelSum183_of_apSecMoment` (Phase 250,
  `Phase250TypeIIL2Collapse.lean`): the AP second moment
  `APSecMomentHyp C` for some `C ≥ 0` implies
  `∃ C', BVLevelSum183 C' primT219` (via
  `bvLevelSum183_of_apSecMoment`);
* `psiRate173_proved249` (Phase 249, `Phase249RectangleShift.lean`): the
  plain `ψ`-rate `psiRate173` is unconditional;
* `apDevSmallHyp172_of_psiRate_bvLevelSum239` (Phase 239,
  `Phase239APDevSmallDirect.lean`): `psiRate173` together with
  `∃ C, BVLevelSum183 C primT219` implies `APDevSmallHyp172 k` for `k ≠ 0`.

## Statement integrity

`APSecMomentHyp` is the classical Barban--Davenport--Halberstam second
moment, a named `Prop` (never an axiom); the conclusion `APDevSmallHyp172 k`
is exactly the Phase 172 definition. No `sorry`/`admit`/`axiom`/
`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- **AP second moment implies the small-range AP deviation (Phase 283).**
If some `C ≥ 0` satisfies the AP second moment `APSecMomentHyp C`, then for
every `k ≠ 0` the small-range AP-deviation hypothesis `APDevSmallHyp172 k`
holds.

Composition of `exists_bvLevelSum183_of_apSecMoment` (Phase 250),
`psiRate173_proved249` (Phase 249) and
`apDevSmallHyp172_of_psiRate_bvLevelSum239` (Phase 239). -/
theorem apDevSmallHyp172_of_apSecMoment {k : ℤ} (hk : k ≠ 0)
    (h : ∃ C, 0 ≤ C ∧ APSecMomentHyp C) : APDevSmallHyp172 k :=
  apDevSmallHyp172_of_psiRate_bvLevelSum239 hk psiRate173_proved249
    (exists_bvLevelSum183_of_apSecMoment h)

end ProofGen.Erdos479
