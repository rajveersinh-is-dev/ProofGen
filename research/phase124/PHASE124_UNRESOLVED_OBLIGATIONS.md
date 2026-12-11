# Phase 124 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k`, `(A k).Infinite`. **OPEN.** Weakened master
form: HrAll + DeltaBasePosFour + UniformSplitPlusOneHypFour +
AbcPow10 + SignedEquidHypFour ⟹ (A k).Infinite (137 k have the
finite checks in strong form; implications strong⇒weak proved).

## 2. Exact missing statements (after Phase 124)

- `UniformSplitPlusOneHypFour k` (equivalently downstream
  `UBAveragedHypFour k`): averaged split-prime bound, ℓ-uniform.
  Full per-ℓ range is beyond GRH-Chebotarev; averaged form is
  the right target. Mathlib route candidate: Selberg-sieve
  (Brun–Titchmarsh) instantiation — large new formalization.
- `SignedEquidHypFour k`: eventually νSum ≥ main/2. Not implied
  by GRH/PV/BV by known routes; computational evidence possible.
- `AbcPow10`: abc at ε=1/10. Open.
- Batches closed; k=108 HrAll false.

## 3. Recorded defects / housekeeping

1. Phase 124 to be committed (follow-up to Phase 123 `2e295eb`).
2. `PHASE11_SELFLOG_DESCENT.md` §5 König's-lemma step still open.
3. README "556 audited declarations" stale metric (real: 19590).
