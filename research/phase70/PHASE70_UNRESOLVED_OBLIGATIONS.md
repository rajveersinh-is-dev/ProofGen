# Phase 70 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.

## 2. Exact missing statements (after Phase 70)

- (T-sq) arithmetic evaluation: for `a ∈ ℚ`, `∃ x ∈ Fcyc, x² =
  algebraMap a` iff `|disc(sqf(a))| ∣ 2l` (quadratic subfield
  criterion for cyclotomic fields). Subsumes the `s=1` test
  (`k` square in Fcyc) and the `±2` tests in `d₂closed`.
- D4 necessity at `v₂(N)=2`, even d (Phase 46 §4.6: hardest
  sublemma, not in Mathlib/Phases 61–69).
- Quartic `Dep₁` test in the undecided regime (`s=2`,
  `v₂(n)=1`, `sqf(k)` odd ≠1, `|sqf(k)| ∣ l_odd`): evaluate
  `∃ c ∈ Fcyc, a₂ = c⁴ ∨ a₂ = c⁴·4^(l/m)`.
- Then: single-valued `d₂`, Table 3.2 specialisation.
- PIT/continuation (Phase 44 roadmap (ii)). Deepest blocker.
- Non-squarefree `m, n` prime-power steps (still assumed away).

## 3. Recorded defects / housekeeping

1. Phase 70 to be committed (follow-up to Phase 69 `c216f03`).
2. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
3. README "556 audited declarations" stale Phase-9 metric (real: 1004).
