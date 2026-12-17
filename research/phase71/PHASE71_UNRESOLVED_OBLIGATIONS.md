# Phase 71 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.

## 2. Exact missing statements (after Phase 71)

- Quartic `Dep₁` test (Phase 72): in the undecided regime
  (`s=2`, `v₂(n)=1`, `sqf(k)` odd ≠1, `|sqf(k)| ∣ l_odd`),
  decide `(∃ y ∈ Fcyc, y² = u) ∨ (∃ y ∈ Fcyc, y² = −u)` where
  `u² = algebraMap (k:ℚ)`, u∈Fcyc — i.e. whether
  `√(√k) ∈ ℚ(ζ_{2l})`. Needs quartic Gauss sums / 2-adic +
  odd-prime quartic residue criteria (T-4)(ii) arithmetic.
  Then `d₂` is single-valued everywhere and Table 3.2
  specialises fully.
- PIT/continuation (Phase 44 roadmap (ii)): quantitative
  ideal-counting error absent from Mathlib. Deepest blocker.
- Non-squarefree `m, n`: prime-power (q^s, s≥2) steps inside
  Phase 63 decomposition (all of Phases 68–71 assume squarefree).

## 3. Recorded defects / housekeeping

1. Phase 71 to be committed (follow-up to Phase 70 `a466330`).
2. Two prover sessions died on harness `tool_choice` errors;
   recovery via on-disk drafts worked — keep draft files
   milestone-checked by lead when sessions are long.
3. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
4. README "556 audited declarations" stale metric (real: 1086).
