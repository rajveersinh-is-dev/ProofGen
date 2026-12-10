# Phase 88 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.**
Conditional capstones: k∈{−6,6,10,18,30,36}. G1–G4 not achieved.

## 2. Exact missing statements (after Phase 88)

- Frontier-tube bound (Phase 89): for K number field,
  d=finrank ℚ K, F₀ fundamental domain of ideal/integer lattice:
  ∃C ∀t≥1, μ.real(frontier (t • normLeOne K) + (F₀−F₀)) ≤ C·t^{d−1}
  (via one-scale Minkowski-content bound for frontier(normLeOne)
  + homogeneity scaling addHaar_smul).
- Assembly (Phase 90): IdealCountingHyp K (1−(finrank ℚ K)⁻¹)
  from sandwich (Phase88) + tube (Phase89) + Asymptotics.lean
  skeleton (class reduction, covolume algebra).
- `UBAveragedHypFour k`; `AbcConjecture`; err `IsLittleO`.

## 3. Recorded defects / housekeeping

1. Phase 88 to be committed (follow-up to Phase 86 `cf80427`).
2. `PHASE11_SELFLOG_DESCENT.md` §5 König's-lemma step still open.
3. README "556 audited declarations" stale metric (real: 1944).
