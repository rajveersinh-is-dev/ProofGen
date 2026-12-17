# Phase 73 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.

## 2. Exact missing statements (after Phase 73)

- Phase 74 (density assembly, conditional on ∀-PIT): for each
  m,n: split-density at KMN from `PrimeIdealTheoremHyp (KMN m n k)`
  + `isGalois_KMN` (Phase45 `tendsto_split_density`); counting
  bridge |levelCountFour − splitPrimesLe.card| ≤ C(m,n) from
  Phase60 `splitCompletely_KMN_iff_level` (finite exceptions:
  2lk, conductor norms, discr); uniformity over m,n ≤ M by
  finite max ⟹ clause 1–2 of `SectorSplitHypFour` (with
  c(m,n) = 1/finrank, or its Phase73 arithmetic form).
- Phase 75 (δ-positivity): clause 3 of `SectorSplitHypFour`
  with c(m,n) from `finrank_KMN_eq_arithComplete` — alternating
  sum over prime-subset products ≥ δ > 0 eventually. Needs
  `hr` for all squarefree products (restrict k: odd prime
  divisor r₀ with q∤v_{r₀}(k) ∀ odd q — i.e. v_{r₀}(k)=±1 and
  k has an odd prime factor, e.g. k=2·odd-squarefree-ish cases;
  scope honestly).
- Intermediate UB (`UBPerPrimeHypFour`), large tail, abc +
  error bridge (existing conditional theorems Phase 20/21).
- PIT/continuation (Phase 44 (ii)): deepest blocker.
- Non-squarefree m,n prime-power steps.

## 3. Recorded defects / housekeeping

1. Phase 73 to be committed (follow-up to Phase 72 `56266a2`).
2. Errata: PHASE72_FINAL_REPORT.md §5 overstated scope
   ("fully arithmetic in ALL regimes"); corrected in place by
   appended errata at Phase 73 integration. Phase72 headline
   itself is correctly scoped in its statement.
3. Untracked duplicate draft Phase72Dep1.lean still untouched.
4. `PHASE11_SELFLOG_DESCENT.md` §5 König's-lemma step still open.
