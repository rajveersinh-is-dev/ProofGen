# Phase 40 — Fixed-Index Sector: Chain Formalized, Unconditionality Audited

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 40
isolated the dominant j=2 sector of P_k (75–89% empirically), formalized
its density hypothesis, and proved the chain sector density ⟹
Σ_{P_k}1/p = ∞ in Lean. Whether sector density is unconditional is the
audit question (pending S1–S3 at report time).

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase40Sector.lean`, 4 theorems)

1. `sectorLeFour_subset_admLeFour`, `card_sectorLeFour_le_primeCounting`.
2. `DensityHypFour_of_SectorDensityHypFour` (same constants).
3. `tendsto_sumInvPrimeFour_of_SectorDensityHypFour` (Phase 39 chain).
4. Corollaries: divMain divergence; divisor-hit existence with DivEquid.

Audit total: **639 declarations**, standard axioms only.

## 3. Programme results (3 subagents, pending at report time)

- **S1 sector theory:** δ̂_{k,2} joint-corrected model (odd product
  0.58940; (2,3)/(2,5) entanglement corrections) matches empirical to
  ≤0.3% all five k (0.34004, 0.14735, 0.18783, 0.19836, 0.18419).
  Corrections: in j=2 sector 4,k are
  quadratic RESIDUES (Euler); inclusion–exclusion is a DOUBLE Möbius
  sum (single sum counts gcd-sector ⊄ P_k, counterexample k=36,p=5).
  **Unconditionality verdict: GRH needed at one precise step.**
  Finite part (ℓ≤y₀, qualitative Chebotarev) and large-ℓ part
  (ℓ>√X log X, Φ_d counting O(X/log²X)) unconditional; intermediate
  range y₀<ℓ≲√X log X is the gap: BT gives ≪π(X)/ℓ (sum diverges),
  needed ≪π(X)/ℓ² averaged Chebotarev for K_ℓ (degree ≍ℓ³) up to
  ℓ≍√X. Unconditional Lagarias–Odlyzko effective only ℓ≤(log X)^c.
  Sufficient unconditional input (UB) stated explicitly.
- **S2 sector census:** [COMPUTED exact to 10⁷] sector ratio ≥0.147 for
  all five k (worst k=18: 0.147433 at 10⁷), |ratio(10⁷)−ratio(10⁶)|≤0.01;
  Σ_sector 1/p slopes agree with final ratios within 0.0025. Verdict
  SUPPORTED (ratio ≳0.10).
- **S3 red team:** [PASS] — independent scratch skeleton compiles
  (exit 0, standard axioms); committed file matches plan. Traps:
  file-local `open Classical` load-bearing (negative probe fails);
  bare `2*ordFour p = p−1` true at junk p=0 — admissibility conjunct
  load-bearing, never drop. **Mathlib Chebotarev density theorem
  ABSENT** (0 hits in Mathlib/Archive v4.36.0; only Dirichlet-density
  definition + infinitude results) — any Chebotarev step is new
  formalization. Three scratch-proved lemmas added in follow-up
  (`sectorLeFour_mono`, card mono, `sectorTwoFour_iff_orderOf_k`).

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8358 jobs)`.
- Axiom audit: **exit 0**, **639** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase40_verify_suite.py`: **exit 0**, `PASS` (11 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; SectorDensityHyp / DensityHyp (open; GRH-vs-
  unconditional pending S1); abc; HT-AD; DivEquidHyp; SharpCompSupplyHyp.

## 6. Honest assessment

The j=2 sector is the right subfamily: it carries most of P_k's mass,
its density would give reciprocal divergence through the proved
Phase 39–40 chain, and unlike full P_k density its defining conditions
are finite-field Chebotarev conditions at each odd level m. The single
analytic question is whether Hooley's error budget (summed finite-field
errors + tail) closes unconditionally — S1's verdict decides whether
Phase 41 can attempt an unconditional proof sketch in Lean or must
record another GRH obstruction.

## 7. Recommendation

Next: commit Phase 40 (+S1–S3 follow-up); then either (a) if S1 finds
unconditional positive lower density feasible, formalize the finite-m
truncation + tail-bound skeleton in Lean, or (b) consolidate the
Phase 30 boundary map with Phases 31–40.
