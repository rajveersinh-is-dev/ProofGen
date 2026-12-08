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

Audit total: **636 declarations**, standard axioms only.

## 3. Programme results (3 subagents, pending at report time)

- **S1 sector theory:** δ_{k,2} product formulas; Hooley
  inclusion–exclusion error budget (summed Chebotarev error over m≤y,
  Brun–Titchmarsh tail) — verdict [unconditional | GRH-needed] —
  follow-up commit.
- **S2 sector census:** [COMPUTED exact to 10⁷] sector ratio ≥0.147 for
  all five k (worst k=18: 0.147433 at 10⁷), |ratio(10⁷)−ratio(10⁶)|≤0.01;
  Σ_sector 1/p slopes agree with final ratios within 0.0025. Verdict
  SUPPORTED (ratio ≳0.10).
- **S3 red team:** formalization audit + Mathlib Chebotarev grep
  — follow-up commit.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8358 jobs)`.
- Axiom audit: **exit 0**, **636** declarations, **0** non-standard.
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
