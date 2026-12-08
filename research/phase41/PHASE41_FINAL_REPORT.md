# Phase 41 — UB Formalized via FinPass Route; TailAbs Route Refuted

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 41
(1) proved the unconditional double-Möbius identity for the sector
count in Lean, (2) refuted the planned absolute-tail target
(multiplicity obstruction, S1 countermodel), (3) formalized the
corrected FinPass route with per-prime UB deriving sector density,
and (4) updated the Phase 30 boundary map with Phases 31–40.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase41UB.lean`)

Unconditional:
1. `sum_divisors_moebius_eq`: Σ_{d∣N}μ(d)=[N=1] (no Mathlib lemma exists).
2. `moebius_indicator_eq`: Σ_{m∣t}μ(m)[g^{t/m}=1]=[orderOf g=t].
3. `sectorCard_eq_moebius`: sector count = Σμ(m)μ(n)·levelCountFour.
4. `finPass_card_le`: FinPass ≤ sector + Σ_{y₀<ℓ≤Z}Bad + largeBad.
5. `sum_inv_sq_le`: Σ_{ℓ>y₀}1/ℓ² ≤ 1/y₀.

Conditional (proved derivations):
6. `SectorDensityHypFour_of_SectorUBHypFour`, `tendsto...of_SectorUBHyp`.

Audit total: **643 declarations**, standard axioms only.

## 3. Programme results

- **S1 UB theory:** TailAbsHyp is NOT implied by clean per-ℓ UB —
  multiplicity countermodel (bad at r primes counts 2^r in Möbius
  tail; UB1 holds pointwise, tail/π→∞). Corrected route:
  sector = FinPass_{y₀} ∖ ⋃_{ℓ>y₀}Bad_ℓ — density from per-ℓ UB1
  (summed ≤2Cπ/y₀) + unconditional large-ℓ Φ_d bound + finite
  Chebotarev, no multiplicity. FinMain unconditional modulo finite
  Chebotarev (absent from Mathlib); δ(y₀)→δ_{k,2}>0 (Phase 40 values).
  Computation: identity exact at 2·10⁵; TailSq/π=0.138 vs ΣBad/π=0.019
  (multiplicity ratio 7.2 at y₀=20, k=36).
- **S2 boundary update:** routes 17–26 (Phases 31–40) + 13-hypothesis
  strength/equivalence table appended to Phase 30 map.
- **S3 red team:** [PASS] summed identity independently scratch-compiled
  end-to-end (exit 0, standard axioms). Fatal trap in naive plan:
  range-based levelCount counts p=2 (t=0) — Fix A (Icc 3 X, as
  committed) mandatory. Exact names verified; extension needs m∣t
  conjunct; ¬Prime/open-Classical load-bearing.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8360 jobs)`.
- Axiom audit: **exit 0**, **643** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase41_verify_suite.py`: **exit 0**, `PASS` (14 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; SectorUBHypFour (FinPass Chebotarev + intermediate
  UB + Φ_d tail formalization); abc; HT-AD; DivEquidHyp; SharpCompSupply.

## 6. Honest assessment

The reciprocal-divergence input is now reduced to the sharpest known
form: three named inputs (finite Chebotarev main term — a theorem
awaiting Mathlib formalization; per-prime intermediate-ℓ bad-count
bound ≪π(X)/ℓ² — GRH-strength; Φ_d large tail — unconditional in
principle), with every implication between them and Σ_{P_k}1/p→∞
proved in Lean, including the unconditional Möbius expansion. S1's
multiplicity countermodel closes the absolute-tail shortcut
permanently. The remaining gap is exactly averaged Chebotarev in the
intermediate range — the same wall as Artin's conjecture — now with
Mathlib lacking even finite-field Chebotarev density.

## 7. Recommendation

Next: commit Phase 41. Then either (a) formalize finite-field
Chebotarev density for the specific fields K_{m,n} (large Mathlib
project, removes one of three UB inputs), or (b) consolidate: the
boundary map is now complete through Phase 40; a Phase 42 survey
vertex — a single-page "status of Erdős 479" synthesis — is the
remaining expository deliverable before any new analytic attack.
