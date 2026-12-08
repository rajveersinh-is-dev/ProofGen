# Phase 25 — Mean-Value Double-Sum Form + k=27 Census: Final Report

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 25
formalized the double-sum mean-value form of AvgCharHyp with proved
equivalence to HT-AD (both tracks), and exhausted the k=27 seed box at
exactly one reciprocal-pair seed.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase25MV.lean`, 9 theorems)

1. `AvgCharDoubleSumFour/Two` definitions (pairs (p,q), weights φ⁻¹χ(a⁻¹)χ(q)).
2. `MVHypFour/Two`: double sum = o(Main).
3. `avgCharSum*_per_prime`: rearrangement (mul_sum/sum_comm).
4. `AvgCharSum*_eq_double`: summed identity.
5. `MVHyp*_iff_AvgCharHyp*`: equivalence (hence ⟺ HT-AD).
6. Complete MV chains both tracks.
7. `mem_A_27_174934013` (alias of Phase 9 witness `gap_twenty_seven_second_witness`).

Audit total: **524 declarations**, standard axioms only.

## 3. Programme results (3 subagents)

- **S2 MV audit:** verdict **identical repackaging, zero weakening** —
  classical large sieve/BV inapplicable (varying modulus, p-dependent
  support length ~4^X, signed first vs second moment); L² strengthening
  must beat Parseval diagonal, heuristically false. Mathlib grep: 0 hits
  (large sieve, BV, Dirichlet-polynomial MV, Pólya–Vinogradov).
- **S1 k=27 census:** exactly **1** certified pair seed in complete box
  (11213·15601; 12.9M-test brute sub-box, 0 mismatches; counts/S match
  Phase 18/20 exactly). Prime seed 5 only (p|25 forcing). Density
  5.1·10⁻⁵/admissible.
- **S3 MV red team:** rearrangement + IsLittleO congruence [CONFIRMED]
  (scratch-compiled; `IsLittleO.congr'`/`congr_left`); strength verdict
  [REPACKAGING] for MVHyp (top risk: mistaken for a mean-value theorem);
  MV-abs-p heuristic-false at ratio ≍1; MV-L2 implication confirmed but
  hypothesis [HEURISTIC-FALSE] verified — Σ|D_p|²~Main ≫ Main²/N by
  factor 877× already in truncated k=36 data — **not formalized**, per
  recommendation. k=27 route confirmed (`trackF_pair_mem_A`; existing
  Phase 9 witness, alias adopted).

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8328 jobs)`.
- Axiom audit: **exit 0**, **524** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase25_verify_suite.py`: **exit 0**, `PASS` (16 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; abc; reciprocal divergence; HT-AD/AvgCharHyp/MVHyp
  (all equivalent, all open); eventual ω₂ (general k); any seed iteration.

## 6. Honest assessment

The analytic input now has three proved-equivalent forms (real HT-AD,
character AvgChar, double-sum MV) — repackaging, not progress toward
proving it, exactly as S2/S3 warn. Seed censuses at three targets are
exhausted (−3: 6, 36: 2, 27: 1+prime), all Lean-certified, none iterable.
Further phases of packaging have hit diminishing returns; remaining
progress needs new analytic mathematics (averaged first-moment bounds in
varying moduli) or a genuinely new supply mechanism.

## 7. Recommendation

Next: commit Phase 25 (+S3 follow-up); then either (1) state an explicit
large-sieve-strength hypothesis for the p-averaged Dirichlet polynomial
and derive MVHyp from it (one more conditional layer, honestly labeled —
MVHyp from MV-strength hypothesis is contentful only if the hypothesis
is checkably weaker), or (2) widen census to k=6 (base-4, even) to test
seed scarcity universality across parities.
