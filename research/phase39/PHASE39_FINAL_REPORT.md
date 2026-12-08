# Phase 39 — Density ⟹ Reciprocal Divergence: Derivation Proved in Lean

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 39
reduced reciprocal-prime divergence to positive lower density of
admissible primes — with the complete derivation (geometric blocks,
PNT bounds, harmonic divergence) proved in Lean. DensityHyp itself is
GRH-Chebotarev-strength open; Hooley fixed-index route mapped.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase39Density.lean`, 4 theorems)

1. `primeCounting_bounds_eventually`: X/(2logX) ≤ π(X) ≤ 2X/logX eventually.
2. `tendsto_sumInvPrimeFour_of_DensityHyp`: DensityHypFour ⟹
   Tendsto (sumInvPrimeFour k) atTop atTop. Block ratio R>16/c works for
   ANY c>0; log X_{j+1} ≤ 2log X_j eventually; per-block ≥ c/(4(j+1)L).
3. Corollaries: divMainFour → ∞ and DivEquid hit-existence from Density.

Audit total: **632 declarations**, standard axioms only.

## 3. Programme results

- **S1 theory:** sector-premise CORRECTION — fixed-d sectors are finite
  (p∣Φ_d(4)); mass at bounded index j=(p−1)/d (j=2: 75–89%). Density
  verdict: **[GRH-conditional plausible | unconditional OPEN]** for all
  five k. Route: Hooley fixed-index inclusion–exclusion over
  Q(ζ_{jm},4^{1/jm},k^{1/jm}) + GRH-Chebotarev; unconditional tail
  uncontrolled. Naive δ̂_k (0.455/0.216/0.228/0.228/0.228) vs empirical
  (0.398/0.195/0.218/0.222/0.216); safe witness c=1/10. Block argument
  verified: no AP uniformity needed (R>2/c suffices via PNT).
- **S2 data:** [COMPUTED] ratios A(X)/π(X) at 10⁶ =
  0.3983/0.1949/0.2183/0.2240/0.2151 (k=36/18/10/6/−30), last-decade
  changes ±0.0027; verdict SUPPORTED (positive limit ≥0.15). Caveat:
  cumulative-only partial summation at c=0.19 needs R=10 at reachable X
  (formal proof chooses R>16/c freely — no reachability constraint).
  Sectors d_p≤1000: 83–163 primes carrying 67–80% of S.
- **S3 derivation red team:** [PASS] — independent scratch proof
  (Phase39Scratch5.lean, exit 0, standard axioms) via abstract
  block_numeric + sdiff card route confirms exactly the committed
  choices: R>16/c (forced by coarse π bounds, not 2/c), base
  Y≥max(X₀,Xπ,3,R), right-closed blocks (X_j,X_{j+1}] (exact card
  subtraction, no π(X−1) friction). Exact Mathlib names verified
  (Nat.isEquivalent_primeCounting WeakPNT:143;
  Real.tendsto_sum_range_one_div_nat_succ_atTop PSeries:359).
  One cosmetic unused-push_cast linter warning removed in follow-up.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8356 jobs)`.
- Axiom audit: **exit 0**, **632** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase39_verify_suite.py`: **exit 0**, `PASS` (11 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; DensityHypFour (GRH-strength); abc; HT-AD and
  equivalents; DivEquidHyp; SharpCompSupplyHyp; eventual ω₂.

## 6. Honest assessment

The reciprocal-divergence input is now reduced to a single clean
statement — positive lower density of P_k — with every downstream
implication proved in Lean (divMain divergence, divisor-hit existence,
and via Phase 20 the main-term divergence modulo abc/ω₂). The density
statement itself is a Chebotarev-type conjecture: S1 shows the
correct formulation is fixed-index (Hooley), not fixed-order, and that
unconditional proof is blocked by tail control, exactly as for Artin's
conjecture. Empirical support is strong (ratios stable ≥0.19).

## 7. Recommendation

Next: commit Phase 39 (+S3 follow-up); then consolidate: update the
Phase 30 boundary map with Phases 31–39 (dyadic uniformity false,
top-block budget, adjoin death, composite emptiness at both filters,
divisor equidistribution HT-AD-strength, density GRH-strength) — the
survey deliverable — before any further analytic attack.
