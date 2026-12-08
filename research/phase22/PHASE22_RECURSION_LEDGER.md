# Phase 22 — Self-Recursion Ledger

Labels: [PROVED-LEAN | PROVED-INFORMAL | CONDITIONAL | COMPUTED | HEURISTIC | REFUTED | OPEN].

## Step R1 — Signed hypothesis formalization

**C.** Signed equidistribution (νSum ≥ main/2 eventually) + main→∞ ⟹ νSum→∞ ⟹ supply.
**Verdict.** [PROVED-LEAN] both tracks (`Phase22SignedEquid.lean`):
hypotheses named, tendsto transfers proved, complete chains assembled.
The signed hypothesis itself [OPEN].

## Step R2 — Provability routes (S1, pending full report)

Chebotarev in Q(ζ_{d_p}, k^{1/d_p}) has varying fields (conductor →∞ with p);
ν_p counts divisors of one integer, not primes ≤y — duality via
p ≡ a_q(k) (mod ord_q 4) swaps the roles but introduces unbounded q-range.
GRH bounds prime sums, wrong shape (Phase 21 S3). Uniform/effective
Chebotarev with conductor uniformity is the missing theorem class.
**Verdict.** [OPEN — needs uniform Chebotarev-strength input]; see S1 report.

## Step R3 — Computational νSum growth (S2)

Truncated νSum_{Q=10⁶} over k∈{10,18,36,−6,−30}, X≤10⁶: only **7 hits total**
(all p≤137), νSum_Q flat from X=10³ (slope 0) while main_lb grows;
ratios νSum_Q/main_lb at 10⁶: 0.30–0.59, ≥1/2 only k=−30, all decreasing.
**Verdict.** [COMPUTED, WEAK / CONTRADICTED(truncated) for 4/5 k] — but
Poisson noise dominates (7 observed vs ≈11.2 expected under
equidistribution) and omitted q>10⁶ mass (expected ≈S(X)=1.7–3.3) is
comparable to the main/2 threshold. Does **not** refute the true signed
hypothesis; truncation at reachable Q cannot decide it.

## Step R4 — Consistency (S3, pending full report)

Random-residue model: ν_p ~ Poisson(main_p), νSum/mainSum → 1 concentrated;
signed factor 1/2 has margin. No bias mechanism for the class a_p known.
**Verdict.** [CONSISTENT heuristically]; see S3 report for audit counts.

## Fixpoint

Signed equidistribution is now the single named analytic input replacing
the false err clause, with a complete Lean chain abc/ω₂ + Σ1/p + signed
⟹ infinite. Its truth is supported by the random model but **not** by
truncated computation (counts too small, truncation comparable to signal).
No G1–G4 milestone is claimed.
