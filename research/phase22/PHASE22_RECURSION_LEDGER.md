# Phase 22 — Self-Recursion Ledger

Labels: [PROVED-LEAN | PROVED-INFORMAL | CONDITIONAL | COMPUTED | HEURISTIC | REFUTED | OPEN].

## Step R1 — Signed hypothesis formalization

**C.** Signed equidistribution (νSum ≥ main/2 eventually) + main→∞ ⟹ νSum→∞ ⟹ supply.
**Verdict.** [PROVED-LEAN] both tracks (`Phase22SignedEquid.lean`):
hypotheses named, tendsto transfers proved, complete chains assembled.
The signed hypothesis itself [OPEN].

## Step R2 — Provability routes (S1)

[OPEN] — not merely uniform Chebotarev: Chebotarev counts primes ≤y in a
Frobenius class, ν_p counts the ω_p divisors of a single integer (wrong
set at every y); duality p≡α_q (mod e_q) has five proved obstructions
(p<q kills fixed-q density, e_q up to 4^X vs range X, hit condition
p-dependent, P_k no AP/density). GRH-insufficiency verified in
method/scale (signed is GRH-compatible). Variance at Poisson scale is
compatible with ν≡0 — signed needs first-moment cancellation across p:
exact sufficient HT-AD `Σ_{p≤X}(ν_p − ω_p/φ(d_p)) = o(Main(X))`.

## Step R3 — Computational νSum growth (S2)

Truncated νSum_{Q=10⁶} over k∈{10,18,36,−6,−30}, X≤10⁶: only **7 hits total**
(all p≤137), νSum_Q flat from X=10³ (slope 0) while main_lb grows;
ratios νSum_Q/main_lb at 10⁶: 0.30–0.59, ≥1/2 only k=−30, all decreasing.
**Verdict.** [COMPUTED, WEAK / CONTRADICTED(truncated) for 4/5 k] — but
Poisson noise dominates (7 observed vs ≈11.2 expected under
equidistribution) and omitted q>10⁶ mass (expected ≈S(X)=1.7–3.3) is
comparable to the main/2 threshold. Does **not** refute the true signed
hypothesis; truncation at reachable Q cannot decide it.

## Step R4 — Consistency (S3 red team, 21 findings)

Chain νSum→∞⟹supply [CONFIRMED line-by-line]; Parseval vs signed
[CONSISTENT — contradicts err½ only]; random model νSum/mainSum→1
[CONSISTENT]; complete-record true ratios 0.54–1.16 [CONSISTENT];
truncated decline [FALSE as evidence against]. Top risk: direct νSum→∞
form ≈ supply itself (repackaging); ratio form fails exactly under
main-weighted depletion δ̄>1−c — no mechanism found, none excluded;
abstract countermodel shows independence from main→∞+ω≥1+Parseval.

## Fixpoint

Signed equidistribution is now the single named analytic input replacing
the false err clause, with a complete Lean chain abc/ω₂ + Σ1/p + signed
⟹ infinite. Its truth is supported by the random model but **not** by
truncated computation (counts too small, truncation comparable to signal).
No G1–G4 milestone is claimed.
