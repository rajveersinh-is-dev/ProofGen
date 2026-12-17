# Phase 32 — Top Dyadic Block Attack: CS Route Proved Dead by Six Orders of Magnitude

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 32
formalized the moving-threshold (X/4) split with a CS-optimal bound for
the small part and isolated the top block — then S3 quantified that the
CS route to the small part misses by a factor ~3×10⁶. The top block
itself is the singleton-fibre regime (Phase 29 Step B) where no averaging
exists.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase32TopBlock.lean`, 10 theorems)

1. `smallMovingSumFour/Two`, `topMovingSumFour/Two` definitions.
2. `small_add_topMovingFour/Two`: split identities.
3. `smallMovingSum*_sq_le`: `‖small‖² ≤ card_small · Σ_{small} pairs_p`.
4. `SmallMovingBoundHypFour/Two`: `(card·PairsSum_small) = o(Main²)`.
5. `smallMovingSum*_isLittleO_of_bound`: sqrt transfer.
6. `TopBlockHypFour/Two` definitions.
7. `HTAD*_of_top_small`: derivation.
8. Complete top-block chains both tracks.

Audit total: **593 declarations**, standard axioms only.

## 3. Programme results (3 subagents)

- **S3 split red team:** generic pieces scratch-confirmed (CS wrapper,
  concrete bound via Phase 26 defect lemma, sqrt transfer — lead's file
  compiles standalone per S3 read-only check, now also lake-built).
  **SmallMovingBoundHyp heuristic-FALSE verified**: diagonal bound
  pairs≥ω gives card_small∈[11614,19399] at k=36,X=10⁶, truncated lower
  bound C_lb=8.48×10⁷ vs Main_Q²≈27 (ratio 3.1×10⁶); rescue needs
  Main(10⁶)≥9208 (1769× Main_Q). Logic correction: (small=o∧top=o) ⟺
  (HT-AD∧small=o) ⟺ (HT-AD∧top=o); HT-AD alone implies neither part.
- **S1 top-block audit:** [BLOCKED — top block is subset of Step B regime],
  with corrections: t_p<2 forces t_p=1 exactly (d_p=(p−1)/2, p∈(X/2,X]);
  top count 35–41% of admLe but μ-model top mass Θ(1), share only
  2.2–3.7% of Main (≍c/log₂X), not ~0.9. TopSigned heuristically true
  (√MainMu_top/MainMu ≈ 0.04) but blocked: d_p injective, e_q>X fibres
  singleton — no averaging variable. Small CS overshoot 2.5–3.0×10⁴ at
  X=10⁷ growing ≍X/(log X)^{3/2}; even ideal CS overshoots 84–91×.
- **S2 top-block computation:** [PLAUSIBLE, truncated] TopSum/Main_Q at
  corner = −0.0037/−0.0022/−0.0027 (k=36/18/10), decaying along diagonal;
  ν_top=0 in every grid row (TopSum=−Main_top in-window, share 0.2–0.4%);
  μ-model top share declines likewise. Caveat: √missing-mass bias scale
  exceeds truncated ratio 77–328× — truncated data alone cannot confirm;
  plausibility = truncated smallness + μ-model decline jointly.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8342 jobs)`.
- Axiom audit: **exit 0**, **593** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase32_verify_suite.py`: **exit 0**, `PASS` (12 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; abc; reciprocal divergence; HT-AD and equivalents;
  TopBlockHyp (singleton regime); small=o(Main) by any method (CS route
  dead by ~10⁶, cancellation unproved); eventual ω₂ (general k).

## 6. Honest assessment

The moving split was the last structural decomposition not yet formalized.
It now is — with the quantitative verdict that the small part cannot be
handled by Cauchy–Schwarz (off by six orders of magnitude) and the top
part has no averaging structure (singleton fibres). Both halves need the
same first-moment cancellation as HT-AD itself. Combined with Phases
21–31, the boundary is complete: no known analytic mechanism, at any
scale or in any regrouping, yields HT-AD from weaker inputs.

## 7. Recommendation

Next: commit Phase 32 (+S1/S2 follow-up); then consolidate — the
boundary-map survey (Phase 30) updated with Phase 31–32 obstructions is
the durable deliverable. Further analytic attacks should target HT-AD's
first-moment cancellation directly with new input (e.g. explicit
large-sieve over admLe primes with moduli in short intervals and
coefficients supported on big(p) — stating exactly which mean-value
theorem would suffice), rather than new decompositions.
