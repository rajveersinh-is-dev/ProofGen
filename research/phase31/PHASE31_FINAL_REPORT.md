# Phase 31 — Dyadic Uniformity in d_p: Smallest Unresolved Sub-Statement Isolated

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 31
split HT-AD by dyadic order intervals, proved the partition identity and
per-d free finiteness in Lean, derived HT-AD from a uniform dyadic rate
hypothesis, and found the rate itself strained exactly in the top blocks
where Main mass concentrates.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase31Dyadic.lean`, 10 theorems)

1. `ordFour_le_of_mem`/`ordTwo_le_of_mem`: ord ≤ p−1 via orderOf_dvd_card_sub_one.
2. `nuSum*_sub_main*_eq_sum_dyadic`: dyadic partition identities.
3. `exactOrdHyp*_of_tendsto_main*`: per-fixed-d sums eventually constant
   (p | 4^d−1 ⇒ p≤4^d), hence o(Main) given Main→∞ — proved, no uniformity.
4. `UniDyadicHypFour/Two`: uniform rate ∀j, ‖block_j‖·(log₂X+2) ≤ ε·Main.
5. `HTAD*_of_UniDyadicHyp`: derivation over ≤log₂X+2 blocks.
6. Complete UniDyadic chains both tracks.

Audit total: **583 declarations**, standard axioms only.

## 3. Programme results (3 subagents)

- **S1 uniformity audit:** UniDyadicHyp **heuristically FALSE in every
  regime**: fixed-j blocks converge to nonzero constants C_j≠0 (computed
  −1/2, −3/4) vs threshold ε·M*; intermediate/top blocks fluctuate Θ(1)
  vs ε·Θ(1) (Main≍log X scale, block masses ≈const per block, census
  X=10⁷). Per-block o(Main) remains plausible (fixed-j free — proved
  here; moving-j O_p(√loglog X)). Absolute C(d) bounds exponential in d,
  useless. Uniform-rate derivation kept only as calibration.
- **S2 dyadic computation:** [WEAK] max_j|B_j|/Main_Q at (10⁶,10⁷) =
  0.145/0.468/0.154 (k=36/18/10), Σ|B_j|/Main_Q bounded ≤1.88 but not →0;
  ν frozen so most B_j^Q=−Main_j^Q exactly — truncation artefact dominates.
  Cross-validated vs Phases 20/22/29 exactly.
- **S3 derivation red team:** partition/derivation/per-d patterns
  scratch-confirmed; ∀j vs ∀j∈range trap and Nat.log_mono_right name
  documented (both encountered and fixed by lead).

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8340 jobs)`.
- Axiom audit: **exit 0**, **583** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase31_verify_suite.py`: **exit 0**, `PASS` (11 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; abc; reciprocal divergence; HT-AD and equivalents;
  UniDyadicHyp (uniform rate open, data WEAK); eventual ω₂ (general k).

## 6. Honest assessment

The dyadic split does not circumvent HT-AD: fixed-d pieces are free
(finite), top dyadic blocks carry the mass and the same first-moment
cancellation problem, and truncated data cannot distinguish the uniform
rate from its negation. Phase 31's durable content is the proved
partition + per-d finiteness + derivation ladder, pinpointing uniformity
in d_p as the exact analytic residue.

## 7. Recommendation

Next: commit Phase 31; then either (1) attack the top dyadic block
directly (d_p ≍ X^θ regime: primes with large order — sparse, possibly
tractable via character sums over p with ord in interval), or (2) stop
analytic-layer phases and consolidate the boundary map as the final
deliverable of this programme segment.
