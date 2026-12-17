# Phase 35 — t_p=1 Top Regime: Filter Characterization and UTCHyp1

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 35
isolated the top dyadic block exactly in Lean as the t_p=1 regime
(d_p=(p−1)/2), formalized its character-sum hypothesis UTCHyp1 with
derivation to TopBlockHyp, and quantified the CS barrier there.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase35TopT1.lean`, 9 theorems)

1. `filter_top_eq_t1Four`: top filter = {2·ord=p−1 ∧ X<4·ord} on admLe.
2. `TopT1CharSumFour/Two` definitions.
3. `TopCharSum*_eq_TopT1`: identities with Phase 34 sums.
4. `UTCHyp1Four/Two` definitions.
5. `UTCHyp*_of_UTCHyp1*`: derivations.
6. `norm_topMovingSum*_sq_le`: CS bounds over top filter.
7. Complete UTCHyp1 chains both tracks.

Audit total: **615 declarations**, standard axioms only.

## 3. Programme results (3 subagents, pending integration)

- **S1 top-regime audit:** filter identification [PROVED+COMPUTED] —
  recommended predicate `2·ord=p−1 ∧ X<4·ord` matches Lean implementation
  exactly (brute force k=36, X≤10⁴: 0 mismatches; sloppy p>X/2 form fails
  at X∈{2p−2,2p−1}). Chebotarev [BLOCKED at θ=1]: realistic error/main
  ≍X^{3θ−1/2}(log X)², summed ≍X^{5/2} vs main X/log X (ratio ~10¹⁴–10¹⁹
  at X=10⁶); truncation tradeoff no window (θ<1/6 vs θ>1/2). UTCHyp1 ⟺
  UTCHyp ⟺ TopBlockHyp [PROVED equivalence, zero weakening].
- **S2 top CS computation:** [COMPUTED truncated] CS-pairs overshoot
  √(N_top·Σpairs_top)/Main_Q = 1443/1514/1518 (k=36/18/10) at corner,
  growing monotonically (≥6 already at X=10³); rescue needs
  Main_true ≥ √(N·Σpairs^Q) = 7513/2250/2871 (~10³× certified scale).
  Σ|D^Q|² tiny only because ν_top^Q≡0 (truncation artefact, not a lower
  bound). Verdict: **CS route dead in top regime** — kills the proof
  strategy, not TopBlockHyp (whose smallness is first-moment, CS-inaccessible).
  t_p=1 filter equality verified computationally (21/21 instances exact).
- **S3 derivation red team:** [CONFIRMED] filter equality (both mem_admLe
  components load-bearing; unconditional predicate iff false — countermodel
  p=100,X=30,d=10; edges ordFour 3=1, ordFour 5=2 verified), TopT1/UTCHyp1
  in actual form, CS bound via real Chebyshev route (lead used real sq_sum
  version ✓). Recommended iff UTCHyp1⟺UTCHyp added (proved, both tracks).

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8348 jobs)`.
- Axiom audit: **exit 0**, **615** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase35_verify_suite.py`: **exit 0**, `PASS` (12 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; abc; reciprocal divergence; HT-AD and equivalents
  (UTCHyp1 ≡ UTCHyp proved); eventual ω₂ (general k).

## 6. Honest assessment

The t_p=1 regime is now exactly characterized in Lean (injective moduli
d_p=(p−1)/2, no multiplicity), with its character-sum hypothesis derived
to TopBlockHyp. No analytic weakening is gained: UTCHyp1 ≡ UTCHyp.
The top block remains the singleton-fibre regime where no averaging
variable exists (Phases 29/32/34 audits).

## 7. Recommendation

Next: commit Phase 35 (+S1–S3 follow-up); the remaining programme-level
options are consolidation of the boundary map (updated through Phase 35)
or a genuinely new mechanism — further equivalent reformulations of
HT-AD are exhausted (five proved-equivalent forms on record).
