# Phase 34 — Top-Block Character Sums and UTCHyp: Identity Proved, Chebotarev Route Blocked at Every θ

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 34
attacked the top dyadic block directly: the t_p=1 characterization and
character-sum identity are proved in Lean, UTCHyp is formalized as the
exact uniform-Chebotarev sub-statement — and S1's exact error budget
shows uniform Chebotarev is insufficient at **every** truncation θ.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase34TopChar.lean`, 8 theorems)

1. `ordFour_eq_half_of_gt`: ord>X/4 (p≤X, admissible) ⟹ 2·ord=p−1.
2. `ordTwo_le_sub_one_of_mem`: base-2 order bound.
3. `TopCharSumFour/Two` definitions.
4. `cast_topMovingSum*_eq`: cast identities via per-prime orthogonality.
5. `UTCHypFour/Two` definitions.
6. `TopBlockHyp*_of_UTCHyp*`: derivations.
7. Complete UTC chains both tracks.

Audit total: **606 declarations**, standard axioms only.

## 3. Programme results (3 subagents: S1 integrated, S2 pending)

- **S1 top-block audit: [BLOCKED at every θ].** GRH-effective Chebotarev
  in L_ℓ=Q(ζ_{2ℓ},4^{1/ℓ}) (degree exactly ℓ(ℓ−1)): fixed ℓ fine
  (√X log X ≪ X/log X), but ℓ=X^θ gives error/main ≍ X^{2θ−1/2}(log X)²
  optimistic (X^{3θ−1/2} realistic); top needs ℓ up to X/2 (θ→1): ratio
  ≍X^{3/2}; summed absolute error ≍X^{5/2} ≫ main ≍X/log X (at X=10⁶
  ratio ≈1.9×10⁹). Truncation tradeoff: Chebotarev needs θ<1/4,
  elementary large-ℓ tail needs θ>1/2 — no window. q-side double
  Chebotarev blocked (singleton fibres, degree ≳φ(d_p)≍X vs ω_p≍logX
  divisors). UTCHyp ⟺ TopBlockHyp [PROVED equivalence, zero weakening].
  Numerics: diagonal |TopSum_Q|/Main_Q strictly decreasing (corner
  0.0037/0.0022/0.0027), ν_top≡0 so ratio = truncated top main share;
  bias scale exceeds it 77–328× — inconclusive alone.
- **S2 derivation red team:** all items [CONFIRMED] scratch-compiled
  (ord characterization, cast identity via plain `exact`, UTCHyp transfer
  both directions); repackaging flagged — "uniform" carries no ∀j
  quantifier. Lead lake build gate subsequently passed (8346 jobs).

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8346 jobs)`.
- Axiom audit: **exit 0**, **606** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase34_verify_suite.py`: **exit 0**, `PASS` (11 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; abc; reciprocal divergence; HT-AD and equivalents
  (UTCHyp ≡ TopBlockHyp); eventual ω₂ (general k); any averaged
  character-sum estimate in varying moduli.

## 6. Honest assessment

The top block was the last regime not yet isolated in Lean. It is now:
characterized exactly (t_p=1, injective moduli), identity-proved in
character form, and shown to sit beyond uniform Chebotarev at every
truncation (exact budget, S1). Together with Phases 21–33, every
analytic route to HT-AD short of HT-AD itself is either refuted,
heuristic-false, or proved insufficient with quantified factors. The
remaining gap is first-moment cancellation for which no known theorem
(GRH included, wrong shape) suffices.

## 7. Recommendation

Next: commit Phase 34 (+S2 follow-up); then consolidate — update the
Phase 30 boundary map with Phases 31–34 obstructions (dyadic uniformity
false as uniform rate, top-block Chebotarev budget, adjoin step-1 death)
as the durable survey deliverable.
