# Phase 166 — BV Assembly (tier B+C)

**Outcome: conditional BVChi + unconditional components;
AveragedChebotarev not implied (pinpointed).**

New file `Phase166BV.lean` (14 theorems):
- Unconditional weighted means: `primMeanSq166_psi_le_uncond166`
  (≤96(X+Q²)XlogX), TypeI₁ version, clean corollary
  `(Σ_{2≤q≤Q}Σ^*‖ψ(X,χ)‖/φ(q))² ≤ 192·Q·X²·logX` (Q²≤X) —
  exact `√(Q·logX)` loss vs BV.
- Three-piece split `primMeanSq166_psi_le_three166` (any u,v).
- Per-q coprime filtering `psiChiOf_eq_sum_filter_coprime166`,
  `bilinCharSum_filter_coprime166` (single-q only; does not
  repair Phase 148/149 uniform coprimality).
- Fixed-ε Mertens input with explicit X0≤exp((C/ε)³)-type.
- **Tier B headline** `bvChi166_of_uniformVaughanPieceMeanHyp166`:
  under `UniformVaughanPieceMeanHyp166 K A` (each Vaughan piece
  weighted mean ≤K·X²/(Q(logX)^{2A}) for Q≤√X/(logX)^{A+1}):
  `Σ_{2≤q≤Q}Σ^*‖psiChi X χ‖/φ(q) ≤ 3√K·X/(logX)^A`.
  Max_a ψ form NOT proved (conductor grouping + (n,q) correction
  + PNT-strength principal term absent; only Chebyshev ≤12X).
- Downstream verdict (header): AveragedChebotarevHypFour NOT
  implied — (i) density mismatch: split main term X/(ℓ²logX)
  (Kummer condition 2ℓ∣p−1 ∧ 4^{(p−1)/2ℓ}=1, Phase 128) vs BV
  AP density 1/φ(2ℓ); Kummer cut is KMN-Chebotarev itself;
  (ii) range ℓ≤√X·logX exceeds BV range; (iii) π-vs-ψ loss.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9196 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20745** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase166_verify_suite.py`: **exit 0**, `PASS` (20 checks).

## Recommendation

Commit Phase 166. Next: Phase 167 SecondMomentHypFour attack
(Parseval/sieve route from Phase 138 barriers), honest tiers.
