# Phase 99 — Self-Recursion Ledger (Implication + HTAD Scout)

Labels: [PROVED-LEAN | OPEN-HYP | DATA].

## Step R0 — Stale check

[DATA] Clean at open.

## Step R1 — Good levels

[PROVED-LEAN] card_splitPrimesLe_le_of_primeIdealsLe:
#split·[K]≤π_K (Phase95 fiber) + degree ℓ(ℓ−1) (M4 direct;
Mk via hkpow ℓ>|k| from le_natAbs_of_pow_eq) ⟹ split bound 2C.

## Step R2 — Bad levels + assembly

[PROVED-LEAN] ℓ≤|k|: #split≤π(X)≤2X/logX eventually (Phase39),
absorbed into C'=max(2C,2max(|k|,3)²); threshold max X₀ (max Xπ 3).
Headline uniformSplit_of_uniformPrimeIdealUpper + k=6 corollary.

## Step R3 — HTAD scout

[DATA] Verdict BLOCKED: HTADFour minimal (=AvgCharHypFour);
absolute err-form heuristically false (Parseval, formalized);
per-prime GRH bounds insufficient in principle; Mathlib lacks
explicit formula/Chebotarev/large sieve/BV/zero-free regions.
Keep HTADFour named (Phases 92-98 already do).

## Fixpoint

π_K ⟹ split documented; HTAD irreducible. Remaining: uniform
split bound, abc, HTADFour. Phase 100: master reduction.
No unconditional claim; Erdős 479 open.
