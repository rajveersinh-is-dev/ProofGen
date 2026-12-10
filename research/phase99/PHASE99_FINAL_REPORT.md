# Phase 99 — π_K ⟹ Split Implication; HTAD Scout Verdict

**Outcome: FAILED to achieve G1–G4 unconditionally. No
unconditional infinitude proved.** Two workstreams:

(1) Implication lemma (proved): `uniformSplit_of_uniformPrimeIdealUpper`:
UniformPrimeIdealUpperHypFour k ⟹ UniformSplitPrimeUpperHypFour k
(k∉{0,±1}). Route: good levels ℓ>|k| via #split·[K]≤π_K
(Phase95 fiber lemma) + degree ℓ(ℓ−1) (Phase95; Mk hkpow from
le_natAbs_of_pow_eq); bad levels ℓ≤|k| absorbed by
#split≤π(X)≤2X/logX eventually (Phase39 upper PNT bound),
constant C'=max(2C, 2·max(|k|,3)²). Corollary capstone for k=6
from π_K hypothesis. This documents Phase95's π_K hypothesis
as strictly stronger than Phase98's split form.

(2) HTAD scout (read-only, verdict BLOCKED for reduction):
HTADFour is already minimal — equivalent to AvgCharHypFour
(signed first-moment cancellation, Phase24 identity formalized);
absolute err=o(main) heuristically false (Parseval lower bound
formalized Phase21/92); per-prime GRH/Pólya–Vinogradov bounds
insufficient even in principle (RMS |T_p|≳√ω≫ω/φ); no Mathlib
Chebotarev/GRH/explicit-formula/large-sieve/BV; fields grow
with p (log Δ≫log(4^p)). Recommendation recorded: keep
HTADFour as named open hypothesis (already done Phases 92-98).

Remaining walls: uniform split bound, abc, HTADFour.

## 1. Primary target status

Erdős Problem 479 remains **OPEN** (unconditionally).
`Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new file `Phase99Implication.lean`, 5 theorems)

Key: `uniformSplit_of_uniformPrimeIdealUpper` (headline),
`card_splitPrimesLe_le_of_primeIdealsLe` (good-level helper),
`card_splitPrimesLe_le_of_le_primeCounting` (bad-level helper),
`card_splitPrimesLe_le_primeCounting`, `A_six_infinite_of_uniform_abc_HTAD`.

Audit total: **2068 declarations**, **0 non-standard**.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8936 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **2068** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase99_verify_suite.py`: **exit 0**, `PASS` (11 checks).

## 4. WHAT IS NOT PROVED

- Erdős 479 unconditionally; uniform split bound; abc; HTADFour.

## 5. Honest assessment

The reduction is complete: infinitude for the six covered k now
follows from exactly three named open hypotheses (uniform
split-prime bound, abc, HTADFour), each GRH-strength-or-beyond.
Phase 100 consolidates this into one master reduction theorem
for general even k.

## 6. Recommendation

Commit Phase 99. Next: Phase 100 master reduction theorem.
