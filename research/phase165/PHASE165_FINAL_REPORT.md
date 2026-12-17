# Phase 165 — Psi-Mean Components (tier C)

**Outcome: prime-kernel + single-modulus mean components proved;
hyp164 not discharged (log-factor scale obstruction identified).**

New file `Phase165PsiMean.lean` (19 theorems):
- Prime kernel: `Σ_{χ≠1}χ(u)χ̄(v) = φ(q)−1` (u≡v), `−1`
  (coprime incongruent), `0` (either non-coprime);
  `‖primKernelMod‖≤φ(q)` (divisors {1,q} only).
- Single-modulus Parseval mean (any sequence):
  `Σ_{χ≠1}‖Σ_{n≤X}a_nχ(n)‖²≤(X+q)Σ|a_n|²`;
  unconditional ψ mean `≤(X+q)·12XlogX`, cleaned `≤24X²logX`
  (exactly ≈φ(q) weaker than hyp165Log — kernel −1 cancellation discarded).
- TypeI₁ mean `≤(X+q)X(u logX)²`; bilinear/dyadic/Vaughan-core
  TypeII means `≤|S|(N₂+q)(Σ|α|²)(Σ|β|²)` etc.; coprime
  reduction `(m,q)=(n,q)=1` (single-prime, not Phase 149 all-d≤Q).
- Vaughan assembly `sum_erase_psiChi_norm_sq_le_three165`:
  erase-sum ≤3(I₁+I₂+II means) — I₂/II pinpointed missing.
- Corrected hyps `UniformPsiMeanHyp165Log` (log¹) and LogSq
  defined; conditional BT under Log:
  `π ≤ √X + 24X/(φlogX) + 2√C·X√(log(X+2))/(φlogX) ≤ C'X/(φ√logX)`.
- Unconditional corollary `piAP_le_prime_sq_le165`: constant 10
  (vs Phase 164's 28), √φ loss remains — not BT.

Blocker: saving-strength TypeI₂/TypeII (BV/BDH strength) absent
from Mathlib/Phases 131–164; proved components lose exactly
φ(q) against hyp165Log by discarding off-diagonal cancellation.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9194 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20731** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase165_verify_suite.py`: **exit 0**, `PASS` (25 checks).

## Recommendation

Commit Phase 165. Next: Phase 166 Bombieri–Vinogradov assembly
(averaged over q≤Q — the strength Phase 148/149 actually provides)
+ downstream AveragedChebotarev check (Phase 134 def).
