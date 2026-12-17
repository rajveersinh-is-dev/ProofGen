# Phase 164 — Uniform BT Gate (tier B+C)

**Outcome: conditional prime-modulus BT + unconditional
subranges; full uniform BT blocked (pinpointed).**

New file `Phase164UniformBT.lean` (7 theorems):
- Named hyp `UniformPsiMeanHyp164 C`: ∀X q prime, 2≤X, q²≤X ⟹
  `Σ_{χ≠1}‖psiChi X χ‖² ≤ C·X²/φ(q)`.
- Assembly `psiAP_le_of_erase_normSq_le164` (Phase 135 average
  input replaced by single-modulus mean B).
- **Tier B headline** `uniformBT_prime_of_uniformPsiMeanHyp164Ex`:
  under `∃C≥0 UniformPsiMeanHyp164 C`, ∃C'=2(12+√C)+1, prime q,
  q²≤X, (a,q)=1, φ(q)logX≤√X ⟹
  `piAP X q a ≤ C'·X/(φ(q)·log X)`.
- **Tier C-i unconditional** `piAP_le_prime_of_sq_le164`:
  `π ≤ √X + 24X/(φlogX) + 28X/(√φ·√logX)` (√φ√log loss exact).
- **Tier C-ii unconditional** `piAP_le_uniformBT_of_totient_le164`:
  φ(q)≤K + range ⟹ `π≤(24K+1)X/(φlogX)`.
- Quantified X₀: `exists_mertens_X0_exp_bound163`:
  `X0(ε)≤N0+exp((C/ε)³)+exp1+2` from Phase 163 rate.

Blockers (documented): no saving Type-I₂/full Type-II Vaughan
pieces (Phase 136 ζ-free; 148/149 single dyadic boxes, coprime
support fails for Vaughan coefficients); averaged-over-q mean
bounds lose √φ√log on single-modulus extraction (even BV-strength
input gives per-modulus error ≫X/φ(q)); BT needs single-modulus
hyp above or sieve majorant (absent); composite modulus absent
(prime-only assembly). Not claimed: UniformSplit discharge,
AveragedChebotarev, SecondMoment, AbcPow10.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9192 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20712** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase164_verify_suite.py`: **exit 0**, `PASS` (13 checks).

## Recommendation

Commit Phase 164. Next: Phase 165 discharge
`UniformPsiMeanHyp164` for prime q (single-modulus Vaughan +
Type-II prime kernel + Pólya–Vinogradov-type inputs), honest tiers.
