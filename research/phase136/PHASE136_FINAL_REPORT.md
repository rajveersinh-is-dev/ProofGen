# Phase 136 — Type-II Dyadic Estimates (partial; BV regime blocked)

**Outcome: subrange bound proved; central BV regime open. No
unconditional infinitude proved.**

New file `Phase136TypeII.lean` (9 theorems):
- `bilinCharSum_eq_mul`: dyadic-box factorization S(χ)=A(χ)B(χ).
- `norm_charSum_sq_le`: sup-side Cauchy–Schwarz.
- `typeII_box_mean_le`: general boxes, ≤8·|S|·(N₂+Q²)·(Σ|α|²)(Σ|β|²)
  via `largeSieve_prim_sharp`.
- `typeII_dyadic_mean_le` (+symm, min): ≤8·M·(2N+Q²)·…;
  `typeII_dyadic_mean_le_of_sq_le`: Q²≤N ⇒ ≤24·MN·(Σ|α|²)(Σ|β|²)
  — matches target shape up to constant **only in subrange**.
- `typeII_dyadic_vaughanCore_mean_le`: ζ-free bilinear core with
  Vaughan coefficients (no ζ-convolution, no mn≤X assembly,
  no π(X;q,a) improvement claimed).

Blocker (precise): at M=N=√X, Q²=X, unit coefficients, core bound
~X^{5/2}log²X vs trivial Phase-135 scale X²logX — worse by
√X/logX. Sup bound loses exactly M against sieve Q² term;
BV-strength needs joint mean-value/fourth-moment treatment.

Walls unchanged: AveragedChebotarev, AbcPow10, SignedEquid.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9046 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **19780** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase136_verify_suite.py`: **exit 0**, `PASS` (15 checks).

## Recommendation

Commit Phase 136. Next: Phase 137 HrAll general classification.
