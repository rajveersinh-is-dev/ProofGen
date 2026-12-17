# Phase 161 — Assembly with Hyp160 (tier B)

**Outcome: Mertens rate under PerronHyp157 + SmallIm hyp.
Only Perron (+ small-Im σ<1 piece) remain named.**

New file `Phase161MertensRate3.lean` (10 theorems):
- `SmallImInvBoundHyp160 Cd2 K0`: ζ≠0 ∧ ‖invZeta‖≤K0 on
  `[1−width159,2]×{|Im|<2}` (nonvanishing conjunct added —
  bound alone vacuous at zeros).
- `KT161 K K0 T = max K0 (K(T+2)^{15/32}(4+log(T+2))⁴)`;
  `KT161_le`: at `T=L^{4/3}`, `KT161≲L^{3/4}` (exponent 407/600≤3/4).
- Partial discharge `exists_smallImInvBound_of_one_le_re`:
  ∃K0>0 on `1≤Re≤2,|Im|<2` via G-compactness on `[1,2]×[-2,2]`
  (G≠0: Mathlib Re≥1 nonvanishing + G(1)=1; ‖invZeta‖≤4/c).
- Assembly `mertensReal_abs_le_contourErr161` (split at |Im|=2,
  hyp160 branch monotone) + balance
  `exists_contourErr161_le_div_log_rpow` (vertical squeeze
  power 90; horizontals ≲(logN)^{−1/4}).
- **Headline** `exists_mertensReal_abs_le_div_log_rpow_v2`:
  under hyp160(Cd2,K,4 explicit via proved_four) +
  SmallImInvBoundHyp160 + PerronHyp157 Cp:
  `∃C N0 ∀N≥N0, |M(N)|≤C·N/(logN)^{1/3}`; corollary
  `_of_perron` inserts Phase 160 witnesses.

Blocker (documented): sub-piece `σ∈[1−width159,1)`, `|t|<2` —
no Mathlib/Phase 151–160 nonvanishing there, and compactness
constants c₁ (min‖G‖, Re≥1) vs CG (sup‖G'‖) unrelated, so
`‖G(σ+it)‖≥c₁−CG·width` cannot close as stated. Phase 162:
transfer along σ0=1−δ(T) for T≥T0 (δ(T)→0 makes CG·δ(T)<c₁/2).

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9186 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20628** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase161_verify_suite.py`: **exit 0**, `PASS` (16 checks).

## Recommendation

Commit Phase 161. Next: Phase 162 small-Im transfer for T≥T0 ⟹
rate under `PerronHyp157` only.
