# Phase 160 — Strip Lower Bound (tier A, polynomial)

**Outcome: unconditional polynomial `1/ζ` strip bound proved
(|Im|≥2). Polylog form remains open.**

New file `Phase160StripLower.lean` (11 theorems):
- `width159≤1/4` (in fact ≤1/1536) for Cd2≥1, |t|≥2.
- 3-4-1 lower bound (`ε=1`, σ₁=1+w): for `1+w≤σ≤2`,
  `w³/(48·log(|t|+2)) ≤ ‖ζ(σ+it)‖⁴` (Phase 151 log bound at
  σ+2it; fourth-power rational majorants, no fractional roots).
- Derivative transfer (Phase 158, radius form) extends to
  `σ∈[1−w,2]`: `w³/(196608·log(|t|+2)) ≤ ‖ζ(σ+it)‖⁴`
  (exact ratio `(2wD)⁴=w³/(96ℓ)` = half the 3-4-1 bound).
- **Headline** `exists_riemannZeta_pow_four_ge_strip160` and
  discharge `zetaInvBoundHyp160_proved`:
  `∃Cd2 K A', ZetaInvBoundHyp160` with exponent **15/32**,
  **A'=4**, **K=96000·Cd2³**, Cd2 = Phase 158 derivative witness:
  `‖invZeta s‖ ≤ K(|s.im|+2)^{15/32}(4+log(|s.im|+2))⁴` on
  `[1−width159,2]`, `2≤|s.im|`.

Borel–Carathéodory route documented as blocked in header
(disc radius `≲1+δ₂` ⇒ `(R−‖z‖)⁻¹` blowup; no polylog bound).
Scope caveat: `|Im|<2` compact piece of the Phase 159
hypothesis is excluded (Phase 161 target).

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9184 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20618** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase160_verify_suite.py`: **exit 0**, `PASS` (17 checks).

## Recommendation

Commit Phase 160. Next: Phase 161 — adapt Phase 159 assembly to
`ZetaInvBoundHyp160` (polynomial K_T; balance still closes since
T=(logN)^{4/3} makes K_T polylog-in-N) + small-|Im| piece
(named `SmallImInvBoundHyp` if compactness discharge resists),
leaving only `PerronHyp157` (+ possibly small-Im) named.
