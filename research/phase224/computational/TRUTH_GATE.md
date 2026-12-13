# Phase224TruthGate — numerical truth gate for `OffDiagChiSqHyp222` and `EqualValuePairHyp222`

**Status: COMPUTATIONAL EVIDENCE ONLY. No proof claim.** No Lean file was
edited. All class counts below are exact integers; `chi2_l`, `offChiSq_l` and
`harm_l` are exact `fractions.Fraction` values (stored as strings in the JSON).
Floats are used only for the displayed target scales `X·√X/(log X)^6`,
`X²/(log X)^(A+1)` and ratios against them.

Files (this directory):

- `truth_gate.py` — the census (stdlib only).
  Run: `uv run python research/phase224/computational/truth_gate.py`
- `truth_gate.json` — per-level counts `N_v`, exact fractions, truncated and
  full-level-range sums, literal medium-range data, growth normalisations.
- `TRUTH_GATE.md` — this report.

## 0. What is measured, exactly

Definitions from `Phase221DyadicCS.lean` (`chiSq221`, `residueCount221`),
`Phase221MediumL.lean` (`equalPairs221`, `offDiagPairs221`, `mediumRange221`),
`Phase222ChiSq.lean` (`diagChiSq222`, `offDiagChiSq222`, `OffDiagChiSqHyp222`)
and `Phase222Shortcut.lean` (`harm222`, `diagContrib222`, `offDiagSum222`,
`EqualValuePairHyp222`), at one level `l` (prime) and one residue value `a`:

```
AP(X,l,a) = {p <= X prime : 2l | p-1, p ∤ a}
N_v       = #{p in AP : z_p = v},  v in mu_{2l}        (2l classes)
chi2_l    = sum_v (N_v - N/(2l))^2  =  EP_l - N^2/(2l),
            EP_l = sum_v N_v^2 = #{(p,p') ordered : z_p = z_p'}
offEq_l   = EP_l - N = #{p != p' : z_p = z_{p'}}
harm_l    = N(N-1)/(2l)
diag_l    = N(2l-1)/(2l)
off_l     = chi2_l - diag_l = offEq_l - harm_l          (offDiagChiSq222)
eqW_l     = 2l * offEq_l       (summand shape of EqualValuePairHyp222)
```

Named hypotheses (both are conjunctions over the two families `a = 4` on
`E4' l k` and `a = k` on `Ek' l k`; `C` is existential):

```
OffDiagChiSqHyp222 k :  |sum_{l in levelRange169 X} off_l^{(a)}|
                            <= C * X*sqrt(X) / (log X)^6     for a = 4 and a = k
EqualValuePairHyp222 A k : sum_{l in mediumRange221 X} (eqW_l^{(4)} + eqW_l^{(k)})
                            <= C * X^2 / (log X)^(A+1)        (used downstream at A >= 4)
```

Conventions of this census:

- **Residue character:** canonical least primitive root `g0(p)`, exactly as in
  `KUM_C_computational.md` §0. `t_p = dlog_{g0(p)}(a) mod 2l` is computed by
  the quotient method (M2): `eta = g0^((p-1)/(2l)) mod p`, find `t < 2l` with
  `eta^t = a^((p-1)/(2l)) mod p`. Every value is cross-checked in-script
  against a full brute-force discrete-log table (assert; 0 failures).
  The identities `chi2 = EP - N^2/(2l)` and `off = offEq - harm` are also
  asserted for every level.
- **`a` values:** `a = 4` (the first conjunct of both hypotheses) and `a = 6`
  (representative of the `a = k` conjunct, `k = 6` as throughout KUM_C).
- **Exception sets:** taken to be `AP = {2l | p-1, p ∤ a}`. This is exact for
  `a in {4,6}`, `l >= 3`: by Phase 97/128 (KUM_C §0) `E4' l k` prime divisors
  lie in `{2,l}` and `Ek' l k` in `{2,l} ∪ pf(k) = {2,3,l}`; none of these
  primes is `1 mod 2l`, so removing `E4'`/`Ek'` removes no AP prime here.
- **Primary census** (as tasked): `X in {100, 300, 1000}`,
  `l in {3,5,7,11,13,17}` (all satisfy `l <= √X·log X` at these `X`:
  `√100·log100 ≈ 46.1`). **Supplementary:** the literal full `levelRange169`
  off-sums (all prime `l <= √X·log X`) and the literal `mediumRange221`
  (see §3 — it is empty at these `X`).
- Because `C` is existential, a large ratio at `X <= 1000` alone disproves
  nothing. The evidence is (i) the *growth* of the ratios, and (ii) the
  structural lower bounds in §2/§3, which are labelling-independent.

## 1. OffDiagChiSqHyp222 — truncated census

Scale `S_off(X) = X·√X/(log X)^6` is `0.105`, `0.151`, `0.291` at
`X = 100, 300, 1000` — extremely small at feasible `X`.

| X | scale `X√X/log⁶X` | `a=4`: `Σ off_l` | ratio | `a=4`: `Σ chi2_l` | chi2 ratio | `a=6`: `Σ off_l` | ratio | `a=6`: `Σ chi2_l` | chi2 ratio |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 100 | 0.10484 | 38.888 | **370.9** | 60.13 | 573.5 | −5.112 | 48.8 | 16.13 | 153.8 |
| 300 | 0.15091 | 256.67 | **1700.9** | 312.4 | 2070 | 2.674 | 17.7 | 58.44 | 387.3 |
| 1000 | 0.29106 | 2277.7 | **7825** | 2444.8 | 8400 | 11.66 | 40.0 | 178.8 | 614.2 |

Supplementary literal full-`levelRange169` sums (all prime `l <= √X·log X`,
46/… levels) are essentially identical, because the sums are dominated by
`l = 3,5`: `|Σ off|/scale` for `a=4` is `370.9, 1699.3, 7903.6`; for `a=6`
`48.8, 16.1, 56.3` (JSON: `supplementary_full_levelRange`).

### Growth trend

- **`a = 4`: ratio grows like `√X·(log X)^4`, i.e. unbounded.**
  Normalised coefficient `ratio / (√X·(log X)^4) = 0.0825, 0.0928, 0.1087`
  at `X = 100, 300, 1000` — slowly *rising*, not decaying. Successive ratio
  growth factors `4.59, 4.60` vs the structural prediction
  `√X(log X)^4` factors `4.08, 3.93` (the excess is the least-root bias
  coefficient settling in; see §2). Log–log slopes of the ratio: `1.39, 1.27`
  (predicted `1/2 + 4/log X ≈ 1.3` at these `X`).
- **`a = 6`: signed off-ratio fluctuates (`48.8 → 17.7 → 40.0`)** — the signed
  sum benefits from cancellation (`E[off_l] = 0` under a uniform-class model),
  so three points cannot establish a trend for `|Σ off|` itself. The
  cancellation-free `chi2` ratio grows `154 → 387 → 614`; normalised by the
  unbiased-model prediction `(log X)^5/√X` (since then
  `Σ chi2_l ≈ Σ N_l ≈ c·X/log X` over the fixed truncated set) the coefficient
  is `0.74, 1.11, 1.23` — not decaying either. Note `(log X)^5/√X` itself only
  peaks at `log X = 10` (`X ≈ 2.2×10⁴`) and decays afterwards, so an unbiased
  world would eventually (very eventually, `X ≳ 10^15` at coefficient ~1.2)
  satisfy the bound on this truncated set; the least-root world of KUM_C
  (bias `Θ(N²)` in `chi2` by `X = 10⁶` for `a = 6, l = 3`) would not.
  At `X <= 1000` the two scenarios are indistinguishable for `a = 6`:
  **ratio ≫ 1 at every tested X, no decay visible.**

## 2. Structural obstruction for `a = 4` (labelling-independent)

This is the decisive point, and it is a short human-readable argument
(not formalised in this task; the computation is evidence confirming it).

For `a = 4` every admissible character value satisfies `z_p^l = 1`
(`powResidueVal169_spec`), i.e. only `l` of the `2l` classes in `mu_{2l}` are
populated, the other `l` classes are empty. For *any* such labelling,
by Jensen/QM–AM on the populated classes,

```
chi2_l(4) = sum_{populated} (N_v - N/2l)^2 + l*(N/2l)^2
          >= (1/l)*(N - l*N/(2l))^2 + N^2/(4l) = N^2/(4l) + N^2/(4l) = N^2/(2l).
```

Equality iff equidistributed on the support. (Equivalently: `chi2_l` is
`(2l)^{-1} sum_{j != 0} ||S_j||^2`, which for `a = 4` includes the principal
term `j = l` with `S_l = N`, contributing exactly `N^2/(2l)`.) At `l = 3`:

```
chi2_3(4) >= N_3^2 / 6,   N_3 >= (49/100) * X / log X   eventually
```

where the AP lower bound is the proved in-tree
`apFinset169_three_card_lower170` (`Phase170NotAvgCheb.lean:350`, tier C(i),
`k != 0`). Hence `Σ_l chi2_l(4) >= c·X²/(log X)^2` with
`c = (49/100)^2/6 ≈ 0.040`, exceeding the `DyadicChiSqHyp221` scale
`X^{3/2}/(log X)^6` by a factor `≈ 0.04·√X·(log X)^4 → ∞`. Since Phase 222
proves `DyadicChiSqHyp221 ⟺ OffDiagChiSqHyp222` modulo the proved diagonal
(`Σ diag_l <= 4X log X`, negligible here), **both hypotheses' `a = 4`
conjuncts are false as stated, for every admissible labelling** — the flaw is
that `chiSq221` for `a = 4` charges the excluded principal exponent `j = l`
against the `mu_{2l}` mean `N/(2l)` instead of the `mu_l` mean `N/l`.
A repaired statistic (exclude `j = l` for `a = 4`, i.e. equidistribution
inside `mu_l`) has structural floor `0` and is *not* tested here.

Numerics at `l = 3, a = 4` (least-root): `chi2_3 / (N_3²/6) = 1.83, 1.65, 1.62`
at `X = 100, 300, 1000` — above the floor by the known least-root bias
(classes `[2,0,7,0,2,0]`, `[9,0,16,0,3,0]`, `[24,0,46,0,10,0]` at the three `X`),
but the floor alone already forces the growth in §1.

## 3. EqualValuePairHyp222

### 3.1 Literal statement at tested `X`: vacuous

`mediumRange221 X` requires `(log X)^{1/4} <= l <= (log X)^{1/2}` with
`l >= 3` prime. At `X = 100, 300, 1000` the medium window is
`[1.47, 2.15]`, `[1.55, 2.39]`, `[1.62, 2.63]` — **empty**, so the literal LHS
is `0` and the hypothesis is vacuously true at these `X`. The first prime to
enter the medium range is `l = 3`, at `log X >= 81`, i.e. `X >= e^81 ≈ 10^35`.
There is therefore *no* feasible-`X` evidence for or against the literal
statement; the informative census is the truncated weighted sum below
(the same fixed-`l` set as §1), compared with the hypothesis scale
`X²/(log X)^{A+1}`.

### 3.2 Truncated equal-value sums (both `a` together)

| X | `Σ_l 2l·offEq_l` (`a=4`) | (`a=6`) | both | ratio `A=0` | `A=1` | `A=2` | `A=3` | `A=4` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 100 | 424 | 128 | 552 | 0.254 | 1.171 | 5.39 | 24.8 | 114.3 |
| 300 | 2964 | 1096 | 4060 | 0.257 | 1.468 | 8.37 | 47.8 | 272.3 |
| 1000 | 27004 | 9344 | 36348 | 0.251 | 1.734 | 11.98 | 82.8 | 571.7 |

Ratio `A=0` is flat at `≈ 0.25`; ratio `A=4` grows `114 → 272 → 572`
(normalised by `(log X)^3`: `1.17, 1.47, 1.73`, rising). This is exactly the
structural prediction: by Cauchy–Schwarz on the class counts,
`EP_l >= N_l²/(2l)` (resp. `>= N_l²/l` for `a = 4`, support in `mu_l`), so
`eqW_l = 2l·offEq_l >= N_l² - 2l·N_l` (resp. `>= 2N_l² - 2l·N_l`) for *every*
labelling. Summed over the fixed truncated set,
`Σ eqW_l = Θ(X²/(log X)^2)`, hence ratio-to-scale `~ (log X)^{A-1}`:
bounded only for `A = 0`, growing like `log X` for `A = 1` (observed
coefficient rising slowly), and like `(log X)^3` for the downstream-needed
`A = 4`. **For `A >= 2` (in particular `A = 4`) the truncated version is
false-looking with an unbounded ratio; this is labelling-independent.**

For the *literal* medium range at astronomically large `X`, the same
Cauchy–Schwarz floor gives `Σ_med eqW_l ≳ Σ_med N_l² ≈
X²/(log X)^2 · Σ_{l >= (log X)^{1/4}} l^{-2} ≈ X²/(log X)^{2.25}/loglog X`
(modulo uniform AP lower bounds at `l ~ (log X)^{1/4}..(log X)^{1/2}` —
Siegel–Walfisz territory, standard but not in-tree). Against the `A = 4`
scale `X²/(log X)^5` that ratio is `~(log X)^{2.75} → ∞` as well. So the
structural verdict for `A = 4` does not depend on the truncation; only the
`A <= 1` cases are sensitive to which range is summed.

## 4. Verdict

| Named input | Family | Verdict at feasible `X` | Trend / reason |
|---|---|---|---|
| `OffDiagChiSqHyp222` | `a = 4` | **FALSE (structural)** | `\|Σoff\|/scale = 371 → 1701 → 7825`, coefficient of `√X(log X)^4` rising `0.083 → 0.109`; floor `chi2_l(4) >= N_l²/(2l)` from `z^l = 1` support, with proved `N_3 ≳ X/log X` (§2). Labelling-independent. |
| `OffDiagChiSqHyp222` | `a = k` (`k=6` tested) | **Implausible at feasible X; undecidable from `X<=1000` alone** | `\|Σoff\|/scale = 49, 18, 40` (signed cancellation, noisy); `chi2/scale = 154 → 387 → 614` with non-decaying normalised coefficient `0.74, 1.11, 1.23`. Unbiased model: eventually `→0` only at `X ≳ 10^15`. Least-root model (KUM_C to `10^6`): `Θ(N²)` bias ⇒ false. |
| `EqualValuePairHyp222 A=4` | both | **FALSE-looking (structural)** | Literal LHS `= 0` (medium range empty until `X>=e^81`) — vacuous, no evidence. Truncated: ratio `114 → 272 → 572 ~ (log X)^3`; Cauchy floor `eqW_l ≳ N_l²` per level forces `Θ(X²/log²X)` vs scale `X²/log⁵X`. |
| `EqualValuePairHyp222 A=0` | both | Plausible (truncated) | Ratio flat `≈0.25`; literal medium version plausibly `→0`. But `A=0` does not feed the downstream theorem, which needs `A>=4`. |
| `EqualValuePairHyp222 A=1` | both | Borderline | Truncated ratio `1.17 → 1.47 → 1.73` (slowly rising, `~log X` prediction is for the *coefficient*; observed is consistent with a rising constant); literal-medium version plausibly `→0`. Range-sensitive. |

**Bottom line.** Of the two named Phase-222 inputs, neither looks plausible
in the form downstream needs (`A >= 4` for the equal-value hypothesis; the
`a = 4` conjunct of the off-diagonal hypothesis): both fail with ratios
growing like positive powers of `log X` (times `√X` for `OffDiagChiSqHyp222`,
`a = 4`), and the `a = 4` off-diagonal failure is forced by the
`mu_l`-support of the `a = 4` character values against the `mu_{2l}`-mean
`chiSq221` statistic — i.e. by including the principal exponent `j = l`.
The `a = k` off-diagonal conjunct is the only genuinely open cell: at
`X <= 1000` its ratio is ≫ 1 under every reading, and whether it is
eventually true depends on the labelling (least-root bias vs generic),
exactly the KUM_C Idea 1/5 phenomenon. **Evidence only — formalising the
`a = 4` structural disproof (§2) and repairing `chiSq221` for `a = 4`
(exclude `j = l`) are follow-up Lean tasks, not done here.**

## Appendix A. Per-level data (truncated set; exact values in JSON)

`chi2`, `off` rounded to 3 dp for display; `offEq`, `eqW = 2l·offEq` exact
integers; counts `N_v` in JSON (`per_level[].counts_Nv`).

### a = 4

| X | l | N | chi2 | off | offEq | harm | eqW |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 100 | 3 | 11 | 36.833 | 27.667 | 46 | 18.333 | 276 |
| 100 | 5 | 5 | 14.500 | 10.000 | 12 | 2.000 | 120 |
| 100 | 7 | 3 | 4.357 | 1.571 | 2 | 0.429 | 28 |
| 100 | 11 | 3 | 2.591 | −0.273 | 0 | 0.273 | 0 |
| 100 | 13 | 2 | 1.846 | −0.077 | 0 | 0.077 | 0 |
| 100 | 17 | 0 | 0.000 | 0.000 | 0 | 0.000 | 0 |
| 300 | 3 | 28 | 215.333 | 192.000 | 318 | 126.000 | 1908 |
| 300 | 5 | 15 | 66.500 | 53.000 | 74 | 21.000 | 740 |
| 300 | 7 | 9 | 17.214 | 8.857 | 14 | 5.143 | 196 |
| 300 | 11 | 4 | 3.273 | −0.545 | 0 | 0.545 | 0 |
| 300 | 13 | 4 | 5.385 | 1.538 | 2 | 0.462 | 52 |
| 300 | 17 | 3 | 4.735 | 1.824 | 2 | 0.176 | 68 |
| 1000 | 3 | 80 | 1725.333 | 1658.667 | 2712 | 1053.333 | 16272 |
| 1000 | 5 | 40 | 424.000 | 388.000 | 544 | 156.000 | 5440 |
| 1000 | 7 | 28 | 180.000 | 154.000 | 208 | 54.000 | 2912 |
| 1000 | 11 | 17 | 53.864 | 37.636 | 50 | 12.364 | 1100 |
| 1000 | 13 | 13 | 50.500 | 38.000 | 44 | 6.000 | 1144 |
| 1000 | 17 | 10 | 11.059 | 1.353 | 4 | 2.647 | 136 |

### a = 6

| X | l | N | chi2 | off | offEq | harm | eqW |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 100 | 3 | 11 | 4.833 | −4.333 | 14 | 18.333 | 84 |
| 100 | 5 | 5 | 2.500 | −2.000 | 0 | 2.000 | 0 |
| 100 | 7 | 3 | 2.357 | −0.429 | 0 | 0.429 | 0 |
| 100 | 11 | 3 | 4.591 | 1.727 | 2 | 0.273 | 44 |
| 100 | 13 | 2 | 1.846 | −0.077 | 0 | 0.077 | 0 |
| 100 | 17 | 0 | 0.000 | 0.000 | 0 | 0.000 | 0 |
| 300 | 3 | 28 | 25.333 | 2.000 | 128 | 126.000 | 768 |
| 300 | 5 | 15 | 12.500 | −1.000 | 20 | 21.000 | 200 |
| 300 | 7 | 9 | 9.214 | 0.857 | 6 | 5.143 | 84 |
| 300 | 11 | 4 | 5.273 | 1.455 | 2 | 0.545 | 44 |
| 300 | 13 | 4 | 3.385 | −0.462 | 0 | 0.462 | 0 |
| 300 | 17 | 3 | 2.735 | −0.176 | 0 | 0.176 | 0 |
| 1000 | 3 | 80 | 61.333 | −5.333 | 1048 | 1053.333 | 6288 |
| 1000 | 5 | 40 | 60.000 | 24.000 | 180 | 156.000 | 1800 |
| 1000 | 7 | 28 | 12.000 | −14.000 | 40 | 54.000 | 560 |
| 1000 | 11 | 17 | 19.864 | 3.636 | 16 | 12.364 | 352 |
| 1000 | 13 | 13 | 14.500 | 2.000 | 8 | 6.000 | 208 |
| 1000 | 17 | 10 | 11.059 | 1.353 | 4 | 2.647 | 136 |

Cross-checks against KUM_C: at `(X,l,a) = (1000,3,4)` counts are
`[24,0,46,0,10,0]` and at `(1000,3,6)` the `chi2` decomposition matches
KUM_C T4's `[13,16,7,14,17,13]` class counts (mean `80/6`; deviations give
`chi2 = 61.33`); AP counts `N_3 = 80` at `X=1000` agree.

## Appendix B. Caveats

- Least-primitive-root labelling only (per task). The `a = 4` structural
  floor (§2) and the equal-value Cauchy floor (§3.2) hold for *every*
  admissible labelling; the `a = 6` off-diagonal cell is labelling-sensitive
  (KUM_C Ideas 1/5) and is reported as undecidable at these `X` for that
  reason.
- Truncated `l`-set vs literal ranges: for `OffDiagChiSqHyp222` the literal
  full-range sums were also computed (JSON supplementary; §1) and agree with
  the truncated trend (dominated by `l=3,5`). For `EqualValuePairHyp222`
  the literal range is empty at all tested `X` (§3.1); truncated ratios are
  the informative analogue, and the literal extrapolation is labelled with
  its extra AP-lower-bound input.
- `a = 6` stands in for the general `a = k` conjunct at the single value
  `k = 6`; other `k` (e.g. `k = 10`) are expected to behave alike by KUM_C
  T2, but were not computed here.
- Exception-set identification `AP = {2l | p-1, p ∤ a}` rests on the
  Phase 97/128 inclusions quoted in KUM_C §0; if that inclusion failed for
  some large `l` in the supplementary full-range sums, those sums (not the
  primary truncated census, where the relevant primes are `<= 1000` and the
  inclusion is directly checkable from the discriminator values) would move
  by `O(1)` primes per level — immaterial to every verdict above, all of
  which are driven by `l = 3` (and `l = 5`).
