# LEADS_STRUCTURAL.md — unused combinations of past positive findings

Status: read-only survey (branch `erdos-479-phase9`, baseline Phase 181).
No Lean file was edited; nothing was committed. Every Lean name below was
read in the source, never guessed. Line numbers refer to this checkout.

Scope: the positive/structural findings of Phases 11–181, re-examined for
combinations that were never made. Each lead states what is new, the exact
supporting declarations, an effort estimate, the exact Mathlib pieces
needed (verified in the vendored tree), and whether it deserves a phase.

Legend for the verdict: **PHASE** = worth a phase; **SMALL** = worth
folding into another phase; **NOTE** = document only, do not spend a phase.

Ranking is by (value × feasibility), so a handful of no-go entries are
ranked below all positive leads: their value is that they stop a phase
from being spent.

---

## L01. Port the parametric family capstones to the corrected terminal master

**Claim.** For `k = 2·3^(2^j)` and `k = 2^s·3` (`s ≥ 1`), `(A k).Infinite`
follows from `APDevSmallHyp172 k`, `KummerCharRemainder172 k`,
`SignedEquidHypFour k` and `AbcPow10` (all open) with the finite side
discharged. This replaces the Phase 141 package, whose `SecondMomentHypFour`
component is *false in the good regime* (`not_secondMomentHypFour_of_eventually_forall_good167`)
and whose `AveragedChebotarevHypFour` main term is incompatible with the
exact character expansion (`not_corrected_and_original169`).

**Support.**
- Old-family capstones: `A_two_mul_three_pow_infinite_terminal_of_hrAll`
  (`ProofGen/Erdos479/Phase146TerminalFam.lean:47`),
  `A_two_mul_three_pow_pow_two_infinite_terminal`
  (`Phase146TerminalFam.lean:71`),
  `A_two_pow_mul_three_infinite_terminal`
  (`Phase147DeltaParam2.lean:1017`),
  `A_hundredsixtytwo_infinite_of_averagedChebotarev_abcPow10_signed`
  (`Phase140Delta162.lean:553`).
- Old package: `A_infinite_of_terminal` (`Phase141AssemblyV2.lean:77`).
- Why the old package is not the live one:
  `not_secondMomentHypFour_of_eventually_forall_good167`
  (`Phase167SecondMoment.lean:653`) and
  `not_corrected_and_original169` (`Phase169AvgCheb.lean:1273`).
- New master:
  `A_infinite_of_APDevSmall_Kummer_SignedEquid_abc172`
  (`Phase172RemainderSplit.lean:679`), or
  `A_infinite_of_KMNCharRemainder_SignedEquid_abc171`
  (`Phase171CorrectedMaster.lean:156`).
- Finite side already proved uniformly:
  `deltaBasePosFour145` (`Phase145DeltaParam.lean:801`),
  `hrAll145_two_mul_three_pow_pow_two`
  (`Phase145DeltaParam.lean:847`),
  `deltaBasePosFour147` (`Phase147DeltaParam2.lean:914`),
  `hrAll147_two_pow_mul_three` (`Phase147DeltaParam2.lean:960`),
  `even_two_pow_mul_three147` (`Phase147DeltaParam2.lean:978`).

**Effort:** S. Pure plumbing: instantiate the corrected master with the
already-uniform Delta and HrAll lemmas; `Even k` witnesses are
`3^(2^j)` for `2·3^(2^j)` and `2^(s-1)·3` for `2^s·3`.

**Mathlib pieces:** none new (uses only the existing master).

**Verdict: PHASE (small)**. Highest value per cost in the whole list: it
keeps two infinite families + `k = 162` attached to the package that is
actually alive. A subagent can finish this in one sitting.

---

## L02. The exact `HrAll ↔ valGcd is a power of two` classification

**Claim.** `HrAll k ↔ ∃ e, valGcd k = 2^e`. This is the missing iff that
closes the classification: the tree has each direction separately but
never combines them.

**Support.**
- `valGcd` (`Phase137HrAllClass.lean:70`).
- Positive form `hrAll_iff_forall_not_dvd_valGcd`
  (`Phase137HrAllClass.lean:196`).
- Failure form `not_hrAll_iff_exists_dvd_valGcd`
  (`Phase137HrAllClass.lean:167`).
- Sufficiency `hrAll_of_valGcd_eq_pow_two`
  (`Phase137HrAllClass.lean:229`).

**Effort:** S. Forward direction: from `HrAll`, `valGcd ≠ 0` (else `3 ∣ 0`
contradicts `hrAll_iff_forall_not_dvd_valGcd`), then apply
`Nat.eq_two_pow_or_exists_odd_prime_and_dvd`; the second disjunct gives an
odd prime divisor. Converse is `hrAll_of_valGcd_eq_pow_two`.

**Mathlib pieces:** `Nat.eq_two_pow_or_exists_odd_prime_and_dvd`
(`Mathlib/Data/Nat/Factors.lean:305`, exact form
`(∃ k, n = 2^k) ∨ ∃ p, Nat.Prime p ∧ p ∣ n ∧ Odd p`); plus
`Nat.dvd_prime` and `Nat.Prime.dvd_of_dvd_pow` already used in Phase 137.

**Verdict: PHASE (small)**. One lemma, immediately reusable by every
family statement. Bonus one-liner: `valGcd (2^s·3^e) = e` for `e ≥ 1`
(not in the tree), which makes every `2·3^e` / `2^s·3` HrAll hypothesis
an instance of the classification instead of a hand computation.

---

## L03. One generic base-positivity lemma for `DeltaBasePosFour`

**Claim.** For any prime set `P` containing `2` and every prime divisor of
`k`, positivity of the finite base sum at `P` implies `DeltaBasePosFour k`
(at cutoff `yB = max k.natAbs P`). The tree has this only for `P = {2,3}`,
and has it twice, verbatim.

**Support.**
- Duplicated special cases: `deltaBasePosFour145_of_base_pos`
  (`Phase145DeltaParam.lean:734`) and
  `deltaBasePosFour147_of_base_pos` (`Phase147DeltaParam2.lean:853`).
- General machinery already present:
  `primeSetUpTo_eq_union` (`Phase75Delta.lean:732`),
  `deltaSumOver_union_prod` (`Phase75Delta.lean:644`),
  `d2InvAtPrime_of_not_dvd` (`Phase75Delta.lean:1925`),
  `localFactor_spec` (`Phase75Delta.lean:537`),
  `DeltaBasePosFour` (`Phase75Delta.lean:1940`).

**Effort:** S. The two existing proofs are the same proof; generalize
`{2,3}` to an arbitrary finite prime set `P` with `∀ q ∈ P, q.Prime`,
`P ≤ yB`, and `∀ q prime, P < q → q ∤ k.natAbs`.

**Mathlib pieces:** none new.

**Verdict: PHASE (small)**. Pure de-duplication plus reuse; it makes
every new smooth family a one-line application.

---

## L04. Uniform `DeltaBasePosFour (2^s·3^e)` for all `s,e`

**Claim.** `DeltaBasePosFour (2^s·3^e)` for all `s,e ≥ 0` with
`2^s·3^e ≠ 1`, extending `deltaBasePosFour145` (s = 1, all e) and
`deltaBasePosFour147` (e = 1, all s) to the full two-parameter family.
Together with L02 this gives `HrAll (2^s·3^(2^j))` for every `s,j`, hence a
genuinely 2-parameter infinite family of `k` for the corrected master (L01).

**Support.**
- Proved endpoints: `deltaBasePosFour145` (`Phase145DeltaParam.lean:801`),
  `deltaBasePosFour147` (`Phase147DeltaParam2.lean:914`).
- Base-sum values proved there: `deltaSumOver145_even_two_three`
  (`Phase145DeltaParam.lean:671`) = 13/72,
  `deltaSumOver145_odd_two_three` (`:691`) = 35/144,
  `deltaSumOver147_even_two_three` (`Phase147DeltaParam2.lean:792`) = 5/18,
  `deltaSumOver147_odd_two_three` (`:812`) = 35/144.
- `k = 162` cross-check: `deltaSumOver_hundredsixtytwo_two_three`
  (`Phase140Delta162.lean:254`) = 13/72.

**Computed table (EVIDENCE, not proof).** Using the Python mirror
`delta_factorized` (`research/phase75/computational/delta_check.py:683`)
with `relevant_primes`, the base sum over `{2,3}` is:

| k | value |
|---|---|
| `s` odd, `e` even | 13/72 |
| `s` odd, `e` odd | 35/144 |
| `s` even, `e` odd | 5/18 |
| `s` even, `e` even, `s ≡ 0 (4), e ≡ 0 (4)` | 13/36 |
| `s` even, `e` even, `s ≡ 0 (4), e ≡ 2 (4)` | 35/72 |
| `s` even, `e` even, `s ≡ 2 (4), e ≡ 0 (4)` | 13/24 |
| `s` even, `e` even, `s ≡ 2 (4), e ≡ 2 (4)` | 5/12 |

The mirror reproduces all five proved Lean values above (the four
`s=1`/`e=1` endpoint values and `k=162`), which is a real cross-check, but
the table for `s,e ≥ 2` is evidence only. All entries are positive.

**Effort:** M. Seven cases; each is the same 16-term `arithC` table as
Phase 145/147, now indexed by `(s mod 4, e mod 4)`.

**Mathlib pieces:** none new; reuse `arithDenom_mul_left_prime`
(`Phase75Delta.lean:447`), `arithDenom_mul_right_prime` (`:462`),
`arithDenom_mul_both_prime` (`:477`), `arithC_one_one` (`:197`).

**Verdict: PHASE**. Strong value: it would make the family `2^s·3^(2^j)`
uniform in both parameters. Run a computational check first (S), then the
table proof (M).

---

## L05. `DeltaBasePosFour` for all `k` by a local insertion at primes dividing `k`

**Claim.** `DeltaBasePosFour k` holds for every `k ≠ 0` (or at least for
every `k` with `HrAll k`), which would remove `DeltaBasePosFour` from the
terminal hypothesis list entirely.

**Support.**
- What exists: `deltaSumOver_insert_prime` (`Phase75Delta.lean:572`)
  **requires** `D2InvAtPrime k r`; `D2InvAtPrime` (`Phase75Delta.lean:441`)
  is supplied only for `r ∤ k` (`d2InvAtPrime_of_not_dvd`,
  `Phase75Delta.lean:1925`). At `r ∣ k` the invariance genuinely fails,
  so the current proof stops exactly at the base over the primes of `k`.
- What a proof would need: an insertion formula
  `deltaSumOver k (insert r P) = localFactorAtK r k · deltaSumOver k P`
  for `r ∣ k`, proved by redoing the four-state sum of
  `deltaSumOver_insert_prime` with `arithC_mul_left_prime`
  (`Phase75Delta.lean:494`), `arithC_mul_right_prime` (`:506`),
  `arithC_mul_both_prime` (`:517`) at `r ∣ k` (the `hd2` hypotheses do not
  hold, so new `d2arith` casework is required).
- Downstream consumer: `sectorSplitHypFour_of_deltaBasePosFour`
  (`Phase75Delta.lean:1963`) and `A_infinite_of_APDevSmall_Kummer_SignedEquid_abc172`
  (`Phase172RemainderSplit.lean:679`).

**Computed evidence (EVIDENCE, not proof).** The same Python mirror gives
strictly positive base sums for: `2^s3^e5^f` with `0≤s,e,f≤3` (63 values,
minimum 1183/7200 at `k = 2`), all odd primes `p ≤ 53` with exponents
`1,2,3`, and mixed/negative values `±7, ±11, ±13, ±14, ±21, ±35, 49, 77,
121, ±143, ±210, 182`. No negative instance was found. The single-prime
base over `{2,p}` tends to ≈ 0.312 as `p → ∞` and is always positive.

**Effort:** L. The local formula at `r ∣ k` is the mathematical core; the
rest is assembly.

**Mathlib pieces:** none new (all arithmetic).

**Verdict: PHASE (speculative, high payoff)**. Evidence is strong but a
counterexample cannot be excluded; the first step is a broader computation
(cheap) and the second is the local formula. If the local factor is
positive in general, this is the biggest structural win available.

---

## L06. Improve the zero-free width exponent from `5/8` to `1/2`

**Claim.** The Phase 158/159 polynomial zero-free width `delta159` with
exponent `β = 1/2` (instead of `5/8`) for `ζ`, and hence an improved
unconditional Mertens rate. The Phase 158 file itself records that a
variable Cauchy radius `r_t ≍ 1/log|t|` gives derivative exponent
`θ → 1/8` rather than `5/32`.

**Support.**
- Current chain: `exists_norm_deriv_riemannZeta_le_interp01_v2`
  (`Phase158SharpWidth.lean:528`),
  `mvBoundHyp_of_deriv_bound_interp01_v2` (`Phase158SharpWidth.lean:649`),
  `exists_riemannZeta_ne_zero_interp01_v2` (`Phase158SharpWidth.lean:697`).
- Width bookkeeping: `D159` (`Phase159MertensRate2.lean:54`),
  `width159` (`Phase159MertensRate2.lean:59`), `delta159`
  (`Phase159MertensRate2.lean:64`), `delta159_le173`
  (`Phase173PsiRate.lean:927`), and the obstruction
  `psiContourErr173_lower173` (`Phase173PsiRate.lean:1005`).
- Mertens rate consumer:
  `exists_mertensReal_abs_le_div_log_rpow_v3_corrected163`
  (`Phase163Perron.lean:2652`),
  `exists_mertensReal_abs_le_div_log_rpow`
  (`Phase159MertensRate2.lean:1007`).

**Effort:** M. Replace the fixed radius `1/16` in the Cauchy estimate by
`r_t ≍ 1/log t` and redo the Gaussian sup with one extra log factor. The
interpolation bounds are already polynomial in `(4 + log)`.

**Mathlib pieces:** `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`
(verified in use at `Phase156Interp01.lean:706`); no new analytic input.

**Verdict: PHASE**. Worth it as a self-contained improvement of the
unconditional ZFR and Mertens ledger. Honest limit: this does **not** reach
`SharpWidth173` (`1 − c/log`), which is what `psiRate_of_sharp179` needs;
Phase 173's obstruction remains (it would only improve from
`c·X·(logX)^{2/5}` to a constant-times-`X` lower bound, still ≫ `X/log²`).
It also cannot feed the ψ-rate through the μ-transfer: Phase 173's
documented computation (`Phase173PsiRate.lean:51-63`) shows any Mertens
rate of the form `t/(log t)^r` is insufficient.

---

## L07. `SmallLogDerivHyp178` from the existing strip bounds + compact zero-freeness

**Claim.** `SmallLogDerivHyp178 Cpp Bs` follows from the already-proved ζ
strip bounds plus `ζ ≠ 0` on the compact box `[1/2,2] × [-2,2]`. Only the
compact zero-freeness is missing, and it is a numerical statement about the
first zero.

**Support.**
- Target: `SmallLogDerivHyp178` (`Phase178PsiRateSharp.lean:104`).
- Bounds available: `stripBoundHyp'_proved` (`Phase153MiddleStrip.lean:1609`),
  `exists_norm_deriv_riemannZeta_le_interp01_v2`
  (`Phase158SharpWidth.lean:528`),
  `exists_norm_riemannZeta_le_of_eta` (`Phase153MiddleStrip.lean:1168`),
  `exists_norm_riemannZeta_le_of_eta_mem` (`:1189`),
  `exists_norm_riemannZeta_le_of_mem_three_quarter` (`:1495`),
  `exists_norm_riemannZeta_le_of_mem_rectangle01`
  (`Phase156Interp01.lean:82`).
- Consumer: `psiRate_of_sharp179` (`Phase179PerronRect.lean:1007`).

**Effort:** M for the BC assembly, L for the numerics. The box
zero-freeness is not in Mathlib: the only zero-freeness available is
`riemannZeta_ne_zero_of_one_le_re`
(`Mathlib/NumberTheory/LSeries/Nonvanishing.lean:417`). `|Im| ≥ 2` is
covered by the proved ZFR only for `Re ≥ 3/4` (`delta159_le_quarter`,
`Phase159MertensRate2.lean:150`), not `1/2`.

**Mathlib pieces:** `riemannZeta_ne_zero_of_one_le_re`
(`Mathlib/NumberTheory/LSeries/Nonvanishing.lean:417`); no formalized
zero-free gap for `|Im| ≤ 2` exists.

**Verdict: PHASE only if the numeric box is accepted as a named input
first**; otherwise NOTE. Splitting `SmallLogDerivHyp178` into
`BoxZeroFree178` + a proved log-derivative bound is already valuable: it
isolates the *one* remaining numerical fact among the three sharp-package
inputs.

---

## L08. Quantitative central Type-II bound from the Phase 163 Mertens rate

**Claim.** Instantiate Phase 148's conditional central Type-II assembly with
the unconditional Phase 163 Mertens rate
`|M(n)| ≤ C·n/(log n)^{1/3}` instead of the ε-form, giving an explicit
`E(d) = C·(Q/d)/(log(Q/d))^{1/3}` kernel bound with no `X0(ε)` blow-up.

**Support.**
- `typeII_central_bound_of_mertens_input`
  (`Phase148CentralTypeII.lean:932`).
- Rate: `exists_mertensReal_abs_le_div_log_rpow_v3_corrected163`
  (`Phase163Perron.lean:2652`).
- Current ε-form: `typeII_central_bound_epsilon_merged`
  (`Phase149Mertens.lean:1050`), `mertensSum_norm_le_epsilon_fixed166`
  (`Phase166BV.lean:561`).
- Target that remains out of reach: `BVChi166`
  (`Phase166BV.lean:593`).

**Effort:** S–M. Pure specialization and summation.

**Mathlib pieces:** none new.

**Verdict: SMALL**. It is an honest improvement of the Mertens ledger but
not of the wall: with `E(d) = (Q/d)/(log(Q/d))^{1/3}` the `MN` coefficient is
still `Q·logQ/(log)^{1/3} ≫ 1`, so `BVChi166` does not follow. Worth folding
into a phase that touches the Type-II ledger; not a phase by itself.

---

## L09. Elementary two-prime split criterion for `K_{m,n}`

**Claim.** Combine the one-step criteria for `M4` and `Mk` with the two-step
criterion for `K_{m,n}` to get a fully elementary conjunction criterion for
splitting of `p` in `K_{ℓ,ℓ}` (and the `(ℓ,1)/(1,ℓ)` cases), outside the
exception sets.

**Support.**
- `splitCompletely_KMN_iff_level` (`Phase60Assembly.lean:126`),
  `levelPred` (`Phase60Assembly.lean:28`).
- `splitCompletely_M4_iff_twoMul` (`Phase128SplitChar.lean:101`),
  `splitCompletely_Mk_iff_twoMul` (`Phase128SplitChar.lean:128`),
  membership forms `mem_splitPrimesLe_M4_iff` (`:152`),
  `mem_splitPrimesLe_Mk_iff` (`:174`), order forms
  `mem_splitPrimesLe_M4_iff_orderOf` (`:224`),
  `mem_splitPrimesLe_Mk_iff_orderOf` (`:239`).

**Effort:** S–M. Need the compositum identification of the two Kummer steps
and the exception-set bookkeeping.

**Mathlib pieces:** none new.

**Verdict: SMALL**. Nice statement, but the density main term is computed
from `finrank`, not from split criteria, so it does not move a wall. Keep
as documentation of the split theory.

---

## L10. Exact Riemann–von Mangoldt from the argument principle

**Claim.** From `Phase180ArgPrinciple`'s rectangle argument and
`Phase181`'s zero setup, derive the exact zero count
`N(T) = (T/2π)log(T/2π) − T/2π + O(log T)` rather than only `O(T log T)`.

**Support.**
- `jensen_formula_finset` (`Phase180Jensen.lean:269`),
  `jensen_formula_of_simple_zeros` (`Phase180Jensen.lean:289`).
- `rectBoundary180_logDeriv_eq_zero` (`Phase180ArgPrinciple.lean:515`),
  `count_le_of_bound` (`Phase180ArgPrinciple.lean:613`),
  `logDeriv_prod_sub_pow` (`Phase180ArgPrinciple.lean:340`).
- `riemannXi181_zero_iff` (`Phase181ZeroCount.lean:46`),
  `exists_sum_divisor_riemannXi181_le` (`Phase181ZeroCount.lean:119`).
- Γ side: `norm_Gamma_le_sharp_decay` (`Phase152GammaDecay.lean:536`).

**Effort:** L. Needs the argument of `ξ` on the rectangle boundary, the
Stirling input for `Γ`, and a lower bound on the boundary size of `ζ`
(not just an upper bound).

**Mathlib pieces:** Gamma/Stirling pieces already used by Phase 152; no
formalized argument-principle count for ξ exists.

**Verdict: NOTE / low**. Classical closure, but it does not touch the
Erdős 479 hypotheses: an exact `N(T)` still gives no zero-density saving
(see L12). Not worth a phase now.

---

## L11. APDevSmall is NOT reducible to the grouped conductor identity + ψ-rate

**Claim (no-go).** The exact conductor grouping at `q = 2ℓ` does not reduce
`APDevSmallHyp172` to the principal ψ-rate plus `BVChi166`: the grouped sum
contains a conductor-`2ℓ` primitive sum whose main term `≈ −X` is exactly
the cancellation one is trying to prove, so the reduction is circular.

**Support.**
- `psiAP_eq_sum_char` (`Phase135BrunTitchmarsh.lean:306`),
  `psiAP_two_mul_prime_eq_grouped174` (`Phase174ConductorGroup.lean:649`),
  `psiAP_two_mul_prime_correction_norm_le174`
  (`Phase174ConductorGroup.lean:662`),
  `sum_eq_sum_primitive_of_lift174` (`Phase174ConductorGroup.lean:454`),
  `sum_card_primitive_eq_totient174` (`Phase174ConductorGroup.lean:505`).
- Conversion and its residuals: `piAP_sub_main_le176`
  (`Phase176PiPsiConv.lean:503`) gives per-level
  `E/logX + E/log2 + 4X/log²X + 11√X`.
- Target: `APDevSmallHyp172` (`Phase172RemainderSplit.lean:185`),
  `levelCut172` (`Phase172RemainderSplit.lean:177`),
  `levelRange169` (`Phase169AvgCheb.lean:686`).
- Rate input: `psiRate_of_sharp179` (`Phase179PerronRect.lean:1007`).

**Analysis (why no-go).** Write `φ = φ(2ℓ) = ℓ−1`. The four conductor
groups have main terms `X, X, 0, −X` (d = 1, 2, ℓ, 2ℓ); the `−X` of the
primitive conductor `2ℓ` group is not an independent input, it *is* the AP
main term. Bounding `|ψ(X;2ℓ,1) − X/φ|` by the triangle inequality over the
groups gives `≈ 2X/φ`, not `X/(φ log²X)`. The `ℓ`-independent residuals
`4X/log²X` and `E/log2` are also not summable against `∑_ℓ 1/ℓ ≈ loglog X`
(the `11√X` term *is* harmless: `√X·loglog X ≪ X/log²X`). So even a perfect
`psiRate173` plus `BVChi166` does not give `APDevSmallHyp172` without a
new cancellation statement equivalent to AP-PNT with a rate.

**Effort:** n/a (no-go; a formal counter-obstruction would be M but is not
needed).

**Mathlib pieces:** `ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop`
(`Mathlib/NumberTheory/LSeries/WeakPNT.lean:74`) gives AP-PNT with no rate;
that is exactly the missing rate.

**Verdict: NOTE**. Do not spend a phase on "G1+G2+G3 assembly via
grouping". Record it in the roadmap so it is not attempted again.

---

## L12. `N(T) ≪ T log T` cannot discharge `ZeroPrincipalPartHyp177`

**Claim (no-go).** Phase 181's Jensen zero count does not prove
`ZeroPrincipalPartHyp177 K` for any constant `K`. The needed sum over zeros
is harmonic (`∑_{ρ≠ρ₀} 1/|s−ρ|`), and `N(T) ≪ T log T` gives at best a
`(log T)²` bound for it, while de la Vallée Poussin's argument needs
`O(log T)`.

**Support.**
- `ZeroPrincipalPartHyp177` (`Phase177SharpWidth.lean:411`); the docstring
  at `:398-410` explains the circularity with isolation.
- `exists_sum_divisor_riemannXi181_le` (`Phase181ZeroCount.lean:119`):
  `∑ᶠ u, divisor ξ (closedBall 2 R) u ≤ C(2R+4)log(2R+4)`.
- `exists_riemannXi181_bound_on_sphere` (`Phase181ZeroCount.lean:79`),
  `riemannXi181_zero_iff` (`Phase181ZeroCount.lean:46`).
- Jensen machinery: `jensen_formula_finset` (`Phase180Jensen.lean:269`).

**Analysis.** With `N(R) ≪ R log R`, a shell `[r,2r)` holds `≪ r log r`
zeros, each contributing `≤ 1/r` to the harmonic sum: `≪ log r` per shell,
summing to `≍ (log R)²`. The classical Riemann–von Mangoldt count is
`~(T/2π)log(T/2π)`, so `O(T log T)` is asymptotically optimal and cannot be
improved by better Jensen constants. A `K·log²` principal part *is*
plausible from this count (and matches the `log²` error in the untracked
Phase 182 work), but `delta177` (`Phase177SharpWidth.lean:424`) turns
`K` into the width: a `log²` error makes `D` grow with `T` and the width
`δ/log` collapses to `1/log²`, not `1/log`.

**Effort:** n/a (no-go). **Mathlib pieces:**
`AnalyticOnNhd.sum_divisor_le`
(`Mathlib/Analysis/Complex/JensenFormula.lean:384`), already consumed by
Phase 181; no Hadamard factorization theorem for entire functions exists in
Mathlib.

**Verdict: NOTE**. Candidate 5 of the brief is a dead end for the sharp
width. There are untracked Phase 182 files (`Phase182Isolation.lean`,
`Phase182LogDerivBounds.lean`, `Phase182ZeroFn.lean`,
`Phase182CircleLogDeriv.lean`, see `git status`) pursuing the isolation
route; their own header already names the same missing lower bound at the
zero. Coordinate before duplicating.

---

## L13. Mertens `o(x)` + the μ-transfer does not give a new PNT or ψ-rate

**Claim (no-go).** `tendsto_mertensReal_div_atTop` combined with
`psiNat173_eq_sum_mu173` (or `sum_muReal_log_floor_eq_neg_psi`) does not
produce a new theorem: Mathlib already has PNT, and the quantitative ψ-rate
is provably out of reach of any Mertens power-rate.

**Support.**
- `tendsto_mertensReal_div_atTop` (`Phase149Mertens.lean:706`),
  `mertensReal_abs_le_epsilon` (`Phase149Mertens.lean:737`),
  `sum_muReal_log_floor_eq_neg_psi` (`Phase149Mertens.lean:260`),
  `psi_natCast_eq_sum_Icc` (`Phase149Mertens.lean:246`).
- `psiNat173_eq_sum_mu173` (`Phase173PsiRate.lean:1209`),
  `logSum173` (`Phase173PsiRate.lean:1175`), `psiRate173`
  (`Phase173PsiRate.lean:97`).
- Documented insufficiency: `Phase173PsiRate.lean:51-63`.
- Mathlib PNT: `Chebyshev.tendsto_psi_div_atTop`
  (`Mathlib/NumberTheory/LSeries/WeakPNT.lean:84`),
  `Chebyshev.isEquivalent_psi_id` (`WeakPNT.lean:90`),
  `Chebyshev.isEquivalent_primeCounting` (`WeakPNT.lean:143`),
  `ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop`
  (`WeakPNT.lean:74`).
- The repo already bridges to Mathlib's ψ: `psi_natCast_eq_sum_Icc`
  (`Phase149Mertens.lean:246`).

**Analysis.** Partial summation gives
`∑_{d≤X} μ(d)/d = M(X)/X + ∫_1^X M(t)/t² dt`; `M(t) = o(t)` only gives
`o(1)` pointwise, and `∫ o(1)/t dt` need not converge (take
`M(t) = t/log t`). With the proved rate `t/(log t)^{1/3}` the integral
diverges like `(log X)^{2/3}`. The classical equivalence is with
`∑ μ(n)/n = o(1)`, which is stronger than `M = o(x)`.

**Effort:** n/a (no-go).

**Verdict: NOTE**. No phase.

---

## L14. Conductor grouping + sharp large sieve gives no new primitive mean bound

**Claim (no-go).** Regrouping `∑_{q≤Q}∑_{d|q}∑^*_{ψ mod d}` is a bijection
onto `∑_{χ mod q}`, so composing it with `largeSieve_prim_sharp` cannot beat
the ungrouped mean that Phase 135 already proved.

**Support.**
- `sum_eq_sum_primitive_of_lift174` (`Phase174ConductorGroup.lean:454`),
  `sum_card_primitive_eq_totient174` (`Phase174ConductorGroup.lean:505`).
- `largeSieve_prim_sharp` (`Phase133Hilbert.lean:3006`).
- Already consumed: `sum_prim_psiChi_norm_sq_le`
  (`Phase135BrunTitchmarsh.lean:154`) with the same constant 96,
  `primMeanSq166_le_unweighted166` (`Phase166BV.lean:297`).

**Analysis.** After grouping and swapping sums the weight becomes
`⌊Q/d⌋/φ(d)`, whose `d`-sum is `≈ Q·∑1/(d·φ(d))`, i.e. worse than the
fixed-modulus `X+q` form of Phase 165
(`sum_erase_norm_sq_le165`, `Phase165PsiMean.lean:200`). No log is saved
because the sharp sieve has already been used.

**Effort:** n/a (no-go). **Mathlib pieces:** none new;
`DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity`
(`Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean:42`) is
already used by Phase 174.

**Verdict: NOTE**. Do not schedule "conductor-weighted large sieve".

---

## L15. Bang/Zsigmondy does not extend `omegaFour` positivity beyond `k = 4^a`

**Claim (no-go, with one honest statement).** The Bang machinery proves
`omegaFour ((4:ℤ)^a) p > 0` eventually for all `a`, but `4^a = 2^{2a}` is
the already-known family `±2^i`; the argument needs the exponent `p−a` to
be even (or `a` even) to force a primitive divisor `≡ 1 mod 4`, and it does
not generalize to `4^a·m²` because the order of `2` mod `q` is not
`p−a` once `m > 1`.

**Support.**
- `omegaFour` (`Phase15HDBridge.lean:61`).
- Positivity: `omegaFour_pos_eventually_four_pow`
  (`Phase142OddBang.lean:198`), `omegaFour_pos_eventually_four`
  (`:211`), `omegaFour_pos_eventually_four_pow_of_even`
  (`Phase139AbcBypass.lean:607`), `omegaFour_pos_eventually_sixteen`
  (`:634`).
- Bang: `exists_primitive_prime_dvd_two_pow_sub_one`
  (`Phase144Base2Bang.lean:678`),
  `exists_primitive_prime_dvd_pow_sub_one_of_three_le`
  (`Phase143GeneralBang.lean:656`),
  `exists_primitive_prime_dvd_two_pow_sub_one_and_dvd_sub_one`
  (`Phase144Base2Bang.lean:689`).
- Downstream still needs a separate divergence input:
  `mainFour_le_sum_omegaFour` (`Phase138SignedMoment.lean:450`),
  `tendsto_mainFour_four_pow_even_of_tendsto_sumInvTotient`
  (`Phase139AbcBypass.lean:648`).

**Effort if attempted anyway:** L. **Mathlib pieces:** none for Lucas
sequences; there is no primitive-divisor theorem for `u_n = 2^n − m` in the
vendored tree.

**Verdict: NOTE**. The family is closed as far as the known theory goes.

---

## L16. Uniform Delta for three-prime smooth `k` (`2^s·3^e·5^f`)

**Claim.** `DeltaBasePosFour (2^s·3^e·5^f)` for all `s,e,f`, as an extension
of L04 to a third prime.

**Support.** Same machinery as L03/L04, with `P = {2,3,5}`; the Python
mirror gives positive values for all `0≤s,e,f≤3` (63 values, minimum
1183/7200).

**Effort:** L (a 3-parameter table). **Mathlib pieces:** none new.

**Verdict: NOTE**. Subsumed by L05 if the general positivity works; only
attempt after L04.

---

# Shortlist (best three)

1. **L01** — Port family capstones to the corrected master. Small,
   immediate, and removes reliance on a package already known to be false
   in the good regime (`SecondMomentHypFour`) and mis-stated
   (`AveragedChebotarevHypFour`).
2. **L02** — `HrAll k ↔ ∃ e, valGcd k = 2^e`. One lemma, exact Mathlib
   ingredient already identified, immediately reusable.
3. **L04** — Uniform `DeltaBasePosFour (2^s·3^e)`. Medium effort, strong
   computational evidence with proved endpoint cross-checks, and it turns
   the `2^s·3^(2^j)` family into a genuine 2-parameter family.

Runner-up: **L05** (general `DeltaBasePosFour`) has the highest payoff of
all, but its feasibility rests on evidence only; run the broader
computation before committing a phase.
