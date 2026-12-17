# IDEA_A — Analytic-number-theory ideas to make Erdős 479 materially easier

**Lens:** analytic number theory. **Scope read:** `erdos-479-research/STATUS.md`,
`ProofGen/Erdos479/AGENTS.md`, `research/ROADMAP_Erdos479.md`,
`research/wall1_leads/LEADS_OBSTRUCTIONS.md`, `research/wall1_leads/LEADS_STRUCTURAL.md`,
final reports for Phases 141, 163, 167, 169–173, 177, 179, 185, 189, 193, 195–214
(215–218 are in-tree Lean files without final reports yet), plus the named Lean
files cited below. No Lean file was edited.

## Analytic baseline the ideas start from (post-Phase-197, verified in tree)

The tree now has, unconditionally: Hadamard factorization of Ξ
(`ProofGen/Erdos479/Phase189CanonicalProduct.lean`, `Phase191OrderPoly.lean`,
`Phase194XiAffine.lean`), the regularized partial fraction for ζ′/ζ
(`logDeriv_riemannZeta_eq_principal195`, `Phase195ZetaLogDeriv.lean`),
`Σ_ρ 1/‖ρ‖²`-summability (`summable_zeroSum189`, `Phase189ZeroSum.lean`),
`N(T) ≪ T log T` multiplicity-aware
(`exists_sum_divisor_riemannXi181_le`, `Phase181ZeroCount.lean`), a digamma
`O(log)` bound (`Phase188DigammaLogBound.lean`,
`exists_norm_digamma_le_log_of_half_le_re196` in `Phase196PrincipalPart.lean`),
a `(log)²`-width zero-free region
(`exists_riemannZeta_ne_zero_log_sq197`, `Phase197LogSqZFR.lean`, extended to
`|Im| ≥ 1/2` in `Phase200SmallHeight.lean`), good-circle selection from the
global count (`exists_circle_avoiding_zeros191`, `Phase191CircleSelection.lean`),
and a Perron/ψ-rate assembly whose only analytic gaps are
`VerticalLogDerivBound199` (vertical `L¹` bound), `HorizontalEdgeBound200`
(pointwise bound on horizontal edges), and the compact strip
`SmallStripZeroFree200` (`Phase199PsiRateAssembly.lean`,
`Phase200PsiRateWired.lean`; the η-tiling for the compact strip is in progress
in `Phase207Tiling.lean` … `Phase218BoxesC.lean`).

**Dead ends respected throughout (not re-proposed):** `SecondMomentHypFour`
false in the good regime (Phase 167); original `AveragedChebotarevHypFour`
main term incompatible with the expansion (Phases 169–170); Cauchy–Schwarz
barriers (Phases 138, 167, 168); μ-transfer from any Mertens power rate
`κ < 3` (Phase 173, LEADS_OBSTRUCTIONS L8); `PerronHyp157` false as stated
(Phase 163, use `perron_corrected163`); contour at width exponent `β = 5/8`
(Phase 173); Jensen/product route to `LocalZeroCountHyp184` (Phases 199, 203);
first-moment route misses the local count by `log T` (Phase 202);
`conductorCoeff168` does not transfer via Phase 174 grouping
(LEADS_OBSTRUCTIONS L14); no mod-9 cubic decomposition (L15); Bang positivity
only for the already-known family `k = ±2^i` (LEADS_STRUCTURAL L15).

---

## Idea 1 — Sharpen Phases 196/197 from `log²` to `log`: unconditional sharp width `SharpWidth173`

**(1) Title.** The `log²` in the principal part and third slot is a deliberate
final relaxation in proofs that already bound `O(log)`; restating them at
`O(log)` discharges `SharpWidth173` through the already-proved Phase 185 assembly.

**(2) Description.** In `Phase196PrincipalPart.lean` the proof establishes
`Re(ζ′/ζ)(σ+it) ≥ 1/(σ−β) − (‖a‖+2+C_d)·log(|t|+2)` from the regularized
partial fractions: every other-zero summand is dropped as nonnegative for
`σ ≥ 1` (`zeroSummand_re196`), the principal term is `≥ 1/(σ−β)`, and the rest
is `‖a‖ + 2 + (1/2)C_d·log`. The final step (`Phase196PrincipalPart.lean:421–437`,
`hKL2`) then relaxes `log` to `log²`, producing
`ZeroPrincipalPartHyp182Restricted196` with a `K·(log)²` error. Instantiating
the same bound at `log` instead (using only `1 ≤ log(|t|+2)`, already proved
there as `hL`) gives the `K·log` error that `PrincipalPartAt185`
(`Phase185SharpAssembly.lean:174–180`) consumes. Identically, Phase 197's
third-slot proof bounds `Re(−ζ′/ζ)(σ+2it)` by `(‖a‖+2+C_d)·log(|t|+2)`
(header text and proof of `exists_neg_logDeriv_zeta_two_mul_le197`,
`Phase197LogSqZFR.lean:61`) and then states `C·(log)²`. With both at `O(log)`,
`exists_sharpWidth185_of_principalPart185` (`Phase185SharpAssembly.lean:306–313`)
yields `∃ c₂ > 0, SharpWidth173 c₂` unconditionally. One quantifier fix is
needed: `PrincipalPartAt185` as stated also quantifies over `σ < 1`, where
the bound is false in general (Phase 196 header: two zeros sharing a height);
the assembly only ever evaluates it at `σ = 1 + δ/L > 1` (line 258), so the
fix is to add the hypothesis `1 ≤ σ` to the definition — a one-line change
whose proof obligations are otherwise identical.

**(3) Why new.** Phase 185's "quadratic error defeats sharp width"
(`quadratic_error_defeats_sharp185`) was proved for the *pre-Hadamard*
`K'·log²` principal part from `LocalZeroCountHyp184 + LeftLogDerivHyp182`.
After Phase 195, the principal part at `σ ≥ 1` comes from dropping positive
terms, not from a harmonic-sum estimate, so the `log²` is no longer forced —
LEADS_STRUCTURAL L12 (global count gives only `(log)²` for the harmonic sum)
does not apply at `σ ≥ 1`. The miner sketch in LEADS_OBSTRUCTIONS L5b
("sharp ZFR from principal part alone") is *not* what is proposed: Phase 183
showed that sketch drops the critical `4`-vs-`3+1` balance
(`Phase183ZeroPrincipal.lean:41–63`); the third slot must independently be
`O(log)`, which is exactly the sharpened Phase 197 bound
(`ReLogDerivBound183`, `Phase183ZeroPrincipal.lean:202–206`). Nobody has
restated Phases 196/197 at `log` since Phase 195 landed.

**(4) Expected impact.** Discharges the named input `SharpWidth173` in
Phases 178/179/185/199 assemblies (currently the headline Wall-1 target),
widens every downstream contour balance (Phase 199's `σ₀(T)`), and is the
`σ ≥ 1` template for the Dirichlet-`L` zero-free regions in Idea 6. Honest
limit: by itself it does **not** give `psiRate173`, because
`psiRate_of_sharp179` also needs the norm bound `LogDerivBound177`
(`Phase179PerronRect.lean`, `psiRate_of_sharp179`) — for that see Ideas 2–3 —
but it removes the width wall from all of them.

**(5) Effort.** **S** (final-arithmetic changes in two proofs + one def change
+ assembly re-run; no new analysis).

**(6) Exact next concrete Lean step.** New file (proposed
`ProofGen/Erdos479/Phase219SharpLog.lean`), importing
`Phase196PrincipalPart`, `Phase197LogSqZFR`, `Phase185SharpAssembly`:

```lean
def PrincipalPartAt185' (K : ℝ) : Prop :=
  ∀ (β t σ : ℝ), 2 ≤ |t| → riemannZeta ((β : ℂ) + Complex.I * (t : ℂ)) = 0 →
    β < 1 → β < σ → 1 ≤ σ → σ ≤ 2 → σ - 1 ≤ 1 / (2 * Real.log (|t| + 2)) →
    (deriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))
      / riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))).re
      ≥ 1 / (σ - β) - K * Real.log (|t| + 2)

theorem exists_principalPartAt185'_of195 :
    ∃ K : ℝ, 0 ≤ K ∧ PrincipalPartAt185' K   -- Phase 196 proof, final step at log

theorem exists_reLogDerivBound183 :
    ∃ B : ℝ, 0 ≤ B ∧ ReLogDerivBound183 B    -- Phase 197 proof at σ ≤ 2, at log

theorem exists_sharpWidth173_unconditional :
    ∃ c₂ : ℝ, 0 < c₂ ∧ SharpWidth173 c₂     -- Phase 185 assembly at PrincipalPartAt185'
```

Files to read first: `Phase196PrincipalPart.lean:337–441` (proof of
`exists_zeroPrincipalPartHyp182Restricted196`, esp. `hKL2` at 421–437),
`Phase197LogSqZFR.lean` (proof of `exists_neg_logDeriv_zeta_two_mul_le197`,
extend `σ ≤ 3/2` to `σ ≤ 2` — the digamma range `Re(z/2) ≤ 1` already
covers it), `Phase185SharpAssembly.lean:174–313`,
`Phase183ZeroPrincipal.lean:195–207` (definition of `ReLogDerivBound183`) and
`:41–77` (why both inputs are needed).

---

## Idea 2 — Discharge `VerticalLogDerivBound199` by dyadic shells on the *regularized* partial fractions (no local count, no pairing)

**(1) Title.** The vertical `L¹` bound `∫_{-T}^{T} ‖ζ′/ζ(σ₀+it)‖ dt ≪ T·log²T`
follows from Phase 195's regularized sum + Phase 197 separation + the global
disc count, by dyadic shells — the regularization `+1/ρ` is what Phase 198 missed.

**(2) Description.** Phase 198 declared the vertical bound blocked because
`Σ_ρ ∫ dt/‖s−ρ‖` diverges termwise over the tail `|γ| > T`. But Phase 195's
summand is `w(ρ)·(1/(z−ρ) + 1/ρ)` with `‖1/(z−ρ) + 1/ρ‖ ≤ ‖z‖/(‖ρ‖·‖z−ρ‖)`,
which is summable after integration: for `|γ| > 2T` each integral is
`≪ T²/γ²`, and dyadic shells with the multiplicity-aware disc count
(`exists_sum_divisor_riemannXi181_le`) give total `≪ T·log T`; for
`|γ| ≤ 2T`, integrating `1/‖z−ρ‖` costs `≪ log(T/dist)` per zero with
`dist ≥ σ₀ − β ≥ c/(2·log²(T+2))` from the Phase 197 zero-free region at
`σ₀ = 1 − c/(2·log²(T+2))` (Phase 199's `sigma199`), i.e. `≪ log T` per zero
times `N(2T) ≪ T log T` zeroes gives `≪ T·log²T`; the `1/ρ` pieces contribute
`Σ_{|γ|≤2T} 2T/|ρ| ≪ T·log²T` by the same dyadic shells (Phase 189's
`zeroSum189_finset_sum_le` pattern). Tonelli for the series/integral swap is
already used in this tree (`integral_tsum_of_summable_integral_norm`,
`Phase163Perron.lean`). Horizontal edges: choose the height
`T' ∈ [T, 2T]` at distance `≥ 1/(log T)²` from all zeros — measure bound
`N(2T)·2/(log T)² ≪ T/log T < T`, the exact pattern of
`eventually_volume_forbidden191_lt` / `exists_circle_avoiding_zeros191`
(`Phase191CircleSelection.lean`, using `exists_zeroCount182_le`) — then the
pointwise bound at that height is only the crude `≪ T·(log T)³` (near zeros:
`N(3T)` terms each `≤ (log T)²`; far zeros: regularized tail `≪ log T`;
digamma `O(log T)` by Phase 188; pole term `O(1/T)`), and the horizontal
integral `≪ X^c·(T·polylog)/T' ≪ X/log²X` at `T = (log X)^4`. So
`HorizontalEdgeBound200`'s pointwise `K·log²` is far stronger than needed;
`Phase199PsiRateAssembly` balances are monotone enough that `T' ≍ T`
preserves them.

**(3) Why new.** Phases 198/201/202/203 all attack the vertical/horizontal
bounds through *local counts / winding kernels / first moments* and prove
obstructions for those routes (`ZeroSumIntegralHyp198` "needs the sharp
local zero count", Phase 198 report; `not_forall_summable_div_of_summable_div_sq`,
Phase 201; first-moment misses by `log T`, Phase 202). None of them
integrates the *regularized* Phase 195 summand dyadically: the obstruction
statements are about `Σ 1/‖z−ρ‖` (unregularized), while
`Σ ‖1/(z−ρ)+1/ρ‖`-integrals converge with room to spare. This is also
strictly different from LEADS_OBSTRUCTIONS L5 (Hadamard ⇒ principal part):
it consumes the product as an `L¹` estimate, not a pointwise one.

**(4) Expected impact.** Together with the already-wired
`psiRate_of_named200` (`Phase200PsiRateWired.lean`) and the compact-strip
tiling already in progress (Phases 204–218), this gives **unconditional**
`psiRate173` — closing gap G1 of Phase 172 and feeding `APDevSmallHyp172`
via Phase 183 (Idea 5). It also retires `LogDerivBound177` from the ψ-rate
route entirely (no window count / exact Riemann–von Mangoldt needed).

**(5) Effort.** **M** (one dyadic-shell integral estimate + good-height
adaptation of Phase 199/200; all inputs in tree).

**(6) Exact next concrete Lean step.**

```lean
theorem integral_norm_logDeriv_le199_of_ZFR197 (Cv : ℝ) :
    VerticalLogDerivBound199 Cv   -- as defined in Phase199PsiRateAssembly.lean
```

proved via a new shell lemma (proposed name
`integral_norm_weighted_summand_le`), then

```lean
theorem psiRate173_unconditional : psiRate173
```

by `psiRate_of_named200` with `HorizontalEdgeBound200` replaced by a
good-height variant `HorizontalEdgeGoodHeight` (same statement with
`T` replaced by the selected `T' ∈ [T, 2T]`). Files to read:
`Phase195ZetaLogDeriv.lean` (`logDeriv_riemannZeta_eq_principal195`,
`summable_logDeriv_weight195`), `Phase198VerticalIntegral.lean`
(`exists_integral_norm_logDeriv_le198_of_zeroSum` — same shape, `σ₀ ≥ 3/2`;
the new work is the shell estimate at `σ₀ < 1`),
`Phase189ZeroSum.lean` (dyadic shell pattern),
`Phase191CircleSelection.lean` (measure/good-height pattern),
`Phase199PsiRateAssembly.lean` (`sigma199`, `delta199`, `height199`),
`Phase200PsiRateWired.lean` (`psiRate_of_named200`).

---

## Idea 3 — Smoothed explicit formula for ψ (Gaussian kernel, `1/ρ²` zeros) as an independent ψ-rate route

**(1) Title.** Prove the explicit formula for a Gaussian-smoothed ψ, where
the zero sum is `Σ X^ρ/ρ²`-absolutely convergent and bounded by
`Σ 1/|ρ|² < ∞` (Phase 189) — no vertical log-derivative bound is ever needed.

**(2) Description.** Let `Ψ(x) = Σ_n Λ(n)·x·e^{−(n/x)²}` (normalization to
fix). Its Mellin transform is `½Γ(s/2)`-shaped, decaying like
`e^{−π|t|/4}` on vertical lines (Phase 152's
`norm_Gamma_le_sharp_decay`, `Phase152GammaDecay.lean`). Mellin inversion
(Mathlib: `Mathlib/Analysis/MellinInversion.lean`) plus a contour shift
(Phase 179's rectangle machinery, `boundary_perronIntegrand179`) gives
`Ψ(x) = Γ(3/2)·x + Σ_ρ c·x^ρ·Γ(ρ/2) + (trivial zeros)`, with the zero sum
absolutely convergent: finite part `|γ| ≤ T` contributes
`x·exp(−c·log x/log²T)·Σ|ρ|^{−2}`-type terms by the Phase 197 ZFR (or Idea 1's
sharp width, even better), tail `|γ| > T` contributes
`≪ x·(log T)/T` by the Phase 189 dyadic tail. Horizontal edges at any good
height are killed by the Gaussian decay against the crude `T·polylog`
pointwise bound of Idea 2. Unsmoothing uses only monotonicity of ψ
(`Λ ≥ 0`) and the Chebyshev upper bound `ψ(x) ≪ x`
(Mathlib `Chebyshev.psi_le_const_mul_self`): from
`|∫₀^x (ψ(t)−t) dt| ≤ C·x²/(log x)^4` (the `ψ₁` version, obtained by one
extra integration, kernel `x^{s+1}/(s(s+1))`) and `h = x/(log x)²`,
`ψ(x) ≤ (ψ₁(x+h)−ψ₁(x))/h` and `ψ(x) ≥ (ψ₁(x)−ψ₁(x−h))/h` give
`|ψ(x)−x| ≤ C·x/(log x)²`. The only external input beyond Ideas 1–2 is a
uniform gap `β ≤ 1 − c₀` for the finitely many zeros with `|γ| ≤ 1/2`,
which is exactly the η lower bound on `[1/2,1]×[−1/2,1/2]` already largely
certified in Phases 207–218.

**(3) Why new.** Grep of the whole tree for `smooth|explicit formula|Newman|Zagier`
in research and Lean returns only absence statements (Phase 99 novelty audit:
"no explicit formula/Perron in Mathlib", since remedied for Perron by
Phases 163/179 *without* smoothing). Every ψ-rate attempt in the tree is the
unsmoothed Perron route (Phases 173, 178, 179, 199, 200), whose kernel
`X^s/s·ζ′/ζ` is exactly where the local-count wall lives. Smoothing changes
the kernel to `1/s²` (or Gaussian), which is the classical reason explicit
formulas are provable from `N(T) ≪ T log T` + a zero-free region alone
(Davenport, Ch. 17).

**(4) Expected impact.** Same headline as Idea 2 (`psiRate173`
unconditional) by a disjoint route — valuable as insurance, and the
smoothed formula for `ψ(X,χ)` is exactly the per-character input that
Idea 6 (BV via density) needs, whereas Idea 2 is ζ-only. If both are
attempted, do Idea 2 first (more assembly exists) and reuse its shell
estimates here.

**(5) Effort.** **M** (Mellin inversion + contour shift + unsmoothing
sandwich; no new zero estimates).

**(6) Exact next concrete Lean step.**

```lean
theorem smoothedPsi_eq_main_add_zeroSum :
    ∀ x : ℝ, 2 ≤ x →
      (∑' n : ℕ, (Λ n : ℝ) * x * Real.exp (-((n : ℝ)/x)^2))
        = (Real.Gamma (3/2)) * x
          + ∑' ρ : Zero190, (weight190 ρ : ℂ) * (x : ℂ)^(ρ : ℂ)
              * (1/2) * Complex.Gamma ((ρ : ℂ)/2) + (trivial-zero terms)

theorem psiRate173_of_smoothed : psiRate173   -- unsmoothing sandwich
```

Files to read: `Phase179PerronRect.lean` (`perron_corrected179`,
`boundary_perronIntegrand179` — contour infrastructure to reuse),
`Phase152GammaDecay.lean` (`norm_Gamma_le_sharp_decay`),
`Phase189ZeroSum.lean` (`summable_zeroSum189`, `tsum_zeroSum189_le`),
`Phase195ZetaLogDeriv.lean`, Mathlib `Mathlib/Analysis/MellinInversion.lean`
and `Mathlib/NumberTheory/Chebyshev.lean`
(`Chebyshev.psi_le_const_mul_self`).

---

## Idea 4 — Quantitative Newman–Zagier contour: ψ-rate from `Re ≥ 1` inputs only

**(1) Title.** A Newman-type argument (Zagier's quantitative form) would give
`ψ(x) = x + O(X/log²X)` using only nonvanishing on `Re = 1` and polynomial
bounds for `1/ζ` on `Re ≥ 1` — both already in the tree — bypassing the
shifted contour entirely.

**(2) Description.** Zagier's proof of the prime number theorem via Newman's
analytic theorem bounds `ζ(s) − 1/(s−1)` on `Re s = 1` using
`|ζ(1+it)| ≫ 1/log t` (from the 3-4-1 inequality), then interpolates inward
with a Phragmén–Lindelöf maximum-modulus argument; the quantitative version
optimizes rectangle height `T ~ exp(√log x)` and width
`δ ~ 1/√log x` to get an error `O(x·exp(−c√log x))`, far stronger than
`X/log²X`. The tree already has every ingredient: nonvanishing
`DirichletCharacter.LFunction_ne_zero_of_one_le_re` /
`riemannZeta_ne_zero_of_one_le_re` in Mathlib, the strip lower bound
discharging `ZetaInvBoundHyp160` on `[1−width, 2]` (Phase 160, exponent
`15/32`), the real-axis bound `exists_neg_logDeriv_zeta_le` (Phase 177), a
Gaussian-damped Phragmén–Lindelöf lemma
(`norm_le_of_boundary_poly_gauss`, `Phase154SharpZFR.lean`), and the Perron
inversion `perron_corrected179`. **Gate:** the exact quantitative rate in
Zagier (Amer. Math. Monthly 104, 1997) / Montgomery–Vaughan must be pinned
down from the source before formalizing (web access was unavailable during
this survey; the `exp(−c√log x)` shape is the standard quoted form, but the
constant/parameter choices must be verified).

**(3) Why new.** Newman/Zagier appear nowhere in the tree (grep: zero hits).
The project's contour work (Phases 154–163, 173, 177–179, 197–200) always
shifts *left* of `Re = 1` into the strip and pays with zero-free width +
log-derivative bounds; Newman's trick is precisely to stay at `Re ≥ 1−δ`
with `δ → 0` and use maximum modulus instead of a zero-free region.

**(4) Expected impact.** An independent unconditional `psiRate173` whose
analytic inputs are all `Re ≥ 1` (hence also available for Dirichlet `L`
functions by the same token — a cheap partial substitute for Idea 6 at
fixed modulus). Lower priority than Ideas 2–3 because the rate statement
needs source verification and the interpolation constants are fiddly.

**(5) Effort.** **M** (after the verification gate; contour + PL only).

**(6) Exact next concrete Lean step.** First verify Zagier's quantitative
lemma statement, then formalize its `Re = 1` bound as:

```lean
theorem exists_norm_sub_zeta_inv_le_log :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ |t| →
      ‖riemannZeta (1 + Complex.I * t) - (1 + Complex.I * t - 1)⁻¹‖
        ≤ C * Real.log (|t| + 2)   -- shape to be fixed from Zagier's statement
```

Files to read: `Phase160StripLower.lean` (discharged form of
`ZetaInvBoundHyp160`), `Phase177SharpWidth.lean`
(`exists_neg_logDeriv_zeta_le`, `additive_three_four_one`),
`Phase154SharpZFR.lean` (`norm_le_of_boundary_poly_gauss`),
`Phase179PerronRect.lean` (`perron_corrected179`), Mathlib
`Mathlib/NumberTheory/LSeries/Nonvanishing.lean`.

---

## Idea 5 — Resolve the L1-vs-L11 conflict on `APDevSmall`: the `d = 2, 2ℓ` primitive groups are empty

**(1) Title.** For odd prime `ℓ`, there are no primitive Dirichlet characters
of conductor `2` or `2ℓ`; hence the Phase 174 grouping of `ψ(X;2ℓ,1)` has
only the principal group `d = 1` and the primitive group `d = ℓ` — the
`−X` main term in LEADS_STRUCTURAL L11 does not exist.

**(2) Description.** `(ℤ/2ℓ)× ≅ (ℤ/2)× × (ℤ/ℓ)×` and `(ℤ/2)×` is trivial, so
every character mod `2ℓ` is induced from a character mod `ℓ` (or mod 1);
conductors `2` and `2ℓ` carry no primitive characters. Thus in
`psiAP_two_mul_prime_eq_grouped174` (`Phase174ConductorGroup.lean`) the
primitive sums at `d = 2` and `d = 2ℓ` are empty, and
`ψ(X;2ℓ,1) − X/φ(2ℓ)` is (principal ψ-rate) `+ 3log X` (correction term,
`psiAP_two_mul_prime_correction_norm_le174`) `+ φ(2ℓ)⁻¹·Σ^*_{ψ mod ℓ} ψ(X,ψ)`.
Phase 183 already proves the endpoint form (`psiAP_two_mul_prime_dev183`,
`Phase183APDevSmall.lean`) and identifies exactly two missing pieces:
(a) uniformity in `n ≤ X` for the Abel integral, and (b) this empty-groups
fact for the `BVLevelSum183` conversion. Piece (a) is available from
`BVChi166` itself, which is quantified over all `X` (`Phase166BV.lean`:
`∀ X Q, 1 ≤ Q → 2 ≤ X → Q ≤ √X/(log X)^(A+1) → primAbsSum166 Q X ≤ …`),
applied at each `n` in the graded Abel integral of
`piAP_sub_main_le_phi176` (Phase 183) — the φ-weighted principal term is
summable since `Σ_ℓ 1/(ℓ(ℓ−1)) ≤ 2` (`sum_inv_mul_pred_one183`).

**(3) Why new.** LEADS_OBSTRUCTIONS L1 claims `APDevSmallHyp172` assembles
from BV + ψ-rate + φ-weighting; LEADS_STRUCTURAL L11 claims it is a no-go
because the four conductor groups have mains `X, X, 0, −X`. Both cannot be
right; the discrepancy is exactly the primitive counts at `d ∈ {2, 2ℓ}`.
Phase 183 (later than both lead files) takes the L1 side at the endpoint
but leaves (b) as an unproved fact ("levels `2` and `2ℓ` carry no primitive
characters for odd `ℓ`" is named there as true-but-unformalized). Proving
(b) — via Mathlib's `DirichletCharacter.IsPrimitive`
(`Mathlib/NumberTheory/DirichletCharacter/Basic.lean:291`,
`conductor χ = n`) and the CRT decomposition of `(ZMod (2ℓ))×` — settles
the conflict in favor of L1 and removes the structural no-go.

**(4) Expected impact.** `APDevSmallHyp172 k` from (`psiRate173` + `BVChi166`)
via the existing `APDevSmallHyp172_of_graded183` — i.e. it discharges the
cyclotomic/AP half of `KMNCharRemainder169` modulo Ideas 2 and 6, leaving
only the Kummer half (Idea 9) and `SignedEquid`/`AbcPow10` in the terminal
package. The empty-groups lemma itself is unconditional and cheap.

**(5) Effort.** **S** for the empty-groups lemma and the count check;
**M** for the graded assembly (depends on Ideas 2 and 6 for its inputs).

**(6) Exact next concrete Lean step.** First the deciding computation:

```lean
theorem card_primitive_mod_two_mul_prime (ℓ : ℕ) (hℓ : ℓ.Prime) (h2 : Odd ℓ) :
    (Finset.univ.filter (fun ψ : DirichletCharacter ℂ (2*ℓ) =>
      ψ.IsPrimitive ∧ ψ.conductor = 2*ℓ)).card = 0
    ∧ (Finset.univ.filter (fun ψ : DirichletCharacter ℂ (2*ℓ) =>
      ψ.conductor = 2)).card = 0
```

(or the equivalent statement matching `sum_card_primitive_eq_totient174`'s
normalization in `Phase174ConductorGroup.lean`), then

```lean
theorem APDevSmallHyp172_of_psiRate_BV (k : ℤ) (hk : k ≠ 0)
    (hpsi : psiRate173) (hbv : BVChi166 2 C) : APDevSmallHyp172 k
```

via `GradedPsiAPDevHyp183` + `BVLevelSum183`. Files to read:
`Phase174ConductorGroup.lean` (`sum_eq_sum_primitive_of_lift174` at :454,
`sum_card_primitive_eq_totient174` at :505,
`psiAP_two_mul_prime_eq_grouped174` at :649),
`Phase183APDevSmall.lean` (header "Honest limits" (a)(b),
`APDevSmallHyp172_of_graded183`), `Phase176PiPsiConv.lean`
(`piAP_sub_main_le176` at :503), `Phase166BV.lean` (`BVChi166` at :593),
Mathlib `DirichletCharacter/Basic.lean` (`IsPrimitive`, `conductor`,
`primitiveCharacter`).

---

## Idea 6 — Gallagher log-free zero density for Dirichlet `L`-functions ⇒ `BVChi166`

**(1) Title.** Transplant the Phase 189–195 Hadamard machinery from ζ to
`L(s,χ)` uniformly in `χ`, prove a log-free density estimate, and conclude
Bombieri–Vinogradov by Bombieri's mean-value route instead of the blocked
Vaughan/Type-II route.

**(2) Description.** Mathlib already has analytic continuation of Dirichlet
`L`-functions (`Differentiable ℂ (LFunction χ)`,
`Mathlib/NumberTheory/LSeries/DirichletContinuation.lean:98`), the
functional equation for the completed `L` (same file, :292), and
nonvanishing on `Re ≥ 1` (`LFunction_ne_zero_of_one_le_re`). Jensen then
gives `N_χ(T) ≪ T·log(qT)`; the Hadamard product / partial fractions for
`L′/L(·,χ)` follow the Phase 195 pattern; the principal-part-at-`σ≥1`
argument (Idea 1) plus a 3-4-1 inequality for `L` (via
`|L(σ,χ)|⁴·|L(σ,χ²)|`-type products and the Dirichlet series at `Re > 1`)
gives a zero-free region `1 − c/log(qT)` for every `χ`, with the usual
Deuring–Heilbronn repulsion handling a possible Siegel zero (at most one
real primitive exception, whose contribution `X^{β₁}` is absorbed by the
density bound). Gallagher's log-free density
`Σ_{q≤Q} Σ^*_χ N_χ(σ,T) ≪ (QT)^{c(1−σ)}·log(QT)` is proved by the large
sieve (`largeSieve_prim_sharp`, `Phase133Hilbert.lean` — already sharp,
constant 8) applied to Dirichlet polynomials, or by Turán's power-sum
method on the product. Bombieri's mean value theorem (explicit formula per
`χ` — Idea 3 transplanted — summed with the density) then yields
`BVChi166`.

**(3) Why new.** The tree's BV attempts are all Vaughan-identity based
(Phases 135, 136, 148, 149, 165, 166) and block at the central Type-II /
`UniformVaughanPieceMeanHyp166` (BDH strength, Phase 166 verdict). The
density route is the classical alternative proof of Bombieri–Vinogradov
(Davenport Ch. 28; Iwaniec–Kowalski Ch. 17) and is nowhere in the tree;
Phase 166's "BV does not imply AveragedChebotarev" verdict is about the
*use* of BV, not about discharging `BVChi166` itself.

**(4) Expected impact.** Discharges `BVChi166`, hence (with Idea 5 and
`psiRate173`) `APDevSmallHyp172` — the entire cyclotomic half of Wall 1.
Also yields quantitative Siegel–Walfisz as a by-product.

**(5) Effort.** **L** (Hadamard transplant + density + mean value; each step
is a Phase-189-scale file, but no step needs new ideas beyond Ideas 1–3).

**(6) Exact next concrete Lean step.** Pilot on ζ first (Idea 7), then:

```lean
theorem exists_zeroCount_dirichlet_le (χ : DirichletCharacter ℂ q) :
    ∃ C : ℝ, ∀ T : ℝ, 3 ≤ T →
      (∑ ρ ∈ zerosOfL χ T, multiplicity) ≤ C * T * Real.log (q * T + 2)

theorem logFreeDensity_dirichlet :
    ∃ c C : ℝ, 0 < c ∧ ∀ (σ T Q : ℝ), 1/2 ≤ σ → σ ≤ 1 → 3 ≤ T → 1 ≤ Q →
      (∑ q ∈ Finset.Icc 2 ⌊Q⌋₊, ∑ χ ∈ primitives q,
        (zeros of L(·,χ) with ‖Im‖ ≤ T ∧ Re ≥ σ).card)
        ≤ C * (Q * T) ^ (c * (1 - σ)) * Real.log (Q * T + 2)
```

Files to read: `Phase189ZeroSum.lean`, `Phase189CanonicalProduct.lean`,
`Phase195ZetaLogDeriv.lean` (pattern to transplant),
`Phase133Hilbert.lean` (`largeSieve_prim_sharp`),
`Phase166BV.lean` (`BVChi166`, `UniformVaughanPieceMeanHyp166` — the target
to discharge), Mathlib `DirichletContinuation.lean`,
`Mathlib/NumberTheory/LSeries/Nonvanishing.lean`.

---

## Idea 7 — Zero-density `N(σ,T)` for ζ via Jensen/Turán on the Hadamard product (pilot for Idea 6)

**(1) Title.** With the product in hand, Jensen applied to `Ξ` (or Turán's
power-sum lemma) gives `N(σ,T) ≪ (T log T)^{A(1−σ)}·(log T)^C`; via a
truncated explicit formula this is an independent ψ-error bound and the
template for the Dirichlet density in Idea 6.

**(2) Description.** Center Jensen at `2 + iT` with radius `R ~ T`: the
zeros with `|γ − T| ≤ T/2` and `β ≥ σ` each contribute
`log(R/|z−ρ|) ≤ log(1/(1−σ))`-type factors against
`log M − log|Ξ(z)| ≪ log T` (upper bound from Phase 181's sphere bound;
lower bound away from zeros from the product distance factors, Phase 190
`Phase190ProductLowerBound.lean`). Optimizing the radius in the standard
way (Ingham's argument) gives a density exponent `A(1−σ)` with `A` explicit
(`A = 2` in Ingham's form after the usual loss). Montgomery's truncated
explicit formula then bounds `ψ(x) − x` by splitting zeros at `β = 1−δ`:
the `β ≤ 1−δ` part is `≪ x^{1−δ}·log²x`, the `β > 1−δ`, `|γ| ≤ T` part is
controlled by `N(1−δ,T) ≪ T^{Aδ}·polylog`, and the tail by `Σ1/|ρ|²` —
choosing `δ, T` as powers of `log x` recovers `O(x/log²x)` *without* Ideas
2–3, at the cost of the truncated (unsmoothed) explicit formula's
horizontal-edge estimates (good heights as in Idea 2).

**(3) Why new.** `N(σ,T)` appears nowhere in the tree (grep: only the global
`N(T)` of Phase 181/182; LEADS_STRUCTURAL L10 notes exact Riemann–von
Mangoldt "gives no zero-density saving", which is about the *global* count
— the `σ`-aspect density is a different, Jensen-local statement).
LEADS_OBSTRUCTIONS L5 uses the product only for the principal part.

**(4) Expected impact.** Moderate standalone (Ideas 2–3 already give the
ψ-rate), but it is the de-risking pilot for Idea 6: every lemma (Jensen
centering, product lower bound, dyadic `σ`-shells) is reused verbatim for
Dirichlet `L`. Also gives quantitative Siegel–Walfisz for fixed modulus,
useful for the small-`ℓ` range of `APDevSmallHyp172`.

**(5) Effort.** **M**.

**(6) Exact next concrete Lean step.**

```lean
theorem exists_zeroDensity_zeta :
    ∃ A C : ℝ, 0 < A ∧ 0 ≤ C ∧ ∀ (σ T : ℝ), 1/2 ≤ σ → σ ≤ 1 → 3 ≤ T →
      ((NontrivialZero189).filter
        (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ T)).card
        ≤ C * (T * Real.log (T + 2)) ^ (A * (1 - σ)) * (Real.log (T + 2)) ^ C
```

with multiplicity, matching `exists_sum_divisor_riemannXi181_le`'s
normalization. Files to read: `Phase180Jensen.lean`
(`AnalyticOnNhd.sum_divisor_le` usage, `jensen_formula_finset`),
`Phase181ZeroCount.lean` (`exists_riemannXi181_bound_on_sphere`),
`Phase190ProductLowerBound.lean`, `Phase191WeightedProduct.lean`,
`Phase189ZeroSum.lean` (shell bookkeeping).

---

## Idea 8 — Weaken `SignedEquidHypFour` to a Paley–Zygmund statement on `ν_p` (pair counting, no characters)

**(1) Title.** Downstream only needs `νSumFour → ∞` at any rate (Phase 168:
any `c > 0` in `WeakSignedEquidFour168` suffices); Paley–Zygmund reduces
`#{p ≤ X : ν_p ≥ 1} → ∞` to `Σ_p ν_p² ≪ (Σ_p ν_p)²/ω(X)`, whose diagonal is
exact and whose off-diagonal is a pair count over `(q,q')` dividing
`4^p − k` — attackable with `Φ_d(4)` counting (Phase 129) + AP counting,
without character sums.

**(2) Description.** `ν_p = #{q ∈ hitPrimeDivsFour k p}` (Phase 138:
`nuFour`, `hitPrimeDivsFour`), `Σ_p ν_p² = Σ_p ν_p + Σ_{q≠q'} N_{q,q'}` with
`N_{q,q'} = #{p ≤ X : q, q' | 4^p − k, q ≡ discLogFour k p [MOD ordFour p],
q' ≡ …}`. For `q = q'` the term is `Σν_p` exactly. Off-diagonal: group by
`(ord_q(4), ord_{q'}(4)) = (d, d')`; such `q` divide `Φ_d(4)`
(Phase 129's `ord_p(a)=d ⇒ p ∣ Φ_d(a)`, count `≤ 3φ(d)` for `a = 4`), and
`N_{q,q'} ≤ X/lcm(d,d') + 1` by AP counting in `p` (conditions
`4^p ≡ k (mod q)`, `(mod q')` pin `p` to residue classes mod `d, d'`).
Restricting to `q, q' ≤ X^A` first (truncated `ν_p^{(A)}`) makes all sums
finite-range with Mathlib PNT-AP (`Nat.tendsto_card_prime_modEq_mul_log_div_atTop`,
already used in Phase 170) applicable; the restricted main term still
diverges (`Σ_p ν_p^{(A)} ≍ (loglog X)²`-scale by the same
`mainFour_le_sum_omegaFour` heuristic, Phase 138). Honest barrier: the
crude `Σ_{q,q'} (X/lcm + 1)` bound overcounts by the compatibility
probabilities (`k ∈ ⟨4⟩ mod q`) and by the hit congruences coupling
`q mod ordFour p` to `p`; whether the truncated off-diagonal is
`o((Σν)²)` needs the compatibility density `#{q ≤ Y : ord_q(4) = d} ≍ …`
as a first milestone — this is the same `(d,A,q)`-dependence wall as
Phase 138 barrier (C), moved to a statement with a chance of being
`o(1)`-small rather than `O(1)`-exact.

**(3) Why new.** All SignedEquid attacks in the tree go through character
second moments and CS (`defectSqFour`, `weightedCharSecondMomentFour`,
Phases 138/167/168), with proved obstructions at exactly CS strength.
Paley–Zygmund on `ν_p` itself was named as "Branch B" in
`research/ROADMAP_Erdos479.md` (Phase 134) but never formalized; the
restricted-`ν^{(A)}` + `Φ_d` pair-count formulation is new.

**(4) Expected impact.** Would replace `SignedEquidHypFour` in the live
terminal package (`A_infinite_of_KMNCharRemainder_SignedEquid_abc171`,
`Phase171CorrectedMaster.lean`) by a purely elementary counting statement —
removing Wall 2's equidistribution content. High risk that the off-diagonal
obstruction persists; the milestone test below decides it cheaply.

**(5) Effort.** **L** (research risk; milestone-gated).

**(6) Exact next concrete Lean step.** Deciding milestone first (paper
computation, then Lean):

```lean
theorem sum_sq_nuFour_le (k : ℤ) (A : ℕ) (X : ℕ) :
    (∑ p ∈ admLeFour k X, (nuFourLe k X A p : ℝ)^2)
      ≤ (∑ p ∈ admLeFour k X, (nuFourLe k X A p : ℝ))
        + (∑ p ∈ admLeFour k X, (nuFourLe k X A p : ℝ))^2
          / Real.log (Real.log (X : ℝ) + 2)   -- target shape; constants TBD
```

where `nuFourLe` is `ν_p` restricted to `q ≤ X^A` (new def). Files to read:
`Phase138SignedMoment.lean` (`nuFour`, `mainTermFour`, `PairsSumFour`,
`mainFour_le_sum_omegaFour`), `Phase167SecondMoment.lean`
(`CorrectedSecondMomentBoundFour` — diagonal/off-diagonal split to reuse),
`Phase129TailCount.lean` (`Φ_d` counting), `Phase170NotAvgCheb.lean`
(Mathlib PNT-AP usage).

---

## Idea 9 — Kummer remainder: census first, then averaged explicit formula over `ℓ`

**(1) Title.** Before attempting `KummerCharRemainder172`, test numerically
whether it is true as stated; if yes, the only plausible route is an
explicit formula summed over `ℓ` (Hecke `L`-functions over `ℚ(ζ_{2ℓ})`
with a density in the `ℓ`-aspect), since per-`ℓ` GRH bounds sum to
`≫ X`.

**(2) Description.** `kummerDev172` weights
`‖kummerCharSum169 X ℓ a E j‖` by `(2ℓ)⁻¹` and sums over
`levelRange169 X` (Phase 172). Per-`ℓ` GRH for
`ℚ(ζ_{2ℓ}, a^{1/2ℓ})` gives `|S_j(ℓ)| ≪ √X·log(X·cond_ℓ)` with
`log cond_ℓ ~ ℓ·log ℓ` (discriminant of a degree-`~ℓ²` field), and
`Σ_{ℓ≤√X log X} √X·ℓlogℓ ≫ X` — averaging over `ℓ` is essential, exactly
as in Bombieri–Vinogradov, but over Kummer fields whose conductors grow
with `ℓ`. The averaged explicit formula would sum
`Σ_{ℓ,j} Σ_{ρ ∈ Z(L_{ℓ,j})} X^β/|ρ|²` and needs a density
`Σ_{ℓ≤L} Σ_j N_{ℓ,j}(σ,T) ≪ (LT)^{A(1−σ)}` uniform in the degree aspect —
a log-free density in `ℓ` that does not currently exist in the literature
in this exact form (Hooley-type results are the closest classical
analogue). The `ℓ = 3` case is separately tractable: fixed field
`ℚ(ζ₃, ∛2)`, GRH-conditional Chebotarev error `O(√X log X)` — and per
LEADS_OBSTRUCTIONS L2 only `|Re S₁|` is needed there. **Gate (do first):**
extend the Phase 187 census (`research/phase187/computational/census_pairs.py`
pattern) to compute `Σ_ℓ kummerDev172 X ℓ k / (X/log²X)` for `k = 6, 10`,
`X ≤ 10⁶`; if the ratio grows, `KummerCharRemainder172` as stated is false
and the terminal master must be restated (e.g. with an `ℓ ≤ (log X)^A` cut
plus a new tail argument — note the trivial tail bound
`Σ_{ℓ>cut} X/(ℓ log X)` diverges like `X·loglog/log X`, so no cheap fix).

**(3) Why new.** Phase 169 names `KMNCharRemainder169` BDH-strength and
UC (unconditional) blocked on `(p,ℓ,a)`-joint coefficients; Phases
169–172 never test the Kummer sum numerically at scale, and no averaged
explicit-formula-over-`ℓ` formulation exists in the tree. The
second-moment-over-`ℓ` idea was checked during this survey and fails:
`Σ_j |S_j(ℓ)|²` expands to counts of pairs `(p,p')` with equal power-residue
values in *different* fields `𝔽_p, 𝔽_{p'}`, whose off-diagonal is main-term
size — recorded here to save a phase.

**(4) Expected impact.** Potentially the largest (it is the last analytic
hypothesis besides `SignedEquid`/`AbcPow10` in the live package), but
highest risk: it may be that `KummerCharRemainder172` is simply very strong
and the correct move is restating the master, which the census gate decides.

**(5) Effort.** **L** (census gate **S**; full route research-level).

**(6) Exact next concrete Lean step.** Census (Python, evidence only), then:

```lean
theorem kummer_dev_ratio_bound (k : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (∑ ℓ ∈ levelRange169 X, kummerDev172 X ℓ k) ≤ C * X / (Real.log X)^2
```

is exactly `KummerCharRemainder172 k` — i.e. first prove the `ℓ = 3`
smoothed version (`|Re S₁(3)|` only, LEADS_OBSTRUCTIONS L2) as a template:

```lean
theorem cubic_re_small (k : ℤ) (hk : k ≠ 0) :
    ∃ C X₀ : ℝ, ∀ X ≥ X₀,
      ‖(kummerCharSum169 X 3 4 (E4' 3 k) 1).re‖ ≤ C * X / Real.log X
```

(conditional on the fixed-field explicit formula for `ℚ(ζ₃,∛2)`; the
`Re`-only form is the L2 correction). Files to read:
`Phase172RemainderSplit.lean:123–190` (`apDev172`, `kummerDev172`,
`KummerCharRemainder172`, `levelCut172`), `Phase169AvgCheb.lean`
(`kummerCharSum169`, `powResidueVal169_spec`),
`Phase170NotAvgCheb.lean` (`CubicCharSumSmall170`, `splitM4_three_ge170`),
`research/phase187/computational/CENSUS_NOTES.md`.

---

## Idea 10 — Korobov–Vinogradov width via exponential sums (mostly superseded; residual value in `q`-uniformity)

**(1) Title.** The classical VK zero-free region
`1 − c/(log T)^{2/3}(log log T)^{1/3}` beats `1/log`, but after Idea 1 it
buys nothing for ζ; its only residual value is uniformity in `q` for
Dirichlet `L(1+it,χ)`.

**(2) Description.** VK bounds `ζ(1+it)` below via exponential-sum estimates
for `Σ_{n≤N} n^{it}` (Weyl–van der Corput); Mathlib has no van der Corput /
Weyl sum infrastructure (grep of the vendored tree: 0 hits for
`vanDerCorput|expSum`), so this is a from-scratch formalization of
exponential sums plus the VK contour bookkeeping. For ζ alone it is
strictly dominated by Idea 1 (S effort, `1/log` suffices for every recorded
balance: Phase 199 needs only `δ(T)·log X ≫ log T` at `T = (log X)^4`, and
Phase 173's obstruction was at width exponent `5/8`, i.e. polynomial —
already cured by Phase 197's `(log)²` width).

**(3) Why new.** Korobov/Vinogradov appear nowhere in the tree (grep: zero
hits); every width improvement went through interpolation/3-4-1
(Phases 151–158, 197). The idea is listed for completeness and to mark it
as *considered and deprioritized*, not as a recommendation.

**(4) Expected impact.** Low for the main goal after Idea 1. The one place
genuine VK strength matters is a `q`-uniform zero-free region for
`L(s,χ)` with `log q` in place of `log T` (Idea 6), where even `1/log(qT)`
width — which Idea 1's method gives — is already the standard input; VK
would only improve constants/exponents in the density.

**(5) Effort.** **L**.

**(6) Exact next concrete Lean step.** None recommended. If ever pursued,
the first brick is a van der Corput lemma
(`‖Σ_{n≤N} e(an/q + αn)‖ ≪ …`) in a new file, with Mathlib's
`Mathlib/Analysis/SpecialFunctions/` trig bounds (Phase 205's certified
sin/cos intervals are *not* a substitute). Files that show why it is
unnecessary: `Phase173PsiRate.lean:51–63` (obstruction at `β = 5/8` only),
`Phase197LogSqZFR.lean` header (balance closes already at `(log)²` width).

---

## Best three

1. **Idea 1 (sharpen `log² → log`).** S effort, no new analysis, discharges
   `SharpWidth173` — the named Wall-1 input — through assembly code that
   already exists. Do this first; it also fixes the exact statement shape
   that Ideas 2, 6, 7 consume.
2. **Idea 2 (vertical `L¹` bound from regularized partial fractions).**
   M effort, reuses the Phase 199/200 assembly verbatim, and is the
   shortest path to unconditional `psiRate173` (gap G1) — hence to
   `APDevSmallHyp172` via Idea 5. Idea 3 is the insurance policy if the
   Tonelli/regrouping formalization resists.
3. **Idea 5's empty-primitive-groups lemma.** S effort, unconditional,
   settles the L1/L11 conflict in the record and unblocks the
   `APDevSmall` assembly (`APDevSmallHyp172_of_graded183`) the moment
   `psiRate173` (Idea 2) and `BVChi166` (Idea 6) land. Do it in parallel
   with Idea 1.

**Suggested sequencing:** Ideas 1 + 5-lemma (one small phase) → Idea 2
(ψ-rate) → Idea 7 pilot → Idea 6 (BV) → Idea 5 assembly → Idea 8 milestone
(census/pair-count test) → Idea 9 census before any Kummer formalization.
Idea 4 is a parallel backup for the ψ-rate; Idea 10 is not recommended.
