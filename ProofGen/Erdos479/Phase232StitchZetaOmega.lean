module

public import ProofGen.Erdos479.Phase231LChi3Hadamard
public import ProofGen.Erdos479.Phase227CubicPsiRate
public import ProofGen.Erdos479.Phase197LogSqZFR

/-!
# Erdős Problem 479: Phase 232 — stitching the `ζ_{ℚ(ω)}` zero-free region,
# and the exact (non-)reduction to the cubic Hecke character `ψ`

## 1. The stitched `ζ_{ℚ(ω)}` theorem (§2, Tier B conditional)

Phase 230 proved, on `Re s > 1/2`,
`zetaExtension (CyclotomicField 3 ℚ) κ s
  = riemannZeta₁ s * DirichletCharacter.LFunction chi3Dir226 s`
(`zetaExtension_three_eq230`, Phase230 Tier A), and the combined width
`exists_zetaOmega_ne_zero_log_width230` conditional on the single named
principal part `PrincipalPartChi230 Kc` (`∃ Kc ≥ 0`). Phase 231 packages that
principal part's analytic origin: the completed function `XiChi231`, its
log-derivative bridge, the growth theorem from the strip bound, and

* `HadamardXiChi231` (Phase231 §6): the partial-fraction identity for
  `logDeriv XiChi231` with a summable zero sum — **alone insufficient** for
  the principal part, because it contains no bound on the rest (the
  non-distinguished zero sum, the `w₀/ρ₀` term, `a`, and the digamma term);
* `HadamardRest231` (Phase231 §6): `HadamardXiChi231`'s data **plus** exactly
  that rest bound `≥ -Kc·log(|t|+2)`. Phase 231 proves
  `principalPartChi230_of_hadamard231 : HadamardRest231 →
  ∃ Kc ≥ 0, PrincipalPartChi230 Kc`;
* `StripBoundL231` (Phase231 §5): the polynomial strip bound for `L(s,χ₃)`,
  from which `exists_XiChi231_growth_of_strip231` proves the full
  `exp(O(r log r))` growth of `XiChi231` needed upstream for Jensen/Hadamard.

**Correction to the naive named set.** The pair
(`HadamardXiChi231`, `StripBoundL231`) does *not* logically imply
`PrincipalPartChi230`: the Phase 231 proof consumes the rest bound
(`hrest`, Phase231:932-941, 1025-1028), which is not a conjunct of either.
The smallest named set that closes the stitch is therefore the single
proposition `HadamardRest231` (which *contains* `HadamardXiChi231`'s data;
§2 proves the projection). `StripBoundL231` stays in the bundled headline
(`exists_zetaOmega_ne_zero_log_width232_of_named`) because it is the named
upstream input for the growth that a future proof of `HadamardRest231`
(Jensen count → Hadamard product → Phase 196-type rest estimate, the
Phase 181/194/196 pattern) will consume; once `HadamardRest231` is assumed,
the implication itself does not consume it (stated separately as
`exists_zetaOmega_ne_zero_log_width232_of_hadamardRest`).

The `ζ`-factor needs no named input: the Phase 219 sharp width
`exists_sharpWidth173_unconditional219` is unconditional (restated §1), and
its `c/(log)²` consequence is Phase 197
`exists_riemannZeta_ne_zero_log_sq197` (restated §1). The `1/log` (not
`log²`) form for `ζ_{ℚ(ω)}` is the combination: sharp `ζ` (Phase 219) times
conditional `1/log` for `L(s,χ₃)` (Phase 230 §4, from `HadamardRest231`).

**Headline (§2).** Assuming `HadamardRest231` and `StripBoundL231` (both
named, OPEN), there are `c > 0`, `κ > 0` with
`zetaExtension (CyclotomicField 3 ℚ) κ s ≠ 0` for `|Im s| ≥ 2`,
`Re s ≥ 1 - c/log(|Im s|+2)`, together with `HadamardXiChi231` and the
`XiChi231` growth bound as explicit conjuncts. The conclusion is about the
Phase 79 continuation `zetaExtension`, not Mathlib's `dedekindZeta`
`LSeries` (junk/`0` off `Re s > 1`; Phase 230 header).

## 2. The cubic character over `ℚ(ω)`: why `ζ_{ℚ(ω)}` does not reach it (§§3–4)

The ℓ = 3 Kummer sum is governed by the *cubic* ray-class character `ψ`
over `K₃ = ℚ(ω)` (Phase 226 `CubicHeckePsiRate226`, Phase 227
`CubicThetaCorrespondence227`), not by `χ₃` over `ℚ`. The two characters
are separated already at `p = 7` (proved §4):
`χ₃(7) = 1` while the cubic value `z₇(4) = powResidueValC220 7 3 4 ≠ 1`
(Phase 226). So a zero-free region for `ζ_{K₃} = ζ·L(χ₃)` — whose
characters are trivial and `χ₃` — cannot separate the `ω`/`ω²` sectors of
the cubic sum, and a fortiori gives no bound for it. (Algebraically:
`ψ̄ = ψ²`, but `L(s,ψ)·L(s,ψ̄) = L(s,ψ)·L(s,ψ²)` is the degree-2-over-`ℚ`
(induced/theta) object attached to `ψ`; it is neither `ζ_{K₃}` nor
`L(s,χ₃)`, and its zeros are not controlled by theirs.)

Mathlib's Hecke API (`Mathlib/NumberTheory/NumberField/HeckeLFunction.lean`,
134 lines) ends at the definitions `HeckeCharacter.LFunction` (an
`ArithmeticFunction ℂ`, `:125`) and `HeckeCharacter.LSeries s` (`:129`):
the Dirichlet series on `Re s > 1`, with **no analytic continuation, no
functional equation, no Hadamard product, and no nonvanishing** — hence a
`1/log` region for `L(s,ψ)` cannot even be stated about the `LSeries`
(junk off its summability range) without first naming a continuation.
§3 therefore states the exact reduction abstractly, for an arbitrary
candidate continuation `Lf : ℂ → ℂ` with principal companion `Lf0`:

* `HeckePrincipalPart232 Lf Kc`: the Phase 230 principal-part shape for `Lf`;
* `ne_zero_of_hecke_principal232` (Tier A conditional): principal part +
  additive 3-4-1 + `σ`-term + third slot for `Lf0` + nonvanishing on
  `Re ≥ 1` ⇒ `Lf ≠ 0` in the `1 - δ/(6·log)` region (the Phase 219/230
  arithmetic, replayed verbatim);
* `CubicPsiPackage232 χ`: agreement of `Lf` with Mathlib's Hecke `LSeries`
  on `Re s > 1`, plus the four analytic slots above. **Every conjunct is
  OPEN/absent today:** the continuation `Lf` itself (no Hecke continuation
  in Mathlib or the tree), its Hadamard product for the degree-2 completed
  `Ξ_ψ` (Phase 228 K1–K4 replayed for a Hecke `L`-function), the additive
  3-4-1 (needs the Hecke Euler-product log-derivative identity), and the
  principal companion's third slot (for `Lf0 =` principal character over
  `K₃`, i.e. the `ζ_{K₃}` continuation, this is Phase 228 `ThirdSlot228`;
  the `σ`-slot is discharged per-field by Phase 228 `exists_sigmaTerm228`).

Even with a `1/log` region for `L(s,ψ)`, a rate for `CubicHeckePsiRate226`
would still need the Perron layer for Hecke `L`-functions (vertical and
horizontal log-derivative bounds; the tree's Perron machinery is
`riemannZeta`-specific, Phases 199–200, 226 §5) *and* the sector
identification of Phase 227 §5: proved there (§4 wrap here) that
`CubicHeckePsiRate226 4` follows from `CubicReciprocityHyp224` +
`Form27SectorRate227` (real part) + `CubicImSectorRate227` (imaginary
part) — the two ray-class sector rates that neither `χ₃` nor `ζ_{K₃}`
sees (Phase 230 header, Phase 227 §5).

## Tiers

* **Tier A (proved):** §1 (sharp width and `log²` width for `ζ`, wraps of
  Phases 219/197), §2 identity `zetaExtension = ζ₁·L(χ₃)` at `θ = 1/2`
  (wrap of Phase 230), the projection `HadamardRest231 → HadamardXiChi231`,
  the generic Hecke assembly arithmetic (§3), the `p = 7` separation (§4).
* **Tier B (named, OPEN):** `HadamardRest231`, `StripBoundL231` (Phase 231);
  `CubicPsiPackage232` (§3) with its slots itemised above;
  `CubicReciprocityHyp224`, `Form27SectorRate227`, `CubicImSectorRate227`
  (Phase 227, via the §4 wrap).
* **Tier C (analysis):** this header. No unconditional `ζ_{ℚ(ω)}` width and
  no cubic-sector rate is claimed; Erdős 479 remains open.

No `sorry`/`admit`/`native_decide`/custom axiom is used.
-/

set_option linter.style.setOption false
set_option linter.style.openClassical false

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter
open scoped NumberField Topology

/-! ## 1. The `ζ` factor: unconditional sharp and `log²` widths (Tier A wraps) -/

/-- **Unconditional sharp width for `ζ` (Phase 232 wrap of Phase 219):**
`∃ c₂ > 0, SharpWidth173 c₂`, i.e. `ζ s ≠ 0` for `|Im s| ≥ 2`,
`Re s ≥ 1 - c₂/log(|Im s|+2)`. This is the `ζ`-factor input of the stitch;
it is proved in the tree (`exists_sharpWidth173_unconditional219`). -/
theorem sharpWidth_riemannZeta232 :
    ∃ c2 : ℝ, 0 < c2 ∧ SharpWidth173 c2 :=
  exists_sharpWidth173_unconditional219

/-- **`c/(log)²` width for `ζ` (Phase 232 wrap of Phase 197):** there is
`c > 0` with `ζ s ≠ 0` for `|Im s| ≥ 2`,
`Re s ≥ 1 - c/(log(|Im s|+2))²` (`exists_riemannZeta_ne_zero_log_sq197`).
The stitch uses the stronger `1/log` form above; the `log²` form is the
Phase 197 headline and is recorded for comparison with the task brief. -/
theorem riemannZeta_ne_zero_log_sq232 :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re → riemannZeta s ≠ 0 :=
  exists_riemannZeta_ne_zero_log_sq197

/-! ## 2. The stitched `ζ_{ℚ(ω)}` zero-free region (Tier B conditional)

`zetaExtension_three_eq230` (Phase 230) factorises the continuation as
`ζ₁·L(χ₃)` on `Re s > 1/2`; §1 excludes `ζ`-zeros unconditionally
(Phase 219), Phase 230 §4 excludes `L(χ₃)`-zeros conditionally on
`PrincipalPartChi230`, and Phase 231 derives that principal part from
`HadamardRest231`. The theorems below are the end-to-end stitch with the
named inputs explicit. -/

/-- **`HadamardRest231` projects to `HadamardXiChi231` (Phase 232, proved):**
the rest package contains the Hadamard data as its first components
(Phase231:924-931), so the named set `{HadamardRest231}` already includes
`HadamardXiChi231`; the converse is false without the rest bound (header). -/
theorem hadamardXiChi231_of_hadamardRest231 (h : HadamardRest231) :
    HadamardXiChi231 := by
  obtain ⟨Ω, ρ, w, a, _Kc, _hKc, hzero, hwge, hcomplete, hformula, hsumm, _hrest⟩ := h
  exact ⟨Ω, ρ, w, a, hzero, hwge, hcomplete, hformula, hsumm⟩

/-- **Factorisation of the continued `ζ_{ℚ(ω)}` at `θ = 1/2` (Phase 232,
Tier A wrap of Phase 230 with the Phase 90 counting constants made
explicit):** there are `κ > 0`, `C ≥ 0` with the counting bound at
`θ = 1/2` and `zetaExtension (CyclotomicField 3 ℚ) κ s
= riemannZeta₁ s * LFunction chi3Dir226 s` for `1/2 < Re s`. -/
theorem zetaExtension_three_factor232 :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧
      (∀ x : ℝ, 1 ≤ x →
        |(idealSummatory (CyclotomicField 3 ℚ) x) - κ * x| ≤ C * x ^ ((1 : ℝ) / 2)) ∧
      ∀ {s : ℂ}, (1 : ℝ) / 2 < s.re →
        zetaExtension (CyclotomicField 3 ℚ) κ s =
          riemannZeta₁ s * DirichletCharacter.LFunction chi3Dir226 s := by
  obtain ⟨κ, hκ, C, hC, hbound⟩ :=
    idealCountingHyp_proved (K := CyclotomicField 3 ℚ)
  rw [finrank_three226] at hbound
  norm_num at hbound
  refine ⟨κ, C, hκ, hC, hbound, fun {s} hs => ?_⟩
  exact zetaExtension_three_eq230 (by norm_num) hκ.le hC hbound hs

/-- **Conditional `1/log` width for `L(s, χ₃)` from `HadamardRest231`
(Phase 232, Tier B):** the Phase 231 derivation
`principalPartChi230_of_hadamard231` feeds Phase 230's
`exists_Lchi3_zfr_of_principal230`. This is the `L(χ₃)`-factor input of
the stitch; `HadamardRest231` is OPEN (named in Phase 231). -/
theorem exists_Lchi3_ne_zero_log_width232_of_hadamardRest
    (hH : HadamardRest231) :
    ∃ c : ℝ, 0 < c ∧ ∀ {s : ℂ}, 2 ≤ |s.im| →
      1 - c / Real.log (|s.im| + 2) ≤ s.re →
      DirichletCharacter.LFunction chi3Dir226 s ≠ 0 :=
  exists_Lchi3_zfr_of_principal230 (principalPartChi230_of_hadamard231 hH)

/-- **Stitched `1/log` width for `ζ_{ℚ(ω)}` from `PrincipalPartChi230`
(Phase 232 wrap of Phase 230):** assuming the Phase 230 principal part
(OPEN), there are `c > 0`, `κ > 0` with `zetaExtension (CyclotomicField 3 ℚ)
κ s ≠ 0` for `|Im s| ≥ 2`, `Re s ≥ 1 - c/log(|Im s|+2)`. The `ζ`-factor is
the unconditional Phase 219 sharp width (§1). -/
theorem exists_zetaOmega_ne_zero_log_width232_of_principal230
    (hZ : ∃ Kc : ℝ, 0 ≤ Kc ∧ PrincipalPartChi230 Kc) :
    ∃ c : ℝ, 0 < c ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / Real.log (|s.im| + 2) ≤ s.re →
      zetaExtension (CyclotomicField 3 ℚ) κ s ≠ 0 :=
  exists_zetaOmega_ne_zero_log_width230 hZ

/-- **Stitched `1/log` width for `ζ_{ℚ(ω)}` — smallest logical named set
(Phase 232, Tier B conditional on `HadamardRest231` only):** there are
`c > 0`, `κ > 0` (the Phase 90 counting constant) with
`zetaExtension (CyclotomicField 3 ℚ) κ s ≠ 0` for `|Im s| ≥ 2`,
`Re s ≥ 1 - c/log(|Im s|+2)`. Chain: `HadamardRest231`
⇒ `PrincipalPartChi230 Kc` (Phase 231) ⇒ Phase 230 stitch against the
unconditional Phase 219 sharp width for `ζ`. `StripBoundL231` is *not*
consumed by this implication (see the bundled form below and the header). -/
theorem exists_zetaOmega_ne_zero_log_width232_of_hadamardRest
    (hH : HadamardRest231) :
    ∃ c : ℝ, 0 < c ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / Real.log (|s.im| + 2) ≤ s.re →
      zetaExtension (CyclotomicField 3 ℚ) κ s ≠ 0 :=
  exists_zetaOmega_ne_zero_log_width232_of_principal230
    (principalPartChi230_of_hadamard231 hH)

/-- **Bundled headline (Phase 232, Tier B):** assuming the two named
Phase 231 inputs `HadamardRest231` (→ `HadamardXiChi231` + principal part)
and `StripBoundL231` (→ full `XiChi231` growth), the conclusion packages
all three outputs: `HadamardXiChi231`, the growth
`‖XiChi231 s‖ ≤ exp(A + B·(‖s‖+2)·log(‖s‖+2))`, and the stitched `1/log`
zero-free region for the continued `ζ_{ℚ(ω)}`. This is the end-to-end
statement with the exact named hypotheses; no input beyond the two named
propositions (and the proved Phases 219/230/231 chain) is used. -/
theorem exists_zetaOmega_ne_zero_log_width232_of_named
    (hH : HadamardRest231) (hStrip : StripBoundL231) :
    HadamardXiChi231 ∧
    (∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s : ℂ,
      ‖XiChi231 s‖ ≤ Real.exp (A + B * (‖s‖ + 2) * Real.log (‖s‖ + 2))) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / Real.log (|s.im| + 2) ≤ s.re →
      zetaExtension (CyclotomicField 3 ℚ) κ s ≠ 0) :=
  ⟨hadamardXiChi231_of_hadamardRest231 hH,
    exists_XiChi231_growth_of_strip231 hStrip,
    exists_zetaOmega_ne_zero_log_width232_of_hadamardRest hH⟩

/-! ## 3. The cubic Hecke `L`-function: exact generic reduction (Tier B named)

For an arbitrary candidate continuation `Lf : ℂ → ℂ` of a Hecke `L`-function
over `ℚ(ω)` (e.g. of the cubic character `ψ`), with principal companion
`Lf0`, the Phase 219/230 assembly arithmetic replays verbatim: principal
part for `Lf`, additive 3-4-1 across `(Lf0, Lf, Lf0)`, `σ`-term and third
slot for `Lf0`. Mathlib's Hecke `LSeries` (§header) supplies none of these
slots; `CubicPsiPackage232` names them together with the agreement on
`Re s > 1`. -/

/-- Mathlib's Hecke `L`-series of `χ` over `ℚ(ω)` (Phase 232 wrapper):
`NumberField.HeckeCharacter.LSeries χ s`, the `LSeries` of the Euler-product
`ArithmeticFunction` (`HeckeLFunction.lean:125,129`). On `Re s > 1` this is
the Euler product over places; off that range it is the junk `tsum` — no
continuation is asserted (header §2). -/
noncomputable def cubicHeckeLSeries232
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ))
      (CyclotomicField 3 ℚ)) (s : ℂ) : ℂ :=
  NumberField.HeckeCharacter.LSeries χ s

/-- **Principal part for a candidate Hecke continuation `Lf` (Phase 232,
Tier B shape):** the `PrincipalPartChi230` shape with `Lf` in place of
`L(s,χ₃)`. For `Lf` = continuation of `L(s,ψ)` this is the output of a
Hadamard factorisation of the degree-2 completed `Ξ_ψ` with a rest bound
(Phase 228 K1–K5 replayed for a Hecke `L`-function); absent today. -/
def HeckePrincipalPart232 (Lf : ℂ → ℂ) (Kc : ℝ) : Prop :=
  ∀ (β t σ : ℝ), 2 ≤ |t| →
    Lf ((β : ℂ) + (t : ℂ) * Complex.I) = 0 → β < 1 → β < σ →
    1 < σ → σ ≤ 2 → σ - 1 ≤ 1 / (2 * Real.log (|t| + 2)) →
    (deriv Lf ((σ : ℂ) + (t : ℂ) * Complex.I) /
      Lf ((σ : ℂ) + (t : ℂ) * Complex.I)).re
      ≥ 1 / (σ - β) - Kc * Real.log (|t| + 2)

/-- **Generic conditional `1/log` width (Phase 232, Tier A arithmetic):**
for arbitrary `Lf Lf0 : ℂ → ℂ`, assuming nonvanishing of `Lf` on `Re ≥ 1`,
the principal part `HeckePrincipalPart232 Lf Kc`, the additive 3-4-1
`3·Re(-Lf0'/Lf0)(σ) + 4·Re(-Lf'/Lf)(σ+it) + Re(-Lf0'/Lf0)(σ+2it) ≥ 0`, the
`σ`-term for `Lf0`, and the third slot for `Lf0`, then `Lf s ≠ 0` for
`|Im s| ≥ 2`, `Re s ≥ 1 - delta177 C₁ Kc B/(6·log(|Im s|+2))`. This is
Phase 230's `Lchi3_ne_zero_of_principal230` proof with the concrete
`L(s,χ₃)`/`L₀` replaced by `Lf`/`Lf0`; no analytic input about `Lf` is
hidden — every slot is an explicit hypothesis. -/
theorem ne_zero_of_hecke_principal232
    {Lf Lf0 : ℂ → ℂ} {Kc B C₁ : ℝ} (hB : 0 ≤ B) (hKc : 0 ≤ Kc) (hC₁ : 0 ≤ C₁)
    (hne : ∀ s : ℂ, 1 ≤ s.re → Lf s ≠ 0)
    (hZ : HeckePrincipalPart232 Lf Kc)
    (hadd : ∀ (σ : ℝ), 1 < σ → ∀ t : ℝ,
      0 ≤ 3 * (-(deriv Lf0 (σ : ℂ) / Lf0 (σ : ℂ))).re
        + 4 * (-(deriv Lf ((σ : ℂ) + (t : ℂ) * Complex.I) /
            Lf ((σ : ℂ) + (t : ℂ) * Complex.I))).re
        + (-(deriv Lf0 ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) /
            Lf0 ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I))).re)
    (hthird : ∀ (σ t : ℝ), 1 < σ → σ ≤ 2 → 2 ≤ |t| →
      (-(deriv Lf0 ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) /
          Lf0 ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I))).re
        ≤ B * Real.log (|t| + 2))
    (hsigma : ∀ σ : ℝ, 1 < σ → σ ≤ 3 / 2 →
      (-(deriv Lf0 (σ : ℂ) / Lf0 (σ : ℂ))).re ≤ 1 / (σ - 1) + C₁)
    {s : ℂ} (ht : 2 ≤ |s.im|)
    (hreg : 1 - delta177 C₁ Kc B / 6 / Real.log (|s.im| + 2) ≤ s.re) :
    Lf s ≠ 0 := by
  rcases lt_or_ge s.re 1 with hlt | hge
  · intro hz
    set β : ℝ := s.re with hβdef
    set t : ℝ := s.im with htdef
    set L : ℝ := Real.log (|t| + 2) with hLdef
    have hβlt : β < 1 := by rw [hβdef]; exact hlt
    have ht' : 2 ≤ |t| := by rw [htdef]; exact ht
    have hL1 : 1 < L := by
      rw [hLdef]
      rw [Real.lt_log_iff_exp_lt (by linarith [ht'] : (0 : ℝ) < |t| + 2)]
      have h1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
      linarith
    have hLpos : (0 : ℝ) < L := by linarith
    set δ : ℝ := delta177 C₁ Kc B with hδdef
    have hδpos : 0 < δ := delta177_pos hC₁ hKc hB
    have hδhalf : δ ≤ 1 / 2 := delta177_le_half C₁ Kc B
    have hδ27 : (3 * C₁ + 4 * Kc + 2 * B) * δ < 3 / 7 :=
      delta177_mul_lt hC₁ hKc hB
    set σ : ℝ := 1 + δ / L with hσdef
    have hσ1 : 1 < σ := by
      have : 0 < δ / L := div_pos hδpos hLpos
      rw [hσdef]; linarith
    have hσ32 : σ ≤ 3 / 2 := by
      have hdiv : δ / L ≤ 1 / 2 := by
        rw [div_le_iff₀ hLpos]
        nlinarith [hδhalf, hL1.le]
      rw [hσdef]; linarith
    have hσ2 : σ ≤ 2 := by linarith
    have hη : 0 ≤ 1 - β := by linarith
    have hreg' : 1 - δ / (6 * L) ≤ β := by
      have e : δ / 6 / Real.log (|s.im| + 2) = δ / (6 * L) := by
        rw [hLdef, htdef]
        field_simp
      rw [hδdef] at hreg
      rwa [e] at hreg
    have hηsmall : 1 - β ≤ δ / (6 * L) := by linarith
    have hδ₁ : 0 ≤ (1 - β) * L := mul_nonneg hη hLpos.le
    have h6 : 6 * ((1 - β) * L) ≤ δ := by
      have h := mul_le_mul_of_nonneg_right hηsmall hLpos.le
      have e : δ / (6 * L) * L = δ / 6 := by field_simp
      rw [e] at h
      nlinarith
    have hs_eq : s = (β : ℂ) + (t : ℂ) * Complex.I := by
      rw [hβdef, htdef]
      exact (Complex.re_add_im s).symm
    have hzβ : Lf ((β : ℂ) + (t : ℂ) * Complex.I) = 0 := by
      rw [← hs_eq]; exact hz
    have hβσ : β < σ := by rw [hσdef]; linarith
    have hadd' := hadd σ hσ1 t
    have hA' : (-(deriv Lf0 (σ : ℂ) / Lf0 (σ : ℂ))).re
        ≤ 1 / (σ - 1) + C₁ := hsigma σ hσ1 hσ32
    have hσm1 : σ - 1 = δ / L := by rw [hσdef]; ring
    have hB' : (-(deriv Lf ((σ : ℂ) + (t : ℂ) * Complex.I) /
          Lf ((σ : ℂ) + (t : ℂ) * Complex.I))).re
        ≤ -(1 / (σ - β)) + Kc * L := by
      have hZ' := hZ β t σ ht' hzβ hβlt hβσ hσ1 hσ2 (by
        rw [hσm1, ← hLdef]
        have h2 : δ / L ≤ (1 / 2) / L := by gcongr
        have h3 : (1 : ℝ) / 2 / L = 1 / (2 * L) := by ring
        linarith)
      rw [← hLdef] at hZ'
      have h1 : -(deriv Lf ((σ : ℂ) + (t : ℂ) * Complex.I) /
            Lf ((σ : ℂ) + (t : ℂ) * Complex.I)).re
          ≤ -(1 / (σ - β) - Kc * L) := by linarith
      have h2 : -(1 / (σ - β) - Kc * L) = -(1 / (σ - β)) + Kc * L := by ring
      rw [Complex.neg_re]
      linarith
    have hC' : (-(deriv Lf0 ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) /
          Lf0 ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I))).re ≤ B * L := by
      have h := hthird σ t hσ1 hσ2 ht'
      rwa [← hLdef] at h
    have hcomb : 4 * (1 / (σ - β)) ≤ 3 * (1 / (σ - 1) + C₁)
        + 4 * (Kc * L) + B * L := by
      nlinarith [hadd', hA', hB', hC']
    have hσmβ : σ - β = (δ + (1 - β) * L) / L := by
      rw [hσdef]; field_simp; ring
    have hCL : (3 * C₁ + 4 * Kc * L + B * L) * δ < (3 / 7) * L := by
      have h1 : (3 * C₁ + 4 * Kc * L + B * L) * δ
          ≤ ((3 * C₁ + 4 * Kc + 2 * B) * δ) * L := by
        nlinarith [hL1.le, mul_nonneg hC₁ hδpos.le, mul_nonneg hKc hδpos.le,
          mul_nonneg hB hδpos.le]
      have h2 : ((3 * C₁ + 4 * Kc + 2 * B) * δ) * L < (3 / 7) * L :=
        mul_lt_mul_of_pos_right hδ27 hLpos
      linarith
    have hfinal : 4 * L / (δ + (1 - β) * L)
        ≤ 3 * L / δ + (3 * C₁ + 4 * Kc * L + B * L) := by
      have h2 : 4 * (1 / (σ - β))
          ≤ 3 * (1 / (σ - 1)) + (3 * C₁ + 4 * Kc * L + B * L) := by
        linarith [hcomb]
      rw [hσm1, hσmβ] at h2
      have e1 : (1 : ℝ) / ((δ + (1 - β) * L) / L) = L / (δ + (1 - β) * L) := by
        field_simp
      have e2 : (1 : ℝ) / (δ / L) = L / δ := by field_simp
      rw [e1, e2] at h2
      calc 4 * L / (δ + (1 - β) * L) = 4 * (L / (δ + (1 - β) * L)) := by ring
        _ ≤ 3 * (L / δ) + (3 * C₁ + 4 * Kc * L + B * L) := h2
        _ = 3 * L / δ + (3 * C₁ + 4 * Kc * L + B * L) := by ring
    exact four_div_lt_three_div_add hδpos hδ₁ h6 hL1.le hCL hfinal
  · exact hne s hge

/-- **Existential generic `1/log` width (Phase 232, Tier A conditional):**
the `∃ c > 0` form of `ne_zero_of_hecke_principal232`, for arbitrary
`Lf Lf0` satisfying its slots. -/
theorem exists_hecke_log_width232
    {Lf Lf0 : ℂ → ℂ} {Kc B C₁ : ℝ} (hB : 0 ≤ B) (hKc : 0 ≤ Kc) (hC₁ : 0 ≤ C₁)
    (hne : ∀ s : ℂ, 1 ≤ s.re → Lf s ≠ 0)
    (hZ : HeckePrincipalPart232 Lf Kc)
    (hadd : ∀ (σ : ℝ), 1 < σ → ∀ t : ℝ,
      0 ≤ 3 * (-(deriv Lf0 (σ : ℂ) / Lf0 (σ : ℂ))).re
        + 4 * (-(deriv Lf ((σ : ℂ) + (t : ℂ) * Complex.I) /
            Lf ((σ : ℂ) + (t : ℂ) * Complex.I))).re
        + (-(deriv Lf0 ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) /
            Lf0 ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I))).re)
    (hthird : ∀ (σ t : ℝ), 1 < σ → σ ≤ 2 → 2 ≤ |t| →
      (-(deriv Lf0 ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) /
          Lf0 ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I))).re
        ≤ B * Real.log (|t| + 2))
    (hsigma : ∀ σ : ℝ, 1 < σ → σ ≤ 3 / 2 →
      (-(deriv Lf0 (σ : ℂ) / Lf0 (σ : ℂ))).re ≤ 1 / (σ - 1) + C₁) :
    ∃ c : ℝ, 0 < c ∧ ∀ {s : ℂ}, 2 ≤ |s.im| →
      1 - c / Real.log (|s.im| + 2) ≤ s.re → Lf s ≠ 0 := by
  have hδpos : 0 < delta177 C₁ Kc B := delta177_pos hC₁ hKc hB
  refine ⟨delta177 C₁ Kc B / 6, div_pos hδpos (by norm_num), ?_⟩
  intro s ht hreg
  exact ne_zero_of_hecke_principal232 hB hKc hC₁ hne hZ hadd hthird hsigma ht hreg

/-- **The cubic-`ψ` analytic package (Phase 232, Tier B, OPEN):** a candidate
continuation `Lf` of `L(s,ψ)` agreeing with Mathlib's Hecke `LSeries` on
`Re s > 1`, nonvanishing on `Re ≥ 1`, with principal part, additive 3-4-1
(principal companion `Lf0`), third slot and `σ`-term for `Lf0`. Every
conjunct is absent today (header §2): no Hecke continuation, Hadamard
product for `Ξ_ψ`, Euler-product log-derivative identity, or `ζ_{K₃}`
third slot (`ThirdSlot228`) exists in Mathlib or the tree. -/
def CubicPsiPackage232
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ))
      (CyclotomicField 3 ℚ)) : Prop :=
  ∃ (Lf Lf0 : ℂ → ℂ) (Kc B C₁ : ℝ),
    0 ≤ Kc ∧ 0 ≤ B ∧ 0 ≤ C₁ ∧
    (∀ s : ℂ, 1 < s.re → Lf s = cubicHeckeLSeries232 χ s) ∧
    (∀ s : ℂ, 1 ≤ s.re → Lf s ≠ 0) ∧
    HeckePrincipalPart232 Lf Kc ∧
    (∀ (σ : ℝ), 1 < σ → ∀ t : ℝ,
      0 ≤ 3 * (-(deriv Lf0 (σ : ℂ) / Lf0 (σ : ℂ))).re
        + 4 * (-(deriv Lf ((σ : ℂ) + (t : ℂ) * Complex.I) /
            Lf ((σ : ℂ) + (t : ℂ) * Complex.I))).re
        + (-(deriv Lf0 ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) /
            Lf0 ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I))).re) ∧
    (∀ (σ t : ℝ), 1 < σ → σ ≤ 2 → 2 ≤ |t| →
      (-(deriv Lf0 ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) /
          Lf0 ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I))).re
        ≤ B * Real.log (|t| + 2)) ∧
    (∀ σ : ℝ, 1 < σ → σ ≤ 3 / 2 →
      (-(deriv Lf0 (σ : ℂ) / Lf0 (σ : ℂ))).re ≤ 1 / (σ - 1) + C₁)

/-- **`1/log` region for `L(s,ψ)` from its package (Phase 232, Tier B
conditional):** `CubicPsiPackage232 χ` (OPEN, above) gives a continuation
`Lf` agreeing with the Hecke `LSeries` on `Re s > 1` and a `c > 0` with
`Lf s ≠ 0` for `|Im s| ≥ 2`, `Re s ≥ 1 - c/log(|Im s|+2)`. This is the
exact reduction: the remaining content is precisely the package's slots
(continuation, `Ξ_ψ` Hadamard/principal part, additive 3-4-1, companion
third slot); the `ζ_{ℚ(ω)}` region of §2 supplies none of them. -/
theorem exists_cubicPsi_log_width232_of_package
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField 3 ℚ))
      (CyclotomicField 3 ℚ))
    (h : CubicPsiPackage232 χ) :
    ∃ Lf : ℂ → ℂ, (∀ s : ℂ, 1 < s.re → Lf s = cubicHeckeLSeries232 χ s) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ {s : ℂ}, 2 ≤ |s.im| →
        1 - c / Real.log (|s.im| + 2) ≤ s.re → Lf s ≠ 0 := by
  obtain ⟨Lf, Lf0, Kc, B, C₁, hKc, hB, hC₁, hagree, hne, hZ, hadd, hthird, hsigma⟩ := h
  exact ⟨Lf, hagree,
    exists_hecke_log_width232 hB hKc hC₁ hne hZ hadd hthird hsigma⟩

/-! ## 4. Separation witness and the sector-rate reduction (Tier A wraps) -/

/-- **`χ₃` does not separate the cubic sectors at `p = 7` (Phase 232 wrap
of Phase 226):** `χ₃(7) = 1` but the canonical cubic value
`powResidueValC220 7 3 4 ≠ 1`. Hence no quantity factoring through
`ζ·L(χ₃)` (in particular the `ζ_{ℚ(ω)}` region of §2 and the Dedekind
`ψ_{K₃}`/`θSplit` rates of Phase 226 §5) can detect the cubic `ω`/`ω²`
sectors: the `p = 7` term of the cubic sum is invisible to them. -/
theorem chi3_seven_does_not_separate_cubic232 :
    chi3Dir226 ((7 : ℕ) : ZMod 3) = 1 ∧ powResidueValC220 7 3 (4 : ℤ) ≠ 1 :=
  ⟨chi3Dir226_seven, powResidueValC220_three_four_ne_one_at_seven226⟩

/-- **`CubicHeckePsiRate226 4` from the sector rates (Phase 232 wrap of
Phase 227 §5):** under cubic reciprocity (`CubicReciprocityHyp224`, OPEN)
and the two named sector rates `Form27SectorRate227` (real part) and
`CubicImSectorRate227` (imaginary part), both OPEN ray-class prime-ideal
rates over `ℚ(ω)`, the `log p`-weighted cubic Hecke sum at `a = 4` is
`O(X/(log X)²)`. This is the level at which the Kummer `ℓ = 3` sum lives:
a `1/log` region for `L(s,ψ)` (§3) is necessary input to any Perron proof
of these rates but does not by itself imply them (header §2). -/
theorem cubicHeckePsiRate226_four_of_sectorRates232
    (hrec : CubicReciprocityHyp224) (hF : Form27SectorRate227)
    (hI : CubicImSectorRate227) : CubicHeckePsiRate226 4 :=
  cubicHeckePsiRate226_four_of_sector227 hrec hF hI

end ProofGen.Erdos479
