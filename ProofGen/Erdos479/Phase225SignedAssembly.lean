module

public import ProofGen.Erdos479.Phase223Orthogonality
public import ProofGen.Erdos479.Phase222Tranches
public import ProofGen.Erdos479.Phase222BDH
public import ProofGen.Erdos479.Phase224SingleDPieces
public import ProofGen.Erdos479.Phase224CubicReciprocity
public import ProofGen.Erdos479.Phase224HeckeUniform
public import ProofGen.Erdos479.Phase223SmallTranche

/-!
# Erdős Problem 479: Phase 225 — Signed assembly: the minimal named input

## Headline (Tier A)

The old dyadic input `DyadicChiSqHyp221` is **false** as stated (proved
here, `not_DyadicChiSqHyp221_of_225`, for `k ≠ 0`): its `a = 4` conjunct
charges the principal exponent `j = ℓ` (where `S_ℓ^{(4)} = N`) against the
`μ_{2ℓ}` mean.  The exact halving identity
(`two_mul_chiSq221_four223`, Phase 223) gives, per level,

```
chiSq221^{(4)}  =  chiRepFour225  +  N²/(2ℓ),
chiRepFour225   =  ℓ⁻¹ ∑_{0<j<ℓ} ‖S_j^{(4)}‖²        (repaired: j = ℓ excluded)
```

so `chiSq221^{(4)} ≥ N²/(2ℓ)` (the truth-gate floor,
`research/phase224/computational/TRUTH_GATE.md` §2), and at the proved
level `ℓ = 3` with `N₃ ≥ (49/100)·X/log X`
(`apFinset169_three_card_lower170`) the summed `a = 4` statistic is
`≥ c₀·X²/(log X)²`, exceeding every `C·X√X/(log X)⁶` bound eventually.
Hence also `OffDiagChiSqHyp222` and `FourChiSqSummedHyp223` are false
(they are equivalent to / identical to the `a = 4` conjunct modulo the
proved diagonal).

The clean repaired minimal input is therefore the conjunction of the
`a = k` chi-square bound alone with the *repaired* `a = 4` bound, at the
same dyadic scale:

```
KChiSqOnly225 k        :  ∑_ℓ chiSq221^{(k)}   ≤ C·X√X/(log X)⁶
FourRepChiSq225 k      :  ∑_ℓ chiRepFour225    ≤ C·X√X/(log X)⁶
SignedKummerInput225 k :=  both, with one shared C, X₀.
```

**Theorem (`KummerSignedRemainder220_of_signedInput225`, Tier A as an
implication):** `SignedKummerInput225 k → KummerSignedRemainder220 k`
(`k ≠ 0`), by Cauchy–Schwarz in `j` per piece
(`fourSignedPiece ≤ √(chiRepFour225)`, the `a = 4` collapse of
Phase 221SC; `kSignedPiece ≤ √(chiSq221^{(k)})`, Phase 221 Parseval),
Cauchy–Schwarz in `ℓ`, and the exact dyadic arithmetic
`dyadic_arith221`.  Each half alone implies exactly its own piece
remainder (`KSignedRemainder221SC_of_KChiSqOnly225`,
`FourSignedRemainder221SC_of_repFour225`), and the signed remainder
implies both piece remainders
(`fourAndKRemainder_of_signed225`, via
`KummerSignedRemainder221SC_iff_split`/`_iff220`), so neither half can
be dropped from the *piece* statement: the `a = k`-only input controls
only the `k` piece.  The uncontrolled `a = 4` piece has only the trivial
bound `∑ fourPiece ≤ (3/2)·X·log X + 2√X·log X`
(`sum_fourSignedPiece_le225`), exceeding the target scale by the factor
`(3/2)(log X)³` (`four_trivial_gap225`) — a trivial bound, not a lower
bound on the piece; no in-tree theorem bounds the `a = 4` piece from
`a = k` chi-square data (different families/exception sets).

`master_of_all_named225` packages the minimal set:
`SignedKummerInput225 k → KummerSignedRemainder220 k`, and
`corrected169_of_signedInput225` continues to
`CorrectedAveragedChebotarev169 k` with `APDevSmallHyp172 k`.

**Task-named form (§8):** `FourPartHyp225 k` is the repaired `a = 4`
bound at the same dyadic scale as `KChiSqOnly225` (identical to
`FourRepChiSq225`, `fourPartHyp225_iff225`), and
`master_of_named225 : KChiSqOnly225 k → FourPartHyp225 k →
KummerSignedRemainder220 k`.  The *unconditional* weighted bound on
the `a = 4` piece is only
`∑_ℓ (2ℓ)⁻¹‖N₁ − N/ℓ‖ ≤ X/2 + (3/2)·log X = O(X)`
(`sum_weighted_fourSignedPiece_le225`, from `N ≤ X/(2ℓ)+1`,
`∑ℓ⁻² ≤ 2`, `∑ℓ⁻¹ ≤ 3·log X`): its main term `X/2` is
`((log X)²/2)` times the target scale `X/(log X)²`
(`four_weighted_gap225`) and `(log X)/2` times `X/log X`
(`four_weak_gap225`).  So an `O(X/log X)` `a = 4` input does **not**
close `KummerSignedRemainder220`: what `X/(log X)²` requires is
exactly `∑ fourPiece ≤ C·X/(log X)²` (`FourSignedRemainder221SC`),
which `FourPartHyp225` supplies through Cauchy–Schwarz
(`FourSignedRemainder221SC_of_repFour225`).  The unweighted trivial
bound loses `(log X)³` (`four_trivial_gap225`, §5).

## Implication graph (Tier B; every edge below is a proved theorem)

```
KummerCharRemainder172 k ──(220Canonical:716, triangle)──▶ Signed220 k
KMNCharRemainder169 k ────(220SM:630)───────────────────▶ Signed220SM k ≃ Signed220 k
OffDiagChiSqHyp222 k ──(222ChiSq:507)──▶ DyadicChiSqHyp221 k ──(221DyadicCS:787)──▶ Signed220 k
      ▲                    (222ChiSq:562, converse)                │
      └─────────────────────────────────────────────────────────────┘
DyadicChiSqHyp221 k ──(225, signedKummerInput225_of_dyadic221)──▶ SignedKummerInput225 k
SignedKummerInput225 k ──(225 main)──▶ Signed220 k
Signed220 k ──(225, via 221SC iff)──▶ FourSignedRemainder221SC k ∧ KSignedRemainder221SC k
KChiSqOnly225 k ──(225)──▶ KSignedRemainder221SC k ;  FourRepChiSq225 k ──(225)──▶ FourSignedRemainder221SC k
KummerReciprocityHyp223 k + SummedFixedModulusBVHyp223 k
      ──(223Orthogonality:549,608)──▶ DyadicChiSqHyp221 k ──▶ Signed220 k   [premises jointly FALSE by 225 refutation]
EqualValuePairHyp222 A k (4≤A) + SmallTranche221 k + LargeTranche221 k
      ──(222Shortcut:704)──▶ Signed220 k
KummerBDHHyp221 C A k (4≤A) + SmallTranche221 k + LargeTranche221 k
      ──(221MediumL:551)──▶ Signed220 k
DedekindNZ222 k hk + MediumChiSqHyp222 k + LargeChiSqHyp222 k ──(222Tranches:584)──▶ Signed220 k
GroupedSqHyp222 k + SingleDSumHyp222 C (A+1) ──(225 glue)──▶ ∃C'≥0, KummerBDHHyp221 C' A k
      ──(225, with DedekindNZ222 + LargeChiSq222, via 222Tranches:617)──▶ Signed220 k
TypeI1Hyp223 + TypeI2Hyp223 + TypeIIHyp223 ──(223SingleD:407)──▶ SingleDSumHyp222 (3(C₁+C₂+C₃)) B
TypeI1Hyp223 + TypeIIHyp223 + I2LossAtTarget224 ──(224SingleDPieces:916)──▶ SingleDSumHyp222
TypeIIBoxDecomp224 + bound ──(224SingleDPieces:944)──▶ TypeIIHyp223 C₃ B U V
KummerReciprocityHyp223 k + MediumFixedModulusBVHyp223 A k + PrincipalPairHyp223 A k
      ──(223Orthogonality:724)──▶ EqualValuePairHyp222 A k
PrincipalPairHyp223 0 k  [PROVED unconditionally, 224Shortcut2:231]
KummerReciprocityHyp223 k + MediumFixedModulusBVHyp223 0 k ──(224Shortcut2:244)──▶ EqualValuePairHyp222 0 k
      [A = 0 does NOT feed Signed220: the route above needs 4 ≤ A]
DedekindNZ222 k hk ──(223SmallTranche:220)──▶ DedekindNZ223 k hk ──(:279)──▶ SmallTranche221 k
UniformZetaInputs222D k P B + NewmanBridge222D k P B Q c (0<c)
      ──(223SmallTranche:357)──▶ DedekindNZHyp222D k hk (1/8)
      [psiK/M4-only, range (log X)^{1/8}: does NOT give SmallTranche221 — see inventory]
CubicReciprocityHyp224 ──(224CubicReciprocity:433 iff)──▶ EisensteinCubicFormInput223
      [ℓ = 3, canonical C220, a = 4 criterion only: no Signed220 edge]
UniformHeckeHyp224 k + ∀ℓ reciprocity223RC ──(224HeckeUniform:706)──▶ summed NP-C220 χ²
      ≤ C'·X²√X/(log X)³   [wrong family (C220) and wrong scale: exceeds the dyadic
      scale by X·(log X)³, `uniformHecke_scale_gap225`; no Signed220 edge]
```

## Inventory of named inputs (Tier C; status as of Phase 225)

| Input | Where defined | Status / proved outgoing edges |
|---|---|---|
| `SignedKummerInput225`, `KChiSqOnly225`, `FourRepChiSq225` | this file | NEW minimal repaired set; → `Signed220` (225 main). Open as statements. |
| `DyadicChiSqHyp221 k` | Phase221DyadicCS:692 | **FALSE for `k ≠ 0` (proved here)**; edges above are vacuous-in-fact. |
| `OffDiagChiSqHyp222 k` | Phase222ChiSq:491 | **FALSE for `k ≠ 0` (proved here, via equivalence :562).** |
| `FourChiSqSummedHyp223 k` | Phase223Orthogonality:637 | **FALSE for `k ≠ 0` (proved here).** |
| `KummerBDHHyp221 C A k` | Phase221MediumL:147 | Open; → medium tranche → `Signed220` with tranches (:551). |
| `SmallTranche221 k`, `LargeTranche221 k` | Phase221MediumL:155,164 | Open; ← `DedekindNZ222` (222Tranches:236), ← `DedekindNZ223` (223SmallTranche:279), ← `LargeChiSqHyp222` (:382). |
| `EqualValuePairHyp222 A k` | Phase222Shortcut:547 | Open (truth-gate: `A ≥ 4` form structurally implausible, not formally refuted — literal medium range is empty until `X ≥ e⁸¹`); → BDH (:667) → `Signed220` (:704) needs `4 ≤ A` + tranches. |
| `GroupedSqHyp222 k` | Phase222BDH:439 | Open (identification `bdhOffDiag ≤ (2ℓ)⁻¹∑ primPsiSq`, not proved); → per-X BDH (:565) → 225 glue. |
| `SingleDSumHyp222 C B` | Phase222BDH:450 | Open; ← Type-I/II pieces (223SingleD:407, 224SingleDPieces:916/955); → BDH via 225 glue (needs `GroupedSqHyp222`). |
| `TypeI1Hyp223`, `TypeI2Hyp223`, `TypeIIHyp223` | Phase223SingleD:379,388,397 | Open; → `SingleDSumHyp222` (:407). |
| `KummerReciprocityHyp223 k` | Phase223Orthogonality:423 | Open; with BV → Dyadic (:549) — jointly false with BV by 225. |
| `SummedFixedModulusBVHyp223 k` | Phase223Orthogonality:451 | Open; see above. |
| `MediumFixedModulusBVHyp223 A k` | Phase223Orthogonality:691 | Open; with reciprocity + principal → `EqualValuePairHyp222` (:724). |
| `PrincipalPairHyp223 A k` | Phase223Orthogonality:707 | `A = 0` **proved** (224Shortcut2:231); `A ≥ 1` open, gap factor `(log X)^A` (224Shortcut2:252,265). |
| `DedekindNZ222 k hk` | Phase222Tranches:219 | Open (card-form, both fields); → `SmallTranche221` (:236), → `DedekindNZ223` (223SmallTranche:220). |
| `DedekindNZ223 k hk` | Phase223SmallTranche:204 | Open (weaker ℓ-weighted card form); → `SmallTranche221` (:279). |
| `DedekindNZHyp221 k hk A` | Phase221DedekindRate:409 | Open (`psiK`/`thetaSplitK`, `M4` only); → theta small fragment only (222Tranches:297), **not** `SmallTranche221`. |
| `DedekindNZHyp222D k hk A` | Phase222Dedekind:531 | Open; ← `UniformZetaInputs222D` (:502) + `NewmanBridge222D` (:519) (:693). Same `M4`-only limitation. |
| `DedekindSharpWidth222` | Phase222BDH:755 | Open named (per-field ZFR for `ζ_K`); no Signed edge (uniformity in conductor + Perron absent). |
| `UniformZetaInputs222D`, `NewmanBridge222D` | Phase222Dedekind:502,519 | Open; → `DedekindNZHyp222D` only (above). |
| `ZetaInvBoundHyp157/159/160` | Phase157MertensRate:524, Phase159MertensRate2:193, Phase162SmallIm | Mertens `ψ`-rate route (Phases 157–163); no implication to `Signed220` in tree (different consumer: AP/`ψ` rates via Perron). |
| `UniformHeckeHyp224 k` | Phase224HeckeUniform:584 | Open; → summed NP-C220 bound at wrong scale (:706); **no** Signed edge. |
| `KummerReciprocityHyp223RC ℓ a` | Phase223Reciprocity:222 | Open (per-level reciprocity, canonical family consumer in 224HeckeUniform); no direct Signed edge. |
| `CubicReciprocityHyp224` | Phase224CubicReciprocity:412 | Open; ↔ `EisensteinCubicFormInput223` (Phase223Reciprocity:318) (:433); ℓ=3 canonical bridge (:446) only. |
| `KummerCharRemainder172 k` | Phase172RemainderSplit:160 | Open (norm form, choice-dependent); → `Signed220` (220Canonical:716). |
| `KMNCharRemainder169 k` | Phase169AvgCheb:722 | Open (norm form); → `Signed220SM` (220SM:630). |

All named remainders above remain **open** unless marked false/proved;
Erdős 479 remains open and no infinitude is claimed.  Conditional
results name their hypotheses throughout.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## 1. The repaired `a = 4` chi-square and the exact split -/

/-- **Repaired `a = 4` chi-square (Phase 225):**
`ℓ⁻¹∑_{0<j<ℓ}‖S_j^{(4)}‖²` — the Phase 221 statistic with the principal
exponent `j = ℓ` (where `S_ℓ^{(4)} = N`) excluded.  By Parseval over
`μ_ℓ` this is `∑_{v∈μ_ℓ}(N_v − N/ℓ)²` (equidistribution inside the true
support `μ_ℓ`); its structural floor is `0`, unlike `chiSq221^{(4)}`. -/
noncomputable def chiRepFour225 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (ℓ : ℝ)⁻¹ * ∑ j ∈ (Finset.range ℓ).erase 0,
    ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2

/-- The repaired statistic is nonnegative. -/
theorem chiRepFour225_nonneg (X ℓ : ℕ) (k : ℤ) : 0 ≤ chiRepFour225 X ℓ k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Exact split of the old `a = 4` statistic (Phase 225):**
`chiSq221^{(4)} = chiRepFour225 + N²/(2ℓ)`, from the halving identity
`two_mul_chiSq221_four223` (Phase 223): the `N²/(2ℓ)` term is exactly
the `j = ℓ` principal stratum charged against the `μ_{2ℓ}` mean. -/
theorem chiSq221_four_eq_rep_add225 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) (X : ℕ) :
    chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) =
      chiRepFour225 X ℓ k +
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 / (2 * (ℓ : ℝ)) := by
  have hℓne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓp.pos.ne'
  have h2ℓne : (2 * (ℓ : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero hℓne
  have h := two_mul_chiSq221_four223 hℓp k X
  have key : (2 * (ℓ : ℝ)) *
        chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) =
      (2 * (ℓ : ℝ)) * (chiRepFour225 X ℓ k +
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 / (2 * (ℓ : ℝ))) := by
    rw [h]
    unfold chiRepFour225
    field_simp
    ring
  exact mul_left_cancel₀ h2ℓne key

/-- **Structural floor (Phase 225; truth-gate §2 formalised):**
`N²/(2ℓ) ≤ chiSq221^{(4)}` at every prime level, for every admissible
labelling (the proof uses only the Phase 169 spec via
`two_mul_chiSq221_four223`). -/
theorem chiSqFour225_floor {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) (X : ℕ) :
    ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 / (2 * (ℓ : ℝ)) ≤
      chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) := by
  rw [chiSq221_four_eq_rep_add225 hℓp k X]
  have := chiRepFour225_nonneg X ℓ k
  linarith

/-- The repaired statistic is at most the old statistic (drop the
nonnegative principal term). -/
theorem chiRepFour225_le_chiSq221 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) (X : ℕ) :
    chiRepFour225 X ℓ k ≤
      chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) := by
  rw [chiSq221_four_eq_rep_add225 hℓp k X]
  have hnn : (0 : ℝ) ≤ ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 /
      (2 * (ℓ : ℝ)) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-! ## 2. Cauchy–Schwarz per piece: deviation ≤ √(chi-square) -/

/-- **Collapsed `a = 4` piece ≤ √(repaired χ²) (Phase 225):**
`‖ℓ⁻¹∑_{0<j<ℓ} S_j^{(4)}‖ ≤ √(chiRepFour225)`, Cauchy–Schwarz in `j`
(`norm_sum_le_sqrt_card_mul221`) with `#(0<j<ℓ) ≤ ℓ`.  The left side is
`fourSignedPiece221SC`, i.e. `|N₁ − N/ℓ|` by the Phase 221SC collapse. -/
theorem fourSignedPiece_le_sqrt_chiRep225 {ℓ : ℕ} (hℓp : ℓ.Prime)
    {k : ℤ} (X : ℕ) :
    fourSignedPiece221SC X ℓ k ≤ Real.sqrt (chiRepFour225 X ℓ k) := by
  have hℓpos : 0 < ℓ := hℓp.pos
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓpos
  have hℓne : (ℓ : ℝ) ≠ 0 := hℓR.ne'
  set rest := (Finset.range ℓ).erase 0 with hrest
  set S : ℕ → ℂ := fun j => kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j with hSdef
  have hcard : (rest.card : ℝ) ≤ (ℓ : ℝ) := by
    have h1 : rest.card ≤ ℓ := by
      calc rest.card ≤ (Finset.range ℓ).card :=
            Finset.card_le_card (Finset.erase_subset _ _)
        _ = ℓ := Finset.card_range _
    exact_mod_cast h1
  have hsum_eq : (∑ j ∈ rest, ‖S j‖ ^ 2) = (ℓ : ℝ) * chiRepFour225 X ℓ k := by
    unfold chiRepFour225
    rw [← hrest]
    field_simp
    simp only [hSdef]
  have hsumnn : (0 : ℝ) ≤ ∑ j ∈ rest, ‖S j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsqrtle : Real.sqrt ((rest.card : ℝ) * ∑ j ∈ rest, ‖S j‖ ^ 2) ≤
      (ℓ : ℝ) * Real.sqrt (chiRepFour225 X ℓ k) := by
    have hprod : (rest.card : ℝ) * ∑ j ∈ rest, ‖S j‖ ^ 2 ≤
        (ℓ : ℝ) * ((ℓ : ℝ) * chiRepFour225 X ℓ k) :=
      mul_le_mul hcard (le_of_eq hsum_eq) hsumnn hℓR.le
    calc Real.sqrt ((rest.card : ℝ) * ∑ j ∈ rest, ‖S j‖ ^ 2)
        ≤ Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) * chiRepFour225 X ℓ k)) :=
          Real.sqrt_le_sqrt hprod
      _ = (ℓ : ℝ) * Real.sqrt (chiRepFour225 X ℓ k) := by
          have heq : (ℓ : ℝ) * ((ℓ : ℝ) * chiRepFour225 X ℓ k) =
              ((ℓ : ℝ) ^ 2) * chiRepFour225 X ℓ k := by ring
          rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hℓR.le]
  have hnormfactor : ‖(ℓ : ℂ)⁻¹ * ∑ j ∈ rest, S j‖ =
      (ℓ : ℝ)⁻¹ * ‖∑ j ∈ rest, S j‖ := by
    rw [norm_mul, norm_inv]
    have hnormℓ : ‖(ℓ : ℂ)‖ = (ℓ : ℝ) := by
      rw [show (ℓ : ℂ) = ((ℓ : ℕ) : ℂ) by ring]
      simp
    rw [hnormℓ]
  unfold fourSignedPiece221SC
  calc ‖(ℓ : ℂ)⁻¹ * ∑ j ∈ (Finset.range ℓ).erase 0, S j‖
      = (ℓ : ℝ)⁻¹ * ‖∑ j ∈ rest, S j‖ := hnormfactor
    _ ≤ (ℓ : ℝ)⁻¹ * ((ℓ : ℝ) * Real.sqrt (chiRepFour225 X ℓ k)) :=
        mul_le_mul_of_nonneg_left
          ((norm_sum_le_sqrt_card_mul221).trans hsqrtle)
          (inv_nonneg.mpr hℓR.le)
    _ = Real.sqrt (chiRepFour225 X ℓ k) := by
        rw [← mul_assoc, inv_mul_cancel₀ hℓne, one_mul]

/-- **`a = k` piece ≤ √(old χ²) (Phase 225):** Phase 221's
`signed_norm_le_sqrt_chiSq221` at `rest = {j ≠ 0}` for `powResidueVal169`. -/
theorem kSignedPiece_le_sqrt_chiSq225 {ℓ : ℕ} (hℓp : ℓ.Prime)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    kSignedPiece221SC X ℓ k ≤
      Real.sqrt (chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) := by
  unfold kSignedPiece221SC
  simp only [← kummerCharSumZ220_powResidueVal169]
  exact signed_norm_le_sqrt_chiSq221 hℓp.pos
    (fun p hp => powResidueVal169_pow_mk221 hℓp hk hp) (Finset.Subset.refl _)

/-- **Per-level split bound (Phase 225):** the canonical signed deviation
is at most `√(chiRepFour225) + √(chiSq221^{(k)})` — the repaired form of
`kummerSignedDev220_le_sqrt_chiSq_add221`. -/
theorem kummerSignedDev220_le_sqrt_rep_add225 {ℓ : ℕ} (hℓp : ℓ.Prime)
    (h3 : 3 ≤ ℓ) {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    kummerSignedDev220 X ℓ k ≤
      Real.sqrt (chiRepFour225 X ℓ k) +
        Real.sqrt (chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) := by
  rw [← signedDev221SC_eq_kummerSignedDev220 hℓp h3 hk X]
  unfold signedDev221SC
  exact add_le_add (fourSignedPiece_le_sqrt_chiRep225 hℓp X)
    (kSignedPiece_le_sqrt_chiSq225 hℓp hk X)

/-! ## 3. The minimal named inputs and the main implication -/

/-- **`a = k`-only chi-square bound (Phase 225; open/named):** the second
conjunct of `DyadicChiSqHyp221` alone, at the dyadic scale.  This is the
only genuinely open cell of the old dyadic statistic (truth-gate §4). -/
def KChiSqOnly225 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **Repaired `a = 4` chi-square bound (Phase 225; open/named):** the
summed repaired statistic `chiRepFour225` (principal `j = ℓ` excluded)
is `O(X√X/(log X)⁶)`.  Unlike the old `a = 4` conjunct this has
structural floor `0` and is not refuted by the floor argument. -/
def FourRepChiSq225 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **SignedKummerInput225 (Phase 225; the minimal named set):** both
repaired halves at one shared constant/threshold.  This is the weakest
chi-square-shaped input in the tree that implies
`KummerSignedRemainder220` through the proved Cauchy–Schwarz chain:
each half is necessary at the piece level
(`fourAndKRemainder_of_signed225` below) and sufficient for its piece
(`KSignedRemainder221SC_of_KChiSqOnly225`,
`FourSignedRemainder221SC_of_repFour225`). -/
def SignedKummerInput225 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 ∧
    (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- The `a = k` half of the minimal input. -/
theorem KChiSqOnly225_of_signedInput225 {k : ℤ}
    (h : SignedKummerInput225 k) : KChiSqOnly225 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  exact ⟨C, hC, X₀, fun X hX => (hb X hX).2⟩

/-- The repaired `a = 4` half of the minimal input. -/
theorem FourRepChiSq225_of_signedInput225 {k : ℤ}
    (h : SignedKummerInput225 k) : FourRepChiSq225 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  exact ⟨C, hC, X₀, fun X hX => (hb X hX).1⟩

/-- The two halves assemble into the minimal input (take `max` of the
constants; the scale is nonnegative for `X ≥ 16`). -/
theorem signedKummerInput225_of_halves225 {k : ℤ}
    (h4 : FourRepChiSq225 k) (hk225 : KChiSqOnly225 k) :
    SignedKummerInput225 k := by
  obtain ⟨C4, hC4, X4, hb4⟩ := h4
  obtain ⟨Ck, hCk, Xk, hbk⟩ := hk225
  refine ⟨max C4 Ck, lt_of_lt_of_le hCk (le_max_right C4 Ck),
    max (max X4 Xk) 16, fun X hX => ?_⟩
  have hX4 : X4 ≤ X :=
    le_trans (le_max_left X4 Xk) (le_trans (le_max_left _ _) hX)
  have hXk : Xk ≤ X :=
    le_trans (le_max_right X4 Xk) (le_trans (le_max_left _ _) hX)
  have hX16 : 16 ≤ X := le_trans (le_max_right _ _) hX
  have hlog1 : 1 ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hscnn : (0 : ℝ) ≤ (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg X) (Real.sqrt_nonneg _))
      (pow_nonneg (by linarith) 6)
  have hmono : ∀ {C C' : ℝ}, C ≤ C' →
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 ≤
        C' * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
    intro C C' hCC'
    have hnum : C * (X : ℝ) * Real.sqrt (X : ℝ) ≤
        C' * (X : ℝ) * Real.sqrt (X : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCC' (Nat.cast_nonneg X))
        (Real.sqrt_nonneg _)
    exact div_le_div_of_nonneg_right hnum (by positivity)
  exact ⟨(hb4 X hX4).trans (hmono (le_max_left C4 Ck)),
    (hbk X hXk).trans (hmono (le_max_right C4 Ck))⟩

/-- **Old dyadic implies the repaired input (Phase 225):**
`DyadicChiSqHyp221 k → SignedKummerInput225 k`, since the repaired
statistic is at most the old one per level
(`chiRepFour225_le_chiSq221`).  The converse is blocked by the floor
term `∑N²/(2ℓ)` (and the hypothesis is in fact false, §4). -/
theorem signedKummerInput225_of_dyadic221 {k : ℤ}
    (h : DyadicChiSqHyp221 k) : SignedKummerInput225 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX => ⟨?_, (hb X hX).2⟩⟩
  refine le_trans ?_ (hb X hX).1
  apply Finset.sum_le_sum
  intro ℓ hℓ
  exact chiRepFour225_le_chiSq221 (mem_levelRange169.mp hℓ).2.2.1 k X

/-- **Main theorem (Phase 225, Tier A as an implication):**
`SignedKummerInput225 k → KummerSignedRemainder220 k` (`k ≠ 0`), with
constant `2√(2C)`.  Proof: per level
`kummerSignedDev220_le_sqrt_rep_add225`, Cauchy–Schwarz in `ℓ`
(`sum_sqrt_le_sqrt_card_mul221`), and `dyadic_arith221` — the Phase 221
dyadic assembly with the `a = 4` statistic repaired. -/
theorem KummerSignedRemainder220_of_signedInput225 {k : ℤ} (hk : k ≠ 0)
    (h : SignedKummerInput225 k) : KummerSignedRemainder220 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  have hCpos : (0 : ℝ) < 2 * Real.sqrt (2 * C) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  refine ⟨2 * Real.sqrt (2 * C), hCpos, max X₀ 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans hX
  obtain ⟨hsum4, hsumk⟩ := hb X hX₀
  have hlog1 : 1 ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hcard : ((levelRange169 X).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
    card_levelRange169_le X hX16
  calc (∑ ℓ ∈ levelRange169 X, kummerSignedDev220 X ℓ k)
      ≤ ∑ ℓ ∈ levelRange169 X,
          (Real.sqrt (chiRepFour225 X ℓ k) +
            Real.sqrt (chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k))) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
        exact kummerSignedDev220_le_sqrt_rep_add225 hℓp h3 hk X
    _ = (∑ ℓ ∈ levelRange169 X, Real.sqrt (chiRepFour225 X ℓ k)) +
          (∑ ℓ ∈ levelRange169 X,
            Real.sqrt (chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k))) :=
        Finset.sum_add_distrib
    _ ≤ Real.sqrt (((levelRange169 X).card : ℝ) *
          ∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) +
        Real.sqrt (((levelRange169 X).card : ℝ) *
          ∑ ℓ ∈ levelRange169 X,
            chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) :=
        add_le_add
          (sum_sqrt_le_sqrt_card_mul221 fun ℓ _ => chiRepFour225_nonneg _ _ _)
          (sum_sqrt_le_sqrt_card_mul221 fun ℓ _ => chiSq221_nonneg _ _ _ _ _)
    _ ≤ (2 * Real.sqrt (2 * C)) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        dyadic_arith221 (Nat.cast_nonneg _) hC.le hlog1 hcard
          (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun ℓ _ => chiRepFour225_nonneg _ _ _)
          (Finset.sum_nonneg fun ℓ _ => chiSq221_nonneg _ _ _ _ _)
          hsum4 hsumk

/-- **Master theorem (Phase 225):** the best minimal named set
`SignedKummerInput225 k` implies `KummerSignedRemainder220 k`. -/
theorem master_of_all_named225 {k : ℤ} (hk : k ≠ 0)
    (h : SignedKummerInput225 k) : KummerSignedRemainder220 k :=
  KummerSignedRemainder220_of_signedInput225 hk h

/-- Downstream: minimal input + `APDevSmallHyp172 k` imply the corrected
averaged Chebotarev statement (via Phase 220 Canonical). -/
theorem corrected169_of_signedInput225 {k : ℤ} (hk : k ≠ 0)
    (hAP : APDevSmallHyp172 k) (h : SignedKummerInput225 k) :
    CorrectedAveragedChebotarev169 k :=
  corrected169_of_APDevSmall_signed220 hk hAP (master_of_all_named225 hk h)

/-- **`a = k` chi-square alone controls exactly the `k` piece
(Phase 225):** `KChiSqOnly225 k → KSignedRemainder221SC k`, by the
single-sum form of the dyadic assembly (`dyadic_arith221` with the
`a = 4` sum set to `0`). -/
theorem KSignedRemainder221SC_of_KChiSqOnly225 {k : ℤ} (hk : k ≠ 0)
    (h : KChiSqOnly225 k) : KSignedRemainder221SC k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  have hCpos : (0 : ℝ) < 2 * Real.sqrt (2 * C) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  refine ⟨2 * Real.sqrt (2 * C), hCpos, max X₀ 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans hX
  have hlog1 : 1 ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hcard : ((levelRange169 X).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
    card_levelRange169_le X hX16
  have hscale0 : (0 : ℝ) ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) /
      (Real.log (X : ℝ)) ^ 6 :=
    div_nonneg (mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg X))
      (Real.sqrt_nonneg _)) (pow_nonneg hlogpos.le 6)
  have hda := dyadic_arith221 (X := (X : ℝ)) (C := C)
    (cardR := ((levelRange169 X).card : ℝ)) (sum4 := 0)
    (sumk := ∑ ℓ ∈ levelRange169 X,
      chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k))
    (Nat.cast_nonneg _) hC.le hlog1 hcard (Nat.cast_nonneg _)
    le_rfl
    (Finset.sum_nonneg fun ℓ _ => chiSq221_nonneg _ _ _ _ _)
    hscale0 (hb X hX₀)
  calc (∑ ℓ ∈ levelRange169 X, kSignedPiece221SC X ℓ k)
      ≤ ∑ ℓ ∈ levelRange169 X,
          Real.sqrt (chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
        exact kSignedPiece_le_sqrt_chiSq225 hℓp hk X
    _ ≤ Real.sqrt (((levelRange169 X).card : ℝ) *
          ∑ ℓ ∈ levelRange169 X,
            chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) :=
        sum_sqrt_le_sqrt_card_mul221 fun ℓ _ => chiSq221_nonneg _ _ _ _ _
    _ ≤ (2 * Real.sqrt (2 * C)) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        simpa using hda

/-- **Repaired `a = 4` chi-square alone controls exactly the `a = 4`
piece (Phase 225):** `FourRepChiSq225 k → FourSignedRemainder221SC k`. -/
theorem FourSignedRemainder221SC_of_repFour225 {k : ℤ}
    (h : FourRepChiSq225 k) : FourSignedRemainder221SC k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  have hCpos : (0 : ℝ) < 2 * Real.sqrt (2 * C) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  refine ⟨2 * Real.sqrt (2 * C), hCpos, max X₀ 16, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans hX
  have hlog1 : 1 ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hcard : ((levelRange169 X).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
    card_levelRange169_le X hX16
  have hscale0 : (0 : ℝ) ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) /
      (Real.log (X : ℝ)) ^ 6 :=
    div_nonneg (mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg X))
      (Real.sqrt_nonneg _)) (pow_nonneg hlogpos.le 6)
  have hda := dyadic_arith221 (X := (X : ℝ)) (C := C)
    (cardR := ((levelRange169 X).card : ℝ))
    (sum4 := ∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) (sumk := 0)
    (Nat.cast_nonneg _) hC.le hlog1 hcard (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun ℓ _ => chiRepFour225_nonneg _ _ _)
    le_rfl (hb X hX₀) hscale0
  calc (∑ ℓ ∈ levelRange169 X, fourSignedPiece221SC X ℓ k)
      ≤ ∑ ℓ ∈ levelRange169 X, Real.sqrt (chiRepFour225 X ℓ k) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
        exact fourSignedPiece_le_sqrt_chiRep225 hℓp X
    _ ≤ Real.sqrt (((levelRange169 X).card : ℝ) *
          ∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) :=
        sum_sqrt_le_sqrt_card_mul221 fun ℓ _ => chiRepFour225_nonneg _ _ _
    _ ≤ (2 * Real.sqrt (2 * C)) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        simpa using hda

/-- **Necessity at the piece level (Phase 225):** the signed remainder
implies each piece remainder separately (Phase 221SC split equivalence),
so neither half of `SignedKummerInput225` can be dropped without losing
control of its piece through the proved chain. -/
theorem fourAndKRemainder_of_signed225 {k : ℤ} (hk : k ≠ 0)
    (h : KummerSignedRemainder220 k) :
    FourSignedRemainder221SC k ∧ KSignedRemainder221SC k :=
  KummerSignedRemainder221SC_iff_split.mp
    ((KummerSignedRemainder221SC_iff220 hk).mpr h)

/-! ## 4. Refutation of the old dyadic input (Tier A) -/

/-- `3 ≤ √X·log X` for `X ≥ 36` (so `3 ∈ levelRange169 X`): `√X ≥ 6`
and `log X ≥ 1`. -/
theorem three_le_sqrt_mul_log225 {X : ℕ} (hX : 36 ≤ X) :
    (3 : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hX16 : 16 ≤ X := by omega
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hsqrt6 : (6 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have h1 : Real.sqrt (36 : ℝ) ≤ Real.sqrt (X : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hX)
    have h2 : Real.sqrt (36 : ℝ) = 6 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hprod := mul_le_mul hsqrt6 hlog1 (by norm_num : (0 : ℝ) ≤ 1)
    (Real.sqrt_nonneg _)
  linarith

/-- **Core refutation (Phase 225, Tier A):** no constant `C > 0` bounds
the summed old `a = 4` statistic by `C·X√X/(log X)⁶` eventually.  The
`ℓ = 3` term alone is `≥ N₃²/6 ≥ ((49/100)²/6)·X²/(log X)²` (floor +
proved AP lower bound), forcing `c₀·√X·(log X)⁴ ≤ C` at arbitrarily
large `X` — impossible since `(log X)⁴ ≥ 1` and `√X → ∞`. -/
theorem not_exists_sumFourChiSq_le225 {k : ℤ} (hk : k ≠ 0) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ levelRange169 X,
          chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)) ≤
        C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
  rintro ⟨C, hC, X₀, hb⟩
  obtain ⟨Xa, hA⟩ := apFinset169_three_card_lower170 hk
  set c₀ : ℝ := (49 / 100) ^ 2 / 6 with hc₀def
  have hc₀pos : (0 : ℝ) < c₀ := by rw [hc₀def]; norm_num
  obtain ⟨N, hN⟩ := exists_nat_gt ((C / c₀) ^ 2)
  set X : ℕ := max (max (max Xa X₀) 36) N with hXdef
  have hXa : Xa ≤ X := by
    apply le_trans (le_max_left Xa X₀)
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hXX₀ : X₀ ≤ X := by
    apply le_trans (le_max_right Xa X₀)
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hX36 : 36 ≤ X := by
    apply le_trans (le_max_right (max Xa X₀) 36)
    exact le_max_left _ _
  have hXN : N ≤ X := le_max_right _ _
  have hX16 : 16 ≤ X := by omega
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hLne : Real.log (X : ℝ) ≠ 0 := hLpos.ne'
  have hXposR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hSpos : (0 : ℝ) < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXposR
  -- The `ℓ = 3` term controls the sum from below.
  have hmem3 : 3 ∈ levelRange169 X :=
    mem_levelRange169.mpr ⟨by norm_num, by omega, by norm_num,
      three_le_sqrt_mul_log225 hX36⟩
  have hN3 : (49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) := by
    have h := hA X hXa
    have heq : (1 / 2 - 1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) =
        (49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by ring
    rwa [heq] at h
  have hfloor3 : ((apFinset169 X 3 (E4' 3 k)).card : ℝ) ^ 2 / 6 ≤
      chiSq221 powResidueVal169 X 3 (4 : ℤ) (E4' 3 k) := by
    have h := chiSqFour225_floor (by norm_num : Nat.Prime 3) k X
    norm_num at h ⊢
    exact h
  have hsumge : chiSq221 powResidueVal169 X 3 (4 : ℤ) (E4' 3 k) ≤
      ∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) :=
    Finset.single_le_sum
      (f := fun ℓ => chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k))
      (fun ℓ _ => chiSq221_nonneg _ _ _ _ _) hmem3
  have hsq : ((49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) ^ 2 ≤
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) ^ 2 :=
    pow_le_pow_left₀
      (div_nonneg (mul_nonneg (by norm_num) hXnn) hLpos.le) hN3 2
  have hbound := hb X hXX₀
  have hI : c₀ * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
    have h1 : ((49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) ^ 2 / 6 ≤
        C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
      linarith [hsq, hfloor3, hsumge, hbound]
    have heq : c₀ * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 =
        ((49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) ^ 2 / 6 := by
      rw [hc₀def]
      field_simp
    rwa [heq]
  -- Clear denominators: `c₀·√X·(log X)⁴ ≤ C`.
  have hI2 : c₀ * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4 ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hI (pow_nonneg hLpos.le 6)
    have e1 : c₀ * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 *
        (Real.log (X : ℝ)) ^ 6 =
        c₀ * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4 := by
      field_simp
    have e2 : (C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) *
        (Real.log (X : ℝ)) ^ 6 =
        C * (X : ℝ) * Real.sqrt (X : ℝ) := by
      field_simp
    rwa [e1, e2] at hmul
  have hSX : c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 ≤ C := by
    have hSS : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
      Real.mul_self_sqrt hXnn
    have h3 : (c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4) *
          ((X : ℝ) * Real.sqrt (X : ℝ)) ≤
        C * ((X : ℝ) * Real.sqrt (X : ℝ)) := by
      calc (c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4) *
              ((X : ℝ) * Real.sqrt (X : ℝ))
          = c₀ * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) * (X : ℝ) *
              (Real.log (X : ℝ)) ^ 4 := by ring
        _ = c₀ * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4 := by rw [hSS]; ring
        _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) := hI2
        _ = C * ((X : ℝ) * Real.sqrt (X : ℝ)) := by ring
    exact le_of_mul_le_mul_right h3 (mul_pos hXposR hSpos)
  -- But `√X > C/c₀` and `(log X)⁴ ≥ 1` give `C < c₀·√X·(log X)⁴`.
  have hNX : (N : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXN
  have hSgt : C / c₀ < Real.sqrt (X : ℝ) := by
    rw [Real.lt_sqrt (div_nonneg hC.le hc₀pos.le)]
    linarith [hN, hNX]
  have hL4 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog1 4
    simpa using h
  have hgt : C < c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 := by
    have h1 : C < c₀ * Real.sqrt (X : ℝ) := by
      have heq : c₀ * (C / c₀) = C := mul_div_cancel₀ C hc₀pos.ne'
      calc C = c₀ * (C / c₀) := heq.symm
        _ < c₀ * Real.sqrt (X : ℝ) := mul_lt_mul_of_pos_left hSgt hc₀pos
    have h2 : c₀ * Real.sqrt (X : ℝ) * 1 ≤
        c₀ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 :=
      mul_le_mul_of_nonneg_left hL4
        (mul_nonneg hc₀pos.le (Real.sqrt_nonneg _))
    linarith [h1, h2]
  linarith [hSX, hgt]

/-- **`DyadicChiSqHyp221` is false (Phase 225, Tier A):** for `k ≠ 0`
its `a = 4` conjunct already contradicts the structural floor at
`ℓ = 3`.  Consequently the reciprocity+BV route (Phase 223) has jointly
false premises, and `OffDiagChiSqHyp222` is false by the Phase 222
equivalence. -/
theorem not_DyadicChiSqHyp221_of_225 {k : ℤ} (hk : k ≠ 0) :
    ¬ DyadicChiSqHyp221 k := by
  rintro ⟨C, hC, X₀, hb⟩
  exact not_exists_sumFourChiSq_le225 hk
    ⟨C, hC, X₀, fun X hX => (hb X hX).1⟩

/-- **`OffDiagChiSqHyp222` is false (Phase 225, Tier A corollary).** -/
theorem not_OffDiagChiSqHyp222_of_225 {k : ℤ} (hk : k ≠ 0) :
    ¬ OffDiagChiSqHyp222 k :=
  fun h => not_DyadicChiSqHyp221_of_225 hk (DyadicChiSqHyp221_of_offDiag222 h)

/-- **`FourChiSqSummedHyp223` is false (Phase 225, Tier A corollary):**
it is exactly the `a = 4` conjunct of the dyadic statistic. -/
theorem not_FourChiSqSummedHyp223_of_225 {k : ℤ} (hk : k ≠ 0) :
    ¬ FourChiSqSummedHyp223 k :=
  fun h => not_exists_sumFourChiSq_le225 hk h

/-! ## 5. Exact arithmetic of the uncontrolled piece (Tier A identities) -/

/-- **Trivial bound on the uncontrolled `a = 4` piece (Phase 225):**
`∑ fourPiece ≤ (3/2)·X·log X + 2√X·log X` for `X ≥ 16`, from
`|N₁ − N/ℓ| ≤ N ≤ X/(2ℓ) + 1` per level
(`splitCardM4_le_apCard222`, `apFinset169_card_le172`), the harmonic
bound `sum_inv_levelRange222` and `card_levelRange169_le`.  This is the
best bound on the `a = 4` piece available without a chi-square input;
it is *not* a lower bound. -/
theorem sum_fourSignedPiece_le225 {k : ℤ} (hk : k ≠ 0) {X : ℕ}
    (hX16 : 16 ≤ X) :
    (∑ ℓ ∈ levelRange169 X, fourSignedPiece221SC X ℓ k) ≤
      (3 / 2) * (X : ℝ) * Real.log (X : ℝ) +
        2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hper : ∀ ℓ ∈ levelRange169 X,
      fourSignedPiece221SC X ℓ k ≤ (X : ℝ) / (2 * (ℓ : ℝ)) + 1 := by
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
    have hN : ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ≤
        (X : ℝ) / (2 * (ℓ : ℝ)) + 1 :=
      apFinset169_card_le172 hℓp.pos _
    refine le_trans ?_ hN
    rw [fourSignedPiece221SC_eq_abs hℓp h3 hk X]
    set A4 : ℝ := ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) with hA4
    set S4 : ℝ := ((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ) with hS4
    have hS4le : S4 ≤ A4 := splitCardM4_le_apCard222 hℓp hk
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
    have hdiv : A4 / (ℓ : ℝ) ≤ A4 :=
      div_le_self222 (Nat.cast_nonneg _) hℓ1
    have hAnn : (0 : ℝ) ≤ A4 := Nat.cast_nonneg _
    have hdivnn : (0 : ℝ) ≤ A4 / (ℓ : ℝ) := by positivity
    have hS4nn : (0 : ℝ) ≤ S4 := by
      rw [hS4]
      exact Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  have hdiv : ∀ ℓ : ℕ, (X : ℝ) / (2 * (ℓ : ℝ)) = ((X : ℝ) / 2) * (ℓ : ℝ)⁻¹ := by
    intro ℓ
    rw [div_eq_mul_inv, mul_inv]
    ring
  calc (∑ ℓ ∈ levelRange169 X, fourSignedPiece221SC X ℓ k)
      ≤ ∑ ℓ ∈ levelRange169 X, ((X : ℝ) / (2 * (ℓ : ℝ)) + 1) :=
        Finset.sum_le_sum hper
    _ = ((X : ℝ) / 2) * (∑ ℓ ∈ levelRange169 X, (ℓ : ℝ)⁻¹) +
          ((levelRange169 X).card : ℝ) := by
        rw [Finset.sum_congr rfl (fun ℓ _ => by rw [hdiv ℓ] :
          ∀ ℓ ∈ levelRange169 X, (X : ℝ) / (2 * (ℓ : ℝ)) + 1 =
            ((X : ℝ) / 2) * (ℓ : ℝ)⁻¹ + 1)]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul, mul_one]
    _ ≤ ((X : ℝ) / 2) * (3 * Real.log (X : ℝ)) +
          2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (sum_inv_levelRange222 hX16) (by positivity))
          (card_levelRange169_le X hX16)
    _ = (3 / 2) * (X : ℝ) * Real.log (X : ℝ) +
          2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by ring

/-- **Gap identity (Phase 225):** the trivial-bound main term equals
`(3/2)(log X)³` times the target scale `X/(log X)²` — the trivial bound
loses exactly three log powers, so it cannot close the `a = 4` piece. -/
theorem four_trivial_gap225 {X : ℕ} (hX : 16 ≤ X) :
    (3 / 2) * (X : ℝ) * Real.log (X : ℝ) =
      ((3 / 2) * (Real.log (X : ℝ)) ^ 3) *
        ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
  have hLne : Real.log (X : ℝ) ≠ 0 :=
    (by linarith [one_le_log_of_ge_sixteen221 hX] :
      (0 : ℝ) < Real.log (X : ℝ)).ne'
  field_simp

/-- **Uniform-Hecke scale gap (Phase 225):** the summed nonprincipal
C220 scale of `sum_chiSqNP_le_of_uniform224` equals `X·(log X)³` times
the dyadic scale — one full power of `X` and three logs too large, in
addition to concerning the canonical family. -/
theorem uniformHecke_scale_gap225 {X : ℕ} (hL : Real.log (X : ℝ) ≠ 0) :
    (X : ℝ) ^ 2 * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 =
      ((X : ℝ) * (Real.log (X : ℝ)) ^ 3) *
        ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := by
  field_simp

/-! ## 6. Single-`d` glue (Tier B): GroupedSq + SingleD → BDH → Signed -/

/-- **BDH from grouped + single-`d` (Phase 225 glue):**
`GroupedSqHyp222 k + SingleDSumHyp222 C (A+1) ⟹ ∃ C' ≥ 0,
KummerBDHHyp221 C' A k`.  Phase 222BDH proved the per-`X` assembly
(`sum_bdhTerm_le_of_singleD222`) conditional on the diagonal fitting
the scale at that `X`; the diagonal fits eventually
(`diagBound_medium_le_scale_eventually222`, constant `1`), and the
finite adjustment (`exists_forall_ge_two_le_of_eventual222`) upgrades
the eventual bound to the `∀ X ≥ 2` form of `KummerBDHHyp221`. -/
theorem exists_kummerBDHHyp221_of_grouped_singleD225 {k : ℤ} (hk : k ≠ 0)
    {A : ℕ} {C : ℝ} (hgroup : GroupedSqHyp222 k)
    (hsingle : SingleDSumHyp222 C (A + 1)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ KummerBDHHyp221 C' A k := by
  obtain ⟨Xdiag, hDiag⟩ := diagBound_medium_le_scale_eventually222 A
  have hev : ∀ X ≥ max Xdiag 3,
      (∑ ℓ ∈ mediumRange221 X, bdhTerm221 X ℓ k) ≤
        (|C| + 1) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1)) := by
    intro X hX
    have hXdiag : Xdiag ≤ X := le_trans (le_max_left Xdiag 3) hX
    have hX3 : 3 ≤ X := le_trans (le_max_right Xdiag 3) hX
    have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_nat221 hX3
    have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
    have hdiagX : ((mediumRange221 X).card : ℝ) *
          (2 * (X : ℝ) + 4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)) ≤
        (1 : ℝ) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := by
      simpa using hDiag X hXdiag
    have hbdhX := sum_bdhTerm_le_of_singleD222 hk hgroup hlog1 hdiagX
      (hsingle X hlog1)
    rw [mul_div_assoc] at hbdhX
    have hscnn : (0 : ℝ) ≤ (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) :=
      div_nonneg (by positivity) (pow_nonneg hLpos.le _)
    have hmono : (1 + C) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1)) ≤
        (|C| + 1) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hscnn
    linarith [hbdhX, hmono]
  have hf : ∀ X : ℕ, 0 ≤ ∑ ℓ ∈ mediumRange221 X, bdhTerm221 X ℓ k := by
    intro X
    apply Finset.sum_nonneg
    intro ℓ _
    unfold bdhTerm221
    positivity
  have hg : ∀ X : ℕ, 2 ≤ X →
      0 < (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := by
    intro X hX2
    have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
    exact div_pos (by positivity) (pow_pos (Real.log_pos hX1) _)
  obtain ⟨C', hC'nn, hC'⟩ := exists_forall_ge_two_le_of_eventual222
    (f := fun X => ∑ ℓ ∈ mediumRange221 X, bdhTerm221 X ℓ k)
    (g := fun X => (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1))
    hf hg (by positivity) hev
  refine ⟨C', hC'nn, fun X hX2 => ?_⟩
  have h := hC' X hX2
  rwa [← mul_div_assoc] at h

/-- **Signed remainder via the single-`d` route (Phase 225 glue):**
`GroupedSqHyp222 k + SingleDSumHyp222 C (A+1)` (`4 ≤ A`) plus
`DedekindNZ222 k hk` (small) and `LargeChiSqHyp222 k` (large) imply
`KummerSignedRemainder220 k`, composed through the BDH glue above and
Phase 222's `KummerSignedRemainder220_of_BDH222`. -/
theorem KummerSignedRemainder220_of_singleD_route225 {k : ℤ} (hk : k ≠ 0)
    {A : ℕ} (hA : 4 ≤ A) {C : ℝ}
    (hgroup : GroupedSqHyp222 k) (hsingle : SingleDSumHyp222 C (A + 1))
    (hs : DedekindNZ222 k hk) (hl : LargeChiSqHyp222 k) :
    KummerSignedRemainder220 k := by
  obtain ⟨C', hC'nn, hBDH⟩ := exists_kummerBDHHyp221_of_grouped_singleD225
    hk hgroup hsingle
  have hBDHpos : KummerBDHHyp221 (C' + 1) A k := by
    intro X hX2
    have h := hBDH X hX2
    have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
    have hgpos : (0 : ℝ) ≤ (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) :=
      (div_pos (by positivity)
        (pow_pos (Real.log_pos hX1) _)).le
    have heq : (C' + 1) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) =
        C' * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) +
          (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := by ring
    rw [heq]
    linarith [h, hgpos]
  exact KummerSignedRemainder220_of_BDH222 (by linarith) hA hk hBDHpos hs hl

/-! ## 7. Remaining graph edges (wrappers composing proved implications) -/

/-- **Off-diagonal route (Phase 225 wrapper):**
`OffDiagChiSqHyp222 k → KummerSignedRemainder220 k` via the Phase 222
reduction to the dyadic statistic and Phase 221 assembly.  (The
premise is false for `k ≠ 0` by `not_OffDiagChiSqHyp222_of_225`; the
implication is recorded for graph completeness.) -/
theorem KummerSignedRemainder220_of_offDiag225 {k : ℤ} (hk : k ≠ 0)
    (h : OffDiagChiSqHyp222 k) : KummerSignedRemainder220 k :=
  KummerSignedRemainder220_of_dyadicChiSq221 hk
    (DyadicChiSqHyp221_of_offDiag222 h)

/-- `OffDiagChiSqHyp222 k → SignedKummerInput225 k` (companion wrapper). -/
theorem signedKummerInput225_of_offDiag225 {k : ℤ}
    (h : OffDiagChiSqHyp222 k) : SignedKummerInput225 k :=
  signedKummerInput225_of_dyadic221 (DyadicChiSqHyp221_of_offDiag222 h)

/-! ## 8. Task-named minimal set: weighted `a = 4` bound, `FourPartHyp225`, master -/

/-- **Per-level trivial bound (Phase 225):** the collapsed `a = 4` piece
`|N₁ − N/ℓ|` is at most `N ≤ X/(2ℓ) + 1`
(`fourSignedPiece221SC_eq_abs`, `splitCardM4_le_apCard222`,
`apFinset169_card_le172`). -/
theorem fourSignedPiece_le225 {k : ℤ} (hk : k ≠ 0) {X ℓ : ℕ}
    (hℓ : ℓ ∈ levelRange169 X) :
    fourSignedPiece221SC X ℓ k ≤ (X : ℝ) / (2 * (ℓ : ℝ)) + 1 := by
  obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
  have hN : ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ≤
      (X : ℝ) / (2 * (ℓ : ℝ)) + 1 :=
    apFinset169_card_le172 hℓp.pos _
  refine le_trans ?_ hN
  rw [fourSignedPiece221SC_eq_abs hℓp h3 hk X]
  set A4 : ℝ := ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) with hA4
  set S4 : ℝ := ((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ) with hS4
  have hS4le : S4 ≤ A4 := splitCardM4_le_apCard222 hℓp hk
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have hdiv : A4 / (ℓ : ℝ) ≤ A4 :=
    div_le_self222 (Nat.cast_nonneg _) hℓ1
  have hAnn : (0 : ℝ) ≤ A4 := Nat.cast_nonneg _
  have hdivnn : (0 : ℝ) ≤ A4 / (ℓ : ℝ) := by positivity
  have hS4nn : (0 : ℝ) ≤ S4 := by
    rw [hS4]
    exact Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

/-- **Weighted trivial bound on the `a = 4` piece (Phase 225):**
`∑_ℓ (2ℓ)⁻¹·‖N₁ − N/ℓ‖ ≤ X/2 + (3/2)·log X` for `X ≥ 16`, where the
norm is `fourSignedPiece221SC X ℓ k = |N₁ − N/ℓ|`
(`fourSignedPiece221SC_eq_abs`).  Per level
`(2ℓ)⁻¹·(X/(2ℓ)+1) = (X/4)·ℓ⁻² + (1/2)·ℓ⁻¹`; summing uses
`∑ℓ⁻² ≤ 2` (`sum_inv_sq_levelRange222`) and `∑ℓ⁻¹ ≤ 3·log X`
(`sum_inv_levelRange222`).  This is `O(X)`, **not** `O(X/log X)`:
see `four_weighted_gap225`. -/
theorem sum_weighted_fourSignedPiece_le225 {k : ℤ} (hk : k ≠ 0) {X : ℕ}
    (hX16 : 16 ≤ X) :
    (∑ ℓ ∈ levelRange169 X,
        (2 * (ℓ : ℝ))⁻¹ * fourSignedPiece221SC X ℓ k) ≤
      (X : ℝ) / 2 + (3 / 2) * Real.log (X : ℝ) := by
  have hw : ∀ ℓ : ℕ, (2 * (ℓ : ℝ))⁻¹ * ((X : ℝ) / (2 * (ℓ : ℝ)) + 1) =
      ((X : ℝ) / 4) * ((ℓ : ℝ)⁻¹) ^ 2 + (1 / 2) * (ℓ : ℝ)⁻¹ := by
    intro ℓ
    rw [div_eq_mul_inv, mul_inv]
    ring
  calc (∑ ℓ ∈ levelRange169 X,
        (2 * (ℓ : ℝ))⁻¹ * fourSignedPiece221SC X ℓ k)
      ≤ ∑ ℓ ∈ levelRange169 X,
          (2 * (ℓ : ℝ))⁻¹ * ((X : ℝ) / (2 * (ℓ : ℝ)) + 1) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        exact mul_le_mul_of_nonneg_left (fourSignedPiece_le225 hk hℓ)
          (by positivity)
    _ = ((X : ℝ) / 4) * (∑ ℓ ∈ levelRange169 X, ((ℓ : ℝ)⁻¹) ^ 2) +
          (1 / 2) * (∑ ℓ ∈ levelRange169 X, (ℓ : ℝ)⁻¹) := by
        rw [Finset.sum_congr rfl (fun ℓ _ => hw ℓ :
          ∀ ℓ ∈ levelRange169 X,
            (2 * (ℓ : ℝ))⁻¹ * ((X : ℝ) / (2 * (ℓ : ℝ)) + 1) =
              ((X : ℝ) / 4) * ((ℓ : ℝ)⁻¹) ^ 2 + (1 / 2) * (ℓ : ℝ)⁻¹)]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ((X : ℝ) / 4) * 2 + (1 / 2) * (3 * Real.log (X : ℝ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (sum_inv_sq_levelRange222 hX16)
            (by positivity))
          (mul_le_mul_of_nonneg_left (sum_inv_levelRange222 hX16)
            (by norm_num))
    _ = (X : ℝ) / 2 + (3 / 2) * Real.log (X : ℝ) := by ring

/-- **Weighted gap identity (Phase 225):** the main term `X/2` of the
weighted trivial bound is `((log X)²/2)` times the target scale
`X/(log X)²` — the trivial bound loses exactly two log powers against
`KummerSignedRemainder220`, so it cannot close the `a = 4` piece at
that scale (nor even at `X/log X`, by `four_weak_gap225`). -/
theorem four_weighted_gap225 {X : ℕ} (hL : Real.log (X : ℝ) ≠ 0) :
    (X : ℝ) / 2 =
      (((Real.log (X : ℝ)) ^ 2) / 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
  field_simp

/-- **Weak-scale gap identity (Phase 225):** `X/log X` is `(log X)` times
the target scale `X/(log X)²`.  Hence an `a = 4` input of size
`O(X/log X)` summed with an `O(X/(log X)²)` `a = k` piece gives only
`O(X/log X)` in total, with ratio `(log X) → ∞` to the
`KummerSignedRemainder220` scale: no fixed constant `C'` is obtained
from that input alone.  What `X/(log X)²` requires is exactly
`∑ fourPiece ≤ C·X/(log X)²` (`FourSignedRemainder221SC`). -/
theorem four_weak_gap225 {X : ℕ} (hL : Real.log (X : ℝ) ≠ 0) :
    (X : ℝ) / Real.log (X : ℝ) =
      (Real.log (X : ℝ)) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
  field_simp

/-- **`a = 4` named bound at the dyadic scale (Phase 225; open/named):**
the summed *repaired* `a = 4` statistic `chiRepFour225` (principal
exponent `j = ℓ` excluded, §1) is `O(X√X/(log X)⁶)`, in parallel with
`KChiSqOnly225`.  Unlike the old `a = 4` conjunct of
`DyadicChiSqHyp221` — false by §4 — this has structural floor `0`.
It is exactly `FourRepChiSq225` (`fourPartHyp225_iff225`). -/
def FourPartHyp225 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, chiRepFour225 X ℓ k) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- `FourPartHyp225` is the repaired `a = 4` chi-square bound. -/
theorem fourPartHyp225_iff225 {k : ℤ} :
    FourPartHyp225 k ↔ FourRepChiSq225 k := Iff.rfl

/-- **The `a = 4` piece at the `X/(log X)²` scale from `FourPartHyp225`
(Phase 225):** Cauchy–Schwarz in `j` and in `ℓ` at the repaired
statistic (`FourSignedRemainder221SC_of_repFour225`).  This is the
precise `a = 4` input that `KummerSignedRemainder220` requires. -/
theorem FourSignedRemainder221SC_of_fourPart225 {k : ℤ}
    (h : FourPartHyp225 k) : FourSignedRemainder221SC k :=
  FourSignedRemainder221SC_of_repFour225 (fourPartHyp225_iff225.mp h)

/-- **Master theorem from the minimal named set (Phase 225, Tier A as
an implication):** `KChiSqOnly225 k → FourPartHyp225 k →
KummerSignedRemainder220 k` (`k ≠ 0`).  The `a = k` half controls the
`k` piece at `O(X/(log X)²)` (`KSignedRemainder221SC_of_KChiSqOnly225`);
the repaired `a = 4` half controls the `4` piece at the same scale
(the dispatch above); adding the pieces
(`KummerSignedRemainder221SC_iff_split`, `_iff220`) gives the signed
remainder.  Composed here through `SignedKummerInput225`. -/
theorem master_of_named225 {k : ℤ} (hk : k ≠ 0)
    (hkchi : KChiSqOnly225 k) (h4 : FourPartHyp225 k) :
    KummerSignedRemainder220 k :=
  master_of_all_named225 hk
    (signedKummerInput225_of_halves225 (fourPartHyp225_iff225.mp h4) hkchi)

/-- **`master_of_named225` via the explicit split (Phase 225):** the
same implication proved by adding the two piece remainders
`∑ fourPiece, ∑ kPiece ≤ C·X/(log X)²` — the honest arithmetic any
sufficient `a = 4` input must meet. -/
theorem master_of_named225_split225 {k : ℤ} (hk : k ≠ 0)
    (hkchi : KChiSqOnly225 k) (h4 : FourPartHyp225 k) :
    KummerSignedRemainder220 k :=
  (KummerSignedRemainder221SC_iff220 hk).mp
    (KummerSignedRemainder221SC_iff_split.mpr
      ⟨FourSignedRemainder221SC_of_fourPart225 h4,
       KSignedRemainder221SC_of_KChiSqOnly225 hk hkchi⟩)

end ProofGen.Erdos479
