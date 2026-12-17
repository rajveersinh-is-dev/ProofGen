# DISC_B — Kummer remainder / terminal package: new reductions

**Repo:** `C:\Users\davea\OneDrive\Desktop\ProofGen`, branch `erdos-479-phase9`,
HEAD `072ab21` (Phase 235 committed).
**Scope:** research memo only. No Lean file was edited; no build was run.
Phase 236 files (`Phase236VerticalL1Assembly.lean`, `Phase236LogDerivDist.lean`)
were not read or touched.
**Read for this memo:** `ProofGen/Erdos479/Phase220SignedMaster.lean`,
`Phase220Canonical.lean`, `Phase220Cubic.lean`, `Phase220Quadratic.lean`,
`Phase221SignedCollapse.lean`, `Phase221DyadicCS.lean`, `Phase225SignedAssembly.lean`,
`Phase226KChiSq.lean`, `Phase226FourPart.lean`, `Phase227CubicReciprocity.lean`,
`Phase227EqualValueK.lean`, `Phase227FourCubic.lean`, `Phase228Discover1–4.lean`,
`Phase228Discover3.lean`, `Phase229WeakKummer.lean`, `Phase229DSq.lean`,
`Phase229Geo.lean`, `Phase230WeakFour.lean`, `Phase230Consolidate.lean`,
`Phase230GeoConst.lean`, `Phase231CanonicalChain.lean`, `Phase231Harvest.lean`,
`Phase235OrbitKummer.lean`, `Phase97ExplicitConductor.lean`,
`Phase170NotAvgCheb.lean`, `Phase183APDevSmall.lean`,
`ProofGen/Erdos479/AGENTS.md`, `research/classification/PHASE_LEDGER.md`,
`research/wave1/DISC_3_computational.md`.

**Claim labels.** `[PROVED]` = a theorem exists in the tree (name + file:line).
`[NEW-LEAN]` = a precise new Lean statement proposed here, with a proof plan from
proved lemmas. `[EVIDENCE]` = computation / numerics only. `[OPEN]` = named open
hypothesis. `[NO-GO]` = a proved or audited impossibility.

**Classification convention** (project `AGENTS.md`): discovery class 1–5
(1 = paper-worthy, 5 = minor glue); problem difficulty 1–5 (1 = easiest).
Erdős 479 is **OPEN**; nothing here proves an infinitude.

---

## Ranked index

| # | Idea | Category | Class | Diff. | Status |
|---|---|---|---|---|---|
| 1 | Orbit–within decomposition of `χ²` and the exact `ℓ = 3` interpolation (`orbit = (3/2)·adev²`, `within = D²/2`) | (b) | 3 | 3 | [NEW-LEAN] finite algebra |
| 2 | Orbit-only terminal package at the sharp `(log X)^5` scale | (a) | 2 | 4 | [NEW-LEAN] weakening + CS |
| 3 | Refutation of `KChiSqOnly225 4` (and eight live dependants) at `k = 4` | (c) | 2 | 4 | [NEW-LEAN] assembly of [PROVED] |
| 4 | `k`-independence of the whole `a = 4` half: `FourRepChiSq225` is one proposition for all `k ≠ 0` | (a)/(b) | 3 | 2 | [NEW-LEAN] |
| 5 | Orbit-1 identity for the terminal remainder, and orbit sums as Ramanujan sums | (b) | 3 | 3 | [NEW-LEAN] |
| 6 | Twist-transitivity normal form: `min` of `χ²` over admissible twists is the orbit part | (b) | 2 | 4 | [NEW-LEAN] |
| 7 | Exact split `FourChiSqLogFive ↔ Orbit + Within`; the within part is the intrinsic excess | (a) | 3 | 4 | [NEW-LEAN] |
| 8 | The canonical `C220` fork: norm-form `χ²` hypotheses are false at every square `k` | (c) | 3 | 4 | [NEW-LEAN] |
| 9 | Retire the dead Phase 141 terminal line (`AveragedChebotarev`, `SecondMoment`) | (c) | 4 | 2 | [PROVED] refutations already in tree |
| 10 | Hecke first-moment / second-moment split audit of the orbit and within parts | (b) | 3 | 5 | [NEW-LEAN] + [OPEN] |

On (d): see §4, "No new unconditional instance found" (a [NO-GO] audit).

---

## 1. Top 3 in full detail

### Top 1. Orbit–within decomposition of `χ²`, and its exact `ℓ = 3` readout

**Class / difficulty.** Discovery class **3** (a structural identity, not yet a
bound), problem difficulty **3**.
**Category.** (b): exact identity exploiting Phase 235 orbit invariance.
**Status.** [NEW-LEAN]; every ingredient is [PROVED].

**Exact existing anchors.**
- `chiSq221_eq_sum_sq_sub235` (`Phase235OrbitKummer.lean:337`):
  `χ² = ∑_v N_v² − N²/(2ℓ)`.
- `orbitCount235` (`Phase235OrbitKummer.lean:455`) and
  `sum_orbitCount235` (`:540`): `∑_d O_d = N`.
- `sum_sq_sub_mean228` (`Phase228Discover3.lean:120`): the algebraic identity
  `∑(f v − N/m)² = ∑ f v² − N²/m`.
- `chiRepFour225_eq_sum_sq_sub228` (`Phase228Discover3.lean:225`) and
  `chiRepFour225_three_eq_adev_diff226` (`Phase226FourPart.lean:504`).
- `sum_residueCount221` (`Phase221DyadicCS.lean:127`).

**New Lean statement.**
```lean
noncomputable def orbitWeighted235 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) : ℝ :=
  ∑ d ∈ (2 * ℓ).divisors,
    (1 / (Nat.totient d : ℝ)) *
      (orbitCount235 z X ℓ a E d -
        (Nat.totient d : ℝ) * ((apFinset169 X ℓ E).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2

noncomputable def withinOrbit235 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) : ℝ :=
  ∑ d ∈ (2 * ℓ).divisors,
    ∑ v ∈ (rootsOfUnityFinset221 (2 * ℓ)).filter (fun v => orderOf v = d),
      (residueCount221 z X ℓ a E v - orbitCount235 z X ℓ a E d / (Nat.totient d : ℝ)) ^ 2

theorem chiSq221_eq_withinOrbit_add_orbitWeighted235
    {z : ℕ → ℕ → ℤ → ℂ} {X ℓ : ℕ} {a : ℤ} {E : Finset ℕ} (hℓ : 0 < ℓ)
    (hz : ∀ p ∈ apFinset169 X ℓ E, (z p ℓ a) ^ (2 * ℓ) = 1) :
    chiSq221 z X ℓ a E = withinOrbit235 z X ℓ a E + orbitWeighted235 z X ℓ a E
```
Support-aware `a = 4` version over `μ_ℓ` (needed because at `a = 4` the true
support is `μ_ℓ`, not `μ_{2ℓ}`):
```lean
noncomputable def orbitWeightedFour235 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ∑ d ∈ ℓ.divisors,
    (1 / (Nat.totient d : ℝ)) *
      (∑ v ∈ (rootsOfUnityFinset221 ℓ).filter (fun v => orderOf v = d),
          residueCount221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) v -
        (Nat.totient d : ℝ) * ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)) ^ 2

theorem orbitWeightedFour_three235 (k : ℤ) (X : ℕ) :
    orbitWeightedFour235 X 3 k =
      (3 / 2) * ((cubeCount225 X k 1 : ℝ) -
        ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3) ^ 2

theorem withinOrbitFour_three235 (k : ℤ) (X : ℕ) :
    withinOrbitFour235 X 3 k = (1 / 2) * (cubeDiff225 X k) ^ 2
```

**Proof plan.**
1. Partition `μ_{2ℓ}` by `orderOf`; `sum_orbitCount235` gives the fibre sums
   `O_d`.
2. On each fibre apply `sum_sq_sub_mean228` with `m = φ(d)`, `N = O_d` and
   `card = φ(d)` (from `card_rootsOfUnityFinset221` plus the standard
   `∑_{d ∣ m} φ(d) = m`). Cross term gives
   `φ(d)·(O_d/φ(d) − N/(2ℓ))² = (1/φ(d))(O_d − φ(d)N/(2ℓ))²`.
3. At `a = 4`, `chiRepFour225` is the centred sum over `μ_ℓ`
   (`chiRepFour225_eq_sum_sq_sub228`); repeat 1–2 with `m = ℓ`.
4. Read at `ℓ = 3`: `O_1 = N₁`, `O_3 = N − N₁`, so
   `orbitWeightedFour = (N₁−N/3)² + (1/2)(N/3−N₁)² = (3/2)(N₁−N/3)²`
   and `withinOrbitFour = (N_ω−O_3/2)² + (N_{ω²}−O_3/2)² = D²/2`.
   Summing reproduces `chiRepFour225_three_eq_adev_diff226`.

**Novelty vs the record.** Phase 235 defines `orbitPearson235` as an
*unweighted* aggregate and proves only twist invariance
(`orbitPearson235_twist_eq235`, `Phase235OrbitKummer.lean:531`). It contains
no decomposition of `χ²`, and its `μ_{2ℓ}` expectation is the wrong support at
`a = 4` (the structural floor `N²/(2ℓ)` of `chiSqFour225_floor`,
`Phase225SignedAssembly.lean:212`, is exactly the mismatch). Phase 226 has the
`ℓ = 3` real/imaginary split but no orbit interpretation. The computational
note `research/wave1/DISC_3_computational.md:342` explicitly asked for
`χ² = orbitTerm + withinOrbitTerm` with `withinOrbitTerm ≥ 0`; this is that
identity with explicit weights, plus the exact `ℓ = 3` readout.

**Exact next Lean step.** Prove
`orbitCount235_eq_sum_filter : orbitCount235 z X ℓ a E d = ∑_{v ∈ filter (orderOf = d)} N_v`
(definitional after `Finset.sum_fiberwise_of_maps_to`), then the per-fibre
identity `∑_{v∈filter} (N_v − N/m)² = ∑_{v∈filter}(N_v − O_d/φ(d))² + (1/φ(d))(O_d − φ(d)N/m)²`
by `sum_sq_sub_mean228` and `field_simp`.

---

### Top 2. Orbit-only terminal package at the sharp `(log X)^5` scale

**Class / difficulty.** Discovery class **2** (a genuine weakening of a live
terminal input), problem difficulty **4**.
**Category.** (a): strictly weaker sufficient form of `MixedWeak229` /
`FourRepChiSq225`.
**Status.** [NEW-LEAN] definitions + implications; all analytic facts used are
[PROVED].

**Exact existing anchors.**
- `fourSignedPiece221SC_eq_abs` (`Phase221SignedCollapse.lean:369`),
  `kSignedPiece221SC_eq_abs` (`:408`), `FourSignedRemainder221SC` (`:624`),
  `KSignedRemainder221SC` (`:631`),
  `KummerSignedRemainder221SC_iff_split` (`:657`),
  `KummerSignedRemainder221SC_iff220` (`:706`).
- `sum_sqrt_le_sqrt_card_mul221` (`Phase221DyadicCS.lean:589`),
  `dyadic_arith221` (`:711`), `card_levelRange169_le`
  (`Phase169AvgCheb.lean:760`).
- `fourSignedPiece_le_sqrt_chiRep225` (`Phase225SignedAssembly.lean:236`).
- `FourChiSqLogFive230` (`Phase230WeakFour.lean:190`) and
  `FourChiSqLogFive230_of_fourRepChiSq225` (`:252`);
  `logFive_not_O_master230` (`:570`).
- `KChiSqOnly225_of_weakK229` (`Phase229WeakKummer.lean:634`).

**New Lean statement.**
```lean
def OrbitKLogFive235 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X,
        orbitWeighted235 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

def OrbitFourLogFive235 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, orbitWeightedFour235 X ℓ k) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

theorem KummerSignedRemainder220_of_orbitPair235 {k : ℤ} (hk : k ≠ 0)
    (hK : OrbitKLogFive235 k) (h4 : OrbitFourLogFive235 k) :
    KummerSignedRemainder220 k

theorem orbitKLogFive235_of_weakK229 {k : ℤ} (hk : k ≠ 0)
    (h : WeakK229 k) : OrbitKLogFive235 k

theorem orbitFourLogFive235_of_fourChiSqLogFive230 {k : ℤ}
    (h : FourChiSqLogFive230 k) : OrbitFourLogFive235 k
```

**Proof plan.**
1. From Top 1, `(N₁ − N/m)²` is the `d = 1` summand of `orbitWeighted235`
   (`O_1 = N₁` because `orderOf v = 1 ↔ v = 1`), hence
   `(N₁ − N/m)² ≤ orbitWeighted235` by `Finset.single_le_sum` and nonnegativity.
2. `kSignedPiece221SC = |N₁ − N/(2ℓ)|` (`kSignedPiece221SC_eq_abs` together
   with `residueCount221SC_k_eq`, `Phase221SignedCollapse.lean:172`), so
   `kSignedPiece221SC ≤ √(orbitWeighted235)`.
   Likewise `fourSignedPiece221SC ≤ √(orbitWeightedFour235)` since
   `orbitWeightedFour235 = (ℓ/(ℓ−1))·piece² ≥ piece²`.
3. Cauchy–Schwarz in `ℓ` (`sum_sqrt_le_sqrt_card_mul221`) and
   `card ≤ 2√X·logX`:
   `∑√orbit ≤ √(2√X·logX · C·X√X/(logX)^5) = √(2C)·X/(logX)²`.
   This is the arithmetic of `dyadic_arith221`, whose final step only uses
   `(logX)^4 ≤ (logX)^5`; a `(logX)^5` hypothesis is therefore already enough
   (new variant `orbit_arith235`, same proof as `dyadic_arith221` with the
   `hle2` weakening removed).
4. Add the two pieces and apply `KummerSignedRemainder221SC_iff_split` then
   `_iff220`.
5. `orbitFourLogFive235_of_fourChiSqLogFive230`: `orbitWeightedFour235 ≤ chiRep`
   by the `μ_ℓ` decomposition (within ≥ 0), and `chiRep ≤ chiSq221` by
   `chiRepFour225_le_chiSq221` (`Phase225SignedAssembly.lean:221`).
6. `orbitKLogFive235_of_weakK229`: `WeakK229 → SummedChiSqK229`
   (`Phase229WeakKummer.lean:388`), and `X·logX ≤ X√X/(logX)^5` eventually.

**Novelty vs the record.** The record's weakest sufficient `a = 4` inputs are
`FourChiSqLogFive230` (`Phase230WeakFour.lean:190`) and `WeakFour230`
(`:145`). `OrbitFourLogFive235` is implied by the former and still sufficient,
but drops the within-orbit part exactly; `OrbitKLogFive235` likewise drops the
within part of the `a = k` statistic. At `(logX)^q` the Cauchy–Schwarz route
gives `X/(logX)^{(q−1)/2}`, so `q = 5` is the exact last exponent that reaches
`X/(logX)²`: this is a sharpened, orbit-only version of the Phase 230 frontier,
not a new scale trick.

**Exact next Lean step.** `theorem orbit_arith235` (copy `dyadic_arith221` with
`(logX)^5` in place of `(logX)^6`), then
`theorem kSignedPiece_le_sqrt_orbit235` from the `d = 1` summand.

---

### Top 3. Refutation of `KChiSqOnly225 4` and eight live dependants at `k = 4`

**Class / difficulty.** Discovery class **2** (a refutation that closes the
`χ²` route at a canonical good `k`), problem difficulty **4** (Kummer wall).
**Category.** (c): kills a currently-live named hypothesis by contradiction with
an already-proved theorem.
**Status.** [NEW-LEAN] three-line assembly of [PROVED] theorems.

**Exact existing anchors.**
- `E4'_subset` (`Phase97ExplicitConductor.lean:872`): `E4' ℓ k ⊆ {2, ℓ}`.
- `Ek'_subset` (`Phase97ExplicitConductor.lean:894`):
  `Ek' ℓ k ⊆ {2, ℓ} ∪ pf(k)`.
- `not_exists_sumFourChiSq_le225` (`Phase225SignedAssembly.lean:575`):
  for `k ≠ 0`, `¬ ∃ C > 0, ∃ X₀, ∀ X ≥ X₀,
  ∑_ℓ chiSq221 powResidueVal169 X ℓ 4 (E4' ℓ k) ≤ C·X√X/(logX)^6`.
- `KChiSqOnly225` (`Phase225SignedAssembly.lean:315`).
- `kChiSqOnly225_iff_equalValueKHyp226` (`Phase226KChiSq.lean:400`).
- `KChiSqOnly225_of_weakK229` (`Phase229WeakKummer.lean:634`),
  `weakK229_iff_summedChiSqK229` (`:388`).
- `KChiSqOnly225_of_weak228` (`Phase228Discover4.lean:410`).
- `MixedWeak229` (`Phase229WeakKummer.lean:707`), `MixedWeak230`
  (`Phase230WeakFour.lean:278`), `SignedKummerInput225`
  (`Phase225SignedAssembly.lean:338`), `UniformEquidK227`
  (`Phase227EqualValueK.lean:302`), `KChiSqOnly225_of_uniformEquid227`
  (`Phase227EqualValueK.lean:377`).

**New Lean statement.**
```lean
theorem apFinset169_eq_of_subset_pair235 {X ℓ : ℕ} (hℓ : ℓ.Prime)
    {E : Finset ℕ} (hE : E ⊆ {2, ℓ}) :
    apFinset169 X ℓ E = apFinset169 X ℓ ∅

theorem apFinset169_Ek_four_eq_E4_four235 {X ℓ : ℕ} (hℓ : ℓ.Prime) :
    apFinset169 X ℓ (Ek' ℓ (4 : ℤ)) = apFinset169 X ℓ (E4' ℓ (4 : ℤ))

theorem chiSq221_Ek_four_eq235 {X ℓ : ℕ} (hℓ : ℓ.Prime) :
    chiSq221 powResidueVal169 X ℓ (4 : ℤ) (Ek' ℓ (4 : ℤ)) =
      chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ (4 : ℤ))

theorem not_KChiSqOnly225_four : ¬ KChiSqOnly225 (4 : ℤ)

theorem not_EqualValueKHyp226_four : ¬ EqualValueKHyp226 (4 : ℤ)
theorem not_WeakK229_four : ¬ WeakK229 (4 : ℤ)
theorem not_SummedChiSqK229_four : ¬ SummedChiSqK229 (4 : ℤ)
theorem not_WeakKummerHyp228_four : ¬ WeakKummerHyp228 (4 : ℤ)
theorem not_MixedWeak229_four : ¬ MixedWeak229 (4 : ℤ)
theorem not_MixedWeak230_four : ¬ MixedWeak230 (4 : ℤ)
theorem not_SignedKummerInput225_four : ¬ SignedKummerInput225 (4 : ℤ)
theorem not_UniformEquidK227_four : ¬ UniformEquidK227 (4 : ℤ)
```

**Proof plan.**
1. For `p ∈ apFinset169 X ℓ E` one has `2ℓ ∣ p − 1`, `p` prime. If `p ∈ E ⊆ {2,ℓ}`
   then `p = 2` (so `2ℓ ∣ 1`, impossible for `ℓ ≥ 2`) or `p = ℓ`
   (`2ℓ ∣ ℓ − 1`, impossible). Hence the `p ∉ E` condition is automatic and
   `apFinset169 X ℓ E = apFinset169 X ℓ ∅`.
2. At `k = 4`, `Ek' ℓ 4 ⊆ {2,ℓ} ∪ {2} = {2,ℓ}` and `E4' ℓ 4 ⊆ {2,ℓ}` by the
   anchors; apply 1 to both.
3. Unfold `chiSq221`/`residueCount221`: both depend on `E` only through
   `apFinset169 X ℓ E`, so the sums are equal.
4. `not_KChiSqOnly225_four` is `not_exists_sumFourChiSq_le225 (k := 4)` with
   the summand rewritten by 3.
5. The dependants are the documented implication edges from §1 anchors.

**Novelty vs the record.** The record refutes the *old* `a = 4` statistic
(`not_DyadicChiSqHyp221_of_225`, `Phase225SignedAssembly.lean:691`,
`not_OffDiagChiSqHyp222_of_225` `:698`, `not_FourChiSqSummedHyp223_of_225`
`:704`) but never the *repaired/`a = k`* statistic `KChiSqOnly225`. Phase 229
and 230 treat `KChiSqOnly225` as open and use it as a live sufficient input
(`Phase229WeakKummer.lean:634`, `Phase230WeakFour.lean:293`). This refutes it at
`k = 4`, a fully allowed terminal `k` (even, `≠ 0, ±1`), and hence the whole
`χ²` cluster there. It is consistent with the target: `A(4)` is expected
infinite (census `H(4; 10^8) = 3 004 050`, [EVIDENCE],
`research/wave1/DISC_3_computational.md` §2.8). So this kills a *route*, not the
conjecture, and `KummerSignedRemainder220 4` remains [OPEN].

**Exact next Lean step.** `apFinset169_eq_of_subset_pair235` (ext + `omega`),
then `not_KChiSqOnly225_four` by
`exact not_exists_sumFourChiSq_le225 (k := (4 : ℤ)) (by norm_num) ⟨C, hC, X₀, fun X hX => by simpa only [chiSq221_Ek_four_eq235 (mem_levelRange169.mp hℓ).2.2.1] using hb X hX⟩`.

---

## 2. Ideas 4–8 (compact)

### 4. `k`-independence of the whole `a = 4` half
**Class 3 / difficulty 2. Category (a)+(b). [NEW-LEAN]**
`E4' ℓ k ⊆ {2, ℓ}` (`Phase97ExplicitConductor.lean:872`) and no AP prime is
`2` or `ℓ`, so `apFinset169 X ℓ (E4' ℓ k) = apFinset169 X ℓ ∅` for every
`k ≠ 0` (by `apFinset169_eq_of_subset_pair235`, Top 3). Hence
```lean
theorem chiRepFour225_eq235 {X ℓ : ℕ} (hℓ : ℓ.Prime) {k k' : ℤ}
    (hk : k ≠ 0) (hk' : k' ≠ 0) : chiRepFour225 X ℓ k = chiRepFour225 X ℓ k'

theorem fourRepChiSq225_iff235 {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    FourRepChiSq225 k ↔ FourRepChiSq225 k'
```
The same holds for `SummedChiRepFour229`, `UniformEquidFour229` and
`WeakFour229` (all are functions of `apFinset169 X ℓ (E4' ℓ k)` and the fixed
values `powResidueVal169 p ℓ 4`). **Novelty:** no theorem in the tree identifies
these statistics across `k`; the whole `a = 4` wall collapses to one
proposition, provable at any convenient `k ≠ 0`. **Next step:**
`Finset.sum_congr` after `unfold chiRepFour225`, or define
`chiRepFour225` directly from `apFinset169 X ℓ ∅` and prove the equality.

### 5. Orbit-1 identity for the terminal remainder; orbit sums as Ramanujan sums
**Class 3 / difficulty 3. Category (b). [NEW-LEAN]**
`kummerSignedDev220` is exactly the sum of the two `d = 1` orbit deviations:
```lean
theorem kummerSignedDev220_eq_orbitOne235 {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) :
    kummerSignedDev220 X ℓ k =
      |orbitCount235 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) 1 -
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) / (ℓ : ℝ)|
      + |orbitCount235 powResidueVal169 X ℓ k (Ek' ℓ k) 1 -
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))|
```
using `fourSignedPiece221SC_eq_abs` (`Phase221SignedCollapse.lean:369`),
`kSignedPiece221SC_eq_abs` (`:408`), `residueCount221SC_four_eq` (`:163`),
`residueCount221SC_k_eq` (`:172`) and `orderOf_eq_one_iff`.
The higher orbit counts are the Ramanujan projections of the `S_j`:
`O_d = (2ℓ)⁻¹ ∑_{j<2ℓ} c_d(j)·S_j` with `c_d(j) = ∑_{orderOf v = d} v^{−j}`; the
`d = 1` case is `c_1 ≡ 1`, i.e. `O_1 = (2ℓ)⁻¹∑_j S_j`.
**Novelty:** the record states the remainder as split-count deviations; this
makes it literally an orbit functional of Phase 235 and isolates that only the
*fixed* orbit `{1}` is consumed. **Next step:** prove the finite geometric sum
`∑_{j<2ℓ, orderOf v = d} v^{−j} = c_d(j)` by character orthogonality, then
`O_d = (2ℓ)⁻¹∑_j c_d(j) S_j` by swapping sums.

### 6. Twist-transitivity normal form: the orbit part is exactly `min` of `χ²`
**Class 2 / difficulty 4. Category (b). [NEW-LEAN]**
```lean
theorem exists_unit_pow_eq_of_orderOf_eq235 {m : ℕ} (hm : m ≠ 0) {v w : ℂ}
    (hv : v ^ m = 1) (hw : w ^ m = 1) (h : orderOf v = orderOf w) :
    ∃ u : ℕ, Nat.Coprime u m ∧ v ^ u = w

theorem exists_admissible_twist_balanced235 {z : ℕ → ℕ → ℤ → ℂ}
    (hz : Admissible220 z) :
    ∃ u : ℕ → ℕ → ℤ → ℕ,
      (∀ p ℓ a, ℓ.Prime → 3 ≤ ℓ → Nat.Coprime (u p ℓ a) (2 * ℓ)) ∧
      (∀ X ℓ a E, chiSq221 (twistZ220 z u) X ℓ a E ≤
        orbitWeighted235 z X ℓ a E + (2 * (ℓ : ℝ)) / 4) ∧
      (∀ X ℓ k, kummerSignedDevZ220 (twistZ220 z u) X ℓ k =
        kummerSignedDevZ220 z X ℓ k)
```
Proof: unit powers act transitively on each order class (cyclic `μ_m`), so
redistribute each `O_d` evenly over its `φ(d)` elements; the residual sum of
squares per orbit is `≤ φ(d)/4`, total `≤ m/4`. Admissibility is
`admissible220_twist` (`Phase220Canonical.lean:137`); signed invariance is
`kummerSignedDevZ220_twist_eq220` (`:539`); orbit invariance is
`orbitCount235_twist_eq235` (`Phase235OrbitKummer.lean:506`).
**Novelty:** Phase 235 proves invariance, not minimality. This says the
within-orbit part is exactly the part removable by an admissible twist, so any
lower bound on `χ²` valid for all admissible families must come from the orbit
part. **Next step:** prove transitivity by writing `v = g^s`, `w = g^t` in a
generator `g` of `μ_m` and solving `u·s ≡ t (mod m)` with `gcd(u, m) = 1`.

### 7. Exact split `FourChiSqLogFive ↔ Orbit + Within`; the within part is the intrinsic excess
**Class 3 / difficulty 4. Category (a). [NEW-LEAN]**
```lean
def WithinFourLogFive235 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X,
        withinOrbit235 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

theorem fourChiSqLogFive230_iff_orbit_within235 {k : ℤ} :
    FourChiSqLogFive230 k ↔
      OrbitFourGenLogFive235 k ∧ WithinFourLogFive235 k
```
where `OrbitFourGenLogFive235 k` is the `(log X)^5` bound on the *general*
`μ_{2ℓ}` orbit aggregate `orbitWeighted235` at `a = 4` (not the support-aware
`orbitWeightedFour235` of Top 2), so that the split is literally the identity
`χ² = orbit + within` summed termwise. The equivalence is from Top 1 and
`Finset.sum_add_distrib`. **Novelty:** exact decomposition of a
live hypothesis into its two intrinsic pieces; the computational note's
observation `orbit Pearson ≤ 6` while raw `χ²` grows
([EVIDENCE], `DISC_3_computational.md:227`) says the within part carries the
observed growth, so `WithinFourLogFive235` is the honest residual.
**Next step:** `rw [← Finset.sum_add_distrib]`, `Finset.sum_congr` with Top 1.

### 8. The canonical `C220` fork: norm-form `χ²` hypotheses are false at every square `k`
**Class 3 / difficulty 4. Category (c). [NEW-LEAN]**
```lean
def KChiSqOnlyC235 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueValC220 X ℓ k (Ek' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

theorem not_KChiSqOnlyC235_of_sq {k : ℤ} (hk : k ≠ 0)
    (hsq : ∃ s : ℤ, k = s ^ 2) : ¬ KChiSqOnlyC235 k
```
Proof: `pow_l_eq_quadratic220` (`Phase220Quadratic.lean`) gives
`z^ℓ = quadVal220 p k = 1` for `p ∤ k` when `k` is a square
(`quadVal220_eq_one_iff`, `Phase220Quadratic.lean:79`). Hence `S_ℓ = N`, the
`j = ℓ` term gives `χ² ≥ N²/(2ℓ)` (Top 1 machinery or `chiSqFour225_floor`),
and the `ℓ = 3` AP lower bound forces `X²/log²X ≤ C·X√X/(logX)^6`, absurd.
**Novelty:** extends the `k = 4` refutation to the canonical family at all
square `k`; it shows the norm-form `χ²` route cannot be run on `powResidueValC220`
at any square `k`, so the surviving 169 norm hypotheses are inseparable from the
opaque choice. **Next step:** `powResidueValC220_spec` + `quadVal220_eq_one_iff`
to get `z^ℓ = 1` pointwise, then the general-`E` floor
`chiSqFour_floor_general235` (prove from
`sum_norm_sq_erase_eq_two_mul_chiSq235` and
`kummerCharSum169_add_ell_of_pow_eq_one220`, `Phase220SignedMaster.lean:151`).

---

## 3. Ideas 9–10 (compact)

### 9. Retire the dead Phase 141 terminal line
**Class 4 / difficulty 2. Category (c). [PROVED] already, bookkeeping only.**
`not_AveragedChebotarevHypFour220` (`Phase220SignedMaster.lean:899`) proves
`¬ AveragedChebotarevHypFour k` for every `k ≠ 0`, and Phase 167 proves
`SecondMomentHypFour` false in the good regime. Yet
`ProofGen/Erdos479/AGENTS.md:11-13` still lists the Phase 141 terminal form
`AveragedChebotarevHypFour + AbcPow10 + SecondMomentHypFour` as "terminal".
**New Lean:** none needed;
`theorem phase141_terminal_premise_false {k : ℤ} (hk : k ≠ 0) :
    ¬ AveragedChebotarevHypFour k := not_AveragedChebotarevHypFour220 hk`
is already the refutation. **Next step:** edit the AGENTS terminal line to the
Phase 230/231 package (this is the only "kill" that is already complete).

### 10. Hecke first-moment / second-moment split audit
**Class 3 / difficulty 5. Category (b). [NEW-LEAN] with an [OPEN] input.**
`kummerCharSumC220_eq_attached224` (`Phase224HeckeUniform.lean:438`) identifies
the canonical Kummer sums with Hecke-character sums, and
`UniformHeckeHyp224` (`:584`) bounds each nonprincipal one by
`C·X/(logX)²`. By Top 1, the orbit part is a quadratic form in the class counts
`O_d = (2ℓ)⁻¹∑_j c_d(j) S_j`: it is a **first-moment** object, while the
within part is a **second-moment** (collision) object. Precise audit statement:
the uniform Hecke bound controls `∑_j |S_j|²` at scale `X²/(logX)^4` per level
(`chiSqNPFour_le_of_uniform224`, `:630`), which after summing is
`X²√X/(logX)^3` (`sum_chiSqNP_le_of_uniform224`, `:706`) — still
`X(logX)³` above the master scale. Hence a UniformHecke-style first-moment input
cannot by itself reach `FourRepChiSq225`; it must be paired with a
second-moment input for the within part. **Novelty:** turns the "orbit part is
first-moment / within part is second-moment" intuition into an exact scale
audit against the existing Hecke package. **Next step:** prove
`orbitWeighted235` is a function of `Re S_j` only through the Ramanujan
projections (Idea 5), and compare `sum_chiSqNP_le_of_uniform224`'s scale
`X²√X/(logX)³` with the master scale `X√X/(logX)^6` via a separation in the
style of `xSq_logFour_not_O_master230` (`Phase230WeakFour.lean:503`) and
`logFive_not_O_master230` (`:570`).

---

## 4. On (d): no new unconditional instance found

**[NO-GO] audit.** The only unconditional `PPowHyp219` families in the tree are
`k = ±(4)^a` and `k = ±2^i` (`Phase219AbcReplace.lean:83-99`, `:122`), i.e. the
resolved family `{0, −1, ±2^i}` of Phase 1. The reason is structural: the tree's
Bang theorem is for `a^n − b^n` with a *fixed* `b` and exponent `n`, while
`4^p − k = 2^{2p} − k` couples the exponent `2p` to a fixed additive constant.
The only `k` for which this is a pure power difference is `k = ±2^i`. Extending
to any other fixed `k` is the greatest-prime-factor problem for `4^p − k`
(Shorey–Tijdeman/Stewart shape), not in Mathlib and not derivable from Bang.
Likewise no new unconditional instance of `WeakK229`, `FourRepChiSq225`,
`MixedWeak229` or `KummerSignedRemainder220` was found: each would require
square-root cancellation in a family of Kummer/Hecke characters with growing
conductor (the Wall-1 uniformity), and the only unconditional statements at
`ℓ = 3` are qualitative densities (`tendsto_cubeAdevSq_scaled228`,
`Phase228Discover3.lean:581`; `ℓ3SplitLowerHyp170_of_density220`,
`Phase220SignedMaster.lean:869`), which miss the master scale by
`√X·(logX)⁴` (`xSq_logSq_gap229`, `Phase229DSq.lean:524`).

The one genuinely new unconditional statement reachable from the ideas above is
the orbit identity of Top 1 at `ℓ = 3`,
`orbitWeightedFour235 X 3 k = (3/2)(N₁ − N/3)²`, which composes with
`tendsto_cubeAdevSq_scaled228` to give
`orbitWeightedFour235 X 3 k = o(X²/(logX)²)` [PROVED once Top 1 lands]. This
strengthens the record's description of the `ℓ = 3` cubic statistic but does not
discharge any named hypothesis.

---

## 5. Cross-cutting observations

1. **The `a = 4` half is `k`-independent** (Idea 4). All norm statistics on the
   `E4'` side can be studied at a single `k`; the `k`-dependence of the terminal
   package is entirely in the `a = k` half.
2. **The terminal signed remainder is orbit-1 data** (Idea 5). The whole
   choice-free remainder is the deviation of the `{1}` orbit count, which is
   why it survives every admissible twist while the individual norms do not
   (`admissible220_twist` `Phase220Canonical.lean:137`,
   `kummerSignedDevZ220_twist_eq220` `:539`).
3. **`(log X)^5` is the exact Cauchy–Schwarz threshold** for a summed-`χ²`
   input at the master scale (Idea 2). The Phase 230 `FourChiSqLogFive230` is
   therefore at the natural frontier; further weakening must drop a structural
   piece (orbit/within) rather than a log power.
4. **`k = 4` is a canonical failure point** (Idea 3): there `a = k = 4`, the
   two Kummer families coincide, and the `a = 4` structural floor makes the
   `χ²` input provably false. Any proposed proof of `WeakK229 k` uniformly in
   `k` must fail there.
5. **[EVIDENCE] the orbit aggregate is `O(1)` while labelled `χ²` grows**
   (`research/wave1/DISC_3_computational.md:227`, `orbit Pearson ∈ [0,6.0]`,
   raw `χ²/N` up to 152). This is evidence, not proof, that the orbit part is
   the provable part and the within part the hard one.

---

## Appendix: names and locations used

| Name | File:line |
|---|---|
| `chiSq221_eq_sum_sq_sub235` | Phase235OrbitKummer.lean:337 |
| `sum_norm_sq_erase_eq_two_mul_chiSq235` | Phase235OrbitKummer.lean:383 |
| `orbitCount235` / `orbitPearson235` | Phase235OrbitKummer.lean:455 / :463 |
| `sum_pow_unit_of_closed235` / `orderOf_pow_unit235` | Phase235OrbitKummer.lean:471 / :495 |
| `orbitCount235_twist_eq235` / `orbitPearson235_twist_eq235` | Phase235OrbitKummer.lean:506 / :531 |
| `sum_orbitCount235` | Phase235OrbitKummer.lean:540 |
| `sum_sq_sub_mean228` | Phase228Discover3.lean:120 |
| `chiRepFour225_eq_sum_sq_sub228` | Phase228Discover3.lean:225 |
| `cubeDiffSq_le_two_chiRepThree228` | Phase228Discover3.lean:490 |
| `tendsto_cubeAdevSq_scaled228` | Phase228Discover3.lean:581 |
| `chiRepFour225_three_eq_adev_diff226` | Phase226FourPart.lean:504 |
| `cubicChiThree226_iff226` | Phase226FourPart.lean:576 |
| `chiRepFour225` / `FourRepChiSq225` / `KChiSqOnly225` | Phase225SignedAssembly.lean:179 / :325 / :315 |
| `fourSignedPiece_le_sqrt_chiRep225` | Phase225SignedAssembly.lean:236 |
| `not_exists_sumFourChiSq_le225` | Phase225SignedAssembly.lean:575 |
| `master_of_named225` | Phase225SignedAssembly.lean:1009 |
| `chiSq_k_eq_centered_add_diag226` | Phase226KChiSq.lean:228 |
| `kChiSqOnly225_iff_equalValueKHyp226` | Phase226KChiSq.lean:400 |
| `fourSignedPiece221SC_eq_abs` / `kSignedPiece221SC_eq_abs` | Phase221SignedCollapse.lean:369 / :408 |
| `KummerSignedRemainder221SC_iff_split` / `_iff220` | Phase221SignedCollapse.lean:657 / :706 |
| `sum_sqrt_le_sqrt_card_mul221` / `dyadic_arith221` | Phase221DyadicCS.lean:589 / :711 |
| `sum_residueCount221` | Phase221DyadicCS.lean:127 |
| `Admissible220` / `admissible220_twist` | Phase220Canonical.lean:100 / :137 |
| `signedSumFour_eq220` / `signedSumMk_eq220` | Phase220Canonical.lean:398 / :440 |
| `kummerSignedDevZ220_twist_eq220` | Phase220Canonical.lean:539 |
| `KummerSignedRemainder220` | Phase220Canonical.lean:682 |
| `kummerCharSum169_add_ell_of_pow_eq_one220` | Phase220SignedMaster.lean:151 |
| `not_AveragedChebotarevHypFour220` | Phase220SignedMaster.lean:899 |
| `E4'_subset` / `Ek'_subset` | Phase97ExplicitConductor.lean:872 / :894 |
| `apFinset169_three_card_lower170` | Phase170NotAvgCheb.lean:350 |
| `tendsto_apMod6Finset170_mul_log_div` | Phase170NotAvgCheb.lean:262 |
| `apFinset169_card_sub_piAP_le183` | Phase183APDevSmall.lean:604 |
| `WeakK229` / `MixedWeak229` | Phase229WeakKummer.lean:231 / :707 |
| `KChiSqOnly225_of_weakK229` | Phase229WeakKummer.lean:634 |
| `FourChiSqLogFive230` / `MixedWeak230` | Phase230WeakFour.lean:190 / :278 |
| `terminal_package230` | Phase230Consolidate.lean:347 |
| `terminal_package231` | Phase231CanonicalChain.lean:335 |
| `harvest231` | Phase231Harvest.lean:197 |
