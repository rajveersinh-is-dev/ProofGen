# Phase 40 — S3 Sector Formalization Red Team (Erdős Problem 479)

**Label:** [FORMALIZATION AUDIT — scratch-compiled + Mathlib grep]
**Scope:** lead plan for `ProofGen/Erdos479/Phase40Sector.lean` (importing
`Phase39Density`): `sectorTwoFour`, `sectorLeFour`, `SectorDensityHypFour`,
and the two implications sector-density ⟹ `DensityHypFour` ⟹ reciprocal
divergence. No Lean files edited; all Lean checks below are scratch files in
the session temp directory against the built `Phase39Density`.
**Toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`
(`lakefile.toml` pin), `.lake/packages/mathlib`.

## Verdict summary

| # | Item | Verdict |
|---|------|---------|
| 1 | Core skeleton (defs + 2 implication theorems) compiles | **PASS** — independent scratch copy, exit 0, standard axioms only |
| 2 | Filter decidability | **PASS with watch** — works *only* because of the file-local `open Classical`; removing it fails (negative probe, §2 T1) |
| 3 | `p - 1` nat subtraction / junk `p` | **PASS with watch** — bare equation `2 * ordFour p = p - 1` is *true at junk `p = 0`*; the admissibility conjunct is load-bearing (§2 T2). Never drop it |
| 4 | `j = 2` for `k`, not only for `4` | **PASS** — admissibility already gives `orderOf (k : ZMod p) = orderOf (4 : ZMod p)`; scratch iff proved (§2 T3) |
| 5 | gcd / discrete-log side condition | **PASS** — no extra conjunct needed; follows from admissibility alone via existing `discLogFour_coprime` (§2 T4) |
| 6 | Implication direction + constants | **PASS** — sector ⊆ adm ⟹ same `(c, X₀)` works; converse is false and must never be claimed (§2 T5) |
| 7 | Actual lead file `Phase40Sector.lean` | **PASS** — matches the plan statement-for-statement, `lake build` of the module exit 0; only linter warnings (§4) |
| 8 | Mathlib Chebotarev density theorem | **ABSENT** — zero case-insensitive `Chebotarev` hits in `Mathlib/` and `Archive/`; Frobenius-element ingredients exist but no density/counting theorem (§3) |
| 9 | Downstream-usable extras | **RECOMMENDED ADDITIONS** — `card_sectorLeFour_le_card_admLeFour`, `sectorLeFour_mono`, `sectorTwoFour_iff_orderOf_k`, index form; all scratch-proved (§5) |

**Bottom line:** the lead formalization is correct and complete *as a
conditional chain*. `SectorDensityHypFour` is a strictly stronger hypothesis
than `DensityHypFour` (positive lower density of a subset), it remains open,
and **no Mathlib theorem can currently discharge any Chebotarev-density step
toward it** — such steps would have to be built from scratch (see §3.3).
Nothing in the skeleton overclaims: the lead module docstring says the
hypothesis "remains open here", which is accurate.

---

## 1. Scratch compilation (Task 1)

### 1.1 Method and exact commands

Prerequisite built first (exit 0, 7815 jobs; pre-existing linter warnings in
`Phase38DivEquid`/`Phase39Density` only):

```
lake build ProofGen.Erdos479.Phase39Density
```

Independent scratch copy (names suffixed `S` to avoid clashing with the lead
file; proof bodies identical modulo names), importing only `Phase39Density`:

```
lake env lean C:\Users\davea\AppData\Local\Temp\opencode\Phase40Scratch.lean
```

**Result: exit 0**, with axiom output

```
'...Scratch40.DensityHypFour_of_SectorDensityHypFourS' depends on axioms: [propext, choice, Quot.sound]
'...Scratch40.tendsto_sumInvPrimeFour_of_SectorDensityHypFourS' depends on axioms: [propext, choice, Quot.sound]
'...Scratch40.sectorTwoFourS_iff_orderOf_k' depends on axioms: [propext, choice, Quot.sound]
```

i.e. only the standard foundational axioms (`choice` = `Classical.choice`).

### 1.2 Core compiled skeleton

```lean
module
public import ProofGen.Erdos479.Phase39Density

@[expose] public section
namespace ProofGen.Erdos479.Scratch40

open Classical

def sectorTwoFourS (k : ℤ) (p : ℕ) : Prop :=
  p ∈ admissibleFourPrimes k ∧ 2 * ordFour p = p - 1

noncomputable def sectorLeFourS (k : ℤ) (X : ℕ) : Finset ℕ :=
  (Finset.Icc 0 X).filter (sectorTwoFourS k)

def SectorDensityHypFourS (k : ℤ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    c * (Nat.primeCounting X : ℝ) ≤ ((sectorLeFourS k X).card : ℝ)

theorem mem_sectorLeFourS_iff {k : ℤ} {X p : ℕ} :
    p ∈ sectorLeFourS k X ↔ p ≤ X ∧ sectorTwoFourS k p := by
  simp [sectorLeFourS]

theorem sectorLeFourS_subset_admLeFour (k : ℤ) (X : ℕ) :
    sectorLeFourS k X ⊆ admLeFour k X := by
  intro p hp
  obtain ⟨hpX, hpSec⟩ := mem_sectorLeFourS_iff.mp hp
  exact mem_admLeFour_iff.mpr ⟨hpX, hpSec.1⟩

theorem card_sectorLeFourS_le_primeCounting (k : ℤ) (X : ℕ) :
    (sectorLeFourS k X).card ≤ Nat.primeCounting X :=
  le_trans (Finset.card_le_card (sectorLeFourS_subset_admLeFour k X))
    (card_admLeFour_le_primeCounting k X)

theorem DensityHypFour_of_SectorDensityHypFourS {k : ℤ}
    (hS : SectorDensityHypFourS k) : DensityHypFour k := by
  obtain ⟨c, hc, X₀, hX₀⟩ := hS
  refine ⟨c, hc, X₀, fun X hX => ?_⟩
  refine le_trans (hX₀ X hX) ?_
  exact_mod_cast Finset.card_le_card (sectorLeFourS_subset_admLeFour k X)

theorem tendsto_sumInvPrimeFour_of_SectorDensityHypFourS {k : ℤ}
    (hS : SectorDensityHypFourS k) :
    Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop :=
  tendsto_sumInvPrimeFour_of_DensityHyp
    (DensityHypFour_of_SectorDensityHypFourS hS)
```

Notes on what the compilation confirms:

- `Finset.Icc 0 X` filter + `simp [sectorLeFour]` closes `mem_sectorLeFour_iff`
  (the `0 ≤ p` half of `Finset.mem_Icc` is discharged by simp).
- The subset proof works *across* the instance mismatch between the sector
  filter (Prop predicate + `Classical.propDecidable` from `open Classical`)
  and `admLeFour`'s Bool filter (`Phase15HDBridge.lean:44-45`
  `fun p => admFourBool k p = true`): `Finset.mem_filter` is
  proposition-level, and `mem_admLeFour_iff` bridges the two (see T6).
- Card monotonicity is exactly `Finset.card_le_card` on the subset; the
  real-cast step in the density implication is one `exact_mod_cast`.
- `tendsto_sumInvPrimeFour_of_DensityHyp` is the Phase 39 theorem
  (`Phase39Density.lean:113`); no new analysis is needed or used.

---

## 2. Trap audit

Dependencies audited directly:

- `admissibleFourPrimes` (`Phase9PrimePairConstruction.lean:40-41`):
  `{p : ℕ | p.Prime ∧ 2 < p ∧ ¬ (p : ℤ) ∣ k ∧ orderOf (k : ZMod p) = orderOf (4 : ZMod p)}`.
- `ordFour p := orderOf (4 : ZMod p)` (`Phase15HDBridge.lean:48`, noncomputable).
- `DensityHypFour k` (`Phase39Density.lean:33-35`):
  `∃ c > 0, ∃ X₀, ∀ X ≥ X₀, c * (π X : ℝ) ≤ ((admLeFour k X).card : ℝ)`.

### T1 — Filter decidability: `open Classical` is load-bearing (WATCH)

`sectorTwoFour k` is a `Prop`, so `(Finset.Icc 0 X).filter (sectorTwoFour k)`
needs a `DecidablePred` instance. The lead file's file-local `open Classical`
(line 33) supplies `Classical.propDecidable`. Negative probe (identical defs,
no `open Classical`) fails as expected:

```
lake env lean C:\Users\davea\AppData\Local\Temp\opencode\Phase40NoClassical.lean
→ error(lean.synthInstanceFailed): failed to synthesize instance of type class
  DecidablePred (sectorTwoFourNC k)          (exit 1)
```

Consequences / guidance:

- Do **not** remove or refactor the `open Classical`. It emits the
  `linter.style.openClassical` warning, but that is the same accepted style
  as `Phase15HDBridge`, `Phase38DivEquid`, `Phase39Density` — warning only,
  build stays green (§4).
- Alternative designs (`noncomputable def ... := open Classical in ...`, or a
  Bool test like `admFourBool`) are possible but unnecessary; the current
  design is consistent with the rest of the programme.
- `noncomputable` on `sectorLeFour` is required and present (line 40).

### T2 — `p - 1` nat subtraction and junk orders: admissibility conjunct saves it (WATCH)

For sector primes the subtraction is genuine: admissibility gives `2 < p`, so
`p - 1` is the real predecessor, `ordFour p > 0`
(`ordFour_pos_of_mem_admFour`, `Phase15HDBridge.lean:130`), and scratch probe
`sectorTwoFourS_two_lt` proves `2 < p ∧ 0 < ordFour p ∧ (p - 1) / 2 = ordFour p`
by `omega` from `2 * ordFour p = p - 1`.

But the bare equation without admissibility is **true at junk `p = 0`**:
in `ZMod 0 = ℤ`, `4` has infinite multiplicative order so `orderOf = 0`, and
nat subtraction gives `0 - 1 = 0`. Scratch probe (exit 0):

```lean
example : 2 * ordFour 0 = 0 - 1 := by
  have h : orderOf (4 : ZMod 0) = 0 := by
    rw [orderOf_eq_zero_iff']           -- ∀ n > 0, (4:ℤ)^n ≠ 1
    intro n hn hpow
    have h1 : (4 : ℤ) ^ n = 1 := by exact_mod_cast hpow
    have h2 : (1 : ℤ) < (4 : ℤ) ^ n :=
      one_lt_pow₀ (by norm_num : (1 : ℤ) < 4) hn.ne'
    rw [h1] at h2; exact lt_irrefl 1 h2
  simp [ordFour, h]
```

and the sector predicate excludes it only through the prime conjunct inside
admissibility (`Nat.not_prime_zero hpAdm.1`). (At `p = 1` the bare equation
fails: `ZMod 1` is trivial, `orderOf = 1`, `2 ≠ 0`; at `p = 2`, `4 = 0` in
`ZMod 2`, `orderOf 0 = 0 ≠ 1`. `p = 0` is the sharp hazard.)

**Rule:** never refactor `sectorTwoFour` to the bare order equation, and
never state downstream lemmas using `2 * ordFour p = p - 1` *without* an
admissibility (or at least `p.Prime ∧ 2 < p`) hypothesis. In pure `Prop`
logic the conjunction order is irrelevant (`And` elimination does not
short-circuit), so `.1` projection is always available — the hazard is only
for *statements* that drop the conjunct.

### T3 — `j = 2` is genuinely about `ord_p(k)`, not only `ord_p(4)` (PASS)

The sector def mentions only `ordFour`, but admissibility's fourth component
is exactly `orderOf (k : ZMod p) = orderOf (4 : ZMod p)`. Scratch-proved iff
(exit 0, standard axioms):

```lean
theorem sectorTwoFourS_iff_orderOf_k {k : ℤ} {p : ℕ} :
    sectorTwoFourS k p ↔
      p ∈ admissibleFourPrimes k ∧ 2 * orderOf (k : ZMod p) = p - 1
```

So for sector primes, `ord_p(k) = ord_p(4) = (p-1)/2` as claimed in the lead
docstring, and conversely. **Recommended addition** to the lead file (§5) so
downstream users don't have to unfold `ordFour` vs `orderOf` by hand. (Minor
Lean friction found while probing: `rw [hk4]` needs `ordFour p` unfolded via
`show 2 * orderOf (4 : ZMod p) = p - 1` first, since `ordFour` is a def, not
reducibly `orderOf 4` for `rw`.)

### T4 — gcd condition: automatic, but by lemma, not by definition (PASS, wording)

The lead docstring's "gcd condition automatic" is correct in substance: for
*any* admissible `p` (no sector condition needed), the chosen discrete log
satisfies `Nat.Coprime (discLogFour k p) (ordFour p)`
(`discLogFour_coprime`, `Phase15HDBridge.lean:143`). Scratch probe 5
(`sectorTwoFourS_discLog_coprime := discLogFour_coprime h.1`) compiles.
Caveat only for readers: "automatic" means the existing admissibility lemma,
not a definitional unfolding of `sectorTwoFour`. No extra conjunct should be
added to the sector def.

### T5 — Implication direction and constants (PASS; converse is the trap)

`DensityHypFour_of_SectorDensityHypFour` reuses the *same* `c` and `X₀`:
sector count ≤ adm count (subset), so a lower bound `c·π(X) ≤ sector card`
implies `c·π(X) ≤ adm card`. Direction is correct and the compiled proof is
four lines. The **converse is false in general**: positive density of all
admissible primes does not give positive density of the `j = 2` subsector.
Any downstream text must keep the arrow sector ⟹ full; `SectorDensityHypFour`
is the stronger hypothesis. (For orientation only: S2's exact enumeration to
`10^7` finds the `j=2` sector is 75–89% of admissible primes for its five
tested `k`, ratio ≥ 0.147 — `research/phase40/PHASE40_SECTOR_DATA.md`. That
is finite evidence, not a proof, and the conditional theorems neither need
nor claim it.)

A related non-issue: the hypothesis allows any `c > 0` (even `c > 1` a
priori). Combined with `card_sectorLeFour_le_primeCounting` and `π(X) → ∞`
this is harmless — Phase 39's proof chooses block ratio `R > 16/c` for any
`c > 0`, and the implication passes `c` through unchanged.

### T6 — Instance mismatch with `admLeFour` (PASS)

`admLeFour` filters by a Bool (`admFourBool ... = true`, decidable-native
style) while `sectorLeFour` filters by the Prop `sectorTwoFour` under
`Classical.propDecidable`. The subset/card proofs compiled against the real
`admLeFour` (§1.2), because both memberships reduce to the same propositions
via `mem_admLeFour_iff` / `mem_sectorLeFour_iff`. No `Finset.filter_congr`
decidability transport is needed in practice. (General fact relied on:
`Decidable` instances are subsingletons, so the two filters agree
propositionally regardless.)

### T7 — `Icc 0 X` vs prime counting (PASS)

Both `sectorLeFour` and `admLeFour` use `Finset.Icc 0 X` (not `range (X+1)`),
so the subset argument is immediate. The final `card ≤ π(X)` step reuses
Phase 39's `card_admLeFour_le_primeCounting k X`
(`Phase39Density.lean:90`), whose proof bridges `Icc`-style admissible sets
to `(range (X+1)).filter Nat.Prime` internally. Sector primes are prime via
admissibility `.1` (scratch probe 3: `h.1.1`), so even a direct
sector-to-`π` proof route would work; the subset route is cleaner.

### T8 — Junk and edge values in `Icc 0 X` (PASS)

`p ∈ {0, 1, 2}` can never be sector (prime + `2 < p`), and `X = 0` gives the
empty finset. No hypothesis `X ≥ …` is needed in the defs; thresholds appear
only inside `SectorDensityHypFour`, matching `DensityHypFour`'s shape
exactly (`∃ c, 0 < c ∧ ∃ X₀, ∀ X ≥ X₀, …`). This shape-matching is what makes
the implication a pure `le_trans`; keep both shapes syntactically parallel.

### T9 — Naming consistency (LOW)

Lead-file corollary names drop the trailing `Four`:
`tendsto_divMainFour_of_SectorDensityHyp` (line 92),
`exists_gt_of_DivEquid_of_SectorDensityHyp` (line 99), although the
hypothesis def is `SectorDensityHypFour`. This mirrors Phase 39's existing
shorthand (`tendsto_divMainFour_of_DensityHyp` for `DensityHypFour`), so it
is consistent with local style — flagged only because grep for
`SectorDensityHypFour` will miss the two corollaries. Optional rename, not a
correctness issue.

### T10 — Extra lead content beyond the plan (PASS)

The lead file adds, beyond the tasked skeleton: `sectorSumFour` + monotone
reciprocal-sum bound (lines 44-45, 85-89) and the two Phase 38/39 corollaries
(lines 92-104, threading `SectorDensityHypFour → DensityHypFour` into
`tendsto_divMainFour_of_DensityHyp` / `exists_gt_of_DivEquid_of_DensityHyp`).
All are one-step compositions of compiled pieces; `sectorSumFour_le_…` uses
`Finset.sum_le_sum_of_subset_of_nonneg`, where nonnegativity of `(p:ℝ)⁻¹`
holds even at junk `p = 0` (`0⁻¹ = 0` in `ℝ`). Harmless and useful.

---

## 3. Mathlib grep: Chebotarev (Task 2)

### 3.1 Search performed

- Corpus: `.lake/packages/mathlib/Mathlib/` (whole tree, a superset of
  `Mathlib/NumberTheory/`) **and** `.lake/packages/mathlib/Archive/`,
  Mathlib `v4.36.0`.
- Pattern: `Chebotarev`, **case-insensitive**.
- **Result: 0 matches in both trees.** There is no Chebotarev density
  theorem in Mathlib — not under that name, and (per §3.2) not under the
  Frobenius/splitting-prime names either.

The task's guessed name `Nat.setOf_prime_and_eq` does not exist either. The
real name is in the Dirichlet-theorem file below.

### 3.2 Nearest Mathlib neighbours (exact names)

| What exists | Exact name / location | What it gives | What it does **not** give |
|---|---|---|---|
| Dirichlet density of prime ideals (number fields) | `NumberField.Set.HasDirichletDensity`, `NumberField.Set.dirichletDensity` — `Mathlib/NumberTheory/NumberField/DirichletDensity.lean:80,88` | A *definition*: ratio of partial zeta sums as `s → 1⁺`; junk value `0` if no density | Any computed density. Its only theorems: `hasDirichletDensity_empty` (:104), `dirichletDensity_empty` (:110), `HasDirichletDensity.nonneg/le_one` (:116,129), `dirichletDensity_nonneg/le_one` (:122,141), finite-set bound `primeIdealZetaSum_le_card_of_finite` (:67). No splitting-prime values, no Frobenius classes |
| Dirichlet's theorem (infinitude in AP) | `Nat.infinite_setOfPred_prime_and_eq_mod` — `Mathlib/NumberTheory/LSeries/PrimesInAP.lean:431` (deprecated alias `Nat.infinite_setOf_prime_and_eq_mod` :438); `Nat.forall_exists_prime_gt_and_zmodEq` :451 | Infinitely many primes in a coprime residue class; a prime `> n` in the class | **No density**: no `c·π(X)` lower bound, no uniformity in the modulus (the sector/Hooley levels `m ≤ y` vary, so uniformity is exactly what would be needed) |
| Frobenius elements in Galois extensions | `AlgHom.IsArithFrobAt` (`Mathlib/RingTheory/Frobenius.lean:55`); `IsArithFrobAt.exists_of_isInvariant` (:222), `IsArithFrobAt.conj` (:206), `IsArithFrobAt.mul_inv_mem_inertia` (:201), `IsArithFrobAt.exists_primesOver_isConj` (:243), `arithFrobAt` (:261), `isConj_arithFrobAt` (:273), uniqueness `AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt` (:165) | For a finite group `G` acting on a ring `S` with fixed subring `R`: a Frobenius element at a prime `Q` exists, is unique when unramified, well-defined up to inertia, and conjugate over a fixed prime below | **No counting/density theorem**: nothing of the form “primes with `Frob ∈ C` have density `|C|/|G|`”, in either natural or Dirichlet density, for rational primes or prime ideals |
| Decomposition-group language | phrase hits only, e.g. `Mathlib/NumberTheory/RamificationInertia/Galois.lean:325` (cardinality of decomposition group); identifier `decompositionGroup`: 0 hits | Ramification-index cardinality formulas | No density statement |
| Prime counting / PNT | `Nat.primeCounting` (`Mathlib/NumberTheory/PrimeCounting.lean:57`), `Nat.isEquivalent_primeCounting` (`Mathlib/NumberTheory/LSeries/WeakPNT.lean:143`) | `π(x) ~ x/log x` used already by Phase 39 | Density of any *subset* of primes beyond all primes |

All other `Frobenius` hits in Mathlib are the characteristic-`p` Frobenius
endomorphism or the Frobenius norm on matrices — irrelevant.

### 3.3 Consequence for finite-field Chebotarev steps

Precise verdict, in three parts:

1. **Statable ingredients exist.** For a *fixed* finite Galois extension one
   can state “the Frobenius at (a prime above) `p` lies in conjugacy class
   `C`” using `IsArithFrobAt`/`arithFrobAt` above (with the usual unramified/
   inertia caveats). Splitting fields and Galois groups are in Mathlib.
2. **No usable theorem exists.** There is no Chebotarev density theorem —
   natural-density or Dirichlet-density, for rational primes or prime
   ideals — to cite. `NumberField.Set.HasDirichletDensity` is a definition
   with no computed examples; `PrimesInAP` gives infinitude only, with no
   quantitative lower density and no uniformity in the modulus.
3. **The sector condition is not one fixed-field condition anyway.** At each
   odd level `m` in the Hooley inclusion–exclusion one meets a fixed
   extension (cyclotomic/Kummer-type conditions), but the `j = 2` condition
   itself has `(p−1)/2` growing with `p`; passing from per-level statements
   to `SectorDensityHypFour` needs summed error control over `m ≤ y` plus a
   tail bound (S1's audit question). Even a hypothetical fixed-field
   Chebotarev in Mathlib would not close this without that analytic budget.

**Guidance:** Phase 41 planning must budget Chebotarev-density steps as
*new formalization from scratch* (definitions bridging rational prime `p` ↔
primes above `p` in the splitting field, Frobenius class, density type, then
the analytic proof) — there is nothing to import under any name. The current
Phase 40 skeleton correctly stops at positing `SectorDensityHypFour`.

---

## 4. Lead file as-is (`Phase40Sector.lean`, committed)

Audited line-by-line against the plan; it matches exactly: defs (lines
36-50), `mem_sectorLeFour_iff` (52-54), `sectorLeFour_subset_admLeFour`
(57-61), `card_sectorLeFour_le_primeCounting` (64-67, via subset + Phase 39's
adm bound — the separate `card_sectorLeFour_le_card_admLeFour` is inlined;
see R1 in §5), `DensityHypFour_of_SectorDensityHypFour` (70-75, same
constants), `tendsto_sumInvPrimeFour_of_SectorDensityHypFour` (78-82).

Independent checks run by S3 (no edits):

```
lake build ProofGen.Erdos479.Phase40Sector        → exit 0 (7817 jobs)
lake env lean <temp probe importing Phase40Sector, #print axioms ×3> → exit 0
```

Axiom output for the actual declarations:

```
'ProofGen.Erdos479.DensityHypFour_of_SectorDensityHypFour' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.Erdos479.tendsto_sumInvPrimeFour_of_SectorDensityHypFour' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.Erdos479.card_sectorLeFour_le_primeCounting' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Warnings on that build: header-copyright linter (:1) and
`linter.style.openClassical` (:33) — both pre-existing programme style (T1);
replayed `Phase39Density` long-line warning (:202) is upstream of Phase 40.
Zero errors, zero `sorry` warnings. (The Phase 40 verification report's
full-project `lake build` exit 0 is the lead's own run; S3's module build +
scratch compilation + axiom probe above are the independent checks.)

Module docstring claims verified: "`ord_p(4) = ord_p(k) = (p−1)/2`" (T3),
"gcd condition automatic" (T4, lemma-level), "hypothesis itself remains
open" (accurate; §3 shows no Mathlib shortcut exists).

---

## 5. Exact recommended statements (additions; all scratch-proved)

R1–R4 below compiled in the §1 scratch file (drop the `S` suffixes).
None is needed for the current chain; each removes a foreseeable downstream
friction point. Recommended in priority order: R1 = R3 > R2 > R4.

**R1 — named intermediate card bound** (plan listed it; lead inlines it):

```lean
theorem card_sectorLeFour_le_card_admLeFour (k : ℤ) (X : ℕ) :
    (sectorLeFour k X).card ≤ (admLeFour k X).card :=
  Finset.card_le_card (sectorLeFour_subset_admLeFour k X)
```

**R2 — monotonicity in `X`** (needed if Phase 41 ever proves sector reciprocal
divergence directly instead of via `DensityHypFour`; mirrors `admLeFour_mono`):

```lean
theorem sectorLeFour_mono {k : ℤ} {X Y : ℕ} (hXY : X ≤ Y) :
    sectorLeFour k X ⊆ sectorLeFour k Y := by
  intro p hp
  rw [mem_sectorLeFour_iff] at hp ⊢
  exact ⟨hp.1.trans hXY, hp.2⟩
```

**R3 — `j = 2` for `k` explicitly** (T3):

```lean
theorem sectorTwoFour_iff_orderOf_k {k : ℤ} {p : ℕ} :
    sectorTwoFour k p ↔
      p ∈ admissibleFourPrimes k ∧ 2 * orderOf (k : ZMod p) = p - 1 := by
  constructor
  · rintro ⟨hpAdm, hhalf⟩
    have hk4 : orderOf (k : ZMod p) = orderOf (4 : ZMod p) := hpAdm.2.2.2
    refine ⟨hpAdm, ?_⟩
    rw [hk4]
    exact hhalf
  · rintro ⟨hpAdm, hhalfk⟩
    have hk4 : orderOf (k : ZMod p) = orderOf (4 : ZMod p) := hpAdm.2.2.2
    refine ⟨hpAdm, ?_⟩
    show 2 * orderOf (4 : ZMod p) = p - 1
    rw [hk4] at hhalfk
    exact hhalfk
```

**R4 — index form** (useful interface to the `j`-language of S1/S2):

```lean
theorem sectorTwoFour_index {k : ℤ} {p : ℕ} (h : sectorTwoFour k p) :
    (p - 1) / ordFour p = 2 := by
  obtain ⟨hpAdm, hhalf⟩ := h
  have hpos := ordFour_pos_of_mem_admFour hpAdm
  rw [← hhalf, mul_comm 2 (ordFour p)]
  exact Nat.mul_div_cancel_left 2 hpos
```

Optional trivial corollaries (projections, scratch-proved): `p.Prime` from
`h.1.1`; `2 < p ∧ 0 < ordFour p ∧ (p - 1) / 2 = ordFour p` (T2). Not
recommended as separate lemmas unless a consumer appears.

---

## 6. Misuse warnings for downstream phases

1. **Direction:** sector density ⟹ adm density ⟹ divergence. The reverse
   implications are not available and (first arrow) false as stated.
2. **Never drop the admissibility conjunct** from `sectorTwoFour`: the bare
   equation `2 * ordFour p = p - 1` holds at junk `p = 0` (T2).
3. **Never remove `open Classical`** (or otherwise change the filter
   predicate to a non-decidable form without a decidability instance):
   elaboration fails (T1).
4. **Do not cite a Mathlib Chebotarev/Frobenius-density theorem** — none
   exists (§3). `Nat.infinite_setOfPred_prime_and_eq_mod` is infinitude
   only; `NumberField.Set.HasDirichletDensity` is a definition with no
   computed densities. Any density proof obligation is new work.
5. **Constants:** `SectorDensityHypFour` and `DensityHypFour` share the
   `(c, X₀)` shape deliberately; if either is edited, keep them parallel or
   the one-step `le_trans` proof breaks cosmetically (not mathematically).

## 7. Evidence index

- Scratch (exit 0): `%TEMP%\opencode\Phase40Scratch.lean` — core skeleton +
  probes T2–T4, R1–R4, axiom prints.
- Negative probe (exit 1, `DecidablePred` synthesis): `Phase40NoClassical.lean`.
- Junk-`p=0` probe (exit 0): `Phase40JunkProbe.lean` (§2 T2 snippet).
- Lead module build (exit 0) + axiom probe (exit 0): §4 commands.
- Mathlib grep: case-insensitive `Chebotarev` over
  `.lake/packages/mathlib/Mathlib` and `.lake/packages/mathlib/Archive`
  (v4.36.0): 0 hits; neighbour names with file:line in §3.2.
- Empirical non-vacuity context (S2, not S3): `PHASE40_SECTOR_DATA.md`
  (exact to `10^7`, sector/π ≥ 0.147 for its five `k`).
