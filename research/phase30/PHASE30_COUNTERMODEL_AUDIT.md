# Phase 30 (S3) — Countermodel Red Team: Signed ⇏ HT-AD, Fixed-Y Split Vacuity, CS Large-Part Shape

**Scope.** Audit of the two Phase-30 formalization targets for the lead:
(1) the signed ⇏ HT-AD **sequence countermodel** `Main X = X`, `νSum X = X/2`;
(2) the **small/large order split** at threshold `Y`
(`νSumFour − mainFour = small + large`, `SmallOrdHyp`/`LargeOrdHyp` ⟹ HT-AD),
including the fixed-`Y` vs moving-threshold (`Y = X^θ`) strength question;
(3) the prompted **CS large-part bound**
`|Σ_{d_p>Y} D_p| ≤ √(N_Y · Σ_{d_p>Y} pairs_p)`.
Base 4 throughout unless stated; the base-2 (`Two`) analogues are discussed
only where the lead's tree file already contains them (§2.6).

**Deliverable.** This file only. No repo Lean file was edited by S3 and no
`lake build` was run by S3. Scratch checks (allowed) were compiled with
`lake env lean <tempfile>` against the current tree (Appendix A); they verify
patterns/statement shapes, they are not repo theorems. Per `AGENTS.md` §3–4
the lead must still run `lake build` + `#print axioms` after any fix below
before claiming anything proved.

**Tree snapshot warning.** During this audit the lead's
`ProofGen/Erdos479/Phase30Split.lean` (226 lines, untracked at audit time)
appeared in the tree. §2.6 concordances against it *as read*, and §1.4 records
a concrete compile failure found in it by a read-only `lake env lean` check.
If the lead has since edited that file, re-check §1.4/§2.6 against the new text.

**Labels.** `[CONFIRMED]` = survives with evidence; `[FALSE]` = refuted as
stated; `[SCOPE]` = true only in a narrower scope than stated (scope made
explicit); `[VACUOUS]` = true but carries no analytic content beyond its
hypotheses. Sub-tags: `[SCRATCH]` compiled by S3 in a temp file;
`[AUDIT]` read/grep of repo or pinned Mathlib; `[PROVED-LEAN]` already
kernel-checked in repo (per prior phase reports); `[PAPER]` elementary
derivation written out here, not formalized.

## 0. Executive verdict

| # | Item | Verdict |
|---|---|---|
| 1a | Countermodel data: `Main=X→∞`, signed `(1/2)Main ≤ νSum` (even ∀X, equality), but `νSum−Main=−X/2` ratio `1/2` not `o(1)` | **[CONFIRMED]** `[SCRATCH]` full proof compiled exit 0 (§1.3, App. A). Exact lemma for (a): `tendsto_natCast_atTop_atTop` — no `tendsto_atTop_mono` needed |
| 1b | Scope of 1a: refutes signed(+`Main→∞`, +nonneg, +monotone) ⟹ HT-AD for *arbitrary real sequences* | **[CONFIRMED, scope]** — it does **not** refute HT-AD for actual `k` (heuristically true), and must never be reported as such (§1.2) |
| 1c | Lead tree file `signed_not_implies_HTAD_abstract` (`Phase30Split.lean:201-224`) as read | **[FALSE] as written — does not compile**: 2 errors + 1 linter warning at `:208,223-224` (read-only lean check, exit 1; §1.4). One-line fix supplied (§1.4) from the compiled scratch proof |
| 2a | Split identity `νSumFour−mainFour = Σ_{ord≤Y}(ν−main) + Σ_{ord>Y}(ν−main)` (ℝ) via `Finset.sum_filter_add_sum_filter_not` | **[CONFIRMED]** `[SCRATCH]` compiled exit 0; also present in lead file as `small_add_largeOrdFour:47-51` (orientation reversed) |
| 2b | `SmallOrdHyp(Y) ∧ LargeOrdHyp(Y) ⟹ HTADFour` by `IsLittleO.add` | **[CONFIRMED]** `[SCRATCH]` compiled. Lead file's version `HTADFour_of_largeOrdHyp:103-115` eliminates `Small` via 2c and takes `Main→ ∞` as hypothesis instead — equivalent strength, cleaner for repo use |
| 2c | Fixed-`Y` small part is **free**: bounded in `X`, hence `o(Main)` given `Main→∞` | **[CONFIRMED]** `[SCRATCH]` (product bound `∏_{d≤Y}(4^d−1)`) exit 0; lead file proves the tighter `p ≤ 4^Y` bound (`smallOrdHypFour_of_tendsto_mainFour:60-100`, elaborated without error in the §1.4 check). **Load-bearing hypotheses:** `p` admissible (prime, `>2`), `Y` fixed independent of `X`, `Main→∞` — see §2.3 caveats incl. the `p=2` junk-order exclusion |
| 2d | Strength honesty, fixed `Y`: `LargeOrdHyp(Y) ⟺ HTADFour` given `Main→∞` | **[CONFIRMED — hence fixed-Y split is [VACUOUS] restructuring]** `[SCRATCH]` both directions compiled (§2.4). For each fixed `Y`, `Large(Y)` *is* HT-AD-strength (minus finitely many primes). The lead file currently states only `Large ⟹ HTAD` (`:103-115`) and omits the converse `HTAD ⟹ Large`; the docstring at `:19-22` already labels this honestly ("restructuring"). Recommend adding the iff (§2.6) so no reader can mistake `LargeOrdHypFour` for a weaker input |
| 2e | Moving threshold `Y = Y(X)` (e.g. `X^θ`): identity/`add` derivation | **[CONFIRMED as algebra, FALSE as "free small"]** identity and `HTAD_of_small_large_moving` compiled verbatim for abstract `Y : ℕ → ℕ` `[SCRATCH]`; but `SmallMoving` is **not** free (bound `C_{Y(X)}` grows with `X`), extremes `Y≡0` / `Y(X)=X` swap which side is trivial (§2.5). Content lives entirely in uniformity in `Y(X)` — this is where (3) would have to bite, and does not at natural scale |
| 3 | CS large-part bound `|Σ_{d>Y}D_p| ≤ √(N_{Y,X}·Σ_{d>Y}pairs_p)` from Phase 26 lemmas | **[CONFIRMED as a formalizable statement]** `[SCRATCH]` both squared and sqrt forms compiled exit 0 from `norm_sum_sq_le_card_mul_sum_norm_sq` + `defectSqFour_term_le` (§3). **Pin the normalisations:** `N_{Y,X}` is the *filtered* card (depends on `X` too), and `pairs_p` is the **unnormalised** ordered-pairs count — the `pairs_p/φ_p` strengthening is **[FALSE]** (Phase 26 S3 §1.6; the docstring at `Phase26LSQ.lean:366-367` still states it, contradicting its own theorem at `:368-370`). As an implication to `LargeOrdHyp` the bound is **[SCOPE: Phase 26 √N barrier, unchanged]** (§3.3) |

**Bottom line for the lead.** (1) is a correct, useful, purely
sequence-level refutation — formalize it (fix §1.4) with an `Abstract` name
and docstring, or keep it paper-only; either way never phrase it as evidence
about actual `k`. (2) The fixed-`Y` split is correct Lean and should be
labelled exactly as the lead's docstring already does — a restructuring in
which `Small` is free and `Large` carries 100% of HT-AD. Adding the converse
iff makes the vacuity *machine-checked* rather than asserted. (3) The CS
large-part statement is formalizable in ~30 lines reusing Phase 26 (scratch
proof supplied §3.2) but proves a barrier, not progress: it must be named and
docstringed as such.

### Notation (base 4, repo names)

- `admLeFour k X` (`Phase15HDBridge.lean:44-45`): admissible primes `≤ X`;
  `mem_admLeFour_iff : p ∈ admLeFour k X ↔ p ≤ X ∧ p ∈ admissibleFourPrimes k`
  (`:108-110`); `admissibleFourPrimes k = {p | p.Prime ∧ 2 < p ∧ ¬(p:ℤ)∣k ∧
  orderOf (k:ZMod p) = orderOf (4:ZMod p)}` (`Phase9PrimePairConstruction.lean:40-41`).
- `ordFour p = orderOf (4 : ZMod p)` (`Phase15HDBridge.lean:48`); write `d_p`.
- `nuFour k p` (`:68`), `mainTermFour k p = omegaFour/φ(d_p)` (`:76-77`),
  `mainFour k X = Σ_{p≤X} mainTerm` (`:86-87`), `nuSumFour k X = Σ (nuFour:ℝ)` (`:94-95`).
- Signed hypothesis (repo): `SignedEquidHypFour k := ∃ X₀, ∀ X ≥ X₀,
  (1/2)·mainFour k X ≤ nuSumFour k X` (`Phase22SignedEquid.lean:36-37`).
- HT-AD (repo): `HTADFour k := IsLittleO atTop (fun X => nuSumFour k X −
  mainFour k X) (mainFour k)` (`Phase23HTAD.lean:306-307`).
- Deviation (scratch `devFour`, lead file writes it inline):
  `D_p = (nuFour k p : ℝ) − mainTermFour k p`. `Main(X) := mainFour k X`.

## 1. Signed ⇏ HT-AD: the `X` vs `X/2` sequence countermodel

### 1.1 The mathematics — [CONFIRMED]

Take `Main : ℕ → ℝ`, `Main X = (X:ℝ)` and `νSum X = (X:ℝ)/2`.

- **(a) Divergence:** `Tendsto Main atTop atTop`. In current Mathlib this is
  the one-liner `tendsto_natCast_atTop_atTop` (no monotonicity detour needed);
  scratch-compiled (§1.3).
- **Signed form:** `(1/2)·Main X = X/2 = νSum X` for *every* `X`, hence
  `∀ᶠ X in atTop, (1/2)·Main X ≤ νSum X`, and in the repo's `∃X₀∀X≥X₀` spelling
  `X₀=0` works. This is stronger than the eventual form requested.
- **(b) Not little-o:** `νSum X − Main X = −X/2`, so
  `‖νSum−Main‖/‖Main‖ = 1/2` for all `X≥1` — the ratio does not tend to `0`.
  Formally, test `c=1/4` in `Asymptotics.isLittleO_iff`
  (`Mathlib/Analysis/Asymptotics/Defs.lean:185`, `IsLittleO.bound` alias `:187`):
  an eventual `‖−X/2‖ ≤ (1/4)‖X‖` is contradicted at any `X ≥ max X₀ 1`,
  since `X/2 > X/4` for `X>0`. Any `c<1/2` works; `1/4` is the prompted choice.

More generally `[PAPER]`: for any constant `c∈[1/2,1)`, `νSum=c·Main`
satisfies the signed bound at level `1/2` (indeed at level `c`) with
`νSum−Main=(c−1)Main ≁ o(Main)`. So the failure is not a knife-edge at
`c=1/2`: *no* fixed signed level `δ≤c<1` implies HT-AD at sequence level.
(Contrast the proved direction: HT-AD ⟹ signed at *every* `δ<1`,
`eventually_le_nuSumFour_of_HTAD`, `Phase23HTAD.lean:442-454` `[PROVED-LEAN]`.)

### 1.2 Scope — what this does and does not refute — [SCOPE]

- **Refuted:** the bare implication, for arbitrary functions
  `Main ν : ℕ → ℝ`, of
  `[Tendsto Main atTop atTop ∧ ∀ᶠX, (1/2)Main X ≤ ν X] ⟹ IsLittleO (ν−Main) Main`.
  The countermodel additionally satisfies `0≤Main X`, `0≤ν X`, and both
  sequences are nondecreasing — so adding nonnegativity/monotonicity/
  divergence of *both* sides does not rescue the implication either `[PAPER]`
  (all evident for `X, X/2`; if bundled in Lean, state them or drop them —
  see §1.4 on the lead file's existential shape).
- **Not refuted:** HT-AD for any actual `k`. The actual `nuSumFour/mainFour`
  satisfy per-prime lattice structure (`ν_p∈ℕ`, `main_p=ω_p/φ_p`), the
  Phase-24 cast identity, character-sum relations, etc., none of which the
  sequence countermodel models. HT-AD remains heuristically expected true
  for actual data. The countermodel's only force: *signed alone, as a
  sequence hypothesis, is strictly weaker than HT-AD*; any proof of HT-AD
  must use more than the signed inequality (it must use the arithmetic).
- **Naming/docstring requirement.** If formalized, prefix with `Abstract`
  (lead file: `signed_not_implies_HTAD_abstract` — good) and docstring
  "abstract sequence countermodel; not Erdős data; refutes the implication
  from the signed inequality alone". Do not place it in any chain toward
  `solutionSet_infinite_*`.

### 1.3 Compiled scratch proof (verbatim, exit 0)

File `countermodel.lean` (temp dir, App. A). This is the snippet requested in
the tasking, including (a) and (b) exactly as prompted:

```lean
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Algebra.Order.Floor.Defs

open Filter Asymptotics

namespace Phase30S3

/-- (a) `Main X = X` tends to infinity along ℕ. -/
theorem tendsto_mainC :
    Filter.Tendsto (fun X : ℕ => (X : ℝ)) Filter.atTop Filter.atTop :=
  tendsto_natCast_atTop_atTop

/-- (b) Signed form holds for *every* X, with equality. -/
theorem signed_countermodel :
    ∀ᶠ X : ℕ in Filter.atTop, (1 / 2 : ℝ) * (X : ℝ) ≤ (X : ℝ) / 2 := by
  refine Filter.Eventually.of_forall fun X => ?_
  ring_nf
  exact le_refl _

/-- (c) `νSum - Main = -X/2` is NOT little-o of `Main`: ratios stay `1/2`.

    Proof: test `c = 1/4` in `isLittleO_iff`; for `X ≥ 1`,
    `‖-X/2‖ = X/2 > (1/4) X = (1/4) ‖X‖`, contradicting eventually. -/
theorem not_isLittleO_countermodel :
    ¬ Asymptotics.IsLittleO Filter.atTop
        (fun X : ℕ => (X : ℝ) / 2 - (X : ℝ)) (fun X : ℕ => (X : ℝ)) := by
  intro h
  have h14 := h.bound (show (0 : ℝ) < 1 / 4 by norm_num)
  -- h14 : ∀ᶠ X in atTop, ‖X/2 - X‖ ≤ (1/4) * ‖X‖
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp h14
  -- test at X = max X₀ 1; put `n` for that natural and `x = (n : ℝ)`
  set n : ℕ := max X₀ 1 with hn_def
  have hn1 : 1 ≤ n := Nat.le_max_right X₀ 1
  have hX := hX₀ n (le_max_left X₀ 1)
  have hx1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hxnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hX
  have hdiff : |(n : ℝ) / 2 - (n : ℝ)| = (n : ℝ) / 2 := by
    have heq : ((n : ℝ) / 2 - (n : ℝ)) = -((n : ℝ) / 2) := by ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)]
  have hmain : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg hxnn
  rw [hdiff, hmain] at hX
  -- n/2 ≤ (1/4) n  contradicts  n ≥ 1
  linarith

/-- Bundled abstract countermodel statement: signed ⇏ HT-AD at sequence level.
    This is NOT a statement about any actual `k` (no Erdős data); it refutes
    the bare implication `signed + Main→∞ ⟹ νSum-Main=o(Main)` for arbitrary
    real sequences. -/
theorem signed_not_implies_isLittleO :
    Filter.Tendsto (fun X : ℕ => (X : ℝ)) Filter.atTop Filter.atTop ∧
    (∀ᶠ X : ℕ in Filter.atTop, (1 / 2 : ℝ) * (X : ℝ) ≤ (X : ℝ) / 2) ∧
    ¬ Asymptotics.IsLittleO Filter.atTop
        (fun X : ℕ => (X : ℝ) / 2 - (X : ℝ)) (fun X : ℕ => (X : ℝ)) :=
  ⟨tendsto_mainC, signed_countermodel, not_isLittleO_countermodel⟩

#print axioms tendsto_mainC
#print axioms signed_countermodel
#print axioms not_isLittleO_countermodel
#print axioms signed_not_implies_isLittleO

end Phase30S3
```

Compile record: `lake env lean countermodel.lean` (repo root) — **exit 0**;
all four `#print axioms` = `[propext, Classical.choice, Quot.sound]`
(App. A). Draft-1 pitfall (for the formalizer): writing
`((max X₀ 1 : ℕ) : ℝ)` inline inside `|·|`/norm expressions fails to parse
cast precedence in this position; the `set n := max X₀ 1` abbreviation above
avoids it. The lead file's proof (§1.4) hits a related elaboration issue.

Statement-shape choice for the lead: the scratch above bundles
`(Tendsto ∧ ∀ᶠ-signed ∧ ¬IsLittleO)` for the specific pair `(X, X/2)`.
The lead file instead proves the existential
`∃ Main ν, (∀X,0≤Main X) ∧ Tendsto … ∧ (∀X, signed) ∧ ¬IsLittleO …`
(`Phase30Split.lean:201-205`), which is the cleaner refutation of the
universal implication and additionally bundles nonnegativity. Either shape
is fine; the existential is recommended for the repo (and is stronger in
the signed component). Do not state it with `HTADFour k` anywhere.

### 1.4 Lead tree file audit: `signed_not_implies_HTAD_abstract` does not compile — [FALSE] as written

(Snapshot: the file was edited at `:222-223` during this audit toward the
`rw [...]`-form fix below; re-run the check/build before relying on the
error text.)

Read-only check: `lake env lean ProofGen\Erdos479\Phase30Split.lean`
exit **1**, with errors only in the countermodel proof (the split/small/HT-AD
part `:36-197` elaborated without reported errors):

```text
Phase30Split.lean:223:45: error: Application type mismatch: The argument
  Nat.cast_nonneg ?m.271 has type ... but is expected to have type ...
  in the application abs_of_nonneg (Nat.cast_nonneg ?m.271)
Phase30Split.lean:224:2: error: linarith failed to find a contradiction
  (hX1 : ↑(max X₀ 1) / 2 ≤ 1 / 4 * |↑(max X₀ 1)|, hge : 1 ≤ ↑(max X₀ 1) ⊢ False)
Phase30Split.lean:208:17: warning: unused simp argument `ge_iff_le`
```

Cause: at `:223` the unannotated `Nat.cast_nonneg _` inside a `simp only […]`
lemma list cannot infer the target type (the `|·|` argument's ring is a
metavariable at that point), so the rewrite never fires and `linarith` at
`:224` sees `|↑(max X₀ 1)|` unreduced. Fix (pattern from the compiled scratch
§1.3 — annotate the cast nonnegativity / rewrite instead of simp-with-proof-term),
replacing `:223-224`:

```lean
  rw [hnorm, Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ ((max X₀ 1 : ℕ) : ℝ) from Nat.cast_nonneg _)] at hX1
  linarith
```

and delete the unused `ge_iff_le` at `:208` (`simp only []` → just remove the
`simp only` step; the `linarith [Nat.cast_nonneg (α := ℝ) X]` already closes
`(1/2) * (X:ℝ) ≤ (X:ℝ)/2` directly — verify at build). After the fix the lead
must re-run `lake build` + `#print axioms signed_not_implies_HTAD_abstract`
(AGENTS.md §3–4); S3 makes no "proved" claim for the lead file.

## 2. Small/large split at fixed `Y`: identity correct, small free, large = HT-AD

### 2.1 The split identity — [CONFIRMED] `[SCRATCH]`

Let `devFour k p := (nuFour k p : ℝ) − mainTermFour k p` and, for **fixed**
`Y : ℕ` (independent of `X`),

```lean
noncomputable def smallDevFour (k : ℤ) (Y X : ℕ) : ℝ :=
  ∑ p ∈ (admLeFour k X).filter (fun p => ordFour p ≤ Y), devFour k p
noncomputable def largeDevFour (k : ℤ) (Y X : ℕ) : ℝ :=
  ∑ p ∈ (admLeFour k X).filter (fun p => ¬ ordFour p ≤ Y), devFour k p
```

(Lead file `:37-44` defines the same sums inline without a `devFour`
abbreviation, as `smallOrdSumFour`/`largeOrdSumFour` — recommended repo names,
§2.6.) The identity is one Mathlib lemma,
`Finset.sum_filter_add_sum_filter_not (s) (p) (f) :
(∑ x ∈ s.filter p, f x) + (∑ x ∈ s.filter (¬p ·), f x) = ∑ x ∈ s, f x`
(signature `[SCRATCH]`-checked, App. A), plus `Finset.sum_sub_distrib` to
identify `∑ devFour` with `nuSumFour − mainFour`. Scratch proof (compiled):

```lean
theorem nuSumFour_sub_mainFour_eq_small_add_large (k : ℤ) (Y X : ℕ) :
    nuSumFour k X - mainFour k X = smallDevFour k Y X + largeDevFour k Y X := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (admLeFour k X)
    (fun p => ordFour p ≤ Y) (fun p => devFour k p)
  have htot : (∑ p ∈ admLeFour k X, devFour k p) = nuSumFour k X - mainFour k X := by
    unfold devFour nuSumFour mainFour
    rw [Finset.sum_sub_distrib]
  unfold smallDevFour largeDevFour
  rw [← htot]
  exact hsplit.symm
```

Spelling note: `sum_filter_add_sum_filter_not` produces the large filter as
`fun p => ¬ ordFour p ≤ Y`. If the lead wants `(Y < ordFour p)` spelling,
convert by `Finset.filter_congr` + `not_le` — cosmetic; the `¬≤` form is
what the lemma gives for free. Lead file `:47-51`
(`small_add_largeOrdFour`, reversed orientation) is the same identity.

### 2.2 `Small ∧ Large ⟹ HTAD` and the converse direction — [CONFIRMED] `[SCRATCH]`

With (fixed `Y`)
`SmallOrdHypFour k Y := IsLittleO atTop (smallDevFour k Y) (mainFour k)` and
`LargeOrdHypFour k Y` analogously (the latter is also the lead file's def at
`:54-55`; the lead file has no `SmallOrdHyp` *definition*, instead proving the
`IsLittleO` directly — §2.3), both directions are `IsLittleO.add` /
`IsLittleO.sub` (`Mathlib/Analysis/Asymptotics/Arith.lean:168,220`
`[SCRATCH]`-checked signatures in App. A) after rewriting by the funext form
of §2.1. Scratch-compiled:

- `HTADFour_of_small_large : SmallOrdHypFour k Y → LargeOrdHypFour k Y → HTADFour k`
  (no `Main→∞` needed).
- `large_of_HTAD_of_small : HTADFour k → SmallOrdHypFour k Y → LargeOrdHypFour k Y`
  (no `Main→∞` needed; proof: `large = total − small` pointwise by §2.1,
  then `ht'.sub hs`; note `ht'` needs the `IsLittleO` unfolded from `HTADFour`
  by type ascription, and `LargeOrdHypFour` unfolded before `rw [hfun]` —
  both were needed in scratch, save the formalizer the iteration).
- `HTADFour_iff_large_of_small (hs : SmallOrdHypFour k Y) :
  HTADFour k ↔ LargeOrdHypFour k Y`.

### 2.3 Fixed-`Y` small part is free — [CONFIRMED] `[SCRATCH]`, with load-bearing caveats

**Claim.** For each **fixed** `Y`, `smallDevFour k Y` is bounded uniformly in
`X`:
`∃ C, ∀ X, ‖smallDevFour k Y X‖ ≤ C`. Hence, given
`hm : Tendsto (mainFour k) atTop atTop`, `SmallOrdHypFour k Y` holds.

**Proof logic** (scratch-compiled with the product bound; lead file uses the
tighter `4^Y` bound — same logic):

1. Let `p ∈ admLeFour k X` with `d := ordFour p ≤ Y`. By
   `mem_admLeFour_iff`, `p` is admissible: prime, `2 < p`, `p ∤ k`
   (`Phase9PrimePairConstruction.lean:40-41`).
2. `0 < d` (`ordFour_pos_of_mem_admFour`, `Phase15HDBridge.lean:130-141`) and
   `(4 : ZMod p)^d = 1` (`pow_orderOf_eq_one`). Casting
   `4^d ≡ 1 [MOD p]` (`ZMod.natCast_eq_natCast_iff`) gives `p ∣ 4^d − 1` in
   ℕ (`Nat.modEq_iff_dvd'`). Scratch lemmas:
   `dvd_prod_four_sub_one_of_mem_admLe_of_ord_le`,
   `le_prod_four_sub_one_of_mem_admLe_of_ord_le` (App. A).
3. Hence `p ∣ ∏_{d∈Icc 1 Y}(4^d−1)` (`Finset.dvd_prod_of_mem`, `d∈Icc 1 Y` by
   steps 2–3) and `p ≤ ∏_{d≤Y}(4^d−1) =: P_Y` (`Nat.le_of_dvd` + `Finset.prod_pos`).
   The lead file's sharper `p ≤ 4^d − 1 ≤ 4^Y` (`Phase30Split.lean:85-88`)
   is preferable for the repo (tighter, shorter) — either bound suffices.
4. The filtered finset is therefore ⊆ `Finset.Icc 0 P_Y` for **every** `X`;
   by `Finset.abs_sum_le_sum_abs` +
   `Finset.sum_le_sum_of_subset_of_nonneg`,
   `‖small‖ ≤ Σ_{p≤P_Y} |devFour k p| =: C_Y`, independent of `X`
   (scratch `smallDevFour_bounded`; lead `hbound` at `:67-90` via
   `norm_sum_le` + `Finset.Iic (4^Y)`).
5. Bounded ⟹ little-o of a diverging denominator: scratch generic lemma
   `isLittleO_of_bounded_of_tendsto_atTop` (`IsLittleO.of_bound`, test
   `‖g X‖ ≥ max C 0 / c` eventually, `Real.le_norm_self`) compiled exit 0.
   (Mathlib alternative: `Asymptotics.isLittleO_one_left_iff : (1) =o[l] f ↔
   Tendsto ‖f‖ atTop` + bounded `=O 1` transitivity — either route fine.)
   Lead file inline proof (`:91-100`, via `abs_of_nonneg mainFour_nonneg`)
   elaborated without error in the §1.4 check.

**Eventually-constant strengthening `[PAPER]`** (not needed for boundedness):
for `X ≥ P_Y` the filter equals the full finite set
`{p admissible : ordFour p ≤ Y}`, so `smallDevFour k Y X` is literally
constant for large `X`. The subset/bounded proof above avoids having to
prove that equality in Lean — recommend keeping it.

**Caveats (each load-bearing; dropping any one breaks "free"):**

- **`p=2` junk exclusion.** For arbitrary `p` the claim "finite many `p`
  with `ordFour p ≤ Y`" needs care: `p=2` has `(4 : ZMod 2) = 0`,
  `orderOf 0 = 0 ≤ Y`, yet `2 ∤ 4^0−1 = 0`… precisely, `2 ∤ 4^d−1` (odd) for
  `d≥1`, and the `d=0` case divides `4^0−1=0` trivially. The argument only
  works because the filter is over `admLeFour` (admissible ⟹ prime `>2`, so
  `4` is a unit mod `p` and `pow_orderOf_eq_one` gives a genuine
  `4^d≡1`). State the finiteness lemma with the `admLeFour`/admissibility
  hypothesis attached (both scratch and lead file do).
- **`Y` fixed.** `C_Y` grows with `Y` (product/`4^Y` bound);
  uniformity in `Y` is exactly §2.5. The statement must not be read as
  `∀ Y, ∃C…` with `C` independent of `Y`.
- **`Main→∞`.** Bounded ⇏ `o(Main)` if `Main` does not diverge
  (abstract: `Main≡1`, small`≡1`). For actual `mainFour k`, divergence is
  **open/conditional** (e.g. implied by abc + `Σ_{P_k}1/p=∞` via
  `tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour`,
  `Phase20AbcBridge.lean:233` `[PROVED-LEAN]` as an implication). So
  "free" means: free *modulo the same `Main→∞` input every other chain
  already assumes* — docstring must say so (lead `:17-18` does).

### 2.4 Strength honesty: fixed-`Y` `Large ⟺ HTAD` — [VACUOUS] restructuring, confirmed

Combining §2.2–§2.3 (all scratch-compiled as
`smallOrdHypFour_of_tendsto_mainFour`,
`HTADFour_iff_large_of_tendsto_mainFour`):

- `Small(Y) ∧ Large(Y) ⟹ HTAD` — no divergence needed (§2.2).
- `HTAD ∧ Small(Y) ⟹ Large(Y)` — no divergence needed (§2.2).
- `Main→∞ ⟹ Small(Y)` for every fixed `Y` (§2.3, free).

Therefore **given `Main→∞`, for every fixed `Y`:
`HTADFour k ↔ LargeOrdHypFour k Y`**, and consequently all the propositions
`LargeOrdHypFour k Y` (varying fixed `Y`) are **equivalent to each other**.
`LargeOrdHyp(Y)` is implied by HT-AD (via the free small part) and implies
HT-AD (via `add`); it is HT-AD with finitely many primes deleted. The
fixed-`Y` split is thus a **vacuous restructuring**: it isolates exactly
zero analytic content in `Small` and leaves exactly all of HT-AD's content
in `Large`. This confirms the prompt's suspicion precisely, including the
direction asked: *yes*, HT-AD (plus `Main→∞`, which makes `Small` free)
implies `LargeOrdHyp(Y)` for each fixed `Y`; and *no*, `LargeOrdHyp(Y)`
is not a weaker/easier hypothesis than HT-AD under the same provisos.

Without `Main→∞` the equivalence can fail abstractly `[PAPER]`:
`Main≡1`, small`≡1`, large`≡−1`, total`≡0=o(Main)` but large`≁o(Main)`.
So any iff theorem must carry either `hm : Tendsto mainFour …` or a
`SmallOrdHyp` hypothesis. (The scratch `HTADFour_iff_large_of_small` carries
the latter; `HTADFour_iff_large_of_tendsto_mainFour` combines it with §2.3.)

**Concordance with lead file.** `Phase30Split.lean:19-22` already says
"honestly, for fixed Y this is a restructuring (all content is in the large
part)" — correct and commendable. But the file states only
`HTADFour_of_largeOrdHyp` (`:103-115`, under `hm`) and **not** the converse.
Recommendation (§2.6): add the iff so the equivalence is kernel-checked,
not just docstring-asserted; a future reader skimming theorem names could
otherwise mistake `HTADFour_of_largeOrdHyp` for progress ("HT-AD from a
new hypothesis") when the hypothesis is HT-AD-strength.

### 2.5 Moving threshold `Y = Y(X)`: algebra survives, freeness dies — [SCOPE]

**What compiles verbatim.** For an abstract threshold function `Y : ℕ → ℕ`,
define `smallDevFourMoving k Y X` with filter `ordFour p ≤ Y X` (likewise
large with `¬≤`), `SmallOrdHypFourMoving`/`LargeOrdHypFourMoving` as
`IsLittleO`s, and the identical proofs give
`nuSumFour_sub_mainFour_eq_small_add_large_moving` and
`HTADFour_of_small_large_moving` — both scratch-compiled exit 0 (App. A).
At each fixed `X` the split is still just `sum_filter_add_sum_filter_not`.
So the *formalization* of a moving split is cheap; the *mathematics* is not
in the identity or the `add` step.

**What breaks: `Small` is no longer free.** The §2.3 bound becomes
`‖smallMoving X‖ ≤ C_{Y(X)}` with `C_Y` (`Σ_{p≤P_Y}|dev_p|`,
`P_Y=∏_{d≤Y}(4^d−1)`, or lead's `4^Y` range) growing fast in `Y`.
`C_{Y(X)} = o(Main(X))` is a genuine uniformity statement: cancellation in
`Σ_{d_p ≤ Y(X)} D_p` over a growing set of small moduli. Nothing in §2.3
gives it; the finite-per-bound argument is exactly what `Y(X)→∞` destroys.

**Extremes (both `[PAPER]`, actual-data quirks)** — useful sanity checks
against quantifying over the threshold:

- `Y ≡ 0`: admissible `d_p>0`, so small`≡0` (free), large`≡` total `≡` HT-AD.
  (Fixed-`Y` case `Y=0` of §2.4.)
- `Y(X)=X`: for admissible `p≤X`, `d_p ∣ p−1` (unit order divides `p−1`;
  cf. `ZMod.orderOf_dvd_card_sub_one` use at `Phase15HDBridge.lean:140`), so
  `d_p ≤ p−1 ≤ X−1 ≤ Y(X)`: large`≡0` (free), small`≡` total `≡` HT-AD.
  The vacuity flips sides. Hence: `∃Y, SmallMoving(Y)∧LargeMoving(Y)` is
  trivial in bad ways, `∀Y:ℕ→ℕ, …` is false-strength (it would entail
  HT-AD at `Y(X)=X` from the small side alone). **Do not quantify over
  `Y:ℕ→ℕ`** without a growth hypothesis tying `Y` to `X`.

**`Y(X)=X^θ` (`0<θ<1`).** This is where content would live, but both halves
now carry uniformity: `SmallMoving` needs cancellation over
`{p≤X : d_p ≤ X^θ}` (a set whose crude size bound is already
`#prime divisors of ∏_{d≤X^θ}(4^d−1)`, and each term `|D_p|` uncontrolled —
§2.3's bound is useless at this scale), while `LargeMoving` still contains
essentially all admissible `p` heuristically (typical `d_p` is large), so
§3's CS bound loses the same `√N` as Phase 26. A moving split therefore
*transfers* HT-AD's difficulty into two uniformity statements; it does not
reduce it. Formalizing `X^θ` itself (`Nat.floor` of `Real.rpow`, growth
lemmas) is extra friction for no gain this phase.

**Recommendation.** (Preferred) Formalize only the fixed-`Y` package (§2.6)
labelled `[vacuous restructuring]`. (Optional scaffold) If the lead wants
moving-threshold definitions for future work, use abstract `Y : ℕ → ℕ`
(§2.5 shapes above, compiled) with docstrings stating the two hypotheses
are open uniformity inputs, `SmallMoving` is **not** free, and no specific
`X^θ` definition is endorsed. Do not define `Real.rpow`-floor thresholds
in this phase.

### 2.6 Recommended lead package (concordance with `Phase30Split.lean` as read)

Already present in the lead file (keep; names are good):
`smallOrdSumFour:37`, `largeOrdSumFour:42`, `small_add_largeOrdFour:47`,
`LargeOrdHypFour:54`, `smallOrdHypFour_of_tendsto_mainFour:60`,
`HTADFour_of_largeOrdHyp:103`, base-2 analogues `:118-197`,
`signed_not_implies_HTAD_abstract:201` (fix per §1.4).
Base-2: the lead file's `Two` proofs mirror `Four` (with `2^Y` bound,
`ordTwo_pos_of_mem_admFour` at `:167`); scratch here is Four-only — rely on
lead's build for `Two`, do not cite S3 scratch for it.

Additions recommended (adapt scratch proofs; S3 scratch names in brackets):

1. **Converse/iff** (machine-check the vacuity):
   `largeOrdHypFour_of_HTADFour (hm : Tendsto (mainFour k) atTop atTop) :
   HTADFour k → LargeOrdHypFour k Y` [scratch `large_of_HTAD_of_small` +
   `smallOrdHyp…of_tendsto`], and
   `HTADFour_iff_largeOrdHypFour_of_tendsto_mainFour (hm) (Y) :
   HTADFour k ↔ LargeOrdHypFour k Y` [scratch
   `HTADFour_iff_large_of_tendsto_mainFour`]. Two-track (`Two`) analogues
   by the same pattern. Docstring on `LargeOrdHypFour` must add:
   "for fixed `Y`, equivalent to `HTADFour` given `Main→∞`
   (`HTADFour_iff_largeOrdHypFour_of_tendsto_mainFour`); not a weaker input".
2. **Module-docstring honesty sentence** (lead `:19-22` is close; suggested
   sharpening, adapt verbatim): "For fixed `Y` the small part is free
   (bounded, §finiteness) given `Main→∞`, and `LargeOrdHypFour k Y` is
   *equivalent* to `HTADFour k` given `Main→∞`: the fixed-`Y` split is a
   restructuring isolating no analytic content. A moving threshold
   `Y(X)→∞` is where uniformity content would live; it is not formalized
   here and `Small` is not free at moving thresholds (Phase 30 S3 audit)."
3. **CS large-part bound** (§3) as a *barrier* theorem, squared form
   preferred, names e.g. `largePairSumFour`, `norm_largeOrdSumFour_sq_le`
   (avoid unqualified `N_Y`: the card depends on `X` as well as `Y`).
   Do **not** add a theorem `LargeOrdHyp_of_…` from CS.
4. Fix §1.4 (`signed_not_implies_HTAD_abstract` `:208,223-224`).
5. After all edits: `lake build` exit 0, zero `sorry` warnings,
   `#print axioms` standard-three-only for every new theorem (AGENTS.md
   §3–4). Note the lead file was untracked at audit time and is imported by
   `ProofGen.lean:91` (as read at audit end) — axiom-audit
   (`#print axioms`) entries for it are the lead's call.

Suggested docstring for `smallOrdHypFour_of_tendsto_mainFour` already at
`:57-59` is accurate; ensure it keeps "For fixed Y" and the `hm` proviso
visible (it does).

## 3. CS large-part bound: statement shape confirmed, usefulness refuted at natural scale

### 3.1 Exact statement shapes — [CONFIRMED] `[SCRATCH]`

Pin the normalisations first (Phase 26 traps, §3.3):

- `pairsCardFour k p` (`Phase26LSQ.lean:244-246`): **ordered** equal-class
  pair count `#{(q,q')∈ℬ_p² : q≡q' mod d_p}` (diagonal included).
- Large filter (fixed `Y`): `s_{Y,X} = (admLeFour k X).filter (fun p => ¬ ordFour p ≤ Y)`.
- `N_{Y,X} := s_{Y,X}.card` — depends on `X` **and** `Y`; the prompted `N_Y`
  must be read as `N_{Y,X}`. (For fixed `Y`, `N_{Y,X} = N_X − O_Y(1)` since
  the small-order primes are finite — §2.3 — so `N_{Y,X}≍N_X`.)
- `largePairSumFour k Y X := Σ_{p∈s_{Y,X}} (pairsCardFour k p : ℝ)`
  (**unnormalised** pairs; cf. `PairsSumFour`, `Phase26LSQ.lean:542-543`,
  restricted to the filter).
- `largeAvgCharSumFour k Y X := Σ_{p∈s_{Y,X}} (((nuFour k p:ℝ) −
  mainTermFour k p : ℝ) : ℂ)`.

Prompted bound, squared (preferred in Lean) and sqrt/real forms — both
scratch-compiled exit 0:

```lean
theorem norm_largeAvgCharSumFour_sq_le (k : ℤ) (Y X : ℕ) :
    ‖largeAvgCharSumFour k Y X‖ ^ 2 ≤
      (((admLeFour k X).filter (fun p => ¬ ordFour p ≤ Y)).card : ℝ) *
        largePairSumFour k Y X

theorem abs_largeDevFour_le_sqrt (k : ℤ) (Y X : ℕ) :
    |largeDevFour k Y X| ≤
      Real.sqrt ((((admLeFour k X).filter (fun p => ¬ ordFour p ≤ Y)).card : ℝ) *
        largePairSumFour k Y X)
```

where `largeDevFour` is the real large sum of §2.1 (lead: `largeOrdSumFour`).

### 3.2 Derivation from Phase 26 lemmas — [CONFIRMED] `[SCRATCH]`

Two Phase 26 lemmas suffice, applied to the filtered finset:

1. Generic CS: `norm_sum_sq_le_card_mul_sum_norm_sq (s) (D) :
   ‖Σ_{i∈s} D i‖² ≤ s.card · Σ ‖D i‖²` (`Phase26LSQ.lean:334-355`).
2. Per-prime defect bound:
   `defectSqFour_term_le (hp : p ∈ admissibleFourPrimes k) :
   ‖(((nuFour k p:ℝ) − mainTermFour k p : ℝ):ℂ)‖² ≤ (pairsCardFour k p : ℝ)`
   (`Phase26LSQ.lean:368-370` — **statement**; see trap §3.3).

Squared-form proof (scratch, compiled):
`le_trans (norm_sum_sq_le_card_mul_sum_norm_sq _ _)` then
`mul_le_mul_of_nonneg_left (Finset.sum_le_sum …) (Nat.cast_nonneg _)`, where
the sum step feeds `defectSqFour_term_le` the admissibility extracted by
`(mem_admLeFour_iff.mp (Finset.mem_filter.mp hp).1).2`. This is exactly
Phase 26's `norm_AvgCharSumFour_sq_le` proof (`:565-576`) restricted to
`s_{Y,X}`. Sqrt form: cast identity
`((largeDevFour … : ℝ):ℂ) = largeAvgCharSumFour …` by
`simp [largeDevFour, largeAvgCharSumFour, devFour]`, then
`Real.le_sqrt (norm_nonneg _) hnn` (**both** nonnegativity arguments required —
Phase 26 S3 §2.1 pitfall) + `Complex.norm_real` + `Real.norm_eq_abs`.
Recommendation: formalize the **squared** form in the repo (avoids sqrt
manipulation downstream); add sqrt form only if a consumer needs it.

### 3.3 Traps and strength — bound true, implication to `LargeOrdHyp` [FALSE] at natural scale

- **Trap 1 (normalisation, load-bearing).** The per-prime bound is
  `‖D_p‖² ≤ pairs_p`, **not** `≤ pairs_p/φ_p = main_p + offdiag_p`. The
  stronger form is false: `φ=3`, class counts `(3,0,0)`, hit class `0` gives
  `‖D‖²=4 > pairs/φ=3` (Phase 26 S3 §1.6, App. B there). The current file's
  docstring at `Phase26LSQ.lean:366-367` still asserts the false
  `pairs_p/φ_p` form while its theorem `:368-370` proves the correct weaker
  `≤ pairs_p` — the formalizer must use the **statement**, and ideally the
  lead should fix that docstring opportunistically. Using the false form
  would "improve" §3.1 to `√(N·(Main_large+OffDiag_large))` — unprovable.
- **Trap 2 (√N loss persists).** Even granting `Σ_{large} pairs_p` at its
  smallest conceivable scale, CS gives
  `|Σ_{large} D_p| ≤ √(N_{Y,X} · Σ_{large} pairs_p)`; concluding
  `= o(Main)` would need roughly `N_{Y,X}·Σ pairs = o(Main²)`. For fixed
  `Y`, `N_{Y,X} = N_X − O_Y(1)` (admLe card, `≍ X/log X` heuristically) while
  `Main` grows slowly — the Phase 26 barrier (`PHASE26_FINAL_REPORT.md`
  §2–3, `PHASE26_LSQ_REDTEAM.md` §2.2/§3: no natural-scale second moment
  implies HT-AD; countermodels with `OffDiag=0`, `ΣD=±Main`) applies
  verbatim with `N_X` replaced by `N_{Y,X}`. Moreover `pairs_p ≥ ω_p`
  (diagonal, Phase 26) so `Σ_{large} pairs_p ≥ Σ_{large} ω_p ≫ Main`-scale
  (`main_p = ω_p/φ_p` with `φ_p` typically large). For moving
  `Y(X)=X^θ`, `N_{Y,X}` counts `{p≤X : d_p>X^θ}` — still essentially all
  admissible `p` for `θ<1/2` by the divisor-count bound of §2.5, and not
  small for larger `θ` either. **Conclusion:** §3.1 is a correct
  formalizable *barrier* statement (Phase 26 pattern on a sub-sum); it does
  not imply `LargeOrdHypFour` for fixed or moving `Y`, and no
  `HTADFour_of_…CS…` theorem should be stated from it. Name/docstring it as
  the Phase 26 barrier restricted to the large filter (§2.6 item 3).

## Appendix A. Scratch verification (S3, temp files; no `lake build`)

Environment: Windows, repo root, `lake env lean <file>`; files under
`C:\Users\davea\AppData\Local\Temp\opencode\phase30_s3\` (outside repo, not
deliverables). Exit 0 unless stated. Axioms printed by `#print axioms` are
`[propext, Classical.choice, Quot.sound]` for every theorem listed (the
standard three; `AGENTS.md` §4).

| File | Contents | Result |
|---|---|---|
| `countermodel.lean` | §1.3 verbatim: `tendsto_mainC`, `signed_countermodel`, `not_isLittleO_countermodel`, bundled `signed_not_implies_isLittleO`; `#print axioms` ×4 | **exit 0** (final run). Draft 1 exit 1: inline `((max X₀ 1 : ℕ) : ℝ)` cast parse error; fixed by `set n := max X₀ 1` (formalizer note §1.3) |
| `probe.lean` | `#check` on `@HTADFour`, `@nuSumFour`, `@admLeFour`, `@Finset.sum_filter_add_sum_filter_not`, `@IsLittleO.add/.sub`, `@norm_sum_sq_le_card_mul_sum_norm_sq`, `@defectSqFour_term_le`, `@norm_AvgCharSumFour_sq_le`, `@isLittleO_one_left_iff`, `@Finset.sum_sub_distrib` (importing `ProofGen.Erdos479.Phase26LSQ`) | exit 0 outputs quoted §§2–3 (e.g. `defectSqFour_term_le : … ≤ ↑(pairsCardFour k p)` — unnormalised) |
| `split.lean` | §2.1–2.5, §3: `devFour`, `smallDevFour`, `largeDevFour`, split identity, `SmallOrdHypFour`/`LargeOrdHypFour` defs, `HTADFour_of_small_large`, `large_of_HTAD_of_small`, `HTADFour_iff_large_of_small`, generic bounded⟹little-o, `dvd/le_prod…four_sub_one…`, `smallDevFour_bounded`, `smallOrdHypFour_of_tendsto_mainFour`, `HTADFour_iff_large_of_tendsto_mainFour`, `largePairSumFour`, `largeAvgCharSumFour`, `norm_largeAvgCharSumFour_sq_le`, `abs_largeDevFour_le_sqrt`, moving-threshold defs + identity + `HTADFour_of_small_large_moving`; `#print axioms` ×14 | **exit 0** (final run, all 14 standard). Intermediate runs: exit 1 twice — (i) `simp only []` no-progress + folded-def `rw` in `large_of_HTAD_of_small`, (ii) unannotated `pow_pos … _` in `hle1`; both fixed as in final text. Note scratch names live in namespace `Phase30S3` and **clash** with lead names (`LargeOrdHypFour`) if pasted into `ProofGen.Erdos479` — rename per §2.6 |
| `Phase30Split.lean` (lead tree file, read-only check) | `lake env lean ProofGen\Erdos479\Phase30Split.lean` | **exit 1**: errors at `:223-224`, warning at `:208` (§1.4); no errors reported in split/small/HT-AD part `:36-197`. This is not a `lake build`; lead must rebuild after fix |

No other files edited. `git status` at audit time showed pre-existing
unrelated modifications/untracked files (other phases/subagents); S3's only
repo write is this report.

## Appendix B. Sources

- Definitions: `Phase15HDBridge.lean:44-95` (`admLeFour:44`, `ordFour:48`,
  `mainTermFour:76`, `mainFour:86`, `nuSumFour:94`), `:108-141`
  (`mem_admLeFour_iff`, `ordFour_pos_of_mem_admFour` incl.
  `orderOf_dvd_card_sub_one` at `:140`);
  `Phase9PrimePairConstruction.lean:40-41` (`admissibleFourPrimes`);
  `Phase22SignedEquid.lean:36-37` (`SignedEquidHypFour`);
  `Phase23HTAD.lean:306-307` (`HTADFour`), `:442-454`
  (`eventually_le_nuSumFour_of_HTAD`).
- Lead Phase 30 file as read: `ProofGen/Erdos479/Phase30Split.lean`
  (`smallOrdSumFour:37`, `largeOrdSumFour:42`, `small_add_largeOrdFour:47`,
  `LargeOrdHypFour:54`, `smallOrdHypFour_of_tendsto_mainFour:60`,
  `HTADFour_of_largeOrdHyp:103`, Two analogues `:118-197`,
  `signed_not_implies_HTAD_abstract:201-224`).
- Phase 26 CS/Parseval layer: `Phase26LSQ.lean:244-246` (`pairsCardFour`),
  `:334-355` (`norm_sum_sq_le_card_mul_sum_norm_sq`), `:358-370`
  (`defectSqFour_term_le` — docstring/statement mismatch §3.3),
  `:542-543` (`PairsSumFour`), `:565-576` (`norm_AvgCharSumFour_sq_le`);
  `research/phase26/PHASE26_LSQ_REDTEAM.md` §1.6 (false `pairs/φ` identity,
  counterexamples), §2.2 (√N loss), §3 (no natural-scale second moment ⟹
  HT-AD); `PHASE26_FINAL_REPORT.md` (LSQ insufficient, ν≡0 countermodel).
- `Main→∞` conditional chain:
  `tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour`
  (`Phase20AbcBridge.lean:233`), used at `Phase22SignedEquid.lean:61`.
- Mathlib (pinned): `Analysis/Asymptotics/Defs.lean:178-187`
  (`isLittleO_iff`, `IsLittleO.bound/.of_bound`),
  `Analysis/Asymptotics/Arith.lean:168,220` (`IsLittleO.add/.sub`),
  `Analysis/Asymptotics/Lemmas.lean:104` (`isLittleO_one_left_iff`),
  `Finset.sum_filter_add_sum_filter_not`,
  `Finset.sum_sub_distrib`, `Finset.abs_sum_le_sum_abs`,
  `Real.le_sqrt`, `Real.le_norm_self`, `pow_orderOf_eq_one`,
  `Nat.modEq_iff_dvd'`, `ZMod.natCast_eq_natCast_iff` (signatures
  `[SCRATCH]`-checked, App. A).

*End of audit.*
