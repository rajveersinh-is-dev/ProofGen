# Phase 28 (S2) — BMResp Derivation Red Team (BMRespHypFour ⟹ HTADFour)

**Scope.** Audit of the Phase-28 plan: define, for base 4,

```lean
def BMRespHypFour (k : ℤ) (M : ℕ) : Prop :=
  ∀ f : ZMod M → ℂ, (∀ r, ‖f r‖ ≤ 1) →
    Asymptotics.IsLittleO Filter.atTop (bmSumFour (fun q => f (q : ZMod M)) k)
      (fun X => ((mainFour k X : ℝ) : ℂ))
```

derive `HTADFour` by `f ≡ 1` specialization reusing the Phase-27 identity
`bmSumFour_one` (`Phase27BM.lean:142-153`), and chain through the Phase-23
HT-AD chain (`Phase23HTAD.lean:405-412`). Audit items: (1a) the `β`-function
equality at `f ≡ 1` (defeq/`rfl` vs `funext`), (1b) the derivation skeleton,
(2) the `M = 0` and `M = 1` edges (plus a bonus `M = 2` check forced by the
module docstring), (3) strength hierarchy and plausibility, (4) formalization
pitfalls.

**Independence / timing note.** The integrated file
`ProofGen/Erdos479/Phase28BMResp.lean` (107 lines) appeared in the tree
*while* this audit was running. This report therefore audits the **actual
file** line-by-line against the plan, not only the plan text. The file's
definition, hierarchy theorem, derivation, and both chains match the plan
exactly (§4). S2 edited no Lean file; all checks below are scratch files in
`C:\Users\davea\AppData\Local\Temp\opencode\phase28_s2\`, compiled with
`lake env lean`. S2 did **not** run `lake build` (the lead's
`PHASE28_FINAL_REPORT.md` §4 reports `lake build` exit 0, 8334 jobs — cited,
not rerun by S2; the tree was under parallel edit during the audit).

**Labels.** `[CONFIRMED]` = survives with evidence; `[SCRATCH]` = compiled by
S2 in a temp file (Appendix A); `[SCRATCH-NEW]` = not in the integrated file,
proved in scratch here; `[SCHEMA]` = strictness countermodel over abstract
summand data (Phase-27 precedent), not actual `4^p − k` data; `[S1-CITED]` =
Phase-28 S1 computational output, cited not recomputed; `[DOC-FIX]` = wording
in the integrated file / Phase-28 reports that must be corrected.

## 0. Executive verdict

| # | Item | Verdict |
|---|---|---|
| 1 | Def shape: reuses existing `bmSumFour` with `β(q) = f((q : ZMod M))`, no new double sum | **[CONFIRMED]** `Phase28BMResp.lean:38-41` verbatim the plan shape. Correct choice: a fresh `BMRespDoubleSumFour` (Phase 27 S3 §4.3 shape, ModEq indicator) would have cost an indicator-conversion lemma against `bmSumFour`'s ZMod-cast indicator |
| 2a | At `f := fun _ => 1`: `bmSumFour (fun q => (fun _ => 1) (↑q)) = bmSumFour (fun _ => 1)` | **[CONFIRMED]** `[SCRATCH]` by `rfl` — beta/alpha only. The `Pi.one` form `(1 : ZMod M → ℂ)` is *also* `rfl`-defeq, and a `funext`+`simp` route works. All four routes compiled (App. A) |
| 2b | `BMRespHypFour k M ⟹ HTADFour k` for **every** `M` (incl. `0`) | **[CONFIRMED]** `[SCRATCH]` two independent routes: (i) integrated file's annotated-`h1` form (`Phase28BMResp.lean:64-72`, standalone `lake env lean` exit 0); (ii) naive Phase-27 copy with no ascription — `rw [bmSumFour_one] at hX` matches through the beta-redex (scratch2, App. A). Bound side-goal `by simp` at `f ≡ 1` ✓ |
| 3 | Hierarchy direction `BMHypFour k ⟹ BMRespHypFour k M` | **[CONFIRMED]** integrated file `:50-53`; one line: `β := fun q => f ↑q`, bound `hf _`. Quantifier inclusion direction is correct (larger class ⟹ smaller) |
| 4a | `M = 1`: `HTADFour k ↔ BMRespHypFour k 1` (exact repackaging) | **[CONFIRMED]** `[SCRATCH-NEW]` full iff compiled (App. A). Forward is item 2b; converse: `ZMod 1` subsingleton ⟹ `f ≡ f 0`, then `bmSumFour (fun _ => c) = c • cast(νSum − Main)` (new const-mul lemma) + `‖f 0‖ ≤ 1` |
| 4b | `M = 2`: same collapse — **contradicts the integrated docstring** "strictly stronger than HT-AD for M>1" (`Phase28BMResp.lean:23-24`, repeated in `PHASE28_BASELINE_AUDIT.md:28-29`) | **[DOC-FIX]** `[SCRATCH-NEW]` full iff compiled (App. A): on the support every `q` is prime with `q > p > 2` (`Phase15HDBridge.lean:58` filter `p < q`; `:40` admissibility `2 < p`), hence `(q : ZMod 2) = 1` and `f` is constant on the support. Correct threshold is `φ(M) > 1` (i.e. `M ≥ 3`), as Phase 27 S3 already stated (`PHASE27_BM_REDTEAM.md:465`) |
| 4c | `M = 0`: `ZMod 0 = ℤ`, derivation still works, **but** `BMRespHypFour k 0 ↔ BMHypFour k` exactly | **[CONFIRMED]** `[SCRATCH-NEW]` full iff compiled (App. A; hard direction extends `β` by `f(r) = β(r.toNat)`, and `Int.toNat ↑q = q` is `rfl`). Missing warning **[DOC-FIX]**: at `M = 0` the premise is arbitrary-`β` BMHyp, heuristic-false (Phase 27 S3 §2). The integrated module doc (`:23-27`) warns about `M = 1` but not `M = 0` |
| 5 | Chains: `BMRespHyp ⟹ HTAD ⟹ (solutionSet k).Infinite` both tracks | **[CONFIRMED]** integrated file `:88-105` delegating to the Phase-23 chains verbatim; standalone compile exit 0; `#print axioms` standard three only (App. A) |
| 6 | Strength strictness | **Schema-only, `φ(M) > 1`:** `HTAD ⇏ BMResp(M)` and `BMResp(M) ⇏ BMHyp` over abstract data (§3.1 countermodels). No strictness claim for actual `k` is proved (both sides open). Equalities at `M ∈ {0}` (top) and `M ∈ {1,2}` (bottom) from items 4a–4c |
| 7 | Plausibility of `BMRespHypFour k M` | **[PLAUSIBLY TRUE (conditional), `(k,M)`-dependent]** `[S1-CITED]`: generic `k` bias saturates (`B_r = O(1)`, ratio `→ 0`); special `k` lock `a_p mod g` and `B_r ≍ 0.2·Main` — BMResp heuristic-**false** there (§3.2). S1's markdown audit was still pending at report time (`PHASE28_FINAL_REPORT.md:24-25`); numbers below are from its computational output |

**Bottom line.** The derivation is exactly as planned and is kernel-correct
in the integrated file — no load-bearing logic defect. The defects are
**labeling defects at the degenerate moduli**: the "strictly stronger for
`M>1`" docstring claim is false at `M=2` (scratch-proved iff), and the
missing `M=0` warning invites instantiating the chain with the
heuristic-false arbitrary-`β` premise. Both are one-paragraph docstring
fixes (§4.3 gives replacement text), plus optional formalized degeneracy
lemmas whose proofs are already scratch-compiled here.

Notation. `β_f(q) := f((q : ZMod M))`, `d_p = ordFour p`, `φ_p` totient,
`a_p = discLogFour k p`. `HTADFour` is
`IsLittleO atTop (fun X => nuSumFour k X − mainFour k X) (mainFour k)`
(`Phase23HTAD.lean:306-307`), and `bmSumFour_one` (`Phase27BM.lean:142-153`)
identifies the `β ≡ 1` bilinear sum with `((νSum − Main : ℝ) : ℂ)`.

## 1. The `β`-equality at `f ≡ 1` and the derivation — [CONFIRMED] `[SCRATCH]`

### 1.1 (a) Pointwise / definitional equality of the coefficient systems

Instantiating the def's `β` at `f := fun _ => 1` gives
`fun q => (fun _ => (1 : ℂ)) ((q : ZMod M))`. All of the following compiled
(scratch2, App. A, exit 0):

```lean
example (k : ℤ) (M : ℕ) (X : ℕ) :
    bmSumFour (fun q => (fun _ => (1 : ℂ)) ((q : ZMod M))) k X
      = bmSumFour (fun _ => 1) k X := rfl

example (M : ℕ) :
    (fun q : ℕ => (fun _ => (1 : ℂ)) ((q : ZMod M))) = (fun _ => 1) := rfl
```

The two `β`'s differ only by beta-reduction/alpha, so they are
definitionally equal — no `funext` needed. The `Pi.one` variant the prompt
asked about also works definitionally:

```lean
example (k : ℤ) (M : ℕ) (X : ℕ) :
    bmSumFour (fun q => (1 : ZMod M → ℂ) ((q : ZMod M))) k X
      = bmSumFour (fun _ => 1) k X := rfl   -- Pi.one_apply holds by rfl

example (M : ℕ) :
    (fun q : ℕ => (1 : ZMod M → ℂ) ((q : ZMod M))) = (fun _ => 1) := by
  funext q
  simp
```

Recommendation: specialize with `(fun _ => 1)` in final code anyway (as the
integrated file does). The `Pi.one` form is defeq but unreadable, and its
bound side-goal needs `Pi.one_apply` simp-normalization instead of plain
beta. `f := fun _ => 1` makes `β(q) = 1` *syntactically*, no lemmas.

### 1.2 (b) Derivation skeleton — two routes compile

**Route 1 (integrated file, `:62-72`).** The type ascription on `h1` forces
the definitional conversion at elaboration time:

```lean
theorem HTADFour_of_BMRespHypFour {k : ℤ} {M : ℕ} (h : BMRespHypFour k M) :
    HTADFour k := by
  have h1 : Asymptotics.IsLittleO Filter.atTop (bmSumFour (fun _ => (1 : ℂ)) k)
      (fun X => ((mainFour k X : ℝ) : ℂ)) :=
    h (fun _ => 1) (fun r => by simp)
  unfold HTADFour
  rw [Asymptotics.isLittleO_iff] at h1 ⊢
  intro c hc
  filter_upwards [h1 hc] with X hX
  rw [bmSumFour_one, Complex.norm_real, Complex.norm_real] at hX
  exact hX
```

**Route 2 (naive Phase-27 copy, scratch2).** No ascription; the elaborator
beta-reduces the instantiated type and `rw [bmSumFour_one] at hX` still
matches (this was the one genuine uncertainty in item 1 — resolved
positively):

```lean
theorem HTADFour_of_BMRespHypFour_scratch2 {k : ℤ} {M : ℕ}
    (h : BMRespHypFour k M) : HTADFour k := by
  have h1 := h (fun _ => 1) (fun r => by simp)
  unfold HTADFour
  rw [Asymptotics.isLittleO_iff] at h1 ⊢
  intro c hc
  filter_upwards [h1 hc] with X hX
  rw [bmSumFour_one] at hX
  rwa [Complex.norm_real, Complex.norm_real] at hX
```

`#print axioms` (both routes, scratch2 run): `[propext, choice, Quot.sound]`
(`choice` = `Classical.choice` under `open Classical`). Keep Route 1 in the
repo: it is robust to a future syntactic change in `bmSumFour_one`'s LHS
(e.g. `(fun _ => 1)` → `(1 : ℕ → ℂ)`), because the ascription only needs
defeq, whereas Route 2's `rw` needs syntactic match after beta. The
complex-to-real conversion (`isLittleO_iff` + `Complex.norm_real` ×2) needs
**no** `Main → ∞` hypothesis — the `isLittleO_iff` bound form absorbs
`Main X = 0` junk (same observation as Phase 27 S3 §1.2; the `Main→∞`
requirement in Phase 27 §3.1 was specific to the Dirichlet-`χ₀` defect, not
to this derivation). No admissibility hypothesis is needed anywhere: the
identity `bmSumFour_one` is unconditional (`Phase27BM.lean:142-153`).

## 2. Degenerate moduli — the audit's substantive findings

The implication theorems are valid for **all** `M : ℕ` (no `NeZero M`
instance is needed: `ZMod M` and `ℕ-cast` are defined for `M = 0` too). But
the *hypothesis* `BMRespHypFour k M` collapses at both ends of the ladder.
This is invisible from the derivation's validity — it is a statement about
what the premise says.

### 2.1 `M = 1`: `HTADFour k ↔ BMRespHypFour k 1` — [SCRATCH-NEW]

`ZMod 1` is a subsingleton, so every `f : ZMod 1 → ℂ` equals the constant
`fun _ => f 0`, and `β_f(q) = f 0` for every `q` (all casts `(q : ZMod 1)`
are equal). The hypothesis therefore says exactly
`∀ c, ‖c‖ ≤ 1 → c • cast(νSum − Main) =o[atTop] cast(Main)`, which is
HT-AD. Scratch proof of the converse (forward is §1.2) needs one new
algebra lemma, also scratch-compiled:

```lean
theorem bmSumFour_const_mul_scratch (c : ℂ) (k : ℤ) (X : ℕ) :
    bmSumFour (fun _ => c) k X = c * bmSumFour (fun _ => 1) k X := by
  unfold bmSumFour
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp
```

(`Finset.mul_sum` twice, inner step by `simp`; an earlier draft's
`simp [mul_assoc]` drew an unused-simp-arg linter warning — plain `simp`
is the clean form.) With `rw [bmSumFour_const_mul_scratch, bmSumFour_one]`
giving `bmSumFour (fun _ => c) k X = c * cast(νSum − Main)`, the converse is
`isLittleO_iff` + `norm_mul` + `Complex.norm_real` + `gcongr` with `hf 0`
(full proof in Appendix A; axioms standard three). The prompt's "`⟺`
HT-AD ✓ note this" is therefore not just a remark — it is a 30-line formal
iff, recommended as an optional repo lemma (§4.2) so the collapse is
machine-checked rather than doc-asserted. Note the prompt's phrasing
"c·(νSum−Main cast) = o(Main) ⟺ HT-AD": the ⟸ direction is exactly this
const-mul computation; the ⟹ direction needs only `c = 1`.

### 2.2 `M = 2`: also collapses — docstring claim false — [SCRATCH-NEW] `[DOC-FIX]`

The integrated module doc says BMRespHyp(M) "is strictly stronger than
HT-AD for M>1" (`Phase28BMResp.lean:23-24`). For actual data this is false
at `M = 2`. Every `q` occurring in any sum satisfies `q ∈
bigPrimeDivsFour k p` for admissible `p`, i.e. `q` is a prime factor
(`Phase15HDBridge.lean:58`, `Nat.mem_primeFactors`) and `p < q` (the filter
predicate), while admissibility gives `2 < p` (`:40`). Hence `q > 2`, `q`
is an odd prime, `(q : ZMod 2) = 1`, and `f((q : ZMod 2)) = f 1` on the
entire support: `β_f` is effectively constant. Scratch-compiled support
lemma and full iff (App. A):

```lean
theorem bmSumFour_resp_two_scratch (k : ℤ) (f : ZMod 2 → ℂ) (X : ℕ) :
    bmSumFour (fun q => f ((q : ZMod 2))) k X = bmSumFour (fun _ => f 1) k X
```

(Proof route: `Finset.sum_congr` ×2; `mem_admLeFour_iff` for `2 < p`;
`Finset.mem_filter` + `Nat.mem_primeFactors` for prime `q, p < q`; cast via
`(ZMod.natCast_eq_natCast_iff q 1 2).mpr (Nat.odd_iff.mp hodd)` then
`simpa`; closing `simp only [hcast]` — plain `rw [hcast]` fails because the
goal's `(fun q => f ↑q) q` is an un-beta-reduced redex, a useful trap to
record.) Hence `HTADFour k ↔ BMRespHypFour k 2`.

General principle behind both collapses: the classes that occur with
infinite support are the **unit** classes mod `M` (a prime `q > M` can only
be ≡ a unit; nonunit classes `r` only occur for `q ∣ M`, finitely many,
with `p < q`). So the effective dimension is `φ(M)`, and collapse at the
bottom holds iff `φ(M) = 1` iff `M ∈ {1, 2}`. The correct docstring
threshold is `φ(M) > 1` — Phase 27 S3 had it right
(`PHASE27_BM_REDTEAM.md:465`: "strictly stronger than HT-AD iff `φ(M)>1`");
the integrated Phase-28 docstring dropped the qualifier. The same fix
applies to `PHASE28_BASELINE_AUDIT.md:28-29` ("M>1 strictly stronger in
general") when the lead next touches it. Scope: the `M = 2` iff above is
base-4 only; the base-2 support argument is parallel (`bigPrimeDivsTwo`
has the same `p < q` filter shape) but was **not** scratch-audited by S2.

### 2.3 `M = 0`: derivation valid, premise = BMHyp — [SCRATCH-NEW] `[DOC-FIX]`

`ZMod 0 = ℤ` definitionally and `(q : ZMod 0)` is the cast `ℕ → ℤ`, so
`f((q : ZMod 0))` with `f : ℤ → ℂ` is an *arbitrary* bounded `β` (values at
negative integers are irrelevant; values at naturals are unconstrained).
Scratch-compiled iff (App. A): the hard direction extends `β : ℕ → ℂ` by
`f(r) = β (Int.toNat r)`; the side identity
`(fun q => β (Int.toNat ((q : ZMod 0)))) = β` holds by `funext q; rfl`
(`Int.toNat` of the `ℕ`-cast into `ZMod 0` reduces definitionally — note
`simp` makes *no progress* here; `rfl` is the working tactic, recorded as a
trap). The easy direction is item 3 below at `M = 0`.

Consequences: (i) `HTADFour_of_BMRespHypFour` at `M = 0` is a correct
theorem whose premise is exactly the heuristic-false `BMHypFour`
(Phase 27 S3 §2: envelope `A(X) ≍ Θ(Main)`, fixed private-`β` witness) —
the derivation's validity at `M = 0` must not be read as plausibility;
(ii) the integrated module doc warns "`At M=1` it collapses to HT-AD"
(`:26`) but is silent on `M = 0`. Recommended: add the `M = 0` warning to
the docstring and, optionally, formalize the iff (§4.2) so the trap is
machine-checked. Instantiate only fixed `M ≥ 3` when *using* the hypothesis
(Phase 27 S3 §3.3 recommendation, endorsed here).

## 3. Strength hierarchy and plausibility

### 3.1 Direction and strictness — [CONFIRMED] implications, [SCHEMA] strictness

Proved implications (integrated file, all `M`, no side conditions):

```
BMHypFour k  ──BMRespHypFour_of_BMHypFour──▶  BMRespHypFour k M  ──HTADFour_of_BMRespHypFour──▶  HTADFour k
   (Phase28BMResp.lean:50-53)                        (Phase28BMResp.lean:62-72)
```

Direction check: `BMHypFour` quantifies over all `β : ℕ → ℂ`; periodic
`β_f` are a subclass, so BMHyp specialized at `β_f` (bound `hf _`) gives
BMResp. The specialization `f ≡ 1` is one member of the subclass, giving
HT-AD. Both arrows are the correct way round; the converse arrows are not
formalizable (below).

Strictness is **schema-level only** (no proof for actual `k` exists or is
claimed — both endpoints are open for actual data):

- **`HTAD ⇏ BMResp(M)` when `φ(M) > 1` [SCHEMA].** Abstract stage data:
  one pair per stage `n`, `Main(N) = N`, coefficients alternating between
  two distinct unit classes `r₀ ≠ r₁ (mod M)` with `c_n = (−1)^n`. Total
  `Σcₙ ∈ {0,−1} = o(N)` (HT-AD holds); the class sum `C^{(r₀)} ≍ N/2`
  with `f = 1[r₀]` (bounded) violates BMResp. Needs two unit classes —
  exactly `φ(M) > 1`. (Phase 27 S3 §3.3, same countermodel.)
- **`BMResp(M) ⇏ BMHyp` [SCHEMA].** Stages all in one class `r₀` with
  `c_n = (−1)^n` per private `q_n`: every periodic `f` sees the constant
  multiple `f(r₀)·Σcₙ = o(N)`, but `β(q_n) = (−1)^n` (non-periodic) gives
  `N ≠ o(N)`. This is the Phase-27 §2.4 private-`q` mechanism restricted
  to one residue class.

So the honest ladder is: equalities at `M=0` (top) and `M∈{1,2}` (bottom,
§2), and for `M ≥ 3` a proved-implications ladder with schema-strict steps.
The integrated docstring's gloss "HT-AD in every residue class mod M
simultaneously" (`:23-25`) is accurate at schema level for `M ≥ 3`:
`∀f` bounded vanishing ⟺ each `C^{(r)} = o(Main)` via indicator `f`'s
(finite classes).

### 3.2 Plausibility per S1 — conditional and `(k,M)`-dependent — [S1-CITED]

S1's markdown audit was pending at Phase-28 report time
(`PHASE28_FINAL_REPORT.md:24-25`); its computational output
(`research/phase28/computational/bmresp_bias_output.txt`) is available and
S2 cites (does not recompute) two regimes of the bias `B_r` (Phase 27 S3
§3.2 formula: bias from `gcd(d_p, M) > 1` classes, `a_p mod g`
equidistribution is the whole question):

- **Generic `k`** (`36, 18, 6, 10`): `max_r |B_r|` saturates at `O(1)`
  while `Main_μ` grows — e.g. `k=36, M=3`: `0.243 (ratio .043)` at
  `X=1000` → `0.275 (.027)` at `X=20000` → `0.269 (.024)` at `X=50000`
  (output lines 3–6). Consistent with `B_r = O(1) = o(Main)` under
  `Main → ∞`, fluctuation `O(√Main)`: **plausibly true conditional** on
  `Main → ∞` + bias vanishing, exactly as the integrated docstring says
  (`:25-26`).
- **Special `k`** (`4, 16, 2, 32, …`, powers of two): `a_p mod g` locks to
  one class (weight `1.000/0.000` in the output's `h=3` rows) and
  `B_r/Main_μ → ~0.20` — e.g. `k=4, M=3`: ratio `.198 → .213` over
  `X=1000…50000` with `|B_r|` growing `5.7 → 16.7` (lines 67–70, 75).
  There `C^{(r)} ≍ 0.2·Main ≠ o(Main)`: **BMResp heuristic-false for
  those `(k, M)` pairs.**

S2's addition to S1's picture, for the derivation audit: plausibility is
therefore a property of the *pair* `(k, M)`, not of the schema. The chain
theorems (`:88-105`) are valid for every `k, M`, including bias-locked
pairs where the premise is heuristic-false — the standard
false-premise-chain hazard in this programme (cf. `err = o(main)`).
Recommend the docstring say "for generic `k` and chosen `M` with
`B_r = o(Main)`" rather than implying uniform plausibility in `k`.

## 4. Recommended Lean package

### 4.1 Exact statements — as integrated (endorsed verbatim)

`ProofGen/Erdos479/Phase28BMResp.lean` matches the plan; S2 recommends
keeping these signatures (base-4 shown; base-2 analogues at `:44-47`,
`:56-59`, `:75-85`, `:98-105` checked by standalone compile, §Appendix A):

```lean
def BMRespHypFour (k : ℤ) (M : ℕ) : Prop :=
  ∀ f : ZMod M → ℂ, (∀ r, ‖f r‖ ≤ 1) →
    Asymptotics.IsLittleO Filter.atTop (bmSumFour (fun q => f (q : ZMod M)) k)
      (fun X => ((mainFour k X : ℝ) : ℂ))

theorem BMRespHypFour_of_BMHypFour {k : ℤ} (h : BMHypFour k) (M : ℕ) :
    BMRespHypFour k M

theorem HTADFour_of_BMRespHypFour {k : ℤ} {M : ℕ} (h : BMRespHypFour k M) :
    HTADFour k

theorem solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_BMRespHypFour
    {k : ℤ} (hk_even : Even k) (hk : k ≠ 0) (M : ℕ)
    (habc : AbcConjecture)
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop)
    (hbm : BMRespHypFour k M) :
    (solutionSet k).Infinite
```

Reuse notes: importing `Phase27BM` (line 3) transitively brings
`bmSumFour`, `bmSumFour_one`, `HTADFour` (via Phase 23), and the Phase-23
chain theorem used at `:94-95` — no new double-sum definition is needed or
present. Argument-order cosmetic inconsistency (not a defect): `M` is
explicit-after-`h` in the hierarchy theorem, implicit in the derivation,
and explicit mid-chain in the complete chains. Unifying is optional churn;
changing it now would invalidate the already-checked calls for no
correctness gain.

### 4.2 Optional add-on lemmas (scratch-proved here; drop `_scratch` suffixes)

These turn §2's prose collapses into kernel-checked statements. All proofs
are in Appendix A verbatim (modulo suffixes; `bmSumFour_const` is the
one-line `rw [bmSumFour_const_mul, bmSumFour_one]`):

```lean
theorem bmSumFour_const_mul (c : ℂ) (k : ℤ) (X : ℕ) :
    bmSumFour (fun _ => c) k X = c * bmSumFour (fun _ => 1) k X

theorem HTADFour_iff_BMRespHypFour_one {k : ℤ} :
    HTADFour k ↔ BMRespHypFour k 1

theorem bmSumFour_resp_two_const (k : ℤ) (f : ZMod 2 → ℂ) (X : ℕ) :
    bmSumFour (fun q => f ((q : ZMod 2))) k X = bmSumFour (fun _ => f 1) k X

theorem HTADFour_iff_BMRespHypFour_two {k : ℤ} :
    HTADFour k ↔ BMRespHypFour k 2

theorem BMHypFour_iff_BMRespHypFour_zero {k : ℤ} :
    BMHypFour k ↔ BMRespHypFour k 0
```

### 4.3 Recommended docstring replacement (module doc, `Phase28BMResp.lean:23-27`)

> **Honest labeling:** `BMHyp ⟹ BMRespHyp(M) ⟹ HT-AD` for every `M`
> (proved). At `M = 0`, `BMRespHyp(M) = BMHyp` (arbitrary `β`,
> heuristic-false — Phase 27 S3 §2): do not instantiate. At `M = 1, 2` it
> collapses to HT-AD (`M = 2`: every `q > p > 2` is odd, so `f` is constant
> on the support). For `φ(M) > 1` (`M ≥ 3`) it is schema-strictly stronger
> than HT-AD (every residue class mod `M` simultaneously) and weaker than
> BMHyp. Plausibility is `(k,M)`-dependent: conditional on `Main → ∞` and
> vanishing gcd-bias `B_r` (generic `k`; special `k` can lock `a_p mod g` —
> Phase 28 S1). It remains **open**.

## 5. Pitfalls checklist

- **`∀ f` inside the `Prop` def: fine.** No `Fintype`/`DecidableEq` instance
  over `ZMod M` is needed — the def only applies `f` and casts `ℕ → ZMod M`,
  both available at `M = 0`. Warning for future edits: a reformulation via
  `∑ r : ZMod M` / `Finset.univ` (class sums `C^{(r)}`) *would* need
  `[NeZero M]` (no `Fintype (ZMod 0)`); add the instance hypothesis there,
  not to the current def. Quantifier shape is pointwise-in-`f` (threshold
  may depend on `f`); for fixed `M ≥ 1` this is mathematically equivalent
  to the uniform-over-`f` rate by finite-dimensionality (indicator `f`'s
  isolate each `C^{(r)}`; finitely many `o(·)` sum to `o(·)`), but that
  equivalence is paper-level, not formalized — do not call the def
  "uniform" in docs without the `M ≥ 1` qualifier. At `M = 0` pointwise ≠
  uniform, another reason the `M = 0` case must stay quarantined.
- **`IsLittleO` congruence:** both the integrated annotated-`h1` route and
  the naive `rw`-through-beta route compile (§1.2). Keep the annotated
  route. Recorded traps from scratch drafts: `rw [hcast]` fails under an
  un-beta-reduced redex (use `simp only [hcast]`); `simp` makes no progress
  on `Int.toNat ((q : ZMod 0)) = q` (use `rfl`); unused simp-arg linter on
  `simp [mul_assoc]` in the const-mul lemma (plain `simp`).
- **`open Classical` (`:34`): present, not load-bearing here.** The def and
  proofs use no `Finset.filter`/`erase` of their own (all inside the
  already-compiled `bmSumFour`); keeping it matches tower convention and
  protects future edits. Harmless either way.
- **No `NeZero M` anywhere: correct.** Adding it would exclude the `M = 0`
  iff (§4.2) and buy nothing; misuse at `M = 0` is a documentation problem,
  not a type problem.
- **All-residues vs units:** the def quantifies over all `r : ZMod M`,
  including nonunits. On the support, nonunit classes occur only for
  `q ∣ M` (finite), so this is stronger syntactically but not materially;
  no unit-only reformulation is recommended (extra `IsUnit` friction at
  small primes, cf. Phase 27 S3 §3.1).

## 6. Top risk

**Top risk — instantiating the (valid) chain at a degenerate or
bias-locked modulus and reporting progress.** The chain
`BMRespHypFour k M ⟹ HTADFour k ⟹ Infinite` is true for *every* `M`, but
at `M = 0` its premise is the heuristic-false `BMHyp` (scratch-proved
iff, §2.3), at `M ∈ {1,2}` the premise is HT-AD itself in disguise
(scratch-proved iffs, §2.1–2.2), and at special `(k, M)` the premise fails
heuristically via locked bias (§3.2, S1-cited). The module docstring
currently warns only about `M = 1` and overclaims strictness for `M = 2`.
Until §4.3's replacement text (and ideally §4.2's iff lemmas) land, a
reader can honestly cite `Phase28BMResp.lean:23-24` for a false strength
claim. Runner-up: reporting the derivation itself as analytic progress —
it is a content-free specialization; all analytic content remains in the
open premise.

## Appendix A. Scratch verification (S2, temp files; no `lake build` by S2)

Environment: Windows, repo root, `lake env lean <file>`; files under
`C:\Users\davea\AppData\Local\Temp\opencode\phase28_s2\` (outside repo).
All files: `module` + `public import …` + `@[expose] public section`,
namespace `ProofGen.Erdos479`, `open Classical`.

| File | Contents | Result |
|---|---|---|
| `resp_scratch.lean` (first draft, own copy of the def, import `Phase27BM`) | (a1)–(a3) `rfl` examples; (a4) `congr 1; funext` draft; naive derivation | exit 1: `congr 1` closed the (a4) goal by itself ("No goals" at `funext`) — itself evidence of defeq; the naive derivation and all `rfl` examples already passed; `#print axioms HTADFour_of_BMRespHypFourS`: standard three |
| `resp_scratch2.lean` (import `Phase28BMResp`) | (a1)–(a4) as in §1.1; naive derivation `HTADFour_of_BMRespHypFour_scratch2`; `bmSumFour_const_mul_scratch`, `bmSumFour_const_scratch`; `BMRespHypFour_one_of_HTADFour_scratch`, `HTADFour_iff_BMRespHypFour_one_scratch`; `BMHypFour_of_BMRespHypFour_zero_scratch`, `BMHypFour_iff_BMRespHypFour_zero_scratch`; `#print axioms` ×4 | **exit 0, no warnings** (after two draft fixes: drop unused `mul_assoc` simp arg; `M=0` identity by `rfl` not `simp`). Axioms verbatim ×4: `depends on axioms: [propext, choice, Quot.sound]` |
| `zmod0_probe.lean` | `Int.toNat ((q : ZMod 0)) = q` by `rfl`; cast `ℕ→ℤ→ZMod 0` by `rfl`; `change`+`simp` route; `funext`+`rfl` route | **exit 0** (all four routes) |
| `resp2_scratch.lean` (import `Phase28BMResp`) | `bmSumFour_resp_two_scratch` (support constancy), const-mul/const copies, `BMRespHypFour_two_of_HTADFour_scratch`, `HTADFour_iff_BMRespHypFour_two_scratch`; `#print axioms` ×2 | **exit 0, no warnings** (after one draft fix: cast via `((1 : ℕ) : ZMod 2)` + `simpa`, close by `simp only [hcast]`). Axioms verbatim ×2: `[propext, choice, Quot.sound]` |
| `actual_axioms.lean` (temp, import `Phase28BMResp`) | `#print axioms` on the integrated file's hierarchy, derivation (both tracks), and both chains | **exit 0**; verbatim ×5: `[propext, Classical.choice, Quot.sound]` (full name here — no `open Classical` in this temp file) |
| `ProofGen/Erdos479/Phase28BMResp.lean` itself | standalone `lake env lean` | **exit 0**, no output. Marker scan (`sorry|admit|axiom`): no matches |

Key compiled scratch proofs, verbatim (from `resp_scratch2.lean` /
`resp2_scratch.lean`; `_scratch` suffixes are the scratch names):

```lean
theorem BMRespHypFour_one_of_HTADFour_scratch {k : ℤ} (h : HTADFour k) :
    BMRespHypFour k 1 := by
  intro f hf
  have hβ : (fun q : ℕ => f ((q : ZMod 1))) = (fun _ => f 0) := by
    funext q
    congr 1
    exact Subsingleton.elim _ _
  rw [hβ]
  have hfun : bmSumFour (fun _ => f 0) k
      = fun X => f 0 * (((nuSumFour k X - mainFour k X : ℝ)) : ℂ) :=
    funext fun X => bmSumFour_const_scratch (f 0) k X
  rw [hfun]
  unfold HTADFour at h
  rw [Asymptotics.isLittleO_iff] at h ⊢
  intro ε hε
  filter_upwards [h hε] with X hX
  rw [norm_mul, Complex.norm_real, Complex.norm_real]
  calc ‖f 0‖ * ‖nuSumFour k X - mainFour k X‖
      ≤ 1 * ‖nuSumFour k X - mainFour k X‖ := by
        gcongr
        exact hf 0
    _ = ‖nuSumFour k X - mainFour k X‖ := one_mul _
    _ ≤ ε * ‖mainFour k X‖ := hX

theorem BMHypFour_of_BMRespHypFour_zero_scratch {k : ℤ}
    (h : BMRespHypFour k 0) : BMHypFour k := by
  intro β hβ
  have hf : ∀ r : ZMod 0, ‖β (Int.toNat r)‖ ≤ 1 := fun r => hβ _
  have h1 := h (fun r => β (Int.toNat r)) hf
  have hfun : (fun q : ℕ => β (Int.toNat ((q : ZMod 0)))) = β := by
    funext q
    rfl
  rwa [hfun] at h1

theorem bmSumFour_resp_two_scratch (k : ℤ) (f : ZMod 2 → ℂ) (X : ℕ) :
    bmSumFour (fun q => f ((q : ZMod 2))) k X = bmSumFour (fun _ => f 1) k X := by
  unfold bmSumFour
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpprime, hp2gt, -, -⟩ := (mem_admLeFour_iff.mp hp).2
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨hqmem, hplt, -⟩ := Finset.mem_filter.mp hq
  rw [Nat.mem_primeFactors] at hqmem
  have hq2 : q ≠ 2 := by omega
  have hodd : Odd q := (Nat.Prime.odd_of_ne_two hqmem.1 hq2)
  have hcast : ((q : ZMod 2)) = 1 := by
    have h1 : ((q : ZMod 2)) = ((1 : ℕ) : ZMod 2) :=
      (ZMod.natCast_eq_natCast_iff q 1 2).mpr (Nat.odd_iff.mp hodd)
    simpa using h1
  simp only [hcast]
```

(The `M = 2` converse then reuses the `M = 1` converse shape with `c = f 1`,
`hf 1`, and `hfun` built from the support lemma trans-joined with
`bmSumFour_const_scratch2`; full text in `resp2_scratch.lean`.)

## Appendix B. Sources

- Integrated file under audit: `ProofGen/Erdos479/Phase28BMResp.lean`
  (def `:38-41`, hierarchy `:50-59`, derivations `:62-85`, chains `:88-105`,
  docstring `:23-27`).
- Reused identities: `bmSumFour_one` / `bmSumTwo_one`
  (`Phase27BM.lean:142-167`), derivation shape (`:170-187`), BM chains
  (`:190-207`); `HTADFour` (`Phase23HTAD.lean:306-307`), signed derivation
  (`:314-323`), HT-AD chains (`:405-422`).
- Support facts for `M = 2`: admissibility `2 < p`
  (`Phase15HDBridge.lean:40-41`), `bigPrimeDivsFour` filter `p < q`
  (`:57-58`), prime-factor membership (`:149-159`).
- Prior audits: `PHASE27_BM_REDTEAM.md` §2 (arbitrary-`β` heuristic-false),
  §3.2 bias formula (`:402-454`), §3.3 periodic-class recommendation incl.
  `φ(M)>1` threshold and `M=0`/`M=1` degeneracies (`:456-475`).
- Phase-28 S1 (cited, §3.2): `research/phase28/computational/bmresp_bias_output.txt`
  (generic `k=36` lines 3–6; special `k=4` lines 67–70, 75); status note
  `PHASE28_FINAL_REPORT.md:24-25`; strength wording also at
  `PHASE28_BASELINE_AUDIT.md:28-29`.

*End of audit.*
