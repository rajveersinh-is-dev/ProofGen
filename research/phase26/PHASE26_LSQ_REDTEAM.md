# Phase 26 (S3) — LSQ (Off-Diagonal / Parseval) Plan: Red-Team Audit

**Scope.** Audit of the Phase-26 plan to (1) extract the Parseval identity
`Σ_χ‖T_χ‖² = φ·pairs_p`, (2) define `OffDiagFour` and
`LSQHypFour : OffDiag = o(Main)`, (3) use the identity
`Σ_p|D_p|² = Main + OffDiag − Σmain²`, (4) apply Cauchy–Schwarz
`|ΣD_p| ≤ √(N·Σ|D_p|²)`, and (5) conclude that LSQ is insufficient for HT-AD
(and investigate whether any second-moment hypothesis at natural scale could
suffice). Base 4 throughout; base-2 (`Two`) analogues are parallel
(`Phase16HDBridgeTwo.lean:177,265-292`) but the scratch extraction below is
Four-only.

**Deliverable.** This file only. No repo Lean file was edited and no
`lake build` was run. Scratch checks (allowed) were compiled with
`lake env lean <tempfile>` against the current tree (Appendix A); they verify
formalization patterns/extraction, they are not repo theorems. The lead must
still run `lake build` + `#print axioms` after formalizing (`AGENTS.md` §3–4).

**Labels.** `[CONFIRMED]` = survives with evidence; `[FALSE]` = refuted as
stated (counterexample/disproof given); `[SCOPE]` = true only in a narrower
scope than stated (scope made explicit). Sub-tags: `[SCRATCH]` compiled by S3
in a temp file; `[AUDIT]` read/grep of repo or pinned Mathlib;
`[PROVED-LEAN]` already kernel-checked in repo; `[PAPER]` elementary
derivation written out here, not formalized.

## 0. Executive verdict

| # | Item | Verdict |
|---|---|---|
| 1a | Parseval (all χ): `Σ_χ‖T_χ‖²=φ_p·pairs_p`, `pairs_p=#{q≡q'}` | **[CONFIRMED]** `[SCRATCH]` extracted statement compiled exit 0 (§1.1, App. A). Sign/normalisation exactly as planned; proof already present in bulk inside Phase 21 (`hParsevalC`/`hmain_eq`) |
| 1b | Erase principal: `Σ_{χ≠1}‖T_χ‖²=φ_p·pairs_p−ω_p²`, `T_1=ω_p` | **[CONFIRMED]** `[SCRATCH]` (§1.2). Subtraction correct, no sign ambiguity (real equality extracted from the ℂ-cast form) |
| 1c | Diagonal `pairs_p ≥ ω_p` | **[CONFIRMED]** `[SCRATCH]`, `q↦(q,q)` injection; needs no admissibility (§1.3) |
| 1d | Hidden coprimality `q∤d_p` for `q∈ℬ_p` | **[CONFIRMED, load-bearing]** — from the filter in the definition of `bigPrimeDivsFour` (`Phase15HDBridge.lean:57-58`) + primality from `primeFactors` ⇒ `(q:ZMod d_p)` is a unit (`:162-167`). Parseval fails without it (§1.4). `NeZero d_p` must come from admissibility |
| 1e | Normalisation of `OffDiagFour` | **[SCOPE]** — the planned identity only has a chance under the **ordered-pairs, `φ⁻¹`-normalised** convention `OffDiag_p=(pairs_p−ω_p)/φ_p` (§1.5). Unordered pairs introduce a factor 2; `ℕ`-subtraction or `φ⁻²` normalisation break the algebra |
| 1f | Planned identity `Σ_p\|D_p\|² = Main+OffDiag−Σmain²` for `D_p=ν_p−main_p` | **[FALSE]** (§1.6). The RHS is the **class-averaged** second moment `\bar W`, not the specific-class sum `W=Σ(N_{a_p}−m_p)²`. Counterexamples with identical `(φ,ω,pairs)` but different `D_p²` (exact fractions, App. B). Neither `≤` nor `≥` between `W` and `\bar W` holds universally. **This is fatal gap #1, before Cauchy–Schwarz is even reached.** Tree update (§1.7): `Phase26LSQ.lean`'s *theorems* avoid the identity (correct weaker `≤Σ_pairs` bound) but its module docstring repeats the false `≤Main+OffDiag` claim — **[FALSE] as written there** |
| 2a | Generic CS for `D:s→ℂ`: `‖ΣD‖²≤\|s\|·Σ‖D‖²` | **[CONFIRMED]** `[SCRATCH]` compiled exit 0. Exact Mathlib lemma: **`sq_sum_le_card_mul_sum_sq`** (root namespace, `Mathlib/Algebra/Order/Chebyshev.lean:143`), applied to `‖D·‖`. `Finset.sum_mul_sq_le_sq_mul_sq` exists but is ordered-semiring only and does **not** apply to ℂ directly (§2.1) |
| 2b | `√N` loss: even granting the (false) identity, CS gives only `O(√(N·Main))`, not `o(Main)` | **[CONFIRMED]** as an obstruction; the prompt's intermediate “`Σ\|D\|²≤Main+OffDiag=o(Main)` / `o(√(N·Main))`” is **[FALSE]** as written — `Main+OffDiag` is `Θ(Main)`, not `o(Main)`, and the correct conclusion is `O(·)`, not `o(·)` (§2.2) |
| 2c | Constant countermodel `D_p≡Main/N` (CS equality case) | **[SCOPE]** — abstractly CS-sharp over ℂ, but **not lattice-realizable at natural scale**: `D_p≡−m_p (mod 1)`, so constant `δ=Main/N<1/2` forces `ν_p≥1` and `m_p≥1−δ` for all `p`, contradicting average `m_p=δ`. Realizable only at `δ=1/2` (non-natural `m_p≡1/2`). Pairs parity is *not* the obstruction (§2.3) |
| 2d | Variant countermodels with `OffDiag=0`, `ΣD_p=±Main` | **[CONFIRMED]** `[PAPER]` per-prime realizable (class-count level): `ν_p≡0` gives `ΣD=−Main`, `W=Σm_p²`; `ν_p∈{0,1}` with hits `≈2Main` gives `ΣD=+Main`, `W≈2Main`. Both have all class counts `≤1` (`pairs=ω`, parity OK), `φ` a totient value, `m_p→0` allowed. Literal `D_p∈{0,δ}` is **[SCOPE]** (needs `ν_p=m_p∈ℤ`; the `{0,1}`-at-`m≡1` version works but is non-natural) (§2.4) |
| 2e | Triple `(OffDiag,W,ΣD)=(0,Main,Main)` | **[SCOPE]** — asymptotically realizable by mixing `m≡1/2` constant blocks with small-`m` blocks (unrestricted per-prime regime); **obstructed** in the natural uniform regime `max m_p≤ε`: there `W≥(1−2ε)Σν_p`, so `ΣD=Main` forces `W≥2(1−2ε)Main` `[PAPER]` (§2.5). Not needed: (2d) already refutes LSQ⇒HT-AD |
| 3 | *Any* second-moment hypothesis at natural scale implying HT-AD? | **[FALSE] — none** (§3). Pure upper/lower/two-sided bounds on `W`, `\bar W`, `V_p`-sums, grouped `(e,χ)` L², or weighted `Σ\|D\|²/w_p` at natural scale are all compatible with total signed failure (countermodels (2d)). The **only** sufficient pure-`W` scale is MV-L2 `W=o(Main²/N)`, which is heuristically false (Poisson `W~Main≫Main²/N`) and deterministically false under eventual `m_p≤1/2` (`W≥Σm_p²≥Main²/N`). The prompt's diagonal derivation `W≥Main−Σmain²` is **[FALSE] for `W`** (true for `\bar W`) — conclusion survives by other arguments |
| 4 | Honest labelling | Lead must **not** claim an LSQ derivation of HT-AD (§4). Two independent fatal gaps: (i) identity conflates `W` with `\bar W`; (ii) CS `√N` loss. Even fixing (i) by redefining `D` breaks the link to `AvgCharSum`. Recommended theorem names/statements in §4.2 |

**Bottom line.** The plan's *conclusion* (“LSQ insufficient for HT-AD”) is
correct, but its *derivation* is wrong at step (3): LSQ controls the
class-averaged second moment `\bar W` exactly, and the specific-class sum
`W=Σ|D_p|²` not at all (at the same scale). Independently, CS loses `√N`
and cannot close the gap at natural scale. LSQ itself is heuristically
*plausible* (random-model `OffDiag≈Σm_p²=o(Main)` if `avg m_p→0`) — this is
insufficiency of a plausible hypothesis, not falsity. HT-AD remains open.

### Notation (base 4)

Fix admissible `p` (`p∈admissibleFourPrimes k`). Write

- `d_p=ordFour p`, `φ_p=Nat.totient d_p`, `ℬ_p=bigPrimeDivsFour k p`,
  `ω_p=omegaFour k p=#ℬ_p`, `m_p=mainTermFour k p=ω_p/φ_p`;
- `T_p(χ)=charSumFour k p χ=Σ_{q∈ℬ_p}χ(q)`;
- class counts `N_{p,b}=#{q∈ℬ_p:(q:ZMod d_p)=b}` for `b∈(ZMod d_p)^×`
  (`φ_p` unit classes), `Σ_b N_{p,b}=ω_p`;
- hit class `a_p=((discLogFour k p:ℕ):ZMod d_p)` (a unit, coprime by
  `discLogFour_coprime`, `Phase15HDBridge.lean:143-147`),
  `ν_p=nuFour k p=N_{p,a_p}`, and per-prime deviation (Phase 24)
  `D_p=((ν_p−m_p:ℝ):ℂ)=φ_p⁻¹Σ_{χ≠1}χ(a_p⁻¹)T_p(χ)`
  (`nuFour_sub_mainTermFour_eq`, `Phase24AvgChar.lean:35-39`);
- `Main(X)=mainFour k X=Σ_p m_p`, `P(X)=(admLeFour k X).card` (the prompt's
  `N`; `P` used here to avoid clash with class counts `N_{p,b}`),
  `S(X)=Σ_p D_p=AvgCharSumFour k X` (`:282-286,304-314`), HT-AD is
  `S=o(Main)` in either form (`HTADFour_iff_AvgCharHypFour`, `:330-342`);
- three distinct second moments per prime (cf. Phase 22 §6.1,
  `PHASE22_SIGNED_THEORY.md:577-594`):
  ```
  W_p  := D_p² = (N_{p,a_p} − m_p)²                       (specific class)
  V_p  := Σ_b (N_{p,b} − m_p)² = pairs_p − ω_p²/φ_p       (all classes)
  \bar W_p := V_p/φ_p = pairs_p/φ_p − m_p²
            = φ_p⁻² Σ_{χ≠1}|T_p(χ)|²                     (class average)
  W(X):=Σ_{p≤X}W_p,   \bar W(X):=Σ_p\bar W_p,   V(X):=Σ_p V_p.
  ```
  Always `W_p≤V_p` (one term of the sum, `a_p` a unit class) `[PAPER]`,
  hence `W≤V` (Phase 22 §6.1). No universal comparison between `W_p` and
  `\bar W_p` (§1.6).

## 1. Parseval identity: statement, sign, coprimality — mostly [CONFIRMED]

### 1.1 All characters: `Σ_χ‖T_χ‖²=φ·pairs` — [CONFIRMED] `[SCRATCH]`

The repo already proves this in bulk, inside
`sqrt_mainTermFour_sub_sq_le_errFour` (`Phase21ErrorBridge.lean:167-344`):
`hParsevalC` (`:217-265`) is the ℂ-cast identity
`((Σ_χ‖T_χ‖²:ℝ):ℂ)=(φ:ℂ)·(pairsCard:ℂ)` with
`pairsCard=#((ℬ_p×ˢℬ_p).filter (fun qq => (qq.1:ZMod d_p)=(qq.2:ZMod d_p)))`,
and `hmain_eq` (`:282-297`) extracts the real equality by `exact_mod_cast`.
S3 extracted it as a standalone theorem (scratch suffix `S3`, App. A):

```lean
noncomputable def pairsFourS3 (k : ℤ) (p : ℕ) : ℕ :=
  (((bigPrimeDivsFour k p ×ˢ bigPrimeDivsFour k p).filter (fun qq =>
    (qq.1 : ZMod (ordFour p)) = (qq.2 : ZMod (ordFour p))))).card

theorem parsevalFourS3_all {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k) :
    (∑ χ : DirichletCharacter ℂ (ordFour p), ‖charSumFour k p χ‖ ^ 2) =
      (Nat.totient (ordFour p) : ℝ) * (pairsFourS3 k p : ℝ)
```

compiled exit 0 (proof = `hconj` `:178-194` + `hpair` `:196-214` +
`hParsevalC` calc `:240-265` + cast extraction `:287-297`, copied
shape-faithfully). **Sign check:** all terms are norms² on the left and
`φ,pairs≥0` on the right; the ℂ identity has no subtraction anywhere.
Recommendation: copy the Phase 21 filter predicate **verbatim**
(cast equality `(qq.1:ZMod d_p)=(qq.2:ZMod d_p)`), not a home-grown
`Nat.ModEq` version — they are equal by `ZMod.natCast_eq_natCast_iff`, but
verbatim reuse makes the extracted proof drop-in.

### 1.2 Minus principal character: `φ·pairs−ω²` — [CONFIRMED] `[SCRATCH]`

`Finset.add_sum_erase` split at `χ=1` plus
`‖T_p(1)‖²=(ω_p:ℝ)²` from `charSumFour_one`
(`Phase15HDBridge.lean:170-176`, itself needs every `q` a unit for
`MulChar.one_apply`) gives, compiled:

```lean
theorem parsevalFourS3_erase (hp : p ∈ admissibleFourPrimes k) :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
        ‖charSumFour k p χ‖ ^ 2) =
      (Nat.totient (ordFour p) : ℝ) * (pairsFourS3 k p : ℝ) - (omegaFour k p : ℝ) ^ 2
```

(Phase 21's `hS2`, `:278-323`, is the `≥` version with `pairs` replaced by
its diagonal lower bound `ω`.) No sign trap: `T_1=(ω:ℂ)`, `‖(ω:ℂ)‖²=ω²`
in ℝ. Note the subtraction is in ℝ after cast extraction; formalizing the
split directly in ℂ and casting at the end is the Phase 21 pattern and
avoids `Nat` subtraction issues (§1.5).

### 1.3 Diagonal `pairs≥ω` — [CONFIRMED] `[SCRATCH]`

`q↦(q,q)` injection into the filtered product (`hdiag`, Phase 21
`:267-276`); scratch version needs **no** admissibility hypothesis at all
(compiled). This is the only place `pairs≥ω` is needed; the Parseval
*equalities* of §1.1–1.2 do not use it.

### 1.4 Hidden coprimality — [CONFIRMED, load-bearing]

`bigPrimeDivsFour k p = (4^p−k).natAbs.primeFactors |>.filter (p<q ∧ ¬q∣d_p)`
(`Phase15HDBridge.lean:57-58`). Hence `q∈ℬ_p` gives (i) `q` prime from
`Nat.mem_primeFactors`, (ii) `¬q∣d_p` from the filter, so
`Nat.Coprime q d_p` and `(q:ZMod d_p)` is a unit
(`isUnit_cast_of_mem_bigPrimeDivsFour`, `:162-167`, via
`Nat.Prime.coprime_iff_not_dvd` + `ZMod.isUnit_iff_coprime`). This is used
at three places in the Parseval proof: the orthogonality application
`DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu' _` needs the *second*
entry (`q'`) a unit (`hpair`); `hconj` (`conj χ(a)=χ(a⁻¹)`) needs the
summation variable (`q'`) a unit; `charSumFour_one` needs *every* `q` a
unit. Without the filter, non-unit `q` contribute `0` to every `T_χ`
(including `χ=1`) but would still be counted in `pairs` — the identity
breaks. Two footnotes for the formalizer:

- `a_p` coprimality is **not** needed for Parseval itself (only units `q,q'`
  enter); it is needed for the `D_p` identity (Phase 24). Do not import
  `discLogFour` hypotheses into the Parseval extraction.
- `[NeZero d_p]` (required by `sum_char_inv_mul_char_eq`, signature in
  App. A) must be supplied from `ordFour_pos_of_mem_admFour`
  (`Phase15HDBridge.lean:130-141`) as in Phase 21 (`have : NeZero _`).
  For arbitrary `p` one can have `d_p=0` (e.g. `p=2`, `4≡0`), where the
  statement's instances fail to synthesize. Keep `hp` admissible (or an
  explicit `0<d_p`) in the extracted theorem — exactly as Phase 21 does.

### 1.5 `OffDiagFour` normalisation — [SCOPE] (pin this before anything else)

The prompt's identity `Main+OffDiag−Σmain²` can only refer to `\bar W`,
and only under one convention. With **ordered** pairs
(`pairs_p` counts `(q,q')` and `(q',q)` separately, diagonal included),
`pairs_p−ω_p=Σ_b N_{p,b}(N_{p,b}−1)` (ordered off-diagonal collisions), and

```
\bar W_p = pairs_p/φ_p − m_p² = m_p + (pairs_p−ω_p)/φ_p − m_p².
```

Hence, summed, `\bar W = Main + OffDiag^A − Σm_p²` **iff**
`OffDiag^A(X):=Σ_p (pairs_p−ω_p)/φ_p` (real subtraction, `φ⁻¹` per prime).
Traps:

| Convention | Identity for `\bar W`? | Heuristic size of `o(Main)` version |
|---|---|---|
| (A) ordered, `(pairs−ω)/φ` | ✓ `Main+Off−Σm²` `[SCRATCH]` per prime (§1.6) | `≈Σm_p²` under random classes — plausible `o(Main)` |
| unordered `q<q'` count | ✗ off by factor 2 (`pairs−ω=2·#unordered`) | same up to factor 2 |
| (B) unnormalised `Σ(pairs−ω)` | ✗ (belongs in `V`, with `Σω_p`: `V=Σω+Off^B−Σφm²`) | `≈Σω_p²/φ_p≫Main` — heuristic-false |
| (C) `(pairs−ω)/φ²` | ✗ (missing per-prime `φ_p`) | weaker, useless here |

Recommend (A) with **real** subtraction
`((pairs:ℝ)−(ω:ℝ))/φ`; the `ℕ`-subtraction version is equal by §1.3 but
forces a cast-sub rewrite (`Nat.cast_sub hdiag`) into every use. Also note
`OffDiag^A≥0` termwise by §1.3.

### 1.6 The planned identity for `W` is FALSE — fatal gap #1

**Claim audited:** `Σ_p|D_p|² = Main+OffDiag−Σmain²` with
`D_p=ν_p−m_p`. **Refuted.** The RHS depends only on `(φ_p,ω_p,pairs_p)`
(per prime), while `|D_p|²=(N_{p,a_p}−m_p)²` depends on the *named-class*
count. Same `(φ,ω,pairs)`, different `|D|²` (App. B, exact fractions):

| Config | `φ,ω,pairs` | `m` | hit count `ν` | `\|D\|²` | RHS `=m+(pairs−ω)/φ−m²` |
|---|---|---|---|---|---|
| `N=(3,0,0)`, hit class 0 | `3,3,9` | 1 | 3 | **4** | 2 |
| `N=(3,0,0)`, hit class 1 | `3,3,9` | 1 | 0 | **1** | 2 |
| `ω=1`, miss, `φ=8` | `8,1,1` | 1/8 | 0 | **1/64** | 7/64 |
| `ω=1`, hit, `φ=8` | `8,1,1` | 1/8 | 1 | **49/64** | 7/64 |
| `N=(1,1,1,1)`, balanced | `4,4,4` | 1 | 1 | 0 | 0 (accidental equality) |

So `W` vs `\bar W`: **neither** `W≤\bar W·(summed)` **nor** `W≥…` holds
universally (config 1: `4>2`; config 3: `1/64<7/64`). Summing repeats of a
single config preserves the strict inequality, so this also refutes
`Σ|D_p|²≤Main+OffDiag` as a general bound (config 1 repeated:
LHS `4` vs `Main+Off=3` per prime). The **correct** identity, `[SCRATCH]`
compiled per prime, is for `\bar W`:

```lean
theorem barWFourS3_eq (hp : p ∈ admissibleFourPrimes k) :
    ((Nat.totient (ordFour p) : ℝ)⁻¹) ^ 2 *
        (∑ χ ∈ ..., ‖charSumFour k p χ‖ ^ 2) =
      mainTermFour k p + ((pairsFourS3 k p : ℝ) - (omegaFour k p : ℝ)) /
          (Nat.totient (ordFour p) : ℝ) - (mainTermFour k p) ^ 2
```

(`field_simp; ring` after `parsevalFourS3_erase`; `φ≠0` from admissibility.)
Summed over `p≤X`: `\bar W(X)=Main(X)+OffDiag^A(X)−Σ_p m_p²` `[PAPER]`
(`Finset.sum_add_distrib`/`sum_sub_distrib`). True comparisons available:
`W_p≤V_p=φ_p\bar W_p` (Phase 22 §6.1) — off by a factor `φ_p`, useless at
Main scale (in the `ω=1` configs `V_p≈1` per prime vs `Main` contributions
`1/8`). **Consequence:** LSQ (`OffDiag^A=o(Main)`) yields exactly
`\bar W≤Main+OffDiag=(1+o(1))Main` and `\bar W≥Main−Σm_p²` `[PAPER]`
(dropping/keeping `Σm²≥0`, using §1.3 for the lower bound). It yields
*nothing* about `W` beyond `W≤V`. Any formalization attempt at the planned
identity will get stuck precisely at “specific class = class average” —
the Phase 22 warning (`PHASE22_SIGNED_THEORY.md:634-639`: “`V_p` measures
spread over `a`… (Hsgn) needs the *named* class `a_p`”). Do not “fix” this
by redefining `D_p²:=\bar W_p`: then `ΣD_p` in the CS step is no longer
`AvgCharSum` and the link to HT-AD (Phase 24 cast identity) is severed —
that is a scope error, §4.1.

### 1.7 Tree concordance: `Phase26LSQ.lean` as read at audit end — docstring [FALSE], theorems (statement-level) weaker-but-correct `[AUDIT]`

During this audit `ProofGen/Erdos479/Phase26LSQ.lean` appeared in the tree
(untracked as read; S3 read it, did not compile or edit it — the lead must
still `lake build` it). Concordance with §§1–2:

- **Definitions match the recommended normalisation (A):**
  `pairsCardFour` (`:242-245`, Phase 21 filter verbatim),
  `OffDiagFour` (`:252-256`, real subtraction, `/φ_p` inside `Σ_p`),
  `LSQHypFour` (`:264-266`). **[CONFIRMED]**
- **Parseval/erase statements match §1.1–1.2:** `parseval_sum_norm_sq_four`
  (`:38-42`, ℂ-cast form) and `sum_norm_sq_erase_four` (`:272-277`, real
  `φ·pairs−ω²`). **[CONFIRMED]** (statement level). Generic CS
  `norm_sum_sq_le_card_mul_sum_norm_sq` (`:333-355`, re/im proof via
  `sq_sum_le_card_mul_sum_sq`) matches the scratch-compiled statement of
  §2.1. **[CONFIRMED]** (statement level).
- **`defectSqFour` (`:358-359`) is honestly `W`** (`Σ‖ν−main‖²` over ℂ
  cast), and `defectSqFour_le : defectSqFour ≤ PairsSumFour`
  (`:536-549`, `PairsSumFour=Σ_p pairs_p` **unnormalised**) has the correct
  weaker form. Via CS over `χ≠1` the sharp per-prime bound is
  `W_p≤(φ_p−1)\bar W_p=((φ_p−1)/φ_p)·pairs_p−…≤pairs_p`
  (the calc at `:427-449` proves the last, loose, step correctly as read).
  **[CONFIRMED]** (statement level).
- **Module docstring overclaims — [FALSE]:** `:20-22` asserts
  `Σ|ν−main|²≤Main+OffDiag` and `‖AvgCharSum‖²≤N_X·(Main+OffDiag)`, and
  `defectSqFour_term_le`'s docstring (`:365-366`) asserts
  `‖ν−main‖²≤pairs_p/φ_p=main_p+offdiag_p`. Both are the §1.6 conflation
  in inequality form and are **refuted by config A** (`φ=3,N=(3,0,0)`, hit
  class 0: LHS `4`, `pairs/φ=3`, `Main+Off` per prime `3`); CS over `χ`
  gives the factor `(φ_p−1)` in front of `\bar W_p`, i.e.
  `W_p≤(φ_p−1)\bar W_p`, **not** `W_p≤\bar W_p+m_p²`. The docstring is
  also inconsistent with the file's own theorems
  (`defectSqFour_le`/`norm_AvgCharSumFour_sq_le` at `:545-562` correctly
  use `PairsSumFour=Σpairs_p≍Σω_p`, a `φ_p`-factor weaker than
  `Main+OffDiag`). Fix: rewrite `:20-22` and `:365-366` to the
  `PairsSum`/`(φ−1)\bar W_p` forms. **[FALSE as written]**
- **Barrier docstring (`:24-26`)**: “`Σ|D_p|²` has diagonal lower bound
  `~Main`” is **[FALSE]** deterministically for `W` (true for `\bar W`
  by §1.3, §3 item 1; Poisson-heuristic for `W`), and “`N_X≫Main`” is
  heuristic, unstated as such. Correct barrier statement: CS over `p`
  applied to the *proved* bound `W≤PairsSumFour=Σ_p pairs_p` gives
  `‖AvgCharSum‖²≤P·Σω`-scale (`:560-562`), losing far more than `√N`
  relative to `Main`; and even the (unproved, false) stronger
  `W≤Main+OffDiag` would lose `√(P/Main)` (§2.2).
- No `classAvgSqDevFour`/summed-`\bar W` identity theorem is present in
  the file as read; §4.2's recommended names apply where the file has no
  counterpart (`pairsCardFour` for `pairsFour`, `defectSqFour` for the
  specific-class sum). Adopting the file's names is fine provided the
  docstring fixes above are made.

## 2. Cauchy–Schwarz obstruction — [CONFIRMED], with countermodel audit

### 2.1 Exact Mathlib lemma (compiled) — [CONFIRMED] `[SCRATCH]`

For real `f`, pinned Mathlib has the `f=g=1` case directly
(`Mathlib/Algebra/Order/Chebyshev.lean:143-145`, proof via
`monovaryOn_self.sum_mul_sum_le_card_mul_sum`):

```lean
theorem sq_sum_le_card_mul_sum_sq :  -- root namespace, NOT Finset.*
    (∑ i ∈ s, f i) ^ 2 ≤ #s * ∑ i ∈ s, f i ^ 2
-- signature (#check): ∀ {ι α} [Semiring α] [LinearOrder α] [IsStrictOrderedRing α]
--   [ExistsAddOfLE α] {s : Finset ι} {f : ι → α}, (∑ i ∈ s, f i)^2 ≤ ↑(#s) * ∑ i ∈ s, f i^2
```

The general Cauchy–Schwarz `Finset.sum_mul_sq_le_sq_mul_sq`
(`Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean:171-175`:
`(Σ f·g)²≤(Σf²)(Σg²)`) requires `[CommSemiring R][LinearOrder R]…`, so it
is for **ordered** rings (ℝ, ℕ, …) and does not apply to `D:ι→ℂ`
directly. For ℂ, route through norms: `‖ΣD‖≤Σ‖D‖` (`norm_sum_le`), then
`sq_sum_le_card_mul_sum_sq` with `f:=‖D·‖`, then `pow_le_pow_left₀`.
S3's generic wrapper compiled exit 0, standard axioms only (App. A):

```lean
theorem normSq_sum_le_card_mul_sum_normSq (s : Finset ι) (D : ι → ℂ) :
    ‖∑ i ∈ s, D i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖D i‖ ^ 2
theorem norm_sum_le_sqrt_card_mul_sum_normSq (s : Finset ι) (D : ι → ℂ) :
    ‖∑ i ∈ s, D i‖ ≤ Real.sqrt ((s.card : ℝ) * ∑ i ∈ s, ‖D i‖ ^ 2)
```

Pitfall hit and fixed: `Real.le_sqrt` takes **two** nonnegativity
arguments (`0≤x→0≤y→(x≤√y↔x²≤y)`); `rw [Real.le_sqrt (norm_nonneg _)]`
leaves the `0≤y` side goal unsolved — supply `(by positivity)`. Prefer
formalizing the squared form (no sqrt) downstream. For the actual
(real-cast) deviations the wrapper is overkill: `sq_sum_le_card_mul_sum_sq`
with `e_p=ν_p−m_p` applies verbatim (Phase 25 S3 hit the same name
collision when redeclaring it, `PHASE25_MV_REDTEAM.md:313-316,495`).

### 2.2 The `√N` loss is real — [CONFIRMED]; prompt's `o(·)` chain [FALSE] as written

Grant (counterfactually, §1.6) `W≤Main+OffDiag` and LSQ `OffDiag=o(Main)`.
Then `OffDiag=O(Main)`, so `W=O(Main)` and CS gives
`|ΣD_p|≤√(P·W)=O(√(P·Main))`. To conclude `ΣD=o(Main)` one would need
`√(P·Main)=o(Main)`, i.e. (for `Main>0`) `P=o(Main)`: the prime count must
be *little-o of the main term*. Heuristically the opposite holds
(`P≍c_kX/log X`, `Main≍(loglog X)^{O(1)}`; truncated `X=10⁵`: `P=3819`,
`Main≈4.35` at `k=36`, Phase 22 §6.4). Corrections to the prompt phrasing,
so they do not enter Lean statements:

- “`Σ|D|²≤Main+OffDiag=o(Main)`” is **false**: `Main+OffDiag` with
  `OffDiag=o(Main)` is `Main(1+o(1))`, which is `o(Main)` only if
  `Main=0` eventually. Counterexample: `OffDiag≡0`, `Main≡1` satisfies
  LSQ but `Main+OffDiag≡1≠o(1)`.
- Consequently CS yields `O(√(P·Main))`, not `o(√(P·Main))`: with
  `W≤(1+o(1))Main` the bound is `(1+o(1))√(P·Main)`.
- The loss is `√(P/Main)` relative to target: `√(P·Main)/Main=√(P/Main)→∞`
  heuristically. CS is an equality for constant vectors, so no sharper
  generic inequality of the same shape exists (§2.3–2.4 for what lattice
  constraints change).

### 2.3 Constant countermodel `D_p≡Main/P`: CS-sharp but lattice-obstructed — [SCOPE]

Over unrestricted `D:s→ℂ`, constant `D≡δ` attains CS equality
(`|ΣD|²=P²|δ|²=P·Σ|D|²`), and `δ=Main/P` gives `Σ|D|²=Main²/P` (MV-L2
scale) with `ΣD=Main` — total failure of HT-AD. **But** actual deviations
satisfy the lattice constraint `D_p∈ℤ−m_p` (since `ν_p∈ℕ`):
`D_p≡−m_p (mod 1)`. If `D_p≡δ` for all `p` and `δ=avg_p m_p=Main/P<1/2`,
then `ν_p=m_p+δ` is a nonnegative integer `<1` (as `m_p` averages `δ`…
more precisely: `ν_p≥0` integer, `ν_p=m_p+δ>δ>0` forces `ν_p≥1`, hence
`m_p=ν_p−δ≥1−δ` for *every* `p`, so `avg m_p≥1−δ`, i.e. `δ≥1/2` —
contradiction). **[PAPER]** So the constant model is realizable only when
`δ≥1/2` with `2δ∈ℤ` in the identical-`m` case; the clean instance is
`δ=m_p=1/2`: `φ=2ω`, `ν_p=1` for all `p`, class counts all `≤1`
(`pairs=ω`, `OffDiag=0`), `D_p≡1/2`, `ΣD=Main`, `W=Main/2` (App. B).
**Pairs parity is not the obstruction:** `pairs_p−ω_p=Σ_bN_b(N_b−1)` is
always even, and `OffDiag^A=0` iff every `N_b≤1` — satisfied by all models
here. The obstruction is integrality of `ν_p` itself. Note `m_p≡1/2` is
outside the natural regime (`m_p≪1` typically; `φ_p→∞` along admissible
`p` since `{p:φ(d_p)≤Φ}` is finite — Phase 22 red team C3), hence [SCOPE]
rather than a usable countermodel. Literal `D_p∈{0,δ}` on a subset:
`D_p=0` iff `ν_p=m_p∈ℤ`; at `m≡1` (`ω=φ`), `ν∈{1,2}` gives
`D∈{0,1}`, realizable with counts `(2,0,1,…,1)` (`pairs=φ+2`,
`OffDiag` contribution `2/φ` per `ν=2` prime — `o(Main)` if `φ→∞`), so
the literal variant works abstractly but again at non-natural `m≡1`.

### 2.4 Robust countermodels (natural regime, `OffDiag=0` exactly) — [CONFIRMED] `[PAPER]`

The `√N` loss does not need CS equality. Take per-prime data with
`ω_p=1` (so `pairs_p=1=ω_p`, `OffDiag^A≡0`, hence LSQ holds with room to
spare), `φ_p=F` (a totient value; powers of 2 suffice), `m_p=1/F`:

- **(ν≡0)** `ν_p=0` for all `p` (the unique `q` misses the hit class):
  `D_p=−1/F`, `ΣD=−Main`, `W=Σm_p²=Main²/P` (identical-`m` blocks),
  `\bar W=Main−Σm²`. Total (negative) failure of HT-AD at *sub-natural*
  second moment. This is the Phase 22 countermodel
  (`PHASE22_SIGNED_THEORY.md:625-633`) with the extra `OffDiag=0` check.
- **(ν∈{0,1} hits)** fraction `t` of primes with `ν_p=1` (`D_p=1−1/F`),
  rest `ν_p=0`: `ΣD=P(t−1/F)`. At `t=2/F` (e.g. block `P=F²`, hits `h=2F`):
  `ΣD=Main`, `W=P[t(1−1/F)²+(1−t)/F²]=2F−3≈2Main`, `\bar W=Main−Σm²`,
  `OffDiag=0`. (`F=8,P=64,h=16`: `Main=8, ΣD=8, W=13, \bar W=7` — App. B.)

Both satisfy every per-prime constraint the LSQ argument uses
(`φ,ω,N_{p,b}∈{0,1},ν,m,pairs,OffDiag` all explicit; `φ` a totient;
hit class a unit class). Concatenating blocks with `F→∞` gives abstract
sequences (nested finite stages, `Main→∞`) with `OffDiag≡0` (LSQ) and
`ΣD/Main≡±1` at block boundaries, so `ΣD≠o(Main)`. **Scope:** this is a
countermodel at the level of per-prime class-count data — exactly the
level at which the Parseval/LSQ/CS steps operate. It is **not** an actual
`k` with HT-AD false (no global arithmetic coupling between distinct
`p`'s divisor sets is modelled, and HT-AD is heuristically true for
actual data). Its force: *no* derivation of HT-AD from LSQ + per-prime
Parseval/count constraints + CS can exist; any successful proof must use
further input correlating `a_p` with `ℬ_p` across `p` — i.e. HT-AD-strength
input itself.

### 2.5 Triple realizability `(OffDiag,W,ΣD)=(0,Main,Main)` — [SCOPE]

- **Unrestricted regime** (`m_p` may stay `≡1/2` on a positive proportion
  of primes): mix `m≡1/2` constant blocks (`W/Main=1/2`, `ΣD/Main=1`) with
  small-`m` `ν∈{0,1}` blocks (`W/Main→2`, `ΣD/Main=1`) in Main-proportions
  `2:1`; the mixture has `W/Main→1`, `ΣD/Main=1`, `OffDiag=0` `[PAPER]`.
  Parity/integrality impose no further obstruction (all counts `≤1`).
- **Natural uniform regime** (`m_p≤ε` for all large `p`): the exact triple
  is obstructed. For integer `ν≥0`, `ν²≥ν`, so if `m_p≤ε` throughout,
  `W=Σ(ν_p²−2ν_pm_p+m_p²)≥(1−2ε)Σν_p` `[PAPER]`. If `ΣD=Main` then
  `Σν_p=2Main`, forcing `W≥2(1−2ε)Main`. Ratio `2` is approached by the
  `ν∈{0,1}` model, so `W≈2Main` (not `Main−Σm²`) is the natural-scale
  value compatible with `ΣD=+Main` there. (Eventual `m_p≤ε` is itself
  heuristic for actual data — `m_p→0` along admissible `p` is not a proved
  theorem in the repo; the statement is conditional as labelled.)

None of this is needed for the verdict: (ν≡0) and (ν∈{0,1}) in §2.4
already violate HT-AD under LSQ with `OffDiag=0`.

## 3. Any second-moment hypothesis at natural scale implying HT-AD? — No

Verdict list. “Natural scale” = the Poisson/Parseval scale:
`W,\bar W≍Main` (expected `W=Σm_p(1−1/φ_p)≈Main` under
`Binomial(ω_p,1/φ_p)`/`Poisson(m_p)` for the specific class; `\bar W`
deterministically `=Main+OffDiag−Σm²`), `V≍Σω_p`.

1. **MV-L2 (specific): `W=o(Main²/P)`.** Implication to HT-AD via CS
   (§2.1, squared form `(S)²≤P·W`): **[CONFIRMED]** (Phase 25 S3 §3.4,
   scratch-verified there). Hypothesis heuristically **false**:
   Poisson `W~Main`, threshold `Main²/P=Main·avg(m_p)≪Main`, ratio
   `P/Main→∞` (877× already at truncated `k=36,X=10⁵`, Phase 25 S3
   App. A). **Diagonal obstruction, corrected:** the prompt's
   `Σ|D_p|²≥Main−Σmain²` is **[FALSE]** for `W` (config `ω=1`, miss at
   every `p`: LHS `=Σm²`, RHS `=Main−Σm²≫LHS` for `m<1/2`; §1.6 table).
   It is **[CONFIRMED] for `\bar W`** (`\bar W_p=pairs/φ−m²≥m−m²` by
   `pairs≥ω`, summed). A *deterministic* obstruction for `W` exists under
   the side condition `m_p≤1/2` eventually: nearest-integer lattice gives
   `W_p≥m_p²` (ν=0 minimises), so `W≥Σm²≥Main²/P` by QM–AM (same CS
   lemma), i.e. `W=o(Main²/P)` is impossible **[SCOPE: conditional on
   eventual `main_p≤1/2`, itself heuristic/unproved for actual data;
   without it, `m≡1` balanced data has `W=0`]**. Either way: do not
   formalize MV-L2 as a route (Phase 25 recommendation stands).
2. **Bounded MV-L2: `W≤c²Main²/P`, `0<c<1`.** Implies only
   `|ΣD|≤c·Main` (signed lower bound `νSum≥(1−c)Main`), not HT-AD's
   `o(Main)`: **[CONFIRMED]** implication, same heuristic falsity as (1).
   At `c=1` it implies `ΣD≥−Main`, which is `νSum≥0` — tautological.
3. **Natural-scale bounds on `W` (upper `O(Main)`, two-sided `Θ(Main)`).**
   **[FALSE that they imply HT-AD]:** (ν≡0) has `W=Σm²=o(Main)` if
   `max m_p→0` yet `ΣD=−Main`; (ν∈{0,1}, hits `2Main`) has `W≈2Main`
   (`Θ(Main)`) yet `ΣD=+Main`. Both have `OffDiag=0`. So even
   `W=o(Main)` (strictly stronger than natural scale) does not imply
   HT-AD. **[CONFIRMED insufficiency]**
4. **Natural-scale bounds on `\bar W` / LSQ itself.** `\bar W=O(Main)`,
   `\bar W=(1+o(1))Main`, `OffDiag=o(Main)`: all satisfied by both
   countermodels (`\bar W=Main−Σm²`, `OffDiag=0` there) with `ΣD=±Main`.
   LSQ controls `\bar W` exactly (§1.6) and nothing signed.
   **[CONFIRMED insufficiency]** (LSQ heuristically plausible for actual
   data — `OffDiag^A≈Σm²` randomly — but plausible ≠ sufficient.)
5. **Pure-`W` threshold sharpness.** Identical-`m` blocks with `ν≡0`
   have `W=Main²/P` **exactly** and `ΣD=−Main`. Hence any stagewise
   hypothesis `W≤S(X)` with `S(X)≥Main²/P` is compatible with total
   failure; only `o(Main²/P)` can force `ΣD=o(Main)` via CS, and that
   scale is (1). **[CONFIRMED]** (stagewise/abstract-sequence scope as in
   §2.4).
6. **Weighted second moments `Σ|D_p|²/w_p=o(Main²/Σw_p)`.** CS with
   weights `w_p>0` suffices at that scale, but Poisson expectation is
   `Σm_p/w_p`, and `(Σw_p)(Σm_p/w_p)≥(Σ√m_p)²` (CS, equality at
   `w∝√m`). Computed `Σ√main/Main≈11–14` and growing at truncation
   (`PHASE21_EQUIDISTRIBUTION_AUDIT.md:47-48,217-233`), so even optimal
   weights require a bound below Poisson expectation by a growing
   factor. **[FALSE as a natural-scale route; heuristic]**
7. **Per-χ L² / grouped-by-modulus L²** (`Σ_pφ_p⁻²Σ_{χ≠1}|T_p(χ)|²=\bar W`
   over prime pairs, or `Σ_eφ(e)⁻¹Σ_{χ≠1}|V_{e,χ}|²` grouped by `e=d_p`).
   Sufficient only in the sub-diagonal form `A₁·B₁=o(Main²)` (Phase 25
   S2 §4.2–4.3), while Parseval gives the deterministic diagonal
   `B₁≥Σ(m_p−m_p²)`-type lower bounds (`\bar W≥Main−Σm²`, §1.6): required
   scale is below diagonal by `≍P/Main`. **[CONFIRMED heuristic-false]**
   for the sufficient forms; natural-scale versions are `\bar W` itself,
   covered by (4).

**Conclusion (3):** *No* pure second-moment hypothesis — on `W`, `\bar W`,
`V`, grouped `(e,χ)` sums, or weighted variants — at natural scale implies
HT-AD. Second moments discard exactly the signed/cross-`p` cancellation
HT-AD asserts (Phase 22 §6.3). The only sufficient pure scale is the
sub-natural MV-L2 threshold, heuristically (and conditionally
deterministically, item 1) false. `(ΣD)²=o(Main²)` would work trivially —
it *is* HT-AD squared, a first-moment statement in disguise.

## 4. Honest labelling and recommended obstruction package

### 4.1 What the lead must not claim

- **No LSQ⇒HT-AD derivation, in names, statements, or prose.** There is no
  theorem `HTADFour_of_LSQHypFour` / `AvgCharHypFour_of_LSQHypFour` to
  state: the would-be proof hits false identity (§1.6) *and* the CS gap
  (§2.2), either of which is fatal. Report LSQ as: “controls the
  **class-averaged** second moment `\bar W` to `(1+o(1))Main`; insufficient
  for HT-AD (abstract countermodels §2.4); itself open and heuristically
  plausible.”
- **Do not** write `Σ|D_p|²≤Main+OffDiag`, `Σ|D_p|²≥Main−Σmain²`, or
  `Σ|D|²=o(√(N·Main))`-style chains anywhere (all **[FALSE]**, §1.6/§2.2/§3.1).
- **Do not** rescue the identity by redefining `D`: if `D_p²` is defined
  as `\bar W_p`, then `ΣD_p` is no longer `AvgCharSumFour` and CS on it
  says nothing about HT-AD. The only honest `D` is `ν_p−m_p`
  (Phase 24 identity).
- Suggested module-docstring sentence (adapt verbatim):
  > “`LSQHypFour` (`OffDiag=o(Main)`, `φ⁻¹`-normalised ordered off-diagonal
  > pairs) is equivalent, via Parseval, to a bound on the **class-averaged**
  > second moment `Σ_pφ_p⁻²Σ_{χ≠1}‖T_p(χ)‖²=Main+OffDiag−Σmain²`. It does
  > **not** bound `Σ_p(ν_p−main_p)²` (specific class) and does **not**
  > imply HT-AD/AvgCharHyp: countermodels with `OffDiag=0` and
  > `Σ(ν_p−main_p)=±Main` exist at per-prime class-count level
  > (Phase 26 S3 audit). LSQ remains open.”

### 4.2 Recommended definitions/theorems (exact shapes; §1 items `[SCRATCH]`-verified; tree names `pairsCardFour`/`OffDiagFour`/`defectSqFour`/`PairsSumFour` in `Phase26LSQ.lean` may be kept subject to §1.7 docstring fixes)

```lean
/-- Ordered equal-class pairs (Phase21 filter verbatim). -/
noncomputable def pairsFour (k : ℤ) (p : ℕ) : ℕ :=
  (((bigPrimeDivsFour k p ×ˢ bigPrimeDivsFour k p).filter (fun qq =>
    (qq.1 : ZMod (ordFour p)) = (qq.2 : ZMod (ordFour p))))).card

/-- φ⁻¹-normalised ordered off-diagonal pairs, summed. REAL subtraction. -/
noncomputable def offDiagFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X,
    ((pairsFour k p : ℝ) - (omegaFour k p : ℝ)) / (Nat.totient (ordFour p) : ℝ)

/-- CLASS-AVERAGED second moment. WARNING: not Σ(ν−main)². -/
noncomputable def classAvgSqDevFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, ((Nat.totient (ordFour p) : ℝ)⁻¹) ^ 2 *
    ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
      ‖charSumFour k p χ‖ ^ 2

theorem sum_norm_charSumFour_sq_eq_totient_mul_pairsFour (hp) :
    (∑ χ, ‖charSumFour k p χ‖^2) = φ * pairsFour k p          -- §1.1
theorem sum_erase_one_norm_charSumFour_sq_eq (hp) :
    (∑ χ ∈ univ.erase 1, ‖charSumFour k p χ‖^2) = φ * pairsFour k p − ω^2  -- §1.2
theorem omegaFour_le_pairsFour : omegaFour k p ≤ pairsFour k p  -- §1.3, no hp
theorem classAvgSqDevFour_per_prime (hp) :                      -- §1.6
    φ⁻² * Σ_{χ≠1}‖T_χ‖² = main_p + (pairs−ω)/φ − main_p²
theorem classAvgSqDevFour_eq (k) (X) :                          -- summed
    classAvgSqDevFour k X = mainFour k X + offDiagFour k X
      − ∑ p ∈ admLeFour k X, (mainTermFour k p)^2
theorem classAvgSqDevFour_le_mainFour_add_offDiagFour (k) (X) :
    classAvgSqDevFour k X ≤ mainFour k X + offDiagFour k X     -- drop −Σmain²≤0

/-- LSQ hypothesis: normalised off-diagonal collisions are o(Main).
Controls classAvgSqDevFour only; does NOT imply HTADFour (see docstring). -/
def LSQHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (offDiagFour k) (mainFour k)

theorem classAvgSqDevFour_isBigO_mainFour_of_LSQHypFour (h : LSQHypFour k) :
    Asymptotics.IsBigO Filter.atTop (classAvgSqDevFour k) (mainFour k)
-- (bar ≤ Main+Off, Off=o(Main)⇒Off=O(Main); the ONLY conclusion LSQ gives)
```

Generic CS wrapper (place near the use site; proof §2.1):

```lean
theorem norm_sq_sum_le_card_mul_sum_norm_sq (s : Finset ι) (D : ι → ℂ) :
    ‖∑ i ∈ s, D i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖D i‖ ^ 2
-- proof: pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s D) 2 ∘
--        sq_sum_le_card_mul_sum_sq (f := fun i => ‖D i‖)
```

Optional comparison lemma (only with heuristic-false docstring, squared
no-division form per Phase 25 S3 §3.4; preferably **not** formalized as a
route): `HTADFour_of_isLittleO_card_mul_devSqSum` from
`(fun X => (card:ℝ)·Σ_p(ν_p−main_p)²) =o[atTop] (fun X => (main₄ X)²)`.
If the specific-class sum is defined at all, name it e.g.
`devSqSumFour` and prove only honest bounds (`devSqSumFour ≤ Σ_p φ_p·bar_p`
via `W_p≤V_p`, paper-level today) — never `= Main+OffDiag−…`.

**Abstract countermodels (§2.4):** recommend paper-only (this audit),
*not* Lean theorems about actual `k`. If formalized as sequence-level
statements, prefix every name with `Abstract` (e.g.
`AbstractLSQCountermodelνZero`) and docstring “per-prime class-count
model; not Erdős data; refutes the implication from LSQ+per-prime
constraints alone”. A cheap formal CS-sharpness example (constant `D≡δ`
on `s`, equality by `simp`) is optional and low-value.

### 4.3 Checklist deltas for the formalizer

(a) Keep `hp` admissible (for `NeZero d_p`, `φ_p>0`) in Parseval
extractions; the diagonal lemma needs no `hp`. (b) Copy the Phase 21
filter/cast extraction verbatim. (c) `offDiagFour` with real subtraction
and per-prime `/φ_p` **inside** `Σ_p` (§1.5 table). (d) `erase 1` and
`T_1=ω` via `charSumFour_one`. (e) After formalizing: `lake build` exit 0,
zero `sorry` warnings, `#print axioms` = standard three only (AGENTS.md
§3–4). (f) Two-track duplication, if wanted, must redo §1.4 checks
against `bigPrimeDivsTwo` (`Phase16HDBridgeTwo.lean:177-292`, parallel
filter — audited by reading, not scratch-compiled).

## 5. Top risk

**Top risk — the conflation `W` vs `\bar W` getting formalized as an
identity.** The planned chain fails at its third step, before CS: the
Parseval identity determines the class-*averaged* moment `\bar W`
exactly, while HT-AD concerns the *specific* class `a_p`. The two differ
already for one prime with fixed `(φ,ω,pairs)` (§1.6: `4` vs `1` vs RHS
`2`), so no normalization of `OffDiag` can repair it — `W` is simply not
a function of `(φ,ω,pairs)`. Runner-up: even with the identity granted,
CS loses `√(P/Main)` (§2.2), and the sharpness countermodels are
lattice-obstructed only in their constant form — the `ν∈{0,1}` and
`ν≡0` models (§2.4) satisfy LSQ with `OffDiag=0` at natural scale.
Reporting must therefore present Phase 26 as an obstruction/negative
result about a plausible hypothesis, not as progress toward HT-AD.

## Appendix A. Scratch verification (S3, temp files; no `lake build`)

Environment: Windows, repo root, `lake env lean <file>`; files under
`C:\Users\davea\AppData\Local\Temp\opencode\phase26_s3\` (outside repo,
not deliverables). Exit 0 unless stated.

| File | Contents | Result |
|---|---|---|
| `cs.lean` | `#check @sq_sum_le_card_mul_sum_sq`, `@Finset.sum_mul_sq_le_sq_mul_sq`, `@norm_sum_le`; `normSq_sum_le_card_mul_sum_normSq` (ℂ, squared), `norm_sum_le_sqrt_card_mul_sum_normSq`, real specialisation; `#print axioms` ×3 | exit 0, axioms `[propext, Classical.choice, Quot.sound]` ×3. Draft 1 exit 1: `Real.le_sqrt` needs both nonneg args (side goal `0≤card·Σ‖D‖²`); fixed with `(by positivity)` (§2.1) |
| `check.lean` | `#check @Real.le_sqrt/@Real.le_sqrt'/pow_le_pow_left₀` | exit 0 (signatures quoted §2.1) |
| `parseval_probe.lean` | `#check @charSumFour`, `@sqrt_mainTermFour_sub_sq_le_errFour`, `@charSumFour_one`, `@isUnit_cast_of_mem_bigPrimeDivsFour`, `@DirichletCharacter.sum_char_inv_mul_char_eq` | exit 0; last signature: `∀ (R) [CommRing R] {n} [NeZero n] [HasEnoughRootsOfUnity …] [IsDomain R] {a}, IsUnit a → ∀ b, Σχ χ(a⁻¹)χ(b) = if a=b then ↑(totient n) else 0` |
| `parseval.lean` | `pairsFourS3` def; `parsevalFourS3_all`, `parsevalFourS3_erase`, `omegaFour_le_pairsFour`, `barWFourS3_eq`; `#print axioms` ×4 | exit 0. Axioms printed `[propext, choice, Quot.sound]` ×4 (`choice` = `Classical.choice` short under `open Classical`, cf. Phase 25 S3 App. A). Proof adapted from Phase 21 local `hconj/hpair/hParsevalC/hmain_eq/hdiag` (cited §1) |
| `check_models.py` | exact-`Fraction` verification of §1.6 tables, §2.4 blocks, §2.5 mixture, constant-`δ` lattice values | exit 0; output reproduced in App. B |

Python numerics (§1.6/§2.4, exact rationals): configs A–F as tabled in
§1.6 (`D²≠bar` except balanced/`μ=1/2` accidental cases); blocks
`φ=8,ω=1`: `(P,h)=(64,16)`: `Main=8,ΣD=8,W=13,\bar W=7,Σm²=1`;
`(64,0)`: `Main=8,ΣD=−8,W=1=Main²/P,\bar W=7`; `(64,8)`: `ΣD=0,W=7=\bar W`.
`μ=1/2` block `φ=4,ω=2,P=32`: `Main=ΣD=16,W=8`.

## Appendix B. Sources

- Definitions: `Phase15HDBridge.lean:44-95` (`admLeFour`, `ordFour`,
  `bigPrimeDivsFour` filter `:57-58`, `charSumFour`, `mainTermFour`,
  `errFour`, sums), `:130-167` (`ordFour_pos`, `discLogFour_coprime`,
  `mem_bigPrimeDivsFour_iff`, `isUnit_cast_of_mem_bigPrimeDivsFour`),
  `:170-176` (`charSumFour_one`); Two analogues
  `Phase16HDBridgeTwo.lean:177-292`.
- Parseval in bulk: `Phase21ErrorBridge.lean:158-344`
  (`sqrt_mainTermFour_sub_sq_le_errFour` : hypothesis `ω≤φ` is only for
  the `√(main−main²)` corollary, **not** needed for the equalities;
  `hconj` `:178-194`, `hpair` `:196-214`, `hParsevalC` `:215-265`,
  `hdiag` `:266-276`, real extraction + erase split `:277-323`).
- `D_p` identity / HT-AD equivalence: `Phase24AvgChar.lean:35-39`
  (`nuFour_sub_mainTermFour_eq`), `:282-314` (`AvgCharSumFour`,
  cast summed identity), `:330-342` (HT-AD iff).
- Variance vs specific class: `research/phase22/PHASE22_SIGNED_THEORY.md`
  §6.1–6.3 (`:577-639`: `V_p`, `W≤V`, CS threshold, `ν≡0` countermodel,
  typical-vs-named class), §6.4 table (`:641-662`: truncated
  `P=3819, Main≈4.35` at `k=36`).
- MV-L2: `research/phase25/PHASE25_MV_REDTEAM.md` §3.4 (`:308-362`:
  CS implication, Poisson falsity, squared no-division form);
  grouped/per-χ L² diagonal: `research/phase25/PHASE25_MV_AUDIT.md`
  §4.2–4.3 (`:312-387`).
- `Σ√main/Main≈11–14`: `research/phase21/PHASE21_EQUIDISTRIBUTION_AUDIT.md:47-48,217-233`.
- Mathlib (pinned): `Algebra/Order/Chebyshev.lean:141-145`
  (`sq_sum_le_card_mul_sum_sq`);
  `Algebra/Order/BigOperators/Ring/Finset.lean:170-175`
  (`Finset.sum_mul_sq_le_sq_mul_sq`);
  `NumberTheory/DirichletCharacter/Orthogonality.lean`
  (`sum_char_inv_mul_char_eq`, signature App. A).

*End of audit.*
