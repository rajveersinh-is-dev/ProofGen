# Phase 26 (S1) — Large-Sieve Hypothesis Design (LSQHypFour) for Erdős Problem 479

**Scope.** Design the precise large-sieve-strength hypothesis
`LSQHypFour : OffDiagFour(X) = o(Main(X))` (real-valued), assess its
heuristic truth from the random-residue model and the Phase 17/20/21
`ω`/`φ` data, decide whether it implies HT-AD `≡ AvgCharHypFour ≡
MVHypFour` (Phases 23–25), formulate what a large-sieve-strength
statement that *would* imply `MVHypFour` must look like, give the exact
Lean package the lead should formalize, and re-grep Mathlib for
Cauchy–Schwarz forms and large-sieve API.

**Deliverable.** This file only. No repo Lean file was edited and no
`lake build` was run by S1. Two scratch computations were run:
(1) a Python analysis of the Phase 17 records
(`research/phase17/computational/phase17_hd_divergence2.json`, §2,
Appendix B), and (2) a scratch Lean file
`C:\Users\davea\AppData\Local\Temp\opencode\phase26_lsq_scratch.lean`
compiled with `lake env lean` (**exit 0**, Appendix A) verifying the
corrected statements of §6 in suffix-`S` form. The untracked lead draft
`ProofGen/Erdos479/Phase26LSQ.lean` present in the tree was also
single-file checked (`lake env lean`, **exit 1**; §8) — diagnostic only.
Per `AGENTS.md` §3–4 the lead must still `lake build` + `#print axioms`
after final edits; this audit claims no repo theorem.

**Tree concordance (read first).** The working tree already contains
the untracked draft `ProofGen/Erdos479/Phase26LSQ.lean` (not imported
by `ProofGen.lean`; `git status` shows it as `??`). Its
`pairsCardFour/Two`, `OffDiagFour/Two`, `LSQHypFour/Two` definitions
(`:242-269`) match the design of §1 verbatim and are adopted below.
Its Parseval extraction (`:37-137`, `:271-329`) is the correct pattern.
**Two statements in the draft (and in the task prompt) are wrong and
must not be propagated** (§0, rows 2–3; §8): the per-prime bound
`‖D_p‖² ≤ pairs_p/φ_p` (docstring `:363-364`, used at `:537`) is
false, the summed bound `Σ‖D_p‖² ≤ Main + OffDiag` (`:528-545`) does
not follow and is false at count level, and the file as read does not
compile (exit 1, §8). §6 gives the corrected statements (scratch-proved
in suffix-`S` form).

**Labels.** `[PROVED-LEAN]` = kernel-checked in this project;
`[PROVED]` = paper derivation written out here;
`[SCRATCH]` = compiled by S1 in a temp file (Appendix A), not in repo;
`[AUDIT]` = grep/read of repo or `.lake/packages/mathlib`;
`[HEURISTIC]` = random-model/data reasoning, not a theorem;
`[OPEN]` = not settled.

## 0. Executive verdict

Notation (base 4; base 2 analogous): `d_p = ordFour p`,
`φ_p = Nat.totient d_p`, `ℬ_p = bigPrimeDivsFour k p`, `ω_p = |ℬ_p|`,
`m_p = mainTermFour k p = ω_p/φ_p`, `ν_p = nuFour k p`,
`T_p(χ) = charSumFour k p χ`, `Main(X) = mainFour k X`,
`N_X = (admLeFour k X).card`, and the defect
`D_p = ((ν_p − m_p : ℝ) : ℂ) = φ_p⁻¹ Σ_{χ≠1} χ(a_p⁻¹)T_p(χ)`
(`nuFour_sub_mainTermFour_eq`, `Phase24AvgChar.lean:35-39` `[PROVED-LEAN]`).
`pairs_p = #{(q,q') ∈ ℬ_p² : q ≡ q' (mod d_p)}`.

| # | Claim | Verdict |
|---|---|---|
| 1 | `LSQHypFour k := IsLittleO atTop (OffDiagFour k) (mainFour k)` in `ℝ`, with `OffDiagFour k X = Σ_{p∈admLe} (pairs_p−ω_p)/φ_p ≥ 0` (§1, §6) | **Well-formed, adopt draft names** `pairsCardFour`, `OffDiagFour`, `LSQHypFour` (`Phase26LSQ.lean:242-269` as read). No division/ratio definition; both sides `ℕ → ℝ` |
| 2 | Prompt bound `‖D_p‖² ≤ pairs_p/φ_p − m_p²`, hence `Σ‖D_p‖² ≤ Main + OffDiag − Σm_p²` | **False as stated** `[PROVED]` §3.3: counterexamples `(φ,ω,ν)=(3,3,3)` abstractly and `(k,p)=(18,137)` in actual Phase 17 data. Correct factor: `‖D_p‖² ≤ (φ_p−1)(pairs_p/φ_p − m_p²)` `[SCRATCH]` §6. The quantity `Main+OffDiag−Σm²` is exactly `Σ_p φ_p⁻²Σ_{χ≠1}‖T_p‖²` (average class variance), **not** `Σ‖D_p‖²` (distinguished class) `[SCRATCH]` §3.2 |
| 3 | Prompt heuristic `OffDiag/Main ≈` main-weighted avg of `(ω_p−1)` | **Missing `/φ_p`** `[PROVED]` §2.1: random residues give `E[(pairs−ω)]/φ / m_p = (ω_p−1)/φ_p`. With the correction the ratio is small (computed tail block ratios `10⁻³`–`10⁻²` at `X=10⁶`); without it LSQ would be false by a factor `≍ ω ≍ 10`. Correction is load-bearing |
| 4 | Heuristic truth of LSQ | **Plausibly true** `[HEURISTIC]` §2: under random residues + `ω_p ~ Poisson(μ_p)`, `μ_p ≈ loglog(4^p)−loglog p`, plugged into the exact Phase 17 `(p,φ_p)` census to `X=10⁶`, cumulative expected `OffDiag` essentially converges (decade increments `≤0.016` after `10⁴`) while `Main` grows; block ratios fall `2·10⁻² → 4·10⁻³ → ≤8·10⁻³`. Conditional on the `Main→∞` regime and on no collision bias — **open**, not proved, and the tail convergence of `Σ μ_p²/φ_p²` is itself unproved |
| 5 | `LSQ ⟹ HT-AD/MVHyp` via Cauchy–Schwarz | **False** `[PROVED]` §4. Even granting the (false) bound `Σ‖D‖² ≤ Main+OffDiag`, CS gives only `‖ΣD‖ ≤ √(N_X·Main) ≫ Main`. Stronger: LSQ does not even control `Σ‖D‖²` (hit-always countermodel CM2, `OffDiag=0`, `Σ‖D‖² ≫ Main`). Clean countermodel CM1 (`ν≡0`, `OffDiag=0`, `Σ‖D‖²=o(Main)`, `ΣD=−Main`) satisfies LSQ at natural second-moment scale and fails HT-AD and Signed alike |
| 6 | Prompt constant-`δ` countermodel (`D_p≡δ=Main/N_X`) | **Invalid as a fixed sequence** `[PROVED]` §4.3: `δ` depends on the cutoff `X`; for fixed `δ≠0`, `Σ‖D‖²=o(Main) ∧ ΣD/Main↛0` are incompatible. CM1 replaces it and is realizable at triple/count level (integrality, parity, `ω≤φ` all checked) |
| 7 | A nontrivial large-sieve statement implying MVHyp | **None found; the candidates collapse** `[PROVED]` §5: ℓ²-uniform (dual-norm) form has value `√(Main+OffDiag−Σm²)` exactly (Parseval), so at natural strength it *is* LSQ and loses `√Ñ_X` on `β≡1`; uniform-over-`p`-phases form `= Σ‖D_p‖`, uniform-over-`(p,χ)`-phases form `= errSum` — both heuristically false strengthenings; fixed-coefficient form is MVHyp itself; classical grouped LS has the wrong shape (Phase 25 §3) |
| 8 | Mathlib: CS forms present, large sieve absent | `[AUDIT]` §7: `sq_sum_le_card_mul_sum_sq` (`Algebra/Order/Chebyshev.lean:143`) and `Finset.sum_mul_sq_le_sq_mul_sq` (`Algebra/Order/BigOperators/Ring/Finset.lean:171`) present (`#check` scratch-verified); large sieve / Bombieri–Vinogradov / Dirichlet-polynomial mean value: **0 hits** |

**Bottom line.** Formalize LSQHypFour as a precisely-labeled
second-moment hypothesis whose *insufficiency* for HT-AD is the theorem
(§6 corrected package): erased Parseval identity, `OffDiag`/`LSQHyp`
definitions, average-variance identity, corrected defect bound with
factor `(φ_p−1)`, and the Cauchy–Schwarz obstruction inequality.
Do not state `Σ‖D_p‖² ≤ Main + OffDiag`, do not claim `LSQ ⟹ HT-AD`,
and do not route MVHyp through any §5 candidate at natural strength.

## 1. The hypothesis, designed precisely

### 1.1 Definitions (adopt draft names verbatim)

```lean
/-- Collision pairs among big prime divisors (base 4). -/
noncomputable def pairsCardFour (k : ℤ) (p : ℕ) : ℕ :=
  ((bigPrimeDivsFour k p ×ˢ bigPrimeDivsFour k p).filter (fun qq =>
    (qq.1 : ZMod (ordFour p)) = (qq.2 : ZMod (ordFour p)))).card

/-- Off-diagonal collision sum (base 4). -/
noncomputable def OffDiagFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X,
    (((pairsCardFour k p : ℝ) - (omegaFour k p : ℝ)) /
      (Nat.totient (ordFour p) : ℝ))

/-- **Large-sieve-strength off-diagonal hypothesis (base 4):** OffDiag = o(Main). -/
def LSQHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (OffDiagFour k) (mainFour k)
```

This is exactly `Phase26LSQ.lean:242-269` as read `[AUDIT]`; S1's
scratch replica (suffix `S`) compiles (App. A). Unfolded:

```
LSQHypFour k :⇔ ∀ ε > 0, ∀ᶠ X in atTop, ‖OffDiagFour k X‖_ℝ ≤ ε · ‖mainFour k X‖_ℝ
```

Design notes:

- **Real-valued little-o.** Both sides are `ℕ → ℝ` (`OffDiagFour k`,
  `mainFour k`), mirroring `HTADFour` (`Phase23HTAD.lean:306-307`)
  rather than the cast form in `MVHypFour`. No `((·:ℝ):ℂ)` cast, no
  division by `Main X` (junk at `Main X = 0` is absorbed by the norm
  form of `IsLittleO`, Phase 24 §1.2). Do not define a ratio
  `OffDiag/Main` (Phase 23 §1.3 warning).
- **Subtraction in `ℝ`, not `ℕ`.** `(pairs−ω)` is formed after casting
  to `ℝ`; for non-admissible `p` the term is junk (`φ_p` may be `0`,
  giving `·/0 = 0` in `ℝ`) but the sum runs over `admLeFour k X` only,
  where `φ_p > 0` (`Nat.totient_pos` + `ordFour_pos_of_mem_admFour`).
- **Nonnegativity.** `ω_p ≤ pairs_p` for every `p` (diagonal injection
  `q ↦ (q,q)`, Phase 21 `hdiag` pattern `:267-276`; `[SCRATCH]`-proved
  in App. A), so every summand is `≥ 0` on the summed finset and
  `0 ≤ OffDiagFour k X` for all `X`; with `admLeFour_mono`
  (`Phase15HDBridge.lean`), `OffDiagFour k` is monotone. `[PROVED]`
  paper; Lean lemmas recommended in §6.
- **Base 2.** `pairsCardTwo/OffDiagTwo/LSQHypTwo` identically shaped
  over `admLeTwo` (`Phase26LSQ.lean:247-269` as read). Only quantitative
  difference: level `ordTwo p ≤ p−1` (Phase 24 §1.3).

### 1.2 Deterministic facts about `φ_p` along admissible primes

Two `[PROVED]` (paper) facts constrain any heuristic and are worth
recording because they kill a naive "small `φ_p` forever" obstruction:

1. **Finite fibres.** For each fixed `Y`, `{p admissible : φ(d_p) ≤ Y}`
   is finite. Indeed `{d : φ(d) ≤ Y}` is finite (`φ(d) → ∞` as
   `d → ∞`), and `d_p = d` forces `p ∣ 4^d − 1` (from
   `(4 : ZMod p)^d = 1`, `p` odd admissible), hence finitely many `p`
   per `d`.
2. **`φ_p → ∞` along admissible `p → ∞`.** Immediate from (1): if
   `φ(d_{p_j}) ≤ Y` along an infinite admissible sequence, some `d`
   recurs infinitely often, giving infinitely many prime divisors of
   the fixed nonzero integer `4^d − 1` — impossible.

So the small-`φ` contribution to `OffDiagFour k X` is over a finite set
of primes (a constant once `X` passes it); whether the *tail* ratio
`OffDiag_tail/Main_tail → 0` is the genuine analytic question (§2).
No rate for `φ_p → ∞` vs `ω_p` is available deterministically
(`ω_p ≤ p·log4/log p` from `∏_{q∈ℬ_p} q ≤ |4^p−k|` is far too weak) —
this is one reason LSQ remains `[OPEN]` despite §2's heuristic.

### 1.3 Count-level structure per prime (used in §3–§4)

For admissible `p`, let `N_b = #{q ∈ ℬ_p : (q : ZMod d_p) = b}` for
`b ∈ (ZMod d_p)ˣ` (cardinality `φ_p`; every `q ∈ ℬ_p` is a unit,
`isUnit_cast_of_mem_bigPrimeDivsFour`). Then `[PROVED]` (finite
grouping of finsets):

```
Σ_b N_b = ω_p,   N_{a_p} = ν_p,   Σ_b N_b² = pairs_p,
pairs_p ≡ ω_p (mod 2)   (n² ≡ n mod 2),   ω_p ≤ pairs_p ≤ ω_p²,
D_p = N_{a_p} − m_p.
```

Any assignment `(N_b)` of nonnegative integers with `Σ N_b = ω` to the
`φ` unit classes arises from a multiset of residues, and for
`T(χ) = Σ_b N_b χ(b)` orthogonality gives Parseval for that assignment.
Countermodels in §4 are at exactly this count level: realizable by
character sums over `(ZMod d)ˣ`, **not** claimed to arise from actual
prime divisors of `4^p − k`. That is the correct level at which to
refute "`LSQ ⟹ HT-AD` from Parseval + integrality alone".

## 2. Heuristic truth assessment

### 2.1 Random-residue model, with the `/φ_p` correction

Model (`[HEURISTIC]`): fix `p`, `ω_p = ω`, `φ_p = φ`; the residues
`q mod d_p` (`q ∈ ℬ_p`) are i.i.d. uniform on the `φ` unit classes.
Then for ordered pairs `q ≠ q'`, `P(q ≡ q') = 1/φ`, so

```
E[pairs_p − ω_p] = ω(ω−1)/φ,      E[offterm_p] = ω(ω−1)/φ²,
offterm_p / m_p = (ω−1)/φ   in expectation (summed form below).
```

Hence, with `E` denoting the model expectation summed over
`p ∈ admLeFour k X`,

```
E[OffDiag(X)] / Main(X) ≈ Σ_p m_p·(ω_p−1)/φ_p / Σ_p m_p
                       = main-weighted average of (ω_p−1)/φ_p.   (R)
```

The task prompt asserts the main-weighted average of `(ω_p−1)`
(no `/φ_p`). That drops one factor of `φ_p` between
`E[pairs−ω] ≈ ω(ω−1)/φ` and the `OffDiag` summand
`(pairs−ω)/φ`. **Corrected formula (R) is load-bearing**: with
typical `ω_p − 1 ≍ 10` the prompt's version predicts
`OffDiag/Main ≍ 10` (LSQ false), while (R) divides by `φ_p`, which is
typically huge (§2.2) — LSQ plausibly true. All §2 numerics use (R).

Two companion expectations under the same model (`[HEURISTIC]`
computations, exact algebra given the model):

```
E‖D_p‖² = Var(N_{a_p}) = ω·(1/φ)(1−1/φ) = m_p(1−1/φ_p),
E[pairs_p/φ_p − m_p²] = m_p − m_p² + ω(ω−1)/φ² = m_p(1−1/φ_p).   (E)
```

So `E‖D_p‖² = E[pairs/φ − m²]` *in expectation* — the origin of the
prompt's `≈`. Per prime deterministically the two sides differ by
the factor discussed in §3; (E) must never be quoted as a bound.

### 2.2 Typical `ω_p` and `φ_p`: what the Phase 17/20/21 data say

Source: Phase 17 records (`phase17_hd_divergence2.json`, base 4,
`k ∈ {18, 36, 10, −30, −6}`, admissible `p ≤ 10⁶`, **exact** `d_p`,
`φ_p` for every record; S1 recomputation, Appendix B). Headline
caveat first:

- **`ω_lb` is not typical `ω`.** Phase 17's
  `ω_lb(p) = ω_trial(p) + 1{rem>1}` counts trial prime divisors
  `q ≤ 10⁶` plus *one* for the unfactored cofactor. At `X = 10⁶`
  `ω_lb = 1` for ≈92% of records (e.g. `k=18`: 14096/15296) because
  the cofactor of `4^p − k` (after trial division) typically has
  *many* prime factors `> 10⁶`, all collapsed to `+1`. `ω_lb ≤ ω`
  termwise, so plug-in estimates with `ω_lb` **underestimate** the
  random-model numerator `ω(ω−1)/φ²`, badly for large `p`. The
  `ω_lb` distribution therefore cannot be read as "typical `ω_p`".
  What *is* exact in the records is `(p, d_p, φ_p)` for all
  admissible `p ≤ 10⁶` — that is what the proxies below use, with
  `ω_p` supplied by a model.
- **Model for `ω_p`.** `[HEURISTIC]` `ω_p ≈ Poisson(μ_p)` with
  `μ_p = Σ_{p<q≤4^p} 1/q ≈ loglog(4^p) − loglog p
       = log(p·log 4) − log(log p)` (Mertens; expected distinct prime
  factors `> p` of a random integer of size `4^p`; `q ∤ d_p` is
  automatic for `q > p > d_p`). At `p = 10⁶`, `μ_p ≈ 11.5`
  (Phase 24 §2.3: "`ω_p ≍ log p`"). For Poisson, `E[ω(ω−1)] = μ²`;
  the deterministic-`ω` variant `μ(μ−1)` is also tabulated.
- **`φ_p` is exact and typically enormous:** median `φ_p` at
  `X = 10⁶` is `1.24·10⁵`–`1.36·10⁵` per `k` (at `X = 10⁵`:
  `≈1.2·10⁴`, matching Phase 21 `phi_median` 12202–12960
  `[AUDIT]`). But `S`-weight is concentrated at small `φ`:
  primes with `φ_p ≤ 100` contribute 55–71% of `S(X)=Σ1/φ_p` at
  `X=10⁶` (legacy small primes; cf. §1.2 — this set is finite for
  fixed bound, yet at reachable `X` it dominates the *cumulative*
  sums). This is why cumulative ratios at `10⁶` are still
  `0.06`–`0.19` while *block* (tail) ratios are `10⁻³`–`10⁻²` (below).

### 2.3 Computed proxies (S1, from Phase 17 exact `(p,φ_p)`)

Plug model `ω` into `Σ ω(ω−1)/φ²` (Poisson: `μ²/φ²`) over the exact
admissible census. `Main_μ(X) = Σ μ_p/φ_p` is the matching model
denominator (not true `Main`; `Main_lb ≤ Main` and `Main_μ` is a
heuristic estimate of the same order — ratios are the robust output).

| `k` | `Off_Poisson(10⁶)` | `Main_μ(10⁶)` | cumulative ratio | block ratio `(10⁵,10⁶]` | `Off_lb`-plug ratio `(10⁶)` |
|---|---|---|---|---|---|
| 18 | 0.51 | 7.63 | 0.067 | `6·10⁻⁴` | 0.039 |
| 36 | 1.01 | 15.55 | 0.065 | `8·10⁻⁴` | 0.196 |
| 10 | 1.51 | 9.05 | 0.167 | `8·10⁻³` | 0.190 |
| −30 | 1.77 | 9.12 | 0.194 | `5·10⁻⁴` | 0.139 |
| −6 | 1.25 | 8.37 | 0.149 | `9·10⁻⁴` | 0.048 |

(Full decade tables in Appendix B.) Reading:

- **Cumulative expected `OffDiag` has essentially converged** by
  `X = 10⁶` in every proxy: Poisson-model increments per decade after
  `10⁴` are `≤ 0.016` and falling (`k=10` worst); deterministic-`μ`
  model gives smaller values (ratios `0.017`–`0.111` at `10⁶`).
  `ω_lb`-plug-in (severe underestimate for large `p`, §2.2) freezes
  even earlier but is not evidence about the true tail.
- **Block ratios fall fast:** `(Off increment)/(Main increment)` over
  `(10⁴,10⁵]` is `≈4·10⁻³`, over `(10⁵,10⁶]` `≈6·10⁻⁴`–`8·10⁻³`,
  consistent with `Main_μ` growing `≈1.8`–`3.8` per decade while the
  `Off` numerator stalls. If `Σ_{adm} μ_p²/φ_p²` converges and
  `Main → ∞`, then `OffDiag = O(1) = o(Main)` — LSQ holds with room.
- **Exact small-`p` check.** For the handful of *complete* Phase 17
  records (`n = 5`–`8` per `k`, `p ≤ 827`, full factorizations in the
  JSON), actual `OffDiag` contributions computed from
  `factors_complete` are `0.0, 1.0, 0.0, 0.5, 0.5` per `k`
  (`k = 18, 36, 10, −30, −6`) on subsets with complete-`Main`
  `1.07`–`3.09`; random-model expectations on the same subsets are
  `0.09`–`1.29`. Tiny sample, but no sign of collision bias at small
  `p` (Appendix B). The one large complete contribution
  (`k=36, p=13`: `φ=2, ω=2`, both `q ≡ 1 (mod 6)`, offterm `=1`)
  is a finite small-`φ` effect of the §1.2 type.

### 2.4 Verdict on truth, and its caveats

**`[HEURISTIC]` LSQHypFour is plausibly true** — indeed the model
suggests the stronger `OffDiagFour k X = O(1)` in the `Main → ∞`
regime — **but it is open**, and the following caveats are part of the
verdict, not footnotes:

1. **Random residues assumed.** No equidistribution theorem for
   `q mod d_p` (`q ∣ 4^p − k`) is available; a systematic collision
   bias (e.g. residues forced into a subgroup) would break (R).
   Nothing in Phases 17–22 data hints at such bias, but data is not
   a theorem.
2. **Tail convergence unproved.** `Σ_{adm} μ_p²/φ_p² < ∞` requires
   joint control of `(ω_p, φ_p)` in the tail. §1.2 gives
   `φ_p → ∞` with no rate; `ω_p` has no useful deterministic upper
   bound. LSQ (`o(Main)`, not `O(1)`) is weaker than convergence —
   tail `OffDiag` could diverge slowly and still be `o(Main)` —
   but even that needs averaged control of `ω_p(ω_p−1)/φ_p` against
   `ω_p/φ_p`, i.e. main-weighted `(ω_p−1)/φ_p → 0` in Cesàro form.
3. **`Main → ∞` regime assumed.** In this project `Main → ∞` is
   itself conditional (abc + reciprocal divergence, Phases 20–21).
   As a bare `IsLittleO` statement LSQHypFour is well-formed for
   every `k`; if `Main` were bounded while `OffDiag → L > 0`, LSQ
   would fail trivially. Truth assessment is conditional on the
   regime in which HT-AD is posed.
4. **Not borderline in the false direction.** Unlike `err = o(Main)`
   (Parseval diagonal forces ratio `→ ∞` heuristically) or MV-L2
   (below diagonal by factor `N/Main`, Phase 25 §3.4), LSQ sits *at*
   its natural expected scale with the diagonal (`ω_p` term) removed
   by definition. There is no diagonal obstruction to LSQ itself.

## 3. Exact identities, and the corrected defect bound

This section repairs the prompt/draft bound. Identifiers refer to the
recommended Lean statements in §6 (suffix-`S` scratch versions proved,
App. A).

### 3.1 Parseval (exact)

For admissible `p` `[SCRATCH]` (pattern: Phase 21
`hParsevalC/hmain_eq/herase`, `Phase21ErrorBridge.lean:215-323`):

```
Σ_{χ mod d_p} ‖T_p(χ)‖² = φ_p · pairs_p,
Σ_{χ≠1} ‖T_p(χ)‖² = φ_p·pairs_p − ω_p²        (subtract χ=1 term ω_p²).
```

### 3.2 Average class variance (exact) — what `Main + OffDiag − Σm²` is

Dividing by `φ_p²` and summing (`[SCRATCH]`, §6 `avgVarFour_termS`,
`sum_avgVarFourS`):

```
φ_p⁻² Σ_{χ≠1} ‖T_p(χ)‖² = pairs_p/φ_p − m_p²
                       = m_p + offterm_p − m_p²,     (per prime)
Σ_{p∈admLe X} φ_p⁻² Σ_{χ≠1} ‖T_p(χ)‖²
   = Main(X) + OffDiag(X) − Σ_p m_p².                  (summed)
```

Group-theoretically the left side is `(1/φ_p)Σ_b (N_b − m_p)²`
(average over classes of squared deviation; `Σ_χ|T(χ)|² = φΣ_b N_b²`
is Parseval for the finite abelian group `(ZMod d_p)ˣ`). **It is not
`‖D_p‖²`.** `‖D_p‖² = (N_{a_p} − m_p)²` is the single distinguished-class
term. Confusing the average with the distinguished term is the exact
source of the false bound in row 2 of §0.

### 3.3 The corrected bound, and counterexamples to the prompt's

Cauchy–Schwarz over the `φ_p − 1` erased characters
(`[SCRATCH]`, §6 `defectSqFour_term_le_correctS`):

```
‖D_p‖² ≤ (φ_p − 1)·(pairs_p/φ_p − m_p²)   ≤ pairs_p.      (CB)
```

(The second inequality drops `−m_p²` and `(φ_p−1)/φ_p ≤ 1`.)
The prompt's `‖D_p‖² ≤ pairs_p/φ_p − m_p²` omits the factor
`(φ_p − 1)` (the number of terms in the character sum) and is false:

- **Abstract count counterexample.** `φ=3`, `N=(3,0,0)` (`ω=3`,
  `m=1`, `ν=3`, `pairs=9`): `‖D‖² = 4`, prompt RHS `= 9/3 − 1 = 2`.
  Realizable by `T(χ)=3χ(a)`; Parseval: `Σ_{χ≠1}|T|² = 18 = 3·9−9` ✓;
  (CB) RHS `= 2·2 = 4` (equality). Scratch arithmetic check:
  `¬((3:ℝ)−1)² ≤ 9/3 − 1` by `norm_num` (App. A).
- **Simplest family.** `ω=1, ν=1` (sole `q` in hit class), `φ≥3`:
  `‖D‖² = (1−1/φ)²`, prompt RHS `= 1/φ − 1/φ² = (φ−1)/φ²`;
  inequality would require `φ−1 ≤ 1`. Fails for all `φ≥3`;
  (CB) is an equality here (all erased terms `χ(a⁻¹)T(χ)=1`).
- **Actual-data counterexample.** Phase 17 complete record
  `k=18, p=137` (`d=34, φ=16, ω=4, ν=1`, residues
  `[21,15,11,25]` distinct mod `34`, so `pairs=4`):
  `‖D‖² = (1−1/4)² = 9/16 = 0.5625`, prompt RHS
  `= 4/16 − (1/4)² = 0.1875`. Violates the prompt bound at a genuine
  admissible prime in the project data.

Consequently the summed prompt bound `Σ‖D_p‖² ≤ Main + OffDiag − Σm²`
is **not a theorem** (its per-prime step is false; CM2 in §4.2 makes
the summed version fail at count level with `OffDiag=0`). The correct
summed consequence of (CB) is

```
Σ_p ‖D_p‖² ≤ Σ_p (φ_p−1)(pairs_p/φ_p − m_p²) ≤ Σ_p pairs_p,   (CBΣ)
```

whose right side is `≍ Σ_p ω_p` at natural scale — enormously larger
than `Main`. Any Lean statement of the form `defectSqFour_le :
defectSqFour k X ≤ mainFour k X + OffDiagFour k X` must be withdrawn
or reproved from additional input that does not currently exist
(draft `:528-545` does exactly this via the false per-term step; §8).

## 4. Insufficiency: LSQ does not imply HT-AD

### 4.1 The Cauchy–Schwarz computation (even granting the false bound)

Suppose, counterfactually, `Σ‖D_p‖² ≤ Main + OffDiag` held. CS over
`p ∈ admLeFour k X` (`[SCRATCH]` §6, from
`sq_sum_le_card_mul_sum_sq`):

```
‖Σ_p D_p‖² ≤ N_X · Σ_p‖D_p‖² ≤ N_X·(Main + OffDiag).
```

Under LSQ (`OffDiag = o(Main)`) this is `√(N_X·Main)·(1+o(1))`, whose
ratio to `Main` is `√(N_X/Main) → ∞` at heuristic scales
(`N_X ≍ c_k X/log X`, Phase 20 adm density `≈0.19`–`0.40` at `10⁶`;
`Main` polyloglog-to-log scale). The bound exceeds the target
`o(Main)` by a divergent factor `≍√(N_X/Main)` (`≈45` already at
`X=10⁶` on `Main_μ` scale, growing). **CS at natural second-moment
scale cannot reach o(Main); equality in CS is the constant-sign case,
which is precisely the failure mode** (CM1 below saturates the
shape). The sufficient strengthening `Σ‖D‖² = o(Main²/N_X)` (MV-L2,
Phase 25 §3.4) is heuristically false by the reciprocal factor.
So the prompt's `√N` obstruction is correct — and §3 shows the true
situation is worse: its premise `Σ‖D‖² ≤ Main+OffDiag` is itself
unavailable from LSQ.

### 4.2 Countermodels at count level (triples `(φ, ω, ν, (N_b))`)

All countermodels satisfy §1.3 exactly (integrality `ν ∈ ℕ`,
`0 ≤ ν ≤ ω`, `pairs = ΣN_b²`, parity, Parseval §3.1, bound (CB)).
Realizability is at the level of §1.3 assignments; no claim is made
that the assignments arise from actual `4^p − k` data — that is the
point: LSQ + Parseval + integrality do not entail HT-AD.

**CM1 (`ν ≡ 0`: LSQ perfect, second moment `o(Main)`, HT-AD and Signed fail).**
Blocks `m ≥ 1`: block `m` has `2^m` indices, each with
`φ = 2^m` (note `2^m = φ(2^{m+1})`, totient-realizable),
`ω = 1`, sole ball in a class `≠ a` (`ν = 0`). Per index:
`m_p = 2^{-m}`, `D_p = −2^{-m}`, `pairs = 1`, offterm `= 0`.
At block prefixes `M`: `Main = M → ∞`, `OffDiag = 0` (LSQ holds
exactly), `ΣD_p = −Main` (ratio `−1`: HT-AD fails, and
`νSum = 0` so Signed fails), `Σ‖D‖² = Σ_m 2^m·2^{-2m} = Σ2^{-m} → 1
= o(Main)`, `Σm²` likewise `o(Main)`. Checks: `ω=1 ≤ φ−1` for
`m≥1` (`φ≥2`) so a non-hit distinct class exists; (CB):
`‖D‖² = 2^{-2m} ≤ (2^m−1)(2^{-m}−2^{-2m})` with room; §3.2 average
variance per prime `pairs/φ − m² = 2^{-m} − 2^{-2m} ≫ ‖D‖²` — the
distinguished class is *better* than average here, yet HT still
fails because the deviation is one-signed. **LSQ + `Σ‖D‖²=o(Main)` +
`Σm²=o(Main)` do not imply HT-AD.** ∎

**CM2 (hit-always: LSQ perfect, `Σ‖D‖² ≫ Main + OffDiag`, HT-AD fails upper side).**
Same blocks, sole ball in hit class (`ν=1`): `D_p = 1−2^{-m}`,
`pairs=1`, `OffDiag=0`, `Main=M`, `ΣD_p ≈ N_X` (ratio `→∞`),
`Σ‖D‖² ≈ N_X ≫ Main`. Per prime this falsifies the prompt bound
(§3.3 family) and attains equality in (CB). **LSQ does not
deterministically bound `Σ‖D_p‖²` by anything like `Main+OffDiag`**;
it controls collisions (average variance), not which class is hit. ∎

**CM4 (MV holds, LSQ fails — incomparability).**
Pairs of indices with `φ ≥ 4`, `ω = φ` (`m=1`): type A all balls in
one class `≠ a` (`ν=0, D=−1, pairs=φ²`, offterm `φ−1`); type B
`ν=2`, remaining `φ−2` balls in one other class (`D=+1`,
`pairs = 4+(φ−2)²`, offterm `≈φ`). Per pair `ΣD = 0` (HT-AD holds),
`Main = 2`, `OffDiag/Main ≈ φ → ∞` (LSQ fails). Hence at count
level **neither implication holds**: LSQ is weaker than MVHyp only
in the operational sense "cannot be used to derive it" (§5); formally
the two are incomparable without an equidistribution link between
the distinguished class `a_p` and the average over classes — which
link is HT-AD's content itself. (Stated plainly to avoid the
misquotation "LSQ is strictly weaker, hence MV ⟹ LSQ": the second
clause is false abstractly.)

### 4.3 The prompt's constant-`δ` countermodel: what survives

Prompt: `D_p ≡ δ = Main_X/N_X`, so `Σ‖D‖² = Main²/N = o(Main)` but
`ΣD_p = Main`. Three defects `[PROVED]`:

1. **Cutoff dependence.** `δ` depends on `X`; a fixed admissible
   sequence `(D_j)` cannot have `D_j ≡ δ_X` for all prefixes `X`
   unless `δ_X` is eventually constant.
2. **Fixed `δ` is self-defeating.** If `D_j ≡ δ ≠ 0` fixed, then
   `Σ‖D‖² = δ²N` and `ΣD/Main = δN/Main`. `Σ‖D‖² = o(Main)` forces
   `Main/N → ∞`, hence `ΣD/Main → 0`: HT-AD *holds*. Conversely HT
   failure (`ΣD/Main ↛ 0`) forces `Main ≍ N` and
   `Σ‖D‖² ≍ Main`, not `o(Main)`. The prompt's `= o(Main)` uses
   `Main/N → 0` (true heuristically for actual data) — but then
   `δ_X = Main_X/N_X → 0`, back to defect 1.
3. **Integrality / pairs consistency.** `ν_j = m_j + δ ∈ ℕ` for all
   `j` forces the fractional parts of `m_j` to be constant. E.g.
   the closest realizable analogue `δ=1/2, m_j≡1/2, ν_j=1, ω_j=φ_j/2`:
   `ΣD/Main = 1` (HT fails) but `Σ‖D‖² = N/4 = Main/2`, not `o(Main)`.
   The prompt's required `pairs_p = φ_p(δ² + m_p²)` (from the false
   equality `‖D‖² = pairs/φ − m²`) must additionally be an integer
   `≥ ω_p` with `pairs ≡ ω (mod 2)` arising from a distribution with
   `N_{a_p} = m_p+δ` — generically unsatisfiable, and moot since the
   equality itself is false (§3.3; CM1/CM2 satisfy the *correct*
   relations (CB) + §3.2 with `OffDiag = 0`).

Verdict: the constant-`δ` *intuition* (CS equality case = worst case)
is right and is captured by CM1; the stated model is not a valid
sequence countermodel. CM1/CM2 replace it with fully checked triples.

## 5. What large-sieve-strength statement *would* imply MVHyp?

Write the MV sum over the finite index set
`I_X = {(p,χ) : p ∈ admLe, χ ≠ 1 (mod d_p)}`:
`S_X = Σ_{(p,χ)∈I_X} φ_p⁻¹χ(a_p⁻¹)T_p(χ)`. Candidates:

**B1 (ℓ²-uniform / dual norm — the honest LS-shaped object).**
`B(X) := sup_{β: Σ|β|²≤1} |Σ β_{p,χ} φ_p⁻¹χ(a_p⁻¹)T_p(χ)|`.
Finite-dimensional duality (attained at `β ∝ conj(term)`) plus §3.2:

```
B(X)² = Σ_{p,χ} φ_p⁻²‖T_p(χ)‖² = Main + OffDiag − Σ_p m_p²   (exact).
```

So "`B(X) ≪ √Main`" ⟺ (modulo `Σm²`, heuristically `o(Main)`)
"`OffDiag ≲ Main`" — LSQ at `O`-strength. This *is* a
large-sieve-shaped second-moment statement, and its content is
exactly the average-variance identity, no more. Applying it to
`β ≡ 1` (the MV coefficients) costs `‖β‖₂² = Σ_p(φ_p−1) =: Ñ_X`:
`|S_X| ≤ √Ñ_X · B(X)`. MVHyp would follow iff
`B(X) = o(Main/√Ñ_X)`, but `B(X)² ≥ Main − Σm²` (drop `OffDiag ≥ 0`)
so heuristically `B(X) ≍ √Main ≫ Main/√Ñ_X`: **the needed bound is
below the Parseval diagonal value of `B(X)` itself** — false at
natural scale. At natural strength B1 is LSQ and loses `√Ñ_X ≍ √N_X`.

**B2 (uniform over `p`-phases).**
`sup_{|u_p|≤1} |Σ_p u_p D_p| = Σ_p ‖D_p‖` (attained at
`u_p = sign D_p`, `D_p` real). Hypothesis `= o(Main)` is MV-abs-p:
strictly stronger than MVHyp (Phase 24 alternating countermodel)
and heuristically false at ratio `≍ 1` (Poisson
`E‖D‖/m ∈ [0.73, 2]` for `m ≤ 1`; computed truncated `DevRatio`
`0.42, 1.07, 1.61` at `X=10⁵`, Phase 21/25). Not err-strength, but
false-strength nonetheless.

**B3 (uniform over `(p,χ)`-phases).** Sup equals
`Σ_p φ_p⁻¹Σ_{χ≠1}‖T_p(χ)‖ = errSumFour` by definition: the Phase 21
`err = o(Main)` hypothesis, heuristically false at growing ratio
(Parseval `err_p ≥ √(m_p−m_p²)₊`; computed `Σ√m/Main ≈ 11`–`14` at
truncation, Phase 21 §3.3). This is the only candidate that deserves
the name "err-strength".

**B4 (uniform over `q`-expansion coefficients `β_{p,q}`).**
Term `t_{p,q} = φ_p⁻¹Σ_{χ≠1}χ(a_p⁻¹)χ(q)` is real:
hit `1−1/φ_p`, miss `−1/φ_p` (Phase 25 §1.3). Sup over
`|β_{p,q}| ≤ 1` equals `Σ_{p,q}|t_{p,q}| = Σ_p[ν_p + m_p − 2ν_p/φ_p]
≈ νSum + Main` — `≍ 2·Main` under HT-scale behaviour, `= Main` in
CM1. `= o(Main)` is heuristically false (ratio `≍1`–`2`).

**B5 (fixed coefficients).** `β ≡ 1` in `(p,χ)`-form is AvgCharHyp;
in `(p,q)`-form is MVHyp (Phase 25). A "large sieve theorem" whose
conclusion is the bound for this single coefficient system assumes
the conclusion. No derivation.

**B6 (classical grouped LS).** Grouping by `e = d_p` (Phase 25
§3.2): coefficients `N_{e,r}` depend on `e` and on `p` (support
`q ∣ 4^p − k`, length `~4^X`; dual moduli `ord_q(4)` up to `~4^X`),
twist `χ(a_p⁻¹)` is `p`-dependent, and the needed conclusion is a
signed first moment. Standard LS `(N+Q²)Σ|a_n|²` and BV have the
wrong support, length, level, and moment on every axis, and are
absent from Mathlib (§7). Even formally, B6 at natural strength
reduces to B1's diagonal obstruction.

**Conclusion.** There is no nontrivial `LS ⟹ MVHyp` derivation:
every LS-shaped strengthening either (i) has Parseval-diagonal value
`≍√Main` and loses `√N` when applied to the MV coefficients (B1/B6),
(ii) is a uniform-phase statement equal to a heuristically false
absolute sum (B2/B3/B4), or (iii) is MVHyp itself (B5). LSQHypFour
is the natural second-moment shadow of MVHyp — heuristically true,
formally insufficient (§4). The remaining analytic content of
MVHyp (signed cancellation across `p` *and* `χ`, with `p`-dependent
support) is untouched by second-moment hypotheses at natural scale.

## 6. Recommended Lean package (exact statements)

Placement: the lead's `Phase26LSQ.lean` (importing `Phase25MV`),
keeping draft names. Items marked `[SCRATCH]` were proved by S1 in
suffix-`S` form (App. A; base 4 — duplicate for base 2 with
`admLeTwo/ordTwo/discLogTwo/charSumTwo/omegaTwo/mainTermTwo/nuTwo`,
`ordTwo_pos_of_mem_admFour` at `Phase16HDBridgeTwo.lean:250`).

```lean
-- (keep draft :242-269 verbatim)
noncomputable def pairsCardFour (k : ℤ) (p : ℕ) : ℕ := ...
noncomputable def OffDiagFour (k : ℤ) (X : ℕ) : ℝ := ...
def LSQHypFour (k : ℤ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (OffDiagFour k) (mainFour k)

theorem omegaFour_le_pairsCardFour (k : ℤ) (p : ℕ) :
    omegaFour k p ≤ pairsCardFour k p        -- [SCRATCH] diagonal injection
theorem offDiagFour_nonneg (k : ℤ) (X : ℕ) : 0 ≤ OffDiagFour k X  -- [PROVED] §1.1

theorem parseval_sum_norm_sq_four ...        -- draft :37-41 (all-χ, ℂ-cast) ✓ keep
theorem sum_norm_sq_erase_four {k} {p} (hp : p ∈ admissibleFourPrimes k) :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (ordFour p)),
      ‖charSumFour k p χ‖ ^ 2) =
    (Nat.totient (ordFour p) : ℝ) * (pairsCardFour k p : ℝ) -
      (omegaFour k p : ℝ) ^ 2                 -- draft :272-276 ✓ keep [SCRATCH]

/-- Average class variance, per prime [SCRATCH]: -/
theorem avgVarFour_term {k} {p} (hp : p ∈ admissibleFourPrimes k) :
    ((Nat.totient (ordFour p) : ℝ))⁻¹ ^ 2 *
        (∑ χ ∈ erase 1, ‖charSumFour k p χ‖ ^ 2)
      = mainTermFour k p + offterm_p - (mainTermFour k p)^2
/-- **Summed identity**: Σ_p φ_p⁻²Σ_{χ≠1}‖T‖² = Main + OffDiag − Σ mainTerm². [SCRATCH] -/
theorem sum_avgVarFour_eq (k : ℤ) (X : ℕ) : ...  -- §3.2; name avoids Σ|D|² confusion

/-- CORRECTED defect bound [SCRATCH] — factor (φ−1) is essential (§3.3): -/
theorem defectSqFour_term_le {k} {p} (hp : p ∈ admissibleFourPrimes k) :
    ‖(((nuFour k p : ℝ) - mainTermFour k p : ℝ) : ℂ)‖ ^ 2 ≤
      ((Nat.totient (ordFour p) : ℝ) - 1) *
        ((pairsCardFour k p : ℝ) / (Nat.totient (ordFour p) : ℝ) -
          (mainTermFour k p) ^ 2)
-- summed form (CORRECTED; not Main+OffDiag):
theorem defectSqFour_le (k : ℤ) (X : ℕ) :
    defectSqFour k X ≤ ∑ p ∈ admLeFour k X,
      ((Nat.totient (ordFour p) : ℝ) - 1) * ((pairsCardFour k p : ℝ) /
        (Nat.totient (ordFour p) : ℝ) - (mainTermFour k p)^2)

/-- CS obstruction (CORRECTED RHS via defectSqFour_le) [PROVED pattern]: -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {ι} (s : Finset ι) (D : ι → ℂ) :
    ‖∑ i ∈ s, D i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖D i‖ ^ 2   -- draft :332-353, +import below
theorem norm_AvgCharSumFour_sq_le (k : ℤ) (X : ℕ) :
    ‖AvgCharSumFour k X‖ ^ 2 ≤ ((admLeFour k X).card : ℝ) *
      ∑ p ∈ admLeFour k X, ((φ_p:ℝ)-1) * (pairs_p/φ_p - mainTerm_p^2)
-- real variant also [SCRATCH]:
theorem sq_nuSumFour_sub_mainFour_le (k : ℤ) (X : ℕ) :
    (nuSumFour k X - mainFour k X)^2 ≤ ((admLeFour k X).card : ℝ) *
      ∑ p ∈ admLeFour k X, ((nuFour k p : ℝ) - mainTermFour k p)^2
```

Honest docstring for `LSQHypFour` (replace draft `:263`; draft module
docstring `:19-28` must also drop the `≤ Main + OffDiag` claim and the
"Σ|D|² diagonal lower bound ~Main" phrasing — §3.2/CM1: the diagonal
`Main` belongs to the *average* variance; distinguished `Σ‖D‖²` has
no deterministic lower bound `~Main`):

```lean
/-- **Large-sieve-strength off-diagonal hypothesis (base 4):** OffDiag = o(Main).
WARNING (Phase 26 S1): LSQHypFour does NOT imply HT-AD/MVHypFour. By the
average-variance identity it controls Σ_p φ_p⁻²Σ_{χ≠1}|T_p(χ)|²
= Main + OffDiag − Σ mainTerm² (average over residue classes), while the
distinguished defect satisfies only ‖D_p‖² ≤ (φ_p−1)(pairs_p/φ_p − main²)
(the factor φ_p−1 is sharp; ‖D_p‖² ≤ pairs_p/φ_p is false), and
Cauchy–Schwarz over p loses √(card admLe) ≫ 1. LSQHyp is a natural-scale
second-moment statement — heuristically true under the random-residue
model — formalized together with its insufficiency obstruction. Open. -/
```

Pitfalls (all hit in draft or scratch, App. A/§8):

1. **`sq_sum_le_card_mul_sum_sq` needs an explicit import** in the
   current graph (`Mathlib.Algebra.Order.Chebyshev`); without it the
   draft fails with unknown-identifier at `:338`. Scratch with the
   import compiles.
2. **Cast of `φ−1`:** `((φ−1 : ℕ) : ℝ) = (φ:ℝ) − 1` needs
   `Nat.cast_sub (1 ≤ φ)` from `totient_pos`; the draft's
   `mul_le_mul_of_nonneg_left` unification fails on `↑(φ−1)` vs
   `↑φ−1` (`:392`, `:474`). Scratch fixes via an explicit `hcast`.
3. **Calc parenthesisation** in nested `mul_le_mul_of_nonneg_left`
   (draft syntax errors `:433`, `:515`): use the two-step calc of
   App. A (bound `‖Σu‖²`, then multiply by `φ⁻²`, then `field_simp`).
4. **`defectSqFour_le` first step must match the corrected term bound
   exactly** — draft `:537` asserts `≤ pairs/φ` from a lemma whose
   statement is `≤ pairs`. With the corrected term lemma the summed
   proof is `Finset.sum_le_sum` termwise (no `pairs/φ` rewriting).
5. Keep `erase 1` and literal `χ(a_p⁻¹)`; `NeZero (ordFour p)` from
   `ordFour_pos_of_mem_admFour hp` for the card computation
   (`Finset.card_univ` + `DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity`).
6. **Do not formalize** `LSQ ⟹ HT-AD`, MV-L2 (`Σ‖D‖²=o(Main²/N)`,
   heuristically false, Phase 25 §3.4), uniform-phase variants B2–B4,
   or ratio forms `OffDiag/Main`. If MV-L2 is ever written for the
   record: squared division-free form + "premise heuristically false"
   docstring (Phase 25 red-team recommendation).

## 7. Mathlib grep (fresh, this audit)

Searched `.lake/packages/mathlib/Mathlib`:

| Sought API | Pattern | Result `[AUDIT]` |
|---|---|---|
| Cauchy–Schwarz (finset, squares) | `sum_mul_sq_le_sq_mul_sq` | **Present**: `Finset.sum_mul_sq_le_sq_mul_sq` (`Algebra/Order/BigOperators/Ring/Finset.lean:171-175`): `(∑ i, f i * g i)^2 ≤ (∑ f²)(∑ g²)` over ordered semiring. Real form; for `ℂ` sums use re/im split via the next item (scratch `norm_sum_sq_le_card_mul_sum_norm_sqS`, App. A) |
| CS special case `f=g=1` | `sq_sum_le_card_mul_sum_sq` | **Present**: root theorem (`Algebra/Order/Chebyshev.lean:143-145`): `(∑ i∈s, f i)^2 ≤ (#s) * ∑ i∈s, (f i)^2`; Multiset form `:149`. `#check` signatures in App. A |
| Large sieve | `largeSieve`, `LargeSieve`, `large sieve`, `large_sieve` (case-insensitive) | **0 hits — absent** |
| Bombieri–Vinogradov | `Bombieri`, `Vinogradov` (case-insensitive) | **0 hits — absent** (fresh; confirms Phases 23–25) |
| Dirichlet-polynomial mean value | `DirichletPolynomial`, `dirichletPolynomial` | **0 hits — absent** (fresh) |

Present but insufficient (already consumed): character orthogonality
(`DirichletCharacter.sum_char_inv_mul_char_eq`), trivial norm bound
(`‖χ‖ ≤ 1`), Selberg sieve framework — see Phase 24 §3 / Phase 25 §6
audits. No Mathlib declaration supplies B1–B6 of §5 at any strength
that helps: B1's value is a Parseval *identity* (§3.2), not a theorem
to import.

## 8. Concordance with the lead draft `Phase26LSQ.lean` (as read)

Single-file check by S1 (Windows, repo root):
`lake env lean ProofGen\Erdos479\Phase26LSQ.lean` → **EXIT 1**.
Errors (first occurrences; file is untracked and not imported in
`ProofGen.lean`, so no repo build is affected yet):

- `:338` unknown identifier `sq_sum_le_card_mul_sum_sq` (missing
  Chebyshev import, §6 pitfall 1); cascading unsolved goal `:333`.
- `:433`, `:515` syntax errors in nested `mul_le_mul_of_nonneg_left`
  calc steps (pitfall 3); `:427`, `:509` unexpected syntax.
- `:392`, `:474` `mul_le_mul_of_nonneg_left` unification failure on
  `↑(totient−1)` vs `(↑totient−1)` cast mismatch (pitfall 2).
- (Latent, masked by the above) `:537-538` uses
  `defectSqFour_term_le` (statement `:365-367`: `≤ pairsCardFour`)
  where `≤ pairsCardFour/φ` is asserted — type mismatch; and the
  summed statement `:528-530` (`≤ Main + OffDiag`) is the false bound
  of §3.3 regardless of proof repair.

Statement concordance: `parseval_sum_norm_sq_four/two` (`:37`, `:139`),
`pairsCardFour/Two`, `OffDiagFour/Two`, `LSQHypFour/Two`
(`:242-269`), `sum_norm_sq_erase_four/two` (`:272`, `:302`) — all match
§6 (scratch-proved base-4 analogues exit 0). `defectSqFour_term_le`
statement (`≤ pairs`, docstring claims `≤ pairs/φ`): the `≤ pairs`
form is true but weak (corollary of (CB)); recommend replacing with
(CB) sharp form (§6). `defectSqFour_le`, `norm_AvgCharSumFour_sq_le`
(RHS `Main+OffDiag`): **withdraw and replace** with corrected-branch
versions (§6). Generic CS lemma (`:332-353`): proof pattern correct
once imported (scratch replica exit 0).

S1 recommends no change to the draft's definitions; the repairs above
are confined to the defect-bound section, the Chebyshev import, and
docstrings. Per `AGENTS.md` §3 the lead must `lake build` (full
project, exit 0, zero `sorry` warnings) + `#print axioms` on every new
theorem after repairs; S1's single-file exit-1 diagnostic and
scratch exit-0 are not a substitute.

## Appendix A. Scratch Lean verification (S1, temp file, exit 0)

Command (Windows, repo root):
`lake env lean C:\Users\davea\AppData\Local\Temp\opencode\phase26_lsq_scratch.lean`
→ `EXIT:0` (only `#check` output; no warnings after fixes). Imports:
`ProofGen.Erdos479.Phase25MV`, `Mathlib.Algebra.Order.Chebyshev`.
First run exit 1 (two errors, both fixed): generic-CS last-calc
`Finset.mul_sum` rewriting (fixed by explicit three-step rewrite +
`← Finset.sum_add_distrib`) and the defect-bound finish (rewrite of
erased Parseval must happen in the hypothesis `hcs`, then a calc —
not in the goal). No `lake build`; scratch is outside the repo and
not a deliverable.

Contents (suffix `S`, base 4): `pairsCardFourS`, `offDiagFourS`,
`LSQHypFourS` defs (§1.1 verbatim); `omegaFour_le_pairsCardFourS`
(diagonal injection); `offDiagTermFourS_nonneg`;
`norm_sum_sq_le_card_mul_sum_norm_sqS` (re/im CS);
`sum_norm_sq_erase_fourS` (§3.1, Phase 21 pattern);
`defectSqFour_term_le_correctS` ((CB), §3.3 — card via
`Nat.cast_sub`, `‖χ(a⁻¹)‖≤1` via `norm_le_one` + `nlinarith`);
`avgVarFour_termS` + `sum_avgVarFourS` (§3.2);
`sq_nuSumFour_sub_mainFour_le_card_mul_sum_sqS` (§4.1 real CS);
arithmetic example `¬((3:ℝ)−1)² ≤ 9/3 − 1²` by `norm_num` (§3.3);
`#check @sq_sum_le_card_mul_sum_sq`, `@Finset.sum_mul_sq_le_sq_mul_sq`
(output in §7).

## Appendix B. Phase 17 proxy computation (S1, Python)

Data: `phase17_hd_divergence2.json` `per_k[k].records` (exact
`p, d, phi_d, omega_lb, omega_trial, complete, factors_complete`).
S1 scripts (temp, not deliverables) computed, per `k` and checkpoint
`X ∈ {10³,10⁴,10⁵,10⁶}`: `N, S=Σ1/φ, Main_lb=Σω_lb/φ`, plug-in
`Σω_lb(ω_lb−1)/φ²`, and model variants with
`μ(p) = max(1, log(p·log4) − log(log p))` (`p>16`):
`Main_μ=Σμ/φ`, `Off_Poisson=Σμ²/φ²`, `Off_det=Σμ(μ−1)/φ²`, median
`φ`, `S`-fractions with `φ≤100/1000`, and decade block ratios.
Headline values are tabulated in §2.2–2.3 (e.g. at `10⁶`:
`Off_Poisson` cumulative `0.51/1.01/1.51/1.77/1.25`,
block increments `(10⁵,10⁶]` `0.001/0.003/0.016/0.001/0.002`).
Exact complete-subset `OffDiag` (§2.3) computed from
`factors_complete` keys `q>p`: `pairs = #{q≡q' mod d}`,
`offterm=(pairs−ω)/φ`, summed over complete records only.
`ω_lb` counts at `10⁶` (`k=18`): `{1:14096, 2:1101, 3:92, 4:7}`;
analogous for other `k` (App. A scripts). All proxy ratios are
`[HEURISTIC]` model outputs, not bounds on true `OffDiagFour`
(true `pairs_p` needs full `ℬ_p`, available only on complete
records; truncated `pairs_Q` lower bounds from Phase 21's
`Q=10⁶` proxy are consistent with small collision counts there).

## Appendix C. Sources

- Definitions/identities: `Phase15HDBridge.lean:44-95,108-116,170-176`
  (`admLeFour, ordFour, discLogFour, bigPrimeDivsFour, charSumFour,
  omegaFour, mainTermFour, mainFour, charSumFour_one`);
  `Phase24AvgChar.lean:35-39` (defect identity),
  `:282-342` (AvgCharHyp, HT-AD iff);
  `Phase25MV.lean:37-60,150-185` (MVHyp, chains);
  Phase 21 Parseval: `Phase21ErrorBridge.lean:167-170,195-323`.
- Strength audits: `research/phase23/PHASE23_HTAD_AUDIT.md` §§1–2;
  `research/phase24/PHASE24_AVGCHAR_AUDIT.md` §§1–3;
  `research/phase25/PHASE25_MV_AUDIT.md` §§3–4 (LS/BV shape mismatch,
  L²-below-diagonal);
  `research/phase25/PHASE25_MV_REDTEAM.md` §3 (MV-abs ratio `≍1`,
  MV-L2 heuristic-false, `sq_sum_le_card_mul_sum_sq` collision note).
- Data: `research/phase17/computational/phase17_hd_divergence2.json`
  (records, checkpoints, `factors_complete`);
  `research/phase21/computational/phase21_equidistribution_proxy.json`
  (`phi_median`, DevRatio checkpoints);
  `research/phase20/computational/phase20_reciprocal_attack.json`
  (adm density, `S` checkpoints).
- Lead draft (as read, untracked): `ProofGen/Erdos479/Phase26LSQ.lean`
  `:1-595` (see §8; single-file `lake env lean` exit 1).
- Mathlib (pinned): `Algebra/Order/Chebyshev.lean:143`
  (`sq_sum_le_card_mul_sum_sq`);
  `Algebra/Order/BigOperators/Ring/Finset.lean:171`
  (`Finset.sum_mul_sq_le_sq_mul_sq`);
  `NumberTheory/DirichletCharacter/Orthogonality.lean:82` (consumed
  via Phase 21/24 patterns).

*End of design.*
