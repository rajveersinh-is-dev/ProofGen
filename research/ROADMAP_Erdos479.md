# Roadmap — Erdős 479: next phases with decision gates

> **SUPERSEDED (banner added 2026-12-18).** This roadmap is the historical plan
> written at post-Phase 127 (`c77bc93`). Phases 128–271 were executed under it
> with divergences in numbering and content (several planned walls were proved
> unconditional, corrected, or refuted along the way — see the phase records).
> For the current state use [`../erdos-479-research/STATUS.md`](../erdos-479-research/STATUS.md)
> (latest: Phase 271, Erdős 479 still OPEN) and the per-phase records in this
> directory. The text below is preserved unchanged as the planning record.

**State at planning time (HEAD `c77bc93`, post-Phase 127 consolidation):**
degree formula proved (all m,n); ideal counting ⇒ PIT proved;
weakened master reduction proved: finite checks (`HrAll`,
`DeltaBasePosFour`, discharged at 137 values) +
`UniformSplitPlusOneHypFour` + `AbcPow10` + `SignedEquidHypFour`
⟹ `(A k).Infinite`. Build 8986 jobs, 19590 declarations,
0 non-standard axioms. Erdős 479 **OPEN**.

Each phase below ends in a gate. **Progress** = a proved theorem
with strictly weaker hypotheses, or a discharged hypothesis.
Anything else is recorded as evidence/negative result, not progress.

---

## Phase 128 — Split characterization (elementary bridge)

Formalize, outside Phase 97 exception sets:
`p` splits completely in `M4 ℓ k` (resp. `Mk ℓ k`) ⟺
`2ℓ ∣ p−1 ∧ 4^{(p−1)/(2ℓ)} ≡ 1 (mod p)` (resp. `k^{(p−1)/(2ℓ)} ≡ 1`),
via `orderOf_dvd_iff_pow_eq_one`.
- **Gate G128:** characterization proved?
  - YES → Phase 129.
  - NO (exception bookkeeping blocks) → reuse Phase 97 bridges
    verbatim (`card_bad4SetFour'_le` form); do not start B2
    without an elementary split predicate.

## Phase 129 — Small-order tail counting

Prove `#{p ≤ X : ord_p(a) = d} ≪ φ(d)` (via `p ∣ Φ_d(a)`,
`ω(|Φ_d(a)|)` bounds) and the resulting tail estimate:
levels ℓ ≳ √X·log X contribute `o(π(X))` to `UBAveragedHypFour`.
- **Gate G129:**
  - YES → `UBAveragedHypFour` reduces to the intermediate range
    `y₀ < ℓ ≲ √X·log X` only. Record as partial discharge (tail).
    → Phase 130.
  - NO (Φ_d divisor bound too weak) → keep tail inside the named
    hypothesis; record the exact bound obtained. → Phase 130.

## Phase 130 — SignedEquid numerics at scale (gate for Wall 2)

GMP/ECM factoring of `4^p − k` for admissible p ≤ 10⁴ (k = 6, 10,
plus 18 if feasible). Track `νSum(X)/main(X)` trajectories.
- **Gate G130:**
  - Ratio trends **≥ 1/2** (or stabilizes > 0) → SignedEquid plausible
    → Phase 134 (second-moment attack).
  - Ratio trends **→ 0** for a k → SignedEquid likely **false** for
    that k → abandon Signed route for that k; test 2–3 more k;
    if all trend to 0, record refutation-in-evidence and pivot
    Wall 2 to a direct `νSum → ∞` lower-bound route (Phase 134b)
    or accept Signed as a permanent named hypothesis.
  - Inconclusive again → cap numerics here; carry both branches
    into Phase 134 planning.

## Phase 131 — Large sieve infrastructure (the big lever)

Formalize a large-sieve / Dirichlet-polynomial mean-value bound
in Lean (absent from Mathlib), scoped first to what Phases 132+
actually consume.
- **Gate G131:**
  - Feasible within one phase → Phase 132.
  - Too large → **fallback:** name it (`LargeSieveHyp`-style
    hypothesis in standard form) and proceed conditionally;
    record the missing infrastructure precisely. → Phase 133.

## Phase 132 — Brun–Titchmarsh, uniform in modulus

`π(X; 2ℓ, 1) ≪ X/(φ(2ℓ)·log X)` uniform for `2ℓ ≤ X^{1−δ}`,
from Phase 131 (or from the named fallback hypothesis).
- **Gate G132:**
  - Proved/nameable → Phase 133 (note: BT alone is one factor ℓ
    short of UniformSplit; it serves the AP part only).
  - Blocked → UniformSplitPlusOne stays fully named; skip to 136.

## Phase 133 — Averaged Chebotarev implication

Formalize the Hooley-style averaging identity and prove:
`UBAveragedHypFour k` **from** [GRH for `ζ_{M4 ℓ k}`, `ζ_{Mk ℓ k}`
∀ℓ **plus** an explicit family-averaging hypothesis in the
ℓ-aspect], with the Phase 129 tail already discharged.
- **Gate G133:**
  - GRH + averaging provable implication → Wall 1 replaced by
    cleaner standard-shaped named hypotheses → Phase 136.
  - Averaging step resists → name `AveragedChebotarevHyp k`
    directly (the weakest sufficient form, cf. Phase 124 scout)
    and prove `AveragedChebotarevHyp ⟹ UBAveragedHypFour`.
    Either way Wall 1 ends as named hypothesis/hypotheses;
    unconditional discharge is **not** expected here.

## Phase 134 — SignedEquid attack (branch on G130)

- **Branch A (numerics supportive):** second-moment method.
  Bound `Σ_p Σ_χ |T_p(χ)|²` via large-sieve (Phase 131) and
  extract `νSum ≥ main/2` eventually. Watch the Phase 26
  Cauchy–Schwarz loss (√N_X) — if it cannot be beaten,
  → Branch B.
- **Branch B (numerics hostile or CS loss fatal):** direct
  lower-bound route — Paley–Zygmund/second-moment on `ν_p`
  itself to get `νSum → ∞` without equidistribution.
  - If even that fails → SignedEquid remains named (status quo).
- **Gate G134:** SignedEquid discharged / reduced to large-sieve
  hypothesis / remains named. All outcomes feed Phase 136.

## Phase 135 — AbcPow10 bypass search (parallelizable anytime)

For specific k, prove `ωFour k p > 0` eventually unconditionally
(Zsigmondy-type primitive prime divisors of `4^p − k` with
`q > p` and `q ∤ d_p`), or prove none exists by the known
barriers. 
- **Gate G135:** bypass found for a family → abc removed for
  that family in Phase 136. Else `AbcPow10` stays named
  (expected outcome; abc has no unconditional substitute known).

## Phase 136 — Assembly v2

Rebuild the master theorem on whatever Phases 128–135 produced:
tail discharged (129), averaged-Chebotarev form (133),
Signed/second-moment form (134), abc status (135).
- Output: weakest proved implication chain to date, with the
  surviving named hypotheses listed exactly. New corollaries
  only for k-values whose finite checks are already in tree.

## Phase 137 — General-k finite side (optional, independent)

Classify exactly when `HrAll k` holds (odd part not `p^e`, e≥3;
with val∈{1,2} witness) and prove `DeltaBasePosFour` for a
parametric family — replacing 137 numeric instances by theorems
with hypotheses on k. Independent of Walls 1–3; do any time.

## Phase 138 — Terminal consolidation

Final independent audit; write the definitive status document:
either (a) **Erdős 479 proved** for the covered k (only if every
wall above actually discharged — assessed unlikely before 138),
or (b) **conditional terminal form**: infinitude modulo the
surviving named hypotheses (expected: averaged Chebotarev/GRH
package + SignedEquid-or-its-replacement + AbcPow10), with all
closed routes documented. Stop or continue per user decision.

---

## Decision tree (summary)

```
128 split char ──► 129 tail counting ──► 133 averaged Chebotarev ──┐
                     │                    ▲                        │
                     └──► 131 large sieve ┘ (fallback: named)      │
130 numerics ──G130──► 134 second moment ──► (or 134b lower bound) ─┤
135 abc bypass (parallel) ─────────────────────────────────────────┤
137 general finite side (parallel, optional) ──────────────────────┤
                                                                   ▼
136 assembly v2 ──► 138 terminal: PROVED or conditional-optimal ──► STOP
```

**Honest expectation:** Phases 128–130, 135 give partial/provable
fragments and evidence; 131–134 are multi-month formalization
projects whose unconditional success is unlikely; the terminal
state (138b) — a clean conditional theorem on standard-named
conjectures — is the realistic best outcome. Any phase claiming
more must show the discharged hypothesis explicitly.

## Post-Phase-154 roadmap (written 2026-12-11, after Phase 154 audit PASS)

State: build 9172 jobs, audit 20537 declarations. Erdos 479 OPEN.
Terminal reduction (Phase 141) needs AveragedChebotarevHypFour +
AbcPow10 + SecondMomentHypFour. The zeta program below feeds the
analytic inputs (BT/Type-II/Mertens) but does NOT by itself discharge
AveragedChebotarev (KMN-field Chebotarev), SecondMoment, or abc;
the roadmap keeps those gates explicit.

### Track Z (zeta inputs)
- Phase 155 (selected): entire G=(z-1)zeta(z) via Mathlib
  riemannZeta_1; a priori polynomial bound for G on [1,2] via FE
  reflection to [-1,0] (Phase 152) + Gamma-cos shift lemma for
  Re in [-1,0] (split [3/2,2] by series, |t|<=2 by compactness);
  localized Hadamard interpolation with DISTINCT boundary constants
  on [1,2] (Gaussian damping supplies BddAbove; Phase 154 pattern)
  giving zeta(1+delta+it) << (log|t|)^{1-delta} type bound.
  ZFR width improvement assembled honestly from the result
  (target (log)^{-9} via Phase 151 MV assembly if quantifiers fit;
  sharp 1/log not promised).
- Phase 156 (gate): derivative/MV bound near Re=1 from Phase 155
  interpolation (Cauchy on discs staying in Re>1), or sigma-dependent
  interpolation on [0,1] if 155 stalls. Gate: explicit D(t) bound.
- Phase 157 (gate): quantitative Mertens rate by contour shift
  (needs ZFR width + zeta'/zeta bounds on shifted contour;
  width (log T)^{-9} suffices for rate exp(-c (log x)^{1/10})
  after T optimization, per classical contour-shift bookkeeping).
- Phase 158 (gate): uniform Brun-Titchmarsh assembly from
  Vaughan (135) + Type-II epsilon-form (149) + quantitative
  Mertens (157). Gate: explicit uniform bound or pinpointed gap.

### Track T (terminal hypotheses, parallel gates)
- AveragedChebotarevHypFour: attempt discharge via Hooley-type
  averaging once uniform BT (158) exists; expected hard gate
  (KMN Chebotarev beyond cyclotomic BT). If blocked, keep named.
- SecondMomentHypFour: attack via Phase 138 reduction converse /
  equidistribution inputs; independent of Track Z.
- AbcPow10: no known route except k=4^a bypass (already-known
  family). Keep named; do not claim.

### Standing rules
- Honest tiers per phase (A/B/C); conditional results name hyps.
- Full lake build + axiom audit after final edit of each phase;
  independent auditor PASS before next phase.
- Stop condition: a gate requiring Mathlib-absent deep input
  (uniform effective Chebotarev for KMN, abc) is recorded as
  blocked, not relabelled as progress.

### Roadmap state update (2026-12-12, after Phase 175)
- G2 conductor grouping: CLOSED (Phase 174, tier A).
- G3 pi<->psi conversion: components only (Phase 175, tier C+);
  completion in Phase 176.
- G1 psi-rate: contour route at beta=5/8 CLOSED with proved
  obstruction (Phase 173); needs sharp 1/log zero-free width
  (open, classical-hard).
- Uniform BT: conditional (Phase 164); single-modulus mean open.
- Terminal package (Phase 171): KMNCharRemainder169 +
  SignedEquidHypFour + AbcPow10 (+ finite side).

### Wall-1 state update (2026-12-12, after Phase 184)
PROVED: N(T) << T log T (Jensen at disc R); exact zeroCount182;
circle argument principle (factored); BC log-derivative lemma
(zero-free); divisor/factorization bridge zeta=(z-rho)^m h on
isolation discs; principal part Re(zeta'/zeta) >= 1/(sigma-beta)
- K log^2 near zeros (given isolation + left bound); right-half
-zeta'/zeta bound; exact functional-equation identity; digamma
polynomial bound (exponent 9).
NAMED OPEN INPUTS: LocalZeroCountHyp184 (multiplicity-aware local
zero count), LeftLogDerivHyp182 (||zeta'/zeta|| on 0<Re<=1 off
zeros), digamma log asymptotics (third-slot bound).
CORRECTED: Phase 182 LocalZeroCountHyp182 was inconsistent;
Phase 179 PerronRect literal gap delta>1/2; Phase 167 SecondMoment
false in good regime; Phase 134 AveragedChebotarev main term wrong.
Next: Phase 185 sharp assembly from the three named inputs;
digamma log attempt.

### Wall-1 MILESTONE (2026-12-13): OVERCOME
Phase 219 proved unconditionally: exists c2>0, SharpWidth173 c2
(zeta(s) != 0 for |Im s|>=2, Re s >= 1 - c2/log(|Im s|+2)) --
the classical 1/log zero-free region -- via ZeroPrincipalPartLog219
(K log principal part) + ReLogDerivBound183 from the Phase
196/197 internal O(log) estimates, assembled by Phase 185 code.
Commit 54ea17a. Remaining downstream: psiRate173 norm bounds;
compact |Im|<2 strip; terminal package inputs (KMNCharRemainder,
SignedEquid, PPowHyp219).
