# Phase 56 — Relative Kummer–Dedekind Lemma R Proved

**Outcome: FAILED to achieve G1–G4. No infinitude proved.** Phase 56
discharges gap G1 of the Phase 46 audit: the relative
Kummer–Dedekind step Lemma R is formalized over `R = 𝓞F`, `S = 𝓞E`
(relativizing Mathlib's ℤ-templates on top of the general
`KummerDedekind` equiv), with the number-field wrapper `lemmaR`.
Remaining on this route: the two-step splitting-characterization
assembly for `K_{m,n}` (audit §3.5 assembly, `splitCompletely ⟺
level` outside enlarged finite exceptions, using Lemma C1 to bound
conductor exceptions), the degree closed form G4–G8, PIT, and
continuation.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.
Stale-process check at phase start: none running.

## 2. Kernel-checked Lean results (new file `Phase56LemmaR.lean`)

- `quotSpanFactorEquiv`: double-quotient equiv
  `(R/I)[X]/(Q mod I) ≃+* S/(I·S, Q(x))` (relativized template).
- `span_map_aeval_isMaximal_liesOver`: the corresponding prime is
  maximal and lies over `I`.
- `inertiaDeg_span_aeval_eq_natDegree` (**relativized `f` formula**).
- `ramificationIdx_span_aeval_eq_multiplicity` (**relativized `e`
  formula**).
- `forall_eq_one_iff_forall_factors`: `∀𝔭∣I, e=f=1` iff every
  normalized factor of `minpoly mod I` has degree and multiplicity 1.
- `forall_factors_eq_one_iff_exists_root`: under separability and a
  primitive `N`-th root in `R/I`, that condition iff `ā` is an `N`-th
  power (via `X^N - ā = ∏ (X - ζ^i r)`).
- `lemmaR_generic`, `lemmaR` (**Lemma R**): for `α^N = a`, conductor
  coprime to `𝔓`, `p ∤ N`, `N ∣ p-1`, `f(𝔓/ℤ)=1`, `a ∉ 𝔓`:
  `(∀𝔭∣𝔓, e=f=1) ↔ ∃r ∈ 𝓞F/𝔓, r^N = ā`.

Audit total: **925 declarations**, standard axioms only.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8826 jobs)`;
  0 errors, 0 `sorry` warnings; 40 threshold warnings (kernel-checked).
- Axiom audit: **exit 0**, **925** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase56_verify_suite.py`: **exit 0**, `PASS` (chains to Phase 17).

## 4. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude mechanism; the
  `K_{m,n}` splitting characterization assembly (two Lemma R steps +
  tower `e`/`f` bookkeeping + §3.2/§3.3 cyclotomic inputs); the
  degree closed form; PIT; `ζ_K` continuation/nonvanishing.

## 5. Honest assessment

Lemma R was the single genuinely new algebraic lemma on the route
(Phase 46 audit verdict: the rest is Mathlib + Lemma C1, now both
available). The assembly to `splitCompletely (KMN m n k) p ↔ Level(p)`
outside enlarged finite exceptions (conductor norms from Lemma C1,
discriminant/different inputs, tower multiplicativity) is the next
itemized step (~100–150 lines by the audit estimate). PIT still needs
the analytic continuation input Mathlib lacks, so this route does not
by itself yield an infinitude.

## 6. Recommendation

Commit Phase 56. Next concrete steps: splitting assembly (§3.5) and
degree closed form G4–G8. In parallel, the continuation input
(Phase 44 roadmap (ii)) remains the deepest blocker.
