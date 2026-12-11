# Phase 129 — Tail Counting (Roadmap Phase 129)

**Outcome: Gate G129 PASSED (tail). No unconditional infinitude proved.**

New file `Phase129TailCount.lean` (24 theorems):
- Cyclotomic exact-order bound: `ord_p(a)=d ⇒ p ∣ Φ_d(a)`
  (no p∤d hypothesis needed), `|Φ_d(a)| ≤ (|a|+1)^{φ(d)}`
  (a≥2), hence `#{p : ord_p(a)=d} ≤ φ(d)·(log₂(|a|+1)+1)`;
  for a=4: `≤ 3φ(d)` uniform in X. Sharpens Phase 42's `d`.
- Via Phase 128 characterization: per-level split bounds
  (`≤ 2+3(X/(2ℓ)+1)²` for M4; `≤2` when 2ℓ>X).
- Summed tail (multiplicity one for ℓ>√X via
  `s_p=(p−1)/ord_p(a)`): headline `tailSum_badFour_le_eps` —
  for k∉{0,±1}, ∀ε>0 eventually
  `∑_{prime ℓ>√X·log X} badFour k X ℓ ≤ ε·π(X)`.

Scope honesty: `UBAveragedHypFour` sums only ℓ≤√X·log X, so
this discharges the *tail complement* (Phase 41/42 union form
now also in summed form); the intermediate range
y₀<ℓ≤√X·log X remains inside the named hypothesis — exactly
the G129 partial-discharge outcome. Walls unchanged:
UniformSplitPlusOne/UBAveraged (intermediate range), AbcPow10,
SignedEquidHypFour.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8990 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **19629** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase129_verify_suite.py`: **exit 0**, `PASS` (30 checks).

## Recommendation

Commit Phase 129. Next: Phase 130 (SignedEquid numerics at scale, Gate G130).
