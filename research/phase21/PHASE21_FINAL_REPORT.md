# Phase 21 — Error Clause Assault + Base-2 Routes + Commit: Final Report

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 21
proved the per-prime error barrier in Lean, assembled the complete
conditional chains (exactly three named open inputs, base 4), found no
general non-primorial base-2 argument, and committed Phases 9–20.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (new module `Phase21ErrorBridge.lean`)

1. `errFour_le_totient_mul_mainTermFour` — per-prime
   `err ≤ (φ(d_p)−1)·main`, sharp at ω=1. The `err ≤ main/2` clause cannot
   be proved prime-by-prime; it is averaged equidistribution.
2. `solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_isLittleO_errFour`
   — even `k≠0`: abc + `Σ_{P_k}1/p=∞` + `err=o(main)` ⟹ `(solutionSet k).Infinite`.
3. `solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_isLittleO_errTwo`
   — base-2 analogue, ω₂ input explicit.
4. `sqrt_mainTermFour_sub_sq_le_errFour` — **Parseval lower bound**
   `err ≥ √(main − main²)` (formalized this phase). Since `main_p ≪ 1`
   typically, `err_p ≥ √main_p ≫ main_p/2`: **the literal
   `err ≤ main/2` clause of `HDPrimeHalf` is heuristically false**
   (S1/S3; averaged falsity not rigorously proved — exceptional
   small-φ/large-ω main weight uncontrolled). The plausible repair is the
   signed clause below.
5. `solutionSet_infinite_of_tendsto_nuSumFour` (+ supply bridge) —
   **νSum→∞ alone ⟹ infinite** (even k), no error hypothesis. Signed
   equidistribution replaces the false err clause.
6. **Base-2 Bang classes** (`Phase21Base2Bang.lean`, unconditional):
   `omegaTwo_pos_eventually_neg_two_pow` (k=−2^m) and
   `omegaTwo_pos_eventually_two_pow_even` (k=2^m, m even) — eventual
   `ω₂ ≥ 1` with no abc, via the project's Bang lemmas. (These k are in
   already-solved families; value = template + barrier map. m odd needs
   Stewart-strength F8, open.)

Audit total: **474 declarations**, standard axioms only.

## 3. Programme results (3 subagents)

- **S1 error audit:** verdict **FALSE-per-prime / averaged OPEN** —
  certified examples (k=14,p=11 ratio 3); Parseval obstruction
  `err≤main/2 ⟹ ω≥(4/5)φ`; Cauchy–Schwarz loses √φ; needed input is
  Hooley-type equidistribution in varying moduli. Weakening Errδ (any
  fixed δ>0) suffices logically. GRH/zero-free/Pólya–Vinogradov/
  large-sieve/BV/Chebotarev all absent from Mathlib.
- **S2 base-2 routes:** Bang classes **PROVED** (k=−2^m p≥2m, p≠m+3;
  k=2^m m even p>2m−1; k=1) — formalized in §2.6 above. k=2^m m odd:
  **REFUTED for Bang-only** (smooth counterexamples k=2,p=13), needs
  Stewart-type F8 (quoted, unverified). General k: **OPEN** (LTE
  cancellation refutes valuation counting; S-unit wrong shape).
- **S3 equidistribution audit + proxy:** Mathlib lacks Chebotarev, GRH
  (not even defined for Dirichlet), zero-free regions, BV, explicit
  formula. Proxy (X=10⁵): deviation/main ratios 0.42–1.61, L²-ratios
  5.8–8.3 — lower-bound only. Key inequality `err_p ≥ √(main−main²)`
  (now formalized, §2.4) makes the literal err½ clause heuristically
  false; GRH would **not** imply it (wrong shape). Signed repair
  proposed — formalized in §2.5.

## 4. Commits

- **`eef260a`** on `erdos-479-phase9`: Phases 9–20 (+ Phase 21 Lean part 1
  and baseline/verification reports), 244 files. Excluded by design: >1 MB
  regenerable JSON data (generating scripts included; data remain on disk)
  and the unrelated untracked Conjecture 84 files (untouched).
- Follow-up commit (this phase): Phase 21 completion — Parseval bound,
  signed repair, base-2 Bang classes, S1–S3 reports, governance reports.

## 5. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8320 jobs)`.
- Axiom audit: **exit 0**, **474** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase21_verify_suite.py`: **exit 0**, `PASS` (11 records).
- `git log`: `eef260a` on top of `1b954d1`.

## 6. WHAT IS NOT PROVED

- Erdős 479 for any `k`; abc; reciprocal-prime divergence; signed
  equidistribution (νSum→∞); base-2 non-smoothness for general k
  (Bang classes §2.6 excepted); master supply. The literal
  `err ≤ main/2` clause is heuristically false (averaged falsity not
  rigourously proved).

## 7. Honest assessment

After Phase 21 the project has a complete, kernel-checked conditional
proof skeleton whose only gaps are named analytic inputs of
major-open-problem strength, plus a proved map of which shortcuts
(per-prime error bounds, primorial base-2, fixed-AP divergence,
small-order subsequence, literal err½) do not work — the last now with a
formalized Parseval obstruction and a signed repair that bypasses it.
That is the sharpest honest frontier available without new mathematics —
and it is not a solution to Erdős 479.

## 8. Recommendation

Next: (1) commit the remaining Phase 21 reports; (2) choose the next
frontier: GRH-conditional error clause (formalize `GRH ⇒ err=o(main)` under
an explicit GRH hypothesis), or a finite-seed hunt at the best-supported
target (k=−3) accepting conditional-on-supply statements. Either is a new
phase; neither should repeat Phases 15–21 packaging.
