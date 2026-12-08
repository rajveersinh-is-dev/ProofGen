# Phase 24 — Averaged Character-Sum Form of HT-AD + k=36 Census: Final Report

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 24
proved HT-AD is *equivalent* to an explicit averaged first-moment
character-sum hypothesis (both tracks, in Lean), pinpointing the analytic
content exactly, and exhausted the k=36 seed box at two certified seeds.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase24AvgChar.lean`, 13 theorems)

1. `nu*_sub_mainTerm*_eq` (+ negated Four form): per-prime identity
   `(ν−main:ℂ) = φ⁻¹Σ_{χ≠1}χ(a⁻¹)T_χ`, extracted from Phase 15/16 proofs.
2. `AvgCharSum*`, `AvgCharHyp*` definitions.
3. `cast_nuSum*_sub_main*_eq`: summed identities.
4. `HTAD*_iff_AvgCharHyp*`: **equivalence** (no Main→∞ needed).
5. `AvgCharHyp*_of_isLittleO_err`: err=o ⟹ AvgCharHyp.
6. Complete AvgChar chains both tracks.
7. Witnesses `1738, 21338 ∈ A 36` (21338 new; self-log route — direct
   `decide` exceeds kernel recursion at n=21338, documented).

Audit total: **515 declarations**, standard axioms only.

## 3. Programme results (3 subagents)

- **S2 AvgChar audit:** AVGCHAR ≡ HT-AD on paper (matches Lean);
  strictly weaker than err=o as input (countermodel separates);
  pointwise GRH summed over χ gives ≍X√log X vs Main≍polyloglog —
  useless; both χ-cancellation (~√φ) and p-cancellation (~√π(P_k))
  essential; standard large sieve has wrong support/moment.
  Mathlib: large sieve/BV/Pólya–Vinogradov 0 hits.
- **S1 k=36 census:** exactly 2 certified seeds in complete box
  (p≤10⁶, q≤10⁷; 21M-test sub-box completeness, 0 mismatches;
  counts/S cross-validated vs Phase 20 exactly). Density 6.4·10⁻⁵.
- **S3 equivalence red team:** sign/direction + summed identity
  [CONFIRMED] (`χ(a⁻¹)`, toy discriminator vs wrong-direction χ(a));
  ℝ↔ℂ IsLittleO transfer [CONFIRMED]; AvgChar strictly weaker than err=o
  abstractly [CONFIRMED; SCOPE ERROR for actual data — repackaging of
  HT-AD, no analytic weakening]; k=36 pair route [CONFIRMED — adopted for
  21338; direct decide has soft wall ~10⁶, hard wall at hunt scale].
  Top risk flagged: equivalence is content-free repackaging — AvgCharHyp
  retains all of HT-AD's difficulty (labeled as such here).

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8326 jobs)`.
- Axiom audit: **exit 0**, **515** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase24_verify_suite.py`: **exit 0**, `PASS` (18 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; abc; reciprocal divergence; HT-AD/AvgCharHyp;
  eventual ω₂ (general k); any seed iteration at −3 or 36.

## 6. Honest assessment

The analytic bottleneck is now stated in its sharpest equivalent forms:
HT-AD ⟺ AvgCharHyp (averaged first-moment cancellation across χ and p).
Every stronger-looking input (err=o, pointwise GRH) is either false or
insufficient by explicit computation; every weaker structural input is
proved insufficient (Phase 22 S3 countermodel). Finite-seed boxes at the
two best targets are exhausted (6 seeds at −3, 2 at 36, all certified in
Lean). Remaining progress needs new analytic mathematics, not packaging.

## 7. Recommendation

Next: commit Phase 24 (+S3 follow-up); then either (1) attack the
averaged first-moment bound via large-sieve-type hypotheses stated
explicitly (AvgCharHyp from a stated mean-value hypothesis — one more
conditional layer, honestly labeled), or (2) widen census to a target
with different structure (odd k=27 base-2, or k=6 base-4) to test
whether seed scarcity is universal.
