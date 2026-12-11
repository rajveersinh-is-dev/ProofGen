# Phase 125 — SignedEquid Numerical Evidence (k=6,10) [evidence only]

**Outcome: INCONCLUSIVE (honest). No proof attempted; no Lean
changes.** Exact restricted sums (incomplete factorizations
excluded from both νSum and main, listed in JSON):

- k=6: 11/32 adm primes ≤800 fully factored (8 quick, 3 ECM);
  restricted νSum = 0, main = 2.1804709883156033, ratio 0.000 at
  every checkpoint; complete prefix X≤200: 8 primes, νSum=0,
  main=1.97 expected hits ≈2 — small-X warning sign only.
- k=10: 11/31 factored (7 quick, 4 ECM); restricted ratio
  0.60–1.00 (νSum_R=1, single hit at p=13; complete prefix
  X≤100 ratio 0.694) — weakly supportive of SignedEquid.
- Exactly one hit across all 22 included primes; main_R ≤2.2,
  so HTAD's o(main) is unassessable at this range.
- Feasibility ceiling documented: pure-Python exact factoring
  reaches ~1/3 of adm primes ≤800 in ~8 minutes.

Files: `computational/signed_equid_evidence.py` (+JSON/TXT),
`PHASE125_SIGNED_EQUID_EVIDENCE.md`. Run: 478.8s, exit 0,
self-tests PASS, factorizations parent-verified + sympy
cross-checked for p≤71.

Erdős 479 remains OPEN. Weak hypotheses
(UniformSplitPlusOne, AbcPow10, SignedEquidHypFour) unchanged.
