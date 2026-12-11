# Phase 130 — SignedEquid Numerics at Scale (Gate G130: INCONCLUSIVE)

**Outcome: Gate G130 INCONCLUSIVE for k=6,10,18. Evidence only;
no Lean changes; Erdős 479 remains OPEN.**

Method: definitions identical to Phase 125; adm primes to p≤5000
(k=6:153, k=10:150, k=18:132); quick pass (trial≤10⁶, MR, Pollard
p−1, Brent) + sympy ECM stages 1+2 in subprocesses, breadth-first
by p; every included factorization parent-verified (product and
MR+BPSW primality); incomplete excluded from both sums, listed.
Runtime 1169.2s, exit 0, 0 inconsistencies; Phase-125 cross-check
exact; independent JSON recomputation clean (0 problems).

Results:
- ECM added **zero** new complete factorizations for k=6,10
  (216 chunks split cofactors in 30 hard records; remainders
  stayed composite). k=18: 7 quick completions (7/132), one hit.
- Complete prefixes: k=6: 8 primes ≤167, νSum=0, main=1.9685,
  ratio 0.000; k=10: 6 primes ≤107, νSum=1, main=1.4994,
  ratio 0.667; k=18: 6 primes ≤137, νSum=1, main=1.2530,
  ratio 0.798. All main<5 (toy range) → neither SUPPORTIVE
  (needs main≥5 prefix) nor HOSTILE (needs ≥2 checkpoints at
  ≥90% completeness with main≥10, ratios≤0.1).
- Restricted main_R(5000) ≤2.19 all k; Σ1/φ(d_p)≤5000 =
  1.132/2.164/1.193 — main≥10 almost certainly unreachable
  ≤5000 even complete (doubly-log growth), a structural ceiling
  on this evidence route with Python ECM.

Branch per roadmap: SignedEquid remains named hypothesis;
Phase 134 (second-moment attack) proceeds on the
supportive-leaning k=10/18 and warning k=6 evidence; no refutation.

Files: `computational/signed_equid130.py`, `.json`, `.txt`,
`signed_equid130_recompute.py`, `phase130_pm1_triage.py`,
`PHASE130_SIGNED_EQUID_EVIDENCE.md`, `phase130_verify_suite.py`.

## Verification evidence

- `phase130_verify_suite.py`: exit 0 PASS (13 checks; chains to
  Phase 131b suite; recomputation exit 0).
- No Lean changes: build/audit unchanged from Phase 131b
  (8994 jobs, 19645 declarations).

## Recommendation

Commit Phase 130 evidence. Next: Phase 132 sharp large sieve
(dual form) attempt — the missing input for BT/SignedEquid routes.
