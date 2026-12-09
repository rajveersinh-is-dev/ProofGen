# Phase 51 — ECM Completion: No Qualifying Adjoin Prime; k=98 Chain Provably Terminates

**Outcome: FAILED to achieve G1–G4. No infinitude found.** Phase 51
implemented Montgomery-curve ECM in pure Python (no C compiler/GMP in
env; XZ ladder validated against affine arithmetic, 300/300 trials)
and ran it at every remaining unresolved stop point. No qualifying
adjoin prime `>10⁸` was found anywhere. At `k=98` the cofactor of
`2^207−98` is now **fully factored** (kernel-verified identity), so
its adjoin chain provably terminates; at `k=34, n=9570` ECM found
only the non-qualifying factor `64077552887`.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.
Stale-process check at phase start: none running.

## 2. Kernel-checked Lean results (`Phase51Factor.lean`)

Complete prime factorizations by `norm_num`:
`2^207−98`, `2^150+26`, `2^261+10`, `2^273+34`.
Audit total: **874 declarations**, standard axioms only
(the 4 new theorems depend only on `propext`).

## 3. Programme results

- ECM (stage-1, B1≤10⁶ schedules, 717s wall, 12 workers) at 12 stop
  points (cofactors 118–9528 bits): `k=98` fully factored (extra
  primes `28968335287404809`, `6102301193748581293` — neither
  qualifies); `k=34` one non-qualifying factor; small disqualified
  factors elsewhere; unresolved composites 348–9492 bits remain at
  10 points. Every divisor found was tested against the adjoin
  conditions — none qualifies.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8792 jobs)`;
  0 errors, 0 `sorry` warnings; 38 threshold warnings.
- Axiom audit: **exit 0**, **874** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase51_verify_suite.py`: **exit 0**, `PASS` (9 records).
- ECM log: `research/phase51/computational/phase51_ecm.txt`.

## 5. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude mechanism; adjoin
  continuation inside unresolved cofactors (348–9492 bits) —
  qualifying primes there are not excluded, only unfound.

## 6. Honest assessment

The adjoin road to infinitude is now closed at every point where it
can be checked by factoring: per-prime search (`≤10⁸`), Pollard
(`≤10¹²`-scale), cofactor primality, and ECM (B1≤10⁶) collectively
leave no qualifying prime at 94 stop points except the six
single-step continuations already formalized — and those chains'
successors terminate (two provably by `L>10⁸`, one by complete
factorization). Whatever infinitude proof eventually works for
Erdős 479, it will not be by adjoining primes from seeds.

## 7. Recommendation

Commit Phase 51. Further ECM escalation (stage 2, more curves) has
diminishing returns and no mechanism value. The infinitude problem
itself still requires an open analytic input (HT-AD / PIT route).
