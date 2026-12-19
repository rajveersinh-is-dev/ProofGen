# Phase 336 Final Report

**Module:** [`Phase336OrbitTwoNoGo.lean`](../../ProofGen/Erdos479/Phase336OrbitTwoNoGo.lean)

```lean
theorem not_orbitTwoLogFiveWeighted_two_pow (a : ℕ) :
    ¬ OrbitTwoLogFiveWeighted ((2 : ℤ) ^ a)
```
Composition of `not_orbitHRemainderTwo_two_pow` (`Phase284OrbitHRefuted.lean:42`) with
`orbitHRemainderTwo_of_orbitTwoLogFiveWeighted267` (`Phase267UniformSplit.lean:196`).

Records that the base-2 ℓ²-centre orbit route is dead at powers of two.  It says
nothing about the unrefuted `a = 4` wall `OrbitFourLogFive237` (a different
statistic: at `k = 2^a` the genuine H-centre is `N/ℓ`, not `N/ℓ²`).

Verification: single-file exit 0; full gate exit 0, 19410 jobs, zero `sorry`;
audit 27864 declarations, 0 non-standard. Erdős 479 remains OPEN.
