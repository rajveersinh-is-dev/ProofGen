# Phase 308 Final Report

**Module:** [`Phase308BadSetCensus.lean`](../../ProofGen/Erdos479/Phase308BadSetCensus.lean)
**Plan:** signed-`k = 4` cycle (exact census at 73).

## What was done

```lean
theorem badSetFour257_seventyThree :
    badSetFour257 73 = {3, 5, 13, 17, 31, 43, 73}
```

Proof: `signedFourFiniteCheck252_proved` (`Phase252:1377`) classifies
`SignedFourThreshold251` up to 73 against `SignedFourBadUpTo73252 = {3,5,13,17,31,43,73}`;
`mem_badSetFour257` (`Phase257:67`) converts threshold failure to bad-set membership,
and `mem_admissibleFourPrimes_four237` reduces admissibility at `k = 4` to
`p.Prime ∧ 2 < p`.  No per-prime main-term rewrites were needed.

## Verification

- Single-file: `lake env lean` exit 0, no warnings; marker scan 0 hits.
- Full gate (with Phase 307): `lake build` exit 0, 19352 jobs, zero `sorry` warnings.
- Axiom audit: 27801 declarations, 0 non-standard; standard axioms only.

## Remaining obligations

A finite census up to 73 only: it does not prove the bad set is finite. Erdős 479 remains OPEN.
