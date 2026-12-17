# Phase 124 — Self-Recursion Ledger (Weakened Master)

Labels: [PROVED-LEAN | OPEN-HYP].

## Step R0 — Scouts

[DATA] Lit scout: UniformSplit beyond GRH-Chebotarev in top range;
HTAD not GRH-implied; weakest sufficient forms = UBAveraged/+1,
Signed, AbcPow10. Mathlib scout: all analytic inputs absent;
Selberg sieve framework only candidate.

## Step R1 — +1 form suffices

[PROVED-LEAN] `UBAveragedHypFour_of_uniformSplitPlusOneHypFour`
(CE=6+ω(k) absorbs the two +1s; Phase 98 assembly adapted).

## Step R2 — Signed + AbcPow10 chain

[PROVED-LEAN] `tendsto_mainFour_of_abcPow10_...`;
`A_infinite_of_UBAvg_abcPow10_signed_of_sectorSplit`.

## Step R3 — Weakened master

[PROVED-LEAN] `A_infinite_of_uniformSplitPlusOne_abcPow10_signed`
+ strong⇒weak assembly + k=6,10 weak corollaries.
[OPEN-HYP] UniformSplitPlusOne, AbcPow10, SignedEquidHypFour.

## Fixpoint

Strictly weaker reduction complete. Remaining: the three weak
hypotheses (Phase 125 options: sieve instantiation toward
UBAveraged; computational SignedEquid evidence; construction route).
No unconditional claim; Erdős 479 open.
