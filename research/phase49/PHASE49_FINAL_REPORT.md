# Phase 49 — Adjoin Continuation Beyond 1.1×10⁶: Three Continuations, Then Termination Within Bound

**Outcome: FAILED to achieve G1–G4. No infinitude found.** Phase 49
tested adjoin continuation beyond the Phase 48 prime bound
`1.1×10⁶` at every chain stop point: per-prime search to `10⁸`
(94 points) and primorial extraction of `2^n − k` with cofactor
primality (27 small points). Exactly three continuations exist above
the old bound; all are now kernel-verified in Lean. Every other stop
point has no adjoin prime `≤10⁸`, and the three new stop points also
terminate within bound (two rigorously, via `L > 10⁸`).

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.
Stale-process check at phase start: none running (Phase 48 cleanup held).

## 2. Kernel-checked Lean results (`Phase49Adjoin.lean`)

Via `adjoin_coprime_of_dvd` (hypotheses by kernel `decide` on `ZMod`
powers; no primality proof of the adjoined factor needed):
- `5629636791 = 207·27196313 ∈ A 98` — continuation prime found at
  bound `10⁸` (invisible at `1.1×10⁶`).
- `2475880078570760549798248411 = 91·27207473390887478569211521 ∈ A 37`
  — cofactor prime `P` of `2^91−37 = 7·13·P`.
- `4398046511082 = 42·104715393121 ∈ A 22` — cofactor prime of
  `2^42−22` after removing factors `≤10⁸`.

Audit total: **865 declarations**, standard axioms only.

## 3. Programme results

- **Per-prime search to `10⁸`** (94 stop points): exactly 1 continuation
  (the `k=98` prime above).
- **Primorial extraction** (27 points, factors `≤10⁸` removed,
  cofactor tested): 2 cofactor-prime continuations (`k=37`, `k=22`);
  `k=98` cofactor 179-bit composite after its R1 prime; all other
  cofactors composite with prime factors `>10⁸` (e.g. `k=34, n=9570`:
  small factors `{2,3,5,11,29,107,223,22271}`, 9528-bit cofactor).
  Continuation inside those cofactors is **not excluded** — factoring
  them is infeasible here.
- **Next stops:** `k=98` at `5629636791` has `L=13,598,156`, no adjoin
  prime `≤10⁸`; `k=37` and `k=22` next stops have `L > 10⁸`, so no
  adjoin prime `≤10⁸` can exist there at all.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8788 jobs)`;
  0 errors, 0 `sorry` warnings; 33 threshold warnings (kernel-checked).
- Axiom audit: **exit 0**, **865** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase49_verify_suite.py`: **exit 0**, `PASS` (10 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude mechanism; adjoin continuation
  inside composite cofactors `>10⁸` (24 small stop points unfactored
  there); primality of the adjoined cofactors in Lean (not needed —
  `adjoin_coprime_of_dvd` has no primality hypothesis).

## 6. Honest assessment

Answering the reviewer's question directly: chains **genuinely
terminate within prime bound `10⁸`** almost everywhere — only 3 of 94
stop points continue, each by exactly one step, and their successors
terminate too (two provably within bound via `L > 10⁸`). Beyond
`10⁸`, termination is *undetermined* at the 24 points with composite
cofactors: a qualifying prime factor could hide there, but finding it
means factoring up to 9528-bit cofactors, and even success would give
one more step, not a mechanism. Adjoin remains a hypothesis
(`H_adjoin`), now with much sharper numerical boundaries.

## 7. Recommendation

Commit Phase 49. Optional finite follow-up: ECM/Pollard on the
smaller composite cofactors (146–600 bits) to extend the bound.
Infinitude itself still requires an open analytic input.
