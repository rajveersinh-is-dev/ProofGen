# Phase 48 — Infinitude Hunt: Mechanisms Tested and Refuted; 110 More Witnesses

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN; no
infinitude was found. Phase 48 (i) terminated 10 stale orphaned worker
processes, (ii) tested both candidate iteration mechanisms across the
whole census — T_k-orbit and prime adjoin — and refuted both as
unconditional mechanisms within searched bounds, (iii) located the
kernel direct-decide ceiling by binary search, and (iv) formalized
110 further witnesses (199 total in repo).

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Mechanism tests (why no infinitude)

- **T_k iteration** (`n ↦ 2^n − k`): tested on every census seed
  `n ≤ 20,000`. Works only at tiny seeds (44 instances, mostly
  `n ≤ 100`) and at trivial fixed points. The k=37 "orbit"
  `7 → 91 → 2^91−37` factors as `91·P` with `P` prime — a single
  adjoin step, not T_k propagation.
- **Prime adjoin** (`n ↦ n·p`, `p | 2^n−k`, `L | p−1`): 137 step-1
  instances with `p ≤ 1.1×10^6`; longest iterated chains 3 steps
  (`k=34`, `k=-26`, `k=-54`, `k=29`); all stop within the bound.
  Larger adjoin primes at stop points not excluded (factoring
  `2^n − k` there is the missing step), so `H_adjoin` stays open —
  but numerics give no unconditional mechanism.
- **Prime powers:** `Z_p`-limit argument ⇒ only `k = ±1` admits
  `p^e ∈ A(k)` for all `e` (recorded, not formalized).
- **Dirichlet generalization** of the `2^i` proof fails: mod-`p`
  forces `p | 2^c − k`, finite unless `2^c = k`.

## 3. Kernel-checked Lean results (`Phase48Seeds.lean`)

110 theorems by direct kernel `decide`: 36 hits in the extended band
`6,611,474 < n ≤ 16,297,953` (ceiling audit: pass at `16,297,953`,
fail at `17,009,517`, consistent with a `2^21`-byte numeral cap) plus
adjoin outputs/endpoints `≤ 16,297,953` not previously in the repo.

Audit total: **862 declarations**, standard axioms only.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8786 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **862** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase48_verify_suite.py`: **exit 0**, `PASS` (10 records, chains to Phase 17).
- Stale processes: 10 killed, verified 0 remaining before new invocations.

## 5. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude mechanism; adjoin continuation
  beyond prime bound `1.1×10^6` at chain stop points; the prime-power
  exclusion in Lean; PIT/ζ_K route (Phase 46).

## 6. Honest assessment

The hunt was worthwhile precisely because it was negative: T_k and
adjoin — the two elementary iteration ideas — are now tested across
the entire 746-hit census, not just folklore. Adjoin step-1 is common
(137 instances), which keeps `H_adjoin` plausible as a conjecture, but
chains consistently die within 3 steps at searchable primes, and no
propagation theorem is in sight. Infinitude for general `k` remains
exactly as hard as after Phase 47.

## 7. Recommendation

Commit Phase 48. Remaining finite options: ECM factoring at adjoin
stop points to test chain continuation beyond `1.1×10^6`; formalize
the prime-power exclusion. The infinitude problem itself still
requires one of the open analytic inputs (HT-AD / PIT route).
