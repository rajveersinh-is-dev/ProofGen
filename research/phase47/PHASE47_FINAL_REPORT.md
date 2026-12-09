# Phase 47 — 51 New Kernel-Verified Seed Witnesses from Direct Census

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 47
(when asked to "try other methods" and produce a result) ran a complete
direct census and kernel-verified 51 new witnesses — the largest seed
batch formalized in this project to date.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.
No infinitude is proved for any `k`.

## 2. Kernel-checked Lean results (`Phase47Seeds.lean`)

51 theorems, each an explicit element `n ∈ A k` with factorization and
self-log pair `(p, a)` recorded in its docstring:

- Probe witnesses: `3763, 1803962 ∈ A 12`; `1010 ∈ A 14`; `2951 ∈ A 20`.
- 47 batch witnesses, one per newly covered `k` (negative:
  `-70,-66,-62,-58,-54,-50,-46,-42,-38,-26,-22,-19,-17,-15,-14,-10,-9,-5`;
  positive: `15,19,26,28,30,31,34,35,38,39,41,43,45,47,49,50,52,54,56,58,60,62,66,78,82,86,90,94,98`).
- Proofs: Phase 11 `selfLog_mem_A` / `selfLog_two_mul_mem_A`; large
  exponents by raised `maxRecDepth` kernel `decide`; `2817889 ∈ A (-62)`
  by `ZMod 41` exponent reduction.

Audit total: **714 declarations**, standard axioms only.

## 3. Programme results

- **S1 census:** 87 values of `k` scanned exhaustively to
  `NMAX = 20,000,000` / `24,486,223` (478s, 12 cores); **746 hits**,
  all re-verified + factored; validation sets (`k = 36, -3, 6, 18`)
  fully recovered; 98 NEW hits with `n > 3M`.
- Extraction: 138 self-log pair candidates; already-formalized hits
  excluded (`k = 5, 11, 21`, and earlier-phase seeds).
- **S2 verification-route audit:** not delivered at commit time
  (pending); formalization used only established Phase 11 routes.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8782 jobs)`;
  0 errors, 0 `sorry` warnings; 30 `exponentiation.threshold`
  elaborator warnings (kernel-checked proof terms).
- Axiom audit: **exit 0**, **714** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase47_verify_suite.py`: **exit 0**, `PASS` (15 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any `k`; infinitude/multiplicity beyond the single
  explicit element per theorem; iteration closure from these seeds;
  the 98 large census hits (Python data only); PIT/ζ_K route (Phase 46).

## 6. Honest assessment

This is real, verified progress of a finite kind: the seed inventory now
covers 50 values of `k` with kernel-checked nontrivial elements, and the
census (746 hits with factorizations) is a reusable dataset. It does not
move the infinitude problem: Phase 33 showed adjoin chains from seeds
have length 0 at the previously audited seeds, and the analytic routes
(HT-AD / sector density / PIT) remain exactly as open as after Phase 46.

## 7. Recommendation

Next: commit Phase 47; integrate S2 audit if delivered. Further finite
work (optional): structured formalization of the large pair-shaped census
hits and an adjoin-iteration audit at the 51 new seeds. The infinitude
problem itself still requires one of the open analytic inputs.
