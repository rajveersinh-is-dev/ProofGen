# Phase 15 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`; equivalently the master supply
(unbounded admissible `p` with a divisor of `4^p − k` resp. `2^p − k` in the discrete-log
class). **Status: OPEN.** No `k` solved; G1–G4 not achieved.

## 2. Exact missing statements

1. **Master supply** for any fixed `k` (even base-4 and odd base-2 forms now both have
   exact dictionaries; existence is open in both).
2. **`HDPrimeHalf`**: `mainFour k → ∞` and eventually
   `errSumFour k X ≤ (1/2)·mainFour k X`. Both clauses open. Sufficient routes
   (`ω(p) ≥ 1` eventually, `Σ_{P_k} 1/φ(d_p) = ∞`) are also open; the Phase 12 form
   without `Main → ∞` is insufficient (S3 abstract countermodel).
3. **Nested tower supply**: at each step a prime divisor `r ∣ 2^n − k` whose
   `2`-order exceeds all previous orders (for the 2-power chain). Finite towers exist by
   CRT; infinite fixed-`k` towers are open, with a pessimistic heuristic.
4. **Coherent pools**: no size ≥ 4 set found for `E ≤ 500` on complete factorizations;
   1,214 unsplit cofactors remain, so absence is not proved.
5. **Odd-square transfer** for `k = c²`, `c` odd.
6. **Admissible-prime infinitude for base 2** (`admissibleTwoPrimes` infinite iff
   `k ∉ {−1,0,1}`): the definition and smaller-prime lemma are formalized; the
   Dirichlet infinitude proof (base-4 analogue exists) has not been ported.

## 3. Recorded defects / housekeeping

1. Phase 13 census prose: sharpness there is the base-2 TrackF condition, not Phase 10
   `CompositeSharp`; one validated rep is trivial `M = 1`; Miller–Rabin determinism
   wording is stronger than the cited bounds. Recorded by S5; the underlying records are
   exact-validated.
2. Phase 14 coherent-pool prose: "no size ≥ 4" needs the unsplit-cofactor/pool-cap
   qualifications (now carried in the Phase 15 extension report); the `E ≤ 60`
   comparison artifact was not saved.
3. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
4. Phases 10–15 remain uncommitted on `erdos-479-phase9`.
5. No web/MathSciNet access: novelty claims are qualified negative searches.
