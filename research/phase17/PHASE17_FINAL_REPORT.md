# Phase 17 — Smoothness Dichotomy: Final Report

**Outcome: FAILED to achieve G1–G4.** No fixed `k ∈ K_remaining` was proved infinite, no new
infinite class was reached unconditionally, no unconditional named-conjecture equivalence was
proved, and no disproof was found. Phase 17 reformulated the degeneracy case of `HD′` as an
exact smoothness statement, proved the supporting lemmas in both tracks, and gathered strong
finite evidence that smoothness essentially never occurs.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` is byte-identical.

## 2. Kernel-checked Lean results (8 new theorems)

Both tracks (`Phase15HDBridge.lean`, `Phase16HDBridgeTwo.lean`):

1. `not_dvd_ordFour_of_gt` / `not_dvd_ordTwo_of_gt` — the reduced-count filter is redundant
   for `q > p`.
2. `omegaFour_eq_zero_iff_smooth` / `omegaTwo_eq_zero_iff_smooth` —
   `ω(p) = 0` iff every prime divisor of `4^p − k` (resp. `2^p − k`) is `≤ p`, under the
   (load-bearing) hypothesis `4^p ≠ k`.
3. `mainTerm*_le_err*_of_nu*_eq_zero` — per-prime dichotomy.
4. `bounded_main*_of_bounded_hits` — bounded hits + half-error ⟹ bounded `mainFour`;
   hence divergence is necessary in `HDPrimeHalf`.

All on `[propext, Classical.choice, Quot.sound]`; audit total **441 declarations**.

## 3. Programme results (5 subagents: 4 landed, 1 pending)

- **Smoothness hunt (S1).** Extended run to `p ≤ 500000` (exit 0, 197.2 s): 72,002
  admissible primes over seven even `k`, exactly **one** smooth case, `k=10, p=3`
  (`4³−10 = 2·3³`). Independently re-verified by the lead (1,172 records `p ≤ 5000`
  recomputed by direct trial division, 0 mismatches).
- **Zsigmondy route (S5).** [PROVED] `ω(p)=0` forces every odd prime divisor to be
  type A (`p ∤ ord_q(4)`, `ord_q(k)=ord_q(4)`, `q ≤ p`); type B forces `q ≥ 2p+1`.
  Fixed-`t` primitive-divisor supply is refuted with explicit bounds; variable-`t`
  breaks at the discrete-log condition. Computationally: 5,682 type-A vs exactly 1
  type-B trial incidences. Verdict: **no** unconditional Zsigmondy route.
- **Red team (S3).** All four statements CONFIRMED as written; the two false nearby
  variants are documented (dropping `hN`; `C = S` without factor 2).
- **Smooth-values theory (S4, `PHASE17_SMOOTH_VALUES_THEORY.md`).** Eventual
  `ω(p) ≥ 1` is **[OPEN]** unconditionally for every fixed even `k ∈ K_remaining`;
  **[CONDITIONAL]** on `abc`, which implies `P⁺(4^p − k) > p` eventually (proved
  implication in §2.5 of that note); **[HEURISTIC]** true (Dickman estimate;
  exactly one smooth admissible case in range). No unconditional subfamily in
  `K_remaining` is proved; elementary size/modular arguments do not contradict
  smoothness since `e^{θ(p)} ≈ e^p < 4^p`.
- **HD′ divergence extension (S2).** `X ≤ 10^6` reached (exit 0, 125.9 s, 0 inconsistencies):
  the rigorous lower bound `Main_lb` grows log-log-like for all five even `k`
  (slopes 1.22–3.08 vs `log log X`, `R² ≥ 0.992`), strictly increasing at every checkpoint
  with no saturation in `[2·10⁵, 10⁶]`; and `ω(p) ≥ 1` rigorously for every admissible
  `p ≤ 10⁶` except `k=10, p=3`. This is finite evidence for the divergence clause only;
  equidistribution (clause ii) was not tested.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8272 jobs)`.
- Axiom audit: **exit 0**, **441** declarations, **0** non-standard axioms.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase17_verify_suite.py`: **exit 0**, `PASS` (1,201 Phase 17 records, 0 failures).

## 5. WHAT IS NOT PROVED

- Erdős Problem 479 for any `k ∈ K_remaining`.
- The master supply in either track; any nested-tower gcd supply beyond depth 1.
- `HDPrimeHalf` / `HDPrimeHalfTwo` (either clause); eventual `ω(p) ≥ 1` in general;
  `Σ_{P_k} 1/φ(d_p) = ∞`.
- Absence of smooth cases beyond `p ≤ 200000`.
- Any priority claim beyond the qualified local-corpus search.

## 6. Honest assessment

Phase 17 converts the analytic degeneracy of `HD′` into a concrete, checkable question —
is `4^p − k` ever `p`-smooth for admissible `p`? — proves the surrounding equivalences in
Lean, shows the primitive-divisor route cannot answer it, and finds empirically that the
answer in range is "essentially never". What remains is exactly the hard analytic content:
divergence plus equidistribution. That is progress in problem formulation and verification,
not a solution.

## 7. Recommendation

Next: (1) integrate the pending divergence-extension data; (2) attack `Main → ∞` via the
small-order subsequence (`ω(p) ≥ 1` is now the precise intermediary); (3) commit
Phases 10–17.
