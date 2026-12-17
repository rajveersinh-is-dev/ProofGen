# Phase 45 — Split-Prime Isolation Proved (PIT + Galois ⟹ Density 1/[K:ℚ])

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 45
completed the isolation step: conditional on the prime ideal theorem
for a Galois field K, completely split primes have density 1/[K:ℚ],
proved in Lean via fiber decomposition of ψ_K. PIT itself remains
open (ζ_K continuation blocked, Phase 44 S1).

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase45Isolation.lean`)

1. `card_fiber_eq_of_split`: split fiber card = finrank (Σef with e=f=1).
2. `psiFiber_eq_of_split`: Ψ_p = n·log p + R_p, 0≤R_p≤n·log x, R_p=0 for p>√x.
3. `psiFiber_eq_zero_of_nonsplit`: Galois f-uniformity ⟹ Ψ_p=0 for
   unramified nonsplit p>√x.
4. `psiK_decomp_bound`: |ψ_K(x) − n·θ_split(x)| ≤ (2n√x + n|D|)·log x.
5. `thetaSplit_div_tendsto_of_PIT`: θ_split(x)/x → 1/n.
6. **`tendsto_split_density`**: π_split/π → 1/[K:ℚ] from PIT + IsGalois.

Audit total: **659 declarations**, standard axioms only.

## 3. Programme results

- **S1 theory:** decomposition verified (constants, R_p vanishing,
  f≥2 vanishing, ramified finiteness); Galois uniformity essential at
  exactly one point (nonsplit ⟹ f≥2 ⟹ Ψ_p=0 for p>√x); instance chain
  for IsGaloisGroup Gal(K/ℚ) ℤ (𝓞K) verified by compilation.
- **S2 numerics:** E/(√x·log x) ≤ 0.42 and strictly decreasing
  (cyclotomic n∈{3,4,5,6,8,12}, x≤10⁶); θ_split/x and π_split/π within
  0.5% of 1/φ(n); log-log slope of E ≈ 0.50–0.52 (Θ(√x) confirmed).

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8778 jobs)`.
- Axiom audit: **exit 0**, **659** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase45_verify_suite.py`: **exit 0**, `PASS` (11 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; PrimeIdealTheoremHyp K_{m,n} (ζ_K continuation/
  nonvanishing/Euler product absent from Mathlib); K_{m,n} construction
  + levelCount identification; intermediate UB; abc; HT-AD.

## 6. Honest assessment

The isolation theorem was the last *combinatorial* step between PIT
and split densities, and it is now fully formalized (including the
Galois correction: without Galois the statement is false, cf. ℚ(∛2)).
What remains for SectorSplitHypFour is purely analytic infrastructure:
ζ_K Euler product, continuation to Re s≥1 (needs quantitative
ideal-counting error — the hard core), nonvanishing, Λ_K, and the
Wiener–Ikehara application yielding PIT. Each is itemized in the
Phase 44 S1 roadmap with Mathlib gaps located.

## 7. Recommendation

Next: commit Phase 45. Then Phase 46: ζ_K Euler product over prime
ideals (roadmap item (i), constructible) toward PIT; in parallel the
K_{m,n} field construction + levelCount=split identification bridge.
