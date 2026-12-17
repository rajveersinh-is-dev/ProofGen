# Phase 44 — ψ_K Foundations; ζ_K Discharge Blocked at Continuation

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 44
began the Dedekind-zeta route: ψ_K foundations and elementary bounds
are proved in Lean, but discharging SectorSplitHypFour is **blocked**
at ζ_K analytic continuation (multi-phase Mathlib infrastructure,
itemized by S1), and split-prime isolation needs the Galois form
(Phase 45). SectorSplitHypFour remains open.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase44SplitDensity.lean`)

1. `primeIdealsLe`, `mem_primeIdealsLe` (⊥ excluded: absNorm junk trap).
2. `absNorm_prime_ge_two`: N𝔭≥2.
3. `psiK`, `psiK1`, `PrimeIdealTheoremHyp` definitions.
4. `psiK1_le_psiK`, `card_primeIdealsLe_le`, `psiK_le_two_mul_of_PIT`,
   `psiK_le_psiK1_add` (prime-power tail ≤ (log₂x)·ψ_K(√x)).

Audit total: **655 declarations**, standard axioms only. Build 8698 jobs
(DedekindZeta import).

## 3. Programme results

- **S1 ζ_K audit:** Mathlib DedekindZeta.lean (93 ll.) has only the
  LSeries definition + real-axis residue. No Euler product, no
  continuation, no nonvanishing. Ideal counting has NO error term
  (main-term only) ⟹ partial summation cannot reach Re s≥1: BLOCKED
  at (ii) continuation. Roadmap (i) Euler product [constructible ≥2
  phases], (ii) continuation [blocked: quantitative lattice error or
  theta functional equation, both multi-phase], (iii) nonvanishing
  [constructible given (i)+(ii), with ζ_K(σ+2it) correction],
  (iv) Λ_K [constructible given (i)], (v) isolation [feasible given ψ_K].
- **S2 numerics:** degree formula [K_{m,n}:ℚ] matches empirical
  c_{m,n} ≤1.6% (1805 pairs, 0 mismatches vs independent Kummer
  implementation); cyclotomic ψ_K(x)/x within 0.13% of 1 at 10⁶.
- **S3 red team:** isolation as planned is FALSE for non-Galois K
  (Q(∛2): split density 1/6≠1/3) — needs [IsGalois ℚ K] (satisfied by
  K_{m,n}); inertiaDeg API inventoried (RamificationInertia, not the
  archimedean Completion one); scratch pieces compiled (fiber bounds,
  ramified⇒p∣discr, θ→π subset lemma already in Mathlib).

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8698 jobs)`.
- Axiom audit: **exit 0**, **655** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase44_verify_suite.py`: **exit 0**, `PASS` (12 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; SectorSplitHypFour (PIT for K_{m,n} blocked at
  ζ_K continuation); split isolation (Phase 45); intermediate UB; abc;
  HT-AD; DivEquidHyp; SharpCompSupplyHyp.

## 6. Honest assessment

The Dedekind-zeta route is now precisely scoped: the missing
infrastructure is (a) ζ_K Euler product, (b) quantitative ideal-counting
error term or theta functional equation for continuation, (c) Λ_K +
Wiener–Ikehara package. Items (a),(c) are constructible in a few phases
each; (b) is the hard analytic core (lattice-point error terms in
Mathlib are qualitative only). Phase 45 should complete the isolation
step (PIT + Galois ⟹ split density) so that the ONLY remaining input
for SectorSplitHypFour is PIT itself, cleanly isolated.

## 7. Recommendation

Next: commit Phase 44. Phase 45: split-prime isolation theorem
(PIT + IsGalois ⟹ density 1/[K:ℚ]) using S3's compiled scratch pieces
and inertiaDeg API; then Euler product for ζ_K as Phase 46 candidate.
