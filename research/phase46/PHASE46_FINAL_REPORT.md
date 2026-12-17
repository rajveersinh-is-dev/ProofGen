# Phase 46 — ζ_K Rational Euler Product Proved; K_{m,n} Construction Scoped

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 46
proved the Euler product for dedekindZeta over rational primes in
Lean (multiplicativity + summability + Mathlib EulerProduct API), and
audited the K_{m,n} construction (ℂ-adjoin route scratch-verified by
S1). Prime-ideal local factors, continuation, and PIT remain open.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase46Euler.lean`)

1. `idealCount_mul`: a(mn)=a(m)a(n) for coprime m,n (unique factorization
   Equiv splitting by rational primes below; factorization-exponent
   divisibility of partial norms).
2. `card_le_eq_one_add_sum`: #{absNorm≤n} = 1 + Σ_{k=1}^n a(k).
3. `summable_norm_idealCount_term`: Σ‖a(n)n^{-s}‖ converges for Re s>1
   (partial summation vs Mathlib ideal-count asymptotics).
4. **`dedekindZeta_eq_eulerProduct`**: ζ_K(s) = ∏'_p Σ'_e a(p^e)(p^e)^{-s}.

Audit total: **663 declarations**, standard axioms only.

## 3. Programme results

- **S1 K_{m,n} audit:** ℂ-adjoin construction scratch-verified
  (NumberField instance, integrality, root power laws; tower types
  inside ↑(KMN) synthesize, across ℝ→ℂ-adjoin types do not — define
  subfields inside ↑KMN). Galois via normality/splitting. Splitting
  characterization feasible ≤1 phase: cyclotomic step in Mathlib +
  ℤ/p power criterion (scratch-proved) + ONE new relative
  Kummer–Dedekind lemma (~250–400 lines); exceptions must enlarge to
  conductor primes (p∣2l·discr·k insufficient — ℤ[√5] at 2).
  Degree closed form NOT in Mathlib (gaps G4–G8, 1–2 phases).
- **S2 numerics:** local factor identity verified exactly
  (ℚ(i), ℚ(√−3): a(p^e) formulas at all 181 prime powers ≤10⁵;
  partial products converge to ζ_K(s) at s=1.5/2/3).
- **S3 red team:** did not complete (provider usage limit reached);
  Euler formalization was lead-only this phase.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8780 jobs)`.
- Axiom audit: **exit 0**, **663** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase46_verify_suite.py`: **exit 0**, `PASS` (11 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; prime-ideal Euler product (local factors);
  ζ_K continuation/nonvanishing; PIT(K_{m,n}); K_{m,n} construction in
  repo Lean; levelCount=split identification; intermediate UB; abc; HT-AD.

## 6. Honest assessment

The Euler product over rational primes is now formalized — the
Dirichlet-series infrastructure for ζ_K exists in our library.
Remaining analytic core for PIT is exactly as scoped in Phase 44 S1:
local factors (combinatorial, formalizable next), continuation
(blocked on quantitative lattice error — the hard analytic input),
nonvanishing, Λ_K/Wiener–Ikehara. The K_{m,n} side is scoped to a
single new lemma (relative Kummer–Dedekind) plus degree computations.

## 7. Recommendation

Next: commit Phase 46. Phase 47: prime-ideal local factor identity
(finsupp generating function) ⟹ ζ_K(s)=∏'_𝔭(1-N𝔭^{-s})^{-1}, and
K_{m,n} ℂ-adjoin construction with splitting characterization.
