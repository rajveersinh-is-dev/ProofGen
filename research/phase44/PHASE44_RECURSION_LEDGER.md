# Phase 44 — Self-Recursion Ledger

Labels: [PROVED-LEAN | OPEN].

## Step R1 — ψ_K foundations

[PROVED-LEAN] primeIdealsLe (finite_absNorm_le; ⊥ excluded — absNorm
junk value 0 there, primeIdealsLe must exclude it for card bounds),
absNorm_prime_ge_two (via absNorm_eq_natCard + Finite.one_lt_card
route through Fintype), psiK/psiK1 defs, PrimeIdealTheoremHyp def.

## Step R2 — Elementary bounds from ψ_K/PIT

[PROVED-LEAN] psiK1_le_psiK; card_primeIdealsLe_le (#{𝔭≤y}≤ψ_K(y)/log2);
psiK_le_two_mul_of_PIT (eventually ψ_K≤2x);
psiK_le_psiK1_add (prime-power tail ≤ (log₂x)·ψ_K(√x)).

## Step R3 — ζ_K infrastructure audit (S1)

[BLOCKED] Mathlib DedekindZeta.lean: definition + real-axis residue only.
No Euler product, no continuation, no nonvanishing. Ideal counting has
NO error term (main-term only) ⟹ partial summation cannot reach Re s≥1.
Roadmap: (i) Euler product constructible ≥2 phases; (ii) continuation
blocked (needs quantitative lattice error or theta functional equation —
both multi-phase); (iii) nonvanishing constructible from (i)+(ii)
(3-4-1 with ζ_K(σ+2it) — correction to brief); (iv) Λ_K constructible
given (i); (v) isolation given ψ_K feasible. Verdict: not feasible in
≤2–3 phases; explicit multi-phase commitment required.

## Step R4 — Degree/density numerics (S2)

[COMPUTED] [K_{m,n}:ℚ] formula matches empirical c_{m,n} ≤1.6% (1805 pairs,
0 mismatches vs independent implementation); cyclotomic ψ_K(x)/x→1 within
0.13% at 10⁶.

## Step R5 — Isolation red team (S3)

[CONDITIONAL] Isolation theorem as planned FALSE for non-Galois K
(counterexample Q(∛2): split density 1/6≠1/3 — needs [IsGalois ℚ K],
satisfied downstream by K_{m,n}). API: Ideal.inertiaDeg/ramificationIdx
(RamificationInertia), sum_ramification_inertia_eq_finrank,
pow_inertiaDeg; traps: Completion/Ramification inertiaDeg is archimedean;
Fintype(primesOver) not synthesized (use QuasiFinite.finite_primesOver);
θ→π subset lemma exists in Mathlib (Chebyshev.isLittleO_...). Scratch
pieces compiled (primeIdealsLe/psiK variants, ramified⇒p∣discr, fiber
bounds) — Phase 45 inputs.

## Fixpoint

ψ_K foundations + PIT input isolated; discharge blocked at ζ_K
continuation (multi-phase). Split-density isolation deferred to
Phase 45 (Galois form). No G1–G4 claimed.
