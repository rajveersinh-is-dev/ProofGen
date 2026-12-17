# Phase 81 — Self-Recursion Ledger (Non-Squarefree)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale check

[DATA] Clean at open. Phase43 §3.3 verified squarefree-scoped;
general formula derived from Kummer computation (not assumed).

## Step R1 — Prime-power criteria + G6PP

[PROVED-LEAN] padicValRat criterion at arbitrary odd exponent;
prime-power descent ℚ(ζ_N)→ℚ by induction (prime G6 + μ adjust).

## Step R2 — DescentPP + pair formula

[PROVED-LEAN] exists_pow_eq_mul_pow_of_mem_adjoin_pow (maximal-
order conjugate root argument); finrank_adjoin_pair_pow tower.

## Step R3 — Odd step general

[PROVED-LEAN] finrank_step_odd_prime_pow = q^(a+b), a=v_q(m),
b=v_q(n); hr same form (q∤v_{r₀}(k)); counterexample k=27
shows hr necessary. Product = oddPart(m)·oddPart(n).

## Step R4 — Assembly + 2-part

[PROVED-LEAN] finrank_KMN_eq_general (all m,n, finrank d₂);
v₂(2l)≤2 arithmetic d₂ recovery. [OPEN] s₂≥3: sInf predicates
(finrank_twoStep_general) — 8th-power criteria missing.

## Fixpoint

Odd degree formula complete. Remaining: s₂≥3 arithmetic,
counting, averaged UB, abc. No unconditional claim.
