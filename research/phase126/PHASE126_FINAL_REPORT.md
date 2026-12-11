# Phase 126 — Sieve & Construction Scouts (both blocked)

**Outcome: no new provable target found on either route. No
unconditional claim; Erdős 479 remains OPEN.**

## Selberg sieve route — blocked in principle

Mathlib's `BoundingSieve` framework (SelbergSieve.lean, 406 lines,
no applications) supplies only the main/error split: Λ² weights
(`upperMoebius_lambdaSquared`), diagonalization identity
(`mainSum_lambdaSquared_eq_sum_mul_sum_sq`). Missing: optimal
weights, fundamental lemma, and all `rem d` estimates — and
`level` is never used in any estimate.

Decisively: a pure AP sieve caps at Brun–Titchmarsh
`≪ X/(φ(2ℓ)·log X) ~ X/(ℓ log X)` — one factor ℓ short of the
needed `X/(ℓ² log X)`. The Kummer condition
`a^{(p-1)/(2ℓ)} ≡ 1 (mod p)` is not a gcd-sieve condition; it is
Chebotarev in the Kummer extension. Averaged swap
`Σ_ℓ split_ℓ ≤ Σ_p ω(s_p)` needs Artin-maximality tail bounds
uniform in families = averaged Chebotarev (Hooley/BV-type),
GRH-strength and open. Small-order trick
`#{p: ord_p(a)=d} ≪ φ(d)` works only for the tail
ℓ ≳ √X·log X (already in tree via Phase 40/42). Feasible small
pieces exist (split characterization via `orderOf_dvd_iff_pow_eq_one`,
small-order counting) but do not reach the intermediate range.

## Construction route — provably stalls

- `T(n)=|2^n−k|` iteration valid for all seeds only for k=0,−1
  (exact criterion `ord_t(2) ∣ m−n`; counterexamples k=2,10,−2).
- Prime n: `p∈A k ↔ p∣k−2` (finite); fixed support/cofactor
  finiteness barriers proved in-repo; Dirichlet forcing is
  exactly the known k=2^i case.
- Adjoin `n·p` step exact but supply inflates L and stalls
  (census Phases 48–52); self-log supply = Chebotarev-type open.
- Literature (arXiv + erdosproblems.com): known unconditional
  list remains {0,−1,±2^i}; no new family found.

## Verification

Scout-only phase; no Lean changes (build unchanged: 8986 jobs,
19590 declarations from Phase 124). Evidence files in
`computational/` if produced by scouts are cited in reports.

## Recommendation

Do not open a sieve-instantiation phase for UniformSplit.
Options presented to user: (i) formalize feasible tail pieces
(split characterization + small-order counting) as partial
UBAveraged progress; (ii) state averaged-GRH-Chebotarev (Hooley)
as named hypothesis and prove UBAveraged from it (large);
(iii) consolidate and stop.
