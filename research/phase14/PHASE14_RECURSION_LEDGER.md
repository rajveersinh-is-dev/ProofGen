# Phase 14 — Self-Recursion Ledger

Labels: [PROVED-LEAN | PROVED-INFORMAL | CONDITIONAL | COMPUTED | HEURISTIC | REFUTED | OPEN].

## Step R1

**C.** *Coherent pools are a new seed mechanism.*
**Hypotheses.** `S` odd primes, `p − 1 ∣ L`, `2^E ≡ k (mod p)` on `S`, `∏S ≡ E (mod L)`.

**Objections.**
1. The exhaustive search finds no set of size ≥ 4 for `E ≤ 120`, and no size growth.
2. Distinct validated `n` are tiny (max `86555`).
3. The largest record `86555 = (5·7)·2473`, `E = 35 = 5·7`, coincides with the pre-seed chain
   `35 → 86555`; the mechanism may be the pre-seed adjoining mechanism in disguise.

**Verdict.** All survived. **Repair:** keep `coherent_pool_mem_A` as a [PROVED-LEAN]
criterion, demote the mechanism. **Next:** fixed-exponent pool.

## Step R2

**C.** *For fixed `E`, the pool is infinite.*
**Objections.** 1. Every pool prime divides `2^E − k`. 2. If `k = 2^E` the pool is all
primes, but that is a solved/excluded case. 3. Otherwise the pool is finite.
**Verdict.** Refuted. **Repair:** `finite_pool_of_ne_two_pow` [PROVED-LEAN]: infinite
coherent families need `E → ∞`. **Next:** signed pairs.

## Step R3

**C.** *Signed pairs produce new `A(c²)` members.*
**Hypotheses.** `p q ∈ A(c²)`, `2^p ≡ ±c (mod q)`.

**Objections.**
1. Modulo `q`, Fermat gives `(±c)^q = c²`, i.e. `±c = c²`, so `q ∣ c(c ∓ 1)`: a fixed
   integer bounds `q`.
2. The S2 search found `0` signed pairs giving `pq ∈ A(c²)` except `(+,+)`, which lands in
   `A(c)`.

**Verdict.** Survived. **Repair:** [PROVED-LEAN] obstructions
`dvd_c_mul_c_sub_one_of_mem_sq` and `dvd_c_mul_c_add_one_of_mem_sq`: signed pairs cannot
give unbounded `A(c²)` members. **Next:** `HD′`.

## Step R4

**C.** *The `HD′` denominator diverges.*
**Objections.** 1. `D(X)` is a finite proxy. 2. `P_k` has no known density, so even
`∑ 1/p` is open. 3. The measured increments match `log log X` only heuristically.
**Verdict.** Open. **Repair:** [HEURISTIC] support only; `HD′` stays conditional.
**Next:** no live branch.

## Fixpoint

Every branch reduces to the master supply or to an unproved analytic estimate. No G1–G4
milestone was reached. Frozen kernel-checked milestones: `Phase14CoherentPool.lean`
(4 theorems).
