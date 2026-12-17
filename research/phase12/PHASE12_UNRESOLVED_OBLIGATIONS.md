# Phase 12 — Unresolved Obligations

## 1. Primary obligation (unchanged)

For **every** fixed `k ∈ K_remaining`, prove `(A k).Infinite`. Equivalently, for a fixed `k`, produce unbounded `p ∈ P_k` and a prime `q ∣ 4^p − k` with `q ≡ a_p (mod d_p)` (even `k`; base-2 analogue for odd `k`).

**Status:** OPEN. No `k` was solved in Phase 12. No G1–G4 milestone was reached.

## 2. Exact missing statements

1. **Master supply** (sufficient, bridge formalized): `∀ k, ∀ B, ∃ p q a, B < p ∧ p.Prime ∧ q.Prime ∧ a < d_p ∧ 4^a ≡ k (mod p) ∧ q ∣ 4^p − k ∧ q ≡ a (mod d_p)`.
2. **Average supplies H1/H2/H3** (`research/phase11/PHASE11_AVERAGE_SUPPLY.md`): all OPEN. H2♯ is the only clean literal weakening (`R4PS ⇒ H2♯ ⇒ A(k) infinite` over `P_k^♮`), but no composite-only sharp example in `K_remaining` is known and no H is proved.
3. **The analytic estimate** (Phase 12 analytic note): an averaged divisor-equidistribution bound for the prime divisors of `4^p − k` modulo `d_p`, plus divergence `∑_{p∈P_k} 1/φ(d_p) = ∞` and non-degeneracy `ω(p) → ∞`. Not proved; GRH + Artin provably does not help.
4. **Odd-square transfer**: for odd `c`, no known relation between `A(c)` and `A(c²)`; `n` odd in `A(c²)` together with `n ∈ A(c)` forces `n ∣ c(c−1)`. OPEN.
5. **Pre-seed chains**: a *repeatable* extension rule `M ↦ M p` with `p ∣ 2^M − k` and `(2^M)^p ≡ k (mod oddPart M)`. The bounded search found no repeatable prime step. OPEN.
6. **Divergence and non-degeneracy**: `∑_{p∈P_k} 1/p = ∞` (even `D(X) → ∞`) and `ω(4^p − k) → ∞` are both open; `P_k` has no known density.
7. **Literature priority**: no MathSciNet/zbMATH access and web search returned HTTP 402, so all novelty statements remain "not found in searched sources".

## 3. Housekeeping obligations

- Phases 9, 10, 11 and 12 remain uncommitted on `erdos-479-phase9`; committing is a user decision.
- The dedicated reports for Phases 10–12 live in `research/`, not `reports/erdos-479/`, by documented choice.
