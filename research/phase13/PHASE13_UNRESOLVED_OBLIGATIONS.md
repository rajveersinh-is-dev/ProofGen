# Phase 13 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. Equivalently the master supply:
unbounded `p ∈ P_k` with a prime `q ∣ 4^p − k` and `q ≡ a_p (mod d_p)`.

**Status: OPEN.** No `k` solved in Phase 13; G1–G4 not achieved.

## 2. Exact missing statements

1. **Master supply / reciprocal-pair supply** for any fixed `k`. The supply dictionary
   (`four_pow_sub_dvd_iff_modEq_discreteLog`) makes it a single congruence, but no
   existence theorem is known.
2. **A fixed-k seed**: none. `k = 36` reduces to `k = 6`; `k = 9` is a self-log supply
   target with no usable square factorization (`n` odd).
3. **Odd-square transfer** for `k = c²`, `c` odd: no known relation between `A(c)` and
   `A(c²)`.
4. **Norm-form supply**: fixed characters (`q ≡ 1 mod 3` for `k = −3`, `(5/q) = 1` for
   `k = 5`) constrain only small factors of `d_p`; no semigroup membership follows.
5. **Sharpness existence**: `CompositeSharp p M` is automatic for Carmichael `M`, but no
   Carmichael divisor of `4^p − k` in the class `a_p` is known for `k ∈ K_remaining`.
6. **Analytic average supply `HD′`**: unproved; Bateman–Horn insufficient, GRH + Artin no help (paper-level conclusions of S4, not Lean-verified).

## 3. Recorded defects not repaired in Phase 13

1. `PHASE11_SELFLOG_DESCENT.md` §5: the "each terminal carries finitely many hits"
   argument needs an explicit König's-lemma step. Not repaired because the file is outside
   the G0-authorised set.
2. Web-search unavailability and missing MathSciNet/zbMATH access: all novelty claims
   remain qualified negative searches.
3. Phases 10–13 remain uncommitted on `erdos-479-phase9`.

## 4. What would change the picture

A proof of the master supply for one `k` (a seed), or a proof that it is equivalent to a
named standard conjecture, or a counterexample. None is available.
