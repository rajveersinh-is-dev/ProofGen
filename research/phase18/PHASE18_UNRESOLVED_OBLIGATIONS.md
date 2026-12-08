# Phase 18 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`; equivalently the master supply.
**Status: OPEN.** No `k` solved; G1–G4 not achieved.

## 2. Exact missing statements (after Phase 18)

1. **Master supply** for any fixed `k` (both tracks).
2. **Eventual non-smoothness**: `ω(p) ≥ 1` (resp. `ω₂(p) ≥ 1`) for all large admissible
   `p`. Data: base-4 exactly one smooth case (`k=10,p=3`) to `p ≤ 500000`; base-2 exactly
   three (`(5,3), (27,5), (11,3)`), all with `|2^p − k| ≤ 5`. No proof; implied by `abc`
   (S4 §2.5, paper-level) but not formalized.
3. **Reciprocal-totient divergence**: `Σ_{p∈P_k} 1/φ(d_p) = ∞` (resp. base 2). Finite data
   is log-log-like in both tracks to `X = 10^6`; no proof. By Phase 18 packaging,
   (2)+(3) imply clause (i) of `HD′`.
4. **Error clause** of `HD′`/`HD′₂` (`Err ≤ Main/2` eventually): untouched analytically.
5. **ABC formalization**: PNT theta bound exists in Mathlib (`Nat.tendsto_log_primorial_div_atTop`);
   the radical API exists (`UniqueFactorizationMonoid.radical`); the conditional
   `abc ⇒ eventual non-smoothness` formalization is feasible (est. 250–400 lines) but not done.
6. **Nested tower gcd supply** (max depth 1 in searches).

## 3. Recorded defects / housekeeping

1. Phase 13/14 census prose qualifications (S5, Phase 16) remain as documented.
2. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
3. Phases 10–18 remain uncommitted on `erdos-479-phase9`.
4. Base-2 HD′ divergence-extension track (S2) has now landed (`X ≤ 10^6`, exit 0) and is integrated.
