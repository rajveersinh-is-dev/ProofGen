# Phase 65 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.

## 2. Exact missing statements (after Phase 65)

- Odd evaluation: for `q` odd prime, `q^s ‖ 2l` (squarefree scope
  `s=1`): dependence of `4^{l/m}`, `k^{l/n}` over `Fcyc` ⟺ over
  `ℚ` (G6, Phase 62) ⟺ valuation conditions (`padicValRat`), giving
  `∏_{q odd} d_q = l_odd · gcd(m,n)_odd` (audit §4.5 endpoint).
- G7–G8: 2-part tests (§4.6; needed values for the downstream
  `k` list from Phase 43 §3.4).
- Closed form `[K_{m,n}:ℚ] = φ(2l)·l_odd·gcd_odd·d_2` (assemble
  Phases 54/63/65 + odd evaluation + 2-part).
- PIT/continuation (Phase 44 roadmap (ii)).

## 3. Recorded defects / housekeeping

1. Phase 65 to be committed (follow-up to `9d91e3f`).
2. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
