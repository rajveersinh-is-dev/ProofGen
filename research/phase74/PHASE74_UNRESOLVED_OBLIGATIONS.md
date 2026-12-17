# Phase 74 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.

## 2. Exact missing statements (after Phase 74)

- Phase 75 δ-positivity: clause 3 of `SectorSplitHypFour`
  (Phase43Split:373-376) with c(m,n) = 1/finrank specialized
  via Phase73 arithmetic form on squarefree products:
  ∃δ>0, ∃y₀, ∀y₁≥y₀, δ ≤ Σ_{S₄,S_k} (−1)^{|S₄|+|S_k|} c(∏S₄, ∏S_k).
  Needs `hr` for all squarefree pairs (m,n) from prime-subset
  products — restrict k (e.g. has odd prime divisor r₀ with
  v_{r₀}(k)=1) or prove δ for the c actually used.
  ⟹ `SectorSplitHypFour k` (with Phase74 density part).
- Intermediate UB (`UBPerPrimeHypFour`, Phase41) + large tail:
  independent open hypotheses in existing chain.
- abc + error-term bridge hypotheses (`AbcConjecture`,
  `IsLittleO errSumFour mainFour`): named in Phase21 theorem.
- PIT for KMN fields (∀ m n): ζ_K continuation (Phase44 (ii),
  deepest blocker).
- Non-squarefree m,n prime-power steps (for full generality;
  δ products are squarefree so not needed there).

## 3. Recorded defects / housekeeping

1. Phase 74 to be committed (follow-up to Phase 73 `5dff4fa`).
2. `PHASE11_SELFLOG_DESCENT.md` §5 König's-lemma step still open.
3. README "556 audited declarations" stale metric (real: 1137).
