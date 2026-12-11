# Phase 167 — SecondMoment Attack (tier C: obstruction proved)

**Outcome: `SecondMomentHypFour` as stated is false in the good
regime (proved). Corrected bound proved; SignedEquid open.**

Target (Phase138:134): `∃X₀ ∀X≥X₀, card(admLeFour k X)·W_X ≤ (mainFour k X/2)²`
where `W_X=Σ_{p adm}(φ_p−1)(Σ_{χ≠1}‖T_p(χ)‖²/φ_p²)`, `T_p` over
big prime divisors mod `ordFour p` (not a Λ-sequence).

New file `Phase167SecondMoment.lean` (25 theorems):
- Exact Parseval expansion (Phase131a class form):
  `SM_p=(m_p−m_p²)+(P_p−ω_p)/φ_p`; weighted expansion
  diagAdj + offDiagWeighted with offDiag ≥0 (no cancellation).
- Diagonal lower bound: `(Σ_{p∈G} m_p)/2 ≤ W_X` in good regime;
  pure-diagonal upper `diag ≤ Σω_p − main`.
- **Obstruction:** `not_card_mul_weighted_le_of_forall_good167`
  (inequality fails at every good X with main>0) and
  `not_secondMomentHypFour_of_eventually_forall_good167`.
  `φ_p≥2` for adm p>5 unconditional (`φ_p=1⇒p∣15`); only
  `ω_p≤φ_p/2` is analytic in the good hypotheses.
- Natural-scale identity/bound: `Σ SM_p = main − Σm_p² + OffDiag`,
  corrected `W_X ≤ PairsSumFour − mainFour`, packaged
  `CorrectedSecondMomentBoundFour` proved with C=1 — labelled
  honestly as NOT a terminal substitute (Phase 138 barrier (C)).

Blockers for discharge (documented): bad main-mass
`Σ_{p∈B_X}ω_p/φ_p` + principal subtraction on bad primes;
conductor regrouping hits Phase138 (d,A,q)-dependent coefficient
barrier; Phase135/133 need one Λ-sequence over n≤X, here support
and modulus both vary with p.

DOWNSTREAM NOTE: Phase 141 terminal master consuming
SecondMomentHypFour is vacuous under the good regime; the live
route is Phase 124 strong master with SignedEquidHypFour.
Phase 168 targets SignedEquid directly / terminal repair.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9198 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20770** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase167_verify_suite.py`: **exit 0**, `PASS` (31 checks).

## Recommendation

Commit Phase 167 (refutation recorded). Next: Phase 168 terminal
package repair — SignedEquidHypFour direct attack from Phase 167
Parseval components + corrected-bound CS analysis (does corrected
bound + PairsSum size still yield SignedEquid at usable constant?).
