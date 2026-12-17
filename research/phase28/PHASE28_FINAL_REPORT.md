# Phase 28 — Periodic Bilinear Layer (BMRespHyp): Final Report

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 28
formalized the fixed-modulus periodic bilinear hypothesis and derived
HT-AD from it in Lean, completing a calibrated strength ladder
BMHyp ⊃ BMRespHyp(M) ⊃ HT-AD with proved implications (the first
heuristic-false, the middle conditional, the last open).

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase28BMResp.lean`, 6 theorems)

1. `BMRespHypFour/Two` definitions (fixed M, bounded f:ZMod M→ℂ).
2. `BMRespHyp*_of_BMHyp*`: hierarchy.
3. `HTAD*_of_BMRespHyp*`: specialization at f≡1.
4. Complete BMResp chains both tracks.

Audit total: **556 declarations**, standard axioms only.

## 3. Programme results (2 subagents + carried Phase 27 S2)

- **S1 BMResp truth audit:** exact bias formula
  `B_r = Σ_p (m_p/φ(M))(φ(g_p)1[a_p≡r mod g_p]−1)`; verdict split —
  generic (k,M) plausibly true conditional on Main→∞ (mass fractions
  c_g≈0.4–0.6 at h=3 yet a_p proportions uniform within noise,
  |B_r| saturating O(1)); **Kummer-dependent (k,M) heuristic-false**
  ([k]=λ[4], λ≠0 in ℚˣ/(ℚˣ)^ℓ: a_p mod ℓ concentrates ~96–99%,
  B≍0.15–0.19·Main; extreme k=±2ⁿ forcing). "Plausibly true for all
  even k" is false as stated.
- **S2 derivation red team:** specialization CONFIRMED (scratch-compiled,
  β-equality by rfl); catches integrated: M=2 collapses to HT-AD
  (threshold φ(M)>1, docstring corrected), M=0≡BMHyp and M=1≡HT-AD
  proved below as calibration iffs.
- **Phase 27 S2 design (carried):** uniform β heuristic-false (envelope
  ~2·Main, fixed-β* realizes it); periodic class plausibly true
  (finitely many atoms of mass ≍Main, fluctuations O(√Main)).

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8334 jobs)`.
- Axiom audit: **exit 0**, **556** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase28_verify_suite.py`: **exit 0**, `PASS` (12 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; abc; reciprocal divergence; HT-AD and equivalents;
  BMRespHyp (conditional plausibility only); BMHyp (heuristic-false);
  eventual ω₂ (general k).

## 6. Honest assessment

The analytic hypothesis now sits on a proved ladder with calibrated
strength: BMHyp (false-ish) ⟹ BMResp(M) ⟹ HT-AD (open, weakest).
Derivations are specializations — content-free as analysis, exact as
logic. This calibration is the deliverable: future work must attack
HT-AD itself (first-moment cancellation in varying moduli) or find a
supply mechanism outside the HD′ framework; no weaker analytic input
(case-by-case refuted Phases 21–28) suffices.

## 7. Recommendation

Next: commit Phase 28 (+S1/S2 follow-up); then consolidate into a
boundary-map survey (every refuted route with its formalized
obstruction) as a durable reference, or attack HT-AD via averaged
character sums over p with explicit moduli averaging (the one analytic
statement not yet isolated in Lean-friendly form).
