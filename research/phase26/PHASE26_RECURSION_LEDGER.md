# Phase 26 — Self-Recursion Ledger

Labels: [PROVED-LEAN | PROVED-INFORMAL | COMPUTED | HEURISTIC | REFUTED | OPEN].

## Step R1 — Parseval identity extraction

`Σ_χ‖T_χ‖² = φ·pairs_p` [PROVED-LEAN, S3 CONFIRMED], erased form
`φ·pairs−ω²`. Coprime load-bearing: q∤d_p from filter+primality.

## Step R2 — Defect bound correction (S1/S3)

Planned `‖D_p‖² ≤ pairs/φ − main²` and `Σ‖D‖² ≤ Main+OffDiag` are **FALSE**:
missing (φ−1) factor (counterexamples: abstract (3,3,3); actual k=18,p=137
‖D‖²=9/16>0.1875); Main+OffDiag−Σmain² is class-averaged W̄, not W=Σ|D_p|²
(φ=3,N=(3,0,0): hit⇒4, miss⇒1, W̄=2). Correct: `‖D_p‖² ≤ pairs_p`
[PROVED-LEAN both tracks], `Σ‖D‖² ≤ Σ pairs_p`.

## Step R3 — LSQHyp truth (S1+S2)

LSQHyp (OffDiag=o(Main)): **plausibly true** — E[OffDiag]/Main =
main-weighted (ω−1)/φ → 0 under Poisson ω (S1: cumulative expected
OffDiag converges ≤1.77). [COMPUTED truncated]: OffDiag_Q/Main_Q at
X=10⁶ = 0.192 (k=36, declining), 0 (k=18,10); exactly one collision in
whole run (k=36,p=13). Uniform-class completion ratios ≤0.154 falling.
Caveat: ratio not rigorous either direction (both truncated).

## Step R4 — LSQ insufficiency (S1/S3)

[REFUTED as sufficient] CS gives only ‖ΣD‖ ≤ √(N·PairsSum), N≫Main.
Countermodels at class-count level with OffDiag=0 exactly:
ν≡0 ⇒ ΣD=−Main (LSQ holds, HT-AD fails); ν∈{0,1} hits≈2Main ⇒ ΣD=+Main.
No natural-scale second moment (W, W̄, V, grouped, weighted) implies
HT-AD; only MV-L2 (heuristic-false) would via CS. Constant-δ model invalid
(cutoff-dependent); CM1 valid. **LSQ ⟏ HT-AD proved at model level.**

## Fixpoint

LSQHyp is formalized, plausibly true, and proved insufficient — the
large-sieve-strength layer is a dead end for deriving HT-AD (honest
negative result). Remaining input is first-moment cancellation exactly
(HT-AD/AvgChar/MVHyp equivalents). No G1–G4 milestone claimed.
