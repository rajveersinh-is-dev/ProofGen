# Phase 38 — Self-Recursion Ledger

Labels: [PROVED-LEAN | OPEN].

## Step R1 — Divisor first-moment formalization

[PROVED-LEAN] allSqfreeDivsFour (no Odd restriction — S3 correction adopted),
omegaCoprimeFour (ω' exponent), divMainFour, DivEquidHypFour def.
Per-term lower bound 2^{ω'}/φ ≥ 2/p given ω≥1.

## Step R2 — divMain divergence

[PROVED-LEAN] Tendsto divMainFour from eventual ω≥1 + Σ1/p→∞
(prefix split via admLeFour_filter_le; per-term div inequalities by gcongr).

## Step R3 — Existence of arbitrarily large divisor hits

[PROVED-LEAN conditional] DivEquidHyp + ω-eventual + Σ1/p ⟹ ∀B ∃p>B adm
with ν^{all}_p>0 (νSum→∞ via little-o ε=1/2 bound; eventual-constancy
pattern from Phase 15). No A(k) membership claimed (sharpness absent).

## Step R4 — Audits (S1/S2/S3)

S1 census: A′_Q Σν/ΣE = 0.833 pooled (per-k 0.78–0.93) tracks within
factor-2; B-primary 0.478 borderline. S2 theory: exact character formula,
RMS²≈m_p correction, Σm_p polynomial scale, no applicable theorem.
S3 red team: Odd-filter would halve counts (k=4,p=7 counterexample —
lead def already correct); counting identity needs N_p≠0 (k=64,p=3
phantom); divMain→∞ from Σ1/p alone (stronger corollary proved).

## Fixpoint

Divisor-form first moment isolated with complete derivation to hit
existence; analytic content remains HT-AD-strength. No G1–G4 claimed.
