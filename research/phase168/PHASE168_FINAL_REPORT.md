# Phase 168 — Terminal Repair (tier C: CS barrier proved)

**Outcome: CS route to SignedEquid dead (proved); direct route
components + pinpointed blocker. SignedEquid still named.**

New file `Phase168TerminalRepair.lean` (25 theorems):
- `SignedEquidHypFour` exact (Phase22:36): `∃X₀ ∀X≥X₀,
  (1/2)·mainFour k X ≤ nuSumFour k X` — sharp, no ∃C slack
  (any c>0 would suffice downstream; weak masters below).
- **Q1 barrier:** `sq_mainFour_le_card_mul_pairsSubMain168`:
  `main² ≤ N_X·(PairsSum−main)` i.e. `4·(main/2)² ≤ N_X·(Pairs−main)`
  in ∀-good regime; same for W_X itself. For every δ∈[0,1),
  budget `N_X·B≤(δ·main)²` fails — CS cannot yield weak-signed
  any c=1−δ>0. Conditional repair lemma + trivial c≤0 form proved.
- Weak masters (conditional on weak-signed c>0):
  `A_infinite_of_UBAvg_abcPow10_weakSigned168`,
  `A_infinite_of_terminal_weak168`, k=6,10 corollaries.
- **Q2 components:** signed sum = double sum (p,q);
  conductor regrouping via Phase131a primitive orthogonality;
  per-(ℓ,a) group coefficient form. Blocker: `conductorCoeff168`
  `Σ_{p:d∣ord_p, discLog≡A(d), q∣4^p−k} 1/φ(ord_p)` depends on
  (d,A,q) jointly — no single a_q for sharp sieve; per-group
  application collapses to Q1 second moment.
- Eventually-∀-good: φ_p≥2 (p>5) unconditional; `m_p≤1/2`
  ⇔ `2ω_p≤φ_p`; proved `p<4^{ord}`, `ω_p≤log_{p+1}(4^p+|k|)` —
  permit ω_p≫φ_p/2: eventually-∀-good NOT provable from defs;
  Phase 167 refutation remains conditional. Truth open.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9200 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20795** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase168_verify_suite.py`: **exit 0**, `PASS` (31 checks).

## Recommendation

Commit Phase 168. Next: Phase 169 AveragedChebotarev direct
attack (character expansion over Kummer conditions, Phase 128/
134/135 components), honest tiers.
